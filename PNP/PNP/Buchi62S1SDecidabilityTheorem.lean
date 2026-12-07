/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Find
import PNP.Buchi62OmegaAutomataCore
import PNP.Buchi62RamseyComplementationCore

/-!
# Büchi (`1962`) Emptiness, `S1S` Decidability, and `DBW ⊊ NBW` (`Buchi62S1SDecidabilityTheorem`)

This module proves the three culminating theorems of J. Richard Büchi, *On a Decision Method in
Restricted Second Order Arithmetic* (1962, `doi:10.1016/s0049-237x(09)70564-6`; reprinted in
*The Collected Works of J. Richard Büchi*, `doi:10.1007/978-1-4613-8928-6_23`):

1. **Flagship Theorem 1 (`buchi62_nbw_emptiness_and_lasso` — Ultimate Periodicity & Decidable
   Emptiness, Inclusion, and Equivalence):**
   - Proves the Lasso / Ultimately Periodic Witness Theorem (`buchi62_nbw_lasso_witness`):
     `A.lang.Nonempty ↔ ∃ u v, ∃ hv : v ≠ [], u ++ω omegaPow v hv ∈ A.lang`.
   - Constructs computable, verified decision procedures `decideNBWEmpty` (`decideNBWEmpty_iff`),
     `decideNBWSubset` (`decideNBWSubset_iff`), and `decideNBWEquiv` (`decideNBWEquiv_iff`).
2. **Flagship Theorem 2 (`buchi62_s1s_decidable` — Decidability of `S1S`):**
   - Concrete two-sorted syntax `S1SFormula fo so` (`x < y`, `x ∈ X`, `¬`, `∧`, `∃ x`, `∃ X`)
     with standard semantics on `(ℕ, <)`, `ω`-word track encoding `encodeEnv`, and computable
     inductive compiler `s1sToNBW` (using `nbwInter`, `nbwComplement`, and `nbwProjFinAlpha`).
   - Proves soundness and completeness (`s1sToNBW_accepts_iff`) and yields the complete computable
     decision procedure `decideS1S` (`decideS1S_iff`, `buchi62_s1s_decidable`).
3. **Flagship Theorem 3 (`buchi62_dbw_strictly_weaker_than_nbw` & Sharpness Witnesses):**
   - **Sharpness 1 (`DBW ⊊ NBW`):** Proves unconditionally that `L_finA := { w | ∃ N, ∀ n ≥ N,
     w n = true }` is recognized by a 2-state `NBW` (`eventuallyTrueNBW`) yet is not recognized by
     any deterministic Büchi automaton `DBW` (`not_dbw_eventuallyTrue`).
   - **Sharpness 2 (Non-Ultimately-Periodic Separation):** Proves that the singleton language of
     the characteristic word of perfect squares (`squaresWord`) is neither `NBW`-recognizable nor
     `ω`-regular (`not_omegaRegular_singleton_squares`).
   - Includes kernel-checked `decide` witnesses for `decideNBWEmpty`, `eventuallyTrueNBW`, and
     concrete closed `S1S` sentences.
-/

namespace PNP.Buchi62S1SDecidabilityTheorem

open PNP.Buchi62OmegaAutomataCore
open PNP.Buchi62RamseyComplementationCore

/-! ## Section 1: Finite State-Graph Reachability, Lasso Witnesses & Emptiness Deciders -/

/-- Computable single-step adjacency test `q → q'` in the state graph of an `NBW`. -/
def nbwHasEdge {α : Type} [FinAlpha α] (A : NBW α) (q q' : Fin A.states) : Bool :=
  FinAlpha.elems.any fun a => A.step q a q'

/-- `nbwHasEdge A q q' = true` iff there exists an alphabet symbol `a` with `A.step q a q' = true`. -/
theorem nbwHasEdge_iff {α : Type} [FinAlpha α] (A : NBW α) (q q' : Fin A.states) :
    nbwHasEdge A q q' = true ↔ ∃ a : α, A.step q a q' = true := by
  simp only [nbwHasEdge, List.any_eq_true]
  constructor
  · rintro ⟨a, _, hs⟩; exact ⟨a, hs⟩
  · rintro ⟨a, hs⟩; exact ⟨a, FinAlpha.complete a, hs⟩

/-- Zero-or-more step reachability `q →* q'` in an `NBW`. -/
def nbwCanReach {α : Type} (A : NBW α) (q q' : Fin A.states) : Prop :=
  ∃ u : List α, A.FinRun u q q'

/-- One-or-more step reachability `q →+ q'` in an `NBW`. -/
def nbwCanReachPos {α : Type} (A : NBW α) (q q' : Fin A.states) : Prop :=
  ∃ u : List α, u ≠ [] ∧ A.FinRun u q q'

/-- One materialized BFS frontier-expansion step on a state list `S`. -/
def nbwReachStepList {α : Type} [FinAlpha α] (A : NBW α) (S : List (Fin A.states)) :
    List (Fin A.states) :=
  (List.finRange A.states).filter fun q' =>
    S.any fun q => decide (q = q') || nbwHasEdge A q q'

/-- Every state in `S` remains in `nbwReachStepList A S`. -/
theorem subset_nbwReachStepList {α : Type} [FinAlpha α] (A : NBW α) (S : List (Fin A.states)) :
    S ⊆ nbwReachStepList A S := by
  intro q hq
  simp only [nbwReachStepList, List.mem_filter, List.mem_finRange, true_and, List.any_eq_true,
    Bool.or_eq_true, decide_eq_true_eq]
  exact ⟨q, hq, Or.inl rfl⟩

/-- `nbwReachStepList A S` is duplicate-free. -/
theorem nodup_nbwReachStepList {α : Type} [FinAlpha α] (A : NBW α) (S : List (Fin A.states)) :
    (nbwReachStepList A S).Nodup :=
  (List.nodup_finRange A.states).filter _

/-- Materialized BFS closure of a starting state list `S` in `A`, iterating `nbwReachStepList A`
at most `A.states` steps via `closeProfiles` (stopping early at fixed point). -/
def nbwReachFrom {α : Type} [FinAlpha α] (A : NBW α) (S : List (Fin A.states)) :
    List (Fin A.states) :=
  closeProfiles (nbwReachStepList A) A.states S

/-- Soundness of `closeProfiles (nbwReachStepList A)`: every state reached during BFS is
reachable from some state in the initial list `S`. -/
private theorem mem_closeProfiles_nbwReach_sound {α : Type} [FinAlpha α] (A : NBW α) :
    ∀ (fuel : ℕ) (S : List (Fin A.states)) (q' : Fin A.states),
      q' ∈ closeProfiles (nbwReachStepList A) fuel S →
      ∃ q ∈ S, nbwCanReach A q q'
  | 0, S, q', hq' => ⟨q', hq', [], rfl⟩
  | fuel + 1, S, q', hq' => by
    dsimp only [closeProfiles] at hq'
    split_ifs at hq' with hlen
    · exact ⟨q', hq', [], rfl⟩
    · obtain ⟨m, hm, u, hrun⟩ := mem_closeProfiles_nbwReach_sound A fuel (nbwReachStepList A S) q' hq'
      simp only [nbwReachStepList, List.mem_filter, List.mem_finRange, true_and, List.any_eq_true,
        Bool.or_eq_true, decide_eq_true_eq, nbwHasEdge_iff] at hm
      obtain ⟨q, hqS, rfl | ⟨a, hstep⟩⟩ := hm
      · exact ⟨q, hqS, u, hrun⟩
      · exact ⟨q, hqS, a :: u, m, hstep, hrun⟩

/-- Completeness of edge-closed sets: if `R` is closed under `nbwReachStepList A` and `q ∈ R`,
then every `q'` reachable from `q` belongs to `R`. -/
private theorem mem_of_finRun_of_closed {α : Type} [FinAlpha α] (A : NBW α)
    {R : List (Fin A.states)} (hclosed : nbwReachStepList A R ⊆ R) :
    ∀ {u : List α} {q q' : Fin A.states}, q ∈ R → A.FinRun u q q' → q' ∈ R
  | [], _, _, hq, rfl => hq
  | a :: u, q, q', hq, ⟨q₁, hstep, hrun⟩ => by
    have hq₁ : q₁ ∈ R := by
      apply hclosed
      simp only [nbwReachStepList, List.mem_filter, List.mem_finRange, true_and, List.any_eq_true,
        Bool.or_eq_true, decide_eq_true_eq, nbwHasEdge_iff]
      exact ⟨q, hq, Or.inr ⟨a, hstep⟩⟩
    exact mem_of_finRun_of_closed A hclosed hq₁ hrun

/-- Exact specification of `nbwReachFrom A S` for any duplicate-free seed list `S`. -/
theorem mem_nbwReachFrom_iff {α : Type} [FinAlpha α] (A : NBW α) {S : List (Fin A.states)}
    (hS : S.Nodup) (q' : Fin A.states) :
    q' ∈ nbwReachFrom A S ↔ ∃ q ∈ S, nbwCanReach A q q' := by
  have hfuel : Fintype.card (Fin A.states) - S.length ≤ A.states := by
    simp
  obtain ⟨hsub, _, hclosed⟩ := closeProfiles_spec (nbwReachStepList A)
    (subset_nbwReachStepList A) (nodup_nbwReachStepList A) A.states S hS hfuel
  constructor
  · exact mem_closeProfiles_nbwReach_sound A A.states S q'
  · rintro ⟨q, hqS, u, hrun⟩
    exact mem_of_finRun_of_closed A hclosed (hsub hqS) hrun

/-- Computable `0`-or-more step reachability test `nbwReachMat A q q'`. -/
def nbwReachMat {α : Type} [FinAlpha α] (A : NBW α) (q q' : Fin A.states) : Bool :=
  (nbwReachFrom A [q]).any fun x => decide (x = q')

/-- Computable `1`-or-more step reachability test `nbwReachPosMat A q q'`. -/
def nbwReachPosMat {α : Type} [FinAlpha α] (A : NBW α) (q q' : Fin A.states) : Bool :=
  let nexts := (List.finRange A.states).filter (nbwHasEdge A q)
  (nbwReachFrom A nexts).any fun x => decide (x = q')

/-- `nbwReachMat A q q' = true` iff `nbwCanReach A q q'`. -/
theorem nbwReachMat_iff {α : Type} [FinAlpha α] (A : NBW α) (q q' : Fin A.states) :
    nbwReachMat A q q' = true ↔ nbwCanReach A q q' := by
  simp only [nbwReachMat, List.any_eq_true, decide_eq_true_eq, exists_eq_right,
    mem_nbwReachFrom_iff A (List.nodup_singleton q), List.mem_singleton, exists_eq_left]

/-- `nbwReachPosMat A q q' = true` iff `nbwCanReachPos A q q'`. -/
theorem nbwReachPosMat_iff {α : Type} [FinAlpha α] (A : NBW α) (q q' : Fin A.states) :
    nbwReachPosMat A q q' = true ↔ nbwCanReachPos A q q' := by
  have hnodup : ((List.finRange A.states).filter (nbwHasEdge A q)).Nodup :=
    (List.nodup_finRange A.states).filter _
  simp only [nbwReachPosMat, List.any_eq_true, decide_eq_true_eq, exists_eq_right,
    mem_nbwReachFrom_iff A hnodup, List.mem_filter, List.mem_finRange, true_and, nbwHasEdge_iff,
    nbwCanReachPos]
  constructor
  · rintro ⟨m, ⟨a, hstep⟩, u, hrun⟩
    exact ⟨a :: u, List.cons_ne_nil _ _, m, hstep, hrun⟩
  · rintro ⟨u, hne, hrun⟩
    cases u with
    | nil => exact False.elim (hne rfl)
    | cons a u =>
      obtain ⟨m, hstep, hrun'⟩ := hrun
      exact ⟨m, ⟨a, hstep⟩, u, hrun'⟩

/-- Graph characterization of `NBW` non-emptiness: `A.lang.Nonempty` iff there exist a start
state `s` and an accepting state `q` with `s →* q` and `q →+ q`. -/
theorem nbw_nonempty_iff_lasso_graph {α : Type} (A : NBW α) :
    A.lang.Nonempty ↔
      ∃ s q : Fin A.states, A.start s = true ∧ A.accept q = true ∧
        nbwCanReach A s q ∧ nbwCanReachPos A q q := by
  constructor
  · rintro ⟨w, r, hrun, hacc⟩
    obtain ⟨q, hqInf⟩ := exists_infOften_eq_of_fintype hacc r
    have hq_acc : A.accept q = true := by
      obtain ⟨k, _, hka, hkq⟩ := hqInf 0; rwa [← hkq]
    obtain ⟨k₁, _, _, hk₁⟩ := hqInf 0
    obtain ⟨k₂, hk₂_ge, _, hk₂⟩ := hqInf (k₁ + 1)
    refine ⟨r 0, q, hrun.1, hq_acc, ?_, ?_⟩
    · refine ⟨takeOmega k₁ w, ?_⟩
      rw [← sliceOmega_zero, ← hk₁]
      exact hrun.finRun_slice (Nat.zero_le k₁)
    · refine ⟨sliceOmega k₁ k₂ w, ?_, ?_⟩
      · intro hnil
        have hlen := congrArg List.length hnil
        simp only [sliceOmega_length, List.length_nil] at hlen
        omega
      · simpa [hk₁, hk₂] using hrun.finRun_slice (by omega : k₁ ≤ k₂)
  · rintro ⟨s, q, hs, hq, ⟨u, hru⟩, ⟨v, hv, hrv⟩⟩
    have hvpos : 0 < v.length := List.length_pos_of_ne_nil hv
    let w := u ++ω omegaPow v hv
    let g : ℕ → ℕ := fun k => u.length + k * v.length
    have hg_mono : StrictMono g := fun a b hab =>
      Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hab hvpos) u.length
    have hseg : ∀ k, A.FinRun (sliceOmega (g k) (g (k + 1)) w) q q := by
      intro k
      have hsl : sliceOmega (g k) (g (k + 1)) w = v := by
        have h1 : sliceOmega (g k) (g (k + 1)) w =
            sliceOmega (k * v.length) ((k + 1) * v.length) (dropOmega u.length w) := by
          rw [sliceOmega_dropOmega]
        rw [h1, dropOmega_appendOmega, sliceOmega_omegaPow]
      rw [hsl]; exact hrv
    refine ⟨w, A.accepts_of_slice_runs g hg_mono (fun _ => q) s hs ?_ hseg ?_⟩
    · simpa [g, w] using hru
    · intro N
      exact ⟨N, le_refl _, (hseg N).toFinRunHit_of_accept_start hq⟩

/-- **Lasso / Ultimately Periodic Witness Theorem (`buchi62_nbw_lasso_witness`):** A
nondeterministic Büchi automaton accepts some `ω`-word iff it accepts an ultimately periodic
lasso word `u ++ω v^ω` (`v ≠ []`). -/
theorem buchi62_nbw_lasso_witness {α : Type} (A : NBW α) :
    A.lang.Nonempty ↔ ∃ (u v : List α) (hv : v ≠ []), (u ++ω omegaPow v hv) ∈ A.lang := by
  constructor
  · intro hne
    obtain ⟨s, q, hs, hq, ⟨u, hru⟩, ⟨v, hv, hrv⟩⟩ := (nbw_nonempty_iff_lasso_graph A).mp hne
    have hvpos : 0 < v.length := List.length_pos_of_ne_nil hv
    let w := u ++ω omegaPow v hv
    let g : ℕ → ℕ := fun k => u.length + k * v.length
    have hg_mono : StrictMono g := fun a b hab =>
      Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hab hvpos) u.length
    have hseg : ∀ k, A.FinRun (sliceOmega (g k) (g (k + 1)) w) q q := by
      intro k
      have hsl : sliceOmega (g k) (g (k + 1)) w = v := by
        have h1 : sliceOmega (g k) (g (k + 1)) w =
            sliceOmega (k * v.length) ((k + 1) * v.length) (dropOmega u.length w) := by
          rw [sliceOmega_dropOmega]
        rw [h1, dropOmega_appendOmega, sliceOmega_omegaPow]
      rw [hsl]; exact hrv
    refine ⟨u, v, hv, A.accepts_of_slice_runs g hg_mono (fun _ => q) s hs ?_ hseg ?_⟩
    · simpa [g, w] using hru
    · intro N
      exact ⟨N, le_refl _, (hseg N).toFinRunHit_of_accept_start hq⟩
  · rintro ⟨u, v, hv, hw⟩
    exact ⟨u ++ω omegaPow v hv, hw⟩

/-- Computable emptiness decider for `NBW` over `[FinAlpha α]`: returns `true` iff `A.lang = ∅`. -/
def decideNBWEmpty {α : Type} [FinAlpha α] (A : NBW α) : Bool :=
  !((List.finRange A.states).any fun s =>
    A.start s &&
    (List.finRange A.states).any fun q =>
      A.accept q && nbwReachMat A s q && nbwReachPosMat A q q)

/-- Verified correctness of `decideNBWEmpty`: `decideNBWEmpty A = true ↔ A.lang = ∅`. -/
theorem decideNBWEmpty_iff {α : Type} [FinAlpha α] (A : NBW α) :
    decideNBWEmpty A = true ↔ A.lang = ∅ := by
  have hnonempty :
      ((List.finRange A.states).any fun s =>
        A.start s &&
        (List.finRange A.states).any fun q =>
          A.accept q && nbwReachMat A s q && nbwReachPosMat A q q) = true ↔ A.lang.Nonempty := by
    rw [nbw_nonempty_iff_lasso_graph]
    simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
      nbwReachMat_iff, nbwReachPosMat_iff]
    constructor
    · rintro ⟨s, hs, q, ⟨⟨hq, hr⟩, hp⟩⟩; exact ⟨s, q, hs, hq, hr, hp⟩
    · rintro ⟨s, q, hs, hq, hr, hp⟩; exact ⟨s, hs, q, ⟨⟨hq, hr⟩, hp⟩⟩
  unfold decideNBWEmpty
  rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hnonempty, Set.not_nonempty_iff_eq_empty]

/-- Computable language-inclusion decider for `NBW`s: checks `A.lang ⊆ B.lang` via emptiness of
`A ∩ Bᶜ`. -/
def decideNBWSubset {α : Type} [FinAlpha α] (A B : NBW α) : Bool :=
  decideNBWEmpty (nbwDiff A B)

/-- Verified correctness of `decideNBWSubset`: `decideNBWSubset A B = true ↔ A.lang ⊆ B.lang`. -/
theorem decideNBWSubset_iff {α : Type} [FinAlpha α] (A B : NBW α) :
    decideNBWSubset A B = true ↔ A.lang ⊆ B.lang := by
  unfold decideNBWSubset
  rw [decideNBWEmpty_iff, nbwDiff_lang, Set.sdiff_eq_empty]

/-- Computable language-equivalence decider for `NBW`s: checks `A.lang = B.lang`. -/
def decideNBWEquiv {α : Type} [FinAlpha α] (A B : NBW α) : Bool :=
  decideNBWSubset A B && decideNBWSubset B A

/-- Verified correctness of `decideNBWEquiv`: `decideNBWEquiv A B = true ↔ A.lang = B.lang`. -/
theorem decideNBWEquiv_iff {α : Type} [FinAlpha α] (A B : NBW α) :
    decideNBWEquiv A B = true ↔ A.lang = B.lang := by
  unfold decideNBWEquiv
  rw [Bool.and_eq_true, decideNBWSubset_iff, decideNBWSubset_iff, Set.Subset.antisymm_iff]

/-- **Flagship Theorem 1 (`buchi62_nbw_emptiness_and_lasso`):** Bundles the Lasso / Ultimately
Periodic Witness Theorem together with the verified computable deciders for `NBW` emptiness,
inclusion, and equivalence. -/
theorem buchi62_nbw_emptiness_and_lasso {α : Type} [FinAlpha α] (A B : NBW α) :
    (A.lang.Nonempty ↔ ∃ (u v : List α) (hv : v ≠ []), (u ++ω omegaPow v hv) ∈ A.lang) ∧
    (decideNBWEmpty A = true ↔ A.lang = ∅) ∧
    (decideNBWSubset A B = true ↔ A.lang ⊆ B.lang) ∧
    (decideNBWEquiv A B = true ↔ A.lang = B.lang) :=
  ⟨buchi62_nbw_lasso_witness A, decideNBWEmpty_iff A, decideNBWSubset_iff A B,
    decideNBWEquiv_iff A B⟩

/-! ## Section 2: Decidability of `S1S` (Monadic Second-Order Logic on `(ℕ, <)`) -/

/-- Concrete syntax of monadic second-order logic `S1S` over `(ℕ, <)` with `fo` free first-order
variables and `so` free monadic second-order (set) variables. -/
inductive S1SFormula : ℕ → ℕ → Type where
  -- First-order strict order atom `x < y`.
  | lt {fo so : ℕ} (x y : Fin fo) : S1SFormula fo so
  -- Monadic membership atom `x ∈ X`.
  | mem {fo so : ℕ} (x : Fin fo) (X : Fin so) : S1SFormula fo so
  -- Boolean negation `¬ φ`.
  | neg {fo so : ℕ} (φ : S1SFormula fo so) : S1SFormula fo so
  -- Boolean conjunction `φ ∧ ψ`.
  | and {fo so : ℕ} (φ ψ : S1SFormula fo so) : S1SFormula fo so
  -- First-order existential quantifier `∃ x : ℕ, φ`.
  | exFO {fo so : ℕ} (φ : S1SFormula (fo + 1) so) : S1SFormula fo so
  -- Second-order existential quantifier `∃ X ⊆ ℕ, φ`.
  | exSO {fo so : ℕ} (φ : S1SFormula fo (so + 1)) : S1SFormula fo so

/-- Derived disjunction `φ ∨ ψ := ¬ (¬ φ ∧ ¬ ψ)`. -/
def S1SFormula.or {fo so : ℕ} (φ ψ : S1SFormula fo so) : S1SFormula fo so :=
  .neg (.and (.neg φ) (.neg ψ))

/-- Derived implication `φ → ψ := ¬ (φ ∧ ¬ ψ)`. -/
def S1SFormula.imp {fo so : ℕ} (φ ψ : S1SFormula fo so) : S1SFormula fo so :=
  .neg (.and φ (.neg ψ))

/-- Derived first-order universal quantifier `∀ x, φ := ¬ ∃ x, ¬ φ`. -/
def S1SFormula.allFO {fo so : ℕ} (φ : S1SFormula (fo + 1) so) : S1SFormula fo so :=
  .neg (.exFO (.neg φ))

/-- Derived second-order universal quantifier `∀ X, φ := ¬ ∃ X, ¬ φ`. -/
def S1SFormula.allSO {fo so : ℕ} (φ : S1SFormula fo (so + 1)) : S1SFormula fo so :=
  .neg (.exSO (.neg φ))

/-- A closed `S1S` sentence has `0` free first-order and `0` free second-order variables. -/
abbrev S1SSentence := S1SFormula 0 0

/-- Standard semantics of `S1SFormula` in the structure `(ℕ, <)` under first-order assignment `ρ`
and monadic second-order assignment `σ`. -/
def S1SFormula.Holds : ∀ {fo so : ℕ},
    (Fin fo → ℕ) → (Fin so → Set ℕ) → S1SFormula fo so → Prop
  | _, _, ρ, _, .lt x y => ρ x < ρ y
  | _, _, ρ, σ, .mem x X => ρ x ∈ σ X
  | _, _, ρ, σ, .neg φ => ¬ φ.Holds ρ σ
  | _, _, ρ, σ, .and φ ψ => φ.Holds ρ σ ∧ ψ.Holds ρ σ
  | _, _, ρ, σ, .exFO φ => ∃ n : ℕ, φ.Holds (Fin.cons n ρ) σ
  | _, _, ρ, σ, .exSO φ => ∃ S : Set ℕ, φ.Holds ρ (Fin.cons S σ)

/-- Truth of a closed `S1S` sentence in `(ℕ, <)`. -/
def S1SSentence.Valid (φ : S1SSentence) : Prop :=
  φ.Holds Fin.elim0 Fin.elim0

/-- Multi-track symbol alphabet for `fo` first-order and `so` second-order variables. -/
abbrev Track (fo so : ℕ) := (Fin fo → Bool) × (Fin so → Bool)

/-- An `ω`-word over `Track fo so` is first-order valid if each first-order track has a unique
position set to `true`. -/
def ValidFOTrack {fo so : ℕ} (w : OmegaWord (Track fo so)) : Prop :=
  ∀ i : Fin fo, ∃! n : ℕ, (w n).1 i = true

/-- Encodes assignments `(ρ, σ)` as an `ω`-word over `Track fo so`. -/
noncomputable def encodeEnv {fo so : ℕ} (ρ : Fin fo → ℕ) (σ : Fin so → Set ℕ) :
    OmegaWord (Track fo so) :=
  fun n => (fun i => decide (ρ i = n), fun j => @decide (n ∈ σ j) (Classical.propDecidable _))

/-- Every encoded assignment satisfies `ValidFOTrack`. -/
theorem encodeEnv_validFO {fo so : ℕ} (ρ : Fin fo → ℕ) (σ : Fin so → Set ℕ) :
    ValidFOTrack (encodeEnv ρ σ) := by
  intro i
  refine ⟨ρ i, by simp [encodeEnv], fun n hn => ?_⟩
  have h : ρ i = n := by simpa [encodeEnv] using hn
  exact h.symm

/-- Every `ValidFOTrack` `ω`-word is the encoding `encodeEnv ρ σ` of some assignment `(ρ, σ)`. -/
theorem exists_encodeEnv_of_validFO {fo so : ℕ} {w : OmegaWord (Track fo so)}
    (hw : ValidFOTrack w) : ∃ (ρ : Fin fo → ℕ) (σ : Fin so → Set ℕ), encodeEnv ρ σ = w := by
  classical
  let ρ : Fin fo → ℕ := fun i => Classical.choose (hw i)
  have hρ : ∀ i, (w (ρ i)).1 i = true ∧ ∀ n, (w n).1 i = true → n = ρ i :=
    fun i => Classical.choose_spec (hw i)
  let σ : Fin so → Set ℕ := fun j => { n | (w n).2 j = true }
  refine ⟨ρ, σ, ?_⟩
  funext n
  apply Prod.ext
  · funext i
    apply Bool.eq_iff_iff.mpr
    simp only [encodeEnv, decide_eq_true_eq]
    constructor
    · rintro rfl; exact (hρ i).1
    · intro hwn; exact ((hρ i).2 n hwn).symm
  · funext j
    apply Bool.eq_iff_iff.mpr
    simp only [encodeEnv, decide_eq_true_eq]
    rfl

/-- Computable `FinAlpha`-based projection `NBW` along `f : α → β`, using `List.any` for fast
kernel reduction. -/
def nbwProjFinAlpha {α β : Type} [FinAlpha α] [DecidableEq β] (f : α → β) (A : NBW α) : NBW β where
  states := A.states
  start := A.start
  step := fun q b q' => FinAlpha.elems.any fun a => decide (f a = b) && A.step q a q'
  accept := A.accept

/-- Exact language of `nbwProjFinAlpha f A`. -/
theorem nbwProjFinAlpha_lang {α β : Type} [FinAlpha α] [DecidableEq β] (f : α → β) (A : NBW α)
    (w : OmegaWord β) :
    w ∈ (nbwProjFinAlpha f A).lang ↔ ∃ w' ∈ A.lang, (fun k => f (w' k)) = w := by
  constructor
  · rintro ⟨r, ⟨hstart, hstep⟩, hacc⟩
    have hex : ∀ k, ∃ a : α, f a = w k ∧ A.step (r k) a (r (k + 1)) = true := by
      intro k
      have hk := hstep k
      simp only [nbwProjFinAlpha, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hk
      obtain ⟨a, _, hf, hs⟩ := hk
      exact ⟨a, hf, hs⟩
    choose w' hw'f hw'step using hex
    refine ⟨w', ⟨r, ⟨hstart, hw'step⟩, hacc⟩, funext hw'f⟩
  · rintro ⟨w', ⟨r, ⟨hstart, hstep⟩, hacc⟩, rfl⟩
    refine ⟨r, ⟨hstart, fun k => ?_⟩, hacc⟩
    simp only [nbwProjFinAlpha, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨w' k, FinAlpha.complete (w' k), rfl, hstep k⟩

/-- 3-state `DBW` checking that first-order track `i` has `true` at exactly one position. -/
def singleFOValidDBW {fo so : ℕ} (i : Fin fo) : DBW (Track fo so) where
  states := 3
  nonempty := by omega
  start := ⟨0, by omega⟩
  step := fun s a =>
    if s.val = 0 then if a.1 i then ⟨1, by omega⟩ else ⟨0, by omega⟩
    else if s.val = 1 then if a.1 i then ⟨2, by omega⟩ else ⟨1, by omega⟩
    else ⟨2, by omega⟩
  accept := fun s => decide (s.val = 1)

/-- `singleFOValidDBW i` accepts `w` iff track `i` is `true` at a unique position. -/
theorem singleFOValidDBW_lang {fo so : ℕ} (i : Fin fo) (w : OmegaWord (Track fo so)) :
    w ∈ (singleFOValidDBW (so := so) i).lang ↔ ∃! n : ℕ, (w n).1 i = true := by
  set D := singleFOValidDBW (so := so) i
  have hstep2 : ∀ s a, s.val = 2 → (D.step s a).val = 2 := by
    intro s a hs; simp [D, singleFOValidDBW, hs]
  have hstep0f : ∀ s a, s.val = 0 → a.1 i = false → (D.step s a).val = 0 := by
    intro s a hs ha; simp [D, singleFOValidDBW, hs, ha]
  have hstep0t : ∀ s a, s.val = 0 → a.1 i = true → (D.step s a).val = 1 := by
    intro s a hs ha; simp [D, singleFOValidDBW, hs, ha]
  have hstep1f : ∀ s a, s.val = 1 → a.1 i = false → (D.step s a).val = 1 := by
    intro s a hs ha; simp [D, singleFOValidDBW, hs, ha]
  have hstep1t : ∀ s a, s.val = 1 → a.1 i = true → (D.step s a).val = 2 := by
    intro s a hs ha; simp [D, singleFOValidDBW, hs, ha]
  have hstay2 : ∀ k d, (D.run w k).val = 2 → (D.run w (k + d)).val = 2 := by
    intro k d hk
    induction d with
    | zero => exact hk
    | succ d ih => exact hstep2 (D.run w (k + d)) (w (k + d)) ih
  have hstay0 : ∀ k, (∀ t < k, (w t).1 i = false) → (D.run w k).val = 0 := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih => exact hstep0f _ _ (ih (fun t ht => hk t (by omega))) (hk k (Nat.lt_succ_self k))
  have hstay1 : ∀ k d, (D.run w k).val = 1 → (∀ t, k ≤ t → t < k + d → (w t).1 i = false) →
      (D.run w (k + d)).val = 1 := by
    intro k d hk hfalse
    induction d with
    | zero => exact hk
    | succ d ih =>
      exact hstep1f _ _ (ih (fun t h1 h2 => hfalse t h1 (by omega)))
        (hfalse (k + d) (Nat.le_add_right _ _) (by omega))
  constructor
  · intro hacc
    have hex : ∃ n, (w n).1 i = true := by
      by_contra hnone
      have hall : ∀ t, (w t).1 i = false := by
        intro t
        cases hb : (w t).1 i
        · rfl
        · exact False.elim (hnone ⟨t, hb⟩)
      obtain ⟨k, _, hka⟩ := hacc 0
      have h0 := hstay0 k (fun t _ => hall t)
      have h1 : (D.run w k).val = 1 := by simpa [D, singleFOValidDBW] using hka
      omega
    let n := @Nat.find (fun n => (w n).1 i = true) (Classical.decPred _) hex
    have hn : (w n).1 i = true := @Nat.find_spec (fun n => (w n).1 i = true) (Classical.decPred _) hex
    have hpre : ∀ t < n, (w t).1 i = false := by
      intro t ht
      cases hb : (w t).1 i
      · rfl
      · exact False.elim (@Nat.find_min (fun n => (w n).1 i = true) (Classical.decPred _) hex t ht hb)
    have hrun_n : (D.run w n).val = 0 := hstay0 n hpre
    have hrun_n1 : (D.run w (n + 1)).val = 1 := hstep0t _ _ hrun_n hn
    refine ⟨n, hn, fun m hm => ?_⟩
    by_contra hne
    have hgt : n < m := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hpre m hlt; rw [hm] at this; cases this
      · exact hgt
    have hex2 : ∃ d, (w (n + 1 + d)).1 i = true := by
      refine ⟨m - (n + 1), ?_⟩
      have heq : n + 1 + (m - (n + 1)) = m := by omega
      rwa [heq]
    let d := @Nat.find (fun d => (w (n + 1 + d)).1 i = true) (Classical.decPred _) hex2
    have hd : (w (n + 1 + d)).1 i = true :=
      @Nat.find_spec (fun d => (w (n + 1 + d)).1 i = true) (Classical.decPred _) hex2
    have hrun_d : (D.run w (n + 1 + d)).val = 1 := by
      apply hstay1 (n + 1) d hrun_n1
      intro t h1 h2
      cases hb : (w t).1 i
      · rfl
      · have hmin := @Nat.find_min (fun d => (w (n + 1 + d)).1 i = true) (Classical.decPred _) hex2
          (t - (n + 1)) (by omega)
        have hidx : n + 1 + (t - (n + 1)) = t := by omega
        rw [hidx] at hmin
        exact False.elim (hmin hb)
    have hrun_2 : (D.run w (n + 1 + d + 1)).val = 2 := hstep1t _ _ hrun_d hd
    obtain ⟨k, hk, hka⟩ := hacc (n + 1 + d + 1)
    have h2 := hstay2 (n + 1 + d + 1) (k - (n + 1 + d + 1)) hrun_2
    have hidx : n + 1 + d + 1 + (k - (n + 1 + d + 1)) = k := by omega
    rw [hidx] at h2
    have h1 : (D.run w k).val = 1 := by simpa [D, singleFOValidDBW] using hka
    omega
  · rintro ⟨n, hn, huniq⟩
    have hpre : ∀ t < n, (w t).1 i = false := by
      intro t ht
      cases hb : (w t).1 i
      · rfl
      · have := huniq t hb; omega
    have hpost : ∀ t, n + 1 ≤ t → (w t).1 i = false := by
      intro t ht
      cases hb : (w t).1 i
      · rfl
      · have := huniq t hb; omega
    have hrun_n : (D.run w n).val = 0 := hstay0 n hpre
    have hrun_n1 : (D.run w (n + 1)).val = 1 := hstep0t _ _ hrun_n hn
    intro N
    let k := max N (n + 1)
    refine ⟨k, le_max_left _ _, ?_⟩
    have h1 := hstay1 (n + 1) (k - (n + 1)) hrun_n1 (fun t h1 _ => hpost t h1)
    have hidx : n + 1 + (k - (n + 1)) = k := by
      have := le_max_right N (n + 1); omega
    rw [hidx] at h1
    change decide ((D.run w k).val = 1) = true
    simp [h1]

/-- `NBW` recognizing `ValidFOTrack` across all `fo` first-order tracks (avoiding extra product
blowup for `fo ≤ 1`). -/
def validFONBWList {fo so : ℕ} : List (Fin fo) → NBW (Track fo so)
  | [] => nbwUniv (Track fo so)
  | [i] => (singleFOValidDBW i).toNBW
  | i :: j :: rest => nbwInter (singleFOValidDBW i).toNBW (validFONBWList (j :: rest))

/-- `validFONBWList l` accepts `w` iff every track `i ∈ l` has a unique `true`. -/
theorem validFONBWList_lang {fo so : ℕ} (l : List (Fin fo)) (w : OmegaWord (Track fo so)) :
    w ∈ (validFONBWList (so := so) l).lang ↔ ∀ i ∈ l, ∃! n : ℕ, (w n).1 i = true := by
  match l with
  | [] => simp [validFONBWList]
  | [i] =>
    rw [validFONBWList, DBW.toNBW_lang, singleFOValidDBW_lang]
    simp
  | i :: j :: rest =>
    rw [validFONBWList, nbwInter_lang, Set.mem_inter_iff, DBW.toNBW_lang,
      singleFOValidDBW_lang, validFONBWList_lang (j :: rest) w]
    simp

/-- `NBW` recognizing `ValidFOTrack` across all `fo` first-order tracks. -/
def validFONBW (fo so : ℕ) : NBW (Track fo so) :=
  validFONBWList (List.finRange fo)

/-- `validFONBW fo so` accepts `w` iff `ValidFOTrack w`. -/
theorem validFONBW_lang (fo so : ℕ) (w : OmegaWord (Track fo so)) :
    w ∈ (validFONBW fo so).lang ↔ ValidFOTrack w := by
  unfold validFONBW
  rw [validFONBWList_lang]
  simp [ValidFOTrack]

/-- 3-state `DBW` checking that track `x` sees `true` strictly before track `y` sees `true`. -/
def rawLtDBW {fo so : ℕ} (x y : Fin fo) : DBW (Track fo so) where
  states := 3
  nonempty := by omega
  start := ⟨0, by omega⟩
  step := fun s a =>
    if s.val = 0 then
      if a.1 y then ⟨2, by omega⟩
      else if a.1 x then ⟨1, by omega⟩
      else ⟨0, by omega⟩
    else s
  accept := fun s => decide (s.val = 1)

/-- On an encoded assignment `encodeEnv ρ σ`, `rawLtDBW x y` accepts iff `ρ x < ρ y`. -/
theorem rawLtDBW_encodeEnv {fo so : ℕ} (x y : Fin fo) (ρ : Fin fo → ℕ) (σ : Fin so → Set ℕ) :
    encodeEnv ρ σ ∈ (rawLtDBW (so := so) x y).lang ↔ ρ x < ρ y := by
  set D := rawLtDBW (so := so) x y
  set w := encodeEnv ρ σ
  have hstep1 : ∀ s a, s.val = 1 → (D.step s a).val = 1 := by
    intro s a hs; simp [D, rawLtDBW, hs]
  have hstep2 : ∀ s a, s.val = 2 → (D.step s a).val = 2 := by
    intro s a hs; simp [D, rawLtDBW, hs]
  have hstep00 : ∀ s a, s.val = 0 → a.1 x = false → a.1 y = false → (D.step s a).val = 0 := by
    intro s a hs hx hy; simp [D, rawLtDBW, hs, hx, hy]
  have hstep01 : ∀ s a, s.val = 0 → a.1 x = true → a.1 y = false → (D.step s a).val = 1 := by
    intro s a hs hx hy; simp [D, rawLtDBW, hs, hx, hy]
  have hstep02 : ∀ s a, s.val = 0 → a.1 y = true → (D.step s a).val = 2 := by
    intro s a hs hy; simp [D, rawLtDBW, hs, hy]
  have hstay1 : ∀ k d, (D.run w k).val = 1 → (D.run w (k + d)).val = 1 := by
    intro k d hk
    induction d with
    | zero => exact hk
    | succ d ih => exact hstep1 _ _ ih
  have hstay2 : ∀ k d, (D.run w k).val = 2 → (D.run w (k + d)).val = 2 := by
    intro k d hk
    induction d with
    | zero => exact hk
    | succ d ih => exact hstep2 _ _ ih
  have hstay0 : ∀ k, k ≤ ρ x → k ≤ ρ y → (D.run w k).val = 0 := by
    intro k hx hy
    induction k with
    | zero => rfl
    | succ k ih =>
      have h0 := ih (by omega) (by omega)
      have hnx : (w k).1 x = false := by simp [w, encodeEnv]; omega
      have hny : (w k).1 y = false := by simp [w, encodeEnv]; omega
      exact hstep00 _ _ h0 hnx hny
  constructor
  · intro hacc
    by_contra hnot
    have hle : ρ y ≤ ρ x := by omega
    have h0 := hstay0 (ρ y) hle (le_refl _)
    have hwy : (w (ρ y)).1 y = true := by simp [w, encodeEnv]
    have h2 : (D.run w (ρ y + 1)).val = 2 := hstep02 _ _ h0 hwy
    obtain ⟨k, hk, hka⟩ := hacc (ρ y + 1)
    have hk2 := hstay2 (ρ y + 1) (k - (ρ y + 1)) h2
    have hidx : ρ y + 1 + (k - (ρ y + 1)) = k := by omega
    rw [hidx] at hk2
    have hk1 : (D.run w k).val = 1 := by simpa [D, rawLtDBW] using hka
    omega
  · intro hlt
    have h0 := hstay0 (ρ x) (le_refl _) (Nat.le_of_lt hlt)
    have hwx : (w (ρ x)).1 x = true := by simp [w, encodeEnv]
    have hwy : (w (ρ x)).1 y = false := by simp [w, encodeEnv]; omega
    have h1 : (D.run w (ρ x + 1)).val = 1 := hstep01 _ _ h0 hwx hwy
    intro N
    let k := max N (ρ x + 1)
    refine ⟨k, le_max_left _ _, ?_⟩
    have hk1 := hstay1 (ρ x + 1) (k - (ρ x + 1)) h1
    have hidx : ρ x + 1 + (k - (ρ x + 1)) = k := by
      have := le_max_right N (ρ x + 1); omega
    rw [hidx] at hk1
    change decide ((D.run w k).val = 1) = true
    simp [hk1]

/-- 2-state `DBW` checking that whenever first-order track `x` is `true`, second-order track `X`
is also `true`. -/
def rawMemDBW {fo so : ℕ} (x : Fin fo) (X : Fin so) : DBW (Track fo so) where
  states := 2
  nonempty := by omega
  start := ⟨0, by omega⟩
  step := fun s a =>
    if s.val = 0 then
      if a.1 x && !(a.2 X) then ⟨1, by omega⟩ else ⟨0, by omega⟩
    else ⟨1, by omega⟩
  accept := fun s => decide (s.val = 0)

/-- On an encoded assignment `encodeEnv ρ σ`, `rawMemDBW x X` accepts iff `ρ x ∈ σ X`. -/
theorem rawMemDBW_encodeEnv {fo so : ℕ} (x : Fin fo) (X : Fin so)
    (ρ : Fin fo → ℕ) (σ : Fin so → Set ℕ) :
    encodeEnv ρ σ ∈ (rawMemDBW x X).lang ↔ ρ x ∈ σ X := by
  set D := rawMemDBW x X
  set w := encodeEnv ρ σ
  have hstep1 : ∀ s a, s.val = 1 → (D.step s a).val = 1 := by
    intro s a hs; simp [D, rawMemDBW, hs]
  have hstep0ok : ∀ s a, s.val = 0 → (a.1 x = true → a.2 X = true) → (D.step s a).val = 0 := by
    intro s a hs ha
    cases hx : a.1 x
    · simp [D, rawMemDBW, hs, hx]
    · simp [D, rawMemDBW, hs, hx, ha hx]
  have hstep0bad : ∀ s a, s.val = 0 → a.1 x = true → a.2 X = false → (D.step s a).val = 1 := by
    intro s a hs hx hX; simp [D, rawMemDBW, hs, hx, hX]
  have hstay1 : ∀ k d, (D.run w k).val = 1 → (D.run w (k + d)).val = 1 := by
    intro k d hk
    induction d with
    | zero => exact hk
    | succ d ih => exact hstep1 _ _ ih
  have hstay0 : ∀ k, (∀ t < k, (w t).1 x = true → (w t).2 X = true) → (D.run w k).val = 0 := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih => exact hstep0ok _ _ (ih (fun t ht => hk t (by omega))) (hk k (Nat.lt_succ_self k))
  constructor
  · intro hacc
    by_contra hnot
    have h0 : (D.run w (ρ x)).val = 0 := by
      apply hstay0 (ρ x)
      intro t ht hwx
      simp only [w, encodeEnv, decide_eq_true_eq] at hwx
      omega
    have hwx : (w (ρ x)).1 x = true := by simp [w, encodeEnv]
    have hwX : (w (ρ x)).2 X = false := by
      simp [w, encodeEnv, hnot]
    have h1 : (D.run w (ρ x + 1)).val = 1 := hstep0bad _ _ h0 hwx hwX
    obtain ⟨k, hk, hka⟩ := hacc (ρ x + 1)
    have hk1 := hstay1 (ρ x + 1) (k - (ρ x + 1)) h1
    have hidx : ρ x + 1 + (k - (ρ x + 1)) = k := by omega
    rw [hidx] at hk1
    have hk0 : (D.run w k).val = 0 := by simpa [D, rawMemDBW] using hka
    omega
  · intro hmem N
    refine ⟨N, le_refl _, ?_⟩
    have h0 : (D.run w N).val = 0 := by
      apply hstay0 N
      intro t _ hwx
      simp only [w, encodeEnv, decide_eq_true_eq] at hwx
      subst hwx
      simp [w, encodeEnv, hmem]
    change decide ((D.run w N).val = 0) = true
    simp [h0]

/-- Projection map dropping the `0`-th first-order track. -/
def dropFOTrack {fo so : ℕ} (t : Track (fo + 1) so) : Track fo so :=
  (Fin.tail t.1, t.2)

/-- Projection map dropping the `0`-th second-order track. -/
def dropSOTrack {fo so : ℕ} (t : Track fo (so + 1)) : Track fo so :=
  (t.1, Fin.tail t.2)

/-- Dropping track `0` from `encodeEnv (Fin.cons n ρ) σ` recovers `encodeEnv ρ σ`. -/
theorem dropFOTrack_encodeEnv {fo so : ℕ} (n : ℕ) (ρ : Fin fo → ℕ) (σ : Fin so → Set ℕ) :
    (fun k => dropFOTrack (encodeEnv (Fin.cons n ρ) σ k)) = encodeEnv ρ σ := by
  funext k
  apply Prod.ext
  · funext i; simp [dropFOTrack, encodeEnv, Fin.tail]
  · rfl

/-- Dropping track `0` from `encodeEnv ρ (Fin.cons S σ)` recovers `encodeEnv ρ σ`. -/
theorem dropSOTrack_encodeEnv {fo so : ℕ} (ρ : Fin fo → ℕ) (S : Set ℕ) (σ : Fin so → Set ℕ) :
    (fun k => dropSOTrack (encodeEnv ρ (Fin.cons S σ) k)) = encodeEnv ρ σ := by
  funext k
  apply Prod.ext
  · rfl
  · funext j; simp [dropSOTrack, encodeEnv, Fin.tail]

/-- **Inductive `S1S`-to-`NBW` Compiler (`s1sToNBW`):** Compiles every `S1S` formula `φ` into a
concrete computable `NBW` over `Track fo so` using `nbwInter`, `nbwComplement`, and
`nbwProjFinAlpha`. -/
def s1sToNBW : ∀ {fo so : ℕ}, S1SFormula fo so → NBW (Track fo so)
  | fo, so, .lt x y => nbwInter (validFONBW fo so) (rawLtDBW x y).toNBW
  | fo, so, .mem x X => nbwInter (validFONBW fo so) (rawMemDBW x X).toNBW
  | fo, so, .neg φ => nbwInter (validFONBW fo so) (nbwComplement (s1sToNBW φ))
  | _, _, .and φ ψ => nbwInter (s1sToNBW φ) (s1sToNBW ψ)
  | _, _, .exFO φ => nbwProjFinAlpha dropFOTrack (s1sToNBW φ)
  | _, _, .exSO φ => nbwProjFinAlpha dropSOTrack (s1sToNBW φ)

/-- Every `ω`-word accepted by `s1sToNBW φ` satisfies `ValidFOTrack`. -/
theorem s1sToNBW_validFO : ∀ {fo so : ℕ} (φ : S1SFormula fo so) {w : OmegaWord (Track fo so)},
    w ∈ (s1sToNBW φ).lang → ValidFOTrack w
  | fo, so, .lt _ _, w, hw => by
    simp only [s1sToNBW, nbwInter_lang, Set.mem_inter_iff, validFONBW_lang] at hw
    exact hw.1
  | fo, so, .mem _ _, w, hw => by
    simp only [s1sToNBW, nbwInter_lang, Set.mem_inter_iff, validFONBW_lang] at hw
    exact hw.1
  | fo, so, .neg _, w, hw => by
    simp only [s1sToNBW, nbwInter_lang, Set.mem_inter_iff, validFONBW_lang] at hw
    exact hw.1
  | _, _, .and φ _, w, hw => by
    simp only [s1sToNBW, nbwInter_lang, Set.mem_inter_iff] at hw
    exact s1sToNBW_validFO φ hw.1
  | _, _, .exFO φ, w, hw => by
    rw [s1sToNBW, nbwProjFinAlpha_lang] at hw
    obtain ⟨w', hw', rfl⟩ := hw
    have hv := s1sToNBW_validFO φ hw'
    intro i
    exact hv i.succ
  | _, _, .exSO φ, w, hw => by
    rw [s1sToNBW, nbwProjFinAlpha_lang] at hw
    obtain ⟨w', hw', rfl⟩ := hw
    have hv := s1sToNBW_validFO φ hw'
    intro i
    exact hv i

/-- **Soundness & Completeness of `s1sToNBW` (`s1sToNBW_accepts_iff`):** For every `S1S` formula
`φ` and assignment `(ρ, σ)`, `s1sToNBW φ` accepts `encodeEnv ρ σ` iff `φ.Holds ρ σ`. -/
theorem s1sToNBW_accepts_iff : ∀ {fo so : ℕ} (φ : S1SFormula fo so)
    (ρ : Fin fo → ℕ) (σ : Fin so → Set ℕ),
    (s1sToNBW φ).Accepts (encodeEnv ρ σ) ↔ φ.Holds ρ σ
  | fo, so, .lt x y, ρ, σ => by
    change encodeEnv ρ σ ∈ (nbwInter (validFONBW fo so) (rawLtDBW x y).toNBW).lang ↔ ρ x < ρ y
    rw [nbwInter_lang, Set.mem_inter_iff, validFONBW_lang, DBW.toNBW_lang, rawLtDBW_encodeEnv]
    exact and_iff_right (encodeEnv_validFO ρ σ)
  | fo, so, .mem x X, ρ, σ => by
    change encodeEnv ρ σ ∈ (nbwInter (validFONBW fo so) (rawMemDBW x X).toNBW).lang ↔ ρ x ∈ σ X
    rw [nbwInter_lang, Set.mem_inter_iff, validFONBW_lang, DBW.toNBW_lang, rawMemDBW_encodeEnv]
    exact and_iff_right (encodeEnv_validFO ρ σ)
  | fo, so, .neg φ, ρ, σ => by
    change encodeEnv ρ σ ∈ (nbwInter (validFONBW fo so) (nbwComplement (s1sToNBW φ))).lang ↔
      ¬ φ.Holds ρ σ
    rw [nbwInter_lang, Set.mem_inter_iff, validFONBW_lang, nbwComplement_lang, Set.mem_compl_iff]
    rw [and_iff_right (encodeEnv_validFO ρ σ)]
    exact not_congr (s1sToNBW_accepts_iff φ ρ σ)
  | _, _, .and φ ψ, ρ, σ => by
    change encodeEnv ρ σ ∈ (nbwInter (s1sToNBW φ) (s1sToNBW ψ)).lang ↔
      φ.Holds ρ σ ∧ ψ.Holds ρ σ
    rw [nbwInter_lang, Set.mem_inter_iff]
    exact and_congr (s1sToNBW_accepts_iff φ ρ σ) (s1sToNBW_accepts_iff ψ ρ σ)
  | fo, so, .exFO φ, ρ, σ => by
    change encodeEnv ρ σ ∈ (nbwProjFinAlpha dropFOTrack (s1sToNBW φ)).lang ↔
      ∃ n : ℕ, φ.Holds (Fin.cons n ρ) σ
    rw [nbwProjFinAlpha_lang]
    constructor
    · rintro ⟨w', hw', hproj⟩
      have hvalid := s1sToNBW_validFO φ hw'
      obtain ⟨ρ', σ', hEq⟩ := exists_encodeEnv_of_validFO hvalid
      have hρ_tail : Fin.tail ρ' = ρ := by
        funext i
        have hAt := congrFun hproj (ρ i)
        have h1 : (dropFOTrack (w' (ρ i))).1 i = true := by
          rw [hAt]; simp [encodeEnv]
        rw [← hEq] at h1
        simpa [dropFOTrack, encodeEnv, Fin.tail] using h1
      have hσ_eq : σ' = σ := by
        funext j
        ext k
        have hAt := congrFun hproj k
        have h2 := congrFun (congrArg Prod.snd hAt) j
        rw [← hEq] at h2
        change (encodeEnv ρ' σ' k).2 j = (encodeEnv ρ σ k).2 j at h2
        have hiff := Bool.eq_iff_iff.mp h2
        simpa [encodeEnv] using hiff
      have hρ_eq : ρ' = Fin.cons (ρ' 0) ρ := by
        rw [← hρ_tail, Fin.cons_self_tail]
      refine ⟨ρ' 0, (s1sToNBW_accepts_iff φ (Fin.cons (ρ' 0) ρ) σ).mp ?_⟩
      rwa [← hρ_eq, ← hσ_eq, hEq]
    · rintro ⟨n, hn⟩
      refine ⟨encodeEnv (Fin.cons n ρ) σ, (s1sToNBW_accepts_iff φ (Fin.cons n ρ) σ).mpr hn,
        dropFOTrack_encodeEnv n ρ σ⟩
  | fo, so, .exSO φ, ρ, σ => by
    change encodeEnv ρ σ ∈ (nbwProjFinAlpha dropSOTrack (s1sToNBW φ)).lang ↔
      ∃ S : Set ℕ, φ.Holds ρ (Fin.cons S σ)
    rw [nbwProjFinAlpha_lang]
    constructor
    · rintro ⟨w', hw', hproj⟩
      let S : Set ℕ := { k | (w' k).2 0 = true }
      have hEq : encodeEnv ρ (Fin.cons S σ) = w' := by
        funext k
        have hAt := congrFun hproj k
        apply Prod.ext
        · have h1 := congrArg Prod.fst hAt
          exact h1.symm
        · funext j
          refine Fin.cases ?_ ?_ j
          · apply Bool.eq_iff_iff.mpr
            simp [encodeEnv, S]
          · intro j'
            have h2 := congrFun (congrArg Prod.snd hAt) j'
            change (encodeEnv ρ σ k).2 j' = (w' k).2 j'.succ
            exact h2.symm
      refine ⟨S, (s1sToNBW_accepts_iff φ ρ (Fin.cons S σ)).mp ?_⟩
      rwa [hEq]
    · rintro ⟨S, hS⟩
      refine ⟨encodeEnv ρ (Fin.cons S σ), (s1sToNBW_accepts_iff φ ρ (Fin.cons S σ)).mpr hS,
        dropSOTrack_encodeEnv ρ S σ⟩

/-- **Computable `S1S` Decision Procedure (`decideS1S`):** Decides any closed `S1S` sentence `φ` by
compiling `φ` to an `NBW` over the singleton alphabet `Track 0 0` and testing non-emptiness. -/
def decideS1S (φ : S1SSentence) : Bool :=
  !(decideNBWEmpty (s1sToNBW φ))

/-- **Verified Correctness of `decideS1S` (`decideS1S_iff`):** `decideS1S φ = true ↔ φ.Valid`. -/
theorem decideS1S_iff (φ : S1SSentence) : decideS1S φ = true ↔ φ.Valid := by
  unfold decideS1S S1SSentence.Valid
  rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, decideNBWEmpty_iff]
  change (s1sToNBW φ).lang ≠ ∅ ↔ φ.Holds Fin.elim0 Fin.elim0
  rw [← Set.nonempty_iff_ne_empty, ← s1sToNBW_accepts_iff φ Fin.elim0 Fin.elim0]
  constructor
  · rintro ⟨w, hw⟩
    have heq : w = encodeEnv Fin.elim0 Fin.elim0 := by
      funext n
      apply Prod.ext <;> (funext i; exact Fin.elim0 i)
    rwa [← heq]
  · intro h
    exact ⟨encodeEnv Fin.elim0 Fin.elim0, h⟩

/-- **Flagship Theorem 2 (`buchi62_s1s_decidable`):** Truth of closed `S1S` sentences in `(ℕ, <)`
is decidable via the computable Büchi-automaton compiler `decideS1S`. -/
theorem buchi62_s1s_decidable :
    ∀ φ : S1SSentence, (decideS1S φ = true ↔ φ.Valid) :=
  decideS1S_iff

/-- Computable `DecidablePred` instance for `S1SSentence.Valid`. -/
instance instDecidableS1SValid : DecidablePred S1SSentence.Valid := fun φ =>
  if h : decideS1S φ = true then isTrue ((decideS1S_iff φ).mp h)
  else isFalse (fun hv => h ((decideS1S_iff φ).mpr hv))

/-! ## Section 3: Strict Separation `DBW ⊊ NBW` & Non-Periodic Separation -/

/-- The classic `ω`-language `L_finA := (0 + 1)* 1^ω` of infinite bitstreams that are eventually
always `true`. -/
def L_finA : OmegaLang Bool :=
  { w | ∃ N : ℕ, ∀ n ≥ N, w n = true }

/-- Explicit 2-state `NBW` recognizing `L_finA`: state `0` loops freely and nondeterministically
guesses when to transition to accepting state `1`, which accepts only `true`. -/
def eventuallyTrueNBW : NBW Bool where
  states := 2
  start := fun q => decide (q.val = 0)
  step := fun q b q' =>
    if q.val = 0 then
      if q'.val = 0 then true else b
    else
      if q'.val = 1 then b else false
  accept := fun q => decide (q.val = 1)

/-- Dual 2-state `NBW` recognizing eventually-always-`false` bitstreams, used for disjointness
witnesses. -/
def eventuallyFalseNBW : NBW Bool where
  states := 2
  start := fun q => decide (q.val = 0)
  step := fun q b q' =>
    if q.val = 0 then
      if q'.val = 0 then true else !b
    else
      if q'.val = 1 then !b else false
  accept := fun q => decide (q.val = 1)

/-- `eventuallyTrueNBW` recognizes exactly `L_finA`. -/
theorem eventuallyTrueNBW_lang : eventuallyTrueNBW.lang = L_finA := by
  ext w
  simp only [NBW.mem_lang, L_finA, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨r, ⟨_, hstep⟩, hacc⟩
    obtain ⟨N, _, hNacc⟩ := hacc 0
    have hN1 : (r N).val = 1 := by simpa [eventuallyTrueNBW] using hNacc
    have hstay : ∀ d, (r (N + d)).val = 1 ∧ w (N + d) = true := by
      intro d
      have hstep_from1 : ∀ k, (r k).val = 1 → (r (k + 1)).val = 1 ∧ w k = true := by
        intro k hk1
        have hs := hstep k
        simp only [eventuallyTrueNBW, hk1, Nat.one_ne_zero, ↓reduceIte] at hs
        by_cases hnext : (r (k + 1)).val = 1
        · exact ⟨hnext, by simpa [hnext] using hs⟩
        · simp [hnext] at hs
      induction d with
      | zero => exact ⟨hN1, (hstep_from1 N hN1).2⟩
      | succ d ih =>
        have h1 : (r (N + d + 1)).val = 1 := (hstep_from1 (N + d) ih.1).1
        have h1' : (r (N + (d + 1))).val = 1 := by
          have : N + d + 1 = N + (d + 1) := by omega
          rwa [← this]
        exact ⟨h1', (hstep_from1 (N + (d + 1)) h1').2⟩
    refine ⟨N, fun n hn => ?_⟩
    have := (hstay (n - N)).2
    have hidx : N + (n - N) = n := by omega
    rwa [hidx] at this
  · rintro ⟨N, hN⟩
    let r : ℕ → Fin 2 := fun k => if k < N + 1 then ⟨0, by omega⟩ else ⟨1, by omega⟩
    refine ⟨r, ⟨?_, ?_⟩, ?_⟩
    · simp [eventuallyTrueNBW, r]
    · intro k
      by_cases hk : k < N + 1
      · by_cases hk1 : k + 1 < N + 1
        · simp [eventuallyTrueNBW, r, hk, hk1]
        · have hkeq : k = N := by omega
          simp [eventuallyTrueNBW, r, hk, hk1]
          exact hN k (by omega)
      · have hk1 : ¬ k + 1 < N + 1 := by omega
        simp [eventuallyTrueNBW, r, hk, hk1]
        exact hN k (by omega)
    · intro M
      refine ⟨max M (N + 1), le_max_left _ _, ?_⟩
      have hnot : ¬ max M (N + 1) < N + 1 := by have := le_max_right M (N + 1); omega
      simp [eventuallyTrueNBW, r, hnot]

/-- Two `ω`-words agreeing on all indices `< n` produce the same `DBW` state at step `n`. -/
private theorem dbw_run_eq_of_prefix {α : Type} (D : DBW α) {w₁ w₂ : OmegaWord α}
    (n : ℕ) (h : ∀ i < n, w₁ i = w₂ i) : D.run w₁ n = D.run w₂ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hprev := ih (fun i hi => h i (by omega))
    have hcur := h n (Nat.lt_succ_self n)
    simp only [DBW.run, hprev, hcur]

-- Adversarial step for the `DBW ⊊ NBW` separation: given a finite prefix `u` and a `DBW` `D`
-- accepting `L_finA`, extends `u` by `m ≥ 1` `true`s (reaching an accepting state at
-- `u.length + m`) followed by a `false`.
private noncomputable def dbwPumpStep (D : DBW Bool) (hL : D.lang = L_finA) (u : List Bool) :
    List Bool :=
  let w := u ++ω (fun _ => true)
  have hw : w ∈ D.lang := by
    rw [hL]
    refine ⟨u.length, fun n hn => ?_⟩
    exact appendOmega_of_ge u (fun _ => true) hn
  let t := @Nat.find (fun t => u.length < t ∧ D.accept (D.run w t) = true) (Classical.decPred _)
    (by
      obtain ⟨t, ht, hta⟩ := hw (u.length + 1)
      exact ⟨t, by omega, hta⟩)
  u ++ List.replicate (t - u.length) true ++ [false]

-- Iterated adversarial prefix chain `u₀ ≺ u₁ ≺ u₂ ≺ ⋯`.
private noncomputable def dbwPumpChain (D : DBW Bool) (hL : D.lang = L_finA) : ℕ → List Bool
  | 0 => []
  | k + 1 => dbwPumpStep D hL (dbwPumpChain D hL k)

/-- **Sharpness 1 (`not_dbw_eventuallyTrue`):** No deterministic Büchi automaton recognizes
`L_finA = (0 + 1)* 1^ω`. -/
theorem not_dbw_eventuallyTrue : ¬ IsDBWRecognizable L_finA := by
  rintro ⟨D, hL⟩
  let u := dbwPumpChain D hL
  have hstep_prop : ∀ k,
      ∃ m ≥ 1,
        u (k + 1) = u k ++ List.replicate m true ++ [false] ∧
        D.accept (D.run (u k ++ω (fun _ => true)) ((u k).length + m)) = true := by
    intro k
    dsimp only [u, dbwPumpChain, dbwPumpStep]
    set w := dbwPumpChain D hL k ++ω (fun _ => true)
    have hex : ∃ t, (dbwPumpChain D hL k).length < t ∧ D.accept (D.run w t) = true := by
      have hw : w ∈ D.lang := by
        rw [hL]; exact ⟨(dbwPumpChain D hL k).length, fun n hn => appendOmega_of_ge _ _ hn⟩
      obtain ⟨t, ht, hta⟩ := hw ((dbwPumpChain D hL k).length + 1)
      exact ⟨t, by omega, hta⟩
    let t := @Nat.find (fun t => (dbwPumpChain D hL k).length < t ∧ D.accept (D.run w t) = true)
      (Classical.decPred _) hex
    have ht_spec : (dbwPumpChain D hL k).length < t ∧ D.accept (D.run w t) = true :=
      @Nat.find_spec (fun t => (dbwPumpChain D hL k).length < t ∧ D.accept (D.run w t) = true)
        (Classical.decPred _) hex
    refine ⟨t - (dbwPumpChain D hL k).length, by omega, rfl, ?_⟩
    have hadd : (dbwPumpChain D hL k).length + (t - (dbwPumpChain D hL k).length) = t := by omega
    rw [hadd]
    exact ht_spec.2
  have hlen_lt : ∀ k, (u k).length < (u (k + 1)).length := by
    intro k
    obtain ⟨m, _, heq, _⟩ := hstep_prop k
    rw [heq]; simp
  have hlen_mono : ∀ {a b}, a ≤ b → (u a).length ≤ (u b).length := by
    intro a b hab
    induction hab with
    | refl => exact le_refl _
    | step _ ih => exact le_trans ih (Nat.le_of_lt (hlen_lt _))
  have hlen_ge : ∀ k, k ≤ (u k).length := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => have := hlen_lt k; omega
  have hpref_step : ∀ k i (hi : i < (u k).length),
      (u (k + 1))[i]'(lt_trans hi (hlen_lt k)) = (u k)[i] := by
    intro k i hi
    obtain ⟨m, _, heq, _⟩ := hstep_prop k
    have h1 : i < (u k ++ List.replicate m true).length := by simp; omega
    simp only [heq, List.getElem_append_left h1, List.getElem_append_left hi]
  have hpref : ∀ a b (hab : a ≤ b) i (hi : i < (u a).length),
      (u b)[i]'(lt_of_lt_of_le hi (hlen_mono hab)) = (u a)[i] := by
    intro a b hab
    induction hab with
    | refl => intro i hi; rfl
    | step hle ih =>
      intro i hi
      rename_i b
      have hi_b : i < (u b).length := lt_of_lt_of_le hi (hlen_mono hle)
      rw [hpref_step b i hi_b, ih i hi]
  -- Define the adversarial limit `ω`-word `w_bad`.
  let w_bad : OmegaWord Bool := fun i => (u (i + 1))[i]'(by have := hlen_ge (i + 1); omega)
  have hw_agree : ∀ k i (hi : i < (u k).length), w_bad i = (u k)[i] := by
    intro k i hi
    by_cases hle : i + 1 ≤ k
    · exact (hpref (i + 1) k hle i (by have := hlen_ge (i + 1); omega)).symm
    · have hk_le : k ≤ i + 1 := by omega
      exact hpref k (i + 1) hk_le i hi
  -- Show `w_bad ∈ D.lang`: at each step `k`, `w_bad` hits an accepting state at `(u k).length + m`.
  have hw_acc : w_bad ∈ D.lang := by
    intro N
    obtain ⟨m, hm, heq, hacc_k⟩ := hstep_prop N
    let pos := (u N).length + m
    have hpos_ge : N ≤ pos := by have := hlen_ge N; omega
    have hpos_lt : pos < (u (N + 1)).length := by rw [heq]; simp; omega
    refine ⟨pos, hpos_ge, ?_⟩
    have hrun_eq : D.run w_bad pos = D.run (u N ++ω (fun _ => true)) pos := by
      apply dbw_run_eq_of_prefix
      intro i hi
      rw [hw_agree (N + 1) i (lt_trans hi hpos_lt)]
      by_cases hiN : i < (u N).length
      · have h1 : i < (u N ++ List.replicate m true).length := by simp; omega
        rw [appendOmega_of_lt (u N) _ hiN]
        simp only [heq, List.getElem_append_left h1, List.getElem_append_left hiN]
      · have h1 : i < (u N ++ List.replicate m true).length := by simp; omega
        rw [appendOmega_of_ge (u N) _ (by omega)]
        simp only [heq, List.getElem_append_left h1, List.getElem_append_right (by omega : (u N).length ≤ i),
          List.getElem_replicate]
    dsimp only
    rw [hrun_eq]
    exact hacc_k
  -- Yet `w_bad` contains infinitely many `false` bits, contradicting `w_bad ∈ L_finA`!
  rw [hL] at hw_acc
  obtain ⟨N, hN⟩ := hw_acc
  obtain ⟨m, hm, heq, _⟩ := hstep_prop N
  let pos := (u N).length + m
  have hpos_ge : N ≤ pos := by have := hlen_ge N; omega
  have hpos_lt : pos < (u (N + 1)).length := by rw [heq]; simp; omega
  have hfalse : w_bad pos = false := by
    rw [hw_agree (N + 1) pos hpos_lt]
    have hlen_left : (u N ++ List.replicate m true).length = pos := by simp [pos]
    simp only [heq]
    rw [List.getElem_append_right (by omega)]
    simp [hlen_left]
  have htrue := hN pos hpos_ge
  rw [hfalse] at htrue
  cases htrue

/-- **Flagship Theorem 3 (`buchi62_dbw_strictly_weaker_than_nbw`):** Every `DBW`-recognizable
`ω`-language is `NBW`-recognizable, and the inclusion is strict (`DBW ⊊ NBW`), witnessed by
`L_finA = (0 + 1)* 1^ω`. -/
theorem buchi62_dbw_strictly_weaker_than_nbw :
    (∀ L : OmegaLang Bool, IsDBWRecognizable L → IsNBWRecognizable L) ∧
    (∃ L : OmegaLang Bool, IsNBWRecognizable L ∧ ¬ IsDBWRecognizable L) :=
  ⟨fun _ h => h.toNBW, ⟨L_finA, ⟨eventuallyTrueNBW, eventuallyTrueNBW_lang⟩, not_dbw_eventuallyTrue⟩⟩

/-- Characteristic `ω`-word of perfect squares: `squaresWord n = true ↔ ∃ k ≤ n, k * k = n`. -/
def squaresWord : OmegaWord Bool :=
  fun n => decide (∃ k ≤ n, k * k = n)

/-- `squaresWord (k * k) = true` for every `k : ℕ`. -/
theorem squaresWord_sq (k : ℕ) : squaresWord (k * k) = true := by
  simp only [squaresWord, decide_eq_true_eq]
  exact ⟨k, Nat.le_mul_self k, rfl⟩

/-- **Sharpness 2 (`not_nbw_singleton_squares`):** The non-empty singleton language
`{ squaresWord }` contains no ultimately periodic word and is therefore not `NBW`-recognizable. -/
theorem not_nbw_singleton_squares : ¬ IsNBWRecognizable ({ squaresWord } : OmegaLang Bool) := by
  rintro ⟨A, hA⟩
  have hne : A.lang.Nonempty := by rw [hA]; exact ⟨squaresWord, rfl⟩
  obtain ⟨u, v, hv, hw⟩ := (buchi62_nbw_lasso_witness A).mp hne
  rw [hA] at hw
  have heq : squaresWord = u ++ω omegaPow v hv := hw.symm
  let p := v.length
  have hp : 0 < p := List.length_pos_of_ne_nil hv
  let k := u.length + p + 1
  have hkk_ge : u.length ≤ k * k := by
    have h1 : k ≤ k * k := Nat.le_mul_self k
    omega
  have hper : squaresWord (k * k + p) = squaresWord (k * k) := by
    rw [heq, appendOmega_of_ge u _ (by omega), appendOmega_of_ge u _ hkk_ge]
    have hsub : k * k + p - u.length = (k * k - u.length) + v.length := by omega
    rw [hsub, omegaPow_shift]
  rw [squaresWord_sq k] at hper
  simp only [squaresWord, decide_eq_true_eq] at hper
  obtain ⟨m, _, hm⟩ := hper
  have hlt : k < m := by
    by_contra hle
    have hle' : m ≤ k := by omega
    have hsq : m * m ≤ k * k := Nat.mul_le_mul hle' hle'
    omega
  have hge1 : k + 1 ≤ m := by omega
  have hsq : (k + 1) * (k + 1) ≤ m * m := Nat.mul_le_mul hge1 hge1
  have hexpand : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega
  omega

/-- Corollary: `{ squaresWord }` is not `ω`-regular. -/
theorem not_omegaRegular_singleton_squares :
    ¬ IsOmegaRegular ({ squaresWord } : OmegaLang Bool) := by
  intro hreg
  exact not_nbw_singleton_squares ((buchi62_nbw_iff_omega_regular _).mpr hreg)

/-! ## Section 4: Kernel-Checked `decide` Witnesses -/

/-- Kernel-checked witness: `eventuallyTrueNBW` has a nonempty language. -/
theorem witness_eventuallyTrue_nonempty : decideNBWEmpty eventuallyTrueNBW = false := by
  decide

/-- Kernel-checked witness: `nbwEmpty Bool` has an empty language. -/
theorem witness_empty_is_empty : decideNBWEmpty (nbwEmpty Bool) = true := by
  decide

/-- Kernel-checked witness: `eventuallyTrueNBW ∩ eventuallyFalseNBW` is empty. -/
theorem witness_disjoint_inter_empty :
    decideNBWEmpty (nbwInter eventuallyTrueNBW eventuallyFalseNBW) = true := by
  decide

/-- Kernel-checked `S1S` witness: `∃ x y : ℕ, x < y` is valid in `(ℕ, <)`. -/
theorem witness_s1s_exists_lt :
    decideS1S (.exFO (.exFO (.lt ⟨0, by omega⟩ ⟨1, by omega⟩))) = true := by
  decide

/-- Kernel-checked `S1S` witness: `∃ x : ℕ, x < x` is false in `(ℕ, <)`. -/
theorem witness_s1s_no_self_lt :
    decideS1S (.exFO (.lt ⟨0, by omega⟩ ⟨0, by omega⟩)) = false := by
  decide

/-- Kernel-checked `S1S` witness: `∃ X ⊆ ℕ, ∃ x : ℕ, x ∈ X` is valid in `(ℕ, <)`. -/
theorem witness_s1s_exists_mem :
    decideS1S (.exSO (.exFO (.mem ⟨0, by omega⟩ ⟨0, by omega⟩))) = true := by
  decide

end PNP.Buchi62S1SDecidabilityTheorem
