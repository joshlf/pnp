/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.AlmagorDS25NFACompilationCore
import PNP.RS59FiniteAutomataCore
import PNP.RS59DecisionAndSeparationTheorem

/-!
# JFA Universal-Boundedness Reductions and Semantic Implication Lattice

Formalizes the decidability and `PSPACE`-hardness reductions and Section 8 implication lattice
from:

- Shaull Almagor, Neta Dafni, and Ishai Salgado, *"Quantitative Semantics for Jumping Automata"*,
  *Logical Methods in Computer Science* (**LMCS**) 21(4:31):1–35, December 2025,
  `https://doi.org/10.46298/lmcs-21(4:31)2025` (`arXiv:2405.11849`).

## Contents

1. **Decidability & `PSPACE` Universal-Boundedness Reductions (`Theorems 4.6, 5.5, 6.4, 6.5,
   7.24`, `Lemma 4.8`):**
   - Exact equivalence between universal `k`-boundedness (`Univ-k-Bnd` / `Univ-Param-Bnd`) and
     `RS59NFA` universality (`L(NFA) = Σ^*`), with verified `RS59` decision procedures
     `decideUnivBnd{ABS,REV,HAM,MAX}` via `RS59NFA.subsetDFA` and `decideDFAEquiv`.
   - Regularity (`RecognizedByNFA`, `RecognizedBy1DFA`) and `k-Bnd` reduction characterizations
     for `jfaAccepts{ABS,REV,HAM,MAX}` with explicit state-space bounds.
   - Polynomial-time `NFA`-universality reductions via `♡` (`Option α`) for `ABS` (`Lemma 4.8`)
     and `♡♠` (`Bool ⊕ α`) for `REV` (`Theorem 5.5`), plus `k ≤ 1` (`HAM`, `Theorem 6.5`) and
     `k = 0` (`MAX`, `Theorem 7.24`) universality reductions.
2. **Section 8 Implication Lattice (`Lemmas 8.1–8.5`, `Corollary 8.4`):**
   - `ABS` boundedness implies `MAX` boundedness (`Lemma 8.1`), `HAM` boundedness with bound
     `(2k + 1)(k + 1)` (`Lemma 8.2`), and `REV` boundedness (`Corollary 8.4`).
   - `HAM` boundedness implies `REV` boundedness with bound `3k` (`Lemma 8.3`).
   - `MAX` boundedness implies `REV` boundedness with bound `(|Σ| - 1)(2k + 1) + 1` (`Lemma 8.5`).

(The `Table 2` separation witness families `Examples 8.6–8.12` and end-to-end `RS59`/`Ang87`
synthesis are formalized downstream in `PNP.AlmagorDS25JumpingAutomataAtlas`.)
-/

set_option autoImplicit false

namespace PNP.AlmagorDS25SemanticHierarchyTheorem

open Classical
open PNP.RS59FiniteAutomataCore
open PNP.RS59DecisionAndSeparationTheorem
open PNP.AlmagorDS25JumpingAutomataCore
open PNP.AlmagorDS25NFACompilationCore

/-! ## Section 1: `RS59` Decidability and `PSPACE` Universal-Boundedness Reductions -/

/-! ### Part 1A: NFA Universality Characterization & Computable `Univ-k-Bnd` Deciders -/

/-- `Univ-k-Bnd` for `abs` holds iff `absWindowNFA A k` accepts every word. -/
theorem jfaUnivBoundedABS_iff_nfaUniv {Q α : Type} (A : RS59NFA Q α) (k : ℕ) :
    jfaUnivBoundedABS A k ↔ ∀ w : List α, (absWindowNFA A k).accepts w :=
  forall_congr' fun w => (absWindowNFA_accepts_iff A k w).symm

/-- `Univ-k-Bnd` for `rev` holds iff `revTurnNFA A k` accepts every word. -/
theorem jfaUnivBoundedREV_iff_nfaUniv {Q α : Type} (A : RS59NFA Q α) (k : ℕ) :
    jfaUnivBoundedREV A k ↔ ∀ w : List α, (revTurnNFA A k).accepts w :=
  forall_congr' fun w => (revTurnNFA_accepts_iff A k w).symm

/-- `Univ-k-Bnd` for `ham` holds iff `hamParikhNFA A k` accepts every word. -/
theorem jfaUnivBoundedHAM_iff_nfaUniv {Q α : Type} [DecidableEq α] (A : RS59NFA Q α) (k : ℕ) :
    jfaUnivBoundedHAM A k ↔ ∀ w : List α, (hamParikhNFA A k).accepts w :=
  forall_congr' fun w => (hamParikhNFA_accepts_iff A k w).symm

/-- `Univ-k-Bnd` for `max` holds iff `maxFrontierNFA A k` accepts every word. -/
theorem jfaUnivBoundedMAX_iff_nfaUniv {Q α : Type} (A : RS59NFA Q α) (k : ℕ) :
    jfaUnivBoundedMAX A k ↔ ∀ w : List α, (maxFrontierNFA A k).accepts w :=
  forall_congr' fun w => (maxFrontierNFA_accepts_iff A k w).symm

/-- `k-Bnd` language-inclusion characterization for `abs`: `J(A) ⊆ L(absWindowNFA A k)`. -/
theorem jfaBoundedABS_iff_nfaSubset {Q α : Type} (A : RS59NFA Q α) (k : ℕ) :
    jfaBoundedABS A k ↔ ∀ w : List α, jfaAccepts A w → (absWindowNFA A k).accepts w :=
  forall_congr' fun w => imp_congr_right fun _ => (absWindowNFA_accepts_iff A k w).symm

/-- `k-Bnd` language-inclusion characterization for `rev`: `J(A) ⊆ L(revTurnNFA A k)`. -/
theorem jfaBoundedREV_iff_nfaSubset {Q α : Type} (A : RS59NFA Q α) (k : ℕ) :
    jfaBoundedREV A k ↔ ∀ w : List α, jfaAccepts A w → (revTurnNFA A k).accepts w :=
  forall_congr' fun w => imp_congr_right fun _ => (revTurnNFA_accepts_iff A k w).symm

/-- `k-Bnd` language-inclusion characterization for `ham`: `J(A) ⊆ L(hamParikhNFA A k)`. -/
theorem jfaBoundedHAM_iff_nfaSubset {Q α : Type} [DecidableEq α] (A : RS59NFA Q α) (k : ℕ) :
    jfaBoundedHAM A k ↔ ∀ w : List α, jfaAccepts A w → (hamParikhNFA A k).accepts w :=
  forall_congr' fun w => imp_congr_right fun _ => (hamParikhNFA_accepts_iff A k w).symm

/-- `k-Bnd` language-inclusion characterization for `max`: `J(A) ⊆ L(maxFrontierNFA A k)`. -/
theorem jfaBoundedMAX_iff_nfaSubset {Q α : Type} (A : RS59NFA Q α) (k : ℕ) :
    jfaBoundedMAX A k ↔ ∀ w : List α, jfaAccepts A w → (maxFrontierNFA A k).accepts w :=
  forall_congr' fun w => imp_congr_right fun _ => (maxFrontierNFA_accepts_iff A k w).symm

/-- `jfaAcceptsABS A k` is regular (`RecognizedByNFA` and `RecognizedBy1DFA`). -/
theorem jfaAcceptsABS_regular {Q α : Type} [Fintype Q] [DecidableEq Q] [Fintype α] [DecidableEq α]
    (A : RS59NFA Q α) (k : ℕ) :
    RecognizedByNFA (jfaAcceptsABS A k) ∧ RecognizedBy1DFA (jfaAcceptsABS A k) := by
  refine ⟨⟨AbsState Q α k, inferInstance, inferInstance, absWindowNFA A k,
    absWindowNFA_accepts_iff A k⟩, ?_⟩
  exact (rs59_two_way_eq_one_way (jfaAcceptsABS A k)).2.1.mpr
    ⟨AbsState Q α k, inferInstance, inferInstance, absWindowNFA A k, absWindowNFA_accepts_iff A k⟩

/-- `jfaAcceptsREV A k` is regular (`RecognizedByNFA` and `RecognizedBy1DFA`). -/
theorem jfaAcceptsREV_regular {Q α : Type} [Fintype Q] [DecidableEq Q]
    (A : RS59NFA Q α) (k : ℕ) :
    RecognizedByNFA (jfaAcceptsREV A k) ∧ RecognizedBy1DFA (jfaAcceptsREV A k) := by
  refine ⟨⟨RevState Q k, inferInstance, inferInstance, revTurnNFA A k,
    revTurnNFA_accepts_iff A k⟩, ?_⟩
  exact (rs59_two_way_eq_one_way (jfaAcceptsREV A k)).2.1.mpr
    ⟨RevState Q k, inferInstance, inferInstance, revTurnNFA A k, revTurnNFA_accepts_iff A k⟩

/-- `jfaAcceptsHAM A k` is regular (`RecognizedByNFA` and `RecognizedBy1DFA`). -/
theorem jfaAcceptsHAM_regular {Q α : Type} [Fintype Q] [DecidableEq Q] [Fintype α] [DecidableEq α]
    (A : RS59NFA Q α) (k : ℕ) :
    RecognizedByNFA (jfaAcceptsHAM A k) ∧ RecognizedBy1DFA (jfaAcceptsHAM A k) := by
  refine ⟨⟨HamState Q α k, inferInstance, inferInstance, hamParikhNFA A k,
    hamParikhNFA_accepts_iff A k⟩, ?_⟩
  exact (rs59_two_way_eq_one_way (jfaAcceptsHAM A k)).2.1.mpr
    ⟨HamState Q α k, inferInstance, inferInstance, hamParikhNFA A k, hamParikhNFA_accepts_iff A k⟩

/-- `jfaAcceptsMAX A k` is regular (`RecognizedByNFA` and `RecognizedBy1DFA`). -/
theorem jfaAcceptsMAX_regular {Q α : Type} [Fintype Q] [DecidableEq Q]
    (A : RS59NFA Q α) (k : ℕ) :
    RecognizedByNFA (jfaAcceptsMAX A k) ∧ RecognizedBy1DFA (jfaAcceptsMAX A k) := by
  refine ⟨⟨MaxState Q k, inferInstance, inferInstance, maxFrontierNFA A k,
    maxFrontierNFA_accepts_iff A k⟩, ?_⟩
  exact (rs59_two_way_eq_one_way (jfaAcceptsMAX A k)).2.1.mpr
    ⟨MaxState Q k, inferInstance, inferInstance, maxFrontierNFA A k, maxFrontierNFA_accepts_iff A k⟩

/-- Executable `Univ-k-Bnd` / `Univ-Param-Bnd` decider for `abs` via `subsetDFA` and
`decideDFAEquiv` against `univDFA α`. -/
noncomputable def decideUnivBndABS {Q α : Type} [Fintype Q] [DecidableEq Q]
    [Fintype α] [DecidableEq α] (A : RS59NFA Q α) (k : ℕ) : Bool :=
  decideDFAEquiv (RS59NFA.subsetDFA (absWindowNFA A k)) (univDFA α)

/-- Exact correctness of `decideUnivBndABS` (`Theorem 4.6`). -/
theorem decideUnivBndABS_iff {Q α : Type} [Fintype Q] [DecidableEq Q]
    [Fintype α] [DecidableEq α] (A : RS59NFA Q α) (k : ℕ) :
    decideUnivBndABS A k = true ↔ jfaUnivBoundedABS A k := by
  unfold decideUnivBndABS jfaUnivBoundedABS
  rw [decideDFAEquiv_iff]
  constructor
  · intro h w
    have hw := (h w).mpr (univDFA_accepts α w)
    exact (absWindowNFA_accepts_iff A k w).mp ((RS59NFA.subsetDFA_accepts _ w).mp hw)
  · intro h w
    refine ⟨fun _ => univDFA_accepts α w, fun _ => ?_⟩
    exact (RS59NFA.subsetDFA_accepts _ w).mpr ((absWindowNFA_accepts_iff A k w).mpr (h w))

/-- Executable `Univ-k-Bnd` / `Univ-Param-Bnd` decider for `rev` via `subsetDFA` and
`decideDFAEquiv` against `univDFA α`. -/
noncomputable def decideUnivBndREV {Q α : Type} [Fintype Q] [DecidableEq Q] [Fintype α]
    (A : RS59NFA Q α) (k : ℕ) : Bool :=
  decideDFAEquiv (RS59NFA.subsetDFA (revTurnNFA A k)) (univDFA α)

/-- Exact correctness of `decideUnivBndREV` (`Theorem 5.9`). -/
theorem decideUnivBndREV_iff {Q α : Type} [Fintype Q] [DecidableEq Q] [Fintype α]
    (A : RS59NFA Q α) (k : ℕ) :
    decideUnivBndREV A k = true ↔ jfaUnivBoundedREV A k := by
  unfold decideUnivBndREV jfaUnivBoundedREV
  rw [decideDFAEquiv_iff]
  constructor
  · intro h w
    have hw := (h w).mpr (univDFA_accepts α w)
    exact (revTurnNFA_accepts_iff A k w).mp ((RS59NFA.subsetDFA_accepts _ w).mp hw)
  · intro h w
    refine ⟨fun _ => univDFA_accepts α w, fun _ => ?_⟩
    exact (RS59NFA.subsetDFA_accepts _ w).mpr ((revTurnNFA_accepts_iff A k w).mpr (h w))

/-- Executable `Univ-k-Bnd` / `Univ-Param-Bnd` decider for `ham` via `subsetDFA` and
`decideDFAEquiv` against `univDFA α`. -/
noncomputable def decideUnivBndHAM {Q α : Type} [Fintype Q] [DecidableEq Q]
    [Fintype α] [DecidableEq α] (A : RS59NFA Q α) (k : ℕ) : Bool :=
  decideDFAEquiv (RS59NFA.subsetDFA (hamParikhNFA A k)) (univDFA α)

/-- Exact correctness of `decideUnivBndHAM` (`Theorem 6.4` / `Theorem 6.5`). -/
theorem decideUnivBndHAM_iff {Q α : Type} [Fintype Q] [DecidableEq Q]
    [Fintype α] [DecidableEq α] (A : RS59NFA Q α) (k : ℕ) :
    decideUnivBndHAM A k = true ↔ jfaUnivBoundedHAM A k := by
  unfold decideUnivBndHAM jfaUnivBoundedHAM
  rw [decideDFAEquiv_iff]
  constructor
  · intro h w
    have hw := (h w).mpr (univDFA_accepts α w)
    exact (hamParikhNFA_accepts_iff A k w).mp ((RS59NFA.subsetDFA_accepts _ w).mp hw)
  · intro h w
    refine ⟨fun _ => univDFA_accepts α w, fun _ => ?_⟩
    exact (RS59NFA.subsetDFA_accepts _ w).mpr ((hamParikhNFA_accepts_iff A k w).mpr (h w))

/-- Executable `Univ-k-Bnd` / `Univ-Param-Bnd` decider for `max` via `subsetDFA` and
`decideDFAEquiv` against `univDFA α`. -/
noncomputable def decideUnivBndMAX {Q α : Type} [Fintype Q] [DecidableEq Q] [Fintype α]
    (A : RS59NFA Q α) (k : ℕ) : Bool :=
  decideDFAEquiv (RS59NFA.subsetDFA (maxFrontierNFA A k)) (univDFA α)

/-- Exact correctness of `decideUnivBndMAX` (`Theorem 7.24`). -/
theorem decideUnivBndMAX_iff {Q α : Type} [Fintype Q] [DecidableEq Q] [Fintype α]
    (A : RS59NFA Q α) (k : ℕ) :
    decideUnivBndMAX A k = true ↔ jfaUnivBoundedMAX A k := by
  unfold decideUnivBndMAX jfaUnivBoundedMAX
  rw [decideDFAEquiv_iff]
  constructor
  · intro h w
    have hw := (h w).mpr (univDFA_accepts α w)
    exact (maxFrontierNFA_accepts_iff A k w).mp ((RS59NFA.subsetDFA_accepts _ w).mp hw)
  · intro h w
    refine ⟨fun _ => univDFA_accepts α w, fun _ => ?_⟩
    exact (RS59NFA.subsetDFA_accepts _ w).mpr ((maxFrontierNFA_accepts_iff A k w).mpr (h w))

/-! ### Part 1B: Generic Disjoint-Union NFA Combinator (`sumNFA`) -/

/-- Disjoint union of two `RS59NFA`s recognizing `L(N₁) ∪ L(N₂)`. -/
def sumNFA {Q₁ Q₂ α : Type} (N₁ : RS59NFA Q₁ α) (N₂ : RS59NFA Q₂ α) :
    RS59NFA (Q₁ ⊕ Q₂) α where
  start := fun q => match q with | .inl q₁ => N₁.start q₁ | .inr q₂ => N₂.start q₂
  step := fun q a q' =>
    match q, q' with
    | .inl q₁, .inl q₁' => N₁.step q₁ a q₁'
    | .inr q₂, .inr q₂' => N₂.step q₂ a q₂'
    | _, _ => false
  accept := fun q => match q with | .inl q₁ => N₁.accept q₁ | .inr q₂ => N₂.accept q₂

-- Left-branch reachability stays inside `Q₁`.
private theorem sumNFA_reaches_inl {Q₁ Q₂ α : Type} (N₁ : RS59NFA Q₁ α) (N₂ : RS59NFA Q₂ α)
    (q₁ : Q₁) (w : List α) (q' : Q₁ ⊕ Q₂) :
    (sumNFA N₁ N₂).reaches (.inl q₁) w q' ↔ ∃ q₁', q' = .inl q₁' ∧ N₁.reaches q₁ w q₁' := by
  induction w generalizing q₁ with
  | nil =>
      simp only [RS59NFA.reaches_nil]
      constructor
      · intro h; subst h; exact ⟨q₁, rfl, rfl⟩
      · rintro ⟨q₁', h1, h2⟩; rw [h1, h2]
  | cons a w ih =>
      simp only [RS59NFA.reaches_cons]
      constructor
      · rintro ⟨qm, hstep, hrest⟩
        cases qm with
        | inl q₁m =>
            obtain ⟨q₁', h1, h2⟩ := (ih q₁m).mp hrest
            exact ⟨q₁', h1, q₁m, hstep, h2⟩
        | inr _ => simp [sumNFA] at hstep
      · rintro ⟨q₁', h1, q₁m, hstep, h2⟩
        exact ⟨.inl q₁m, hstep, (ih q₁m).mpr ⟨q₁', h1, h2⟩⟩

-- Right-branch reachability stays inside `Q₂`.
private theorem sumNFA_reaches_inr {Q₁ Q₂ α : Type} (N₁ : RS59NFA Q₁ α) (N₂ : RS59NFA Q₂ α)
    (q₂ : Q₂) (w : List α) (q' : Q₁ ⊕ Q₂) :
    (sumNFA N₁ N₂).reaches (.inr q₂) w q' ↔ ∃ q₂', q' = .inr q₂' ∧ N₂.reaches q₂ w q₂' := by
  induction w generalizing q₂ with
  | nil =>
      simp only [RS59NFA.reaches_nil]
      constructor
      · intro h; subst h; exact ⟨q₂, rfl, rfl⟩
      · rintro ⟨q₂', h1, h2⟩; rw [h1, h2]
  | cons a w ih =>
      simp only [RS59NFA.reaches_cons]
      constructor
      · rintro ⟨qm, hstep, hrest⟩
        cases qm with
        | inl _ => simp [sumNFA] at hstep
        | inr q₂m =>
            obtain ⟨q₂', h1, h2⟩ := (ih q₂m).mp hrest
            exact ⟨q₂', h1, q₂m, hstep, h2⟩
      · rintro ⟨q₂', h1, q₂m, hstep, h2⟩
        exact ⟨.inr q₂m, hstep, (ih q₂m).mpr ⟨q₂', h1, h2⟩⟩

/-- `(sumNFA N₁ N₂).accepts w ↔ N₁.accepts w ∨ N₂.accepts w`. -/
theorem sumNFA_accepts_iff {Q₁ Q₂ α : Type} (N₁ : RS59NFA Q₁ α) (N₂ : RS59NFA Q₂ α)
    (w : List α) :
    (sumNFA N₁ N₂).accepts w ↔ N₁.accepts w ∨ N₂.accepts w := by
  unfold RS59NFA.accepts
  constructor
  · rintro ⟨q₀, q₁, h0, hreach, hacc⟩
    cases q₀ with
    | inl q₀' =>
        obtain ⟨q₁', rfl, hr⟩ := (sumNFA_reaches_inl N₁ N₂ q₀' w q₁).mp hreach
        exact Or.inl ⟨q₀', q₁', h0, hr, hacc⟩
    | inr q₀' =>
        obtain ⟨q₁', rfl, hr⟩ := (sumNFA_reaches_inr N₁ N₂ q₀' w q₁).mp hreach
        exact Or.inr ⟨q₀', q₁', h0, hr, hacc⟩
  · rintro (⟨q₀, q₁, h0, hr, hacc⟩ | ⟨q₀, q₁, h0, hr, hacc⟩)
    · exact ⟨.inl q₀, .inl q₁, h0, (sumNFA_reaches_inl N₁ N₂ q₀ w (.inl q₁)).mpr ⟨q₁, rfl, hr⟩,
        hacc⟩
    · exact ⟨.inr q₀, .inr q₁, h0, (sumNFA_reaches_inr N₁ N₂ q₀ w (.inr q₁)).mpr ⟨q₁, rfl, hr⟩,
        hacc⟩

/-- Counter NFA accepting `w : List β` iff `w.countP p ≠ m`. -/
def countNeNFA (β : Type) (p : β → Bool) (m : ℕ) : RS59NFA (Fin (m + 2)) β where
  start := fun c => decide (c.val = 0)
  step := fun c σ c' =>
    if p σ then decide (c'.val = min (c.val + 1) (m + 1)) else decide (c' = c)
  accept := fun c => decide (c.val ≠ m)

-- Reachability invariant tracking capped predicate count `min (c.val + w.countP p) (m + 1)`.
private theorem countNeNFA_reaches {β : Type} (p : β → Bool) (m : ℕ)
    (c c' : Fin (m + 2)) (w : List β) :
    (countNeNFA β p m).reaches c w c' ↔ c'.val = min (c.val + w.countP p) (m + 1) := by
  induction w generalizing c with
  | nil =>
      simp only [RS59NFA.reaches_nil, List.countP_nil, Nat.add_zero]
      constructor
      · intro h; subst h; exact (Nat.min_eq_left (Nat.le_of_lt_succ c.isLt)).symm
      · intro h; apply Fin.ext; rw [h, Nat.min_eq_left (Nat.le_of_lt_succ c.isLt)]
  | cons σ xs ih =>
      simp only [RS59NFA.reaches_cons, List.countP_cons]
      by_cases hp : p σ = true
      · have hlt : min (c.val + 1) (m + 1) < m + 2 := by omega
        let c1 : Fin (m + 2) := ⟨min (c.val + 1) (m + 1), hlt⟩
        constructor
        · rintro ⟨cm, hstep, hrest⟩
          have hcm : cm = c1 := Fin.ext (by simpa [countNeNFA, hp, c1] using hstep)
          subst hcm
          have hr := (ih c1).mp hrest
          rw [hr, hp]
          dsimp only [c1]
          simp only [↓reduceIte]
          omega
        · intro h
          refine ⟨c1, by simp [countNeNFA, hp, c1], (ih c1).mpr ?_⟩
          rw [h, hp]
          dsimp only [c1]
          simp only [↓reduceIte]
          omega
      · have hpf : p σ = false := Bool.eq_false_iff.mpr hp
        constructor
        · rintro ⟨cm, hstep, hrest⟩
          have hcm : cm = c := by simpa [countNeNFA, hpf] using hstep
          subst hcm
          rw [(ih cm).mp hrest, hpf]
          simp
        · intro h
          refine ⟨c, by simp [countNeNFA, hpf], (ih c).mpr ?_⟩
          simpa [hpf] using h

/-- `(countNeNFA β p m).accepts w ↔ w.countP p ≠ m`. -/
theorem countNeNFA_accepts_iff {β : Type} (p : β → Bool) (m : ℕ) (w : List β) :
    (countNeNFA β p m).accepts w ↔ w.countP p ≠ m := by
  unfold RS59NFA.accepts
  constructor
  · rintro ⟨c0, c1, h0, hreach, hacc⟩
    have hc0 : c0 = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext (by simpa [countNeNFA] using h0)
    subst hc0
    have hr := (countNeNFA_reaches p m ⟨0, Nat.zero_lt_succ _⟩ c1 w).mp hreach
    have ha : c1.val ≠ m := by simpa [countNeNFA] using hacc
    dsimp only at hr
    omega
  · intro hne
    have hlt : min (w.countP p) (m + 1) < m + 2 := by omega
    let c1 : Fin (m + 2) := ⟨min (w.countP p) (m + 1), hlt⟩
    refine ⟨⟨0, Nat.zero_lt_succ _⟩, c1, by simp [countNeNFA], ?_, ?_⟩
    · exact (countNeNFA_reaches p m ⟨0, Nat.zero_lt_succ _⟩ c1 w).mpr (by simp [c1])
    · simp only [countNeNFA, decide_eq_true_eq, c1]; omega

/-! ### Part 1C: `ABS` `PSPACE`-Hardness Reduction via `♡` (`Option α`, `Lemma 4.8`) -/

/-- State type of the polynomial-size `ABS` `NFA`-universality reduction NFA (`♡` = `none`). -/
abbrev AbsRedState (Q : Type) (m : ℕ) : Type :=
  Fin (m + 2) ⊕ (Q × Bool × Fin (m + 1)) ⊕ Fin (m + 2)

/-- Component 1 of `absReduceNFA`: accepts `w : List (Option α)` iff `w.count none ≠ m`. -/
def absCountMismatchNFA (α : Type) (m : ℕ) : RS59NFA (Fin (m + 2)) (Option α) :=
  countNeNFA (Option α) Option.isNone m

/-- `(absCountMismatchNFA α m).accepts w ↔ w.count none ≠ m`. -/
theorem absCountMismatchNFA_accepts_iff {α : Type} [DecidableEq α] (m : ℕ)
    (w : List (Option α)) :
    (absCountMismatchNFA α m).accepts w ↔ w.count none ≠ m := by
  have hcnt : w.countP Option.isNone = w.count (none : Option α) := by
    induction w with
    | nil => rfl
    | cons σ xs ih => cases σ <;> simp [ih]
  unfold absCountMismatchNFA
  rw [countNeNFA_accepts_iff, hcnt]

/-- Component 2 of `absReduceNFA`: accepts `w` iff `w.count none = m`, `w` starts with
`some _`, and `w.filterMap id ∈ L(A)`. -/
def absNonStartHeartsNFA {Q α : Type} [DecidableEq Q] (A : RS59NFA Q α) (m : ℕ) :
    RS59NFA (Q × Bool × Fin (m + 1)) (Option α) where
  start := fun (q, started, c) => decide (A.start q = true ∧ started = false ∧ c.val = 0)
  step := fun (q, started, c) σ (q', started', c') =>
    match σ with
    | none => started && started' && decide (q' = q ∧ c'.val = c.val + 1)
    | some a => A.step q a q' && started' && decide (c' = c)
  accept := fun (q, started, c) => A.accept q && started && decide (c.val = m)

-- Post-start reachability invariant tracking `none` count and `filterMap id` run of `A`.
private theorem absNonStartHeartsNFA_reaches_true {Q α : Type} [DecidableEq Q] [DecidableEq α]
    (A : RS59NFA Q α) (m : ℕ) (q q' : Q) (b' : Bool) (c c' : Fin (m + 1))
    (w : List (Option α)) :
    (absNonStartHeartsNFA A m).reaches (q, true, c) w (q', b', c') ↔
      b' = true ∧ c'.val = c.val + w.count none ∧ A.reaches q (w.filterMap id) q' := by
  induction w generalizing q c with
  | nil =>
      simp only [RS59NFA.reaches_nil, List.count_nil, Nat.add_zero, List.filterMap_nil]
      constructor
      · intro h
        have h1 : q = q' := (Prod.mk.inj h).1
        have h2 : true = b' := congrArg Prod.fst (Prod.mk.inj h).2
        have h3 : c = c' := congrArg Prod.snd (Prod.mk.inj h).2
        exact ⟨h2.symm, congrArg Fin.val h3.symm, h1⟩
      · rintro ⟨rfl, hc, rfl⟩
        have hc' : c = c' := Fin.ext hc.symm
        subst hc'
        rfl
  | cons σ xs ih =>
      simp only [RS59NFA.reaches_cons]
      cases σ with
      | none =>
          have hcnt : (none :: xs).count (none : Option α) = xs.count none + 1 := by simp
          have hfm : (none :: xs).filterMap (id : Option α → Option α) = xs.filterMap id := by simp
          rw [hcnt, hfm]
          constructor
          · rintro ⟨⟨qm, bm, cm⟩, hstep, hrest⟩
            simp only [absNonStartHeartsNFA, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
              at hstep
            rcases hstep with ⟨rfl, hqm, hcm⟩
            obtain ⟨rfl, hc', hr⟩ := (ih qm cm).mp hrest
            exact ⟨rfl, by omega, by rwa [← hqm]⟩
          · rintro ⟨rfl, hc', hr⟩
            have hcm_lt : c.val + 1 < m + 1 := by
              have := c'.isLt
              omega
            let cm : Fin (m + 1) := ⟨c.val + 1, hcm_lt⟩
            refine ⟨(q, true, cm), ?_, ?_⟩
            · simp [absNonStartHeartsNFA, cm]
            · exact (ih q cm).mpr ⟨rfl, by dsimp [cm]; omega, hr⟩
      | some a =>
          have hcnt : (some a :: xs).count (none : Option α) = xs.count none := by simp
          have hfm : (some a :: xs).filterMap (id : Option α → Option α) =
              a :: xs.filterMap id := by
            simp
          rw [hcnt, hfm, RS59NFA.reaches_cons]
          constructor
          · rintro ⟨⟨qm, bm, cm⟩, hstep, hrest⟩
            simp only [absNonStartHeartsNFA, Bool.and_eq_true, decide_eq_true_eq] at hstep
            rcases hstep with ⟨⟨hAstep, rfl⟩, hcm⟩
            obtain ⟨rfl, hc', hr⟩ := (ih qm cm).mp hrest
            exact ⟨rfl, by rw [hc', hcm], qm, hAstep, hr⟩
          · rintro ⟨rfl, hc', qm, hAstep, hr⟩
            refine ⟨(qm, true, c), ?_, ?_⟩
            · simp [absNonStartHeartsNFA, hAstep]
            · exact (ih qm c).mpr ⟨rfl, hc', hr⟩

/-- `(absNonStartHeartsNFA A m).accepts w ↔ w.count none = m ∧ (∃ a u, w = some a :: u) ∧
A.accepts (w.filterMap id)`. -/
theorem absNonStartHeartsNFA_accepts_iff {Q α : Type} [DecidableEq Q] [DecidableEq α]
    (A : RS59NFA Q α) (m : ℕ) (w : List (Option α)) :
    (absNonStartHeartsNFA A m).accepts w ↔
      w.count none = m ∧ (∃ (a : α) (u : List (Option α)), w = some a :: u) ∧
        A.accepts (w.filterMap id) := by
  unfold RS59NFA.accepts
  constructor
  · rintro ⟨⟨q0, b0, c0⟩, ⟨qf, bf, cf⟩, h0, hreach, hacc⟩
    simp only [absNonStartHeartsNFA, decide_eq_true_eq] at h0
    simp only [absNonStartHeartsNFA, Bool.and_eq_true, decide_eq_true_eq] at hacc
    rcases h0 with ⟨hq0, rfl, hc0⟩
    rcases hacc with ⟨⟨hqf, rfl⟩, hcf⟩
    have hc0_eq : c0 = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hc0
    subst hc0_eq
    cases w with
    | nil =>
        simp only [RS59NFA.reaches_nil] at hreach
        have hf : false = true := congrArg Prod.fst (Prod.mk.inj hreach).2
        cases hf
    | cons σ xs =>
        simp only [RS59NFA.reaches_cons] at hreach
        obtain ⟨⟨qm, bm, cm⟩, hstep, hrest⟩ := hreach
        cases σ with
        | none => simp [absNonStartHeartsNFA] at hstep
        | some a =>
            simp only [absNonStartHeartsNFA, Bool.and_eq_true, decide_eq_true_eq] at hstep
            rcases hstep with ⟨⟨hAstep, rfl⟩, rfl⟩
            obtain ⟨_, hcnt, hr⟩ := (absNonStartHeartsNFA_reaches_true A m qm qf true
              ⟨0, Nat.zero_lt_succ m⟩ cf xs).mp hrest
            refine ⟨by simp [hcf] at hcnt; simp [← hcnt], ⟨a, xs, rfl⟩, ?_⟩
            exact ⟨q0, qf, hq0, by simpa [RS59NFA.reaches_cons] using ⟨qm, hAstep, hr⟩, hqf⟩
  · rintro ⟨hcnt, ⟨a, u, rfl⟩, ⟨q0, qf, hq0, hreach, hqf⟩⟩
    simp only [List.filterMap_cons, id_eq, RS59NFA.reaches_cons] at hreach
    obtain ⟨qm, hAstep, hrest⟩ := hreach
    have hcnt_u : u.count (none : Option α) = m := by simpa using hcnt
    refine ⟨(q0, false, ⟨0, Nat.zero_lt_succ m⟩), (qf, true, ⟨m, Nat.lt_succ_self m⟩),
      by simp [absNonStartHeartsNFA, hq0], ?_, by simp [absNonStartHeartsNFA, hqf]⟩
    simp only [RS59NFA.reaches_cons]
    refine ⟨(qm, true, ⟨0, Nat.zero_lt_succ m⟩), by simp [absNonStartHeartsNFA, hAstep], ?_⟩
    exact (absNonStartHeartsNFA_reaches_true A m qm qf true
      ⟨0, Nat.zero_lt_succ m⟩ ⟨m, Nat.lt_succ_self m⟩ u).mpr ⟨rfl, by simp [hcnt_u], hrest⟩

/-- Component 3 of `absReduceNFA`: accepts `w` iff `w = List.replicate m none`. -/
def absExactHeartsNFA (α : Type) (m : ℕ) : RS59NFA (Fin (m + 2)) (Option α) where
  start := fun c => decide (c.val = 0)
  step := fun c σ c' =>
    match σ with
    | none => decide (c.val < m ∧ c'.val = c.val + 1)
    | some _ => decide (c'.val = m + 1)
  accept := fun c => decide (c.val = m)

-- Reachability invariant for `absExactHeartsNFA`.
private theorem absExactHeartsNFA_reaches_iff {α : Type} (m : ℕ) (c c' : Fin (m + 2))
    (hc : c.val ≤ m) (hc' : c'.val = m) (w : List (Option α)) :
    (absExactHeartsNFA α m).reaches c w c' ↔ w = List.replicate (m - c.val) none := by
  induction w generalizing c with
  | nil =>
      simp only [RS59NFA.reaches_nil]
      constructor
      · intro h; subst h; simp [show m - c.val = 0 by omega]
      · intro h
        have hzero : 0 = m - c.val := by simpa using congrArg List.length h
        exact Fin.ext (by omega)
  | cons σ xs ih =>
      simp only [RS59NFA.reaches_cons]
      cases σ with
      | none =>
          constructor
          · rintro ⟨cm, hstep, hrest⟩
            simp only [absExactHeartsNFA, decide_eq_true_eq] at hstep
            have hxs := (ih cm (by omega)).mp hrest
            rw [hxs, show m - c.val = (m - cm.val) + 1 by omega, List.replicate_succ]
          · intro h
            have hpos : c.val < m := by
              by_contra hge
              have hz : m - c.val = 0 := by omega
              rw [hz] at h
              simp at h
            have hxs : xs = List.replicate (m - (c.val + 1)) none := by
              rw [show m - c.val = (m - (c.val + 1)) + 1 by omega, List.replicate_succ] at h
              exact (List.cons.inj h).2
            let cm : Fin (m + 2) := ⟨c.val + 1, by omega⟩
            refine ⟨cm, by simp [absExactHeartsNFA, cm, hpos],
              (ih cm (by dsimp only [cm]; omega)).mpr hxs⟩
      | some a =>
          constructor
          · rintro ⟨cm, hstep, hrest⟩
            have hcm : cm.val = m + 1 := by simpa [absExactHeartsNFA] using hstep
            have hdead : ∀ (u : List (Option α)) (x y : Fin (m + 2)),
                x.val = m + 1 → (absExactHeartsNFA α m).reaches x u y → y.val = m + 1 := by
              intro u
              induction u with
              | nil => intro x y hx h; subst h; exact hx
              | cons s us ihu =>
                  intro x y hx h
                  simp only [RS59NFA.reaches_cons] at h
                  obtain ⟨xm, hs, hr⟩ := h
                  cases s with
                  | none =>
                      simp only [absExactHeartsNFA, decide_eq_true_eq, hx] at hs
                      exact False.elim (by omega)
                  | some _ =>
                      have hxm : xm.val = m + 1 := by simpa [absExactHeartsNFA] using hs
                      exact ihu xm y hxm hr
            have := hdead xs cm c' hcm hrest
            omega
          · intro h
            cases hmc : m - c.val with
            | zero => rw [hmc] at h; simp at h
            | succ d => rw [hmc, List.replicate_succ] at h; cases h

/-- `(absExactHeartsNFA α m).accepts w ↔ w = List.replicate m none`. -/
theorem absExactHeartsNFA_accepts_iff {α : Type} (m : ℕ) (w : List (Option α)) :
    (absExactHeartsNFA α m).accepts w ↔ w = List.replicate m none := by
  unfold RS59NFA.accepts
  constructor
  · rintro ⟨c0, c1, h0, hreach, hacc⟩
    have hc0 : c0 = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext (by simpa [absExactHeartsNFA] using h0)
    have hc1 : c1.val = m := by simpa [absExactHeartsNFA] using hacc
    subst hc0
    exact (absExactHeartsNFA_reaches_iff m ⟨0, Nat.zero_lt_succ _⟩ c1 (Nat.zero_le _) hc1 w).mp
      hreach
  · rintro rfl
    let c0 : Fin (m + 2) := ⟨0, Nat.zero_lt_succ _⟩
    let c1 : Fin (m + 2) := ⟨m, by omega⟩
    refine ⟨c0, c1, by simp [absExactHeartsNFA, c0], ?_, by simp [absExactHeartsNFA, c1]⟩
    exact (absExactHeartsNFA_reaches_iff m c0 c1 (Nat.zero_le _) rfl _).mpr (by simp [c0])

/-- Polynomial-size `ABS` `NFA`-universality reduction automaton over `Option α` (`Lemma 4.8`). -/
def absReduceNFA {Q α : Type} [Fintype Q] [DecidableEq Q] (A : RS59NFA Q α) (k : ℕ) :
    RS59NFA (AbsRedState Q (k / 2)) (Option α) :=
  if nfaAcceptsBool A [] then
    sumNFA (absCountMismatchNFA α (k / 2))
      (sumNFA (absNonStartHeartsNFA A (k / 2)) (absExactHeartsNFA α (k / 2)))
  else
    emptyNFA (AbsRedState Q (k / 2)) (Option α)

/-- Exact state-count bound for `absReduceNFA`: `2 * (k / 2 + 2) + 2 * |Q| * (k / 2 + 1)`. -/
theorem absReduceNFA_card {Q : Type} [Fintype Q] (k : ℕ) :
    Fintype.card (AbsRedState Q (k / 2)) =
      2 * (k / 2 + 2) + Fintype.card Q * 2 * (k / 2 + 1) := by
  simp only [AbsRedState, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool]
  rw [← Nat.mul_assoc (Fintype.card Q) 2 (k / 2 + 1),
    Nat.add_comm (Fintype.card Q * 2 * (k / 2 + 1)) (k / 2 + 2),
    ← Nat.add_assoc, ← Nat.two_mul (k / 2 + 2)]

-- Strict-sorted permutation uniqueness helper (`Pairwise (· < ·)` lists with `Perm` are equal).
private theorem list_eq_of_perm_of_pairwise_lt :
    ∀ {l₁ l₂ : List ℕ}, l₁.Perm l₂ → l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) → l₁ = l₂ := by
  intro l₁
  induction l₁ with
  | nil =>
      intro l₂ hp _ _
      exact hp.nil_eq
  | cons a l₁' ih =>
      intro l₂ hp h1 h2
      cases l₂ with
      | nil => exact absurd hp.symm.nil_eq.symm (List.cons_ne_nil a l₁')
      | cons b l₂' =>
          have hab : a = b := by
            have ha_mem : a ∈ b :: l₂' := hp.subset (List.mem_cons_self)
            have hb_mem : b ∈ a :: l₁' := hp.symm.subset (List.mem_cons_self)
            rcases List.mem_cons.mp ha_mem with rfl | ha_tail
            · rfl
            · rcases List.mem_cons.mp hb_mem with rfl | hb_tail
              · rfl
              · have hlt1 := (List.pairwise_cons.mp h2).1 a ha_tail
                have hlt2 := (List.pairwise_cons.mp h1).1 b hb_tail
                omega
          subst hab
          congr 1
          exact ih (hp.cons_inv) (List.pairwise_cons.mp h1).2 (List.pairwise_cons.mp h2).2

-- Jump sequence moving a single index `p : Fin n` to position `0`, keeping all other positions
-- in strictly increasing order (`cost = 2 * p.val`).
private def moveToFrontSeq (n : ℕ) (p : Fin n) : JumpSeq n where
  pos := fun i =>
    if i.val = 0 then p
    else if h : i.val ≤ p.val then ⟨i.val - 1, by omega⟩
    else i
  inj := by
    intro i j hij
    by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
    · exact Fin.ext (by omega)
    · simp only [hi0, hj0, ↓reduceIte] at hij
      split_ifs at hij with hjp
      · have hval := congrArg Fin.val hij; dsimp only at hval; omega
      · have hval := congrArg Fin.val hij; omega
    · simp only [hi0, hj0, ↓reduceIte] at hij
      split_ifs at hij with hip
      · have hval := congrArg Fin.val hij; dsimp only at hval; omega
      · have hval := congrArg Fin.val hij; omega
    · simp only [hi0, hj0, ↓reduceIte] at hij
      split_ifs at hij with hip hjp <;>
        · have hval := congrArg Fin.val hij
          try dsimp only at hval
          exact Fin.ext (by omega)

-- `jumpCostABS` of `moveToFrontSeq n p` is `2 * p.val`.
private theorem moveToFrontSeq_abs_cost (n : ℕ) (p : Fin n) :
    jumpCostABS (moveToFrontSeq n p) = 2 * p.val := by
  rw [jumpCostABS_eq_two_mul_backJumpCost]
  congr 1
  let a := moveToFrontSeq n p
  have hidx0 : a.idx 0 = 0 := a.idx_zero
  have hidx1 : a.idx 1 = p.val + 1 := by
    have h1 := a.idx_succ_fin ⟨0, p.pos⟩
    simpa [a, moveToFrontSeq] using h1
  have hidx_mid : ∀ t, 2 ≤ t → t ≤ p.val + 1 → a.idx t = t - 1 := by
    intro t ht1 ht2
    have hlt : t - 1 < n := by omega
    have hpos : (a.pos ⟨t - 1, hlt⟩).val = t - 2 := by
      dsimp only [a, moveToFrontSeq]
      have hne0 : ¬ (t - 1 = 0) := by omega
      have hle : t - 1 ≤ p.val := by omega
      simp [hne0, hle]
      omega
    have h1 := a.idx_succ_fin ⟨t - 1, hlt⟩
    rw [show (t - 1) + 1 = t by omega] at h1
    omega
  have hidx_hi : ∀ t, p.val + 2 ≤ t → t ≤ n + 1 → a.idx t = t := by
    intro t ht1 ht2
    by_cases htn : t = n + 1
    · subst htn; exact a.idx_succ_n
    · have hlt : t - 1 < n := by omega
      have hpos : (a.pos ⟨t - 1, hlt⟩).val = t - 1 := by
        dsimp only [a, moveToFrontSeq]
        have hne0 : ¬ (t - 1 = 0) := by omega
        have hnle : ¬ (t - 1 ≤ p.val) := by omega
        simp [hne0, hnle]
      have h1 := a.idx_succ_fin ⟨t - 1, hlt⟩
      rw [show (t - 1) + 1 = t by omega] at h1
      omega
  let f : ℕ → ℕ := fun i => if a.idx (i + 1) < a.idx i then a.idx i - a.idx (i + 1) else 0
  change natRangeSum f (n + 1) = p.val
  by_cases hp0 : p.val = 0
  · have ha_id : a = JumpSeq.id n := by
      ext i
      dsimp only [a, moveToFrontSeq, JumpSeq.id]
      split_ifs <;> omega
    change backJumpCost a = p.val
    rw [ha_id]
    have hz : jumpCostABS (JumpSeq.id n) = 0 := jumpCostABS_id n
    rw [jumpCostABS_eq_two_mul_backJumpCost] at hz
    omega
  · have hsp : natRangeSum f (n + 1) =
        natIcoSum 0 1 f + natIcoSum 1 2 f + natIcoSum 2 (n + 1) f := by
      rw [← natIcoSum_zero (n + 1), natIcoSum_split (Nat.zero_le 1) (by omega),
        natIcoSum_split (show 1 ≤ 2 by omega) (by omega)]
      omega
    have h0 : natIcoSum 0 1 f = 0 := by
      rw [natIcoSum_split (Nat.zero_le 0) (Nat.zero_le 1), natIcoSum_refl, Nat.zero_add]
      rw [natIcoSum_succ_top (Nat.zero_le 0), natIcoSum_refl, Nat.zero_add]
      dsimp only [f]; rw [hidx0, hidx1]; split_ifs <;> omega
    have h1 : natIcoSum 1 2 f = p.val := by
      rw [natIcoSum_succ_top (le_refl 1), natIcoSum_refl, Nat.zero_add]
      dsimp only [f]; rw [hidx1, hidx_mid 2 (le_refl 2) (by omega)]
      split_ifs <;> omega
    have h2 : natIcoSum 2 (n + 1) f = 0 := by
      unfold natIcoSum
      apply natRangeSum_zero_of
      intro k hk
      have hlt : 2 + k < n + 1 := by omega
      dsimp only [f]
      by_cases hkp : 2 + k < p.val + 1
      · rw [hidx_mid (2 + k) (by omega) (by omega), hidx_mid (2 + k + 1) (by omega) (by omega)]
        split_ifs <;> omega
      · by_cases hkeq : 2 + k = p.val + 1
        · rw [hidx_mid (2 + k) (by omega) (by omega), hidx_hi (2 + k + 1) (by omega) (by omega)]
          split_ifs <;> omega
        · rw [hidx_hi (2 + k) (by omega) (by omega), hidx_hi (2 + k + 1) (by omega) (by omega)]
          split_ifs <;> omega
    omega

-- `permWord w (moveToFrontSeq w.length p)` moves index `p` to head and preserves the rest.
private theorem permWord_moveToFront {α : Type} (w : List α) (p : Fin w.length) :
    permWord w (moveToFrontSeq w.length p) =
      w[p.val] :: (w.take p.val ++ w.drop (p.val + 1)) := by
  apply List.ext_getElem
  · simp only [permWord_length, List.length_cons, List.length_append, List.length_take,
      List.length_drop]
    have hp := p.isLt
    omega
  · intro i h1 h2
    simp only [permWord_getElem]
    cases i with
    | zero =>
        simp [moveToFrontSeq]
    | succ i' =>
        simp only [List.getElem_cons_succ]
        have hi' : i' < (w.take p.val ++ w.drop (p.val + 1)).length := by
          simpa using h2
        have hlt_take : (w.take p.val).length = p.val := List.length_take_of_le (Nat.le_of_lt p.isLt)
        dsimp only [moveToFrontSeq]
        have hne0 : ¬ (i' + 1 = 0) := Nat.succ_ne_zero i'
        simp only [hne0, ↓reduceIte]
        by_cases hle : i' + 1 ≤ p.val
        · simp only [hle, ↓reduceDIte]
          rw [List.getElem_append_left (by rw [hlt_take]; omega), List.getElem_take]
          congr 1
        · simp only [hle, ↓reduceDIte]
          rw [List.getElem_append_right (by rw [hlt_take]; omega), List.getElem_drop]
          simp only [hlt_take]
          congr 1
          omega

-- Backward-jump structural uniqueness for the `ABS` hardness counterexample `♡^m ++ x`.
private theorem abs_reduce_backjump_unique {α : Type} {m : ℕ} (hm : 1 ≤ m) {x : List α}
    (hx : x ≠ []) {a : JumpSeq (List.replicate m (none : Option α) ++ x.map some).length}
    (ha_first : m ≤ (a.pos ⟨0, by simp; omega⟩).val) (hcost : jumpCostABS a ≤ 2 * m) :
    ((permWord (List.replicate m (none : Option α) ++ x.map some) a).filterMap id) = x := by
  have hback : backJumpCost a ≤ m := by
    rw [jumpCostABS_eq_two_mul_backJumpCost] at hcost
    omega
  let w0 : List (Option α) := List.replicate m (none : Option α) ++ x.map some
  let n := w0.length
  have hn_eq : n = m + x.length := by simp [n, w0]
  have hn_pos : 0 < n := by omega
  let sPos : Fin n := a.invPos ⟨0, hn_pos⟩
  let s : ℕ := sPos.val + 1
  have hs1 : 1 ≤ s := by omega
  have hsn : s ≤ n := sPos.isLt
  have has : a.idx s = 1 := by
    dsimp only [s]
    rw [a.idx_succ_fin sPos]
    simp [sPos]
  have ha_zero_ge : m ≤ (a.pos ⟨0, hn_pos⟩).val := ha_first
  have ha1 : m + 1 ≤ a.idx 1 := by
    have h1 : a.idx 1 = (a.pos ⟨0, hn_pos⟩).val + 1 := by
      simpa using a.idx_succ_fin ⟨0, hn_pos⟩
    omega
  have hs2 : 2 ≤ s := by
    by_contra hlt
    have hs_eq : s = 1 := by omega
    rw [hs_eq] at has
    omega
  let f : ℕ → ℕ := fun i => if a.idx (i + 1) < a.idx i then a.idx i - a.idx (i + 1) else 0
  have hdiff_le : ∀ (lo hi : ℕ), lo ≤ hi →
      (a.idx lo : ℤ) - (a.idx hi : ℤ) ≤ (natIcoSum lo hi f : ℤ) := by
    intro lo hi hle
    induction hi, hle using Nat.le_induction with
    | base => simp [natIcoSum_refl]
    | succ t ht ih =>
        rw [natIcoSum_succ_top ht]
        push_cast
        have hstep : (a.idx t : ℤ) - (a.idx (t + 1) : ℤ) ≤ (f t : ℤ) := by
          dsimp only [f]; split_ifs <;> omega
        omega
  have hsplit1 : backJumpCost a =
      natIcoSum 0 1 f + natIcoSum 1 s f + natIcoSum s (n + 1) f := by
    change natRangeSum f (n + 1) = natIcoSum 0 1 f + natIcoSum 1 s f + natIcoSum s (n + 1) f
    rw [← natIcoSum_zero (n + 1), natIcoSum_split (Nat.zero_le 1) (by omega),
      natIcoSum_split hs1 (by omega), Nat.add_assoc]
  have h1s : (a.idx 1 : ℤ) - (a.idx s : ℤ) ≤ (natIcoSum 1 s f : ℤ) := hdiff_le 1 s (by omega)
  have ha1_eq : a.idx 1 = m + 1 := by omega
  have ha_zero_val : (a.pos ⟨0, hn_pos⟩).val = m := by
    have h1 : a.idx 1 = (a.pos ⟨0, hn_pos⟩).val + 1 := by
      simpa using a.idx_succ_fin ⟨0, hn_pos⟩
    omega
  have hsn_zero : natIcoSum s (n + 1) f = 0 := by omega
  have hlt_left : ∀ i, 1 ≤ i → i < s → a.idx (i + 1) < a.idx i := by
    intro i hi1 his
    by_contra hge
    have hjn : i + 1 ≤ n + 1 := by omega
    have hne := a.idx_ne_of_lt (show i < i + 1 by omega) hjn
    have hfi : f i = 0 := by dsimp only [f]; split_ifs; omega
    have hlt_step : (a.idx i : ℤ) - (a.idx (i + 1) : ℤ) < (f i : ℤ) := by
      rw [hfi]; omega
    have h1 := hdiff_le 1 i hi1
    have h2 := hdiff_le (i + 1) s his
    have hsp1 : natIcoSum 1 s f = natIcoSum 1 i f + natIcoSum i s f := by
      rw [natIcoSum_split hi1 (by omega)]
    have hsp2 : natIcoSum i s f = natIcoSum i (i + 1) f + natIcoSum (i + 1) s f := by
      rw [natIcoSum_split (by omega) his]
    have hsp3 : natIcoSum i (i + 1) f = f i := by
      rw [natIcoSum_succ_top (le_refl i), natIcoSum_refl, Nat.zero_add]
    have hsp : natIcoSum 1 s f = natIcoSum 1 i f + f i + natIcoSum (i + 1) s f := by
      rw [hsp1, hsp2, hsp3, Nat.add_assoc]
    omega
  have hgt_right : ∀ i, s ≤ i → i ≤ n → a.idx i < a.idx (i + 1) := by
    intro i his hin
    have hfi : f i = 0 := by
      have hle_sum : f i ≤ natIcoSum s (n + 1) f := by
        unfold natIcoSum
        rw [show i = s + (i - s) by omega]
        exact single_le_natRangeSum (fun k => f (s + k)) (i := i - s) (m := n + 1 - s) (by omega)
      omega
    have hjn : i + 1 ≤ n + 1 := by omega
    have hne := a.idx_ne_of_lt (show i < i + 1 by omega) hjn
    dsimp only [f] at hfi
    split_ifs at hfi <;> omega
  have hleft_le_m : ∀ i, 2 ≤ i → i ≤ s → a.idx i ≤ m := by
    intro i hi2 his
    induction i, hi2 using Nat.le_induction with
    | base =>
        have h := hlt_left 1 (le_refl 1) (by omega)
        have h' : a.idx 2 < a.idx 1 := by simpa using h
        omega
    | succ t ht ih =>
        have ih' := ih (by omega)
        have h := hlt_left t (by omega) (by omega)
        omega
  have hright_mono : ∀ i j, s ≤ i → i < j → j ≤ n + 1 → a.idx i < a.idx j := by
    intro i j his hij hjn
    induction j, hij using Nat.le_induction with
    | base => exact hgt_right i his (by omega)
    | succ t ht ih => exact lt_trans (ih (by omega)) (hgt_right t (by omega) (by omega))
  have hx_pos : 0 < x.length := List.length_pos_of_ne_nil hx
  let idxFin : List (Fin n) := (List.finRange n).filter (fun t : Fin n => decide (m ≤ (a.pos t).val))
  have hfilter_gen : ∀ (L : List (Fin n)),
      (L.map (fun t : Fin n => w0[(a.pos t).val]'(a.pos t).isLt)).filterMap id =
        (L.filter (fun t : Fin n => decide (m ≤ (a.pos t).val))).map
          (fun t : Fin n => x[(a.pos t).val - m]'(by
            have hlt : (a.pos t).val < m + x.length := by rw [← hn_eq]; exact (a.pos t).isLt
            omega)) := by
    intro L
    induction L with
    | nil => simp
    | cons t ts ih =>
        by_cases ht : m ≤ (a.pos t).val
        · have hw0_t : w0[(a.pos t).val]'(a.pos t).isLt =
              some (x[(a.pos t).val - m]'(by
                have hlt : (a.pos t).val < m + x.length := by rw [← hn_eq]; exact (a.pos t).isLt
                omega)) := by
            dsimp only [w0]
            rw [List.getElem_append_right (by simp; exact ht)]
            simp
          simp only [List.map_cons, List.filter_cons, decide_eq_true ht, List.filterMap_cons,
            hw0_t, id_eq]
          congr 1
        · have hw0_t : w0[(a.pos t).val]'(a.pos t).isLt = none := by
            dsimp only [w0]
            rw [List.getElem_append_left (by simp; omega)]
            simp
          simp only [List.map_cons, List.filter_cons, decide_eq_false ht, List.filterMap_cons,
            hw0_t, id_eq]
          exact ih
  have hfilter_eq : (permWord w0 a).filterMap id =
      idxFin.map (fun t : Fin n => x[(a.pos t).val - m]'(by
        have hlt : (a.pos t).val < m + x.length := by rw [← hn_eq]; exact (a.pos t).isLt
        omega)) := by
    have hmap : permWord w0 a = (List.finRange n).map (fun t : Fin n => w0[(a.pos t).val]'(a.pos t).isLt) := by
      apply List.ext_getElem
      · simp [permWord, n]
      · intro i h1 h2
        rw [permWord_getElem]
        simp [List.getElem_map, List.getElem_finRange]
    rw [hmap]
    exact hfilter_gen (List.finRange n)
  let ys : List ℕ := idxFin.map (fun t : Fin n => (a.pos t).val - m)
  have hys_pw : ys.Pairwise (· < ·) := by
    dsimp only [ys, idxFin]
    rw [List.pairwise_iff_getElem]
    intro i₁ i₂ h1 h2 hlt
    simp only [List.length_map, List.getElem_map] at h1 h2 ⊢
    let filt := (List.finRange n).filter (fun t : Fin n => decide (m ≤ (a.pos t).val))
    let t₁ := filt[i₁]'h1
    let t₂ := filt[i₂]'h2
    have hge1 : m ≤ (a.pos t₁).val := of_decide_eq_true (List.mem_filter.mp (List.getElem_mem h1)).2
    have hge2 : m ≤ (a.pos t₂).val := of_decide_eq_true (List.mem_filter.mp (List.getElem_mem h2)).2
    have hpw_filt : filt.Pairwise (fun u v : Fin n => u.val < v.val) := by
      refine List.Pairwise.filter _ ?_
      rw [List.pairwise_iff_getElem]
      intro a1 a2 ha1 ha2 halt
      simp [halt]
    rw [List.pairwise_iff_getElem] at hpw_filt
    have ht_lt : t₁.val < t₂.val := hpw_filt i₁ i₂ h1 h2 hlt
    have hnot_mid : ∀ t : Fin n, m ≤ (a.pos t).val → t.val = 0 ∨ s ≤ t.val + 1 := by
      intro t ht_ge
      by_cases ht0 : t.val = 0
      · exact Or.inl ht0
      · apply Or.inr
        by_contra hlt_s
        have h2t : 2 ≤ t.val + 1 := by omega
        have hle_s : t.val + 1 ≤ s := by omega
        have hle_m := hleft_le_m (t.val + 1) h2t hle_s
        rw [a.idx_succ_fin t] at hle_m
        omega
    rcases hnot_mid t₂ hge2 with ht2_0 | ht2_s
    · omega
    · rcases hnot_mid t₁ hge1 with ht1_0 | ht1_s
      · have ht1_eq : t₁ = ⟨0, hn_pos⟩ := Fin.ext ht1_0
        have hpos1 : (a.pos t₁).val = m := by rw [ht1_eq]; exact ha_zero_val
        have hne : t₁ ≠ t₂ := fun heq => by have := congrArg Fin.val heq; omega
        have hpos_ne : a.pos t₁ ≠ a.pos t₂ := fun heq => hne (a.inj heq)
        have hpos_vne : (a.pos t₁).val ≠ (a.pos t₂).val := fun hv => hpos_ne (Fin.ext hv)
        have hgoal : (a.pos t₁).val - m < (a.pos t₂).val - m := by omega
        simpa [t₁, t₂, filt] using hgoal
      · have hm_lt := hright_mono (t₁.val + 1) (t₂.val + 1) ht1_s (by omega) (by omega)
        rw [a.idx_succ_fin t₁, a.idx_succ_fin t₂] at hm_lt
        have hgoal : (a.pos t₁).val - m < (a.pos t₂).val - m := by omega
        simpa [t₁, t₂, filt] using hgoal
  have hys_perm : ys.Perm (List.range x.length) := by
    have hperm_fin : ((List.finRange n).map a.pos).Perm (List.finRange n) := by
      have hnd1 : ((List.finRange n).map a.pos).Nodup := (List.nodup_finRange n).map a.inj
      have hnd2 : (List.finRange n).Nodup := List.nodup_finRange n
      rw [List.perm_iff_count]
      intro q
      have hmem1 : q ∈ (List.finRange n).map a.pos :=
        List.mem_map.mpr ⟨a.invPos q, List.mem_finRange _, a.pos_invPos q⟩
      rw [List.count_eq_one_of_mem hnd1 hmem1, List.count_eq_one_of_mem hnd2 (List.mem_finRange q)]
    let pred : Fin n → Bool := fun p => decide (m ≤ p.val)
    let rhsIdx : List (Fin n) := (List.finRange n).filter pred
    let rhs : List ℕ := rhsIdx.map (fun p : Fin n => p.val - m)
    have hfilt_perm : (idxFin.map a.pos).Perm rhsIdx := by
      have h := hperm_fin.filter pred
      simpa [idxFin, rhsIdx, pred, List.filter_map, Function.comp_def] using h
    have hys_rhs : ys.Perm rhs := by
      simpa [ys, rhs, List.map_map, Function.comp_def] using
        hfilt_perm.map (fun p : Fin n => p.val - m)
    have hrhs_pw : rhs.Pairwise (· < ·) := by
      dsimp only [rhs, rhsIdx]
      rw [List.pairwise_iff_getElem]
      intro i₁ i₂ h1 h2 hlt
      simp only [List.length_map, List.getElem_map] at h1 h2 ⊢
      have hm1 := of_decide_eq_true (List.mem_filter.mp (List.getElem_mem h1)).2
      have hm2 := of_decide_eq_true (List.mem_filter.mp (List.getElem_mem h2)).2
      have hpw_filt : ((List.finRange n).filter pred).Pairwise (fun u v : Fin n => u.val < v.val) := by
        refine List.Pairwise.filter _ ?_
        rw [List.pairwise_iff_getElem]
        intro a1 a2 ha1 ha2 halt
        simp [halt]
      rw [List.pairwise_iff_getElem] at hpw_filt
      have hlt' := hpw_filt i₁ i₂ h1 h2 hlt
      have hlt'' : (rhsIdx[i₁]'h1).val < (rhsIdx[i₂]'h2).val := hlt'
      have hm1' : m ≤ (rhsIdx[i₁]'h1).val := hm1
      have hm2' : m ≤ (rhsIdx[i₂]'h2).val := hm2
      have hgoal : (rhsIdx[i₁]'h1).val - m < (rhsIdx[i₂]'h2).val - m := by omega
      simpa [rhsIdx, pred] using hgoal
    have hrhs_nd : rhs.Nodup := by
      rw [List.nodup_iff_pairwise_ne]
      exact hrhs_pw.imp (fun {_ _} h => Nat.ne_of_lt h)
    have hrng_nd : (List.range x.length).Nodup := List.nodup_range
    have hmem_iff : ∀ k : ℕ, k ∈ rhs ↔ k ∈ List.range x.length := by
      intro k
      simp only [rhs, rhsIdx, pred, List.mem_map, List.mem_filter, List.mem_finRange,
        true_and, decide_eq_true_eq, List.mem_range]
      constructor
      · rintro ⟨p, hp, rfl⟩
        have hlt := p.isLt
        omega
      · intro hk
        refine ⟨⟨m + k, by omega⟩, by simp, by simp⟩
    have hrhs_perm : rhs.Perm (List.range x.length) := by
      rw [List.perm_iff_count]
      intro k
      by_cases hk : k ∈ rhs
      · rw [List.count_eq_one_of_mem hrhs_nd hk,
          List.count_eq_one_of_mem hrng_nd ((hmem_iff k).mp hk)]
      · have hk2 : k ∉ List.range x.length := fun h => hk ((hmem_iff k).mpr h)
        rw [List.count_eq_zero_of_not_mem hk, List.count_eq_zero_of_not_mem hk2]
    exact hys_rhs.trans hrhs_perm
  have hys_eq : ys = List.range x.length :=
    list_eq_of_perm_of_pairwise_lt hys_perm hys_pw List.pairwise_lt_range
  change (permWord w0 a).filterMap id = x
  rw [hfilter_eq]
  apply List.ext_getElem
  · have hlen := congrArg List.length hys_eq
    simpa [ys] using hlen
  · intro i hi1 hi2
    simp only [List.getElem_map]
    have hith : (a.pos (idxFin[i]'(by simpa using hi1))).val - m = i := by
      have hys_lt : i < ys.length := by simpa [ys] using hi1
      have h1 : ys[i]'hys_lt =
          (List.range x.length)[i]'(by rw [List.length_range]; exact hi2) := by
        simp [hys_eq]
      rw [List.getElem_range] at h1
      simpa [ys] using h1
    congr 1

-- Every word over `Option α` is either all `none` or splits at its first `some b`.
private theorem split_prefix_none {α : Type} [DecidableEq α] (w : List (Option α)) :
    w = List.replicate (w.count none) none ∨
      ∃ (j : ℕ) (b : α) (u : List (Option α)),
        j ≤ w.count none ∧ w = List.replicate j none ++ some b :: u := by
  induction w with
  | nil => exact Or.inl rfl
  | cons σ xs ih =>
      cases σ with
      | some b =>
          exact Or.inr ⟨0, b, xs, Nat.zero_le _, by simp⟩
      | none =>
          have hcnt : (none :: xs).count (none : Option α) = xs.count none + 1 := by
            rw [List.count_cons_self]
          rcases ih with hxs | ⟨j, b, u, hj, hxs⟩
          · exact Or.inl (by rw [hcnt, List.replicate_succ, ← hxs])
          · exact Or.inr ⟨j + 1, b, u, by omega,
              by rw [List.replicate_succ, List.cons_append, ← hxs]⟩

/-- Polynomial-time `NFA`-universality reduction for `ABS` (`Lemma 4.8`):
`L(A) = Σ^* ↔ Univ-k-Bnd_ABS(absReduceNFA A k)`. -/
theorem absReduceNFA_pspace_reduction {Q α : Type} [Fintype Q] [DecidableEq Q] [DecidableEq α]
    (A : RS59NFA Q α) (k : ℕ) :
    (∀ x : List α, A.accepts x) ↔ jfaUnivBoundedABS (absReduceNFA A k) k := by
  let m := k / 2
  cases hnil : nfaAcceptsBool A [] with
  | false =>
      have hn_acc : ¬ A.accepts [] := by
        rw [← nfaAcceptsBool_eq_true_iff]
        simp [hnil]
      constructor
      · intro h
        exact False.elim (hn_acc (h []))
      · intro hbnd
        obtain ⟨a, hacc, _⟩ := hbnd []
        have hred : absReduceNFA A k = emptyNFA (AbsRedState Q m) (Option α) := by
          simp [absReduceNFA, m, hnil]
        rw [hred] at hacc
        exact False.elim (emptyNFA_not_accepts _ _ (permWord [] a) hacc)
  | true =>
      have hacc_nil : A.accepts [] := (nfaAcceptsBool_eq_true_iff A []).mp hnil
      have hred : absReduceNFA A k =
          sumNFA (absCountMismatchNFA α m)
            (sumNFA (absNonStartHeartsNFA A m) (absExactHeartsNFA α m)) := by
        simp [absReduceNFA, m, hnil]
      constructor
      · intro hUniv w
        by_cases hcnt : w.count (none : Option α) ≠ m
        · refine ⟨JumpSeq.id w.length, ?_, by simp⟩
          rw [hred, permWord_id, sumNFA_accepts_iff]
          exact Or.inl ((absCountMismatchNFA_accepts_iff m w).mpr hcnt)
        · have hcnt_eq : w.count (none : Option α) = m := Classical.not_not.mp hcnt
          rcases split_prefix_none w with hw_rep | ⟨j, b, u, hj, hw_eq⟩
          · refine ⟨JumpSeq.id w.length, ?_, by simp⟩
            rw [hred, permWord_id, sumNFA_accepts_iff, sumNFA_accepts_iff]
            exact Or.inr (Or.inr ((absExactHeartsNFA_accepts_iff m w).mpr
              (by rwa [hcnt_eq] at hw_rep)))
          · have hj_m : j ≤ m := hj.trans_eq hcnt_eq
            subst hw_eq
            have hj_lt : j < (List.replicate j (none : Option α) ++ some b :: u).length := by
              simp
            let p : Fin (List.replicate j (none : Option α) ++ some b :: u).length := ⟨j, hj_lt⟩
            let a := moveToFrontSeq
              (List.replicate j (none : Option α) ++ some b :: u).length p
            have hcost : jumpCostABS a ≤ k := by
              rw [moveToFrontSeq_abs_cost]
              dsimp only [p, m] at *
              omega
            have hpw : permWord (List.replicate j (none : Option α) ++ some b :: u) a =
                some b :: (List.replicate j none ++ u) := by
              rw [permWord_moveToFront]
              have hget : (List.replicate j (none : Option α) ++ some b :: u)[j]'hj_lt =
                  some b := by
                rw [List.getElem_append_right (by simp)]
                simp
              have htake : (List.replicate j (none : Option α) ++ some b :: u).take j =
                  List.replicate j none := by
                simp
              have hdrop : (List.replicate j (none : Option α) ++ some b :: u).drop (j + 1) = u := by
                rw [List.drop_append]
                simp
              dsimp only [p]
              rw [hget, htake, hdrop]
            have hcnt_pw : (permWord (List.replicate j (none : Option α) ++ some b :: u) a).count
                (none : Option α) = m := by
              have hperm := (permWord_perm (List.replicate j (none : Option α) ++ some b :: u) a).count_eq
                (none : Option α)
              omega
            refine ⟨a, ?_, hcost⟩
            rw [hred, sumNFA_accepts_iff, sumNFA_accepts_iff]
            refine Or.inr (Or.inl ((absNonStartHeartsNFA_accepts_iff A m _).mpr ?_))
            exact ⟨hcnt_pw, ⟨b, List.replicate j none ++ u, hpw⟩, hUniv _⟩
      · intro hBnd x
        by_cases hx : x = []
        · subst hx; exact hacc_nil
        · let w0 : List (Option α) := List.replicate m (none : Option α) ++ x.map some
          obtain ⟨a, hacc, hcost⟩ := hBnd w0
          have hcost_2m : jumpCostABS a ≤ 2 * m := by
            rw [jumpCostABS_eq_two_mul_backJumpCost] at hcost ⊢
            dsimp only [m]
            omega
          rw [hred, sumNFA_accepts_iff, sumNFA_accepts_iff] at hacc
          rcases hacc with hmis | hns | hex
          · have hcnt_pw : (permWord w0 a).count (none : Option α) = m := by
              rw [(permWord_perm w0 a).count_eq]
              simp [w0, List.count_eq_zero]
            exact False.elim (((absCountMismatchNFA_accepts_iff m (permWord w0 a)).mp hmis) hcnt_pw)
          · obtain ⟨_, ⟨b, u, hcons⟩, hA⟩ :=
              (absNonStartHeartsNFA_accepts_iff A m (permWord w0 a)).mp hns
            by_cases hm0 : m = 0
            · have ha0 : jumpCostABS a = 0 := by omega
              have ha_id := (jumpCostABS_eq_zero_iff a).mp ha0
              rw [ha_id, permWord_id] at hA
              have hfm_w0 : w0.filterMap (id : Option α → Option α) = x := by
                simp [w0, hm0]
              rwa [hfm_w0] at hA
            · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
              have hw0_pos : 0 < w0.length := by simp [w0]; omega
              have ha0_val : w0[(a.pos ⟨0, hw0_pos⟩).val]'(a.pos ⟨0, hw0_pos⟩).isLt = some b := by
                have h0_eq : (permWord w0 a)[0]'(by rw [permWord_length]; exact hw0_pos) = some b := by
                  simp [hcons]
                simpa [permWord_getElem] using h0_eq
              have ha_first : m ≤ (a.pos ⟨0, hw0_pos⟩).val := by
                by_contra hlt
                have hnone : w0[(a.pos ⟨0, hw0_pos⟩).val]'(a.pos ⟨0, hw0_pos⟩).isLt = none := by
                  dsimp only [w0]
                  rw [List.getElem_append_left (by simp; omega)]
                  simp
                rw [hnone] at ha0_val
                cases ha0_val
              have huniq := abs_reduce_backjump_unique hm1 hx ha_first hcost_2m
              rwa [huniq] at hA
          · have hrep := (absExactHeartsNFA_accepts_iff m (permWord w0 a)).mp hex
            have hlen := congrArg List.length hrep
            have hx_pos : 0 < x.length := List.length_pos_of_ne_nil hx
            simp only [permWord_length, w0, List.length_append, List.length_replicate,
              List.length_map] at hlen
            omega

/-! ### Part 1D: `REV` `PSPACE`-Hardness Reduction via `♡♠` (`Bool ⊕ α`, `Theorem 5.5`) -/

/-- State type of the polynomial-size `REV` `NFA`-universality reduction NFA (`♡` = `.inl false`,
`♠` = `.inl true`). -/
abbrev RevRedState (Q : Type) (m : ℕ) : Type :=
  (Fin (m + 2) ⊕ Fin (m + 2)) ⊕ ((Fin m × Bool) ⊕ Q)

-- Indicator for `♡` (`Sum.inl false`).
private def isHeartSym {α : Type} : Bool ⊕ α → Bool
  | .inl false => true
  | _ => false

-- Indicator for `♠` (`Sum.inl true`).
private def isSpadeSym {α : Type} : Bool ⊕ α → Bool
  | .inl true => true
  | _ => false

-- Alternating `(♡♠)^m` prefix over `Bool ⊕ α`.
private def hsPrefix (α : Type) : ℕ → List (Bool ⊕ α)
  | 0 => []
  | m + 1 => Sum.inl false :: Sum.inl true :: hsPrefix α m

-- Length of `hsPrefix α m` is `2 * m`.
private theorem hsPrefix_length (α : Type) (m : ℕ) : (hsPrefix α m).length = 2 * m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [hsPrefix, ih]; omega

-- `j`-th symbol of `hsPrefix α m` alternates `♡` at even indices and `♠` at odd indices.
private theorem hsPrefix_getElem {α : Type} (m j : ℕ) (hj : j < (hsPrefix α m).length) :
    (hsPrefix α m)[j]'hj = if j % 2 = 0 then .inl false else .inl true := by
  induction m generalizing j with
  | zero => simp [hsPrefix] at hj
  | succ m ih =>
      rcases j with _ | _ | j'
      · simp [hsPrefix]
      · simp [hsPrefix]
      · have hj' : j' < (hsPrefix α m).length := by simp [hsPrefix] at hj; omega
        have hi := ih j' hj'
        simpa [hsPrefix, show (j' + 2) % 2 = j' % 2 by omega] using hi

/-- Component 1 of `revReduceNFA`: accepts `w` iff `w.countP isHeartSym ≠ m ∨ w.countP isSpadeSym ≠ m`. -/
def revCountMismatchNFA (α : Type) (m : ℕ) : RS59NFA (Fin (m + 2) ⊕ Fin (m + 2)) (Bool ⊕ α) :=
  sumNFA (countNeNFA (Bool ⊕ α) isHeartSym m) (countNeNFA (Bool ⊕ α) isSpadeSym m)

/-- Acceptance characterization of `revCountMismatchNFA`. -/
theorem revCountMismatchNFA_accepts_iff {α : Type} (m : ℕ) (w : List (Bool ⊕ α)) :
    (revCountMismatchNFA α m).accepts w ↔
      w.countP (isHeartSym : Bool ⊕ α → Bool) ≠ m ∨
        w.countP (isSpadeSym : Bool ⊕ α → Bool) ≠ m := by
  unfold revCountMismatchNFA
  rw [sumNFA_accepts_iff, countNeNFA_accepts_iff, countNeNFA_accepts_iff]

/-- Component 2 of `revReduceNFA`: accepts `w` iff `w = (♡♠)^m ++ u.map .inr` with `u ∈ L(A)`. -/
def revPrefixANFA {Q α : Type} (A : RS59NFA Q α) (m : ℕ) :
    RS59NFA ((Fin m × Bool) ⊕ Q) (Bool ⊕ α) where
  start := fun s =>
    match s with
    | .inl (r, b) => decide (r.val = m - 1 ∧ b = false)
    | .inr q => decide (m = 0) && A.start q
  step := fun s σ s' =>
    match s, σ, s' with
    | .inl (r, false), .inl false, .inl (r', true) => decide (r' = r)
    | .inl (r, true), .inl true, .inl (r', false) => decide (0 < r.val ∧ r'.val + 1 = r.val)
    | .inl (r, true), .inl true, .inr q' => decide (r.val = 0) && A.start q'
    | .inr q, .inr a, .inr q' => A.step q a q'
    | _, _, _ => false
  accept := fun s =>
    match s with
    | .inl _ => false
    | .inr q => A.accept q

-- Post-prefix reachability in `revPrefixANFA` stays inside `Q` reading `.inr _` letters.
private theorem revPrefixANFA_reaches_inr {Q α : Type} (A : RS59NFA Q α) (m : ℕ) (q : Q)
    (w : List (Bool ⊕ α)) (s' : (Fin m × Bool) ⊕ Q) :
    (revPrefixANFA A m).reaches (.inr q) w s' ↔
      ∃ (q' : Q) (u : List α), s' = .inr q' ∧ w = u.map .inr ∧ A.reaches q u q' := by
  induction w generalizing q with
  | nil =>
      simp only [RS59NFA.reaches_nil]
      constructor
      · intro h; subst h; exact ⟨q, [], rfl, rfl, rfl⟩
      · rintro ⟨q', u, rfl, hu, hr⟩
        have hu0 : u = [] := List.map_eq_nil_iff.mp hu.symm
        subst hu0
        simp only [RS59NFA.reaches_nil] at hr
        rw [hr]
  | cons σ xs ih =>
      simp only [RS59NFA.reaches_cons]
      cases σ with
      | inl b =>
          constructor
          · rintro ⟨sm, hstep, _⟩
            cases sm <;> simp [revPrefixANFA] at hstep
          · rintro ⟨q', u, _, hu, _⟩
            cases u with
            | nil => simp at hu
            | cons a us => simp at hu
      | inr a =>
          constructor
          · rintro ⟨sm, hstep, hrest⟩
            cases sm with
            | inl _ => simp [revPrefixANFA] at hstep
            | inr qm =>
                obtain ⟨q', u, rfl, hxs, hr⟩ := (ih qm).mp hrest
                exact ⟨q', a :: u, rfl, by simp [hxs], qm, hstep, hr⟩
          · rintro ⟨q', u, rfl, hu, hr⟩
            cases u with
            | nil => simp at hu
            | cons a' us =>
                simp only [List.map_cons, List.cons.injEq, Sum.inr.injEq] at hu
                rcases hu with ⟨rfl, hxs⟩
                rw [RS59NFA.reaches_cons] at hr
                obtain ⟨qm, hAstep, hr'⟩ := hr
                exact ⟨.inr qm, by simpa [revPrefixANFA] using hAstep,
                  (ih qm).mpr ⟨q', us, rfl, hxs, hr'⟩⟩

-- Prefix reachability invariant from `.inl (r, phase)` to `.inr q'`.
private theorem revPrefixANFA_reaches_inl {Q α : Type} (A : RS59NFA Q α) (m : ℕ)
    (phase : Bool) (r : Fin m) (q' : Q) (w : List (Bool ⊕ α)) :
    (revPrefixANFA A m).reaches (.inl (r, phase)) w (.inr q') ↔
      ∃ u : List α,
        w = (if phase then .inl true :: hsPrefix α r.val else hsPrefix α (r.val + 1)) ++
          u.map .inr ∧
        ∃ q0 : Q, A.start q0 = true ∧ A.reaches q0 u q' := by
  induction w generalizing phase r with
  | nil =>
      simp only [RS59NFA.reaches_nil]
      constructor
      · intro h; cases h
      · rintro ⟨u, hu, _⟩
        have hlen := congrArg List.length hu
        cases phase <;> (simp [hsPrefix_length] at hlen; try omega)
  | cons σ xs ih =>
      simp only [RS59NFA.reaches_cons]
      cases phase with
      | false =>
          constructor
          · rintro ⟨sm, hstep, hrest⟩
            rcases sm with ⟨r', b'⟩ | qm
            · cases b' with
              | false => cases σ <;> simp [revPrefixANFA] at hstep
              | true =>
                  cases σ with
                  | inr _ => simp [revPrefixANFA] at hstep
                  | inl c =>
                      cases c with
                      | true => simp [revPrefixANFA] at hstep
                      | false =>
                          have hr' : r' = r := by simpa [revPrefixANFA] using hstep
                          subst hr'
                          obtain ⟨u, hxs, hA⟩ := (ih true r').mp hrest
                          exact ⟨u, by simpa [hsPrefix] using hxs, hA⟩
            · cases σ <;> simp [revPrefixANFA] at hstep
          · rintro ⟨u, hcons, q0, h0, hreach⟩
            simp only [Bool.false_eq_true, ↓reduceIte, hsPrefix, List.cons_append,
              List.cons.injEq] at hcons
            rcases hcons with ⟨rfl, hxs⟩
            refine ⟨.inl (r, true), by simp [revPrefixANFA], (ih true r).mpr ?_⟩
            exact ⟨u, by simpa using hxs, q0, h0, hreach⟩
      | true =>
          constructor
          · rintro ⟨sm, hstep, hrest⟩
            rcases sm with ⟨r', b'⟩ | qm
            · cases b' with
              | true => cases σ <;> simp [revPrefixANFA] at hstep
              | false =>
                  cases σ with
                  | inr _ => simp [revPrefixANFA] at hstep
                  | inl c =>
                      cases c with
                      | false => simp [revPrefixANFA] at hstep
                      | true =>
                          simp only [revPrefixANFA, decide_eq_true_eq] at hstep
                          rcases hstep with ⟨hr_pos, hr_eq⟩
                          obtain ⟨u, hxs, hA⟩ := (ih false r').mp hrest
                          refine ⟨u, ?_, hA⟩
                          simpa [show r'.val + 1 = r.val by omega] using hxs
            · cases σ with
              | inr _ => simp [revPrefixANFA] at hstep
              | inl c =>
                  cases c with
                  | false => simp [revPrefixANFA] at hstep
                  | true =>
                      simp only [revPrefixANFA, Bool.and_eq_true, decide_eq_true_eq] at hstep
                      rcases hstep with ⟨hr0, h0⟩
                      obtain ⟨qf, u, hqf, hxs, hreach⟩ :=
                        (revPrefixANFA_reaches_inr A m qm xs (.inr q')).mp hrest
                      rcases Sum.inr.inj hqf with rfl
                      exact ⟨u, by simp [hr0, hsPrefix, hxs], qm, h0, hreach⟩
          · rintro ⟨u, hcons, q0, h0, hreach⟩
            simp only [↓reduceIte, List.cons_append, List.cons.injEq] at hcons
            rcases hcons with ⟨rfl, hxs⟩
            by_cases hr0 : r.val = 0
            · have hxs' : xs = u.map .inr := by simpa [hr0, hsPrefix] using hxs
              refine ⟨.inr q0, by simp [revPrefixANFA, hr0, h0], ?_⟩
              exact (revPrefixANFA_reaches_inr A m q0 xs (.inr q')).mpr ⟨q', u, rfl, hxs', hreach⟩
            · have hrm : r.val - 1 < m := by omega
              let r' : Fin m := ⟨r.val - 1, hrm⟩
              refine ⟨.inl (r', false), by simp [revPrefixANFA, r']; omega, (ih false r').mpr ?_⟩
              exact ⟨u, by simpa [r', show r'.val + 1 = r.val by dsimp only [r']; omega] using hxs,
                q0, h0, hreach⟩

/-- `(revPrefixANFA A m).accepts w ↔ ∃ u, w = hsPrefix α m ++ u.map .inr ∧ A.accepts u`. -/
theorem revPrefixANFA_accepts_iff {Q α : Type} (A : RS59NFA Q α) (m : ℕ) (w : List (Bool ⊕ α)) :
    (revPrefixANFA A m).accepts w ↔ ∃ u : List α, w = hsPrefix α m ++ u.map .inr ∧ A.accepts u := by
  unfold RS59NFA.accepts
  constructor
  · rintro ⟨s0, s1, h0, hreach, hacc⟩
    cases s1 with
    | inl _ => simp [revPrefixANFA] at hacc
    | inr q1 =>
        have hq1 : A.accept q1 = true := by simpa [revPrefixANFA] using hacc
        cases s0 with
        | inl p0 =>
            rcases p0 with ⟨r0, b0⟩
            simp only [revPrefixANFA, decide_eq_true_eq] at h0
            rcases h0 with ⟨hr0, rfl⟩
            obtain ⟨u, hw, q0, hA0, hAr⟩ :=
              (revPrefixANFA_reaches_inl A m false r0 q1 w).mp hreach
            have hm_pos : 0 < m := Fin.pos r0
            have hw' : w = hsPrefix α m ++ u.map .inr := by
              simpa [show r0.val + 1 = m by omega] using hw
            exact ⟨u, hw', q0, q1, hA0, hAr, hq1⟩
        | inr q0 =>
            simp only [revPrefixANFA, Bool.and_eq_true, decide_eq_true_eq] at h0
            rcases h0 with ⟨hm0, hA0⟩
            obtain ⟨qf, u, hqf, hw, hAr⟩ :=
              (revPrefixANFA_reaches_inr A m q0 w (.inr q1)).mp hreach
            rcases Sum.inr.inj hqf with rfl
            exact ⟨u, by simpa [hm0, hsPrefix] using hw, q0, q1, hA0, hAr, hq1⟩
  · rintro ⟨u, rfl, q0, q1, hA0, hAr, hA1⟩
    cases m with
    | zero =>
        refine ⟨.inr q0, .inr q1, by simp [revPrefixANFA, hA0], ?_, by simpa [revPrefixANFA] using hA1⟩
        exact (revPrefixANFA_reaches_inr A 0 q0 _ (.inr q1)).mpr
          ⟨q1, u, rfl, by simp [hsPrefix], hAr⟩
    | succ m' =>
        let r0 : Fin (m' + 1) := ⟨m', Nat.lt_succ_self m'⟩
        refine ⟨.inl (r0, false), .inr q1, by simp [revPrefixANFA, r0], ?_,
          by simpa [revPrefixANFA] using hA1⟩
        exact (revPrefixANFA_reaches_inl A (m' + 1) false r0 q1 _).mpr
          ⟨u, by simp [r0], q0, hA0, hAr⟩

/-- Polynomial-size `REV` `NFA`-universality reduction automaton over `Bool ⊕ α` (`Theorem 5.5`). -/
def revReduceNFA {Q α : Type} [Fintype Q] [DecidableEq Q] (A : RS59NFA Q α) (k : ℕ) :
    RS59NFA (RevRedState Q (k / 2)) (Bool ⊕ α) :=
  if nfaAcceptsBool A [] then
    sumNFA (revCountMismatchNFA α (k / 2)) (revPrefixANFA A (k / 2))
  else
    emptyNFA (RevRedState Q (k / 2)) (Bool ⊕ α)

/-- Exact state-count bound for `revReduceNFA`: `4 * (k / 2) + 4 + |Q|`. -/
theorem revReduceNFA_card {Q : Type} [Fintype Q] (k : ℕ) :
    Fintype.card (RevRedState Q (k / 2)) = 4 * (k / 2) + 4 + Fintype.card Q := by
  simp only [RevRedState, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool]
  omega

-- Strict monotone endofunction on `[0, L)` is the identity.
private theorem strictMono_lt_eq_id (L : ℕ) (f : ℕ → ℕ)
    (hmono : ∀ i j, i < j → j < L → f i < f j)
    (hlt : ∀ i, i < L → f i < L) : ∀ i, i < L → f i = i := by
  have hge : ∀ i, i < L → i ≤ f i := by
    intro i hi
    induction i with
    | zero => exact Nat.zero_le _
    | succ t ih =>
        have h1 := hmono t (t + 1) (Nat.lt_succ_self t) hi
        have h2 := ih (by omega)
        omega
  have hle : ∀ d i, i < L → L - 1 - i = d → f i ≤ i := by
    intro d
    induction d with
    | zero => intro i hi hd; have := hlt i hi; omega
    | succ d ih =>
        intro i hi hd
        have h1 : i + 1 < L := by omega
        have h2 := hmono i (i + 1) (Nat.lt_succ_self i) h1
        have h3 := ih (i + 1) h1 (by omega)
        omega
  intro i hi
  exact Nat.le_antisymm (hle (L - 1 - i) i hi rfl) (hge i hi)

-- Interleaves two equal-length lists element-by-element.
private def interleaveList {β : Type} : List β → List β → List β
  | x :: xs, y :: ys => x :: y :: interleaveList xs ys
  | _, _ => []

private theorem interleaveList_length {β : Type} (xs ys : List β) (hlen : xs.length = ys.length) :
    (interleaveList xs ys).length = 2 * xs.length := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons _ _ => simp at hlen
  | cons x xs ih =>
      cases ys with
      | nil => simp at hlen
      | cons y ys =>
          simp only [interleaveList, List.length_cons] at hlen ⊢
          have := ih ys (by omega)
          omega

private theorem mem_interleaveList {β : Type} (xs ys : List β) (hlen : xs.length = ys.length)
    (z : β) : z ∈ interleaveList xs ys ↔ z ∈ xs ∨ z ∈ ys := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => simp [interleaveList]
      | cons _ _ => simp at hlen
  | cons x xs ih =>
      cases ys with
      | nil => simp at hlen
      | cons y ys =>
          simp only [List.length_cons] at hlen
          have h := ih ys (by omega)
          simp only [interleaveList, List.mem_cons]
          constructor
          · rintro (rfl | rfl | hm)
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr (Or.inl rfl)
            · rcases h.mp hm with hm1 | hm2
              · exact Or.inl (Or.inr hm1)
              · exact Or.inr (Or.inr hm2)
          · rintro ((rfl | hm1) | (rfl | hm2))
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (h.mpr (Or.inl hm1)))
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (h.mpr (Or.inr hm2)))

private theorem nodup_interleaveList {β : Type} (xs ys : List β) (hlen : xs.length = ys.length)
    (h1 : xs.Nodup) (h2 : ys.Nodup) (hdisj : ∀ z, z ∈ xs → z ∉ ys) :
    (interleaveList xs ys).Nodup := by
  induction xs generalizing ys with
  | nil => simp [interleaveList]
  | cons x xs ih =>
      cases ys with
      | nil => simp at hlen
      | cons y ys =>
          simp only [List.length_cons] at hlen
          have hxy : x ≠ y := fun heq => hdisj x (List.mem_cons_self) (heq ▸ List.mem_cons_self)
          have hnd_x := List.nodup_cons.mp h1
          have hnd_y := List.nodup_cons.mp h2
          have hmem := mem_interleaveList xs ys (by omega)
          have htail := ih ys (by omega) hnd_x.2 hnd_y.2 (fun z hz hzy =>
            hdisj z (List.mem_cons_of_mem x hz) (List.mem_cons_of_mem y hzy))
          refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, htail⟩⟩
          · simp only [List.mem_cons]
            rintro (rfl | hm)
            · exact hxy rfl
            · rcases (hmem x).mp hm with hx1 | hx2
              · exact hnd_x.1 hx1
              · exact hdisj x List.mem_cons_self (List.mem_cons_of_mem y hx2)
          · intro hm
            rcases (hmem y).mp hm with hy1 | hy2
            · exact hdisj y (List.mem_cons_of_mem x hy1) List.mem_cons_self
            · exact hnd_y.1 hy2

private theorem map_interleaveList_hsPrefix {α β : Type} (f : β → Bool ⊕ α) (xs ys : List β)
    (hlen : xs.length = ys.length)
    (hx : ∀ x ∈ xs, f x = .inl false) (hy : ∀ y ∈ ys, f y = .inl true) :
    (interleaveList xs ys).map f = hsPrefix α xs.length := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => rfl
      | cons _ _ => simp at hlen
  | cons x xs ih =>
      cases ys with
      | nil => simp at hlen
      | cons y ys =>
          simp only [List.length_cons] at hlen
          have hfx := hx x List.mem_cons_self
          have hfy := hy y List.mem_cons_self
          have hrest := ih ys (by omega)
            (fun z hz => hx z (List.mem_cons_of_mem _ hz))
            (fun z hz => hy z (List.mem_cons_of_mem _ hz))
          simp only [interleaveList, List.map_cons, List.length_cons, hsPrefix, hfx, hfy, hrest]

-- Helper converting a `Nodup` full-length index ordering list into a `JumpSeq`.
private def jumpSeqOfOrder {n : ℕ} (order : List (Fin n)) (hlen : order.length = n)
    (hnd : order.Nodup) : JumpSeq n where
  pos := fun i => order[i.val]'(by omega)
  inj := by
    intro i j hij
    by_contra hne
    have hpw : order.Pairwise (· ≠ ·) := List.nodup_iff_pairwise_ne.mp hnd
    rw [List.pairwise_iff_getElem] at hpw
    rcases Nat.lt_trichotomy i.val j.val with hlt | heq | hgt
    · exact (hpw i.val j.val (by omega) (by omega) hlt) hij
    · exact hne (Fin.ext heq)
    · exact (hpw j.val i.val (by omega) (by omega) hgt) hij.symm

-- Partition count sum over `Bool ⊕ α`: every element is heart, spade, or right.
private theorem sum_counts_eq_length {α : Type} (w : List (Bool ⊕ α)) :
    w.countP isHeartSym + w.countP isSpadeSym + w.countP Sum.isRight = w.length := by
  induction w with
  | nil => rfl
  | cons σ xs ih =>
      rcases σ with b | a
      · cases b <;> simp [isHeartSym, isSpadeSym, List.countP_cons] <;> omega
      · simp [isHeartSym, isSpadeSym, List.countP_cons]; omega

-- `map (fun i : Fin w.length => w[i.val]) (List.finRange w.length) = w`.
private theorem map_finRange_getElem {β : Type} (w : List β) :
    (List.finRange w.length).map (fun i : Fin w.length => w[i.val]'i.isLt) = w := by
  apply List.ext_getElem <;> simp

-- Translates a list of `.isRight` indices into `.inr`-mapped payload symbols.
private theorem map_isRight_eq_map_inr {α : Type} (w : List (Bool ⊕ α)) :
    ∀ L : List (Fin w.length), (∀ z ∈ L, (w[z.val]'z.isLt).isRight = true) →
      L.map (fun z : Fin w.length => w[z.val]'z.isLt) =
        (L.filterMap (fun z : Fin w.length =>
          match w[z.val]'z.isLt with | .inr x => some x | .inl _ => none)).map .inr := by
  intro L hL
  induction L with
  | nil => simp
  | cons z zs ih =>
      have hz := hL z List.mem_cons_self
      cases hσ : w[z.val] with
      | inl _ => simp [hσ] at hz
      | inr x =>
          simp only [List.map_cons, List.filterMap_cons, hσ]
          congr 1
          exact ih (fun z' hz' => hL z' (List.mem_cons_of_mem z hz'))

-- Count `isHeartSym` and `isSpadeSym` in `♠^m ++ ♡^m ++ x.map .inr`.
private theorem rev_witness_counts {α : Type} (m : ℕ) (x : List α) :
    let w0 : List (Bool ⊕ α) :=
      List.replicate m (.inl true) ++ List.replicate m (.inl false) ++ x.map .inr
    w0.countP isHeartSym = m ∧ w0.countP isSpadeSym = m := by
  intro w0
  have h1 : (List.replicate m (Sum.inl true : Bool ⊕ α)).countP isHeartSym = 0 := by
    rw [List.countP_replicate]; simp [isHeartSym]
  have h2 : (List.replicate m (Sum.inl false : Bool ⊕ α)).countP isHeartSym = m := by
    rw [List.countP_replicate]; simp [isHeartSym]
  have h3 : (x.map (Sum.inr : α → Bool ⊕ α)).countP isHeartSym = 0 := by
    simp [List.countP_map, Function.comp_def, isHeartSym]
  have s1 : (List.replicate m (Sum.inl true : Bool ⊕ α)).countP isSpadeSym = m := by
    rw [List.countP_replicate]; simp [isSpadeSym]
  have s2 : (List.replicate m (Sum.inl false : Bool ⊕ α)).countP isSpadeSym = 0 := by
    rw [List.countP_replicate]; simp [isSpadeSym]
  have s3 : (x.map (Sum.inr : α → Bool ⊕ α)).countP isSpadeSym = 0 := by
    simp [List.countP_map, Function.comp_def, isSpadeSym]
  constructor
  · simp [w0, List.countP_append, h1, h2, h3]
  · simp [w0, List.countP_append, s1, s2, s3]

-- Pointwise lookup lemma for the `REV` hardness witness `♠^m ++ ♡^m ++ x.map .inr`.
private theorem rev_witness_getElem {α : Type} (m : ℕ) (x : List α) (j : ℕ)
    (hj : j < (List.replicate m (Sum.inl true : Bool ⊕ α) ++
      List.replicate m (Sum.inl false : Bool ⊕ α) ++
      x.map (Sum.inr : α → Bool ⊕ α)).length) :
    (List.replicate m (Sum.inl true : Bool ⊕ α) ++
      List.replicate m (Sum.inl false : Bool ⊕ α) ++
      x.map (Sum.inr : α → Bool ⊕ α))[j]'hj =
      if _ : j < m then Sum.inl true
      else if _ : j < 2 * m then Sum.inl false
      else Sum.inr (x[j - 2 * m]'(by simp at hj; omega)) := by
  simp only [List.length_append, List.length_replicate, List.length_map] at hj
  by_cases h1 : j < m
  · simp only [h1, ↓reduceDIte]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
    simp
  · by_cases h2 : j < 2 * m
    · simp only [h1, h2, ↓reduceDIte]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
      simp
    · simp only [h1, h2, ↓reduceDIte]
      rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_append, List.length_replicate, List.getElem_map]
      congr 2; omega

/-- Polynomial-time `NFA`-universality reduction for `REV` (`Theorem 5.5`):
`L(A) = Σ^* ↔ Univ-k-Bnd_REV(revReduceNFA A k)`. -/
theorem revReduceNFA_pspace_reduction {Q α : Type} [Fintype Q] [DecidableEq Q]
    (A : RS59NFA Q α) (k : ℕ) :
    (∀ x : List α, A.accepts x) ↔ jfaUnivBoundedREV (revReduceNFA A k) k := by
  let m := k / 2
  cases hnil : nfaAcceptsBool A [] with
  | false =>
      have hn_acc : ¬ A.accepts [] := by
        rw [← nfaAcceptsBool_eq_true_iff]
        simp [hnil]
      constructor
      · intro h; exact False.elim (hn_acc (h []))
      · intro hbnd
        obtain ⟨a, hacc, _⟩ := hbnd []
        have hred : revReduceNFA A k = emptyNFA (RevRedState Q m) (Bool ⊕ α) := by
          simp [revReduceNFA, m, hnil]
        rw [hred] at hacc
        exact False.elim (emptyNFA_not_accepts _ _ (permWord [] a) hacc)
  | true =>
      have hacc_nil : A.accepts [] := (nfaAcceptsBool_eq_true_iff A []).mp hnil
      have hred : revReduceNFA A k = sumNFA (revCountMismatchNFA α m) (revPrefixANFA A m) := by
        simp [revReduceNFA, m, hnil]
      constructor
      · intro hUniv w
        by_cases hcnt : w.countP (isHeartSym : Bool ⊕ α → Bool) ≠ m ∨
            w.countP (isSpadeSym : Bool ⊕ α → Bool) ≠ m
        · refine ⟨JumpSeq.id w.length, ?_, by simp [jumpCostREV_id]⟩
          rw [hred, permWord_id, sumNFA_accepts_iff]
          exact Or.inl ((revCountMismatchNFA_accepts_iff m w).mpr hcnt)
        · have hc0 : w.countP (isHeartSym : Bool ⊕ α → Bool) = m :=
            Classical.not_not.mp (fun hn => hcnt (Or.inl hn))
          have hc1 : w.countP (isSpadeSym : Bool ⊕ α → Bool) = m :=
            Classical.not_not.mp (fun hn => hcnt (Or.inr hn))
          let heartIdx := (List.finRange w.length).filter (fun i : Fin w.length => isHeartSym w[i.val])
          let spadeIdx := (List.finRange w.length).filter (fun i : Fin w.length => isSpadeSym w[i.val])
          let restIdx := (List.finRange w.length).filter (fun i : Fin w.length => w[i.val].isRight)
          have hlen_filter : ∀ (p : Bool ⊕ α → Bool),
              ((List.finRange w.length).filter (fun i : Fin w.length => p w[i.val])).length =
                w.countP p := by
            intro p
            rw [← List.countP_eq_length_filter]
            have h1 : (List.finRange w.length).countP (fun i : Fin w.length => p w[i.val]) =
                ((List.finRange w.length).map (fun i : Fin w.length => w[i.val])).countP p := by
              rw [List.countP_map]; rfl
            rw [h1, map_finRange_getElem]
          have hlen_h : heartIdx.length = m := by rw [hlen_filter isHeartSym, hc0]
          have hlen_s : spadeIdx.length = m := by rw [hlen_filter isSpadeSym, hc1]
          have hlen_r : restIdx.length + 2 * m = w.length := by
            have := sum_counts_eq_length w
            rw [hlen_filter Sum.isRight, hc0, hc1] at *
            omega
          let preIdx := interleaveList heartIdx spadeIdx
          let order := preIdx ++ restIdx
          have hlen_pre : preIdx.length = 2 * m := by
            dsimp only [preIdx]
            rw [interleaveList_length heartIdx spadeIdx (by omega), hlen_h]
          have hlen_order : order.length = w.length := by
            dsimp only [order]
            rw [List.length_append, hlen_pre]
            omega
          have hnd_h : heartIdx.Nodup := (List.nodup_finRange w.length).filter _
          have hnd_s : spadeIdx.Nodup := (List.nodup_finRange w.length).filter _
          have hnd_r : restIdx.Nodup := (List.nodup_finRange w.length).filter _
          have hnd_pre : preIdx.Nodup := by
            refine nodup_interleaveList heartIdx spadeIdx (by omega) hnd_h hnd_s ?_
            intro z hz1 hz2
            have hz1' := (List.mem_filter.mp hz1).2
            have hz2' := (List.mem_filter.mp hz2).2
            cases hσ : w[z.val] with
            | inl b => cases b <;> simp [hσ, isHeartSym, isSpadeSym] at hz1' hz2'
            | inr _ => simp [hσ, isHeartSym] at hz1'
          have hnd_order : order.Nodup := by
            refine List.nodup_append.mpr ⟨hnd_pre, hnd_r, ?_⟩
            intro z₁ hz1 z₂ hz2 heq
            subst heq
            have hmem := (mem_interleaveList heartIdx spadeIdx (by omega) z₁).mp hz1
            have hz2' := (List.mem_filter.mp hz2).2
            rcases hmem with hz_h | hz_s
            · have hz1' := (List.mem_filter.mp hz_h).2
              cases hσ : w[z₁.val] with
              | inl _ => simp [hσ] at hz2'
              | inr _ => simp [hσ, isHeartSym] at hz1'
            · have hz1' := (List.mem_filter.mp hz_s).2
              cases hσ : w[z₁.val] with
              | inl _ => simp [hσ] at hz2'
              | inr _ => simp [hσ, isSpadeSym] at hz1'
          let a := jumpSeqOfOrder order hlen_order hnd_order
          have hmap_w : permWord w a = order.map (fun i : Fin w.length => w[i.val]) := by
            apply List.ext_getElem
            · simp [permWord, hlen_order]
            · intro i h1 h2
              rw [permWord_getElem]
              simp [a, jumpSeqOfOrder]
          have hpre_map : preIdx.map (fun i : Fin w.length => w[i.val]) = hsPrefix α m := by
            have := map_interleaveList_hsPrefix (fun i : Fin w.length => w[i.val])
              heartIdx spadeIdx (by omega)
              (fun z hz => by
                have hz' := (List.mem_filter.mp hz).2
                cases hσ : w[z.val] with
                | inl b => cases b <;> simp [hσ, isHeartSym] at hz' ⊢
                | inr _ => simp [hσ, isHeartSym] at hz')
              (fun z hz => by
                have hz' := (List.mem_filter.mp hz).2
                cases hσ : w[z.val] with
                | inl b => cases b <;> simp [hσ, isSpadeSym] at hz' ⊢
                | inr _ => simp [hσ, isSpadeSym] at hz')
            simpa [preIdx, hlen_h] using this
          obtain ⟨u, hu⟩ : ∃ u : List α,
              restIdx.map (fun i : Fin w.length => w[i.val]) = u.map .inr := by
            refine ⟨_, map_isRight_eq_map_inr w restIdx ?_⟩
            intro z hz
            exact of_decide_eq_true (by simpa using (List.mem_filter.mp hz).2)
          have hpw_eq : permWord w a = hsPrefix α m ++ u.map .inr := by
            rw [hmap_w]
            simp only [order, List.map_append, hpre_map, hu]
          have hrest_pw : restIdx.Pairwise (fun i j : Fin w.length => i.val < j.val) := by
            refine List.Pairwise.filter _ ?_
            rw [List.pairwise_iff_getElem]
            intro i₁ i₂ hi1 hi2 halt
            simp [halt]
          have hno_turn : ∀ i : Fin w.length, 2 * m < i.val → isTurnIdx a i = false := by
            intro i hi
            have h1_lt : a.idx i.val < a.idx (i.val + 1) := by
              let p1 : Fin w.length := ⟨i.val - 1, by omega⟩
              have hp1_succ : a.idx i.val = (a.pos p1).val + 1 := by
                have h := a.idx_succ_fin p1
                simpa [p1, show i.val - 1 + 1 = i.val by omega] using h
              have hp2_succ : a.idx (i.val + 1) = (a.pos i).val + 1 := a.idx_succ_fin i
              have hpos1 : a.pos p1 = restIdx[i.val - 1 - 2 * m]'(by omega) := by
                dsimp only [a, jumpSeqOfOrder, order, p1]
                rw [List.getElem_append_right (by rw [hlen_pre]; omega)]
                simp [hlen_pre]
              have hpos2 : a.pos i = restIdx[i.val - 2 * m]'(by omega) := by
                dsimp only [a, jumpSeqOfOrder, order]
                rw [List.getElem_append_right (by rw [hlen_pre]; omega)]
                simp [hlen_pre]
              have hlt_r := (List.pairwise_iff_getElem.mp hrest_pw)
                (i.val - 1 - 2 * m) (i.val - 2 * m) (by omega) (by omega) (by omega)
              rw [hp1_succ, hp2_succ, hpos1, hpos2]
              omega
            have h2_lt : a.idx (i.val + 1) < a.idx (i.val + 2) := by
              have hp2_succ : a.idx (i.val + 1) = (a.pos i).val + 1 := a.idx_succ_fin i
              by_cases hlast : i.val + 1 = w.length
              · rw [show i.val + 2 = w.length + 1 by omega, a.idx_succ_n, hp2_succ]
                omega
              · let p3 : Fin w.length := ⟨i.val + 1, by omega⟩
                have hp3_succ : a.idx (i.val + 2) = (a.pos p3).val + 1 := by
                  simpa [p3] using a.idx_succ_fin p3
                have hpos2 : a.pos i = restIdx[i.val - 2 * m]'(by omega) := by
                  dsimp only [a, jumpSeqOfOrder, order]
                  rw [List.getElem_append_right (by rw [hlen_pre]; omega)]
                  simp [hlen_pre]
                have hpos3 : a.pos p3 = restIdx[i.val + 1 - 2 * m]'(by omega) := by
                  dsimp only [a, jumpSeqOfOrder, order, p3]
                  rw [List.getElem_append_right (by rw [hlen_pre]; omega)]
                  simp [hlen_pre]
                have hlt_r := (List.pairwise_iff_getElem.mp hrest_pw)
                  (i.val - 2 * m) (i.val + 1 - 2 * m) (by omega) (by omega) (by omega)
                rw [hp2_succ, hp3_succ, hpos2, hpos3]
                omega
            have hnot1 : ¬ a.idx (i.val + 2) < a.idx (i.val + 1) := by omega
            have hnot2 : ¬ a.idx (i.val + 1) < a.idx i.val := by omega
            simp only [isTurnIdx, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
              decide_eq_false_iff_not]
            exact ⟨Or.inr hnot1, Or.inl hnot2⟩
          have hcard_le : jumpCostREV a ≤ 2 * m + 1 := by
            unfold jumpCostREV
            have hsub : Finset.univ.filter (fun i : Fin w.length => isTurnIdx a i = true) ⊆
                Finset.univ.filter (fun i : Fin w.length => i.val < 2 * m + 1) := by
              intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
              by_contra hge
              have hfalse := hno_turn i (by omega)
              rw [hfalse] at hi
              cases hi
            have hinj : (Finset.univ.filter (fun i : Fin w.length => i.val < 2 * m + 1)).card ≤
                (Finset.range (2 * m + 1)).card := by
              refine Finset.card_le_card_of_injOn Fin.val ?_ ?_
              · intro i hi
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_coe] at hi
                simp only [Finset.mem_coe, Finset.mem_range]
                exact hi
              · intro i _ j _ heq
                exact Fin.ext heq
            rw [Finset.card_range] at hinj
            exact le_trans (Finset.card_le_card hsub) hinj
          obtain ⟨r, hr⟩ := remark5_2_jumpCostREV_even a
          have hcost : jumpCostREV a ≤ k := by dsimp only [m] at *; omega
          refine ⟨a, ?_, hcost⟩
          rw [hred, sumNFA_accepts_iff]
          exact Or.inr ((revPrefixANFA_accepts_iff A m (permWord w a)).mpr
            ⟨u, hpw_eq, hUniv u⟩)
      · intro hBnd x
        by_cases hx : x = []
        · subst hx; exact hacc_nil
        · let w0 : List (Bool ⊕ α) :=
            List.replicate m (.inl true) ++ List.replicate m (.inl false) ++ x.map .inr
          obtain ⟨a, hacc, hcost⟩ := hBnd w0
          obtain ⟨r, hr⟩ := remark5_2_jumpCostREV_even a
          have hcost_2m : jumpCostREV a ≤ 2 * m := by dsimp only [m] at *; omega
          have hw0_len : w0.length = 2 * m + x.length := by
            simp [w0, List.length_append, List.length_replicate, List.length_map]
            omega
          have hw0_c := rev_witness_counts m x
          rw [hred, sumNFA_accepts_iff] at hacc
          rcases hacc with hmis | hpre
          · have hpw_perm := permWord_perm w0 a
            have hc0 : (permWord w0 a).countP (isHeartSym : Bool ⊕ α → Bool) = m := by
              rw [hpw_perm.countP_eq]; exact hw0_c.1
            have hc1 : (permWord w0 a).countP (isSpadeSym : Bool ⊕ α → Bool) = m := by
              rw [hpw_perm.countP_eq]; exact hw0_c.2
            rcases (revCountMismatchNFA_accepts_iff m (permWord w0 a)).mp hmis with hne | hne
            · exact False.elim (hne hc0)
            · exact False.elim (hne hc1)
          · obtain ⟨u, hpw, hAu⟩ := (revPrefixANFA_accepts_iff A m (permWord w0 a)).mp hpre
            by_cases hm0 : m = 0
            · have ha0 : jumpCostREV a = 0 := by omega
              have ha_id := (jumpCostREV_eq_zero_iff a).mp ha0
              rw [ha_id, permWord_id] at hpw
              have hm_eq : w0 = x.map .inr := by simp [w0, hm0]
              have hhs0 : hsPrefix α m = [] := by simp [hm0, hsPrefix]
              rw [hm_eq, hhs0, List.nil_append] at hpw
              have hux : x = u := List.map_injective_iff.mpr Sum.inr_injective hpw
              rwa [hux]
            · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
              have hx_pos : 0 < x.length := List.length_pos_of_ne_nil hx
              have hux_len : u.length = x.length := by
                have hl := congrArg List.length hpw
                simp only [permWord_length, hw0_len, List.length_append, hsPrefix_length,
                  List.length_map] at hl
                omega
              have hw0_spade : ∀ p : Fin w0.length,
                  w0[p.val]'p.isLt = .inl true → p.val < m := by
                intro p hp
                change (List.replicate m (Sum.inl true : Bool ⊕ α) ++
                  List.replicate m (Sum.inl false : Bool ⊕ α) ++
                  x.map (Sum.inr : α → Bool ⊕ α))[p.val]'p.isLt = Sum.inl true at hp
                rw [rev_witness_getElem] at hp
                by_cases h1 : p.val < m
                · exact h1
                · exfalso
                  by_cases h2 : p.val < 2 * m <;> simp [h1, h2] at hp
              have hw0_heart : ∀ p : Fin w0.length,
                  w0[p.val]'p.isLt = .inl false → m ≤ p.val ∧ p.val < 2 * m := by
                intro p hp
                change (List.replicate m (Sum.inl true : Bool ⊕ α) ++
                  List.replicate m (Sum.inl false : Bool ⊕ α) ++
                  x.map (Sum.inr : α → Bool ⊕ α))[p.val]'p.isLt = Sum.inl false at hp
                rw [rev_witness_getElem] at hp
                by_cases h1 : p.val < m
                · simp [h1] at hp
                · by_cases h2 : p.val < 2 * m
                  · exact ⟨by omega, h2⟩
                  · simp [h1, h2] at hp
              have hw0_inr : ∀ p : Fin w0.length, ∀ y : α,
                  w0[p.val]'p.isLt = .inr y → 2 * m ≤ p.val := by
                intro p y hp
                change (List.replicate m (Sum.inl true : Bool ⊕ α) ++
                  List.replicate m (Sum.inl false : Bool ⊕ α) ++
                  x.map (Sum.inr : α → Bool ⊕ α))[p.val]'p.isLt = Sum.inr y at hp
                rw [rev_witness_getElem] at hp
                by_contra hlt2
                have h2 : p.val < 2 * m := by omega
                by_cases h1 : p.val < m
                · simp [h1] at hp
                · simp [h1, h2] at hp
              have hpos_pre : ∀ j : ℕ, (hj : j < 2 * m) →
                  (j % 2 = 0 → m ≤ (a.pos ⟨j, by omega⟩).val ∧
                    (a.pos ⟨j, by omega⟩).val < 2 * m) ∧
                  (j % 2 = 1 → (a.pos ⟨j, by omega⟩).val < m) := by
                intro j hj
                have hj_w : j < w0.length := by omega
                have hget_pw : (permWord w0 a)[j]'(by rw [permWord_length]; exact hj_w) =
                    if j % 2 = 0 then .inl false else .inl true := by
                  have := hsPrefix_getElem (α := α) m j (by rw [hsPrefix_length]; exact hj)
                  have hlt_hs : j < (hsPrefix α m).length := by rw [hsPrefix_length]; exact hj
                  rw [← this]
                  have hlen_hs : (permWord w0 a)[j]'(by rw [permWord_length]; exact hj_w) =
                      (hsPrefix α m ++ u.map .inr)[j]'(by simp [hsPrefix_length]; omega) := by
                    congr 1
                  rw [hlen_hs, List.getElem_append_left hlt_hs]
                have hpos_eq : w0[(a.pos ⟨j, hj_w⟩).val]'(a.pos ⟨j, hj_w⟩).isLt =
                    if j % 2 = 0 then .inl false else .inl true := by
                  have hg := permWord_getElem w0 a j (by rw [permWord_length]; exact hj_w)
                  rw [← hg]; exact hget_pw
                constructor
                · intro hev
                  simp only [hev, ↓reduceIte] at hpos_eq
                  exact hw0_heart (a.pos ⟨j, hj_w⟩) hpos_eq
                · intro hodd
                  have hne : j % 2 ≠ 0 := by omega
                  simp only [hne, ↓reduceIte] at hpos_eq
                  exact hw0_spade (a.pos ⟨j, hj_w⟩) hpos_eq
              have hpos_2m : 2 * m ≤ (a.pos ⟨2 * m, by omega⟩).val := by
                have h2m_w : 2 * m < w0.length := by omega
                have hget_pw : (permWord w0 a)[2 * m]'(by rw [permWord_length]; exact h2m_w) =
                    .inr (u[0]'(by omega)) := by
                  have hlen_hs : (permWord w0 a)[2 * m]'(by rw [permWord_length]; exact h2m_w) =
                      (hsPrefix α m ++ u.map .inr)[2 * m]'(by simp [hsPrefix_length]; omega) := by
                    congr 1
                  rw [hlen_hs, List.getElem_append_right (by rw [hsPrefix_length])]
                  simp [hsPrefix_length]
                have hpos_eq : w0[(a.pos ⟨2 * m, h2m_w⟩).val]'(a.pos ⟨2 * m, h2m_w⟩).isLt =
                    .inr (u[0]'(by omega)) := by
                  have hg := permWord_getElem w0 a (2 * m) (by rw [permWord_length]; exact h2m_w)
                  rw [← hg]; exact hget_pw
                exact hw0_inr (a.pos ⟨2 * m, h2m_w⟩) _ hpos_eq
              have hpre_turns : ∀ i : Fin w0.length, i.val < 2 * m → isTurnIdx a i = true := by
                intro i hi
                have hidx1 : a.idx (i.val + 1) = (a.pos i).val + 1 := a.idx_succ_fin i
                by_cases hi0 : i.val = 0
                · have h0 := (hpos_pre 0 (by omega)).1 rfl
                  have h1 := (hpos_pre 1 (by omega)).2 rfl
                  have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
                  have hx0 : a.idx i.val = 0 := by rw [hi0, a.idx_zero]
                  have hx1 : m + 1 ≤ a.idx (i.val + 1) := by
                    rw [hidx1, hi_eq]; omega
                  have hx2 : a.idx (i.val + 2) ≤ m := by
                    have h2 := a.idx_succ_fin ⟨1, by omega⟩
                    rw [show i.val + 2 = 1 + 1 by omega]
                    rw [h2]
                    omega
                  have hb1 : a.idx i.val < a.idx (i.val + 1) := by omega
                  have hb2 : a.idx (i.val + 2) < a.idx (i.val + 1) := by omega
                  simp only [isTurnIdx, hb1, hb2, decide_true, Bool.true_and, Bool.true_or]
                · by_cases hev : i.val % 2 = 0
                  · have hi_lt2 : i.val + 1 < 2 * m := by omega
                    have hprev := (hpos_pre (i.val - 1) (by omega)).2 (by omega)
                    have hcur := (hpos_pre i.val hi).1 hev
                    have hnxt := (hpos_pre (i.val + 1) hi_lt2).2 (by omega)
                    have hx0 : a.idx i.val ≤ m := by
                      let p0 : Fin w0.length := ⟨i.val - 1, by omega⟩
                      have h0s := a.idx_succ_fin p0
                      rw [show i.val = p0.val + 1 by dsimp only [p0]; omega, h0s]
                      dsimp only [p0]
                      omega
                    have hx1 : m + 1 ≤ a.idx (i.val + 1) := by
                      have hc1 : m ≤ (a.pos i).val := by simpa using hcur.1
                      rw [hidx1]
                      omega
                    have hx2 : a.idx (i.val + 2) ≤ m := by
                      let p2 : Fin w0.length := ⟨i.val + 1, by omega⟩
                      have h2s := a.idx_succ_fin p2
                      rw [show i.val + 2 = p2.val + 1 from rfl, h2s]
                      dsimp only [p2]
                      omega
                    have hb1 : a.idx i.val < a.idx (i.val + 1) := by omega
                    have hb2 : a.idx (i.val + 2) < a.idx (i.val + 1) := by omega
                    simp only [isTurnIdx, hb1, hb2, decide_true, Bool.true_and, Bool.true_or]
                  · have hodd : i.val % 2 = 1 := by omega
                    have hprev := (hpos_pre (i.val - 1) (by omega)).1 (by omega)
                    have hcur := (hpos_pre i.val hi).2 hodd
                    have hx0 : m + 1 ≤ a.idx i.val := by
                      let p0 : Fin w0.length := ⟨i.val - 1, by omega⟩
                      have h0s := a.idx_succ_fin p0
                      rw [show i.val = p0.val + 1 by dsimp only [p0]; omega, h0s]
                      dsimp only [p0]
                      omega
                    have hx1 : a.idx (i.val + 1) ≤ m := by
                      have hc2 : (a.pos i).val < m := by simpa using hcur
                      rw [hidx1]
                      omega
                    have hx2 : m + 1 ≤ a.idx (i.val + 2) := by
                      by_cases hnext : i.val + 1 < 2 * m
                      · have hn := (hpos_pre (i.val + 1) hnext).1 (by omega)
                        let p2 : Fin w0.length := ⟨i.val + 1, by omega⟩
                        have h2s := a.idx_succ_fin p2
                        rw [show i.val + 2 = p2.val + 1 from rfl, h2s]
                        dsimp only [p2]
                        omega
                      · have heq2m : i.val + 1 = 2 * m := by omega
                        let p2 : Fin w0.length := ⟨2 * m, by omega⟩
                        have h2s := a.idx_succ_fin p2
                        rw [show i.val + 2 = p2.val + 1 by dsimp only [p2]; omega, h2s]
                        dsimp only [p2]
                        omega
                    have hb1 : a.idx (i.val + 1) < a.idx i.val := by omega
                    have hb2 : a.idx (i.val + 1) < a.idx (i.val + 2) := by omega
                    simp only [isTurnIdx, hb1, hb2, decide_true, Bool.true_and, Bool.or_true]
              let S1 : Finset (Fin w0.length) :=
                Finset.univ.filter (fun i : Fin w0.length => i.val < 2 * m)
              let S2 : Finset (Fin w0.length) :=
                Finset.univ.filter (fun i : Fin w0.length => isTurnIdx a i = true)
              have hsub : S1 ⊆ S2 := by
                intro i hi
                simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                exact hpre_turns i hi
              have hS1_card : 2 * m ≤ S1.card := by
                have h : (Finset.univ : Finset (Fin (2 * m))).card ≤ S1.card :=
                  Finset.card_le_card_of_injOn
                    (fun k : Fin (2 * m) => (⟨k.val, by omega⟩ : Fin w0.length))
                    (fun k _ => by
                      simp only [S1, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
                      exact k.isLt)
                    (fun k₁ _ k₂ _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
                simpa using h
              have hS2_eq : S1 = S2 :=
                Finset.eq_of_subset_of_card_le hsub (by
                  have hS2c : S2.card = jumpCostREV a := rfl
                  omega)
              have htail_not_turn : ∀ i : Fin w0.length, 2 * m ≤ i.val → isTurnIdx a i = false := by
                intro i hi
                by_contra ht
                have ht' : isTurnIdx a i = true := Bool.eq_true_of_not_eq_false ht
                have hi2 : i ∈ S2 := by simp [S2, ht']
                rw [← hS2_eq] at hi2
                simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hi2
                omega
              have hmono_idx : ∀ d : ℕ, 2 * m + d < w0.length →
                  a.idx (2 * m + d) < a.idx (2 * m + d + 1) := by
                intro d
                induction d with
                | zero =>
                    intro hlt
                    have hprev := (hpos_pre (2 * m - 1) (by omega)).2 (by omega)
                    let p0 : Fin w0.length := ⟨2 * m - 1, by omega⟩
                    let p1 : Fin w0.length := ⟨2 * m, hlt⟩
                    have h0s := a.idx_succ_fin p0
                    have h1s := a.idx_succ_fin p1
                    have hl : a.idx (2 * m) ≤ m := by
                      rw [show 2 * m = p0.val + 1 by dsimp only [p0]; omega, h0s]
                      dsimp only [p0]
                      omega
                    have hr : 2 * m + 1 ≤ a.idx (2 * m + 1) := by
                      rw [show 2 * m + 1 = p1.val + 1 from rfl, h1s]
                      dsimp only [p1]
                      omega
                    simp only [Nat.add_zero]
                    omega
                | succ d ih =>
                    intro hlt
                    have hih := ih (by omega)
                    let cur : Fin w0.length := ⟨2 * m + d, by omega⟩
                    have hnt := htail_not_turn cur (by dsimp only [cur]; omega)
                    have hne := a.idx_ne_of_lt (show cur.val + 1 < cur.val + 2 by omega)
                      (by dsimp only [cur]; omega)
                    unfold isTurnIdx at hnt
                    simp only [cur] at hnt hne
                    have hih' : a.idx (2 * m + d) < a.idx (2 * m + d + 1) := hih
                    by_cases hgt : a.idx (2 * m + d + 1) < a.idx (2 * m + d + 2)
                    · simpa [Nat.add_assoc] using hgt
                    · have hlt2 : a.idx (2 * m + d + 2) < a.idx (2 * m + d + 1) := by omega
                      simp [hih', hlt2] at hnt
              have htail_ge : ∀ k : ℕ, (hk : k < x.length) →
                  2 * m ≤ (a.pos ⟨2 * m + k, by omega⟩).val := by
                intro k hk
                have hkw : 2 * m + k < w0.length := by omega
                have hget_pw : (permWord w0 a)[2 * m + k]'(by rw [permWord_length]; exact hkw) =
                    .inr (u[k]'(by omega)) := by
                  have hlen_hs : (permWord w0 a)[2 * m + k]'(by rw [permWord_length]; exact hkw) =
                      (hsPrefix α m ++ u.map .inr)[2 * m + k]'(by simp [hsPrefix_length]; omega) := by
                    congr 1
                  rw [hlen_hs, List.getElem_append_right (by rw [hsPrefix_length]; omega)]
                  simp [hsPrefix_length]
                have hpos_eq : w0[(a.pos ⟨2 * m + k, hkw⟩).val]'(a.pos ⟨2 * m + k, hkw⟩).isLt =
                    .inr (u[k]'(by omega)) := by
                  have hg := permWord_getElem w0 a (2 * m + k) (by rw [permWord_length]; exact hkw)
                  rw [← hg]; exact hget_pw
                exact hw0_inr (a.pos ⟨2 * m + k, hkw⟩) _ hpos_eq
              let g : ℕ → ℕ := fun k =>
                if h : k < x.length then (a.pos ⟨2 * m + k, by omega⟩).val - 2 * m else 0
              have hstep_mono : ∀ (t : ℕ) (htl : t + 1 < x.length),
                  (a.pos ⟨2 * m + t, by omega⟩).val <
                    (a.pos ⟨2 * m + (t + 1), by omega⟩).val := by
                intro t htl
                have h := hmono_idx (t + 1) (by omega)
                have h1s := a.idx_succ_fin ⟨2 * m + t, by omega⟩
                have h2s := a.idx_succ_fin ⟨2 * m + (t + 1), by omega⟩
                have h' : a.idx (2 * m + t + 1) < a.idx (2 * m + (t + 1) + 1) := by
                  simpa [Nat.add_assoc] using h
                rw [h1s, h2s] at h'
                omega
              have hg_id : ∀ k, k < x.length → g k = k := by
                apply strictMono_lt_eq_id x.length g
                · intro i j hij hj
                  have hi_lt : i < x.length := Nat.lt_trans hij hj
                  simp only [g, hi_lt, hj, ↓reduceDIte]
                  have hgi := htail_ge i hi_lt
                  have hgj := htail_ge j hj
                  have hlt_ij : (a.pos ⟨2 * m + i, by omega⟩).val <
                      (a.pos ⟨2 * m + j, by omega⟩).val := by
                    induction j, hij using Nat.le_induction with
                    | base => exact hstep_mono i hj
                    | succ t ht ih' =>
                        exact lt_trans (ih' (by omega) (htail_ge t (by omega)))
                          (hstep_mono t (by omega))
                  omega
                · intro i hi
                  simp only [g, hi, ↓reduceDIte]
                  have hlt := (a.pos ⟨2 * m + i, by omega⟩).isLt
                  omega
              have hux : u = x := by
                apply List.ext_getElem hux_len
                intro i hu_i hx_i
                have hkw : 2 * m + i < w0.length := by omega
                have hkw_pw : 2 * m + i < (permWord w0 a).length := by
                  rw [permWord_length]; exact hkw
                have h1 : (permWord w0 a)[2 * m + i]'hkw_pw = .inr (u[i]'hu_i) := by
                  have hlen_hs : (permWord w0 a)[2 * m + i]'hkw_pw =
                      (hsPrefix α m ++ u.map .inr)[2 * m + i]'(by simp [hsPrefix_length]; omega) := by
                    congr 1
                  rw [hlen_hs, List.getElem_append_right (by rw [hsPrefix_length]; omega)]
                  simp [hsPrefix_length]
                have h2 : (permWord w0 a)[2 * m + i]'hkw_pw =
                    w0[(a.pos ⟨2 * m + i, hkw⟩).val]'(a.pos ⟨2 * m + i, hkw⟩).isLt :=
                  permWord_getElem w0 a (2 * m + i) hkw_pw
                have hgi := hg_id i hx_i
                have hge := htail_ge i hx_i
                simp only [g, hx_i, ↓reduceDIte] at hgi
                have hpos_val : (a.pos ⟨2 * m + i, hkw⟩).val = 2 * m + i := by omega
                have h3_idx : w0[2 * m + i]'hkw = .inr (x[i]'hx_i) := by
                  change (List.replicate m (.inl true : Bool ⊕ α) ++
                    List.replicate m (.inl false) ++ x.map .inr)[2 * m + i]'hkw =
                      .inr (x[i]'hx_i)
                  rw [rev_witness_getElem]
                  have hn1 : ¬ (2 * m + i < m) := by omega
                  have hn2 : ¬ (2 * m + i < 2 * m) := by omega
                  simp only [hn1, hn2, ↓reduceDIte]
                  congr 2; omega
                have h3 : w0[(a.pos ⟨2 * m + i, hkw⟩).val]'(a.pos ⟨2 * m + i, hkw⟩).isLt =
                    .inr (x[i]'hx_i) := by
                  rw [← h3_idx]
                  congr 1
                exact Sum.inr.inj (h1.symm.trans (h2.trans h3))
              rwa [← hux]

/-! ### Part 1E: `HAM` `k ≤ 1` (`Theorem 6.5`) and `MAX` `k = 0` (`Theorem 7.24`) Reductions -/

/-- No two distinct permutations of a word have Hamming distance `1` (`Section 6`). -/
theorem hammingDist_ne_one {α : Type} [DecidableEq α] {u v : List α} (hp : u.Perm v) :
    hammingDist u v ≠ 1 := by
  induction u generalizing v with
  | nil =>
      have hv : v = [] := hp.nil_eq.symm
      subst hv
      simp [hammingDist]
  | cons x xs ih =>
      cases v with
      | nil => exact absurd hp.symm.nil_eq.symm (List.cons_ne_nil x xs)
      | cons y ys =>
          by_cases hxy : x = y
          · subst hxy
            have hp' : xs.Perm ys := hp.cons_inv
            have hstep : hammingDist (x :: xs) (x :: ys) = hammingDist xs ys := by
              simp [hammingDist, List.zip_cons_cons]
            rw [hstep]
            exact ih hp'
          · have hstep : hammingDist (x :: xs) (y :: ys) = 1 + hammingDist xs ys := by
              simp [hammingDist, List.zip_cons_cons, hxy, Nat.add_comm]
            intro heq
            rw [hstep] at heq
            have hz : hammingDist xs ys = 0 := by omega
            have hlen : xs.length = ys.length := by
              have hl := hp.length_eq
              simp only [List.length_cons] at hl
              omega
            have hxs : xs = ys := (hammingDist_eq_zero_iff hlen).mp hz
            subst hxs
            have hp_single : [x].Perm [y] := by
              have h := hp
              exact (List.perm_append_right_iff xs).mp h
            exact hxy (List.mem_singleton.mp (hp_single.subset List.mem_cons_self))

/-- `HAM` membership at budget `k = 1` collapses to ordinary NFA membership (`L(A)`). -/
theorem jfaAcceptsHAM_one_iff {Q α : Type} [DecidableEq α] (A : RS59NFA Q α) (w : List α) :
    jfaAcceptsHAM A 1 w ↔ A.accepts w := by
  constructor
  · rintro ⟨a, hacc, hcost⟩
    have hne : hammingDist (permWord w a) w ≠ 1 := hammingDist_ne_one (permWord_perm w a)
    have h0 : hammingDist (permWord w a) w = 0 := by
      change jumpCostHAM w a ≤ 1 at hcost
      unfold jumpCostHAM at hcost
      omega
    have heq : permWord w a = w := (hammingDist_eq_zero_iff (permWord_length w a)).mp h0
    rwa [heq] at hacc
  · intro hacc
    refine ⟨JumpSeq.id w.length, ?_, ?_⟩
    · simpa [permWord_id] using hacc
    · unfold jumpCostHAM
      rw [permWord_id, (hammingDist_eq_zero_iff rfl).mpr rfl]
      omega

/-- Direct `NFA`-universality reduction for `HAM` at `k = 1` (`Theorem 6.5`):
`Univ-1-Bnd_HAM(A) ↔ ∀ w, A.accepts w`. -/
theorem jfaUnivBoundedHAM_one_iff {Q α : Type} [DecidableEq α] (A : RS59NFA Q α) :
    jfaUnivBoundedHAM A 1 ↔ ∀ w : List α, A.accepts w :=
  forall_congr' fun w => jfaAcceptsHAM_one_iff A w

/-- Direct `NFA`-universality reduction for `MAX` at `k = 0` (`Theorem 7.24`):
`Univ-0-Bnd_MAX(A) ↔ ∀ w, A.accepts w`. -/
theorem jfaUnivBoundedMAX_zero_iff {Q α : Type} (A : RS59NFA Q α) :
    jfaUnivBoundedMAX A 0 ↔ ∀ w : List α, A.accepts w := by
  constructor
  · intro h w
    obtain ⟨a, hacc, hcost⟩ := h w
    have hidx : ∀ k : ℕ, k ≤ w.length + 1 → a.idx k = k := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
          cases k with
          | zero => intro _; exact a.idx_zero
          | succ t =>
              intro ht
              have ht' := ih t (Nat.lt_succ_self t) (by omega)
              have hstep := (jumpCostMAX_le_iff a 0).mp hcost ⟨t, ht⟩
              unfold stepJumpCost at hstep
              dsimp only at hstep
              have hle : a.idx (t + 1) ≤ t + 1 := by
                split_ifs at hstep <;> omega
              by_contra hne
              have hlt : a.idx (t + 1) < t + 1 := by omega
              have hcontra := a.idx_ne_of_lt hlt ht
              have hprev := ih (a.idx (t + 1)) hlt (by omega)
              exact hcontra hprev
    have hid : a = JumpSeq.id w.length := by
      ext j
      have hj := hidx (j.val + 1) (by omega)
      rw [a.idx_succ_fin j] at hj
      simp only [JumpSeq.id]
      omega
    rwa [hid, permWord_id] at hacc
  · intro h w
    exact ⟨JumpSeq.id w.length, by simpa [permWord_id] using h w, by simp [jumpCostMAX_id]⟩

/-! ## Section 2: Semantic Implication Lattice (`Lemmas 8.1–8.5`, `Corollary 8.4`) -/

/-- **Lemma 8.1 (`ABS → MAX`):** Every `k`-bounded `ABS` run is `k`-bounded under `MAX`. -/
theorem lemma8_1_abs_implies_max {Q α : Type} (A : RS59NFA Q α) (k : ℕ) :
    jfaBoundedABS A k → jfaBoundedMAX A k := by
  intro h w hw
  obtain ⟨a, hacc, hcost⟩ := h w hw
  exact ⟨a, hacc, le_trans (jumpCostMAX_le_jumpCostABS a) hcost⟩

/-- Universal variant of **Lemma 8.1**: `Univ-k-Bnd_ABS → Univ-k-Bnd_MAX`. -/
theorem lemma8_1_abs_univ_implies_max {Q α : Type} (A : RS59NFA Q α) (k : ℕ) :
    jfaUnivBoundedABS A k → jfaUnivBoundedMAX A k := by
  intro h w
  obtain ⟨a, hacc, hcost⟩ := h w
  exact ⟨a, hacc, le_trans (jumpCostMAX_le_jumpCostABS a) hcost⟩

-- Discrete intermediate-value helper: if `f v < f u` for `u < v`, some step drops.
private theorem exists_descent_of_lt {u v : ℕ} (f : ℕ → ℕ) (huv : u < v) (hf : f v < f u) :
    ∃ j : ℕ, u ≤ j ∧ j < v ∧ f (j + 1) < f j := by
  induction v, huv using Nat.le_induction with
  | base => exact ⟨u, le_refl u, Nat.lt_succ_self u, hf⟩
  | succ t ht ih =>
      by_cases hdrop : f (t + 1) < f t
      · exact ⟨t, Nat.le_of_lt ht, Nat.lt_succ_self t, hdrop⟩
      · have hft : f t < f u := by omega
        obtain ⟨j, hju, hjt, hjd⟩ := ih hft
        exact ⟨j, hju, Nat.lt_trans hjt (Nat.lt_succ_self t), hjd⟩

-- Pigeonhole helper: no injection maps `{p | p ≤ m}` into `{q | q < m}`.
private theorem pigeonhole_fin_le_lt {n : ℕ} (m : ℕ) (hm : m < n) (f : Fin n → Fin n)
    (hf_inj : Function.Injective f) (hf : ∀ p : Fin n, p.val ≤ m → (f p).val < m) : False := by
  let S : Finset (Fin n) := Finset.univ.filter (fun p : Fin n => p.val ≤ m)
  let T : Finset (Fin n) := Finset.univ.filter (fun q : Fin n => q.val < m)
  have hcard_S : m + 1 ≤ S.card := by
    have h : (Finset.univ : Finset (Fin (m + 1))).card ≤ S.card :=
      Finset.card_le_card_of_injOn (fun r : Fin (m + 1) => (⟨r.val, by omega⟩ : Fin n))
        (fun r _ => by simp [S, Nat.le_of_lt_succ r.isLt])
        (fun _ _ _ _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
    simpa using h
  have hcard_T : T.card ≤ m := by
    have h : T.card ≤ (Finset.range m).card :=
      Finset.card_le_card_of_injOn Fin.val
        (fun q hq => by
          simp only [T, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hq
          simpa using hq)
        (fun _ _ _ _ heq => Fin.ext heq)
    simpa using h
  have hST : S.card ≤ T.card :=
    Finset.card_le_card_of_injOn f
      (fun p hp => by
        simp only [S, T, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hf p hp)
      (fun _ _ _ _ heq => hf_inj heq)
  omega

-- Pigeonhole helper: injective map on `Fin n` cannot displace `i` without a nearby descent.
private theorem exists_backjump_near_moved {n k : ℕ} (a : JumpSeq n) (hk : jumpCostABS a ≤ k)
    (i : Fin n) (hne : a.pos i ≠ i) :
    ∃ j : Fin (n + 1), a.idx (j.val + 1) < a.idx j.val ∧
      j.val ≤ i.val + k / 2 ∧ i.val ≤ j.val + k / 2 := by
  by_cases hlt : (a.pos i).val < i.val
  · have hex : ∃ p : Fin n, p.val ≤ i.val ∧ i.val ≤ (a.pos p).val := by
      by_contra hnone
      push Not at hnone
      exact pigeonhole_fin_le_lt i.val i.isLt a.pos a.inj hnone
    obtain ⟨p, hp_le, hpi⟩ := hex
    have hpi_lt : p.val < i.val := by
      rcases Nat.lt_or_eq_of_le hp_le with h | heq
      · exact h
      · have hp_eq : p = i := Fin.ext heq; subst hp_eq; omega
    have hi_lt : i.val < n := i.isLt
    have hidx_drop : a.idx (i.val + 1) < a.idx (p.val + 1) := by
      rw [a.idx_succ_fin i, a.idx_succ_fin p]; omega
    obtain ⟨j, hj1, hj2, hjd⟩ := exists_descent_of_lt a.idx (by omega) hidx_drop
    have hlag := lemma4_3_head_lag_sharp a p
    have hlag_nat : (a.pos p).val - p.val ≤ k / 2 := by omega
    let jFin : Fin (n + 1) := ⟨j, by omega⟩
    refine ⟨jFin, hjd, by dsimp only [jFin]; omega, by dsimp only [jFin]; omega⟩
  · have hgt : i.val < (a.pos i).val := by
      have : (a.pos i).val ≠ i.val := fun h => hne (Fin.ext h)
      omega
    have hex : ∃ q : Fin n, i.val < q.val ∧ (a.pos q).val ≤ i.val := by
      by_contra hnone
      push Not at hnone
      refine pigeonhole_fin_le_lt i.val i.isLt a.invPos a.invPos_inj (fun q hq => ?_)
      by_contra hge
      have hq_inv : (a.pos (a.invPos q)).val = q.val := congrArg Fin.val (a.pos_invPos q)
      have hle : i.val ≤ (a.invPos q).val := by omega
      rcases Nat.lt_or_eq_of_le hle with hlt_q | heq_q
      · have := hnone (a.invPos q) hlt_q; omega
      · have hi_inv : a.invPos q = i := Fin.ext heq_q.symm
        rw [hi_inv] at hq_inv; omega
    obtain ⟨q, hqi, hq_le⟩ := hex
    have hq_lt : q.val < n := q.isLt
    have hidx_drop : a.idx (q.val + 1) < a.idx (i.val + 1) := by
      rw [a.idx_succ_fin q, a.idx_succ_fin i]; omega
    obtain ⟨j, hj1, hj2, hjd⟩ := exists_descent_of_lt a.idx (by omega) hidx_drop
    have hlag := lemma4_3_head_lag_sharp a q
    have hlag_nat : q.val - (a.pos q).val ≤ k / 2 := by omega
    let jFin : Fin (n + 1) := ⟨j, by omega⟩
    refine ⟨jFin, hjd, by dsimp only [jFin]; omega, by dsimp only [jFin]; omega⟩

-- Uniform upper bound for sums over a finite set.
private theorem finset_sum_le_card_mul {γ : Type} [DecidableEq γ] (s : Finset γ) (f : γ → ℕ)
    (M : ℕ) (hf : ∀ x ∈ s, f x ≤ M) : ∑ x ∈ s, f x ≤ s.card * M := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.add_mul, Nat.one_mul]
      have h1 := hf a (Finset.mem_insert_self a s)
      have h2 := ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
      omega

-- Pointwise `natRangeSum` comparison.
private theorem natRangeSum_le_of (f g : ℕ → ℕ) (n : ℕ) (hfg : ∀ t, t < n → f t ≤ g t) :
    natRangeSum f n ≤ natRangeSum g n := by
  induction n with
  | zero => simp [natRangeSum]
  | succ m ih =>
      simp only [natRangeSum]
      exact Nat.add_le_add (ih (fun t ht => hfg t (Nat.lt_succ_of_lt ht)))
        (hfg m (Nat.lt_succ_self m))

/-- **Lemma 8.2 (`ABS → HAM`):** Every `k`-bounded `ABS` run can be simulated with `HAM` cost
at most `(2 * k + 1) * (k + 1)`. -/
theorem lemma8_2_abs_implies_ham {Q α : Type} [DecidableEq α] (A : RS59NFA Q α) (k : ℕ) :
    jfaBoundedABS A k → jfaBoundedHAM A ((2 * k + 1) * (k + 1)) := by
  intro h w hw
  obtain ⟨a, hacc, hcost⟩ := h w hw
  refine ⟨a, hacc, ?_⟩
  unfold jumpCostHAM
  let n := w.length
  let Moved : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => a.pos i ≠ i)
  let Back : Finset (Fin (n + 1)) :=
    Finset.univ.filter (fun j : Fin (n + 1) => a.idx (j.val + 1) < a.idx j.val)
  have hham_le : hammingDist (permWord w a) w ≤ Moved.card := by
    rw [hammingDist_eq_card (permWord_length w a)]
    apply Finset.card_le_card_of_injOn
      (fun i : Fin (permWord w a).length =>
        (⟨i.val, by simpa [permWord_length] using i.isLt⟩ : Fin n))
    · intro i hi
      simp only [Moved, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      intro heq
      apply hi
      rw [permWord_getElem]
      have hpos_eq : (a.pos ⟨i.val, by simpa [permWord_length] using i.isLt⟩).val = i.val :=
        congrArg Fin.val heq
      congr 1
    · intro i₁ _ i₂ _ heq
      exact Fin.ext (by simpa using congrArg Fin.val heq)
  have hback_le : Back.card ≤ k / 2 := by
    have hback_cost : backJumpCost a ≤ k / 2 := by
      rw [jumpCostABS_eq_two_mul_backJumpCost] at hcost; omega
    have hcf := card_filter_fin_eq_natRangeSum (fun j => a.idx (j + 1) < a.idx j) (n + 1)
    have hsum : Back.card =
        natRangeSum (fun j => if a.idx (j + 1) < a.idx j then 1 else 0) (n + 1) := by
      simpa [Back] using hcf
    rw [hsum]
    refine le_trans (natRangeSum_le_of _ _ (n + 1) (fun t _ => by
      split_ifs with hlt <;> omega)) hback_cost
  have hcover : Moved ⊆ Back.biUnion (fun j : Fin (n + 1) =>
      Finset.univ.filter (fun i : Fin n => j.val ≤ i.val + k / 2 ∧ i.val ≤ j.val + k / 2)) := by
    intro i hi
    simp only [Moved, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    obtain ⟨j, hjd, h1, h2⟩ := exists_backjump_near_moved a hcost i hi
    refine Finset.mem_biUnion.mpr ⟨j, ?_, ?_⟩
    · simp [Back, hjd]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨h1, h2⟩
  have hfiber : ∀ j : Fin (n + 1),
      (Finset.univ.filter (fun i : Fin n => j.val ≤ i.val + k / 2 ∧ i.val ≤ j.val + k / 2)).card ≤
        k + 1 := by
    intro j
    have h : (Finset.univ.filter (fun i : Fin n => j.val ≤ i.val + k / 2 ∧
        i.val ≤ j.val + k / 2)).card ≤ (Finset.range (k + 1)).card :=
      Finset.card_le_card_of_injOn (fun i : Fin n => i.val + k / 2 - j.val)
        (fun i hi => by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          simp only [Finset.mem_coe, Finset.mem_range]
          omega)
        (fun i₁ hi1 i₂ hi2 heq => by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
          dsimp only at heq
          exact Fin.ext (by omega))
    simpa using h
  have hmoved_le : Moved.card ≤ Back.card * (k + 1) := by
    refine le_trans (Finset.card_le_card hcover) ?_
    refine le_trans Finset.card_biUnion_le ?_
    exact finset_sum_le_card_mul Back (fun j => (Finset.univ.filter (fun i : Fin n =>
      j.val ≤ i.val + k / 2 ∧ i.val ≤ j.val + k / 2)).card) (k + 1) (fun j _ => hfiber j)
  have hbound : Back.card * (k + 1) ≤ (2 * k + 1) * (k + 1) :=
    Nat.mul_le_mul_right (k + 1) (by omega)
  exact le_trans hham_le (le_trans hmoved_le hbound)

-- Rewrites `a` into a jump sequence realizing `permWord w b = permWord w a` with no
-- redundant displaced positions sharing identical symbols.
private theorem exists_reduced_ham_jumpSeq {α : Type} [DecidableEq α] (w : List α)
    (a : JumpSeq w.length) :
    ∃ b : JumpSeq w.length, permWord w b = permWord w a ∧
      (∀ j : Fin w.length, w[(b.pos j).val]'(b.pos j).isLt = w[j.val]'j.isLt →
        b.pos j = j) := by
  let fixCount : JumpSeq w.length → ℕ :=
    fun c => (Finset.univ.filter (fun t : Fin w.length => c.pos t = t)).card
  have hmain : ∀ d : ℕ, ∀ c : JumpSeq w.length,
      w.length - fixCount c = d → permWord w c = permWord w a →
      ∃ b : JumpSeq w.length, permWord w b = permWord w a ∧
        (∀ j : Fin w.length, w[(b.pos j).val]'(b.pos j).isLt = w[j.val]'j.isLt → b.pos j = j) := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
        intro c hd hpw
        by_cases hred : ∀ j : Fin w.length,
            w[(c.pos j).val]'(c.pos j).isLt = w[j.val]'j.isLt → c.pos j = j
        · exact ⟨c, hpw, hred⟩
        · push Not at hred
          obtain ⟨j, hw_eq, hj_ne⟩ := hred
          let i : Fin w.length := c.invPos j
          have hci : c.pos i = j := c.pos_invPos j
          have hij : i ≠ j := fun heq => hj_ne (by simpa [heq] using hci)
          let swapJI : Fin w.length → Fin w.length :=
            fun t => if t = j then i else if t = i then j else t
          have hswap_invol : ∀ t, swapJI (swapJI t) = t := fun t => by
            dsimp only [swapJI]
            by_cases h1 : t = j
            · subst h1; simp [hij]
            · by_cases h2 : t = i
              · subst h2; simp
              · simp [h1, h2]
          let c' : JumpSeq w.length :=
            { pos := fun t => if t = j then j else if t = i then c.pos j else c.pos t
              inj := by
                have heq_comp : (fun t => if t = j then j else if t = i then c.pos j else c.pos t) =
                    fun t => c.pos (swapJI t) := by
                  funext t; dsimp only [swapJI]; split_ifs <;> simp [hci]
                rw [heq_comp]
                intro t₁ t₂ ht
                have hsw := c.inj ht
                have := congrArg swapJI hsw
                rwa [hswap_invol, hswap_invol] at this }
          have hpw' : permWord w c' = permWord w c := by
            apply List.ext_getElem (by simp [permWord_length])
            intro t ht1 ht2
            have ht_w : t < w.length := by simpa [permWord_length] using ht1
            rw [permWord_getElem w c' t ht1, permWord_getElem w c t ht2]
            let idx : Fin w.length := ⟨t, ht_w⟩
            change w[(c'.pos idx).val]'_ = w[(c.pos idx).val]'_
            by_cases htj : idx = j
            · have hc' : c'.pos idx = j := by rw [htj]; simp [c']
              have hc : c.pos idx = c.pos j := by rw [htj]
              simp only [hc', hc, hw_eq]
            · by_cases hti : idx = i
              · have hc' : c'.pos idx = c.pos j := by rw [hti]; simp [c', hij]
                have hc : c.pos idx = j := by rw [hti, hci]
                simp only [hc', hc, hw_eq]
              · simp [c', htj, hti]
          have hfix_sub : Finset.univ.filter (fun t : Fin w.length => c.pos t = t) ⊂
              Finset.univ.filter (fun t : Fin w.length => c'.pos t = t) := by
            rw [Finset.ssubset_iff_of_subset]
            · refine ⟨j, by simp [c'], by simp [hj_ne]⟩
            · intro t ht
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
              have htj : t ≠ j := fun h => by subst h; exact hj_ne ht
              have hti : t ≠ i := fun h => by subst h; rw [hci] at ht; exact hij ht.symm
              simp [c', htj, hti, ht]
          have hfix_lt : fixCount c < fixCount c' := Finset.card_lt_card hfix_sub
          have hfix_le : fixCount c' ≤ w.length := by
            have := Finset.card_le_univ (Finset.univ.filter (fun t : Fin w.length => c'.pos t = t))
            simpa using this
          have hd' : w.length - fixCount c' < d := by omega
          exact ih (w.length - fixCount c') hd' c' rfl (hpw'.trans hpw)
  exact hmain (w.length - fixCount a) a rfl rfl

/-- **Lemma 8.3 (`HAM → REV`):** Every `k`-bounded `HAM` run can be simulated with `REV` cost
at most `3 * k`. -/
theorem lemma8_3_ham_implies_rev {Q α : Type} [DecidableEq α] (A : RS59NFA Q α) (k : ℕ) :
    jfaBoundedHAM A k → jfaBoundedREV A (3 * k) := by
  intro h w hw
  obtain ⟨a, hacc, hcost⟩ := h w hw
  obtain ⟨b, hpw, hred⟩ := exists_reduced_ham_jumpSeq w a
  refine ⟨b, by rwa [hpw], ?_⟩
  unfold jumpCostREV
  let Moved : Finset (Fin w.length) := Finset.univ.filter (fun t : Fin w.length => b.pos t ≠ t)
  have hmoved_le : Moved.card ≤ k := by
    have hsub : Moved ⊆ Finset.univ.filter (fun t : Fin w.length =>
        w[(b.pos t).val]'(b.pos t).isLt ≠ w[t.val]'t.isLt) := by
      intro t ht
      simp only [Moved, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      intro hw_eq
      exact ht (hred t hw_eq)
    have hham_eq : (Finset.univ.filter (fun t : Fin w.length =>
        w[(b.pos t).val]'(b.pos t).isLt ≠ w[t.val]'t.isLt)).card =
        hammingDist (permWord w b) w := by
      rw [hammingDist_eq_card (permWord_length w b)]
      refine Finset.card_bij (fun t _ => ⟨t.val, by rw [permWord_length]; exact t.isLt⟩)
        (fun t ht => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
          rwa [permWord_getElem])
        (fun _ _ _ _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
        (fun j hj => ⟨⟨j.val, by simpa [permWord_length] using j.isLt⟩, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          rwa [permWord_getElem] at hj, Fin.ext rfl⟩)
    have hcost_b : hammingDist (permWord w b) w ≤ k := by
      change jumpCostHAM w a ≤ k at hcost
      unfold jumpCostHAM at hcost
      rwa [hpw]
    exact le_trans (Finset.card_le_card hsub) (by omega)
  have hcover : Finset.univ.filter (fun i : Fin w.length => isTurnIdx b i = true) ⊆
      Moved.biUnion (fun t : Fin w.length => Finset.univ.filter (fun i : Fin w.length =>
        t.val = i.val + 1 ∨ t.val = i.val ∨ t.val + 1 = i.val)) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    by_contra hnone
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Moved] at hnone
    push Not at hnone
    have hmid : b.pos i = i := by
      by_contra hne
      exact (hnone i hne).2.1 rfl
    have hx1 : b.idx (i.val + 1) = i.val + 1 := by
      rw [b.idx_succ_fin i, hmid]
    have hx0 : b.idx i.val = i.val := by
      by_cases hi0 : i.val = 0
      · rw [hi0, b.idx_zero]
      · let p0 : Fin w.length := ⟨i.val - 1, by omega⟩
        have hp0 : b.pos p0 = p0 := by
          by_contra hne
          have hp0_eq : p0.val + 1 = i.val := by dsimp only [p0]; omega
          exact (hnone p0 hne).2.2 hp0_eq
        rw [show i.val = p0.val + 1 by dsimp only [p0]; omega, b.idx_succ_fin p0, hp0]
    have hx2 : b.idx (i.val + 2) = i.val + 2 := by
      by_cases hil : i.val + 1 = w.length
      · rw [show i.val + 2 = w.length + 1 by omega, b.idx_succ_n]
      · let p2 : Fin w.length := ⟨i.val + 1, by omega⟩
        have hp2 : b.pos p2 = p2 := by
          by_contra hne
          have hp2_eq : p2.val = i.val + 1 := rfl
          exact (hnone p2 hne).1 hp2_eq
        rw [show i.val + 2 = p2.val + 1 by rfl, b.idx_succ_fin p2, hp2]
    unfold isTurnIdx at hi
    rw [hx0, hx1, hx2] at hi
    have h1 : ¬ (i.val + 2 < i.val + 1) := by omega
    have h2 : ¬ (i.val + 1 < i.val) := by omega
    simp [h1, h2] at hi
  have hfiber : ∀ t : Fin w.length,
      (Finset.univ.filter (fun i : Fin w.length =>
        t.val = i.val + 1 ∨ t.val = i.val ∨ t.val + 1 = i.val)).card ≤ 3 := by
    intro t
    have h : (Finset.univ.filter (fun i : Fin w.length =>
        t.val = i.val + 1 ∨ t.val = i.val ∨ t.val + 1 = i.val)).card ≤
        (Finset.range 3).card :=
      Finset.card_le_card_of_injOn (fun i : Fin w.length => i.val + 1 - t.val)
        (fun i hi => by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          simp only [Finset.mem_coe, Finset.mem_range]
          omega)
        (fun i₁ hi1 i₂ hi2 heq => by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
          dsimp only at heq
          exact Fin.ext (by omega))
    simpa using h
  refine le_trans (Finset.card_le_card hcover) ?_
  refine le_trans Finset.card_biUnion_le ?_
  have hsum := finset_sum_le_card_mul Moved
    (fun t => (Finset.univ.filter (fun i : Fin w.length =>
      t.val = i.val + 1 ∨ t.val = i.val ∨ t.val + 1 = i.val)).card)
    3 (fun t _ => hfiber t)
  omega

/-- **Corollary 8.4 (`ABS → REV`):** Both the sharp `k` bound (`jumpCostREV ≤ jumpCostABS`)
and the `Lemma 8.2 + Lemma 8.3` composite bound `3 * ((2 * k + 1) * (k + 1))` hold. -/
theorem cor8_4_abs_implies_rev {Q α : Type} [DecidableEq α] (A : RS59NFA Q α) (k : ℕ) :
    (jfaBoundedABS A k → jfaBoundedREV A k) ∧
      (jfaBoundedABS A k → jfaBoundedREV A (3 * ((2 * k + 1) * (k + 1)))) :=
  ⟨fun h w hw => by
      obtain ⟨a, ha, hc⟩ := h w hw
      exact ⟨a, ha, le_trans (jumpCostREV_le_jumpCostABS a) hc⟩,
    fun h => lemma8_3_ham_implies_rev A ((2 * k + 1) * (k + 1))
      (lemma8_2_abs_implies_ham A k h)⟩

-- Local helper proving bucket sort over `0..B-1` is a permutation of `L`.
private theorem flatMap_filter_perm_list {γ : Type} (L : List γ) (key : γ → ℕ) (B : ℕ)
    (hk : ∀ x ∈ L, key x < B) :
    ((List.range B).flatMap (fun b => L.filter (fun x => decide (key x = b)))).Perm L := by
  induction B generalizing L with
  | zero =>
      cases L with
      | nil => simp
      | cons x _ => exact False.elim (Nat.not_lt_zero _ (hk x (by simp)))
  | succ B ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      let Llt := L.filter (fun x => decide (key x < B))
      let Leq := L.filter (fun x => decide (key x = B))
      have hsplit : (Llt ++ Leq).Perm L := by
        dsimp only [Llt, Leq]
        induction L with
        | nil => simp
        | cons y ys ih_l =>
            have ih' := ih_l (fun x hx => hk x (by simp [hx]))
            have hy := hk y (by simp)
            by_cases hyb : key y = B
            · have hy_lt : ¬ key y < B := by omega
              simp only [List.filter_cons, decide_eq_true hyb, decide_eq_false hy_lt]
              exact List.perm_middle.trans (List.Perm.cons y ih')
            · have hy_lt : key y < B := by omega
              simp only [List.filter_cons, decide_eq_true hy_lt, decide_eq_false hyb]
              exact List.Perm.cons y ih'
      have hcongr : (List.range B).flatMap (fun b => L.filter (fun x => decide (key x = b))) =
          (List.range B).flatMap (fun b => Llt.filter (fun x => decide (key x = b))) := by
        refine List.flatMap_congr fun b hb => ?_
        rw [List.mem_range] at hb
        rw [List.filter_filter]
        refine List.filter_congr fun x _ => ?_
        by_cases h1 : key x = b <;> simp [h1, hb]
      rw [hcongr]
      have ih_perm := ih Llt (fun x hx => by
        simp only [Llt, List.mem_filter, decide_eq_true_eq] at hx
        exact hx.2)
      exact (ih_perm.append (List.Perm.refl Leq)).trans hsplit

-- Bucket-sorted list `flatMap` is monotonically ordered with respect to `key`.
private theorem flatMap_filter_pairwise_le {γ : Type} (L : List γ) (key : γ → ℕ) (B : ℕ) :
    ((List.range B).flatMap (fun b => L.filter (fun x => decide (key x = b)))).Pairwise
      (fun x y => key x ≤ key y) := by
  induction B with
  | zero => simp
  | succ B ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      refine List.pairwise_append.mpr ⟨ih, ?_, ?_⟩
      · refine List.pairwise_iff_getElem.mpr ?_
        intro i₁ i₂ h1 h2 _
        have hm1 : key (L.filter (fun x => decide (key x = B)))[i₁] = B :=
          of_decide_eq_true (List.mem_filter.mp (List.getElem_mem h1)).2
        have hm2 : key (L.filter (fun x => decide (key x = B)))[i₂] = B :=
          of_decide_eq_true (List.mem_filter.mp (List.getElem_mem h2)).2
        omega
      · intro x hx y hy
        simp only [List.mem_flatMap, List.mem_range, List.mem_filter, decide_eq_true_eq] at hx hy
        rcases hx with ⟨b, hb, _, rfl⟩
        omega

-- Monochromatic block index of position `r` in `u`.
private def blockIdx {α : Type} [DecidableEq α] (u : List α) (r : ℕ) : ℕ :=
  ((List.range r).filter (fun t =>
    if h : t + 1 < u.length then decide (u[t]'(by omega) ≠ u[t + 1]'h) else false)).length

private theorem blockIdx_mono {α : Type} [DecidableEq α] (u : List α) {r₁ r₂ : ℕ}
    (h : r₁ ≤ r₂) : blockIdx u r₁ ≤ blockIdx u r₂ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => simp
  | succ d ih =>
      have hle := ih (by omega)
      unfold blockIdx at hle ⊢
      rw [← Nat.add_assoc, List.range_succ, List.filter_append, List.length_append]
      omega

private theorem blockIdx_eq_imp_getElem_eq {α : Type} [DecidableEq α] (u : List α)
    {r₁ r₂ : ℕ} (h12 : r₁ ≤ r₂) (hr₂ : r₂ < u.length)
    (hbeq : blockIdx u r₁ = blockIdx u r₂) :
    u[r₁]'(Nat.lt_of_le_of_lt h12 hr₂) = u[r₂]'hr₂ := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h12
  subst hd
  induction d with
  | zero => simp
  | succ d ih =>
      have hm1 : blockIdx u r₁ ≤ blockIdx u (r₁ + d) := blockIdx_mono u (by omega)
      have hm2 : blockIdx u (r₁ + d) ≤ blockIdx u (r₁ + (d + 1)) := blockIdx_mono u (by omega)
      have hbeq' : blockIdx u r₁ = blockIdx u (r₁ + d) := by omega
      have hstep_eq : blockIdx u (r₁ + d) = blockIdx u (r₁ + d + 1) := by
        simpa [Nat.add_assoc] using (show blockIdx u (r₁ + d) = blockIdx u (r₁ + (d + 1)) by omega)
      have hcur := ih (by omega) (by omega) hbeq'
      have hnext : u[r₁ + d]'(by omega) = u[r₁ + (d + 1)]'hr₂ := by
        by_contra hne
        have hlt : r₁ + d + 1 < u.length := by omega
        have hinc : blockIdx u (r₁ + d + 1) = blockIdx u (r₁ + d) + 1 := by
          unfold blockIdx
          rw [List.range_succ, List.filter_append, List.length_append]
          have hf : ([r₁ + d].filter (fun t =>
              if h : t + 1 < u.length then decide (u[t]'(by omega) ≠ u[t + 1]'h) else false)).length =
              1 := by
            simp [hlt, show u[r₁ + d]'(by omega) ≠ u[r₁ + d + 1]'hlt from by
              simpa [Nat.add_assoc] using hne]
          omega
        omega
      exact hcur.trans hnext

-- Two equal-length lists whose cross pairs are all equal are identical.
private theorem list_eq_of_length_eq_of_forall_eq {β : Type} :
    ∀ (l₁ l₂ : List β), l₁.length = l₂.length → (∀ x ∈ l₁, ∀ y ∈ l₂, x = y) → l₁ = l₂ := by
  intro l₁
  induction l₁ with
  | nil => intro l₂ hlen _; cases l₂ with | nil => rfl | cons _ _ => simp at hlen
  | cons x xs ih =>
      intro l₂ hlen hall
      cases l₂ with
      | nil => simp at hlen
      | cons y ys =>
          congr 1
          · exact hall x List.mem_cons_self y List.mem_cons_self
          · exact ih ys (by simpa using hlen)
              (fun a ha b hb => hall a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem y hb))

/-- **Lemma 8.5 (`MAX → REV`):** Every `k`-bounded `MAX` run can be simulated with `REV` cost
at most `(|α| - 1) * (2 * k + 1) + 1`. -/
theorem lemma8_5_max_implies_rev {Q α : Type} [Fintype α] [DecidableEq α]
    (A : RS59NFA Q α) (k : ℕ) :
    jfaBoundedMAX A k → jfaBoundedREV A ((Fintype.card α - 1) * (2 * k + 1) + 1) := by
  intro hMAX w hw
  by_cases hw_nil : w = []
  · subst hw_nil
    obtain ⟨a, ha, _⟩ := hMAX [] hw
    have hu_nil : permWord ([] : List α) a = [] := by
      cases h : permWord ([] : List α) a with
      | nil => rfl
      | cons _ _ => have hl := permWord_length ([] : List α) a; rw [h] at hl; simp at hl
    rw [hu_nil] at ha
    exact ⟨JumpSeq.id ([] : List α).length, by rw [permWord_id]; exact ha,
      by simp [jumpCostREV_id]⟩
  ·   let n := w.length
      have hn_pos : 0 < n := List.length_pos_of_ne_nil hw_nil
      let d := Fintype.card α
      let e : α ≃ Fin d := Fintype.equivFin α
      let w' : List α := (List.range d).flatMap (fun c => w.filter (fun σ => decide ((e σ).val = c)))
      have hw'_perm : w'.Perm w :=
        flatMap_filter_perm_list w (fun σ => (e σ).val) d (fun σ _ => (e σ).isLt)
      have hw'_pw : w'.Pairwise (fun x y => (e x).val ≤ (e y).val) :=
        flatMap_filter_pairwise_le w (fun σ => (e σ).val) d
      have hw'_len : w'.length = n := hw'_perm.length_eq
      have hw'_acc : jfaAccepts A w' := by
        obtain ⟨a₀, ha₀⟩ := hw
        obtain ⟨a₁, ha₁⟩ := exists_jumpSeq_of_perm (hw'_perm.trans (permWord_perm w a₀).symm).symm
        exact ⟨a₁, by rwa [ha₁]⟩
      obtain ⟨a, hAu, ha_cost⟩ := hMAX w' hw'_acc
      let u := permWord w' a
      have hu_len : u.length = n := by rw [permWord_length, hw'_len]
      let T := blockIdx u (n - 1)
      have hT_le : T ≤ (d - 1) * (2 * k + 1) := by
        let cut : ℕ → ℕ := fun c => (w'.filter (fun σ => decide ((e σ).val ≤ c))).length
        have hcut_le : ∀ c : ℕ, cut c ≤ w'.length := fun c => List.length_filter_le _ _
        have hcut_iff : ∀ c : ℕ, ∀ p : Fin w'.length,
            (e (w'[p.val]'p.isLt)).val ≤ c ↔ p.val < cut c := by
          intro c p
          have htake_drop : ∀ (L : List α) (hL : L.Pairwise (fun x y => (e x).val ≤ (e y).val))
              (q : ℕ) (hq_lt : q < L.length), (e (L[q]'hq_lt)).val ≤ c ↔
                q < (L.filter (fun σ => decide ((e σ).val ≤ c))).length := by
            intro L hL q hq_lt
            induction L generalizing q with
            | nil => simp at hq_lt
            | cons x xs ih =>
                have hxs := (List.pairwise_cons.mp hL).2
                by_cases hxc : (e x).val ≤ c
                · cases q with
                  | zero => simp [hxc]
                  | succ q' =>
                      have hq' : q' < xs.length := by simpa using hq_lt
                      simpa [hxc] using ih hxs q' hq'
                · have hnone : xs.filter (fun σ => decide ((e σ).val ≤ c)) = [] := by
                    rw [List.filter_eq_nil_iff]
                    intro y hy hdec
                    have hxy := (List.pairwise_cons.mp hL).1 y hy
                    have hyc : (e y).val ≤ c := of_decide_eq_true hdec
                    omega
                  cases q with
                  | zero => simp [hxc, hnone]
                  | succ q' =>
                      have hq' : q' < xs.length := by simpa using hq_lt
                      have hmem : xs[q']'hq' ∈ xs := List.getElem_mem hq'
                      let y := xs[q']'hq'
                      have hxy : (e x).val ≤ (e y).val := (List.pairwise_cons.mp hL).1 y hmem
                      have hq_ge : ¬ (e y).val ≤ c := by omega
                      simp [hxc, hnone, y, hq_ge]
          exact htake_drop w' hw'_pw p.val p.isLt
        let TFin : Finset ℕ :=
          Finset.univ.filter (fun t : Fin (n - 1) =>
            u[t.val]'(by omega) ≠ u[t.val + 1]'(by omega))
            |>.map ⟨fun t : Fin (n - 1) => t.val + 1,
              fun _ _ h => Fin.ext (Nat.succ.inj h)⟩
        have hT_card : T ≤ TFin.card := by
          unfold T blockIdx
          let Lf := (List.range (n - 1)).filter (fun t =>
            if h : t + 1 < u.length then decide (u[t]'(by omega) ≠ u[t + 1]'h) else false)
          have hnd : Lf.Nodup := List.nodup_range.filter _
          have h1 : Lf.length ≤ TFin.card := by
            rw [← List.toFinset_card_of_nodup hnd]
            refine Finset.card_le_card_of_injOn (fun t => t + 1)
              (fun t ht => by
                simp only [Lf, List.mem_toFinset, List.mem_filter, List.mem_range,
                  Finset.mem_coe] at ht
                rcases ht with ⟨ht_lt, ht_dec⟩
                have htu : t + 1 < u.length := by omega
                simp only [htu, ↓reduceDIte, decide_eq_true_eq] at ht_dec
                simp only [TFin, Finset.mem_coe, Finset.mem_map, Finset.mem_filter,
                  Finset.mem_univ, true_and]
                exact ⟨⟨t, ht_lt⟩, ht_dec, rfl⟩)
              (fun _ _ _ _ heq => Nat.succ.inj heq)
          exact h1
        let target : Finset ℕ := (Finset.range (d - 1)).biUnion (fun c =>
          ((lrCrossings a (cut c)).map ⟨Fin.val, fun _ _ h => Fin.ext h⟩) ∪
          ((rlCrossings a (cut c)).map ⟨Fin.val, fun _ _ h => Fin.ext h⟩))
        have hsub_t : TFin ⊆ target := by
          intro x hx
          simp only [TFin, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          rcases hx with ⟨t, hne, rfl⟩
          have ht1 : t.val < w'.length := by omega
          have ht2 : t.val + 1 < w'.length := by omega
          let p1 : Fin w'.length := a.pos ⟨t.val, ht1⟩
          let p2 : Fin w'.length := a.pos ⟨t.val + 1, ht2⟩
          have hu1 : u[t.val]'(by omega) = w'[p1.val]'p1.isLt :=
            permWord_getElem w' a t.val (by rw [permWord_length]; omega)
          have hu2 : u[t.val + 1]'(by omega) = w'[p2.val]'p2.isLt :=
            permWord_getElem w' a (t.val + 1) (by rw [permWord_length]; omega)
          have hp_ne : w'[p1.val]'p1.isLt ≠ w'[p2.val]'p2.isLt := by rw [← hu1, ← hu2]; exact hne
          have he_ne : (e (w'[p1.val]'p1.isLt)).val ≠ (e (w'[p2.val]'p2.isLt)).val :=
            fun heq => hp_ne (e.injective (Fin.ext heq))
          let c1 := (e (w'[p1.val]'p1.isLt)).val
          let c2 := (e (w'[p2.val]'p2.isLt)).val
          let c := min c1 c2
          have hc_lt : c < d - 1 := by
            have h1 := (e (w'[p1.val]'p1.isLt)).isLt
            have h2 := (e (w'[p2.val]'p2.isLt)).isLt
            omega
          refine Finset.mem_biUnion.mpr ⟨c, Finset.mem_range.mpr hc_lt, ?_⟩
          have ha1 : a.idx (t.val + 1) = p1.val + 1 := a.idx_succ_fin ⟨t.val, ht1⟩
          have ha2 : a.idx (t.val + 1 + 1) = p2.val + 1 := a.idx_succ_fin ⟨t.val + 1, ht2⟩
          let idx : Fin (w'.length + 1) := ⟨t.val + 1, by omega⟩
          simp only [Finset.mem_union, Finset.mem_map]
          by_cases h12 : c1 < c2
          · have hc1 : c1 ≤ c := by omega
            have hc2 : ¬ c2 ≤ c := by omega
            have hp1_lt : p1.val < cut c := (hcut_iff c p1).mp hc1
            have hp2_ge : cut c ≤ p2.val := by
              have := (hcut_iff c p2).not.mp hc2; omega
            refine Or.inl ⟨idx, ?_, rfl⟩
            simp only [lrCrossings, Finset.mem_filter, Finset.mem_univ, true_and, idx]
            omega
          · have h21 : c2 < c1 := by omega
            have hc2 : c2 ≤ c := by omega
            have hc1 : ¬ c1 ≤ c := by omega
            have hp2_lt : p2.val < cut c := (hcut_iff c p2).mp hc2
            have hp1_ge : cut c ≤ p1.val := by
              have := (hcut_iff c p1).not.mp hc1; omega
            refine Or.inr ⟨idx, ?_, rfl⟩
            simp only [rlCrossings, Finset.mem_filter, Finset.mem_univ, true_and, idx]
            omega
        have htarget_le : target.card ≤ (d - 1) * (2 * k + 1) := by
          refine le_trans Finset.card_biUnion_le ?_
          have hsum := finset_sum_le_card_mul (Finset.range (d - 1))
            (fun c => (((lrCrossings a (cut c)).map ⟨Fin.val, fun _ _ h => Fin.ext h⟩) ∪
              ((rlCrossings a (cut c)).map ⟨Fin.val, fun _ _ h => Fin.ext h⟩)).card)
            (2 * k + 1) (fun c _ => by
              have hc := (lemma7_3_crossings_le_2k_add_1 a ha_cost (hcut_le c)).2.2
              refine le_trans (Finset.card_union_le _ _) ?_
              simpa [Finset.card_map] using hc)
          simpa using hsum
        exact le_trans hT_card (le_trans (Finset.card_le_card hsub_t) htarget_le)
      have hu_perm_w : u.Perm w := (permWord_perm w' a).trans hw'_perm
      obtain ⟨π, hπ⟩ := exists_jumpSeq_of_perm hu_perm_w
      let m' := (T + 1) / 2
      let B := 2 * m' + 1
      have hB_ge : ∀ r : Fin n, blockIdx u r.val < B := fun r => by
        have hm := blockIdx_mono u (show r.val ≤ n - 1 by omega)
        change blockIdx u r.val < 2 * ((T + 1) / 2) + 1
        omega
      let j' : Fin n → Fin B := fun p => ⟨blockIdx u (π.invPos p).val, hB_ge (π.invPos p)⟩
      let b := bucketOrderJumpSeq n B j'
      have hrev_le : jumpCostREV b ≤ (d - 1) * (2 * k + 1) + 1 := by
        have hble := bucketOrderJumpSeq_rev_le n m' j'
        have hm' : 2 * m' ≤ T + 1 := by dsimp only [m']; omega
        exact le_trans hble (by omega)
      have hpw_b : permWord w b = u := by
        have hmap_b : permWord w b =
            (bucketOrder n B j').map (fun p : Fin n => w[p.val]'p.isLt) := by
          apply List.ext_getElem
          · simp [n, permWord_length, bucketOrder_length]
          · intro i h1 h2
            rw [permWord_getElem]
            simp [b, bucketOrderJumpSeq]
        have hu_map : u = (List.finRange n).map (fun r : Fin n => u[r.val]'(by omega)) := by
          apply List.ext_getElem <;> simp [hu_len]
        let rhsIdx : List (Fin n) :=
          (List.range B).flatMap (fun c => (List.finRange n).filter (fun r : Fin n =>
            decide (blockIdx u r.val = c)))
        have hrhs_eq : rhsIdx = List.finRange n := by
          have hrhs_perm : rhsIdx.Perm (List.finRange n) :=
            flatMap_filter_perm_list (List.finRange n) (fun r => blockIdx u r.val) B
              (fun r _ => hB_ge r)
          have hrhs_pw : (rhsIdx.map Fin.val).Pairwise (· < ·) := by
            have hpw : rhsIdx.Pairwise (fun r₁ r₂ : Fin n => r₁.val < r₂.val) := by
              have hblock : ∀ {c₁ c₂ : ℕ} {r₁ r₂ : Fin n},
                  c₁ < c₂ → blockIdx u r₁.val = c₁ → blockIdx u r₂.val = c₂ → r₁.val < r₂.val := by
                intro c₁ c₂ r₁ r₂ hlt h1 h2
                by_contra hge
                have hmono := blockIdx_mono u (show r₂.val ≤ r₁.val by omega)
                omega
              -- Induction over `c < B` shows each block filter is sorted and precedes later blocks.
              have hgen : ∀ K : ℕ, ((List.range K).flatMap (fun c =>
                  (List.finRange n).filter (fun r : Fin n => decide (blockIdx u r.val = c)))).Pairwise
                  (fun r₁ r₂ : Fin n => r₁.val < r₂.val) := by
                intro K
                induction K with
                | zero => simp
                | succ K ih =>
                    rw [List.range_succ, List.flatMap_append, List.flatMap_cons,
                      List.flatMap_nil, List.append_nil]
                    refine List.pairwise_append.mpr ⟨ih, ?_, ?_⟩
                    · refine List.Pairwise.filter _ (List.pairwise_iff_getElem.mpr ?_)
                      intro i₁ i₂ h1 h2 hlt
                      simp [hlt]
                    · intro r₁ hr1 r₂ hr2
                      simp only [List.mem_flatMap, List.mem_range, List.mem_filter,
                        decide_eq_true_eq] at hr1 hr2
                      rcases hr1 with ⟨c, hc, _, hbc⟩
                      exact hblock hc hbc hr2.2
              exact hgen B
            rw [List.pairwise_iff_getElem] at hpw ⊢
            intro i₁ i₂ h1 h2 hlt
            simp only [List.length_map, List.getElem_map] at h1 h2 ⊢
            exact hpw i₁ i₂ h1 h2 hlt
          have hfin_pw : ((List.finRange n).map Fin.val).Pairwise (· < ·) := by
            rw [List.pairwise_iff_getElem]
            intro i₁ i₂ h1 h2 hlt
            simp [hlt]
          have hval_eq : rhsIdx.map Fin.val = (List.finRange n).map Fin.val :=
            list_eq_of_perm_of_pairwise_lt (hrhs_perm.map Fin.val) hrhs_pw hfin_pw
          apply List.ext_getElem
          · exact hrhs_perm.length_eq
          · intro i h1 h2
            have hv := congrArg (fun l : List ℕ => l[i]?) hval_eq
            have h1' : i < (rhsIdx.map Fin.val).length := by simpa using h1
            have h2' : i < ((List.finRange n).map Fin.val).length := by simpa using h2
            simp only [List.getElem?_eq_getElem h1', List.getElem?_eq_getElem h2',
              List.getElem_map, Option.some.injEq] at hv
            exact Fin.ext hv
        rw [hmap_b, hu_map, ← hrhs_eq]
        unfold bucketOrder rhsIdx
        rw [List.map_flatMap, List.map_flatMap]
        refine List.flatMap_congr fun c _ => ?_
        apply list_eq_of_length_eq_of_forall_eq
        · simp only [List.length_map]
          have hb_perm : (bucketList n j' c).Perm
              ((List.finRange n).filter (fun p : Fin n => decide ((j' p).val = c))) := by
            unfold bucketList
            split_ifs
            · exact List.Perm.refl _
            · exact List.reverse_perm _
          rw [hb_perm.length_eq]
          have hbij : (((List.finRange n).filter (fun p : Fin n => decide ((j' p).val = c))).map
              π.invPos).Perm
              ((List.finRange n).filter (fun r : Fin n => decide (blockIdx u r.val = c))) := by
            have hnd1 : (((List.finRange n).filter (fun p : Fin n => decide ((j' p).val = c))).map
                π.invPos).Nodup := ((List.nodup_finRange n).filter _).map π.invPos_inj
            have hnd2 : ((List.finRange n).filter (fun r : Fin n =>
                decide (blockIdx u r.val = c))).Nodup := (List.nodup_finRange n).filter _
            rw [List.perm_iff_count]
            intro r
            have hiff : r ∈ (((List.finRange n).filter (fun p : Fin n => decide ((j' p).val = c))).map
                π.invPos) ↔ r ∈ (List.finRange n).filter (fun r : Fin n =>
                decide (blockIdx u r.val = c)) := by
              simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and,
                decide_eq_true_eq, j']
              constructor
              · rintro ⟨p, hp, rfl⟩; exact hp
              · intro hr; exact ⟨π.pos r, by simpa using hr, π.invPos_pos r⟩
            by_cases hm : r ∈ (List.finRange n).filter (fun r : Fin n =>
                decide (blockIdx u r.val = c))
            · rw [List.count_eq_one_of_mem hnd1 (hiff.mpr hm),
                List.count_eq_one_of_mem hnd2 hm]
            · have hm1 : r ∉ _ := fun h => hm (hiff.mp h)
              rw [List.count_eq_zero_of_not_mem hm1, List.count_eq_zero_of_not_mem hm]
          have hlen := hbij.length_eq
          simpa using hlen
        · intro x hx y hy
          simp only [List.mem_map] at hx hy
          rcases hx with ⟨p, hp, rfl⟩
          rcases hy with ⟨r, hr, rfl⟩
          have hp_mem : p ∈ (List.finRange n).filter (fun p : Fin n => decide ((j' p).val = c)) := by
            unfold bucketList at hp
            split_ifs at hp with hpar
            · exact hp
            · exact List.mem_reverse.mp hp
          have hbp : blockIdx u (π.invPos p).val = c :=
            of_decide_eq_true (List.mem_filter.mp hp_mem).2
          have hbr : blockIdx u r.val = c :=
            of_decide_eq_true (List.mem_filter.mp hr).2
          have hwp : w[p.val]'p.isLt = u[(π.invPos p).val]'(by omega) := by
            have hu_idx : u[(π.invPos p).val]'(by omega) =
                (permWord w π)[(π.invPos p).val]'(by rw [permWord_length]; omega) := by
              congr 1; exact hπ.symm
            rw [hu_idx, permWord_getElem]
            have hpos_inv : (π.pos (π.invPos p)).val = p.val := congrArg Fin.val (π.pos_invPos p)
            congr 1
            exact hpos_inv.symm
          rw [hwp]
          rcases Nat.le_total (π.invPos p).val r.val with hle | hle
          · exact blockIdx_eq_imp_getElem_eq u hle (by omega) (by rw [hbp, hbr])
          · exact (blockIdx_eq_imp_getElem_eq u hle (by omega) (by rw [hbp, hbr])).symm
      exact ⟨b, by rwa [hpw_b], hrev_le⟩

end PNP.AlmagorDS25SemanticHierarchyTheorem
