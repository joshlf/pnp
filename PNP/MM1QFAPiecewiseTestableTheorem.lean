/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.MM1QFAClosureAndForbiddenTheorem
import PNP.OneWayQuantumAutomataCore

/-!
# Piecewise Testable Languages in Measure-Many `1QFA`

Formalization of Brodsky–Pippenger's theorem (`doi:10.1137/S0097539799353443`, Theorem 5.2;
see also Ambainis–Yakaryılmaz `doi:10.4171/AUTOMATA-2/17`) that every piecewise testable
language is recognized with bounded error by a measure-many 1-way quantum finite automaton
(`MM-1QFA`):

1. **Piecewise Testable DNF (`piecewiseTestable_dnf`):** Every finite Boolean combination of
   principal subword languages `subwordLang z = Σ^* z₁ Σ^* ⋯ zₘ Σ^*` admits a finite DNF
   presentation over positive/negative subword clauses.
2. **End-Decisive Positive-Amplitude Witnesses (`PosAmpEndDecisive`, `EndDecisiveIsolated`):**
   `MM-1QFA`s that accumulate zero acceptance weight before the right endmarker `⊣` and yield
   nonnegative real post-`⊣` accept amplitudes, transported cleanly across state equivalences.
3. **Subword Automaton Construction (`partial_subword_posAmp`):** Reverse-order `Fin |z| × Bool`
   unitary Householder/permutation dynamics recognizing `subwordLang z` with zero false
   positives and uniform positive acceptance probability `≥ (1/4)^(2(|z|-1)) / 4`.
4. **Boolean Closure & Main Theorem (`piecewise_testable_in_mm1qfa`):** Kronecker tensor
   products, convex-mixture branching, reservoir Householder complementation, tensor-power
   gap amplification, and isolated cut-point lifting via `cutPoint_shift_to_boundedError`.
-/

set_option autoImplicit false

namespace PNP.MM1QFAPiecewiseTestable

open scoped Matrix
open PNP.OneWayQuantumAutomata
open PNP.MM1QFAClosureAndForbidden

private theorem permUnitary_mulVec_apply {Q : Type*} [Fintype Q] [DecidableEq Q]
    (σ : Equiv.Perm Q) (v : Q → ℂ) (i : Q) :
    ((permUnitary σ).val *ᵥ v) i = v (σ.symm i) := by
  simp only [permUnitary, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [Finset.sum_eq_single (σ.symm i)
    (fun j _ hj => by simp [show i ≠ σ j from fun h => hj (by rw [h, Equiv.symm_apply_apply])])
    (by simp)]
  simp

/-! ## Section 5: Piecewise Testable Languages Lie in `MM-1QFA` (`Brodsky–Pippenger Theorem 13`) -/

/-- Principal subword language `subwordLang z = { w | z.Sublist w } = Σ^* a₀ Σ^* ⋯ a_{m-1} Σ^*`. -/
def subwordLang {α : Type*} (z : List α) : Set (List α) :=
  { w | z.Sublist w }

/-- Inductive class of piecewise testable languages (finite Boolean combinations of `subwordLang z`). -/
inductive PiecewiseTestable {α : Type*} : Set (List α) → Prop
  | subword (z : List α) : PiecewiseTestable (subwordLang z)
  | compl {L : Set (List α)} : PiecewiseTestable L → PiecewiseTestable Lᶜ
  | inter {L₁ L₂ : Set (List α)} :
      PiecewiseTestable L₁ → PiecewiseTestable L₂ → PiecewiseTestable (L₁ ∩ L₂)
  | union {L₁ L₂ : Set (List α)} :
      PiecewiseTestable L₁ → PiecewiseTestable L₂ → PiecewiseTestable (L₁ ∪ L₂)

/-- Conjunction clause of positive and negative subword constraints. -/
structure PTClause (α : Type*) where
  -- Positive required subwords.
  pos : List (List α)
  -- Forbidden negative subwords.
  neg : List (List α)

/-- Language recognized by a single piecewise-testable clause `c`. -/
def ptClauseLang {α : Type*} (c : PTClause α) : Set (List α) :=
  { w | (∀ z ∈ c.pos, z.Sublist w) ∧ (∀ z ∈ c.neg, ¬ z.Sublist w) }

/-- Disjunctive normal form language of a list of `PTClause` terms. -/
def ptDnfLang {α : Type*} (cs : List (PTClause α)) : Set (List α) :=
  { w | ∃ c ∈ cs, w ∈ ptClauseLang c }

/-- Distributivity of `PT` DNF conjunctions across two clause lists. -/
def ptDnf_inter {α : Type*} (cs₁ cs₂ : List (PTClause α)) : List (PTClause α) :=
  cs₁.flatMap fun c₁ => cs₂.map fun c₂ => ⟨c₁.pos ++ c₂.pos, c₁.neg ++ c₂.neg⟩

/-- Distributivity of `PT` DNF conjunctions across two clause lists. -/
theorem ptDnf_inter_spec {α : Type*} (cs₁ cs₂ : List (PTClause α)) :
    ptDnfLang (ptDnf_inter cs₁ cs₂) = ptDnfLang cs₁ ∩ ptDnfLang cs₂ := by
  ext w; simp only [ptDnfLang, ptDnf_inter, Set.mem_inter_iff, Set.mem_ofPred_eq,
    List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨_, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, hp, hn⟩
    refine ⟨⟨c₁, hc₁, fun z hz => hp z (by simp [hz]), fun z hz => hn z (by simp [hz])⟩,
      ⟨c₂, hc₂, fun z hz => hp z (by simp [hz]), fun z hz => hn z (by simp [hz])⟩⟩
  · rintro ⟨⟨c₁, hc₁, hp₁, hn₁⟩, ⟨c₂, hc₂, hp₂, hn₂⟩⟩
    refine ⟨_, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, ?_, ?_⟩
    · intro z hz; rcases List.mem_append.mp hz with h | h <;> [exact hp₁ z h; exact hp₂ z h]
    · intro z hz; rcases List.mem_append.mp hz with h | h <;> [exact hn₁ z h; exact hn₂ z h]

private def ptDnf_allInter {α : Type*} : List (List (PTClause α)) → List (PTClause α)
  | [] => [⟨[], []⟩]
  | cs :: rest => ptDnf_inter cs (ptDnf_allInter rest)

/-- Every piecewise testable language admits a finite DNF presentation (`piecewiseTestable_dnf`). -/
theorem piecewiseTestable_dnf {α : Type*} {L : Set (List α)} (hL : PiecewiseTestable L) :
    ∃ cs : List (PTClause α), ptDnfLang cs = L := by
  induction hL with
  | subword z =>
      refine ⟨[⟨[z], []⟩], ?_⟩
      ext w; simp [ptDnfLang, ptClauseLang, subwordLang]
  | union _ _ ih₁ ih₂ =>
      obtain ⟨cs₁, h₁⟩ := ih₁; obtain ⟨cs₂, h₂⟩ := ih₂
      refine ⟨cs₁ ++ cs₂, ?_⟩
      ext w; simp only [ptDnfLang, Set.mem_union, Set.mem_ofPred_eq, List.mem_append]
      rw [← h₁, ← h₂]; simp only [ptDnfLang, Set.mem_ofPred_eq]
      exact ⟨fun ⟨c, hc, hw⟩ => hc.elim (fun h => Or.inl ⟨c, h, hw⟩) (fun h => Or.inr ⟨c, h, hw⟩),
        fun h => h.elim (fun ⟨c, h1, h2⟩ => ⟨c, Or.inl h1, h2⟩) (fun ⟨c, h1, h2⟩ => ⟨c, Or.inr h1, h2⟩)⟩
  | inter _ _ ih₁ ih₂ =>
      obtain ⟨cs₁, h₁⟩ := ih₁; obtain ⟨cs₂, h₂⟩ := ih₂
      exact ⟨ptDnf_inter cs₁ cs₂, by rw [ptDnf_inter_spec, h₁, h₂]⟩
  | compl _ ih =>
      obtain ⟨cs, hcs⟩ := ih
      let clCompl : PTClause α → List (PTClause α) := fun c =>
        c.pos.map (fun z => ⟨[], [z]⟩) ++ c.neg.map (fun z => ⟨[z], []⟩)
      have hcl : ∀ c w, w ∈ ptDnfLang (clCompl c) ↔ w ∉ ptClauseLang c := fun c w => by
        simp only [ptDnfLang, clCompl, ptClauseLang, Set.mem_ofPred_eq, List.mem_append,
          List.mem_map, not_and, not_forall, not_not]
        constructor
        · rintro ⟨c', ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩, hp, hn⟩ hpos
          · exact absurd (hpos z hz) (by simpa using hn z (List.mem_singleton_self z))
          · exact (by simpa using hp z (List.mem_singleton_self z)) |> fun h => ⟨z, hz, h⟩
        · intro h
          by_cases hp : ∀ z ∈ c.pos, z.Sublist w
          · obtain ⟨z, hz, hzw⟩ := h hp
            exact ⟨⟨[z], []⟩, Or.inr ⟨z, hz, rfl⟩, by simpa using hzw, by simp⟩
          · push Not at hp; obtain ⟨z, hz, hzw⟩ := hp
            exact ⟨⟨[], [z]⟩, Or.inl ⟨z, hz, rfl⟩, by simp, by simpa using hzw⟩
      refine ⟨ptDnf_allInter (cs.map clCompl), ?_⟩
      have hall : ∀ (xss : List (List (PTClause α))) w,
          w ∈ ptDnfLang (ptDnf_allInter xss) ↔ ∀ xs ∈ xss, w ∈ ptDnfLang xs := by
        intro xss; induction xss with
        | nil => intro w; simp [ptDnf_allInter, ptDnfLang, ptClauseLang]
        | cons xs rest ihr =>
            intro w; rw [ptDnf_allInter, ptDnf_inter_spec, Set.mem_inter_iff, ihr]
            simp only [List.mem_cons, forall_eq_or_imp]
      ext w; rw [← hcs, hall]; simp only [Set.mem_compl_iff, ptDnfLang, Set.mem_ofPred_eq,
        List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      exact (forall₂_congr fun c _ => hcl c w).trans (by simp [not_exists])

/-- Witness that an `MM-1QFA` enters `accept` exclusively at the right endmarker `⊣`,
and does so on every word with nonnegative real post-`⊣` amplitudes on `accept`, recognizing
`L` with zero false positives and uniform positive acceptance probability `≥ a > 0` on `L`. -/
structure PosAmpEndDecisive {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (M : OneWayQFA Q α) (L : Set (List α)) (a : ℝ) where
  -- Underlying unitary step map.
  step : TapeSymbol α → Matrix.unitaryGroup Q ℂ
  -- Halting accept states.
  accept : Finset Q
  -- Halting reject states.
  reject : Finset Q
  -- Disjoint halting sets.
  disjoint : Disjoint accept reject
  -- Measure-many dynamics witness.
  isMM : M.dynamics = .measureMany step accept reject disjoint
  -- Uniform lower bound is positive.
  a_pos : 0 < a
  -- Lower bound does not exceed `1`.
  a_le_one : a ≤ 1
  -- Nonempty acceptance set (so end-interference reservoir is nontrivial).
  accept_nonempty : accept.Nonempty
  -- Zero accumulated acceptance probability before the right endmarker `⊣`.
  no_mid_accept : ∀ w : List α,
    (mmRun step accept reject (basisKet M.init, 0, 0)
      (Sum.inr false :: w.map Sum.inl)).2.1 = 0
  -- Pre-`⊣` state vector at `accept` after `⊣` is real and nonnegative.
  end_amp_nonneg : ∀ (w : List α) (q : Q), q ∈ accept →
    let vEnd := (mmRun step accept reject (basisKet M.init, 0, 0)
      (Sum.inr false :: w.map Sum.inl)).1
    ∃ r : ℝ, 0 ≤ r ∧ ((step (Sum.inr true)).val *ᵥ vEnd) q = (r : ℂ)
  -- Zero false positives outside `L`.
  zero_out : ∀ w ∉ L, M.acceptanceWeight w = 0
  -- Uniform positive acceptance on `L`.
  pos_in : ∀ w ∈ L, a ≤ M.acceptanceWeight w

/-- Witness that an `MM-1QFA` enters `accept` only at `⊣` with isolated threshold separating `b < a`. -/
structure EndDecisiveIsolated {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (M : OneWayQFA Q α) (L : Set (List α)) (a b : ℝ) where
  -- Underlying unitary step map.
  step : TapeSymbol α → Matrix.unitaryGroup Q ℂ
  -- Halting accept states.
  accept : Finset Q
  -- Halting reject states.
  reject : Finset Q
  -- Disjoint halting sets.
  disjoint : Disjoint accept reject
  -- Measure-many dynamics witness.
  isMM : M.dynamics = .measureMany step accept reject disjoint
  -- Strict acceptance/rejection separation bounds.
  bounds : 0 ≤ b ∧ b < a ∧ a ≤ 1
  -- Zero accumulated acceptance probability before `⊣`.
  no_mid_accept : ∀ w : List α,
    (mmRun step accept reject (basisKet M.init, 0, 0)
      (Sum.inr false :: w.map Sum.inl)).2.1 = 0
  -- Upper bound outside `L`.
  upper_out : ∀ w ∉ L, M.acceptanceWeight w ≤ b
  -- Lower bound on `L`.
  lower_in : ∀ w ∈ L, a ≤ M.acceptanceWeight w

private theorem no_mid_accept_step_zero {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (step : TapeSymbol α → Matrix.unitaryGroup Q ℂ) (accept reject : Finset Q) (init : Q)
    (hno : ∀ w : List α,
      (mmRun step accept reject (basisKet init, 0, 0) (Sum.inr false :: w.map Sum.inl)).2.1 = 0) :
    subsetWeight accept ((step (Sum.inr false)).val *ᵥ basisKet init) = 0 ∧
      ∀ (w : List α) (a : α),
        subsetWeight accept ((step (Sum.inl a)).val *ᵥ
          (mmRun step accept reject (basisKet init, 0, 0)
            (Sum.inr false :: w.map Sum.inl)).1) = 0 := by
  refine ⟨?_, fun w a => ?_⟩
  · have h0 := hno []; simp only [List.map_nil, mmRun, mmStep, zero_add] at h0; exact h0
  · have h1 := hno (w ++ [a])
    rw [List.map_append, List.map_singleton, ← List.cons_append, mmRun_append, mmRun, mmStep, mmRun,
      hno w, zero_add] at h1
    exact h1

/-- Acceptance probability of a `PosAmpEndDecisive` machine equals its post-`⊣` accept weight. -/
theorem posAmp_acceptanceWeight {Q α : Type*} [Fintype Q] [DecidableEq Q]
    {M : OneWayQFA Q α} {L : Set (List α)} {a : ℝ} (h : PosAmpEndDecisive M L a) (w : List α) :
    M.acceptanceWeight w = subsetWeight h.accept ((h.step (Sum.inr true)).val *ᵥ
      (mmRun h.step h.accept h.reject (basisKet M.init, 0, 0)
        (Sum.inr false :: w.map Sum.inl)).1) := by
  dsimp only [OneWayQFA.acceptanceWeight]; rw [h.isMM]; dsimp only [measureManyWeight]
  rw [show markedWord w = (Sum.inr false :: w.map Sum.inl) ++ [Sum.inr true] from rfl,
    mmRun_append, mmRun, mmStep, mmRun, h.no_mid_accept w, zero_add]

/-- Acceptance probability of an `EndDecisiveIsolated` machine equals its post-`⊣` accept weight. -/
theorem endDecisive_acceptanceWeight {Q α : Type*} [Fintype Q] [DecidableEq Q]
    {M : OneWayQFA Q α} {L : Set (List α)} {a b : ℝ}
    (h : EndDecisiveIsolated M L a b) (w : List α) :
    M.acceptanceWeight w = subsetWeight h.accept ((h.step (Sum.inr true)).val *ᵥ
      (mmRun h.step h.accept h.reject (basisKet M.init, 0, 0)
        (Sum.inr false :: w.map Sum.inl)).1) := by
  dsimp only [OneWayQFA.acceptanceWeight]; rw [h.isMM]; dsimp only [measureManyWeight]
  rw [show markedWord w = (Sum.inr false :: w.map Sum.inl) ++ [Sum.inr true] from rfl,
    mmRun_append, mmRun, mmStep, mmRun, h.no_mid_accept w, zero_add]

/-- Every `PosAmpEndDecisive` machine is `EndDecisiveIsolated` with zero false-positive bound `b = 0`. -/
def posAmp_to_endDecisive {Q α : Type*} [Fintype Q] [DecidableEq Q]
    {M : OneWayQFA Q α} {L : Set (List α)} {a : ℝ}
    (h : PosAmpEndDecisive M L a) : EndDecisiveIsolated M L a 0 where
  step := h.step
  accept := h.accept
  reject := h.reject
  disjoint := h.disjoint
  isMM := h.isMM
  bounds := ⟨le_rfl, h.a_pos, h.a_le_one⟩
  no_mid_accept := h.no_mid_accept
  upper_out := fun w hw => le_of_eq (h.zero_out w hw)
  lower_in := h.pos_in

/-- Shared state-equivalence run transport for measure-many runs. -/
private theorem mmRun_reindex {Q Q' α : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype Q'] [DecidableEq Q'] (e : Q ≃ Q')
    (step : TapeSymbol α → Matrix.unitaryGroup Q ℂ) (accept reject : Finset Q)
    (v : Q → ℂ) (a0 r0 : ℝ) (xs : List (TapeSymbol α)) :
    mmRun (fun a => reindexUnitary e (step a)) (accept.map e.toEmbedding) (reject.map e.toEmbedding)
      (v ∘ e.symm, a0, r0) xs =
      let out := mmRun step accept reject (v, a0, r0) xs
      (out.1 ∘ e.symm, out.2.1, out.2.2) := by
  induction xs generalizing v a0 r0 with
  | nil => rfl
  | cons a xs ih =>
      dsimp only [mmRun, mmStep]
      have hmv : (reindexUnitary e (step a)).val *ᵥ (v ∘ e.symm) = ((step a).val *ᵥ v) ∘ e.symm := by
        ext q'
        simp only [reindexUnitary, Matrix.mulVec, dotProduct, Matrix.reindex_apply,
          Matrix.submatrix_apply, Function.comp_apply]
        rw [Equiv.sum_comp e.symm (fun k => (step a).val (e.symm q') k * v k)]
      have hproj : projVec ((accept.map e.toEmbedding ∪ reject.map e.toEmbedding)ᶜ)
          (((step a).val *ᵥ v) ∘ e.symm) =
          (projVec (accept ∪ reject)ᶜ ((step a).val *ᵥ v)) ∘ e.symm := by
        ext q'; simp [projVec]
      have hw1 : subsetWeight (accept.map e.toEmbedding) (((step a).val *ᵥ v) ∘ e.symm) =
          subsetWeight accept ((step a).val *ᵥ v) := by simp [subsetWeight, Finset.sum_map]
      have hw2 : subsetWeight (reject.map e.toEmbedding) (((step a).val *ᵥ v) ∘ e.symm) =
          subsetWeight reject ((step a).val *ᵥ v) := by simp [subsetWeight, Finset.sum_map]
      rw [hmv, hproj, hw1, hw2]; exact ih _ _ _

/-- Transports a `PosAmpEndDecisive` witness along a state-space equivalence `e : Q ≃ Q'`. -/
noncomputable def posAmp_reindex {Q Q' α : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype Q'] [DecidableEq Q'] (e : Q ≃ Q') {M : OneWayQFA Q α}
    {L : Set (List α)} {a : ℝ} (h : PosAmpEndDecisive M L a) :
    PosAmpEndDecisive (reindexOneWayQFA e M) L a where
  step := fun sym => reindexUnitary e (h.step sym)
  accept := h.accept.map e.toEmbedding
  reject := h.reject.map e.toEmbedding
  disjoint := (Finset.disjoint_map e.toEmbedding).mpr h.disjoint
  isMM := by dsimp only [reindexOneWayQFA]; rw [h.isMM]; rfl
  a_pos := h.a_pos
  a_le_one := h.a_le_one
  accept_nonempty := ⟨e h.accept_nonempty.choose, Finset.mem_map.mpr ⟨_, h.accept_nonempty.choose_spec, rfl⟩⟩
  no_mid_accept := fun w => by
    have hb : (basisKet (reindexOneWayQFA e M).init : Q' → ℂ) = basisKet M.init ∘ e.symm := by
      ext q'; by_cases hq : q' = e M.init <;> simp [reindexOneWayQFA, basisKet, hq, Equiv.symm_apply_eq]
    rw [hb, mmRun_reindex]; exact h.no_mid_accept w
  end_amp_nonneg := fun w q' hq' => by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hq'
    have hb : (basisKet (reindexOneWayQFA e M).init : Q' → ℂ) = basisKet M.init ∘ e.symm := by
      ext x; by_cases hx : x = e M.init <;> simp [reindexOneWayQFA, basisKet, hx, Equiv.symm_apply_eq]
    rw [hb, mmRun_reindex]; dsimp only
    obtain ⟨r, hr0, hr_eq⟩ := h.end_amp_nonneg w q hq
    refine ⟨r, hr0, ?_⟩
    simp only [reindexUnitary, Matrix.mulVec, dotProduct, Matrix.reindex_apply,
      Matrix.submatrix_apply, Function.comp_apply]
    change (∑ k, (h.step (Sum.inr true)).val (e.symm (e q)) (e.symm k) *
      (mmRun h.step h.accept h.reject (basisKet M.init, 0, 0) (Sum.inr false :: w.map Sum.inl)).1
        (e.symm k)) = (r : ℂ)
    rw [Equiv.symm_apply_apply]
    rw [Equiv.sum_comp e.symm (fun k => (h.step (Sum.inr true)).val q k *
      (mmRun h.step h.accept h.reject (basisKet M.init, 0, 0) (Sum.inr false :: w.map Sum.inl)).1 k)]
    exact hr_eq
  zero_out := fun w hw => by rw [reindexOneWayQFA_acceptanceWeight]; exact h.zero_out w hw
  pos_in := fun w hw => by rw [reindexOneWayQFA_acceptanceWeight]; exact h.pos_in w hw

/-- Transports an `EndDecisiveIsolated` witness along a state-space equivalence `e : Q ≃ Q'`. -/
noncomputable def endDecisive_reindex {Q Q' α : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype Q'] [DecidableEq Q'] (e : Q ≃ Q') {M : OneWayQFA Q α}
    {L : Set (List α)} {a b : ℝ} (h : EndDecisiveIsolated M L a b) :
    EndDecisiveIsolated (reindexOneWayQFA e M) L a b where
  step := fun sym => reindexUnitary e (h.step sym)
  accept := h.accept.map e.toEmbedding
  reject := h.reject.map e.toEmbedding
  disjoint := (Finset.disjoint_map e.toEmbedding).mpr h.disjoint
  isMM := by dsimp only [reindexOneWayQFA]; rw [h.isMM]; rfl
  bounds := h.bounds
  no_mid_accept := fun w => by
    have hb : (basisKet (reindexOneWayQFA e M).init : Q' → ℂ) = basisKet M.init ∘ e.symm := by
      ext q'; by_cases hq : q' = e M.init <;> simp [reindexOneWayQFA, basisKet, hq, Equiv.symm_apply_eq]
    rw [hb, mmRun_reindex]; exact h.no_mid_accept w
  upper_out := fun w hw => by rw [reindexOneWayQFA_acceptanceWeight]; exact h.upper_out w hw
  lower_in := fun w hw => by rw [reindexOneWayQFA_acceptanceWeight]; exact h.lower_in w hw

/-- Real Householder reflection unitary `I - 2 u uᵀ` for a unit vector `u : Q → ℝ`. -/
noncomputable def householderRefl {Q : Type*} [Fintype Q] [DecidableEq Q]
    (u : Q → ℝ) (hu : ∑ q : Q, u q ^ 2 = 1) : Matrix.unitaryGroup Q ℂ where
  val := Matrix.of fun i j => (if i = j then (1 : ℂ) else 0) - 2 * ((u i * u j : ℝ) : ℂ)
  property := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Matrix.one_apply]
    have hstar : ∀ k : Q, star ((if k = i then (1 : ℂ) else 0) - 2 * ((u k * u i : ℝ) : ℂ)) =
        (if i = k then (1 : ℂ) else 0) - 2 * ((u i * u k : ℝ) : ℂ) := fun k => by
      simp only [Complex.star_def, map_sub, map_mul, map_ofNat, Complex.conj_ofReal]
      by_cases h : k = i
      · simp [h, mul_comm]
      · simp [h, Ne.symm h, mul_comm]
    simp_rw [hstar, sub_mul, mul_sub, Finset.sum_sub_distrib]
    have h1 : (∑ k : Q, (if i = k then (1 : ℂ) else 0) * (if k = j then 1 else 0)) =
        if i = j then 1 else 0 := by
      rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk.symm]) (by simp)]; simp
    have h2 : (∑ k : Q, (if i = k then (1 : ℂ) else 0) * (2 * ((u k * u j : ℝ) : ℂ))) =
        2 * ((u i * u j : ℝ) : ℂ) := by
      rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk.symm]) (by simp)]; simp
    have h3 : (∑ k : Q, (2 * ((u i * u k : ℝ) : ℂ)) * (if k = j then (1 : ℂ) else 0)) =
        2 * ((u i * u j : ℝ) : ℂ) := by
      rw [Finset.sum_eq_single j (fun k _ hk => by simp [hk]) (by simp)]; simp
    have h4 : (∑ k : Q, (2 * ((u i * u k : ℝ) : ℂ)) * (2 * ((u k * u j : ℝ) : ℂ))) =
        4 * ((u i * u j : ℝ) : ℂ) := by
      have ht : ∀ k : Q, (2 * ((u i * u k : ℝ) : ℂ)) * (2 * ((u k * u j : ℝ) : ℂ)) =
          (4 * ((u i * u j : ℝ) : ℂ)) * ((u k ^ 2 : ℝ) : ℂ) := fun k => by push_cast; ring
      simp_rw [ht, ← Finset.mul_sum, ← Complex.ofReal_sum, hu, Complex.ofReal_one, mul_one]
    rw [h1, h2, h3, h4]; ring

/-- Action of `householderRefl u` on any complex state vector `v : Q → ℂ`. -/
theorem householderRefl_mulVec_apply {Q : Type*} [Fintype Q] [DecidableEq Q]
    (u : Q → ℝ) (v : Q → ℂ) (hu : ∑ q : Q, u q ^ 2 = 1) (i : Q) :
    ((householderRefl u hu).val *ᵥ v) i =
      v i - 2 * (∑ q : Q, (u q : ℂ) * v q) * (u i : ℂ) := by
  simp only [householderRefl, Matrix.mulVec, dotProduct, Matrix.of_apply,
    sub_mul, Finset.sum_sub_distrib]
  have h1 : (∑ q : Q, (if i = q then (1 : ℂ) else 0) * v q) = v i := by
    rw [Finset.sum_eq_single i (fun q _ hq => by simp [hq.symm]) (by simp)]; simp
  have h2 : (∑ q : Q, 2 * ((u i * u q : ℝ) : ℂ) * v q) =
      2 * (∑ q : Q, (u q : ℂ) * v q) * (u i : ℂ) := by
    have ht : ∀ q : Q, 2 * ((u i * u q : ℝ) : ℂ) * v q =
        (2 * (u i : ℂ)) * ((u q : ℂ) * v q) := fun q => by push_cast; ring
    simp_rw [ht, ← Finset.mul_sum]; ring
  rw [h1, h2]

/-- Action of `householderRefl u` on any real state vector `v : Q → ℝ`. -/
theorem householderRefl_mulVec_real {Q : Type*} [Fintype Q] [DecidableEq Q]
    (u v : Q → ℝ) (hu : ∑ q : Q, u q ^ 2 = 1) (i : Q) :
    ((householderRefl u hu).val *ᵥ (fun q => (v q : ℂ))) i =
      ((v i - 2 * (∑ q : Q, u q * v q) * u i : ℝ) : ℂ) := by
  rw [householderRefl_mulVec_apply]; push_cast; rfl

private theorem mmRun_mem_non {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (step : TapeSymbol α → Matrix.unitaryGroup Q ℂ)
    (accept reject : Finset Q) (init : Q) (hinit : init ∉ accept ∪ reject)
    (xs : List (TapeSymbol α)) (q : Q) (hq : q ∈ accept ∪ reject) :
    (mmRun step accept reject (basisKet init, 0, 0) xs).1 q = 0 := by
  induction xs using List.reverseRecOn with
  | nil => simp [mmRun, basisKet, show q ≠ init from fun h => hinit (h ▸ hq)]
  | append_singleton xs a _ =>
      rw [mmRun_append, mmRun, mmStep, mmRun]
      dsimp only [projVec]
      exact ite_eq_right_iff.mpr fun h => absurd hq (by simpa [Finset.mem_compl] using h)

private theorem no_mid_accept_of_fix {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (step : TapeSymbol α → Matrix.unitaryGroup Q ℂ)
    (accept reject : Finset Q) (init : Q) (hinit : init ∉ accept ∪ reject)
    (hfix : ∀ x ≠ Sum.inr true, ∀ (v : Q → ℂ) (q : Q), q ∈ accept → ((step x).val *ᵥ v) q = v q) :
    ∀ w : List α,
      (mmRun step accept reject (basisKet init, 0, 0)
        (Sum.inr false :: w.map Sum.inl)).2.1 = 0 := by
  have hstep : ∀ (xs : List (TapeSymbol α)) (x : TapeSymbol α), x ≠ Sum.inr true →
      subsetWeight accept ((step x).val *ᵥ (mmRun step accept reject (basisKet init, 0, 0) xs).1) = 0 :=
    fun xs x hx => Finset.sum_eq_zero fun q hq => by
      rw [hfix x hx _ q hq, mmRun_mem_non step accept reject init hinit xs q (Finset.mem_union_left _ hq)]
      simp
  intro w; induction w using List.reverseRecOn with
  | nil =>
      rw [List.map_nil, mmRun, mmStep, mmRun, zero_add]
      exact hstep [] (Sum.inr false) (by simp)
  | append_singleton w a ih =>
      rw [List.map_append, List.map_singleton, ← List.cons_append, mmRun_append, mmRun, mmStep, mmRun, ih, zero_add]
      exact hstep _ (Sum.inl a) (by simp)

private def matchStep {α : Type*} [DecidableEq α] (z : List α) (m : ℕ) (a : α) : ℕ :=
  if h : m < z.length then if a = z[m]'h then m + 1 else m else m

private theorem sublist_cons_iff_eq {α : Type*} [DecidableEq α] {b a : α} {p w : List α} :
    (b :: p).Sublist (a :: w) ↔ if a = b then p.Sublist w else (b :: p).Sublist w := by
  by_cases hab : a = b
  · subst hab; simp only [↓reduceIte]; constructor
    · intro h; cases h with
      | cons _ h1 => exact (List.sublist_cons_self a p).trans h1
      | cons_cons _ h1 => exact h1
    · exact List.Sublist.cons_cons a
  · simp only [hab, ↓reduceIte]; constructor
    · intro h; cases h with
      | cons _ h1 => exact h1
      | cons_cons => exact absurd rfl hab
    · exact List.Sublist.cons a

private theorem drop_sublist_iff {α : Type*} [DecidableEq α] (z : List α) :
    ∀ (w : List α) (m : ℕ), m ≤ z.length →
      ((z.drop m).Sublist w ↔ w.foldl (matchStep z) m = z.length) := by
  intro w; induction w with
  | nil =>
      intro m hm
      simp only [List.foldl_nil, List.sublist_nil, List.drop_eq_nil_iff]
      omega
  | cons a w ih =>
      intro m hm
      by_cases h : m < z.length
      · have hdrop : z.drop m = z[m] :: z.drop (m + 1) := List.drop_eq_getElem_cons h
        rw [List.foldl_cons, matchStep, dite_eq_left_of_eq_true (eq_true h), hdrop, sublist_cons_iff_eq]
        by_cases ha : a = z[m]
        · simp only [ha, ↓reduceIte]; exact ih (m + 1) h
        · simp only [ha, ↓reduceIte]; rw [← hdrop]; exact ih m hm
      · have hm_eq : m = z.length := by omega
        have hnil : z.drop m = [] := List.drop_eq_nil_of_le (by omega)
        have hst : ∀ u : List α, u.foldl (matchStep z) m = m := fun u => by
          induction u with
          | nil => rfl
          | cons x u ihu => rw [List.foldl_cons, matchStep, dite_eq_right_of_eq_false (eq_false h)]; exact ihu
        rw [hnil, hst]; simp [hm_eq]

private theorem partial_subword_nil {α : Type*} :
    ∃ (n : ℕ) (M : OneWayQFA (Fin n) α) (a : ℝ),
      Nonempty (PosAmpEndDecisive M (subwordLang []) a) := by
  let accept : Finset (Fin 2) := {1}
  let reject : Finset (Fin 2) := ∅
  have hdisj : Disjoint accept reject := Finset.disjoint_empty_right _
  let step : TapeSymbol α → Matrix.unitaryGroup (Fin 2) ℂ
    | Sum.inr true => permUnitary (Equiv.swap (0 : Fin 2) 1)
    | _ => 1
  let M : OneWayQFA (Fin 2) α := ⟨0, .measureMany step accept reject hdisj⟩
  have hrun : ∀ xs : List (TapeSymbol α), (∀ x ∈ xs, x ≠ Sum.inr true) →
      mmRun step accept reject (basisKet 0, 0, 0) xs = (basisKet 0, 0, 0) := by
    intro xs; induction xs using List.reverseRecOn with
    | nil => intro _; rfl
    | append_singleton xs x ih =>
        intro hx
        have hxs : ∀ y ∈ xs, y ≠ Sum.inr true := fun y hy => hx y (by simp [hy])
        have hxne : x ≠ Sum.inr true := hx x (by simp)
        have hstep : step x = 1 := by
          cases x with | inl _ => rfl | inr b => cases b <;> [rfl; exact absurd rfl hxne]
        rw [mmRun_append, ih hxs, mmRun, mmStep, mmRun, hstep, Submonoid.coe_one, Matrix.one_mulVec]
        refine Prod.ext (funext fun q => ?_) (Prod.ext ?_ ?_)
        · fin_cases q <;> simp [projVec, basisKet, accept, reject]
        · simp [accept, subsetWeight, basisKet]
        · simp [reject, subsetWeight]
  have hfix : ∀ x ≠ Sum.inr true, ∀ (v : Fin 2 → ℂ) q, q ∈ accept → ((step x).val *ᵥ v) q = v q := by
    intro x hx v q _; have hstep : step x = 1 := by
      cases x with | inl _ => rfl | inr b => cases b <;> [rfl; exact absurd rfl hx]
    rw [hstep, Submonoid.coe_one, Matrix.one_mulVec]
  refine ⟨2, M, 1, ⟨{
    step := step, accept := accept, reject := reject, disjoint := hdisj, isMM := rfl
    a_pos := zero_lt_one, a_le_one := le_rfl, accept_nonempty := ⟨1, Finset.mem_singleton_self _⟩
    no_mid_accept := no_mid_accept_of_fix step accept reject 0 (by simp [accept, reject]) hfix
    end_amp_nonneg := fun w q hq => by
      have hq1 : q = 1 := Finset.mem_singleton.mp hq; subst hq1
      have hp : ∀ x ∈ Sum.inr false :: w.map Sum.inl, x ≠ Sum.inr true := fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx; simp; rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; simp
      rw [hrun _ hp]; refine ⟨1, zero_le_one, ?_⟩
      change ((permUnitary (Equiv.swap (0 : Fin 2) 1)).val *ᵥ basisKet 0) 1 = 1
      rw [permUnitary_mulVec_basis]; simp [basisKet]
    zero_out := fun w hw => absurd (List.nil_sublist w) hw
    pos_in := fun w _ => by
      have hp : ∀ x ∈ Sum.inr false :: w.map Sum.inl, x ≠ Sum.inr true := fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx; simp; rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; simp
      dsimp only [OneWayQFA.acceptanceWeight, M, measureManyWeight]
      rw [show markedWord w = (Sum.inr false :: w.map Sum.inl) ++ [Sum.inr true] from rfl,
        mmRun_append, hrun _ hp, mmRun, mmStep, mmRun]
      change 1 ≤ 0 + subsetWeight {1} ((permUnitary (Equiv.swap (0 : Fin 2) 1)).val *ᵥ basisKet 0)
      rw [permUnitary_mulVec_basis]; simp [subsetWeight, basisKet]
  }⟩⟩

private abbrev QSub (k : ℕ) : Type := (Fin k × Bool) ⊕ Unit ⊕ (Fin k ⊕ Fin k)
private def subAcc (k : ℕ) : QSub k := Sum.inr (Sum.inl ())
private def subRejKill (k : ℕ) (i : Fin k) : QSub k := Sum.inr (Sum.inr (Sum.inl i))
private def subRejShift (k : ℕ) (i : Fin k) : QSub k := Sum.inr (Sum.inr (Sum.inr i))

private def killDir (k : ℕ) (i : Fin k) : QSub k → ℝ
  | Sum.inl (j, false) => if j.1 + 1 = i.1 then 1 else if j = i then -1 else 0
  | Sum.inl (j, true) => if j.1 + 1 = i.1 ∨ j = i then -1 else 0
  | Sum.inr (Sum.inr (Sum.inl j)) => if j = i then -2 else 0
  | _ => 0

private lemma killDir_sq_sum {k : ℕ} (i : Fin k) (hi : 0 < i.1) :
    (∑ q : QSub k, killDir k i q ^ 2) = 8 := by
  let ip : Fin k := ⟨i.1 - 1, by omega⟩
  have hne : ip ≠ i := Fin.ne_of_val_ne (by dsimp [ip]; omega)
  have hd : Disjoint ({ip, i} : Finset (Fin k)) (Finset.univ \ {ip, i}) := disjoint_sdiff_self_right
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool, killDir,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, add_zero, zero_add]
  have hcell : (∑ j : Fin k, ((if j.1 + 1 = i.1 ∨ j = i then (-1 : ℝ) else 0) ^ 2 +
      (if j.1 + 1 = i.1 then (1 : ℝ) else if j = i then -1 else 0) ^ 2)) = 4 := by
    rw [← Finset.union_sdiff_of_subset (Finset.subset_univ {ip, i}), Finset.sum_union hd, Finset.sum_pair hne]
    rw [Finset.sum_eq_zero (s := Finset.univ \ {ip, i}) (fun j hj => by
      have hjp : j.1 + 1 ≠ i.1 := fun h => by
        have : j = ip := Fin.ext (by dsimp [ip]; omega); simp [this] at hj
      have hji : j ≠ i := fun h => by simp [h] at hj
      simp [hjp, hji]), add_zero]
    simp [show ip.1 + 1 = i.1 by dsimp [ip]; omega]; norm_num
  have hrk : (∑ j : Fin k, (if j = i then (-2 : ℝ) else 0) ^ 2) = 4 := by
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]; norm_num
  linarith

private noncomputable def killUnitVec (k : ℕ) (i : Fin k) (q : QSub k) : ℝ :=
  killDir k i q / Real.sqrt 8

private noncomputable def killU (k : ℕ) (i : Fin k) (hi : 0 < i.1) :
    Matrix.unitaryGroup (QSub k) ℂ :=
  householderRefl (killUnitVec k i) (by
    simp_rw [killUnitVec, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8), ← Finset.sum_div,
      killDir_sq_sum i hi]; norm_num)

private def shiftU (k : ℕ) (i : Fin k) : Matrix.unitaryGroup (QSub k) ℂ :=
  permUnitary (Equiv.swap (Sum.inl (i, true)) (subRejShift k i))

private noncomputable def runStepU (k : ℕ) (i : Fin k) : Matrix.unitaryGroup (QSub k) ℂ :=
  if hi : 0 < i.1 then shiftU k i * killU k i hi else shiftU k i

private noncomputable def wordStepU {α : Type*} [DecidableEq α] (z : List α) (a : α) :
    Matrix.unitaryGroup (QSub z.length) ℂ :=
  (((List.finRange z.length).filter (fun i => z[i] = a)).reverse).foldl
    (fun acc i => runStepU z.length i * acc) 1

private noncomputable def killNon {k : ℕ} (i : Fin k) (hi : 0 < i.1)
    (c : Fin k × Bool → ℝ) : Fin k × Bool → ℝ :=
  let ip : Fin k := ⟨i.1 - 1, by omega⟩
  let s : ℝ := ((c (ip, false) - c (ip, true)) - (c (i, false) + c (i, true))) / 4
  fun (j, b) =>
    if j.1 + 1 = i.1 then if b then c (j, true) + s else c (j, false) - s
    else if j = i then c (j, b) + s else c (j, b)

private def shiftNon {k : ℕ} (i : Fin k) (c : Fin k × Bool → ℝ) : Fin k × Bool → ℝ :=
  fun (j, b) => if j = i ∧ b then 0 else c (j, b)

private noncomputable def stepNon {k : ℕ} (i : Fin k) (c : Fin k × Bool → ℝ) : Fin k × Bool → ℝ :=
  if hi : 0 < i.1 then shiftNon i (killNon i hi c) else shiftNon i c

private structure CellInv {k : ℕ} (c : Fin k × Bool → ℝ) : Prop where
  ord : ∀ j : Fin k, 0 ≤ c (j, true) ∧ c (j, true) ≤ c (j, false)
  dom : ∀ (j : Fin k) (hj : j.1 + 1 < k),
    c (⟨j.1 + 1, hj⟩, false) + c (⟨j.1 + 1, hj⟩, true) ≤ c (j, false) - c (j, true)

private lemma killNon_inv {k : ℕ} (i : Fin k) (hi : 0 < i.1) {c : Fin k × Bool → ℝ}
    (hc : CellInv c) : CellInv (killNon i hi c) := by
  let ip : Fin k := ⟨i.1 - 1, by omega⟩
  let s : ℝ := ((c (ip, false) - c (ip, true)) - (c (i, false) + c (i, true))) / 4
  have hdom : c (i, false) + c (i, true) ≤ c (ip, false) - c (ip, true) := by
    simpa [ip, show i.1 - 1 + 1 = i.1 by omega] using hc.dom ip (by dsimp [ip]; omega)
  have hs0 : 0 ≤ s := by dsimp only [s]; linarith
  have hord_i := hc.ord i; have hord_ip := hc.ord ip
  have hk_ip : killNon i hi c (ip, false) = c (ip, false) - s ∧
      killNon i hi c (ip, true) = c (ip, true) + s := by
    constructor <;> (dsimp only [killNon, s, ip]; simp [show i.1 - 1 + 1 = i.1 by omega])
  have hk_i : killNon i hi c (i, false) = c (i, false) + s ∧
      killNon i hi c (i, true) = c (i, true) + s := by
    constructor <;> (dsimp only [killNon, s, ip]; simp)
  have hk_oth : ∀ j : Fin k, j ≠ ip → j ≠ i →
      killNon i hi c (j, false) = c (j, false) ∧ killNon i hi c (j, true) = c (j, true) := fun j h1 h2 => by
    have hj1 : j.1 + 1 ≠ i.1 := fun h => h1 (Fin.ext (by dsimp [ip]; omega))
    constructor <;> (dsimp only [killNon]; simp [hj1, h2])
  refine ⟨fun j => ?_, fun j hj => ?_⟩
  · by_cases h1 : j = ip
    · subst h1; rw [hk_ip.1, hk_ip.2]; dsimp only [s]; constructor <;> linarith
    · by_cases h2 : j = i
      · subst h2; rw [hk_i.1, hk_i.2]; constructor <;> linarith
      · rw [(hk_oth j h1 h2).1, (hk_oth j h1 h2).2]; exact hc.ord j
  · have hj_ord := hc.dom j hj
    by_cases hjp : j = ip
    · have hjn : (⟨j.1 + 1, hj⟩ : Fin k) = i :=
        Fin.ext (by dsimp [ip]; rw [congrArg Fin.val hjp]; dsimp [ip]; omega)
      have hkip := hk_ip; rw [← hjp] at hkip
      rw [hjn, hk_i.1, hk_i.2, hkip.1, hkip.2]; dsimp only [s]
      have hce : c (j, false) = c (ip, false) ∧ c (j, true) = c (ip, true) := by rw [hjp]; exact ⟨rfl, rfl⟩
      linarith
    · by_cases hji : j = i
      · have hjn1 : (⟨j.1 + 1, hj⟩ : Fin k) ≠ ip :=
          Fin.ne_of_val_ne (by dsimp [ip]; rw [congrArg Fin.val hji]; omega)
        have hjn2 : (⟨j.1 + 1, hj⟩ : Fin k) ≠ i :=
          Fin.ne_of_val_ne (by dsimp; rw [congrArg Fin.val hji]; omega)
        have hki : killNon i hi c (j, false) = c (j, false) + s ∧
            killNon i hi c (j, true) = c (j, true) + s := by rw [hji]; exact hk_i
        rw [(hk_oth _ hjn1 hjn2).1, (hk_oth _ hjn1 hjn2).2, hki.1, hki.2]
        linarith
      · by_cases hjnp : (⟨j.1 + 1, hj⟩ : Fin k) = ip
        · rw [hjnp, hk_ip.1, hk_ip.2, (hk_oth j hjp hji).1, (hk_oth j hjp hji).2]
          rw [hjnp] at hj_ord; linarith
        · have hjni : (⟨j.1 + 1, hj⟩ : Fin k) ≠ i := Fin.ne_of_val_ne (by
            dsimp; intro h; apply hjp; exact Fin.ext (by dsimp [ip]; omega))
          rw [(hk_oth _ hjnp hjni).1, (hk_oth _ hjnp hjni).2, (hk_oth j hjp hji).1, (hk_oth j hjp hji).2]
          exact hj_ord

private lemma shiftNon_inv {k : ℕ} (i : Fin k) {c : Fin k × Bool → ℝ} (hc : CellInv c) :
    CellInv (shiftNon i c) := by
  have hsh : ∀ x : Fin k, shiftNon i c (x, false) = c (x, false) ∧
      shiftNon i c (x, true) = if x = i then 0 else c (x, true) := fun x => by
    simp [shiftNon]
  refine ⟨fun j => ?_, fun j hj => ?_⟩
  · rw [(hsh j).1, (hsh j).2]
    split_ifs
    · exact ⟨le_rfl, (hc.ord j).1.trans (hc.ord j).2⟩
    · exact hc.ord j
  · rw [(hsh _).1, (hsh _).2, (hsh j).1, (hsh j).2]
    have h1 := hc.dom j hj; have ho1 := hc.ord j; have ho2 := hc.ord ⟨j.1 + 1, hj⟩
    split_ifs <;> linarith

private lemma stepNon_inv {k : ℕ} (i : Fin k) {c : Fin k × Bool → ℝ} (hc : CellInv c) :
    CellInv (stepNon i c) := by
  dsimp only [stepNon]; split_ifs with hi
  · exact shiftNon_inv i (killNon_inv i hi hc)
  · exact shiftNon_inv i hc

private structure MatchedInv {k : ℕ} (hk : 0 < k) (c : Fin k × Bool → ℝ) (m : ℕ) : Prop where
  cell : CellInv c
  mle : m ≤ k
  head0 : m = 0 → Real.sqrt (1 / 2) ≤ c (⟨0, hk⟩, false)
  zero_gt : ∀ j : Fin k, m < j.1 → c (j, false) = 0 ∧ c (j, true) = 0
  eq_cur : ∀ h : m < k, c (⟨m, h⟩, true) = c (⟨m, h⟩, false)
  gap_prev : 0 < m → ∀ hp : m - 1 < k,
    (1 / 4 : ℝ) ^ (m - 1) * Real.sqrt (1 / 2) ≤ c (⟨m - 1, hp⟩, false) - c (⟨m - 1, hp⟩, true)

private lemma stepNon_gt_id {k : ℕ} {hk : 0 < k} {c : Fin k × Bool → ℝ} {m : ℕ}
    (hm : MatchedInv hk c m) (i : Fin k) (hi : m < i.1) : stepNon i c = c := by
  have hip : 0 < i.1 := by omega
  have hzi := hm.zero_gt i hi
  have hgap : c (⟨i.1 - 1, by omega⟩, false) - c (⟨i.1 - 1, by omega⟩, true) = 0 := by
    by_cases heq : i.1 - 1 = m
    · have hmlt : m < k := by omega
      have h1 : (⟨i.1 - 1, by omega⟩ : Fin k) = ⟨m, hmlt⟩ := Fin.ext heq
      rw [h1, hm.eq_cur hmlt, sub_self]
    · have hzp := hm.zero_gt ⟨i.1 - 1, by omega⟩ (by dsimp; omega)
      rw [hzp.1, hzp.2, sub_self]
  have hk_id : killNon i hip c = c := by
    ext ⟨j, b⟩; dsimp only [killNon]
    have hs : ((c (⟨i.1 - 1, by omega⟩, false) - c (⟨i.1 - 1, by omega⟩, true)) -
        (c (i, false) + c (i, true))) / 4 = 0 := by rw [hgap, hzi.1, hzi.2]; norm_num
    change (if j.1 + 1 = i.1 then if b then c (j, true) + _ else c (j, false) - _
      else if j = i then c (j, b) + _ else c (j, b)) = c (j, b)
    rw [hs]; cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;> ring
  dsimp only [stepNon]; rw [dite_eq_left_of_eq_true (eq_true hip), hk_id]
  ext ⟨j, b⟩; dsimp only [shiftNon]
  by_cases hji : j = i
  · subst hji; cases b <;> simp [hzi.2]
  · simp [hji]

private lemma stepNon_ge_eq {k : ℕ} (i : Fin k) (c : Fin k × Bool → ℝ)
    {j : Fin k} (hj : i.1 < j.1) (b : Bool) : stepNon i c (j, b) = c (j, b) := by
  dsimp only [stepNon]; split_ifs with hi
  · dsimp only [shiftNon, killNon]
    simp [show j ≠ i from Fin.ne_of_val_ne (by omega), show j.1 + 1 ≠ i.1 by omega]
  · dsimp only [shiftNon]; simp [show j ≠ i from Fin.ne_of_val_ne (by omega)]

private lemma stepNon_lt_preserves {k : ℕ} {hk : 0 < k} {c : Fin k × Bool → ℝ} {m : ℕ}
    (hm : MatchedInv hk c m) (i : Fin k) (hi : i.1 < m) : MatchedInv hk (stepNon i c) m := by
  refine ⟨stepNon_inv i hm.cell, hm.mle, fun h0 => by omega, fun j hj => ?_, fun hlt => ?_, fun h0 hp => ?_⟩
  · rw [stepNon_ge_eq i c (by omega), stepNon_ge_eq i c (by omega)]; exact hm.zero_gt j hj
  · rw [stepNon_ge_eq i c (by dsimp; omega), stepNon_ge_eq i c (by dsimp; omega)]; exact hm.eq_cur hlt
  · by_cases hip : i.1 = m - 1
    · have hieq : (⟨m - 1, hp⟩ : Fin k) = i := Fin.ext hip.symm
      rw [hieq]; have hprev := hm.gap_prev h0 hp; rw [hieq] at hprev
      dsimp only [stepNon]; split_ifs with hi0
      · dsimp only [shiftNon, killNon]
        simp only [show i.1 + 1 ≠ i.1 by omega, ↓reduceIte, Bool.false_eq_true, and_false, and_true]
        have hnn := (killNon_inv i hi0 hm.cell).ord i
        dsimp only [killNon] at hnn; simp only [show i.1 + 1 ≠ i.1 by omega, ↓reduceIte] at hnn; linarith
      · dsimp only [shiftNon]; simp only [Bool.false_eq_true, and_false, and_true, ↓reduceIte]
        linarith [(hm.cell.ord i).1]
    · rw [stepNon_ge_eq i c (by dsimp; omega), stepNon_ge_eq i c (by dsimp; omega)]; exact hm.gap_prev h0 hp

private lemma stepNon_cur_advances {k : ℕ} {hk : 0 < k} {c : Fin k × Bool → ℝ} {m : ℕ}
    (hm : MatchedInv hk c m) (h : m < k) : MatchedInv hk (stepNon ⟨m, h⟩ c) (m + 1) := by
  let i : Fin k := ⟨m, h⟩
  refine ⟨stepNon_inv i hm.cell, h, fun h0 => by omega, fun j hj => ?_, fun hlt => ?_, fun _ hp => ?_⟩
  · rw [stepNon_ge_eq i c (by dsimp [i]; omega), stepNon_ge_eq i c (by dsimp [i]; omega)]
    exact hm.zero_gt j (by omega)
  · rw [stepNon_ge_eq i c (by dsimp [i]; omega), stepNon_ge_eq i c (by dsimp [i]; omega)]
    have hz := hm.zero_gt ⟨m + 1, hlt⟩ (by dsimp; omega); rw [hz.1, hz.2]
  · have hieq : (⟨m + 1 - 1, hp⟩ : Fin k) = ⟨m, h⟩ := Fin.ext rfl
    rw [hieq, show m + 1 - 1 = m by omega]; dsimp only [stepNon, i]
    split_ifs with hi0
    · dsimp only [shiftNon, killNon]
      simp only [show m + 1 ≠ m by omega, ↓reduceIte, Bool.false_eq_true, and_false, and_true, sub_zero]
      have hcur := hm.eq_cur h; have hnn := (hm.cell.ord ⟨m, h⟩).1
      have hgp := hm.gap_prev hi0 (by omega)
      have hpow : (1 / 4 : ℝ) ^ m * Real.sqrt (1 / 2) =
          (1 / 4) * ((1 / 4 : ℝ) ^ (m - 1) * Real.sqrt (1 / 2)) := by
        have hm1 : (1 / 4 : ℝ) ^ m = (1 / 4) * (1 / 4) ^ (m - 1) := by
          cases m with | zero => omega | succ m' => simp [pow_succ']
        rw [hm1]; ring
      linarith
    · have hm0 : m = 0 := by omega
      dsimp only [shiftNon]; simp only [Bool.false_eq_true, and_false, and_true, ↓reduceIte, sub_zero]
      have h0 := hm.head0 hm0; subst hm0; simpa using h0

private lemma sorted_split_at {n : ℕ} (L : List (Fin n)) (hp : L.Pairwise (· < ·)) (k : Fin n) :
    L = L.filter (· < k) ++ (if k ∈ L then [k] else []) ++ L.filter (k < ·) := by
  induction L with
  | nil => simp
  | cons x xs ih =>
      obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp hp
      rcases lt_trichotomy x k with hlt | rfl | hgt
      · simp only [List.filter_cons, decide_eq_true hlt, ↓reduceIte, List.mem_cons, (ne_of_lt hlt).symm,
          false_or, decide_eq_false (not_lt.mpr hlt.le), List.cons_append]
        exact congrArg (x :: ·) (ih hxs)
      · have hnof : xs.filter (· < x) = [] := List.filter_eq_nil_iff.mpr fun y hy => by
          simpa using not_lt_of_gt (hx y hy)
        have hall : xs.filter (x < ·) = xs := List.filter_eq_self.mpr fun y hy => decide_eq_true (hx y hy)
        have hnx : x ∉ xs := fun h => lt_irrefl x (hx x h)
        simp [hnof, hall, hnx]
      · have hnof : (x :: xs).filter (· < k) = [] := List.filter_eq_nil_iff.mpr fun y hy => by
          have hyge : x ≤ y := by rcases List.mem_cons.mp hy with rfl | hy'; exact le_rfl; exact (hx y hy').le
          simpa using not_lt_of_gt (lt_of_lt_of_le hgt hyge)
        have hnk : k ∉ x :: xs := fun h => by
          rcases List.mem_cons.mp h with rfl | h' <;> [exact lt_irrefl _ hgt; exact lt_asymm hgt (hx k h')]
        have hall : (x :: xs).filter (k < ·) = x :: xs := List.filter_eq_self.mpr fun y hy => by
          rcases List.mem_cons.mp hy with rfl | hy' <;>
            [exact decide_eq_true hgt; exact decide_eq_true (lt_trans hgt (hx y hy'))]
        simp [hnof, hnk, hall]

private theorem foldl_stepNon_matchedInv {α : Type*} [DecidableEq α] (z : List α)
    (hk : 0 < z.length) {c : Fin z.length × Bool → ℝ} {m : ℕ}
    (hm : MatchedInv hk c m) (a : α) :
    MatchedInv hk ((((List.finRange z.length).filter (fun i => z[i] = a)).reverse).foldl
      (fun c' i => stepNon i c') c) (matchStep z m a) := by
  let L0 := (List.finRange z.length).filter (fun i => z[i] = a)
  have hgt_fold : ∀ (M : List (Fin z.length)) {c0 m0}, MatchedInv hk c0 m0 → (∀ i ∈ M, m0 < i.1) →
      M.foldl (fun c' i => stepNon i c') c0 = c0 := by
    intro M; induction M with
    | nil => intro _ _ _ _; rfl
    | cons i M ih =>
        intro c0 m0 hm0 hM; rw [List.foldl_cons, stepNon_gt_id hm0 i (hM i (by simp))]
        exact ih hm0 fun j hj => hM j (by simp [hj])
  have hlt_fold : ∀ (M : List (Fin z.length)) {c0 m0}, MatchedInv hk c0 m0 → (∀ i ∈ M, i.1 < m0) →
      MatchedInv hk (M.foldl (fun c' i => stepNon i c') c0) m0 := by
    intro M; induction M with
    | nil => intro c0 m0 hm0 _; exact hm0
    | cons i M ih =>
        intro c0 m0 hm0 hM
        exact ih (stepNon_lt_preserves hm0 i (hM i (by simp))) fun j hj => hM j (by simp [hj])
  dsimp only [matchStep]
  by_cases h : m < z.length
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    let k0 : Fin z.length := ⟨m, h⟩
    have hsp := congrArg List.reverse (sorted_split_at L0 ((List.pairwise_lt_finRange z.length).filter _) k0)
    simp only [List.reverse_append, List.append_assoc] at hsp
    have hgt : ∀ i ∈ (L0.filter (k0 < ·)).reverse, m < i.1 := fun i hi =>
      Fin.lt_def.mp (by simpa [k0] using (List.mem_filter.mp (List.mem_reverse.mp hi)).2)
    have hlt : ∀ i ∈ (L0.filter (· < k0)).reverse, i.1 < m := fun i hi =>
      Fin.lt_def.mp (by simpa [k0] using (List.mem_filter.mp (List.mem_reverse.mp hi)).2)
    change MatchedInv hk (L0.reverse.foldl (fun c' i => stepNon i c') c) _
    rw [hsp, List.foldl_append, hgt_fold _ hm hgt]
    by_cases ha : a = z[m]
    · have hk_mem : k0 ∈ L0 := List.mem_filter.mpr ⟨List.mem_finRange k0, by simp [k0, ha]⟩
      simp only [ha, hk_mem, ↓reduceIte, List.reverse_singleton, List.singleton_append, List.foldl_cons]
      exact hlt_fold _ (stepNon_cur_advances hm h) fun i hi => (hlt i hi).trans (Nat.lt_succ_self m)
    · have hk_nmem : k0 ∉ L0 := fun h' => ha (by
        have h1 : z[k0] = a := by simpa [L0] using (List.mem_filter.mp h').2
        exact h1.symm)
      simp only [ha, hk_nmem, ↓reduceIte, List.reverse_nil, List.nil_append]
      exact hlt_fold _ hm hlt
  · rw [dite_eq_right_of_eq_false (eq_false h)]
    exact hlt_fold L0.reverse hm fun i _ => lt_of_lt_of_le i.isLt (not_lt.mp h)

private lemma runStepU_mulVec_real {k : ℕ} (i : Fin k) (v : QSub k → ℝ)
    (hk0 : v (subRejKill k i) = 0) (hs0 : v (subRejShift k i) = 0) :
    ∃ v' : QSub k → ℝ,
      (runStepU k i).val *ᵥ (fun q => (v q : ℂ)) = (fun q => (v' q : ℂ)) ∧
      (∀ p, v' (Sum.inl p) = stepNon i (fun q => v (Sum.inl q)) p) ∧
      v' (subAcc k) = v (subAcc k) ∧
      (∀ j ≠ i, v' (subRejKill k j) = v (subRejKill k j) ∧ v' (subRejShift k j) = v (subRejShift k j)) := by
  let c : Fin k × Bool → ℝ := fun p => v (Sum.inl p)
  have hv1 : ∃ v1 : QSub k → ℝ,
      (if hi : 0 < i.1 then (killU k i hi).val *ᵥ (fun q => (v q : ℂ)) else (fun q => (v q : ℂ))) =
        (fun q => (v1 q : ℂ)) ∧
      (∀ p, v1 (Sum.inl p) = if hi : 0 < i.1 then killNon i hi c p else c p) ∧
      v1 (subAcc k) = v (subAcc k) ∧ v1 (subRejShift k i) = 0 ∧
      (∀ j ≠ i, v1 (subRejKill k j) = v (subRejKill k j) ∧ v1 (subRejShift k j) = v (subRejShift k j)) := by
    by_cases hi : 0 < i.1
    · simp only [hi, ↓reduceDIte]
      let ip : Fin k := ⟨i.1 - 1, by omega⟩
      let s : ℝ := ((c (ip, false) - c (ip, true)) - (c (i, false) + c (i, true))) / 4
      let v1 : QSub k → ℝ := fun q => v q - 2 * (∑ x : QSub k, killUnitVec k i x * v x) * killUnitVec k i q
      have hdot : (∑ x : QSub k, killDir k i x * v x) =
          (c (ip, false) - c (ip, true)) - (c (i, false) + c (i, true)) := by
        have hne : ip ≠ i := Fin.ne_of_val_ne (by dsimp [ip]; omega)
        have hd : Disjoint ({ip, i} : Finset (Fin k)) (Finset.univ \ {ip, i}) := disjoint_sdiff_self_right
        simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool, killDir,
          zero_mul, Finset.sum_const_zero, add_zero, zero_add]
        have hcell : (∑ j : Fin k, ((if j.1 + 1 = i.1 ∨ j = i then (-1 : ℝ) else 0) * v (Sum.inl (j, true)) +
            (if j.1 + 1 = i.1 then (1 : ℝ) else if j = i then -1 else 0) * v (Sum.inl (j, false)))) =
            (c (ip, false) - c (ip, true)) - (c (i, false) + c (i, true)) := by
          rw [← Finset.union_sdiff_of_subset (Finset.subset_univ {ip, i}), Finset.sum_union hd, Finset.sum_pair hne]
          rw [Finset.sum_eq_zero (s := Finset.univ \ {ip, i}) (fun j hj => by
            have hjp : j.1 + 1 ≠ i.1 := fun h => by
              have : j = ip := Fin.ext (by dsimp [ip]; omega); simp [this] at hj
            have hji : j ≠ i := fun h => by simp [h] at hj
            simp [hjp, hji]), add_zero]
          simp only [show ip.1 + 1 = i.1 by dsimp [ip]; omega, show i.1 + 1 ≠ i.1 by omega,
            true_or, or_true, ↓reduceIte]
          dsimp only [c]; ring
        have hrk : (∑ j : Fin k, (if j = i then (-2 : ℝ) else 0) * v (Sum.inr (Sum.inr (Sum.inl j)))) = 0 := by
          rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
          have hki' : v (Sum.inr (Sum.inr (Sum.inl i))) = 0 := hk0; simp [hki']
        linarith
      have hscale : 2 * (∑ x : QSub k, killUnitVec k i x * v x) / Real.sqrt 8 = s := by
        have hx : (∑ x : QSub k, killUnitVec k i x * v x) =
            ((c (ip, false) - c (ip, true)) - (c (i, false) + c (i, true))) / Real.sqrt 8 := by
          have ht : ∀ x, killUnitVec k i x * v x = (killDir k i x * v x) / Real.sqrt 8 :=
            fun x => by simp only [killUnitVec]; ring
          simp_rw [ht, ← Finset.sum_div, hdot]
        rw [hx]
        have hsn0 : Real.sqrt 8 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        dsimp only [s]; field_simp; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)]; ring
      refine ⟨v1, funext fun q => householderRefl_mulVec_real (killUnitVec k i) v _ q,
        fun ⟨j, b⟩ => ?_, by simp [v1, killUnitVec, killDir, subAcc],
        by simp only [v1, killUnitVec, killDir, subRejShift, zero_div, mul_zero, sub_zero]; exact hs0,
        fun j hj => ⟨by simp [v1, killUnitVec, killDir, subRejKill, hj],
          by simp [v1, killUnitVec, killDir, subRejShift]⟩⟩
      dsimp only [v1, killNon]
      have ht : 2 * (∑ x, killUnitVec k i x * v x) * killUnitVec k i (Sum.inl (j, b)) =
          s * killDir k i (Sum.inl (j, b)) := by rw [← hscale]; dsimp only [killUnitVec]; ring
      rw [ht]; cases b <;> dsimp only [killDir]
      · by_cases h1 : j.1 + 1 = i.1
        · simp only [h1, ↓reduceIte, Bool.false_eq_true, mul_one]; rfl
        · by_cases h2 : j = i
          · subst h2; simp only [show j.1 + 1 ≠ j.1 by omega, ↓reduceIte, mul_neg, mul_one, sub_neg_eq_add]; rfl
          · simp only [h1, h2, ↓reduceIte, mul_zero, sub_zero]; rfl
      · by_cases h1 : j.1 + 1 = i.1
        · simp only [h1, true_or, ↓reduceIte, mul_neg, mul_one, sub_neg_eq_add]; rfl
        · by_cases h2 : j = i
          · subst h2
            simp only [show j.1 + 1 ≠ j.1 by omega, or_true, ↓reduceIte, mul_neg, mul_one,
              sub_neg_eq_add]; rfl
          · simp only [h1, h2, or_self, ↓reduceIte, mul_zero, sub_zero]; rfl
    · simp only [hi, ↓reduceDIte]; exact ⟨v, rfl, fun _ => rfl, rfl, hs0, fun _ _ => ⟨rfl, rfl⟩⟩
  rcases hv1 with ⟨v1, hv1_eq, hv1_cell, hv1_acc, hv1_s0, hv1_other⟩
  let σ := Equiv.swap (Sum.inl (i, true)) (subRejShift k i)
  let v2 : QSub k → ℝ := fun q => v1 (σ.symm q)
  have hmv : (runStepU k i).val *ᵥ (fun q => (v q : ℂ)) = (fun q => (v2 q : ℂ)) := by
    dsimp only [runStepU]; split_ifs with hi
    · rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, show (killU k i hi).val *ᵥ _ = _ by simpa [hi] using hv1_eq]
      ext q; exact permUnitary_mulVec_apply σ _ q
    · rw [show (fun q => (v q : ℂ)) = (fun q => (v1 q : ℂ)) by simpa [hi] using hv1_eq]
      ext q; exact permUnitary_mulVec_apply σ _ q
  have hv2_cell : ∀ p, v2 (Sum.inl p) = stepNon i c p := fun ⟨j, b⟩ => by
    dsimp only [v2, σ, Equiv.symm_swap, stepNon]
    by_cases hjb : j = i ∧ b
    · rcases hjb with ⟨rfl, rfl⟩; simp only [Equiv.swap_apply_left, hv1_s0]
      split_ifs <;> simp [shiftNon]
    · have hne1 : (Sum.inl (j, b) : QSub k) ≠ Sum.inl (i, true) := fun h => hjb (by
        have := Prod.ext_iff.mp (Sum.inl.inj h); exact ⟨this.1, this.2⟩)
      rw [Equiv.swap_apply_of_ne_of_ne hne1 (by simp [subRejShift]), hv1_cell]
      split_ifs <;> simp [shiftNon, hjb]
  refine ⟨v2, hmv, hv2_cell, ?_, fun j hj => ⟨?_, ?_⟩⟩
  · dsimp only [v2, σ, Equiv.symm_swap]
    rw [Equiv.swap_apply_of_ne_of_ne (by simp [subAcc]) (by simp [subAcc, subRejShift])]; exact hv1_acc
  · dsimp only [v2, σ, Equiv.symm_swap]
    rw [Equiv.swap_apply_of_ne_of_ne (by simp [subRejKill]) (by simp [subRejKill, subRejShift])]
    exact (hv1_other j hj).1
  · dsimp only [v2, σ, Equiv.symm_swap]
    rw [Equiv.swap_apply_of_ne_of_ne (by simp [subRejShift]) (by simp [subRejShift, hj])]
    exact (hv1_other j hj).2

private lemma runStepU_fixes_acc {k : ℕ} (i : Fin k) (v : QSub k → ℂ) :
    ((runStepU k i).val *ᵥ v) (subAcc k) = v (subAcc k) := by
  have hsh : ∀ w : QSub k → ℂ, ((shiftU k i).val *ᵥ w) (subAcc k) = w (subAcc k) := fun w => by
    rw [shiftU, permUnitary_mulVec_apply, Equiv.symm_swap,
      Equiv.swap_apply_of_ne_of_ne (by simp [subAcc]) (by simp [subAcc, subRejShift])]
  dsimp only [runStepU]; split_ifs with hi
  · rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, hsh]
    simp only [killU, householderRefl, Matrix.mulVec, dotProduct, Matrix.of_apply,
      killUnitVec, killDir, subAcc]
    rw [Finset.sum_eq_single (subAcc k) (fun q _ hq => by
      simp only [subAcc] at hq; simp [Ne.symm hq]) (by simp)]
    simp [subAcc]
  · exact hsh v

private lemma wordStepU_fixes_acc {α : Type*} [DecidableEq α] (z : List α) (a : α) (v : QSub z.length → ℂ) :
    ((wordStepU z a).val *ᵥ v) (subAcc z.length) = v (subAcc z.length) := by
  suffices ∀ M : List (Fin z.length),
      ((M.foldl (fun acc i => runStepU z.length i * acc) 1).val *ᵥ v) (subAcc z.length) = v (subAcc z.length) from
    this _
  intro M; induction M using List.reverseRecOn with
  | nil => simp
  | append_singleton xs i ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, Submonoid.coe_mul,
        ← Matrix.mulVec_mulVec, runStepU_fixes_acc, ih]

private lemma wordStepU_mulVec_non {α : Type*} [DecidableEq α] (z : List α) (a : α)
    (c : Fin z.length × Bool → ℝ) :
    projVec (({subAcc z.length} ∪ Finset.univ.image (fun x => Sum.inr (Sum.inr x)))ᶜ)
      ((wordStepU z a).val *ᵥ (fun q => match q with | Sum.inl p => (c p : ℂ) | Sum.inr _ => 0)) =
      (fun q => match q with
        | Sum.inl p => (((((List.finRange z.length).filter (fun i => z[i] = a)).reverse).foldl
            (fun c' i => stepNon i c') c) p : ℂ)
        | Sum.inr _ => 0) := by
  let L := ((List.finRange z.length).filter (fun i => z[i] = a)).reverse
  have hnodup : L.Nodup := List.nodup_reverse.mpr ((List.nodup_finRange z.length).filter _)
  have hfold : ∀ M : List (Fin z.length), M.Nodup →
      ∃ vM : QSub z.length → ℝ,
        (M.foldl (fun acc i => runStepU z.length i * acc) 1).val *ᵥ
          (fun q => match q with | Sum.inl p => (c p : ℂ) | Sum.inr _ => 0) = (fun q => (vM q : ℂ)) ∧
        (∀ p, vM (Sum.inl p) = M.foldl (fun c' i => stepNon i c') c p) ∧
        (∀ j ∉ M, vM (subRejKill z.length j) = 0 ∧ vM (subRejShift z.length j) = 0) := by
    intro M; induction M using List.reverseRecOn with
    | nil => intro _; exact ⟨fun q => match q with | Sum.inl p => c p | Sum.inr _ => 0,
        funext fun q => by cases q <;> simp, fun _ => rfl, fun _ _ => ⟨rfl, rfl⟩⟩
    | append_singleton xs i ih =>
        intro hnd; rw [List.nodup_append] at hnd
        obtain ⟨hxs_nd, _, hdisj⟩ := hnd
        obtain ⟨vxs, hxs_eq, hxs_cell, hxs_zero⟩ := ih hxs_nd
        obtain ⟨hk_i, hs_i⟩ := hxs_zero i fun h => hdisj i h i (by simp) rfl
        obtain ⟨v', hv'_eq, hv'_cell, -, hv'_other⟩ := runStepU_mulVec_real i vxs hk_i hs_i
        refine ⟨v', ?_, fun p => ?_, fun j hj => ?_⟩
        · rw [List.foldl_append, List.foldl_cons, List.foldl_nil, Submonoid.coe_mul,
            ← Matrix.mulVec_mulVec, hxs_eq, hv'_eq]
        · rw [hv'_cell, List.foldl_append, List.foldl_cons, List.foldl_nil]; simp [hxs_cell]
        · have hj_ne : j ≠ i := fun h => hj (by simp [h])
          rw [(hv'_other j hj_ne).1, (hv'_other j hj_ne).2]; exact hxs_zero j fun h => hj (by simp [h])
  obtain ⟨vL, hvL_eq, hvL_cell, -⟩ := hfold L hnodup
  rw [show wordStepU z a = L.foldl (fun acc i => runStepU z.length i * acc) 1 from rfl, hvL_eq]
  ext q; rcases q with p | ⟨⟨⟩ | (j | j)⟩
  · dsimp only [projVec]; rw [ite_eq_left_iff.mpr fun h => absurd (by simp [subAcc]) h, hvL_cell]
  · simp [projVec, subAcc]
  · simp [projVec, subAcc]
  · simp [projVec, subAcc]

private theorem partial_subword_pos {α : Type*} [DecidableEq α] {z : List α} (hz : z ≠ []) :
    ∃ (n : ℕ) (M : OneWayQFA (Fin n) α) (a : ℝ),
      Nonempty (PosAmpEndDecisive M (subwordLang z) a) := by
  have hk : 0 < z.length := List.length_pos_of_ne_nil hz
  let i0 : Fin z.length := ⟨0, hk⟩
  let rLast : Fin z.length := ⟨z.length - 1, by omega⟩
  let initU : Matrix.unitaryGroup (QSub z.length) ℂ :=
    givensPair (Sum.inl (i0, false)) (Sum.inl (i0, true)) (by simp) (1 / 2) (by norm_num) (by norm_num)
  let endU : Matrix.unitaryGroup (QSub z.length) ℂ :=
    permUnitary (Equiv.swap (Sum.inl (rLast, true)) (subAcc z.length)) *
      givensPair (Sum.inl (rLast, false)) (Sum.inl (rLast, true)) (by simp) (1 / 2) (by norm_num) (by norm_num)
  let accept : Finset (QSub z.length) := {subAcc z.length}
  let reject : Finset (QSub z.length) := Finset.univ.image (fun x => Sum.inr (Sum.inr x))
  have hdisj : Disjoint accept reject := by
    rw [Finset.disjoint_left]; intro q h1 h2
    simp only [accept, reject, subAcc, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
    subst h1; rcases h2 with ⟨_, h2⟩; cases h2
  let step : TapeSymbol α → Matrix.unitaryGroup (QSub z.length) ℂ
    | Sum.inr false => initU
    | Sum.inl x => wordStepU z x
    | Sum.inr true => endU
  let M : OneWayQFA (QSub z.length) α := ⟨Sum.inl (i0, false), .measureMany step accept reject hdisj⟩
  have hfix : ∀ x ≠ Sum.inr true, ∀ (v : QSub z.length → ℂ) (q : QSub z.length),
      q ∈ accept → ((step x).val *ᵥ v) q = v q := by
    intro x hx v q hq; rw [Finset.mem_singleton.mp hq]
    rcases x with a | (_ | _)
    · exact wordStepU_fixes_acc z a v
    · dsimp only [step, initU, givensPair, Matrix.mulVec, dotProduct, Matrix.of_apply]
      rw [Finset.sum_eq_single (subAcc z.length) (fun y _ hy => by
        simp only [subAcc] at hy
        by_cases h1 : y = Sum.inl (i0, false) <;> by_cases h2 : y = Sum.inl (i0, true) <;>
          simp [h1, h2, subAcc, hy.symm]) (by simp)]
      simp [subAcc]
    · exact absurd rfl hx
  let cInit : Fin z.length × Bool → ℝ := fun (j, _) => if j = i0 then Real.sqrt (1 / 2) else 0
  have hcInit_inv : MatchedInv hk cInit 0 :=
    ⟨⟨fun j => by dsimp only [cInit]; split_ifs <;> [exact ⟨Real.sqrt_nonneg _, le_rfl⟩; exact ⟨le_rfl, le_rfl⟩],
      fun j hj => by
        dsimp only [cInit]; have hne : (⟨j.1 + 1, hj⟩ : Fin z.length) ≠ i0 := Fin.ne_of_val_ne (by dsimp [i0]; omega)
        simp only [hne, ↓reduceIte]; split_ifs <;> simp⟩,
      Nat.zero_le _, fun _ => by dsimp only [cInit, i0]; simp,
      fun j hj => by have hne : j ≠ i0 := Fin.ne_of_val_ne (by dsimp [i0]; omega); simp [cInit, hne],
      fun _ => by simp [cInit], fun h0 => by omega⟩
  have hrun_word : ∀ w : List α,
      ∃ c : Fin z.length × Bool → ℝ,
        MatchedInv hk c (w.foldl (matchStep z) 0) ∧
        (mmRun step accept reject (basisKet M.init, 0, 0) (Sum.inr false :: w.map Sum.inl)).1 =
          (fun q => match q with | Sum.inl p => (c p : ℂ) | Sum.inr _ => 0) := by
    intro w; induction w using List.reverseRecOn with
    | nil =>
        refine ⟨cInit, hcInit_inv, ?_⟩
        rw [List.map_nil, mmRun, mmStep, mmRun]
        have hmvi : (initU).val *ᵥ basisKet (Sum.inl (i0, false) : QSub z.length) =
            (fun q => match q with | Sum.inl p => (cInit p : ℂ) | Sum.inr _ => 0) := by
          ext q; dsimp only [initU, givensPair, Matrix.mulVec, dotProduct, Matrix.of_apply]
          rw [Finset.sum_eq_single (Sum.inl (i0, false)) (fun y _ hy => by simp [basisKet, hy]) (by simp)]
          rcases q with ⟨j, b⟩ | ⟨⟨⟩ | (j | j)⟩
          · rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
            by_cases hj : j = i0 <;> cases b <;> simp [cInit, basisKet, hj]
          · simp [basisKet]
          · simp [basisKet]
          · simp [basisKet]
        rw [show (step (Sum.inr false)).val *ᵥ basisKet M.init = _ from hmvi]
        ext q; rcases q with p | ⟨⟨⟩ | (j | j)⟩ <;> simp [projVec, accept, reject, subAcc]
    | append_singleton w a ih =>
        obtain ⟨c, hm_c, hrun_w⟩ := ih
        refine ⟨(((List.finRange z.length).filter (fun i => z[i] = a)).reverse).foldl
            (fun c' i => stepNon i c') c, ?_, ?_⟩
        · rw [List.foldl_append, List.foldl_cons, List.foldl_nil]; exact foldl_stepNon_matchedInv z hk hm_c a
        · rw [List.map_append, List.map_singleton, ← List.cons_append, mmRun_append, mmRun, mmStep, mmRun, hrun_w]
          exact wordStepU_mulVec_non z a c
  have hend_amp : ∀ c : Fin z.length × Bool → ℝ,
      ((endU).val *ᵥ (fun q => match q with | Sum.inl p => (c p : ℂ) | Sum.inr _ => 0)) (subAcc z.length) =
        ((Real.sqrt (1 / 2) * (c (rLast, false) - c (rLast, true)) : ℝ) : ℂ) := by
    intro c
    let v0 : QSub z.length → ℂ := fun q => match q with | Sum.inl p => (c p : ℂ) | Sum.inr _ => 0
    have hperm : ((permUnitary (Equiv.swap (Sum.inl (rLast, true)) (subAcc z.length))).val *ᵥ
        ((givensPair (Sum.inl (rLast, false)) (Sum.inl (rLast, true)) (by simp) (1 / 2)
          (by norm_num) (by norm_num)).val *ᵥ v0)) (subAcc z.length) =
        ((givensPair (Sum.inl (rLast, false)) (Sum.inl (rLast, true)) (by simp) (1 / 2)
          (by norm_num) (by norm_num)).val *ᵥ v0) (Sum.inl (rLast, true)) := by
      rw [permUnitary_mulVec_apply]; simp [Equiv.swap_apply_right]
    dsimp only [endU]; rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, hperm]
    simp only [givensPair, Matrix.mulVec, dotProduct, Matrix.of_apply]
    have hne : (Sum.inl (rLast, false) : QSub z.length) ≠ Sum.inl (rLast, true) := by simp
    let S : Finset (QSub z.length) := {Sum.inl (rLast, false), Sum.inl (rLast, true)}
    have hd : Disjoint S (Finset.univ \ S) := disjoint_sdiff_self_right
    rw [← Finset.union_sdiff_of_subset (Finset.subset_univ S), Finset.sum_union hd, Finset.sum_pair hne]
    rw [Finset.sum_eq_zero (s := Finset.univ \ S) (fun j hj => by
      simp [show j ≠ Sum.inl (rLast, false) from fun h => by simp [S, h] at hj,
        show j ≠ Sum.inl (rLast, true) from fun h => by simp [S, h] at hj,
        show Sum.inl (rLast, true) ≠ j from fun h => by simp [S, h.symm] at hj]), add_zero]
    simp only [↓reduceIte, hne.symm, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
    dsimp only [v0]; push_cast; ring
  let aBound : ℝ := ((1 / 4 : ℝ) ^ (z.length - 1)) ^ 2 / 4
  have ha0 : 0 < aBound := by dsimp only [aBound]; positivity
  have ha1 : aBound ≤ 1 := by
    dsimp only [aBound]
    have h1 : (1 / 4 : ℝ) ^ (z.length - 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h0 : 0 ≤ (1 / 4 : ℝ) ^ (z.length - 1) := by positivity
    nlinarith
  have hsub_iff : ∀ w : List α, w ∈ subwordLang z ↔ w.foldl (matchStep z) 0 = z.length := fun w => by
    simpa [subwordLang] using drop_sublist_iff z w 0 (Nat.zero_le _)
  let hno := no_mid_accept_of_fix step accept reject M.init (by simp [M, accept, reject, subAcc]) hfix
  let posM : PosAmpEndDecisive M (subwordLang z) aBound :=
    { step := step, accept := accept, reject := reject, disjoint := hdisj, isMM := rfl
      a_pos := ha0, a_le_one := ha1, accept_nonempty := ⟨subAcc z.length, Finset.mem_singleton_self _⟩
      no_mid_accept := hno
      end_amp_nonneg := fun w q hq => by
        dsimp only; rw [Finset.mem_singleton.mp hq]; obtain ⟨c, hm_c, hrun_w⟩ := hrun_word w
        rw [hrun_w, show step (Sum.inr true) = endU from rfl, hend_amp c]
        exact ⟨_, mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr (hm_c.cell.ord rLast).2), rfl⟩
      zero_out := fun w hw => by
        obtain ⟨c, hm_c, hrun_w⟩ := hrun_word w
        have hlt : w.foldl (matchStep z) 0 < z.length :=
          lt_of_le_of_ne hm_c.mle fun heq => hw ((hsub_iff w).mpr heq)
        have hgap0 : c (rLast, false) - c (rLast, true) = 0 := by
          by_cases heq : w.foldl (matchStep z) 0 = rLast.1
          · have h1 : rLast = ⟨w.foldl (matchStep z) 0, hlt⟩ := Fin.ext heq.symm
            rw [h1, hm_c.eq_cur hlt, sub_self]
          · have hrl : rLast.1 = z.length - 1 := rfl
            have hz := hm_c.zero_gt rLast (by omega); rw [hz.1, hz.2, sub_self]
        have hmid := hno w
        change (mmRun step accept reject (basisKet M.init, 0, 0) (markedWord w)).2.1 = 0
        rw [show markedWord w = (Sum.inr false :: w.map Sum.inl) ++ [Sum.inr true] from rfl,
          mmRun_append, mmRun, mmStep, mmRun, hrun_w, hmid, zero_add, show step (Sum.inr true) = endU from rfl]
        simp [accept, subsetWeight, hend_amp, hgap0]
      pos_in := fun w hw => by
        obtain ⟨c, hm_c, hrun_w⟩ := hrun_word w
        have heq_r : w.foldl (matchStep z) 0 = z.length := (hsub_iff w).mp hw
        have hgap_ge := hm_c.gap_prev (by omega) (by omega : w.foldl (matchStep z) 0 - 1 < z.length)
        have hr_eq : (⟨w.foldl (matchStep z) 0 - 1, by omega⟩ : Fin z.length) = rLast :=
          Fin.ext (by dsimp [rLast]; omega)
        rw [hr_eq] at hgap_ge; rw [heq_r] at hgap_ge
        have hmid := hno w
        change aBound ≤ (mmRun step accept reject (basisKet M.init, 0, 0) (markedWord w)).2.1
        rw [show markedWord w = (Sum.inr false :: w.map Sum.inl) ++ [Sum.inr true] from rfl,
          mmRun_append, mmRun, mmStep, mmRun, hrun_w, hmid, zero_add, show step (Sum.inr true) = endU from rfl]
        have hwt_eq : subsetWeight accept ((endU).val *ᵥ
            (fun q => match q with | Sum.inl p => (c p : ℂ) | Sum.inr _ => 0)) =
            (Real.sqrt (1 / 2) * (c (rLast, false) - c (rLast, true))) ^ 2 := by
          simp only [accept, subsetWeight, Finset.sum_singleton, hend_amp]
          rw [Complex.normSq_ofReal, ← sq]
        rw [hwt_eq, mul_pow, Real.sq_sqrt (by norm_num)]
        have hp := pow_le_pow_left₀ (by positivity) hgap_ge 2
        rw [mul_pow, Real.sq_sqrt (by norm_num)] at hp
        dsimp only [aBound]; linarith }
  let e := Fintype.equivFin (QSub z.length)
  exact ⟨Fintype.card (QSub z.length), reindexOneWayQFA e M, aBound, ⟨posAmp_reindex e posM⟩⟩

/-- **Subword Witness (`partial_subword_posAmp`):** For every subword `z : List α`, there
exists an end-decisive `MM-1QFA` recognizing `subwordLang z` with zero false positives and
uniform positive real acceptance amplitude `a > 0` on `subwordLang z`. -/
theorem partial_subword_posAmp {α : Type*} [DecidableEq α] (z : List α) :
    ∃ (n : ℕ) (M : OneWayQFA (Fin n) α) (a : ℝ),
      Nonempty (PosAmpEndDecisive M (subwordLang z) a) := by
  cases z with
  | nil => exact partial_subword_nil
  | cons a rest => exact partial_subword_pos (List.cons_ne_nil a rest)

/-! ### Part C: Boolean Closure of End-Decisive Machines and `PiecewiseTestable ⊆ MM-1QFA` -/

private theorem endDecisive_const_false {α : Type*} :
    ∃ (n : ℕ) (M : OneWayQFA (Fin n) α) (a b : ℝ),
      Nonempty (EndDecisiveIsolated M (∅ : Set (List α)) a b) := by
  let accept : Finset (Fin 1) := ∅
  let reject : Finset (Fin 1) := {0}
  have hdisj : Disjoint accept reject := Finset.disjoint_empty_left _
  let step : TapeSymbol α → Matrix.unitaryGroup (Fin 1) ℂ := fun _ => 1
  let M : OneWayQFA (Fin 1) α := ⟨0, .measureMany step accept reject hdisj⟩
  have hzero : ∀ xs : List (TapeSymbol α), (mmRun step accept reject (basisKet 0, 0, 0) xs).2.1 = 0 := by
    intro xs; induction xs using List.reverseRecOn with
    | nil => rfl
    | append_singleton xs a ih =>
        rw [mmRun_append, mmRun, mmStep, mmRun, ih, zero_add]; simp [accept, subsetWeight]
  exact ⟨1, M, 1, 0, ⟨{
    step := step, accept := accept, reject := reject, disjoint := hdisj, isMM := rfl
    bounds := ⟨le_rfl, zero_lt_one, le_rfl⟩
    no_mid_accept := fun w => hzero _
    upper_out := fun w _ => le_of_eq (hzero (markedWord w))
    lower_in := fun _ hw => False.elim hw
  }⟩⟩

/-- Kronecker product unitary `U₁ ⊗ U₂` on `Q₁ × Q₂`. -/
private def kronUnitary {Q₁ Q₂ : Type*} [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂]
    (U₁ : Matrix.unitaryGroup Q₁ ℂ) (U₂ : Matrix.unitaryGroup Q₂ ℂ) :
    Matrix.unitaryGroup (Q₁ × Q₂) ℂ where
  val := Matrix.of fun p q => U₁.val p.1 q.1 * U₂.val p.2 q.2
  property := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    have h1 := congr_fun (congr_fun (Matrix.mem_unitaryGroup_iff'.mp U₁.prop) i₁) j₁
    have h2 := congr_fun (congr_fun (Matrix.mem_unitaryGroup_iff'.mp U₂.prop) i₂) j₂
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Matrix.one_apply,
      Fintype.sum_prod_type, star_mul] at h1 h2 ⊢
    calc
      ∑ k₁ : Q₁, ∑ k₂ : Q₂, star (U₂.val k₂ i₂) * star (U₁.val k₁ i₁) * (U₁.val k₁ j₁ * U₂.val k₂ j₂)
          = ∑ k₁ : Q₁, (star (U₁.val k₁ i₁) * U₁.val k₁ j₁) *
              ∑ k₂ : Q₂, star (U₂.val k₂ i₂) * U₂.val k₂ j₂ := by
            refine Finset.sum_congr rfl fun k₁ _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k₂ _ => ?_; ring
      _ = (if i₁ = j₁ then 1 else 0) * (if i₂ = j₂ then 1 else 0) := by
            rw [← Finset.sum_mul, h1, h2]
      _ = if (i₁, i₂) = (j₁, j₂) then 1 else 0 := by
            by_cases h₁ : i₁ = j₁ <;> by_cases h₂ : i₂ = j₂ <;> simp [h₁, h₂]

private lemma mmRun_singleton {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (step : TapeSymbol α → Matrix.unitaryGroup Q ℂ) (acc rej : Finset Q)
    (s : (Q → ℂ) × ℝ × ℝ) (x : TapeSymbol α) :
    mmRun step acc rej s [x] = mmStep step acc rej s x := rfl

private lemma kronUnitary_mulVec {Q₁ Q₂ : Type*} [Fintype Q₁] [DecidableEq Q₁]
    [Fintype Q₂] [DecidableEq Q₂]
    (U₁ : Matrix.unitaryGroup Q₁ ℂ) (U₂ : Matrix.unitaryGroup Q₂ ℂ)
    (v₁ : Q₁ → ℂ) (v₂ : Q₂ → ℂ) :
    (kronUnitary U₁ U₂).val *ᵥ (fun p => v₁ p.1 * v₂ p.2) =
      fun p => (U₁.val *ᵥ v₁) p.1 * (U₂.val *ᵥ v₂) p.2 := by
  ext ⟨i₁, i₂⟩
  simp only [kronUnitary, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₂ _ => ?_
  ring

private lemma subsetWeight_prod {Q₁ Q₂ : Type*} [Fintype Q₁] [DecidableEq Q₁]
    [Fintype Q₂] [DecidableEq Q₂] (S₁ : Finset Q₁) (S₂ : Finset Q₂)
    (v₁ : Q₁ → ℂ) (v₂ : Q₂ → ℂ) :
    subsetWeight (S₁ ×ˢ S₂) (fun p => v₁ p.1 * v₂ p.2) =
      subsetWeight S₁ v₁ * subsetWeight S₂ v₂ := by
  simp only [subsetWeight, Finset.sum_product, map_mul, ← Finset.mul_sum, ← Finset.sum_mul]

private theorem mmRun_tensor {Q₁ Q₂ α : Type*} [Fintype Q₁] [DecidableEq Q₁]
    [Fintype Q₂] [DecidableEq Q₂]
    (step₁ : TapeSymbol α → Matrix.unitaryGroup Q₁ ℂ) (acc₁ rej₁ : Finset Q₁) (init₁ : Q₁)
    (step₂ : TapeSymbol α → Matrix.unitaryGroup Q₂ ℂ) (acc₂ rej₂ : Finset Q₂) (init₂ : Q₂)
    (hno₁ : ∀ w : List α,
      (mmRun step₁ acc₁ rej₁ (basisKet init₁, 0, 0) (Sum.inr false :: w.map Sum.inl)).2.1 = 0)
    (hno₂ : ∀ w : List α,
      (mmRun step₂ acc₂ rej₂ (basisKet init₂, 0, 0) (Sum.inr false :: w.map Sum.inl)).2.1 = 0) :
    let acc := acc₁ ×ˢ acc₂
    let non := (acc₁ ∪ rej₁)ᶜ ×ˢ (acc₂ ∪ rej₂)ᶜ
    let rej := (non ∪ acc)ᶜ
    let step : TapeSymbol α → Matrix.unitaryGroup (Q₁ × Q₂) ℂ :=
      fun x => kronUnitary (step₁ x) (step₂ x)
    ∀ w : List α,
      (mmRun step acc rej (basisKet (init₁, init₂), 0, 0) (Sum.inr false :: w.map Sum.inl)).1 =
        (fun p =>
          (mmRun step₁ acc₁ rej₁ (basisKet init₁, 0, 0) (Sum.inr false :: w.map Sum.inl)).1 p.1 *
          (mmRun step₂ acc₂ rej₂ (basisKet init₂, 0, 0) (Sum.inr false :: w.map Sum.inl)).1 p.2) ∧
      (mmRun step acc rej (basisKet (init₁, init₂), 0, 0) (Sum.inr false :: w.map Sum.inl)).2.1 = 0 := by
  intro acc non rej step
  have hcomp : (acc ∪ rej)ᶜ = non := by
    ext ⟨q₁, q₂⟩; simp only [acc, non, rej, Finset.mem_compl, Finset.mem_union, Finset.mem_product]
    tauto
  have hproj_prod : ∀ (u₁ : Q₁ → ℂ) (u₂ : Q₂ → ℂ),
      projVec (acc ∪ rej)ᶜ (fun p => u₁ p.1 * u₂ p.2) =
        fun p => projVec (acc₁ ∪ rej₁)ᶜ u₁ p.1 * projVec (acc₂ ∪ rej₂)ᶜ u₂ p.2 := fun u₁ u₂ => by
    ext ⟨q₁, q₂⟩; rw [hcomp]
    simp only [non, projVec, Finset.mem_product]
    by_cases h1 : q₁ ∈ (acc₁ ∪ rej₁)ᶜ <;> by_cases h2 : q₂ ∈ (acc₂ ∪ rej₂)ᶜ <;>
      simp only [h1, h2, and_self, and_true, and_false, ↓reduceIte, mul_zero, zero_mul]
  have hb_prod : (basisKet (init₁, init₂) : Q₁ × Q₂ → ℂ) =
      fun p => basisKet init₁ p.1 * basisKet init₂ p.2 := by
    ext ⟨q₁, q₂⟩; by_cases h1 : q₁ = init₁ <;> by_cases h2 : q₂ = init₂ <;>
      simp only [basisKet, Prod.mk.injEq, h1, h2, and_self, and_false, false_and, ↓reduceIte, mul_one, mul_zero]
  obtain ⟨hz₁_init, hz₁_step⟩ := no_mid_accept_step_zero step₁ acc₁ rej₁ init₁ hno₁
  obtain ⟨hz₂_init, hz₂_step⟩ := no_mid_accept_step_zero step₂ acc₂ rej₂ init₂ hno₂
  intro w; induction w using List.reverseRecOn with
  | nil =>
      simp only [List.map_nil, mmRun, mmStep, zero_add]
      rw [hb_prod, show step (Sum.inr false) = kronUnitary (step₁ (Sum.inr false)) (step₂ (Sum.inr false)) from rfl,
        kronUnitary_mulVec, hproj_prod, subsetWeight_prod, hz₁_init, hz₂_init, mul_zero]
      exact ⟨rfl, rfl⟩
  | append_singleton w a ih =>
      obtain ⟨hv, ha0⟩ := ih
      rw [List.map_append, List.map_singleton, ← List.cons_append,
        mmRun_append, mmRun_singleton, mmStep, mmRun_append, mmRun_singleton, mmStep,
        mmRun_append, mmRun_singleton, mmStep, hv, ha0, zero_add]
      rw [show step (Sum.inl a) = kronUnitary (step₁ (Sum.inl a)) (step₂ (Sum.inl a)) from rfl,
        kronUnitary_mulVec, hproj_prod, subsetWeight_prod, hz₁_step w a, hz₂_step w a, mul_zero]
      exact ⟨rfl, rfl⟩

private theorem posAmp_inter {α : Type*} {n₁ n₂ : ℕ}
    {M₁ : OneWayQFA (Fin n₁) α} {M₂ : OneWayQFA (Fin n₂) α}
    {L₁ L₂ : Set (List α)} {a₁ a₂ : ℝ}
    (h₁ : PosAmpEndDecisive M₁ L₁ a₁) (h₂ : PosAmpEndDecisive M₂ L₂ a₂) :
    ∃ (n : ℕ) (M : OneWayQFA (Fin n) α),
      Nonempty (PosAmpEndDecisive M (L₁ ∩ L₂) (a₁ * a₂)) := by
  let acc := h₁.accept ×ˢ h₂.accept
  let non := (h₁.accept ∪ h₁.reject)ᶜ ×ˢ (h₂.accept ∪ h₂.reject)ᶜ
  let rej := (non ∪ acc)ᶜ
  have hdisj : Disjoint acc rej := by
    rw [Finset.disjoint_left]; intro p hp; simp [rej, hp]
  let step : TapeSymbol α → Matrix.unitaryGroup (Fin n₁ × Fin n₂) ℂ :=
    fun x => kronUnitary (h₁.step x) (h₂.step x)
  let M : OneWayQFA (Fin n₁ × Fin n₂) α := ⟨(M₁.init, M₂.init), .measureMany step acc rej hdisj⟩
  have hrun := mmRun_tensor h₁.step h₁.accept h₁.reject M₁.init h₂.step h₂.accept h₂.reject M₂.init
    h₁.no_mid_accept h₂.no_mid_accept
  have hwt : ∀ w : List α, M.acceptanceWeight w = M₁.acceptanceWeight w * M₂.acceptanceWeight w := fun w => by
    change (mmRun step acc rej (basisKet M.init, 0, 0) (markedWord w)).2.1 = _
    rw [show markedWord w = (Sum.inr false :: w.map Sum.inl) ++ [Sum.inr true] from rfl,
      mmRun_append, mmRun_singleton, mmStep]; dsimp only
    rw [(hrun w).1, (hrun w).2, zero_add,
      show step (Sum.inr true) = kronUnitary (h₁.step (Sum.inr true)) (h₂.step (Sum.inr true)) from rfl,
      kronUnitary_mulVec, subsetWeight_prod, posAmp_acceptanceWeight h₁ w, posAmp_acceptanceWeight h₂ w]
  let posM : PosAmpEndDecisive M (L₁ ∩ L₂) (a₁ * a₂) :=
    { step := step, accept := acc, reject := rej, disjoint := hdisj, isMM := rfl
      a_pos := mul_pos h₁.a_pos h₂.a_pos
      a_le_one := by nlinarith [h₁.a_pos, h₁.a_le_one, h₂.a_pos, h₂.a_le_one]
      accept_nonempty := h₁.accept_nonempty.product h₂.accept_nonempty
      no_mid_accept := fun w => (hrun w).2
      end_amp_nonneg := fun w ⟨q₁, q₂⟩ hq => by
        rcases Finset.mem_product.mp hq with ⟨hq₁, hq₂⟩
        dsimp only; rw [(hrun w).1,
          show step (Sum.inr true) = kronUnitary (h₁.step (Sum.inr true)) (h₂.step (Sum.inr true)) from rfl,
          kronUnitary_mulVec]
        obtain ⟨r₁, hr₁0, hr₁⟩ := h₁.end_amp_nonneg w q₁ hq₁
        obtain ⟨r₂, hr₂0, hr₂⟩ := h₂.end_amp_nonneg w q₂ hq₂
        exact ⟨r₁ * r₂, mul_nonneg hr₁0 hr₂0, by dsimp only at hr₁ hr₂ ⊢; rw [hr₁, hr₂]; push_cast; rfl⟩
      zero_out := fun w hw => by
        rw [hwt w]
        by_cases h1 : w ∈ L₁
        · have h2 : w ∉ L₂ := fun h2 => hw ⟨h1, h2⟩
          rw [h₂.zero_out w h2, mul_zero]
        · rw [h₁.zero_out w h1, zero_mul]
      pos_in := fun w hw => by
        rw [hwt w]; exact mul_le_mul (h₁.pos_in w hw.1) (h₂.pos_in w hw.2) h₂.a_pos.le
          (M₁.acceptanceWeight_nonneg w) }
  let e := Fintype.equivFin (Fin n₁ × Fin n₂)
  exact ⟨Fintype.card (Fin n₁ × Fin n₂), reindexOneWayQFA e M, ⟨posAmp_reindex e posM⟩⟩

private theorem endDecisive_tensor_mul {α : Type*} {n₁ n₂ : ℕ}
    {M₁ : OneWayQFA (Fin n₁) α} {M₂ : OneWayQFA (Fin n₂) α}
    {L₁ L₂ : Set (List α)} {a₁ b₁ a₂ b₂ : ℝ}
    (h₁ : EndDecisiveIsolated M₁ L₁ a₁ b₁) (h₂ : EndDecisiveIsolated M₂ L₂ a₂ b₂)
    (hsep : max (b₁ * 1) (1 * b₂) < a₁ * a₂) :
    ∃ (n : ℕ) (M : OneWayQFA (Fin n) α),
      Nonempty (EndDecisiveIsolated M (L₁ ∩ L₂) (a₁ * a₂) (max (b₁ * 1) (1 * b₂))) := by
  let acc := h₁.accept ×ˢ h₂.accept
  let non := (h₁.accept ∪ h₁.reject)ᶜ ×ˢ (h₂.accept ∪ h₂.reject)ᶜ
  let rej := (non ∪ acc)ᶜ
  have hdisj : Disjoint acc rej := by
    rw [Finset.disjoint_left]; intro p hp; simp [rej, hp]
  let step : TapeSymbol α → Matrix.unitaryGroup (Fin n₁ × Fin n₂) ℂ :=
    fun x => kronUnitary (h₁.step x) (h₂.step x)
  let M : OneWayQFA (Fin n₁ × Fin n₂) α := ⟨(M₁.init, M₂.init), .measureMany step acc rej hdisj⟩
  have hrun := mmRun_tensor h₁.step h₁.accept h₁.reject M₁.init h₂.step h₂.accept h₂.reject M₂.init
    h₁.no_mid_accept h₂.no_mid_accept
  have hwt : ∀ w : List α, M.acceptanceWeight w = M₁.acceptanceWeight w * M₂.acceptanceWeight w := fun w => by
    change (mmRun step acc rej (basisKet M.init, 0, 0) (markedWord w)).2.1 = _
    rw [show markedWord w = (Sum.inr false :: w.map Sum.inl) ++ [Sum.inr true] from rfl,
      mmRun_append, mmRun_singleton, mmStep]; dsimp only
    rw [(hrun w).1, (hrun w).2, zero_add,
      show step (Sum.inr true) = kronUnitary (h₁.step (Sum.inr true)) (h₂.step (Sum.inr true)) from rfl,
      kronUnitary_mulVec, subsetWeight_prod, endDecisive_acceptanceWeight h₁ w, endDecisive_acceptanceWeight h₂ w]
  have ha₁0 : 0 < a₁ := lt_of_le_of_lt h₁.bounds.1 h₁.bounds.2.1
  have ha₂0 : 0 < a₂ := lt_of_le_of_lt h₂.bounds.1 h₂.bounds.2.1
  let edM : EndDecisiveIsolated M (L₁ ∩ L₂) (a₁ * a₂) (max (b₁ * 1) (1 * b₂)) :=
    { step := step, accept := acc, reject := rej, disjoint := hdisj, isMM := rfl
      bounds := ⟨le_trans (by linarith [h₁.bounds.1]) (le_max_left _ _), hsep,
        by nlinarith [ha₁0, h₁.bounds.2.2, ha₂0, h₂.bounds.2.2]⟩
      no_mid_accept := fun w => (hrun w).2
      upper_out := fun w hw => by
        rw [hwt w]
        by_cases h1 : w ∈ L₁
        · have h2 : w ∉ L₂ := fun h2 => hw ⟨h1, h2⟩
          exact (mul_le_mul (M₁.acceptanceWeight_le_one w) (h₂.upper_out w h2)
            (M₂.acceptanceWeight_nonneg w) zero_le_one).trans (le_max_right _ _)
        · exact (mul_le_mul (h₁.upper_out w h1) (M₂.acceptanceWeight_le_one w)
            (M₂.acceptanceWeight_nonneg w) h₁.bounds.1).trans (le_max_left _ _)
      lower_in := fun w hw => by
        rw [hwt w]; exact mul_le_mul (h₁.lower_in w hw.1) (h₂.lower_in w hw.2) ha₂0.le
          (M₁.acceptanceWeight_nonneg w) }
  let e := Fintype.equivFin (Fin n₁ × Fin n₂)
  exact ⟨Fintype.card (Fin n₁ × Fin n₂), reindexOneWayQFA e M, ⟨endDecisive_reindex e edM⟩⟩

private theorem endDecisive_pow {α : Type*} {n : ℕ} {M : OneWayQFA (Fin n) α}
    {L : Set (List α)} {a b : ℝ} (h : EndDecisiveIsolated M L a b) :
    ∀ t : ℕ, 1 ≤ t →
      ∃ (m : ℕ) (M' : OneWayQFA (Fin m) α),
        Nonempty (EndDecisiveIsolated M' L (a ^ t) (b ^ t)) := by
  intro t ht
  induction t with
  | zero => omega
  | succ k ih =>
      cases k with
      | zero => exact ⟨n, M, ⟨by simpa using h⟩⟩
      | succ k' =>
          obtain ⟨m, M', ⟨h'⟩⟩ := ih (Nat.succ_pos _)
          let acc := h.accept ×ˢ h'.accept
          let non := (h.accept ∪ h.reject)ᶜ ×ˢ (h'.accept ∪ h'.reject)ᶜ
          let rej := (non ∪ acc)ᶜ
          have hdisj : Disjoint acc rej := by
            rw [Finset.disjoint_left]; intro p hp; simp [rej, hp]
          let step : TapeSymbol α → Matrix.unitaryGroup (Fin n × Fin m) ℂ :=
            fun x => kronUnitary (h.step x) (h'.step x)
          let MP : OneWayQFA (Fin n × Fin m) α := ⟨(M.init, M'.init), .measureMany step acc rej hdisj⟩
          have hrun := mmRun_tensor h.step h.accept h.reject M.init h'.step h'.accept h'.reject M'.init
            h.no_mid_accept h'.no_mid_accept
          have hwt : ∀ w : List α, MP.acceptanceWeight w = M.acceptanceWeight w * M'.acceptanceWeight w := fun w => by
            change (mmRun step acc rej (basisKet MP.init, 0, 0) (markedWord w)).2.1 = _
            rw [show markedWord w = (Sum.inr false :: w.map Sum.inl) ++ [Sum.inr true] from rfl,
              mmRun_append, mmRun_singleton, mmStep]; dsimp only
            rw [(hrun w).1, (hrun w).2, zero_add,
              show step (Sum.inr true) = kronUnitary (h.step (Sum.inr true)) (h'.step (Sum.inr true)) from rfl,
              kronUnitary_mulVec, subsetWeight_prod, endDecisive_acceptanceWeight h w,
              endDecisive_acceptanceWeight h' w]
          have ha0 : 0 < a := lt_of_le_of_lt h.bounds.1 h.bounds.2.1
          have ha'0 : 0 < a ^ (k' + 1) := pow_pos ha0 _
          let edP : EndDecisiveIsolated MP L (a ^ (k' + 2)) (b ^ (k' + 2)) :=
            { step := step, accept := acc, reject := rej, disjoint := hdisj, isMM := rfl
              bounds := ⟨pow_nonneg h.bounds.1 _,
                pow_lt_pow_left₀ h.bounds.2.1 h.bounds.1 (by omega),
                pow_le_one₀ ha0.le h.bounds.2.2⟩
              no_mid_accept := fun w => (hrun w).2
              upper_out := fun w hw => by
                rw [hwt w, pow_succ']
                exact mul_le_mul (h.upper_out w hw) (h'.upper_out w hw)
                  (M'.acceptanceWeight_nonneg w) h.bounds.1
              lower_in := fun w hw => by
                rw [hwt w, pow_succ']
                exact mul_le_mul (h.lower_in w hw) (h'.lower_in w hw) ha'0.le
                  (M.acceptanceWeight_nonneg w) }
          let e := Fintype.equivFin (Fin n × Fin m)
          exact ⟨Fintype.card (Fin n × Fin m), reindexOneWayQFA e MP, ⟨endDecisive_reindex e edP⟩⟩

private theorem ptClause_inter_pos_neg {α : Type*} {n₁ n₂ : ℕ}
    {M₁ : OneWayQFA (Fin n₁) α} {M₂ : OneWayQFA (Fin n₂) α}
    {L₁ L₂ : Set (List α)} {a₁ a₂ b₂ : ℝ}
    (h₁ : PosAmpEndDecisive M₁ L₁ a₁) (h₂ : EndDecisiveIsolated M₂ L₂ a₂ b₂) :
    ∃ (n : ℕ) (M : OneWayQFA (Fin n) α) (a b : ℝ),
      Nonempty (EndDecisiveIsolated M (L₁ ∩ L₂) a b) := by
  have ha₂0 : 0 < a₂ := lt_of_le_of_lt h₂.bounds.1 h₂.bounds.2.1
  have hrat_lt : b₂ / a₂ < 1 := (div_lt_one ha₂0).mpr h₂.bounds.2.1
  obtain ⟨t0, ht0⟩ := exists_pow_lt_of_lt_one h₁.a_pos hrat_lt
  let t := max t0 1
  have ht1 : 1 ≤ t := le_max_right _ _
  have ht_lt : (b₂ / a₂) ^ t < a₁ :=
    lt_of_le_of_lt (pow_le_pow_of_le_one (div_nonneg h₂.bounds.1 ha₂0.le) hrat_lt.le (le_max_left _ _)) ht0
  have hb_lt : b₂ ^ t < a₁ * a₂ ^ t := by
    rw [div_pow] at ht_lt; exact (div_lt_iff₀ (pow_pos ha₂0 t)).mp ht_lt
  obtain ⟨m, M₂', ⟨h₂'⟩⟩ := endDecisive_pow h₂ t ht1
  have hsep : max ((0 : ℝ) * 1) (1 * b₂ ^ t) < a₁ * a₂ ^ t := by
    rw [zero_mul, one_mul, max_eq_right (pow_nonneg h₂.bounds.1 t)]; exact hb_lt
  obtain ⟨n, M, hM⟩ := endDecisive_tensor_mul (posAmp_to_endDecisive h₁) h₂' hsep
  exact ⟨n, M, a₁ * a₂ ^ t, max ((0 : ℝ) * 1) (1 * b₂ ^ t), hM⟩

private theorem mmRun_convex_mix {Q₁ Q₂ α : Type*} [Fintype Q₁] [DecidableEq Q₁]
    [Fintype Q₂] [DecidableEq Q₂]
    (step₁ : TapeSymbol α → Matrix.unitaryGroup Q₁ ℂ) (acc₁ rej₁ : Finset Q₁) (init₁ : Q₁)
    (step₂ : TapeSymbol α → Matrix.unitaryGroup Q₂ ℂ) (acc₂ rej₂ : Finset Q₂) (init₂ : Q₂)
    (hno₁ : ∀ w : List α,
      (mmRun step₁ acc₁ rej₁ (basisKet init₁, 0, 0) (Sum.inr false :: w.map Sum.inl)).2.1 = 0)
    (hno₂ : ∀ w : List α,
      (mmRun step₂ acc₂ rej₂ (basisKet init₂, 0, 0) (Sum.inr false :: w.map Sum.inl)).2.1 = 0)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    let emb₁ : Q₁ ↪ Unit ⊕ (Q₁ ⊕ Q₂) :=
      ⟨fun q => Sum.inr (Sum.inl q), fun _ _ h => Sum.inl.inj (Sum.inr.inj h)⟩
    let emb₂ : Q₂ ↪ Unit ⊕ (Q₁ ⊕ Q₂) :=
      ⟨fun q => Sum.inr (Sum.inr q), fun _ _ h => Sum.inr.inj (Sum.inr.inj h)⟩
    let acc : Finset (Unit ⊕ (Q₁ ⊕ Q₂)) := acc₁.map emb₁ ∪ acc₂.map emb₂
    let rej : Finset (Unit ⊕ (Q₁ ⊕ Q₂)) := {Sum.inl ()} ∪ rej₁.map emb₁ ∪ rej₂.map emb₂
    let splitU : Matrix.unitaryGroup (Unit ⊕ (Q₁ ⊕ Q₂)) ℂ :=
      permUnitary (Equiv.swap (Sum.inl ()) (emb₂ init₂)) *
        givensPair (Sum.inl ()) (emb₁ init₁) (by simp [emb₁]) (1 - θ) (by linarith) (by linarith)
    let step : TapeSymbol α → Matrix.unitaryGroup (Unit ⊕ (Q₁ ⊕ Q₂)) ℂ
      | Sum.inr false =>
          blockDiagUnitary 1 (blockDiagUnitary (step₁ (Sum.inr false)) (step₂ (Sum.inr false))) * splitU
      | s => blockDiagUnitary 1 (blockDiagUnitary (step₁ s) (step₂ s))
    ∀ w : List α,
      (mmRun step acc rej (basisKet (Sum.inl ()), 0, 0) (Sum.inr false :: w.map Sum.inl)).1 =
        Sum.elim (0 : Unit → ℂ) (Sum.elim
          ((Real.sqrt θ : ℂ) •
            (mmRun step₁ acc₁ rej₁ (basisKet init₁, 0, 0) (Sum.inr false :: w.map Sum.inl)).1)
          ((Real.sqrt (1 - θ) : ℂ) •
            (mmRun step₂ acc₂ rej₂ (basisKet init₂, 0, 0) (Sum.inr false :: w.map Sum.inl)).1)) ∧
      (mmRun step acc rej (basisKet (Sum.inl ()), 0, 0) (Sum.inr false :: w.map Sum.inl)).2.1 = 0 := by
  intro emb₁ emb₂ acc rej splitU step
  have he₁ : ∀ q : Q₁, emb₁ q = Sum.inr (Sum.inl q) := fun _ => rfl
  have he₂ : ∀ q : Q₂, emb₂ q = Sum.inr (Sum.inr q) := fun _ => rfl
  have hwt_mix : ∀ (u₁ : Q₁ → ℂ) (u₂ : Q₂ → ℂ),
      subsetWeight acc (Sum.elim (0 : Unit → ℂ) (Sum.elim ((Real.sqrt θ : ℂ) • u₁) ((Real.sqrt (1 - θ) : ℂ) • u₂))) =
        θ * subsetWeight acc₁ u₁ + (1 - θ) * subsetWeight acc₂ u₂ := fun u₁ u₂ => by
    have hd : Disjoint (acc₁.map emb₁) (acc₂.map emb₂) := by
      rw [Finset.disjoint_left]; intro q h1 h2
      rcases Finset.mem_map.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_map.mp h2 with ⟨_, _, h⟩; cases h
    simp only [acc, subsetWeight, Finset.sum_union hd, Finset.sum_map, he₁, he₂,
      Sum.elim_inr, Sum.elim_inl, Pi.smul_apply, smul_eq_mul, map_mul, Complex.normSq_ofReal,
      ← sq, Real.sq_sqrt hθ0, Real.sq_sqrt (by linarith : 0 ≤ 1 - θ), ← Finset.mul_sum]
  have hproj_mix : ∀ (u₁ : Q₁ → ℂ) (u₂ : Q₂ → ℂ),
      projVec (acc ∪ rej)ᶜ
          (Sum.elim (0 : Unit → ℂ) (Sum.elim ((Real.sqrt θ : ℂ) • u₁) ((Real.sqrt (1 - θ) : ℂ) • u₂))) =
        Sum.elim (0 : Unit → ℂ) (Sum.elim ((Real.sqrt θ : ℂ) • projVec (acc₁ ∪ rej₁)ᶜ u₁)
          ((Real.sqrt (1 - θ) : ℂ) • projVec (acc₂ ∪ rej₂)ᶜ u₂)) := fun u₁ u₂ => by
    ext q; rcases q with ⟨⟩ | (q₁ | q₂)
    · simp [projVec, rej]
    · have hmem : (Sum.inr (Sum.inl q₁) : Unit ⊕ Q₁ ⊕ Q₂) ∈ acc ∪ rej ↔ q₁ ∈ acc₁ ∪ rej₁ := by
        simp only [acc, rej, Finset.mem_union, Finset.mem_singleton, Finset.mem_map, he₁, he₂]
        constructor
        · rintro ((⟨a, ha, h⟩ | ⟨_, _, h⟩) | ((h | ⟨a, ha, h⟩) | ⟨_, _, h⟩))
          · cases h; exact Or.inl ha
          · cases h
          · cases h
          · cases h; exact Or.inr ha
          · cases h
        · rintro (h | h)
          · exact Or.inl (Or.inl ⟨q₁, h, rfl⟩)
          · exact Or.inr (Or.inl (Or.inr ⟨q₁, h, rfl⟩))
      simp only [projVec, Finset.mem_compl, hmem, Sum.elim_inr, Sum.elim_inl, Pi.smul_apply, smul_eq_mul]
      by_cases h1 : q₁ ∈ acc₁ ∪ rej₁ <;> simp [h1]
    · have hmem : (Sum.inr (Sum.inr q₂) : Unit ⊕ Q₁ ⊕ Q₂) ∈ acc ∪ rej ↔ q₂ ∈ acc₂ ∪ rej₂ := by
        simp only [acc, rej, Finset.mem_union, Finset.mem_singleton, Finset.mem_map, he₁, he₂]
        constructor
        · rintro ((⟨_, _, h⟩ | ⟨a, ha, h⟩) | ((h | ⟨_, _, h⟩) | ⟨a, ha, h⟩))
          · cases h
          · cases h; exact Or.inl ha
          · cases h
          · cases h
          · cases h; exact Or.inr ha
        · rintro (h | h)
          · exact Or.inl (Or.inr ⟨q₂, h, rfl⟩)
          · exact Or.inr (Or.inr ⟨q₂, h, rfl⟩)
      simp only [projVec, Finset.mem_compl, hmem, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
      by_cases h2 : q₂ ∈ acc₂ ∪ rej₂ <;> simp [h2]
  have hsplit : splitU.val *ᵥ basisKet (Sum.inl () : Unit ⊕ (Q₁ ⊕ Q₂)) =
      Sum.elim (0 : Unit → ℂ)
        (Sum.elim ((Real.sqrt θ : ℂ) • basisKet init₁) ((Real.sqrt (1 - θ) : ℂ) • basisKet init₂)) := by
    have hg : (givensPair (Sum.inl () : Unit ⊕ (Q₁ ⊕ Q₂)) (emb₁ init₁) (by simp [he₁])
        (1 - θ) (by linarith) (by linarith)).val *ᵥ basisKet (Sum.inl ()) =
        fun q => if q = Sum.inl () then (Real.sqrt (1 - θ) : ℂ)
          else if q = emb₁ init₁ then (Real.sqrt θ : ℂ) else 0 := by
      ext q; simp only [givensPair, Matrix.mulVec, dotProduct, Matrix.of_apply]
      rw [Finset.sum_eq_single (Sum.inl ()) (fun y _ hy => by simp [basisKet, hy]) (by simp)]
      simp [basisKet, show 1 - (1 - θ) = θ by ring]
    dsimp only [splitU]; rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, hg]
    ext q; rw [permUnitary_mulVec_apply, Equiv.symm_swap]
    rcases q with ⟨⟩ | (q₁ | q₂)
    · rw [Equiv.swap_apply_left]; simp [he₁, he₂]
    · rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [he₂])]
      by_cases h1 : q₁ = init₁ <;> simp [he₁, basisKet, h1]
    · by_cases h2 : q₂ = init₂
      · subst h2; rw [show Sum.inr (Sum.inr q₂) = emb₂ q₂ from rfl, Equiv.swap_apply_right]
        simp [he₂, basisKet]
      · rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [he₂, h2])]
        simp [he₁, basisKet, h2]
  obtain ⟨hz₁_init, hz₁_step⟩ := no_mid_accept_step_zero step₁ acc₁ rej₁ init₁ hno₁
  obtain ⟨hz₂_init, hz₂_step⟩ := no_mid_accept_step_zero step₂ acc₂ rej₂ init₂ hno₂
  intro w; induction w using List.reverseRecOn with
  | nil =>
      simp only [List.map_nil, mmRun, mmStep, zero_add]
      have hmv : (step (Sum.inr false)).val *ᵥ basisKet (Sum.inl ()) =
          Sum.elim (0 : Unit → ℂ) (Sum.elim ((Real.sqrt θ : ℂ) • ((step₁ (Sum.inr false)).val *ᵥ basisKet init₁))
            ((Real.sqrt (1 - θ) : ℂ) • ((step₂ (Sum.inr false)).val *ᵥ basisKet init₂))) := by
        dsimp only [step]; rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, hsplit,
          blockDiagUnitary_mulVec, blockDiagUnitary_mulVec, Submonoid.coe_one, Matrix.one_mulVec,
          Matrix.mulVec_smul, Matrix.mulVec_smul]
      rw [hmv, hproj_mix, hwt_mix, hz₁_init, hz₂_init]; simp
  | append_singleton w a ih =>
      obtain ⟨hv, ha0⟩ := ih
      rw [List.map_append, List.map_singleton, ← List.cons_append,
        mmRun_append, mmRun_singleton, mmStep, mmRun_append, mmRun_singleton, mmStep,
        mmRun_append, mmRun_singleton, mmStep, hv, ha0, zero_add]
      have hmv : (step (Sum.inl a)).val *ᵥ
          Sum.elim (0 : Unit → ℂ) (Sum.elim
            ((Real.sqrt θ : ℂ) • (mmRun step₁ acc₁ rej₁ (basisKet init₁, 0, 0) (Sum.inr false :: w.map Sum.inl)).1)
            ((Real.sqrt (1 - θ) : ℂ) •
              (mmRun step₂ acc₂ rej₂ (basisKet init₂, 0, 0) (Sum.inr false :: w.map Sum.inl)).1)) =
          Sum.elim (0 : Unit → ℂ) (Sum.elim
            ((Real.sqrt θ : ℂ) • ((step₁ (Sum.inl a)).val *ᵥ
              (mmRun step₁ acc₁ rej₁ (basisKet init₁, 0, 0) (Sum.inr false :: w.map Sum.inl)).1))
            ((Real.sqrt (1 - θ) : ℂ) • ((step₂ (Sum.inl a)).val *ᵥ
              (mmRun step₂ acc₂ rej₂ (basisKet init₂, 0, 0) (Sum.inr false :: w.map Sum.inl)).1))) := by
        dsimp only [step]
        rw [blockDiagUnitary_mulVec, blockDiagUnitary_mulVec, Submonoid.coe_one, Matrix.one_mulVec,
          Matrix.mulVec_smul, Matrix.mulVec_smul]
      rw [hmv, hproj_mix, hwt_mix, hz₁_step w a, hz₂_step w a]; simp

private theorem posAmp_union {α : Type*} {n₁ n₂ : ℕ}
    {M₁ : OneWayQFA (Fin n₁) α} {M₂ : OneWayQFA (Fin n₂) α}
    {L₁ L₂ : Set (List α)} {a₁ a₂ : ℝ}
    (h₁ : PosAmpEndDecisive M₁ L₁ a₁) (h₂ : PosAmpEndDecisive M₂ L₂ a₂) :
    ∃ (n : ℕ) (M : OneWayQFA (Fin n) α) (a : ℝ),
      Nonempty (PosAmpEndDecisive M (L₁ ∪ L₂) a) := by
  let emb₁ : Fin n₁ ↪ Unit ⊕ (Fin n₁ ⊕ Fin n₂) :=
    ⟨fun q => Sum.inr (Sum.inl q), fun _ _ h => Sum.inl.inj (Sum.inr.inj h)⟩
  let emb₂ : Fin n₂ ↪ Unit ⊕ (Fin n₁ ⊕ Fin n₂) :=
    ⟨fun q => Sum.inr (Sum.inr q), fun _ _ h => Sum.inr.inj (Sum.inr.inj h)⟩
  let acc : Finset (Unit ⊕ (Fin n₁ ⊕ Fin n₂)) := h₁.accept.map emb₁ ∪ h₂.accept.map emb₂
  let rej : Finset (Unit ⊕ (Fin n₁ ⊕ Fin n₂)) := {Sum.inl ()} ∪ h₁.reject.map emb₁ ∪ h₂.reject.map emb₂
  have hdisj : Disjoint acc rej := by
    rw [Finset.disjoint_left]; intro q hq1 hq2
    simp only [acc, rej, emb₁, emb₂, Finset.mem_union, Finset.mem_singleton, Finset.mem_map] at hq1 hq2
    rcases hq1 with ⟨q₁, hq₁, rfl⟩ | ⟨q₂, hq₂, rfl⟩
    · rcases hq2 with ((h | ⟨q₁', hq₁', h⟩) | ⟨_, _, h⟩)
      · cases h
      · cases h; exact Finset.disjoint_left.mp h₁.disjoint hq₁ hq₁'
      · cases h
    · rcases hq2 with ((h | ⟨_, _, h⟩) | ⟨q₂', hq₂', h⟩)
      · cases h
      · cases h
      · cases h; exact Finset.disjoint_left.mp h₂.disjoint hq₂ hq₂'
  let splitU : Matrix.unitaryGroup (Unit ⊕ (Fin n₁ ⊕ Fin n₂)) ℂ :=
    permUnitary (Equiv.swap (Sum.inl ()) (emb₂ M₂.init)) *
      givensPair (Sum.inl ()) (emb₁ M₁.init) (by simp [emb₁]) (1 - 1 / 2) (by norm_num) (by norm_num)
  let step : TapeSymbol α → Matrix.unitaryGroup (Unit ⊕ (Fin n₁ ⊕ Fin n₂)) ℂ
    | Sum.inr false =>
        blockDiagUnitary 1 (blockDiagUnitary (h₁.step (Sum.inr false)) (h₂.step (Sum.inr false))) * splitU
    | s => blockDiagUnitary 1 (blockDiagUnitary (h₁.step s) (h₂.step s))
  let M : OneWayQFA (Unit ⊕ (Fin n₁ ⊕ Fin n₂)) α := ⟨Sum.inl (), .measureMany step acc rej hdisj⟩
  have hrun := mmRun_convex_mix h₁.step h₁.accept h₁.reject M₁.init h₂.step h₂.accept h₂.reject M₂.init
    h₁.no_mid_accept h₂.no_mid_accept (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hwt : ∀ w : List α,
      M.acceptanceWeight w = (1 / 2 : ℝ) * M₁.acceptanceWeight w + (1 / 2) * M₂.acceptanceWeight w := fun w => by
    change (mmRun step acc rej (basisKet M.init, 0, 0) (markedWord w)).2.1 = _
    rw [show markedWord w = (Sum.inr false :: w.map Sum.inl) ++ [Sum.inr true] from rfl,
      mmRun_append, mmRun_singleton, mmStep]; dsimp only
    rw [(hrun w).1, (hrun w).2, zero_add]
    dsimp only [step]
    rw [blockDiagUnitary_mulVec, blockDiagUnitary_mulVec, Submonoid.coe_one, Matrix.one_mulVec,
      Matrix.mulVec_smul, Matrix.mulVec_smul, posAmp_acceptanceWeight h₁ w, posAmp_acceptanceWeight h₂ w]
    have hd : Disjoint (h₁.accept.map emb₁) (h₂.accept.map emb₂) := by
      rw [Finset.disjoint_left]; intro q ha hb
      rcases Finset.mem_map.mp ha with ⟨_, _, rfl⟩
      rcases Finset.mem_map.mp hb with ⟨_, _, h⟩; cases h
    have he₁ : ∀ q : Fin n₁, emb₁ q = Sum.inr (Sum.inl q) := fun _ => rfl
    have he₂ : ∀ q : Fin n₂, emb₂ q = Sum.inr (Sum.inr q) := fun _ => rfl
    simp only [acc, subsetWeight, Finset.sum_union hd, Finset.sum_map, he₁, he₂,
      Sum.elim_inr, Sum.elim_inl, Pi.smul_apply, smul_eq_mul,
      map_mul, Complex.normSq_ofReal, ← sq, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2), ← Finset.mul_sum]
  let aNew : ℝ := (1 / 2 : ℝ) * min a₁ a₂
  let posM : PosAmpEndDecisive M (L₁ ∪ L₂) aNew :=
    { step := step, accept := acc, reject := rej, disjoint := hdisj, isMM := rfl
      a_pos := mul_pos (by norm_num) (lt_min h₁.a_pos h₂.a_pos)
      a_le_one := by
        have hm : min a₁ a₂ ≤ 1 := le_trans (min_le_left _ _) h₁.a_le_one
        dsimp only [aNew]; linarith
      accept_nonempty := ⟨emb₁ h₁.accept_nonempty.choose,
        Finset.mem_union_left _ (Finset.mem_map.mpr ⟨_, h₁.accept_nonempty.choose_spec, rfl⟩)⟩
      no_mid_accept := fun w => (hrun w).2
      end_amp_nonneg := fun w q hq => by
        dsimp only; rw [(hrun w).1]
        dsimp only [step]
        rw [blockDiagUnitary_mulVec, blockDiagUnitary_mulVec, Submonoid.coe_one, Matrix.one_mulVec,
          Matrix.mulVec_smul, Matrix.mulVec_smul]
        rcases Finset.mem_union.mp hq with hq1 | hq2
        · rcases Finset.mem_map.mp hq1 with ⟨q₁, hq₁, rfl⟩
          obtain ⟨r₁, hr₁0, hr₁⟩ := h₁.end_amp_nonneg w q₁ hq₁
          exact ⟨Real.sqrt (1 / 2) * r₁, mul_nonneg (Real.sqrt_nonneg _) hr₁0, by
            have he₁ : emb₁ q₁ = Sum.inr (Sum.inl q₁) := rfl
            rw [he₁]; simp only [Sum.elim_inr, Sum.elim_inl, Pi.smul_apply, smul_eq_mul, hr₁]
            push_cast; rfl⟩
        · rcases Finset.mem_map.mp hq2 with ⟨q₂, hq₂, rfl⟩
          obtain ⟨r₂, hr₂0, hr₂⟩ := h₂.end_amp_nonneg w q₂ hq₂
          exact ⟨Real.sqrt (1 - 1 / 2) * r₂, mul_nonneg (Real.sqrt_nonneg _) hr₂0, by
            have he₂ : emb₂ q₂ = Sum.inr (Sum.inr q₂) := rfl
            rw [he₂]; simp only [Sum.elim_inr, Pi.smul_apply, smul_eq_mul, hr₂]
            push_cast; rfl⟩
      zero_out := fun w hw => by
        rw [hwt w, h₁.zero_out w (fun h => hw (Or.inl h)), h₂.zero_out w (fun h => hw (Or.inr h))]; ring
      pos_in := fun w hw => by
        rw [hwt w]
        have h10 := M₁.acceptanceWeight_nonneg w; have h20 := M₂.acceptanceWeight_nonneg w
        rcases hw with hw1 | hw2
        · have := h₁.pos_in w hw1; have := min_le_left a₁ a₂; dsimp only [aNew]; linarith
        · have := h₂.pos_in w hw2; have := min_le_right a₁ a₂; dsimp only [aNew]; linarith }
  let e := Fintype.equivFin (Unit ⊕ (Fin n₁ ⊕ Fin n₂))
  exact ⟨Fintype.card (Unit ⊕ (Fin n₁ ⊕ Fin n₂)), reindexOneWayQFA e M, aNew, ⟨posAmp_reindex e posM⟩⟩

private theorem endDecisive_union {α : Type*} {n₁ n₂ : ℕ}
    {M₁ : OneWayQFA (Fin n₁) α} {M₂ : OneWayQFA (Fin n₂) α}
    {L₁ L₂ : Set (List α)} {a₁ b₁ a₂ b₂ : ℝ}
    (h₁ : EndDecisiveIsolated M₁ L₁ a₁ b₁) (h₂ : EndDecisiveIsolated M₂ L₂ a₂ b₂) :
    ∃ (n : ℕ) (M : OneWayQFA (Fin n) α) (a b : ℝ),
      Nonempty (EndDecisiveIsolated M (L₁ ∪ L₂) a b) := by
  have ha₁0 : 0 < a₁ := lt_of_le_of_lt h₁.bounds.1 h₁.bounds.2.1
  have ha₂0 : 0 < a₂ := lt_of_le_of_lt h₂.bounds.1 h₂.bounds.2.1
  obtain ⟨t1, ht1⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) ((div_lt_one ha₁0).mpr h₁.bounds.2.1)
  obtain ⟨t2, ht2⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) ((div_lt_one ha₂0).mpr h₂.bounds.2.1)
  let s1 := max t1 1; let s2 := max t2 1
  have hr1 : b₁ ^ s1 < (1 / 2) * a₁ ^ s1 := by
    have hlt := lt_of_le_of_lt (pow_le_pow_of_le_one (div_nonneg h₁.bounds.1 ha₁0.le)
      ((div_lt_one ha₁0).mpr h₁.bounds.2.1).le (le_max_left t1 1)) ht1
    rw [div_pow] at hlt; exact (div_lt_iff₀ (pow_pos ha₁0 s1)).mp hlt
  have hr2 : b₂ ^ s2 < (1 / 2) * a₂ ^ s2 := by
    have hlt := lt_of_le_of_lt (pow_le_pow_of_le_one (div_nonneg h₂.bounds.1 ha₂0.le)
      ((div_lt_one ha₂0).mpr h₂.bounds.2.1).le (le_max_left t2 1)) ht2
    rw [div_pow] at hlt; exact (div_lt_iff₀ (pow_pos ha₂0 s2)).mp hlt
  obtain ⟨m₁, N₁, ⟨g₁⟩⟩ := endDecisive_pow h₁ s1 (le_max_right _ _)
  obtain ⟨m₂, N₂, ⟨g₂⟩⟩ := endDecisive_pow h₂ s2 (le_max_right _ _)
  let a1' := a₁ ^ s1; let b1' := b₁ ^ s1; let a2' := a₂ ^ s2; let b2' := b₂ ^ s2
  have ha1' : 0 < a1' := pow_pos ha₁0 s1
  have ha2' : 0 < a2' := pow_pos ha₂0 s2
  let θ : ℝ := a2' / (a1' + a2')
  have hθ0 : 0 ≤ θ := by dsimp only [θ]; positivity
  have hθ1 : θ ≤ 1 := by dsimp only [θ]; exact (div_le_one (by linarith)).mpr (by linarith)
  have h1mθ : 1 - θ = a1' / (a1' + a2') := by
    dsimp only [θ]; field_simp [show a1' + a2' ≠ 0 by linarith]; ring
  let emb₁ : Fin m₁ ↪ Unit ⊕ (Fin m₁ ⊕ Fin m₂) :=
    ⟨fun q => Sum.inr (Sum.inl q), fun _ _ h => Sum.inl.inj (Sum.inr.inj h)⟩
  let emb₂ : Fin m₂ ↪ Unit ⊕ (Fin m₁ ⊕ Fin m₂) :=
    ⟨fun q => Sum.inr (Sum.inr q), fun _ _ h => Sum.inr.inj (Sum.inr.inj h)⟩
  let acc : Finset (Unit ⊕ (Fin m₁ ⊕ Fin m₂)) := g₁.accept.map emb₁ ∪ g₂.accept.map emb₂
  let rej : Finset (Unit ⊕ (Fin m₁ ⊕ Fin m₂)) := {Sum.inl ()} ∪ g₁.reject.map emb₁ ∪ g₂.reject.map emb₂
  have hdisj : Disjoint acc rej := by
    rw [Finset.disjoint_left]; intro q hq1 hq2
    simp only [acc, rej, emb₁, emb₂, Finset.mem_union, Finset.mem_singleton, Finset.mem_map] at hq1 hq2
    rcases hq1 with ⟨q₁, hq₁, rfl⟩ | ⟨q₂, hq₂, rfl⟩
    · rcases hq2 with ((h | ⟨q₁', hq₁', h⟩) | ⟨_, _, h⟩)
      · cases h
      · cases h; exact Finset.disjoint_left.mp g₁.disjoint hq₁ hq₁'
      · cases h
    · rcases hq2 with ((h | ⟨_, _, h⟩) | ⟨q₂', hq₂', h⟩)
      · cases h
      · cases h
      · cases h; exact Finset.disjoint_left.mp g₂.disjoint hq₂ hq₂'
  let splitU : Matrix.unitaryGroup (Unit ⊕ (Fin m₁ ⊕ Fin m₂)) ℂ :=
    permUnitary (Equiv.swap (Sum.inl ()) (emb₂ N₂.init)) *
      givensPair (Sum.inl ()) (emb₁ N₁.init) (by simp [emb₁]) (1 - θ) (by linarith) (by linarith)
  let step : TapeSymbol α → Matrix.unitaryGroup (Unit ⊕ (Fin m₁ ⊕ Fin m₂)) ℂ
    | Sum.inr false =>
        blockDiagUnitary 1 (blockDiagUnitary (g₁.step (Sum.inr false)) (g₂.step (Sum.inr false))) * splitU
    | s => blockDiagUnitary 1 (blockDiagUnitary (g₁.step s) (g₂.step s))
  let M : OneWayQFA (Unit ⊕ (Fin m₁ ⊕ Fin m₂)) α := ⟨Sum.inl (), .measureMany step acc rej hdisj⟩
  have hrun := mmRun_convex_mix g₁.step g₁.accept g₁.reject N₁.init g₂.step g₂.accept g₂.reject N₂.init
    g₁.no_mid_accept g₂.no_mid_accept hθ0 hθ1
  have hwt : ∀ w : List α,
      M.acceptanceWeight w = θ * N₁.acceptanceWeight w + (1 - θ) * N₂.acceptanceWeight w := fun w => by
    change (mmRun step acc rej (basisKet M.init, 0, 0) (markedWord w)).2.1 = _
    rw [show markedWord w = (Sum.inr false :: w.map Sum.inl) ++ [Sum.inr true] from rfl,
      mmRun_append, mmRun_singleton, mmStep]; dsimp only
    rw [(hrun w).1, (hrun w).2, zero_add]
    dsimp only [step]
    rw [blockDiagUnitary_mulVec, blockDiagUnitary_mulVec, Submonoid.coe_one, Matrix.one_mulVec,
      Matrix.mulVec_smul, Matrix.mulVec_smul, endDecisive_acceptanceWeight g₁ w,
      endDecisive_acceptanceWeight g₂ w]
    have hd : Disjoint (g₁.accept.map emb₁) (g₂.accept.map emb₂) := by
      rw [Finset.disjoint_left]; intro q ha hb
      rcases Finset.mem_map.mp ha with ⟨_, _, rfl⟩
      rcases Finset.mem_map.mp hb with ⟨_, _, h⟩; cases h
    have he₁ : ∀ q : Fin m₁, emb₁ q = Sum.inr (Sum.inl q) := fun _ => rfl
    have he₂ : ∀ q : Fin m₂, emb₂ q = Sum.inr (Sum.inr q) := fun _ => rfl
    simp only [acc, subsetWeight, Finset.sum_union hd, Finset.sum_map, he₁, he₂,
      Sum.elim_inr, Sum.elim_inl, Pi.smul_apply, smul_eq_mul,
      map_mul, Complex.normSq_ofReal, ← sq, Real.sq_sqrt hθ0, Real.sq_sqrt (by linarith : 0 ≤ 1 - θ),
      ← Finset.mul_sum]
  let aNew : ℝ := a1' * a2' / (a1' + a2')
  let bNew : ℝ := θ * b1' + (1 - θ) * b2'
  have hθa1 : θ * a1' = aNew := by dsimp only [θ, aNew]; ring
  have h1mθa2 : (1 - θ) * a2' = aNew := by rw [h1mθ]; dsimp only [aNew]; ring
  have hblt : bNew < aNew := by
    have hθp : 0 < θ := by dsimp only [θ]; positivity
    have h1mθp : 0 < 1 - θ := by rw [h1mθ]; positivity
    have hlt1 : θ * b1' < θ * ((1 / 2) * a1') := mul_lt_mul_of_pos_left hr1 hθp
    have hlt2 : (1 - θ) * b2' < (1 - θ) * ((1 / 2) * a2') := mul_lt_mul_of_pos_left hr2 h1mθp
    dsimp only [bNew]; linarith
  have ha_le1 : aNew ≤ 1 := by
    rw [← hθa1]
    have ha1'_le1 : a1' ≤ 1 := pow_le_one₀ ha₁0.le h₁.bounds.2.2
    nlinarith [hθ0, hθ1, ha1']
  let edM : EndDecisiveIsolated M (L₁ ∪ L₂) aNew bNew :=
    { step := step, accept := acc, reject := rej, disjoint := hdisj, isMM := rfl
      bounds := ⟨add_nonneg (mul_nonneg hθ0 (pow_nonneg h₁.bounds.1 _))
        (mul_nonneg (by linarith) (pow_nonneg h₂.bounds.1 _)), hblt, ha_le1⟩
      no_mid_accept := fun w => (hrun w).2
      upper_out := fun w hw => by
        rw [hwt w]
        exact add_le_add (mul_le_mul_of_nonneg_left (g₁.upper_out w fun h => hw (Or.inl h)) hθ0)
          (mul_le_mul_of_nonneg_left (g₂.upper_out w fun h => hw (Or.inr h)) (by linarith))
      lower_in := fun w hw => by
        rw [hwt w]
        have h10 := N₁.acceptanceWeight_nonneg w; have h20 := N₂.acceptanceWeight_nonneg w
        rcases hw with hw1 | hw2
        · have := mul_le_mul_of_nonneg_left (g₁.lower_in w hw1) hθ0
          have : 0 ≤ (1 - θ) * N₂.acceptanceWeight w := mul_nonneg (by linarith) h20
          linarith
        · have := mul_le_mul_of_nonneg_left (g₂.lower_in w hw2) (by linarith : 0 ≤ 1 - θ)
          have : 0 ≤ θ * N₁.acceptanceWeight w := mul_nonneg hθ0 h10
          linarith }
  let e := Fintype.equivFin (Unit ⊕ (Fin m₁ ⊕ Fin m₂))
  exact ⟨Fintype.card (Unit ⊕ (Fin m₁ ⊕ Fin m₂)), reindexOneWayQFA e M, aNew, bNew, ⟨endDecisive_reindex e edM⟩⟩

private theorem posAmp_complement_isolated {α : Type*} {n : ℕ} {M : OneWayQFA (Fin n) α}
    {L : Set (List α)} {a : ℝ} (h : PosAmpEndDecisive M L a) :
    ∃ (m : ℕ) (M' : OneWayQFA (Fin m) α) (a' b' : ℝ),
      Nonempty (EndDecisiveIsolated M' Lᶜ a' b') := by
  let k : ℕ := h.accept.card
  have hk_pos : 0 < k := Finset.card_pos.mpr h.accept_nonempty
  have hk_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  let u : Bool ⊕ Fin n → ℝ
    | Sum.inl false => 1 / 2
    | Sum.inl true => 0
    | Sum.inr q => if q ∈ h.accept then Real.sqrt (3 / (4 * (k : ℝ))) else 0
  have hu : ∑ q : Bool ⊕ Fin n, u q ^ 2 = 1 := by
    simp only [Fintype.sum_sum_type, Fintype.sum_bool, u]
    have hsum : (∑ q : Fin n, (if q ∈ h.accept then Real.sqrt (3 / (4 * (k : ℝ))) else 0) ^ 2) =
        3 / 4 := by
      have ht : ∀ q : Fin n, (if q ∈ h.accept then Real.sqrt (3 / (4 * (k : ℝ))) else 0) ^ 2 =
          if q ∈ h.accept then 3 / (4 * (k : ℝ)) else 0 := fun q => by
        by_cases hq : q ∈ h.accept
        · simp only [hq, ↓reduceIte]; exact Real.sq_sqrt (by positivity)
        · simp [hq]
      simp_rw [ht, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      change (k : ℝ) * (3 / (4 * (k : ℝ))) = 3 / 4
      field_simp [hk_r.ne']
    rw [hsum]; norm_num
  let embR : Fin n ↪ Bool ⊕ Fin n := ⟨Sum.inr, fun _ _ h => Sum.inr.inj h⟩
  let acc' : Finset (Bool ⊕ Fin n) := {Sum.inl true}
  let rej' : Finset (Bool ⊕ Fin n) := h.reject.map embR
  have hdisj' : Disjoint acc' rej' := by
    rw [Finset.disjoint_left]; intro q h1 h2
    rw [Finset.mem_singleton.mp h1] at h2
    rcases Finset.mem_map.mp h2 with ⟨_, _, h2⟩; cases h2
  let step' : TapeSymbol α → Matrix.unitaryGroup (Bool ⊕ Fin n) ℂ
    | Sum.inr false =>
        blockDiagUnitary 1 (h.step (Sum.inr false)) *
          givensPair (Sum.inl false) (Sum.inr M.init) (by simp) (4 / 5) (by norm_num) (by norm_num)
    | Sum.inl x => blockDiagUnitary 1 (h.step (Sum.inl x))
    | Sum.inr true =>
        permUnitary (Equiv.swap (Sum.inl false) (Sum.inl true)) *
          householderRefl u hu * blockDiagUnitary 1 (h.step (Sum.inr true))
  let M' : OneWayQFA (Bool ⊕ Fin n) α := ⟨Sum.inl false, .measureMany step' acc' rej' hdisj'⟩
  let resVec : Bool → ℂ := fun b => if b then 0 else (Real.sqrt (4 / 5) : ℂ)
  obtain ⟨hz_init, hz_step⟩ := no_mid_accept_step_zero h.step h.accept h.reject M.init h.no_mid_accept
  have hproj_eq : ∀ v : Fin n → ℂ, subsetWeight h.accept v = 0 →
      projVec (acc' ∪ rej')ᶜ (Sum.elim resVec ((Real.sqrt (1 / 5) : ℂ) • v)) =
        Sum.elim resVec ((Real.sqrt (1 / 5) : ℂ) • projVec (h.accept ∪ h.reject)ᶜ v) := by
    intro v hv0
    have hvA : ∀ q ∈ h.accept, v q = 0 := fun q hq => by
      have hsq : Complex.normSq (v q) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => Complex.normSq_nonneg _)).mp hv0 q hq
      exact Complex.normSq_eq_zero.mp hsq
    ext x; rcases x with b | q
    · cases b <;> simp [projVec, resVec, acc', rej', embR]
    · have hmem : (Sum.inr q : Bool ⊕ Fin n) ∈ acc' ∪ rej' ↔ q ∈ h.reject := by
        simp only [acc', rej', embR, Finset.mem_union, Finset.mem_singleton, Finset.mem_map]
        constructor
        · rintro (h' | ⟨a, ha, h'⟩); cases h'; cases h'; exact ha
        · intro hr; exact Or.inr ⟨q, hr, rfl⟩
      simp only [projVec, Finset.mem_compl, hmem, Finset.mem_union, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
      by_cases hr : q ∈ h.reject
      · simp [hr]
      · by_cases ha : q ∈ h.accept
        · simp [hr, ha, hvA q ha]
        · simp [hr, ha]
  have hrun : ∀ w : List α,
      (mmRun step' acc' rej' (basisKet (Sum.inl false), 0, 0) (Sum.inr false :: w.map Sum.inl)).1 =
        Sum.elim resVec ((Real.sqrt (1 / 5) : ℂ) •
          (mmRun h.step h.accept h.reject (basisKet M.init, 0, 0) (Sum.inr false :: w.map Sum.inl)).1) ∧
      (mmRun step' acc' rej' (basisKet (Sum.inl false), 0, 0) (Sum.inr false :: w.map Sum.inl)).2.1 = 0 := by
    intro w; induction w using List.reverseRecOn with
    | nil =>
        have hg : (givensPair (Sum.inl false : Bool ⊕ Fin n) (Sum.inr M.init) (by simp)
            (4 / 5) (by norm_num) (by norm_num)).val *ᵥ basisKet (Sum.inl false) =
            Sum.elim resVec ((Real.sqrt (1 / 5) : ℂ) • basisKet M.init) := by
          ext x; simp only [givensPair, Matrix.mulVec, dotProduct, Matrix.of_apply]
          rw [Finset.sum_eq_single (Sum.inl false) (fun y _ hy => by simp [basisKet, hy]) (by simp)]
          rcases x with b | q
          · cases b <;> simp [resVec, basisKet]
          · by_cases hq : q = M.init <;> simp [basisKet, hq, show (1 - 4 / 5 : ℝ) = 1 / 5 by norm_num]
        simp only [List.map_nil, mmRun, mmStep, zero_add]
        have hmv : (step' (Sum.inr false)).val *ᵥ basisKet (Sum.inl false) =
            Sum.elim resVec ((Real.sqrt (1 / 5) : ℂ) • ((h.step (Sum.inr false)).val *ᵥ basisKet M.init)) := by
          dsimp only [step']; rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, hg,
            blockDiagUnitary_mulVec, Submonoid.coe_one, Matrix.one_mulVec, Matrix.mulVec_smul]
        rw [hmv, hproj_eq _ hz_init]
        exact ⟨rfl, by simp [acc', subsetWeight, resVec]⟩
    | append_singleton w x ih =>
        obtain ⟨hv, ha0⟩ := ih
        rw [List.map_append, List.map_singleton, ← List.cons_append,
          mmRun_append, mmRun_singleton, mmStep, mmRun_append, mmRun_singleton, mmStep, hv, ha0, zero_add]
        have hmv : (step' (Sum.inl x)).val *ᵥ
            Sum.elim resVec ((Real.sqrt (1 / 5) : ℂ) •
              (mmRun h.step h.accept h.reject (basisKet M.init, 0, 0) (Sum.inr false :: w.map Sum.inl)).1) =
            Sum.elim resVec ((Real.sqrt (1 / 5) : ℂ) • ((h.step (Sum.inl x)).val *ᵥ
              (mmRun h.step h.accept h.reject (basisKet M.init, 0, 0) (Sum.inr false :: w.map Sum.inl)).1)) := by
          dsimp only [step']; rw [blockDiagUnitary_mulVec, Submonoid.coe_one, Matrix.one_mulVec, Matrix.mulVec_smul]
        rw [hmv, hproj_eq _ (hz_step w x)]
        exact ⟨rfl, by simp [acc', subsetWeight, resVec]⟩
  have hwt_formula : ∀ w : List α,
      ∃ r : Fin n → ℝ,
        (∀ q ∈ h.accept, 0 ≤ r q) ∧
        (∑ q ∈ h.accept, r q ^ 2) = M.acceptanceWeight w ∧
        M'.acceptanceWeight w =
          (1 / Real.sqrt 5 - Real.sqrt (3 / (20 * (k : ℝ))) * (∑ q ∈ h.accept, r q)) ^ 2 := by
    intro w
    let vEnd := (mmRun h.step h.accept h.reject (basisKet M.init, 0, 0) (Sum.inr false :: w.map Sum.inl)).1
    let uEnd := (h.step (Sum.inr true)).val *ᵥ vEnd
    let r : Fin n → ℝ := fun q => if hq : q ∈ h.accept then (h.end_amp_nonneg w q hq).choose else 0
    have hr0 : ∀ q ∈ h.accept, 0 ≤ r q := fun q hq => by
      dsimp only [r]; rw [dite_eq_left_of_eq_true (eq_true hq)]; exact (h.end_amp_nonneg w q hq).choose_spec.1
    have hreq : ∀ q ∈ h.accept, uEnd q = (r q : ℂ) := fun q hq => by
      dsimp only [r]; rw [dite_eq_left_of_eq_true (eq_true hq)]; exact (h.end_amp_nonneg w q hq).choose_spec.2
    have hsum_sq : (∑ q ∈ h.accept, r q ^ 2) = M.acceptanceWeight w := by
      rw [posAmp_acceptanceWeight h w]; dsimp only [subsetWeight]
      refine Finset.sum_congr rfl fun q hq => ?_
      change r q ^ 2 = Complex.normSq (uEnd q); rw [hreq q hq, Complex.normSq_ofReal, sq]
    refine ⟨r, hr0, hsum_sq, ?_⟩
    dsimp only [OneWayQFA.acceptanceWeight, M', measureManyWeight]
    rw [show markedWord w = (Sum.inr false :: w.map Sum.inl) ++ [Sum.inr true] from rfl,
      mmRun_append, mmRun_singleton, mmStep, (hrun w).1, (hrun w).2, zero_add]
    simp only [acc', subsetWeight, Finset.sum_singleton]
    have hstep_end : ((step' (Sum.inr true)).val *ᵥ Sum.elim resVec ((Real.sqrt (1 / 5) : ℂ) • vEnd))
        (Sum.inl true) = ((1 / Real.sqrt 5 - Real.sqrt (3 / (20 * (k : ℝ))) * ∑ q ∈ h.accept, r q : ℝ) : ℂ) := by
      dsimp only [step']
      rw [Submonoid.coe_mul, Submonoid.coe_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        blockDiagUnitary_mulVec, Submonoid.coe_one, Matrix.one_mulVec, Matrix.mulVec_smul,
        permUnitary_mulVec_apply, Equiv.symm_swap, Equiv.swap_apply_right, householderRefl_mulVec_apply]
      have hdot : (∑ q : Bool ⊕ Fin n, (u q : ℂ) * Sum.elim resVec ((Real.sqrt (1 / 5) : ℂ) • uEnd) q) =
          (((1 / 2) * Real.sqrt (4 / 5) + Real.sqrt (3 / (4 * (k : ℝ))) * Real.sqrt (1 / 5) *
            ∑ q ∈ h.accept, r q : ℝ) : ℂ) := by
        simp only [Fintype.sum_sum_type, Fintype.sum_bool, u, resVec, Sum.elim_inl, Sum.elim_inr,
          Pi.smul_apply, smul_eq_mul, ↓reduceIte, Bool.false_eq_true, Complex.ofReal_zero, zero_mul, zero_add]
        have htail : (∑ q : Fin n, ((if q ∈ h.accept then Real.sqrt (3 / (4 * (k : ℝ))) else 0 : ℝ) : ℂ) *
            ((Real.sqrt (1 / 5) : ℂ) * uEnd q)) =
            ((Real.sqrt (3 / (4 * (k : ℝ))) * Real.sqrt (1 / 5) * ∑ q ∈ h.accept, r q : ℝ) : ℂ) := by
          have ht : ∀ q : Fin n, ((if q ∈ h.accept then Real.sqrt (3 / (4 * (k : ℝ))) else 0 : ℝ) : ℂ) *
              ((Real.sqrt (1 / 5) : ℂ) * uEnd q) =
              if q ∈ h.accept then ((Real.sqrt (3 / (4 * (k : ℝ))) * Real.sqrt (1 / 5) : ℝ) : ℂ) * (r q : ℂ) else 0 :=
            fun q => by
              by_cases hq : q ∈ h.accept
              · simp only [hq, ↓reduceIte, hreq q hq]; push_cast; ring
              · simp [hq]
          simp_rw [ht, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum, ← Complex.ofReal_sum]
          push_cast; ring
        rw [htail]; push_cast; ring
      change (Real.sqrt (4 / 5) : ℂ) - 2 * (∑ q : Bool ⊕ Fin n, (u q : ℂ) *
          Sum.elim resVec ((Real.sqrt (1 / 5) : ℂ) • uEnd) q) * ((1 / 2 : ℝ) : ℂ) = _
      rw [hdot, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
      congr 1
      have hsq45 : Real.sqrt (4 / 5) = 2 / Real.sqrt 5 := by
        rw [Real.sqrt_div (by norm_num),
          show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      have hprod : Real.sqrt (3 / (4 * (k : ℝ))) * Real.sqrt (1 / 5) = Real.sqrt (3 / (20 * (k : ℝ))) := by
        rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
      rw [hsq45, hprod]; ring
    rw [hstep_end, Complex.normSq_ofReal, ← sq]
  let a' : ℝ := 1 / 5
  let c_lo : ℝ := 1 / Real.sqrt 5 - Real.sqrt (3 * a / (20 * (k : ℝ)))
  let b' : ℝ := c_lo ^ 2
  have ha0 := h.a_pos
  have hc_pos : 0 < c_lo := by
    have hlt : 3 * a / (20 * (k : ℝ)) < 1 / 5 := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk_pos
      have h1 : 3 * a ≤ 3 := by linarith [h.a_le_one]
      have h2 : (20 : ℝ) ≤ 20 * (k : ℝ) := by linarith
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hsq := Real.sqrt_lt_sqrt (by positivity) hlt
    have hsq5 : Real.sqrt (1 / 5) = 1 / Real.sqrt 5 := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
    rw [hsq5] at hsq
    dsimp only [c_lo]; linarith
  have hclt : c_lo < 1 / Real.sqrt 5 := by
    have hp : 0 < Real.sqrt (3 * a / (20 * (k : ℝ))) := Real.sqrt_pos.mpr (by positivity)
    dsimp only [c_lo]; linarith
  have hb_lt_a : b' < a' := by
    have hsq := pow_lt_pow_left₀ hclt hc_pos.le (by norm_num : 2 ≠ 0)
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)] at hsq
    exact hsq
  let edM : EndDecisiveIsolated M' Lᶜ a' b' :=
    { step := step', accept := acc', reject := rej', disjoint := hdisj', isMM := rfl
      bounds := ⟨sq_nonneg _, hb_lt_a, by norm_num [a']⟩
      no_mid_accept := fun w => (hrun w).2
      lower_in := fun w hw => by
        obtain ⟨r, hr0, hsum_sq, hwt⟩ := hwt_formula w
        have hzero : ∑ q ∈ h.accept, r q ^ 2 = 0 := hsum_sq.trans (h.zero_out w hw)
        have hr_z : ∀ q ∈ h.accept, r q = 0 := fun q hq =>
          sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun x _ => sq_nonneg _).mp hzero q hq)
        rw [hwt, Finset.sum_eq_zero hr_z, mul_zero, sub_zero, div_pow, one_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
      upper_out := fun w hw => by
        have hwL : w ∈ L := Set.not_notMem.mp hw
        obtain ⟨r, hr0, hsum_sq, hwt⟩ := hwt_formula w
        let S : ℝ := ∑ q ∈ h.accept, r q
        have hS0 : 0 ≤ S := Finset.sum_nonneg hr0
        have hsum_le_S2 : ∑ q ∈ h.accept, r q ^ 2 ≤ S ^ 2 := by
          have hgen : ∀ (F : Finset (Fin n)), (∀ q ∈ F, 0 ≤ r q) →
              ∑ q ∈ F, r q ^ 2 ≤ (∑ q ∈ F, r q) ^ 2 := fun F => by
            induction F using Finset.cons_induction with
            | empty => intro _; simp
            | cons x s hxs ih =>
                intro hF
                rw [Finset.sum_cons, Finset.sum_cons, add_sq]
                have hx0 : 0 ≤ r x := hF x (Finset.mem_cons_self _ _)
                have hs0 : 0 ≤ ∑ q ∈ s, r q := Finset.sum_nonneg fun q hq => hF q (Finset.mem_cons_of_mem hq)
                have ihs := ih fun q hq => hF q (Finset.mem_cons_of_mem hq)
                nlinarith
          exact hgen h.accept hr0
        have hS_lo : Real.sqrt a ≤ S := by
          have ha_le : a ≤ S ^ 2 := (h.pos_in w hwL).trans (hsum_sq.symm.le.trans hsum_le_S2)
          rw [← Real.sqrt_sq hS0]; exact Real.sqrt_le_sqrt ha_le
        have hS_hi : S ≤ Real.sqrt (k : ℝ) := by
          have hcs : S ^ 2 ≤ (k : ℝ) * ∑ q ∈ h.accept, r q ^ 2 := by
            have hnn : 0 ≤ ∑ x ∈ h.accept, ∑ y ∈ h.accept, (r x - r y) ^ 2 :=
              Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
            have hexp : (∑ x ∈ h.accept, ∑ y ∈ h.accept, (r x - r y) ^ 2) =
                2 * ((k : ℝ) * ∑ q ∈ h.accept, r q ^ 2 - S ^ 2) := by
              simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
                nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
              change (k : ℝ) * ∑ q ∈ h.accept, r q ^ 2 - 2 * S * S + (k : ℝ) * ∑ q ∈ h.accept, r q ^ 2 = _
              ring
            linarith
          have hle1 : ∑ q ∈ h.accept, r q ^ 2 ≤ 1 := hsum_sq.le.trans (M.acceptanceWeight_le_one w)
          have hS2 : S ^ 2 ≤ (k : ℝ) := by
            calc S ^ 2 ≤ (k : ℝ) * ∑ q ∈ h.accept, r q ^ 2 := hcs
              _ ≤ (k : ℝ) * 1 := mul_le_mul_of_nonneg_left hle1 hk_r.le
              _ = (k : ℝ) := mul_one _
          rw [← Real.sqrt_sq hS0]; exact Real.sqrt_le_sqrt hS2
        have hA_nonneg : 0 ≤ 1 / Real.sqrt 5 - Real.sqrt (3 / (20 * (k : ℝ))) * S := by
          have h1 : Real.sqrt (3 / (20 * (k : ℝ))) * S ≤ Real.sqrt (3 / (20 * (k : ℝ))) * Real.sqrt (k : ℝ) :=
            mul_le_mul_of_nonneg_left hS_hi (Real.sqrt_nonneg _)
          have h2 : Real.sqrt (3 / (20 * (k : ℝ))) * Real.sqrt (k : ℝ) = Real.sqrt (3 / 20) := by
            rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp [hk_r.ne']
          have h3 : Real.sqrt (3 / 20) ≤ 1 / Real.sqrt 5 := by
            rw [← Real.sqrt_one, ← Real.sqrt_div (by norm_num)]
            exact Real.sqrt_le_sqrt (by norm_num)
          linarith
        have hA_le : 1 / Real.sqrt 5 - Real.sqrt (3 / (20 * (k : ℝ))) * S ≤ c_lo := by
          have h1 : Real.sqrt (3 / (20 * (k : ℝ))) * Real.sqrt a ≤ Real.sqrt (3 / (20 * (k : ℝ))) * S :=
            mul_le_mul_of_nonneg_left hS_lo (Real.sqrt_nonneg _)
          have h2 : Real.sqrt (3 / (20 * (k : ℝ))) * Real.sqrt a = Real.sqrt (3 * a / (20 * (k : ℝ))) := by
            rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
          dsimp only [c_lo]; linarith
        rw [hwt]; exact pow_le_pow_left₀ hA_nonneg hA_le 2 }
  let e := Fintype.equivFin (Bool ⊕ Fin n)
  exact ⟨Fintype.card (Bool ⊕ Fin n), reindexOneWayQFA e M', a', b', ⟨endDecisive_reindex e edM⟩⟩

private theorem posAmp_list_inter {α : Type*} [DecidableEq α] (zs : List (List α)) :
    ∃ (n : ℕ) (M : OneWayQFA (Fin n) α) (a : ℝ),
      Nonempty (PosAmpEndDecisive M { w | ∀ z ∈ zs, z.Sublist w } a) := by
  induction zs with
  | nil =>
      obtain ⟨n, M, a, ⟨h⟩⟩ := partial_subword_posAmp (α := α) []
      have hset : subwordLang ([] : List α) = { w | ∀ z ∈ ([] : List (List α)), z.Sublist w } := by
        ext w; simp [subwordLang]
      exact ⟨n, M, a, ⟨hset ▸ h⟩⟩
  | cons z rest ih =>
      obtain ⟨n₁, M₁, a₁, ⟨h₁⟩⟩ := partial_subword_posAmp z
      obtain ⟨n₂, M₂, a₂, ⟨h₂⟩⟩ := ih
      obtain ⟨n, M, ⟨h⟩⟩ := posAmp_inter h₁ h₂
      have hset : subwordLang z ∩ { w | ∀ y ∈ rest, y.Sublist w } =
          { w | ∀ y ∈ z :: rest, y.Sublist w } := by
        ext w; simp [subwordLang]
      exact ⟨n, M, a₁ * a₂, ⟨hset ▸ h⟩⟩

private theorem posAmp_list_union {α : Type*} [DecidableEq α] {zs : List (List α)} (hz : zs ≠ []) :
    ∃ (n : ℕ) (M : OneWayQFA (Fin n) α) (a : ℝ),
      Nonempty (PosAmpEndDecisive M { w | ∃ z ∈ zs, z.Sublist w } a) := by
  induction zs with
  | nil => exact absurd rfl hz
  | cons z rest ih =>
      cases rest with
      | nil =>
          obtain ⟨n, M, a, ⟨h⟩⟩ := partial_subword_posAmp z
          have hset : subwordLang z = { w | ∃ y ∈ [z], y.Sublist w } := by
            ext w; simp [subwordLang]
          exact ⟨n, M, a, ⟨hset ▸ h⟩⟩
      | cons z2 rest2 =>
          obtain ⟨n₁, M₁, a₁, ⟨h₁⟩⟩ := partial_subword_posAmp z
          obtain ⟨n₂, M₂, a₂, ⟨h₂⟩⟩ := ih (List.cons_ne_nil z2 rest2)
          obtain ⟨n, M, a, ⟨h⟩⟩ := posAmp_union h₁ h₂
          have hset : subwordLang z ∪ { w | ∃ y ∈ z2 :: rest2, y.Sublist w } =
              { w | ∃ y ∈ z :: z2 :: rest2, y.Sublist w } := by
            ext w; simp [subwordLang]
          exact ⟨n, M, a, ⟨hset ▸ h⟩⟩

private theorem ptClause_endDecisive {α : Type*} [DecidableEq α] (c : PTClause α) :
    ∃ (n : ℕ) (M : OneWayQFA (Fin n) α) (a b : ℝ),
      Nonempty (EndDecisiveIsolated M (ptClauseLang c) a b) := by
  obtain ⟨n₁, M₁, a₁, ⟨h₁⟩⟩ := posAmp_list_inter c.pos
  cases hneg : c.neg with
  | nil =>
      have hset : { w | ∀ z ∈ c.pos, z.Sublist w } = ptClauseLang c := by
        ext w; simp [ptClauseLang, hneg]
      exact ⟨n₁, M₁, a₁, 0, ⟨hset ▸ posAmp_to_endDecisive h₁⟩⟩
  | cons z rest =>
      obtain ⟨n₂, M₂, a₂, ⟨h₂⟩⟩ := posAmp_list_union (zs := z :: rest) (List.cons_ne_nil z rest)
      obtain ⟨m₂, N₂, a₂', b₂', ⟨h₂c⟩⟩ := posAmp_complement_isolated h₂
      obtain ⟨n, M, a, b, ⟨h⟩⟩ := ptClause_inter_pos_neg h₁ h₂c
      have hset : { w | ∀ y ∈ c.pos, y.Sublist w } ∩ ({ w | ∃ y ∈ z :: rest, y.Sublist w }ᶜ) =
          ptClauseLang c := by
        ext w; simp [ptClauseLang, hneg]
      exact ⟨n, M, a, b, ⟨hset ▸ h⟩⟩

private theorem endDecisive_dnf {α : Type*} [DecidableEq α] (cs : List (PTClause α)) :
    ∃ (n : ℕ) (M : OneWayQFA (Fin n) α) (a b : ℝ),
      Nonempty (EndDecisiveIsolated M (ptDnfLang cs) a b) := by
  induction cs with
  | nil =>
      obtain ⟨n, M, a, b, ⟨h⟩⟩ := endDecisive_const_false (α := α)
      have hset : (∅ : Set (List α)) = ptDnfLang [] := by ext w; simp [ptDnfLang]
      exact ⟨n, M, a, b, ⟨hset ▸ h⟩⟩
  | cons c rest ih =>
      obtain ⟨n₁, M₁, a₁, b₁, ⟨h₁⟩⟩ := ptClause_endDecisive c
      obtain ⟨n₂, M₂, a₂, b₂, ⟨h₂⟩⟩ := ih
      obtain ⟨n, M, a, b, ⟨h⟩⟩ := endDecisive_union h₁ h₂
      have hset : ptClauseLang c ∪ ptDnfLang rest = ptDnfLang (c :: rest) := by
        ext w; simp [ptDnfLang]
      exact ⟨n, M, a, b, ⟨hset ▸ h⟩⟩

/-- **Piecewise Testable Languages Lie in `MM-1QFA` (`piecewise_testable_in_mm1qfa`):**
Every piecewise testable language (finite Boolean combination of principal subword languages
`Σ^* a₁ Σ^* ⋯ aₘ Σ^*`) is recognized with bounded error by a measure-many 1-way quantum
finite automaton (`doi:10.1137/S0097539799353443`, Theorem 5.2). -/
theorem piecewise_testable_in_mm1qfa {α : Type*} {L : Set (List α)} (hL : PiecewiseTestable L) :
    InMM1QFA L := by
  classical
  obtain ⟨cs, hcs⟩ := piecewiseTestable_dnf hL
  obtain ⟨n, M, a, b, ⟨h⟩⟩ := endDecisive_dnf cs
  let lam : ℝ := (a + b) / 2
  let δ : ℝ := (a - b) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith [h.bounds.2.1]
  have hlang : M.cutPointLang lam = L := by
    rw [← hcs]; ext w; simp only [OneWayQFA.cutPointLang, Set.mem_ofPred_eq]
    constructor
    · intro hgt; by_contra hw
      have hle := h.upper_out w hw; dsimp only [lam] at hgt; linarith [h.bounds.2.1]
    · intro hw
      have hge := h.lower_in w hw; dsimp only [lam]; linarith [h.bounds.2.1]
  have hiso : M.IsIsolatedCutPoint lam δ := by
    refine ⟨hδ, fun w => ?_⟩
    by_cases hw : w ∈ ptDnfLang cs
    · have hge := h.lower_in w hw
      have hsub : δ ≤ M.acceptanceWeight w - lam := by dsimp only [lam, δ]; linarith
      exact hsub.trans (le_abs_self _)
    · have hle := h.upper_out w hw
      have hsub : δ ≤ lam - M.acceptanceWeight w := by dsimp only [lam, δ]; linarith
      exact hsub.trans (by rw [abs_sub_comm]; exact le_abs_self _)
  obtain ⟨n', M', hrec, _, hMM, _⟩ := cutPoint_shift_to_boundedError M hiso
  exact ⟨n', M', hMM ⟨h.step, h.accept, h.reject, h.disjoint, h.isMM⟩, hlang ▸ hrec⟩

end PNP.MM1QFAPiecewiseTestable
