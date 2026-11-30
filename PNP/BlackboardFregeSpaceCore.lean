/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.FregeTreeAndLogDepthEquiv
import PNP.ExtendedAndSubstitutionFregeCore
import PNP.ParisWilkieAC0FregeCore
import PNP.BlackboardProofSpaceCore

/-!
# Operational Blackboard Proof Space for `Frege`, Extended Frege (`EF`), & `AC⁰_d`-Frege

This module formalizes operational blackboard derivations with explicit memory management
(Axiom Download, Inference, and Erasure) and both standard blackboard complexity measures —
**formula space** (`formulaSpace := max_t |M_t|`) and **total symbol space**
(`totalSymbolSpace := max_t ∑_{φ ∈ M_t} symbolSize(φ)`) — for classical Hilbert `Frege`
(`FregeBlackboardDeriv`), Extended Frege (`EFBlackboardDeriv`), and bounded-depth `AC⁰_d`-Frege
(`AC0FregeBlackboardDeriv`), proving unconditional choice-free soundness (`[propext, Quot.sound]`)
and time-preserving equivalence with standard DAG Frege and Extended Frege derivations.

## Main Components

1. **Generic Blackboard Space & Total Symbol Space Infrastructure (`Section 1`):**
   - `bbDistinctSpace`, `bbTotalSymSpace`, `bbRawTotalSymSpace`, and `bbTraceMax` with
     monotonicity, inclusion, and trace-concatenation upper bounds (`100%` choice-free).
2. **`FregeBlackboardDeriv` & Equivalence with `DAGFrege` (`Section 2`):**
   - `DAGFregeDeriv hyps goal` extending `DAGFregeProof` with explicit hypothesis downloads, plus
     lossless bidirectional embeddings with `DAGFregeProof` when `hyps = []`.
   - `FregeBBStep` (`hyp`, `ax`, `mp`, `erase`), `FregeBlackboardDeriv`, choice-free soundness
     (`fregeBlackboard_sound`, `fregeBlackboard_cnf_sound`), and time-preserving equivalence
     between unbounded-space `FregeBlackboardDeriv` and `DAGFregeDeriv`
     (`dagFregeDeriv_to_fregeBlackboard`, `fregeBlackboard_to_dagFregeDeriv`).
3. **`EFBlackboardDeriv` & Equivalence with `PEFDeriv` (`Section 3`):**
   - `EFBBStep` with sequential acyclic extension variable downloads (`p_j ↔ D_j`) and Hilbert
     Frege steps (`K`, `S`, `DN`, `∧I`, `∧EL`, `∧ER`, `MP`, `erase`), choice-free soundness
     (`efBlackboard_sound`, `efBlackboard_cnf_sound`), and compilation from `PEFDeriv`
     (`pefDeriv_to_efBlackboard`) and back to `PEFDeriv` (`efBlackboard_to_pefDeriv`).
4. **`AC0FregeBlackboardDeriv` & Bridge to `AC0BoundedProof` (`Section 4`):**
   - `AC0BBStep d n` over XOR-free `AC02Formula n` formulas of alternation depth `≤ d`,
     `AC0FregeBlackboardDeriv d cnf`, choice-free soundness (`ac0FregeBlackboard_sound`), and
     depth-preserving embedding of `AC0BoundedProof cnf d` (`ac0BoundedProof_to_ac0BB`).

## Prior-Art Attribution

Propositional Resolution clause space, total space, and the Atserias–Dalmau width-space relation
were formalized independently in the external `cslib-frontier` repository
(`CslibFrontier/Logics/Propositional/Resolution/{Space,SpaceWidth,TreeLikeSpace,PigeonholeSpace,TseitinSpace}.lean`).
Our contribution formalizes blackboard formula space vs. total symbol space for `Frege`, Extended
Frege (`EF`), and `AC⁰_d`-Frege systems over `BForm`, `PForm`, and `AC02Formula`.

## References

- Michael Alekhnovich, Eli Ben-Sasson, Alexander A. Razborov, and Avi Wigderson (2002),
  *Space complexity in propositional calculus*, SIAM J. Comput. 31(4), 1184–1207.
- Juan Luis Esteban and Jacobo Torán (2001), *Space bounds for resolution*,
  Inform. and Comput. 171(1), 84–97.
- Yuval Filmus, Massimo Lauria, Jakob Nordström, Alexander Razborov, and Neil Thapen (2015),
  *Space complexity in polynomial calculus* / Frege space remarks, SIAM J. Comput. 44(4),
  1119–1153.
-/

set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace PNP.BlackboardFregeSpaceCore

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.DAGResolutionWidthSize
open PNP.FregeTreeAndDepth
open PNP.FregeTreeAndLogDepth
open PNP.ExtendedAndSubstitutionFrege
open PNP.AC02FregeWRPBarrier
open PNP.ParisWilkieAC0FregeIndependence hiding instDecEqAC02FormulaCF
open PNP.BlackboardProofSpaceCore

/-! ## Section 1: Generic Blackboard Formula Space & Total Symbol Space -/

/-- Distinct formula count (`|M|` deduplicated) of a blackboard configuration `cfg`. -/
def bbDistinctSpace {α : Type} [DecidableEq α] (cfg : List α) : Nat :=
  distinctCount cfg

/-- Deduplicated total symbol space (`∑_{φ ∈ M} symSize φ`) of a blackboard configuration. -/
def bbTotalSymSpace {α : Type} [DecidableEq α] (symSize : α → Nat) (cfg : List α) : Nat :=
  ((dedupLits cfg).map symSize).sum

/-- Raw (non-deduplicated) total symbol space of a blackboard configuration. -/
def bbRawTotalSymSpace {α : Type} (symSize : α → Nat) (cfg : List α) : Nat :=
  (cfg.map symSize).sum

/-- `bbDistinctSpace cfg` is always at most `cfg.length`. -/
theorem bbDistinctSpace_le_length {α : Type} [DecidableEq α] (cfg : List α) :
    bbDistinctSpace cfg ≤ cfg.length :=
  distinctCount_le_length cfg

/-- `bbDistinctSpace` is monotone under list inclusion. -/
theorem bbDistinctSpace_le_of_subset {α : Type} [DecidableEq α] {xs ys : List α}
    (hsub : ∀ x ∈ xs, x ∈ ys) :
    bbDistinctSpace xs ≤ bbDistinctSpace ys :=
  distinctCount_le_of_subset hsub

private theorem bb_memBool_iff {α : Type} [DecidableEq α] (x : α) (xs : List α) :
    memBool x xs = true ↔ x ∈ xs := by
  dsimp only [memBool]
  rw [List.any_eq_true]
  exact ⟨fun ⟨y, hy, hxy⟩ => of_decide_eq_true hxy ▸ hy,
    fun hx => ⟨x, hx, decide_eq_true rfl⟩⟩

/-- Deduplicated total symbol space never exceeds raw total symbol space. -/
theorem bbTotalSymSpace_le_raw {α : Type} [DecidableEq α] (symSize : α → Nat) :
    ∀ cfg : List α, bbTotalSymSpace symSize cfg ≤ bbRawTotalSymSpace symSize cfg
  | [] => by simp [bbTotalSymSpace, bbRawTotalSymSpace, dedupLits]
  | x :: xs => by
      have ih := bbTotalSymSpace_le_raw symSize xs
      dsimp only [bbTotalSymSpace, bbRawTotalSymSpace, dedupLits]
      by_cases hmem : x ∈ xs
      · have hmb : memBool x xs = true := (bb_memBool_iff x xs).mpr hmem
        rw [hmb]
        simp only [↓reduceIte, List.map_cons, List.sum_cons]
        exact Nat.le_trans ih (Nat.le_add_left _ _)
      · have hmb : memBool x xs = false := Bool.eq_false_iff.mpr fun h =>
          hmem ((bb_memBool_iff x xs).mp h)
        rw [hmb]
        simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
        exact Nat.add_le_add_left ih (symSize x)

/-- Every active formula `x ∈ cfg` contributes at least `symSize x` to `bbTotalSymSpace`. -/
theorem symSize_le_bbTotalSymSpace {α : Type} [DecidableEq α] (symSize : α → Nat)
    {cfg : List α} {x : α} (hx : x ∈ cfg) :
    symSize x ≤ bbTotalSymSpace symSize cfg := by
  have hmem : x ∈ dedupLits cfg := mem_dedupLits.mpr hx
  have hmap : symSize x ∈ (dedupLits cfg).map symSize := List.mem_map.mpr ⟨x, hmem, rfl⟩
  exact nat_le_sum_of_mem hmap

/-- When every formula has `1 ≤ symSize x`, `bbDistinctSpace cfg ≤ bbTotalSymSpace symSize cfg`. -/
theorem bbDistinctSpace_le_totalSymSpace {α : Type} [DecidableEq α] (symSize : α → Nat)
    (hpos : ∀ x : α, 1 ≤ symSize x) (cfg : List α) :
    bbDistinctSpace cfg ≤ bbTotalSymSpace symSize cfg := by
  dsimp only [bbDistinctSpace, distinctCount, bbTotalSymSpace]
  induction dedupLits cfg with
  | nil => simp
  | cons x xs ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have hx := hpos x
      omega

/-- Every element in `xs` has `symSize x ≤ bbRawTotalSymSpace symSize xs`. -/
theorem symSize_le_bbRawTotalSymSpace {α : Type} (symSize : α → Nat)
    {xs : List α} {x : α} (hx : x ∈ xs) :
    symSize x ≤ bbRawTotalSymSpace symSize xs :=
  nat_le_sum_of_mem (List.mem_map.mpr ⟨x, hx, rfl⟩)

/-- Maximum of `measure` over a configuration trace `trace`. -/
def bbTraceMax {α : Type} (measure : List α → Nat) (trace : List (List α)) : Nat :=
  trace.foldl (fun acc cfg => max acc (measure cfg)) 0

private theorem foldl_max_le_init_all {α : Type*} (f : α → Nat) (xs : List α)
    (init bound : Nat) (hinit : init ≤ bound) (hall : ∀ x ∈ xs, f x ≤ bound) :
    xs.foldl (fun m x => max m (f x)) init ≤ bound := by
  induction xs generalizing init with
  | nil => exact hinit
  | cons y ys ih =>
      simp only [List.foldl_cons]
      exact ih _ (Nat.max_le.mpr ⟨hinit, hall y List.mem_cons_self⟩)
        fun z hz => hall z (List.mem_cons_of_mem y hz)

private theorem mem_le_foldl_max_init {α : Type*} (f : α → Nat) {xs : List α} {x : α}
    (hx : x ∈ xs) (init : Nat) :
    f x ≤ xs.foldl (fun m y => max m (f y)) init := by
  have hinit : ∀ (ys : List α) (a : Nat), a ≤ ys.foldl (fun m y => max m (f y)) a := by
    intro ys
    induction ys with
    | nil => intro a; exact le_refl a
    | cons y ys ihy => intro a; exact le_trans (le_max_left a (f y)) (ihy _)
  induction xs generalizing init with
  | nil => cases hx
  | cons y ys ih =>
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact le_trans (le_max_right init (f x)) (hinit ys _)
      · exact ih hmem _

/-- Bound `bbTraceMax` uniformly by bounding every configuration in `trace`. -/
theorem bbTraceMax_le {α : Type} (measure : List α → Nat) (trace : List (List α)) (B : Nat)
    (h : ∀ cfg ∈ trace, measure cfg ≤ B) :
    bbTraceMax measure trace ≤ B :=
  foldl_max_le_init_all measure trace 0 B (Nat.zero_le B) h

/-- Every configuration in `trace` satisfies `measure cfg ≤ bbTraceMax measure trace`. -/
theorem mem_le_bbTraceMax {α : Type} (measure : List α → Nat) {trace : List (List α)}
    {cfg : List α} (hcfg : cfg ∈ trace) :
    measure cfg ≤ bbTraceMax measure trace :=
  mem_le_foldl_max_init measure hcfg 0

/-- Pointwise monotonicity of `bbTraceMax` with respect to configuration measures. -/
theorem bbTraceMax_mono {α : Type} (m₁ m₂ : List α → Nat)
    (hle : ∀ cfg, m₁ cfg ≤ m₂ cfg) (trace : List (List α)) :
    bbTraceMax m₁ trace ≤ bbTraceMax m₂ trace := by
  apply bbTraceMax_le
  intro cfg hcfg
  exact Nat.le_trans (hle cfg) (mem_le_bbTraceMax m₂ hcfg)

/-- Helper: `bbTraceMax` over `t₁ ++ t₂` is bounded by `max (bbTraceMax t₁) (bbTraceMax t₂)`. -/
theorem bbTraceMax_append_le {α : Type} (measure : List α → Nat)
    (t₁ t₂ : List (List α)) {B : Nat}
    (h1 : bbTraceMax measure t₁ ≤ B) (h2 : bbTraceMax measure t₂ ≤ B) :
    bbTraceMax measure (t₁ ++ t₂) ≤ B := by
  apply bbTraceMax_le
  intro cfg hcfg
  rcases List.mem_append.mp hcfg with hl | hr
  · exact Nat.le_trans (mem_le_bbTraceMax measure hl) h1
  · exact Nat.le_trans (mem_le_bbTraceMax measure hr) h2

/-- Helper: `(xs ++ ys).getD i d = xs.getD i d` when `i < xs.length`. -/
theorem bb_list_getD_append_left {α : Type*} (xs ys : List α) {i : Nat}
    (hi : i < xs.length) (d : α) :
    (xs ++ ys).getD i d = xs.getD i d :=
  bbGetD_append_left xs ys hi d

/-- Helper: `(xs ++ [x]).getD xs.length d = x`. -/
theorem bb_list_getD_append_self_nil {α : Type*} (xs : List α) (x : α) (d : α) :
    (xs ++ [x]).getD xs.length d = x := by
  simpa only [List.append_nil] using bbGetD_append_self xs x [] d

/-- Helper: `xs.getD i d = xs[i]'hi` when `i < xs.length`. -/
theorem bb_list_getD_eq_getElem {α : Type*} (xs : List α) {i : Nat} (hi : i < xs.length)
    (d : α) :
    xs.getD i d = xs[i]'hi :=
  bbGetD_eq_getElem xs hi d

/-! ## Section 2: `FregeBlackboardDeriv` & Equivalence with `DAGFrege` -/

/-- Line-based DAG Frege step with hypothesis download `.hyp`, Frege axiom `.ax`, and `.mp`. -/
inductive DAGFregeDerivStep where
  | hyp (φ : BForm)
  | ax (a : FregeAxiom)
  | mp (impIdx antIdx : Nat) (concl : BForm)
  deriving DecidableEq, Repr

/-- Formula produced by a `DAGFregeDerivStep`. -/
def DAGFregeDerivStep.formula : DAGFregeDerivStep → BForm
  | .hyp φ => φ
  | .ax a => a.formula
  | .mp _ _ concl => concl

/-- Decidable local validity of a `DAGFregeDerivStep` relative to `hyps` and prior lines. -/
def DAGFregeDerivStep.isValid (hyps prev : List BForm) : DAGFregeDerivStep → Bool
  | .hyp φ => decide (φ ∈ hyps)
  | .ax _ => true
  | .mp i j concl =>
      match prev[i]?, prev[j]? with
      | some (.imp ant c), some ant' => decide (ant = ant' ∧ c = concl)
      | _, _ => false

/-- Prefix validity predicate for a list of `DAGFregeDerivStep`s. -/
def dagFregeDerivStepsValid (hyps : List BForm) (steps : List DAGFregeDerivStep) : Prop :=
  ∀ (k : Nat) (hk : k < steps.length),
    (steps[k]).isValid hyps ((steps.take k).map DAGFregeDerivStep.formula) = true

/-- Line-based DAG Frege derivation of `goal` from hypothesis list `hyps`. -/
structure DAGFregeDeriv (hyps : List BForm) (goal : BForm) where
  steps : List DAGFregeDerivStep
  nonempty : steps ≠ []
  valid : dagFregeDerivStepsValid hyps steps
  concl_eq : (steps.getLast nonempty).formula = goal

/-- Derived formulas of a `DAGFregeDeriv`. -/
def DAGFregeDeriv.lines {hyps : List BForm} {goal : BForm} (π : DAGFregeDeriv hyps goal) :
    List BForm :=
  π.steps.map DAGFregeDerivStep.formula

/-- Total symbol size of a `DAGFregeDeriv` (`∑ bSize`). -/
def DAGFregeDeriv.dagSize {hyps : List BForm} {goal : BForm} (π : DAGFregeDeriv hyps goal) : Nat :=
  (π.lines.map BForm.bSize).sum

/-- Number of lines in a `DAGFregeDeriv`. -/
def DAGFregeDeriv.dagLines {hyps : List BForm} {goal : BForm} (π : DAGFregeDeriv hyps goal) :
    Nat :=
  π.steps.length

/-- Every `DAGFregeDeriv` satisfies `dagLines ≤ dagSize`. -/
theorem DAGFregeDeriv.dagLines_le_dagSize {hyps : List BForm} {goal : BForm}
    (π : DAGFregeDeriv hyps goal) :
    π.dagLines ≤ π.dagSize := by
  dsimp only [DAGFregeDeriv.dagLines, DAGFregeDeriv.dagSize, DAGFregeDeriv.lines]
  induction π.steps with
  | nil => exact le_refl 0
  | cons s ss ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have hs := s.formula.bSize_pos
      omega

/-- Soundness of a single `DAGFregeDerivStep`. -/
theorem DAGFregeDerivStep.isValid_sound (hyps prev : List BForm) (s : DAGFregeDerivStep)
    (ρ : Nat → Bool) (hhyps : ∀ h ∈ hyps, h.bEval ρ = true)
    (hprev : ∀ ψ ∈ prev, ψ.bEval ρ = true) (hv : s.isValid hyps prev = true) :
    s.formula.bEval ρ = true := by
  cases s with
  | hyp φ => exact hhyps φ (of_decide_eq_true hv)
  | ax a => exact a.eval_true ρ
  | mp i j concl =>
      dsimp only [DAGFregeDerivStep.isValid] at hv
      split at hv
      · rename_i ant c ant' hi hj
        simp only [decide_eq_true_eq] at hv
        obtain ⟨rfl, rfl⟩ := hv
        have hf := hprev (.imp ant c) (List.mem_of_getElem? hi)
        dsimp only [BForm.bEval] at hf
        rw [hprev ant (List.mem_of_getElem? hj)] at hf
        simpa [DAGFregeDerivStep.formula] using hf
      · simp at hv

/-- Helper: every line in a valid `DAGFregeDeriv` evaluates to `true`. -/
theorem dagFregeDerivStepsValid_eval_true (hyps : List BForm) (steps : List DAGFregeDerivStep)
    (hv : dagFregeDerivStepsValid hyps steps) (ρ : Nat → Bool)
    (hhyps : ∀ h ∈ hyps, h.bEval ρ = true) :
    ∀ (k : Nat) (hk : k < steps.length), (steps[k]).formula.bEval ρ = true := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
      intro hk
      refine DAGFregeDerivStep.isValid_sound hyps _ _ ρ hhyps (fun ψ hψ => ?_) (hv k hk)
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hψ
      obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hs
      have hmk : m < k :=
        Nat.lt_of_lt_of_le hm (by rw [List.length_take]; exact Nat.min_le_left _ _)
      rw [List.getElem_take]
      exact ih m hmk (Nat.lt_trans hmk hk)

/-- Soundness of `DAGFregeDeriv` (`100%` choice-free `[propext, Quot.sound]`). -/
theorem dagFregeDeriv_sound {hyps : List BForm} {goal : BForm} (π : DAGFregeDeriv hyps goal)
    (ρ : Nat → Bool) (hhyps : ∀ h ∈ hyps, h.bEval ρ = true) :
    goal.bEval ρ = true := by
  have hlt := Nat.sub_lt (list_length_pos_of_ne_nil π.nonempty) Nat.zero_lt_one
  have hlast := dagFregeDerivStepsValid_eval_true hyps π.steps π.valid ρ hhyps _ hlt
  rwa [← List.getLast_eq_getElem π.nonempty, π.concl_eq] at hlast

/-- Embed any `DAGStep` into `DAGFregeDerivStep`. -/
def dagStepToDerivStep : DAGStep → DAGFregeDerivStep
  | .ax a => .ax a
  | .mp i j c => .mp i j c

/-- `dagStepToDerivStep` preserves the derived formula. -/
@[simp] theorem dagStepToDerivStep_formula (s : DAGStep) :
    (dagStepToDerivStep s).formula = s.formula := by
  cases s <;> rfl

/-- Embed any `DAGFregeProof φ` into `DAGFregeDeriv [] φ` with identical lines and size. -/
def dagFregeProofToDeriv {φ : BForm} (π : DAGFregeProof φ) : DAGFregeDeriv [] φ where
  steps := π.steps.map dagStepToDerivStep
  nonempty := by simp [π.nonempty]
  valid := fun k hk => by
    rw [List.length_map] at hk
    have htake : ((π.steps.map dagStepToDerivStep).take k).map DAGFregeDerivStep.formula =
        (π.steps.take k).map DAGStep.formula := by
      rw [← List.map_take, List.map_map]
      have hf : (DAGFregeDerivStep.formula ∘ dagStepToDerivStep) = DAGStep.formula := by
        funext s; exact dagStepToDerivStep_formula s
      rw [hf]
    rw [htake, List.getElem_map]
    have hv := π.valid k hk
    cases hst : π.steps[k] with
    | ax a => simp [dagStepToDerivStep, DAGFregeDerivStep.isValid]
    | mp i j c =>
        rw [hst] at hv
        dsimp only [dagStepToDerivStep, DAGFregeDerivStep.isValid]
        dsimp only [DAGStep.isValid] at hv
        exact hv
  concl_eq := by
    rw [List.getLast_eq_getElem (by simp [π.nonempty])]
    have hlt : π.steps.length - 1 < π.steps.length :=
      Nat.sub_lt (list_length_pos_of_ne_nil π.nonempty) Nat.zero_lt_one
    simp only [List.length_map, List.getElem_map, dagStepToDerivStep_formula]
    rw [← List.getLast_eq_getElem π.nonempty, π.concl_eq]

/-- `dagFregeProofToDeriv` preserves exact line count and total symbol size. -/
theorem dagFregeProofToDeriv_bounds {φ : BForm} (π : DAGFregeProof φ) :
    (dagFregeProofToDeriv π).dagLines = π.steps.length ∧
    (dagFregeProofToDeriv π).dagSize = π.dagSize := by
  refine ⟨by simp [dagFregeProofToDeriv, DAGFregeDeriv.dagLines], ?_⟩
  dsimp only [dagFregeProofToDeriv, DAGFregeDeriv.dagSize, DAGFregeDeriv.lines,
    DAGFregeProof.dagSize, DAGFregeProof.lines]
  have hf : ∀ l : List DAGStep,
      (((l.map dagStepToDerivStep).map DAGFregeDerivStep.formula).map BForm.bSize).sum =
      ((l.map DAGStep.formula).map BForm.bSize).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons s ss ih =>
        simp only [List.map_cons, List.sum_cons, dagStepToDerivStep_formula]
        congr 1
  exact hf π.steps

/-- Convert a hypothesis-free `DAGFregeDeriv [] φ` back into a `DAGFregeProof φ`. -/
def dagFregeDerivNilToProof {φ : BForm} (π : DAGFregeDeriv [] φ) : DAGFregeProof φ := by
  let toDag : DAGFregeDerivStep → DAGStep
    | .hyp _ => .ax .axTop
    | .ax a => .ax a
    | .mp i j c => .mp i j c
  have hnohyp : ∀ k (hk : k < π.steps.length), ∀ ψ, π.steps[k] ≠ .hyp ψ := by
    intro k hk ψ heq
    have hv := π.valid k hk
    rw [heq] at hv
    simp [DAGFregeDerivStep.isValid] at hv
  have hform : ∀ k (hk : k < π.steps.length), (toDag π.steps[k]).formula = π.steps[k].formula := by
    intro k hk
    cases hs : π.steps[k] with
    | hyp ψ => exact absurd hs (hnohyp k hk ψ)
    | ax a => rfl
    | mp i j c => rfl
  refine
    { steps := π.steps.map toDag
      nonempty := by simp [π.nonempty]
      valid := fun k hk => ?_
      concl_eq := ?_ }
  · rw [List.length_map] at hk
    have htake : ((π.steps.map toDag).take k).map DAGStep.formula =
        (π.steps.take k).map DAGFregeDerivStep.formula := by
      rw [← list_take_map, List.map_map]
      apply List.ext_getElem
      · simp
      · intro m hm1 hm2
        have hmk : m < k := by
          simp only [List.length_map, List.length_take] at hm1
          exact Nat.lt_of_lt_of_le hm1 (Nat.min_le_left _ _)
        have hmlt : m < π.steps.length := Nat.lt_trans hmk hk
        simp only [List.getElem_map, List.getElem_take, Function.comp_apply]
        exact hform m hmlt
    rw [htake, List.getElem_map]
    have hv := π.valid k hk
    cases hst : π.steps[k] with
    | hyp ψ => exact absurd hst (hnohyp k hk ψ)
    | ax a => simp [toDag, DAGStep.isValid]
    | mp i j c =>
        rw [hst] at hv
        dsimp only [toDag, DAGStep.isValid]
        dsimp only [DAGFregeDerivStep.isValid] at hv
        exact hv
  · rw [List.getLast_eq_getElem (by simp [π.nonempty])]
    have hlt : π.steps.length - 1 < π.steps.length :=
      Nat.sub_lt (list_length_pos_of_ne_nil π.nonempty) Nat.zero_lt_one
    simp only [List.length_map, List.getElem_map]
    rw [hform _ hlt, ← List.getLast_eq_getElem π.nonempty, π.concl_eq]

/-- `dagFregeDerivNilToProof` preserves exact line count and total symbol size. -/
theorem dagFregeDerivNilToProof_bounds {φ : BForm} (π : DAGFregeDeriv [] φ) :
    (dagFregeDerivNilToProof π).steps.length = π.dagLines ∧
    (dagFregeDerivNilToProof π).dagSize = π.dagSize := by
  dsimp only [dagFregeDerivNilToProof, DAGFregeDeriv.dagLines, DAGFregeDeriv.dagSize,
    DAGFregeDeriv.lines, DAGFregeProof.dagSize, DAGFregeProof.lines]
  refine ⟨List.length_map _, ?_⟩
  rw [List.map_map]
  congr 1
  apply List.ext_getElem
  · simp
  · intro k hk1 _
    simp only [List.length_map] at hk1
    simp only [List.getElem_map, Function.comp_apply]
    cases hs : π.steps[k] with
    | hyp ψ =>
        have hv := π.valid k hk1
        rw [hs] at hv
        simp [DAGFregeDerivStep.isValid] at hv
    | ax a => rfl
    | mp i j c => rfl

/-- Single blackboard step for classical `Frege`: Axiom Download (`hyp`/`ax`),
Inference (`mp`), or Erasure (`erase`). -/
inductive FregeBBStep where
  | hyp (φ : BForm)
  | ax (a : FregeAxiom)
  | mp (i j : Nat) (concl : BForm)
  | erase (keep : List Nat)
  deriving DecidableEq, Repr

/-- Apply a `FregeBBStep` to active blackboard configuration `cfg : List BForm`. -/
def FregeBBStep.next (cfg : List BForm) : FregeBBStep → List BForm
  | .hyp φ => cfg ++ [φ]
  | .ax a => cfg ++ [a.formula]
  | .mp _ _ concl => cfg ++ [concl]
  | .erase keep => keep.map (fun i => cfg.getD i .bot)

/-- Decidable local validity of a `FregeBBStep` relative to `hyps` and `cfg`. -/
def FregeBBStep.isValid (hyps : List BForm) (cfg : List BForm) : FregeBBStep → Bool
  | .hyp φ => decide (φ ∈ hyps)
  | .ax _ => true
  | .mp i j concl =>
      match cfg[i]?, cfg[j]? with
      | some (.imp ant c), some ant' => decide (ant = ant' ∧ c = concl)
      | _, _ => false
  | .erase keep => decide keep.Nodup && keep.all (fun i => decide (i < cfg.length))

/-- Final blackboard configuration reached after executing `steps` from `cfg`. -/
def fregeBBRun (cfg : List BForm) : List FregeBBStep → List BForm
  | [] => cfg
  | s :: ss => fregeBBRun (s.next cfg) ss

/-- List of all blackboard configurations `[M₀, M₁, ..., M_T]` starting from `cfg`. -/
def fregeBBTrace (cfg : List BForm) : List FregeBBStep → List (List BForm)
  | [] => [cfg]
  | s :: ss => cfg :: fregeBBTrace (s.next cfg) ss

/-- Sequential validity checker for `FregeBBStep` sequences starting from `cfg`. -/
def fregeBBValid (hyps : List BForm) (cfg : List BForm) : List FregeBBStep → Bool
  | [] => true
  | s :: ss => s.isValid hyps cfg && fregeBBValid hyps (s.next cfg) ss

/-- `fregeBBRun` distributes over step-list concatenation. -/
theorem fregeBBRun_append (cfg : List BForm) (s₁ s₂ : List FregeBBStep) :
    fregeBBRun cfg (s₁ ++ s₂) = fregeBBRun (fregeBBRun cfg s₁) s₂ := by
  induction s₁ generalizing cfg with
  | nil => rfl
  | cons s ss ih => simp only [List.cons_append, fregeBBRun, ih]

/-- `fregeBBValid` splits across step-list concatenation. -/
theorem fregeBBValid_append (hyps : List BForm) (cfg : List BForm) (s₁ s₂ : List FregeBBStep) :
    fregeBBValid hyps cfg (s₁ ++ s₂) =
      (fregeBBValid hyps cfg s₁ && fregeBBValid hyps (fregeBBRun cfg s₁) s₂) := by
  induction s₁ generalizing cfg with
  | nil => rfl
  | cons s ss ih => simp only [List.cons_append, fregeBBValid, fregeBBRun, ih, Bool.and_assoc]

/-- `fregeBBRun cfg ss` always belongs to `fregeBBTrace cfg ss`. -/
theorem fregeBBRun_mem_trace (cfg : List BForm) (ss : List FregeBBStep) :
    fregeBBRun cfg ss ∈ fregeBBTrace cfg ss := by
  induction ss generalizing cfg with
  | nil => exact List.mem_cons_self
  | cons s ss ih => exact List.mem_cons_of_mem _ (ih (s.next cfg))

/-- Splitting `fregeBBTrace` across step-list concatenation. -/
theorem mem_fregeBBTrace_append (cfg : List BForm) (s₁ s₂ : List FregeBBStep)
    {m : List BForm} (hm : m ∈ fregeBBTrace cfg (s₁ ++ s₂)) :
    m ∈ fregeBBTrace cfg s₁ ∨ m ∈ fregeBBTrace (fregeBBRun cfg s₁) s₂ := by
  induction s₁ generalizing cfg with
  | nil => exact Or.inr hm
  | cons s ss ih =>
      simp only [List.cons_append, fregeBBTrace] at hm
      rcases List.mem_cons.mp hm with rfl | hrest
      · exact Or.inl List.mem_cons_self
      · rcases ih (s.next cfg) hrest with h1 | h2
        · exact Or.inl (List.mem_cons_of_mem _ h1)
        · exact Or.inr h2

/-- Operational blackboard Frege derivation of `goal` from hypotheses `hyps`. -/
structure FregeBlackboardDeriv (hyps : List BForm) (goal : BForm) where
  steps : List FregeBBStep
  valid : fregeBBValid hyps [] steps = true
  derives_goal : goal ∈ fregeBBRun [] steps

/-- Formula space (max distinct formulas simultaneously on the blackboard) of `π`. -/
def FregeBlackboardDeriv.formulaSpace {hyps : List BForm} {goal : BForm}
    (π : FregeBlackboardDeriv hyps goal) : Nat :=
  bbTraceMax bbDistinctSpace (fregeBBTrace [] π.steps)

/-- Raw slot count (`max_t |M_t|`) of `π` without deduplication. -/
def FregeBlackboardDeriv.slotFormulaSpace {hyps : List BForm} {goal : BForm}
    (π : FregeBlackboardDeriv hyps goal) : Nat :=
  bbTraceMax List.length (fregeBBTrace [] π.steps)

/-- Total symbol space (`max_t ∑_{φ ∈ M_t} bSize φ`) of `π`. -/
def FregeBlackboardDeriv.totalSymbolSpace {hyps : List BForm} {goal : BForm}
    (π : FregeBlackboardDeriv hyps goal) : Nat :=
  bbTraceMax (bbTotalSymSpace BForm.bSize) (fregeBBTrace [] π.steps)

/-- Raw total symbol space (`max_t (M_t.map bSize).sum`) of `π`. -/
def FregeBlackboardDeriv.rawTotalSymbolSpace {hyps : List BForm} {goal : BForm}
    (π : FregeBlackboardDeriv hyps goal) : Nat :=
  bbTraceMax (bbRawTotalSymSpace BForm.bSize) (fregeBBTrace [] π.steps)

/-- Number of blackboard transition steps (`|Π|`). -/
def FregeBlackboardDeriv.stepTime {hyps : List BForm} {goal : BForm}
    (π : FregeBlackboardDeriv hyps goal) : Nat :=
  π.steps.length

/-- `formulaSpace π ≤ slotFormulaSpace π`. -/
theorem FregeBlackboardDeriv.formulaSpace_le_slot {hyps : List BForm} {goal : BForm}
    (π : FregeBlackboardDeriv hyps goal) :
    π.formulaSpace ≤ π.slotFormulaSpace :=
  bbTraceMax_mono bbDistinctSpace List.length bbDistinctSpace_le_length _

/-- `totalSymbolSpace π ≤ rawTotalSymbolSpace π`. -/
theorem FregeBlackboardDeriv.totalSymbolSpace_le_raw {hyps : List BForm} {goal : BForm}
    (π : FregeBlackboardDeriv hyps goal) :
    π.totalSymbolSpace ≤ π.rawTotalSymbolSpace :=
  bbTraceMax_mono (bbTotalSymSpace BForm.bSize) (bbRawTotalSymSpace BForm.bSize)
    (bbTotalSymSpace_le_raw BForm.bSize) _

/-- `formulaSpace π ≤ totalSymbolSpace π` (every `BForm` has size `≥ 1`). -/
theorem FregeBlackboardDeriv.formulaSpace_le_totalSymbolSpace {hyps : List BForm} {goal : BForm}
    (π : FregeBlackboardDeriv hyps goal) :
    π.formulaSpace ≤ π.totalSymbolSpace :=
  bbTraceMax_mono bbDistinctSpace (bbTotalSymSpace BForm.bSize)
    (bbDistinctSpace_le_totalSymSpace BForm.bSize BForm.bSize_pos) _

/-- Soundness of a single `FregeBBStep`. -/
theorem FregeBBStep.sound {hyps cfg : List BForm} {s : FregeBBStep}
    (hs : s.isValid hyps cfg = true) {ρ : Nat → Bool}
    (hhyps : ∀ h ∈ hyps, h.bEval ρ = true)
    (hcfg : ∀ φ ∈ cfg, φ.bEval ρ = true) :
    ∀ φ ∈ s.next cfg, φ.bEval ρ = true := by
  intro φ hφ
  cases s with
  | hyp ψ =>
      rcases List.mem_append.mp hφ with h1 | h2
      · exact hcfg φ h1
      · obtain rfl := List.mem_singleton.mp h2
        exact hhyps φ (of_decide_eq_true hs)
  | ax a =>
      rcases List.mem_append.mp hφ with h1 | h2
      · exact hcfg φ h1
      · obtain rfl := List.mem_singleton.mp h2
        exact a.eval_true ρ
  | mp i j concl =>
      rcases List.mem_append.mp hφ with h1 | h2
      · exact hcfg φ h1
      · obtain rfl := List.mem_singleton.mp h2
        dsimp only [FregeBBStep.isValid] at hs
        split at hs
        · rename_i ant c ant' hi hj
          simp only [decide_eq_true_eq] at hs
          obtain ⟨rfl, rfl⟩ := hs
          have hf := hcfg (.imp ant c) (List.mem_of_getElem? hi)
          dsimp only [BForm.bEval] at hf
          rw [hcfg ant (List.mem_of_getElem? hj)] at hf
          simpa using hf
        · simp at hs
  | erase keep =>
      simp only [FregeBBStep.isValid, Bool.and_eq_true, List.all_eq_true,
        decide_eq_true_eq] at hs
      exact hcfg φ (mem_map_getD_of_lt hs.2 hφ)

/-- **Unconditional Choice-Free Soundness of `FregeBlackboardDeriv` (`[propext, Quot.sound]`):**
every valuation satisfying `hyps` satisfies `goal`. -/
theorem fregeBlackboard_sound {hyps : List BForm} {goal : BForm}
    (π : FregeBlackboardDeriv hyps goal) (ρ : Nat → Bool)
    (hhyps : ∀ h ∈ hyps, h.bEval ρ = true) :
    goal.bEval ρ = true := by
  have hrun : ∀ (cfg : List BForm) (ss : List FregeBBStep),
      fregeBBValid hyps cfg ss = true →
      (∀ φ ∈ cfg, φ.bEval ρ = true) →
      ∀ φ ∈ fregeBBRun cfg ss, φ.bEval ρ = true := by
    intro cfg ss
    induction ss generalizing cfg with
    | nil => intro _ hcfg φ hφ; exact hcfg φ hφ
    | cons s ss ih =>
        intro hv hcfg φ hφ
        simp only [fregeBBValid, Bool.and_eq_true] at hv
        exact ih (s.next cfg) hv.2 (FregeBBStep.sound hv.1 hhyps hcfg) φ hφ
  exact hrun [] π.steps π.valid (fun _ h => by simp at h) goal π.derives_goal

/-- **Choice-Free CNF Refutation Soundness of `FregeBlackboardDeriv`:**
deriving `.bot` from `cnf.map clauseToBalBForm` certifies `cnf.Unsatisfiable`. -/
theorem fregeBlackboard_cnf_sound {n : Nat} {cnf : CNF n}
    (π : FregeBlackboardDeriv (cnf.map clauseToBalBForm) .bot) :
    cnf.Unsatisfiable := by
  intro a
  cases ha : cnf.eval a with
  | false => rfl
  | true =>
      exfalso
      let ρ : Nat → Bool := fun i => if h : i < n then a ⟨i, h⟩ else false
      have hhyps : ∀ h ∈ cnf.map clauseToBalBForm, h.bEval ρ = true := by
        intro h hh
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hh
        rw [show (clauseToBalBForm c).bEval ρ = c.eval a from bEval_clauseToBalBForm a c]
        exact (CNF.eval_eq_true_iff cnf a).mp ha c hc
      have hbot := fregeBlackboard_sound π ρ hhyps
      cases hbot

private def fregeBBInv (cfg dagPrev : List BForm) (idxMap : List Nat) : Prop :=
  idxMap.length = cfg.length ∧
  ∀ k : Nat, k < cfg.length →
    idxMap.getD k 0 < dagPrev.length ∧
    dagPrev.getD (idxMap.getD k 0) .bot = cfg.getD k .bot

private theorem fregeBBInv_lookup {cfg dagPrev : List BForm} {idxMap : List Nat}
    (hinv : fregeBBInv cfg dagPrev idxMap) {i : Nat} (hi : i < cfg.length) :
    idxMap.getD i 0 < dagPrev.length ∧
    dagPrev.getD (idxMap.getD i 0) .bot = cfg.getD i .bot :=
  hinv.2 i hi

private theorem fregeBBInv_append_step {cfg dagPrev : List BForm} {idxMap : List Nat}
    (hinv : fregeBBInv cfg dagPrev idxMap) (sDAG : DAGFregeDerivStep) :
    fregeBBInv (cfg ++ [sDAG.formula]) (dagPrev ++ [sDAG.formula])
      (idxMap ++ [dagPrev.length]) := by
  refine ⟨by simp [hinv.1], fun k hk => ?_⟩
  rw [List.length_append, List.length_singleton] at hk
  by_cases hlt : k < cfg.length
  · have hstep := hinv.2 k hlt
    have hkMap : k < idxMap.length := hinv.1.symm ▸ hlt
    rw [bbGetD_append_left idxMap [dagPrev.length] hkMap 0]
    refine ⟨Nat.lt_of_lt_of_le hstep.1 (by simp), ?_⟩
    rw [bbGetD_append_left dagPrev [sDAG.formula] hstep.1 .bot,
      bbGetD_append_left cfg [sDAG.formula] hlt .bot, hstep.2]
  · have hkeq : k = cfg.length := by omega
    subst hkeq
    have hkMap : idxMap.length = cfg.length := hinv.1
    have hidx : (idxMap ++ [dagPrev.length]).getD cfg.length 0 = dagPrev.length := by
      rw [← hkMap]
      exact bbGetD_append_self idxMap dagPrev.length [] 0
    rw [hidx]
    refine ⟨by simp, ?_⟩
    rw [bbGetD_append_self dagPrev sDAG.formula [] .bot,
      bbGetD_append_self cfg sDAG.formula [] .bot]

private theorem fregeBBInv_erase {cfg dagPrev : List BForm} {idxMap : List Nat}
    (hinv : fregeBBInv cfg dagPrev idxMap) (keep : List Nat)
    (hkeep : ∀ i ∈ keep, i < cfg.length) :
    fregeBBInv (keep.map fun i => cfg.getD i .bot) dagPrev
      (keep.map fun i => idxMap.getD i 0) := by
  refine ⟨by simp, fun k hk => ?_⟩
  rw [List.length_map] at hk
  have hiLt := hkeep _ (List.getElem_mem hk)
  have hstep := hinv.2 (keep[k]'hk) hiLt
  have hmap1 : (keep.map fun i => idxMap.getD i 0).getD k 0 = idxMap.getD (keep[k]'hk) 0 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk]
  have hmap2 : (keep.map fun i => cfg.getD i .bot).getD k .bot = cfg.getD (keep[k]'hk) .bot := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk]
  rw [hmap1, hmap2]
  exact hstep

private theorem dagFregeDerivStepsValid_append (hyps : List BForm)
    (s₁ s₂ : List DAGFregeDerivStep)
    (hv₁ : dagFregeDerivStepsValid hyps s₁)
    (hv₂ : ∀ k (hk : k < s₂.length),
      (s₂[k]).isValid hyps (s₁.map DAGFregeDerivStep.formula ++
        (s₂.take k).map DAGFregeDerivStep.formula) = true) :
    dagFregeDerivStepsValid hyps (s₁ ++ s₂) := by
  intro k hk
  rw [List.length_append] at hk
  by_cases hlt : k < s₁.length
  · rw [List.getElem_append_left hlt, List.take_append_of_le_length (Nat.le_of_lt hlt)]
    exact hv₁ k hlt
  · have hge : s₁.length ≤ k := Nat.le_of_not_lt hlt
    have hm : k - s₁.length < s₂.length := Nat.sub_lt_left_of_lt_add hge hk
    rw [List.getElem_append_right hge, List.take_append, List.take_of_length_le hge,
      List.map_append]
    exact hv₂ (k - s₁.length) hm

private structure FregeBBDAGOut (hyps : List BForm) (cfg : List BForm)
    (ss : List FregeBBStep) (dagPrev : List BForm) where
  extra : List DAGFregeDerivStep
  valid : ∀ k (hk : k < extra.length),
    (extra[k]).isValid hyps (dagPrev ++ (extra.take k).map DAGFregeDerivStep.formula) = true
  sizeLe : extra.length ≤ ss.length
  outMap : List Nat
  inv : fregeBBInv (fregeBBRun cfg ss) (dagPrev ++ extra.map DAGFregeDerivStep.formula) outMap

private def fregeBBCompileAux (hyps : List BForm) :
    ∀ (cfg : List BForm) (ss : List FregeBBStep) (dagPrev : List BForm) (idxMap : List Nat),
      fregeBBInv cfg dagPrev idxMap →
      fregeBBValid hyps cfg ss = true →
      FregeBBDAGOut hyps cfg ss dagPrev
  | cfg, [], dagPrev, idxMap, hinv, _ =>
      { extra := []
        valid := fun _ hk => absurd hk (Nat.not_lt_zero _)
        sizeLe := le_refl 0
        outMap := idxMap
        inv := by simpa [fregeBBRun] using hinv }
  | cfg, s :: ss, dagPrev, idxMap, hinv, hval =>
      let hparts := Bool.and_eq_true _ _ |>.mp hval
      let hs := hparts.1
      let hrest := hparts.2
      match hstep : s with
      | .hyp φ =>
          let sDAG : DAGFregeDerivStep := .hyp φ
          let hinv' := fregeBBInv_append_step hinv sDAG
          let tail := fregeBBCompileAux hyps (FregeBBStep.next cfg (.hyp φ)) ss
            (dagPrev ++ [sDAG.formula]) (idxMap ++ [dagPrev.length]) hinv'
            (by simpa [hstep] using hrest)
          { extra := sDAG :: tail.extra
            valid := fun k hk => by
              cases k with
              | zero =>
                  have hs' : (FregeBBStep.hyp φ).isValid hyps cfg = true := hstep ▸ hs
                  simpa [sDAG, DAGFregeDerivStep.isValid, FregeBBStep.isValid] using hs'
              | succ k' =>
                  have hk' : k' < tail.extra.length := Nat.lt_of_succ_lt_succ hk
                  simpa [List.take_succ_cons, List.map_cons, List.append_assoc] using
                    tail.valid k' hk'
            sizeLe := Nat.succ_le_succ tail.sizeLe
            outMap := tail.outMap
            inv := by
              simpa [fregeBBRun, FregeBBStep.next, List.map_cons, List.append_assoc] using
                tail.inv }
      | .ax a =>
          let sDAG : DAGFregeDerivStep := .ax a
          let hinv' := fregeBBInv_append_step hinv sDAG
          let tail := fregeBBCompileAux hyps (FregeBBStep.next cfg (.ax a)) ss
            (dagPrev ++ [sDAG.formula]) (idxMap ++ [dagPrev.length]) hinv'
            (by simpa [hstep] using hrest)
          { extra := sDAG :: tail.extra
            valid := fun k hk => by
              cases k with
              | zero => rfl
              | succ k' =>
                  have hk' : k' < tail.extra.length := Nat.lt_of_succ_lt_succ hk
                  simpa [List.take_succ_cons, List.map_cons, List.append_assoc] using
                    tail.valid k' hk'
            sizeLe := Nat.succ_le_succ tail.sizeLe
            outMap := tail.outMap
            inv := by
              simpa [fregeBBRun, FregeBBStep.next, List.map_cons, List.append_assoc] using
                tail.inv }
      | .mp i j concl =>
          let hs' : (FregeBBStep.mp i j concl).isValid hyps cfg = true := hstep ▸ hs
          let ant : BForm :=
            match cfg[i]? with
            | some (.imp ant _) => ant
            | _ => .bot
          let hi_eq : cfg[i]? = some (.imp ant concl) := by
            dsimp only [ant, FregeBBStep.isValid] at hs' ⊢
            cases hci : cfg[i]? with
            | none => simp [hci] at hs'
            | some f =>
                cases f with
                | imp a c =>
                    cases hcj : cfg[j]? with
                    | none => simp [hci, hcj] at hs'
                    | some a' =>
                        simp only [hci, hcj, decide_eq_true_eq] at hs'
                        rw [hs'.2]
                | _ => simp [hci] at hs'
          let hj_eq : cfg[j]? = some ant := by
            dsimp only [ant, FregeBBStep.isValid] at hs' ⊢
            cases hci : cfg[i]? with
            | none => simp [hci] at hs'
            | some f =>
                cases f with
                | imp a c =>
                    cases hcj : cfg[j]? with
                    | none => simp [hci, hcj] at hs'
                    | some a' =>
                        simp only [hci, hcj, decide_eq_true_eq] at hs'
                        rw [hs'.1]
                | _ => simp [hci] at hs'
          let hiLt : i < cfg.length := (List.getElem?_eq_some_iff.mp hi_eq).1
          let hjLt : j < cfg.length := (List.getElem?_eq_some_iff.mp hj_eq).1
          let pi := fregeBBInv_lookup hinv hiLt
          let pj := fregeBBInv_lookup hinv hjLt
          let sDAG : DAGFregeDerivStep := .mp (idxMap.getD i 0) (idxMap.getD j 0) concl
          let hdi : dagPrev[idxMap.getD i 0]? = some (.imp ant concl) := by
            rw [List.getElem?_eq_getElem pi.1]
            congr 1
            rw [← bbGetD_eq_getElem dagPrev pi.1 .bot, pi.2,
              bbGetD_eq_getElem cfg hiLt .bot]
            exact (List.getElem?_eq_some_iff.mp hi_eq).2
          let hdj : dagPrev[idxMap.getD j 0]? = some ant := by
            rw [List.getElem?_eq_getElem pj.1]
            congr 1
            rw [← bbGetD_eq_getElem dagPrev pj.1 .bot, pj.2,
              bbGetD_eq_getElem cfg hjLt .bot]
            exact (List.getElem?_eq_some_iff.mp hj_eq).2
          let hsDAG : sDAG.isValid hyps dagPrev = true := by
            dsimp only [sDAG, DAGFregeDerivStep.isValid]
            rw [hdi, hdj]
            simp
          let hinv' := fregeBBInv_append_step hinv sDAG
          let tail := fregeBBCompileAux hyps (FregeBBStep.next cfg (.mp i j concl)) ss
            (dagPrev ++ [sDAG.formula]) (idxMap ++ [dagPrev.length]) hinv'
            (by simpa [hstep] using hrest)
          { extra := sDAG :: tail.extra
            valid := fun k hk => by
              cases k with
              | zero =>
                  simpa [List.take_zero, List.map_nil, List.append_nil] using hsDAG
              | succ k' =>
                  have hk' : k' < tail.extra.length := Nat.lt_of_succ_lt_succ hk
                  simpa [List.take_succ_cons, List.map_cons, List.append_assoc] using
                    tail.valid k' hk'
            sizeLe := Nat.succ_le_succ tail.sizeLe
            outMap := tail.outMap
            inv := by
              simpa [fregeBBRun, FregeBBStep.next, List.map_cons, List.append_assoc] using
                tail.inv }
      | .erase keep =>
          let hs' : (FregeBBStep.erase keep).isValid hyps cfg = true := hstep ▸ hs
          let hkeep : ∀ i ∈ keep, i < cfg.length := by
            simp only [FregeBBStep.isValid, Bool.and_eq_true, List.all_eq_true,
              decide_eq_true_eq] at hs'
            exact hs'.2
          let hinv' := fregeBBInv_erase hinv keep hkeep
          let tail := fregeBBCompileAux hyps (FregeBBStep.next cfg (.erase keep)) ss
            dagPrev (keep.map fun i => idxMap.getD i 0) hinv'
            (by simpa [hstep] using hrest)
          { extra := tail.extra
            valid := tail.valid
            sizeLe := Nat.le_trans tail.sizeLe (Nat.le_succ _)
            outMap := tail.outMap
            inv := by simpa [fregeBBRun] using tail.inv }

private def findElemIdx {α : Type} [DecidableEq α] (g : α) :
    (xs : List α) → g ∈ xs → { k : Nat // k < xs.length ∧ xs[k]? = some g }
  | [], h => absurd h List.not_mem_nil
  | x :: xs, h =>
      if heq : x = g then
        ⟨0, Nat.succ_pos _, by simp [heq]⟩
      else
        let hxs : g ∈ xs := by
          rcases List.mem_cons.mp h with rfl | htail
          · exact absurd rfl heq
          · exact htail
        let res := findElemIdx g xs hxs
        ⟨res.1 + 1, Nat.succ_lt_succ res.2.1, by simpa using res.2.2⟩

/-- Compile an unbounded-space `FregeBlackboardDeriv hyps goal` of `T` steps into a
`DAGFregeDeriv hyps goal` of at most `T + 3` lines (`100%` choice-free). -/
def fregeBlackboardToDAG {hyps : List BForm} {goal : BForm}
    (π : FregeBlackboardDeriv hyps goal) :
    { d : DAGFregeDeriv hyps goal // d.dagLines ≤ π.stepTime + 3 } := by
  let out := fregeBBCompileAux hyps [] π.steps [] [] ⟨rfl, fun _ hk => by cases hk⟩ π.valid
  let found := findElemIdx goal (fregeBBRun [] π.steps) π.derives_goal
  let k := found.1
  have hk : k < (fregeBBRun [] π.steps).length := found.2.1
  have hkeq : (fregeBBRun [] π.steps).getD k .bot = goal := by
    rw [List.getD_eq_getElem?_getD, found.2.2]
    rfl
  let pk := fregeBBInv_lookup out.inv hk
  let lines := out.extra.map DAGFregeDerivStep.formula
  have hkGoal : lines.getD (out.outMap.getD k 0) .bot = goal := by
    have h1 := pk.2
    simp only [List.nil_append] at h1
    rw [hkeq] at h1
    simpa [lines] using h1
  have hltIdx : out.outMap.getD k 0 < lines.length := by
    simpa [lines] using pk.1
  let sK3 : DAGFregeDerivStep := .ax (.axK goal goal)
  let sMPa : DAGFregeDerivStep := .mp lines.length (out.outMap.getD k 0) (.imp goal goal)
  let sMPb : DAGFregeDerivStep := .mp (lines.length + 1) (out.outMap.getD k 0) goal
  let tail3 : List DAGFregeDerivStep := [sK3, sMPa, sMPb]
  let allSteps := out.extra ++ tail3
  have hvalidAll : dagFregeDerivStepsValid hyps allSteps := by
    apply dagFregeDerivStepsValid_append hyps out.extra tail3
    · intro j hj
      simpa using out.valid j hj
    · intro j hj
      have hj3 : j = 0 ∨ j = 1 ∨ j = 2 := by
        simp only [tail3, List.length_cons, List.length_nil] at hj
        omega
      rcases hj3 with rfl | rfl | rfl
      · rfl
      · simp only [tail3, List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil]
        dsimp only [sMPa, sK3, DAGFregeDerivStep.isValid, DAGFregeDerivStep.formula, FregeAxiom.formula]
        let l1 := lines ++ [BForm.imp goal (BForm.imp goal goal)]
        have hl1 : l1[lines.length]? = some (.imp goal (.imp goal goal)) := by
          dsimp only [l1]
          rw [List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero]
        have hl2 : l1[out.outMap.getD k 0]? = some goal := by
          dsimp only [l1]
          rw [List.getElem?_append_left hltIdx, List.getElem?_eq_getElem hltIdx]
          congr 1
          rw [← bbGetD_eq_getElem lines hltIdx .bot, hkGoal]
        change (match l1[lines.length]?, l1[out.outMap.getD k 0]? with
          | some (.imp ant c), some ant' => decide (ant = ant' ∧ c = BForm.imp goal goal)
          | _, _ => false) = true
        rw [hl1, hl2]
        simp
      · simp only [tail3, List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil]
        dsimp only [sMPb, sMPa, sK3, DAGFregeDerivStep.isValid, DAGFregeDerivStep.formula,
          FregeAxiom.formula]
        let l2 := lines ++ [BForm.imp goal (BForm.imp goal goal), BForm.imp goal goal]
        have hl1 : l2[lines.length + 1]? = some (.imp goal goal) := by
          dsimp only [l2]
          rw [List.getElem?_append_right (Nat.le_succ _),
            show lines.length + 1 - lines.length = 1 from by omega]
          rfl
        have hl2 : l2[out.outMap.getD k 0]? = some goal := by
          dsimp only [l2]
          rw [List.getElem?_append_left hltIdx, List.getElem?_eq_getElem hltIdx]
          congr 1
          rw [← bbGetD_eq_getElem lines hltIdx .bot, hkGoal]
        change (match l2[lines.length + 1]?, l2[out.outMap.getD k 0]? with
          | some (.imp ant c), some ant' => decide (ant = ant' ∧ c = goal)
          | _, _ => false) = true
        rw [hl1, hl2]
        simp
  have hne : allSteps ≠ [] := by simp [allSteps, tail3]
  have hconcl : (allSteps.getLast hne).formula = goal := by
    have : allSteps.getLast hne = sMPb := by
      simp [allSteps, tail3, List.getLast_append_of_ne_nil]
    rw [this]
    rfl
  refine ⟨{ steps := allSteps, nonempty := hne, valid := hvalidAll, concl_eq := hconcl }, ?_⟩
  dsimp only [DAGFregeDeriv.dagLines, FregeBlackboardDeriv.stepTime, allSteps, tail3]
  rw [List.length_append, List.length_cons, List.length_cons, List.length_cons, List.length_nil]
  have := out.sizeLe
  omega

/-- Simulate any `DAGFregeDeriv hyps goal` of `T` lines and total size `S` into a
`FregeBlackboardDeriv hyps goal` (zero erasures) of `stepTime = T`, `formulaSpace ≤ T`,
and `totalSymbolSpace ≤ S`. -/
def dagFregeDerivToBlackboard {hyps : List BForm} {goal : BForm}
    (π : DAGFregeDeriv hyps goal) :
    { b : FregeBlackboardDeriv hyps goal //
      b.stepTime = π.dagLines ∧
      b.formulaSpace ≤ π.dagLines ∧
      b.totalSymbolSpace ≤ π.dagSize } := by
  let toBB : DAGFregeDerivStep → FregeBBStep
    | .hyp φ => .hyp φ
    | .ax a => .ax a
    | .mp i j c => .mp i j c
  have htoNext : ∀ cfg s, (toBB s).next cfg = cfg ++ [s.formula] := by
    intro cfg s; cases s <;> rfl
  have hrunEq : ∀ (k : Nat) (hk : k ≤ π.steps.length),
      fregeBBRun [] ((π.steps.take k).map toBB) =
        (π.steps.take k).map DAGFregeDerivStep.formula := by
    intro k hk
    induction k with
    | zero => simp [fregeBBRun]
    | succ k' ih =>
        have hk' : k' < π.steps.length := hk
        rw [List.take_succ_eq_append_getElem hk', List.map_append, List.map_singleton,
          fregeBBRun_append, ih (Nat.le_of_lt hk'), List.map_append, List.map_singleton]
        simp only [fregeBBRun]
        exact htoNext _ _
  have hval : fregeBBValid hyps [] (π.steps.map toBB) = true := by
    suffices hpref : ∀ (k : Nat) (hk : k ≤ π.steps.length),
        fregeBBValid hyps [] ((π.steps.take k).map toBB) = true by
      simpa using hpref π.steps.length (le_refl _)
    intro k hk
    induction k with
    | zero => rfl
    | succ k' ih =>
        have hk' : k' < π.steps.length := hk
        rw [List.take_succ_eq_append_getElem hk', List.map_append, List.map_singleton,
          fregeBBValid_append, ih (Nat.le_of_lt hk'), Bool.true_and,
          hrunEq k' (Nat.le_of_lt hk')]
        simp only [fregeBBValid, Bool.and_true]
        have hv := π.valid k' hk'
        cases hs : π.steps[k'] with
        | hyp φ =>
            rw [hs] at hv
            simpa [toBB, FregeBBStep.isValid, DAGFregeDerivStep.isValid] using hv
        | ax a => rfl
        | mp i j c =>
            rw [hs] at hv
            simpa [toBB, FregeBBStep.isValid, DAGFregeDerivStep.isValid] using hv
  have hrunAll : fregeBBRun [] (π.steps.map toBB) = π.lines := by
    have h := hrunEq π.steps.length (le_refl _)
    simpa [DAGFregeDeriv.lines] using h
  have hder : goal ∈ fregeBBRun [] (π.steps.map toBB) := by
    rw [hrunAll]
    have hlt : π.steps.length - 1 < π.steps.length :=
      Nat.sub_lt (list_length_pos_of_ne_nil π.nonempty) Nat.zero_lt_one
    have hmem : (π.steps[π.steps.length - 1]'hlt).formula ∈ π.lines :=
      List.mem_map.mpr ⟨π.steps[π.steps.length - 1], List.getElem_mem hlt, rfl⟩
    rwa [← List.getLast_eq_getElem π.nonempty, π.concl_eq] at hmem
  let b : FregeBlackboardDeriv hyps goal :=
    { steps := π.steps.map toBB
      valid := hval
      derives_goal := hder }
  have htraceLen : ∀ (ss : List DAGFregeDerivStep) (cfg : List BForm),
      ∀ m ∈ fregeBBTrace cfg (ss.map toBB),
        m.length ≤ cfg.length + ss.length ∧
        bbRawTotalSymSpace BForm.bSize m ≤
          bbRawTotalSymSpace BForm.bSize cfg + ((ss.map DAGFregeDerivStep.formula).map BForm.bSize).sum := by
    intro ss
    induction ss with
    | nil =>
        intro cfg m hm
        simp only [List.map_nil, fregeBBTrace, List.mem_singleton] at hm
        subst hm
        exact ⟨le_refl _, le_refl _⟩
    | cons s ss ih =>
        intro cfg m hm
        simp only [List.map_cons, fregeBBTrace, List.mem_cons] at hm
        rcases hm with rfl | htail
        · exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
        · have ih' := ih ((toBB s).next cfg) m htail
          rw [htoNext] at ih'
          simp only [List.length_append, List.length_singleton, bbRawTotalSymSpace,
            List.map_append, List.map_singleton, List.sum_append, List.sum_singleton] at ih'
          simp only [List.length_cons, List.map_cons, List.sum_cons, bbRawTotalSymSpace] at ih' ⊢
          exact ⟨by omega, by omega⟩
  refine ⟨b, by simp [b, FregeBlackboardDeriv.stepTime, DAGFregeDeriv.dagLines], ?_, ?_⟩
  · refine Nat.le_trans b.formulaSpace_le_slot ?_
    apply bbTraceMax_le
    intro m hm
    have h := (htraceLen π.steps [] m hm).1
    simpa [DAGFregeDeriv.dagLines] using h
  · refine Nat.le_trans b.totalSymbolSpace_le_raw ?_
    apply bbTraceMax_le
    intro m hm
    have h := (htraceLen π.steps [] m hm).2
    simpa [bbRawTotalSymSpace, DAGFregeDeriv.dagSize, DAGFregeDeriv.lines] using h

/-- **Unbounded-Space Blackboard Equivalence (`fregeBlackboard_equiv_dagFrege`):**
unbounded-space `FregeBlackboardDeriv` of time `T` is linearly equivalent to `DAGFregeDeriv` of
`O(T)` lines (and `DAGFregeProof` when `hyps = []`). -/
theorem fregeBlackboard_equiv_dagFrege (hyps : List BForm) (goal : BForm) :
    (∀ π : DAGFregeDeriv hyps goal,
      ∃ b : FregeBlackboardDeriv hyps goal,
        b.stepTime = π.dagLines ∧ b.formulaSpace ≤ π.dagLines ∧ b.totalSymbolSpace ≤ π.dagSize) ∧
    (∀ b : FregeBlackboardDeriv hyps goal,
      ∃ π : DAGFregeDeriv hyps goal, π.dagLines ≤ b.stepTime + 3) :=
  ⟨fun π => let r := dagFregeDerivToBlackboard π; ⟨r.1, r.2⟩,
   fun b => let r := fregeBlackboardToDAG b; ⟨r.1, r.2⟩⟩

/-- Every `DAGFregeProof φ` simulates into `FregeBlackboardDeriv [] φ` in time `T = π.steps.length`,
formula space `≤ T`, and total symbol space `≤ π.dagSize`, and conversely. -/
theorem fregeBlackboard_nil_equiv_dagFregeProof (φ : BForm) :
    (∀ π : DAGFregeProof φ,
      ∃ b : FregeBlackboardDeriv [] φ,
        b.stepTime = π.steps.length ∧ b.formulaSpace ≤ π.steps.length ∧
        b.totalSymbolSpace ≤ π.dagSize) ∧
    (∀ b : FregeBlackboardDeriv [] φ,
      ∃ π : DAGFregeProof φ, π.steps.length ≤ b.stepTime + 3) := by
  constructor
  · intro π
    have r := dagFregeDerivToBlackboard (dagFregeProofToDeriv π)
    have hb := dagFregeProofToDeriv_bounds π
    exact ⟨r.1, by rw [r.2.1, hb.1], by rw [← hb.1]; exact r.2.2.1, by rw [← hb.2]; exact r.2.2.2⟩
  · intro b
    have r := fregeBlackboardToDAG b
    have hb := dagFregeDerivNilToProof_bounds r.1
    exact ⟨dagFregeDerivNilToProof r.1, by rw [hb.1]; exact r.2⟩


/-- Incremental blackboard Frege builder tracking the current configuration `cfg`, executed steps
`steps`, slot upper bound `maxSlots`, and raw total-symbol upper bound `maxSym`. -/
structure FregeBBBuilder (hyps : List BForm) (initCfg : List BForm) (maxSlots maxSym : Nat) where
  steps : List FregeBBStep
  valid : fregeBBValid hyps initCfg steps = true
  slot_le : ∀ m ∈ fregeBBTrace initCfg steps, m.length ≤ maxSlots
  sym_le : ∀ m ∈ fregeBBTrace initCfg steps, bbRawTotalSymSpace BForm.bSize m ≤ maxSym

/-- Empty `FregeBBBuilder` starting at `initCfg`. -/
def FregeBBBuilder.empty (hyps : List BForm) (initCfg : List BForm) (maxSlots maxSym : Nat)
    (hs : initCfg.length ≤ maxSlots) (hm : bbRawTotalSymSpace BForm.bSize initCfg ≤ maxSym) :
    FregeBBBuilder hyps initCfg maxSlots maxSym where
  steps := []
  valid := rfl
  slot_le := fun m h => by
    simp only [fregeBBTrace, List.mem_singleton] at h
    exact h ▸ hs
  sym_le := fun m h => by
    simp only [fregeBBTrace, List.mem_singleton] at h
    exact h ▸ hm

/-- Current configuration of a `FregeBBBuilder`. -/
def FregeBBBuilder.cfg {hyps initCfg : List BForm} {maxSlots maxSym : Nat}
    (b : FregeBBBuilder hyps initCfg maxSlots maxSym) : List BForm :=
  fregeBBRun initCfg b.steps

/-- Append one validated `FregeBBStep` to a `FregeBBBuilder`. -/
def FregeBBBuilder.push {hyps initCfg : List BForm} {maxSlots maxSym : Nat}
    (b : FregeBBBuilder hyps initCfg maxSlots maxSym) (s : FregeBBStep)
    (hv : s.isValid hyps b.cfg = true)
    (hs : (s.next b.cfg).length ≤ maxSlots)
    (hm : bbRawTotalSymSpace BForm.bSize (s.next b.cfg) ≤ maxSym) :
    FregeBBBuilder hyps initCfg maxSlots maxSym where
  steps := b.steps ++ [s]
  valid := by
    rw [fregeBBValid_append, b.valid, Bool.true_and]
    simpa [FregeBBBuilder.cfg, fregeBBValid, Bool.and_true] using hv
  slot_le := fun m hmem => by
    rcases mem_fregeBBTrace_append initCfg b.steps [s] hmem with hL | hR
    · exact b.slot_le m hL
    · simp only [fregeBBTrace, List.mem_cons, List.not_mem_nil, or_false] at hR
      rcases hR with rfl | rfl
      · exact b.slot_le _ (fregeBBRun_mem_trace initCfg b.steps)
      · exact hs
  sym_le := fun m hmem => by
    rcases mem_fregeBBTrace_append initCfg b.steps [s] hmem with hL | hR
    · exact b.sym_le m hL
    · simp only [fregeBBTrace, List.mem_cons, List.not_mem_nil, or_false] at hR
      rcases hR with rfl | rfl
      · exact b.sym_le _ (fregeBBRun_mem_trace initCfg b.steps)
      · exact hm

/-- Convert a `FregeBBBuilder` starting at `[]` into a `FregeBlackboardDeriv` with explicit space
and time bounds. -/
def FregeBBBuilder.toDeriv {hyps : List BForm} {maxSlots maxSym : Nat}
    (b : FregeBBBuilder hyps [] maxSlots maxSym) {goal : BForm} (hgoal : goal ∈ b.cfg) :
    FregeBlackboardDeriv hyps goal where
  steps := b.steps
  valid := b.valid
  derives_goal := hgoal

/-- `slotFormulaSpace` and `totalSymbolSpace` bounds for `FregeBBBuilder.toDeriv`. -/
theorem FregeBBBuilder.toDeriv_bounds {hyps : List BForm} {maxSlots maxSym : Nat}
    (b : FregeBBBuilder hyps [] maxSlots maxSym) {goal : BForm} (hgoal : goal ∈ b.cfg) :
    (b.toDeriv hgoal).formulaSpace ≤ maxSlots ∧
    (b.toDeriv hgoal).slotFormulaSpace ≤ maxSlots ∧
    (b.toDeriv hgoal).totalSymbolSpace ≤ maxSym ∧
    (b.toDeriv hgoal).stepTime = b.steps.length := by
  have hslot : (b.toDeriv hgoal).slotFormulaSpace ≤ maxSlots :=
    bbTraceMax_le List.length _ maxSlots b.slot_le
  have hsym : (b.toDeriv hgoal).totalSymbolSpace ≤ maxSym :=
    Nat.le_trans (b.toDeriv hgoal).totalSymbolSpace_le_raw
      (bbTraceMax_le (bbRawTotalSymSpace BForm.bSize) _ maxSym b.sym_le)
  exact ⟨Nat.le_trans (b.toDeriv hgoal).formulaSpace_le_slot hslot, hslot, hsym, rfl⟩

/-! ## Section 3: `EFBlackboardDeriv` (Extended Frege) & `PEFDeriv` Equivalence -/

/-- Translate a CNF literal into a `PForm`. -/
def litToPForm {n : Nat} (l : Lit n) : PForm :=
  if l.sign then PForm.var l.var.val else (PForm.var l.var.val).neg

/-- Semantic evaluation of `litToPForm` agrees with `Lit.eval`. -/
theorem eval_litToPForm {n : Nat} (a : Assignment n) (l : Lit n) :
    (litToPForm l).eval (fun i => if h : i < n then a ⟨i, h⟩ else false) = l.eval a := by
  dsimp only [litToPForm, Lit.eval]
  cases l.sign <;> simp [PForm.eval, l.var.isLt]

/-- `maxVarSucc` of `litToPForm l` is at most `n`. -/
theorem maxVarSucc_litToPForm {n : Nat} (l : Lit n) : (litToPForm l).maxVarSucc ≤ n := by
  dsimp only [litToPForm]
  cases l.sign
  · simp [PForm.neg, PForm.maxVarSucc, l.var.isLt]
  · simp [PForm.maxVarSucc, l.var.isLt]

/-- Translate a CNF clause into a right-nested disjunction `PForm` (`[] ↦ ⊥`). -/
def clauseToPForm {n : Nat} : Clause n → PForm
  | [] => .bot
  | l :: ls => (litToPForm l).or (clauseToPForm ls)

/-- Semantic evaluation of `clauseToPForm` agrees with `Clause.eval`. -/
theorem eval_clauseToPForm {n : Nat} (a : Assignment n) (c : Clause n) :
    (clauseToPForm c).eval (fun i => if h : i < n then a ⟨i, h⟩ else false) = c.eval a := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      dsimp only [clauseToPForm]
      rw [PForm.eval_or, eval_litToPForm, ih, Clause.eval_cons]

/-- `maxVarSucc` of `clauseToPForm c` is at most `n`. -/
theorem maxVarSucc_clauseToPForm {n : Nat} (c : Clause n) : (clauseToPForm c).maxVarSucc ≤ n := by
  induction c with
  | nil => simp [clauseToPForm, PForm.maxVarSucc]
  | cons l ls ih =>
      dsimp only [clauseToPForm, PForm.or, PForm.neg, PForm.maxVarSucc]
      exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨maxVarSucc_litToPForm l, Nat.zero_le n⟩, ih⟩

/-- Every `clauseToPForm c` has `formSize ≥ c.length` (`≥ 1`). -/
theorem length_le_formSize_clauseToPForm {n : Nat} (c : Clause n) :
    c.length ≤ (clauseToPForm c).formSize := by
  induction c with
  | nil => simp [clauseToPForm, PForm.formSize]
  | cons l ls ih =>
      dsimp only [clauseToPForm]
      rw [PForm.formSize_or, List.length_cons]
      have hl := (litToPForm l).formSize_pos
      omega

/-- Single blackboard step for Extended Frege (`EF`) over `PForm`: hypothesis download,
fresh extension variable introduction `x_v ↔ D`, Hilbert Frege axioms (`K`, `S`, `DN`, `∧I`,
`∧EL`, `∧ER`), Modus Ponens, and Erasure. -/
inductive EFBBStep where
  | hyp (φ : PForm)
  | ext (D : PForm)
  | axK (A B : PForm)
  | axS (A B C : PForm)
  | axDN (A : PForm)
  | axAndI (A B : PForm)
  | axAndEL (A B : PForm)
  | axAndER (A B : PForm)
  | mp (i j : Nat) (concl : PForm)
  | erase (keep : List Nat)
  deriving DecidableEq, Repr

/-- Formula produced by a non-erasing `EFBBStep` at extension counter `nextVar`. -/
def EFBBStep.outFormula (nextVar : Nat) : EFBBStep → PForm
  | .hyp φ => φ
  | .ext D => (PForm.var nextVar).iff D
  | .axK A B => A.imp (B.imp A)
  | .axS A B C => (A.imp (B.imp C)).imp ((A.imp B).imp (A.imp C))
  | .axDN A => A.neg.neg.imp A
  | .axAndI A B => A.imp (B.imp (A.and B))
  | .axAndEL A B => (A.and B).imp A
  | .axAndER A B => (A.and B).imp B
  | .mp _ _ concl => concl
  | .erase _ => .bot

/-- Apply an `EFBBStep` to `(cfg, nextVar)`. -/
def EFBBStep.nextState (st : List PForm × Nat) (s : EFBBStep) : List PForm × Nat :=
  match s with
  | .ext D => (st.1 ++ [(PForm.var st.2).iff D], st.2 + 1)
  | .erase keep => (keep.map (fun i => st.1.getD i .bot), st.2)
  | _ => (st.1 ++ [s.outFormula st.2], st.2)

/-- Decidable local validity of an `EFBBStep` relative to `hyps`, `cfg`, and `nextVar`. -/
def EFBBStep.isValid (hyps : List PForm) (st : List PForm × Nat) : EFBBStep → Bool
  | .hyp φ => decide (φ ∈ hyps)
  | .ext D => decide (D.maxVarSucc ≤ st.2)
  | .axK _ _ | .axS _ _ _ | .axDN _ | .axAndI _ _ | .axAndEL _ _ | .axAndER _ _ => true
  | .mp i j concl =>
      match st.1[i]?, st.1[j]? with
      | some (.imp ant c), some ant' => decide (ant = ant' ∧ c = concl)
      | _, _ => false
  | .erase keep => decide keep.Nodup && keep.all (fun i => decide (i < st.1.length))

/-- Execute `steps : List EFBBStep` starting from `(cfg, nextVar)`. -/
def efBBRunState (st : List PForm × Nat) : List EFBBStep → List PForm × Nat
  | [] => st
  | s :: ss => efBBRunState (s.nextState st) ss

/-- Final blackboard configuration after executing `steps` from `(cfg, nextVar)`. -/
def efBBRun (cfg : List PForm) (nextVar : Nat) (steps : List EFBBStep) : List PForm :=
  (efBBRunState (cfg, nextVar) steps).1

/-- List of all blackboard configurations `[M₀, ..., M_T]` during `steps`. -/
def efBBTrace (st : List PForm × Nat) : List EFBBStep → List (List PForm)
  | [] => [st.1]
  | s :: ss => st.1 :: efBBTrace (s.nextState st) ss

/-- Sequential validity checker for `EFBBStep` sequences. -/
def efBBValid (hyps : List PForm) (st : List PForm × Nat) : List EFBBStep → Bool
  | [] => true
  | s :: ss => s.isValid hyps st && efBBValid hyps (s.nextState st) ss

/-- `efBBRunState` distributes over step-list concatenation. -/
theorem efBBRunState_append (st : List PForm × Nat) (s₁ s₂ : List EFBBStep) :
    efBBRunState st (s₁ ++ s₂) = efBBRunState (efBBRunState st s₁) s₂ := by
  induction s₁ generalizing st with
  | nil => rfl
  | cons s ss ih => simp only [List.cons_append, efBBRunState, ih]

/-- `efBBValid` splits across step-list concatenation. -/
theorem efBBValid_append (hyps : List PForm) (st : List PForm × Nat) (s₁ s₂ : List EFBBStep) :
    efBBValid hyps st (s₁ ++ s₂) =
      (efBBValid hyps st s₁ && efBBValid hyps (efBBRunState st s₁) s₂) := by
  induction s₁ generalizing st with
  | nil => rfl
  | cons s ss ih => simp only [List.cons_append, efBBValid, efBBRunState, ih, Bool.and_assoc]

/-- Final configuration belongs to `efBBTrace`. -/
theorem efBBRun_mem_trace (st : List PForm × Nat) (ss : List EFBBStep) :
    (efBBRunState st ss).1 ∈ efBBTrace st ss := by
  induction ss generalizing st with
  | nil => exact List.mem_cons_self
  | cons s ss ih => exact List.mem_cons_of_mem _ (ih (s.nextState st))

/-- Splitting `efBBTrace` across step-list concatenation. -/
theorem mem_efBBTrace_append (st : List PForm × Nat) (s₁ s₂ : List EFBBStep)
    {m : List PForm} (hm : m ∈ efBBTrace st (s₁ ++ s₂)) :
    m ∈ efBBTrace st s₁ ∨ m ∈ efBBTrace (efBBRunState st s₁) s₂ := by
  induction s₁ generalizing st with
  | nil => exact Or.inr hm
  | cons s ss ih =>
      simp only [List.cons_append, efBBTrace] at hm
      rcases List.mem_cons.mp hm with rfl | hrest
      · exact Or.inl List.mem_cons_self
      · rcases ih (s.nextState st) hrest with h1 | h2
        · exact Or.inl (List.mem_cons_of_mem _ h1)
        · exact Or.inr h2

/-- Extract the ordered list of extension definitions introduced by `.ext D` steps. -/
def efBBExtDefs : List EFBBStep → List PForm
  | [] => []
  | .ext D :: ss => D :: efBBExtDefs ss
  | _ :: ss => efBBExtDefs ss

/-- `efBBExtDefs` distributes over step concatenation. -/
theorem efBBExtDefs_append (s₁ s₂ : List EFBBStep) :
    efBBExtDefs (s₁ ++ s₂) = efBBExtDefs s₁ ++ efBBExtDefs s₂ := by
  induction s₁ with
  | nil => rfl
  | cons s ss ih => cases s <;> simp [efBBExtDefs, ih]

/-- Final `nextVar` equals `st.2 + (efBBExtDefs ss).length`. -/
theorem efBBRunState_snd (st : List PForm × Nat) (ss : List EFBBStep) :
    (efBBRunState st ss).2 = st.2 + (efBBExtDefs ss).length := by
  induction ss generalizing st with
  | nil => simp [efBBRunState, efBBExtDefs]
  | cons s ss ih =>
      cases s with
      | ext _ =>
          simp only [efBBRunState, EFBBStep.nextState, efBBExtDefs, List.length_cons, ih]
          omega
      | hyp _ | axK _ _ | axS _ _ _ | axDN _ | axAndI _ _ | axAndEL _ _ | axAndER _ _
      | mp _ _ _ | erase _ =>
          simp only [efBBRunState, EFBBStep.nextState, efBBExtDefs, ih]

/-- Operational blackboard Extended Frege (`EF`) derivation of `goal` from `hyps`. -/
structure EFBlackboardDeriv (hyps : List PForm) (goal : PForm) where
  base : Nat
  hyps_lt : ∀ h ∈ hyps, h.maxVarSucc ≤ base
  goal_lt : goal.maxVarSucc ≤ base
  steps : List EFBBStep
  valid : efBBValid hyps ([], base) steps = true
  derives_goal : goal ∈ efBBRun [] base steps

/-- Formula space of an `EFBlackboardDeriv`. -/
def EFBlackboardDeriv.formulaSpace {hyps : List PForm} {goal : PForm}
    (π : EFBlackboardDeriv hyps goal) : Nat :=
  bbTraceMax bbDistinctSpace (efBBTrace ([], π.base) π.steps)

/-- Raw slot formula space of an `EFBlackboardDeriv`. -/
def EFBlackboardDeriv.slotFormulaSpace {hyps : List PForm} {goal : PForm}
    (π : EFBlackboardDeriv hyps goal) : Nat :=
  bbTraceMax List.length (efBBTrace ([], π.base) π.steps)

/-- Total symbol space (`max_t ∑_{φ ∈ M_t} formSize φ`) of an `EFBlackboardDeriv`. -/
def EFBlackboardDeriv.totalSymbolSpace {hyps : List PForm} {goal : PForm}
    (π : EFBlackboardDeriv hyps goal) : Nat :=
  bbTraceMax (bbTotalSymSpace PForm.formSize) (efBBTrace ([], π.base) π.steps)

/-- Raw total symbol space of an `EFBlackboardDeriv`. -/
def EFBlackboardDeriv.rawTotalSymbolSpace {hyps : List PForm} {goal : PForm}
    (π : EFBlackboardDeriv hyps goal) : Nat :=
  bbTraceMax (bbRawTotalSymSpace PForm.formSize) (efBBTrace ([], π.base) π.steps)

/-- Number of transition steps of an `EFBlackboardDeriv`. -/
def EFBlackboardDeriv.stepTime {hyps : List PForm} {goal : PForm}
    (π : EFBlackboardDeriv hyps goal) : Nat :=
  π.steps.length

/-- `formulaSpace ≤ slotFormulaSpace` for `EFBlackboardDeriv`. -/
theorem EFBlackboardDeriv.formulaSpace_le_slot {hyps : List PForm} {goal : PForm}
    (π : EFBlackboardDeriv hyps goal) :
    π.formulaSpace ≤ π.slotFormulaSpace :=
  bbTraceMax_mono bbDistinctSpace List.length bbDistinctSpace_le_length _

/-- `totalSymbolSpace ≤ rawTotalSymbolSpace` for `EFBlackboardDeriv`. -/
theorem EFBlackboardDeriv.totalSymbolSpace_le_raw {hyps : List PForm} {goal : PForm}
    (π : EFBlackboardDeriv hyps goal) :
    π.totalSymbolSpace ≤ π.rawTotalSymbolSpace :=
  bbTraceMax_mono (bbTotalSymSpace PForm.formSize) (bbRawTotalSymSpace PForm.formSize)
    (bbTotalSymSpace_le_raw PForm.formSize) _

/-- `formulaSpace ≤ totalSymbolSpace` for `EFBlackboardDeriv`. -/
theorem EFBlackboardDeriv.formulaSpace_le_totalSymbolSpace {hyps : List PForm} {goal : PForm}
    (π : EFBlackboardDeriv hyps goal) :
    π.formulaSpace ≤ π.totalSymbolSpace :=
  bbTraceMax_mono bbDistinctSpace (bbTotalSymSpace PForm.formSize)
    (bbDistinctSpace_le_totalSymSpace PForm.formSize PForm.formSize_pos) _

/-- Valid `EFBBStep` sequences induce acyclic `pefExtValid` extension definitions. -/
theorem efBBExtDefs_valid (hyps : List PForm) :
    ∀ (st : List PForm × Nat) (ss : List EFBBStep),
      efBBValid hyps st ss = true → pefExtValid st.2 (efBBExtDefs ss)
  | _, [], _ => trivial
  | st, s :: ss, hv => by
      simp only [efBBValid, Bool.and_eq_true] at hv
      have ih := efBBExtDefs_valid hyps (s.nextState st) ss hv.2
      cases s with
      | ext D =>
          dsimp only [EFBBStep.isValid, decide_eq_true_eq] at hv
          exact ⟨of_decide_eq_true hv.1, ih⟩
      | hyp _ | axK _ _ | axS _ _ _ | axDN _ | axAndI _ _ | axAndEL _ _ | axAndER _ _
      | mp _ _ _ | erase _ => exact ih

private theorem efBBStep_sound {hyps : List PForm} {st : List PForm × Nat} {s : EFBBStep}
    (hs : s.isValid hyps st = true) {ρ : Nat → Bool}
    (hhyps : ∀ h ∈ hyps, h.eval ρ = true)
    (hext : ∀ D, s = .ext D → ((PForm.var st.2).iff D).eval ρ = true)
    (hcfg : ∀ φ ∈ st.1, φ.eval ρ = true) :
    ∀ φ ∈ (s.nextState st).1, φ.eval ρ = true := by
  intro φ hφ
  cases s with
  | hyp ψ =>
      rcases List.mem_append.mp hφ with h1 | h2
      · exact hcfg φ h1
      · obtain rfl := List.mem_singleton.mp h2
        exact hhyps φ (of_decide_eq_true hs)
  | ext D =>
      rcases List.mem_append.mp hφ with h1 | h2
      · exact hcfg φ h1
      · obtain rfl := List.mem_singleton.mp h2
        exact hext D rfl
  | axK A B =>
      rcases List.mem_append.mp hφ with h1 | h2
      · exact hcfg φ h1
      · obtain rfl := List.mem_singleton.mp h2
        dsimp only [EFBBStep.outFormula, PForm.eval]
        cases A.eval ρ <;> cases B.eval ρ <;> rfl
  | axS A B C =>
      rcases List.mem_append.mp hφ with h1 | h2
      · exact hcfg φ h1
      · obtain rfl := List.mem_singleton.mp h2
        dsimp only [EFBBStep.outFormula, PForm.eval]
        cases A.eval ρ <;> cases B.eval ρ <;> cases C.eval ρ <;> rfl
  | axDN A =>
      rcases List.mem_append.mp hφ with h1 | h2
      · exact hcfg φ h1
      · obtain rfl := List.mem_singleton.mp h2
        dsimp only [EFBBStep.outFormula, PForm.neg, PForm.eval]
        cases A.eval ρ <;> rfl
  | axAndI A B =>
      rcases List.mem_append.mp hφ with h1 | h2
      · exact hcfg φ h1
      · obtain rfl := List.mem_singleton.mp h2
        dsimp only [EFBBStep.outFormula, PForm.eval]
        rw [PForm.eval_and]
        cases A.eval ρ <;> cases B.eval ρ <;> rfl
  | axAndEL A B =>
      rcases List.mem_append.mp hφ with h1 | h2
      · exact hcfg φ h1
      · obtain rfl := List.mem_singleton.mp h2
        dsimp only [EFBBStep.outFormula, PForm.eval]
        rw [PForm.eval_and]
        cases A.eval ρ <;> cases B.eval ρ <;> rfl
  | axAndER A B =>
      rcases List.mem_append.mp hφ with h1 | h2
      · exact hcfg φ h1
      · obtain rfl := List.mem_singleton.mp h2
        dsimp only [EFBBStep.outFormula, PForm.eval]
        rw [PForm.eval_and]
        cases A.eval ρ <;> cases B.eval ρ <;> rfl
  | mp i j concl =>
      rcases List.mem_append.mp hφ with h1 | h2
      · exact hcfg φ h1
      · obtain rfl := List.mem_singleton.mp h2
        dsimp only [EFBBStep.isValid] at hs
        split at hs
        · rename_i ant c ant' hi hj
          simp only [decide_eq_true_eq] at hs
          obtain ⟨rfl, rfl⟩ := hs
          have hf := hcfg (.imp ant c) (List.mem_of_getElem? hi)
          dsimp only [PForm.eval] at hf
          rw [hcfg ant (List.mem_of_getElem? hj)] at hf
          simpa [EFBBStep.outFormula] using hf
        · simp at hs
  | erase keep =>
      simp only [EFBBStep.isValid, Bool.and_eq_true, List.all_eq_true,
        decide_eq_true_eq] at hs
      exact hcfg φ (mem_map_getD_of_lt hs.2 hφ)

/-- **Unconditional Choice-Free Soundness of `EFBlackboardDeriv` (`[propext, Quot.sound]`):**
any valuation satisfying `hyps` satisfies `goal`. -/
theorem efBlackboard_sound {hyps : List PForm} {goal : PForm}
    (π : EFBlackboardDeriv hyps goal) (ρ : Nat → Bool)
    (hhyps : ∀ h ∈ hyps, h.eval ρ = true) :
    goal.eval ρ = true := by
  let defs := efBBExtDefs π.steps
  have hextVal : pefExtValid π.base defs := efBBExtDefs_valid hyps ([], π.base) π.steps π.valid
  let ρ' := pefExtEval π.base defs ρ
  have hhyps' : ∀ h ∈ hyps, h.eval ρ' = true := by
    intro h hh
    have hc := PForm.eval_congr_occurs h fun v hv =>
      pefExtEval_lt π.base defs ρ
        (Nat.lt_of_lt_of_le (PForm.lt_maxVarSucc_of_occursIn hv) (π.hyps_lt h hh))
    rw [hc]
    exact hhyps h hh
  have hsatExt : ∀ h ∈ pefExtHyps π.base defs, h.eval ρ' = true :=
    pefExtEval_satisfies π.base defs ρ hextVal
  have hrun : ∀ (st : List PForm × Nat) (ss : List EFBBStep),
      efBBValid hyps st ss = true →
      (∀ k (hk : k < (efBBExtDefs ss).length),
        ((PForm.var (st.2 + k)).iff ((efBBExtDefs ss).getD k .bot)).eval ρ' = true) →
      (∀ φ ∈ st.1, φ.eval ρ' = true) →
      ∀ φ ∈ (efBBRunState st ss).1, φ.eval ρ' = true := by
    intro st ss
    induction ss generalizing st with
    | nil => intro _ _ hcfg φ hφ; exact hcfg φ hφ
    | cons s ss ih =>
        intro hv hdefs hcfg φ hφ
        simp only [efBBValid, Bool.and_eq_true] at hv
        apply ih (s.nextState st) hv.2
        · intro k hk
          cases s with
          | ext D =>
              have hk' : k + 1 < (D :: efBBExtDefs ss).length := Nat.succ_lt_succ hk
              have h1 := hdefs (k + 1) hk'
              simpa [EFBBStep.nextState, efBBExtDefs, Nat.add_assoc, Nat.add_comm 1 k] using h1
          | hyp _ | axK _ _ | axS _ _ _ | axDN _ | axAndI _ _ | axAndEL _ _ | axAndER _ _
          | mp _ _ _ | erase _ => exact hdefs k (by simpa [efBBExtDefs] using hk)
        · apply efBBStep_sound hv.1 hhyps' _ hcfg
          intro D hsEq
          subst hsEq
          have h0 := hdefs 0 (by simp [efBBExtDefs])
          simpa [efBBExtDefs] using h0
        · exact hφ
  have hdefsAll : ∀ k (hk : k < defs.length),
      ((PForm.var (π.base + k)).iff (defs.getD k .bot)).eval ρ' = true := by
    intro k hk
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    exact hsatExt _ (mem_pefExtHyps_getElem π.base defs k hk)
  have hgoal' := hrun ([], π.base) π.steps π.valid hdefsAll (fun _ h => by cases h) goal π.derives_goal
  have hc : goal.eval ρ' = goal.eval ρ :=
    PForm.eval_congr_occurs goal fun v hv =>
      pefExtEval_lt π.base defs ρ
        (Nat.lt_of_lt_of_le (PForm.lt_maxVarSucc_of_occursIn hv) π.goal_lt)
  rwa [← hc]

/-- **Choice-Free CNF Refutation Soundness of `EFBlackboardDeriv`:**
deriving `.bot` from `cnf.map clauseToPForm` certifies `cnf.Unsatisfiable`. -/
theorem efBlackboard_cnf_sound {n : Nat} {cnf : CNF n}
    (π : EFBlackboardDeriv (cnf.map clauseToPForm) .bot) :
    cnf.Unsatisfiable := by
  intro a
  cases ha : cnf.eval a with
  | false => rfl
  | true =>
      exfalso
      let ρ : Nat → Bool := fun i => if h : i < n then a ⟨i, h⟩ else false
      have hhyps : ∀ h ∈ cnf.map clauseToPForm, h.eval ρ = true := by
        intro h hh
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hh
        rw [show (clauseToPForm c).eval ρ = c.eval a from eval_clauseToPForm a c]
        exact (CNF.eval_eq_true_iff cnf a).mp ha c hc
      have hbot := efBlackboard_sound π ρ hhyps
      cases hbot

private def gfFormula (s : GenFregeStep pformLang) : PForm :=
  s.formula stdPFormRules

private def gfRunP (prev : List PForm) (ss : List (GenFregeStep pformLang)) : List PForm :=
  genFregeRun stdPFormRules prev ss

private theorem gfRunP_cons (prev : List PForm) (s : GenFregeStep pformLang)
    (ss : List (GenFregeStep pformLang)) :
    gfRunP prev (s :: ss) = gfRunP (prev ++ [gfFormula s]) ss := rfl

private theorem gfRunP_length (prev : List PForm) (ss : List (GenFregeStep pformLang)) :
    (gfRunP prev ss).length = prev.length + ss.length := by
  dsimp only [gfRunP]
  exact genFregeRun_length stdPFormRules prev ss

private def gfStepsValidP (pHyps hyps : List PForm) (prev : List PForm)
    (ss : List (GenFregeStep pformLang)) : Bool :=
  genFregeStepsValid (pHyps ++ hyps) stdPFormRules prev ss

private theorem gfStepsValidP_cons (pHyps hyps prev : List PForm) (s : GenFregeStep pformLang)
    (ss : List (GenFregeStep pformLang)) :
    gfStepsValidP pHyps hyps prev (s :: ss) =
      (s.isValid (pHyps ++ hyps) stdPFormRules prev &&
        gfStepsValidP pHyps hyps (prev ++ [gfFormula s]) ss) := rfl

private def efRule0ToBBStep (idx : Nat) (σ : Nat → PForm) : EFBBStep :=
  if idx = 0 then .axK (σ 0) (σ 1)
  else if idx = 1 then .axS (σ 0) (σ 1) (σ 2)
  else .axDN (σ 0)

private theorem efRule0ToBBStep_next (idx : Nat) (hidx : idx < 3) (premIdxs : List Nat)
    (σ : Nat → pformLang.Form) (cfg : List PForm) (nv : Nat) :
    (efRule0ToBBStep idx σ).nextState (cfg, nv) =
      (cfg ++ [gfFormula (.rule (L := pformLang) idx premIdxs σ)], nv) := by
  have hi : idx = 0 ∨ idx = 1 ∨ idx = 2 := by omega
  rcases hi with rfl | rfl | rfl
  · simp [efRule0ToBBStep, EFBBStep.nextState, EFBBStep.outFormula, gfFormula,
      GenFregeStep.formula, stdPFormRules, pformLang, PForm.subst]
  · simp [efRule0ToBBStep, EFBBStep.nextState, EFBBStep.outFormula, gfFormula,
      GenFregeStep.formula, stdPFormRules, pformLang, PForm.subst]
  · simp [efRule0ToBBStep, EFBBStep.nextState, EFBBStep.outFormula, gfFormula,
      GenFregeStep.formula, stdPFormRules, pformLang, PForm.subst, PForm.neg]

private theorem efRule0ToBBStep_valid (hyps : List PForm) (idx : Nat) (σ : Nat → PForm)
    (st : List PForm × Nat) :
    (efRule0ToBBStep idx σ).isValid hyps st = true := by
  dsimp only [efRule0ToBBStep]
  split
  · rfl
  · split <;> rfl

private theorem gfRule3_isValid_spec (hyps : List PForm) (prev : List PForm)
    (premIdxs : List Nat) (σ : Nat → pformLang.Form)
    (hs : (GenFregeStep.rule (L := pformLang) 3 premIdxs σ).isValid hyps stdPFormRules prev = true) :
    premIdxs.length = 2 ∧
    premIdxs.getD 0 0 < prev.length ∧
    prev.getD (premIdxs.getD 0 0) .bot = (σ 0 : PForm).imp (σ 1) ∧
    premIdxs.getD 1 0 < prev.length ∧
    prev.getD (premIdxs.getD 1 0) .bot = (σ 0 : PForm) := by
  dsimp only [GenFregeStep.isValid] at hs
  have h3lt : (3 : Nat) < stdPFormRules.length := by decide
  simp only [h3lt, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq] at hs
  rcases hs with ⟨hlen, hall⟩
  change premIdxs.length = 2 at hlen
  cases premIdxs with
  | nil => cases hlen
  | cons p0 rest =>
      cases rest with
      | nil => cases hlen
      | cons p1 rest2 =>
          cases rest2 with
          | cons _ _ => cases hlen
          | nil =>
              simp only [stdPFormRules, List.getElem_cons_succ, List.getElem_cons_zero,
                List.zip, List.zipWith, List.all_cons, List.all_nil, Bool.and_true,
                Bool.and_eq_true, decide_eq_true_eq] at hall
              exact ⟨rfl, hall.1.1, by simpa [pformLang, PForm.subst] using hall.1.2,
                hall.2.1, by simpa [pformLang, PForm.subst] using hall.2.2⟩

private def pefReplayInv (cfg prev : List PForm) (idxMap : List Nat) : Prop :=
  idxMap.length = prev.length ∧
  ∀ k : Nat, k < prev.length →
    idxMap.getD k 0 < cfg.length ∧
    cfg.getD (idxMap.getD k 0) .bot = prev.getD k .bot

private structure PEFReplayOut (hyps : List PForm) (cfg : List PForm) (nv : Nat)
    (prev : List PForm) (ss : List (GenFregeStep pformLang)) where
  steps : List EFBBStep
  valid : efBBValid hyps (cfg, nv) steps = true
  lenLe : steps.length ≤ ss.length
  sndEq : (efBBRunState (cfg, nv) steps).2 = nv
  outMap : List Nat
  inv : pefReplayInv (efBBRunState (cfg, nv) steps).1 (gfRunP prev ss) outMap
  traceBound : ∀ m ∈ efBBTrace (cfg, nv) steps,
    m.length ≤ cfg.length + ss.length ∧
    bbRawTotalSymSpace PForm.formSize m ≤
      bbRawTotalSymSpace PForm.formSize cfg + ((ss.map gfFormula).map PForm.formSize).sum

private theorem pefReplayInv_append {cfg prev : List PForm} {idxMap : List Nat}
    (hinv : pefReplayInv cfg prev idxMap) (φ : PForm) :
    pefReplayInv (cfg ++ [φ]) (prev ++ [φ]) (idxMap ++ [cfg.length]) := by
  refine ⟨by simp [hinv.1], fun k hk => ?_⟩
  rw [List.length_append, List.length_singleton] at hk
  by_cases hlt : k < prev.length
  · have hstep := hinv.2 k hlt
    have hkMap : k < idxMap.length := hinv.1.symm ▸ hlt
    rw [bbGetD_append_left idxMap [cfg.length] hkMap 0]
    refine ⟨Nat.lt_of_lt_of_le hstep.1 (by simp), ?_⟩
    rw [bbGetD_append_left cfg [φ] hstep.1 .bot,
      bbGetD_append_left prev [φ] hlt .bot, hstep.2]
  · have hkeq : k = prev.length := by omega
    subst hkeq
    have hidxEq : (idxMap ++ [cfg.length]).getD prev.length 0 = cfg.length := by
      rw [← hinv.1]
      exact bb_list_getD_append_self_nil idxMap cfg.length 0
    rw [hidxEq]
    refine ⟨by simp, ?_⟩
    rw [bb_list_getD_append_self_nil cfg φ .bot, bb_list_getD_append_self_nil prev φ .bot]

private theorem pefReplayInv_reuse {cfg prev : List PForm} {idxMap : List Nat}
    (hinv : pefReplayInv cfg prev idxMap) (j : Nat) (φ : PForm)
    (hj : j < cfg.length) (heq : cfg.getD j .bot = φ) :
    pefReplayInv cfg (prev ++ [φ]) (idxMap ++ [j]) := by
  refine ⟨by simp [hinv.1], fun k hk => ?_⟩
  rw [List.length_append, List.length_singleton] at hk
  by_cases hlt : k < prev.length
  · have hstep := hinv.2 k hlt
    have hkMap : k < idxMap.length := hinv.1.symm ▸ hlt
    rw [bbGetD_append_left idxMap [j] hkMap 0]
    exact ⟨hstep.1, by rw [bbGetD_append_left prev [φ] hlt .bot, hstep.2]⟩
  · have hkeq : k = prev.length := by omega
    subst hkeq
    have hidxEq : (idxMap ++ [j]).getD prev.length 0 = j := by
      rw [← hinv.1]
      exact bb_list_getD_append_self_nil idxMap j 0
    rw [hidxEq]
    exact ⟨hj, by rw [heq, bb_list_getD_append_self_nil prev φ .bot]⟩

private def pefReplayAux (pHyps hyps : List PForm) :
    ∀ (ss : List (GenFregeStep pformLang)) (cfg : List PForm) (nv : Nat)
      (prev : List PForm) (idxMap : List Nat),
      (∀ x ∈ pHyps, x ∈ cfg) →
      pefReplayInv cfg prev idxMap →
      gfStepsValidP pHyps hyps prev ss = true →
      PEFReplayOut hyps cfg nv prev ss
  | [], cfg, nv, prev, idxMap, _, hinv, _ =>
      { steps := []
        valid := rfl
        lenLe := le_refl 0
        sndEq := rfl
        outMap := idxMap
        inv := by simpa [efBBRunState, gfRunP, genFregeRun] using hinv
        traceBound := fun m hm => by
          simp only [efBBTrace, List.mem_singleton] at hm
          subst hm
          simp }
  | s :: ss, cfg, nv, prev, idxMap, hpSub, hinv, hval =>
      let hparts : s.isValid (pHyps ++ hyps) stdPFormRules prev = true ∧
          gfStepsValidP pHyps hyps (prev ++ [gfFormula s]) ss = true :=
        Bool.and_eq_true _ _ |>.mp (by simpa only [gfStepsValidP_cons] using hval)
      let hs := hparts.1
      let hrest := hparts.2
      match hstep : s with
      | .hyp φ =>
          let φp : PForm := φ
          have hgf : gfFormula s = φp := by rw [hstep]; rfl
          if hmem : φp ∈ hyps then
            let sBB : EFBBStep := .hyp φp
            let cfg' := cfg ++ [φp]
            let prev' := prev ++ [φp]
            let hpSub' : ∀ x ∈ pHyps, x ∈ cfg' := fun x hx =>
              List.mem_append_left [φp] (hpSub x hx)
            let hinv' := pefReplayInv_append hinv φp
            have hrest' : gfStepsValidP pHyps hyps prev' ss = true := by
              rw [hgf] at hrest; exact hrest
            let tail := pefReplayAux pHyps hyps ss cfg' nv prev' (idxMap ++ [cfg.length])
              hpSub' hinv' hrest'
            have hnext : sBB.nextState (cfg, nv) = (cfg', nv) := rfl
            { steps := sBB :: tail.steps
              valid := by
                simp only [efBBValid, Bool.and_eq_true, sBB, EFBBStep.isValid, decide_eq_true hmem,
                  EFBBStep.nextState, EFBBStep.outFormula, true_and]
                exact tail.valid
              lenLe := Nat.succ_le_succ tail.lenLe
              sndEq := by simpa [efBBRunState, hnext] using tail.sndEq
              outMap := tail.outMap
              inv := by
                change pefReplayInv (efBBRunState (cfg', nv) tail.steps).1
                  (gfRunP (prev ++ [φp]) ss) tail.outMap
                exact tail.inv
              traceBound := fun m hm => by
                simp only [efBBTrace, List.mem_cons] at hm
                rcases hm with rfl | htail
                · exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
                · rw [hnext] at htail
                  have ht := tail.traceBound m htail
                  dsimp only [cfg'] at ht
                  simp only [List.length_append, List.length_singleton, bbRawTotalSymSpace,
                    List.map_append, List.map_singleton, List.sum_append, List.sum_singleton] at ht
                  have hgf' : gfFormula (.hyp φ) = φp := rfl
                  simp only [List.length_cons, List.map_cons, List.sum_cons, bbRawTotalSymSpace, hgf']
                  exact ⟨by omega, by omega⟩ }
          else
            let hφ_p : φp ∈ pHyps := by
              have hs' : (GenFregeStep.hyp (L := pformLang) φ).isValid (pHyps ++ hyps)
                  stdPFormRules prev = true := hstep ▸ hs
              have hm : φp ∈ pHyps ++ hyps := of_decide_eq_true hs'
              rcases List.mem_append.mp hm with h1 | h2
              · exact h1
              · exact absurd h2 hmem
            let hφ_cfg : φp ∈ cfg := hpSub φp hφ_p
            let found := findElemIdx φp cfg hφ_cfg
            let hinv' := pefReplayInv_reuse hinv found.1 φp found.2.1 (by
              rw [List.getD_eq_getElem?_getD, found.2.2]; rfl)
            have hrest' : gfStepsValidP pHyps hyps (prev ++ [φp]) ss = true := by
              rw [hgf] at hrest; exact hrest
            let tail := pefReplayAux pHyps hyps ss cfg nv (prev ++ [φp])
              (idxMap ++ [found.1]) hpSub hinv' hrest'
            { steps := tail.steps
              valid := tail.valid
              lenLe := Nat.le_trans tail.lenLe (Nat.le_succ _)
              sndEq := tail.sndEq
              outMap := tail.outMap
              inv := by
                change pefReplayInv (efBBRunState (cfg, nv) tail.steps).1
                  (gfRunP (prev ++ [φp]) ss) tail.outMap
                exact tail.inv
              traceBound := fun m hm => by
                have ht := tail.traceBound m hm
                have hgf' : gfFormula (.hyp φ) = φp := rfl
                simp only [List.length_cons, List.map_cons, List.sum_cons, hgf'] at ⊢
                refine ⟨by omega, Nat.le_trans ht.2 ?_⟩
                rw [← Nat.add_assoc]
                exact Nat.add_le_add_right (Nat.le_add_right _ _) _ }
      | .rule idx premIdxs σ =>
          let hs' : (GenFregeStep.rule (L := pformLang) idx premIdxs σ).isValid
              (pHyps ++ hyps) stdPFormRules prev = true := hstep ▸ hs
          if h3 : idx < 3 then
            let sBB := efRule0ToBBStep idx σ
            let concl : PForm := gfFormula (.rule (L := pformLang) idx premIdxs σ)
            have hgf : gfFormula s = concl := by rw [hstep]
            have hnext : sBB.nextState (cfg, nv) = (cfg ++ [concl], nv) :=
              efRule0ToBBStep_next idx h3 premIdxs σ cfg nv
            let hpSub' : ∀ x ∈ pHyps, x ∈ cfg ++ [concl] := fun x hx =>
              List.mem_append_left [concl] (hpSub x hx)
            let hinv' := pefReplayInv_append hinv concl
            have hrest' : gfStepsValidP pHyps hyps (prev ++ [concl]) ss = true := by
              rw [hgf] at hrest; exact hrest
            let tail := pefReplayAux pHyps hyps ss (cfg ++ [concl]) nv (prev ++ [concl])
              (idxMap ++ [cfg.length]) hpSub' hinv' hrest'
            { steps := sBB :: tail.steps
              valid := by
                simp only [efBBValid, Bool.and_eq_true]
                exact ⟨efRule0ToBBStep_valid hyps idx σ (cfg, nv), by rw [hnext]; exact tail.valid⟩
              lenLe := Nat.succ_le_succ tail.lenLe
              sndEq := by simpa [efBBRunState, hnext] using tail.sndEq
              outMap := tail.outMap
              inv := by
                rw [efBBRunState, hnext, gfRunP_cons]
                change pefReplayInv (efBBRunState (cfg ++ [concl], nv) tail.steps).1
                  (gfRunP (prev ++ [concl]) ss) tail.outMap
                exact tail.inv
              traceBound := fun m hm => by
                simp only [efBBTrace, List.mem_cons] at hm
                rcases hm with rfl | htail
                · exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
                · rw [hnext] at htail
                  have ht := tail.traceBound m htail
                  simp only [List.length_append, List.length_singleton, bbRawTotalSymSpace,
                    List.map_append, List.map_singleton, List.sum_append, List.sum_singleton] at ht
                  have hgf' : gfFormula (.rule (L := pformLang) idx premIdxs σ) = concl := rfl
                  simp only [List.length_cons, List.map_cons, List.sum_cons, bbRawTotalSymSpace, hgf']
                  exact ⟨by omega, by omega⟩ }
          else
            have hidx : idx < stdPFormRules.length := by
              dsimp only [GenFregeStep.isValid] at hs'
              by_cases hlt : idx < stdPFormRules.length
              · exact hlt
              · simp only [hlt, ↓reduceDIte] at hs'; cases hs'
            have hidx3 : idx = 3 := by
              have h4 : idx < 4 := by simpa [stdPFormRules] using hidx
              omega
            have hpremInfo : premIdxs.length = 2 ∧
                premIdxs.getD 0 0 < prev.length ∧
                prev.getD (premIdxs.getD 0 0) .bot = (σ 0 : PForm).imp (σ 1) ∧
                premIdxs.getD 1 0 < prev.length ∧
                prev.getD (premIdxs.getD 1 0) .bot = (σ 0 : PForm) := by
              subst hidx3
              exact gfRule3_isValid_spec (pHyps ++ hyps) prev premIdxs σ hs'
            let p0 := premIdxs.getD 0 0
            let p1 := premIdxs.getD 1 0
            let m0 := hinv.2 p0 hpremInfo.2.1
            let m1 := hinv.2 p1 hpremInfo.2.2.2.1
            let i0 := idxMap.getD p0 0
            let i1 := idxMap.getD p1 0
            let concl : PForm := gfFormula (.rule (L := pformLang) idx premIdxs σ)
            have hgf : gfFormula s = concl := by rw [hstep]
            have hconcl : concl = σ 1 := by
              subst hidx3
              simp only [concl, gfFormula, GenFregeStep.formula, stdPFormRules,
                List.getElem_cons_succ, List.getElem_cons_zero, pformLang, PForm.subst]
              rfl
            let sBB : EFBBStep := .mp i0 i1 concl
            have hsBBVal : sBB.isValid hyps (cfg, nv) = true := by
              dsimp only [sBB, EFBBStep.isValid]
              have hci0 : cfg[i0]? = some ((σ 0 : PForm).imp (σ 1)) := by
                rw [List.getElem?_eq_getElem m0.1]
                congr 1
                rw [← bbGetD_eq_getElem cfg m0.1 .bot, m0.2, hpremInfo.2.2.1]
              have hci1 : cfg[i1]? = some (σ 0 : PForm) := by
                rw [List.getElem?_eq_getElem m1.1]
                congr 1
                rw [← bbGetD_eq_getElem cfg m1.1 .bot, m1.2, hpremInfo.2.2.2.2]
              rw [hci0, hci1]
              simp only [decide_eq_true_eq]
              exact ⟨rfl, hconcl.symm⟩
            have hnext : sBB.nextState (cfg, nv) = (cfg ++ [concl], nv) := rfl
            let hpSub' : ∀ x ∈ pHyps, x ∈ cfg ++ [concl] := fun x hx =>
              List.mem_append_left [concl] (hpSub x hx)
            let hinv' := pefReplayInv_append hinv concl
            have hrest' : gfStepsValidP pHyps hyps (prev ++ [concl]) ss = true := by
              rw [hgf] at hrest; exact hrest
            let tail := pefReplayAux pHyps hyps ss (cfg ++ [concl]) nv (prev ++ [concl])
              (idxMap ++ [cfg.length]) hpSub' hinv' hrest'
            { steps := sBB :: tail.steps
              valid := by
                simp only [efBBValid, Bool.and_eq_true, hsBBVal, hnext, true_and]
                exact tail.valid
              lenLe := Nat.succ_le_succ tail.lenLe
              sndEq := by simpa [efBBRunState, hnext] using tail.sndEq
              outMap := tail.outMap
              inv := by
                rw [efBBRunState, hnext, gfRunP_cons]
                change pefReplayInv (efBBRunState (cfg ++ [concl], nv) tail.steps).1
                  (gfRunP (prev ++ [concl]) ss) tail.outMap
                exact tail.inv
              traceBound := fun m hm => by
                simp only [efBBTrace, List.mem_cons] at hm
                rcases hm with rfl | htail
                · exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
                · rw [hnext] at htail
                  have ht := tail.traceBound m htail
                  simp only [List.length_append, List.length_singleton, bbRawTotalSymSpace,
                    List.map_append, List.map_singleton, List.sum_append, List.sum_singleton] at ht
                  have hgf' : gfFormula (.rule (L := pformLang) idx premIdxs σ) = concl := rfl
                  simp only [List.length_cons, List.map_cons, List.sum_cons, bbRawTotalSymSpace, hgf']
                  exact ⟨by omega, by omega⟩ }

/-- Simulate any `PEFDeriv hyps goal` into `EFBlackboardDeriv hyps goal` (zero erasures)
with `stepTime ≤ π.defs.length + π.proof.proofLines`, `formulaSpace ≤ π.defs.length + π.proof.proofLines`,
and `totalSymbolSpace ≤ π.proofSize`. -/
def pefDerivToEFBlackboard {hyps : List PForm} {goal : PForm} (π : PEFDeriv hyps goal) :
    { b : EFBlackboardDeriv hyps goal //
      b.stepTime ≤ π.defs.length + π.proof.proofLines ∧
      b.formulaSpace ≤ π.defs.length + π.proof.proofLines ∧
      b.totalSymbolSpace ≤ π.proofSize } := by
  let extSteps : List EFBBStep := π.defs.map EFBBStep.ext
  have hextRun : ∀ (base : Nat) (ds : List PForm) (cfg : List PForm),
      efBBRunState (cfg, base) (ds.map EFBBStep.ext) =
        (cfg ++ pefExtHyps base ds, base + ds.length) := by
    intro base ds
    induction ds generalizing base with
    | nil => intro cfg; simp [efBBRunState, pefExtHyps]
    | cons d ds ih =>
        intro cfg
        simp only [List.map_cons, efBBRunState, EFBBStep.nextState, pefExtHyps, List.length_cons]
        rw [ih (base + 1) (cfg ++ [(PForm.var base).iff d])]
        simp only [List.append_assoc, List.singleton_append]
        exact Prod.ext rfl (by omega)
  have hextVal : ∀ (base : Nat) (ds : List PForm) (cfg : List PForm),
      pefExtValid base ds → efBBValid hyps (cfg, base) (ds.map EFBBStep.ext) = true := by
    intro base ds
    induction ds generalizing base with
    | nil => intro _ _; rfl
    | cons d ds ih =>
        intro cfg hvd; rcases hvd with ⟨hd, hds⟩
        simp only [List.map_cons, efBBValid, EFBBStep.isValid, decide_eq_true_eq,
          EFBBStep.nextState, Bool.and_eq_true]
        exact ⟨hd, ih (base + 1) _ hds⟩
  have hextTrace : ∀ (base : Nat) (ds : List PForm) (cfg m : List PForm),
      m ∈ efBBTrace (cfg, base) (ds.map EFBBStep.ext) → m.length ≤ cfg.length + ds.length ∧
        bbRawTotalSymSpace PForm.formSize m ≤
          bbRawTotalSymSpace PForm.formSize cfg + PForm.listFormSize (pefExtHyps base ds) := by
    intro base ds
    induction ds generalizing base with
    | nil =>
        intro cfg m hm; simp only [List.map_nil, efBBTrace, List.mem_singleton] at hm
        subst hm; simp [pefExtHyps, PForm.listFormSize]
    | cons d ds ih =>
        intro cfg m hm; simp only [List.map_cons, efBBTrace, List.mem_cons] at hm
        rcases hm with rfl | htail
        · exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
        · have ht := ih (base + 1) (cfg ++ [(PForm.var base).iff d]) m htail
          have hsz := ht.2; dsimp only [PForm.listFormSize] at hsz
          simp only [bbRawTotalSymSpace, List.map_append, List.map_singleton,
            List.sum_append, List.sum_singleton] at hsz
          simp only [List.length_append, List.length_singleton] at ht
          dsimp only [pefExtHyps, PForm.listFormSize]
          simp only [List.length_cons, List.map_cons, List.sum_cons, bbRawTotalSymSpace]
          exact ⟨by omega, by omega⟩
  let pHyps := pefExtHyps π.base π.defs
  have hst1 : efBBRunState ([], π.base) extSteps = (pHyps, π.base + π.defs.length) := by
    simpa [extSteps, pHyps] using hextRun π.base π.defs []
  have hval1 : efBBValid hyps ([], π.base) extSteps = true :=
    hextVal π.base π.defs [] π.extValid
  let rep := pefReplayAux pHyps hyps π.proof.steps pHyps (π.base + π.defs.length) [] []
    (fun _ h => h) ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩ π.proof.valid
  let allSteps := extSteps ++ rep.steps
  have hvalAll : efBBValid hyps ([], π.base) allSteps = true := by
    rw [efBBValid_append, hval1, hst1, Bool.true_and]
    exact rep.valid
  have hlastIdx : π.proof.steps.length - 1 < (gfRunP [] π.proof.steps).length := by
    rw [gfRunP_length, List.length_nil, Nat.zero_add]
    exact Nat.sub_lt (list_length_pos_of_ne_nil π.proof.nonempty) Nat.one_pos
  have hrunAll : efBBRun [] π.base allSteps =
      (efBBRunState (pHyps, π.base + π.defs.length) rep.steps).1 := by
    dsimp only [efBBRun, allSteps]
    rw [efBBRunState_append, hst1]
  have hder : goal ∈ efBBRun [] π.base allSteps := by
    rw [hrunAll]
    have hpk := rep.inv.2 (π.proof.steps.length - 1) hlastIdx
    have hmem : (efBBRunState (pHyps, π.base + π.defs.length) rep.steps).1.getD
        (rep.outMap.getD (π.proof.steps.length - 1) 0) .bot ∈
        (efBBRunState (pHyps, π.base + π.defs.length) rep.steps).1 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpk.1, Option.getD_some]
      exact List.getElem_mem hpk.1
    have hlast : (gfRunP [] π.proof.steps).getD (π.proof.steps.length - 1) .bot = goal :=
      π.proof.last_eq
    rw [hpk.2, hlast] at hmem
    exact hmem
  let b : EFBlackboardDeriv hyps goal :=
    { base := π.base
      hyps_lt := π.hyps_lt
      goal_lt := π.goal_lt
      steps := allSteps
      valid := hvalAll
      derives_goal := hder }
  have hslot : b.slotFormulaSpace ≤ π.defs.length + π.proof.proofLines := by
    apply bbTraceMax_le
    intro m hm
    rcases mem_efBBTrace_append ([], π.base) extSteps rep.steps hm with hL | hR
    · have h1 := (hextTrace π.base π.defs [] m hL).1
      simp only [List.length_nil, Nat.zero_add] at h1
      exact Nat.le_trans h1 (Nat.le_add_right _ _)
    · rw [hst1] at hR
      have h2 := (rep.traceBound m hR).1
      simpa [pHyps, pefExtHyps_length, GenFregeDeriv.proofLines] using h2
  have hsym : b.rawTotalSymbolSpace ≤ π.proofSize := by
    apply bbTraceMax_le
    intro m hm
    rcases mem_efBBTrace_append ([], π.base) extSteps rep.steps hm with hL | hR
    · have h1 := (hextTrace π.base π.defs [] m hL).2
      simp only [bbRawTotalSymSpace, List.map_nil, List.sum_nil, Nat.zero_add] at h1
      exact Nat.le_trans h1 (Nat.le_add_right _ _)
    · rw [hst1] at hR
      have h2 := (rep.traceBound m hR).2
      have hpHypsSz : bbRawTotalSymSpace PForm.formSize pHyps =
          PForm.listFormSize (pefExtHyps π.base π.defs) := rfl
      have hrunSz : ((π.proof.steps.map gfFormula).map PForm.formSize).sum =
          π.proof.proofSize := by
        have aux : ∀ (ss : List (GenFregeStep pformLang)) (prev : List PForm),
            gfRunP prev ss = prev ++ ss.map gfFormula := by
          intro ss
          induction ss with
          | nil => intro prev; simp [gfRunP, genFregeRun]
          | cons s ss ih =>
              intro prev
              rw [gfRunP_cons, ih (prev ++ [gfFormula s]), List.map_cons,
                List.append_assoc, List.singleton_append]
        have hrunMap : gfRunP [] π.proof.steps = π.proof.steps.map gfFormula := by
          simpa using aux π.proof.steps []
        change ((π.proof.steps.map gfFormula).map PForm.formSize).sum =
          PForm.listFormSize (gfRunP [] π.proof.steps)
        rw [hrunMap]
        rfl
      rw [hpHypsSz, hrunSz] at h2
      exact Nat.le_trans h2 (le_refl _)
  refine ⟨b, ?_, Nat.le_trans b.formulaSpace_le_slot hslot,
    Nat.le_trans b.totalSymbolSpace_le_raw hsym⟩
  dsimp only [b, EFBlackboardDeriv.stepTime, allSteps, extSteps, GenFregeDeriv.proofLines]
  rw [List.length_append, List.length_map]
  exact Nat.add_le_add_left rep.lenLe _

private def efBBAndIntroDeriv :
    FDeriv [] ((PForm.var 0).imp ((PForm.var 1).imp ((PForm.var 0).and (PForm.var 1)))) :=
  let A := PForm.var 0; let B := PForm.var 1; let H := A.imp (B.imp PForm.bot)
  let Γ : List PForm := [H, B, A]
  let hH : FDeriv Γ H := .hyp Γ H List.mem_cons_self
  let hB : FDeriv Γ B := .hyp Γ B (List.mem_cons_of_mem _ List.mem_cons_self)
  let hA : FDeriv Γ A := .hyp Γ A (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  fDeriv_deduction_cons A (fDeriv_deduction_cons B (fDeriv_deduction_cons H (.mp (.mp hH hA) hB)))

private def efBBAndElimLDeriv :
    FDeriv [] (((PForm.var 0).and (PForm.var 1)).imp (PForm.var 0)) :=
  let A := PForm.var 0; let B := PForm.var 1
  let H := A.and B; let nA := A.neg
  let Γ : List PForm := [nA, H]
  let hH : FDeriv Γ H := .hyp Γ H (List.mem_cons_of_mem _ List.mem_cons_self)
  let hNA : FDeriv Γ nA := .hyp Γ nA List.mem_cons_self
  let d1 : FDeriv Γ (A.imp B.neg) := fDeriv_comp (fDeriv_efq Γ B.neg) hNA
  let dBot : FDeriv Γ PForm.bot := .mp hH d1
  fDeriv_deduction_cons H (.mp (.axDN [H] A) (fDeriv_deduction_cons nA dBot))

private def efBBAndElimRDeriv :
    FDeriv [] (((PForm.var 0).and (PForm.var 1)).imp (PForm.var 1)) :=
  let A := PForm.var 0; let B := PForm.var 1
  let H := A.and B; let nB := B.neg
  let Γ : List PForm := [nB, H]
  let hH : FDeriv Γ H := .hyp Γ H (List.mem_cons_of_mem _ List.mem_cons_self)
  let hNB : FDeriv Γ nB := .hyp Γ nB List.mem_cons_self
  let d1 : FDeriv Γ (A.imp B.neg) := .mp (.axK Γ B.neg A) hNB
  let dBot : FDeriv Γ PForm.bot := .mp hH d1
  fDeriv_deduction_cons H (.mp (.axDN [H] B) (fDeriv_deduction_cons nB dBot))

private def efBBSchemaMax : Nat := 120005

private theorem efBBAndIntro_le : efBBAndIntroDeriv.treeSize ≤ 120000 := by decide
private theorem efBBAndElimL_le : efBBAndElimLDeriv.treeSize ≤ 120000 := by decide
private theorem efBBAndElimR_le : efBBAndElimRDeriv.treeSize ≤ 120000 := by decide

private def fderivStepCount {Γ : List PForm} {φ : PForm} : FDeriv Γ φ → Nat
  | .hyp _ _ _ => 1
  | .axK _ _ _ => 1
  | .axS _ _ _ _ => 1
  | .axDN _ _ => 1
  | .mp d₁ d₂ => fderivStepCount d₁ + fderivStepCount d₂ + 1

private theorem fderivStepCount_le_treeSize {Γ : List PForm} :
    ∀ {φ : PForm} (d : FDeriv Γ φ), fderivStepCount d ≤ d.treeSize
  | _, .hyp _ φ _ => by simpa [fderivStepCount, FDeriv.treeSize] using PForm.formSize_pos φ
  | _, .axK _ A B => by
      simpa [fderivStepCount, FDeriv.treeSize] using PForm.formSize_pos (A.imp (B.imp A))
  | _, .axS _ A B C => by
      simpa [fderivStepCount, FDeriv.treeSize] using
        PForm.formSize_pos ((A.imp (B.imp C)).imp ((A.imp B).imp (A.imp C)))
  | _, .axDN _ A => by
      simp only [fderivStepCount, FDeriv.treeSize]
      exact PForm.formSize_pos _
  | φ, .mp d₁ d₂ => by
      have ih1 := fderivStepCount_le_treeSize d₁
      have ih2 := fderivStepCount_le_treeSize d₂
      have hpos := PForm.formSize_pos φ
      simp only [fderivStepCount, FDeriv.treeSize]
      omega

private theorem fderivStepCount_subst (σ : Nat → PForm) {Γ : List PForm} :
    ∀ {φ : PForm} (d : FDeriv Γ φ), fderivStepCount (d.subst σ) = fderivStepCount d
  | _, .hyp _ _ _ => rfl
  | _, .axK _ _ _ => rfl
  | _, .axS _ _ _ _ => rfl
  | _, .axDN _ _ => rfl
  | _, .mp d₁ d₂ => by
      change fderivStepCount (FDeriv.mp (d₁.subst σ) (d₂.subst σ)) = _
      dsimp only [fderivStepCount]
      erw [fderivStepCount_subst σ d₁, fderivStepCount_subst σ d₂]

private theorem efBBAndIntro_steps_le : fderivStepCount efBBAndIntroDeriv ≤ 120000 :=
  Nat.le_trans (fderivStepCount_le_treeSize _) efBBAndIntro_le
private theorem efBBAndElimL_steps_le : fderivStepCount efBBAndElimLDeriv ≤ 120000 :=
  Nat.le_trans (fderivStepCount_le_treeSize _) efBBAndElimL_le
private theorem efBBAndElimR_steps_le : fderivStepCount efBBAndElimRDeriv ≤ 120000 :=
  Nat.le_trans (fderivStepCount_le_treeSize _) efBBAndElimR_le

private theorem pfRun_append (prev : List PForm) (s₁ s₂ : List (GenFregeStep pformLang)) :
    gfRunP prev (s₁ ++ s₂) = gfRunP (gfRunP prev s₁) s₂ :=
  @genFregeRun_append pformLang stdPFormRules prev s₁ s₂

private theorem pfStepsValid_append (hyps prev : List PForm)
    (s₁ s₂ : List (GenFregeStep pformLang)) :
    genFregeStepsValid hyps stdPFormRules prev (s₁ ++ s₂) = true ↔
      genFregeStepsValid hyps stdPFormRules prev s₁ = true ∧
      genFregeStepsValid hyps stdPFormRules (gfRunP prev s₁) s₂ = true := by
  rw [@genFregeStepsValid_append pformLang hyps stdPFormRules prev s₁ s₂, Bool.and_eq_true]; rfl

private theorem pfRun_getD_prefix (prev : List PForm) (ss : List (GenFregeStep pformLang))
    (k : Nat) (hk : k < prev.length) :
    (gfRunP prev ss).getD k .bot = prev.getD k .bot :=
  @genFregeRun_getD_prefix pformLang stdPFormRules prev ss k hk

private theorem gfHyp_valid (hyps : List PForm) (φ : PForm) (h : φ ∈ hyps) (_prev : List PForm) :
    (GenFregeStep.hyp (L := pformLang) φ).isValid hyps stdPFormRules _prev = true := by
  change decide (φ ∈ hyps) = true
  exact decide_eq_true h

private theorem gfRule0_valid (hyps : List PForm) (idx : Nat) (hidx : idx < 3)
    (σ : Nat → PForm) (prev : List PForm) :
    (GenFregeStep.rule (L := pformLang) idx [] σ).isValid hyps stdPFormRules prev = true := by
  have hi : idx = 0 ∨ idx = 1 ∨ idx = 2 := by omega
  rcases hi with rfl | rfl | rfl <;> simp [GenFregeStep.isValid, stdPFormRules]

private theorem gfMP_isValid (hyps prev : List PForm) (i1 i2 : Nat) (A B : PForm)
    (hi1 : i1 < prev.length) (hi2 : i2 < prev.length)
    (h1 : prev.getD i1 .bot = A.imp B) (h2 : prev.getD i2 .bot = A) :
    (GenFregeStep.rule (L := pformLang) 3 [i1, i2]
      (fun v => if v = 0 then A else B)).isValid hyps stdPFormRules prev = true := by
  have hr3 : stdPFormRules[3]'(by decide) =
      { premises := [(PForm.var 0).imp (PForm.var 1), PForm.var 0], concl := PForm.var 1 } := rfl
  simp only [GenFregeStep.isValid, show (3 : Nat) < stdPFormRules.length by decide, ↓reduceDIte,
    hr3, List.length_cons, List.length_nil, decide_true, Bool.true_and, List.zip, List.zipWith,
    List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨rfl, ⟨hi1, ?_⟩, ⟨hi2, ?_⟩⟩ <;> simp only [pformLang, PForm.subst]
  · exact h1
  · exact h2

private theorem fderivStepCount_pos {Γ : List PForm} {φ : PForm} (d : FDeriv Γ φ) :
    1 ≤ fderivStepCount d := by
  cases d <;> simp [fderivStepCount]

private def compileClosedFDeriv (off : Nat) :
    {ψ : PForm} → FDeriv [] ψ → List (GenFregeStep pformLang)
  | _, .hyp _ _ h => nomatch h
  | _, .axK _ A B => [.rule 0 [] (fun v => if v = 0 then A else B)]
  | _, .axS _ A B C => [.rule 1 [] (fun v => if v = 0 then A else if v = 1 then B else C)]
  | _, .axDN _ A => [.rule 2 [] (fun v => if v = 0 then A else .bot)]
  | _, .mp (A := A) (B := B) d₁ d₂ =>
      let s₁ := compileClosedFDeriv off d₁
      let s₂ := compileClosedFDeriv (off + s₁.length) d₂
      s₁ ++ s₂ ++ [.rule 3 [off + s₁.length - 1, off + s₁.length + s₂.length - 1]
        (fun v => if v = 0 then A else B)]

private theorem compileClosedFDeriv_length (off : Nat) :
    ∀ {ψ : PForm} (d : FDeriv [] ψ), (compileClosedFDeriv off d).length = fderivStepCount d
  | _, .hyp _ _ h => nomatch h
  | _, .axK _ _ _ => rfl
  | _, .axS _ _ _ _ => rfl
  | _, .axDN _ _ => rfl
  | _, .mp d₁ d₂ => by
      simp only [compileClosedFDeriv, fderivStepCount, List.length_append, List.length_singleton,
        compileClosedFDeriv_length off d₁, compileClosedFDeriv_length _ d₂]

private theorem compileClosed_rule0_spec (hyps prev : List PForm) (idx : Nat) (hidx : idx < 3)
    (σ : Nat → PForm) (ψ : PForm)
    (hψ : gfFormula (.rule (L := pformLang) idx [] σ) = ψ) :
    genFregeStepsValid hyps stdPFormRules prev [.rule idx [] σ] = true ∧
    (gfRunP prev [.rule idx [] σ]).getD (prev.length + 1 - 1) .bot = ψ := by
  refine ⟨by simp [genFregeStepsValid, gfRule0_valid hyps idx hidx σ prev], ?_⟩
  rw [Nat.add_sub_cancel]
  change (prev ++ [gfFormula (.rule (L := pformLang) idx [] σ)]).getD prev.length .bot = ψ
  rw [bb_list_getD_append_self_nil prev _ .bot, hψ]

private theorem compileClosedFDeriv_spec (hyps : List PForm) :
    ∀ {ψ : PForm} (d : FDeriv [] ψ) (prev : List PForm),
      genFregeStepsValid hyps stdPFormRules prev (compileClosedFDeriv prev.length d) = true ∧
      (gfRunP prev (compileClosedFDeriv prev.length d)).getD
        (prev.length + fderivStepCount d - 1) .bot = ψ
  | _, .hyp _ _ h, _ => nomatch h
  | _, .axK _ A B, prev => compileClosed_rule0_spec hyps prev 0 (by decide) _ _
      (by simp [gfFormula, GenFregeStep.formula, stdPFormRules, pformLang, PForm.subst])
  | _, .axS _ A B C, prev => compileClosed_rule0_spec hyps prev 1 (by decide) _ _
      (by simp [gfFormula, GenFregeStep.formula, stdPFormRules, pformLang, PForm.subst])
  | _, .axDN _ A, prev => compileClosed_rule0_spec hyps prev 2 (by decide) _ _
      (by simp [gfFormula, GenFregeStep.formula, stdPFormRules, pformLang, PForm.subst])
  | B, .mp (A := A) d₁ d₂, prev => by
      let s₁ := compileClosedFDeriv prev.length d₁
      have ih1 := compileClosedFDeriv_spec hyps d₁ prev
      let prev₁ := gfRunP prev s₁
      have hlen1 : prev₁.length = prev.length + s₁.length := gfRunP_length prev s₁
      have hlen1' : s₁.length = fderivStepCount d₁ := compileClosedFDeriv_length prev.length d₁
      have ih2 := compileClosedFDeriv_spec hyps d₂ prev₁
      rw [hlen1] at ih2
      let s₂ := compileClosedFDeriv (prev.length + s₁.length) d₂
      let prev₂ := gfRunP prev₁ s₂
      have hlen2' : s₂.length = fderivStepCount d₂ :=
        compileClosedFDeriv_length (prev.length + s₁.length) d₂
      have hlen2 : prev₂.length = prev.length + s₁.length + s₂.length := by
        dsimp only [prev₂]; rw [gfRunP_length, hlen1, Nat.add_assoc]
      have hpos1 := fderivStepCount_pos d₁; have hpos2 := fderivStepCount_pos d₂
      let i1 := prev.length + s₁.length - 1
      let i2 := prev.length + s₁.length + s₂.length - 1
      have hi1_lt1 : i1 < prev₁.length := by rw [hlen1, hlen1']; omega
      have hi1_lt2 : i1 < prev₂.length := by rw [hlen2, hlen1', hlen2']; omega
      have hi2_lt2 : i2 < prev₂.length := by rw [hlen2, hlen1', hlen2']; omega
      have hg1 : prev₂.getD i1 .bot = A.imp B := by
        dsimp only [prev₂]; rw [pfRun_getD_prefix prev₁ s₂ i1 hi1_lt1]
        have heq1 : i1 = prev.length + fderivStepCount d₁ - 1 := by dsimp only [i1]; rw [hlen1']
        exact heq1 ▸ ih1.2
      have hg2 : prev₂.getD i2 .bot = A := by
        have heq2 : i2 = prev.length + s₁.length + fderivStepCount d₂ - 1 := by
          dsimp only [i2]; rw [hlen2']
        exact heq2 ▸ ih2.2
      let σMP : Nat → PForm := fun v => if v = 0 then A else B
      let gMP : GenFregeStep pformLang := .rule 3 [i1, i2] σMP
      have hgVal : gMP.isValid hyps stdPFormRules prev₂ = true :=
        gfMP_isValid hyps prev₂ i1 i2 A B hi1_lt2 hi2_lt2 hg1 hg2
      change genFregeStepsValid hyps stdPFormRules prev (s₁ ++ s₂ ++ [gMP]) = true ∧ _
      refine ⟨(pfStepsValid_append hyps prev (s₁ ++ s₂) [gMP]).mpr
        ⟨(pfStepsValid_append hyps prev s₁ s₂).mpr ⟨ih1.1, ih2.1⟩,
          by simpa [genFregeStepsValid, prev₂, prev₁, pfRun_append] using hgVal⟩, ?_⟩
      change (gfRunP prev (s₁ ++ s₂ ++ [gMP])).getD
        (prev.length + (fderivStepCount d₁ + fderivStepCount d₂ + 1) - 1) .bot = B
      rw [pfRun_append, pfRun_append]
      change (prev₂ ++ [gfFormula gMP]).getD
        (prev.length + (fderivStepCount d₁ + fderivStepCount d₂ + 1) - 1) .bot = B
      have hidxEq : prev.length + (fderivStepCount d₁ + fderivStepCount d₂ + 1) - 1 =
          prev₂.length := by
        rw [hlen2, hlen1', hlen2']; omega
      rw [hidxEq, bb_list_getD_append_self_nil prev₂ _ .bot]
      simp [gMP, gfFormula, GenFregeStep.formula, stdPFormRules, pformLang, PForm.subst, σMP]

private def efBBCompileInv (cfg lines : List PForm) (idxMap : List Nat) : Prop :=
  idxMap.length = cfg.length ∧
  ∀ k : Nat, k < cfg.length →
    idxMap.getD k 0 < lines.length ∧
    lines.getD (idxMap.getD k 0) .bot = cfg.getD k .bot

private theorem efBBCompileInv_append {cfg lines lines' : List PForm} {idxMap : List Nat}
    (hinv : efBBCompileInv cfg lines idxMap) (hlen : lines.length ≤ lines'.length)
    (hpref : ∀ i < lines.length, lines'.getD i .bot = lines.getD i .bot)
    (newIdx : Nat) (hnewLt : newIdx < lines'.length) (φ : PForm)
    (hnewEq : lines'.getD newIdx .bot = φ) :
    efBBCompileInv (cfg ++ [φ]) lines' (idxMap ++ [newIdx]) := by
  refine ⟨by simp [hinv.1], fun k hk => ?_⟩
  rw [List.length_append, List.length_singleton] at hk
  by_cases hlt : k < cfg.length
  · have h1 := hinv.2 k hlt
    have hkMap : k < idxMap.length := hinv.1.symm ▸ hlt
    rw [bbGetD_append_left idxMap [newIdx] hkMap 0]
    refine ⟨Nat.lt_of_lt_of_le h1.1 hlen, ?_⟩
    rw [hpref _ h1.1, h1.2, bbGetD_append_left cfg [φ] hlt .bot]
  · have hkeq : k = cfg.length := by omega
    subst hkeq
    rw [show (idxMap ++ [newIdx]).getD cfg.length 0 = newIdx by
      rw [← hinv.1]; exact bb_list_getD_append_self_nil idxMap newIdx 0]
    exact ⟨hnewLt, by rw [hnewEq, bb_list_getD_append_self_nil cfg φ .bot]⟩

private def emitClosedSchema (off : Nat) {ψ : PForm} (d : FDeriv [] ψ) (σ : Nat → PForm) :
    List (GenFregeStep pformLang) :=
  compileClosedFDeriv off (d.subst σ)

private def emitEFBBStep (off : Nat) (st : List PForm × Nat) (idxMap : List Nat) :
    EFBBStep → List (GenFregeStep pformLang) × List Nat
  | .hyp φ => ([.hyp φ], idxMap ++ [off])
  | .ext D => ([.hyp ((PForm.var st.2).iff D)], idxMap ++ [off])
  | .axK A B => ([.rule 0 [] (fun v => if v = 0 then A else B)], idxMap ++ [off])
  | .axS A B C => ([.rule 1 [] (fun v => if v = 0 then A else if v = 1 then B else C)],
      idxMap ++ [off])
  | .axDN A => ([.rule 2 [] (fun v => if v = 0 then A else .bot)], idxMap ++ [off])
  | .axAndI A B =>
      let ss := emitClosedSchema off efBBAndIntroDeriv (fun v => if v = 0 then A else B)
      (ss, idxMap ++ [off + ss.length - 1])
  | .axAndEL A B =>
      let ss := emitClosedSchema off efBBAndElimLDeriv (fun v => if v = 0 then A else B)
      (ss, idxMap ++ [off + ss.length - 1])
  | .axAndER A B =>
      let ss := emitClosedSchema off efBBAndElimRDeriv (fun v => if v = 0 then A else B)
      (ss, idxMap ++ [off + ss.length - 1])
  | .mp i j concl =>
      let ant := match st.1[i]? with | some (.imp a _) => a | _ => .bot
      ([.rule 3 [idxMap.getD i 0, idxMap.getD j 0] (fun v => if v = 0 then ant else concl)],
        idxMap ++ [off])
  | .erase keep => ([], keep.map fun i => idxMap.getD i 0)

private def compileEFBBSteps (off : Nat) (st : List PForm × Nat) (idxMap : List Nat) :
    List EFBBStep → List (GenFregeStep pformLang) × List Nat
  | [] => ([], idxMap)
  | s :: ss =>
      let r1 := emitEFBBStep off st idxMap s
      let r2 := compileEFBBSteps (off + r1.1.length) (s.nextState st) r1.2 ss
      (r1.1 ++ r2.1, r2.2)

private theorem emitPush1_spec (hyps' cfg prev : List PForm) (idxMap : List Nat)
    (hinv : efBBCompileInv cfg prev idxMap) (g : GenFregeStep pformLang)
    (hg : g.isValid hyps' stdPFormRules prev = true) (concl : PForm) (hform : gfFormula g = concl) :
    genFregeStepsValid hyps' stdPFormRules prev [g] = true ∧
    efBBCompileInv (cfg ++ [concl]) (gfRunP prev [g]) (idxMap ++ [prev.length]) := by
  refine ⟨by simp [genFregeStepsValid, hg], ?_⟩
  have hlen : prev.length ≤ (gfRunP prev [g]).length := by rw [gfRunP_length]; simp
  have hpref : ∀ i < prev.length, (gfRunP prev [g]).getD i .bot = prev.getD i .bot :=
    fun i hi => pfRun_getD_prefix prev [g] i hi
  have hnewLt : prev.length < (gfRunP prev [g]).length := by rw [gfRunP_length]; simp
  have hnewEq : (gfRunP prev [g]).getD prev.length .bot = concl := by
    change (prev ++ [gfFormula g]).getD prev.length .bot = concl
    rw [bb_list_getD_append_self_nil prev _ .bot, hform]
  exact efBBCompileInv_append hinv hlen hpref prev.length hnewLt concl hnewEq

private theorem emitClosedSchema_spec (hyps' cfg prev : List PForm) (idxMap : List Nat)
    (hinv : efBBCompileInv cfg prev idxMap)
    {ψ : PForm} (d : FDeriv [] ψ) (hd : fderivStepCount d ≤ 120000)
    (σ : Nat → PForm) (concl : PForm) (hconcl : ψ.subst σ = concl) :
    let ss := emitClosedSchema prev.length d σ
    genFregeStepsValid hyps' stdPFormRules prev ss = true ∧
    efBBCompileInv (cfg ++ [concl]) (gfRunP prev ss) (idxMap ++ [prev.length + ss.length - 1]) ∧
    ss.length + 0 ≤ efBBSchemaMax := by
  intro ss
  let d' : FDeriv [] (ψ.subst σ) := d.subst σ
  have hd' : fderivStepCount d' ≤ 120000 := by rw [fderivStepCount_subst]; exact hd
  have hssEq : ss = compileClosedFDeriv prev.length d' := rfl
  have hssLen : ss.length = fderivStepCount d' := by
    rw [hssEq, compileClosedFDeriv_length prev.length d']
  have hspec := compileClosedFDeriv_spec hyps' d' prev
  have hpos := fderivStepCount_pos d'
  let lastIdx := prev.length + ss.length - 1
  have hlen : prev.length ≤ (gfRunP prev ss).length := by rw [gfRunP_length]; omega
  have hpref : ∀ i < prev.length, (gfRunP prev ss).getD i .bot = prev.getD i .bot :=
    fun i hi => pfRun_getD_prefix prev ss i hi
  have hnewLt : lastIdx < (gfRunP prev ss).length := by
    dsimp only [lastIdx]; rw [gfRunP_length, hssLen]; omega
  have hnewEq : (gfRunP prev ss).getD lastIdx .bot = concl := by
    have heq : lastIdx = prev.length + fderivStepCount d' - 1 := by dsimp only [lastIdx]; rw [hssLen]
    rw [heq, hssEq]
    exact hspec.2.trans hconcl
  refine ⟨hssEq ▸ hspec.1, efBBCompileInv_append hinv hlen hpref lastIdx hnewLt concl hnewEq, ?_⟩
  dsimp only [efBBSchemaMax]; omega

private def efBBExtCount : EFBBStep → Nat
  | .ext _ => 1
  | _ => 0

private theorem emitEFBBStep_spec (hyps' hyps : List PForm) (hsub : ∀ h ∈ hyps, h ∈ hyps')
    (s : EFBBStep) (st : List PForm × Nat) (prev : List PForm) (idxMap : List Nat)
    (hext : ∀ D, s = .ext D → ((PForm.var st.2).iff D) ∈ hyps')
    (hinv : efBBCompileInv st.1 prev idxMap) (hs : s.isValid hyps st = true) :
    let r := emitEFBBStep prev.length st idxMap s
    genFregeStepsValid hyps' stdPFormRules prev r.1 = true ∧
    efBBCompileInv (s.nextState st).1 (gfRunP prev r.1) r.2 ∧
    r.1.length + efBBExtCount s ≤ efBBSchemaMax := by
  cases s with
  | hyp φ =>
      have hφ : φ ∈ hyps' := hsub φ (of_decide_eq_true (by simpa [EFBBStep.isValid] using hs))
      have h1 := emitPush1_spec hyps' st.1 prev idxMap hinv (.hyp φ) (gfHyp_valid hyps' φ hφ prev) φ rfl
      exact ⟨h1.1, h1.2, by simp [emitEFBBStep, efBBExtCount, efBBSchemaMax]⟩
  | ext D =>
      let extF := (PForm.var st.2).iff D
      have h1 := emitPush1_spec hyps' st.1 prev idxMap hinv (.hyp extF)
        (gfHyp_valid hyps' extF (hext D rfl) prev) extF rfl
      exact ⟨h1.1, h1.2, by simp [emitEFBBStep, efBBExtCount, efBBSchemaMax]⟩
  | axK A B =>
      let σ : Nat → PForm := fun v => if v = 0 then A else B
      have h1 := emitPush1_spec hyps' st.1 prev idxMap hinv (.rule 0 [] σ)
        (gfRule0_valid hyps' 0 (by decide) σ prev) (A.imp (B.imp A))
        (by simp [gfFormula, GenFregeStep.formula, stdPFormRules, pformLang, PForm.subst, σ])
      exact ⟨h1.1, h1.2, by simp [emitEFBBStep, efBBExtCount, efBBSchemaMax]⟩
  | axS A B C =>
      let σ : Nat → PForm := fun v => if v = 0 then A else if v = 1 then B else C
      have h1 := emitPush1_spec hyps' st.1 prev idxMap hinv (.rule 1 [] σ)
        (gfRule0_valid hyps' 1 (by decide) σ prev) ((A.imp (B.imp C)).imp ((A.imp B).imp (A.imp C)))
        (by simp [gfFormula, GenFregeStep.formula, stdPFormRules, pformLang, PForm.subst, σ])
      exact ⟨h1.1, h1.2, by simp [emitEFBBStep, efBBExtCount, efBBSchemaMax]⟩
  | axDN A =>
      let σ : Nat → PForm := fun v => if v = 0 then A else .bot
      have h1 := emitPush1_spec hyps' st.1 prev idxMap hinv (.rule 2 [] σ)
        (gfRule0_valid hyps' 2 (by decide) σ prev) (A.neg.neg.imp A)
        (by simp [gfFormula, GenFregeStep.formula, stdPFormRules, pformLang, PForm.subst, PForm.neg, σ])
      exact ⟨h1.1, h1.2, by simp [emitEFBBStep, efBBExtCount, efBBSchemaMax]⟩
  | axAndI A B =>
      exact emitClosedSchema_spec hyps' st.1 prev idxMap hinv efBBAndIntroDeriv
        efBBAndIntro_steps_le (fun v => if v = 0 then A else B) (A.imp (B.imp (A.and B)))
        (by simp [PForm.subst, PForm.and, PForm.neg])
  | axAndEL A B =>
      exact emitClosedSchema_spec hyps' st.1 prev idxMap hinv efBBAndElimLDeriv
        efBBAndElimL_steps_le (fun v => if v = 0 then A else B) ((A.and B).imp A)
        (by simp [PForm.subst, PForm.and, PForm.neg])
  | axAndER A B =>
      exact emitClosedSchema_spec hyps' st.1 prev idxMap hinv efBBAndElimRDeriv
        efBBAndElimR_steps_le (fun v => if v = 0 then A else B) ((A.and B).imp B)
        (by simp [PForm.subst, PForm.and, PForm.neg])
  | mp i j concl =>
      let ant : PForm := match st.1[i]? with | some (.imp a _) => a | _ => .bot
      have hi_eq : st.1[i]? = some (.imp ant concl) := by
        dsimp only [ant, EFBBStep.isValid] at hs ⊢
        rcases hci : st.1[i]? with _ | f
        · simp [hci] at hs
        · cases f with
          | imp a c =>
              rcases hcj : st.1[j]? with _ | a'
              · simp [hci, hcj] at hs
              · simp only [hci, hcj, decide_eq_true_eq] at hs; rw [hs.2]
          | _ => simp [hci] at hs
      have hj_eq : st.1[j]? = some ant := by
        dsimp only [ant, EFBBStep.isValid] at hs ⊢
        rcases hci : st.1[i]? with _ | f
        · simp [hci] at hs
        · cases f with
          | imp a c =>
              rcases hcj : st.1[j]? with _ | a'
              · simp [hci, hcj] at hs
              · simp only [hci, hcj, decide_eq_true_eq] at hs; rw [hs.1]
          | _ => simp [hci] at hs
      have hiLt : i < st.1.length := (List.getElem?_eq_some_iff.mp hi_eq).1
      have hjLt : j < st.1.length := (List.getElem?_eq_some_iff.mp hj_eq).1
      have pi := hinv.2 i hiLt; have pj := hinv.2 j hjLt
      have hgi : prev.getD (idxMap.getD i 0) .bot = ant.imp concl := by
        rw [pi.2, bbGetD_eq_getElem st.1 hiLt .bot]; exact (List.getElem?_eq_some_iff.mp hi_eq).2
      have hgj : prev.getD (idxMap.getD j 0) .bot = ant := by
        rw [pj.2, bbGetD_eq_getElem st.1 hjLt .bot]; exact (List.getElem?_eq_some_iff.mp hj_eq).2
      let σMP : Nat → PForm := fun v => if v = 0 then ant else concl
      let g : GenFregeStep pformLang := .rule 3 [idxMap.getD i 0, idxMap.getD j 0] σMP
      have hgVal : g.isValid hyps' stdPFormRules prev = true :=
        gfMP_isValid hyps' prev (idxMap.getD i 0) (idxMap.getD j 0) ant concl pi.1 pj.1 hgi hgj
      have h1 := emitPush1_spec hyps' st.1 prev idxMap hinv g hgVal concl
        (by simp [g, gfFormula, GenFregeStep.formula, stdPFormRules, pformLang, PForm.subst, σMP])
      exact ⟨h1.1, h1.2, by simp [emitEFBBStep, efBBExtCount, efBBSchemaMax]⟩
  | erase keep =>
      have hkeep : ∀ i ∈ keep, i < st.1.length := by
        simp only [EFBBStep.isValid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hs
        exact hs.2
      let idxMap' := keep.map fun i => idxMap.getD i 0
      have hinv' : efBBCompileInv (keep.map fun i => st.1.getD i .bot) prev idxMap' := by
        refine ⟨by simp [idxMap'], fun k hk => ?_⟩
        rw [List.length_map] at hk
        have hstep' := hinv.2 (keep[k]'hk) (hkeep _ (List.getElem_mem hk))
        have hm1 : idxMap'.getD k 0 = idxMap.getD (keep[k]'hk) 0 := by
          simp [idxMap', List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk]
        have hm2 : (keep.map fun i => st.1.getD i .bot).getD k .bot = st.1.getD (keep[k]'hk) .bot := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk]
        rw [hm1, hm2]; exact hstep'
      exact ⟨rfl, hinv', by simp [emitEFBBStep, efBBExtCount, efBBSchemaMax]⟩

private theorem compileEFBBSteps_spec (hyps' hyps : List PForm) (hsub : ∀ h ∈ hyps, h ∈ hyps') :
    ∀ (ss : List EFBBStep) (st : List PForm × Nat) (prev : List PForm) (idxMap : List Nat),
      (∀ k (_hk : k < (efBBExtDefs ss).length),
        ((PForm.var (st.2 + k)).iff ((efBBExtDefs ss).getD k .bot)) ∈ hyps') →
      efBBCompileInv st.1 prev idxMap → efBBValid hyps st ss = true →
      let r := compileEFBBSteps prev.length st idxMap ss
      genFregeStepsValid hyps' stdPFormRules prev r.1 = true ∧
      efBBCompileInv (efBBRunState st ss).1 (gfRunP prev r.1) r.2 ∧
      r.1.length + (efBBExtDefs ss).length ≤ ss.length * efBBSchemaMax
  | [], st, prev, idxMap, _, hinv, _ =>
      ⟨rfl, by simpa [compileEFBBSteps, efBBRunState, gfRunP, genFregeRun] using hinv,
        by simp [compileEFBBSteps, efBBExtDefs]⟩
  | s :: ss, st, prev, idxMap, hdefs, hinv, hv => by
      have hparts : s.isValid hyps st = true ∧ efBBValid hyps (s.nextState st) ss = true :=
        Bool.and_eq_true _ _ |>.mp hv
      have hextHead : ∀ D, s = .ext D → ((PForm.var st.2).iff D) ∈ hyps' := fun D hEq => by
        subst hEq; simpa [efBBExtDefs] using hdefs 0 (by simp [efBBExtDefs])
      have hdefsTail : ∀ k (_hk : k < (efBBExtDefs ss).length),
          ((PForm.var ((s.nextState st).2 + k)).iff ((efBBExtDefs ss).getD k .bot)) ∈ hyps' := by
        intro k hk
        cases s with
        | ext D =>
            have h1 := hdefs (k + 1) (by simp [efBBExtDefs]; omega)
            simpa [EFBBStep.nextState, efBBExtDefs, Nat.add_assoc, Nat.add_comm 1 k] using h1
        | hyp _ | axK _ _ | axS _ _ _ | axDN _ | axAndI _ _ | axAndEL _ _ | axAndER _ _
        | mp _ _ _ | erase _ => exact hdefs k (by simpa [efBBExtDefs] using hk)
      have h1 := emitEFBBStep_spec hyps' hyps hsub s st prev idxMap hextHead hinv hparts.1
      let r1 := emitEFBBStep prev.length st idxMap s
      let prev1 := gfRunP prev r1.1
      have hlen1 : prev1.length = prev.length + r1.1.length := gfRunP_length prev r1.1
      have h2 := compileEFBBSteps_spec hyps' hyps hsub ss (s.nextState st) prev1 r1.2 hdefsTail h1.2.1 hparts.2
      rw [hlen1] at h2
      dsimp only [compileEFBBSteps, efBBRunState]
      refine ⟨(pfStepsValid_append hyps' prev r1.1 _).mpr ⟨h1.1, h2.1⟩, ?_, ?_⟩
      · rw [pfRun_append]; exact h2.2.1
      · have hlenB1 : r1.1.length + efBBExtCount s ≤ efBBSchemaMax := h1.2.2
        have hlenB2 := h2.2.2
        dsimp only [r1, prev1] at hlenB1 hlenB2
        have hextLen : (efBBExtDefs (s :: ss)).length =
            efBBExtCount s + (efBBExtDefs ss).length := by
          cases s <;> simp [efBBExtDefs, efBBExtCount, Nat.add_comm]
        rw [List.length_append, hextLen, List.length_cons, Nat.add_mul, Nat.one_mul]
        omega

/-- Compile any `EFBlackboardDeriv hyps goal` of `T` steps into a standard `PEFDeriv hyps goal`
over `stdPFormRules = [K, S, DN, MP]` with `O(T)` lines (`proofLines ≤ efBBSchemaMax * T + 3`). -/
def efBlackboardToPEFDeriv {hyps : List PForm} {goal : PForm}
    (π : EFBlackboardDeriv hyps goal) :
    { p : PEFDeriv hyps goal // p.proofLines ≤ efBBSchemaMax * π.stepTime + 3 } := by
  let defs := efBBExtDefs π.steps
  let hyps' := pefExtHyps π.base defs ++ hyps
  have hdefsAll : ∀ k (hk : k < defs.length),
      ((PForm.var (π.base + k)).iff (defs.getD k .bot)) ∈ hyps' := fun k hk => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    exact List.mem_append_left hyps (mem_pefExtHyps_getElem π.base defs k hk)
  let out := compileEFBBSteps 0 ([], π.base) [] π.steps
  have hout := compileEFBBSteps_spec hyps' hyps (fun _ h => List.mem_append_right _ h) π.steps
    ([], π.base) [] [] hdefsAll ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩ π.valid
  dsimp only [List.length_nil] at hout
  let prev0 := gfRunP [] out.1
  have hprev0Len : prev0.length = out.1.length := by
    dsimp only [prev0]; rw [gfRunP_length, List.length_nil, Nat.zero_add]
  let found := findElemIdx goal (efBBRun [] π.base π.steps) π.derives_goal
  have hkeq : (efBBRun [] π.base π.steps).getD found.1 .bot = goal := by
    rw [List.getD_eq_getElem?_getD, found.2.2]; rfl
  have hpk := hout.2.1.2 found.1 found.2.1
  let gIdx := out.2.getD found.1 0
  have hgLt0 : gIdx < prev0.length := hpk.1
  have hgEq0 : prev0.getD gIdx .bot = goal := by rw [hpk.2]; exact hkeq
  let σK : Nat → PForm := fun v => if v = 0 then goal else goal
  let gK : GenFregeStep pformLang := .rule 0 [] σK
  have hgKForm : gfFormula gK = goal.imp (goal.imp goal) := by
    simp [gK, gfFormula, GenFregeStep.formula, stdPFormRules, pformLang, PForm.subst, σK]
  let prev1 := gfRunP prev0 [gK]
  have hprev1Len : prev1.length = prev0.length + 1 := by dsimp only [prev1]; rw [gfRunP_length]; rfl
  have hkLt1 : prev0.length < prev1.length := by rw [hprev1Len]; omega
  have hgLt1 : gIdx < prev1.length := by rw [hprev1Len]; omega
  have hkEq1 : prev1.getD prev0.length .bot = goal.imp (goal.imp goal) := by
    change (prev0 ++ [gfFormula gK]).getD prev0.length .bot = _
    rw [bb_list_getD_append_self_nil prev0 _ .bot, hgKForm]
  have hgEq1 : prev1.getD gIdx .bot = goal := by
    dsimp only [prev1]; rw [pfRun_getD_prefix prev0 [gK] gIdx hgLt0, hgEq0]
  let σM1 : Nat → PForm := fun v => if v = 0 then goal else goal.imp goal
  let gM1 : GenFregeStep pformLang := .rule 3 [prev0.length, gIdx] σM1
  have hgM1Val : gM1.isValid hyps' stdPFormRules prev1 = true :=
    gfMP_isValid hyps' prev1 prev0.length gIdx goal (goal.imp goal) hkLt1 hgLt1 hkEq1 hgEq1
  have hgM1Form : gfFormula gM1 = goal.imp goal := by
    simp [gM1, gfFormula, GenFregeStep.formula, stdPFormRules, pformLang, PForm.subst, σM1]
  let prev2 := gfRunP prev1 [gM1]
  have hprev2Len : prev2.length = prev1.length + 1 := by dsimp only [prev2]; rw [gfRunP_length]; rfl
  have hm1Lt2 : prev1.length < prev2.length := by rw [hprev2Len]; omega
  have hgLt2 : gIdx < prev2.length := by rw [hprev2Len]; omega
  have hm1Eq2 : prev2.getD prev1.length .bot = goal.imp goal := by
    change (prev1 ++ [gfFormula gM1]).getD prev1.length .bot = _
    rw [bb_list_getD_append_self_nil prev1 _ .bot, hgM1Form]
  have hgEq2 : prev2.getD gIdx .bot = goal := by
    dsimp only [prev2]; rw [pfRun_getD_prefix prev1 [gM1] gIdx hgLt1, hgEq1]
  let σM2 : Nat → PForm := fun v => if v = 0 then goal else goal
  let gM2 : GenFregeStep pformLang := .rule 3 [prev1.length, gIdx] σM2
  have hgM2Val : gM2.isValid hyps' stdPFormRules prev2 = true :=
    gfMP_isValid hyps' prev2 prev1.length gIdx goal goal hm1Lt2 hgLt2 hm1Eq2 hgEq2
  let allSteps := out.1 ++ [gK] ++ [gM1] ++ [gM2]
  have hrun1 : gfRunP [] (out.1 ++ [gK]) = prev1 := by rw [pfRun_append]
  have hrun2 : gfRunP [] (out.1 ++ [gK] ++ [gM1]) = prev2 := by rw [pfRun_append, pfRun_append]
  have hvalAll : genFregeStepsValid hyps' stdPFormRules [] allSteps = true :=
    (pfStepsValid_append hyps' [] _ [gM2]).mpr
      ⟨(pfStepsValid_append hyps' [] _ [gM1]).mpr
        ⟨(pfStepsValid_append hyps' [] out.1 [gK]).mpr
          ⟨hout.1, by simpa [prev0, genFregeStepsValid] using gfRule0_valid hyps' 0 (by decide) σK prev0⟩,
          by rw [hrun1]; simpa [genFregeStepsValid] using hgM1Val⟩,
        by rw [hrun2]; simpa [genFregeStepsValid] using hgM2Val⟩
  have hne : allSteps ≠ [] := List.append_ne_nil_of_right_ne_nil _ (by simp)
  have hlast : (genFregeRun stdPFormRules [] allSteps).getD (allSteps.length - 1) pformLang.botForm =
      goal := by
    change (gfRunP [] (out.1 ++ [gK] ++ [gM1] ++ [gM2])).getD (allSteps.length - 1) .bot = goal
    rw [pfRun_append, pfRun_append, pfRun_append]
    change (prev2 ++ [gfFormula gM2]).getD (allSteps.length - 1) .bot = goal
    have hidx : allSteps.length - 1 = prev2.length := by
      simp only [allSteps, List.length_append, List.length_singleton, hprev2Len, hprev1Len, hprev0Len]
      omega
    rw [hidx, bb_list_getD_append_self_nil prev2 _ .bot]
    simp [gM2, gfFormula, GenFregeStep.formula, stdPFormRules, pformLang, PForm.subst, σM2]
  let gf : GenFregeDeriv stdPFormRules hyps' goal :=
    { steps := allSteps, nonempty := hne, valid := hvalAll, last_eq := hlast }
  let p : PEFDeriv hyps goal :=
    { base := π.base, defs := defs, hyps_lt := π.hyps_lt, goal_lt := π.goal_lt
      extValid := efBBExtDefs_valid hyps ([], π.base) π.steps π.valid, proof := gf }
  refine ⟨p, ?_⟩
  have hpLines : p.proofLines = defs.length + allSteps.length := rfl
  have hallLen : allSteps.length = out.1.length + 3 := by
    simp only [allSteps, List.length_append, List.length_singleton]
  have hlenOut : out.1.length + defs.length ≤ π.steps.length * efBBSchemaMax := hout.2.2
  rw [hpLines, hallLen]
  dsimp only [EFBlackboardDeriv.stepTime]
  rw [Nat.mul_comm efBBSchemaMax π.steps.length]; omega

/-- **Unbounded-Space Extended Frege Equivalence (`efBlackboard_equiv_pefDeriv`):**
unbounded-space `EFBlackboardDeriv` of time `T` is linearly equivalent to `PEFDeriv` of
`O(T)` lines (`100%` choice-free). -/
theorem efBlackboard_equiv_pefDeriv (hyps : List PForm) (goal : PForm) :
    (∀ π : PEFDeriv hyps goal,
      ∃ b : EFBlackboardDeriv hyps goal,
        b.stepTime ≤ π.defs.length + π.proof.proofLines ∧
        b.formulaSpace ≤ π.defs.length + π.proof.proofLines ∧
        b.totalSymbolSpace ≤ π.proofSize) ∧
    (∀ b : EFBlackboardDeriv hyps goal,
      ∃ π : PEFDeriv hyps goal, π.proofLines ≤ efBBSchemaMax * b.stepTime + 3) :=
  ⟨fun π => let r := pefDerivToEFBlackboard π; ⟨r.1, r.2⟩,
   fun b => let r := efBlackboardToPEFDeriv b; ⟨r.1, r.2⟩⟩

/-! ## Section 4: `AC0FregeBlackboardDeriv` & Bridge to `AC0BoundedProof` -/

/-- Single blackboard step for bounded-depth pure `AC⁰`-Frege (`AC⁰_d`) over XOR-free
`AC02Formula n` formulas. -/
inductive AC0BBStep (n : Nat) where
  | hyp (c : Clause n)
  | axK (φ ψ : AC02Formula n)
  | axS (φ ψ χ : AC02Formula n)
  | axDN (φ : AC02Formula n)
  | axOrIntro (fs : List (AC02Formula n)) (k : Nat)
  | axExFalso (α β : AC02Formula n)
  | mp (i j : Nat) (ψ : AC02Formula n)
  | andIntro (idxs : List Nat) (fs : List (AC02Formula n))
  | andElim (i k : Nat)
  | andNil
  | andMerge (i j : Nat)
  | orIntro (fs : List (AC02Formula n)) (i k : Nat)
  | orCases (i : Nat) (idxs : List Nat) (ψ : AC02Formula n)
  | orMapHeadRotate (i j : Nat)
  | orCollapse (i : Nat)
  | erase (keep : List Nat)
  deriving DecidableEq, Repr

/-- Output formula derived by a non-erasing `AC0BBStep n` from `cfg`. -/
def AC0BBStep.outFormula {n : Nat} (cfg : List (AC02Formula n)) :
    AC0BBStep n → AC02Formula n
  | .hyp c => clauseToAC02 c
  | .axK φ ψ => φ.imp (ψ.imp φ)
  | .axS φ ψ χ => (φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ))
  | .axDN φ => φ.neg.neg.imp φ
  | .axOrIntro fs k =>
      if k < fs.length then (fs.getD k (.const false)).imp (.orList fs) else .const true
  | .axExFalso α β => α.neg.imp (α.imp β)
  | .mp _ _ ψ => ψ
  | .andIntro _ fs => .andList fs
  | .andElim i k =>
      match cfg[i]? with
      | some (.andList fs) => fs.getD k (.const false)
      | _ => .const false
  | .andNil => .andList []
  | .andMerge i j =>
      match cfg[i]?, cfg[j]? with
      | some (.andList fs), some (.andList gs) => .andList (fs ++ gs)
      | _, _ => .const false
  | .orIntro fs _ _ => .orList fs
  | .orCases _ _ ψ => ψ
  | .orMapHeadRotate i _ =>
      match cfg[i]? with
      | some (.orList (_ :: fs)) =>
          -- conclusion formula is determined by premise `j` = `φ.imp ψ`
          .orList fs
      | _ => .const false
  | .orCollapse i =>
      match cfg[i]? with
      | some (.orList (ψ :: _)) => ψ
      | _ => .const false
  | .erase _ => .const false

/-- Output formula for `AC0BBStep`, taking the target formula from premise `j` on `orMapHeadRotate`. -/
def AC0BBStep.formula {n : Nat} (cfg : List (AC02Formula n)) : AC0BBStep n → AC02Formula n
  | .orMapHeadRotate i j =>
      match cfg[i]?, cfg[j]? with
      | some (.orList (_ :: fs)), some (.orList [.neg _, ψ]) => .orList (fs ++ [ψ])
      | _, _ => .const false
  | s => s.outFormula cfg

/-- Apply an `AC0BBStep n` to active blackboard `cfg : List (AC02Formula n)`. -/
def AC0BBStep.next {n : Nat} (cfg : List (AC02Formula n)) (s : AC0BBStep n) :
    List (AC02Formula n) :=
  match s with
  | .erase keep => keep.map (fun i => cfg.getD i (.const false))
  | _ => cfg ++ [s.formula cfg]

/-- Decidable local validity of `AC0BBStep n` at depth bound `d` over `cnf` and `cfg`:
checks premise validity plus XOR-freeness (`hasNoXor = true`) and alternation depth `≤ d`. -/
def AC0BBStep.isValid {n : Nat} (d : Nat) (cnf : CNF n) (cfg : List (AC02Formula n))
    (s : AC0BBStep n) : Bool :=
  let ruleOk : Bool :=
    match s with
    | .hyp c => decide (c ∈ cnf)
    | .axK _ _ | .axS _ _ _ | .axDN _ | .axOrIntro _ _ | .axExFalso _ _ | .andNil => true
    | .mp i j ψ =>
        match cfg[i]?, cfg[j]? with
        | some φ, some (.orList [.neg φ', ψ']) => decide (φ = φ' ∧ ψ = ψ')
        | _, _ => false
    | .andIntro idxs fs =>
        decide (idxs.length = fs.length) &&
        (idxs.zip fs).all (fun p => decide (cfg[p.1]? = some p.2))
    | .andElim i k =>
        match cfg[i]? with
        | some (.andList fs) => decide (k < fs.length)
        | _ => false
    | .andMerge i j =>
        match cfg[i]?, cfg[j]? with
        | some (.andList _), some (.andList _) => true
        | _, _ => false
    | .orIntro fs i k =>
        decide (k < fs.length) && decide (cfg[i]? = some (fs.getD k (.const false)))
    | .orCases i idxs ψ =>
        match cfg[i]? with
        | some (.orList fs) =>
            decide (idxs.length = fs.length) &&
            (idxs.zip fs).all (fun p => decide (cfg[p.1]? = some (p.2.imp ψ)))
        | _ => false
    | .orMapHeadRotate i j =>
        match cfg[i]?, cfg[j]? with
        | some (.orList (φ :: _)), some (.orList [.neg φ', _]) => decide (φ = φ')
        | _, _ => false
    | .orCollapse i =>
        match cfg[i]? with
        | some (.orList (ψ :: rest)) => rest.all (fun f => decide (f = ψ))
        | _ => false
    | .erase keep => decide keep.Nodup && keep.all (fun i => decide (i < cfg.length))
  match s with
  | .erase _ => ruleOk
  | _ =>
      let f := s.formula cfg
      ruleOk && f.hasNoXor && decide (f.depth ≤ d)

/-- Execute `steps : List (AC0BBStep n)` from `cfg`. -/
def ac0BBRun {n : Nat} (cfg : List (AC02Formula n)) :
    List (AC0BBStep n) → List (AC02Formula n)
  | [] => cfg
  | s :: ss => ac0BBRun (s.next cfg) ss

/-- List of all blackboard configurations `[M₀, ..., M_T]` during `steps`. -/
def ac0BBTrace {n : Nat} (cfg : List (AC02Formula n)) :
    List (AC0BBStep n) → List (List (AC02Formula n))
  | [] => [cfg]
  | s :: ss => cfg :: ac0BBTrace (s.next cfg) ss

/-- Sequential validity checker for `AC0BBStep n` at depth bound `d`. -/
def ac0BBValid {n : Nat} (d : Nat) (cnf : CNF n) (cfg : List (AC02Formula n)) :
    List (AC0BBStep n) → Bool
  | [] => true
  | s :: ss => s.isValid d cnf cfg && ac0BBValid d cnf (s.next cfg) ss

/-- `ac0BBRun` distributes over step concatenation. -/
theorem ac0BBRun_append {n : Nat} (cfg : List (AC02Formula n)) (s₁ s₂ : List (AC0BBStep n)) :
    ac0BBRun cfg (s₁ ++ s₂) = ac0BBRun (ac0BBRun cfg s₁) s₂ := by
  induction s₁ generalizing cfg with
  | nil => rfl
  | cons s ss ih => simp only [List.cons_append, ac0BBRun, ih]

/-- `ac0BBValid` splits across step concatenation. -/
theorem ac0BBValid_append {n : Nat} (d : Nat) (cnf : CNF n) (cfg : List (AC02Formula n))
    (s₁ s₂ : List (AC0BBStep n)) :
    ac0BBValid d cnf cfg (s₁ ++ s₂) =
      (ac0BBValid d cnf cfg s₁ && ac0BBValid d cnf (ac0BBRun cfg s₁) s₂) := by
  induction s₁ generalizing cfg with
  | nil => rfl
  | cons s ss ih => simp only [List.cons_append, ac0BBValid, ac0BBRun, ih, Bool.and_assoc]

/-- Final configuration belongs to `ac0BBTrace`. -/
theorem ac0BBRun_mem_trace {n : Nat} (cfg : List (AC02Formula n)) (ss : List (AC0BBStep n)) :
    ac0BBRun cfg ss ∈ ac0BBTrace cfg ss := by
  induction ss generalizing cfg with
  | nil => exact List.mem_cons_self
  | cons s ss ih => exact List.mem_cons_of_mem _ (ih (s.next cfg))

/-- Splitting `ac0BBTrace` across step concatenation. -/
theorem mem_ac0BBTrace_append {n : Nat} (cfg : List (AC02Formula n))
    (s₁ s₂ : List (AC0BBStep n)) {m : List (AC02Formula n)}
    (hm : m ∈ ac0BBTrace cfg (s₁ ++ s₂)) :
    m ∈ ac0BBTrace cfg s₁ ∨ m ∈ ac0BBTrace (ac0BBRun cfg s₁) s₂ := by
  induction s₁ generalizing cfg with
  | nil => exact Or.inr hm
  | cons s ss ih =>
      simp only [List.cons_append, ac0BBTrace] at hm
      rcases List.mem_cons.mp hm with rfl | hrest
      · exact Or.inl List.mem_cons_self
      · rcases ih (s.next cfg) hrest with h1 | h2
        · exact Or.inl (List.mem_cons_of_mem _ h1)
        · exact Or.inr h2

/-- Operational blackboard derivation in depth-`d` pure `AC⁰`-Frege refuting `cnf` by deriving
`.orList []` (`⊥`). -/
structure AC0FregeBlackboardDeriv {n : Nat} (d : Nat) (cnf : CNF n) where
  steps : List (AC0BBStep n)
  valid : ac0BBValid d cnf [] steps = true
  derives_bot : (.orList [] : AC02Formula n) ∈ ac0BBRun [] steps

/-- Formula space of an `AC0FregeBlackboardDeriv`. -/
def AC0FregeBlackboardDeriv.formulaSpace {n d : Nat} {cnf : CNF n}
    (π : AC0FregeBlackboardDeriv d cnf) : Nat :=
  bbTraceMax bbDistinctSpace (ac0BBTrace [] π.steps)

/-- Raw slot formula space of an `AC0FregeBlackboardDeriv`. -/
def AC0FregeBlackboardDeriv.slotFormulaSpace {n d : Nat} {cnf : CNF n}
    (π : AC0FregeBlackboardDeriv d cnf) : Nat :=
  bbTraceMax List.length (ac0BBTrace [] π.steps)

/-- Total symbol space of an `AC0FregeBlackboardDeriv` (`max_t ∑_{φ ∈ M_t} AC02Formula.size φ`). -/
def AC0FregeBlackboardDeriv.totalSymbolSpace {n d : Nat} {cnf : CNF n}
    (π : AC0FregeBlackboardDeriv d cnf) : Nat :=
  bbTraceMax (bbTotalSymSpace AC02Formula.size) (ac0BBTrace [] π.steps)

/-- Raw total symbol space of an `AC0FregeBlackboardDeriv`. -/
def AC0FregeBlackboardDeriv.rawTotalSymbolSpace {n d : Nat} {cnf : CNF n}
    (π : AC0FregeBlackboardDeriv d cnf) : Nat :=
  bbTraceMax (bbRawTotalSymSpace AC02Formula.size) (ac0BBTrace [] π.steps)

/-- Step time of an `AC0FregeBlackboardDeriv`. -/
def AC0FregeBlackboardDeriv.stepTime {n d : Nat} {cnf : CNF n}
    (π : AC0FregeBlackboardDeriv d cnf) : Nat :=
  π.steps.length

/-- `formulaSpace ≤ slotFormulaSpace` for `AC0FregeBlackboardDeriv`. -/
theorem AC0FregeBlackboardDeriv.formulaSpace_le_slot {n d : Nat} {cnf : CNF n}
    (π : AC0FregeBlackboardDeriv d cnf) :
    π.formulaSpace ≤ π.slotFormulaSpace :=
  bbTraceMax_mono bbDistinctSpace List.length bbDistinctSpace_le_length _

/-- `totalSymbolSpace ≤ rawTotalSymbolSpace` for `AC0FregeBlackboardDeriv`. -/
theorem AC0FregeBlackboardDeriv.totalSymbolSpace_le_raw {n d : Nat} {cnf : CNF n}
    (π : AC0FregeBlackboardDeriv d cnf) :
    π.totalSymbolSpace ≤ π.rawTotalSymbolSpace :=
  bbTraceMax_mono (bbTotalSymSpace AC02Formula.size) (bbRawTotalSymSpace AC02Formula.size)
    (bbTotalSymSpace_le_raw AC02Formula.size) _

private theorem ac02Formula_size_pos {n : Nat} (φ : AC02Formula n) : 1 ≤ φ.size := by
  cases φ <;> simp [AC02Formula.size]

/-- `formulaSpace ≤ totalSymbolSpace` for `AC0FregeBlackboardDeriv`. -/
theorem AC0FregeBlackboardDeriv.formulaSpace_le_totalSymbolSpace {n d : Nat} {cnf : CNF n}
    (π : AC0FregeBlackboardDeriv d cnf) :
    π.formulaSpace ≤ π.totalSymbolSpace :=
  bbTraceMax_mono bbDistinctSpace (bbTotalSymSpace AC02Formula.size)
    (bbDistinctSpace_le_totalSymSpace AC02Formula.size ac02Formula_size_pos) _

private theorem ac02EvalAnd_append {n : Nat} (a : Assignment n) (fs gs : List (AC02Formula n)) :
    AC02Formula.eval.evalAnd a (fs ++ gs) =
      (AC02Formula.eval.evalAnd a fs && AC02Formula.eval.evalAnd a gs) := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [AC02Formula.eval.evalAnd, ih, Bool.and_assoc]

private theorem ac02EvalOr_append {n : Nat} (a : Assignment n) (fs gs : List (AC02Formula n)) :
    AC02Formula.eval.evalOr a (fs ++ gs) =
      (AC02Formula.eval.evalOr a fs || AC02Formula.eval.evalOr a gs) := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [AC02Formula.eval.evalOr, ih, Bool.or_assoc]

private theorem ac02EvalOr_of_getD {n : Nat} (a : Assignment n) :
    ∀ (l : List (AC02Formula n)) (idx : Nat), idx < l.length →
      (l.getD idx (.const false)).eval a = true → AC02Formula.eval.evalOr a l = true
  | [], _, hlt, _ => nomatch hlt
  | _ :: xs, 0, _, hev => by simp only [AC02Formula.eval.evalOr, Bool.or_eq_true]; exact Or.inl hev
  | _ :: xs, idx + 1, hlt, hev => by
      simp only [AC02Formula.eval.evalOr, Bool.or_eq_true]
      exact Or.inr (ac02EvalOr_of_getD a xs idx (Nat.lt_of_succ_lt_succ hlt) hev)

/-- Every formula appearing in a valid `AC0BBStep` trace has `hasNoXor = true` and `depth ≤ d`. -/
theorem ac0BB_hasNoXor_and_depth_le {n d : Nat} {cnf : CNF n}
    (cfg : List (AC02Formula n)) (ss : List (AC0BBStep n))
    (hv : ac0BBValid d cnf cfg ss = true)
    (hinit : ∀ φ ∈ cfg, φ.hasNoXor = true ∧ φ.depth ≤ d) :
    ∀ m ∈ ac0BBTrace cfg ss, ∀ φ ∈ m, φ.hasNoXor = true ∧ φ.depth ≤ d := by
  induction ss generalizing cfg with
  | nil =>
      intro m hm φ hφ
      simp only [ac0BBTrace, List.mem_singleton] at hm; subst hm; exact hinit φ hφ
  | cons s ss ih =>
      intro m hm φ hφ
      simp only [ac0BBValid, Bool.and_eq_true] at hv
      simp only [ac0BBTrace, List.mem_cons] at hm
      rcases hm with rfl | htail
      · exact hinit φ hφ
      · refine ih (s.next cfg) hv.2 (fun ψ hψ => ?_) m htail φ hφ
        cases s with
        | erase keep =>
            have hs' := hv.1
            simp only [AC0BBStep.isValid, Bool.and_eq_true, List.all_eq_true,
              decide_eq_true_eq] at hs'
            exact hinit ψ (mem_map_getD_of_lt hs'.2 hψ)
        | _ =>
            have hs' := hv.1; dsimp only [AC0BBStep.isValid] at hs'
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hs'
            dsimp only [AC0BBStep.next] at hψ
            rcases List.mem_append.mp hψ with h1 | h2
            · exact hinit ψ h1
            · obtain rfl := List.mem_singleton.mp h2; exact ⟨hs'.1.2, hs'.2⟩

private theorem ac0BBStep_formula_sound {n d : Nat} {cnf : CNF n} {cfg : List (AC02Formula n)}
    {s : AC0BBStep n} (hs : s.isValid d cnf cfg = true) {a : Assignment n}
    (ha : cnf.eval a = true) (hcfg : ∀ φ ∈ cfg, φ.eval a = true)
    (hne : ∀ keep, s ≠ .erase keep) :
    (s.formula cfg).eval a = true := by
  dsimp only [AC0BBStep.isValid] at hs
  cases s with
  | erase keep => exact absurd rfl (hne keep)
  | hyp c =>
      simp only [Bool.and_eq_true] at hs
      dsimp only [AC0BBStep.formula, AC0BBStep.outFormula]; rw [clauseToAC02_eval]
      exact (CNF.eval_eq_true_iff cnf a).mp ha c (of_decide_eq_true hs.1.1)
  | axK A B =>
      dsimp only [AC0BBStep.formula, AC0BBStep.outFormula]; simp only [AC02Formula.eval_imp]
      cases A.eval a <;> cases B.eval a <;> rfl
  | axS A B C =>
      dsimp only [AC0BBStep.formula, AC0BBStep.outFormula]; simp only [AC02Formula.eval_imp]
      cases A.eval a <;> cases B.eval a <;> cases C.eval a <;> rfl
  | axDN A =>
      dsimp only [AC0BBStep.formula, AC0BBStep.outFormula]
      simp only [AC02Formula.eval_imp, AC02Formula.eval]; cases A.eval a <;> rfl
  | axOrIntro fs k =>
      dsimp only [AC0BBStep.formula, AC0BBStep.outFormula]
      by_cases hk : k < fs.length
      · simp only [hk, ↓reduceIte, AC02Formula.eval_imp, AC02Formula.eval]
        cases hlk : (fs.getD k (.const false)).eval a
        · rfl
        · simp only [Bool.not_true, Bool.false_or]; exact ac02EvalOr_of_getD a fs k hk hlk
      · simp only [hk, ↓reduceIte, AC02Formula.eval]
  | axExFalso α β =>
      dsimp only [AC0BBStep.formula, AC0BBStep.outFormula]
      simp only [AC02Formula.eval_imp, AC02Formula.eval]
      cases α.eval a <;> cases β.eval a <;> rfl
  | mp i j ψ =>
      simp only [Bool.and_eq_true] at hs
      have hr := hs.1.1
      dsimp only [AC0BBStep.formula, AC0BBStep.outFormula]
      rcases hi : cfg[i]? with _ | φ0 <;> rcases hj : cfg[j]? with _ | φ1 <;>
        (simp only [hi, hj] at hr; try cases hr)
      cases φ1 with
        | orList gs =>
            cases gs with
            | nil => cases hr
            | cons g0 gs0 =>
                cases g0 with
                | neg φ0' =>
                    cases gs0 with
                    | nil => cases hr
                    | cons ψ' gs1 =>
                        cases gs1 with
                        | nil =>
                            simp only [decide_eq_true_eq] at hr
                            obtain ⟨rfl, rfl⟩ := hr
                            have h1 := hcfg _ (List.mem_of_getElem? hi)
                            have h2 := hcfg _ (List.mem_of_getElem? hj)
                            simp only [AC02Formula.eval, AC02Formula.eval.evalOr] at h2
                            rw [h1] at h2
                            simpa using h2
                        | cons _ _ => cases hr
                | _ => cases hr
        | _ => cases hr
  | andIntro idxs fs =>
      simp only [Bool.and_eq_true] at hs
      have hr := hs.1.1
      dsimp only [AC0BBStep.formula, AC0BBStep.outFormula, AC02Formula.eval]
      have hlen : idxs.length = fs.length := of_decide_eq_true hr.1
      have hall := List.all_eq_true.mp hr.2
      have hAnd : ∀ (xs : List Nat) (ys : List (AC02Formula n)),
          xs.length = ys.length →
          (∀ p ∈ xs.zip ys, decide (cfg[p.1]? = some p.2) = true) →
          AC02Formula.eval.evalAnd a ys = true := by
        intro xs
        induction xs with
        | nil =>
            intro ys hlen' _
            cases ys with
            | nil => rfl
            | cons _ _ => simp at hlen'
        | cons x xs ih =>
            intro ys hlen' hall'
            cases ys with
            | nil => simp at hlen'
            | cons y ys =>
                simp only [AC02Formula.eval.evalAnd, Bool.and_eq_true]
                have hp : (x, y) ∈ (x :: xs).zip (y :: ys) := List.mem_cons_self
                have hx := of_decide_eq_true (hall' (x, y) hp)
                exact ⟨hcfg y (List.mem_of_getElem? hx),
                  ih ys (Nat.succ.inj hlen') fun p hp' => hall' p (List.mem_cons_of_mem _ hp')⟩
      exact hAnd idxs fs hlen hall
  | andElim i k =>
      simp only [Bool.and_eq_true] at hs
      have hr := hs.1.1
      dsimp only [AC0BBStep.formula, AC0BBStep.outFormula]
      rcases hi : cfg[i]? with _ | φ0
      · simp [hi] at hr
      · cases φ0 with
        | andList fs =>
            simp only [hi, decide_eq_true_eq] at hr
            have h1 := hcfg _ (List.mem_of_getElem? hi)
            rw [AC02Formula.eval] at h1
            have aux : ∀ (l : List (AC02Formula n)) (idx : Nat), idx < l.length →
                AC02Formula.eval.evalAnd a l = true →
                (l.getD idx (.const false)).eval a = true := by
              intro l
              induction l with
              | nil => intro idx hlt; cases hlt
              | cons x xs ih =>
                  intro idx hlt hev
                  simp only [AC02Formula.eval.evalAnd, Bool.and_eq_true] at hev
                  cases idx with
                  | zero => exact hev.1
                  | succ idx' => exact ih idx' (Nat.lt_of_succ_lt_succ hlt) hev.2
            exact aux fs k hr h1
        | _ => simp [hi] at hr
  | andNil => rfl
  | andMerge i j =>
      simp only [Bool.and_eq_true] at hs
      have hr := hs.1.1
      dsimp only [AC0BBStep.formula, AC0BBStep.outFormula]
      rcases hi : cfg[i]? with _ | φ0 <;> rcases hj : cfg[j]? with _ | φ1
      · simp [hi, hj] at hr
      · simp [hi, hj] at hr
      · simp [hi, hj] at hr
      · cases φ0 with
        | andList fs =>
            cases φ1 with
            | andList gs =>
                have h1 := hcfg _ (List.mem_of_getElem? hi)
                have h2 := hcfg _ (List.mem_of_getElem? hj)
                simp only [AC02Formula.eval] at h1 h2 ⊢
                rw [ac02EvalAnd_append, h1, h2]
                rfl
            | _ => simp [hi, hj] at hr
        | _ => simp [hi, hj] at hr
  | orIntro fs i k =>
      simp only [Bool.and_eq_true] at hs
      have hr := hs.1.1; dsimp only [AC0BBStep.formula, AC0BBStep.outFormula]
      rw [decide_eq_true_eq, decide_eq_true_eq] at hr
      have h1 := hcfg _ (List.mem_of_getElem? hr.2)
      rw [AC02Formula.eval]
      exact ac02EvalOr_of_getD a fs k hr.1 h1
  | orCases i idxs ψ =>
      simp only [Bool.and_eq_true] at hs
      have hr := hs.1.1; dsimp only [AC0BBStep.formula, AC0BBStep.outFormula]
      rcases hi : cfg[i]? with _ | φ0 <;> (simp only [hi] at hr; try cases hr)
      cases φ0 with
      | orList fs =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
          have h1 := hcfg _ (List.mem_of_getElem? hi); rw [AC02Formula.eval] at h1
          have aux : ∀ (xs : List Nat) (ys : List (AC02Formula n)), xs.length = ys.length →
              (∀ p ∈ xs.zip ys, decide (cfg[p.1]? = some (p.2.imp ψ)) = true) →
              AC02Formula.eval.evalOr a ys = true → ψ.eval a = true := by
            intro xs
            induction xs with
            | nil => intro ys hlen' _ hev; cases ys with | nil => cases hev | cons _ _ => simp at hlen'
            | cons x xs ih =>
                intro ys hlen' hall' hev
                cases ys with
                | nil => simp at hlen'
                | cons y ys =>
                    simp only [AC02Formula.eval.evalOr, Bool.or_eq_true] at hev
                    rcases hev with hy | hys
                    · have hxy := hcfg _ (List.mem_of_getElem?
                        (of_decide_eq_true (hall' (x, y) List.mem_cons_self)))
                      rw [AC02Formula.eval_imp, hy] at hxy; simpa using hxy
                    · exact ih ys (Nat.succ.inj hlen') (fun p hp' => hall' p (List.mem_cons_of_mem _ hp')) hys
          exact aux idxs fs hr.1 (List.all_eq_true.mp hr.2) h1
      | _ => cases hr
  | orMapHeadRotate i j =>
      simp only [Bool.and_eq_true] at hs
      have hr := hs.1.1; dsimp only [AC0BBStep.formula]
      rcases hi : cfg[i]? with _ | φ0 <;> rcases hj : cfg[j]? with _ | φ1 <;>
        (simp only [hi, hj] at hr; try cases hr)
      cases φ0 with
      | orList fs0 =>
          cases fs0 with
          | nil => cases hr
          | cons φ0 fs =>
              cases φ1 with
              | orList gs =>
                  cases gs with
                  | nil => cases hr
                  | cons g0 gs0 =>
                      cases g0 with
                      | neg φ0' =>
                          cases gs0 with
                          | nil => cases hr
                          | cons ψ gs1 =>
                              cases gs1 with
                              | nil =>
                                  simp only [decide_eq_true_eq] at hr; subst hr
                                  have h1 := hcfg _ (List.mem_of_getElem? hi)
                                  have h2 := hcfg _ (List.mem_of_getElem? hj)
                                  simp only [AC02Formula.eval, AC02Formula.eval.evalOr,
                                    Bool.or_false, Bool.or_eq_true] at h1 h2 ⊢
                                  rw [ac02EvalOr_append]
                                  rcases h1 with hφ | hfs
                                  · rw [hφ] at h2; simp only [Bool.not_true, false_or] at h2
                                    rcases h2 with hbad | hok
                                    · cases hbad
                                    · exact Bool.or_eq_true _ _ |>.mpr (Or.inr
                                        (by simp [AC02Formula.eval.evalOr, hok]))
                                  · exact Bool.or_eq_true _ _ |>.mpr (Or.inl hfs)
                              | cons _ _ => cases hr
                      | _ => cases hr
              | _ => cases hr
      | _ => cases hr
  | orCollapse i =>
      simp only [Bool.and_eq_true] at hs
      have hr := hs.1.1
      dsimp only [AC0BBStep.formula, AC0BBStep.outFormula]
      rcases hi : cfg[i]? with _ | φ0
      · simp [hi] at hr
      · cases φ0 with
        | orList fs0 =>
            cases fs0 with
            | nil => simp [hi] at hr
            | cons ψ rest =>
                simp only [hi, List.all_eq_true, decide_eq_true_eq] at hr
                have h1 := hcfg _ (List.mem_of_getElem? hi)
                simp only [AC02Formula.eval, AC02Formula.eval.evalOr, Bool.or_eq_true] at h1
                rcases h1 with hψ | hrest
                · exact hψ
                · have aux : ∀ (l : List (AC02Formula n)), (∀ f ∈ l, f = ψ) →
                      AC02Formula.eval.evalOr a l = true → ψ.eval a = true := by
                    intro l hl hev
                    induction l with
                    | nil => cases hev
                    | cons x xs ih =>
                        simp only [AC02Formula.eval.evalOr, Bool.or_eq_true] at hev
                        rcases hev with hx | hxs
                        · rw [hl x List.mem_cons_self] at hx; exact hx
                        · exact ih (fun f hf => hl f (List.mem_cons_of_mem _ hf)) hxs
                  exact aux rest hr hrest
        | _ => simp [hi] at hr

/-- Soundness of a single `AC0BBStep n`. -/
theorem AC0BBStep.sound {n d : Nat} {cnf : CNF n} {cfg : List (AC02Formula n)}
    {s : AC0BBStep n} (hs : s.isValid d cnf cfg = true) {a : Assignment n}
    (ha : cnf.eval a = true) (hcfg : ∀ φ ∈ cfg, φ.eval a = true) :
    ∀ φ ∈ s.next cfg, φ.eval a = true := by
  intro φ hφ
  cases hErase : s with
  | erase keep =>
      rw [hErase] at hs hφ
      simp only [AC0BBStep.isValid, Bool.and_eq_true, List.all_eq_true,
        decide_eq_true_eq] at hs
      exact hcfg φ (mem_map_getD_of_lt hs.2 hφ)
  | _ =>
      have hne : ∀ keep, s ≠ .erase keep := fun keep h => by rw [h] at hErase; cases hErase
      have hNext : s.next cfg = cfg ++ [s.formula cfg] := by
        cases s with
        | erase keep => exact absurd rfl (hne keep)
        | _ => rfl
      rw [hNext] at hφ
      rcases List.mem_append.mp hφ with h1 | h2
      · exact hcfg φ h1
      · obtain rfl := List.mem_singleton.mp h2
        exact ac0BBStep_formula_sound hs ha hcfg hne

/-- **Unconditional Choice-Free Soundness of `AC0FregeBlackboardDeriv` (`[propext, Quot.sound]`):**
any valid `AC0FregeBlackboardDeriv d cnf` certifies `cnf.Unsatisfiable`. -/
theorem ac0FregeBlackboard_sound {n d : Nat} {cnf : CNF n}
    (π : AC0FregeBlackboardDeriv d cnf) : cnf.Unsatisfiable := by
  intro a
  cases ha : cnf.eval a with
  | false => rfl
  | true =>
      exfalso
      have hrun : ∀ (cfg : List (AC02Formula n)) (ss : List (AC0BBStep n)),
          ac0BBValid d cnf cfg ss = true →
          (∀ φ ∈ cfg, φ.eval a = true) →
          ∀ φ ∈ ac0BBRun cfg ss, φ.eval a = true := by
        intro cfg ss
        induction ss generalizing cfg with
        | nil => intro _ hcfg φ hφ; exact hcfg φ hφ
        | cons s ss ih =>
            intro hv hcfg φ hφ
            simp only [ac0BBValid, Bool.and_eq_true] at hv
            exact ih (s.next cfg) hv.2 (AC0BBStep.sound hv.1 ha hcfg) φ hφ
      have hbot := hrun [] π.steps π.valid (fun _ h => by cases h) (.orList []) π.derives_bot
      cases hbot

private def ac02StepToBB {n : Nat} (prev : List (AC02Formula n)) (s : AC02Step n) : AC0BBStep n :=
  match s with
  | .hyp c => .hyp c
  | .axK φ ψ => .axK φ ψ
  | .axS φ ψ χ => .axS φ ψ χ
  | .axDN φ => .axDN φ
  | .mp i j => .mp i j (s.formula prev)
  | .andIntro idxs fs => .andIntro idxs fs
  | .andElim i k => .andElim i k
  | .orIntro fs i k => .orIntro fs i k
  | .orCases i idxs ψ => .orCases i idxs ψ
  | .axOrIntro fs k => .axOrIntro fs k
  | .axExFalso α β => .axExFalso α β
  | _ => .andNil

private theorem ac02_noXor_step_compat {n : Nat} (cnf : CNF n) (prev : List (AC02Formula n))
    (s : AC02Step n) (hsv : s.isValid cnf prev = true) (hnx : (s.formula prev).hasNoXor = true) :
    (ac02StepToBB prev s).formula prev = s.formula prev ∧
    (ac02StepToBB prev s).next prev = prev ++ [s.formula prev] ∧
    (∀ d, (s.formula prev).depth ≤ d → (ac02StepToBB prev s).isValid d cnf prev = true) := by
  cases s with
  | hyp c =>
      refine ⟨rfl, rfl, fun d hd => ?_⟩
      simp only [ac02StepToBB, AC0BBStep.isValid, AC0BBStep.formula, AC0BBStep.outFormula,
        Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨of_decide_eq_true hsv, hnx⟩, decide_eq_true hd⟩
  | axK φ ψ | axS φ ψ _ | axDN φ | axOrIntro _ _ | axExFalso _ _ =>
      refine ⟨rfl, rfl, fun d hd => ?_⟩
      simp only [ac02StepToBB, AC0BBStep.isValid, AC0BBStep.formula, AC0BBStep.outFormula,
        Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨trivial, hnx⟩, decide_eq_true hd⟩
  | andElim _ _ | orCases _ _ _ =>
      refine ⟨rfl, rfl, fun d hd => ?_⟩
      simp only [ac02StepToBB, AC0BBStep.isValid, AC0BBStep.formula, AC0BBStep.outFormula,
        Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hsv, hnx⟩, decide_eq_true hd⟩
  | mp i j =>
      refine ⟨rfl, rfl, fun d hd => ?_⟩
      simp only [ac02StepToBB, AC0BBStep.isValid, AC0BBStep.formula, AC0BBStep.outFormula,
        Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨?_, hnx⟩, decide_eq_true hd⟩
      dsimp only [AC02Step.isValid] at hsv
      dsimp only [AC02Step.formula]
      rcases Option.eq_none_or_eq_some (prev[i]?) with hi | ⟨φ0, hi⟩ <;>
        rcases Option.eq_none_or_eq_some (prev[j]?) with hj | ⟨φ1, hj⟩ <;>
        simp only [hi, hj] at hsv ⊢
      · cases hsv
      · cases hsv
      · cases hsv
      · cases φ1 with
        | orList gs =>
            cases gs with
            | nil => cases hsv
            | cons g0 gs0 =>
                cases g0 with
                | neg φ0' =>
                    cases gs0 with
                    | nil => cases hsv
                    | cons ψ' gs1 =>
                        cases gs1 with
                        | nil => simp only [decide_eq_true_eq] at hsv ⊢; exact ⟨hsv, trivial⟩
                        | cons _ _ => cases hsv
                | _ => cases hsv
        | _ => cases hsv
  | andIntro idxs fs =>
      refine ⟨rfl, rfl, fun d hd => ?_⟩
      simp only [ac02StepToBB, AC0BBStep.isValid, AC0BBStep.formula, AC0BBStep.outFormula,
        Bool.and_eq_true, decide_eq_true_eq]
      dsimp only [AC02Step.isValid] at hsv; rw [Bool.and_eq_true, decide_eq_true_eq] at hsv
      exact ⟨⟨hsv, hnx⟩, decide_eq_true hd⟩
  | orIntro fs i k =>
      refine ⟨rfl, rfl, fun d hd => ?_⟩
      simp only [ac02StepToBB, AC0BBStep.isValid, AC0BBStep.formula, AC0BBStep.outFormula,
        Bool.and_eq_true, decide_eq_true_eq]
      dsimp only [AC02Step.isValid] at hsv
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hsv
      exact ⟨⟨hsv, hnx⟩, decide_eq_true hd⟩
  | xorNil =>
      suffices False by contradiction
      simp [AC02Step.formula, AC02Formula.hasNoXor] at hnx
  | xorPairIntro α β s₁ s₂ | xorPairElim α β s₁ s₂ =>
      suffices False by contradiction
      simp only [AC02Step.formula, AC02Formula.imp, AC02Formula.hasNoXor,
        AC02Formula.hasNoXor.allNoXor, Bool.and_eq_true, Bool.and_true] at hnx
      by_cases h : s₁ = s₂ <;> simp [xorEqFormula, h, AC02Formula.hasNoXor] at hnx
  | xorCombine i j =>
      suffices False by contradiction
      dsimp only [AC02Step.isValid] at hsv; dsimp only [AC02Step.formula] at hnx
      rcases h1 : prev[i]? with _ | f₁
      · simp only [h1] at hsv; cases hsv
      · rcases h2 : prev[j]? with _ | f₂
        · simp only [h1, h2] at hsv; cases hsv
        · rcases ha1 : asXorEq f₁ with _ | ⟨fs, r₁⟩
          · simp only [h1, h2, ha1] at hsv; cases hsv
          · rcases ha2 : asXorEq f₂ with _ | ⟨gs, r₂⟩
            · simp only [h1, h2, ha1, ha2] at hsv; cases hsv
            · simp only [h1, h2, ha1, ha2] at hnx
              by_cases h : xor r₁ r₂ = true <;> simp [xorEqFormula, h, AC02Formula.hasNoXor] at hnx
  | xorMod2 i gs =>
      suffices False by contradiction
      dsimp only [AC02Step.isValid] at hsv; dsimp only [AC02Step.formula] at hnx
      rcases h1 : prev[i]? with _ | f
      · simp only [h1] at hsv; cases hsv
      · rcases ha1 : asXorEq f with _ | ⟨fst, r⟩
        · simp only [h1, ha1] at hsv; cases hsv
        · simp only [h1, ha1] at hnx
          cases r <;> simp [xorEqFormula, AC02Formula.hasNoXor] at hnx
  | axXorSingleton α b =>
      suffices False by contradiction
      simp only [AC02Step.formula, AC02Formula.imp, AC02Formula.hasNoXor,
        AC02Formula.hasNoXor.allNoXor, Bool.and_eq_true] at hnx
      cases b <;> simp [xorEqFormula, AC02Formula.hasNoXor] at hnx
  | axXorCombine fs gs r₁ r₂ =>
      suffices False by contradiction
      simp only [AC02Step.formula, AC02Formula.imp, AC02Formula.hasNoXor,
        AC02Formula.hasNoXor.allNoXor, Bool.and_eq_true] at hnx
      by_cases h : r₁ = r₂ <;> simp [xorEqFormula, h, AC02Formula.hasNoXor] at hnx

private theorem ac02_mem_foldl_max_depth {n : Nat} {xs : List (AC02Formula n)} {x : AC02Formula n}
    (hx : x ∈ xs) (init : Nat) :
    x.depth ≤ xs.foldl (fun acc φ => max acc φ.depth) init := by
  have hi : ∀ (l : List (AC02Formula n)) (a : Nat), a ≤ l.foldl (fun acc φ => max acc φ.depth) a := by
    intro l
    induction l with
    | nil => intro a; exact le_refl a
    | cons y ys ihy => intro a; exact le_trans (le_max_left a y.depth) (ihy (max a y.depth))
  induction xs generalizing init with
  | nil => cases hx
  | cons y ys ih =>
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact le_trans (le_max_right init x.depth) (hi ys (max init x.depth))
      · exact ih hmem (max init y.depth)

private theorem ac02_sum_map_size_le_foldl {n : Nat} (xs : List (AC02Formula n)) (init : Nat) :
    init + (xs.map AC02Formula.size).sum ≤ xs.foldl (fun acc φ => acc + φ.size) init := by
  induction xs generalizing init with
  | nil => simp
  | cons y ys ih =>
      simp only [List.map_cons, List.sum_cons, List.foldl_cons]
      have h1 := ih (init + y.size)
      omega

private def ac02StepsToAC0BB {n d : Nat} {cnf : CNF n} :
    ∀ (ss : List (AC02Step n)) (prev : List (AC02Formula n)),
      ac02StepsValid cnf prev ss = true →
      (ac02Run prev ss).all AC02Formula.hasNoXor = true →
      (∀ φ ∈ ac02Run prev ss, φ.depth ≤ d) →
      { out : List (AC0BBStep n) //
        out.length = ss.length ∧
        ac0BBValid d cnf prev out = true ∧
        ac0BBRun prev out = ac02Run prev ss ∧
        (∀ m ∈ ac0BBTrace prev out,
          m.length ≤ prev.length + ss.length ∧
          bbRawTotalSymSpace AC02Formula.size m ≤
            bbRawTotalSymSpace AC02Formula.size prev +
              ((ac02Run prev ss).drop prev.length |>.map AC02Formula.size).sum) }
  | [], prev, _, _, _ =>
      ⟨[], rfl, rfl, rfl, fun m hm => by
        simp only [ac0BBTrace, List.mem_singleton] at hm
        subst hm
        simp⟩
  | s :: ss, prev, hv, hnx, hd =>
      have hv' : s.isValid cnf prev = true ∧
          ac02StepsValid cnf (prev ++ [s.formula prev]) ss = true :=
        Bool.and_eq_true _ _ |>.mp hv
      have hsMem : s.formula prev ∈ ac02Run prev (s :: ss) := by
        have aux : ∀ (ts : List (AC02Step n)) (p : List (AC02Formula n)),
            ∀ x ∈ p, x ∈ ac02Run p ts := by
          intro ts
          induction ts with
          | nil => intro p x hx; exact hx
          | cons t ts iht =>
              intro p x hx
              exact iht _ _ (List.mem_append_left _ hx)
        exact aux ss (prev ++ [s.formula prev]) _ (by simp [ac02Run])
      have hsnx : (s.formula prev).hasNoXor = true := List.all_eq_true.mp hnx _ hsMem
      have hsd : (s.formula prev).depth ≤ d := hd _ hsMem
      have hcmp := ac02_noXor_step_compat cnf prev s hv'.1 hsnx
      let tail := ac02StepsToAC0BB ss (prev ++ [s.formula prev]) hv'.2 hnx hd
      ⟨ac02StepToBB prev s :: tail.1,
        by simp [tail.2.1],
        by simp only [ac0BBValid, Bool.and_eq_true, hcmp.2.1]; exact ⟨hcmp.2.2 d hsd, tail.2.2.1⟩,
        by simp only [ac0BBRun, hcmp.2.1]; exact tail.2.2.2.1,
        fun m hm => by
          simp only [ac0BBTrace, List.mem_cons] at hm
          rcases hm with rfl | hmem
          · exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
          · rw [hcmp.2.1] at hmem
            have ht := tail.2.2.2.2 m hmem
            have hprefix : ∀ (ts : List (AC02Step n)) (p : List (AC02Formula n)),
                ∃ ext, ac02Run p ts = p ++ ext := by
              intro ts
              induction ts with
              | nil => intro p; exact ⟨[], by simp [ac02Run]⟩
              | cons t ts iht =>
                  intro p
                  obtain ⟨ext, hext⟩ := iht (p ++ [t.formula p])
                  exact ⟨t.formula p :: ext, by simpa [ac02Run, List.append_assoc] using hext⟩
            obtain ⟨ext, hext⟩ := hprefix ss (prev ++ [s.formula prev])
            have hdropEq : (ac02Run prev (s :: ss)).drop prev.length =
                s.formula prev :: ext := by
              change (ac02Run (prev ++ [s.formula prev]) ss).drop prev.length = _
              rw [hext, List.append_assoc, List.drop_left]
              rfl
            have hdropTail : (ac02Run (prev ++ [s.formula prev]) ss).drop
                (prev ++ [s.formula prev]).length = ext := by
              rw [hext, List.drop_left]
            rw [hdropTail] at ht
            rw [hdropEq]
            simp only [bbRawTotalSymSpace, List.length_append, List.length_cons,
              List.length_nil, List.map_append, List.map_cons, List.map_nil,
              List.sum_append, List.sum_cons, List.sum_nil] at ht ⊢
            exact ⟨by omega, by omega⟩⟩

/-- Embed any pure `AC⁰`-Frege proof `AC0BoundedProof cnf d` into `AC0FregeBlackboardDeriv d cnf`
preserving exact depth `d`, `stepTime = π.proof.proof.stepCount`, and `totalSymbolSpace ≤ π.proof.proof.symbolSize`. -/
def ac0BoundedProofToAC0BB {n d : Nat} {cnf : CNF n} (π : AC0BoundedProof cnf d) :
    { b : AC0FregeBlackboardDeriv d cnf //
      b.stepTime = π.proof.proof.stepCount ∧
      b.formulaSpace ≤ π.proof.proof.stepCount ∧
      b.totalSymbolSpace ≤ π.proof.proof.symbolSize } :=
  have hdAll : ∀ φ ∈ ac02Run [] π.proof.proof.steps, φ.depth ≤ d := fun φ hφ =>
    Nat.le_trans (ac02_mem_foldl_max_depth hφ 0) π.proof.depth_le
  let res := ac02StepsToAC0BB π.proof.proof.steps [] π.proof.proof.valid π.no_xor hdAll
  have hbot : (.orList [] : AC02Formula n) ∈ ac0BBRun [] res.1 := by
    rw [res.2.2.2.1]
    have hpos : 0 < π.proof.proof.steps.length := List.length_pos_of_ne_nil π.proof.proof.nonempty
    have hlt : π.proof.proof.steps.length - 1 < (ac02Run [] π.proof.proof.steps).length := by
      rw [ac02Run_length, List.length_nil, Nat.zero_add]; exact Nat.sub_lt hpos Nat.one_pos
    let run := ac02Run [] π.proof.proof.steps
    have hget : run[π.proof.proof.steps.length - 1]'hlt = .orList [] := by
      rw [← bbGetD_eq_getElem _ hlt (.const true)]; exact π.proof.proof.last_bot
    rw [← hget]; exact List.getElem_mem hlt
  let b : AC0FregeBlackboardDeriv d cnf :=
    { steps := res.1, valid := res.2.2.1, derives_bot := hbot }
  have hsym : b.rawTotalSymbolSpace ≤ π.proof.proof.symbolSize := by
    apply bbTraceMax_le
    intro m hm
    have ht := (res.2.2.2.2 m hm).2
    simp only [bbRawTotalSymSpace, List.map_nil, List.sum_nil, List.drop_zero, Nat.zero_add] at ht
    have hsum : ((ac02Run [] π.proof.proof.steps).map AC02Formula.size).sum ≤
        π.proof.proof.symbolSize := by
      have hfold := ac02_sum_map_size_le_foldl (ac02Run [] π.proof.proof.steps) 0
      dsimp only [AC02Proof.symbolSize]; omega
    exact Nat.le_trans ht hsum
  have hslot : b.slotFormulaSpace ≤ π.proof.proof.stepCount := by
    apply bbTraceMax_le
    intro m hm
    simpa [AC02Proof.stepCount] using (res.2.2.2.2 m hm).1
  ⟨b, res.2.1, Nat.le_trans b.formulaSpace_le_slot hslot,
    Nat.le_trans b.totalSymbolSpace_le_raw hsym⟩

end PNP.BlackboardFregeSpaceCore
