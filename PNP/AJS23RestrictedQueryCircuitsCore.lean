/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PNP.AJS23MonotoneDecisionTreeCore
import PNP.AJS23QueryHierarchyTheorem
import PNP.ThresholdAndNaturalProofsFrontier
import PNP.AC0ParityLowerBound
import PNP.AC0DepthHierarchyHRST17Atlas
import PNP.ConstructiveKarpLipton
import PNP.ABO84ProbAC0CircuitCore
import PNP.ABO84RandomizedAC0CollapseTheorem

/-!
# Restricted-Query Monotone Decision Trees, `TC⁰`, & Randomized `RDT(mon-AC⁰)` (`AJS23` `§3`, `§8.4`)

Formalizes Section `3.2` (`Lemma 3.2`, `Prop 3.3`) and the probabilistic/rational part of Section
`8.4` (all three `RMDT` normal forms, weighted `RQTree` path reductions for `Thm 8.4`, and
`ajs23_thm8_5` showing `RDT_{O(log n)}(mon-AC⁰) ⊆ AC⁰` via `ABO84`) of Amireddy, Jayasurya, &
Sarma, *Power of Decision Trees with Monotone Queries* (`https://arxiv.org/abs/2301.00136`,
*COCOON '20*, `https://doi.org/10.1007/978-3-030-58150-3_23`); Sections `8.1`–`8.3` (`Prop 8.1`–`8.3`,
`Lemma 8.1`, `Thm 1.2`, `App A.2`, `Thm 1.3`, `Thm 8.3`), `Thm 8.4`, and the Mathlib-free
`BinaryMachine` atlas live in `PNP.AJS23MonotoneQueryComplexityAtlas`:

1. **Monotone `TC⁰` Decompositions (`Lemma 3.2`, `Prop 3.3`):**
   - `dualTC0` pushes negations and negative `.ltf` weights to `2 * n` dual-rail input wires
     without increasing `TC0Circuit.depth`.
   - `ajs23_lemma3_2` decomposes every well-formed `TC0Circuit` of depth `d` into a
     length-`2 * (n + 1)` monotone-`TC⁰` `IsBoundaryChain` of depth `≤ d + 2`.
   - `ajs23_prop3_3` converts any even-length `IsBoundaryChain` into a unit-signed threshold
     gate (`1 ≤ ∑ (-1)^i · f_i`) and derives `InTC0` for poly-size `mon-TC⁰` boundary chains.
2. **Randomized `RMDT` Normal Forms & `RDT_{O(log n)}(mon-AC⁰) ⊆ AC⁰` (`AJS23` `§8.4`):**
   - `ajs23_rmdt_normal_forms` constructs all three normal forms (`IsUniformRandDepth`,
     `IsCompleteBinary`, `IsRandOnTop`) preserving exact `probOne`, `queryDepth`, and `AllQueries`.
   - `RQTree.weightedOnePaths_spec` & `RQTree.weightedOnePaths_threshold_iff` provide exact
     integer-weighted `3 * 2^(h-r)` path reductions consumed by `ajs23_thm8_4`.
   - `ajs23_thm8_5` compiles any `O(log n)`-height `RQTree (AC0Circ n)` into `ProbAC0` matching
     exact `probOne = accProb` and collapses `InBPPAC0 L` to `InAC0 L` via `abo84_inBPPAC0_eq_inAC0`.
-/

set_option autoImplicit false

namespace PNP.AJS23RestrictedQueryCircuitsCore

open PNP.FiniteSearch (Assignment)
open PNP.MonotoneKWAndRazborovBarrier (allAssignments)
open PNP.AJS23MonotoneDecisionTreeCore (MDT RMDT leVec leVec_iff wtVec wtVec_le IsMonotoneFn
  isMonotoneFn_const isMonotoneFn_and isMonotoneFn_or IsBoundaryChain evalBoundaryDNF)
open PNP.AJS23QueryHierarchyTheorem
open PNP.ABO84ProbAC0CircuitCore
open PNP.ABO84RandomizedAC0CollapseTheorem (evalWordCirc InAC0 InBPPAC0 abo84_inBPPAC0_eq_inAC0)
open ThresholdAndNaturalProofsFrontier (TC0GateOp TC0Circuit ltfWireSum intSum intSum_nil
  intSum_cons intSum_append intSum_congr finRange_intSum_eq_range tc0EvalGates tc0Depths
  tc0GateDepth)
open AC0ParityLowerBound (AC0GateOp AC0Circuit)

/-- Binary word type alias matching `OracleCircuit.Word`. -/
abbrev Word := OracleCircuit.Word

/-! ## Word / Assignment Conversion & List Helpers -/

/-- Exact word representation of an assignment `x : Assignment n` via `List.ofFn`. -/
abbrev wordOfFun {n : Nat} (x : Assignment n) : Word :=
  AC0DepthHierarchyHRST17Atlas.wordOfFun x

/-- `HardnessVsRandomnessNW.finVecToWord x` equals `wordOfFun x`. -/
theorem finVecToWord_eq_wordOfFun {n : Nat} (x : Assignment n) :
    HardnessVsRandomnessNW.finVecToWord x = wordOfFun x := by
  apply List.ext_getElem
  · simp [HardnessVsRandomnessNW.finVecToWord, wordOfFun, AC0DepthHierarchyHRST17Atlas.wordOfFun]
  · intro i h1 _
    simp [HardnessVsRandomnessNW.finVecToWord, wordOfFun, AC0DepthHierarchyHRST17Atlas.wordOfFun]

/-- `wordToFinVec n (wordOfFun x)` recovers `x`. -/
@[simp] theorem wordToFinVec_wordOfFun {n : Nat} (x : Assignment n) :
    HardnessVsRandomnessNW.wordToFinVec n (wordOfFun x) = x := by
  funext i
  dsimp only [HardnessVsRandomnessNW.wordToFinVec]
  exact AC0DepthHierarchyHRST17Atlas.lookup_wordOfFun x i

/-- Evaluating `evalWordCirc C (wordOfFun x)` equals `C.eval x`. -/
@[simp] theorem evalWordCirc_wordOfFun {n : Nat} (C : AC0Circ n) (x : Assignment n) :
    evalWordCirc C (wordOfFun x) = C.eval x := by
  dsimp only [evalWordCirc]; rw [wordToFinVec_wordOfFun]

-- Reindexes zipped `(src, weight)` pairs across shifted wire offsets.
private theorem map_add_zip (off : Nat) : ∀ (ss : List Nat) (ws : List Int),
    (ss.map (off + ·)).zip ws = (ss.zip ws).map fun pr => (off + pr.1, pr.2)
  | [], _ => by simp
  | _ :: _, [] => by simp
  | s :: ss, w :: ws => by simp only [List.map_cons, List.zip_cons_cons, map_add_zip off ss ws]

-- Splits a head wire/weight off `ltfWireSum`.
private theorem ltfWireSum_cons (ev : List Bool) (s : Nat) (ss : List Nat) (w : Int) (ws : List Int) :
    ltfWireSum ev (s :: ss) (w :: ws) =
      (if OracleCircuit.lookup ev s then w else 0) + ltfWireSum ev ss ws := by
  dsimp only [ltfWireSum]; rw [List.zip_cons_cons, intSum_cons]

-- Helper equivalence for combining `T_{w+1}`, `T_w`, and `D` outputs in `lemma32H`.
private theorem lemma32H_gate_iff (b1 b2 b3 : Bool) :
    (2 ≤ (if b1 = true then (2 : Int) else 0) +
      ((if b2 = true then (1 : Int) else 0) + (if b3 = true then (1 : Int) else 0))) ↔
    (2 ≤ (if b1 = true then (2 : Int) else 0) + (if b2 = true then (1 : Int) else 0) +
      (if b3 = true then (1 : Int) else 0)) := by
  cases b1 <;> cases b2 <;> cases b3 <;> simp

/-- Monotonicity of `List.filter` counts under pointwise implication on a list. -/
theorem list_filter_len_le_of_imp {α : Type} (l : List α) {p q : α → Bool}
    (h : ∀ a ∈ l, p a = true → q a = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a as ih =>
      simp only [List.filter_cons]
      have ha := h a List.mem_cons_self
      have ih' := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
      cases hpa : p a with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases q a <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
      | true =>
          have hqa := ha hpa
          simp only [hqa, ↓reduceIte, List.length_cons]; omega

-- Equality of `decide P` and `decide Q` from `P ↔ Q` without `Decidable` instance issues.
private theorem decide_eq_decide_of_iff {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    decide P = decide Q := by
  by_cases hp : P
  · simp [hp, h.mp hp]
  · have hnq : ¬ Q := fun hq => hp (h.mpr hq)
    simp [hp, hnq]

-- Non-dependent right-index lookup lemma for `l₁ ++ l₂`.
private theorem getElem_append_right_of_sub {α : Type} {l₁ l₂ : List α} {i j : Nat}
    (hi : i < (l₁ ++ l₂).length) (hge : l₁.length ≤ i) (hj : j < l₂.length)
    (hij : i - l₁.length = j) : GetElem.getElem (l₁ ++ l₂) i hi = l₂[j] := by
  subst hij; exact List.getElem_append_right hge

-- Bounded `foldl` helpers.
private theorem foldl_max_le_bound (l : List Nat) (init B : Nat) (hi : init ≤ B)
    (hl : ∀ u ∈ l, u ≤ B) : l.foldl max init ≤ B := by
  induction l generalizing init with
  | nil => exact hi
  | cons a as ih =>
      exact ih _ (max_le hi (hl a List.mem_cons_self)) fun b hb => hl b (List.mem_cons_of_mem _ hb)

private theorem foldl_max_getD_le_bound (l ds : List Nat) (init B : Nat) (hi : init ≤ B)
    (hl : ∀ s ∈ l, ds.getD s 0 ≤ B) :
    l.foldl (fun acc s => max acc (ds.getD s 0)) init ≤ B := by
  induction l generalizing init with
  | nil => exact hi
  | cons a as ih =>
      exact ih _ (max_le hi (hl a List.mem_cons_self)) fun b hb => hl b (List.mem_cons_of_mem _ hb)

private theorem le_foldl_max_start (l : List Nat) (init : Nat) : init ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => exact le_refl _
  | cons a as ih => exact le_trans (Nat.le_max_left init a) (ih (max init a))

private theorem mem_le_foldl_max (l : List Nat) (a init : Nat) (ha : a ∈ l) :
    a ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => cases ha
  | cons b bs ih =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp ha with rfl | hm
      · exact le_trans (Nat.le_max_right _ _) (le_foldl_max_start bs _)
      · exact ih _ hm

private theorem foldl_max_natAbs_le_bound (l : List Int) (init B : Nat) (hi : init ≤ B)
    (hl : ∀ w ∈ l, w.natAbs ≤ B) : l.foldl (fun m w => max m w.natAbs) init ≤ B := by
  induction l generalizing init with
  | nil => exact hi
  | cons w ws ih =>
      exact ih _ (max_le hi (hl w List.mem_cons_self)) fun u hu => hl u (List.mem_cons_of_mem _ hu)

private theorem mem_natAbs_le_foldl_max (l : List Int) (w : Int) (init : Nat) (hw : w ∈ l) :
    w.natAbs ≤ l.foldl (fun m v => max m v.natAbs) init := by
  induction l generalizing init with
  | nil => cases hw
  | cons b bs ih =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hw with rfl | hm
      · have hsub : ∀ (k : List Int) (x : Nat), x ≤ k.foldl (fun m v => max m v.natAbs) x := by
          intro k; induction k with
          | nil => intro _; exact le_refl _
          | cons _ _ ihk => intro x; exact le_trans (Nat.le_max_left x _) (ihk _)
        exact le_trans (Nat.le_max_right _ _) (hsub bs _)
      · exact ih _ hm

private theorem foldl_max_fun_mono {α : Type} (l : List α) (f₁ f₂ : α → Nat) (init₁ init₂ : Nat)
    (hi : init₁ ≤ init₂) (hf : ∀ a ∈ l, f₁ a ≤ f₂ a) :
    l.foldl (fun acc a => max acc (f₁ a)) init₁ ≤
      l.foldl (fun acc a => max acc (f₂ a)) init₂ := by
  induction l generalizing init₁ init₂ with
  | nil => exact hi
  | cons a as ih =>
      exact ih _ _ (max_le (le_trans hi (Nat.le_max_left _ _))
        (le_trans (hf a List.mem_cons_self) (Nat.le_max_right _ _)))
        fun u hu => hf u (List.mem_cons_of_mem _ hu)

private theorem lookup_append_left (l₁ l₂ : List Bool) {i : Nat} (hi : i < l₁.length) :
    OracleCircuit.lookup (l₁ ++ l₂) i = OracleCircuit.lookup l₁ i := by
  dsimp only [OracleCircuit.lookup]; rw [List.getElem?_append_left hi]

private theorem lookup_append_right (l₁ l₂ : List Bool) {i : Nat} (hi : l₁.length ≤ i) :
    OracleCircuit.lookup (l₁ ++ l₂) i = OracleCircuit.lookup l₂ (i - l₁.length) := by
  dsimp only [OracleCircuit.lookup]; rw [List.getElem?_append_right hi]

/-- Predicate checking `ltfWireSum` is monotone when weights are non-negative and wires
satisfy `prev₁ ≤ prev₂`. -/
theorem ltfWireSum_mono {prev₁ prev₂ : List Bool}
    (hpre : ∀ i, prev₁.getD i false = true → prev₂.getD i false = true) :
    ∀ (srcs : List Nat) (weights : List Int), (∀ w ∈ weights, (0 : Int) ≤ w) →
      ltfWireSum prev₁ srcs weights ≤ ltfWireSum prev₂ srcs weights := by
  intro srcs weights hw
  dsimp only [ltfWireSum]
  apply ThresholdAndNaturalProofsFrontier.intSum_le_intSum
  rintro ⟨s, w⟩ hmem
  have hwn := hw w (List.of_mem_zip hmem).2
  dsimp only [OracleCircuit.lookup]
  simp only [← List.getD_eq_getElem?_getD]
  cases hp1 : prev₁.getD s false with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases prev₂.getD s false <;> [exact Int.le_refl 0; exact hwn]
  | true =>
      have hp2 := hpre s hp1
      simp only [hp2, ↓reduceIte, Int.le_refl]

/-! ## Section 1: Monotone `TC⁰` Decompositions (`Lemma 3.2`, `Prop 3.3`) -/

section MonotoneTC0

/-- Monotone syntactic restriction on `TC0GateOp`: no `.neg` gates and all `.ltf` weights `≥ 0`. -/
def tc0GateMonotone : TC0GateOp → Prop
  | .const _ => True
  | .input _ => True
  | .neg _ => False
  | .maj _ => True
  | .ltf _ weights _ => ∀ w ∈ weights, (0 : Int) ≤ w

/-- Monotonicity of a `TC0Circuit`: every gate in `C.gates` satisfies `tc0GateMonotone`. -/
def tc0Monotone (C : TC0Circuit) : Prop :=
  ∀ g ∈ C.gates, tc0GateMonotone g

/-- Maximum absolute weight in a single `TC0GateOp` (`0` for non-`.ltf` gates). -/
def gateMaxAbsWeight : TC0GateOp → Nat
  | .ltf _ ws _ => ws.foldl (fun m w => max m w.natAbs) 0
  | _ => 0

/-- A `TC0Circuit`'s `maxAbsWeight` is `≤ M` iff every gate satisfies `gateMaxAbsWeight g ≤ M`. -/
theorem tc0_maxAbsWeight_le_iff (C : TC0Circuit) (M : Nat) :
    C.maxAbsWeight ≤ M ↔ ∀ g ∈ C.gates, gateMaxAbsWeight g ≤ M := by
  have hgen : ∀ (gs : List TC0GateOp) (init : Nat),
      gs.foldl (fun acc g => match g with
        | .ltf _ ws _ => max acc (ws.foldl (fun m w => max m w.natAbs) 0)
        | _ => acc) init ≤ M ↔ init ≤ M ∧ ∀ g ∈ gs, gateMaxAbsWeight g ≤ M := by
    intro gs
    induction gs with
    | nil => intro init; simp
    | cons g gs ih =>
        intro init
        simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
        cases g with
        | const _ | input _ | neg _ | maj _ =>
            simp only [gateMaxAbsWeight, ih init]
            exact ⟨fun h => ⟨h.1, Nat.zero_le M, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
        | ltf srcs ws th =>
            rw [ih]
            simp only [gateMaxAbsWeight]
            constructor
            · intro h; exact ⟨by omega, by omega, h.2⟩
            · intro h; exact ⟨Nat.max_le.mpr ⟨h.1, h.2.1⟩, h.2.2⟩
  rw [ThresholdAndNaturalProofsFrontier.TC0Circuit.maxAbsWeight]
  exact (hgen C.gates 0).trans ⟨fun h => h.2, fun h => ⟨Nat.zero_le M, h⟩⟩

/-- Length of `tc0EvalGates x gs acc` equals `acc.length + gs.length`. -/
theorem tc0EvalGates_length_eq (x : Word) (gs : List TC0GateOp) :
    ∀ acc : List Bool, (tc0EvalGates x gs acc).length = acc.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [tc0EvalGates]
  | cons g gs ih =>
      intro acc
      simp only [tc0EvalGates, List.foldl_cons, List.length_cons] at ih ⊢
      rw [ih, List.length_append, List.length_cons, List.length_nil]; omega

/-- Concatenation law for `tc0EvalGates`. -/
theorem tc0EvalGates_append_eq (x : Word) (gs₁ gs₂ : List TC0GateOp) (acc : List Bool) :
    tc0EvalGates x (gs₁ ++ gs₂) acc = tc0EvalGates x gs₂ (tc0EvalGates x gs₁ acc) := by
  dsimp only [tc0EvalGates]; exact List.foldl_append

/-- Suffix property for `tc0EvalGates`: evaluating `ex` starting from `init` appends a suffix. -/
theorem tc0EvalGates_exists_suf (x : Word) (ex : List TC0GateOp) (init : List Bool) :
    ∃ suf, tc0EvalGates x ex init = init ++ suf := by
  induction ex using List.reverseRecOn generalizing init with
  | nil => exact ⟨[], by simp [tc0EvalGates]⟩
  | append_singleton ex' g ih =>
      obtain ⟨s, hs⟩ := ih init
      rw [tc0EvalGates_append_eq]
      refine ⟨s ++ [g.eval x (init ++ s)], ?_⟩
      rw [hs]; simp [tc0EvalGates, List.append_assoc]

/-- Appending extra gates preserves all prior gate evaluations in `tc0EvalGates`. -/
theorem tc0EvalGates_lookup_append_left (x : Word) (gs extra : List TC0GateOp)
    (acc : List Bool) {i : Nat} (hi : i < acc.length + gs.length) :
    OracleCircuit.lookup (tc0EvalGates x (gs ++ extra) acc) i =
      OracleCircuit.lookup (tc0EvalGates x gs acc) i := by
  rw [tc0EvalGates_append_eq]
  obtain ⟨suf, hsuf⟩ := tc0EvalGates_exists_suf x extra (tc0EvalGates x gs acc)
  rw [hsuf]
  dsimp only [OracleCircuit.lookup]
  rw [List.getElem?_append_left (by rw [tc0EvalGates_length_eq]; exact hi)]

/-- Last-wire lookup after appending `[g]` to `gs`. -/
theorem tc0EvalGates_lookup_self (x : Word) (gs : List TC0GateOp) (g : TC0GateOp) :
    OracleCircuit.lookup (tc0EvalGates x (gs ++ [g]) []) gs.length =
      g.eval x (tc0EvalGates x gs []) := by
  rw [tc0EvalGates_append_eq]
  have hln : (tc0EvalGates x gs []).length = gs.length := by
    rw [tc0EvalGates_length_eq, List.length_nil, Nat.zero_add]
  change OracleCircuit.lookup (tc0EvalGates x gs [] ++ [g.eval x (tc0EvalGates x gs [])])
    gs.length = _
  dsimp only [OracleCircuit.lookup]
  rw [List.getElem?_append_right (le_of_eq hln), hln, Nat.sub_self,
    List.getElem?_cons_zero, Option.getD_some]

/-- Concatenation law for `tc0Depths`. -/
theorem tc0Depths_append_eq (gs₁ gs₂ : List TC0GateOp) :
    tc0Depths (gs₁ ++ gs₂) =
      gs₂.foldl (fun ds g => ds ++ [tc0GateDepth ds g]) (tc0Depths gs₁) := by
  dsimp only [tc0Depths]; exact List.foldl_append

/-- Length of `tc0Depths gs` equals `gs.length`. -/
theorem tc0Depths_length_eq (gs : List TC0GateOp) : (tc0Depths gs).length = gs.length := by
  suffices h : ∀ (l : List TC0GateOp) (init : List Nat),
      (l.foldl (fun ds g => ds ++ [tc0GateDepth ds g]) init).length = init.length + l.length from by
    simpa [tc0Depths] using h gs []
  intro l
  induction l with
  | nil => intro _; simp
  | cons _ _ ih =>
      intro init
      simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]
      omega

/-- Suffix property for `tc0Depths` extension fold. -/
theorem tc0Depths_exists_suf (ex : List TC0GateOp) (init : List Nat) :
    ∃ suf, ex.foldl (fun ds g => ds ++ [tc0GateDepth ds g]) init = init ++ suf := by
  induction ex using List.reverseRecOn generalizing init with
  | nil => exact ⟨[], by simp⟩
  | append_singleton ex' g ih =>
      obtain ⟨s, hs⟩ := ih init
      rw [List.foldl_append]
      refine ⟨s ++ [tc0GateDepth (init ++ s) g], ?_⟩
      rw [hs, List.foldl_cons, List.foldl_nil, List.append_assoc]

/-- Appending gates does not change earlier entries of `tc0Depths`. -/
theorem tc0Depths_getD_append_left (gs extra : List TC0GateOp) {i : Nat} (hi : i < gs.length) :
    (tc0Depths (gs ++ extra)).getD i 0 = (tc0Depths gs).getD i 0 := by
  rw [tc0Depths_append_eq]
  obtain ⟨suf, hsuf⟩ := tc0Depths_exists_suf extra (tc0Depths gs)
  rw [hsuf, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by rw [tc0Depths_length_eq]; exact hi)]

/-- Last-wire depth after appending `[g]` to `gs`. -/
theorem tc0Depths_getD_self (gs : List TC0GateOp) (g : TC0GateOp) :
    (tc0Depths (gs ++ [g])).getD gs.length 0 = tc0GateDepth (tc0Depths gs) g := by
  rw [tc0Depths_append_eq]
  change (tc0Depths gs ++ [tc0GateDepth (tc0Depths gs) g]).getD gs.length 0 = _
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_append_right (le_of_eq (tc0Depths_length_eq gs)),
    tc0Depths_length_eq, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

/-- Monotonicity of `TC0GateOp.valid` under increasing wire bound `p₁ ≤ p₂`. -/
theorem tc0GateValid_mono {vc p₁ p₂ : Nat} (hp : p₁ ≤ p₂) (g : TC0GateOp)
    (h : g.valid vc p₁ = true) : g.valid vc p₂ = true := by
  cases g with
  | const _ | input _ => exact h
  | neg _ => exact decide_eq_true (Nat.lt_of_lt_of_le (decide_eq_true_eq.mp h) hp)
  | maj _ =>
      simp only [TC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] at h ⊢
      exact fun s hs => Nat.lt_of_lt_of_le (h s hs) hp
  | ltf _ _ _ =>
      simp only [TC0GateOp.valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h ⊢
      exact ⟨h.1, fun s hs => Nat.lt_of_lt_of_le (h.2 s hs) hp⟩

/-- `TC0GateOp.eval` depends only on prefix wires `< k` when `g.valid vc k`. -/
theorem tc0GateEval_append_of_valid {vc k : Nat} {g : TC0GateOp} (hv : g.valid vc k = true)
    (x : Word) (prev suf : List Bool) (hlen : prev.length = k) :
    g.eval x (prev ++ suf) = g.eval x prev := by
  cases g with
  | const _ | input _ => rfl
  | neg s =>
      simp only [TC0GateOp.valid, decide_eq_true_eq] at hv
      dsimp only [TC0GateOp.eval, OracleCircuit.lookup]
      rw [List.getElem?_append_left (by omega)]
  | maj srcs =>
      simp only [TC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] at hv
      dsimp only [TC0GateOp.eval]
      have hflt : srcs.filter (OracleCircuit.lookup (prev ++ suf)) =
          srcs.filter (OracleCircuit.lookup prev) := by
        apply List.filter_congr
        intro s hs
        dsimp only [OracleCircuit.lookup]
        rw [List.getElem?_append_left (by rw [hlen]; exact hv s hs)]
      rw [hflt]
  | ltf srcs ws th =>
      simp only [TC0GateOp.valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hv
      have hcongr : intSum (srcs.zip ws)
          (fun pr => if OracleCircuit.lookup (prev ++ suf) pr.1 then pr.2 else 0) =
          intSum (srcs.zip ws)
            (fun pr => if OracleCircuit.lookup prev pr.1 then pr.2 else 0) := by
        apply intSum_congr
        intro pr hpr
        have hlt : pr.1 < k := hv.2 pr.1 (List.of_mem_zip hpr).1
        have hlu : OracleCircuit.lookup (prev ++ suf) pr.1 = OracleCircuit.lookup prev pr.1 := by
          dsimp only [OracleCircuit.lookup]
          rw [List.getElem?_append_left (by rw [hlen]; exact hlt)]
        simp only [hlu]
      apply Bool.eq_iff_iff.mpr
      dsimp only [TC0GateOp.eval]
      rw [decide_eq_true_eq, decide_eq_true_eq]
      dsimp only [ltfWireSum]
      rw [hcongr]

/-- `tc0GateDepth` depends only on prefix depths `< k` when `g.valid vc k`. -/
theorem tc0GateDepth_append_of_valid {vc k : Nat} {g : TC0GateOp} (hv : g.valid vc k = true)
    (ds suf : List Nat) (hlen : ds.length = k) :
    tc0GateDepth (ds ++ suf) g = tc0GateDepth ds g := by
  have hsrcs : ∀ srcs : List Nat, (∀ s ∈ srcs, s < k) →
      srcs.foldl (fun acc s => max acc ((ds ++ suf).getD s 0)) 0 =
      srcs.foldl (fun acc s => max acc (ds.getD s 0)) 0 := by
    intro srcs hs
    have hgen : ∀ init, srcs.foldl (fun acc s => max acc ((ds ++ suf).getD s 0)) init =
        srcs.foldl (fun acc s => max acc (ds.getD s 0)) init := by
      induction srcs with
      | nil => intro _; rfl
      | cons a as ih =>
          intro init
          have ha := hs a List.mem_cons_self
          have heq : (ds ++ suf).getD a 0 = ds.getD a 0 := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hlen]; exact ha)]
          simp only [List.foldl_cons, heq]
          exact ih (fun b hb => hs b (List.mem_cons_of_mem _ hb)) _
    exact hgen 0
  cases g with
  | const _ | input _ => rfl
  | neg s =>
      simp only [TC0GateOp.valid, decide_eq_true_eq] at hv
      simp [tc0GateDepth, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by rw [hlen]; exact hv)]
  | maj srcs =>
      simp only [TC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] at hv
      simp only [tc0GateDepth, hsrcs srcs hv]
  | ltf srcs ws th =>
      simp only [TC0GateOp.valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hv
      simp only [tc0GateDepth, hsrcs srcs hv.2]

/-- Evaluating a well-formed `TC0Circuit` that is syntactically `tc0Monotone` yields a monotone
Boolean function on `Assignment n`. -/
theorem tc0_isMonotone_eval_mono {n : Nat} (C : TC0Circuit) (hwf : C.WellFormed)
    (hvc : C.varCount = n) (hmono : tc0Monotone C) :
    IsMonotoneFn (fun x : Assignment n => C.eval (wordOfFun x)) := by
  intro x y hxy hx
  have hwire : ∀ (k : Nat), k ≤ C.gates.length → ∀ i < k,
      OracleCircuit.lookup (tc0EvalGates (wordOfFun x) (C.gates.take k) []) i = true →
      OracleCircuit.lookup (tc0EvalGates (wordOfFun y) (C.gates.take k) []) i = true := by
    intro k
    induction k with
    | zero => intro _ _ hi; omega
    | succ k ih =>
        intro hk i hi hix
        have hk_lt : k < C.gates.length := by omega
        have htake : C.gates.take (k + 1) = C.gates.take k ++ [C.gates[k]'hk_lt] :=
          List.take_succ_eq_append_getElem hk_lt
        have ih' := ih (by omega)
        by_cases hik : i < k
        · rw [htake] at hix ⊢
          rw [tc0EvalGates_lookup_append_left (wordOfFun x) _ _ [] (by rw [List.length_take]; omega)] at hix
          rw [tc0EvalGates_lookup_append_left (wordOfFun y) _ _ [] (by rw [List.length_take]; omega)]
          exact ih' i hik hix
        · obtain rfl : i = k := by omega
          rw [htake] at hix ⊢
          have htake_len : (C.gates.take i).length = i := by rw [List.length_take]; omega
          have hx_lu := tc0EvalGates_lookup_self (wordOfFun x) (C.gates.take i) C.gates[i]
          have hy_lu := tc0EvalGates_lookup_self (wordOfFun y) (C.gates.take i) C.gates[i]
          rw [htake_len] at hx_lu hy_lu
          rw [hx_lu] at hix; rw [hy_lu]
          have hlen_x : (tc0EvalGates (wordOfFun x) (C.gates.take i) []).length = i := by
            rw [tc0EvalGates_length_eq, List.length_nil, Nat.zero_add, List.length_take]; omega
          have hg_m := hmono (C.gates[i]'hk_lt) (List.getElem_mem hk_lt)
          have hg_v := hwf.2 ⟨i, hk_lt⟩
          cases hg : C.gates[i]'hk_lt with
          | const b => rw [hg] at hix; exact hix
          | input idx =>
              rw [hg] at hix hg_v
              simp only [TC0GateOp.valid, hvc, decide_eq_true_eq] at hg_v
              dsimp only [TC0GateOp.eval] at hix ⊢
              rw [AC0DepthHierarchyHRST17Atlas.lookup_wordOfFun x ⟨idx, hg_v⟩] at hix
              rw [AC0DepthHierarchyHRST17Atlas.lookup_wordOfFun y ⟨idx, hg_v⟩]
              exact (leVec_iff x y).mp hxy ⟨idx, hg_v⟩ hix
          | neg s => rw [hg] at hg_m; exact False.elim hg_m
          | maj srcs =>
              rw [hg] at hix hg_v
              simp only [TC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] at hg_v
              simp only [TC0GateOp.eval, decide_eq_true_eq] at hix ⊢
              have hflen := list_filter_len_le_of_imp srcs fun s hs => ih' s (hg_v s hs)
              omega
          | ltf srcs weights th =>
              rw [hg] at hix hg_v hg_m
              simp only [TC0GateOp.valid, Bool.and_eq_true, List.all_eq_true,
                decide_eq_true_eq] at hg_v
              simp only [TC0GateOp.eval, decide_eq_true_eq] at hix ⊢
              have hpre_imp : ∀ s,
                  (tc0EvalGates (wordOfFun x) (C.gates.take i) []).getD s false = true →
                  (tc0EvalGates (wordOfFun y) (C.gates.take i) []).getD s false = true := by
                intro s hs
                by_cases hslt : s < i
                · rw [List.getD_eq_getElem?_getD] at hs ⊢; exact ih' s hslt hs
                · let ev := tc0EvalGates (wordOfFun x) (C.gates.take i) []
                  have hnone : ev[s]? = none :=
                    List.getElem?_eq_none (by dsimp only [ev]; rw [hlen_x]; omega)
                  rw [List.getD_eq_getElem?_getD, hnone] at hs; cases hs
              exact Int.le_trans hix (ltfWireSum_mono hpre_imp srcs weights hg_m)
  have hall := hwire C.gates.length (le_refl _) C.output hwf.1
  rw [List.take_of_length_le (le_refl _)] at hall
  exact hall hx

-- Dual-rail compilation state: monotone `TC0GateOp`s and `(pos, neg)` wire pairs.
private structure DualCompileState where
  gs : List TC0GateOp
  pairs : List (Nat × Nat)

-- Converts `∑ w_s z_s ≥ th` over `(pos, neg)` wire pairs into a non-negative `.ltf` gate.
private def mkPosLTF (pairs : List (Nat × Nat)) (srcs : List Nat) (weights : List Int)
    (th : Int) : TC0GateOp :=
  let pairsSW := srcs.zip weights
  let posSrcs := pairsSW.map fun (s, w) =>
    let p := pairs.getD s (0, 0)
    if 0 ≤ w then p.1 else p.2
  let posWeights := pairsSW.map fun (_, w) => (w.natAbs : Int)
  let negSum := intSum pairsSW fun (_, w) => if 0 ≤ w then 0 else -w
  .ltf posSrcs posWeights (th + negSum)

-- Emits dual-rail monotone gates for one `TC0GateOp` over `2 * n` inputs.
private def dualStep (n : Nat) (st : DualCompileState) (g : TC0GateOp) : DualCompileState :=
  match g with
  | .const b =>
      let p := st.gs.length
      ⟨st.gs ++ [.const b, .const (!b)], st.pairs ++ [(p, p + 1)]⟩
  | .input idx =>
      let p := st.gs.length
      ⟨st.gs ++ [.input idx, .input (n + idx)], st.pairs ++ [(p, p + 1)]⟩
  | .neg s =>
      let pr := st.pairs.getD s (0, 0)
      ⟨st.gs, st.pairs ++ [(pr.2, pr.1)]⟩
  | .maj srcs =>
      let m := srcs.length
      let posSrcs := srcs.map fun s => (st.pairs.getD s (0, 0)).1
      let negSrcs := srcs.map fun s => (st.pairs.getD s (0, 0)).2
      let negGate := TC0GateOp.ltf negSrcs (List.replicate m (1 : Int)) (((m + 1) / 2 : Nat) : Int)
      let p := st.gs.length
      ⟨st.gs ++ [.maj posSrcs, negGate], st.pairs ++ [(p, p + 1)]⟩
  | .ltf srcs weights th =>
      let posGate := mkPosLTF st.pairs srcs weights th
      let negGate := mkPosLTF st.pairs srcs (weights.map (-·)) (1 - th)
      let p := st.gs.length
      ⟨st.gs ++ [posGate, negGate], st.pairs ++ [(p, p + 1)]⟩

/-- Compiles any `TC0Circuit` on `n` variables into a monotone `2 * n`-input `TC0Circuit`
representing dual-rail inputs `(x, !x)` with depth at most `C.depth`, size at most `2 * C.gates.length + 1`,
and weights bounded by `max C.maxAbsWeight 1`. -/
def dualTC0 (n : Nat) (C : TC0Circuit) : TC0Circuit :=
  let finSt := C.gates.foldl (dualStep n) ⟨[], []⟩
  { varCount := 2 * n
    gates := finSt.gs ++ [.const false]
    output := (finSt.pairs.getD C.output (finSt.gs.length, finSt.gs.length)).1 }

-- Evaluation equivalence for `mkPosLTF`.
private theorem mkPosLTF_eval_eq (pairs : List (Nat × Nat)) (prev vals : List Bool)
    (hpairs : ∀ k < vals.length,
      OracleCircuit.lookup prev (pairs.getD k (0, 0)).1 = OracleCircuit.lookup vals k ∧
      OracleCircuit.lookup prev (pairs.getD k (0, 0)).2 = !(OracleCircuit.lookup vals k)) :
    ∀ (srcs : List Nat) (weights : List Int) (th : Int),
      srcs.length = weights.length → (∀ s ∈ srcs, s < vals.length) →
      (mkPosLTF pairs srcs weights th).eval [] prev =
        decide (th ≤ ltfWireSum vals srcs weights) := by
  intro srcs weights th _ hsrcs
  have hzip : ∀ (l : List (Nat × Int)), (∀ pr ∈ l, pr.1 < vals.length) →
      intSum ((l.map fun pr => if 0 ≤ pr.2 then (pairs.getD pr.1 (0, 0)).1
          else (pairs.getD pr.1 (0, 0)).2).zip (l.map fun pr => (pr.2.natAbs : Int)))
        (fun pr => if OracleCircuit.lookup prev pr.1 then pr.2 else 0) =
      intSum l (fun pr => if OracleCircuit.lookup vals pr.1 then pr.2 else 0) +
      intSum l (fun pr => if 0 ≤ pr.2 then 0 else -pr.2) := by
    intro l hl
    induction l with
    | nil => simp [intSum]
    | cons pr ps ih =>
        have hmem := hpairs pr.1 (hl pr List.mem_cons_self)
        have ih' := ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
        simp only [List.map_cons, List.zip_cons_cons, intSum_cons] at ih' ⊢
        rw [ih']
        rcases pr with ⟨s, w⟩
        by_cases hw : (0 : Int) ≤ w
        · simp only [hw, ↓reduceIte, hmem.1, Int.natAbs_of_nonneg hw]
          cases OracleCircuit.lookup vals s with
          | false => simp
          | true => simp; omega
        · have hwnp : w ≤ 0 := by omega
          simp only [hw, ↓reduceIte, hmem.2, Int.ofNat_natAbs_of_nonpos hwnp]
          cases OracleCircuit.lookup vals s with
          | false => simp; omega
          | true => simp; omega
  apply Bool.eq_iff_iff.mpr
  dsimp only [mkPosLTF, TC0GateOp.eval]
  rw [decide_eq_true_eq, decide_eq_true_eq]
  dsimp only [ltfWireSum]
  rw [hzip (srcs.zip weights) fun pr hpr => hsrcs pr.1 (List.of_mem_zip hpr).1]
  omega

-- Negating weights in `ltfWireSum`.
private theorem ltfWireSum_neg (prev : List Bool) (srcs : List Nat) (weights : List Int) :
    ltfWireSum prev srcs (weights.map (-·)) = -ltfWireSum prev srcs weights := by
  dsimp only [ltfWireSum]
  induction srcs generalizing weights with
  | nil => simp [intSum]
  | cons s ss ih =>
      cases weights with
      | nil => simp [intSum]
      | cons w ws =>
          simp only [List.map_cons, List.zip_cons_cons, intSum_cons, ih ws]
          cases OracleCircuit.lookup prev s with
          | false => simp
          | true => simp; omega

-- Shared invariant step for appending `(gPos, gNeg)` referencing `< st.gs.length`.
private theorem dualStep_pair_step {n maxW : Nat} {x : Assignment n} {gs' : List TC0GateOp}
    {g gPos gNeg : TC0GateOp} {st : DualCompileState} (w2 : Word)
    (hp_len : st.pairs.length = gs'.length) (hgs_len : st.gs.length ≤ 2 * gs'.length)
    (hgs_val : ∀ i (hi : i < st.gs.length), st.gs[i].valid (2 * n) i = true)
    (hgs_mono : ∀ h ∈ st.gs, tc0GateMonotone h)
    (hgs_wt : ∀ h ∈ st.gs, gateMaxAbsWeight h ≤ maxW)
    (hpr_dep : ∀ j < gs'.length,
      (st.pairs.getD j (0, 0)).1 < st.gs.length ∧
      (st.pairs.getD j (0, 0)).2 < st.gs.length ∧
      (tc0Depths st.gs).getD (st.pairs.getD j (0, 0)).1 0 ≤ (tc0Depths gs').getD j 0 ∧
      (tc0Depths st.gs).getD (st.pairs.getD j (0, 0)).2 0 ≤ (tc0Depths gs').getD j 0)
    (hmax_dep : ∀ v ∈ tc0Depths st.gs, v ≤ (tc0Depths gs').foldl max 0)
    (hev : ∀ j < gs'.length,
      OracleCircuit.lookup (tc0EvalGates w2 st.gs []) (st.pairs.getD j (0, 0)).1 =
        OracleCircuit.lookup (tc0EvalGates (wordOfFun x) gs' []) j ∧
      OracleCircuit.lookup (tc0EvalGates w2 st.gs []) (st.pairs.getD j (0, 0)).2 =
        !(OracleCircuit.lookup (tc0EvalGates (wordOfFun x) gs' []) j))
    (hpv : gPos.valid (2 * n) st.gs.length = true)
    (hnv : gNeg.valid (2 * n) st.gs.length = true)
    (hpm : tc0GateMonotone gPos) (hnm : tc0GateMonotone gNeg)
    (hpw : gateMaxAbsWeight gPos ≤ maxW) (hnw : gateMaxAbsWeight gNeg ≤ maxW)
    (hpd : tc0GateDepth (tc0Depths st.gs) gPos ≤ tc0GateDepth (tc0Depths gs') g)
    (hnd : tc0GateDepth (tc0Depths st.gs) gNeg ≤ tc0GateDepth (tc0Depths gs') g)
    (hpe : gPos.eval w2 (tc0EvalGates w2 st.gs []) =
      g.eval (wordOfFun x) (tc0EvalGates (wordOfFun x) gs' []))
    (hne : gNeg.eval w2 (tc0EvalGates w2 st.gs []) =
      !(g.eval (wordOfFun x) (tc0EvalGates (wordOfFun x) gs' []))) :
    let st' : DualCompileState :=
      ⟨st.gs ++ [gPos, gNeg], st.pairs ++ [(st.gs.length, st.gs.length + 1)]⟩
    let gs'' := gs' ++ [g]
    st'.pairs.length = gs''.length ∧ st'.gs.length ≤ 2 * gs''.length ∧
    (∀ i (hi : i < st'.gs.length), st'.gs[i].valid (2 * n) i = true) ∧
    (∀ h ∈ st'.gs, tc0GateMonotone h) ∧ (∀ h ∈ st'.gs, gateMaxAbsWeight h ≤ maxW) ∧
    (∀ j < gs''.length,
      (st'.pairs.getD j (0, 0)).1 < st'.gs.length ∧
      (st'.pairs.getD j (0, 0)).2 < st'.gs.length ∧
      (tc0Depths st'.gs).getD (st'.pairs.getD j (0, 0)).1 0 ≤ (tc0Depths gs'').getD j 0 ∧
      (tc0Depths st'.gs).getD (st'.pairs.getD j (0, 0)).2 0 ≤ (tc0Depths gs'').getD j 0) ∧
    (∀ v ∈ tc0Depths st'.gs, v ≤ (tc0Depths gs'').foldl max 0) ∧
    (∀ j < gs''.length,
      OracleCircuit.lookup (tc0EvalGates w2 st'.gs []) (st'.pairs.getD j (0, 0)).1 =
        OracleCircuit.lookup (tc0EvalGates (wordOfFun x) gs'' []) j ∧
      OracleCircuit.lookup (tc0EvalGates w2 st'.gs []) (st'.pairs.getD j (0, 0)).2 =
        !(OracleCircuit.lookup (tc0EvalGates (wordOfFun x) gs'' []) j)) := by
  have hln_ds : (tc0Depths st.gs).length = st.gs.length := tc0Depths_length_eq st.gs
  have hln_ev : (tc0EvalGates w2 st.gs []).length = st.gs.length := by
    rw [tc0EvalGates_length_eq, List.length_nil, Nat.zero_add]
  have hnd_ext : tc0GateDepth (tc0Depths st.gs ++ [tc0GateDepth (tc0Depths st.gs) gPos]) gNeg =
      tc0GateDepth (tc0Depths st.gs) gNeg :=
    tc0GateDepth_append_of_valid hnv _ _ hln_ds
  have hne_ext : gNeg.eval w2 (tc0EvalGates w2 st.gs [] ++
      [gPos.eval w2 (tc0EvalGates w2 st.gs [])]) =
      gNeg.eval w2 (tc0EvalGates w2 st.gs []) :=
    tc0GateEval_append_of_valid hnv w2 _ _ hln_ev
  refine ⟨by simp [hp_len], by simp; omega, fun i hi => ?_, fun h hm => ?_, fun h hm => ?_,
    fun j hj => ?_, fun v hv => ?_, fun j hj => ?_⟩
  · simp only [List.length_append, List.length_cons, List.length_nil] at hi
    by_cases hist : i < st.gs.length
    · rw [List.getElem_append_left hist]; exact hgs_val i hist
    · by_cases hi0 : i = st.gs.length
      · subst hi0
        rw [getElem_append_right_of_sub _ (le_refl _) (by simp) (Nat.sub_self _)]
        exact hpv
      · have hi1 : i = st.gs.length + 1 := by omega
        subst hi1
        have hge1 : st.gs.length ≤ st.gs.length + 1 := Nat.le_succ _
        have hj1 : 1 < ([gPos, gNeg] : List TC0GateOp).length := by simp
        have hij1 : (st.gs.length + 1) - st.gs.length = 1 := Nat.add_sub_cancel_left _ 1
        rw [getElem_append_right_of_sub _ hge1 hj1 hij1]
        exact tc0GateValid_mono (by omega) gNeg hnv
  · rcases List.mem_append.mp hm with h1 | h2
    · exact hgs_mono h h1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl <;> [exact hpm; exact hnm]
  · rcases List.mem_append.mp hm with h1 | h2
    · exact hgs_wt h h1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl <;> [exact hpw; exact hnw]
  · simp only [List.length_append, List.length_singleton] at hj
    by_cases hjg : j < gs'.length
    · have hpj := hpr_dep j hjg
      have hget : ((st.pairs ++ [(st.gs.length, st.gs.length + 1)]).getD j (0, 0)) =
          st.pairs.getD j (0, 0) := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : j < st.pairs.length)]
      rw [hget, tc0Depths_getD_append_left gs' [g] hjg]
      have h1 : (st.pairs.getD j (0, 0)).1 < (st.gs ++ [gPos, gNeg]).length := by
        rw [List.length_append]; exact Nat.lt_of_lt_of_le hpj.1 (Nat.le_add_right _ _)
      have h2 : (st.pairs.getD j (0, 0)).2 < (st.gs ++ [gPos, gNeg]).length := by
        rw [List.length_append]; exact Nat.lt_of_lt_of_le hpj.2.1 (Nat.le_add_right _ _)
      refine ⟨h1, h2, ?_, ?_⟩
      · rw [tc0Depths_getD_append_left st.gs _ hpj.1]; exact hpj.2.2.1
      · rw [tc0Depths_getD_append_left st.gs _ hpj.2.1]; exact hpj.2.2.2
    · obtain rfl : j = gs'.length := by omega
      have hget : ((st.pairs ++ [(st.gs.length, st.gs.length + 1)]).getD gs'.length (0, 0)) =
          (st.gs.length, st.gs.length + 1) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_of_eq hp_len), hp_len,
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      rw [hget, tc0Depths_getD_self gs' g]
      refine ⟨by simp, by simp, ?_, ?_⟩
      · rw [show [gPos, gNeg] = [gPos] ++ [gNeg] from rfl, ← List.append_assoc,
          tc0Depths_getD_append_left (st.gs ++ [gPos]) [gNeg] (by simp),
          tc0Depths_getD_self st.gs gPos]
        exact hpd
      · rw [show [gPos, gNeg] = [gPos] ++ [gNeg] from rfl, ← List.append_assoc,
          show st.gs.length + 1 = (st.gs ++ [gPos]).length by simp,
          tc0Depths_getD_self (st.gs ++ [gPos]) gNeg, tc0Depths_append_eq st.gs [gPos]]
        simp only [List.foldl_cons, List.foldl_nil, hnd_ext]
        exact hnd
  · rw [show [gPos, gNeg] = [gPos] ++ [gNeg] from rfl, ← List.append_assoc] at hv
    rw [tc0Depths_append_eq (st.gs ++ [gPos]) [gNeg], tc0Depths_append_eq st.gs [gPos]] at hv
    rw [tc0Depths_append_eq gs' [g]]
    simp only [List.foldl_cons, List.foldl_nil, List.mem_append, List.mem_singleton] at hv ⊢
    rw [List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil]
    rcases hv with (h1 | rfl) | rfl
    · exact le_trans (hmax_dep _ h1) (le_max_left _ _)
    · exact le_trans hpd (le_max_right _ _)
    · rw [hnd_ext]; exact le_trans hnd (le_max_right _ _)
  · simp only [List.length_append, List.length_singleton] at hj
    by_cases hjg : j < gs'.length
    · have hpj := hpr_dep j hjg
      have hget : ((st.pairs ++ [(st.gs.length, st.gs.length + 1)]).getD j (0, 0)) =
          st.pairs.getD j (0, 0) := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : j < st.pairs.length)]
      have hpre_orig := tc0EvalGates_lookup_append_left (wordOfFun x) gs' [g] []
        (by rw [List.length_nil, Nat.zero_add]; exact hjg)
      rw [hget, hpre_orig,
        tc0EvalGates_lookup_append_left w2 st.gs _ [] (by simpa using hpj.1),
        tc0EvalGates_lookup_append_left w2 st.gs _ [] (by simpa using hpj.2.1)]
      exact hev j hjg
    · obtain rfl : j = gs'.length := by omega
      have hget : ((st.pairs ++ [(st.gs.length, st.gs.length + 1)]).getD gs'.length (0, 0)) =
          (st.gs.length, st.gs.length + 1) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_of_eq hp_len), hp_len,
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      rw [hget, tc0EvalGates_lookup_self, show [gPos, gNeg] = [gPos] ++ [gNeg] from rfl,
        ← List.append_assoc,
        tc0EvalGates_lookup_append_left w2 (st.gs ++ [gPos]) [gNeg] [] (by simp),
        tc0EvalGates_lookup_self,
        show st.gs.length + 1 = (st.gs ++ [gPos]).length by simp,
        tc0EvalGates_lookup_self]
      have hev2 : tc0EvalGates w2 (st.gs ++ [gPos]) [] =
          tc0EvalGates w2 st.gs [] ++ [gPos.eval w2 (tc0EvalGates w2 st.gs [])] := by
        rw [tc0EvalGates_append_eq]; rfl
      rw [hev2, hne_ext]; exact ⟨hpe, hne⟩

-- `mkPosLTF` validity, monotonicity, weight bound, and depth bound.
private theorem mkPosLTF_props {n maxW : Nat} (st : DualCompileState) (gs' : List TC0GateOp)
    (srcs : List Nat) (weights : List Int) (th : Int)
    (hlen : srcs.length = weights.length) (hsrcs : ∀ s ∈ srcs, s < gs'.length)
    (hmw : ∀ w ∈ weights, w.natAbs ≤ maxW)
    (hpr : ∀ j < gs'.length,
      (st.pairs.getD j (0, 0)).1 < st.gs.length ∧
      (st.pairs.getD j (0, 0)).2 < st.gs.length ∧
      (tc0Depths st.gs).getD (st.pairs.getD j (0, 0)).1 0 ≤ (tc0Depths gs').getD j 0 ∧
      (tc0Depths st.gs).getD (st.pairs.getD j (0, 0)).2 0 ≤ (tc0Depths gs').getD j 0) :
    (mkPosLTF st.pairs srcs weights th).valid (2 * n) st.gs.length = true ∧
    tc0GateMonotone (mkPosLTF st.pairs srcs weights th) ∧
    gateMaxAbsWeight (mkPosLTF st.pairs srcs weights th) ≤ maxW ∧
    tc0GateDepth (tc0Depths st.gs) (mkPosLTF st.pairs srcs weights th) ≤
      1 + srcs.foldl (fun acc s => max acc ((tc0Depths gs').getD s 0)) 0 := by
  dsimp only [mkPosLTF]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [TC0GateOp.valid, Bool.and_eq_true, List.length_map, List.length_zip, hlen,
      Nat.min_self, decide_eq_true_eq, List.all_map, List.all_eq_true, Function.comp_def]
    refine ⟨trivial, fun pr hpr_m => ?_⟩
    have hs := hsrcs pr.1 (List.of_mem_zip hpr_m).1
    split_ifs <;> [exact (hpr pr.1 hs).1; exact (hpr pr.1 hs).2.1]
  · intro w hw
    simp only [List.mem_map] at hw
    obtain ⟨_, _, rfl⟩ := hw
    exact Int.natCast_nonneg _
  · dsimp only [gateMaxAbsWeight]
    have hfold_w : ∀ (l : List (Nat × Int)) (init : Nat), init ≤ maxW →
        (∀ pr ∈ l, pr.2.natAbs ≤ maxW) →
        ((l.map fun (_, w) => (w.natAbs : Int)).foldl (fun m w => max m w.natAbs) init) ≤ maxW := by
      intro l; induction l with
      | nil => intro init hi _; exact hi
      | cons a as ih =>
          intro init hi ha
          simp only [List.map_cons, List.foldl_cons, Int.natAbs_natCast]
          exact ih _ (max_le hi (ha a List.mem_cons_self)) fun b hb => ha b (List.mem_cons_of_mem _ hb)
    exact hfold_w _ 0 (Nat.zero_le _) fun pr hpr_m => hmw pr.2 (List.of_mem_zip hpr_m).2
  · simp only [tc0GateDepth, List.foldl_map]
    apply Nat.add_le_add_left
    have hgen : ∀ (l₁ : List Nat) (l₂ : List Int) (init₁ init₂ : Nat),
        l₁.length = l₂.length → (∀ s ∈ l₁, s < gs'.length) → init₁ ≤ init₂ →
        (l₁.zip l₂).foldl (fun acc pr => max acc ((tc0Depths st.gs).getD
          (if 0 ≤ pr.2 then (st.pairs.getD pr.1 (0, 0)).1 else (st.pairs.getD pr.1 (0, 0)).2) 0))
          init₁ ≤ l₁.foldl (fun acc s => max acc ((tc0Depths gs').getD s 0)) init₂ := by
      intro l₁; induction l₁ with
      | nil => intro l₂ init₁ init₂ _ _ hi; simp [hi]
      | cons s ss ih =>
          intro l₂ init₁ init₂ hle hsm hi
          cases l₂ with
          | nil => simp at hle
          | cons w ws =>
              simp only [List.zip_cons_cons, List.foldl_cons]
              have hs_m := hpr s (hsm s List.mem_cons_self)
              have hdep : (tc0Depths st.gs).getD
                  (if 0 ≤ w then (st.pairs.getD s (0, 0)).1 else (st.pairs.getD s (0, 0)).2) 0 ≤
                  (tc0Depths gs').getD s 0 := by
                split_ifs <;> [exact hs_m.2.2.1; exact hs_m.2.2.2]
              exact ih ws _ _ (by simp at hle; exact hle) (fun u hu => hsm u (List.mem_cons_of_mem _ hu))
                (max_le (le_trans hi (Nat.le_max_left _ _)) (le_trans hdep (Nat.le_max_right _ _)))
    exact hgen srcs weights 0 0 hlen hsrcs (le_refl _)

/-- Specification of `dualTC0`: well-formed, monotone (`tc0Monotone`), depth `≤ C.depth`,
gates `≤ 2 * C.gates.length + 1`, and exact evaluation on `wordOfFun x ++ wordOfFun (!x)`. -/
theorem dualTC0_spec (n : Nat) (C : TC0Circuit) (hwf : C.WellFormed) (hvc : C.varCount = n) :
    (dualTC0 n C).WellFormed ∧ tc0Monotone (dualTC0 n C) ∧ (dualTC0 n C).varCount = 2 * n ∧
    (dualTC0 n C).depth ≤ C.depth ∧ (dualTC0 n C).gates.length ≤ 2 * C.gates.length + 1 ∧
    (dualTC0 n C).maxAbsWeight ≤ max C.maxAbsWeight 1 ∧
    ∀ x : Assignment n,
      (dualTC0 n C).eval (wordOfFun x ++ wordOfFun (fun i => !x i)) = C.eval (wordOfFun x) := by
  let maxW := max C.maxAbsWeight 1
  have hCwt : ∀ g ∈ C.gates, gateMaxAbsWeight g ≤ maxW := fun g hg =>
    le_trans ((tc0_maxAbsWeight_le_iff C C.maxAbsWeight).mp (le_refl _) g hg) (Nat.le_max_left _ _)
  have hind : ∀ (gs : List TC0GateOp) (x : Assignment n),
      (∀ i (hi : i < gs.length), gs[i].valid n i = true) →
      (∀ g ∈ gs, gateMaxAbsWeight g ≤ maxW) →
      let st := gs.foldl (dualStep n) ⟨[], []⟩
      st.pairs.length = gs.length ∧ st.gs.length ≤ 2 * gs.length ∧
      (∀ i (hi : i < st.gs.length), st.gs[i].valid (2 * n) i = true) ∧
      (∀ g ∈ st.gs, tc0GateMonotone g) ∧ (∀ g ∈ st.gs, gateMaxAbsWeight g ≤ maxW) ∧
      (∀ j < gs.length,
        (st.pairs.getD j (0, 0)).1 < st.gs.length ∧
        (st.pairs.getD j (0, 0)).2 < st.gs.length ∧
        (tc0Depths st.gs).getD (st.pairs.getD j (0, 0)).1 0 ≤ (tc0Depths gs).getD j 0 ∧
        (tc0Depths st.gs).getD (st.pairs.getD j (0, 0)).2 0 ≤ (tc0Depths gs).getD j 0) ∧
      (∀ v ∈ tc0Depths st.gs, v ≤ (tc0Depths gs).foldl max 0) ∧
      (∀ j < gs.length,
        OracleCircuit.lookup (tc0EvalGates (wordOfFun x ++ wordOfFun (fun i => !x i)) st.gs [])
          (st.pairs.getD j (0, 0)).1 =
          OracleCircuit.lookup (tc0EvalGates (wordOfFun x) gs []) j ∧
        OracleCircuit.lookup (tc0EvalGates (wordOfFun x ++ wordOfFun (fun i => !x i)) st.gs [])
          (st.pairs.getD j (0, 0)).2 =
          !(OracleCircuit.lookup (tc0EvalGates (wordOfFun x) gs []) j)) := by
    intro gs x
    induction gs using List.reverseRecOn with
    | nil =>
        intro _ _
        refine ⟨rfl, by simp, fun _ hi => absurd hi (Nat.not_lt_zero _),
          fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil,
          fun _ hj => absurd hj (Nat.not_lt_zero _), fun _ h => absurd h List.not_mem_nil,
          fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
    | append_singleton gs' g ih =>
        intro hval hwt_gs
        have hval_pre : ∀ i (hi : i < gs'.length), gs'[i].valid n i = true := fun i hi => by
          have h := hval i (by rw [List.length_append, List.length_singleton]; omega)
          rw [List.getElem_append_left hi] at h; exact h
        have hwt_pre : ∀ h ∈ gs', gateMaxAbsWeight h ≤ maxW := fun h hh =>
          hwt_gs h (List.mem_append_left _ hh)
        have hwt_g : gateMaxAbsWeight g ≤ maxW := hwt_gs g (List.mem_append_right _ List.mem_cons_self)
        have hg_val : g.valid n gs'.length = true := by
          have h := hval gs'.length (by rw [List.length_append, List.length_singleton]; omega)
          rw [getElem_append_right_of_sub _ (le_refl _) (by simp) (Nat.sub_self _)] at h
          exact h
        obtain ⟨hp_len, hgs_len, hgs_val, hgs_mono, hgs_wt, hpr_dep, hmax_dep, hev⟩ :=
          ih hval_pre hwt_pre
        set st := gs'.foldl (dualStep n) ⟨[], []⟩
        set w2 := wordOfFun x ++ wordOfFun (fun i => !x i)
        rw [List.foldl_append]; dsimp only [List.foldl_cons, List.foldl_nil]
        have hlup_in : ∀ (idx : Nat) (hidx : idx < n),
            OracleCircuit.lookup w2 idx = x ⟨idx, hidx⟩ ∧
            OracleCircuit.lookup w2 (n + idx) = !x ⟨idx, hidx⟩ := fun idx hidx => by
          have hwof_len : (wordOfFun x).length = n := by
            simp [wordOfFun, AC0DepthHierarchyHRST17Atlas.wordOfFun]
          refine ⟨?_, ?_⟩
          · dsimp only [w2]; rw [lookup_append_left _ _ (by rw [hwof_len]; exact hidx)]
            exact AC0DepthHierarchyHRST17Atlas.lookup_wordOfFun x ⟨idx, hidx⟩
          · dsimp only [w2]; rw [lookup_append_right _ _ (by rw [hwof_len]; omega),
              hwof_len, Nat.add_sub_cancel_left]
            exact AC0DepthHierarchyHRST17Atlas.lookup_wordOfFun (fun i => !x i) ⟨idx, hidx⟩
        cases g with
        | const b =>
            exact dualStep_pair_step w2 hp_len hgs_len hgs_val hgs_mono hgs_wt hpr_dep hmax_dep hev
              rfl rfl trivial trivial (Nat.zero_le _) (Nat.zero_le _) (le_refl _) (le_refl _) rfl rfl
        | input idx =>
            simp only [TC0GateOp.valid, decide_eq_true_eq] at hg_val
            exact dualStep_pair_step w2 hp_len hgs_len hgs_val hgs_mono hgs_wt hpr_dep hmax_dep hev
              (decide_eq_true (by omega)) (decide_eq_true (by omega)) trivial trivial
              (Nat.zero_le _) (Nat.zero_le _) (le_refl _) (le_refl _)
              ((hlup_in idx hg_val).1.trans (AC0DepthHierarchyHRST17Atlas.lookup_wordOfFun x ⟨idx, hg_val⟩).symm)
              ((hlup_in idx hg_val).2.trans
                (congrArg Bool.not (AC0DepthHierarchyHRST17Atlas.lookup_wordOfFun x ⟨idx, hg_val⟩)).symm)
        | neg s =>
            simp only [TC0GateOp.valid, decide_eq_true_eq] at hg_val
            simp only [dualStep, List.length_append, List.length_singleton]
            have hps := hpr_dep s hg_val
            have hes := hev s hg_val
            refine ⟨by rw [hp_len], le_trans hgs_len (Nat.mul_le_mul_left 2 (Nat.le_succ _)),
              hgs_val, hgs_mono, hgs_wt, fun j hj => ?_, fun v hv => ?_, fun j hj => ?_⟩
            · by_cases hjg : j < gs'.length
              · have hget : ((st.pairs ++ [(st.pairs.getD s (0, 0) |>.2,
                    st.pairs.getD s (0, 0) |>.1)]).getD j (0, 0)) = st.pairs.getD j (0, 0) := by
                  simp [List.getD_eq_getElem?_getD,
                    List.getElem?_append_left (by omega : j < st.pairs.length)]
                rw [hget, tc0Depths_getD_append_left gs' [.neg s] hjg]; exact hpr_dep j hjg
              · obtain rfl : j = gs'.length := by omega
                have hget : ((st.pairs ++ [(st.pairs.getD s (0, 0) |>.2,
                    st.pairs.getD s (0, 0) |>.1)]).getD gs'.length (0, 0)) =
                    ((st.pairs.getD s (0, 0)).2, (st.pairs.getD s (0, 0)).1) := by
                  rw [List.getD_eq_getElem?_getD,
                    List.getElem?_append_right (le_of_eq hp_len), hp_len, Nat.sub_self,
                    List.getElem?_cons_zero, Option.getD_some]
                rw [hget, tc0Depths_getD_self gs' (.neg s)]
                exact ⟨hps.2.1, hps.1, hps.2.2.2, hps.2.2.1⟩
            · rw [tc0Depths_append_eq]
              simp only [List.foldl_cons, List.foldl_nil]
              rw [List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil]
              exact le_trans (hmax_dep v hv) (Nat.le_max_left _ _)
            · by_cases hjg : j < gs'.length
              · have hget : ((st.pairs ++ [(st.pairs.getD s (0, 0) |>.2,
                    st.pairs.getD s (0, 0) |>.1)]).getD j (0, 0)) = st.pairs.getD j (0, 0) := by
                  simp [List.getD_eq_getElem?_getD,
                    List.getElem?_append_left (by omega : j < st.pairs.length)]
                rw [hget, tc0EvalGates_lookup_append_left (wordOfFun x) gs' [.neg s] []
                  (by rw [List.length_nil, Nat.zero_add]; exact hjg)]
                exact hev j hjg
              · obtain rfl : j = gs'.length := by omega
                have hget : ((st.pairs ++ [(st.pairs.getD s (0, 0) |>.2,
                    st.pairs.getD s (0, 0) |>.1)]).getD gs'.length (0, 0)) =
                    ((st.pairs.getD s (0, 0)).2, (st.pairs.getD s (0, 0)).1) := by
                  rw [List.getD_eq_getElem?_getD,
                    List.getElem?_append_right (le_of_eq hp_len), hp_len, Nat.sub_self,
                    List.getElem?_cons_zero, Option.getD_some]
                rw [hget, tc0EvalGates_lookup_self]
                dsimp only [TC0GateOp.eval]
                rw [hes.2, hes.1, Bool.not_not]; exact ⟨rfl, rfl⟩
        | maj srcs =>
            simp only [TC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] at hg_val
            let posSrcs := srcs.map fun s => (st.pairs.getD s (0, 0)).1
            let negSrcs := srcs.map fun s => (st.pairs.getD s (0, 0)).2
            let negGate := TC0GateOp.ltf negSrcs (List.replicate srcs.length (1 : Int))
              (((srcs.length + 1) / 2 : Nat) : Int)
            have hpv : (TC0GateOp.maj posSrcs).valid (2 * n) st.gs.length = true := by
              simp only [TC0GateOp.valid, posSrcs, List.all_map, List.all_eq_true, Function.comp_def,
                decide_eq_true_eq]
              exact fun s hs => (hpr_dep s (hg_val s hs)).1
            have hnv : negGate.valid (2 * n) st.gs.length = true := by
              simp only [TC0GateOp.valid, negGate, negSrcs, Bool.and_eq_true, List.length_map,
                List.length_replicate, List.all_map, List.all_eq_true, Function.comp_def,
                decide_eq_true_eq]
              exact ⟨trivial, fun s hs => (hpr_dep s (hg_val s hs)).2.1⟩
            have hnw : gateMaxAbsWeight negGate ≤ maxW := by
              dsimp only [negGate, gateMaxAbsWeight]
              have hrep : ∀ (k : Nat) (init : Nat), init ≤ 1 →
                  ((List.replicate k (1 : Int)).foldl (fun m w => max m w.natAbs) init) ≤ 1 := by
                intro k; induction k with
                | zero => intro _ hi; exact hi
                | succ _ ihk => intro _ hi; simp only [List.replicate_succ, List.foldl_cons]; exact ihk _ (by omega)
              exact le_trans (hrep _ 0 (Nat.zero_le 1)) (Nat.le_max_right _ _)
            have hpd : tc0GateDepth (tc0Depths st.gs) (.maj posSrcs) ≤
                tc0GateDepth (tc0Depths gs') (.maj srcs) := by
              simp only [tc0GateDepth, posSrcs, List.foldl_map]
              exact Nat.add_le_add_left (foldl_max_fun_mono srcs _ _ 0 0 (le_refl _)
                fun s hs => (hpr_dep s (hg_val s hs)).2.2.1) 1
            have hnd : tc0GateDepth (tc0Depths st.gs) negGate ≤
                tc0GateDepth (tc0Depths gs') (.maj srcs) := by
              simp only [tc0GateDepth, negGate, negSrcs, List.foldl_map]
              exact Nat.add_le_add_left (foldl_max_fun_mono srcs _ _ 0 0 (le_refl _)
                fun s hs => (hpr_dep s (hg_val s hs)).2.2.2) 1
            have hpe : (TC0GateOp.maj posSrcs).eval w2 (tc0EvalGates w2 st.gs []) =
                (TC0GateOp.maj srcs).eval (wordOfFun x) (tc0EvalGates (wordOfFun x) gs' []) := by
              have hflt_map : ∀ (l : List Nat), (∀ s ∈ l, s < gs'.length) →
                  ((l.map fun s => (st.pairs.getD s (0, 0)).1).filter
                    (OracleCircuit.lookup (tc0EvalGates w2 st.gs []))).length =
                  (l.filter (OracleCircuit.lookup (tc0EvalGates (wordOfFun x) gs' []))).length := by
                intro l hl; induction l with
                | nil => rfl
                | cons s ss ihs =>
                    have hs := hl s List.mem_cons_self
                    have ihs' := ihs fun u hu => hl u (List.mem_cons_of_mem _ hu)
                    simp only [List.map_cons, List.filter_cons, (hev s hs).1]
                    cases OracleCircuit.lookup (tc0EvalGates (wordOfFun x) gs' []) s <;>
                      simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, ihs']
              apply Bool.eq_iff_iff.mpr
              dsimp only [TC0GateOp.eval]
              rw [decide_eq_true_eq, decide_eq_true_eq, List.length_map, hflt_map srcs hg_val]
            have hne : negGate.eval w2 (tc0EvalGates w2 st.gs []) =
                !((TC0GateOp.maj srcs).eval (wordOfFun x) (tc0EvalGates (wordOfFun x) gs' [])) := by
              have hsum_neg : intSum (negSrcs.zip (List.replicate srcs.length (1 : Int)))
                  (fun pr => if OracleCircuit.lookup (tc0EvalGates w2 st.gs []) pr.1 then pr.2 else 0) =
                  ((srcs.length - (srcs.filter (OracleCircuit.lookup
                    (tc0EvalGates (wordOfFun x) gs' []))).length : Nat) : Int) := by
                have hrec : ∀ (l : List Nat), (∀ s ∈ l, s < gs'.length) →
                    intSum ((l.map fun s => (st.pairs.getD s (0, 0)).2).zip
                        (List.replicate l.length (1 : Int)))
                      (fun pr => if OracleCircuit.lookup (tc0EvalGates w2 st.gs []) pr.1 then pr.2 else 0) =
                    ((l.length - (l.filter (OracleCircuit.lookup
                      (tc0EvalGates (wordOfFun x) gs' []))).length : Nat) : Int) := by
                  intro l hl; induction l with
                  | nil => simp [intSum]
                  | cons s ss ihs =>
                      have hs := hl s List.mem_cons_self
                      have ihs' := ihs fun u hu => hl u (List.mem_cons_of_mem _ hu)
                      have hss_le := List.length_filter_le
                        (OracleCircuit.lookup (tc0EvalGates (wordOfFun x) gs' [])) ss
                      simp only [List.map_cons, List.length_cons, List.replicate_succ,
                        List.zip_cons_cons, intSum_cons, List.filter_cons]
                      have hlu2 : OracleCircuit.lookup (tc0EvalGates w2 st.gs [])
                          (st.pairs.getD s (0, 0)).2 =
                          !(OracleCircuit.lookup (tc0EvalGates (wordOfFun x) gs' []) s) :=
                        (hev s hs).2
                      simp only [hlu2, ihs']
                      cases hv : OracleCircuit.lookup (tc0EvalGates (wordOfFun x) gs' []) s
                      · simp; omega
                      · simp
                exact hrec srcs hg_val
              apply Bool.eq_iff_iff.mpr
              dsimp only [negGate, TC0GateOp.eval]
              rw [Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
              dsimp only [ltfWireSum]
              rw [hsum_neg]
              have hfl := List.length_filter_le
                (OracleCircuit.lookup (tc0EvalGates (wordOfFun x) gs' [])) srcs
              omega
            exact dualStep_pair_step w2 hp_len hgs_len hgs_val hgs_mono hgs_wt hpr_dep hmax_dep hev
              hpv hnv trivial (fun w hw => by obtain rfl := List.eq_of_mem_replicate hw; omega)
              (Nat.zero_le _) hnw hpd hnd hpe hne
        | ltf srcs weights th =>
            simp only [TC0GateOp.valid, Bool.and_eq_true, List.all_eq_true,
              decide_eq_true_eq] at hg_val
            have hwt_pos : ∀ w ∈ weights, w.natAbs ≤ maxW := fun w hw =>
              le_trans (mem_natAbs_le_foldl_max weights w 0 hw) hwt_g
            have hwt_neg : ∀ w ∈ weights.map (-·), w.natAbs ≤ maxW := fun w hw => by
              obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
              simpa [Int.natAbs_neg] using hwt_pos v hv
            have hp_props := mkPosLTF_props (n := n) st gs' srcs weights th hg_val.1 hg_val.2
              hwt_pos hpr_dep
            have hn_props := mkPosLTF_props (n := n) st gs' srcs (weights.map (-·)) (1 - th)
              (by simp [hg_val.1]) hg_val.2 hwt_neg hpr_dep
            have hln_orig : (tc0EvalGates (wordOfFun x) gs' []).length = gs'.length := by
              rw [tc0EvalGates_length_eq, List.length_nil, Nat.zero_add]
            have hpairs_ok : ∀ k < (tc0EvalGates (wordOfFun x) gs' []).length,
                OracleCircuit.lookup (tc0EvalGates w2 st.gs []) (st.pairs.getD k (0, 0)).1 =
                  OracleCircuit.lookup (tc0EvalGates (wordOfFun x) gs' []) k ∧
                OracleCircuit.lookup (tc0EvalGates w2 st.gs []) (st.pairs.getD k (0, 0)).2 =
                  !(OracleCircuit.lookup (tc0EvalGates (wordOfFun x) gs' []) k) :=
              fun k hk => hev k (hln_orig ▸ hk)
            have hpe : (mkPosLTF st.pairs srcs weights th).eval w2 (tc0EvalGates w2 st.gs []) =
                (TC0GateOp.ltf srcs weights th).eval (wordOfFun x)
                  (tc0EvalGates (wordOfFun x) gs' []) := by
              have hm1 := mkPosLTF_eval_eq st.pairs _ _ hpairs_ok srcs weights th hg_val.1
                (fun s hs => by rw [hln_orig]; exact hg_val.2 s hs)
              have hev_ignore : (mkPosLTF st.pairs srcs weights th).eval w2
                    (tc0EvalGates w2 st.gs []) =
                  (mkPosLTF st.pairs srcs weights th).eval [] (tc0EvalGates w2 st.gs []) := by
                dsimp only [mkPosLTF, TC0GateOp.eval]
              rw [hev_ignore, hm1]; rfl
            have hne : (mkPosLTF st.pairs srcs (weights.map (-·)) (1 - th)).eval w2
                  (tc0EvalGates w2 st.gs []) =
                !((TC0GateOp.ltf srcs weights th).eval (wordOfFun x)
                  (tc0EvalGates (wordOfFun x) gs' [])) := by
              have hm2 := mkPosLTF_eval_eq st.pairs _ _ hpairs_ok srcs (weights.map (-·)) (1 - th)
                (by simp [hg_val.1]) (fun s hs => by rw [hln_orig]; exact hg_val.2 s hs)
              have hev_ignore : (mkPosLTF st.pairs srcs (weights.map (-·)) (1 - th)).eval w2
                    (tc0EvalGates w2 st.gs []) =
                  (mkPosLTF st.pairs srcs (weights.map (-·)) (1 - th)).eval []
                    (tc0EvalGates w2 st.gs []) := by
                dsimp only [mkPosLTF, TC0GateOp.eval]
              rw [hev_ignore, hm2, ltfWireSum_neg]
              apply Bool.eq_iff_iff.mpr
              simp only [TC0GateOp.eval, decide_eq_true_eq, Bool.not_eq_true',
                decide_eq_false_iff_not]
              omega
            exact dualStep_pair_step w2 hp_len hgs_len hgs_val hgs_mono hgs_wt hpr_dep hmax_dep hev
              hp_props.1 hn_props.1 hp_props.2.1 hn_props.2.1 hp_props.2.2.1 hn_props.2.2.1
              hp_props.2.2.2 hn_props.2.2.2 hpe hne
  -- Assemble `dualTC0 n C`.
  have hval_C : ∀ i (hi : i < C.gates.length), C.gates[i].valid n i = true := fun i hi => by
    have := hwf.2 ⟨i, hi⟩; rwa [hvc] at this
  have h0 := hind C.gates (fun _ => false) hval_C hCwt
  obtain ⟨h0_plen, h0_glen, h0_val, h0_mono, h0_wt, h0_pr, h0_max, _⟩ := h0
  set finSt := C.gates.foldl (dualStep n) ⟨[], []⟩
  have hpr_out := h0_pr C.output hwf.1
  have hpr_def : finSt.pairs.getD C.output (finSt.gs.length, finSt.gs.length) =
      finSt.pairs.getD C.output (0, 0) := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [h0_plen]; exact hwf.1)]
  refine ⟨⟨?_, fun ⟨i, hi⟩ => ?_⟩, ?_, rfl, ?_, ?_, ?_, fun x => ?_⟩
  · change (finSt.pairs.getD C.output (finSt.gs.length, finSt.gs.length)).1 <
        (finSt.gs ++ [TC0GateOp.const false]).length
    rw [hpr_def, List.length_append, List.length_singleton]
    exact Nat.lt_succ_of_le (Nat.le_of_lt hpr_out.1)
  · let gs := finSt.gs ++ [TC0GateOp.const false]
    have hget : (dualTC0 n C).gates[i] = gs[i]'(by simpa [dualTC0, gs] using hi) := rfl
    have hvc_eq : (dualTC0 n C).varCount = 2 * n := rfl
    rw [hget, hvc_eq]
    by_cases hist : i < finSt.gs.length
    · dsimp only [gs]; rw [List.getElem_append_left hist]; exact h0_val i hist
    · have hi_lt : i < gs.length := by simpa [dualTC0, gs] using hi
      have hi_eq : i = finSt.gs.length := by
        dsimp only [gs] at hi_lt
        rw [List.length_append, List.length_singleton] at hi_lt; omega
      subst hi_eq
      dsimp only [gs]
      rw [getElem_append_right_of_sub _ (le_refl _) (by simp) (Nat.sub_self _)]
      rfl
  · intro g hg
    simp only [dualTC0, List.mem_append, List.mem_singleton] at hg
    rcases hg with h | rfl
    · exact h0_mono g h
    · trivial
  · simp only [dualTC0, ThresholdAndNaturalProofsFrontier.TC0Circuit.depth, tc0Depths_append_eq,
      List.foldl_cons, List.foldl_nil]
    apply foldl_max_le_bound _ 0 C.depth (Nat.zero_le _)
    intro v hv
    simp only [List.mem_append, List.mem_singleton] at hv
    rcases hv with h | rfl
    · exact h0_max v h
    · simp [tc0GateDepth]
  · simp only [dualTC0, List.length_append, List.length_singleton]; exact Nat.add_le_add_right h0_glen 1
  · rw [tc0_maxAbsWeight_le_iff]
    intro g hg
    simp only [dualTC0, List.mem_append, List.mem_singleton] at hg
    rcases hg with h | rfl
    · exact h0_wt g h
    · simp [gateMaxAbsWeight]
  · obtain ⟨_, _, _, _, _, _, _, hx_ev⟩ := hind C.gates x hval_C hCwt
    have hev_out := (hx_ev C.output hwf.1).1
    change OracleCircuit.lookup (tc0EvalGates (wordOfFun x ++ wordOfFun fun i => !x i)
        (finSt.gs ++ [TC0GateOp.const false]) [])
        (finSt.pairs.getD C.output (finSt.gs.length, finSt.gs.length)).1 = _
    rw [hpr_def, tc0EvalGates_lookup_append_left _ finSt.gs [.const false] []
      (by rw [List.length_nil, Nat.zero_add]; exact hpr_out.1)]
    exact hev_out

/-- Prefix Hamming weight over indices `< k`. -/
def wtVecPrefix {n : Nat} (x : Assignment n) : Nat → Nat
  | 0 => 0
  | k + 1 => wtVecPrefix x k + (if h : k < n then if x ⟨k, h⟩ then 1 else 0 else 0)

/-- `wtVecPrefix x n` equals `wtVec x`. -/
theorem wtVecPrefix_eq_wtVec {n : Nat} (x : Assignment n) : wtVecPrefix x n = wtVec x := by
  have hgen : ∀ k, k ≤ n → (wtVecPrefix x k : Int) =
      intSum (List.range k) (fun i => if h : i < n then if x ⟨i, h⟩ then 1 else 0 else 0) := by
    intro k hk; induction k with
    | zero => simp [wtVecPrefix, intSum]
    | succ k ih =>
        rw [wtVecPrefix, List.range_succ, intSum_append]
        simp only [intSum_cons, intSum_nil, Int.add_zero]
        have ih' := ih (by omega); push_cast; rw [ih']; congr 1
        by_cases hkn : k < n <;> simp [hkn]
  have h0 := hgen n (le_refl _)
  have hwt : (wtVec x : Int) = intSum (List.finRange n) (fun i => if x i then 1 else 0) := by
    have hrec : ∀ (l : List (Fin n)),
        ((l.countP (fun i => x i) : Nat) : Int) = intSum l (fun i => if x i then 1 else 0) := by
      intro l; induction l with
      | nil => simp [intSum]
      | cons a as ih =>
          simp only [List.countP_cons, intSum_cons]
          cases ha : x a with
          | false => simp [ih]
          | true => simp [ih]; omega
    exact hrec (List.finRange n)
  rw [finRange_intSum_eq_range] at hwt
  have hcongr : intSum (List.range n)
      (fun k => if h : k < n then if x ⟨k, h⟩ then (1 : Int) else 0 else 0) =
      intSum (List.range n)
        (fun k => if h : k < n then if x ⟨k, h⟩ = true then 1 else 0 else 0) :=
    intSum_congr fun _ _ => rfl
  rw [hcongr, ← hwt] at h0; exact_mod_cast h0

-- Threshold gate `M_{w, j}(x)` asserting `w ≤ ∑_{i ≠ j} x_i` over input gates `0..n-1`.
private def invMGate (n w j : Nat) : TC0GateOp :=
  let srcs := (List.range n).filter (· != j)
  .ltf srcs (List.replicate srcs.length 1) (w : Int)

-- Gate transformation shifting `dualTC0` indices by `n` and substituting `invMGate` on `n + j`.
private def substDualGate (n w off : Nat) : TC0GateOp → TC0GateOp
  | .const b => .const b
  | .input idx => if idx < n then .input idx else invMGate n w (idx - n)
  | .neg s => .neg (off + s)
  | .maj srcs => .maj (srcs.map (off + ·))
  | .ltf srcs ws th => .ltf (srcs.map (off + ·)) ws th

-- Evaluates `invMGate n w j` against input wires `0..n-1` holding `x`.
private theorem invMGate_eval {n w j : Nat} (hj : j < n) (x : Assignment n)
    (prev : List Bool) (hprev : ∀ i (hi : i < n), prev.getD i false = x ⟨i, hi⟩) :
    (invMGate n w j).eval (wordOfFun x) prev =
      decide (w ≤ wtVec x - if x ⟨j, hj⟩ then 1 else 0) := by
  have hsum : ∀ (l : List Nat), (∀ i ∈ l, i < n) →
      intSum (l.zip (List.replicate l.length (1 : Int)))
        (fun pr => if OracleCircuit.lookup prev pr.1 then pr.2 else 0) =
      intSum l (fun i => if h : i < n then if x ⟨i, h⟩ then 1 else 0 else 0) := by
    intro l hl; induction l with
    | nil => simp [intSum]
    | cons a as ih =>
        have ha := hl a List.mem_cons_self
        have ih' := ih fun u hu => hl u (List.mem_cons_of_mem _ hu)
        simp only [List.length_cons, List.replicate_succ, List.zip_cons_cons, intSum_cons, ih']
        have hlu : OracleCircuit.lookup prev a = x ⟨a, ha⟩ := by
          dsimp only [OracleCircuit.lookup]; rw [← List.getD_eq_getElem?_getD]; exact hprev a ha
        simp only [hlu, dite_eq_left ha]
  let term (i : Nat) : Int := if h : i < n then if x ⟨i, h⟩ then 1 else 0 else 0
  have hterm_nn : ∀ l : List Nat, 0 ≤ intSum l term := by
    intro l; induction l with
    | nil => simp [intSum]
    | cons a as iha =>
        simp only [intSum_cons]
        have ha_nn : 0 ≤ term a := by
          by_cases han : a < n
          · dsimp only [term]; rw [dite_eq_left han]; cases x ⟨a, han⟩ <;> simp
          · simp [term, han]
        omega
  have hflt : intSum ((List.range n).filter (· != j)) term + term j = (wtVec x : Int) := by
    have hrec : ∀ k, k ≤ n →
        intSum ((List.range k).filter (· != j)) term + (if j < k then term j else 0) =
        (wtVecPrefix x k : Int) := by
      intro k hk; induction k with
      | zero => simp [wtVecPrefix, intSum]
      | succ k ih =>
          rw [List.range_succ, List.filter_append, intSum_append, wtVecPrefix]
          have ih' := ih (by omega)
          have hk_term : ((if h : k < n then if x ⟨k, h⟩ then (1 : Nat) else 0 else 0 : Nat) : Int) =
              term k := by
            by_cases hkn : k < n
            · simp [term, hkn]
            · simp [term, hkn]
          rw [Nat.cast_add, hk_term]
          by_cases hjk : j = k
          · subst hjk
            have hkeq : (j != j) = false := bne_self_eq_false j
            simp only [List.filter_cons, hkeq, Bool.false_eq_true, ↓reduceIte,
              List.filter_nil, intSum_nil, Int.add_zero]
            rw [ite_eq_right (Nat.lt_irrefl j)] at ih'
            rw [ite_eq_left (Nat.lt_succ_self j)]; omega
          · have hkne : (k != j) = true := bne_iff_ne.mpr (Ne.symm hjk)
            have hlt_iff : j < k + 1 ↔ j < k := ⟨fun h => by omega, fun h => by omega⟩
            simp only [List.filter_cons, List.filter_nil, hkne, ↓reduceIte,
              intSum_cons, intSum_nil, Int.add_zero]
            by_cases hjl : j < k
            · rw [ite_eq_left hjl] at ih'; rw [ite_eq_left (hlt_iff.mpr hjl)]; omega
            · have hjnot : ¬ (j < k + 1) := by rw [hlt_iff]; exact hjl
              rw [ite_eq_right hjl] at ih'; rw [ite_eq_right hjnot]; omega
    have h0 := hrec n (le_refl _)
    rw [wtVecPrefix_eq_wtVec, ite_eq_left hj] at h0; exact h0
  have hterm_j : term j = if x ⟨j, hj⟩ then 1 else 0 := dite_eq_left hj
  rw [hterm_j] at hflt
  have hs_nn := hterm_nn ((List.range n).filter (· != j))
  dsimp only [term] at hflt hs_nn
  apply Bool.eq_iff_iff.mpr
  dsimp only [invMGate, TC0GateOp.eval]
  rw [decide_eq_true_eq, decide_eq_true_eq]
  dsimp only [ltfWireSum]
  rw [hsum _ fun i hi => List.mem_range.mp (List.mem_filter.mp hi).1]
  cases hx : x ⟨j, hj⟩
  · simp only [hx, Bool.false_eq_true, ↓reduceIte, Int.add_zero, Nat.sub_zero] at hflt ⊢; omega
  · have hwt1 : 1 ≤ wtVec x := by simp only [hx, ↓reduceIte] at hflt; omega
    simp only [hx, ↓reduceIte] at hflt ⊢; omega

-- `g_w` monotone `TC0Circuit` computing `decide (w + 1 ≤ wtVec x)`.
private def lemma32G (n w : Nat) : TC0Circuit :=
  { varCount := n
    gates := (List.range n).map TC0GateOp.input ++
      [.ltf (List.range n) (List.replicate n (1 : Int)) ((w + 1 : Nat) : Int)]
    output := n }

-- `h_w` monotone `TC0Circuit` computing `T_{w+1}(x) || (T_w(x) && D(x, M_w(x)))`.
private def lemma32H (n w : Nat) (D : TC0Circuit) : TC0Circuit :=
  let ins := (List.range n).map TC0GateOp.input
  let mid := D.gates.map (substDualGate n w n)
  let b := n + D.gates.length
  let tw1 := TC0GateOp.ltf (List.range n) (List.replicate n (1 : Int)) ((w + 1 : Nat) : Int)
  let tw := TC0GateOp.ltf (List.range n) (List.replicate n (1 : Int)) (w : Int)
  let comb := TC0GateOp.ltf [b, b + 1, n + D.output] [2, 1, 1] 2
  { varCount := n
    gates := ins ++ mid ++ [tw1, tw, comb]
    output := b + 2 }

-- Exact evaluation of a pure threshold gate over input wires `0..n-1`.
private theorem inputThreshold_eval {n t : Nat} (x : Assignment n) (prev : List Bool)
    (hprev : ∀ i (hi : i < n), prev.getD i false = x ⟨i, hi⟩) :
    (TC0GateOp.ltf (List.range n) (List.replicate n (1 : Int)) (t : Int)).eval (wordOfFun x) prev =
      decide (t ≤ wtVec x) := by
  have hrec : ∀ k, k ≤ n →
      intSum ((List.range k).zip (List.replicate k (1 : Int)))
        (fun pr => if OracleCircuit.lookup prev pr.1 then pr.2 else 0) =
      (wtVecPrefix x k : Int) := by
    intro k hk; induction k with
    | zero => simp [wtVecPrefix, intSum]
    | succ k ih =>
        rw [List.range_succ, List.replicate_succ', List.zip_append (by simp),
          intSum_append, wtVecPrefix]
        simp only [List.zip_cons_cons, List.zip_nil_left, intSum_cons, intSum_nil, Int.add_zero]
        have ih' := ih (by omega)
        have hlu : OracleCircuit.lookup prev k = x ⟨k, by omega⟩ := by
          dsimp only [OracleCircuit.lookup]; rw [← List.getD_eq_getElem?_getD]; exact hprev k (by omega)
        push_cast; rw [ih', hlu, dite_eq_left (by omega : k < n)]
        cases x ⟨k, by omega⟩ <;> simp
  apply Bool.eq_iff_iff.mpr
  dsimp only [TC0GateOp.eval]
  rw [decide_eq_true_eq, decide_eq_true_eq]
  dsimp only [ltfWireSum]
  rw [hrec n (le_refl _), wtVecPrefix_eq_wtVec]; omega

-- Every `true` entry witnesses `1 ≤ wtVec x`.
private theorem one_le_wtVec_of_eq_true {n : Nat} {x : Assignment n} {i : Fin n}
    (hxi : x i = true) : 1 ≤ wtVec x :=
  Nat.succ_le_of_lt (List.countP_pos_iff.mpr ⟨i, List.mem_finRange i, hxi⟩)

-- Specification of `lemma32G` and `lemma32H` when `D = dualTC0 n C`.
private theorem lemma32GH_spec {n : Nat} (C D : TC0Circuit)
    (hDwf : D.WellFormed) (hDmono : tc0Monotone D) (hDvc : D.varCount = 2 * n)
    (hDdep : D.depth ≤ C.depth) (hDlen : D.gates.length ≤ 2 * C.gates.length + 1)
    (hDwt : D.maxAbsWeight ≤ max C.maxAbsWeight 1)
    (hCeq : ∀ x : Assignment n, D.eval (wordOfFun x ++ wordOfFun (fun i => !x i)) = C.eval (wordOfFun x))
    (w : Nat) :
    let gw := lemma32G n w
    let hw := lemma32H n w D
    (gw.WellFormed ∧ tc0Monotone gw ∧ gw.varCount = n ∧ gw.depth ≤ C.depth + 2 ∧
      gw.gates.length ≤ 2 * C.gates.length + n + 4 ∧ gw.maxAbsWeight ≤ max C.maxAbsWeight 2 ∧
      ∀ x : Assignment n, gw.eval (wordOfFun x) = decide (w + 1 ≤ wtVec x)) ∧
    (hw.WellFormed ∧ tc0Monotone hw ∧ hw.varCount = n ∧ hw.depth ≤ C.depth + 2 ∧
      hw.gates.length ≤ 2 * C.gates.length + n + 4 ∧ hw.maxAbsWeight ≤ max C.maxAbsWeight 2 ∧
      ∀ x : Assignment n,
        (decide (w + 1 ≤ wtVec x) = true → hw.eval (wordOfFun x) = true) ∧
        (hw.eval (wordOfFun x) = true → decide (w ≤ wtVec x) = true) ∧
        ((!gw.eval (wordOfFun x) && hw.eval (wordOfFun x)) =
          (decide (wtVec x = w) && C.eval (wordOfFun x)))) := by
  let ins := (List.range n).map TC0GateOp.input
  have hins_len : ins.length = n := by simp [ins]
  have hins_val : ∀ i (hi : i < ins.length), ins[i].valid n i = true := fun i hi => by
    have hin : i < n := by rw [hins_len] at hi; exact hi
    simp [ins, TC0GateOp.valid, hin]
  have hins_ev : ∀ x : Assignment n,
      tc0EvalGates (wordOfFun x) ins [] =
        (List.range n).map (fun i => if h : i < n then x ⟨i, h⟩ else false) := by
    intro x
    have hrec : ∀ k, k ≤ n → tc0EvalGates (wordOfFun x) ((List.range k).map TC0GateOp.input) [] =
        (List.range k).map (fun i => if h : i < n then x ⟨i, h⟩ else false) := by
      intro k hk; induction k with
      | zero => rfl
      | succ k ih =>
          rw [List.range_succ, List.map_append, List.map_singleton, tc0EvalGates_append_eq,
            ih (by omega), List.map_append, List.map_singleton]
          dsimp only [tc0EvalGates, TC0GateOp.eval]
          simp [AC0DepthHierarchyHRST17Atlas.lookup_wordOfFun x ⟨k, by omega⟩, show k < n by omega]
    exact hrec n (le_refl _)
  have hins_getD : ∀ (x : Assignment n) i (hi : i < n),
      (tc0EvalGates (wordOfFun x) ins []).getD i false = x ⟨i, hi⟩ := fun x i hi => by
    rw [hins_ev x, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (by rw [List.length_range]; exact hi)]
    simp [hi]
  have hins_ds : tc0Depths ins = List.replicate n 0 := by
    have hrec : ∀ k, tc0Depths ((List.range k).map TC0GateOp.input) = List.replicate k 0 := by
      intro k; induction k with
      | zero => rfl
      | succ k ih =>
          rw [List.range_succ, List.map_append, List.map_singleton, tc0Depths_append_eq, ih]
          simp [tc0GateDepth, List.replicate_succ']
    exact hrec n
  have hrep1_wt : ∀ k init, init ≤ 1 →
      ((List.replicate k (1 : Int)).foldl (fun m v => max m v.natAbs) init) ≤ 1 := by
    intro k; induction k with
    | zero => intro _ hi; exact hi
    | succ _ ihk => intro _ hi; simp only [List.replicate_succ, List.foldl_cons]; exact ihk _ (by omega)
  have hgw_res : (lemma32G n w).WellFormed ∧ tc0Monotone (lemma32G n w) ∧ (lemma32G n w).varCount = n ∧
      (lemma32G n w).depth ≤ C.depth + 2 ∧ (lemma32G n w).gates.length ≤ 2 * C.gates.length + n + 4 ∧
      (lemma32G n w).maxAbsWeight ≤ max C.maxAbsWeight 2 ∧
      ∀ x : Assignment n, (lemma32G n w).eval (wordOfFun x) = decide (w + 1 ≤ wtVec x) := by
    refine ⟨⟨by simp [lemma32G], fun ⟨i, hi⟩ => ?_⟩, fun g hg => ?_, rfl, ?_,
      by simp [lemma32G]; omega, ?_, fun x => ?_⟩
    · let gs := ins ++ [TC0GateOp.ltf (List.range n) (List.replicate n (1 : Int)) ((w + 1 : Nat) : Int)]
      have hget : (lemma32G n w).gates[i] = gs[i]'(show i < gs.length from hi) := rfl
      have hvc_eq : (lemma32G n w).varCount = n := rfl
      rw [hget, hvc_eq]
      by_cases hin : i < n
      · dsimp only [gs]
        rw [List.getElem_append_left (by simp only [hins_len]; exact hin)]
        exact hins_val i (by simp only [hins_len]; exact hin)
      · have hi_lt : i < gs.length := show i < gs.length from hi
        have hieq : i = n := by dsimp only [gs] at hi_lt; simp [hins_len] at hi_lt; omega
        dsimp only [gs]
        rw [getElem_append_right_of_sub (j := 0) _ (by simp only [hins_len, hieq]; exact le_refl _)
          (by simp) (by simp only [hins_len, hieq, Nat.sub_self]), List.getElem_cons_zero, hieq]
        simp only [TC0GateOp.valid, Bool.and_eq_true, List.length_range, List.length_replicate,
          List.all_eq_true, decide_eq_true_eq]
        exact ⟨by simp, fun s hs => List.mem_range.mp hs⟩
    · simp only [lemma32G, List.mem_append, List.mem_map, List.mem_singleton] at hg
      rcases hg with ⟨_, _, rfl⟩ | rfl
      · trivial
      · intro v hv; obtain rfl := List.eq_of_mem_replicate hv; omega
    · simp only [lemma32G, ThresholdAndNaturalProofsFrontier.TC0Circuit.depth, tc0Depths_append_eq,
        List.foldl_cons, List.foldl_nil]
      change (tc0Depths ins ++ [tc0GateDepth (tc0Depths ins) _]).foldl max 0 ≤ C.depth + 2
      rw [hins_ds]
      have hfl : (List.range n).foldl (fun acc s => max acc ((List.replicate n 0).getD s 0)) 0 ≤ 0 := by
        apply foldl_max_getD_le_bound _ (List.replicate n 0) 0 0 (le_refl _)
        intro s hs; have hsn := List.mem_range.mp hs
        simp [List.getD_eq_getElem?_getD, hsn]
      apply foldl_max_le_bound _ 0 (C.depth + 2) (Nat.zero_le _)
      intro v hv; rcases List.mem_append.mp hv with h1 | h2
      · obtain ⟨_, rfl⟩ := List.mem_replicate.mp h1; omega
      · simp only [List.mem_singleton] at h2; subst h2; simp only [tc0GateDepth]; omega
    · rw [tc0_maxAbsWeight_le_iff]
      intro g hg; simp only [lemma32G, List.mem_append, List.mem_map, List.mem_singleton] at hg
      rcases hg with ⟨_, _, rfl⟩ | rfl
      · simp [gateMaxAbsWeight]
      · simp only [gateMaxAbsWeight]; exact le_trans (hrep1_wt n 0 (Nat.zero_le _)) (by omega)
    · dsimp only [lemma32G, ThresholdAndNaturalProofsFrontier.TC0Circuit.eval]
      have hs := tc0EvalGates_lookup_self (wordOfFun x) ins
        (TC0GateOp.ltf (List.range n) (List.replicate n (1 : Int)) ((w + 1 : Nat) : Int))
      rw [hins_len] at hs
      change OracleCircuit.lookup (tc0EvalGates (wordOfFun x) (ins ++ [_]) []) n = _
      rw [hs]
      exact inputThreshold_eval x _ (hins_getD x)
  -- Prefix compilation of `mid = D.gates.map (substDualGate n w n)`.
  let mid := D.gates.map (substDualGate n w n)
  let tw1 := TC0GateOp.ltf (List.range n) (List.replicate n (1 : Int)) ((w + 1 : Nat) : Int)
  let tw := TC0GateOp.ltf (List.range n) (List.replicate n (1 : Int)) (w : Int)
  let comb := TC0GateOp.ltf [n + D.gates.length, n + D.gates.length + 1, n + D.output] [2, 1, 1] 2
  have hmid_len : mid.length = D.gates.length := List.length_map _
  have hsub_props : ∀ (ds : List TC0GateOp),
      (∀ i (hi : i < ds.length), ds[i].valid (2 * n) i = true) →
      (∀ g ∈ ds, tc0GateMonotone g) → (∀ g ∈ ds, gateMaxAbsWeight g ≤ max C.maxAbsWeight 1) →
      (∀ i (hi : i < ds.length),
        let mp := ds.map (substDualGate n w n)
        (mp[i]'(by simp [mp, hi])).valid n (n + i) = true) ∧
      (∀ g ∈ ds.map (substDualGate n w n), tc0GateMonotone g) ∧
      (∀ g ∈ ds.map (substDualGate n w n), gateMaxAbsWeight g ≤ max C.maxAbsWeight 2) ∧
      (∀ i (hi : i < ds.length),
        (tc0Depths (ins ++ ds.map (substDualGate n w n))).getD (n + i) 0 ≤
          (tc0Depths ds).getD i 0 + 1) ∧
      (∀ v ∈ tc0Depths (ins ++ ds.map (substDualGate n w n)),
        v ≤ (tc0Depths ds).foldl max 0 + 1) ∧
      (∀ x : Assignment n,
        let yw : Assignment n := fun j => decide (w ≤ wtVec x - if x j then 1 else 0)
        ∀ i (hi : i < ds.length),
          OracleCircuit.lookup (tc0EvalGates (wordOfFun x)
            (ins ++ ds.map (substDualGate n w n)) []) (n + i) =
          OracleCircuit.lookup (tc0EvalGates (wordOfFun x ++ wordOfFun yw) ds []) i) := by
    intro ds
    induction ds using List.reverseRecOn with
    | nil =>
        intro _ _ _
        refine ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ h => by simp at h,
          fun _ h => by simp at h, fun _ hi => absurd hi (Nat.not_lt_zero _), fun v hv => ?_,
          fun _ _ hi => absurd hi (Nat.not_lt_zero _)⟩
        simp only [List.map_nil, List.append_nil, hins_ds] at hv
        obtain ⟨_, rfl⟩ := List.mem_replicate.mp hv; omega
    | append_singleton ds' g ih =>
        intro hdv hdm hdw
        have ih' := ih
          (fun i hi => by
            have h := hdv i (by rw [List.length_append, List.length_singleton]; omega)
            rw [List.getElem_append_left hi] at h; exact h)
          (fun h hh => hdm h (List.mem_append_left _ hh))
          (fun h hh => hdw h (List.mem_append_left _ hh))
        have hg_v : g.valid (2 * n) ds'.length = true := by
          have h := hdv ds'.length (by rw [List.length_append, List.length_singleton]; omega)
          rw [getElem_append_right_of_sub _ (le_refl _) (by simp) (Nat.sub_self _)] at h
          exact h
        have hg_m : tc0GateMonotone g := hdm g (List.mem_append_right _ List.mem_cons_self)
        have hg_w : gateMaxAbsWeight g ≤ max C.maxAbsWeight 1 :=
          hdw g (List.mem_append_right _ List.mem_cons_self)
        have hg_sub_v : (substDualGate n w n g).valid n (n + ds'.length) = true := by
          cases g with
          | const _ => rfl
          | input idx =>
              simp only [TC0GateOp.valid, decide_eq_true_eq] at hg_v
              dsimp only [substDualGate]; split_ifs with hidx
              · simp [TC0GateOp.valid, hidx]
              · simp only [invMGate, TC0GateOp.valid, Bool.and_eq_true, List.length_replicate,
                  List.all_eq_true, decide_eq_true_eq]
                exact ⟨by simp, fun s hs =>
                  Nat.lt_of_lt_of_le (List.mem_range.mp (List.mem_filter.mp hs).1) (by omega)⟩
          | neg _ => exact False.elim hg_m
          | maj srcs =>
              simp only [TC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] at hg_v
              simp only [substDualGate, TC0GateOp.valid, List.all_eq_true, decide_eq_true_eq]
              intro y hy; obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy
              exact Nat.add_lt_add_left (hg_v s hs) n
          | ltf srcs ws th =>
              simp only [TC0GateOp.valid, Bool.and_eq_true, List.all_eq_true,
                decide_eq_true_eq] at hg_v
              simp only [substDualGate, TC0GateOp.valid, Bool.and_eq_true, List.length_map,
                List.all_eq_true, decide_eq_true_eq]
              exact ⟨hg_v.1, fun y hy => by
                obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy
                exact Nat.add_lt_add_left (hg_v.2 s hs) n⟩
        have hg_sub_m : tc0GateMonotone (substDualGate n w n g) := by
          cases g with
          | const _ | maj _ => trivial
          | neg _ => exact False.elim hg_m
          | input idx =>
              dsimp only [substDualGate]; split_ifs
              · trivial
              · intro v hv; obtain rfl := List.eq_of_mem_replicate hv; omega
          | ltf _ _ _ => exact hg_m
        have hg_sub_w : gateMaxAbsWeight (substDualGate n w n g) ≤ max C.maxAbsWeight 2 := by
          cases g with
          | const _ | maj _ => simp [substDualGate, gateMaxAbsWeight]
          | neg _ => exact False.elim hg_m
          | input idx =>
              dsimp only [substDualGate]; split_ifs
              · simp [gateMaxAbsWeight]
              · simp only [invMGate, gateMaxAbsWeight]; exact le_trans (hrep1_wt _ 0 (Nat.zero_le _)) (by omega)
          | ltf _ _ _ => exact le_trans hg_w (by omega)
        have hsub_depth_g : tc0GateDepth (tc0Depths (ins ++ ds'.map (substDualGate n w n)))
            (substDualGate n w n g) ≤ tc0GateDepth (tc0Depths ds') g + 1 := by
          have hsrcs_d : ∀ srcs : List Nat, (∀ s ∈ srcs, s < ds'.length) →
              1 + (srcs.map (n + ·)).foldl (fun acc s =>
                max acc ((tc0Depths (ins ++ ds'.map (substDualGate n w n))).getD s 0)) 0 ≤
              (1 + srcs.foldl (fun acc s => max acc ((tc0Depths ds').getD s 0)) 0) + 1 := by
            intro srcs hsrcs
            rw [List.foldl_map]
            have hgen : ∀ (l : List Nat) i₁ i₂, (∀ s ∈ l, s < ds'.length) → i₁ ≤ i₂ + 1 →
                l.foldl (fun acc s => max acc ((tc0Depths (ins ++
                  ds'.map (substDualGate n w n))).getD (n + s) 0)) i₁ ≤
                l.foldl (fun acc s => max acc ((tc0Depths ds').getD s 0)) i₂ + 1 := by
              intro l; induction l with
              | nil => intro _ _ _ hi; exact hi
              | cons s ss ihs =>
                  intro i₁ i₂ hl hi; simp only [List.foldl_cons]
                  have h1 := ih'.2.2.2.1 s (hl s List.mem_cons_self)
                  refine ihs _ _ (fun u hu => hl u (List.mem_cons_of_mem _ hu)) ?_
                  omega
            have h0 := hgen srcs 0 0 hsrcs (by omega)
            omega
          cases g with
          | const _ => simp [substDualGate, tc0GateDepth]
          | neg _ => exact False.elim hg_m
          | input idx =>
              dsimp only [substDualGate]; split_ifs
              · simp [tc0GateDepth]
              · simp only [invMGate, tc0GateDepth]
                have hfl : ((List.range n).filter (· != idx - n)).foldl (fun acc s =>
                    max acc ((tc0Depths (ins ++
                      ds'.map (substDualGate n w n))).getD s 0)) 0 ≤ 0 := by
                  apply foldl_max_getD_le_bound _ (tc0Depths (ins ++ ds'.map (substDualGate n w n)))
                    0 0 (le_refl _)
                  intro s hs; have hsn := List.mem_range.mp (List.mem_filter.mp hs).1
                  have hpre : (tc0Depths (ins ++ ds'.map (substDualGate n w n))).getD s 0 = 0 := by
                    rw [tc0Depths_getD_append_left ins _ (by rw [hins_len]; exact hsn), hins_ds]
                    simp [List.getD_eq_getElem?_getD, hsn]
                  exact le_of_eq hpre
                omega
          | maj srcs =>
              simp only [TC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] at hg_v
              simp only [substDualGate, tc0GateDepth]
              exact hsrcs_d srcs hg_v
          | ltf srcs ws th =>
              simp only [TC0GateOp.valid, Bool.and_eq_true, List.all_eq_true,
                decide_eq_true_eq] at hg_v
              simp only [substDualGate, tc0GateDepth]
              exact hsrcs_d srcs hg_v.2
        refine ⟨fun i hi => ?_, fun h hm => ?_, fun h hm => ?_,
          fun i hi => ?_, fun v hv => ?_, fun x i hi => ?_⟩
        · simp only [List.length_append, List.length_singleton] at hi
          by_cases hlt : i < ds'.length
          · simp only [List.map_append, List.map_singleton]
            rw [List.getElem_append_left (by simp [hlt])]; exact ih'.1 i hlt
          · obtain rfl : i = ds'.length := by omega
            simp only [List.map_append, List.map_singleton]
            rw [getElem_append_right_of_sub (j := 0) _ (by simp) (by simp) (by simp),
              List.getElem_cons_zero]
            exact hg_sub_v
        · simp only [List.map_append, List.map_singleton, List.mem_append,
            List.mem_singleton] at hm
          rcases hm with h1 | rfl <;> [exact ih'.2.1 h h1; exact hg_sub_m]
        · simp only [List.map_append, List.map_singleton, List.mem_append,
            List.mem_singleton] at hm
          rcases hm with h1 | rfl <;> [exact ih'.2.2.1 h h1; exact hg_sub_w]
        · simp only [List.length_append, List.length_singleton] at hi
          simp only [List.map_append, List.map_singleton, ← List.append_assoc]
          by_cases hlt : i < ds'.length
          · rw [tc0Depths_getD_append_left (ins ++ ds'.map (substDualGate n w n)) _
                (by simp [hins_len]; exact hlt),
              tc0Depths_getD_append_left ds' [g] hlt]
            exact ih'.2.2.2.1 i hlt
          · obtain rfl : i = ds'.length := by omega
            rw [show n + ds'.length = (ins ++ ds'.map (substDualGate n w n)).length by simp [hins_len],
              tc0Depths_getD_self, tc0Depths_getD_self]
            exact hsub_depth_g
        · simp only [List.map_append, List.map_singleton, ← List.append_assoc] at hv
          rw [tc0Depths_append_eq] at hv
          rw [tc0Depths_append_eq]
          simp only [List.foldl_cons, List.foldl_nil, List.mem_append, List.mem_singleton] at hv ⊢
          rw [List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil]
          rcases hv with h1 | rfl
          · exact le_trans (ih'.2.2.2.2.1 v h1) (Nat.add_le_add_right (le_max_left _ _) 1)
          · exact le_trans hsub_depth_g (Nat.add_le_add_right (le_max_right _ _) 1)
        · simp only [List.length_append, List.length_singleton] at hi
          simp only [List.map_append, List.map_singleton, ← List.append_assoc]
          let yw : Assignment n := fun j => decide (w ≤ wtVec x - if x j then 1 else 0)
          by_cases hlt : i < ds'.length
          · rw [tc0EvalGates_lookup_append_left (wordOfFun x) _ _ []
                (by simp [hins_len]; exact hlt),
              tc0EvalGates_lookup_append_left (wordOfFun x ++ wordOfFun yw) ds' [g] []
                (by simp [hlt])]
            exact ih'.2.2.2.2.2 x i hlt
          · obtain rfl : i = ds'.length := by omega
            rw [show n + ds'.length = (ins ++ ds'.map (substDualGate n w n)).length by simp [hins_len],
              tc0EvalGates_lookup_self, tc0EvalGates_lookup_self]
            have hpre_i : ∀ k (hk : k < n),
                (tc0EvalGates (wordOfFun x)
                  (ins ++ ds'.map (substDualGate n w n)) []).getD k false = x ⟨k, hk⟩ := by
              intro k hk
              have hlu := tc0EvalGates_lookup_append_left (wordOfFun x) ins
                (ds'.map (substDualGate n w n)) []
                (by rw [List.length_nil, Nat.zero_add, hins_len]; exact hk)
              rw [List.getD_eq_getElem?_getD]
              exact hlu.trans (by
                dsimp only [OracleCircuit.lookup]; rw [← List.getD_eq_getElem?_getD]; exact hins_getD x k hk)
            cases g with
            | const _ => rfl
            | neg _ => exact False.elim hg_m
            | input idx =>
                simp only [TC0GateOp.valid, decide_eq_true_eq] at hg_v
                dsimp only [substDualGate]; split_ifs with hidx
                · dsimp only [TC0GateOp.eval]
                  have hwof_len : (wordOfFun x).length = n := by
                    simp [wordOfFun, AC0DepthHierarchyHRST17Atlas.wordOfFun]
                  rw [lookup_append_left _ _ (by rw [hwof_len]; exact hidx)]
                · have hwof_len : (wordOfFun x).length = n := by
                    simp [wordOfFun, AC0DepthHierarchyHRST17Atlas.wordOfFun]
                  have hidxn : idx - n < n := by omega
                  rw [invMGate_eval hidxn x _ hpre_i]
                  dsimp only [TC0GateOp.eval]
                  rw [lookup_append_right _ _ (by rw [hwof_len]; omega), hwof_len,
                    AC0DepthHierarchyHRST17Atlas.lookup_wordOfFun yw ⟨idx - n, hidxn⟩]
            | maj srcs =>
                simp only [TC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] at hg_v
                have hrec : ∀ (l : List Nat), (∀ s ∈ l, s < ds'.length) →
                    ((l.map (n + ·)).filter (OracleCircuit.lookup (tc0EvalGates (wordOfFun x)
                      (ins ++ ds'.map (substDualGate n w n)) []))).length =
                    (l.filter (OracleCircuit.lookup (tc0EvalGates
                      (wordOfFun x ++ wordOfFun yw) ds' []))).length := by
                  intro l hl; induction l with
                  | nil => rfl
                  | cons s ss ihs =>
                      have hs := hl s List.mem_cons_self
                      have heq := ih'.2.2.2.2.2 x s hs
                      simp only [List.map_cons, List.filter_cons, heq]
                      cases OracleCircuit.lookup (tc0EvalGates
                        (wordOfFun x ++ wordOfFun yw) ds' []) s with
                      | false => simp [ihs fun u hu => hl u (List.mem_cons_of_mem _ hu)]
                      | true => simp [ihs fun u hu => hl u (List.mem_cons_of_mem _ hu)]
                apply Bool.eq_iff_iff.mpr
                dsimp only [substDualGate, TC0GateOp.eval]
                rw [decide_eq_true_eq, decide_eq_true_eq, List.length_map, hrec srcs hg_v]
            | ltf srcs ws th =>
                simp only [TC0GateOp.valid, Bool.and_eq_true, List.all_eq_true,
                  decide_eq_true_eq] at hg_v
                have hcongr : ∀ (l : List (Nat × Int)), (∀ pr ∈ l, pr.1 < ds'.length) →
                    intSum (l.map fun pr => (n + pr.1, pr.2))
                      (fun pr => if OracleCircuit.lookup (tc0EvalGates (wordOfFun x)
                        (ins ++ ds'.map (substDualGate n w n)) []) pr.1 then pr.2 else 0) =
                    intSum l (fun pr => if OracleCircuit.lookup (tc0EvalGates
                      (wordOfFun x ++ wordOfFun yw) ds' []) pr.1 then pr.2 else 0) := by
                  intro l hl; induction l with
                  | nil => simp [intSum]
                  | cons a as iha =>
                      have ha := hl a List.mem_cons_self
                      have heq := ih'.2.2.2.2.2 x a.1 ha
                      simp only [List.map_cons, intSum_cons, heq]
                      rw [iha fun u hu => hl u (List.mem_cons_of_mem _ hu)]
                apply Bool.eq_iff_iff.mpr
                dsimp only [substDualGate, TC0GateOp.eval]
                rw [decide_eq_true_eq, decide_eq_true_eq]
                dsimp only [ltfWireSum]
                rw [map_add_zip n srcs ws, hcongr _ fun pr hpr => hg_v.2 pr.1 (List.of_mem_zip hpr).1]
  have hDval_gates : ∀ i (hi : i < D.gates.length), D.gates[i].valid (2 * n) i = true :=
    fun i hi => by have := hDwf.2 ⟨i, hi⟩; rwa [hDvc] at this
  have hDwt_gates : ∀ g ∈ D.gates, gateMaxAbsWeight g ≤ max C.maxAbsWeight 1 :=
    (tc0_maxAbsWeight_le_iff D (max C.maxAbsWeight 1)).mp hDwt
  obtain ⟨hsD1, hsD2, hsD3, hsD4, hsD5, hsD6⟩ := hsub_props D.gates hDval_gates hDmono hDwt_gates
  refine ⟨hgw_res, ?_, ?_, rfl, ?_, ?_, ?_, fun x => ?_⟩
  · refine ⟨by simp [lemma32H]; omega, fun ⟨i, hi⟩ => ?_⟩
    let gs := (ins ++ mid) ++ [tw1, tw, comb]
    have hget : (lemma32H n w D).gates[i] =
        gs[i]'(show i < gs.length from hi) := rfl
    have hvc_eq : (lemma32H n w D).varCount = n := rfl
    rw [hget, hvc_eq]
    by_cases hin : i < n
    · dsimp only [gs]
      have hlt_im : i < (ins ++ mid).length := by rw [List.length_append, hins_len]; omega
      rw [List.getElem_append_left hlt_im, List.getElem_append_left (by simp only [hins_len]; exact hin)]
      exact hins_val i (by simp only [hins_len]; exact hin)
    · dsimp only [gs]
      by_cases hmid : i - n < D.gates.length
      · have hlt_im : i < (ins ++ mid).length := by
          rw [List.length_append, hins_len, hmid_len]; omega
        rw [List.getElem_append_left hlt_im,
          List.getElem_append_right (by simp only [hins_len]; omega)]
        simp only [hins_len]
        have hvv := hsD1 (i - n) hmid
        have hie : n + (i - n) = i := by omega
        rw [hie] at hvv
        exact hvv
      · have hi_lt : i < gs.length := show i < gs.length from hi
        have hge_im : (ins ++ mid).length ≤ i := by
          rw [List.length_append, hins_len, hmid_len]; omega
        have him_len : (ins ++ mid).length = n + D.gates.length := by
          rw [List.length_append, hins_len, hmid_len]
        have hi0 : i - (ins ++ mid).length = 0 ∨ i - (ins ++ mid).length = 1 ∨
            i - (ins ++ mid).length = 2 := by
          dsimp only [gs] at hi_lt
          simp only [List.length_append, List.length_cons, List.length_nil] at hi_lt
          omega
        rcases hi0 with h0 | h1 | h2
        · rw [getElem_append_right_of_sub _ hge_im (by simp) h0]
          simp only [List.getElem_cons_zero, tw1, TC0GateOp.valid, Bool.and_eq_true,
            List.length_range, List.length_replicate, List.all_eq_true, decide_eq_true_eq]
          exact ⟨by simp, fun s hs => by have := List.mem_range.mp hs; omega⟩
        · rw [getElem_append_right_of_sub _ hge_im (by simp) h1]
          simp only [List.getElem_cons_succ, List.getElem_cons_zero, tw, TC0GateOp.valid,
            Bool.and_eq_true, List.length_range, List.length_replicate, List.all_eq_true,
            decide_eq_true_eq]
          exact ⟨by simp, fun s hs => by have := List.mem_range.mp hs; omega⟩
        · rw [getElem_append_right_of_sub _ hge_im (by simp) h2]
          simp only [List.getElem_cons_succ, List.getElem_cons_zero, comb, TC0GateOp.valid,
            Bool.and_eq_true, List.length_cons, List.length_nil, List.all_eq_true, decide_eq_true_eq]
          refine ⟨by simp, fun s hs => ?_⟩
          have hout := hDwf.1
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl | rfl <;> omega
  · intro g hg
    simp only [lemma32H, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
      or_false] at hg
    rcases hg with (⟨_, _, rfl⟩ | ⟨a, ha, rfl⟩) | (rfl | rfl | rfl)
    · trivial
    · exact hsD2 _ (List.mem_map_of_mem ha)
    · intro v hv; obtain rfl := List.eq_of_mem_replicate hv; omega
    · intro v hv; obtain rfl := List.eq_of_mem_replicate hv; omega
    · intro v hv; simp at hv; rcases hv with rfl | rfl | rfl <;> omega
  · simp only [lemma32H, ThresholdAndNaturalProofsFrontier.TC0Circuit.depth, tc0Depths_append_eq,
      List.foldl_cons, List.foldl_nil]
    have hpre_le : ∀ v ∈ tc0Depths (ins ++ mid), v ≤ C.depth + 1 := fun v hv =>
      le_trans (hsD5 v hv) (Nat.add_le_add_right hDdep 1)
    have hln_im : (tc0Depths (ins ++ mid)).length = n + D.gates.length := by
      rw [tc0Depths_length_eq, List.length_append, hins_len, hmid_len]
    have hfl_in : (List.range n).foldl (fun acc s =>
        max acc ((tc0Depths (ins ++ mid)).getD s 0)) 0 ≤ 0 := by
      apply foldl_max_getD_le_bound _ (tc0Depths (ins ++ mid)) 0 0 (le_refl _)
      intro s hs; have hsn := List.mem_range.mp hs
      rw [tc0Depths_getD_append_left ins mid (by rw [hins_len]; exact hsn), hins_ds]
      simp [List.getD_eq_getElem?_getD, hsn]
    let d1 := tc0GateDepth (tc0Depths (ins ++ mid)) tw1
    let d2 := tc0GateDepth (tc0Depths (ins ++ mid) ++ [d1]) tw
    have htw1_d : d1 ≤ 1 := by
      simp only [d1, tw1, tc0GateDepth]; omega
    have htw_d : d2 ≤ 1 := by
      have htv : tw.valid n (n + D.gates.length) = true := by
        simp only [tw, TC0GateOp.valid, Bool.and_eq_true, List.length_replicate,
          List.all_eq_true, decide_eq_true_eq]
        exact ⟨by simp, fun s hs => Nat.lt_of_lt_of_le (List.mem_range.mp hs) (Nat.le_add_right _ _)⟩
      dsimp only [d2]
      rw [tc0GateDepth_append_of_valid htv _ _ hln_im]
      simp only [tw, tc0GateDepth]; omega
    have hcomb_d : tc0GateDepth ((tc0Depths (ins ++ mid) ++ [d1]) ++ [d2]) comb ≤ C.depth + 2 := by
      simp only [comb, tc0GateDepth, List.foldl_cons, List.foldl_nil]
      have hd_b : ((tc0Depths (ins ++ mid) ++ [d1]) ++ [d2]).getD (n + D.gates.length) 0 ≤ 1 := by
        rw [List.append_assoc, List.singleton_append, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (le_of_eq hln_im), hln_im, Nat.sub_self,
          List.getElem?_cons_zero, Option.getD_some]
        exact htw1_d
      have hd_b1 : ((tc0Depths (ins ++ mid) ++ [d1]) ++ [d2]).getD (n + D.gates.length + 1) 0 ≤ 1 := by
        rw [List.append_assoc, List.singleton_append, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by rw [hln_im]; omega), hln_im,
          show n + D.gates.length + 1 - (n + D.gates.length) = 1 by omega,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
        exact htw_d
      have hd_out : ((tc0Depths (ins ++ mid) ++ [d1]) ++ [d2]).getD (n + D.output) 0 ≤ C.depth + 1 := by
        have hlt_o : n + D.output < (tc0Depths (ins ++ mid)).length := by
          rw [hln_im]; have := hDwf.1; omega
        rw [List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt_o,
          List.getElem?_eq_getElem hlt_o, Option.getD_some]
        exact hpre_le _ (List.getElem_mem hlt_o)
      omega
    dsimp only [d1, d2, ins, mid, tw1, tw, comb] at hpre_le htw1_d htw_d hcomb_d
    rw [← tc0Depths_append_eq ((List.range n).map TC0GateOp.input)
      (D.gates.map (substDualGate n w n))]
    apply foldl_max_le_bound _ 0 (C.depth + 2) (Nat.zero_le _)
    intro v hv; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with ((h1 | rfl) | rfl) | rfl
    · exact le_trans (hpre_le v h1) (by omega)
    · exact le_trans htw1_d (by omega)
    · exact le_trans htw_d (by omega)
    · exact hcomb_d
  · simp only [lemma32H, List.length_append, List.length_map, List.length_range, List.length_cons,
      List.length_nil]; omega
  · rw [tc0_maxAbsWeight_le_iff]
    intro g hg
    simp only [lemma32H, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
      or_false] at hg
    rcases hg with (⟨_, _, rfl⟩ | ⟨a, ha, rfl⟩) | (rfl | rfl | rfl)
    · simp [gateMaxAbsWeight]
    · exact hsD3 _ (List.mem_map_of_mem ha)
    · simp only [gateMaxAbsWeight]; exact le_trans (hrep1_wt n 0 (Nat.zero_le _)) (by omega)
    · simp only [gateMaxAbsWeight]; exact le_trans (hrep1_wt n 0 (Nat.zero_le _)) (by omega)
    · simp [gateMaxAbsWeight]
  · let yw : Assignment n := fun j => decide (w ≤ wtVec x - if x j then 1 else 0)
    have hpre_eval : ∀ i (hi : i < n),
        (tc0EvalGates (wordOfFun x) (ins ++ mid) []).getD i false = x ⟨i, hi⟩ := by
      intro i hi
      have hlu := tc0EvalGates_lookup_append_left (wordOfFun x) ins mid []
        (by rw [List.length_nil, Nat.zero_add, hins_len]; exact hi)
      rw [List.getD_eq_getElem?_getD]
      exact hlu.trans (by
        dsimp only [OracleCircuit.lookup]; rw [← List.getD_eq_getElem?_getD]; exact hins_getD x i hi)
    have hln_im : (tc0EvalGates (wordOfFun x) (ins ++ mid) []).length = n + D.gates.length := by
      rw [tc0EvalGates_length_eq, List.length_nil, Nat.zero_add, List.length_append, hins_len,
        hmid_len]
    have hcomb_eq : (lemma32H n w D).eval (wordOfFun x) =
        decide (2 ≤ (if decide (w + 1 ≤ wtVec x) then (2 : Int) else 0) +
          (if decide (w ≤ wtVec x) then 1 else 0) +
          (if D.eval (wordOfFun x ++ wordOfFun yw) then 1 else 0)) := by
      dsimp only [lemma32H, ThresholdAndNaturalProofsFrontier.TC0Circuit.eval]
      have hs_comb := tc0EvalGates_lookup_self (wordOfFun x) (ins ++ mid ++ [tw1, tw]) comb
      have hlen_comb : (ins ++ mid ++ [tw1, tw]).length = n + D.gates.length + 2 := by
        rw [List.length_append, List.length_append, hins_len, hmid_len]; rfl
      rw [hlen_comb] at hs_comb
      rw [show [tw1, tw, comb] = [tw1, tw] ++ [comb] from rfl,
        ← List.append_assoc, hs_comb]
      set prev := tc0EvalGates (wordOfFun x) (ins ++ mid) []
      have htw1_e : tw1.eval (wordOfFun x) prev = decide (w + 1 ≤ wtVec x) :=
        inputThreshold_eval x prev hpre_eval
      have htw_e : tw.eval (wordOfFun x) (prev ++ [tw1.eval (wordOfFun x) prev]) =
          decide (w ≤ wtVec x) := by
        have htv : tw.valid n (n + D.gates.length) = true := by
          simp only [tw, TC0GateOp.valid, Bool.and_eq_true, List.length_replicate,
            List.all_eq_true, decide_eq_true_eq]
          exact ⟨by simp, fun s hs => Nat.lt_of_lt_of_le (List.mem_range.mp hs) (Nat.le_add_right _ _)⟩
        rw [tc0GateEval_append_of_valid htv (wordOfFun x) prev _ hln_im]
        exact inputThreshold_eval x prev hpre_eval
      have hout_e : OracleCircuit.lookup prev (n + D.output) =
          D.eval (wordOfFun x ++ wordOfFun yw) := hsD6 x D.output hDwf.1
      have htail : tc0EvalGates (wordOfFun x) (ins ++ mid ++ [tw1, tw]) [] =
          prev ++ [decide (w + 1 ≤ wtVec x), decide (w ≤ wtVec x)] := by
        rw [tc0EvalGates_append_eq]
        change tc0EvalGates (wordOfFun x) [tw1, tw] prev = _
        simp only [tc0EvalGates, List.foldl_cons, List.foldl_nil]
        rw [htw_e, htw1_e, List.append_assoc]; rfl
      rw [htail]
      dsimp only [comb, TC0GateOp.eval]
      apply decide_eq_decide_of_iff
      dsimp only [ltfWireSum]
      rw [List.zip_cons_cons, List.zip_cons_cons, List.zip_cons_cons, List.zip_nil_left,
        intSum_cons, intSum_cons, intSum_cons, intSum_nil, Int.add_zero]
      have hl0 : OracleCircuit.lookup (prev ++ [decide (w + 1 ≤ wtVec x), decide (w ≤ wtVec x)])
          (n + D.gates.length) = decide (w + 1 ≤ wtVec x) := by
        dsimp only [OracleCircuit.lookup]
        rw [List.getElem?_append_right (le_of_eq hln_im), hln_im, Nat.sub_self]; rfl
      have hl1 : OracleCircuit.lookup (prev ++ [decide (w + 1 ≤ wtVec x), decide (w ≤ wtVec x)])
          (n + D.gates.length + 1) = decide (w ≤ wtVec x) := by
        dsimp only [OracleCircuit.lookup]
        rw [List.getElem?_append_right (by rw [hln_im]; omega), hln_im,
          show n + D.gates.length + 1 - (n + D.gates.length) = 1 by omega]; rfl
      have hl2 : OracleCircuit.lookup (prev ++ [decide (w + 1 ≤ wtVec x), decide (w ≤ wtVec x)])
          (n + D.output) = D.eval (wordOfFun x ++ wordOfFun yw) := by
        dsimp only [OracleCircuit.lookup]
        rw [List.getElem?_append_left (by rw [hln_im]; have := hDwf.1; omega)]; exact hout_e
      rw [hl0, hl1, hl2]
      exact lemma32H_gate_iff (decide (w + 1 ≤ wtVec x)) (decide (w ≤ wtVec x))
        (D.eval (wordOfFun x ++ wordOfFun yw))
    have hg_eval := hgw_res.2.2.2.2.2.2 x
    rw [hcomb_eq]
    refine ⟨fun hw1 => ?_, fun hev => ?_, ?_⟩
    · simp only [hw1, ↓reduceIte, decide_eq_true_eq]
      cases decide (w ≤ wtVec x) <;> cases D.eval (wordOfFun x ++ wordOfFun yw) <;> simp <;> omega
    · simp only [decide_eq_true_eq] at hev ⊢
      by_contra hlt
      have h1 : ¬ (w + 1 ≤ wtVec x) := by omega
      have h2 : ¬ (w ≤ wtVec x) := by omega
      simp only [h1, h2, ↓reduceIte] at hev
      cases h3 : D.eval (wordOfFun x ++ wordOfFun yw)
      · simp [h3] at hev
      · simp [h3] at hev
    · rw [hg_eval]
      by_cases hw_eq : wtVec x = w
      · have hy_eq : yw = fun i => !x i := by
          funext i; dsimp only [yw]
          cases hxi : x i
          · simp [hw_eq]
          · have hwt_pos := one_le_wtVec_of_eq_true hxi
            simp only [hw_eq, ↓reduceIte]
            exact decide_eq_false (by omega)
        rw [hy_eq, hCeq x]; simp [hw_eq]
        cases C.eval (wordOfFun x) <;> simp
      · by_cases hlt : wtVec x < w
        · simp [show ¬ w + 1 ≤ wtVec x by omega, show ¬ w ≤ wtVec x by omega,
            show wtVec x ≠ w by omega]
          cases D.eval (wordOfFun x ++ wordOfFun yw) <;> simp
        · simp [show w + 1 ≤ wtVec x by omega, show wtVec x ≠ w by omega]

-- Descending pair chain `[g_{k-1}, h_{k-1}, ..., g_0, h_0]` for `Lemma 3.2`.
private def lemma32Pairs (n : Nat) (D : TC0Circuit) : Nat → List TC0Circuit
  | 0 => []
  | k + 1 => [lemma32G n k, lemma32H n k D] ++ lemma32Pairs n D k

-- Prepending two monotone steps `(a, b)` with `a ≤ b ≤ head` preserves `IsBoundaryChain`.
private theorem isBoundaryChain_cons2 {n : Nat} (a b : Assignment n → Bool)
    (rest : List (Assignment n → Bool))
    (hma : IsMonotoneFn a) (hmb : IsMonotoneFn b) (hrest : IsBoundaryChain rest)
    (hab : ∀ x, a x = true → b x = true)
    (hnext : ∀ c cs, rest = c :: cs → ∀ x, b x = true → c x = true) :
    IsBoundaryChain (a :: b :: rest) := by
  refine ⟨fun g hg => ?_, fun i hi x hix => ?_⟩
  · rcases List.mem_cons.mp hg with rfl | h1
    · exact hma
    · rcases List.mem_cons.mp h1 with rfl | h2
      · exact hmb
      · exact hrest.1 g h2
  · cases i with
    | zero => exact hab x hix
    | succ j =>
        cases j with
        | zero =>
            cases rest with
            | nil => simp at hi
            | cons c cs => exact hnext c cs rfl x hix
        | succ k =>
            cases rest with
            | nil => simp at hi
            | cons c cs =>
                simp only [List.length_cons] at hi
                exact hrest.2 k (by simp only [List.length_cons]; omega) x hix

/-- **`Lemma 3.2`:** Every well-formed `n`-input `TC0Circuit` of depth `d`, size `s`, and max
absolute weight `W` decomposes into a length-`2 * (n + 1)` monotone `TC⁰` boundary chain
(`IsBoundaryChain`) of circuits of depth `≤ d + 2`, size `≤ 2 * s + n + 4`, and weight `≤ max W 2`,
whose `evalBoundaryDNF` computes `C` on all `Assignment n`. -/
theorem ajs23_lemma3_2 {n : Nat} (C : TC0Circuit) (hwf : C.WellFormed) (hvc : C.varCount = n) :
    ∃ fs : List TC0Circuit,
      fs.length = 2 * (n + 1) ∧
      (∀ F ∈ fs, F.WellFormed ∧ tc0Monotone F ∧ F.varCount = n ∧ F.depth ≤ C.depth + 2 ∧
        F.gates.length ≤ 2 * C.gates.length + n + 4 ∧ F.maxAbsWeight ≤ max C.maxAbsWeight 2) ∧
      IsBoundaryChain (fs.map fun F (x : Assignment n) => F.eval (wordOfFun x)) ∧
      ∀ x : Assignment n,
        evalBoundaryDNF (fs.map fun F (x : Assignment n) => F.eval (wordOfFun x)) x =
          C.eval (wordOfFun x) := by
  let D := dualTC0 n C
  have hD := dualTC0_spec n C hwf hvc
  have hgh := fun w => lemma32GH_spec C D hD.1 hD.2.1 hD.2.2.1 hD.2.2.2.1 hD.2.2.2.2.1
    hD.2.2.2.2.2.1 hD.2.2.2.2.2.2 w
  have hind : ∀ k : Nat,
      let fs := lemma32Pairs n D k
      fs.length = 2 * k ∧
      (∀ F ∈ fs, F.WellFormed ∧ tc0Monotone F ∧ F.varCount = n ∧ F.depth ≤ C.depth + 2 ∧
        F.gates.length ≤ 2 * C.gates.length + n + 4 ∧ F.maxAbsWeight ≤ max C.maxAbsWeight 2) ∧
      IsBoundaryChain (fs.map fun F (x : Assignment n) => F.eval (wordOfFun x)) ∧
      (∀ x : Assignment n,
        evalBoundaryDNF (fs.map fun F (x : Assignment n) => F.eval (wordOfFun x)) x =
        (decide (wtVec x < k) && C.eval (wordOfFun x))) ∧
      (∀ m, k = m + 1 → ∀ c cs,
        (fs.map fun F (x : Assignment n) => F.eval (wordOfFun x)) = c :: cs →
        ∀ x : Assignment n, c x = decide (k ≤ wtVec x)) := by
    intro k; induction k with
    | zero =>
        refine ⟨rfl, (fun _ h => by simp [lemma32Pairs] at h),
          ⟨(fun _ h => by simp [lemma32Pairs] at h), (fun _ hi => by simp [lemma32Pairs] at hi)⟩,
          (fun _ => rfl), (fun m hm => by omega)⟩
    | succ k ih =>
        have hk := hgh k
        have hgm : IsMonotoneFn (fun x : Assignment n => (lemma32G n k).eval (wordOfFun x)) :=
          tc0_isMonotone_eval_mono (lemma32G n k) hk.1.1 hk.1.2.2.1 hk.1.2.1
        have hhm : IsMonotoneFn (fun x : Assignment n => (lemma32H n k D).eval (wordOfFun x)) :=
          tc0_isMonotone_eval_mono (lemma32H n k D) hk.2.1 hk.2.2.2.1 hk.2.2.1
        refine ⟨by simp [lemma32Pairs, ih.1]; omega, fun F hF => ?_, ?_, fun x => ?_,
          fun m hm c cs heq x => ?_⟩
        · simp only [lemma32Pairs, List.cons_append, List.nil_append, List.mem_cons] at hF
          rcases hF with rfl | rfl | hrest
          · exact ⟨hk.1.1, hk.1.2.1, hk.1.2.2.1, hk.1.2.2.2.1, hk.1.2.2.2.2.1, hk.1.2.2.2.2.2.1⟩
          · exact ⟨hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2.1, hk.2.2.2.2.2.1, hk.2.2.2.2.2.2.1⟩
          · exact ih.2.1 F hrest
        · apply isBoundaryChain_cons2 _ _ _ hgm hhm ih.2.2.1
          · intro x hgx; rw [hk.1.2.2.2.2.2.2 x] at hgx; exact (hk.2.2.2.2.2.2.2 x).1 hgx
          · intro c cs heq x hhx
            cases k with
            | zero => simp [lemma32Pairs] at heq
            | succ m => rw [ih.2.2.2.2 m rfl c cs heq x]; exact (hk.2.2.2.2.2.2.2 x).2.1 hhx
        · simp only [lemma32Pairs, List.cons_append, List.nil_append, List.map_cons,
            evalBoundaryDNF]
          rw [(hk.2.2.2.2.2.2.2 x).2.2, ih.2.2.2.1 x]
          · by_cases hlt : wtVec x < k
            · simp [hlt, show wtVec x ≠ k by omega, show wtVec x < k + 1 by omega]
            · by_cases heq : wtVec x = k
              · simp [heq]
              · simp [hlt, heq, show ¬ wtVec x < k + 1 by omega]
        · simp only [lemma32Pairs, List.cons_append, List.nil_append, List.map_cons,
            List.cons.injEq] at heq
          rw [← heq.1]; dsimp only; exact hk.1.2.2.2.2.2.2 x
  have hfin := hind (n + 1)
  refine ⟨lemma32Pairs n D (n + 1), hfin.1, hfin.2.1, hfin.2.2.1, fun x => ?_⟩
  rw [hfin.2.2.2.1 x]
  have hwt : wtVec x < n + 1 := Nat.lt_succ_of_le (wtVec_le x)
  simp [hwt]

/-- Alternating sign weighted sum `∑ (-1)^(i+1) · f_i(x)` of a function chain. -/
def altSignSum {n : Nat} : List (Assignment n → Bool) → Assignment n → Int
  | [] => fun _ => 0
  | [f] => fun x => if f x then -1 else 0
  | f :: g :: rest => fun x => (if g x then 1 else 0) - (if f x then 1 else 0) + altSignSum rest x

/-- Even-length `IsBoundaryChain` `evalBoundaryDNF` equivalence with unit-signed threshold
`1 ≤ altSignSum fs x` (`Proposition 3.3`, abstract characterization). -/
theorem ajs23_prop3_3_chain {n : Nat} (fs : List (Assignment n → Bool))
    (hbc : IsBoundaryChain fs) (heven : fs.length % 2 = 0) :
    ∀ x : Assignment n,
      evalBoundaryDNF fs x = decide (1 ≤ altSignSum fs x) ∧ 0 ≤ altSignSum fs x := by
  intro x
  match fs with
  | [] => simp [evalBoundaryDNF, altSignSum]
  | [_] => simp at heven
  | f :: g :: rest =>
      have hrest_bc : IsBoundaryChain rest := by
        refine ⟨fun u hu => hbc.1 u (by simp [hu]), fun i hi z hz => ?_⟩
        exact hbc.2 (i + 2) (by simp only [List.length_cons] at hi ⊢; omega) z hz
      have ih := ajs23_prop3_3_chain rest hrest_bc (by simp at heven; omega) x
      have hfg : f x = true → g x = true := hbc.2 0 (by simp) x
      simp only [evalBoundaryDNF, altSignSum]
      by_cases hf : f x = true <;> by_cases hg : g x = true
      · simp [hf, hg, ih.1]; exact ih.2
      · exact absurd (hfg hf) hg
      · have h1 : evalBoundaryDNF (f :: g :: rest) x = true := by simp [evalBoundaryDNF, hf, hg]
        have h2 : 1 ≤ altSignSum (f :: g :: rest) x := by
          dsimp only [altSignSum]
          rw [ite_eq_right hf, ite_eq_left hg]
          have := ih.2; omega
        have h3 : 0 ≤ altSignSum (f :: g :: rest) x := by omega
        exact ⟨h1.trans (decide_eq_true h2).symm, h3⟩
      · simp [hf, hg, ih.1]; exact ih.2

/-- Shifts wire references of a `TC0GateOp` by `off`. -/
def shiftTC0Gate (off : Nat) : TC0GateOp → TC0GateOp
  | .const b => .const b
  | .input idx => .input idx
  | .neg s => .neg (off + s)
  | .maj srcs => .maj (srcs.map (off + ·))
  | .ltf srcs ws th => .ltf (srcs.map (off + ·)) ws th

/-- `shiftTC0Gate` preserves `tc0GateMonotone` and `gateMaxAbsWeight`. -/
theorem shiftTC0Gate_props (off : Nat) (g : TC0GateOp) :
    (tc0GateMonotone (shiftTC0Gate off g) ↔ tc0GateMonotone g) ∧
      gateMaxAbsWeight (shiftTC0Gate off g) = gateMaxAbsWeight g := by
  cases g <;> simp [shiftTC0Gate, tc0GateMonotone, gateMaxAbsWeight]

/-- Shifting a well-formed gate list `gs` by `prev.length` appends `tc0EvalGates w gs []` to `prev`
and `tc0Depths gs` to `ds`. -/
theorem tc0Shift_eval_and_depth (n : Nat) (gs : List TC0GateOp)
    (hv : ∀ i (hi : i < gs.length), gs[i].valid n i = true) :
    (∀ off i (hi : i < gs.length), (shiftTC0Gate off gs[i]).valid n (off + i) = true) ∧
    (∀ ds, (gs.map (shiftTC0Gate ds.length)).foldl (fun acc g => acc ++ [tc0GateDepth acc g]) ds =
        ds ++ tc0Depths gs) ∧
    (∀ w prev, (gs.map (shiftTC0Gate prev.length)).foldl (fun acc g => acc ++ [g.eval w acc]) prev =
      prev ++ tc0EvalGates w gs []) := by
  refine ⟨fun off i hi => ?_, fun ds => ?_, fun w prev => ?_⟩
  · have hgi := hv i hi
    cases hg : gs[i] with
    | const b => simp only [hg] at hgi ⊢; exact hgi
    | input idx => simp only [hg] at hgi ⊢; exact hgi
    | neg s =>
        simp only [hg, shiftTC0Gate, TC0GateOp.valid, decide_eq_true_eq] at hgi ⊢; omega
    | maj srcs =>
        simp only [hg, shiftTC0Gate, TC0GateOp.valid, List.all_map, List.all_eq_true,
          Function.comp_def, decide_eq_true_eq] at hgi ⊢
        exact fun s hs => Nat.add_lt_add_left (hgi s hs) off
    | ltf srcs ws th =>
        simp only [hg, shiftTC0Gate, TC0GateOp.valid, Bool.and_eq_true, List.length_map,
          List.all_map, List.all_eq_true, Function.comp_def, decide_eq_true_eq] at hgi ⊢
        exact ⟨hgi.1, fun s hs => Nat.add_lt_add_left (hgi.2 s hs) off⟩
  · have hshift_src : ∀ (ts' : List TC0GateOp) (srcs : List Nat),
        (srcs.map (ds.length + ·)).foldl
          (fun acc s => max acc ((ds ++ tc0Depths ts').getD s 0)) 0 =
        srcs.foldl (fun acc s => max acc ((tc0Depths ts').getD s 0)) 0 := by
      intro ts' srcs; rw [List.foldl_map]
      have hgen : ∀ (l : List Nat) (init : Nat),
          l.foldl (fun acc s => max acc ((ds ++ tc0Depths ts').getD (ds.length + s) 0)) init =
          l.foldl (fun acc s => max acc ((tc0Depths ts').getD s 0)) init := by
        intro l; induction l with
        | nil => intro _; rfl
        | cons a as iha =>
            intro init; simp only [List.foldl_cons, List.getD_eq_getElem?_getD,
              List.getElem?_append_right (Nat.le_add_right ds.length a), Nat.add_sub_cancel_left]
            exact iha _
      exact hgen srcs 0
    have hrec : ∀ (ts : List TC0GateOp),
        (∀ i (hi : i < ts.length), ts[i].valid n i = true) →
        (ts.map (shiftTC0Gate ds.length)).foldl (fun acc g => acc ++ [tc0GateDepth acc g]) ds =
          ds ++ tc0Depths ts := by
      intro ts; induction ts using List.reverseRecOn with
      | nil => intro _; simp [tc0Depths]
      | append_singleton ts' g iht =>
          intro htv
          have ht' : ∀ i (hi : i < ts'.length), ts'[i].valid n i = true := fun i hi => by
            have h := htv i (by rw [List.length_append, List.length_singleton]; omega)
            rw [List.getElem_append_left hi] at h; exact h
          have hgv : g.valid n ts'.length = true := by
            have h := htv ts'.length (by rw [List.length_append, List.length_singleton]; omega)
            rw [getElem_append_right_of_sub _ (le_refl _) (by simp) (Nat.sub_self _)] at h
            exact h
          rw [List.map_append, List.map_singleton, List.foldl_append, iht ht', tc0Depths_append_eq]
          simp only [List.foldl_cons, List.foldl_nil, List.append_assoc, List.append_right_inj,
            List.cons.injEq, and_true]
          cases g with
          | const _ | input _ => rfl
          | neg s =>
              simp only [TC0GateOp.valid, decide_eq_true_eq] at hgv
              simp [shiftTC0Gate, tc0GateDepth, List.getD_eq_getElem?_getD,
                List.getElem?_append_right (Nat.le_add_right ds.length s)]
          | maj srcs => simp only [shiftTC0Gate, tc0GateDepth, hshift_src ts' srcs]
          | ltf srcs _ _ => simp only [shiftTC0Gate, tc0GateDepth, hshift_src ts' srcs]
    exact hrec gs hv
  · have hrec : ∀ (ts : List TC0GateOp),
        (∀ i (hi : i < ts.length), ts[i].valid n i = true) →
        (ts.map (shiftTC0Gate prev.length)).foldl (fun acc g => acc ++ [g.eval w acc]) prev =
          prev ++ tc0EvalGates w ts [] := by
      intro ts; induction ts using List.reverseRecOn with
      | nil => intro _; simp [tc0EvalGates]
      | append_singleton ts' g iht =>
          intro htv
          have ht' : ∀ i (hi : i < ts'.length), ts'[i].valid n i = true := fun i hi => by
            have h := htv i (by rw [List.length_append, List.length_singleton]; omega)
            rw [List.getElem_append_left hi] at h; exact h
          have hgv : g.valid n ts'.length = true := by
            have h := htv ts'.length (by rw [List.length_append, List.length_singleton]; omega)
            rw [getElem_append_right_of_sub _ (le_refl _) (by simp) (Nat.sub_self _)] at h
            exact h
          have hstep : tc0EvalGates w (ts' ++ [g]) [] =
              tc0EvalGates w ts' [] ++ [g.eval w (tc0EvalGates w ts' [])] := by
            rw [tc0EvalGates_append_eq]; rfl
          rw [List.map_append, List.map_singleton, List.foldl_append, iht ht',
            List.foldl_cons, List.foldl_nil, hstep, List.append_assoc, List.append_right_inj,
            List.append_right_inj, List.cons.injEq]
          refine ⟨?_, rfl⟩
          cases g with
          | const _ | input _ => rfl
          | neg s =>
              simp only [TC0GateOp.valid, decide_eq_true_eq] at hgv
              simp [shiftTC0Gate, TC0GateOp.eval, OracleCircuit.lookup,
                List.getElem?_append_right (Nat.le_add_right prev.length s)]
          | maj srcs =>
              have hrec2 : ∀ l : List Nat,
                  ((l.map (prev.length + ·)).filter
                    (OracleCircuit.lookup (prev ++ tc0EvalGates w ts' []))).length =
                  (l.filter (OracleCircuit.lookup (tc0EvalGates w ts' []))).length := by
                intro l; induction l with
                | nil => rfl
                | cons a as iha =>
                    have hlu : OracleCircuit.lookup (prev ++ tc0EvalGates w ts' []) (prev.length + a) =
                        OracleCircuit.lookup (tc0EvalGates w ts' []) a := by
                      dsimp only [OracleCircuit.lookup]
                      rw [List.getElem?_append_right (Nat.le_add_right prev.length a),
                        Nat.add_sub_cancel_left]
                    simp only [List.map_cons, List.filter_cons, hlu]
                    cases OracleCircuit.lookup (tc0EvalGates w ts' []) a with
                    | false => simp [iha]
                    | true => simp [iha]
              dsimp only [shiftTC0Gate, TC0GateOp.eval]
              apply decide_eq_decide_of_iff
              rw [List.length_map, hrec2 srcs]
          | ltf srcs ws th =>
              have hrec2 : ∀ l : List (Nat × Int),
                  intSum (l.map fun pr => (prev.length + pr.1, pr.2))
                    (fun pr => if OracleCircuit.lookup (prev ++ tc0EvalGates w ts' []) pr.1
                      then pr.2 else 0) =
                  intSum l (fun pr => if OracleCircuit.lookup (tc0EvalGates w ts' []) pr.1
                    then pr.2 else 0) := by
                intro l; induction l with
                | nil => simp [intSum]
                | cons a as iha =>
                    have hlu : OracleCircuit.lookup (prev ++ tc0EvalGates w ts' []) (prev.length + a.1) =
                        OracleCircuit.lookup (tc0EvalGates w ts' []) a.1 := by
                      dsimp only [OracleCircuit.lookup]
                      rw [List.getElem?_append_right (Nat.le_add_right prev.length a.1),
                        Nat.add_sub_cancel_left]
                    simp only [List.map_cons, intSum_cons, hlu]
                    rw [iha]
              dsimp only [shiftTC0Gate, TC0GateOp.eval]
              apply decide_eq_decide_of_iff
              dsimp only [ltfWireSum]
              rw [map_add_zip prev.length srcs ws, hrec2 (srcs.zip ws)]
    exact hrec gs hv

-- Concatenates shifted subcircuits `(fs, idx)` from offset `off` with alternating `-1/+1` weights.
private def tc0ChainCompile : Nat → Nat → List TC0Circuit → List TC0GateOp × List Nat × List Int
  | _, _, [] => ([], [], [])
  | idx, off, F :: rest =>
      let sh := F.gates.map (shiftTC0Gate off)
      let recRes := tc0ChainCompile (idx + 1) (off + F.gates.length) rest
      (sh ++ recRes.1, (off + F.output) :: recRes.2.1,
        (if idx % 2 = 0 then (-1 : Int) else 1) :: recRes.2.2)

/-- Combines an even-length monotone `TC⁰` boundary chain into one `TC0Circuit` via a single
unit-signed output threshold gate `1 ≤ ∑ (-1)^(i+1) · f_i(x)` (`Proposition 3.3`). -/
def tc0ChainToCircuit (n : Nat) (fs : List TC0Circuit) : TC0Circuit :=
  let comp := tc0ChainCompile 0 0 fs
  { varCount := n
    gates := comp.1 ++ [.ltf comp.2.1 comp.2.2 1]
    output := comp.1.length }

-- Signed sum helper matching `tc0ChainCompile idx`.
private def altSignSumFrom {n : Nat} : Nat → List (Assignment n → Bool) → Assignment n → Int
  | _, [] => fun _ => 0
  | idx, f :: rest => fun x =>
      (if f x then (if idx % 2 = 0 then (-1 : Int) else 1) else 0) + altSignSumFrom (idx + 1) rest x

private theorem altSignSumFrom_zero {n : Nat} (fs : List (Assignment n → Bool))
    (heven : fs.length % 2 = 0) (x : Assignment n) :
    altSignSumFrom 0 fs x = altSignSum fs x := by
  have hgen : ∀ (k : Nat) (l : List (Assignment n → Bool)) (idx : Nat),
      l.length = 2 * k → idx % 2 = 0 → altSignSumFrom idx l x = altSignSum l x := by
    intro k; induction k with
    | zero => intro l _ hl _; cases l with | nil => rfl | cons _ _ => simp at hl
    | succ k ihk =>
        intro l idx hl hidx
        match l with
        | [] => simp at hl
        | [_] => simp at hl; omega
        | f :: g :: rest =>
            have ih := ihk rest (idx + 2) (by simp at hl; omega) (by omega)
            simp only [altSignSumFrom, altSignSum, hidx, show (idx + 1) % 2 = 1 by omega, ih]
            by_cases hf : f x = true <;> by_cases hg : g x = true <;> simp [hf, hg]
  exact hgen (fs.length / 2) fs 0 (by omega) rfl

-- Indexes a list starting at `idx`.
private def withIdx {α : Type} : Nat → List α → List (α × Nat)
  | _, [] => []
  | idx, a :: as => (a, idx) :: withIdx (idx + 1) as

@[simp] private theorem withIdx_nil {α : Type} (idx : Nat) : withIdx idx ([] : List α) = [] := rfl
@[simp] private theorem withIdx_cons {α : Type} (idx : Nat) (a : α) (as : List α) :
    withIdx idx (a :: as) = (a, idx) :: withIdx (idx + 1) as := rfl

-- Compilation invariant for `tc0ChainCompile`.
private theorem tc0ChainCompile_spec {n d W : Nat} :
    ∀ (fs : List TC0Circuit) (idx off : Nat),
      (∀ F ∈ fs, F.WellFormed ∧ F.varCount = n ∧ F.depth ≤ d ∧ F.maxAbsWeight ≤ W) →
      let c := tc0ChainCompile idx off fs
      c.1.length = (fs.map (·.gates.length)).sum ∧
      c.2.1.length = fs.length ∧ c.2.2.length = fs.length ∧
      (∀ w ∈ c.2.2, w.natAbs ≤ 1) ∧
      (∀ out ∈ c.2.1, out < off + c.1.length) ∧
      (∀ g ∈ c.1, gateMaxAbsWeight g ≤ W) ∧
      (∀ i (hi : i < c.1.length), c.1[i].valid n (off + i) = true) ∧
      (∀ ds, ds.length = off →
        let ds' := c.1.foldl (fun acc g => acc ++ [tc0GateDepth acc g]) ds
        ds'.length = off + c.1.length ∧
        (∀ out ∈ c.2.1, ds'.getD out 0 ≤ d) ∧
        ∀ i, off ≤ i → i < ds'.length → ds'.getD i 0 ≤ d) ∧
      (∀ w prev, prev.length = off →
        let ev := c.1.foldl (fun acc g => acc ++ [g.eval w acc]) prev
        ev.length = off + c.1.length ∧
        ltfWireSum ev c.2.1 c.2.2 =
          intSum ((withIdx idx fs).map fun (F, j) =>
            if F.eval w then (if j % 2 = 0 then (-1 : Int) else 1) else 0) id) := by
  intro fs; induction fs with
  | nil =>
      intro idx off _
      refine ⟨rfl, rfl, rfl, (fun _ h => by cases h), (fun _ h => by cases h),
        (fun _ h => by cases h), (fun _ hi => absurd hi (Nat.not_lt_zero _)),
        (fun ds hds => ⟨(by simp [tc0ChainCompile, hds]), (fun _ h => by cases h),
          (fun i hge hlt => by simp [tc0ChainCompile, hds] at hlt; omega)⟩),
        (fun w prev hp => ⟨(by simp [tc0ChainCompile, hp]),
          (by dsimp only [tc0ChainCompile, ltfWireSum, intSum, withIdx]; rfl)⟩)⟩
  | cons F rest ih =>
      intro idx off hfs
      have hF := hfs F List.mem_cons_self
      have hrest := ih (idx + 1) (off + F.gates.length)
        (fun G hG => hfs G (List.mem_cons_of_mem _ hG))
      have hFval : ∀ i (hi : i < F.gates.length), F.gates[i].valid n i = true := fun i hi => by
        have := hF.1.2 ⟨i, hi⟩; rwa [hF.2.1] at this
      have hsh := tc0Shift_eval_and_depth n F.gates hFval
      have hrec_len : (tc0ChainCompile (idx + 1) (off + F.gates.length) rest).1.length =
          (rest.map (·.gates.length)).sum := hrest.1
      refine ⟨(by simp only [tc0ChainCompile, List.length_append, List.length_map, hrec_len,
          List.map_cons, List.sum_cons]),
        (by dsimp only [tc0ChainCompile]; rw [List.length_cons, hrest.2.1, List.length_cons]),
        (by dsimp only [tc0ChainCompile]; rw [List.length_cons, hrest.2.2.1, List.length_cons]),
        fun w hw => ?_, fun out hout => ?_, fun g hg => ?_, fun i hi => ?_, fun ds hds => ?_,
        fun w prev hp => ?_⟩
      · simp only [tc0ChainCompile, List.mem_cons] at hw
        rcases hw with rfl | hw
        · split_ifs <;> decide
        · exact hrest.2.2.2.1 w hw
      · simp only [tc0ChainCompile, List.mem_cons] at hout
        rcases hout with rfl | hout
        · simp only [tc0ChainCompile, List.length_append, List.length_map]
          have := hF.1.1; omega
        · have := hrest.2.2.2.2.1 out hout
          simp only [tc0ChainCompile, List.length_append, List.length_map]; omega
      · simp only [tc0ChainCompile, List.mem_append, List.mem_map] at hg
        rcases hg with ⟨g0, hg0, rfl⟩ | hg
        · have hw0 := (tc0_maxAbsWeight_le_iff F W).mp hF.2.2.2 g0 hg0
          rwa [(shiftTC0Gate_props off g0).2]
        · exact hrest.2.2.2.2.2.1 g hg
      · simp only [tc0ChainCompile, List.length_append, List.length_map] at hi ⊢
        by_cases hlt : i < F.gates.length
        · rw [List.getElem_append_left (by simp [hlt]), List.getElem_map]; exact hsh.1 off i hlt
        · rw [getElem_append_right_of_sub (j := i - F.gates.length) _
              (by simp only [List.length_map]; omega) (by omega) (by rw [List.length_map])]
          have hrv := hrest.2.2.2.2.2.2.1 (i - F.gates.length) (by omega)
          have hadd : off + F.gates.length + (i - F.gates.length) = off + i := by omega
          rwa [hadd] at hrv
      · have hds_sh : (F.gates.map (shiftTC0Gate off)).foldl
            (fun acc g => acc ++ [tc0GateDepth acc g]) ds = ds ++ tc0Depths F.gates := by
          rw [← hds]; exact hsh.2.1 ds
        have hln1 : (ds ++ tc0Depths F.gates).length = off + F.gates.length := by
          rw [List.length_append, hds, tc0Depths_length_eq]
        have hrec_d := hrest.2.2.2.2.2.2.2.1 (ds ++ tc0Depths F.gates) hln1
        simp only [tc0ChainCompile, List.foldl_append]; rw [hds_sh]
        obtain ⟨suf, hsuf⟩ := tc0Depths_exists_suf
          (tc0ChainCompile (idx + 1) (off + F.gates.length) rest).1 (ds ++ tc0Depths F.gates)
        refine ⟨by rw [hrec_d.1, List.length_append, List.length_map]; omega, fun out hout => ?_,
          fun i hge hlt => ?_⟩
        · simp only [List.mem_cons] at hout
          rcases hout with rfl | hout
          · have hlt_o : off + F.output < (ds ++ tc0Depths F.gates).length := by
              rw [hln1]; have := hF.1.1; omega
            rw [hsuf, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt_o,
              List.getElem?_append_right (by rw [hds]; exact Nat.le_add_right off F.output),
              hds, Nat.add_sub_cancel_left]
            have hmem : F.output < (tc0Depths F.gates).length := by
              rw [tc0Depths_length_eq]; exact hF.1.1
            rw [List.getElem?_eq_getElem hmem, Option.getD_some]
            exact le_trans (mem_le_foldl_max _ _ 0 (List.getElem_mem hmem)) hF.2.2.1
          · exact hrec_d.2.1 out hout
        · by_cases hltF : i < off + F.gates.length
          · rw [hsuf, List.getD_eq_getElem?_getD,
              List.getElem?_append_left (by rw [hln1]; exact hltF),
              List.getElem?_append_right (by rw [hds]; exact hge), hds]
            have hmem : i - off < (tc0Depths F.gates).length := by
              rw [tc0Depths_length_eq]; omega
            rw [List.getElem?_eq_getElem hmem, Option.getD_some]
            exact le_trans (mem_le_foldl_max _ _ 0 (List.getElem_mem hmem)) hF.2.2.1
          · exact hrec_d.2.2 i (by omega) hlt
      · have hev_sh : (F.gates.map (shiftTC0Gate off)).foldl
            (fun acc g => acc ++ [g.eval w acc]) prev = prev ++ tc0EvalGates w F.gates [] := by
          rw [← hp]; exact hsh.2.2 w prev
        have hln1 : (prev ++ tc0EvalGates w F.gates []).length = off + F.gates.length := by
          rw [List.length_append, hp, tc0EvalGates_length_eq, List.length_nil, Nat.zero_add]
        have hrec_e := hrest.2.2.2.2.2.2.2.2 w (prev ++ tc0EvalGates w F.gates []) hln1
        simp only [tc0ChainCompile, List.foldl_append]; rw [hev_sh]
        refine ⟨(by dsimp only at hrec_e; rw [hrec_e.1, List.length_append, List.length_map]; omega), ?_⟩
        rw [ltfWireSum_cons]
        obtain ⟨suf, hsuf⟩ := tc0EvalGates_exists_suf w
          (tc0ChainCompile (idx + 1) (off + F.gates.length) rest).1
          (prev ++ tc0EvalGates w F.gates [])
        have hlu_F : OracleCircuit.lookup ((tc0ChainCompile (idx + 1) (off + F.gates.length) rest).1.foldl
            (fun acc g => acc ++ [g.eval w acc]) (prev ++ tc0EvalGates w F.gates []))
            (off + F.output) = F.eval w := by
          have hlt_o : off + F.output < (prev ++ tc0EvalGates w F.gates []).length := by
            rw [hln1]; exact Nat.add_lt_add_left hF.1.1 off
          dsimp only [OracleCircuit.lookup, ThresholdAndNaturalProofsFrontier.TC0Circuit.eval]
          change OracleCircuit.lookup (tc0EvalGates w
            (tc0ChainCompile (idx + 1) (off + F.gates.length) rest).1
            (prev ++ tc0EvalGates w F.gates [])) (off + F.output) = _
          rw [hsuf]
          dsimp only [OracleCircuit.lookup]
          rw [List.getElem?_append_left hlt_o,
            List.getElem?_append_right (by rw [hp]; exact Nat.le_add_right off F.output),
            hp, Nat.add_sub_cancel_left]
        rw [hlu_F, hrec_e.2]
        simp only [withIdx_cons, List.map_cons, intSum_cons, id_eq]

/-- **`Proposition 3.3` (Circuit Form):** Every even-length monotone-`TC⁰` boundary chain `fs` of
depth `≤ d` and max weight `≤ W` compiles into a single well-formed `TC0Circuit` of depth `≤ d + 1`,
gates `1 + ∑ |F.gates|`, and max weight `≤ max W 1` evaluating to `evalBoundaryDNF`. -/
theorem ajs23_prop3_3 {n d W : Nat} (fs : List TC0Circuit) (heven : fs.length % 2 = 0)
    (hfs : ∀ F ∈ fs, F.WellFormed ∧ tc0Monotone F ∧ F.varCount = n ∧ F.depth ≤ d ∧
      F.maxAbsWeight ≤ W) :
    let C := tc0ChainToCircuit n fs
    C.WellFormed ∧ C.varCount = n ∧ C.depth ≤ d + 1 ∧
    C.gates.length = 1 + (fs.map (·.gates.length)).sum ∧ C.maxAbsWeight ≤ max W 1 ∧
    (IsBoundaryChain (fs.map fun F (x : Assignment n) => F.eval (wordOfFun x)) →
      ∀ x : Assignment n, C.eval (wordOfFun x) =
        evalBoundaryDNF (fs.map fun F (x : Assignment n) => F.eval (wordOfFun x)) x) := by
  have hcomp := tc0ChainCompile_spec fs 0 0 (fun F hF => ⟨(hfs F hF).1, (hfs F hF).2.2.1,
    (hfs F hF).2.2.2.1, (hfs F hF).2.2.2.2⟩)
  obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9⟩ := hcomp
  set c := tc0ChainCompile 0 0 fs
  refine ⟨⟨(by simp only [tc0ChainToCircuit, List.length_append, List.length_singleton]; exact Nat.lt_succ_self _),
    fun ⟨i, hi⟩ => ?_⟩, rfl, ?_,
    (by simp only [tc0ChainToCircuit, List.length_append, List.length_singleton]; rw [hc1, Nat.add_comm]),
    ?_, fun hbc x => ?_⟩
  · let gs := c.1 ++ [TC0GateOp.ltf c.2.1 c.2.2 1]
    have hget : (tc0ChainToCircuit n fs).gates[i] = gs[i]'(show i < gs.length from hi) := rfl
    have hvc_eq : (tc0ChainToCircuit n fs).varCount = n := rfl
    rw [hget, hvc_eq]
    by_cases hlt : i < c.1.length
    · dsimp only [gs]; rw [List.getElem_append_left hlt]; have h7 := hc7 i hlt; rwa [Nat.zero_add] at h7
    · have hi_lt : i < gs.length := show i < gs.length from hi
      have hieq : i = c.1.length := by
        dsimp only [gs] at hi_lt; rw [List.length_append, List.length_singleton] at hi_lt; omega
      subst hieq
      dsimp only [gs]
      rw [getElem_append_right_of_sub (j := 0) _ (le_refl _) (by simp) (Nat.sub_self _),
        List.getElem_cons_zero]
      simp only [TC0GateOp.valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
      exact ⟨by rw [hc2, hc3], fun out hout => by have := hc5 out hout; omega⟩
  · have hd := hc8 [] rfl
    simp only [tc0ChainToCircuit, ThresholdAndNaturalProofsFrontier.TC0Circuit.depth,
      tc0Depths_append_eq, List.foldl_cons, List.foldl_nil]
    apply foldl_max_le_bound _ 0 (d + 1) (Nat.zero_le _)
    intro v hv; simp only [List.mem_append, List.mem_singleton] at hv
    rcases hv with h1 | rfl
    · obtain ⟨idx, hi, rfl⟩ := List.mem_iff_getElem.mp h1
      let ds := tc0Depths c.1
      have hds_eq : ds.getD idx 0 = ds[idx] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      rw [← hds_eq]
      exact le_trans (hd.2.2 idx (Nat.zero_le _) (by simpa [ds, tc0Depths] using hi)) (Nat.le_succ d)
    · simp only [tc0GateDepth]; rw [Nat.add_comm d 1]; apply Nat.add_le_add_left
      exact foldl_max_getD_le_bound _ (tc0Depths c.1) 0 d (Nat.zero_le _) fun out hout => hd.2.1 out hout
  · rw [tc0_maxAbsWeight_le_iff]
    intro g hg; simp only [tc0ChainToCircuit, List.mem_append, List.mem_singleton] at hg
    rcases hg with h1 | rfl
    · exact le_trans (hc6 g h1) (Nat.le_max_left _ _)
    · dsimp only [gateMaxAbsWeight]
      exact le_trans (foldl_max_natAbs_le_bound _ 0 1 (Nat.zero_le _) hc4) (Nat.le_max_right _ _)
  · have hev := hc9 (wordOfFun x) [] rfl
    dsimp only [tc0ChainToCircuit, ThresholdAndNaturalProofsFrontier.TC0Circuit.eval]
    rw [tc0EvalGates_lookup_self]
    have hsum_eq : ltfWireSum (tc0EvalGates (wordOfFun x) c.1 []) c.2.1 c.2.2 =
        altSignSum (fs.map fun F (z : Assignment n) => F.eval (wordOfFun z)) x := by
      change ltfWireSum (c.1.foldl (fun acc g => acc ++ [g.eval (wordOfFun x) acc]) [])
          c.2.1 c.2.2 = _
      rw [hev.2, ← altSignSumFrom_zero _ (by simp [heven]) x]
      have hgen : ∀ (l : List TC0Circuit) (idx : Nat),
          intSum ((withIdx idx l).map fun (F, j) =>
            if F.eval (wordOfFun x) then (if j % 2 = 0 then (-1 : Int) else 1) else 0) id =
          altSignSumFrom idx (l.map fun F (z : Assignment n) => F.eval (wordOfFun z)) x := by
        intro l; induction l with
        | nil => intro _; simp [intSum, altSignSumFrom]
        | cons F rs ihr =>
            intro idx
            simp only [withIdx_cons, List.map_cons, intSum_cons, altSignSumFrom, id_eq]
            rw [ihr (idx + 1)]
      exact hgen fs 0
    dsimp only [TC0GateOp.eval]
    rw [hsum_eq]
    exact (ajs23_prop3_3_chain _ hbc (by simp [heven]) x).1.symm

/-- **`Proposition 3.3` (`InTC0` Corollary):** Any language `L` realized on each input length `n`
by an even-length polynomial-size constant-depth monotone-`TC⁰` boundary chain belongs to `InTC0 L`. -/
theorem ajs23_prop3_3_inTC0 (L : Word → Bool)
    (hchain : ∃ (d W A k : Nat) (fs : Nat → List TC0Circuit),
      (∀ n, (fs n).length % 2 = 0) ∧
      (∀ n, (fs n).length ≤ A * (n + 2) ^ k) ∧
      (∀ n, ∀ F ∈ fs n, F.WellFormed ∧ tc0Monotone F ∧ F.varCount = n ∧ F.depth ≤ d ∧
        F.gates.length ≤ A * (n + 2) ^ k ∧ F.maxAbsWeight ≤ W) ∧
      (∀ n, IsBoundaryChain ((fs n).map fun F (x : Assignment n) => F.eval (wordOfFun x))) ∧
      (∀ n, ∀ x : Assignment n,
        evalBoundaryDNF ((fs n).map fun F (x : Assignment n) => F.eval (wordOfFun x)) x =
          L (wordOfFun x))) :
    ThresholdAndNaturalProofsFrontier.InTC0 L := by
  obtain ⟨d, W, A, k, fs, hev, hlen, hfs, hbc, hL⟩ := hchain
  let hfs' : ∀ n, ∀ F ∈ fs n,
      F.WellFormed ∧ tc0Monotone F ∧ F.varCount = n ∧ F.depth ≤ d ∧ F.maxAbsWeight ≤ W :=
    fun n F hF => let h := hfs n F hF; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2⟩
  refine ⟨d + 1, max (A * A + 1) (max W 1), 2 * k, fun n => tc0ChainToCircuit n (fs n),
    fun n => (ajs23_prop3_3 (fs n) (hev n) (hfs' n)).1,
    fun n => (ajs23_prop3_3 (fs n) (hev n) (hfs' n)).2.1,
    fun n => (ajs23_prop3_3 (fs n) (hev n) (hfs' n)).2.2.1,
    fun n => ?_, fun n => ?_, fun n w hw => ?_⟩
  · have hsz := (ajs23_prop3_3 (fs n) (hev n) (hfs' n)).2.2.2.1
    have hsum_le : ((fs n).map (·.gates.length)).sum ≤ (fs n).length * (A * (n + 2) ^ k) := by
      have hgen : ∀ (l : List TC0Circuit), (∀ F ∈ l, F.gates.length ≤ A * (n + 2) ^ k) →
          (l.map (·.gates.length)).sum ≤ l.length * (A * (n + 2) ^ k) := by
        intro l hl; induction l with
        | nil => simp
        | cons F rs ihr =>
            simp only [List.map_cons, List.sum_cons, List.length_cons]
            have h1 := hl F List.mem_cons_self
            have h2 := ihr fun G hG => hl G (List.mem_cons_of_mem _ hG)
            rw [Nat.succ_mul]; omega
      exact hgen (fs n) fun F hF => (hfs n F hF).2.2.2.2.1
    have hpow_pos : 1 ≤ (n + 2) ^ (2 * k) := Nat.pow_pos (by omega)
    have hmul : (fs n).length * (A * (n + 2) ^ k) ≤ (A * A) * (n + 2) ^ (2 * k) := by
      calc (fs n).length * (A * (n + 2) ^ k)
          ≤ (A * (n + 2) ^ k) * (A * (n + 2) ^ k) := Nat.mul_le_mul_right _ (hlen n)
        _ = (A * A) * ((n + 2) ^ k * (n + 2) ^ k) := by ring
        _ = (A * A) * (n + 2) ^ (2 * k) := by rw [← Nat.pow_add, show k + k = 2 * k by omega]
    calc (tc0ChainToCircuit n (fs n)).gates.length
        = 1 + ((fs n).map (·.gates.length)).sum := hsz
      _ ≤ 1 + (fs n).length * (A * (n + 2) ^ k) := Nat.add_le_add_left hsum_le 1
      _ ≤ 1 + A * A * (n + 2) ^ (2 * k) := Nat.add_le_add_left hmul 1
      _ ≤ (A * A + 1) * (n + 2) ^ (2 * k) := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (1 : Nat) _]
          exact Nat.add_le_add_left hpow_pos _
      _ ≤ max (A * A + 1) (max W 1) * (n + 2) ^ (2 * k) :=
          Nat.mul_le_mul_right _ (Nat.le_max_left _ _)
  · have hm := (ajs23_prop3_3 (fs n) (hev n) (hfs' n)).2.2.2.2.1
    have hpow_pos : 1 ≤ (n + 2) ^ (2 * k) := Nat.pow_pos (by omega)
    exact le_trans hm (le_trans (Nat.le_max_right _ _)
      (Nat.le_mul_of_pos_right _ hpow_pos))
  · have hwe := (ConstructiveKarpLipton.mem_wordsOfLen_iff n w).mp hw
    have hw_eq : wordOfFun (HardnessVsRandomnessNW.wordToFinVec n w) = w := by
      rw [← finVecToWord_eq_wordOfFun]
      exact HardnessVsRandomnessNW.finVecToWord_wordToFinVec hwe
    rw [← hw_eq, (ajs23_prop3_3 (fs n) (hev n) (hfs' n)).2.2.2.2.2 (hbc n) _, hL n _]

end MonotoneTC0

/-! ## Section 5: `RMDT` Normal Forms, `RQTree` Reductions, & `RDT_{O(log n)}(mon-AC⁰) ⊆ AC⁰` (`AJS23` `§8.4`) -/

section RandomizedMonotoneDecisionTrees

/-- Elementary logarithmic-exponential bound `2 ^ (c * Nat.clog 2 (n + 2) + b) ≤ 2 ^ (c + b) * (n + 2) ^ c`. -/
theorem two_pow_linear_clog_le (c b n : Nat) :
    2 ^ (c * Nat.clog 2 (n + 2) + b) ≤ 2 ^ (c + b) * (n + 2) ^ c := by
  have hclog : 2 ^ Nat.clog 2 (n + 2) ≤ 2 * (n + 2) := by
    have hgt1 : 1 < n + 2 := by omega
    have hk : 1 ≤ Nat.clog 2 (n + 2) := Nat.clog_pos (by decide) hgt1
    have hlt : 2 ^ (Nat.clog 2 (n + 2) - 1) < n + 2 := by
      by_contra hge
      have hle : n + 2 ≤ 2 ^ (Nat.clog 2 (n + 2) - 1) := by omega
      have hc := (Nat.clog_le_iff_le_pow (b := 2) (by decide : 1 < 2)).mpr hle
      omega
    calc 2 ^ Nat.clog 2 (n + 2)
        = 2 * 2 ^ (Nat.clog 2 (n + 2) - 1) := by
            conv_lhs => rw [show Nat.clog 2 (n + 2) = (Nat.clog 2 (n + 2) - 1) + 1 by omega,
              Nat.pow_succ, Nat.mul_comm]
      _ ≤ 2 * (n + 2) := by omega
  calc 2 ^ (c * Nat.clog 2 (n + 2) + b)
      = (2 ^ Nat.clog 2 (n + 2)) ^ c * 2 ^ b := by
          rw [Nat.pow_add, Nat.mul_comm c _, Nat.pow_mul]
    _ ≤ (2 * (n + 2)) ^ c * 2 ^ b := by
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hclog c)
    _ = 2 ^ (c + b) * (n + 2) ^ c := by
          rw [Nat.mul_pow, Nat.pow_add]; ring

/-- Elementary bound `k ≤ 2 ^ k`. -/
theorem nat_le_two_pow : ∀ k : Nat, k ≤ 2 ^ k
  | 0 => by simp
  | k + 1 => by
      have ih := nat_le_two_pow k
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [Nat.pow_succ]; omega

/-- Constant-output balanced random binary tree of `.rand`-depth `k` (`RMDT` normal form building block). -/
def constRandTree {n : Nat} : Nat → Bool → RMDT n
  | 0, b => .leaf b
  | k + 1, b => .rand (constRandTree k b) (constRandTree k b)

/-- Maximum number of `.rand` nodes along any root-to-leaf path in an `RMDT n`. -/
def rmdtMaxRandDepth {n : Nat} : RMDT n → Nat
  | .leaf _ => 0
  | .rand lo hi => 1 + max (rmdtMaxRandDepth lo) (rmdtMaxRandDepth hi)
  | .branch _ lo hi => max (rmdtMaxRandDepth lo) (rmdtMaxRandDepth hi)

/-- Normal Form 1: every root-to-leaf path uses exact count `r` of `.rand` coin flips. -/
def IsUniformRandDepth {n : Nat} : Nat → RMDT n → Prop
  | 0, .leaf _ => True
  | r + 1, .rand lo hi => IsUniformRandDepth r lo ∧ IsUniformRandDepth r hi
  | r, .branch _ lo hi => IsUniformRandDepth r lo ∧ IsUniformRandDepth r hi
  | _, _ => False

/-- Normal Form 2: every root-to-leaf path has exact total length `h`. -/
def IsCompleteBinaryRMDT {n : Nat} : Nat → RMDT n → Prop
  | 0, .leaf _ => True
  | h + 1, .rand lo hi => IsCompleteBinaryRMDT h lo ∧ IsCompleteBinaryRMDT h hi
  | h + 1, .branch _ lo hi => IsCompleteBinaryRMDT h lo ∧ IsCompleteBinaryRMDT h hi
  | _, _ => False

/-- Deterministic subtree predicate: no `.rand` nodes occur in `t`. -/
def HasNoRand {n : Nat} : RMDT n → Prop
  | .leaf _ => True
  | .rand _ _ => False
  | .branch _ lo hi => HasNoRand lo ∧ HasNoRand hi

/-- Normal Form 3 ("randoms on top"): top `r` layers are `.rand` nodes whose leaves are
deterministic `HasNoRand` decision trees. -/
def IsRandOnTop {n : Nat} : Nat → RMDT n → Prop
  | 0, t => HasNoRand t
  | r + 1, .rand lo hi => IsRandOnTop r lo ∧ IsRandOnTop r hi
  | _ + 1, _ => False

/-- Basic invariants of `constRandTree k b`. -/
theorem constRandTree_spec {n : Nat} (k : Nat) (b : Bool) :
    IsUniformRandDepth k (constRandTree (n := n) k b) ∧
    IsCompleteBinaryRMDT k (constRandTree (n := n) k b) ∧
    IsRandOnTop k (constRandTree (n := n) k b) ∧
    (constRandTree (n := n) k b).queryDepth = 0 ∧
    (constRandTree (n := n) k b).height = k ∧
    (∀ P, (constRandTree (n := n) k b).AllQueries P) ∧
    ∀ x : Assignment n, (constRandTree (n := n) k b).probOne x = if b then 1 else 0 := by
  induction k with
  | zero =>
      cases b <;>
        simp [constRandTree, IsUniformRandDepth, IsCompleteBinaryRMDT, IsRandOnTop, HasNoRand,
          RMDT.queryDepth, RMDT.height, RMDT.AllQueries, RMDT.probOne]
  | succ k ih =>
      refine ⟨⟨ih.1, ih.1⟩, ⟨ih.2.1, ih.2.1⟩, ⟨ih.2.2.1, ih.2.2.1⟩,
        by simp [constRandTree, RMDT.queryDepth, ih.2.2.2.1],
        by simp [constRandTree, RMDT.height, ih.2.2.2.2.1]; omega,
        fun P => ⟨ih.2.2.2.2.2.1 P, ih.2.2.2.2.2.1 P⟩, fun x => ?_⟩
      simp only [constRandTree, RMDT.probOne, ih.2.2.2.2.2.2 x]
      cases b <;> norm_num

/-- Pads leaves with dummy balanced `.rand` subtrees so every root-to-leaf path uses `r` coins. -/
def padRandUniform {n : Nat} : Nat → RMDT n → RMDT n
  | 0, .leaf b => .leaf b
  | r + 1, .leaf b => constRandTree (r + 1) b
  | 0, .rand _ _ => .leaf false
  | r + 1, .rand lo hi => .rand (padRandUniform r lo) (padRandUniform r hi)
  | r, .branch q lo hi => .branch q (padRandUniform r lo) (padRandUniform r hi)

/-- Exact preservation of `probOne`, `queryDepth`, and `AllQueries` for Normal Form 1 (`padRandUniform`). -/
theorem rmdt_nf1_uniformRandDepth {n : Nat} :
    ∀ (t : RMDT n) (r : Nat), rmdtMaxRandDepth t ≤ r →
      IsUniformRandDepth r (padRandUniform r t) ∧
      (padRandUniform r t).queryDepth = t.queryDepth ∧
      (∀ P, t.AllQueries P → (padRandUniform r t).AllQueries P) ∧
      ∀ x : Assignment n, (padRandUniform r t).probOne x = t.probOne x
  | .leaf b, 0, _ => by
      cases b <;>
        simp [padRandUniform, IsUniformRandDepth, RMDT.queryDepth, RMDT.AllQueries, RMDT.probOne]
  | .leaf b, r + 1, _ => by
      have hc := constRandTree_spec (n := n) (r + 1) b
      refine ⟨hc.1, hc.2.2.2.1, fun P _ => hc.2.2.2.2.2.1 P, fun x => ?_⟩
      rw [padRandUniform, hc.2.2.2.2.2.2 x]; cases b <;> rfl
  | .rand _ _, 0, hr => by simp [rmdtMaxRandDepth] at hr
  | .rand lo hi, r + 1, hr => by
      simp only [rmdtMaxRandDepth] at hr
      have ilo := rmdt_nf1_uniformRandDepth lo r (by omega)
      have ihi := rmdt_nf1_uniformRandDepth hi r (by omega)
      refine ⟨⟨ilo.1, ihi.1⟩, by simp [padRandUniform, RMDT.queryDepth, ilo.2.1, ihi.2.1],
        fun P ⟨hl, hrq⟩ => ⟨ilo.2.2.1 P hl, ihi.2.2.1 P hrq⟩, fun x => ?_⟩
      simp only [padRandUniform, RMDT.probOne, ilo.2.2.2 x, ihi.2.2.2 x]
  | .branch q lo hi, r, hr => by
      simp only [rmdtMaxRandDepth] at hr
      have ilo := rmdt_nf1_uniformRandDepth lo r (by omega)
      have ihi := rmdt_nf1_uniformRandDepth hi r (by omega)
      simp only [padRandUniform, IsUniformRandDepth, RMDT.queryDepth, RMDT.AllQueries]
      refine ⟨⟨ilo.1, ihi.1⟩, by simp [ilo.2.1, ihi.2.1],
        fun P ⟨hq, hl, hrq⟩ => ⟨hq, ilo.2.2.1 P hl, ihi.2.2.1 P hrq⟩, fun x => ?_⟩
      simp only [RMDT.probOne, ilo.2.2.2 x, ihi.2.2.2 x]

/-- Pads shorter paths with balanced `.rand` layers so all paths have identical length `h`. -/
def padCompleteHeight {n : Nat} : Nat → RMDT n → RMDT n
  | h, .leaf b => constRandTree h b
  | 0, .rand _ _ => .leaf false
  | h + 1, .rand lo hi => .rand (padCompleteHeight h lo) (padCompleteHeight h hi)
  | 0, .branch _ _ _ => .leaf false
  | h + 1, .branch q lo hi => .branch q (padCompleteHeight h lo) (padCompleteHeight h hi)

/-- Normal Form 2 (`padCompleteHeight`): makes `t` a complete binary tree of height `h`
preserving exact `probOne`, `queryDepth ≤ t.queryDepth`, and `AllQueries`. -/
theorem rmdt_nf2_completeBinary {n : Nat} :
    ∀ (t : RMDT n) (h : Nat), t.height ≤ h →
      IsCompleteBinaryRMDT h (padCompleteHeight h t) ∧
      (padCompleteHeight h t).height = h ∧
      (padCompleteHeight h t).queryDepth ≤ t.queryDepth ∧
      (∀ P, t.AllQueries P → (padCompleteHeight h t).AllQueries P) ∧
      ∀ x : Assignment n, (padCompleteHeight h t).probOne x = t.probOne x
  | .leaf b, h, _ => by
      have hc := constRandTree_spec (n := n) h b
      simp only [padCompleteHeight, RMDT.queryDepth]
      refine ⟨hc.2.1, hc.2.2.2.2.1, by simp [hc.2.2.2.1],
        fun P _ => hc.2.2.2.2.2.1 P, fun x => ?_⟩
      rw [hc.2.2.2.2.2.2 x]; cases b <;> rfl
  | .rand _ _, 0, hh => by simp [RMDT.height] at hh
  | .rand lo hi, h + 1, hh => by
      simp only [RMDT.height] at hh
      have ilo := rmdt_nf2_completeBinary lo h (by omega)
      have ihi := rmdt_nf2_completeBinary hi h (by omega)
      simp only [padCompleteHeight, IsCompleteBinaryRMDT, RMDT.height, RMDT.queryDepth,
        RMDT.AllQueries]
      refine ⟨⟨ilo.1, ihi.1⟩, by simp [ilo.2.1, ihi.2.1]; omega, by omega,
        fun P ⟨hl, hrq⟩ => ⟨ilo.2.2.2.1 P hl, ihi.2.2.2.1 P hrq⟩, fun x => ?_⟩
      simp only [RMDT.probOne, ilo.2.2.2.2 x, ihi.2.2.2.2 x]
  | .branch _ _ _, 0, hh => by simp [RMDT.height] at hh
  | .branch q lo hi, h + 1, hh => by
      simp only [RMDT.height] at hh
      have ilo := rmdt_nf2_completeBinary lo h (by omega)
      have ihi := rmdt_nf2_completeBinary hi h (by omega)
      simp only [padCompleteHeight, IsCompleteBinaryRMDT, RMDT.height, RMDT.queryDepth,
        RMDT.AllQueries]
      refine ⟨⟨ilo.1, ihi.1⟩, by simp [ilo.2.1, ihi.2.1]; omega, by omega,
        fun P ⟨hq, hl, hrq⟩ => ⟨hq, ilo.2.2.2.1 P hl, ihi.2.2.2.1 P hrq⟩, fun x => ?_⟩
      simp only [RMDT.probOne, ilo.2.2.2.2 x, ihi.2.2.2.2 x]

/-- Pulls one layer of `.rand` coin flips across `.branch` nodes to the root. -/
def pullOneRand {n : Nat} : RMDT n → RMDT n × RMDT n
  | .rand lo hi => (lo, hi)
  | .branch q lo hi =>
      let p1 := pullOneRand lo
      let p2 := pullOneRand hi
      (.branch q p1.1 p2.1, .branch q p1.2 p2.2)
  | t => (t, t)

/-- Specification of `pullOneRand` on trees of uniform random depth `r + 1`. -/
theorem pullOneRand_spec {n : Nat} :
    ∀ (t : RMDT n) (r : Nat), IsUniformRandDepth (r + 1) t →
      let p := pullOneRand t
      IsUniformRandDepth r p.1 ∧ IsUniformRandDepth r p.2 ∧
      p.1.queryDepth ≤ t.queryDepth ∧ p.2.queryDepth ≤ t.queryDepth ∧
      (∀ P, t.AllQueries P → p.1.AllQueries P ∧ p.2.AllQueries P) ∧
      ∀ x : Assignment n, p.1.probOne x + p.2.probOne x = 2 * t.probOne x
  | .leaf _, _, ht => by cases ht
  | .rand lo hi, _, ⟨hlo, hhi⟩ =>
      ⟨hlo, hhi, by simp [pullOneRand, RMDT.queryDepth], by simp [pullOneRand, RMDT.queryDepth],
        fun _ ⟨hl, hr⟩ => ⟨hl, hr⟩, fun x => by simp [pullOneRand, RMDT.probOne]; linarith⟩
  | .branch q lo hi, r, ⟨hlo, hhi⟩ => by
      have ilo := pullOneRand_spec lo r hlo
      have ihi := pullOneRand_spec hi r hhi
      simp only [pullOneRand, IsUniformRandDepth, RMDT.queryDepth, RMDT.AllQueries]
      refine ⟨⟨ilo.1, ihi.1⟩, ⟨ilo.2.1, ihi.2.1⟩, by omega, by omega,
        fun P ⟨hq, hl, hrq⟩ => ⟨⟨hq, (ilo.2.2.2.2.1 P hl).1, (ihi.2.2.2.2.1 P hrq).1⟩,
          ⟨hq, (ilo.2.2.2.2.1 P hl).2, (ihi.2.2.2.2.1 P hrq).2⟩⟩, fun x => ?_⟩
      have h1 := ilo.2.2.2.2.2 x
      have h2 := ihi.2.2.2.2.2 x
      dsimp only [RMDT.probOne]
      cases q x <;> simp <;> linarith

/-- Recursively builds the randoms-on-top tree from a uniform-random-depth tree. -/
def assembleRandTop {n : Nat} : Nat → RMDT n → RMDT n
  | 0, t => t
  | r + 1, t =>
      let p := pullOneRand t
      .rand (assembleRandTop r p.1) (assembleRandTop r p.2)

private theorem hasNoRand_of_uniform_zero {n : Nat} :
    ∀ t : RMDT n, IsUniformRandDepth 0 t → HasNoRand t ∧ t.height ≤ t.queryDepth
  | .leaf _, _ => ⟨trivial, by simp [RMDT.height, RMDT.queryDepth]⟩
  | .rand _ _, ht => by cases ht
  | .branch _ lo hi, ⟨hl, hr⟩ => by
      have h1 := hasNoRand_of_uniform_zero lo hl
      have h2 := hasNoRand_of_uniform_zero hi hr
      exact ⟨⟨h1.1, h2.1⟩, by simp only [RMDT.height, RMDT.queryDepth]; omega⟩

/-- Normal Form 3 (`normalizeRandOnTop`): moves all `r = t.maxRandDepth` `.rand` coin flips above
all `.branch` queries while preserving `probOne`, `queryDepth`, and `AllQueries`. -/
def normalizeRandOnTop {n : Nat} (t : RMDT n) : RMDT n :=
  assembleRandTop (rmdtMaxRandDepth t) (padRandUniform (rmdtMaxRandDepth t) t)

/-- **All Three `RMDT` Normal Forms (`AJS23` `§8.4`):**
1. Uniform random-flip depth `rmdtMaxRandDepth t` along every path (`padRandUniform`).
2. Complete binary tree of uniform path length `t.height` (`padCompleteHeight`).
3. Randoms-on-top: all `.rand` nodes sit strictly above all `.branch` nodes (`normalizeRandOnTop`). -/
theorem ajs23_rmdt_normal_forms {n : Nat} (t : RMDT n) :
    (let u := padRandUniform (rmdtMaxRandDepth t) t;
      IsUniformRandDepth (rmdtMaxRandDepth t) u ∧ u.queryDepth = t.queryDepth ∧
      (∀ P, t.AllQueries P → u.AllQueries P) ∧ ∀ x, u.probOne x = t.probOne x) ∧
    (let c := padCompleteHeight t.height t;
      IsCompleteBinaryRMDT t.height c ∧ c.height = t.height ∧ c.queryDepth ≤ t.queryDepth ∧
      (∀ P, t.AllQueries P → c.AllQueries P) ∧ ∀ x, c.probOne x = t.probOne x) ∧
    (let top := normalizeRandOnTop t;
      IsRandOnTop (rmdtMaxRandDepth t) top ∧ top.queryDepth ≤ t.queryDepth ∧
      top.height ≤ rmdtMaxRandDepth t + t.queryDepth ∧
      (∀ P, t.AllQueries P → top.AllQueries P) ∧ ∀ x, top.probOne x = t.probOne x) := by
  have h1 := rmdt_nf1_uniformRandDepth t (rmdtMaxRandDepth t) (le_refl _)
  have h2 := rmdt_nf2_completeBinary t t.height (le_refl _)
  have hass : ∀ (r : Nat) (u : RMDT n), IsUniformRandDepth r u →
      let a := assembleRandTop r u
      IsRandOnTop r a ∧ a.queryDepth ≤ u.queryDepth ∧ a.height ≤ r + u.queryDepth ∧
      (∀ P, u.AllQueries P → a.AllQueries P) ∧ ∀ x, a.probOne x = u.probOne x := by
    intro r; induction r with
    | zero =>
        intro u hu
        have hn := hasNoRand_of_uniform_zero u hu
        dsimp only [assembleRandTop, IsRandOnTop]
        exact ⟨hn.1, le_refl _, by simpa using hn.2, fun _ h => h, fun _ => rfl⟩
    | succ r ihr =>
        intro u hu
        have hp := pullOneRand_spec u r hu
        have ih1 := ihr _ hp.1
        have ih2 := ihr _ hp.2.1
        refine ⟨⟨ih1.1, ih2.1⟩, by simp only [assembleRandTop, RMDT.queryDepth]; omega,
          by simp only [assembleRandTop, RMDT.height]; omega,
          fun P hP => ⟨ih1.2.2.2.1 P (hp.2.2.2.2.1 P hP).1, ih2.2.2.2.1 P (hp.2.2.2.2.1 P hP).2⟩,
          fun x => ?_⟩
        simp only [assembleRandTop, RMDT.probOne, ih1.2.2.2.2 x, ih2.2.2.2.2 x]
        have hlin := hp.2.2.2.2.2 x; linarith
  have h3 := hass (rmdtMaxRandDepth t) (padRandUniform (rmdtMaxRandDepth t) t) h1.1
  refine ⟨h1, h2, h3.1, by rw [h1.2.1] at h3; exact h3.2.1, by rw [h1.2.1] at h3; exact h3.2.2.1,
    fun P hP => h3.2.2.2.1 P (h1.2.2.1 P hP), fun x => (h3.2.2.2.2 x).trans (h1.2.2.2 x)⟩

/-- Query-parameterized randomized monotone decision tree `RQTree Q`. -/
inductive RQTree (Q : Type) : Type where
  | leaf (val : Bool) : RQTree Q
  | rand (lo hi : RQTree Q) : RQTree Q
  | branch (q : Q) (lo hi : RQTree Q) : RQTree Q
  deriving DecidableEq, Repr

namespace RQTree

/-- Height (total `.rand` + `.branch` depth) of an `RQTree`. -/
def height {Q : Type} : RQTree Q → Nat
  | .leaf _ => 0
  | .rand lo hi => 1 + max lo.height hi.height
  | .branch _ lo hi => 1 + max lo.height hi.height

/-- Interprets an `RQTree Q` as an `RMDT n` via query evaluator `evalQ`. -/
def toRMDT {Q : Type} {n : Nat} (evalQ : Q → Assignment n → Bool) : RQTree Q → RMDT n
  | .leaf b => .leaf b
  | .rand lo hi => .rand (lo.toRMDT evalQ) (hi.toRMDT evalQ)
  | .branch q lo hi => .branch (evalQ q) (lo.toRMDT evalQ) (hi.toRMDT evalQ)

/-- Every branch query in an `RQTree` satisfies `P`. -/
def AllQueries {Q : Type} (P : Q → Prop) : RQTree Q → Prop
  | .leaf _ => True
  | .rand lo hi => lo.AllQueries P ∧ hi.AllQueries P
  | .branch q lo hi => P q ∧ lo.AllQueries P ∧ hi.AllQueries P

/-- `toRMDT` preserves `height` and maps `AllQueries P` to `(toRMDT evalQ).IsMonotone` when `P`
implies `IsMonotoneFn (evalQ q)`. -/
theorem toRMDT_props {Q : Type} {n : Nat} (evalQ : Q → Assignment n → Bool) (t : RQTree Q) :
    (t.toRMDT evalQ).height = t.height ∧
    ∀ P, (∀ q, P q → AJS23MonotoneDecisionTreeCore.IsMonotoneFn (evalQ q)) →
      t.AllQueries P → (t.toRMDT evalQ).IsMonotone := by
  induction t with
  | leaf _ => exact ⟨rfl, fun _ _ _ => trivial⟩
  | rand _ _ ilo ihi =>
      exact ⟨by simp [toRMDT, RMDT.height, height, ilo.1, ihi.1],
        fun P hP ⟨hl, hr⟩ => ⟨ilo.2 P hP hl, ihi.2 P hP hr⟩⟩
  | branch q _ _ ilo ihi =>
      exact ⟨by simp [toRMDT, RMDT.height, height, ilo.1, ihi.1],
        fun P hP ⟨hq, hl, hr⟩ => ⟨hP q hq, ilo.2 P hP hl, ihi.2 P hP hr⟩⟩

/-- Monotonicity of `RQTree.AllQueries` under pointwise implication of predicates. -/
theorem AllQueries.mono {Q : Type} {P₁ P₂ : Q → Prop} (h : ∀ q, P₁ q → P₂ q) :
    ∀ {t : RQTree Q}, t.AllQueries P₁ → t.AllQueries P₂
  | .leaf _, _ => trivial
  | .rand _ _, ⟨h1, h2⟩ => ⟨AllQueries.mono h h1, AllQueries.mono h h2⟩
  | .branch q _ _, ⟨hq, h1, h2⟩ => ⟨h q hq, AllQueries.mono h h1, AllQueries.mono h h2⟩

/-- Collects all `1`-leaf query paths together with dyadic weight `2 ^ (e - randDepth)`. -/
def weightedOnePathsAux {Q : Type} (e : Nat) (acc : List (Q × Bool)) :
    RQTree Q → List (List (Q × Bool) × Nat)
  | .leaf false => []
  | .leaf true => [(acc.reverse, 2 ^ e)]
  | .rand lo hi => weightedOnePathsAux (e - 1) acc lo ++ weightedOnePathsAux (e - 1) acc hi
  | .branch q lo hi =>
      weightedOnePathsAux e ((q, false) :: acc) lo ++ weightedOnePathsAux e ((q, true) :: acc) hi

/-- Dyadic-weighted `1`-leaf query paths of `t : RQTree Q` scaled by `2 ^ e`. -/
def weightedOnePaths {Q : Type} (e : Nat) (t : RQTree Q) : List (List (Q × Bool) × Nat) :=
  weightedOnePathsAux e [] t

private theorem intSum_weighted_split {Q : Type} {n : Nat} (evalQ : Q → Assignment n → Bool)
    (x : Assignment n) (ps qs : List (List (Q × Bool) × Nat)) :
    intSum (ps ++ qs) (fun pw => if pw.1.all (fun pr => evalQ pr.1 x == pr.2) then (pw.2 : Int) else 0) =
    intSum ps (fun pw => if pw.1.all (fun pr => evalQ pr.1 x == pr.2) then (pw.2 : Int) else 0) +
    intSum qs (fun pw => if pw.1.all (fun pr => evalQ pr.1 x == pr.2) then (pw.2 : Int) else 0) :=
  intSum_append _ _ _

/-- Exact `Rat` scaling law for `weightedOnePaths e t` (`t.height ≤ e`): total active integer
path weight equals `(t.toRMDT evalQ).probOne x * 2 ^ e`. -/
theorem weightedOnePaths_spec {Q : Type} {n : Nat} (evalQ : Q → Assignment n → Bool)
    (e : Nat) (t : RQTree Q) (hte : t.height ≤ e) :
    (∀ P, t.AllQueries P → ∀ pw ∈ t.weightedOnePaths e, ∀ pr ∈ pw.1, P pr.1) ∧
    (t.weightedOnePaths e).length ≤ 2 ^ t.height ∧
    (∀ pw ∈ t.weightedOnePaths e, pw.1.length ≤ t.height ∧ pw.2 ≤ 2 ^ e) ∧
    ∀ x : Assignment n,
      ((intSum (t.weightedOnePaths e) (fun pw =>
        if pw.1.all (fun pr => evalQ pr.1 x == pr.2) then (pw.2 : Int) else 0) : Int) : Rat) =
      (t.toRMDT evalQ).probOne x * ((2 ^ e : Nat) : Rat) := by
  have haux : ∀ (u : RQTree Q) (e' : Nat) (acc : List (Q × Bool)), u.height ≤ e' →
      (∀ P, u.AllQueries P → (∀ pr ∈ acc, P pr.1) →
        ∀ pw ∈ weightedOnePathsAux e' acc u, ∀ pr ∈ pw.1, P pr.1) ∧
      (weightedOnePathsAux e' acc u).length ≤ 2 ^ u.height ∧
      (∀ pw ∈ weightedOnePathsAux e' acc u, pw.1.length ≤ acc.length + u.height ∧ pw.2 ≤ 2 ^ e') ∧
      ∀ x : Assignment n,
        ((intSum (weightedOnePathsAux e' acc u) (fun pw =>
          if pw.1.all (fun pr => evalQ pr.1 x == pr.2) then (pw.2 : Int) else 0) : Int) : Rat) =
        (if acc.all (fun pr => evalQ pr.1 x == pr.2) then 1 else 0) *
          ((u.toRMDT evalQ).probOne x * ((2 ^ e' : Nat) : Rat)) := by
    intro u; induction u with
    | leaf b =>
        intro e' acc _; cases b
        · simp [weightedOnePathsAux, intSum, toRMDT, RMDT.probOne]
        · refine ⟨fun P _ hacc pw hp => ?_, by simp [weightedOnePathsAux, height],
            fun pw hp => ?_, fun x => ?_⟩
          · simp only [weightedOnePathsAux, List.mem_singleton] at hp; subst hp
            intro pr hpr; exact hacc pr (List.mem_reverse.mp hpr)
          · simp only [weightedOnePathsAux, List.mem_singleton] at hp; subst hp
            simp [height]
          · simp only [weightedOnePathsAux, intSum_cons, intSum_nil, Int.add_zero, List.all_reverse,
              toRMDT, RMDT.probOne]
            cases List.all acc (fun pr => evalQ pr.1 x == pr.2) <;> simp
    | rand lo hi ilo ihi =>
        intro e' acc hue
        simp only [height] at hue
        have hlo := ilo (e' - 1) acc (by omega)
        have hhi := ihi (e' - 1) acc (by omega)
        refine ⟨fun P ⟨hPl, hPr⟩ hacc pw hp => ?_, ?_, fun pw hp => ?_, fun x => ?_⟩
        · rcases List.mem_append.mp hp with h | h
          · exact hlo.1 P hPl hacc _ h
          · exact hhi.1 P hPr hacc _ h
        · simp only [weightedOnePathsAux, List.length_append, height, Nat.pow_add, Nat.pow_one]
          have hp1 : 2 ^ lo.height ≤ 2 ^ max lo.height hi.height :=
            Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
          have hp2 : 2 ^ hi.height ≤ 2 ^ max lo.height hi.height :=
            Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
          have := hlo.2.1; have := hhi.2.1; omega
        · have hpow_le : 2 ^ (e' - 1) ≤ 2 ^ e' := Nat.pow_le_pow_right (by omega) (by omega)
          rcases List.mem_append.mp hp with h | h
          · have h1 := hlo.2.2.1 pw h; simp only [height] at h1 ⊢
            exact ⟨by omega, le_trans h1.2 hpow_le⟩
          · have h1 := hhi.2.2.1 pw h; simp only [height] at h1 ⊢
            exact ⟨by omega, le_trans h1.2 hpow_le⟩
        · have he2 : 2 ^ e' = 2 * 2 ^ (e' - 1) := by
            conv_lhs => rw [show e' = (e' - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
          have he2r : ((2 ^ e' : Nat) : Rat) = 2 * ((2 ^ (e' - 1) : Nat) : Rat) := by
            exact_mod_cast he2
          simp only [weightedOnePathsAux, intSum_weighted_split, Int.cast_add,
            hlo.2.2.2 x, hhi.2.2.2 x, toRMDT, RMDT.probOne, he2r]
          ring
    | branch q lo hi ilo ihi =>
        intro e' acc hue
        simp only [height] at hue
        have hlo := ilo e' ((q, false) :: acc) (by omega)
        have hhi := ihi e' ((q, true) :: acc) (by omega)
        refine ⟨fun P ⟨hq, hPl, hPr⟩ hacc pw hp => ?_, ?_, fun pw hp => ?_, fun x => ?_⟩
        · rcases List.mem_append.mp hp with h | h
          · exact hlo.1 P hPl (fun pr hpr => by
              rcases List.mem_cons.mp hpr with rfl | h' <;> [exact hq; exact hacc _ h']) _ h
          · exact hhi.1 P hPr (fun pr hpr => by
              rcases List.mem_cons.mp hpr with rfl | h' <;> [exact hq; exact hacc _ h']) _ h
        · simp only [weightedOnePathsAux, List.length_append, height, Nat.pow_add, Nat.pow_one]
          have hp1 : 2 ^ lo.height ≤ 2 ^ max lo.height hi.height :=
            Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
          have hp2 : 2 ^ hi.height ≤ 2 ^ max lo.height hi.height :=
            Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
          have := hlo.2.1; have := hhi.2.1; omega
        · rcases List.mem_append.mp hp with h | h
          · have := hlo.2.2.1 pw h; simp only [List.length_cons, height] at this ⊢; omega
          · have := hhi.2.2.1 pw h; simp only [List.length_cons, height] at this ⊢; omega
        · simp only [weightedOnePathsAux, intSum_weighted_split, Int.cast_add,
            hlo.2.2.2 x, hhi.2.2.2 x, List.all_cons, toRMDT, RMDT.probOne]
          by_cases hqx : evalQ q x = true <;>
            by_cases hacc : List.all acc (fun pr => evalQ pr.1 x == pr.2) = true <;>
            simp [hqx, hacc]
  have h0 := haux t e [] hte
  refine ⟨fun P hP => h0.1 P hP (fun _ h => by cases h), h0.2.1, fun pw hp => ?_, fun x => ?_⟩
  · have := h0.2.2.1 pw hp; simpa using this
  · dsimp only [weightedOnePaths]; rw [h0.2.2.2 x]; simp

/-- Threshold decision lemma connecting `(2/3, 1/3)` `RMDT.Computes` to the `3 * 2 ^ (e - r)`
integer path sum for `Theorem 8.4`. -/
theorem weightedOnePaths_threshold_iff {Q : Type} {n : Nat} (evalQ : Q → Assignment n → Bool)
    (e : Nat) (t : RQTree Q) (hte : t.height ≤ e) (f : Assignment n → Bool)
    (htc : (t.toRMDT evalQ).Computes f) (x : Assignment n) :
    decide ((2 * (2 ^ e : Nat) : Int) ≤
      intSum ((t.weightedOnePaths e).map fun pw => (pw.1, ((3 * pw.2 : Nat) : Int)))
        fun pw => if pw.1.all (fun pr => evalQ pr.1 x == pr.2) then pw.2 else 0) = f x := by
  have hs := (weightedOnePaths_spec evalQ e t hte).2.2.2 x
  have hscale : ∀ (ps : List (List (Q × Bool) × Nat)),
      intSum (ps.map fun pw => (pw.1, ((3 * pw.2 : Nat) : Int)))
        (fun pw => if pw.1.all (fun pr => evalQ pr.1 x == pr.2) then pw.2 else 0) =
      3 * intSum ps (fun pw => if pw.1.all (fun pr => evalQ pr.1 x == pr.2) then (pw.2 : Int) else 0) := by
    intro ps; induction ps with
    | nil => simp [intSum]
    | cons pw rs ih =>
        simp only [List.map_cons, intSum_cons, ih]
        cases List.all pw.1 (fun pr => evalQ pr.1 x == pr.2)
        · simp
        · simp; omega
  rw [hscale]
  have h2pos : (0 : Rat) < ((2 ^ e : Nat) : Rat) := by
    have : 1 ≤ 2 ^ e := Nat.one_le_two_pow
    exact_mod_cast (by omega : 0 < 2 ^ e)
  have hc := htc x
  cases hfx : f x with
  | false =>
      simp only [hfx, Bool.false_eq_true, ↓reduceIte] at hc
      have hlt : (3 * intSum (t.weightedOnePaths e) (fun pw =>
          if pw.1.all (fun pr => evalQ pr.1 x == pr.2) then (pw.2 : Int) else 0) : Rat) <
          ((2 * (2 ^ e : Nat) : Int) : Rat) := by
        have h1 : ((intSum (t.weightedOnePaths e) (fun pw =>
            if pw.1.all (fun pr => evalQ pr.1 x == pr.2) then (pw.2 : Int) else 0) : Int) : Rat) ≤
            (1 / 3 : Rat) * ((2 ^ e : Nat) : Rat) := by
          rw [hs]; exact mul_le_mul_of_nonneg_right hc (le_of_lt h2pos)
        push_cast at h1 h2pos ⊢; linarith [h2pos]
      have hlt_i : 3 * intSum (t.weightedOnePaths e) (fun pw =>
          if pw.1.all (fun pr => evalQ pr.1 x == pr.2) then (pw.2 : Int) else 0) <
          (2 * (2 ^ e : Nat) : Int) := by exact_mod_cast hlt
      exact decide_eq_false (by omega)
  | true =>
      simp only [hfx, ↓reduceIte] at hc
      have hge : ((2 * (2 ^ e : Nat) : Int) : Rat) ≤
          (3 * intSum (t.weightedOnePaths e) (fun pw =>
            if pw.1.all (fun pr => evalQ pr.1 x == pr.2) then (pw.2 : Int) else 0) : Rat) := by
        have h1 : (2 / 3 : Rat) * ((2 ^ e : Nat) : Rat) ≤
            ((intSum (t.weightedOnePaths e) (fun pw =>
              if pw.1.all (fun pr => evalQ pr.1 x == pr.2) then (pw.2 : Int) else 0) : Int) : Rat) := by
          rw [hs]; exact mul_le_mul_of_nonneg_right hc (le_of_lt h2pos)
        push_cast at h1 h2pos ⊢; linarith [h2pos]
      have hge_i : (2 * (2 ^ e : Nat) : Int) ≤
          3 * intSum (t.weightedOnePaths e) (fun pw =>
            if pw.1.all (fun pr => evalQ pr.1 x == pr.2) then (pw.2 : Int) else 0) := by
        exact_mod_cast hge
      exact decide_eq_true hge_i

end RQTree

/-- Evaluates an `RQTree (AC0Circ n)` given deterministic `x` and `r` explicit coin bits `ρ`. -/
def evalCoinRQTree {n r : Nat} (k : Nat) :
    RQTree (AC0Circ n) → (Fin n → Bool) → (Fin r → Bool) → Bool
  | .leaf b, _, _ => b
  | .rand lo hi, x, ρ =>
      if h : k < r then
        if ρ ⟨k, h⟩ then evalCoinRQTree (k + 1) hi x ρ
        else evalCoinRQTree (k + 1) lo x ρ
      else false
  | .branch q lo hi, x, ρ =>
      if q.eval x then evalCoinRQTree k hi x ρ
      else evalCoinRQTree k lo x ρ

private def flipCoinBit {r : Nat} (j : Fin r) (ρ : Fin r → Bool) : Fin r → Bool :=
  fun i => if i = j then !ρ i else ρ i

private theorem flipCoinBit_invol {r : Nat} (j : Fin r) (ρ : Fin r → Bool) :
    flipCoinBit j (flipCoinBit j ρ) = ρ := by
  funext i; dsimp only [flipCoinBit]; split_ifs with h <;> simp

private theorem evalCoinRQTree_indep_lt {n r : Nat} (k : Nat) (t : RQTree (AC0Circ n))
    (x : Fin n → Bool) (j : Fin r) (hj : j.1 < k) (ρ : Fin r → Bool) :
    evalCoinRQTree k t x (flipCoinBit j ρ) = evalCoinRQTree k t x ρ := by
  induction t generalizing k with
  | leaf _ => rfl
  | rand lo hi ilo ihi =>
      dsimp only [evalCoinRQTree]
      by_cases hk : k < r
      · have hne : (⟨k, hk⟩ : Fin r) ≠ j := fun h => by
          have hv := congrArg Fin.val h; dsimp only at hv; omega
        simp only [hk, ↓reduceDIte, flipCoinBit, hne, ↓reduceIte]
        cases ρ ⟨k, hk⟩ <;> simp [ilo (k + 1) (by omega), ihi (k + 1) (by omega)]
      · simp [hk]
  | branch q lo hi ilo ihi =>
      dsimp only [evalCoinRQTree]
      cases q.eval x <;> simp [ilo k hj, ihi k hj]

private theorem card_filter_coin_ite {r : Nat} (j : Fin r) (P0 P1 : (Fin r → Bool) → Bool)
    (h0 : ∀ ρ, P0 (flipCoinBit j ρ) = P0 ρ) (h1 : ∀ ρ, P1 (flipCoinBit j ρ) = P1 ρ) :
    2 * (Finset.univ.filter fun ρ => (if ρ j then P1 ρ else P0 ρ) = true).card =
      (Finset.univ.filter fun ρ => P0 ρ = true).card +
      (Finset.univ.filter fun ρ => P1 ρ = true).card := by
  have hsplit : ∀ (Q : (Fin r → Bool) → Bool), (∀ ρ, Q (flipCoinBit j ρ) = Q ρ) →
      2 * (Finset.univ.filter fun ρ => (ρ j && Q ρ) = true).card =
        (Finset.univ.filter fun ρ => Q ρ = true).card ∧
      2 * (Finset.univ.filter fun ρ => (!(ρ j) && Q ρ) = true).card =
        (Finset.univ.filter fun ρ => Q ρ = true).card := by
    intro Q hQ
    let sT := Finset.univ.filter fun ρ => (ρ j && Q ρ) = true
    let sF := Finset.univ.filter fun ρ => (!(ρ j) && Q ρ) = true
    let sA := Finset.univ.filter fun ρ => Q ρ = true
    have hdisj : Disjoint sT sF := by
      rw [Finset.disjoint_left]; intro ρ ht hf
      simp only [sT, sF, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
        Bool.not_eq_true'] at ht hf
      rw [ht.1] at hf; cases hf.1
    have hunion : sT ∪ sF = sA := by
      ext ρ; simp only [sT, sF, sA, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, Bool.and_eq_true, Bool.not_eq_true']
      cases ρ j <;> simp
    have hbij : sT.card = sF.card := by
      refine Finset.card_bij (fun ρ _ => flipCoinBit j ρ) ?_ ?_ ?_
      · intro ρ hρ
        simp only [sT, sF, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
          Bool.not_eq_true', flipCoinBit, ↓reduceIte, hQ] at hρ ⊢
        simp [hρ.1, hρ.2]
      · intro a _ b _ hab
        have := congrArg (flipCoinBit j) hab
        rwa [flipCoinBit_invol, flipCoinBit_invol] at this
      · intro ρ hρ
        refine ⟨flipCoinBit j ρ, ?_, flipCoinBit_invol j ρ⟩
        simp only [sT, sF, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
          Bool.not_eq_true', flipCoinBit, ↓reduceIte, hQ] at hρ ⊢
        simp [hρ.1, hρ.2]
    have hadd : sT.card + sF.card = sA.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    dsimp only [sT, sF, sA] at hbij hadd
    omega
  have hs0 := (hsplit P0 h0).2
  have hs1 := (hsplit P1 h1).1
  let sL := Finset.univ.filter fun ρ => (ρ j && P1 ρ) = true
  let sR := Finset.univ.filter fun ρ => (!(ρ j) && P0 ρ) = true
  let sI := Finset.univ.filter fun ρ => (if ρ j then P1 ρ else P0 ρ) = true
  have hdisj : Disjoint sL sR := by
    rw [Finset.disjoint_left]; intro ρ h1m h2m
    simp only [sL, sR, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
      Bool.not_eq_true'] at h1m h2m
    rw [h1m.1] at h2m; cases h2m.1
  have hunion : sL ∪ sR = sI := by
    ext ρ; simp only [sL, sR, sI, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Bool.and_eq_true, Bool.not_eq_true']
    cases ρ j <;> simp
  have hcI : sL.card + sR.card = sI.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  dsimp only [sL, sR, sI] at hcI
  omega

/-- Exact equivalence between `Finset.univ` coin acceptance probability of `evalCoinRQTree`
and `RMDT.probOne`. -/
theorem evalCoinRQTree_accProb {n r : Nat} (k : Nat) (t : RQTree (AC0Circ n))
    (hk : k + t.height ≤ r) (x : Fin n → Bool) :
    ((Finset.univ.filter (fun ρ : Fin r → Bool => evalCoinRQTree k t x ρ = true)).card : ℚ) /
      (2 ^ r : ℚ) = ((t.toRMDT (fun q (y : Assignment n) => q.eval y)).probOne x : ℚ) := by
  induction t generalizing k with
  | leaf b =>
      cases b
      · simp [evalCoinRQTree, RQTree.toRMDT, RMDT.probOne]
      · simp only [evalCoinRQTree, RQTree.toRMDT, RMDT.probOne, Finset.filter_true,
          Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        have hpos : (2 ^ r : ℚ) ≠ 0 := by positivity
        rw [Nat.cast_pow, Nat.cast_ofNat, div_self hpos]
  | rand lo hi ilo ihi =>
      simp only [RQTree.height] at hk
      have hlo := ilo (k + 1) (by omega)
      have hhi := ihi (k + 1) (by omega)
      have hkr : k < r := by omega
      have hsplit := card_filter_coin_ite (⟨k, hkr⟩ : Fin r)
        (fun ρ => evalCoinRQTree (k + 1) lo x ρ) (fun ρ => evalCoinRQTree (k + 1) hi x ρ)
        (fun ρ => evalCoinRQTree_indep_lt (k + 1) lo x ⟨k, hkr⟩ (by simp) ρ)
        (fun ρ => evalCoinRQTree_indep_lt (k + 1) hi x ⟨k, hkr⟩ (by simp) ρ)
      have heq_f : (Finset.univ.filter fun ρ : Fin r → Bool =>
          evalCoinRQTree k (RQTree.rand lo hi) x ρ = true) =
          Finset.univ.filter fun ρ : Fin r → Bool =>
            (if ρ ⟨k, hkr⟩ then evalCoinRQTree (k + 1) hi x ρ
              else evalCoinRQTree (k + 1) lo x ρ) = true := by
        ext ρ; simp [evalCoinRQTree, hkr]
      rw [heq_f]
      have hq : (2 : ℚ) * ((Finset.univ.filter fun ρ : Fin r → Bool =>
          (if ρ ⟨k, hkr⟩ then evalCoinRQTree (k + 1) hi x ρ
            else evalCoinRQTree (k + 1) lo x ρ) = true).card : ℚ) =
          ((Finset.univ.filter fun ρ : Fin r → Bool => evalCoinRQTree (k + 1) lo x ρ = true).card : ℚ) +
          ((Finset.univ.filter fun ρ : Fin r → Bool => evalCoinRQTree (k + 1) hi x ρ = true).card : ℚ) := by
        exact_mod_cast hsplit
      have h2r : (2 ^ r : ℚ) ≠ 0 := by positivity
      simp only [RQTree.toRMDT, RMDT.probOne]
      rw [← hlo, ← hhi]
      field_simp [h2r]
      linarith [hq]
  | branch q lo hi ilo ihi =>
      simp only [RQTree.height] at hk
      simp only [evalCoinRQTree, RQTree.toRMDT, RMDT.probOne]
      by_cases hq : q.eval x = true <;> simp [hq, ilo k (by omega), ihi k (by omega)]

/-- Leaf coin-plus-query paths of `RQTree (AC0Circ n)` (`r` coin wires above `x`). -/
def coinLeafPaths {n r : Nat} (k : Nat) (cs : List (Fin r × Bool))
    (qs : List (AC0Circ n × Bool)) :
    RQTree (AC0Circ n) → List (List (Fin r × Bool) × List (AC0Circ n × Bool))
  | .leaf false => []
  | .leaf true => [(cs.reverse, qs.reverse)]
  | .rand lo hi =>
      if h : k < r then
        coinLeafPaths (k + 1) ((⟨k, h⟩, false) :: cs) qs lo ++
        coinLeafPaths (k + 1) ((⟨k, h⟩, true) :: cs) qs hi
      else []
  | .branch q lo hi =>
      coinLeafPaths k cs ((q, false) :: qs) lo ++
      coinLeafPaths k cs ((q, true) :: qs) hi

/-- Conjunction of coin-wire literals and circuit-query literals for one path. -/
private def rqtreeLeafConj (n r : Nat) :
    List (Fin r × Bool) × List (AC0Circ n × Bool) → AC0Circ (n + r)
  | (cs, qs) =>
      andMany (cs.map (fun pr : Fin r × Bool =>
          ({ gates := [], output := WireRef.input ⟨n + pr.1.1, by omega⟩ pr.2 } : AC0Circ (n + r))) ++
        qs.map (fun pr : AC0Circ n × Bool =>
          let C' := pr.1.mapInput (fun i : Fin n => ⟨i.1, by omega⟩)
          if pr.2 then C' else C'.negate))

/-- Compiles a `coinLeafPaths` DNF over deterministic wires `0..n-1` and coin wires `n..n+r-1`
into a `ProbAC0 n r` circuit of depth `≤ d + 2`. -/
def rqtreeToProbAC0 (n r : Nat) (t : RQTree (AC0Circ n)) : ProbAC0 n r :=
  orMany ((coinLeafPaths 0 [] [] t).map (rqtreeLeafConj n r))

/-- Soundness, depth, size, and exact `accProb = probOne` specification of `rqtreeToProbAC0`. -/
theorem rqtreeToProbAC0_spec {n r d S : Nat} (t : RQTree (AC0Circ n)) (htr : t.height ≤ r)
    (hq : t.AllQueries fun C => C.WellFormed ∧ C.depth ≤ d ∧ C.size ≤ S) :
    let P := rqtreeToProbAC0 n r t
    P.WellFormed ∧ P.depth ≤ d + 2 ∧
    P.size ≤ 1 + 2 ^ t.height * (1 + t.height * (S + 1)) ∧
    ∀ x : Fin n → Bool,
      accProb P x = ((t.toRMDT (fun C (y : Assignment n) => C.eval y)).probOne x : ℚ) := by
  have haux : ∀ (u : RQTree (AC0Circ n)) (k : Nat) (cs : List (Fin r × Bool))
      (qs : List (AC0Circ n × Bool)), k + u.height ≤ r →
      u.AllQueries (fun C => C.WellFormed ∧ C.depth ≤ d ∧ C.size ≤ S) →
      (∀ pr ∈ qs, pr.1.WellFormed ∧ pr.1.depth ≤ d ∧ pr.1.size ≤ S) →
      (coinLeafPaths k cs qs u).length ≤ 2 ^ u.height ∧
      (∀ cp ∈ coinLeafPaths k cs qs u,
        cp.1.length + cp.2.length ≤ cs.length + qs.length + u.height ∧
        ∀ pr ∈ cp.2, pr.1.WellFormed ∧ pr.1.depth ≤ d ∧ pr.1.size ≤ S) ∧
      ∀ (x : Fin n → Bool) (ρ : Fin r → Bool),
        (coinLeafPaths k cs qs u).any (fun (cL, qL) =>
          cL.all (fun pr => ρ pr.1 == pr.2) && qL.all (fun pr => pr.1.eval x == pr.2)) =
        (cs.all (fun pr => ρ pr.1 == pr.2) && qs.all (fun pr => pr.1.eval x == pr.2) &&
          evalCoinRQTree k u x ρ) := by
    intro u; induction u with
    | leaf b =>
        intro k cs qs _ _ hqs; cases b
        · simp [coinLeafPaths, evalCoinRQTree]
        · refine ⟨by simp [coinLeafPaths, RQTree.height], fun cp hcp => ?_, fun x ρ => ?_⟩
          · simp only [coinLeafPaths, List.mem_singleton] at hcp; subst hcp
            exact ⟨by simp [RQTree.height], fun pr hpr => hqs pr (List.mem_reverse.mp hpr)⟩
          · simp [coinLeafPaths, evalCoinRQTree]
    | rand lo hi ilo ihi =>
        intro k cs qs hk hu hqs
        simp only [RQTree.height] at hk
        have hkr : k < r := by omega
        have hlo := ilo (k + 1) ((⟨k, hkr⟩, false) :: cs) qs (by omega) hu.1 hqs
        have hhi := ihi (k + 1) ((⟨k, hkr⟩, true) :: cs) qs (by omega) hu.2 hqs
        refine ⟨?_, fun cp hcp => ?_, fun x ρ => ?_⟩
        · simp only [coinLeafPaths, hkr, ↓reduceDIte, List.length_append, RQTree.height,
            Nat.pow_add, Nat.pow_one]
          have hp1 : 2 ^ lo.height ≤ 2 ^ max lo.height hi.height :=
            Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
          have hp2 : 2 ^ hi.height ≤ 2 ^ max lo.height hi.height :=
            Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
          omega
        · simp only [coinLeafPaths, hkr, ↓reduceDIte, List.mem_append] at hcp
          rcases hcp with h | h
          · have := hlo.2.1 cp h
            simp only [List.length_cons, RQTree.height] at this ⊢
            exact ⟨by omega, this.2⟩
          · have := hhi.2.1 cp h
            simp only [List.length_cons, RQTree.height] at this ⊢
            exact ⟨by omega, this.2⟩
        · simp only [coinLeafPaths, hkr, ↓reduceDIte, List.any_append, hlo.2.2 x ρ, hhi.2.2 x ρ,
            evalCoinRQTree, List.all_cons]
          cases ρ ⟨k, hkr⟩ <;> cases cs.all (fun pr => ρ pr.1 == pr.2) <;>
            cases qs.all (fun pr => pr.1.eval x == pr.2) <;> simp
    | branch q lo hi ilo ihi =>
        intro k cs qs hk hu hqs
        simp only [RQTree.height] at hk
        have hqsL : ∀ pr ∈ ((q, false) :: qs), pr.1.WellFormed ∧ pr.1.depth ≤ d ∧ pr.1.size ≤ S :=
          fun pr hpr => by rcases List.mem_cons.mp hpr with rfl | h' <;> [exact hu.1; exact hqs pr h']
        have hqsR : ∀ pr ∈ ((q, true) :: qs), pr.1.WellFormed ∧ pr.1.depth ≤ d ∧ pr.1.size ≤ S :=
          fun pr hpr => by rcases List.mem_cons.mp hpr with rfl | h' <;> [exact hu.1; exact hqs pr h']
        have hlo := ilo k cs ((q, false) :: qs) (by omega) hu.2.1 hqsL
        have hhi := ihi k cs ((q, true) :: qs) (by omega) hu.2.2 hqsR
        refine ⟨?_, fun cp hcp => ?_, fun x ρ => ?_⟩
        · simp only [coinLeafPaths, List.length_append, RQTree.height, Nat.pow_add, Nat.pow_one]
          have hp1 : 2 ^ lo.height ≤ 2 ^ max lo.height hi.height :=
            Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
          have hp2 : 2 ^ hi.height ≤ 2 ^ max lo.height hi.height :=
            Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
          omega
        · rcases List.mem_append.mp hcp with h | h
          · have := hlo.2.1 cp h; simp only [List.length_cons, RQTree.height] at this ⊢
            exact ⟨by omega, this.2⟩
          · have := hhi.2.1 cp h; simp only [List.length_cons, RQTree.height] at this ⊢
            exact ⟨by omega, this.2⟩
        · simp only [coinLeafPaths, List.any_append, hlo.2.2 x ρ, hhi.2.2 x ρ,
            evalCoinRQTree, List.all_cons]
          cases q.eval x <;> cases cs.all (fun pr => ρ pr.1 == pr.2) <;>
            cases qs.all (fun pr => pr.1.eval x == pr.2) <;> simp
  have h0 := haux t 0 [] [] (by omega) hq (fun _ h => by cases h)
  have hconj_spec : ∀ cp ∈ coinLeafPaths 0 [] [] t,
      let A := rqtreeLeafConj n r cp
      A.WellFormed ∧ A.depth ≤ d + 1 ∧ A.size ≤ 1 + t.height * (S + 1) ∧
      ∀ (x : Fin n → Bool) (ρ : Fin r → Bool),
        A.eval (appendVec x ρ) =
          (cp.1.all (fun pr => ρ pr.1 == pr.2) && cp.2.all (fun pr => pr.1.eval x == pr.2)) := by
    intro cp hcp
    have hcp_b := h0.2.1 cp hcp
    simp only [List.length_nil, Nat.zero_add] at hcp_b
    let lits : List (AC0Circ (n + r)) :=
      cp.1.map (fun pr : Fin r × Bool =>
        ({ gates := [], output := WireRef.input ⟨n + pr.1.1, by omega⟩ pr.2 } : AC0Circ (n + r))) ++
      cp.2.map (fun pr : AC0Circ n × Bool =>
        let C' := pr.1.mapInput (fun i : Fin n => ⟨i.1, by omega⟩)
        if pr.2 then C' else C'.negate)
    have hwf_lits : ∀ C ∈ lits, C.WellFormed ∧ C.depth ≤ d ∧ C.size ≤ S + 1 := by
      intro C hC
      rcases List.mem_append.mp hC with h | h
      · obtain ⟨pr, _, rfl⟩ := List.mem_map.mp h
        exact ⟨⟨rfl, fun ⟨_, hi⟩ => absurd hi (Nat.not_lt_zero _)⟩,
          by simp [AC0Circ.depth, gateDepths, gateDepthsFrom], by simp [AC0Circ.size]⟩
      · obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp h
        have hpr_s := hcp_b.2 pr hpr
        cases pr.2 with
        | true =>
            simp only [↓reduceIte]
            exact ⟨AC0Circ.mapInput_wellFormed _ hpr_s.1,
              by simpa using hpr_s.2.1, by simpa using le_trans hpr_s.2.2 (Nat.le_succ S)⟩
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact ⟨AC0Circ.negate_wellFormed (AC0Circ.mapInput_wellFormed _ hpr_s.1),
              by simpa using hpr_s.2.1, by simpa using le_trans hpr_s.2.2 (Nat.le_succ S)⟩
    have hsum_lits : (lits.map AC0Circ.size).sum ≤ t.height * (S + 1) := by
      have hgen : ∀ (l : List (AC0Circ (n + r))), (∀ C ∈ l, C.size ≤ S + 1) →
          (l.map AC0Circ.size).sum ≤ l.length * (S + 1) := by
        intro l hl; induction l with
        | nil => simp
        | cons C Cs ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
            have := hl C List.mem_cons_self
            have := ih fun D hD => hl D (List.mem_cons_of_mem _ hD)
            omega
      have hl_len : lits.length ≤ t.height := by
        simp only [lits, List.length_append, List.length_map]; omega
      exact le_trans (hgen lits fun C hC => (hwf_lits C hC).2.2) (Nat.mul_le_mul_right _ hl_len)
    refine ⟨andMany_wellFormed fun C hC => (hwf_lits C hC).1,
      andMany_depth_le (fun C hC => (hwf_lits C hC).1) d (fun C hC => (hwf_lits C hC).2.1),
      by dsimp only [rqtreeLeafConj]; rw [andMany_size fun C hC => (hwf_lits C hC).1]; omega,
      fun x ρ => ?_⟩
    dsimp only [rqtreeLeafConj]
    rw [andMany_eval (fun C hC => (hwf_lits C hC).1), List.all_append, List.all_map, List.all_map]
    congr 1
    · have hc1 : ∀ (l : List (Fin r × Bool)),
          (l.all ((fun C => AC0Circ.eval C (appendVec x ρ)) ∘
            fun pr : Fin r × Bool =>
              { gates := [], output := WireRef.input ⟨n + pr.1.1, by omega⟩ pr.2 })) =
          l.all (fun pr => ρ pr.1 == pr.2) := by
        intro l; induction l with
        | nil => rfl
        | cons pr rs ih =>
            simp only [List.all_cons]
            refine congrArg₂ (· && ·) ?_ ih
            dsimp only [Function.comp_def, AC0Circ.eval, WireRef.eval]
            rw [appendVec_right]; cases pr.2 <;> cases ρ pr.1 <;> simp
      exact hc1 cp.1
    · have hq1 : ∀ (l : List (AC0Circ n × Bool)),
          (l.all ((fun C => AC0Circ.eval C (appendVec x ρ)) ∘ fun pr =>
            let C' := pr.1.mapInput (fun i : Fin n => ⟨i.1, by omega⟩)
            if pr.2 then C' else C'.negate)) =
          l.all (fun pr => pr.1.eval x == pr.2) := by
        intro l; induction l with
        | nil => rfl
        | cons pr rs ih =>
            simp only [List.all_cons]
            refine congrArg₂ (· && ·) ?_ ih
            dsimp only [Function.comp_def]
            have hmp : (pr.1.mapInput (fun i : Fin n => ⟨i.1, by omega⟩)).eval (appendVec x ρ) =
                pr.1.eval x := by
              rw [AC0Circ.mapInput_eval]
              congr 1; funext i; exact appendVec_left x ρ i
            cases pr.2
            · simp only [Bool.false_eq_true, ↓reduceIte, AC0Circ.negate_eval, hmp]
              cases pr.1.eval x <;> simp
            · simp only [↓reduceIte, hmp]; cases pr.1.eval x <;> simp
      exact hq1 cp.2
  refine ⟨orMany_wellFormed fun C hC => ?_, orMany_depth_le (fun C hC => ?_) (d + 1) fun C hC => ?_,
    ?_, fun x => ?_⟩
  · obtain ⟨cp, hcp, rfl⟩ := List.mem_map.mp hC; exact (hconj_spec cp hcp).1
  · obtain ⟨cp, hcp, rfl⟩ := List.mem_map.mp hC; exact (hconj_spec cp hcp).1
  · obtain ⟨cp, hcp, rfl⟩ := List.mem_map.mp hC; exact (hconj_spec cp hcp).2.1
  · rw [rqtreeToProbAC0, orMany_size fun C hC => by
      obtain ⟨cp, hcp, rfl⟩ := List.mem_map.mp hC; exact (hconj_spec cp hcp).1]
    have hsum : (((coinLeafPaths 0 [] [] t).map (rqtreeLeafConj n r)).map AC0Circ.size).sum ≤
        2 ^ t.height * (1 + t.height * (S + 1)) := by
      have hgen : ∀ l : List (List (Fin r × Bool) × List (AC0Circ n × Bool)),
          (∀ cp ∈ l, cp ∈ coinLeafPaths 0 [] [] t) →
          ((l.map (rqtreeLeafConj n r)).map AC0Circ.size).sum ≤
            l.length * (1 + t.height * (S + 1)) := by
        intro l hl; induction l with
        | nil => simp
        | cons cp rs ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
            have := (hconj_spec cp (hl cp List.mem_cons_self)).2.2.1
            have := ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
            omega
      exact le_trans (hgen _ fun _ h => h) (Nat.mul_le_mul_right _ h0.1)
    omega
  · rw [← evalCoinRQTree_accProb (r := r) 0 t (by omega) x]
    dsimp only [accProb]
    apply congrArg (fun S : Finset (Fin r → Bool) => (S.card : ℚ) / (2 ^ r : ℚ))
    ext ρ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp only [rqtreeToProbAC0]
    rw [orMany_eval fun C hC => by
      obtain ⟨cp, hcp, rfl⟩ := List.mem_map.mp hC; exact (hconj_spec cp hcp).1]
    rw [List.any_map]
    have hcongr : (coinLeafPaths 0 [] [] t).any
        ((fun C : AC0Circ (n + r) => C.eval (appendVec x ρ)) ∘ rqtreeLeafConj n r) =
        (coinLeafPaths 0 [] [] t).any (fun cp =>
          cp.1.all (fun pr => ρ pr.1 == pr.2) && cp.2.all (fun pr => pr.1.eval x == pr.2)) := by
      clear h0 haux
      have hrec : ∀ l : List (List (Fin r × Bool) × List (AC0Circ n × Bool)),
          (∀ cp ∈ l, (rqtreeLeafConj n r cp).eval (appendVec x ρ) =
            (cp.1.all (fun pr => ρ pr.1 == pr.2) && cp.2.all (fun pr => pr.1.eval x == pr.2))) →
          l.any ((fun C : AC0Circ (n + r) => C.eval (appendVec x ρ)) ∘ rqtreeLeafConj n r) =
            l.any (fun cp =>
              cp.1.all (fun pr => ρ pr.1 == pr.2) && cp.2.all (fun pr => pr.1.eval x == pr.2)) := by
        intro l hl; induction l with
        | nil => rfl
        | cons cp rs ih =>
            rw [List.any_cons, List.any_cons]
            dsimp only [Function.comp_def] at ih ⊢
            rw [hl cp List.mem_cons_self, ih fun q hq => hl q (List.mem_cons_of_mem _ hq)]
      exact hrec (coinLeafPaths 0 [] [] t) fun cp hcp => (hconj_spec cp hcp).2.2.2 x ρ
    rw [hcongr, h0.2.2 x ρ]
    simp

/-- **`Theorem 8.5` (`RDT_{O(log n)}(mon-AC⁰) ⊆ AC⁰`):**
Any language `L` decided with two-sided error `≤ 1/3` by a family of `O(log n)`-height
randomized monotone `AC⁰` query trees lies in `InBPPAC0 L`, and hence collapses to `InAC0 L`
by `ABO84RandomizedAC0CollapseTheorem.abo84_inBPPAC0_eq_inAC0`. -/
theorem ajs23_thm8_5 (L : Word → Bool)
    (hrmdt : ∃ (c b d A k : Nat) (t : ∀ n : Nat, RQTree (AC0Circ n)),
      (∀ n, (t n).height ≤ c * Nat.clog 2 (n + 2) + b) ∧
      (∀ n, (t n).AllQueries fun C =>
        C.WellFormed ∧ (∀ x y : Assignment n, leVec x y = true → C.eval x = true → C.eval y = true) ∧
        C.depth ≤ d ∧ C.size ≤ A * (n + 2) ^ k) ∧
      (∀ n, ((t n).toRMDT (fun C (x : Assignment n) => C.eval x)).Computes
        (fun x => L (HardnessVsRandomnessNW.finVecToWord x)))) :
    InAC0 L := by
  obtain ⟨c, b, d, A, k, t, hh, hq, hcomp⟩ := hrmdt
  refine (abo84_inBPPAC0_eq_inAC0 L).mp ?_
  let r : Nat → Nat := fun n => c * Nat.clog 2 (n + 2) + b
  let B := 2 ^ (c + b)
  let C_sz := B * (1 + B * (A + 1)) + 1
  have hqSub : ∀ n, (t n).AllQueries fun C => C.WellFormed ∧ C.depth ≤ d ∧ C.size ≤ A * (n + 2) ^ k :=
    fun n => (hq n).mono fun _ hC => ⟨hC.1, hC.2.2.1, hC.2.2.2⟩
  refine ⟨d + 2, C_sz, 2 * c + k, r, fun n => rqtreeToProbAC0 n (r n) (t n),
    fun n => (rqtreeToProbAC0_spec (d := d) (S := A * (n + 2) ^ k) (t n) (hh n) (hqSub n)).1,
    fun n => (rqtreeToProbAC0_spec (d := d) (S := A * (n + 2) ^ k) (t n) (hh n) (hqSub n)).2.1,
    fun n => ?_, fun n x => ?_⟩
  · have hs := (rqtreeToProbAC0_spec (d := d) (S := A * (n + 2) ^ k) (t n) (hh n) (hqSub n)).2.2.1
    have hpow : 2 ^ (t n).height ≤ B * (n + 2) ^ c :=
      le_trans (Nat.pow_le_pow_right (by omega) (hh n)) (two_pow_linear_clog_le c b n)
    have ht_le : (t n).height ≤ B * (n + 2) ^ c :=
      le_trans (nat_le_two_pow _) hpow
    have hk_pos : 1 ≤ (n + 2) ^ k := Nat.pow_pos (by omega)
    have hmul : (t n).height * (A * (n + 2) ^ k + 1) ≤ B * (A + 1) * (n + 2) ^ (c + k) := by
      have h1 : A * (n + 2) ^ k + 1 ≤ (A + 1) * (n + 2) ^ k := by
        rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add_left hk_pos _
      calc (t n).height * (A * (n + 2) ^ k + 1)
          ≤ (B * (n + 2) ^ c) * ((A + 1) * (n + 2) ^ k) := Nat.mul_le_mul ht_le h1
        _ = B * (A + 1) * ((n + 2) ^ c * (n + 2) ^ k) := by ring
        _ = B * (A + 1) * (n + 2) ^ (c + k) := by rw [← Nat.pow_add]
    have hck_pos : 1 ≤ (n + 2) ^ (c + k) := Nat.pow_pos (by omega)
    have hbr : 1 + (t n).height * (A * (n + 2) ^ k + 1) ≤ (1 + B * (A + 1)) * (n + 2) ^ (c + k) := by
      rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add hck_pos hmul
    have hmain : 2 ^ (t n).height * (1 + (t n).height * (A * (n + 2) ^ k + 1)) ≤
        B * (1 + B * (A + 1)) * (n + 2) ^ (2 * c + k) := by
      calc 2 ^ (t n).height * (1 + (t n).height * (A * (n + 2) ^ k + 1))
          ≤ (B * (n + 2) ^ c) * ((1 + B * (A + 1)) * (n + 2) ^ (c + k)) := Nat.mul_le_mul hpow hbr
        _ = B * (1 + B * (A + 1)) * ((n + 2) ^ c * (n + 2) ^ (c + k)) := by ring
        _ = B * (1 + B * (A + 1)) * (n + 2) ^ (2 * c + k) := by
            rw [← Nat.pow_add, show c + (c + k) = 2 * c + k by omega]
    have h2ck_pos : 1 ≤ (n + 2) ^ (2 * c + k) := Nat.pow_pos (by omega)
    calc (rqtreeToProbAC0 n (r n) (t n)).size
        ≤ 1 + 2 ^ (t n).height * (1 + (t n).height * (A * (n + 2) ^ k + 1)) := hs
      _ ≤ 1 + B * (1 + B * (A + 1)) * (n + 2) ^ (2 * c + k) := Nat.add_le_add_left hmain 1
      _ ≤ C_sz * (n + 2) ^ (2 * c + k) := by
          rw [show C_sz = B * (1 + B * (A + 1)) + 1 from rfl, Nat.add_mul, Nat.one_mul, Nat.add_comm]
          exact Nat.add_le_add_left h2ck_pos _
  · have hacc := (rqtreeToProbAC0_spec (d := d) (S := A * (n + 2) ^ k) (t n) (hh n) (hqSub n)).2.2.2 x
    have hc := hcomp n x
    rw [hacc]
    by_cases hfx : L (HardnessVsRandomnessNW.finVecToWord x) = true
    · simp only [hfx, ↓reduceIte] at hc
      exact ⟨fun _ => hc, (fun h => by dsimp only at h; rw [hfx] at h; cases h)⟩
    · have hff : L (HardnessVsRandomnessNW.finVecToWord x) = false := Bool.eq_false_iff.mpr hfx
      simp only [hff, Bool.false_eq_true, ↓reduceIte] at hc
      exact ⟨(fun h => by dsimp only at h; rw [hff] at h; cases h), fun _ => hc⟩

end RandomizedMonotoneDecisionTrees

end PNP.AJS23RestrictedQueryCircuitsCore
