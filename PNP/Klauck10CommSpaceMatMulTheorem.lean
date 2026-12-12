/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Tactic
import PNP.Klauck10SmoothRectDualSDPTCore
import PNP.CommunicationComplexityClassesCore
import PNP.BFS86CommClassSeparationsTheorem
import PNP.KLMY21ANDLogRankAndLiftingTheorem

/-!
# Optimal Matrix-Product Communication-Space Tradeoffs & `UAM` vs `AM` Separations (`Klauck10` §§2.2, 4.1, 5)

Formalizes clocked `Type 0` two-party communicating circuits (`§2.2`), the uniform-state-guess
circuit-slicing compilation lemma (`2^{-(S + 1)}`), optimal communication-space tradeoffs
`CS = Ω(N^2)` for Boolean Matrix-Vector Product (`Theorem 8`) and `CS = Ω(N^3)` for Boolean Matrix
Multiplication (`Theorem 9` with `⌊N / 2⌋` slice truncation) alongside matching `S = 1` streaming
upper-bound circuits, plus the rescoped `§5` `UAM(SEARCH_1^{(n)}) = Ω(n)` (`∀ ε < 1 / 4`) vs
`AM^{cc} = O(log n)` separation and `T_{2, 2h}` ambiguity `1 → 2` Merlin binary-search refutation
for Hartmut Klauck, *"A Strong Direct Product Theorem for Disjointness"*, *STOC 2010*
(`https://doi.org/10.1145/1806689.1806702` / `https://doi.org/10.48550/arXiv.0908.2940`).
-/

set_option autoImplicit false

namespace PNP.Klauck10CommSpaceMatMulTheorem

open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.DeterministicQueryLiftingCore (DetCommProtocol MonoRect)
open PNP.RandomizedQueryAndCommCore (FinDist RandCommProtocol detCommLeafRects
  detCommLeafRects_length)
open PNP.CommunicationComplexityClassesCore (HasAMCost countFin InNPcc InMAcc InAMcc InBPPcc
  npcc_subset_macc macc_subset_amcc)
open PNP.BFS86ProjectionReductionsAndCompleteCore (stdIntersectFamily bfs86_intersect_np_complete)
open PNP.BFS86CommClassSeparationsTheorem (stdIntersectFamily_not_in_bppcc
  bfs86_complete_separation_landscape)
open PNP.Klauck10IntersectionSamplingCore
open PNP.Klauck10SmoothRectDualSDPTCore

/-! ## Section 1: Clocked `Type 0` Communicating Circuits & Uniform-State-Guess Slicing (`§2.2`) -/

/-- Single clocked gate step of a two-party communicating circuit (`Klauck10` §2.2) with `sA` bits
of Alice storage, `sB` bits of Bob storage, and predetermined streaming output coordinates `Out`:
- `localStep`: zero-communication local memory transition by Alice and Bob;
- `aliceCross`: 1 wire crossing from Alice to Bob, updating both local memories and emitting
  predetermined agreed output coordinates `emits : List Out`;
- `bobCross`: 1 wire crossing from Bob to Alice, updating both local memories and emitting
  predetermined agreed output coordinates `emits : List Out`. -/
inductive CommCircuitStep (X Y Out : Type) (sA sB : ℕ) : Type where
  | localStep (nextA : X → Assignment sA → Assignment sA)
      (nextB : Y → Assignment sB → Assignment sB)
  | aliceCross (msg : X → Assignment sA → Bool)
      (nextA : X → Assignment sA → Assignment sA)
      (nextB : Y → Assignment sB → Bool → Assignment sB)
      (emits : List Out)
  | bobCross (msg : Y → Assignment sB → Bool)
      (nextB : Y → Assignment sB → Assignment sB)
      (nextA : X → Assignment sA → Bool → Assignment sA)
      (emits : List Out)

/-- Whether a communicating-circuit step sends a bit across the Alice/Bob partition. -/
def CommCircuitStep.isCross {X Y Out : Type} {sA sB : ℕ} :
    CommCircuitStep X Y Out sA sB → Bool
  | .localStep _ _ => false
  | .aliceCross _ _ _ _ => true
  | .bobCross _ _ _ _ => true

/-- Predetermined output coordinates emitted at a communicating-circuit step. -/
def CommCircuitStep.emits {X Y Out : Type} {sA sB : ℕ} :
    CommCircuitStep X Y Out sA sB → List Out
  | .localStep _ _ => []
  | .aliceCross _ _ _ es => es
  | .bobCross _ _ _ es => es

/-- Execute a list of `CommCircuitStep`s from initial memories `(stA, stB)` and output accumulator
`accOut`. -/
def runCircuitSteps {X Y Out : Type} [DecidableEq Out] {sA sB : ℕ} :
    List (CommCircuitStep X Y Out sA sB) → X → Y →
    Assignment sA → Assignment sB → (Out → Bool) →
    Assignment sA × Assignment sB × (Out → Bool)
  | [], _, _, stA, stB, acc => (stA, stB, acc)
  | .localStep nA nB :: rest, x, y, stA, stB, acc =>
      runCircuitSteps rest x y (nA x stA) (nB y stB) acc
  | .aliceCross msg nA nB es :: rest, x, y, stA, stB, acc =>
      let b := msg x stA
      runCircuitSteps rest x y (nA x stA) (nB y stB b) (fun o => if o ∈ es then b else acc o)
  | .bobCross msg nB nA es :: rest, x, y, stA, stB, acc =>
      let b := msg y stB
      runCircuitSteps rest x y (nA x stA b) (nB y stB) (fun o => if o ∈ es then b else acc o)

private theorem runCircuitSteps_append {X Y Out : Type} [DecidableEq Out] {sA sB : ℕ}
    (L₁ L₂ : List (CommCircuitStep X Y Out sA sB)) (x : X) (y : Y)
    (stA : Assignment sA) (stB : Assignment sB) (acc : Out → Bool) :
    runCircuitSteps (L₁ ++ L₂) x y stA stB acc =
      let r := runCircuitSteps L₁ x y stA stB acc
      runCircuitSteps L₂ x y r.1 r.2.1 r.2.2 := by
  induction L₁ generalizing stA stB acc with
  | nil => rfl
  | cons st rest ih => cases st <;> exact ih _ _ _

private theorem runCircuitSteps_not_emitted {X Y Out : Type} [DecidableEq Out] {sA sB : ℕ}
    (L : List (CommCircuitStep X Y Out sA sB)) (x : X) (y : Y)
    (stA : Assignment sA) (stB : Assignment sB) (acc : Out → Bool) {o : Out}
    (ho : o ∉ L.flatMap CommCircuitStep.emits) :
    (runCircuitSteps L x y stA stB acc).2.2 o = acc o := by
  induction L generalizing stA stB acc with
  | nil => rfl
  | cons st rest ih =>
      rw [List.flatMap_cons, List.mem_append, not_or] at ho
      cases st with
      | localStep nA nB => exact ih _ _ _ ho.2
      | aliceCross msg nA nB es =>
          dsimp only [CommCircuitStep.emits] at ho
          dsimp only [runCircuitSteps]; rw [ih _ _ _ ho.2]; simp [ho.1]
      | bobCross msg nB nA es =>
          dsimp only [CommCircuitStep.emits] at ho
          dsimp only [runCircuitSteps]; rw [ih _ _ _ ho.2]; simp [ho.1]

private theorem runCircuitSteps_emitted_indep {X Y Out : Type} [DecidableEq Out] {sA sB : ℕ}
    (L : List (CommCircuitStep X Y Out sA sB)) (x : X) (y : Y)
    (stA : Assignment sA) (stB : Assignment sB) (acc₁ acc₂ : Out → Bool) {o : Out}
    (ho : o ∈ L.flatMap CommCircuitStep.emits) :
    (runCircuitSteps L x y stA stB acc₁).2.2 o = (runCircuitSteps L x y stA stB acc₂).2.2 o := by
  induction L generalizing stA stB acc₁ acc₂ with
  | nil => cases ho
  | cons st rest ih =>
      rw [List.flatMap_cons, List.mem_append] at ho
      by_cases hrest : o ∈ rest.flatMap CommCircuitStep.emits
      · cases st <;> exact ih _ _ _ _ hrest
      · have hst : o ∈ st.emits := ho.resolve_right hrest
        cases st with
        | localStep _ _ => cases hst
        | aliceCross msg nA nB es =>
            dsimp only [CommCircuitStep.emits] at hst; dsimp only [runCircuitSteps]
            rw [runCircuitSteps_not_emitted rest x y _ _ _ hrest,
              runCircuitSteps_not_emitted rest x y _ _ _ hrest]; simp [hst]
        | bobCross msg nB nA es =>
            dsimp only [CommCircuitStep.emits] at hst; dsimp only [runCircuitSteps]
            rw [runCircuitSteps_not_emitted rest x y _ _ _ hrest,
              runCircuitSteps_not_emitted rest x y _ _ _ hrest]; simp [hst]

/-- Compile any slice of `CommCircuitStep`s from state functions `(curA, curB)` and accumulator
`acc` into a `DetCommProtocol X Y (Out → Bool)` whose communication cost equals the exact number of
crossing wires in the slice. -/
def compileSliceDet {X Y Out : Type} [DecidableEq Out] {sA sB : ℕ} :
    List (CommCircuitStep X Y Out sA sB) →
    (X → Assignment sA) → (Y → Assignment sB) → (Out → Bool) →
    DetCommProtocol X Y (Out → Bool)
  | [], _, _, acc => .leaf acc
  | .localStep nA nB :: rest, curA, curB, acc =>
      compileSliceDet rest (fun x => nA x (curA x)) (fun y => nB y (curB y)) acc
  | .aliceCross msg nA nB es :: rest, curA, curB, acc =>
      .alice (fun x => msg x (curA x))
        (compileSliceDet rest (fun x => nA x (curA x)) (fun y => nB y (curB y) false)
          (fun o => if o ∈ es then false else acc o))
        (compileSliceDet rest (fun x => nA x (curA x)) (fun y => nB y (curB y) true)
          (fun o => if o ∈ es then true else acc o))
  | .bobCross msg nB nA es :: rest, curA, curB, acc =>
      .bob (fun y => msg y (curB y))
        (compileSliceDet rest (fun x => nA x (curA x) false) (fun y => nB y (curB y))
          (fun o => if o ∈ es then false else acc o))
        (compileSliceDet rest (fun x => nA x (curA x) true) (fun y => nB y (curB y))
          (fun o => if o ∈ es then true else acc o))

/-- `compileSliceDet` uses `(L.filter isCross).length` bits and matches `runCircuitSteps` exactly. -/
theorem compileSliceDet_spec {X Y Out : Type} [DecidableEq Out] {sA sB : ℕ}
    (L : List (CommCircuitStep X Y Out sA sB))
    (curA : X → Assignment sA) (curB : Y → Assignment sB) (acc : Out → Bool) :
    (compileSliceDet L curA curB acc).ccCost = (L.filter CommCircuitStep.isCross).length ∧
    ∀ x y, (compileSliceDet L curA curB acc).eval x y =
      (runCircuitSteps L x y (curA x) (curB y) acc).2.2 := by
  induction L generalizing curA curB acc with
  | nil => exact ⟨rfl, fun _ _ => rfl⟩
  | cons st rest ih =>
      cases st with
      | localStep nA nB =>
          simp only [compileSliceDet, List.filter_cons, CommCircuitStep.isCross,
            Bool.false_eq_true, ↓reduceIte, runCircuitSteps]
          exact ih _ _ _
      | aliceCross msg nA nB es =>
          simp only [compileSliceDet, DetCommProtocol.ccCost, List.filter_cons,
            CommCircuitStep.isCross, ↓reduceIte, List.length_cons, DetCommProtocol.eval,
            runCircuitSteps]
          have ihF := ih (fun x => nA x (curA x)) (fun y => nB y (curB y) false)
            (fun o => if o ∈ es then false else acc o)
          have ihT := ih (fun x => nA x (curA x)) (fun y => nB y (curB y) true)
            (fun o => if o ∈ es then true else acc o)
          refine ⟨by rw [ihF.1, ihT.1, Nat.max_self], fun x y => ?_⟩
          by_cases hm : msg x (curA x) = true
          · simp only [hm, ↓reduceIte]; exact ihT.2 x y
          · simp only [Bool.eq_false_iff.mpr hm, Bool.false_eq_true, ↓reduceIte]; exact ihF.2 x y
      | bobCross msg nB nA es =>
          simp only [compileSliceDet, DetCommProtocol.ccCost, List.filter_cons,
            CommCircuitStep.isCross, ↓reduceIte, List.length_cons, DetCommProtocol.eval,
            runCircuitSteps]
          have ihF := ih (fun x => nA x (curA x) false) (fun y => nB y (curB y))
            (fun o => if o ∈ es then false else acc o)
          have ihT := ih (fun x => nA x (curA x) true) (fun y => nB y (curB y))
            (fun o => if o ∈ es then true else acc o)
          refine ⟨by rw [ihF.1, ihT.1, Nat.max_self], fun x y => ?_⟩
          by_cases hm : msg y (curB y) = true
          · simp only [hm, ↓reduceIte]; exact ihT.2 x y
          · simp only [Bool.eq_false_iff.mpr hm, Bool.false_eq_true, ↓reduceIte]; exact ihF.2 x y

/-- A public-coin randomized communicating circuit (`Klauck10` §2.2) with total storage
`space = sA + sB`, crossing-wire count `comm`, public random seed distribution `coin`, and a
predetermined duplicate-free emission schedule covering every output in `Out`. -/
structure RandCommCircuit (X Y Out : Type) [Fintype Out] [DecidableEq Out] : Type 1 where
  -- Alice's local storage width in bits.
  sA : ℕ
  -- Bob's local storage width in bits.
  sB : ℕ
  -- Finite public random seed space (`Type 0`).
  Seed : Type
  -- Public-coin distribution over `Seed`.
  coin : FinDist Seed
  -- Fixed clocked circuit schedule reading `(Seed × X)` at Alice and `(Seed × Y)` at Bob.
  steps : List (CommCircuitStep (Seed × X) (Seed × Y) Out sA sB)
  -- Each output coordinate is emitted at a unique predetermined gate.
  emits_nodup : (steps.flatMap CommCircuitStep.emits).Nodup
  -- Every output coordinate in `Out` is emitted somewhere in the schedule.
  emits_complete : ∀ o : Out, o ∈ steps.flatMap CommCircuitStep.emits

/-- Total local storage `S = sA + sB` of a `RandCommCircuit`. -/
def RandCommCircuit.space {X Y Out : Type} [Fintype Out] [DecidableEq Out]
    (P : RandCommCircuit X Y Out) : ℕ := P.sA + P.sB

/-- Total communication `C` (number of crossing wires) of a `RandCommCircuit`. -/
def RandCommCircuit.comm {X Y Out : Type} [Fintype Out] [DecidableEq Out]
    (P : RandCommCircuit X Y Out) : ℕ := (P.steps.filter CommCircuitStep.isCross).length

/-- Output vector computed by `P` on seed `r` and inputs `(x, y)` from all-`false` initial state. -/
def RandCommCircuit.evalSeed {X Y Out : Type} [Fintype Out] [DecidableEq Out]
    (P : RandCommCircuit X Y Out) (r : P.Seed) (x : X) (y : Y) : Out → Bool :=
  (runCircuitSteps P.steps (r, x) (r, y) (fun _ => false) (fun _ => false) (fun _ => false)).2.2

/-- Worst-case joint error probability `Pr_r[evalSeed r x y ≠ F x y]` of `P` on `(x, y)`. -/
noncomputable def RandCommCircuit.errProb {X Y Out : Type} [Fintype Out] [DecidableEq Out]
    (P : RandCommCircuit X Y Out) (F : X → Y → Out → Bool) (x : X) (y : Y) : ℝ :=
  P.coin.expect fun r => @ite ℝ (P.evalSeed r x y = F x y) (Classical.propDecidable _) 0 1

/-- Every `RandCommCircuit` compiles into a full-output `RandCommProtocol` of cost `≤ P.comm` with
identical pointwise error probability (forgetting the `S`-bit space restriction). -/
def RandCommCircuit.toFullProtocol {X Y Out : Type} [Fintype Out] [DecidableEq Out]
    (P : RandCommCircuit X Y Out) : RandCommProtocol X Y (Out → Bool) :=
  P.coin.map fun r =>
    detCommPullback (fun x => (r, x)) (fun y => (r, y))
      (compileSliceDet P.steps (fun _ _ => false) (fun _ _ => false) (fun _ => false))

private theorem detCommPullback_cost_eval {X' Y' X Y α : Type} (fX : X' → X) (fY : Y' → Y)
    (π : DetCommProtocol X Y α) :
    (detCommPullback fX fY π).ccCost = π.ccCost ∧
    ∀ x' y', (detCommPullback fX fY π).eval x' y' = π.eval (fX x') (fY y') := by
  induction π with
  | leaf _ => exact ⟨rfl, fun _ _ => rfl⟩
  | alice f l r ihL ihR =>
      refine ⟨by simp [detCommPullback, DetCommProtocol.ccCost, ihL.1, ihR.1], fun x' y' => ?_⟩
      dsimp only [detCommPullback, DetCommProtocol.eval, Function.comp_apply]
      by_cases hf : f (fX x') = true <;> simp [hf, ihL.2, ihR.2]
  | bob g l r ihL ihR =>
      refine ⟨by simp [detCommPullback, DetCommProtocol.ccCost, ihL.1, ihR.1], fun x' y' => ?_⟩
      dsimp only [detCommPullback, DetCommProtocol.eval, Function.comp_apply]
      by_cases hg : g (fY y') = true <;> simp [hg, ihL.2, ihR.2]

/-- `P.toFullProtocol` has cost `≤ P.comm` and identical error probability `P.errProb`. -/
theorem RandCommCircuit.toFullProtocol_spec {X Y Out : Type} [Fintype Out] [DecidableEq Out]
    (P : RandCommCircuit X Y Out) (F : X → Y → Out → Bool) :
    P.toFullProtocol.cost ≤ P.comm ∧
    ∀ x y, P.toFullProtocol.fnErrProb F x y = P.errProb F x y := by
  refine ⟨RandCommProtocol.cost_le_of_all _ _ fun e he => ?_, fun x y => ?_⟩
  · obtain ⟨e₀, _, rfl⟩ := List.mem_map.mp he
    rw [(detCommPullback_cost_eval _ _ _).1, (compileSliceDet_spec P.steps _ _ _).1]; exact le_refl _
  · dsimp only [RandCommProtocol.fnErrProb, RandCommCircuit.errProb, RandCommCircuit.toFullProtocol]
    rw [FinDist.expect_map]
    refine congrArg List.sum (List.map_congr_left fun e _ => ?_)
    dsimp only [Function.comp_apply]
    have hev := (detCommPullback_cost_eval (fun x => (e.2, x)) (fun y => (e.2, y))
      (compileSliceDet P.steps (fun _ _ => false) (fun _ _ => false) (fun _ => false))).2 x y
    rw [hev, (compileSliceDet_spec P.steps _ _ _).2]; rfl

private noncomputable def uniformFinDist (α : Type) [Fintype α] [Nonempty α] : FinDist α where
  entries := (Finset.univ : Finset α).toList.map fun a => ((Fintype.card α : ℝ)⁻¹, a)
  nonneg := fun e he => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp he; exact inv_nonneg.mpr (Nat.cast_nonneg _)
  sum_one := by
    rw [List.map_map]
    have hrep : ∀ L : List α,
        (L.map (Prod.fst ∘ fun a : α => ((Fintype.card α : ℝ)⁻¹, a))) =
        List.replicate L.length (Fintype.card α : ℝ)⁻¹ := by
      intro L; induction L with
      | nil => rfl
      | cons _ _ ih => simp only [List.map_cons, Function.comp_apply, List.length_cons,
          List.replicate_succ, ih]
    rw [hrep, List.sum_replicate, nsmul_eq_mul, Finset.length_toList, Finset.card_univ]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

private theorem uniformFinDist_expect_ge_single {α : Type} [Fintype α] [Nonempty α]
    (g : α → ℝ) (hnn : ∀ a, 0 ≤ g a) (a₀ : α) :
    (Fintype.card α : ℝ)⁻¹ * g a₀ ≤ (uniformFinDist α).expect g := by
  dsimp only [uniformFinDist, FinDist.expect]
  rw [List.map_map]
  have hto : ((Finset.univ : Finset α).toList.map
      ((fun e : ℝ × α => e.1 * g e.2) ∘ fun a => ((Fintype.card α : ℝ)⁻¹, a))).sum =
      ∑ a : α, (Fintype.card α : ℝ)⁻¹ * g a := by
    dsimp only [Function.comp_def]; rw [← Finset.sum_map_toList]
  rw [hto]
  exact Finset.single_le_sum (fun a _ => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (hnn a))
    (Finset.mem_univ a₀)

/-- **Uniform-State-Guess Circuit-Slicing Compilation (`slice_circuit_to_randCommProtocol`,
`Klauck10` §4.1):**
If `P.steps = pre ++ slice ++ post` where `slice` has `≤ L` crossing wires, then replacing the
`S`-bit entry state `(stA, stB)` of `slice` by the uniform distribution over
`Assignment P.sA × Assignment P.sB` yields a `RandCommProtocol X Y (Out → Bool)` of communication
cost `≤ L` that agrees with `F x y` on every `o ∈ slice.flatMap emits` with probability at least
`(1 / 2 ^ P.space) * (1 - P.errProb F x y)`. -/
noncomputable def compileCircuitSlice {X Y Out : Type} [Fintype Out] [DecidableEq Out]
    (P : RandCommCircuit X Y Out)
    (slice : List (CommCircuitStep (P.Seed × X) (P.Seed × Y) Out P.sA P.sB)) :
    RandCommProtocol X Y (Out → Bool) :=
  (P.coin.prod (uniformFinDist (Assignment P.sA × Assignment P.sB))).map fun q =>
    detCommPullback (fun x => (q.1, x)) (fun y => (q.1, y))
      (compileSliceDet slice (fun _ => q.2.1) (fun _ => q.2.2) (fun _ => false))

/-- Cost `≤ L` and `(1 / 2 ^ P.space) * (1 - P.errProb F x y)` joint success bound on all outputs
emitted within `slice`. -/
theorem compileCircuitSlice_spec {X Y Out : Type} [Fintype Out] [DecidableEq Out]
    (P : RandCommCircuit X Y Out)
    {pre slice post : List (CommCircuitStep (P.Seed × X) (P.Seed × Y) Out P.sA P.sB)} {L : ℕ}
    (hdecomp : P.steps = pre ++ slice ++ post)
    (hcross : (slice.filter CommCircuitStep.isCross).length ≤ L)
    (F : X → Y → Out → Bool) :
    (compileCircuitSlice P slice).cost ≤ L ∧
    ∀ x y, (1 / (2 : ℝ) ^ P.space) * (1 - P.errProb F x y) ≤
      1 - (compileCircuitSlice P slice).relErrProb
        (fun x' y' out => ∀ o ∈ slice.flatMap CommCircuitStep.emits, out o = F x' y' o) x y := by
  refine ⟨RandCommProtocol.cost_le_of_all _ _ fun e he => ?_, fun x y => ?_⟩
  · obtain ⟨e₀, _, rfl⟩ := List.mem_map.mp he
    rw [(detCommPullback_cost_eval _ _ _).1, (compileSliceDet_spec slice _ _ _).1]
    exact hcross
  · have h1_sub : ∀ {α : Type} (D : FinDist α) (Q : α → Prop),
        1 - (D.expect fun a => @ite ℝ (Q a) (Classical.propDecidable (Q a)) 0 1) =
        D.expect fun a => @ite ℝ (Q a) (Classical.propDecidable (Q a)) 1 0 := by
      intro α D Q; dsimp only [FinDist.expect]
      have haux : ∀ M : List (ℝ × α), (M.map Prod.fst).sum -
          (M.map fun e => e.1 * @ite ℝ (Q e.2) (Classical.propDecidable (Q e.2)) 0 1).sum =
          (M.map fun e => e.1 * @ite ℝ (Q e.2) (Classical.propDecidable (Q e.2)) 1 0).sum := by
        intro M; induction M with
        | nil => simp
        | cons e rest ih =>
            simp only [List.map_cons, List.sum_cons, ← ih]
            by_cases h : Q e.2
            · simp [h]; ring
            · simp [h]
      rw [← haux D.entries, D.sum_one]
    dsimp only [RandCommCircuit.errProb, RandCommProtocol.relErrProb]
    rw [h1_sub P.coin, h1_sub (compileCircuitSlice P slice)]
    dsimp only [compileCircuitSlice]
    rw [FinDist.expect_map, FinDist.expect_prod]
    have hcard_st : (Fintype.card (Assignment P.sA × Assignment P.sB) : ℝ)⁻¹ =
        1 / (2 : ℝ) ^ P.space := by
      dsimp only [RandCommCircuit.space]
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, Fintype.card_fin, ← Nat.pow_add, Nat.cast_pow, Nat.cast_ofNat, one_div]
    have hnodup : (P.steps.flatMap CommCircuitStep.emits).Nodup := P.emits_nodup
    rw [hdecomp, List.flatMap_append, List.flatMap_append] at hnodup
    have hdisj_post : ∀ o ∈ slice.flatMap CommCircuitStep.emits,
        o ∉ post.flatMap CommCircuitStep.emits := by
      intro o ho hpost
      have hnd2 := (List.nodup_append.mp hnodup).2.2
      exact hnd2 o (List.mem_append_right _ ho) o hpost rfl
    have hconst_mul : ∀ c : ℝ, ∀ g : P.Seed → ℝ,
        c * P.coin.expect g = P.coin.expect (fun r => c * g r) := by
      intro c g; dsimp only [FinDist.expect]
      induction P.coin.entries with
      | nil => simp
      | cons e rest ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]; ring
    rw [hconst_mul]
    refine FinDist.expect_le_expect P.coin fun e _ => ?_
    dsimp only [Function.comp_apply]
    by_cases hr_ok : P.evalSeed e.2 x y = F x y
    · simp only [hr_ok, ↓reduceIte, mul_one]
      let rPre := runCircuitSteps pre (e.2, x) (e.2, y) (fun _ => false) (fun _ => false)
        (fun _ => false)
      rw [← hcard_st]
      have hhit := uniformFinDist_expect_ge_single
        (fun st : Assignment P.sA × Assignment P.sB =>
          @ite ℝ (∀ o ∈ slice.flatMap CommCircuitStep.emits,
            (detCommPullback (fun x' => (e.2, x')) (fun y' => (e.2, y'))
              (compileSliceDet slice (fun _ => st.1) (fun _ => st.2)
                (fun _ => false))).eval x y o = F x y o)
            (Classical.propDecidable _) 1 0)
        (fun _ => by split_ifs <;> norm_num) (rPre.1, rPre.2.1)
      have htrue : (∀ o ∈ slice.flatMap CommCircuitStep.emits,
          (detCommPullback (fun x' => (e.2, x')) (fun y' => (e.2, y'))
            (compileSliceDet slice (fun _ => rPre.1) (fun _ => rPre.2.1)
              (fun _ => false))).eval x y o = F x y o) := by
        intro o ho
        rw [(detCommPullback_cost_eval _ _ _).2, (compileSliceDet_spec slice _ _ _).2]
        rw [← hr_ok]; dsimp only [RandCommCircuit.evalSeed]
        have hstep_eq : runCircuitSteps P.steps (e.2, x) (e.2, y) (fun _ => false)
            (fun _ => false) (fun _ => false) =
            let rMid := runCircuitSteps slice (e.2, x) (e.2, y) rPre.1 rPre.2.1 rPre.2.2
            runCircuitSteps post (e.2, x) (e.2, y) rMid.1 rMid.2.1 rMid.2.2 := by
          rw [hdecomp, List.append_assoc, runCircuitSteps_append, runCircuitSteps_append]
        rw [hstep_eq]; dsimp only
        rw [runCircuitSteps_not_emitted post _ _ _ _ _ (hdisj_post o ho)]
        exact runCircuitSteps_emitted_indep slice _ _ _ _ _ _ ho
      dsimp only at hhit
      split_ifs at hhit
      rw [mul_one] at hhit; exact hhit
    · simp only [hr_ok, ↓reduceIte, mul_zero]
      have h0 := uniformFinDist_expect_ge_single
        (fun st : Assignment P.sA × Assignment P.sB =>
          @ite ℝ (∀ o ∈ slice.flatMap CommCircuitStep.emits,
            (detCommPullback (fun x' => (e.2, x')) (fun y' => (e.2, y'))
              (compileSliceDet slice (fun _ => st.1) (fun _ => st.2)
                (fun _ => false))).eval x y o = F x y o)
            (Classical.propDecidable _) 1 0)
        (fun _ => by split_ifs <;> norm_num) (fun _ => false, fun _ => false)
      exact le_trans (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (by split_ifs <;> norm_num)) h0

/-! ## Section 2: Greedy `L`-Wire Slicing & `[KLAUCK10-E4]` Truncation Arithmetic -/

private def takeUpToCross {Step : Type} (isCross : Step → Bool) :
    ℕ → List Step → List Step × List Step
  | _, [] => ([], [])
  | 0, s :: rest =>
      if isCross s then ([], s :: rest)
      else let p := takeUpToCross isCross 0 rest; (s :: p.1, p.2)
  | k + 1, s :: rest =>
      if isCross s then let p := takeUpToCross isCross k rest; (s :: p.1, p.2)
      else let p := takeUpToCross isCross (k + 1) rest; (s :: p.1, p.2)

private theorem takeUpToCross_props {Step : Type} (isCross : Step → Bool) :
    ∀ (k : ℕ) (L : List Step),
      let p := takeUpToCross isCross k L
      p.1 ++ p.2 = L ∧
      (p.1.filter isCross).length ≤ k ∧
      (p.2 ≠ [] → (p.1.filter isCross).length = k ∧ 1 ≤ (p.2.filter isCross).length)
  | _, [] => ⟨rfl, Nat.zero_le _, fun h => False.elim (h rfl)⟩
  | 0, s :: rest => by
      dsimp only [takeUpToCross]
      by_cases hs : isCross s = true
      · simp [hs]
      · have hsf := Bool.eq_false_iff.mpr hs
        simp only [hsf, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨h1, h2, h3⟩ := takeUpToCross_props isCross 0 rest
        refine ⟨by simp [h1], by simp [hsf, h2], fun hne => ?_⟩
        simp [hsf, h3 hne]
  | k + 1, s :: rest => by
      dsimp only [takeUpToCross]
      by_cases hs : isCross s = true
      · simp only [hs, ↓reduceIte]
        obtain ⟨h1, h2, h3⟩ := takeUpToCross_props isCross k rest
        refine ⟨by simp [h1], by simp [hs]; omega, fun hne => ?_⟩
        obtain ⟨heq, hpos⟩ := h3 hne
        exact ⟨by simp [hs, heq], hpos⟩
      · have hsf := Bool.eq_false_iff.mpr hs
        simp only [hsf, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨h1, h2, h3⟩ := takeUpToCross_props isCross (k + 1) rest
        refine ⟨by simp [h1], by simp [hsf, h2], fun hne => ?_⟩
        simp [hsf, h3 hne]

private def sliceByCrossAux {Step : Type} (isCross : Step → Bool) (L : ℕ) :
    ℕ → List Step → List (List Step)
  | 0, steps => [steps]
  | fuel + 1, steps =>
      let p := takeUpToCross isCross L steps
      if p.2 = [] then [p.1] else p.1 :: sliceByCrossAux isCross L fuel p.2

private theorem sliceByCrossAux_props {Step : Type} (isCross : Step → Bool) {L : ℕ} (hL : 1 ≤ L) :
    ∀ (fuel : ℕ) (steps : List Step), (steps.filter isCross).length ≤ fuel * L →
      let sls := sliceByCrossAux isCross L fuel steps
      sls.flatMap id = steps ∧
      (∀ sl ∈ sls, (sl.filter isCross).length ≤ L) ∧
      sls.length ≤ (steps.filter isCross).length / L + 1
  | 0, steps, hle => by
      simp only [Nat.zero_mul, Nat.le_zero] at hle
      dsimp only [sliceByCrossAux]
      refine ⟨by simp, fun sl hsl => ?_, by simp⟩
      simp only [List.mem_singleton] at hsl; subst hsl; omega
  | fuel + 1, steps, hle => by
      dsimp only [sliceByCrossAux]
      obtain ⟨happ, h1le, h2ne⟩ := takeUpToCross_props isCross L steps
      set p := takeUpToCross isCross L steps
      by_cases hnil : p.2 = []
      · simp only [hnil, ↓reduceIte]
        have hp1 : p.1 = steps := by rw [← happ, hnil, List.append_nil]
        refine ⟨by simp [hp1], fun sl hsl => ?_, by simp⟩
        simp only [List.mem_singleton] at hsl; subst hsl; exact h1le
      · simp only [hnil, ↓reduceIte]
        obtain ⟨hp1_eq, _⟩ := h2ne hnil
        have hcnt : (steps.filter isCross).length = L + (p.2.filter isCross).length := by
          rw [← happ, List.filter_append, List.length_append, hp1_eq]
        have hp2_fuel : (p.2.filter isCross).length ≤ fuel * L := by
          have : (fuel + 1) * L = fuel * L + L := by ring
          omega
        obtain ⟨ih_flat, ih_le, ih_len⟩ := sliceByCrossAux_props isCross hL fuel p.2 hp2_fuel
        refine ⟨by rw [List.flatMap_cons, id_eq, ih_flat, happ], fun sl hsl => ?_, ?_⟩
        · rcases List.mem_cons.mp hsl with rfl | hr
          · exact h1le
          · exact ih_le sl hr
        · simp only [List.length_cons]
          have hdiv : (L + (p.2.filter isCross).length) / L =
              1 + (p.2.filter isCross).length / L := by
            rw [Nat.add_comm L, Nat.add_div_right _ (by omega : 0 < L), Nat.add_comm]
          rw [hcnt, hdiv]; omega

private theorem mem_slices_decomp {Step : Type} :
    ∀ (sls : List (List Step)) (sl : List Step), sl ∈ sls →
      ∃ pre post : List Step, sls.flatMap id = pre ++ sl ++ post
  | [], _, h => by cases h
  | s :: rest, sl, h => by
      rcases List.mem_cons.mp h with rfl | hr
      · exact ⟨[], rest.flatMap id, by simp [List.flatMap_cons]⟩
      · obtain ⟨pre, post, heq⟩ := mem_slices_decomp rest sl hr
        exact ⟨s ++ pre, post, by simp only [List.flatMap_cons, id_eq, heq, List.append_assoc]⟩

/-- **Slice Truncation Rounding Guard (`two_mul_trunc_div_gt`):**
For every `2 ≤ N` and `1 ≤ k`, truncating `k` to `k' = min k (N / 2)` guarantees
`1 ≤ k' ≤ N / 2`, `2 ≤ N / k'`, and `N < 2 * (k' * (N / k'))` (resolving non-dividing `N / k` in
`Klauck10` `Theorems 8 & 9`). -/
theorem two_mul_trunc_div_gt {N k : ℕ} (hN : 2 ≤ N) (hk : 1 ≤ k) :
    let k' := min k (N / 2)
    1 ≤ k' ∧ k' ≤ N / 2 ∧ 2 ≤ N / k' ∧ N < 2 * (k' * (N / k')) := by
  dsimp only
  set k' := min k (N / 2)
  have hk'1 : 1 ≤ k' := le_min hk (by omega)
  have hk'hi : k' ≤ N / 2 := Nat.min_le_right k (N / 2)
  have hq2 : 2 ≤ N / k' := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hdiv : k' * (N / k') + N % k' = N := Nat.div_add_mod N k'
  have hmod : N % k' < k' := Nat.mod_lt N (by omega)
  have hk'_le_prod : k' ≤ k' * (N / k') := Nat.le_mul_of_pos_right k' (by omega)
  exact ⟨hk'1, hk'hi, hq2, by omega⟩

/-! ## Section 3: `Theorems 8 & 9` (`CS = Ω(N^2)` MatVec & `CS = Ω(N^3)` MatMul) -/

/-- Boolean Matrix-Vector Product `boolMatVecFn N A b i = ⋁_{j ∈ Fin N} (A_{i, j} ∧ b_j)`. -/
def boolMatVecFn (N : ℕ) (A : Fin N → Fin N → Bool) (b : Fin N → Bool) (i : Fin N) : Bool :=
  (List.finRange N).any fun j => A i j && b j

/-- Boolean Matrix Multiplication `boolMatMulFn N A B (i, c) = ⋁_{u ∈ Fin N} (A_{i, u} ∧ B_{u, c})`. -/
def boolMatMulFn (N : ℕ) (A B : Fin N → Fin N → Bool) (p : Fin N × Fin N) : Bool :=
  (List.finRange N).any fun u => A p.1 u && B u p.2

private theorem uncond_comm_lb_of_right_surj {X Y Out : Type} [Fintype Out] [DecidableEq Out]
    (F : X → Y → Out → Bool) (x₀ : X) (yOf : (Out → Bool) → Y)
    (hsurj : ∀ v : Out → Bool, F x₀ (yOf v) = v)
    (P : RandCommCircuit X Y Out) (herr : ∀ x y, P.errProb F x y ≤ 1 / 3) :
    Fintype.card Out ≤ P.comm := by
  obtain ⟨hcost, herrP⟩ := P.toFullProtocol_spec F
  let Q := P.toFullProtocol
  have hQ_succ : ∀ v : Out → Bool,
      (2 / 3 : ℝ) ≤ Q.expect fun π => if π.eval x₀ (yOf v) = v then (1 : ℝ) else 0 := by
    intro v
    have he : Q.fnErrProb F x₀ (yOf v) ≤ 1 / 3 := by rw [herrP]; exact herr _ _
    dsimp only [RandCommProtocol.fnErrProb, FinDist.expect] at he ⊢
    rw [hsurj v] at he
    have haux : ∀ L : List (ℝ × DetCommProtocol X Y (Out → Bool)),
        (L.map Prod.fst).sum -
          (L.map fun e => e.1 * @ite ℝ (e.2.eval x₀ (yOf v) = v) (Classical.propDecidable _) 0 1).sum =
        (L.map fun e => e.1 * if e.2.eval x₀ (yOf v) = v then (1 : ℝ) else 0).sum := by
      intro L; induction L with
      | nil => simp
      | cons e rest ih =>
          simp only [List.map_cons, List.sum_cons, ← ih]
          by_cases h : e.2.eval x₀ (yOf v) = v
          · simp [h]; ring
          · simp [h]
    have hsum := Q.sum_one; linarith [haux Q.entries]
  have hπ_cnt : ∀ e ∈ Q.entries,
      ∑ v : Out → Bool, (if e.2.eval x₀ (yOf v) = v then (1 : ℝ) else 0) ≤ (2 : ℝ) ^ P.comm := by
    intro e he
    have hsub : (Finset.univ.filter fun v : Out → Bool => e.2.eval x₀ (yOf v) = v) ⊆
        ((detCommLeafRects e.2).map MonoRect.val).toFinset := by
      intro v hv
      have heq := (Finset.mem_filter.mp hv).2
      obtain ⟨h1, h2⟩ := detCommLeafRects_partition_exact e.2 x₀ (yOf v)
      have hne : ((detCommLeafRects e.2).filter fun rc => rc.mem x₀ (yOf v)) ≠ [] := by
        intro hc; rw [hc] at h1; cases h1
      obtain ⟨rc, hrc⟩ := List.exists_mem_of_ne_nil _ hne
      obtain ⟨hm, hxy⟩ := List.mem_filter.mp hrc
      rw [List.mem_toFinset]; exact List.mem_map.mpr ⟨rc, hm, (h2 rc hm hxy).trans heq⟩
    have hlen : ((detCommLeafRects e.2).map MonoRect.val).length ≤ 2 ^ P.comm := by
      rw [List.length_map]
      exact Nat.le_trans (detCommLeafRects_length e.2).2
        (Nat.pow_le_pow_right (by decide) ((Q.ccCost_le_cost e he).trans hcost))
    have hcard := Nat.le_trans (Finset.card_le_card hsub)
      (Nat.le_trans (List.toFinset_card_le _) hlen)
    rw [Finset.sum_boole]; exact_mod_cast hcard
  have hswap : ∑ v : Out → Bool,
      Q.expect (fun π => if π.eval x₀ (yOf v) = v then (1 : ℝ) else 0) =
      Q.expect (fun π => ∑ v : Out → Bool, if π.eval x₀ (yOf v) = v then (1 : ℝ) else 0) := by
    dsimp only [FinDist.expect]; induction Q.entries with
    | nil => simp
    | cons e rest ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih,
        Finset.mul_sum]
  have hconst : Q.expect (fun _ => (2 : ℝ) ^ P.comm) = (2 : ℝ) ^ P.comm := by
    dsimp only [FinDist.expect]
    have haux : ∀ L : List (ℝ × DetCommProtocol X Y (Out → Bool)),
        (L.map fun e => e.1 * (2 : ℝ) ^ P.comm).sum = (L.map Prod.fst).sum * (2 : ℝ) ^ P.comm := by
      intro L; induction L with
      | nil => simp
      | cons e rest ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    rw [haux Q.entries, Q.sum_one, one_mul]
  have hcard_v : ((Finset.univ : Finset (Out → Bool)).card : ℝ) = (2 : ℝ) ^ Fintype.card Out := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool]; push_cast; rfl
  have hineq : (2 : ℝ) ^ Fintype.card Out * (2 / 3 : ℝ) ≤ (2 : ℝ) ^ P.comm := by
    calc (2 : ℝ) ^ Fintype.card Out * (2 / 3 : ℝ)
        = ∑ _v : Out → Bool, (2 / 3 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, hcard_v]
      _ ≤ ∑ v : Out → Bool, Q.expect (fun π => if π.eval x₀ (yOf v) = v then 1 else 0) :=
          Finset.sum_le_sum fun v _ => hQ_succ v
      _ = Q.expect (fun π => ∑ v : Out → Bool, if π.eval x₀ (yOf v) = v then 1 else 0) := hswap
      _ ≤ Q.expect (fun _ => (2 : ℝ) ^ P.comm) := FinDist.expect_le_expect Q hπ_cnt
      _ = (2 : ℝ) ^ P.comm := hconst
  by_contra hlt
  have hle : P.comm + 1 ≤ Fintype.card Out := by omega
  have hpow : (2 : ℝ) ^ (P.comm + 1) ≤ (2 : ℝ) ^ Fintype.card Out :=
    pow_le_pow_right₀ (by norm_num) hle
  rw [pow_succ] at hpow
  have hpos : (0 : ℝ) < (2 : ℝ) ^ P.comm := by positivity
  linarith

private theorem matmul_block_isolation_eq_ndisj {N k' n' : ℕ} (hkn : k' * n' ≤ N)
    (pairOf : Fin k' → Fin N × Fin N) (hpair_inj : Function.Injective pairOf)
    (x y : Fin k' → Assignment n') :
    let emb (r : Fin k') (j : Fin n') : Fin N := ⟨r.1 * n' + j.1, by nlinarith [r.2, j.2]⟩
    let matA : Fin N → Fin N → Bool := fun i u =>
      (List.finRange k').any fun r => decide ((pairOf r).1 = i) &&
        (List.finRange n').any fun j => decide (emb r j = u) && x r j
    let matB : Fin N → Fin N → Bool := fun u c =>
      (List.finRange k').any fun r => decide ((pairOf r).2 = c) &&
        (List.finRange n').any fun j => decide (emb r j = u) && y r j
    ∀ r₀ : Fin k', boolMatMulFn N matA matB (pairOf r₀) = ndisjFn n' (x r₀) (y r₀) := by
  intro emb matA matB r₀
  have hemb_inj : ∀ r₁ j₁ r₂ j₂, emb r₁ j₁ = emb r₂ j₂ → r₁ = r₂ ∧ j₁ = j₂ := by
    intro r₁ j₁ r₂ j₂ h
    have hn' : 0 < n' := Nat.pos_of_ne_zero fun h0 => by subst h0; exact Fin.elim0 j₁
    have hv : r₁.1 * n' + j₁.1 = r₂.1 * n' + j₂.1 := congrArg Fin.val h
    have hr : r₁.1 = r₂.1 := by
      have d1 : (r₁.1 * n' + j₁.1) / n' = r₁.1 := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn', Nat.div_eq_of_lt j₁.2, Nat.zero_add]
      have d2 : (r₂.1 * n' + j₂.1) / n' = r₂.1 := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn', Nat.div_eq_of_lt j₂.2, Nat.zero_add]
      rw [← d1, hv, d2]
    exact ⟨Fin.ext hr, Fin.ext (by rw [hr] at hv; omega)⟩
  by_cases hnd : ndisjFn n' (x r₀) (y r₀) = true
  · rw [hnd]
    obtain ⟨j₀, hxj₀, hyj₀⟩ := of_decide_eq_true hnd
    dsimp only [boolMatMulFn]
    refine List.any_eq_true.mpr ⟨emb r₀ j₀, List.mem_finRange _, Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩⟩
    · exact List.any_eq_true.mpr ⟨r₀, List.mem_finRange r₀, Bool.and_eq_true_iff.mpr ⟨by simp,
        List.any_eq_true.mpr ⟨j₀, List.mem_finRange j₀, by simp [hxj₀]⟩⟩⟩
    · exact List.any_eq_true.mpr ⟨r₀, List.mem_finRange r₀, Bool.and_eq_true_iff.mpr ⟨by simp,
        List.any_eq_true.mpr ⟨j₀, List.mem_finRange j₀, by simp [hyj₀]⟩⟩⟩
  · have hndf := Bool.eq_false_iff.mpr hnd; rw [hndf]
    refine Bool.eq_false_iff.mpr fun htrue => hnd ?_
    obtain ⟨u, _, huAB⟩ := List.any_eq_true.mp htrue
    obtain ⟨hAu, hBu⟩ := Bool.and_eq_true_iff.mp huAB
    obtain ⟨r₁, _, hr₁⟩ := List.any_eq_true.mp hAu
    obtain ⟨hrow₁, hj₁_any⟩ := Bool.and_eq_true_iff.mp hr₁
    obtain ⟨j₁, _, hj₁⟩ := List.any_eq_true.mp hj₁_any
    obtain ⟨hemb₁, hxj₁⟩ := Bool.and_eq_true_iff.mp hj₁
    obtain ⟨r₂, _, hr₂⟩ := List.any_eq_true.mp hBu
    obtain ⟨hcol₂, hj₂_any⟩ := Bool.and_eq_true_iff.mp hr₂
    obtain ⟨j₂, _, hj₂⟩ := List.any_eq_true.mp hj₂_any
    obtain ⟨hemb₂, hyj₂⟩ := Bool.and_eq_true_iff.mp hj₂
    have heq12 := hemb_inj r₁ j₁ r₂ j₂
      ((of_decide_eq_true hemb₁).trans (of_decide_eq_true hemb₂).symm)
    rcases heq12 with ⟨rfl, rfl⟩
    have hpair_eq : pairOf r₁ = pairOf r₀ :=
      Prod.ext (of_decide_eq_true hrow₁) (of_decide_eq_true hcol₂)
    rcases hpair_inj hpair_eq with rfl
    exact decide_eq_true ⟨j₁, hxj₁, hyj₂⟩

private def detCommMap {X Y α β : Type} (h : α → β) :
    DetCommProtocol X Y α → DetCommProtocol X Y β
  | .leaf a => .leaf (h a)
  | .alice f l r => .alice f (detCommMap h l) (detCommMap h r)
  | .bob g l r => .bob g (detCommMap h l) (detCommMap h r)

private theorem detCommMap_cost_eval {X Y α β : Type} (h : α → β) (π : DetCommProtocol X Y α) :
    (detCommMap h π).ccCost = π.ccCost ∧
    ∀ x y, (detCommMap h π).eval x y = h (π.eval x y) := by
  induction π with
  | leaf _ => exact ⟨rfl, fun _ _ => rfl⟩
  | alice f l r ihL ihR =>
      refine ⟨by simp [detCommMap, DetCommProtocol.ccCost, ihL.1, ihR.1], fun x y => ?_⟩
      dsimp only [detCommMap, DetCommProtocol.eval]
      by_cases hf : f x = true <;> simp [hf, ihL.2, ihR.2]
  | bob g l r ihL ihR =>
      refine ⟨by simp [detCommMap, DetCommProtocol.ccCost, ihL.1, ihR.1], fun x y => ?_⟩
      dsimp only [detCommMap, DetCommProtocol.eval]
      by_cases hg : g y = true <;> simp [hg, ihL.2, ihR.2]

private theorem comm_space_lb_of_ndisj_embed {X Y Out : Type} [Fintype Out] [DecidableEq Out]
    {N : ℕ} (hN1 : 1 ≤ N) (hM_ge_N : N ≤ Fintype.card Out)
    (F : X → Y → Out → Bool)
    (x₀ : X) (yOf : (Out → Bool) → Y) (hsurj : ∀ v : Out → Bool, F x₀ (yOf v) = v)
    (embedX : ∀ {k' n' : ℕ}, k' * n' ≤ N → (Fin k' → Out) → (Fin k' → Assignment n') → X)
    (embedY : ∀ {k' n' : ℕ}, k' * n' ≤ N → (Fin k' → Out) → (Fin k' → Assignment n') → Y)
    (hembed_spec : ∀ {k' n' : ℕ} (hkn : k' * n' ≤ N) (pair : Fin k' → Out),
      Function.Injective pair → ∀ (x y : Fin k' → Assignment n') (r : Fin k'),
      F (embedX hkn pair x) (embedY hkn pair y) (pair r) = ndisjFn n' (x r) (y r))
    (P : RandCommCircuit X Y Out) (hS1 : 1 ≤ P.space)
    (herr : ∀ x y, P.errProb F x y ≤ 1 / 3) :
    Fintype.card Out * N ≤ 2 ^ 58 * P.comm * P.space := by
  have hC_ge_M : Fintype.card Out ≤ P.comm := uncond_comm_lb_of_right_surj F x₀ yOf hsurj P herr
  by_cases hSN : N ≤ 2 ^ 41 * P.space
  · calc Fintype.card Out * N
        ≤ P.comm * (2 ^ 41 * P.space) := Nat.mul_le_mul hC_ge_M hSN
      _ = 2 ^ 41 * P.comm * P.space := by ring
      _ ≤ 2 ^ 58 * P.comm * P.space :=
          Nat.mul_le_mul_right P.space (Nat.mul_le_mul_right P.comm (by decide))
  · replace hSN : 2 ^ 41 * P.space < N := lt_of_not_ge hSN
    set L := N / 2 ^ 40 with hL_def
    have hL1 : 1 ≤ L := by omega
    have hslice_ub : ∀ {pre slice post :
        List (CommCircuitStep (P.Seed × X) (P.Seed × Y) Out P.sA P.sB)},
        P.steps = pre ++ slice ++ post →
        (slice.filter CommCircuitStep.isCross).length ≤ L →
        (slice.flatMap CommCircuitStep.emits).length ≤ 55296 * P.space := by
      intro pre slice post hdecomp hcross
      set J := slice.flatMap CommCircuitStep.emits
      have hJ_nd : J.Nodup := by
        have hnd := P.emits_nodup
        rw [hdecomp, List.flatMap_append, List.flatMap_append] at hnd
        exact (List.nodup_append.mp (List.nodup_append.mp hnd).1).2.1
      by_cases hJ0 : J.length = 0
      · omega
      · have hk_pos : 1 ≤ J.length := Nat.pos_of_ne_zero hJ0
        obtain ⟨hk'1, hk'hi, hq2, h2mul⟩ := two_mul_trunc_div_gt (by omega : 2 ≤ N) hk_pos
        set k' := min J.length (N / 2) with hk'_def
        set n' := N / k' with hn'_def
        have h2kn : N < 2 * (k' * n') := h2mul
        let J' := J.take k'
        have hJ'_len : J'.length = k' := List.length_take_of_le (Nat.min_le_left _ _)
        have hJ'_nd : J'.Nodup := (List.take_sublist k' J).nodup hJ_nd
        let pair : Fin k' → Out := fun r => J'[r.1]'(by rw [hJ'_len]; exact r.2)
        have hpair_inj : Function.Injective pair := fun r₁ r₂ heq =>
          Fin.ext ((List.Nodup.getElem_inj_iff hJ'_nd).mp heq)
        have hpair_mem : ∀ r : Fin k', pair r ∈ J := fun r =>
          List.mem_of_mem_take (List.getElem_mem _)
        have hkn : k' * n' ≤ N := Nat.mul_div_le N k'
        obtain ⟨hQ_cost, hQ_succ⟩ := compileCircuitSlice_spec P hdecomp hcross F
        let Q_nd : RandCommProtocol (Fin k' → Assignment n') (Fin k' → Assignment n')
            (Fin k' → Bool) :=
          (compileCircuitSlice P slice).map fun π =>
            detCommMap (fun out (r : Fin k') => out (pair r))
              (detCommPullback (embedX hkn pair) (embedY hkn pair) π)
        have hQnd_cost : Q_nd.cost ≤ (k' * n') / 2 ^ 39 := by
          have hL_kn : L ≤ (k' * n') / 2 ^ 39 := by
            rw [hL_def]; generalize k' * n' = kn at h2kn ⊢; omega
          refine (RandCommProtocol.cost_le_of_all Q_nd (compileCircuitSlice P slice).cost ?_).trans
            (hQ_cost.trans hL_kn)
          intro e he; obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
          rw [(detCommMap_cost_eval _ _).1, (detCommPullback_cost_eval _ _ _).1]
          exact (compileCircuitSlice P slice).ccCost_le_cost e₀ he₀
        have hQnd_err : ∀ x y : Fin k' → Assignment n',
            Q_nd.fnErrProb (ndisjKFn k' n') x y ≤ 1 - (1 / 2 : ℝ) ^ (P.space + 1) := by
          intro x y
          let Xx := embedX hkn pair x
          let Yy := embedY hkn pair y
          have hrel_le : Q_nd.fnErrProb (ndisjKFn k' n') x y ≤
              (compileCircuitSlice P slice).relErrProb
                (fun x' y' out => ∀ o ∈ J, out o = F x' y' o) Xx Yy := by
            dsimp only [RandCommProtocol.fnErrProb, RandCommProtocol.relErrProb, Q_nd]
            rw [FinDist.expect_map]
            refine FinDist.expect_le_expect _ fun e _ => ?_
            by_cases hok : ∀ o ∈ J, e.2.eval Xx Yy o = F Xx Yy o
            · have hev : (detCommMap (fun out (r : Fin k') => out (pair r))
                  (detCommPullback (embedX hkn pair) (embedY hkn pair) e.2)).eval x y =
                  ndisjKFn k' n' x y := by
                rw [(detCommMap_cost_eval _ _).2, (detCommPullback_cost_eval _ _ _).2]
                funext r; dsimp only [ndisjKFn]
                rw [hok (pair r) (hpair_mem r), hembed_spec hkn pair hpair_inj x y r]
              simp only [hev, ↓reduceIte]; split_ifs; norm_num
            · simp only [hok, ↓reduceIte]; split_ifs <;> norm_num
          have hslice_lo := hQ_succ Xx Yy
          have herr_xy := herr Xx Yy
          have hsp : (1 / 2 : ℝ) ^ (P.space + 1) ≤
              (1 / (2 : ℝ) ^ P.space) * (1 - P.errProb F Xx Yy) := by
            rw [pow_succ, one_div_pow]
            exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          linarith
        have hsdpt := thm_3_ndisj_rand_sdpt hk'1 (by omega : 1 ≤ n') (by positivity)
          Q_nd hQnd_cost hQnd_err
        rw [← pow_mul, mul_comm (P.space + 1)] at hsdpt
        have hk'_le : k' ≤ 27648 * (P.space + 1) := by
          by_contra hgt
          have hlt : (1 / 2 : ℝ) ^ k' < (1 / 2 : ℝ) ^ (27648 * (P.space + 1)) :=
            pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
          exact absurd hsdpt (not_le_of_gt hlt)
        have hk'_lt_half : k' < N / 2 := by omega
        have hJ_eq : J.length = k' := by rw [hk'_def] at hk'_lt_half ⊢; omega
        omega
    obtain ⟨hflat, hle_cross, hnum_sls⟩ :=
      sliceByCrossAux_props CommCircuitStep.isCross hL1 P.comm P.steps
        (by dsimp only [RandCommCircuit.comm]; exact Nat.le_mul_of_pos_right _ hL1)
    let sls := sliceByCrossAux CommCircuitStep.isCross L P.comm P.steps
    have htotal_emits : Fintype.card Out ≤ (P.steps.flatMap CommCircuitStep.emits).length := by
      have hsub : (Finset.univ : Finset Out) ⊆
          (P.steps.flatMap CommCircuitStep.emits).toFinset := fun o _ =>
        List.mem_toFinset.mpr (P.emits_complete o)
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_univ, List.toFinset_card_of_nodup P.emits_nodup] at hcard
      exact hcard
    have hflat_emits : (P.steps.flatMap CommCircuitStep.emits).length ≤
        sls.length * (55296 * P.space) := by
      have hper : ∀ sl ∈ sls, (sl.flatMap CommCircuitStep.emits).length ≤ 55296 * P.space := by
        intro sl hsl
        obtain ⟨pre, post, hdec⟩ := mem_slices_decomp sls sl hsl
        exact hslice_ub (hflat.symm.trans hdec) (hle_cross sl hsl)
      rw [← hflat]
      have haux : ∀ Q : List (List (CommCircuitStep (P.Seed × X) (P.Seed × Y) Out P.sA P.sB)),
          (∀ sl ∈ Q, (sl.flatMap CommCircuitStep.emits).length ≤ 55296 * P.space) →
          ((Q.flatMap id).flatMap CommCircuitStep.emits).length ≤
            Q.length * (55296 * P.space) := by
        intro Q; induction Q with
        | nil => intros; simp
        | cons s rest ih =>
            intro hq
            rw [List.flatMap_cons, id_eq, List.flatMap_append, List.length_append,
              List.length_cons, Nat.add_mul, Nat.one_mul]
            have h1 := hq s List.mem_cons_self
            have h2 := ih fun sl hsl => hq sl (List.mem_cons_of_mem s hsl)
            omega
      exact haux sls hper
    have hM_le : Fintype.card Out ≤ (P.comm / L + 1) * (55296 * P.space) :=
      htotal_emits.trans (hflat_emits.trans (Nat.mul_le_mul_right _ hnum_sls))
    have hCL1 : 1 ≤ P.comm / L := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hM_le2 : Fintype.card Out ≤ 2 * (P.comm / L) * (55296 * P.space) :=
      hM_le.trans (Nat.mul_le_mul_right _ (by omega))
    have hML : Fintype.card Out * L ≤ 2 ^ 17 * P.comm * P.space := by
      have hLC : L * (P.comm / L) ≤ P.comm := Nat.mul_div_le P.comm L
      calc Fintype.card Out * L
          ≤ (2 * (P.comm / L) * (55296 * P.space)) * L := Nat.mul_le_mul_right L hM_le2
        _ = 110592 * (L * (P.comm / L)) * P.space := by ring
        _ ≤ 2 ^ 17 * P.comm * P.space := by
            refine Nat.mul_le_mul_right P.space ?_
            calc 110592 * (L * (P.comm / L)) ≤ 110592 * P.comm := Nat.mul_le_mul_left _ hLC
              _ ≤ 2 ^ 17 * P.comm := Nat.mul_le_mul_right _ (by decide)
    have hN_le_241L : N ≤ 2 ^ 41 * L := by omega
    calc Fintype.card Out * N
        ≤ Fintype.card Out * (2 ^ 41 * L) := Nat.mul_le_mul_left _ hN_le_241L
      _ = 2 ^ 41 * (Fintype.card Out * L) := by ring
      _ ≤ 2 ^ 41 * (2 ^ 17 * P.comm * P.space) := Nat.mul_le_mul_left _ hML
      _ = 2 ^ 58 * P.comm * P.space := by ring

/-- **`Theorem 8` (Optimal Communication-Space Tradeoff for Boolean Matrix-Vector Product,
`Klauck10` §4.1):**
For every `N ≥ 1` and public-coin communicating circuit `P` with space `P.space ≥ 1` computing
`boolMatVecFn N` with worst-case error `≤ 1 / 3`, `N^2 ≤ 2^58 · P.comm · P.space`
(`C · S = Ω(N^2)`). -/
theorem thm_8_bool_matvec_comm_space_lb {N : ℕ} (hN1 : 1 ≤ N)
    (P : RandCommCircuit (Fin N → Fin N → Bool) (Fin N → Bool) (Fin N))
    (hS1 : 1 ≤ P.space)
    (herr : ∀ A b, P.errProb (boolMatVecFn N) A b ≤ 1 / 3) :
    N ^ 2 ≤ 2 ^ 58 * P.comm * P.space := by
  let idMat : Fin N → Fin N → Bool := fun i j => decide (i = j)
  have hsurj : ∀ v : Fin N → Bool, boolMatVecFn N idMat v = v := by
    intro v; funext i; dsimp only [boolMatVecFn, idMat]
    by_cases hvi : v i = true
    · rw [hvi]; exact List.any_eq_true.mpr ⟨i, List.mem_finRange i, by simp [hvi]⟩
    · have hvif := Bool.eq_false_iff.mpr hvi; rw [hvif]
      refine Bool.eq_false_iff.mpr fun htr => hvi ?_
      obtain ⟨j, _, hj⟩ := List.any_eq_true.mp htr
      obtain ⟨hij, hvj⟩ := Bool.and_eq_true_iff.mp hj
      rwa [of_decide_eq_true hij]
  let c₀ : Fin N := ⟨0, by omega⟩
  have hmain := comm_space_lb_of_ndisj_embed hN1 (by rw [Fintype.card_fin]) (boolMatVecFn N)
    idMat id hsurj
    (fun {k' n'} hkn pair x i u =>
      (List.finRange k').any fun r => decide (pair r = i) &&
        (List.finRange n').any fun j =>
          decide ((⟨r.1 * n' + j.1, by nlinarith [r.2, j.2]⟩ : Fin N) = u) && x r j)
    (fun {k' n'} hkn _ y u =>
      (List.finRange k').any fun r => decide (c₀ = c₀) &&
        (List.finRange n').any fun j =>
          decide ((⟨r.1 * n' + j.1, by nlinarith [r.2, j.2]⟩ : Fin N) = u) && y r j)
    (fun {k' n'} hkn pair hinj x y r₀ => by
      have hinj' : Function.Injective (fun r : Fin k' => (pair r, c₀)) := fun r₁ r₂ h =>
        hinj (congrArg Prod.fst h)
      exact matmul_block_isolation_eq_ndisj hkn (fun r => (pair r, c₀)) hinj' x y r₀)
    P hS1 herr
  rw [Fintype.card_fin, ← sq] at hmain
  exact hmain

/-- **`Theorem 9` (Optimal Communication-Space Tradeoff for Boolean Matrix Multiplication,
`Klauck10` §4.1):**
For every `N ≥ 1` and public-coin communicating circuit `P` with space `P.space ≥ 1` computing
`boolMatMulFn N` with worst-case error `≤ 1 / 3`, `N^3 ≤ 2^58 · P.comm · P.space`
(`C · S = Ω(N^3)`). -/
theorem thm_9_bool_matmul_comm_space_lb {N : ℕ} (hN1 : 1 ≤ N)
    (P : RandCommCircuit (Fin N → Fin N → Bool) (Fin N → Fin N → Bool) (Fin N × Fin N))
    (hS1 : 1 ≤ P.space)
    (herr : ∀ A B, P.errProb (boolMatMulFn N) A B ≤ 1 / 3) :
    N ^ 3 ≤ 2 ^ 58 * P.comm * P.space := by
  let idMat : Fin N → Fin N → Bool := fun i j => decide (i = j)
  have hsurj : ∀ v : Fin N × Fin N → Bool,
      boolMatMulFn N idMat (fun u c => v (u, c)) = v := by
    intro v; funext ⟨i, c⟩; dsimp only [boolMatMulFn, idMat]
    by_cases hvic : v (i, c) = true
    · rw [hvic]; exact List.any_eq_true.mpr ⟨i, List.mem_finRange i, by simp [hvic]⟩
    · have hf := Bool.eq_false_iff.mpr hvic; rw [hf]
      refine Bool.eq_false_iff.mpr fun htr => hvic ?_
      obtain ⟨u, _, hu⟩ := List.any_eq_true.mp htr
      obtain ⟨hiu, hvuc⟩ := Bool.and_eq_true_iff.mp hu
      rwa [of_decide_eq_true hiu]
  have hcard : Fintype.card (Fin N × Fin N) = N * N := by
    rw [Fintype.card_prod, Fintype.card_fin]
  have hmain := comm_space_lb_of_ndisj_embed hN1
    (by rw [hcard]; exact Nat.le_mul_of_pos_right N (by omega))
    (boolMatMulFn N) idMat (fun v u c => v (u, c)) hsurj
    (fun {k' n'} hkn pair x i u =>
      (List.finRange k').any fun r => decide ((pair r).1 = i) &&
        (List.finRange n').any fun j =>
          decide ((⟨r.1 * n' + j.1, by nlinarith [r.2, j.2]⟩ : Fin N) = u) && x r j)
    (fun {k' n'} hkn pair y u c =>
      (List.finRange k').any fun r => decide ((pair r).2 = c) &&
        (List.finRange n').any fun j =>
          decide ((⟨r.1 * n' + j.1, by nlinarith [r.2, j.2]⟩ : Fin N) = u) && y r j)
    (fun {k' n'} hkn pair hinj x y r₀ => matmul_block_isolation_eq_ndisj hkn pair hinj x y r₀)
    P hS1 herr
  have hcube : (N * N) * N = N ^ 3 := by ring
  rwa [hcard, hcube] at hmain

private def accumTermsSteps {X Y Out : Type} {N : ℕ}
    (aTerm : X → Out → Fin N → Bool) (bTerm : Y → Out → Fin N → Bool) (o : Out) :
    List (Fin N) → List (CommCircuitStep (Unit × X) (Unit × Y) Out 1 0)
  | [] => []
  | u :: us =>
      .bobCross (fun p _ => bTerm p.2 o u) (fun _ stB => stB)
        (fun p stA bit => fun _ => stA 0 || (aTerm p.2 o u && bit)) [] ::
        accumTermsSteps aTerm bTerm o us

private theorem accumTermsSteps_meta {X Y Out : Type} {N : ℕ}
    (aTerm : X → Out → Fin N → Bool) (bTerm : Y → Out → Fin N → Bool) (o : Out) :
    ∀ us : List (Fin N),
      (accumTermsSteps aTerm bTerm o us).flatMap CommCircuitStep.emits = [] ∧
      ((accumTermsSteps aTerm bTerm o us).filter CommCircuitStep.isCross).length = us.length
  | [] => ⟨rfl, rfl⟩
  | u :: us => by
      obtain ⟨he, hc⟩ := accumTermsSteps_meta aTerm bTerm o us
      exact ⟨by simp [accumTermsSteps, CommCircuitStep.emits, he],
        by simp only [accumTermsSteps, List.filter_cons, CommCircuitStep.isCross, ↓reduceIte,
          List.length_cons, hc]⟩

private theorem accumTermsSteps_run {X Y Out : Type} [DecidableEq Out] {N : ℕ}
    (aTerm : X → Out → Fin N → Bool) (bTerm : Y → Out → Fin N → Bool) (o : Out) :
    ∀ (us : List (Fin N)) (x : X) (y : Y) (stA : Assignment 1) (stB : Assignment 0)
      (acc : Out → Bool),
      runCircuitSteps (accumTermsSteps aTerm bTerm o us) ((), x) ((), y) stA stB acc =
        (fun _ => stA 0 || us.any (fun u => aTerm x o u && bTerm y o u), stB, acc)
  | [], _, _, stA, _, _ => by
      simp only [accumTermsSteps, runCircuitSteps, List.any_nil, Bool.or_false]
      exact Prod.ext (funext fun i => by rw [Subsingleton.elim i 0]) rfl
  | u :: us, x, y, stA, stB, acc => by
      have hr := accumTermsSteps_run aTerm bTerm o us x y
        (fun _ => stA 0 || (aTerm x o u && bTerm y o u)) stB acc
      dsimp only [accumTermsSteps, runCircuitSteps]
      have hacc : (fun o' => if o' ∈ ([] : List Out) then bTerm y o u else acc o') = acc := by
        funext o'; simp
      rw [hacc, hr]; simp [List.any_cons, Bool.or_assoc]

private def singleOutSteps {X Y Out : Type} (N : ℕ)
    (aTerm : X → Out → Fin N → Bool) (bTerm : Y → Out → Fin N → Bool) (o : Out) :
    List (CommCircuitStep (Unit × X) (Unit × Y) Out 1 0) :=
  .localStep (fun _ _ _ => false) (fun _ stB => stB) ::
    accumTermsSteps aTerm bTerm o (List.finRange N) ++
    [.aliceCross (fun _ stA => stA 0) (fun _ stA => stA) (fun _ stB _ => stB) [o]]

private theorem singleOutSteps_meta {X Y Out : Type} (N : ℕ)
    (aTerm : X → Out → Fin N → Bool) (bTerm : Y → Out → Fin N → Bool) (o : Out) :
    (singleOutSteps N aTerm bTerm o).flatMap CommCircuitStep.emits = [o] ∧
    ((singleOutSteps N aTerm bTerm o).filter CommCircuitStep.isCross).length = N + 1 := by
  obtain ⟨he, hc⟩ := accumTermsSteps_meta aTerm bTerm o (List.finRange N)
  exact ⟨by simp [singleOutSteps, CommCircuitStep.emits, he],
    by simp only [singleOutSteps, List.cons_append, List.filter_cons, List.filter_append,
      CommCircuitStep.isCross, Bool.false_eq_true, ↓reduceIte, List.filter_nil,
      List.length_append, List.length_cons, List.length_nil, hc, List.length_finRange]⟩

private theorem singleOutSteps_run {X Y Out : Type} [DecidableEq Out] (N : ℕ)
    (aTerm : X → Out → Fin N → Bool) (bTerm : Y → Out → Fin N → Bool) (o : Out)
    (x : X) (y : Y) (stA : Assignment 1) (stB : Assignment 0) (acc : Out → Bool) :
    (runCircuitSteps (singleOutSteps N aTerm bTerm o) ((), x) ((), y) stA stB acc).2.2 =
      fun o' => if o' = o then (List.finRange N).any (fun u => aTerm x o u && bTerm y o u)
        else acc o' := by
  have hr := accumTermsSteps_run aTerm bTerm o (List.finRange N) x y (fun _ => false) stB acc
  dsimp only [singleOutSteps]; rw [List.cons_append]; dsimp only [runCircuitSteps]
  rw [runCircuitSteps_append]; dsimp only; rw [hr]; dsimp only [runCircuitSteps]
  funext o'; simp

private theorem innerProdSpace1_exists {X Y Out : Type} [Fintype Out] [DecidableEq Out] (N : ℕ)
    (aTerm : X → Out → Fin N → Bool) (bTerm : Y → Out → Fin N → Bool) :
    ∃ P : RandCommCircuit X Y Out,
      P.space = 1 ∧
      P.comm = Fintype.card Out * (N + 1) ∧
      ∀ x y, P.errProb (fun x' y' o =>
        (List.finRange N).any fun u => aTerm x' o u && bTerm y' o u) x y = 0 := by
  let outs := (Finset.univ : Finset Out).toList
  have hout_emits : ∀ L : List Out,
      (L.flatMap (singleOutSteps N aTerm bTerm)).flatMap CommCircuitStep.emits = L := by
    intro L; induction L with
    | nil => rfl
    | cons o rest ih =>
        rw [List.flatMap_cons, List.flatMap_append, (singleOutSteps_meta N aTerm bTerm o).1, ih]
        rfl
  have hout_cross : ∀ L : List Out,
      ((L.flatMap (singleOutSteps N aTerm bTerm)).filter CommCircuitStep.isCross).length =
        L.length * (N + 1) := by
    intro L; induction L with
    | nil => simp
    | cons o rest ih =>
        rw [List.flatMap_cons, List.filter_append, List.length_append,
          (singleOutSteps_meta N aTerm bTerm o).2, ih, List.length_cons]
        ring
  have hout_run : ∀ (L : List Out), L.Nodup → ∀ (x : X) (y : Y) (stA : Assignment 1)
      (stB : Assignment 0) (acc : Out → Bool) (o : Out), o ∈ L →
      (runCircuitSteps (L.flatMap (singleOutSteps N aTerm bTerm)) ((), x) ((), y) stA stB acc).2.2 o
        = (List.finRange N).any fun u => aTerm x o u && bTerm y o u := by
    intro L; induction L with
    | nil => intro _ _ _ _ _ _ _ h; cases h
    | cons o₀ rest ih =>
        intro hnd x y stA stB acc o ho
        obtain ⟨hnot_in, hnd_rest⟩ := List.nodup_cons.mp hnd
        rw [List.flatMap_cons, runCircuitSteps_append]
        rcases List.mem_cons.mp ho with rfl | hrest
        · rw [runCircuitSteps_not_emitted _ _ _ _ _ _ (by rw [hout_emits]; exact hnot_in),
            singleOutSteps_run]; simp
        · exact ih hnd_rest x y _ _ _ o hrest
  let P : RandCommCircuit X Y Out :=
    { sA := 1, sB := 0, Seed := Unit, coin := FinDist.pure (),
      steps := outs.flatMap (singleOutSteps N aTerm bTerm),
      emits_nodup := by rw [hout_emits]; exact Finset.nodup_toList _,
      emits_complete := fun o => by rw [hout_emits]; exact Finset.mem_toList.mpr (Finset.mem_univ o) }
  refine ⟨P, rfl, ?_, fun x y => ?_⟩
  · dsimp only [RandCommCircuit.comm, P, outs]
    rw [hout_cross, Finset.length_toList, Finset.card_univ]
  · have heq : P.evalSeed () x y = fun o =>
        (List.finRange N).any fun u => aTerm x o u && bTerm y o u := by
      funext o; exact hout_run outs (Finset.nodup_toList _) x y _ _ _ o
        (Finset.mem_toList.mpr (Finset.mem_univ o))
    change (FinDist.pure ()).expect (fun r =>
      @ite ℝ (P.evalSeed r x y = _) (Classical.propDecidable _) 0 1) = 0
    rw [FinDist.expect_pure]
    split_ifs with h1
    · rfl
    · exact False.elim (h1 heq)

/-- **Matching `S = 1` Streaming Upper Bound for Boolean Matrix-Vector Product
(`bool_matvec_space1_ub`):**
`boolMatVecFn N` admits a zero-error (`errProb = 0`) communicating circuit with `P.space = 1` and
`P.comm = N * (N + 1)` (`C · S = N(N + 1) = O(N^2)`, matching `Theorem 8`). -/
theorem bool_matvec_space1_ub (N : ℕ) :
    ∃ P : RandCommCircuit (Fin N → Fin N → Bool) (Fin N → Bool) (Fin N),
      P.space = 1 ∧ P.comm = N * (N + 1) ∧
      ∀ A b, P.errProb (boolMatVecFn N) A b = 0 := by
  obtain ⟨P, hs, hc, herr⟩ := innerProdSpace1_exists
    (X := Fin N → Fin N → Bool) (Y := Fin N → Bool) (Out := Fin N) N
    (fun A i j => A i j) (fun b _ j => b j)
  rw [Fintype.card_fin] at hc
  exact ⟨P, hs, hc, herr⟩

/-- **Matching `S = 1` Streaming Upper Bound for Boolean Matrix Multiplication
(`bool_matmul_space1_ub`):**
`boolMatMulFn N` admits a zero-error (`errProb = 0`) communicating circuit with `P.space = 1` and
`P.comm = N * N * (N + 1)` (`C · S = N^2(N + 1) = O(N^3)`, matching `Theorem 9`). -/
theorem bool_matmul_space1_ub (N : ℕ) :
    ∃ P : RandCommCircuit (Fin N → Fin N → Bool) (Fin N → Fin N → Bool) (Fin N × Fin N),
      P.space = 1 ∧ P.comm = N * N * (N + 1) ∧
      ∀ A B, P.errProb (boolMatMulFn N) A B = 0 := by
  obtain ⟨P, hs, hc, herr⟩ := innerProdSpace1_exists
    (X := Fin N → Fin N → Bool) (Y := Fin N → Fin N → Bool) (Out := Fin N × Fin N) N
    (fun A p u => A p.1 u) (fun B p u => B u p.2)
  rw [Fintype.card_prod, Fintype.card_fin] at hc
  exact ⟨P, hs, hc, herr⟩


/-! ## Section 4: Rescoped `§5` `UAM(SEARCH_1^{(n)}) = Ω(n)` vs `AM^{cc} = O(log n)` & `T_{2, 2h}` -/

/-- **Rescoped `§5` Linear Unambiguous `AM` Lower Bound (`uam_search1_linear_lb`):**
For every error `ε < 1 / 4` and every `n ≥ 2 ^ 26 + 4`, any unambiguous (`t = 1`) `AM` protocol `P`
solving `SEARCH_1^{(n)}` with worst-case error `≤ ε` (`succProb ≥ 1 - ε`) and cost `c` satisfies
`(1 / 4 - ε) · 2^{(n - 1) / 2 ^ 22} ≤ 2^c` (`c = Ω(n)`). -/
theorem uam_search1_linear_lb {n c : ℕ} {ε : ℝ} (hn : 2 ^ 26 + 4 ≤ n) (_hε : ε < 1 / 4)
    (P : AMAmbigProtocol (Assignment n) (Assignment n) (Fin n))
    (hca : P.HasCostAndAmbig c 1)
    (hsucc : ∀ x y, 1 - ε ≤ P.succProb (searchSingleBool n) x y) :
    (1 / 4 - ε) * (2 : ℝ) ^ ((n - 1) / 2 ^ 22) ≤ (2 : ℝ) ^ c := by
  let liftF : NondetRectFamily (Assignment n) (Assignment n) (Fin n) →
      NondetRectFamily (Assignment n) (Assignment n) (Finset (Fin n)) := fun F =>
    ⟨F.rects.map fun rc => ⟨rc.A, rc.B, {rc.val}⟩⟩
  let P₁ : AMAmbigProtocol (Assignment n) (Assignment n) (Finset (Fin n)) := P.map liftF
  have hca₁ : P₁.HasCostAndAmbig c 1 := by
    refine ⟨fun e he => ?_, fun e he x y => ?_⟩
    · obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he; simpa [liftF] using hca.1 e₀ he₀
    · obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
      have heq : (liftF e₀.2).ambiguityAt x y = e₀.2.ambiguityAt x y := by
        dsimp only [NondetRectFamily.ambiguityAt, liftF]; rw [List.filter_map, List.length_map]; rfl
      rw [heq]; exact hca.2 e₀ he₀ x y
  have hsucc₁ : ∀ x y, interCardAssign x y = 1 →
      1 - ε ≤ P₁.succProb (searchSubBool 1 n) x y := by
    intro x y hxy1; refine le_trans (hsucc x y) ?_
    dsimp only [AMAmbigProtocol.succProb, P₁]; rw [FinDist.expect_map]
    refine FinDist.expect_le_expect P fun e _ => ?_
    by_cases hs : e.2.succeedsBool (searchSingleBool n) x y = true
    · have hs₁ : (liftF e.2).succeedsBool (searchSubBool 1 n) x y = true := by
        dsimp only [NondetRectFamily.succeedsBool] at hs ⊢
        obtain ⟨hall, hfind⟩ := Bool.and_eq_true_iff.mp hs
        have hall₁ : ((liftF e.2).rects.all fun rc =>
            !rc.mem x y || searchSubBool 1 n x y (some rc.val)) = true := by
          refine List.all_eq_true.mpr fun rc hrc => ?_
          obtain ⟨rc₀, hrc₀, rfl⟩ := List.mem_map.mp hrc
          have h₀ := List.all_eq_true.mp hall rc₀ hrc₀
          dsimp only [MonoRect.mem] at h₀ ⊢
          by_cases hm : (rc₀.A x && rc₀.B y) = true
          · simp only [hm, Bool.not_true, Bool.false_or, searchSingleBool,
              Bool.and_eq_true] at h₀
            simp [hm, searchSubBool, h₀.1, h₀.2]
          · simp [Bool.eq_false_iff.mpr hm]
        rw [hall₁, Bool.true_and]
        cases hf : e.2.rects.find? (fun rc => rc.mem x y) with
        | none =>
            rw [hf] at hfind; dsimp only at hfind; dsimp only [interCardAssign] at hxy1
            obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (by rw [hxy1]; exact Nat.one_pos)
            have hnd : ndisjFn n x y = true := decide_eq_true ⟨j₀, (Finset.mem_filter.mp hj₀).2⟩
            simp [searchSingleBool, hnd] at hfind
        | some rc₀ =>
            rw [hf] at hfind; dsimp only at hfind
            simp only [searchSingleBool, Bool.and_eq_true] at hfind
            have hmem₁ : (⟨rc₀.A, rc₀.B, ({rc₀.val} : Finset (Fin n))⟩ :
                MonoRect (Assignment n) (Assignment n) (Finset (Fin n))) ∈ (liftF e.2).rects :=
              List.mem_map.mpr ⟨rc₀, List.mem_of_find?_eq_some hf, rfl⟩
            have hxy₀0 : rc₀.mem x y = true :=
              @List.find?_some _ (fun rc : MonoRect (Assignment n) (Assignment n) (Fin n) =>
                rc.mem x y) _ _ hf
            have hxy₀ : (⟨rc₀.A, rc₀.B, ({rc₀.val} : Finset (Fin n))⟩ :
                MonoRect (Assignment n) (Assignment n) (Finset (Fin n))).mem x y = true := hxy₀0
            cases hf₁ : (liftF e.2).rects.find? (fun rc => rc.mem x y) with
            | none => exact False.elim ((List.find?_eq_none.mp hf₁ _ hmem₁) hxy₀)
            | some rc₁ =>
                dsimp only
                have h₁ := List.all_eq_true.mp hall₁ rc₁ (List.mem_of_find?_eq_some hf₁)
                have hm₁ : rc₁.mem x y = true :=
                  @List.find?_some _
                    (fun rc : MonoRect (Assignment n) (Assignment n) (Finset (Fin n)) =>
                      rc.mem x y) _ _ hf₁
                simpa [hm₁] using h₁
      simp [hs, hs₁]
    · simp [hs]; split_ifs <;> norm_num
  obtain ⟨hwnn, hwver, hwtot, hsucc₁_T1, hcov_hi⟩ :=
    amToWeightedVerifiedRects_props (k := 1) (σ := 1 - ε) P₁ hca₁ hsucc₁
  set m := n / 4 + 1 with hm_def
  set B := (n - 1) / 2 ^ 22 with hB_def
  let U : Finset (Fin n) := Finset.univ
  have hUc : U.card = n := by dsimp only [U]; rw [Finset.card_univ, Fintype.card_fin]
  let φ : SetPair (Fin n) → ℝ := fun p => (2 : ℝ) ^ B * muOn U 1 m p
  let ψ : SetPair (Fin n) → ℝ := fun p => -(3 / 4 : ℝ) * (2 : ℝ) ^ B * muOn U 2 m p
  have hdual_rect : ∀ e ∈ amToWeightedVerifiedRects (k := 1) P₁,
      rectPairSum e.2 (fun p => φ p + ψ p) ≤ 1 := by
    intro e he
    have hsplit : rectPairSum e.2 (fun p => φ p + ψ p) =
        (2 : ℝ) ^ B * muRectOn U 1 m e.2 - (3 / 4 : ℝ) * (2 : ℝ) ^ B * muRectOn U 2 m e.2 := by
      have hadd : rectPairSum e.2 (fun p => φ p + ψ p) =
          rectPairSum e.2 φ + rectPairSum e.2 ψ := by
        dsimp only [rectPairSum]; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_; cases e.2.mem p.1 p.2 <;> simp
      rw [hadd, rectPairSum_muOn_eq_muRectOn, rectPairSum_muOn_eq_muRectOn
        (c := -(3 / 4 : ℝ) * (2 : ℝ) ^ B)]; ring
    rw [hsplit]
    by_cases hsmall : muRectOn U 1 m e.2 ≤ (1 / 2 : ℝ) ^ B
    · have h1 : (2 : ℝ) ^ B * muRectOn U 1 m e.2 ≤ 1 := by
        calc (2 : ℝ) ^ B * muRectOn U 1 m e.2 ≤ (2 : ℝ) ^ B * (1 / 2 : ℝ) ^ B :=
              mul_le_mul_of_nonneg_left hsmall (by positivity)
          _ = ((2 : ℝ) * (1 / 2 : ℝ)) ^ B := (mul_pow _ _ _).symm
          _ = 1 := by norm_num
      have h2 : 0 ≤ (3 / 4 : ℝ) * (2 : ℝ) ^ B * muRectOn U 2 m e.2 :=
        mul_nonneg (by positivity) (muRectOn_nonneg U 2 m e.2)
      linarith
    · replace hsmall : (1 / 2 : ℝ) ^ B < muRectOn U 1 m e.2 := lt_of_not_ge hsmall
      obtain ⟨I, hI1, hIsub⟩ := hwver e he
      have hIU : I ⊆ U := Finset.subset_univ I
      have hUIc : (U \ I).card = n - 1 := by rw [Finset.card_sdiff_of_subset hIU, hUc, hI1]
      have hrest : ∀ r : ℕ, muRectOn U r m (e.2.restrictTo I) = muRectOn U r m e.2 := by
        intro r; dsimp only [muRectOn]
        refine congrArg (fun s : Finset (SetPair (Fin n)) => (s.card : ℝ) / _) ?_
        ext ⟨A, B⟩; simp only [Finset.mem_filter, and_congr_right_iff]; intro _
        dsimp only [SetRect.restrictTo, SetRect.mem]
        by_cases hmR : e.2.mem A B = true
        · obtain ⟨hIA, hIB⟩ := hIsub A B hmR
          obtain ⟨hPA, hPB⟩ := Bool.and_eq_true_iff.mp hmR
          simp [decide_eq_true hIA, decide_eq_true hIB, hPA, hPB]
        · constructor
          · intro htr; obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp htr
            exact False.elim (hmR (by
              dsimp only [SetRect.mem]
              rw [(Bool.and_eq_true_iff.mp h1).2, (Bool.and_eq_true_iff.mp h2).2]; rfl))
          · intro h; exact False.elim (hmR h)
      have hp3 := lemma4_part3_k_remove (m := m) hUc hIU hI1 (by omega) (by omega) e.2
      rw [hrest 1, Nat.choose_one_right] at hp3
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hmu0_eq : muRectOn (U \ I) 0 (m - 1) (e.2.projectOut I) =
          (n : ℝ) * muRectOn U 1 m e.2 := by
        rw [hp3, ← mul_assoc, mul_one_div_cancel (ne_of_gt hn_pos), one_mul]
      have hR'_large : muRectOn (U \ I) 0 (m - 1) (e.2.projectOut I) ≥
          (1 / 2 : ℝ) ^ ((U \ I).card / 2 ^ 22) := by
        rw [hUIc, hmu0_eq]
        have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
        calc (1 / 2 : ℝ) ^ B = 1 * (1 / 2 : ℝ) ^ B := (one_mul _).symm
          _ ≤ (n : ℝ) * muRectOn U 1 m e.2 :=
              mul_le_mul hn_ge1 (le_of_lt hsmall) (by positivity) (by positivity)
      have hlem5 := lem_5_exact_two_thirds_k1 (U \ I) (m' := m - 1)
        (by omega) (by rw [hUIc]; omega) (by rw [hUIc]; omega) (e.2.projectOut I) hR'_large
      have hp4 := lemma4_part4_succ_k_remove (m := m) hUc hIU hI1 (by omega) (by omega) e.2
      rw [hrest 2] at hp4
      have hch2 : ((n - 1 : ℕ) : ℝ) / (Nat.choose n 2 : ℝ) * (n : ℝ) = 2 := by
        have h2nat : 2 * Nat.choose n 2 = n * (n - 1) := by
          have h := Nat.choose_two_right n
          have hdiv : n * (n - 1) % 2 = 0 := Nat.even_iff.mp (Nat.even_mul_pred_self n)
          omega
        have h2R : (2 : ℝ) * (Nat.choose n 2 : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
          exact_mod_cast h2nat
        have hch_ne : (Nat.choose n 2 : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
        field_simp [hch_ne]; linarith
      have h43 : muRectOn U 2 m e.2 ≥ (4 / 3 : ℝ) * muRectOn U 1 m e.2 := by
        rw [hp4]
        have hm1 := mul_le_mul_of_nonneg_left hlem5
          (div_nonneg (Nat.cast_nonneg (n - 1)) (Nat.cast_nonneg (Nat.choose n 2)))
        rw [hmu0_eq] at hm1
        calc (((n - 1 : ℕ) : ℝ) / (Nat.choose n 2 : ℝ)) *
              muRectOn (U \ I) 1 (m - 1) (e.2.projectOut I)
            ≥ (((n - 1 : ℕ) : ℝ) / (Nat.choose n 2 : ℝ)) *
                ((2 / 3 : ℝ) * ((n : ℝ) * muRectOn U 1 m e.2)) := hm1
          _ = ((2 / 3 : ℝ) * (((n - 1 : ℕ) : ℝ) / (Nat.choose n 2 : ℝ) * (n : ℝ))) *
                muRectOn U 1 m e.2 := by ring
          _ = (4 / 3 : ℝ) * muRectOn U 1 m e.2 := by rw [hch2]; ring
      have hm2 := mul_le_mul_of_nonneg_left h43
        (show 0 ≤ (3 / 4 : ℝ) * (2 : ℝ) ^ B by positivity)
      linarith
  have hweak := smooth_rect_lp_weak_duality (amToWeightedVerifiedRects (k := 1) P₁)
    (φ := φ) (ψ := ψ) (σ := 1 - ε) (t := 1) hwnn
    (fun p => by dsimp only [φ, muOn]; split_ifs <;> positivity)
    (fun p => by
      dsimp only [ψ, muOn]; split_ifs
      · have : 0 ≤ (3 / 4 : ℝ) * (2 : ℝ) ^ B * ((interSupportOn U 2 m).card : ℝ)⁻¹ := by positivity
        linarith
      · norm_num)
    (fun p hpos => by
      dsimp only [φ, muOn] at hpos; split_ifs at hpos with hp
      · exact hsucc₁_T1 p (Finset.mem_filter.mp hp).2
      · simp at hpos)
    (fun p _ => hcov_hi p) hdual_rect
  have hsum_phi : ∑ p : SetPair (Fin n), φ p = (2 : ℝ) ^ B := by
    dsimp only [φ]; rw [← Finset.mul_sum]
    have hsub : ∑ p : SetPair (Fin n), muOn U 1 m p = ∑ p ∈ interSupportOn U 1 m, muOn U 1 m p :=
      (Finset.sum_subset (Finset.subset_univ _) fun p _ hp => by simp [muOn, hp]).symm
    rw [hsub, sum_muOn_eq_one U (by omega) (by rw [hUc]; omega), mul_one]
  have hsum_psi : ∑ p : SetPair (Fin n), ψ p = -(3 / 4 : ℝ) * (2 : ℝ) ^ B := by
    dsimp only [ψ]; rw [← Finset.mul_sum]
    have hsub : ∑ p : SetPair (Fin n), muOn U 2 m p = ∑ p ∈ interSupportOn U 2 m, muOn U 2 m p :=
      (Finset.sum_subset (Finset.subset_univ _) fun p _ hp => by simp [muOn, hp]).symm
    rw [hsub, sum_muOn_eq_one U (by omega) (by rw [hUc]; omega), mul_one]
  have hobj : ∑ p : SetPair (Fin n), ((1 - ε) * φ p + 1 * ψ p) = (1 / 4 - ε) * (2 : ℝ) ^ B := by
    have h1 : ∑ p : SetPair (Fin n), (1 - ε) * φ p = (1 - ε) * ∑ p : SetPair (Fin n), φ p :=
      (Finset.mul_sum _ _ _).symm
    have h2 : ∑ p : SetPair (Fin n), (1 : ℝ) * ψ p = ∑ p : SetPair (Fin n), ψ p := by simp
    rw [Finset.sum_add_distrib, h1, h2, hsum_phi, hsum_psi]; ring
  rw [hobj] at hweak; exact hweak.trans hwtot

/-- One-step Merlin binary-search rectangle family on `Fin (2 * h)` combining a left-half
unambiguous `NDISJ_h` family `FL` with an unconstrained-left right-half `SEARCH_1^{(h)}` family
`FR` (needed in one-sided nondeterminism because `0`-inputs on `[0, h)` carry no Merlin witness). -/
def merlinOneStepBinarySearch {h : ℕ}
    (FL : NondetRectFamily (Assignment h) (Assignment h) (Fin h))
    (FR : NondetRectFamily (Assignment h) (Assignment h) (Fin h)) :
    NondetRectFamily (Assignment (2 * h)) (Assignment (2 * h)) (Fin (2 * h)) where
  rects :=
    (FL.rects.map fun rc =>
      { A := fun x => rc.A (fun i => x ⟨i.1, by omega⟩)
        B := fun y => rc.B (fun i => y ⟨i.1, by omega⟩)
        val := ⟨rc.val.1, by omega⟩ }) ++
    (FR.rects.map fun rc =>
      { A := fun x => rc.A (fun i => x ⟨h + i.1, by omega⟩)
        B := fun y => rc.B (fun i => y ⟨h + i.1, by omega⟩)
        val := ⟨h + rc.val.1, by omega⟩ })

/-- **`T_{2, n}` Ambiguity `1 → 2` Counterexample Refuting Merlin Binary Search on `UAM(NDISJ_n)`:**
Even for exact (`ε = 0`) unambiguous (`t = 1`) left and right families `FL, FR` on `Fin h` (`h ≥ 1`),
`merlinOneStepBinarySearch FL FR` blows ambiguity from `1` to `2` on `T_{2, 2h}` inputs `(x, y)`
having one intersection in the left half and one in the right half, driving Klauck's `§5` dual
objective `(1 - ε) - t · (3 / 4)` strictly negative (`≤ -1 / 2 < 0` for all `ε ≥ 0` at `t = 2`). -/
theorem t2_merlin_binary_search_ambiguity_blowup {h : ℕ} (hh : 1 ≤ h) :
    ∃ (FL FR : NondetRectFamily (Assignment h) (Assignment h) (Fin h))
      (x y : Assignment (2 * h)),
      (∀ u v, FL.ambiguityAt u v ≤ 1) ∧
      (∀ u v, FR.ambiguityAt u v ≤ 1) ∧
      (∀ u v, FL.succeedsBool (searchSingleBool h) u v = true) ∧
      (∀ u v, FR.succeedsBool (searchSingleBool h) u v = true) ∧
      interCardAssign x y = 2 ∧
      (merlinOneStepBinarySearch FL FR).ambiguityAt x y = 2 ∧
      ∀ ε : ℝ, 0 ≤ ε → (1 - ε) - (2 : ℝ) * (3 / 4 : ℝ) ≤ -(1 / 2 : ℝ) := by
  let πH := detScanCoords (List.finRange h)
  let F := detCommToUnambigFamily πH
  have hπ_ok : ∀ u v : Assignment h, searchSingleBool h u v (πH.eval u v) = true := by
    intro u v; rw [(detScanCoords_spec (List.finRange h)).2 u v]
    cases hf : (List.finRange h).find? (fun j => u j && v j) with
    | some j =>
        have hok := @List.find?_some _ (fun j : Fin h => u j && v j) _ _ hf
        simpa [searchSingleBool] using hok
    | none =>
        simp only [searchSingleBool, Bool.not_eq_true', ndisjFn, decide_eq_false_iff_not,
          not_exists, not_and]
        intro j hjx
        have hnone := List.find?_eq_none.mp hf j (List.mem_finRange j)
        simpa [hjx] using hnone
  have hF_spec := detCommToUnambigFamily_spec πH (searchSingleBool h)
  let x : Assignment (2 * h) := fun i => decide (i.1 = 0 ∨ i.1 = h)
  refine ⟨F, F, x, x, hF_spec.2.1, hF_spec.2.1,
    fun u v => hF_spec.2.2 u v (hπ_ok u v), fun u v => hF_spec.2.2 u v (hπ_ok u v), ?_, ?_,
    fun ε hε => by linarith⟩
  · dsimp only [interCardAssign]
    have heq : (Finset.univ.filter fun i : Fin (2 * h) => x i = true ∧ x i = true) =
        {⟨0, by omega⟩, ⟨h, by omega⟩} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_self, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff, x, decide_eq_true_eq]
    rw [heq, Finset.card_pair (by intro hc; injection hc; omega)]
  · let u₀ : Assignment h := fun i => decide (i.1 = 0)
    have hL_proj : (fun i : Fin h => x ⟨i.1, by omega⟩) = u₀ := by
      funext i; dsimp only [x, u₀]; exact decide_eq_decide.mpr (by omega)
    have hR_proj : (fun i : Fin h => x ⟨h + i.1, by omega⟩) = u₀ := by
      funext i; dsimp only [x, u₀]; exact decide_eq_decide.mpr (by omega)
    have hF_u₀ : F.ambiguityAt u₀ u₀ = 1 := by
      have hle : F.ambiguityAt u₀ u₀ ≤ 1 := hF_spec.2.1 u₀ u₀
      have hsucc := hF_spec.2.2 u₀ u₀ (hπ_ok u₀ u₀)
      dsimp only [NondetRectFamily.succeedsBool] at hsucc
      obtain ⟨_, hfind⟩ := Bool.and_eq_true_iff.mp hsucc
      cases hf : F.rects.find? (fun rc => rc.mem u₀ u₀) with
      | none =>
          rw [hf] at hfind
          have hnd : ndisjFn h u₀ u₀ = true :=
            decide_eq_true ⟨⟨0, hh⟩, by simp [u₀], by simp [u₀]⟩
          simp [searchSingleBool, hnd] at hfind
      | some rc =>
          have hm₀ : rc.mem u₀ u₀ = true :=
            @List.find?_some _ (fun rc : MonoRect (Assignment h) (Assignment h) (Fin h) =>
              rc.mem u₀ u₀) _ _ hf
          have hmem : rc ∈ F.rects.filter (fun rc => rc.mem u₀ u₀) :=
            List.mem_filter.mpr ⟨List.mem_of_find?_eq_some hf, hm₀⟩
          have hpos : 0 < F.ambiguityAt u₀ u₀ := List.length_pos_of_mem hmem
          omega
    dsimp only [NondetRectFamily.ambiguityAt, merlinOneStepBinarySearch]
    rw [List.filter_append, List.length_append, List.filter_map, List.filter_map,
      List.length_map, List.length_map]
    have h1 : List.filter ((fun rc : MonoRect (Assignment (2 * h)) (Assignment (2 * h))
          (Fin (2 * h)) => rc.mem x x) ∘ fun rc : MonoRect (Assignment h) (Assignment h) (Fin h) =>
          ⟨fun x' => rc.A (fun i => x' ⟨i.1, by omega⟩),
           fun y' => rc.B (fun i => y' ⟨i.1, by omega⟩), ⟨rc.val.1, by omega⟩⟩) F.rects =
        F.rects.filter (fun rc => rc.mem u₀ u₀) :=
      List.filter_congr fun rc _ => by simp [MonoRect.mem, hL_proj]
    have h2 : List.filter ((fun rc : MonoRect (Assignment (2 * h)) (Assignment (2 * h))
          (Fin (2 * h)) => rc.mem x x) ∘ fun rc : MonoRect (Assignment h) (Assignment h) (Fin h) =>
          ⟨fun x' => rc.A (fun i => x' ⟨h + i.1, by omega⟩),
           fun y' => rc.B (fun i => y' ⟨h + i.1, by omega⟩), ⟨h + rc.val.1, by omega⟩⟩) F.rects =
        F.rects.filter (fun rc => rc.mem u₀ u₀) :=
      List.filter_congr fun rc _ => by simp [MonoRect.mem, hR_proj]
    rw [h1, h2]; change F.ambiguityAt u₀ u₀ + F.ambiguityAt u₀ u₀ = 2; rw [hF_u₀]

/-- **Unrestricted-Ambiguity `O(log n)` `AM` Upper Bound on `SEARCH_1^{(n)}`
(`am_unrestricted_search1_log_ub`):**
With unrestricted ambiguity (`t = n`), `SEARCH_1^{(n)}` admits a zero-error (`ε = 0`) `AM` protocol
of cost `⌈log₂ n⌉`, exponentially separating unrestricted `AM` from `UAM` (`Ω(n)`). -/
theorem am_unrestricted_search1_log_ub (n : ℕ) :
    ∃ P : AMAmbigProtocol (Assignment n) (Assignment n) (Fin n),
      P.HasCostAndAmbig (Nat.clog 2 n) (n : ℝ) ∧
      ∀ x y, P.succProb (searchSingleBool n) x y = 1 := by
  let F : NondetRectFamily (Assignment n) (Assignment n) (Fin n) :=
    ⟨(List.finRange n).map fun j => ⟨fun x => x j, fun y => y j, j⟩⟩
  refine ⟨FinDist.pure F, ⟨fun e he => ?_, fun e he x y => ?_⟩, fun x y => ?_⟩
  · simp only [FinDist.pure, List.mem_singleton] at he; rw [he]
    dsimp only [F]; rw [List.length_map, List.length_finRange]
    exact Nat.le_pow_clog (by decide) n
  · simp only [FinDist.pure, List.mem_singleton] at he; rw [he]
    dsimp only [NondetRectFamily.ambiguityAt, F]
    have hle := List.length_filter_le (fun rc => rc.mem x y)
      ((List.finRange n).map fun j : Fin n =>
        (⟨fun x : Assignment n => x j, fun y : Assignment n => y j, j⟩ :
          MonoRect (Assignment n) (Assignment n) (Fin n)))
    rw [List.length_map, List.length_finRange] at hle
    exact_mod_cast hle
  · dsimp only [AMAmbigProtocol.succProb]; rw [FinDist.expect_pure]
    have hok : F.succeedsBool (searchSingleBool n) x y = true := by
      dsimp only [NondetRectFamily.succeedsBool, F]
      have hall : (((List.finRange n).map fun j : Fin n =>
          (⟨fun x' : Assignment n => x' j, fun y' : Assignment n => y' j, j⟩ :
            MonoRect (Assignment n) (Assignment n) (Fin n))).all fun rc =>
          !rc.mem x y || searchSingleBool n x y (some rc.val)) = true := by
        refine List.all_eq_true.mpr fun rc hrc => ?_
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hrc
        dsimp only [MonoRect.mem, searchSingleBool]
        cases x j <;> cases y j <;> rfl
      rw [hall, Bool.true_and]
      cases hf : (((List.finRange n).map fun j : Fin n =>
          (⟨fun x' : Assignment n => x' j, fun y' : Assignment n => y' j, j⟩ :
            MonoRect (Assignment n) (Assignment n) (Fin n))).find?
          (fun rc => rc.mem x y)) with
      | some rc =>
          dsimp only
          have h₁ := List.all_eq_true.mp hall rc (List.mem_of_find?_eq_some hf)
          have hm₁ : rc.mem x y = true :=
            @List.find?_some _ (fun rc : MonoRect (Assignment n) (Assignment n) (Fin n) =>
              rc.mem x y) _ _ hf
          simpa [hm₁] using h₁
      | none =>
          dsimp only [searchSingleBool]
          rw [Bool.not_eq_true', ndisjFn, decide_eq_false_iff_not, not_exists]
          intro j ⟨hxj, hyj⟩
          have hmem : (⟨fun x' : Assignment n => x' j, fun y' : Assignment n => y' j, j⟩ :
              MonoRect (Assignment n) (Assignment n) (Fin n)) ∈
              (List.finRange n).map fun i : Fin n => ⟨fun x' => x' i, fun y' => y' i, i⟩ :=
            List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
          exact (List.find?_eq_none.mp hf _ hmem) (by simp [MonoRect.mem, hxj, hyj])
    simp [hok]

/-- Explicit `O(log n)` `HasAMCost` upper bound on `ndisjFn n` (`m = ⌈log₂ n⌉` witness bits,
`c = 2` communication bits). -/
theorem ndisj_hasAMCost_log (n : ℕ) : HasAMCost (ndisjFn n) (Nat.clog 2 n) 2 := by
  let prot : Fin 1 → Fin (2 ^ Nat.clog 2 n) →
      DetCommProtocol (Assignment n) (Assignment n) Bool := fun _ w =>
    if hw : w.1 < n then
      .alice (fun x => x ⟨w.1, hw⟩) (.leaf false)
        (.bob (fun y => y ⟨w.1, hw⟩) (.leaf false) (.leaf true))
    else .leaf false
  refine ⟨1, Nat.one_pos, prot, fun r w => ?_, fun x y h1 => ?_, fun x y h0 => ?_⟩
  · dsimp only [prot]; by_cases hw : w.1 < n <;> simp [hw, DetCommProtocol.ccCost]
  · obtain ⟨j, hxj, hyj⟩ := of_decide_eq_true h1
    have hj_lt : j.1 < 2 ^ Nat.clog 2 n := lt_of_lt_of_le j.2 (Nat.le_pow_clog (by decide) n)
    have hcnt : countFin (fun r : Fin 1 =>
        decide (∃ w : Fin (2 ^ Nat.clog 2 n), (prot r w).eval x y = true)) = 1 := by
      dsimp only [countFin]
      suffices h : (Finset.univ.filter fun r : Fin 1 =>
          decide (∃ w : Fin (2 ^ Nat.clog 2 n), (prot r w).eval x y = true) = true) =
          Finset.univ by rw [h, Finset.card_univ, Fintype.card_fin]
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, decide_eq_true_eq]
      refine ⟨⟨j.1, hj_lt⟩, ?_⟩
      dsimp only [prot]; simp [j.2, DetCommProtocol.eval, hxj, hyj]
    rw [hcnt]; decide
  · have hcnt : countFin (fun r : Fin 1 =>
        decide (∃ w : Fin (2 ^ Nat.clog 2 n), (prot r w).eval x y = true)) = 0 := by
      dsimp only [countFin]; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro r _; simp only [decide_eq_true_eq, not_exists]
      intro w; dsimp only [prot]
      by_cases hw : w.1 < n
      · simp only [hw, ↓reduceDIte, DetCommProtocol.eval]
        by_cases hx : x ⟨w.1, hw⟩ = true
        · by_cases hy : y ⟨w.1, hw⟩ = true
          · have htr : ndisjFn n x y = true := decide_eq_true ⟨⟨w.1, hw⟩, hx, hy⟩
            rw [htr] at h0; cases h0
          · simp [hx, Bool.eq_false_iff.mpr hy]
        · simp [Bool.eq_false_iff.mpr hx]
      · simp [hw, DetCommProtocol.eval]
    rw [hcnt]; decide

/-- **Communication Complexity Class Anchor (`ndisj_amcc_vs_bppcc_and_uam_separation`):**
`stdIntersectFamily` (`NDISJ`) lies in `NP^{cc} ∩ MA^{cc} ∩ AM^{cc}` yet outside `BPP^{cc}`
(anchoring on `CommunicationComplexityClassesCore` and `BFS86CommClassSeparationsTheorem`), while
on `SEARCH_1^{(n)}` unrestricted `AM` uses `⌈log₂ n⌉` bits with zero error whereas `UAM` requires
`Ω(n)` bits for every error `ε < 1 / 4`. -/
theorem ndisj_amcc_vs_bppcc_and_uam_separation :
    InNPcc stdIntersectFamily ∧
    InMAcc stdIntersectFamily ∧
    InAMcc stdIntersectFamily ∧
    ¬ InBPPcc stdIntersectFamily ∧
    (∀ n : ℕ, HasAMCost (ndisjFn n) (Nat.clog 2 n) 2) ∧
    (∀ n : ℕ, ∃ P : AMAmbigProtocol (Assignment n) (Assignment n) (Fin n),
      P.HasCostAndAmbig (Nat.clog 2 n) (n : ℝ) ∧
      ∀ x y, P.succProb (searchSingleBool n) x y = 1) ∧
    (∀ {n c : ℕ} {ε : ℝ}, 2 ^ 26 + 4 ≤ n → ε < 1 / 4 →
      ∀ P : AMAmbigProtocol (Assignment n) (Assignment n) (Fin n),
      P.HasCostAndAmbig c 1 →
      (∀ x y, 1 - ε ≤ P.succProb (searchSingleBool n) x y) →
      (1 / 4 - ε) * (2 : ℝ) ^ ((n - 1) / 2 ^ 22) ≤ (2 : ℝ) ^ c) :=
  ⟨bfs86_intersect_np_complete.1,
   npcc_subset_macc bfs86_intersect_np_complete.1,
   macc_subset_amcc (npcc_subset_macc bfs86_intersect_np_complete.1),
   stdIntersectFamily_not_in_bppcc,
   ndisj_hasAMCost_log,
   am_unrestricted_search1_log_ub,
   fun hn hε P hca hsucc => uam_search1_linear_lb hn hε P hca hsucc⟩

end PNP.Klauck10CommSpaceMatMulTheorem

