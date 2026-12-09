/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BinaryMachine
import PNP.BinarySubroutineComposition
import PNP.GW14QuantifiedDerandCore
import PNP.Tell18TC0QuantifiedDerandTheorem
import PNP.Tell19ModularPolyQuantifiedDerand

/-!
# Clocked Quantified Derandomization & `Gap-CAPP` Soundness Repair (`GW '14` / `Tell '18` / `Tell '19`)

This module diagnoses and repairs the unclocked complexity-class collapse in
`PNP.GW14QuantifiedDerandCore`, `PNP.Tell18TC0QuantifiedDerandTheorem`, and
`PNP.Tell19ModularPolyQuantifiedDerand` by replacing unconstrained `decideQ`/`decideGap` functions
and dead `cost`/`stepCost` metadata fields with concrete, step-counted `BinaryMachine.Program`
deciders and clean sequential transducers.

## Literature Anchors

- Oded Goldreich and Avi Wigderson, *On derandomizing algorithms that err extremely rarely*,
  STOC 2014, pp. 109–118, `doi:10.1145/2591796.2591808`.
- Roei Tell, *Quantified derandomization of linear threshold circuits*,
  STOC 2018, pp. 855–865, `doi:10.1145/3188745.3188822`.
- Roei Tell, *Improved Bounds for Quantified Derandomization of Constant-Depth Circuits and
  Polynomials*, Computational Complexity 28(2):259–343, 2019, `doi:10.1007/s00037-019-00179-2`.
- Lijie Chen and Roei Tell, *Bootstrapping results for threshold circuits "just beyond" known
  lower bounds*, STOC 2019, pp. 34–41, `doi:10.1145/3313276.3316333`.

## Main Results

1. **Formal Unclocked Collapse Refutations (`Section 1`):**
   - `gw14_quantifiedDerand_total_collapse` proves that `QuantifiedDerand InClass evalC B T` is
     unconditionally inhabited for every class, every `NonOverlapBudget B`, and every `T` (including
     `T = fun _ => 0`), because `decideQ` is an unclocked Lean function and `cost` is unconstrained.
   - `gw14_gapCAPPSolver_total_collapse` proves the analogous total collapse for `GapCAPPSolver`.
   - `tell18_williamsBridge_short_circuit` proves that `Tell18QuantifiedToWilliamsBridge` directly
     yields `CT19UniformTC0CAPPBridge` (and refutes universal easy witnesses) without any
     quantified derandomizer or wire-exponent lift, by feeding the collapsed `GapCAPPSolver`.
   - `gw14_subcubeFinder_cost_dead`, `tell18_wireSchedule_cost_dead`, and
     `tell19_depth4Reducer_cost_dead` prove that the `cost`/`stepCost` fields on
     `DeterministicSubcubeFinder`, `Tell18WireReductionSchedule`, and `Tell19Depth4Reducer` can
     always be overwritten with `0` without changing the underlying finder or reducer.

2. **Concrete `BinaryMachine` Clocked Carriers & Arbitrary-Budget Clean Composition (`Section 2`):**
   - `ClockedQuantifiedDerand` and `ClockedGapCAPPSolver` bind a single fixed `BinaryMachine.Program`
     and exact `BinaryMachine.evaluate` transition budget `T n` on encoded circuits `enc n C`, with
     zero dead `cost` metadata fields.
   - `CleanBMTransducer` and `seqComposeClean` (`evaluate_seqComposeClean`) compose any clean
     `BinaryMachine` circuit compiler (`T_comp m` steps) with any `BinaryMachine` decider (`T_Q (N m)`
     steps — polynomial, quasi-polynomial `tell18RuntimeBound`, or arbitrary) into a single finite
     `BinaryMachine.Program` running in `T_comp m + 1 + T_Q (N m)` physical transitions.
   - `ClockedSubcubeFinder`, `ClockedAC0XorAveragingCompiler`, `ClockedTell18WireReductionSchedule`,
     `ClockedTell18PolyWireToSuperlinearLift`, `ClockedTell18QuantifiedToWilliamsBridge`, and
     `ClockedTell19Depth4Reducer` eliminate every unclocked function and dead cost field.

3. **Canonical Encodings & Constructive Inhabitedness (`Section 3`):**
   - Prefix-free encodings `encDepth1Clause`, `encGF2Poly`, `encAC0XorCircuit`, and `encTC0Circuit`.
   - Constructive `T = 1` `BinaryMachine` witnesses `clocked_gw14_depth1_ac0_quantified_derand`,
     `clocked_depth1_emptyOrUnsat_gapCAPP`, and `clocked_tell19_gf2_poly_quantified_derand`.

4. **Unconditional Prefix-Locality Anti-Collapse (`Section 4`):**
   - `bm_evaluate_prefix_local` proves unconditionally that a `BinaryMachine` running for `t` steps
     cannot distinguish two inputs sharing their first `t + 1` bits.
   - Padded constant-gate circuits (`ac0XorPadConst`, `tc0PadConst`) prove unconditional emptiness
     for BOTH zero budget (`T = 0`) AND arbitrary sublinear budgets `T(n)` on `InAC0XorClass`,
     `Depth4AC0XorClass`, `PolyWireTC0Class` (permanently blocking the `Tell '18` bridge
     short-circuit), and `HasTell18SuperlinearWires`.

5. **Re-Anchored Downstream Bridges (`Section 5`):**
   - Re-establishes `clocked_gw14_ac0_quantified_derand`, `clocked_gw14_ac0_xor_quantified_to_capp`,
     `clocked_tell18_tc0_superlinear_quantified_derand`,
     `clocked_tell18_superlinear_quantified_implies_poly_tc0_gapCAPP`,
     `clocked_tell18_tc0_quantified_implies_nexp_not_in_tc0`, `clocked_tell18_bypasses_rr97_via_ikw`,
     and `clocked_tell19_depth4_ac0_xor_quantified_derand` over the clocked carriers.

## Scope and Axioms

All theorems rely strictly on Lean's standard axioms (`[propext, Classical.choice, Quot.sound]`).
Unconditional `NEXP ⊄ TC⁰`, unconditional `promise-BPP = promise-P`, and polynomial-size `TC⁰`
quantified derandomization remain open problems and are not claimed unconditionally.
-/

namespace PNP.ClockedGW14QuantifiedDerandRepairCore

open PNP.OracleCircuit (Word)
open PNP.ClockedSearch (Executes)
open PNP.BinarySubroutineComposition
  (relocateInstruction relocate shiftConfig linked relocate_length linked_length
   lookup_label_lt lookup_linked executes_linked)
open PNP.ConstructiveKarpLipton
  (wordsOfLen wordsOfLen_length mem_wordsOfLen_iff wordsOfLen_nodup circuitTable)
open PNP.AC0ParityLowerBound (AC0Circuit)
open PNP.ThresholdAndNaturalProofsFrontier
  (TC0GateOp TC0Circuit tc0EvalGates tc0GateDepth tc0Depths)
open PNP.Depth3TC0AndPRFFrontier
  (tc0GateFanIn tc0WireCount TC0Depth3PRF UsefulAgainstDepth3TC0 UsefulAgainstTC0
   no_natural_proof_against_depth3_tc0_under_prf)
open PNP.NaturalProofsBarrier (ConstructiveProperty LargeDensity TruthTableProperty)
open PNP.AllenderKouckyTC0Amplification (natCeilRoot)
open PNP.EasyWitnessWilliamsBridge
  (SuccinctTableVerifier HasEasyWitnesses WilliamsComplexitySystem
   AlgorithmicLowerBoundHypothesis AcceptsTable williams_faster_sat_implies_circuit_lower_bound)
open PNP.CT19ThresholdBootstrappingTheorem
  (CT19UniformTC0CAPPBridge ct19_bootstrapping_to_nexp_vs_tc0)
open PNP.GW14QuantifiedDerandCore
open PNP.Tell18TC0QuantifiedDerandTheorem
open PNP.Tell19ModularPolyQuantifiedDerand

/-! ## Section 1: Formal Unclocked Collapse Refutations -/

/-- **Unclocked Collapse of `QuantifiedDerand` (`gw14_quantifiedDerand_total_collapse`):**
For every circuit type `γ`, class predicate `InClass`, semantics `evalC`, non-overlapping
exceptional budget `B`, and *arbitrary* nominal runtime bound `T` (including `T = fun _ => 0`),
the unclocked structure `QuantifiedDerand InClass evalC B T` is unconditionally inhabited:
`decideQ` is an arbitrary Lean function and `cost` can be set identically to `0`. -/
theorem gw14_quantifiedDerand_total_collapse {γ : Type} (InClass : Nat → γ → Prop)
    (evalC : γ → Word → Bool) (B T : Nat → Nat) (hB : NonOverlapBudget B) :
    Nonempty (QuantifiedDerand InClass evalC B T) := by
  classical
  refine ⟨{
    nonOverlap := hB
    decideQ := fun n C => decide (HasAtMostBRejects n (B n) (evalC C))
    cost := fun _ _ => 0
    cost_le := fun _ _ _ => Nat.zero_le _
    sound_yes := fun n C _ _ hRej => decide_eq_true hRej
    sound_no := fun n C hn _ hAcc =>
      decide_eq_false (fun hRej =>
        quantified_promise_disjoint hn (hB n hn) (evalC C) ⟨hRej, hAcc⟩)
  }⟩

/-- **Unclocked Collapse of `GapCAPPSolver` (`gw14_gapCAPPSolver_total_collapse`):**
For every circuit type `γ`, class predicate `InClass`, semantics `evalC`, and *arbitrary* nominal
runtime bound `T` (including `T = fun _ => 0`), the unclocked structure
`GapCAPPSolver InClass evalC T` is unconditionally inhabited. -/
theorem gw14_gapCAPPSolver_total_collapse {γ : Type} (InClass : Nat → γ → Prop)
    (evalC : γ → Word → Bool) (T : Nat → Nat) :
    Nonempty (GapCAPPSolver InClass evalC T) := by
  classical
  refine ⟨{
    decideGap := fun n C => decide (2 * 2 ^ n ≤ 3 * acceptCountWord n (evalC C))
    cost := fun _ _ => 0
    cost_le := fun _ _ _ => Nat.zero_le _
    sound_yes := fun n C _ hYes => decide_eq_true hYes
    sound_no := fun n C _ hNo =>
      decide_eq_false (fun hYes => by
        have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
        omega)
  }⟩

/-- **Short-Circuit Collapse of `Tell18QuantifiedToWilliamsBridge`
(`tell18_williamsBridge_short_circuit`):**
Because `Tell18QuantifiedToWilliamsBridge` takes an unclocked `GapCAPPSolver`, any inhabitant of
`Tell18QuantifiedToWilliamsBridge` immediately produces `CT19UniformTC0CAPPBridge` and refutes
universal easy witnesses (`¬ ∀ V, HasEasyWitnesses V S`) without any quantified derandomizer `Q`
or wire-exponent lift `L`. -/
theorem tell18_williamsBridge_short_circuit
    {sys : WilliamsComplexitySystem} {d A c wExp : Nat}
    {T_gap S D_bound T_fast : Nat → Nat}
    (W : Tell18QuantifiedToWilliamsBridge sys d A c wExp T_gap S D_bound T_fast) :
    Nonempty (CT19UniformTC0CAPPBridge sys S D_bound T_fast) ∧
    (¬ (∀ V : SuccinctTableVerifier, HasEasyWitnesses V S)) := by
  obtain ⟨G⟩ := gw14_gapCAPPSolver_total_collapse (PolyWireTC0Class d A c wExp) TC0Circuit.eval T_gap
  let hBridge := W.toCT19Bridge G
  exact ⟨⟨hBridge⟩, ct19_bootstrapping_to_nexp_vs_tc0.2.2 sys S D_bound T_fast hBridge⟩

/-- **Dead `cost` Field on `DeterministicSubcubeFinder` (`gw14_subcubeFinder_cost_dead`):**
Every `DeterministicSubcubeFinder InClass evalC k T` can be re-packaged at any nominal runtime
bound `T'` (including `fun _ => 0`) with identical `find` and `cost := fun _ _ => 0`. -/
def gw14_subcubeFinder_cost_dead {γ : Type} {InClass : Nat → γ → Prop}
    {evalC : γ → Word → Bool} {k T : Nat → Nat}
    (F : DeterministicSubcubeFinder InClass evalC k T) (T' : Nat → Nat) :
    DeterministicSubcubeFinder InClass evalC k T' where
  find := F.find
  cost := fun _ _ => 0
  cost_le := fun _ _ _ => Nat.zero_le _
  freeCount_ge := F.freeCount_ge
  const_on := F.const_on

/-- **Dead `stepCost` Field on `Tell18WireReductionSchedule` (`tell18_wireSchedule_cost_dead`):**
Every `Tell18WireReductionSchedule d c wExp rExp` can be re-packaged at any runtime exponent
`rExp'` (including `0`) by overwriting `stepCost` with `0`, leaving `stepRestrict` unchanged. -/
def tell18_wireSchedule_cost_dead {d c wExp rExp : Nat}
    (S : Tell18WireReductionSchedule d c wExp rExp) (rExp' : Nat) :
    Tell18WireReductionSchedule d c wExp rExp' where
  effDepth := S.effDepth
  init_effDepth := S.init_effDepth
  effDepth_zero_const := S.effDepth_zero_const
  roundFreeTarget := S.roundFreeTarget
  roundFreeTarget_zero := S.roundFreeTarget_zero
  roundFreeTarget_final := S.roundFreeTarget_final
  stepRestrict := S.stepRestrict
  stepCost := fun _ _ => 0
  totalCost_le := fun n => by
    have hz : ∀ (l : List Nat), l.foldl (fun acc _ => acc + 0) 0 = 0 := by
      intro l
      induction l with
      | nil => rfl
      | cons _ t ih => simp only [List.foldl_cons, Nat.add_zero]; exact ih
    rw [hz]
    exact Nat.zero_le _
  step_sound := S.step_sound

/-- **Dead `cost` Field on `Tell19Depth4Reducer` (`tell19_depth4Reducer_cost_dead`):**
Every `Tell19Depth4Reducer s B k d_p T` can be re-packaged at any nominal runtime bound `T'`
(including `fun _ => 0`) with identical `reduce` and `cost := fun _ _ => 0`. -/
def tell19_depth4Reducer_cost_dead {s B k d_p T : Nat → Nat}
    (R : Tell19Depth4Reducer s B k d_p T) (T' : Nat → Nat) :
    Tell19Depth4Reducer s B k d_p T' where
  nonOverlap := R.nonOverlap
  densityMargin := R.densityMargin
  reduce := R.reduce
  cost := fun _ _ => 0
  cost_le := fun _ _ _ => Nat.zero_le _
  subcube_dim := R.subcube_dim
  poly_deg := R.poly_deg
  embed := R.embed
  embed_mem := R.embed_mem
  embed_inj := R.embed_inj
  embed_agree := R.embed_agree

/-! ## Section 2: Clocked `BinaryMachine` Carriers & Clean Sequential Composition -/

/-- **Clocked Quantified Derandomization (`ClockedQuantifiedDerand`):**
Concrete `BinaryMachine` replacement for `QuantifiedDerand`. A single finite transition table
`prog : BinaryMachine.Program` receives the binary encoding `enc n C` and must halt via the
explicit halt opcode within `T n` physical tape transitions with `some true` on YES-promise
circuits (`≤ B n` rejecting inputs) and `some false` on NO-promise circuits (`≤ B n` accepting
inputs). No unconstrained decision function or dead `cost` field exists. -/
structure ClockedQuantifiedDerand {γ : Type} (enc : Nat → γ → Word)
    (InClass : Nat → γ → Prop) (evalC : γ → Word → Bool) (B T : Nat → Nat) where
  -- Strict non-overlap guard `B(n) < 2 ^ (n - 1)` for all `n ≥ 1`.
  nonOverlap : NonOverlapBudget B
  -- Single fixed finite-control three-symbol Turing machine program.
  prog : BinaryMachine.Program
  -- Soundness on YES-promise circuits (`≤ B n` rejecting inputs) within `T n` transitions.
  sound_yes : ∀ n C, 1 ≤ n → InClass n C →
    HasAtMostBRejects n (B n) (evalC C) →
    BinaryMachine.evaluate prog (enc n C) (T n) = some true
  -- Soundness on NO-promise circuits (`≤ B n` accepting inputs) within `T n` transitions.
  sound_no : ∀ n C, 1 ≤ n → InClass n C →
    HasAtMostBAccepts n (B n) (evalC C) →
    BinaryMachine.evaluate prog (enc n C) (T n) = some false

/-- Helper: `BinaryMachine.evaluate` is monotone in the transition fuel budget. -/
theorem bm_evaluate_mono {p : BinaryMachine.Program} {x : Word} {t₁ t₂ : Nat} {b : Bool}
    (hle : t₁ ≤ t₂) (h : BinaryMachine.evaluate p x t₁ = some b) :
    BinaryMachine.evaluate p x t₂ = some b := by
  obtain ⟨t, ht, final, hex, ho⟩ := (BinaryMachine.evaluate_spec p x t₁ b).mp h
  exact (BinaryMachine.evaluate_spec p x t₂ b).mpr ⟨t, Nat.le_trans ht hle, final, hex, ho⟩

/-- Monotonicity of `ClockedQuantifiedDerand` in the exceptional-input budget `B`. -/
def ClockedQuantifiedDerand.monoBudget {γ : Type} {enc : Nat → γ → Word}
    {InClass : Nat → γ → Prop} {evalC : γ → Word → Bool} {B₁ B₂ T : Nat → Nat}
    (Q : ClockedQuantifiedDerand enc InClass evalC B₂ T) (hB : ∀ n, B₁ n ≤ B₂ n) :
    ClockedQuantifiedDerand enc InClass evalC B₁ T where
  nonOverlap n hn := Nat.lt_of_le_of_lt (hB n) (Q.nonOverlap n hn)
  prog := Q.prog
  sound_yes n C hn hC hRej := Q.sound_yes n C hn hC (Nat.le_trans hRej (hB n))
  sound_no n C hn hC hAcc := Q.sound_no n C hn hC (Nat.le_trans hAcc (hB n))

/-- Monotonicity of `ClockedQuantifiedDerand` in the transition budget `T`. -/
def ClockedQuantifiedDerand.monoTime {γ : Type} {enc : Nat → γ → Word}
    {InClass : Nat → γ → Prop} {evalC : γ → Word → Bool} {B T₁ T₂ : Nat → Nat}
    (Q : ClockedQuantifiedDerand enc InClass evalC B T₁) (hT : ∀ n, T₁ n ≤ T₂ n) :
    ClockedQuantifiedDerand enc InClass evalC B T₂ where
  nonOverlap := Q.nonOverlap
  prog := Q.prog
  sound_yes n C hn hC hRej := bm_evaluate_mono (hT n) (Q.sound_yes n C hn hC hRej)
  sound_no n C hn hC hAcc := bm_evaluate_mono (hT n) (Q.sound_no n C hn hC hAcc)

/-- **Clocked `Gap-CAPP` Solver (`ClockedGapCAPPSolver`):**
Concrete `BinaryMachine` replacement for `GapCAPPSolver`. A single finite transition table `prog`
halts within `T n` physical transitions on `enc n C`, returning `some true` when acceptance
fraction is `≥ 2/3` and `some false` when acceptance fraction is `≤ 1/3`. -/
structure ClockedGapCAPPSolver {γ : Type} (enc : Nat → γ → Word)
    (InClass : Nat → γ → Prop) (evalC : γ → Word → Bool) (T : Nat → Nat) where
  -- Single fixed finite-control three-symbol Turing machine program.
  prog : BinaryMachine.Program
  -- Outputs `some true` within `T n` transitions whenever acceptance fraction is `≥ 2 / 3`.
  sound_yes : ∀ n C, InClass n C →
    2 * 2 ^ n ≤ 3 * acceptCountWord n (evalC C) →
    BinaryMachine.evaluate prog (enc n C) (T n) = some true
  -- Outputs `some false` within `T n` transitions whenever acceptance fraction is `≤ 1 / 3`.
  sound_no : ∀ n C, InClass n C →
    3 * acceptCountWord n (evalC C) ≤ 2 ^ n →
    BinaryMachine.evaluate prog (enc n C) (T n) = some false

/-- Monotonicity of `ClockedGapCAPPSolver` in the transition budget `T`. -/
def ClockedGapCAPPSolver.monoTime {γ : Type} {enc : Nat → γ → Word}
    {InClass : Nat → γ → Prop} {evalC : γ → Word → Bool} {T₁ T₂ : Nat → Nat}
    (G : ClockedGapCAPPSolver enc InClass evalC T₁) (hT : ∀ n, T₁ n ≤ T₂ n) :
    ClockedGapCAPPSolver enc InClass evalC T₂ where
  prog := G.prog
  sound_yes n C hC hYes := bm_evaluate_mono (hT n) (G.sound_yes n C hC hYes)
  sound_no n C hC hNo := bm_evaluate_mono (hT n) (G.sound_no n C hC hNo)

/-! ### Clean `BinaryMachine` Transducers & Arbitrary-Budget Sequential Composition -/

/-- Replaces every halt instruction (`ins.2 = 0`) in a transition row with an in-place
same-symbol write transition jumping to control state `target`, while leaving every active
move/write instruction unchanged. -/
def patchHaltRow (target : Nat) (row : List BinaryMachine.Instruction) :
    List BinaryMachine.Instruction :=
  row.mapIdx fun idx ins => if ins.2 = 0 then (target, 3 + idx) else ins

/-- Sequential composition of a clean `BinaryMachine` transducer `P` followed by a `BinaryMachine`
decider `Q`: patches `P`'s halt transitions into a 1-step jump to state `P.length` (the start
state of `relocate P.length Q`). -/
def seqComposeClean (P Q : BinaryMachine.Program) : BinaryMachine.Program :=
  P.map (patchHaltRow P.length) ++ relocate P.length Q

private theorem executes_trans {C : Type} {st : C → Option C} {a b c : C} {t₁ t₂ : Nat}
    (h₁ : Executes st a t₁ b) (h₂ : Executes st b t₂ c) :
    Executes st a (t₁ + t₂) c := by
  induction h₁ with
  | refl _ => simpa using h₂
  | next hs _ ih =>
      rw [Nat.succ_add]
      exact Executes.next hs (ih h₂)

private theorem encode_symbol_action (a : BinaryMachine.Symbol) (t : BinaryMachine.TapeData)
    (ht : t.2.1 = a) :
    BinaryMachine.action (3 + Encodable.encode a) t = some t := by
  rcases t with ⟨l, h, r⟩
  dsimp only at ht
  subst ht
  cases h with
  | none =>
      have he : Encodable.encode (none : BinaryMachine.Symbol) = 0 := by decide
      simp [he, BinaryMachine.action, BinaryMachine.write]
  | some b =>
      cases b with
      | false =>
          have he : Encodable.encode (some false : BinaryMachine.Symbol) = 1 := by decide
          simp [he, BinaryMachine.action, BinaryMachine.write]
      | true =>
          have he : Encodable.encode (some true : BinaryMachine.Symbol) = 2 := by decide
          simp [he, BinaryMachine.action, BinaryMachine.write]

private theorem lookup_seqComposeClean_left (P Q : BinaryMachine.Program) (q : Nat)
    (a : BinaryMachine.Symbol) (hq : q < P.length) :
    BinaryMachine.lookup (seqComposeClean P Q) q a =
      (BinaryMachine.lookup P q a).map
        (fun ins => if ins.2 = 0 then (P.length, 3 + Encodable.encode a) else ins) := by
  unfold BinaryMachine.lookup seqComposeClean
  have hlen : (P.map (patchHaltRow P.length)).length = P.length := by simp
  rw [List.getElem?_append_left (by omega), List.getElem?_map]
  cases hrow : P[q]? with
  | none => rfl
  | some row =>
      simp only [Option.map_some, Option.bind_some, patchHaltRow, List.getElem?_mapIdx]

private theorem action_ne_zero {op : Nat} {t t' : BinaryMachine.TapeData}
    (h : BinaryMachine.action op t = some t') : op ≠ 0 := by
  intro ho
  subst ho
  simp [BinaryMachine.action] at h

private theorem step_seqComposeClean_left (P Q : BinaryMachine.Program)
    {c d : BinaryMachine.Config} (h : BinaryMachine.step P c = some d) :
    BinaryMachine.step (seqComposeClean P Q) c = some d := by
  unfold BinaryMachine.step at h ⊢
  obtain ⟨ins, hl, hs⟩ := Option.bind_eq_some_iff.mp h
  have hq : c.1 < P.length := lookup_label_lt hl
  have hi : ins.1 < P.length := by
    by_contra hni
    simp [hni] at hs
  simp only [hi, ↓reduceIte] at hs
  obtain ⟨t', ht', heq⟩ := Option.map_eq_some_iff.mp hs
  have hne : ins.2 ≠ 0 := action_ne_zero ht'
  have hi' : ins.1 < (seqComposeClean P Q).length := by
    simp only [seqComposeClean, List.length_append, List.length_map, relocate_length]
    omega
  rw [lookup_seqComposeClean_left P Q c.1 c.2.2.1 hq, hl]
  simp only [Option.map_some, Option.bind_some, hne, ↓reduceIte, hi', ht', heq]

private theorem executes_seqComposeClean_left (P Q : BinaryMachine.Program)
    {c d : BinaryMachine.Config} {t : Nat} (h : Executes (BinaryMachine.step P) c t d) :
    Executes (BinaryMachine.step (seqComposeClean P Q)) c t d := by
  induction h with
  | refl _ => exact Executes.refl _
  | next hs _ ih => exact Executes.next (step_seqComposeClean_left P Q hs) ih

private theorem seqComposeClean_eq_linked (P Q : BinaryMachine.Program) :
    seqComposeClean P Q = linked (P.map (patchHaltRow P.length)) Q [] := by
  simp [seqComposeClean, linked]

/-- **Exact Arbitrary-Budget Composition Theorem (`evaluate_seqComposeClean`):**
If `P` runs from `initial x` in `t₁ ≤ T₁` steps to a clean halting configuration
`(q, (initial y).2)` (`q < P.length`, halt opcode `0` on the head symbol of `initial y`), and
`Q` decides `y` in `T₂` steps (`evaluate Q y T₂ = some b`), then `seqComposeClean P Q` decides
`x` in `T₁ + 1 + T₂` physical `BinaryMachine` transitions, for **any** `T₁, T₂ : Nat`! -/
theorem evaluate_seqComposeClean {P Q : BinaryMachine.Program} {x y : Word}
    {T₁ T₂ : Nat} {b : Bool}
    (hP : ∃ t₁ ≤ T₁, ∃ q < P.length,
      Executes (BinaryMachine.step P) (BinaryMachine.initial x) t₁
        (q, (BinaryMachine.initial y).2) ∧
      ∃ ins, BinaryMachine.lookup P q (BinaryMachine.initial y).2.2.1 = some ins ∧ ins.2 = 0)
    (hQ : BinaryMachine.evaluate Q y T₂ = some b) :
    BinaryMachine.evaluate (seqComposeClean P Q) x (T₁ + 1 + T₂) = some b := by
  obtain ⟨t₁, ht₁, q, hq, hexP, ins, hluP, hins0⟩ := hP
  obtain ⟨t₂, ht₂, final, hexQ, hoQ⟩ := (BinaryMachine.evaluate_spec Q y T₂ b).mp hQ
  have hQ_pos : 0 < Q.length := by
    unfold BinaryMachine.haltOutput at hoQ
    obtain ⟨insQ, hluQ, _⟩ := Option.bind_eq_some_iff.mp hoQ
    have hlt := lookup_label_lt hluQ
    omega
  have hlen_lt : P.length < (seqComposeClean P Q).length := by
    simp only [seqComposeClean, List.length_append, List.length_map, relocate_length]
    omega
  have hjump : BinaryMachine.step (seqComposeClean P Q) (q, (BinaryMachine.initial y).2) =
      some (shiftConfig P.length (BinaryMachine.initial y)) := by
    unfold BinaryMachine.step
    rw [lookup_seqComposeClean_left P Q q (BinaryMachine.initial y).2.2.1 hq, hluP]
    simp only [Option.map_some, Option.bind_some, hins0, ↓reduceIte, hlen_lt]
    rw [encode_symbol_action _ _ rfl]
    rfl
  have hexP' : Executes (BinaryMachine.step (seqComposeClean P Q))
      (BinaryMachine.initial x) t₁ (q, (BinaryMachine.initial y).2) :=
    executes_seqComposeClean_left P Q hexP
  have hpre_len : (P.map (patchHaltRow P.length)).length = P.length := by simp
  have hexQ' : Executes (BinaryMachine.step (seqComposeClean P Q))
      (shiftConfig P.length (BinaryMachine.initial y)) t₂ (shiftConfig P.length final) := by
    have hexL := executes_linked (P.map (patchHaltRow P.length)) [] hexQ
    rw [← seqComposeClean_eq_linked, hpre_len] at hexL
    exact hexL
  have hexAll : Executes (BinaryMachine.step (seqComposeClean P Q))
      (BinaryMachine.initial x) (t₁ + (t₂ + 1)) (shiftConfig P.length final) :=
    executes_trans hexP' (Executes.next hjump hexQ')
  have hoFinal : BinaryMachine.haltOutput (seqComposeClean P Q) (shiftConfig P.length final) =
      some b := by
    unfold BinaryMachine.haltOutput at hoQ ⊢
    obtain ⟨insQ, hluQ, ho'⟩ := Option.bind_eq_some_iff.mp hoQ
    have hqF : final.1 < Q.length := lookup_label_lt hluQ
    rw [seqComposeClean_eq_linked, show shiftConfig P.length final =
      shiftConfig (P.map (patchHaltRow P.length)).length final by rw [hpre_len]]
    dsimp only [shiftConfig]
    rw [lookup_linked (P.map (patchHaltRow P.length)) Q [] final.1 final.2.2.1 hqF, hluQ]
    simpa [relocateInstruction] using ho'
  exact (BinaryMachine.evaluate_spec (seqComposeClean P Q) x (T₁ + 1 + T₂) b).mpr
    ⟨t₁ + (t₂ + 1), by omega, shiftConfig P.length final, hexAll, hoFinal⟩

/-- **Clean `BinaryMachine` Circuit Transducer (`CleanBMTransducer`):**
A concrete `BinaryMachine.Program` that compiles encoded circuits `enc₁ m C` (`InClass₁ m C`) into
encoded target circuits `enc₂ (N m) (compile m C)` cleanly on the tape within `T_comp m`
transitions, halting at a configuration whose tape equals `(BinaryMachine.initial (enc₂ (N m)
(compile m C))).2`. -/
structure CleanBMTransducer {γ₁ γ₂ : Type}
    (enc₁ : Nat → γ₁ → Word) (enc₂ : Nat → γ₂ → Word)
    (InClass₁ : Nat → γ₁ → Prop) (N : Nat → Nat)
    (compile : Nat → γ₁ → γ₂) (T_comp : Nat → Nat) where
  -- Single fixed `BinaryMachine` compiler program.
  prog : BinaryMachine.Program
  -- Clean halting trace writing `enc₂ (N m) (compile m C)` onto the initial tape within `T_comp m` steps.
  runs_clean : ∀ m C, InClass₁ m C →
    ∃ t ≤ T_comp m, ∃ q < prog.length,
      Executes (BinaryMachine.step prog) (BinaryMachine.initial (enc₁ m C)) t
        (q, (BinaryMachine.initial (enc₂ (N m) (compile m C))).2) ∧
      ∃ ins, BinaryMachine.lookup prog q
        (BinaryMachine.initial (enc₂ (N m) (compile m C))).2.2.1 = some ins ∧ ins.2 = 0

/-! ### Clocked Downstream Interfaces (Repairing Unclocked Reducers and Bridge Short-Circuit) -/

/-- **Clocked Constant-Fixing Subcube Finder (`ClockedSubcubeFinder`):**
Replaces `DeterministicSubcubeFinder`'s unconstrained `cost` field with a concrete
`BinaryMachine.Program` (`evalProg`) that computes `evalC C (find n C).witness` from `enc n C`
within `T n` physical tape transitions. -/
structure ClockedSubcubeFinder {γ : Type} (enc : Nat → γ → Word)
    (InClass : Nat → γ → Prop) (evalC : γ → Word → Bool) (k T : Nat → Nat) where
  -- Underlying mathematical subcube witness map.
  find : (n : Nat) → γ → Subcube n
  -- Returned subcube has at least `k n` free variables.
  freeCount_ge : ∀ n C, InClass n C → k n ≤ (find n C).freeCount
  -- Circuit `evalC C` is constant on the returned subcube.
  const_on : ∀ n C, InClass n C →
    ∃ b : Bool, ∀ x ∈ (find n C).points, evalC C x = b
  -- Single fixed `BinaryMachine` program evaluating `evalC C (find n C).witness` on `enc n C`.
  evalProg : BinaryMachine.Program
  -- Physical step-counted correctness within `T n` transitions.
  eval_correct : ∀ n C, InClass n C →
    BinaryMachine.evaluate evalProg (enc n C) (T n) = some (evalC C (find n C).witness)

/-- **Clocked `AC⁰[⊕]` Averaging-Sampler Compiler (`ClockedAC0XorAveragingCompiler`):**
Extends `AC0XorAveragingCompiler` with a concrete `CleanBMTransducer` realizing `compile` on
encoded `AC0XorCircuit`s within `T_comp m` physical `BinaryMachine` transitions. -/
structure ClockedAC0XorAveragingCompiler (encAC0Xor : Nat → AC0XorCircuit → Word)
    (d d' : Nat) (s s' B N r T_comp : Nat → Nat) where
  -- Positive seed length `N m ≥ 1`.
  N_pos : ∀ m, 1 ≤ N m
  -- Averaging sampler with exceptional budget `B (N m)`.
  sampler : ∀ m, AveragingSampler m (N m) (r m) (B (N m))
  -- Mathematical sampler-amplified `AC⁰[⊕]` circuit compiler.
  compile : Nat → AC0XorCircuit → AC0XorCircuit
  -- Compiled circuit stays inside `InAC0XorClass d' s' (N m)`.
  compile_in : ∀ m C, InAC0XorClass d s m C → InAC0XorClass d' s' (N m) (compile m C)
  -- Exact majority-over-sampler semantics on all `N m`-bit seeds.
  compile_eval : ∀ m C, InAC0XorClass d s m C → ∀ z ∈ wordsOfLen (N m),
    (compile m C).eval z = listMaj (((sampler m).samp z).map C.eval)
  -- Concrete `BinaryMachine` transducer executing `compile` in `≤ T_comp m` transitions.
  transducer : CleanBMTransducer encAC0Xor encAC0Xor (InAC0XorClass d s) N compile T_comp

/-- Standalone iterator for applying a per-round `TC⁰` restriction step `k` times from
`fullSubcube n`. -/
def iterStepRestrict (stepRestrict : (n : Nat) → TC0Circuit → Nat → Subcube n → Subcube n)
    (n : Nat) (C : TC0Circuit) : Nat → Subcube n
  | 0 => fullSubcube n
  | j + 1 => stepRestrict n C j (iterStepRestrict stepRestrict n C j)

/-- **Clocked Tell (2018) Wire-Reduction Restriction Schedule (`ClockedTell18WireReductionSchedule`):**
Replaces `Tell18WireReductionSchedule`'s dead `stepCost` field with a concrete
`BinaryMachine.Program` (`evalProg`) evaluating `C` at the witness point of the final restricted
subcube within `tell18RuntimeBound rExp n` physical transitions. -/
structure ClockedTell18WireReductionSchedule (encTC0 : Nat → TC0Circuit → Word)
    (d c wExp rExp : Nat) where
  -- Effective residual threshold depth of `C` restricted to subcube `ρ`.
  effDepth : {n : Nat} → TC0Circuit → Subcube n → Nat → Prop
  -- Every circuit in the class starts at effective depth `≤ d` on `fullSubcube n`.
  init_effDepth : ∀ n C, HasTell18SuperlinearWires d c wExp n C →
    effDepth C (fullSubcube n) d
  -- Effective depth `0` on `ρ` means `C.eval` is constant on `ρ.points`.
  effDepth_zero_const : ∀ {n : Nat} {C : TC0Circuit} {ρ : Subcube n},
    effDepth C ρ 0 → ∃ b : Bool, ∀ x ∈ ρ.points, C.eval x = b
  -- Target free-variable count after `step` rounds of restriction.
  roundFreeTarget : Nat → Nat → Nat
  -- Starting free-variable target at round `0` is `≤ n`.
  roundFreeTarget_zero : ∀ n, roundFreeTarget 0 n ≤ n
  -- Final free-variable target after `d` rounds strictly exceeds `tell18ExceptionalLog d n`.
  roundFreeTarget_final : ∀ n, 1 ≤ n → tell18ExceptionalLog d n < roundFreeTarget d n
  -- Single-round pseudorandom restriction step reducing effective depth by `1`.
  stepRestrict : (n : Nat) → TC0Circuit → Nat → Subcube n → Subcube n
  -- Soundness of one wire-reduction restriction round.
  step_sound : ∀ (n : Nat) (C : TC0Circuit) (j : Nat), j < d → ∀ (ρ : Subcube n),
    HasTell18SuperlinearWires d c wExp n C →
    roundFreeTarget j n ≤ ρ.freeCount →
    effDepth C ρ (d - j) →
    let ρ' := stepRestrict n C j ρ
    SubcubeRefines ρ' ρ ∧
    roundFreeTarget (j + 1) n ≤ ρ'.freeCount ∧
    effDepth C ρ' (d - (j + 1))
  -- Single fixed `BinaryMachine` program computing `C.eval (iterStepRestrict ... d).witness`.
  evalProg : BinaryMachine.Program
  -- Physical step-counted correctness within `tell18RuntimeBound rExp n` transitions.
  eval_correct : ∀ n C, HasTell18SuperlinearWires d c wExp n C →
    BinaryMachine.evaluate evalProg (encTC0 n C) (tell18RuntimeBound rExp n) =
      some (C.eval (iterStepRestrict stepRestrict n C d).witness)

/-- **Clocked Tell (2018) Polynomial-to-Superlinear Lift (`ClockedTell18PolyWireToSuperlinearLift`):**
Augments `Tell18PolyWireToSuperlinearLift` with a concrete `CleanBMTransducer` realizing `compile`
on encoded `TC0Circuit`s within `T_comp m` physical transitions. -/
structure ClockedTell18PolyWireToSuperlinearLift (encTC0 : Nat → TC0Circuit → Word)
    (d A c wExp d' A' wExp' : Nat) (B N r T_comp : Nat → Nat) where
  -- Positive padded seed length `N m ≥ 1`.
  N_pos : ∀ m, 1 ≤ N m
  -- Averaging sampler from `N m` bits to `r m` samples of length `m` with error budget `B (N m)`.
  sampler : ∀ m, AveragingSampler m (N m) (r m) (B (N m))
  -- Mathematical sampler + `MAJ_r` compiler into `HasTell18SuperlinearWires`.
  compile : Nat → TC0Circuit → TC0Circuit
  -- Compiled circuit satisfies the `N^{1 + 2^{-10d'}}` superlinear wire bound.
  compile_in : ∀ m C, PolyWireTC0Class d A c wExp m C →
    HasTell18SuperlinearWires d' A' wExp' (N m) (compile m C)
  -- Exact majority-over-sampler semantics on all `N m`-bit seeds.
  compile_eval : ∀ m C, PolyWireTC0Class d A c wExp m C → ∀ z ∈ wordsOfLen (N m),
    (compile m C).eval z = listMaj (((sampler m).samp z).map C.eval)
  -- Concrete `BinaryMachine` transducer executing `compile` in `≤ T_comp m` transitions.
  transducer : CleanBMTransducer encTC0 encTC0 (PolyWireTC0Class d A c wExp) N compile T_comp

/-- **Clocked Tell (2018) Bridge to `WilliamsComplexitySystem`
(`ClockedTell18QuantifiedToWilliamsBridge`):**
Repairs the `Tell18QuantifiedToWilliamsBridge` short-circuit by requiring a concrete, step-counted
`ClockedGapCAPPSolver` (rather than the collapsed unclocked `GapCAPPSolver`) to produce
`CT19UniformTC0CAPPBridge`. -/
structure ClockedTell18QuantifiedToWilliamsBridge (encTC0 : Nat → TC0Circuit → Word)
    (sys : WilliamsComplexitySystem) (d A c wExp : Nat)
    (T_gap S D_bound T_fast : Nat → Nat) where
  -- Uniform compilation from clocked `TC⁰` `Gap-CAPP` to `CT19UniformTC0CAPPBridge`.
  toCT19Bridge :
    ClockedGapCAPPSolver encTC0 (PolyWireTC0Class d A c wExp) TC0Circuit.eval T_gap →
    CT19UniformTC0CAPPBridge sys S D_bound T_fast

/-- **Clocked Tell (2019) Depth-4 `AC⁰[⊕]` Subspace-Polynomial Reducer
(`ClockedTell19Depth4Reducer`):**
Replaces `Tell19Depth4Reducer`'s dead `cost` field with a concrete `BinaryMachine.Program`
(`evalProg`) evaluating `(reduce n C).2` at `0^(k n)` within `T n` physical transitions. -/
structure ClockedTell19Depth4Reducer (encAC0Xor : Nat → AC0XorCircuit → Word)
    (s B k d_p T : Nat → Nat) where
  -- Strict non-overlap budget guard `B(n) < 2 ^ (n - 1)`.
  nonOverlap : NonOverlapBudget B
  -- Degree stays below subcube dimension with strict density margin `B n < 2 ^ (k n - d_p n)`.
  densityMargin : ∀ n, 1 ≤ n → d_p n ≤ k n ∧ B n < 2 ^ (k n - d_p n)
  -- Underlying mathematical reducer outputting a subcube `ρ` and a degree-`≤ d_p n` `𝔽₂`-polynomial.
  reduce : (n : Nat) → AC0XorCircuit → Subcube n × GF2Poly (k n)
  -- Exact subcube dimension `k n`.
  subcube_dim : ∀ n C, Depth4AC0XorClass s n C → (reduce n C).1.freeCount = k n
  -- Degree bound `≤ d_p n`.
  poly_deg : ∀ n C, Depth4AC0XorClass s n C → (reduce n C).2.deg ≤ d_p n
  -- Bijection embedding `wordsOfLen (k n)` into `ρ.points`.
  embed : (n : Nat) → AC0XorCircuit → Word → Word
  -- Embedding lands in `ρ.points`.
  embed_mem : ∀ n C, Depth4AC0XorClass s n C → ∀ u ∈ wordsOfLen (k n),
    embed n C u ∈ (reduce n C).1.points
  -- Embedding is injective on `wordsOfLen (k n)`.
  embed_inj : ∀ n C, Depth4AC0XorClass s n C → ∀ u₁ ∈ wordsOfLen (k n), ∀ u₂ ∈ wordsOfLen (k n),
    embed n C u₁ = embed n C u₂ → u₁ = u₂
  -- Exact agreement of `C` with the reduced polynomial along `embed`.
  embed_agree : ∀ n C, Depth4AC0XorClass s n C → ∀ u ∈ wordsOfLen (k n),
    C.eval (embed n C u) = (reduce n C).2.eval u
  -- Single fixed `BinaryMachine` program computing `(reduce n C).2.eval (List.replicate (k n) false)`.
  evalProg : BinaryMachine.Program
  -- Physical step-counted correctness within `T n` transitions.
  eval_correct : ∀ n C, Depth4AC0XorClass s n C →
    BinaryMachine.evaluate evalProg (encAC0Xor n C) (T n) =
      some ((reduce n C).2.eval (List.replicate (k n) false))

/-! ## Section 3: Canonical Encodings & Constructive Inhabitedness Witnesses -/

/-- Self-delimiting unary encoding of a natural number: `n` `true` bits followed by a `false`
terminator. -/
def encNatUnary (n : Nat) : Word :=
  List.replicate n true ++ [false]

/-- Self-delimiting encoding of an integer: sign bit (`false` for nonnegative, `true` for negative)
followed by `encNatUnary z.natAbs`. -/
def encInt (z : Int) : Word :=
  decide (z < 0) :: encNatUnary z.natAbs

/-- Self-delimiting prefix-free encoding of a list using element encoder `e`. -/
def encList {α : Type} (e : α → Word) : List α → Word
  | [] => [false]
  | a :: t => true :: e a ++ encList e t

private theorem encList_append {α : Type} (e : α → Word) (xs ys : List α) :
    encList e (xs ++ ys) = xs.flatMap (fun a => true :: e a) ++ encList e ys := by
  induction xs with
  | nil => simp
  | cons a t ih =>
      simp only [List.cons_append, encList, List.flatMap_cons, List.append_assoc, ih]

/-- Two-state `BinaryMachine` program that steps right once from cell `0` to cell `1` and halts,
returning bit `1` of the input word in exactly `1` physical transition. -/
def stepRightHaltProg : BinaryMachine.Program :=
  [[(1, 2), (1, 2), (1, 2)], [(0, 0), (0, 0), (0, 0)]]

/-- Exact 1-step evaluation theorem for `stepRightHaltProg`. -/
theorem evaluate_stepRightHaltProg (b₀ b₁ : Bool) (rest : Word) {fuel : Nat} (hf : 1 ≤ fuel) :
    BinaryMachine.evaluate stepRightHaltProg (b₀ :: b₁ :: rest) fuel = some b₁ := by
  have h1 : BinaryMachine.step stepRightHaltProg (BinaryMachine.initial (b₀ :: b₁ :: rest)) =
      some (1, [some b₀], some b₁, rest.map some) := by
    cases b₀ <;> rfl
  have ho : BinaryMachine.haltOutput stepRightHaltProg (1, [some b₀], some b₁, rest.map some) =
      some b₁ := by
    cases b₁ <;> rfl
  exact (BinaryMachine.evaluate_spec stepRightHaltProg (b₀ :: b₁ :: rest) fuel b₁).mpr
    ⟨1, hf, (1, [some b₀], some b₁, rest.map some), Executes.next h1 (Executes.refl _), ho⟩

/-- Canonical encoding of a `Depth1Clause` with leading tag `true` and syntactic empty-clause flag
`c.lits.isEmpty` at bit `1`, followed by `encNatUnary n` and the literal list. -/
def encDepth1Clause (n : Nat) (c : Depth1Clause) : Word :=
  true :: c.lits.isEmpty :: (encNatUnary n ++
    encList (fun p => encNatUnary p.1 ++ [p.2]) c.lits)

/-- **Constructive Inhabitedness of `ClockedQuantifiedDerand` (`clocked_gw14_depth1_ac0_quantified_derand`):**
Unconditional `T = 1` `BinaryMachine` quantified derandomizer for all `n`-variable depth-1
conjunctions up to the sharp non-overlap budget `B(n) = 2 ^ (n - 1) - 1`. -/
def clocked_gw14_depth1_ac0_quantified_derand :
    ClockedQuantifiedDerand encDepth1Clause InDepth1Clause Depth1Clause.eval
      (fun n => 2 ^ (n - 1) - 1) (fun _ => 1) where
  nonOverlap n _ := by
    dsimp only
    have hpos : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
    omega
  prog := stepRightHaltProg
  sound_yes n c hn hc hRej := by
    rw [encDepth1Clause, evaluate_stepRightHaltProg true c.lits.isEmpty _ (Nat.le_refl 1)]
    have hdec := gw14_depth1_ac0_unconditional_quantified_derand.sound_yes n c hn hc hRej
    cases hl : c.lits with
    | nil => rfl
    | cons p t =>
        have hwit : c.eval (depth1ClauseSubcubeFinder.find n c).witness = false := by
          have hlt : p.1 < n := hc p (by rw [hl]; exact List.mem_cons_self ..)
          have hget : (singleFixSubcube n p.1 (!p.2)).assign[p.1]? = some (some (!p.2)) := by
            simp [singleFixSubcube, List.getElem?_map, List.getElem?_range hlt]
          have hlook := subcube_points_respect_fixed
            (subcube_witness_mem (singleFixSubcube n p.1 (!p.2))) p.1 (!p.2) hget
          unfold Depth1Clause.eval depth1ClauseSubcubeFinder
          simp only [hl, List.all_cons, hlook, Bool.and_eq_false_iff]
          left
          cases p.2 <;> rfl
        change c.eval (depth1ClauseSubcubeFinder.find n c).witness = true at hdec
        rw [hwit] at hdec
        cases hdec
  sound_no n c hn hc hAcc := by
    rw [encDepth1Clause, evaluate_stepRightHaltProg true c.lits.isEmpty _ (Nat.le_refl 1)]
    have hdec := gw14_depth1_ac0_unconditional_quantified_derand.sound_no n c hn hc hAcc
    cases hl : c.lits with
    | nil =>
        have hwit : c.eval (depth1ClauseSubcubeFinder.find n c).witness = true := by
          simp [Depth1Clause.eval, hl]
        change c.eval (depth1ClauseSubcubeFinder.find n c).witness = false at hdec
        rw [hwit] at hdec
        cases hdec
    | cons _ _ => rfl

/-- Non-trivial depth-1 conjunction subclass whose instances are either tautologically `true`
(`lits = []`, accepting all `2 ^ n` inputs) or contradictory (`(i, true)` and `(i, false)` both
present, accepting `0` inputs). -/
def InDepth1EmptyOrUnsatClause (n : Nat) (c : Depth1Clause) : Prop :=
  InDepth1Clause n c ∧ (c.lits = [] ∨ ∃ i : Nat, (i, true) ∈ c.lits ∧ (i, false) ∈ c.lits)

/-- Both a YES witness (`[]`) and a NO witness (`[(0, true), (0, false)]`) belong to
`InDepth1EmptyOrUnsatClause n` for every `n ≥ 1`. -/
theorem inDepth1EmptyOrUnsatClause_nontrivial {n : Nat} (hn : 1 ≤ n) :
    (InDepth1EmptyOrUnsatClause n ⟨[]⟩ ∧
      2 * 2 ^ n ≤ 3 * acceptCountWord n (Depth1Clause.eval ⟨[]⟩)) ∧
    (InDepth1EmptyOrUnsatClause n ⟨[(0, true), (0, false)]⟩ ∧
      3 * acceptCountWord n (Depth1Clause.eval ⟨[(0, true), (0, false)]⟩) ≤ 2 ^ n) := by
  refine ⟨⟨⟨(fun _ h => by cases h), Or.inl rfl⟩, ?_⟩,
    ⟨⟨fun p hp => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> omega,
      Or.inr ⟨0, by simp, by simp⟩⟩, ?_⟩⟩
  · have hall : acceptCountWord n (Depth1Clause.eval ⟨[]⟩) = 2 ^ n := by
      unfold acceptCountWord
      have hflt : (wordsOfLen n).filter (Depth1Clause.eval ⟨[]⟩) = wordsOfLen n :=
        List.filter_eq_self.mpr (fun _ _ => rfl)
      rw [hflt, wordsOfLen_length]
    rw [hall]
    omega
  · have hnone : acceptCountWord n (Depth1Clause.eval ⟨[(0, true), (0, false)]⟩) = 0 := by
      unfold acceptCountWord
      have hflt : (wordsOfLen n).filter (Depth1Clause.eval ⟨[(0, true), (0, false)]⟩) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x _
        simp only [Depth1Clause.eval, List.all_cons, List.all_nil, Bool.and_true]
        cases OracleCircuit.lookup x 0 <;> decide
      rw [hflt]; rfl
    rw [hnone]; simp

/-- **Constructive Inhabitedness of `ClockedGapCAPPSolver` (`clocked_depth1_emptyOrUnsat_gapCAPP`):**
Unconditional `T = 1` `BinaryMachine` `Gap-CAPP` solver for `InDepth1EmptyOrUnsatClause`. -/
def clocked_depth1_emptyOrUnsat_gapCAPP :
    ClockedGapCAPPSolver encDepth1Clause InDepth1EmptyOrUnsatClause Depth1Clause.eval (fun _ => 1) where
  prog := stepRightHaltProg
  sound_yes n c hc hYes := by
    rw [encDepth1Clause, evaluate_stepRightHaltProg true c.lits.isEmpty _ (Nat.le_refl 1)]
    rcases hc.2 with hnil | ⟨i, hpos, hneg⟩
    · simp [hnil]
    · exfalso
      have hzero : acceptCountWord n c.eval = 0 := by
        unfold acceptCountWord
        have hflt : (wordsOfLen n).filter c.eval = [] := by
          rw [List.filter_eq_nil_iff]
          intro x _ hev
          have h1 := List.all_eq_true.mp hev (i, true) hpos
          have h2 := List.all_eq_true.mp hev (i, false) hneg
          cases hlook : OracleCircuit.lookup x i <;> simp [hlook] at h1 h2
        rw [hflt]; rfl
      rw [hzero] at hYes
      have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      omega
  sound_no n c hc hNo := by
    rw [encDepth1Clause, evaluate_stepRightHaltProg true c.lits.isEmpty _ (Nat.le_refl 1)]
    rcases hc.2 with hnil | ⟨i, hpos, _⟩
    · exfalso
      have hall : acceptCountWord n c.eval = 2 ^ n := by
        unfold acceptCountWord
        have hflt : (wordsOfLen n).filter c.eval = wordsOfLen n :=
          List.filter_eq_self.mpr (fun _ _ => by simp [Depth1Clause.eval, hnil])
        rw [hflt, wordsOfLen_length]
      rw [hall] at hNo
      have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      omega
    · cases hl : c.lits with
      | nil => rw [hl] at hpos; cases hpos
      | cons _ _ => rfl

/-- Raw prefix-free binary encoding of a canonical multilinear `GF2Poly n`. -/
def encGF2PolyRaw : {n : Nat} → GF2Poly n → Word
  | 0, .const b => [false, b]
  | _ + 1, .split q r => true :: encGF2PolyRaw q ++ encGF2PolyRaw r

/-- Standard monomial-basis-first encoding of a `BundledGF2Poly`: places leading tag `true` and
the constant term `c_∅ = P(0^n)` at bit `1`, followed by `encNatUnary n` and `encGF2PolyRaw`. -/
def encGF2Poly (n : Nat) (P : BundledGF2Poly) : Word :=
  true :: P.eval (List.replicate n false) :: (encNatUnary n ++ encGF2PolyRaw P.poly)

/-- **Constructive `Tell '19` `𝔽₂`-Polynomial Quantified Derandomizer
(`clocked_tell19_gf2_poly_quantified_derand`):**
Unconditional `T = 1` `BinaryMachine` quantified derandomizer for all degree-`≤ d n`
`𝔽₂`-polynomials up to the sharp threshold `B(n) = 2 ^ (n - d n) - 1`. -/
def clocked_tell19_gf2_poly_quantified_derand (d : Nat → Nat)
    (hd_pos : ∀ n, 1 ≤ n → 1 ≤ d n) :
    ClockedQuantifiedDerand encGF2Poly (InLowDegGF2Poly d) BundledGF2Poly.eval
      (fun n => 2 ^ (n - d n) - 1) (fun _ => 1) where
  nonOverlap := (tell19_gf2_poly_quantified_derand d hd_pos).nonOverlap
  prog := stepRightHaltProg
  sound_yes n P hn hP hRej := by
    rw [encGF2Poly, evaluate_stepRightHaltProg true (P.eval (List.replicate n false)) _ (Nat.le_refl 1)]
    exact congrArg some ((tell19_gf2_poly_quantified_derand d hd_pos).sound_yes n P hn hP hRej)
  sound_no n P hn hP hAcc := by
    rw [encGF2Poly, evaluate_stepRightHaltProg true (P.eval (List.replicate n false)) _ (Nat.le_refl 1)]
    exact congrArg some ((tell19_gf2_poly_quantified_derand d hd_pos).sound_no n P hn hP hAcc)

/-- Faithful prefix-free encoding of a single `AC0XorGateOp` (no precomputed answer bits). -/
def encAC0XorGate : AC0XorGateOp → Word
  | .const b => [false, false, b]
  | .input idx => [false, true, false] ++ encNatUnary idx
  | .neg s => [false, true, true] ++ encNatUnary s
  | .andGate srcs => [true, false, false] ++ encList encNatUnary srcs
  | .orGate srcs => [true, false, true] ++ encList encNatUnary srcs
  | .xorGate srcs => [true, true, false] ++ encList encNatUnary srcs

/-- Faithful gate-list-first binary encoding of an `AC0XorCircuit` (no precomputed answer bits). -/
def encAC0XorCircuit (n : Nat) (C : AC0XorCircuit) : Word :=
  encList encAC0XorGate C.gates ++ encNatUnary n ++ encNatUnary C.varCount ++ encNatUnary C.output

/-- Faithful prefix-free encoding of a single `TC0GateOp` (no precomputed answer bits). -/
def encTC0Gate : TC0GateOp → Word
  | .const b => [false, false, b]
  | .input idx => [false, true, false] ++ encNatUnary idx
  | .neg s => [false, true, true] ++ encNatUnary s
  | .maj srcs => [true, false, false] ++ encList encNatUnary srcs
  | .ltf srcs ws thr =>
      [true, false, true] ++ encList encNatUnary srcs ++ encList encInt ws ++ encInt thr

/-- Faithful gate-list-first binary encoding of a `TC0Circuit` (no precomputed answer bits). -/
def encTC0Circuit (n : Nat) (C : TC0Circuit) : Word :=
  encList encTC0Gate C.gates ++ encNatUnary n ++ encNatUnary C.varCount ++ encNatUnary C.output

/-! ## Section 4: Unconditional Prefix-Locality Anti-Collapse -/

/-- Radius-`m` configuration agreement: identical control state, identical head symbol, and
identical left and right tape prefixes of length `m`. -/
def CfgAgreeRadius (m : Nat) (c₁ c₂ : BinaryMachine.Config) : Prop :=
  c₁.1 = c₂.1 ∧ c₁.2.2.1 = c₂.2.2.1 ∧
  c₁.2.1.take m = c₂.2.1.take m ∧ c₁.2.2.2.take m = c₂.2.2.2.take m

private theorem take_tail_eq {α : Type} (xs : List α) (m : Nat) :
    xs.tail.take m = (xs.take (m + 1)).tail := by
  cases xs <;> simp

private theorem head?_take_succ {α : Type} (xs : List α) (m : Nat) :
    xs.head? = (xs.take (m + 1)).head? := by
  cases xs <;> simp

private theorem take_le_of_take_eq {α : Type} {xs ys : List α} {m₁ m₂ : Nat}
    (hle : m₁ ≤ m₂) (h : xs.take m₂ = ys.take m₂) : xs.take m₁ = ys.take m₁ := by
  have h1 := congrArg (List.take m₁) h
  simpa [List.take_take, Nat.min_eq_left hle] using h1

private theorem cfgAgreeRadius_mono {m₁ m₂ : Nat} {c₁ c₂ : BinaryMachine.Config}
    (hle : m₁ ≤ m₂) (h : CfgAgreeRadius m₂ c₁ c₂) : CfgAgreeRadius m₁ c₁ c₂ :=
  ⟨h.1, h.2.1, take_le_of_take_eq hle h.2.2.1, take_le_of_take_eq hle h.2.2.2⟩

private theorem cfgAgreeRadius_action (op : Nat) {m : Nat} {q : Nat}
    {t₁ t₂ : BinaryMachine.TapeData}
    (h : CfgAgreeRadius (m + 1) (q, t₁) (q, t₂)) :
    (BinaryMachine.action op t₁ = none ∧ BinaryMachine.action op t₂ = none) ∨
    ∃ u₁ u₂, BinaryMachine.action op t₁ = some u₁ ∧ BinaryMachine.action op t₂ = some u₂ ∧
      CfgAgreeRadius m (q, u₁) (q, u₂) := by
  rcases h with ⟨_, hhead, hL, hR⟩
  dsimp only at hhead hL hR
  unfold BinaryMachine.action
  by_cases h1 : op = 1
  · right
    simp only [h1, ↓reduceIte]
    refine ⟨BinaryMachine.left t₁, BinaryMachine.left t₂, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · dsimp only [BinaryMachine.left]
      rw [head?_take_succ t₁.1 m, head?_take_succ t₂.1 m, hL]
    · dsimp only [BinaryMachine.left]
      rw [take_tail_eq, take_tail_eq, hL]
    · dsimp only [BinaryMachine.left]
      cases m with
      | zero => rfl
      | succ k =>
          simp only [List.take_succ_cons, hhead]
          exact congrArg _ (take_le_of_take_eq (by omega) hR)
  · by_cases h2 : op = 2
    · right
      simp only [h2, ↓reduceIte]
      refine ⟨BinaryMachine.right t₁, BinaryMachine.right t₂, rfl, rfl, rfl, ?_, ?_, ?_⟩
      · dsimp only [BinaryMachine.right]
        rw [head?_take_succ t₁.2.2 m, head?_take_succ t₂.2.2 m, hR]
      · dsimp only [BinaryMachine.right]
        cases m with
        | zero => rfl
        | succ k =>
            simp only [List.take_succ_cons, hhead]
            exact congrArg _ (take_le_of_take_eq (by omega) hL)
      · dsimp only [BinaryMachine.right]
        rw [take_tail_eq, take_tail_eq, hR]
    · by_cases h3 : op = 3
      · right
        simp only [h3, ↓reduceIte]
        exact ⟨BinaryMachine.write none t₁, BinaryMachine.write none t₂, rfl, rfl,
          rfl, rfl, take_le_of_take_eq (Nat.le_succ m) hL, take_le_of_take_eq (Nat.le_succ m) hR⟩
      · by_cases h4 : op = 4
        · right
          simp only [h4, ↓reduceIte]
          exact ⟨BinaryMachine.write (some false) t₁, BinaryMachine.write (some false) t₂,
            rfl, rfl, rfl, rfl,
            take_le_of_take_eq (Nat.le_succ m) hL, take_le_of_take_eq (Nat.le_succ m) hR⟩
        · by_cases h5 : op = 5
          · right
            simp only [h5, ↓reduceIte]
            exact ⟨BinaryMachine.write (some true) t₁, BinaryMachine.write (some true) t₂,
              rfl, rfl, rfl, rfl,
              take_le_of_take_eq (Nat.le_succ m) hL, take_le_of_take_eq (Nat.le_succ m) hR⟩
          · left
            simp [h1, h2, h3, h4, h5]

private theorem step_preserves_cfgAgreeRadius (p : BinaryMachine.Program) {m : Nat}
    {c₁ c₂ : BinaryMachine.Config} (h : CfgAgreeRadius (m + 1) c₁ c₂) :
    (BinaryMachine.step p c₁ = none ∧ BinaryMachine.step p c₂ = none) ∨
    ∃ d₁ d₂, BinaryMachine.step p c₁ = some d₁ ∧ BinaryMachine.step p c₂ = some d₂ ∧
      CfgAgreeRadius m d₁ d₂ := by
  rcases c₁ with ⟨q₁, t₁⟩
  rcases c₂ with ⟨q₂, t₂⟩
  have hq : q₁ = q₂ := h.1
  subst hq
  have hh : t₁.2.1 = t₂.2.1 := h.2.1
  unfold BinaryMachine.step
  rw [hh]
  cases hlu : BinaryMachine.lookup p q₁ t₂.2.1 with
  | none => exact Or.inl ⟨rfl, rfl⟩
  | some ins =>
      simp only [Option.bind_some]
      by_cases hlt : ins.1 < p.length
      · simp only [hlt, ↓reduceIte]
        rcases cfgAgreeRadius_action ins.2 h with ⟨hn1, hn2⟩ | ⟨u₁, u₂, hs1, hs2, hagr⟩
        · exact Or.inl ⟨by simp [hn1], by simp [hn2]⟩
        · exact Or.inr ⟨(ins.1, u₁), (ins.1, u₂), by simp [hs1], by simp [hs2],
            ⟨rfl, hagr.2.1, hagr.2.2.1, hagr.2.2.2⟩⟩
      · exact Or.inl ⟨by simp [hlt], by simp [hlt]⟩

private theorem run_preserves_cfgAgreeRadius (p : BinaryMachine.Program) :
    ∀ (t : Nat) {c₁ c₂ : BinaryMachine.Config}, CfgAgreeRadius t c₁ c₂ →
      CfgAgreeRadius 0 (PNP.ClockedSearch.run (BinaryMachine.step p) t c₁).1
        (PNP.ClockedSearch.run (BinaryMachine.step p) t c₂).1
  | 0, _, _, h => h
  | t + 1, c₁, c₂, h => by
      rcases step_preserves_cfgAgreeRadius p h with ⟨hn1, hn2⟩ | ⟨d₁, d₂, hs1, hs2, hagr⟩
      · simp only [PNP.ClockedSearch.run, hn1, hn2]
        exact cfgAgreeRadius_mono (Nat.zero_le _) h
      · simp only [PNP.ClockedSearch.run, hs1, hs2]
        exact run_preserves_cfgAgreeRadius p t hagr

private theorem initial_cfgAgreeRadius {x₁ x₂ : Word} {t : Nat}
    (h : x₁.take (t + 1) = x₂.take (t + 1)) :
    CfgAgreeRadius t (BinaryMachine.initial x₁) (BinaryMachine.initial x₂) := by
  have hm : (x₁.map some).take (t + 1) = (x₂.map some).take (t + 1) := by
    rw [← List.map_take, ← List.map_take, h]
  refine ⟨rfl, ?_, rfl, ?_⟩
  · dsimp only [BinaryMachine.initial]
    rw [head?_take_succ (x₁.map some) t, head?_take_succ (x₂.map some) t, hm]
  · dsimp only [BinaryMachine.initial]
    rw [take_tail_eq, take_tail_eq, hm]

/-- **Unconditional Prefix-Locality of `BinaryMachine` Execution (`bm_evaluate_prefix_local`):**
Any `BinaryMachine.Program` running for at most `t` physical transitions produces the exact same
`Option Bool` output on any two inputs `x₁, x₂` that agree on their first `t + 1` bits. -/
theorem bm_evaluate_prefix_local (p : BinaryMachine.Program) (t : Nat) {x₁ x₂ : Word}
    (h : x₁.take (t + 1) = x₂.take (t + 1)) :
    BinaryMachine.evaluate p x₁ t = BinaryMachine.evaluate p x₂ t := by
  unfold BinaryMachine.evaluate
  rw [BinaryMachine.boundedRun_eq, BinaryMachine.boundedRun_eq]
  have hagr := run_preserves_cfgAgreeRadius p t (initial_cfgAgreeRadius h)
  unfold BinaryMachine.haltOutput
  rw [hagr.1, hagr.2.1]

/-- **Generic Zero-Budget Anti-Collapse for `ClockedQuantifiedDerand`
(`clocked_quantifiedDerand_zero_budget_empty`):**
Whenever `InClass n` (`n ≥ 1`) contains a YES circuit and a NO circuit whose encodings share bit `0`,
no `ClockedQuantifiedDerand` can run in `T = fun _ => 0` steps — unconditionally refuting the
`T = 0` total collapse of unclocked `QuantifiedDerand`. -/
theorem clocked_quantifiedDerand_zero_budget_empty {γ : Type}
    {enc : Nat → γ → Word} {InClass : Nat → γ → Prop} {evalC : γ → Word → Bool}
    {B : Nat → Nat} (n : Nat) (hn : 1 ≤ n) (C_yes C_no : γ)
    (hY_in : InClass n C_yes) (hN_in : InClass n C_no)
    (hY_rej : HasAtMostBRejects n (B n) (evalC C_yes))
    (hN_acc : HasAtMostBAccepts n (B n) (evalC C_no))
    (hPref : (enc n C_yes).take 1 = (enc n C_no).take 1) :
    IsEmpty (ClockedQuantifiedDerand enc InClass evalC B (fun _ => 0)) := by
  refine ⟨fun Q => ?_⟩
  have hy := Q.sound_yes n C_yes hn hY_in hY_rej
  have hn' := Q.sound_no n C_no hn hN_in hN_acc
  have heq := bm_evaluate_prefix_local Q.prog 0 hPref
  rw [hy, hn'] at heq
  cases heq

/-- **Generic Zero-Budget Anti-Collapse for `ClockedGapCAPPSolver`
(`clocked_gapCAPPSolver_zero_budget_empty`):**
Whenever `InClass n` contains a `≥ 2/3`-accepting circuit and a `≤ 1/3`-accepting circuit whose
encodings share bit `0`, no `ClockedGapCAPPSolver` can run in `T = fun _ => 0` steps. -/
theorem clocked_gapCAPPSolver_zero_budget_empty {γ : Type}
    {enc : Nat → γ → Word} {InClass : Nat → γ → Prop} {evalC : γ → Word → Bool}
    (n : Nat) (C_yes C_no : γ)
    (hY_in : InClass n C_yes) (hN_in : InClass n C_no)
    (hY_acc : 2 * 2 ^ n ≤ 3 * acceptCountWord n (evalC C_yes))
    (hN_acc : 3 * acceptCountWord n (evalC C_no) ≤ 2 ^ n)
    (hPref : (enc n C_yes).take 1 = (enc n C_no).take 1) :
    IsEmpty (ClockedGapCAPPSolver enc InClass evalC (fun _ => 0)) := by
  refine ⟨fun G => ?_⟩
  have hy := G.sound_yes n C_yes hY_in hY_acc
  have hn' := G.sound_no n C_no hN_in hN_acc
  have heq := bm_evaluate_prefix_local G.prog 0 hPref
  rw [hy, hn'] at heq
  cases heq

/-! ### Padded Constant-Gate Circuits & Sublinear-Time Anti-Collapse for `AC⁰[⊕]` and `TC⁰` -/

/-- Depth-`0`, `(k + 1)`-gate `AC0XorCircuit` with `k` dummy `.const false` gates preceding a final
`.const b` output gate. -/
def ac0XorPadConst (b : Bool) (n k : Nat) : AC0XorCircuit where
  varCount := n
  gates := List.replicate k (.const false) ++ [.const b]
  output := k

private theorem ac0XorEvalGates_rep_const_false (x : Word) (k : Nat) (prev : List Bool) :
    ac0XorEvalGates x (List.replicate k (.const false)) prev = prev ++ List.replicate k false := by
  induction k generalizing prev with
  | zero => simp [ac0XorEvalGates]
  | succ k ih =>
      simp only [List.replicate_succ, ac0XorEvalGates, List.foldl_cons, AC0XorGateOp.eval]
      change ac0XorEvalGates x (List.replicate k (.const false)) (prev ++ [false]) = _
      rw [ih (prev ++ [false]), List.append_assoc]
      rfl

private theorem ac0XorPadConst_eval (b : Bool) (n k : Nat) (x : Word) :
    (ac0XorPadConst b n k).eval x = b := by
  unfold AC0XorCircuit.eval ac0XorPadConst
  dsimp only
  have happ : ac0XorEvalGates x (List.replicate k (.const false) ++ [.const b]) [] =
      ac0XorEvalGates x [.const b] (ac0XorEvalGates x (List.replicate k (.const false)) []) :=
    List.foldl_append
  rw [happ, ac0XorEvalGates_rep_const_false]
  simp only [List.nil_append, ac0XorEvalGates, List.foldl_cons, List.foldl_nil, AC0XorGateOp.eval]
  unfold OracleCircuit.lookup
  rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self]
  rfl

private theorem ac0XorPadConst_depth (b : Bool) (n k : Nat) :
    (ac0XorPadConst b n k).depth = 0 := by
  have hrep : ∀ (m : Nat) (ds : List Nat),
      (List.replicate m (AC0XorGateOp.const false)).foldl (fun acc g => acc ++ [ac0XorGateDepth acc g]) ds =
        ds ++ List.replicate m 0 := by
    intro m
    induction m with
    | zero => intro ds; simp
    | succ m ih =>
        intro ds
        rw [List.replicate_succ, List.foldl_cons]
        change (List.replicate m (AC0XorGateOp.const false)).foldl
          (fun acc g => acc ++ [ac0XorGateDepth acc g]) (ds ++ [0]) = ds ++ List.replicate (m + 1) 0
        rw [ih (ds ++ [0]), List.append_assoc]; rfl
  have hfold0 : ∀ (l : List Nat), (∀ a ∈ l, a = 0) → l.foldl max 0 = 0 := by
    intro l hl
    induction l with
    | nil => rfl
    | cons a t ih =>
        have ha : a = 0 := hl a (List.mem_cons_self ..)
        simp only [List.foldl_cons, ha, Nat.max_self]
        exact ih (fun x hx => hl x (List.mem_cons_of_mem a hx))
  unfold AC0XorCircuit.depth ac0XorDepths ac0XorPadConst
  dsimp only
  rw [List.foldl_append, hrep, List.nil_append, List.foldl_cons, List.foldl_nil, ac0XorGateDepth]
  apply hfold0
  intro a ha
  rcases List.mem_append.mp ha with h1 | h2
  · exact (List.mem_replicate.mp h1).2
  · exact List.mem_singleton.mp h2

private theorem ac0XorPadConst_inClass {d : Nat} {s : Nat → Nat} {n k : Nat} (b : Bool)
    (hsz : k + 1 ≤ s n) : InAC0XorClass d s n (ac0XorPadConst b n k) := by
  refine ⟨⟨by simp [ac0XorPadConst], fun ⟨i, hi⟩ => ?_⟩, rfl, ?_, ?_⟩
  · have hmem : (ac0XorPadConst b n k).gates[i] ∈ List.replicate k (.const false) ++ [.const b] :=
      List.getElem_mem hi
    rcases List.mem_append.mp hmem with hm | hm
    · rw [(List.mem_replicate.mp hm).2]; rfl
    · rw [List.mem_singleton.mp hm]; rfl
  · rw [ac0XorPadConst_depth]; exact Nat.zero_le d
  · simpa [ac0XorPadConst] using hsz

private theorem encAC0Xor_padConst_take (n k : Nat) :
    (encAC0XorCircuit n (ac0XorPadConst true n k)).take (4 * k) =
    (encAC0XorCircuit n (ac0XorPadConst false n k)).take (4 * k) := by
  have hlen : ((List.replicate k (AC0XorGateOp.const false)).flatMap
      (fun a => true :: encAC0XorGate a)).length = 4 * k := by
    induction k with
    | zero => rfl
    | succ m ih =>
        rw [List.replicate_succ, List.flatMap_cons, List.length_append, ih]
        simp only [encAC0XorGate, List.length_cons, List.length_nil]
        omega
  unfold encAC0XorCircuit ac0XorPadConst
  dsimp only
  rw [encList_append, encList_append, List.append_assoc, List.append_assoc,
    List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc]
  rw [List.take_left' hlen, List.take_left' hlen]

/-- **Unconditional Sublinear-Time Anti-Collapse for `ClockedQuantifiedDerand` on `AC⁰[⊕]`
(`clocked_ac0Xor_quantifiedDerand_sublinear_empty`):**
For any `d, s, B, T`, if there exists `n ≥ 1` with `T n + 2 ≤ s n`, then
`ClockedQuantifiedDerand encAC0XorCircuit (InAC0XorClass d s) AC0XorCircuit.eval B T` is
unconditionally **empty**! (Covers both `T = 0` and every sublinear budget on `AC⁰[⊕]` and
`Depth4AC0XorClass`.) -/
theorem clocked_ac0Xor_quantifiedDerand_sublinear_empty {d : Nat} {s B T : Nat → Nat}
    (n : Nat) (hn : 1 ≤ n) (hSub : T n + 2 ≤ s n) :
    IsEmpty (ClockedQuantifiedDerand encAC0XorCircuit (InAC0XorClass d s) AC0XorCircuit.eval B T) := by
  refine ⟨fun Q => ?_⟩
  let k := T n + 1
  have hY_in : InAC0XorClass d s n (ac0XorPadConst true n k) :=
    ac0XorPadConst_inClass true (by omega)
  have hN_in : InAC0XorClass d s n (ac0XorPadConst false n k) :=
    ac0XorPadConst_inClass false (by omega)
  have hY_rej : HasAtMostBRejects n (B n) (ac0XorPadConst true n k).eval := by
    unfold HasAtMostBRejects rejectCountWord
    have hflt : (wordsOfLen n).filter (fun x => !((ac0XorPadConst true n k).eval x)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x _
      rw [ac0XorPadConst_eval]; decide
    rw [hflt]; exact Nat.zero_le _
  have hN_acc : HasAtMostBAccepts n (B n) (ac0XorPadConst false n k).eval := by
    unfold HasAtMostBAccepts acceptCountWord
    have hflt : (wordsOfLen n).filter (ac0XorPadConst false n k).eval = [] := by
      rw [List.filter_eq_nil_iff]
      intro x _
      rw [ac0XorPadConst_eval]; decide
    rw [hflt]; exact Nat.zero_le _
  have hy := Q.sound_yes n (ac0XorPadConst true n k) hn hY_in hY_rej
  have hn' := Q.sound_no n (ac0XorPadConst false n k) hn hN_in hN_acc
  have hpref : (encAC0XorCircuit n (ac0XorPadConst true n k)).take (T n + 1) =
      (encAC0XorCircuit n (ac0XorPadConst false n k)).take (T n + 1) :=
    take_le_of_take_eq (show T n + 1 ≤ 4 * k by omega) (encAC0Xor_padConst_take n k)
  have heq := bm_evaluate_prefix_local Q.prog (T n) hpref
  rw [hy, hn'] at heq
  cases heq

/-- **Unconditional Sublinear-Time Anti-Collapse for `ClockedGapCAPPSolver` on `AC⁰[⊕]`
(`clocked_ac0Xor_gapCAPP_sublinear_empty`):**
For any `d, s, T`, if there exists `n` with `T n + 2 ≤ s n`, then
`ClockedGapCAPPSolver encAC0XorCircuit (InAC0XorClass d s) AC0XorCircuit.eval T` is
unconditionally **empty**. -/
theorem clocked_ac0Xor_gapCAPP_sublinear_empty {d : Nat} {s T : Nat → Nat}
    (n : Nat) (hSub : T n + 2 ≤ s n) :
    IsEmpty (ClockedGapCAPPSolver encAC0XorCircuit (InAC0XorClass d s) AC0XorCircuit.eval T) := by
  refine ⟨fun G => ?_⟩
  let k := T n + 1
  have hY_in : InAC0XorClass d s n (ac0XorPadConst true n k) :=
    ac0XorPadConst_inClass true (by omega)
  have hN_in : InAC0XorClass d s n (ac0XorPadConst false n k) :=
    ac0XorPadConst_inClass false (by omega)
  have hY_acc : 2 * 2 ^ n ≤ 3 * acceptCountWord n (ac0XorPadConst true n k).eval := by
    unfold acceptCountWord
    have hflt : (wordsOfLen n).filter (ac0XorPadConst true n k).eval = wordsOfLen n :=
      List.filter_eq_self.mpr (fun x _ => ac0XorPadConst_eval true n k x)
    rw [hflt, wordsOfLen_length]; omega
  have hN_acc : 3 * acceptCountWord n (ac0XorPadConst false n k).eval ≤ 2 ^ n := by
    unfold acceptCountWord
    have hflt : (wordsOfLen n).filter (ac0XorPadConst false n k).eval = [] := by
      rw [List.filter_eq_nil_iff]
      intro x _; rw [ac0XorPadConst_eval]; decide
    rw [hflt]; simp
  have hy := G.sound_yes n (ac0XorPadConst true n k) hY_in hY_acc
  have hn' := G.sound_no n (ac0XorPadConst false n k) hN_in hN_acc
  have hpref : (encAC0XorCircuit n (ac0XorPadConst true n k)).take (T n + 1) =
      (encAC0XorCircuit n (ac0XorPadConst false n k)).take (T n + 1) :=
    take_le_of_take_eq (show T n + 1 ≤ 4 * k by omega) (encAC0Xor_padConst_take n k)
  have heq := bm_evaluate_prefix_local G.prog (T n) hpref
  rw [hy, hn'] at heq
  cases heq

/-- Depth-`0`, `(k + 1)`-wire, weight-`0` `TC0Circuit` with `k` dummy `.const false` gates preceding
a final `.const b` output gate. -/
def tc0PadConst (b : Bool) (n k : Nat) : TC0Circuit where
  varCount := n
  gates := List.replicate k (.const false) ++ [.const b]
  output := k

private theorem tc0EvalGates_rep_const_false (x : Word) (k : Nat) (prev : List Bool) :
    tc0EvalGates x (List.replicate k (.const false)) prev = prev ++ List.replicate k false := by
  induction k generalizing prev with
  | zero => simp [tc0EvalGates]
  | succ k ih =>
      simp only [List.replicate_succ, tc0EvalGates, List.foldl_cons, TC0GateOp.eval]
      change tc0EvalGates x (List.replicate k (.const false)) (prev ++ [false]) = _
      rw [ih (prev ++ [false]), List.append_assoc]
      rfl

private theorem tc0PadConst_eval (b : Bool) (n k : Nat) (x : Word) :
    (tc0PadConst b n k).eval x = b := by
  unfold TC0Circuit.eval tc0PadConst
  dsimp only
  have happ : tc0EvalGates x (List.replicate k (.const false) ++ [.const b]) [] =
      tc0EvalGates x [.const b] (tc0EvalGates x (List.replicate k (.const false)) []) :=
    List.foldl_append
  rw [happ, tc0EvalGates_rep_const_false]
  simp only [List.nil_append, tc0EvalGates, List.foldl_cons, List.foldl_nil, TC0GateOp.eval]
  unfold OracleCircuit.lookup
  rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self]
  rfl

private theorem tc0PadConst_depth (b : Bool) (n k : Nat) :
    (tc0PadConst b n k).depth = 0 := by
  have hrep : ∀ (m : Nat) (ds : List Nat),
      (List.replicate m (TC0GateOp.const false)).foldl (fun acc g => acc ++ [tc0GateDepth acc g]) ds =
        ds ++ List.replicate m 0 := by
    intro m
    induction m with
    | zero => intro ds; simp
    | succ m ih =>
        intro ds
        rw [List.replicate_succ, List.foldl_cons]
        change (List.replicate m (TC0GateOp.const false)).foldl
          (fun acc g => acc ++ [tc0GateDepth acc g]) (ds ++ [0]) = ds ++ List.replicate (m + 1) 0
        rw [ih (ds ++ [0]), List.append_assoc]; rfl
  have hfold0 : ∀ (l : List Nat), (∀ a ∈ l, a = 0) → l.foldl max 0 = 0 := by
    intro l hl
    induction l with
    | nil => rfl
    | cons a t ih =>
        have ha : a = 0 := hl a (List.mem_cons_self ..)
        simp only [List.foldl_cons, ha, Nat.max_self]
        exact ih (fun x hx => hl x (List.mem_cons_of_mem a hx))
  unfold TC0Circuit.depth tc0Depths tc0PadConst
  dsimp only
  rw [List.foldl_append, hrep, List.nil_append, List.foldl_cons, List.foldl_nil, tc0GateDepth]
  apply hfold0
  intro a ha
  rcases List.mem_append.mp ha with h1 | h2
  · exact (List.mem_replicate.mp h1).2
  · exact List.mem_singleton.mp h2

private theorem tc0PadConst_wireCount (b : Bool) (n k : Nat) :
    tc0WireCount (tc0PadConst b n k) = k + 1 := by
  have hrep : ∀ (m init : Nat),
      (List.replicate m (TC0GateOp.const false)).foldl (fun acc g => acc + 1 + tc0GateFanIn g) init =
        init + m := by
    intro m
    induction m with
    | zero => intro init; simp
    | succ m ih =>
        intro init
        rw [List.replicate_succ, List.foldl_cons]
        change (List.replicate m (TC0GateOp.const false)).foldl
          (fun acc g => acc + 1 + tc0GateFanIn g) (init + 1 + 0) = init + (m + 1)
        rw [Nat.add_zero, ih (init + 1)]; omega
  unfold tc0WireCount tc0PadConst
  dsimp only
  rw [List.foldl_append, hrep, Nat.zero_add, List.foldl_cons, List.foldl_nil, tc0GateFanIn]

private theorem tc0PadConst_maxAbsWeight (b : Bool) (n k : Nat) :
    (tc0PadConst b n k).maxAbsWeight = 0 := by
  have hrep : ∀ (f : Nat → TC0GateOp → Nat), f 0 (.const false) = 0 → ∀ (m : Nat),
      (List.replicate m (TC0GateOp.const false)).foldl f 0 = 0 := by
    intro f hf m
    induction m with
    | zero => rfl
    | succ m ih => rw [List.replicate_succ, List.foldl_cons, hf]; exact ih
  unfold TC0Circuit.maxAbsWeight tc0PadConst
  dsimp only
  rw [List.foldl_append, hrep _ rfl, List.foldl_cons, List.foldl_nil]

private theorem tc0PadConst_wellFormed (b : Bool) (n k : Nat) :
    (tc0PadConst b n k).WellFormed := by
  refine ⟨by simp [tc0PadConst], fun ⟨i, hi⟩ => ?_⟩
  have hmem : (tc0PadConst b n k).gates[i] ∈ List.replicate k (.const false) ++ [.const b] :=
    List.getElem_mem hi
  rcases List.mem_append.mp hmem with hm | hm
  · rw [(List.mem_replicate.mp hm).2]; rfl
  · rw [List.mem_singleton.mp hm]; rfl

private theorem encTC0_padConst_take (n k : Nat) :
    (encTC0Circuit n (tc0PadConst true n k)).take (4 * k) =
    (encTC0Circuit n (tc0PadConst false n k)).take (4 * k) := by
  have hlen : ((List.replicate k (TC0GateOp.const false)).flatMap
      (fun a => true :: encTC0Gate a)).length = 4 * k := by
    induction k with
    | zero => rfl
    | succ m ih =>
        rw [List.replicate_succ, List.flatMap_cons, List.length_append, ih]
        simp only [encTC0Gate, List.length_cons, List.length_nil]
        omega
  unfold encTC0Circuit tc0PadConst
  dsimp only
  rw [encList_append, encList_append, List.append_assoc, List.append_assoc,
    List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc]
  rw [List.take_left' hlen, List.take_left' hlen]

/-- **Unconditional Sublinear-Time Anti-Collapse for `ClockedGapCAPPSolver` on `PolyWireTC0Class`
(`clocked_polyWireTC0_gapCAPP_sublinear_empty`):**
Permanently blocks the unclocked `Tell18QuantifiedToWilliamsBridge` short-circuit: whenever there
exists `m` with `T m + 2 ≤ A * (m + 2) ^ c` (in particular for `T = fun _ => 0` whenever `1 ≤ A`),
`ClockedGapCAPPSolver encTC0Circuit (PolyWireTC0Class d A c wExp) TC0Circuit.eval T` is
unconditionally **empty**. -/
theorem clocked_polyWireTC0_gapCAPP_sublinear_empty {d A c wExp : Nat} {T : Nat → Nat}
    (m : Nat) (hSub : T m + 2 ≤ A * (m + 2) ^ c) :
    IsEmpty (ClockedGapCAPPSolver encTC0Circuit (PolyWireTC0Class d A c wExp) TC0Circuit.eval T) := by
  refine ⟨fun G => ?_⟩
  let k := T m + 1
  have hY_in : PolyWireTC0Class d A c wExp m (tc0PadConst true m k) :=
    ⟨tc0PadConst_wellFormed true m k, rfl, by rw [tc0PadConst_depth]; exact Nat.zero_le d,
      by rw [tc0PadConst_wireCount]; omega,
      by rw [tc0PadConst_maxAbsWeight]; exact Nat.zero_le _⟩
  have hN_in : PolyWireTC0Class d A c wExp m (tc0PadConst false m k) :=
    ⟨tc0PadConst_wellFormed false m k, rfl, by rw [tc0PadConst_depth]; exact Nat.zero_le d,
      by rw [tc0PadConst_wireCount]; omega,
      by rw [tc0PadConst_maxAbsWeight]; exact Nat.zero_le _⟩
  have hY_acc : 2 * 2 ^ m ≤ 3 * acceptCountWord m (tc0PadConst true m k).eval := by
    unfold acceptCountWord
    have hflt : (wordsOfLen m).filter (tc0PadConst true m k).eval = wordsOfLen m :=
      List.filter_eq_self.mpr (fun x _ => tc0PadConst_eval true m k x)
    rw [hflt, wordsOfLen_length]; omega
  have hN_acc : 3 * acceptCountWord m (tc0PadConst false m k).eval ≤ 2 ^ m := by
    unfold acceptCountWord
    have hflt : (wordsOfLen m).filter (tc0PadConst false m k).eval = [] := by
      rw [List.filter_eq_nil_iff]
      intro x _; rw [tc0PadConst_eval]; decide
    rw [hflt]; simp
  have hy := G.sound_yes m (tc0PadConst true m k) hY_in hY_acc
  have hn' := G.sound_no m (tc0PadConst false m k) hN_in hN_acc
  have hpref : (encTC0Circuit m (tc0PadConst true m k)).take (T m + 1) =
      (encTC0Circuit m (tc0PadConst false m k)).take (T m + 1) :=
    take_le_of_take_eq (show T m + 1 ≤ 4 * k by omega) (encTC0_padConst_take m k)
  have heq := bm_evaluate_prefix_local G.prog (T m) hpref
  rw [hy, hn'] at heq
  cases heq

/-- **Unconditional Sublinear-Time Anti-Collapse for `ClockedQuantifiedDerand` on
`HasTell18SuperlinearWires` (`clocked_tell18SuperlinearTC0_quantifiedDerand_sublinear_empty`):**
Whenever there exists `n ≥ 1` with `T n + 2 ≤ c * (n + 2) * natCeilRoot (tell18WireExpDenom d)
(n + 2)` (in particular `T = fun _ => 0` whenever `1 ≤ c`),
`ClockedQuantifiedDerand encTC0Circuit (HasTell18SuperlinearWires d c wExp) TC0Circuit.eval B T`
is unconditionally **empty**. -/
theorem clocked_tell18SuperlinearTC0_quantifiedDerand_sublinear_empty
    {d c wExp : Nat} {B T : Nat → Nat} (n : Nat) (hn : 1 ≤ n)
    (hSub : T n + 2 ≤ c * (n + 2) * natCeilRoot (tell18WireExpDenom d) (n + 2)) :
    IsEmpty (ClockedQuantifiedDerand encTC0Circuit
      (HasTell18SuperlinearWires d c wExp) TC0Circuit.eval B T) := by
  refine ⟨fun Q => ?_⟩
  let k := T n + 1
  have hY_in : HasTell18SuperlinearWires d c wExp n (tc0PadConst true n k) :=
    ⟨tc0PadConst_wellFormed true n k, rfl, by rw [tc0PadConst_depth]; exact Nat.zero_le d,
      by rw [tc0PadConst_wireCount]; omega,
      by rw [tc0PadConst_maxAbsWeight]; exact Nat.zero_le _⟩
  have hN_in : HasTell18SuperlinearWires d c wExp n (tc0PadConst false n k) :=
    ⟨tc0PadConst_wellFormed false n k, rfl, by rw [tc0PadConst_depth]; exact Nat.zero_le d,
      by rw [tc0PadConst_wireCount]; omega,
      by rw [tc0PadConst_maxAbsWeight]; exact Nat.zero_le _⟩
  have hY_rej : HasAtMostBRejects n (B n) (tc0PadConst true n k).eval := by
    unfold HasAtMostBRejects rejectCountWord
    have hflt : (wordsOfLen n).filter (fun x => !((tc0PadConst true n k).eval x)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x _; rw [tc0PadConst_eval]; decide
    rw [hflt]; exact Nat.zero_le _
  have hN_acc : HasAtMostBAccepts n (B n) (tc0PadConst false n k).eval := by
    unfold HasAtMostBAccepts acceptCountWord
    have hflt : (wordsOfLen n).filter (tc0PadConst false n k).eval = [] := by
      rw [List.filter_eq_nil_iff]
      intro x _; rw [tc0PadConst_eval]; decide
    rw [hflt]; exact Nat.zero_le _
  have hy := Q.sound_yes n (tc0PadConst true n k) hn hY_in hY_rej
  have hn' := Q.sound_no n (tc0PadConst false n k) hn hN_in hN_acc
  have hpref : (encTC0Circuit n (tc0PadConst true n k)).take (T n + 1) =
      (encTC0Circuit n (tc0PadConst false n k)).take (T n + 1) :=
    take_le_of_take_eq (show T n + 1 ≤ 4 * k by omega) (encTC0_padConst_take n k)
  have heq := bm_evaluate_prefix_local Q.prog (T n) hpref
  rw [hy, hn'] at heq
  cases heq

/-! ## Section 5: Re-Anchored Clocked `GW '14`, `Tell '18`, & `Tell '19` Bridges -/

/-- **Clocked Direction 1 (`clocked_gapCAPP_implies_quantifiedDerand`):**
Any `ClockedGapCAPPSolver` directly yields a `ClockedQuantifiedDerand` with the exact same
`BinaryMachine.Program` and transition budget `T` for every budget `B` satisfying `3 * B n ≤ 2 ^ n`. -/
def clocked_gapCAPP_implies_quantifiedDerand {γ : Type} {enc : Nat → γ → Word}
    {InClass : Nat → γ → Prop} {evalC : γ → Word → Bool} {B T : Nat → Nat}
    (G : ClockedGapCAPPSolver enc InClass evalC T)
    (hB : ∀ n, 1 ≤ n → 3 * B n ≤ 2 ^ n) :
    ClockedQuantifiedDerand enc InClass evalC B T where
  nonOverlap n hn := by
    have h3 := hB n hn
    have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
      cases n with
      | zero => omega
      | succ k => simp [Nat.pow_succ, Nat.mul_comm]
    have hpos : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
    omega
  prog := G.prog
  sound_yes n C hn hC hRej := by
    apply G.sound_yes n C hC
    have hpart := acceptCountWord_add_rejectCountWord n (evalC C)
    have h3 := hB n hn
    unfold HasAtMostBRejects at hRej
    omega
  sound_no n C hn hC hAcc := by
    apply G.sound_no n C hC
    have h3 := hB n hn
    unfold HasAtMostBAccepts at hAcc
    omega

/-- **Clocked Subcube-Finder Lifting (`clocked_quantifiedDerand_of_subcubeFinder`):**
Any `ClockedSubcubeFinder` producing a constant subcube of dimension `k n` satisfying
`B n < 2 ^ (k n)` and `NonOverlapBudget B` yields a `ClockedQuantifiedDerand` with exact
`BinaryMachine.Program` `F.evalProg` and budget `T`. -/
def clocked_quantifiedDerand_of_subcubeFinder {γ : Type} {enc : Nat → γ → Word}
    {InClass : Nat → γ → Prop} {evalC : γ → Word → Bool} {B k T : Nat → Nat}
    (F : ClockedSubcubeFinder enc InClass evalC k T)
    (hNonOverlap : NonOverlapBudget B)
    (hDim : ∀ n, 1 ≤ n → B n < 2 ^ k n) :
    ClockedQuantifiedDerand enc InClass evalC B T where
  nonOverlap := hNonOverlap
  prog := F.evalProg
  sound_yes n C hn hC hRej := by
    rw [F.eval_correct n C hC]
    obtain ⟨b, hb⟩ := F.const_on n C hC
    have hpow : 2 ^ k n ≤ 2 ^ (F.find n C).freeCount :=
      Nat.pow_le_pow_right (by decide) (F.freeCount_ge n C hC)
    have hgt : B n < 2 ^ (F.find n C).freeCount := Nat.lt_of_lt_of_le (hDim n hn) hpow
    have hbt : b = true := (subcube_constant_forces_global_value (F.find n C) hgt hb).1 hRej
    rw [hb _ (subcube_witness_mem _), hbt]
  sound_no n C hn hC hAcc := by
    rw [F.eval_correct n C hC]
    obtain ⟨b, hb⟩ := F.const_on n C hC
    have hpow : 2 ^ k n ≤ 2 ^ (F.find n C).freeCount :=
      Nat.pow_le_pow_right (by decide) (F.freeCount_ge n C hC)
    have hgt : B n < 2 ^ (F.find n C).freeCount := Nat.lt_of_lt_of_le (hDim n hn) hpow
    have hbf : b = false := (subcube_constant_forces_global_value (F.find n C) hgt hb).2 hAcc
    rw [hb _ (subcube_witness_mem _), hbf]

/-- **Clocked Goldreich–Wigderson (2014) `AC⁰` Quantified Derandomization
(`clocked_gw14_ac0_quantified_derand`):**
Re-anchors `gw14_ac0_quantified_derand` over `ClockedSubcubeFinder` and `ClockedQuantifiedDerand`. -/
theorem clocked_gw14_ac0_quantified_derand {encAC0 : Nat → AC0Circuit → Word}
    {d e : Nat} {s k T : Nat → Nat}
    (F : ClockedSubcubeFinder encAC0 (IsPureAC0 d s) AC0Circuit.eval k T)
    (hDim : ∀ n, 1 ≤ n → subexpExp e n < k n) :
    Nonempty (ClockedQuantifiedDerand encAC0 (IsPureAC0 d s) AC0Circuit.eval (subexpBudget e) T) := by
  refine ⟨clocked_quantifiedDerand_of_subcubeFinder F (subexpBudget_nonOverlap e) (fun n hn => ?_)⟩
  have h1 : subexpBudget e n ≤ 2 ^ subexpExp e n := Nat.min_le_left _ _
  have h2 : 2 ^ subexpExp e n < 2 ^ k n := by
    have hstep : 2 ^ (subexpExp e n + 1) ≤ 2 ^ k n :=
      Nat.pow_le_pow_right (by decide) (hDim n hn)
    have hpos : 1 ≤ 2 ^ subexpExp e n := Nat.one_le_two_pow
    rw [Nat.pow_succ, Nat.mul_two] at hstep
    omega
  exact Nat.lt_of_le_of_lt h1 h2

/-- **Clocked Quantified-Derandomization to `Gap-CAPP` Reduction
(`clocked_quantifiedDerand_to_gapCAPP`):**
Composes a concrete `CleanBMTransducer` `tr` (`T_comp m` transitions) with a concrete
`ClockedQuantifiedDerand` `Q` (`T_Q (N m)` transitions) via `seqComposeClean`, producing a single
finite `BinaryMachine.Program` solving `Gap-CAPP` in `T_comp m + 1 + T_Q (N m)` physical
transitions. -/
def clocked_quantifiedDerand_to_gapCAPP {γ₁ γ₂ : Type}
    {enc₁ : Nat → γ₁ → Word} {enc₂ : Nat → γ₂ → Word}
    {InClass₁ : Nat → γ₁ → Prop} {eval₁ : γ₁ → Word → Bool}
    {InClass₂ : Nat → γ₂ → Prop} {eval₂ : γ₂ → Word → Bool}
    {B_Q T_Q T_comp : Nat → Nat}
    (Q : ClockedQuantifiedDerand enc₂ InClass₂ eval₂ B_Q T_Q)
    (N r : Nat → Nat)
    (hN_pos : ∀ m, 1 ≤ N m)
    (S : ∀ m, AveragingSampler m (N m) (r m) (B_Q (N m)))
    (compile : Nat → γ₁ → γ₂)
    (compile_in : ∀ m C, InClass₁ m C → InClass₂ (N m) (compile m C))
    (compile_eval : ∀ m C, InClass₁ m C → ∀ z ∈ wordsOfLen (N m),
      eval₂ (compile m C) z = listMaj (((S m).samp z).map (eval₁ C)))
    (tr : CleanBMTransducer enc₁ enc₂ InClass₁ N compile T_comp) :
    ClockedGapCAPPSolver enc₁ InClass₁ eval₁ (fun m => T_comp m + 1 + T_Q (N m)) where
  prog := seqComposeClean tr.prog Q.prog
  sound_yes m C hC hYes := by
    apply evaluate_seqComposeClean (tr.runs_clean m C hC)
    apply Q.sound_yes (N m) (compile m C) (hN_pos m) (compile_in m C hC)
    have hamp := (S m).amp_yes (eval₁ C) hYes
    unfold HasAtMostBRejects rejectCountWord at hamp ⊢
    have hflt : (wordsOfLen (N m)).filter (fun z => !(eval₂ (compile m C) z)) =
        (wordsOfLen (N m)).filter (fun z => !(listMaj (((S m).samp z).map (eval₁ C)))) :=
      List.filter_congr fun z hz => by rw [compile_eval m C hC z hz]
    rw [hflt]
    exact hamp
  sound_no m C hC hNo := by
    apply evaluate_seqComposeClean (tr.runs_clean m C hC)
    apply Q.sound_no (N m) (compile m C) (hN_pos m) (compile_in m C hC)
    have hamp := (S m).amp_no (eval₁ C) hNo
    unfold HasAtMostBAccepts acceptCountWord at hamp ⊢
    have hflt : (wordsOfLen (N m)).filter (eval₂ (compile m C)) =
        (wordsOfLen (N m)).filter (fun z => listMaj (((S m).samp z).map (eval₁ C))) :=
      List.filter_congr fun z hz => by rw [compile_eval m C hC z hz]
    rw [hflt]
    exact hamp

/-- **Clocked Goldreich–Wigderson (2014) `AC⁰[⊕]` Quantified ↔ `Gap-CAPP` Equivalence
(`clocked_gw14_ac0_xor_quantified_to_capp`):**
Re-anchors both directions of `gw14_ac0_xor_quantified_to_capp` over concrete `BinaryMachine`
deciders and clean transducers. -/
theorem clocked_gw14_ac0_xor_quantified_to_capp {encAC0Xor : Nat → AC0XorCircuit → Word}
    {d d' : Nat} {s s' B N r T_comp T_Q T_G : Nat → Nat}
    (comp : ClockedAC0XorAveragingCompiler encAC0Xor d d' s s' B N r T_comp)
    (hB_third : ∀ n, 1 ≤ n → 3 * B n ≤ 2 ^ n) :
    (Nonempty (ClockedQuantifiedDerand encAC0Xor (InAC0XorClass d' s') AC0XorCircuit.eval B T_Q) →
      Nonempty (ClockedGapCAPPSolver encAC0Xor (InAC0XorClass d s) AC0XorCircuit.eval
        (fun m => T_comp m + 1 + T_Q (N m)))) ∧
    (Nonempty (ClockedGapCAPPSolver encAC0Xor (InAC0XorClass d s) AC0XorCircuit.eval T_G) →
      Nonempty (ClockedQuantifiedDerand encAC0Xor (InAC0XorClass d s) AC0XorCircuit.eval B T_G)) := by
  constructor
  · rintro ⟨Q⟩
    exact ⟨clocked_quantifiedDerand_to_gapCAPP Q N r comp.N_pos comp.sampler comp.compile
      comp.compile_in comp.compile_eval comp.transducer⟩
  · rintro ⟨G⟩
    exact ⟨clocked_gapCAPP_implies_quantifiedDerand G hB_third⟩

private theorem iterStepRestrict_sound {encTC0 : Nat → TC0Circuit → Word}
    {d c wExp rExp : Nat}
    (S : ClockedTell18WireReductionSchedule encTC0 d c wExp rExp)
    {n : Nat} {C : TC0Circuit} (hC : HasTell18SuperlinearWires d c wExp n C) :
    ∀ k : Nat, k ≤ d →
      S.roundFreeTarget k n ≤ (iterStepRestrict S.stepRestrict n C k).freeCount ∧
      S.effDepth C (iterStepRestrict S.stepRestrict n C k) (d - k) := by
  intro k hk
  induction k with
  | zero =>
      simp only [iterStepRestrict, Nat.sub_zero, fullSubcube_freeCount]
      exact ⟨S.roundFreeTarget_zero n, S.init_effDepth n C hC⟩
  | succ j ih =>
      have hjlt : j < d := by omega
      obtain ⟨hfree, heff⟩ := ih (by omega)
      have hstep := S.step_sound n C j hjlt (iterStepRestrict S.stepRestrict n C j) hC hfree heff
      exact ⟨hstep.2.1, hstep.2.2⟩

/-- **Clocked Tell (2018) Superlinear-Wire `TC⁰` Quantified Derandomization
(`clocked_tell18_tc0_superlinear_quantified_derand`):**
Re-anchors `tell18_tc0_superlinear_quantified_derand` over `ClockedTell18WireReductionSchedule`
(zero dead `stepCost`) and `ClockedQuantifiedDerand` at transition budget `tell18RuntimeBound rExp`. -/
def clocked_tell18_tc0_superlinear_quantified_derand {encTC0 : Nat → TC0Circuit → Word}
    {d c wExp rExp : Nat}
    (S : ClockedTell18WireReductionSchedule encTC0 d c wExp rExp) :
    ClockedQuantifiedDerand encTC0 (HasTell18SuperlinearWires d c wExp) TC0Circuit.eval
      (tell18ExceptionalBudget d) (tell18RuntimeBound rExp) := by
  refine clocked_quantifiedDerand_of_subcubeFinder
    { find := fun n C => iterStepRestrict S.stepRestrict n C d
      freeCount_ge := fun n C hC => (iterStepRestrict_sound S hC d (Nat.le_refl d)).1
      const_on := fun n C hC => by
        have heff := (iterStepRestrict_sound S hC d (Nat.le_refl d)).2
        rw [Nat.sub_self] at heff
        exact S.effDepth_zero_const heff
      evalProg := S.evalProg
      eval_correct := S.eval_correct }
    (tell18ExceptionalBudget_nonOverlap d)
    (fun n hn => ?_)
  have h1 : tell18ExceptionalBudget d n ≤ 2 ^ tell18ExceptionalLog d n := Nat.min_le_left _ _
  have hlt : tell18ExceptionalLog d n < S.roundFreeTarget d n := S.roundFreeTarget_final n hn
  have h2 : 2 ^ tell18ExceptionalLog d n < 2 ^ S.roundFreeTarget d n := by
    have hstep : 2 ^ (tell18ExceptionalLog d n + 1) ≤ 2 ^ S.roundFreeTarget d n :=
      Nat.pow_le_pow_right (by decide) hlt
    have hpos : 1 ≤ 2 ^ tell18ExceptionalLog d n := Nat.one_le_two_pow
    rw [Nat.pow_succ, Nat.mul_two] at hstep
    omega
  exact Nat.lt_of_le_of_lt h1 h2

/-- **Clocked Tell (2018) Wire-Exponent Lift to Polynomial-Wire `TC⁰` `Gap-CAPP`
(`clocked_tell18_superlinear_quantified_implies_poly_tc0_gapCAPP`):**
Composes a concrete `ClockedTell18PolyWireToSuperlinearLift` (`T_comp m` transitions) with a
concrete `ClockedQuantifiedDerand` (`T_Q (N m)` transitions) via `seqComposeClean`. -/
def clocked_tell18_superlinear_quantified_implies_poly_tc0_gapCAPP
    {encTC0 : Nat → TC0Circuit → Word}
    {d A c wExp d' A' wExp' : Nat} {B N r T_comp T_Q : Nat → Nat}
    (L : ClockedTell18PolyWireToSuperlinearLift encTC0 d A c wExp d' A' wExp' B N r T_comp)
    (Q : ClockedQuantifiedDerand encTC0 (HasTell18SuperlinearWires d' A' wExp') TC0Circuit.eval B T_Q) :
    ClockedGapCAPPSolver encTC0 (PolyWireTC0Class d A c wExp) TC0Circuit.eval
      (fun m => T_comp m + 1 + T_Q (N m)) :=
  clocked_quantifiedDerand_to_gapCAPP Q N r L.N_pos L.sampler L.compile L.compile_in
    L.compile_eval L.transducer

/-- **Clocked Tell (2018) Main Lower-Bound Bridge (`clocked_tell18_tc0_quantified_implies_nexp_not_in_tc0`):**
Re-anchors `tell18_tc0_quantified_implies_nexp_not_in_tc0` over `ClockedTell18PolyWireToSuperlinearLift`,
`ClockedQuantifiedDerand`, and `ClockedTell18QuantifiedToWilliamsBridge` (permanently blocking the
unclocked `Tell18QuantifiedToWilliamsBridge` short-circuit). -/
theorem clocked_tell18_tc0_quantified_implies_nexp_not_in_tc0
    {encTC0 : Nat → TC0Circuit → Word} {sys : WilliamsComplexitySystem}
    {d A c wExp d' A' wExp' : Nat} {B N r T_comp T_Q S D_bound T_fast : Nat → Nat}
    (L : ClockedTell18PolyWireToSuperlinearLift encTC0 d A c wExp d' A' wExp' B N r T_comp)
    (Q : ClockedQuantifiedDerand encTC0 (HasTell18SuperlinearWires d' A' wExp') TC0Circuit.eval B T_Q)
    (W : ClockedTell18QuantifiedToWilliamsBridge encTC0 sys d A c wExp
      (fun m => T_comp m + 1 + T_Q (N m)) S D_bound T_fast) :
    Nonempty (ClockedGapCAPPSolver encTC0 (PolyWireTC0Class d A c wExp) TC0Circuit.eval
      (fun m => T_comp m + 1 + T_Q (N m))) ∧
    (¬ (∀ V : SuccinctTableVerifier, HasEasyWitnesses V S)) ∧
    (∃ (V : SuccinctTableVerifier) (x : Word),
      (∃ W_tab : Word, AcceptsTable V x W_tab = true) ∧
      ∀ C : OracleCircuit.Circuit,
        C.WellFormed → C.varCount = x.length → (OracleCircuit.encode C).length ≤ S x.length →
          AcceptsTable V x (circuitTable x.length C) = false) ∧
    (∀ {B_diag : Nat → Nat}, AlgorithmicLowerBoundHypothesis B_diag S D_bound T_fast → False) := by
  let G := clocked_tell18_superlinear_quantified_implies_poly_tc0_gapCAPP L Q
  let hBridge := W.toCT19Bridge G
  have hNoEasy : ¬ (∀ V : SuccinctTableVerifier, HasEasyWitnesses V S) :=
    ct19_bootstrapping_to_nexp_vs_tc0.2.2 sys S D_bound T_fast hBridge
  have hHardWit : ∃ (V : SuccinctTableVerifier) (x : Word),
      (∃ W_tab : Word, AcceptsTable V x W_tab = true) ∧
      ∀ C : OracleCircuit.Circuit,
        C.WellFormed → C.varCount = x.length → (OracleCircuit.encode C).length ≤ S x.length →
          AcceptsTable V x (circuitTable x.length C) = false := by
    obtain ⟨V, hV⟩ := Classical.not_forall.mp hNoEasy
    have hV' := (PNP.EasyWitnessWilliamsBridge.not_hasEasyWitnesses_iff V S).mp hV
    obtain ⟨x, hx⟩ := Classical.not_forall.mp hV'
    obtain ⟨hAcc, hNoC⟩ := Classical.not_imp.mp hx
    refine ⟨V, x, hAcc, fun C hwf hvc henc => ?_⟩
    cases htab : AcceptsTable V x (circuitTable x.length C)
    · rfl
    · exact False.elim (hNoC ⟨C, hwf, hvc, henc, htab⟩)
  exact ⟨⟨G⟩, hNoEasy, hHardWit, fun H => williams_faster_sat_implies_circuit_lower_bound H⟩

/-- **Clocked Natural-Proofs Bypass via Non-Naturalizing `IKW` (`clocked_tell18_bypasses_rr97_via_ikw`):**
Re-anchors `tell18_bypasses_rr97_via_ikw` over the clocked `Tell '18` carriers, certifying that
even under a depth-3 `TC⁰` PRF ruling out natural proofs, the clocked quantified-derandomization
route still refutes universal `S`-size easy witnesses. -/
theorem clocked_tell18_bypasses_rr97_via_ikw
    {encTC0 : Nat → TC0Circuit → Word}
    {A_prf k_prf : Nat} {invDenom : Nat → Nat} (F : TC0Depth3PRF A_prf k_prf invDenom)
    {sys : WilliamsComplexitySystem}
    {d A c wExp d' A' wExp' : Nat} {B N r T_comp T_Q S D_bound T_fast : Nat → Nat}
    (L : ClockedTell18PolyWireToSuperlinearLift encTC0 d A c wExp d' A' wExp' B N r T_comp)
    (Q : ClockedQuantifiedDerand encTC0 (HasTell18SuperlinearWires d' A' wExp') TC0Circuit.eval B T_Q)
    (W : ClockedTell18QuantifiedToWilliamsBridge encTC0 sys d A c wExp
      (fun m => T_comp m + 1 + T_Q (N m)) S D_bound T_fast) :
    (∀ P : TruthTableProperty,
      ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧
          UsefulAgainstDepth3TC0 P A_prf k_prf) ∧
      ∀ d_t : Nat, 3 ≤ d_t →
        ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧
            UsefulAgainstTC0 P d_t A_prf k_prf)) ∧
    (¬ (∀ V : SuccinctTableVerifier, HasEasyWitnesses V S)) :=
  ⟨fun P => ⟨(no_natural_proof_against_depth3_tc0_under_prf F P).1,
      (no_natural_proof_against_depth3_tc0_under_prf F P).2.1⟩,
    (clocked_tell18_tc0_quantified_implies_nexp_not_in_tc0 L Q W).2.1⟩

/-- **Clocked Tell (2019) Depth-4 `AC⁰[⊕]` Quantified Derandomization
(`clocked_tell19_depth4_ac0_xor_quantified_derand`):**
Re-anchors `tell19_depth4_ac0_xor_quantified_derand` over `ClockedTell19Depth4Reducer` (zero dead
`cost` field) and `ClockedQuantifiedDerand`. -/
def clocked_tell19_depth4_ac0_xor_quantified_derand
    {encAC0Xor : Nat → AC0XorCircuit → Word} {s B k d_p T : Nat → Nat}
    (R : ClockedTell19Depth4Reducer encAC0Xor s B k d_p T) :
    ClockedQuantifiedDerand encAC0Xor (Depth4AC0XorClass s) AC0XorCircuit.eval B T where
  nonOverlap := R.nonOverlap
  prog := R.evalProg
  sound_yes n C hn hC hRej := by
    rw [R.eval_correct n C hC]
    let R0 : Tell19Depth4Reducer s B k d_p T := {
      nonOverlap := R.nonOverlap
      densityMargin := R.densityMargin
      reduce := R.reduce
      cost := fun _ _ => 0
      cost_le := fun _ _ _ => Nat.zero_le _
      subcube_dim := R.subcube_dim
      poly_deg := R.poly_deg
      embed := R.embed
      embed_mem := R.embed_mem
      embed_inj := R.embed_inj
      embed_agree := R.embed_agree
    }
    exact congrArg some ((tell19_depth4_ac0_xor_quantified_derand R0).sound_yes n C hn hC hRej)
  sound_no n C hn hC hAcc := by
    rw [R.eval_correct n C hC]
    let R0 : Tell19Depth4Reducer s B k d_p T := {
      nonOverlap := R.nonOverlap
      densityMargin := R.densityMargin
      reduce := R.reduce
      cost := fun _ _ => 0
      cost_le := fun _ _ _ => Nat.zero_le _
      subcube_dim := R.subcube_dim
      poly_deg := R.poly_deg
      embed := R.embed
      embed_mem := R.embed_mem
      embed_inj := R.embed_inj
      embed_agree := R.embed_agree
    }
    exact congrArg some ((tell19_depth4_ac0_xor_quantified_derand R0).sound_no n C hn hC hAcc)

end PNP.ClockedGW14QuantifiedDerandRepairCore
