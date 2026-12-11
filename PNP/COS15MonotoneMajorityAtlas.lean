/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.COS15AdditionCarryUpperBoundCore
import PNP.COS15ShallowAC0SeparationCore
import PNP.Depth3TC0AndPRFFrontier
import PNP.AllenderKouckyTC0Amplification
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Addition vs. Counting for Shallow Monotone Circuits (`COS15`) — Master Atlas

This atlas integrates our complete formalization of Xi Chen, Igor C. Oliveira, and
Rocco A. Servedio, *"Addition is Harder than Counting for Shallow Monotone Circuits"*,
**STOC 2017** (`https://doi.org/10.1145/3055399.3055425`; `https://arxiv.org/abs/1508.03061`),
together with finite kernel-verified sanity witnesses, cross-model compilers, and complexity
bridges across `PNP`:

1. **Finite Kernel Witnesses & `[COS15-E1]`–`[COS15-E4]` Repairs:**
   - Explicit `U_{2,2}` and `U_{2,3}` witnesses (`singleThrAddCircuit`, `buildCarryTreeCircuit`).
   - `[COS15-E1]` (`Event B` `j = 0 .. N - 1` repair): `N = 4, y = 15, z = 1` counterexample
     `cos15_e1_event_b_erratum` plus all `1,024` pairs `(y, z) < (32, 32)` for `N = 4, r = 1`.
   - `[COS15-E2]` (LSB vs. MSB zero-padding): concrete `2 × 1 → 2 × 2` matrix separating
     `padLSBMat` (threshold-preserving) from `padMSBMat` (threshold-breaking).
   - `[COS15-E3]` (`N*_ℓ > ℓ - 1` binary guard) & `[COS15-E4]` (`7^ℓ` vs. `1/256` budget).
2. **Depth-`d` Monotone Majority Lower & Upper Bounds (`Theorem 1`, `Theorem 2`):**
   - Lower bounds (`lemma2_1_pair1`, `lemma2_1_pair2`, `claim2_2_col_dominance`,
     `claim2_2_prime_col_dominance`, `fact2_3_width_bound`, `lemma2_5_prime_to_star`,
     `lemma2_6_unprimed_to_star`, `claim2_8_symmetric`, `claim2_9_good_rounds_tail`,
     `lemma2_7_induction_step`, `cos15_theorem1_depth_lb`).
   - Base-`k` carry-tree upper bounds (`claim3_1_condCarry_mono`, `lemma3_2_base_k_tree`,
     `buildCarryTreeCircuit_spec`, `singleThrAddCircuit_spec`, `cos15_theorem2_depth_ub_nat`,
     `cos15_theorem2_depth_ub`).
3. **Depth-3 Pure `AC⁰` Upper Bound, Strengthened Ajtai–Gurevich (`Theorem 3`), & Cross-Model
   Bridges (`BT88`, `TC⁰`, `P/poly`, `Allender–Koucký`, `Pich`):**
   - Compiles pure `ACC0Circuit 2` into unit-weight `TC0Circuit` (`acc0CircuitToTC0_spec`),
     placing `cos15HardLang ∈ InDepth3TC0 ∩ InTC0Wires ∩ InTC0 ∩ InPPoly`, alongside
     `BT88AperiodicMonoidAC0Equiv` (`bt88_ac0_aperiodic_equiv`), `V⁰` vs. `VTC⁰` vs. `VNC¹`, and
     `GrandBarrierSynthesis`.
4. **Peano-Isolated Grand Barrier Companion (`cos15_grand_barrier_companion`):**
   - Isolates `Entailment.Consistent Peano` outside the `Type 0` master atlas.
-/

set_option autoImplicit false

namespace PNP.COS15MonotoneMajorityAtlas

open PNP.COS15MonotoneMajorityCore
open PNP.COS15AdditionDepthLowerBoundCore
open PNP.COS15AdditionDepthTheoremCore
open PNP.COS15AdditionCarryUpperBoundCore
open PNP.COS15ShallowAC0SeparationCore
open PNP.ThresholdAndNaturalProofsFrontier
  (TC0GateOp TC0Circuit ltfWireSum tc0EvalGates tc0GateDepth tc0Depths InTC0 intSum intSum_cons)
open PNP.Depth3TC0AndPRFFrontier
  (tc0GateFanIn tc0WireCount InDepth3TC0 inDepth3TC0_implies_inTC0
   inDepth3TC0_implies_inPPoly inTC0Wires_implies_inPPoly)
open PNP.WilliamsACC0Bridge
  (ACC0GateOp ACC0Circuit acc0GateDepth acc0Depths acc0EvalGates)
open PNP.BT88MonoidProgramCore
  (acc0GateIsPure acc0CircuitIsPure PolyMonoidComputes)
open PNP.BT88AperiodicMonoidAC0Equiv
  (InPureAC0 AperiodicMonoid acc0CircuitToAC0 acc0CircuitToAC0_spec
   bt88_ac0_aperiodic_equiv inPureAC0_not_parity zmod2_computes_parity
   zmod2_not_simulated_by_aperiodic)

/-- Alias for binary words (`List Bool`) used across circuit models in this atlas. -/
abbrev Word := PNP.OracleCircuit.Word

/-! ## Section 1: Concrete Finite Kernel Witnesses & `[COS15-E1]`–`[COS15-E4]` Errata -/

/-- Explicit depth-1 single-threshold and depth-2 carry-tree circuit witnesses for `U_{2,2}`
and `U_{2,3}` (`singleThrAddCircuit`, `buildCarryTreeCircuit`). -/
theorem u22_u23_tree_and_single_thr_witness :
    ComputesAddition (singleThrAddCircuit 2 2) 2 2 ∧
    (singleThrAddCircuit 2 2).depth ≤ 1 ∧
    (singleThrAddCircuit 2 2).size = 6 ∧
    ComputesAddition (singleThrAddCircuit 2 3) 2 3 ∧
    (singleThrAddCircuit 2 3).depth ≤ 1 ∧
    (singleThrAddCircuit 2 3).size = 14 ∧
    ComputesAddition (buildCarryTreeCircuit 2 2 1 1) 2 2 ∧
    (buildCarryTreeCircuit 2 2 1 1).depth ≤ 2 ∧
    (buildCarryTreeCircuit 2 2 1 1).size ≤ 24 := by
  have hs2 := singleThrAddCircuit_spec 2 2
  have hs3 := singleThrAddCircuit_spec 2 3
  have ht2 := buildCarryTreeCircuit_spec 2 2 1 1 (by decide) (by decide) (by decide)
  refine ⟨hs2.1, hs2.2.1, hs2.2.2, hs3.1, hs3.2.1, hs3.2.2, ?_, ?_, ?_⟩
  · simpa using ht2.1
  · simpa using ht2.2.1
  · have hsz := ht2.2.2
    simp only [Finset.range_one, Finset.sum_singleton] at hsz
    exact le_trans hsz (by decide)

/-- Concrete `[COS15-E1]` erratum witnesses across `N ∈ {3, 4, 5}` (showing `eventB_paperLiteral`
omitting `j = 0` fails on `(2^N - 1, 1)`), together with exact agreement across all `1,024` pairs
`y < 32, z < 32` for `N = 4, r = 1`. -/
theorem e1_erratum_and_N4_exhaustive_witness :
    (eventA 4 2 15 1 = false ∧ eventB_paperLiteral 4 15 1 = false ∧
      eventB 4 15 1 = true ∧ decide (2 ^ 4 ≤ 15 + 1) = true) ∧
    (eventA 3 2 7 1 = false ∧ eventB_paperLiteral 3 7 1 = false ∧
      eventB 3 7 1 = true ∧ decide (2 ^ 3 ≤ 7 + 1) = true) ∧
    (eventA 5 2 31 1 = false ∧ eventB_paperLiteral 5 31 1 = false ∧
      eventB 5 31 1 = true ∧ decide (2 ^ 5 ≤ 31 + 1) = true) ∧
    (∀ y z : Nat, y < 32 → z < 32 →
      (eventA 4 1 y z || eventB 4 y z) = decide (2 ^ 4 ≤ y + z)) := by
  refine ⟨cos15_e1_event_b_erratum, by decide, by decide, fun y z hy hz => ?_⟩
  exact cos15_eventAB_iff 4 1 y z hy hz

/-- Concrete `[COS15-E2]` witness separating LSB zero-padding (`padLSBMat`, preserving `U_{2,1}` at
`U_{2,2}`) from MSB zero-padding (`padMSBMat`, flipping `true` to `false` on the all-ones
`2 × 1` input matrix). -/
theorem e2_lsb_vs_msb_padding_witness :
    let x : Mat 2 1 := fun _ _ => true
    additionThresh 2 1 x = true ∧
    additionThresh 2 2 (padLSBMat (by decide : 1 ≤ 2) x) = true ∧
    additionThresh 2 2 (padMSBMat (by decide : 1 ≤ 2) x) = false := by
  intro x
  have hxsum : additionSum x = 2 := by
    simp [additionSum, x]
  have hx1 : additionThresh 2 1 x = true := by
    simp [additionThresh, hxsum]
  have hlsb : additionThresh 2 2 (padLSBMat (by decide : 1 ≤ 2) x) = true := by
    rw [additionThresh_padLSBMat]
    exact hx1
  have hmsb : additionThresh 2 2 (padMSBMat (by decide : 1 ≤ 2) x) = false := by
    rw [additionThresh, additionSum_padMSBMat, hxsum]
    decide
  exact ⟨hx1, hlsb, hmsb⟩

/-- Concrete `[COS15-E3]` witness verifying the strict binary representation guard
`ℓ - 1 < 2 ^ cos15NStar d n ℓ` required for `extendNoMat` column carry arithmetic. -/
theorem e3_binary_guard_witness :
    2 < 2 ^ (cos15NStar 2 2 3) ∧
    ∀ d n ℓ : Nat, 1 ≤ n → 2 ≤ ℓ → ℓ - 1 < 2 ^ (cos15NStar d n ℓ) :=
  ⟨cos15NStar_binary_guard (d := 2) (n := 2) (ℓ := 3) (by decide) (by decide),
   fun _ _ _ hn hℓ => cos15NStar_binary_guard hn hℓ⟩

/-- Concrete `[COS15-E4]` numerical witness verifying `cos15Eps 2 = 1 / 2^24` and
`7 * cos15Delta 2 2 ≤ 1 / 256` in exact rationals. -/
theorem e4_constant_budget_witness :
    cos15Eps 2 = 1 / 2 ^ 24 ∧
    cos15Delta 2 2 = 1 / 2 ^ 24 ∧
    7 * cos15Delta 2 2 ≤ 1 / 256 := by
  have heps : cos15Eps 2 = 1 / 2 ^ 24 := by
    rw [cos15Eps, show 12 * 2 = 24 from rfl, Nat.cast_pow, Nat.cast_ofNat]
  have hdelta : cos15Delta 2 2 = 1 / 2 ^ 24 := by
    rw [cos15Delta, Nat.sub_self, pow_zero, Nat.cast_one, one_mul, heps]
  refine ⟨heps, hdelta, ?_⟩
  rw [hdelta, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have hnat : (7 : Nat) * 256 ≤ 1 * 2 ^ 24 := by decide
  exact_mod_cast hnat

/-! ## Section 2: Pure `ACC⁰` → `TC⁰` Compilation, `InDepth3TC0`, `InPPoly`, & Monotone Bridges -/

/-- Translates a pure `ACC0GateOp` (mapping any non-pure `.modGate` to `.const false`) into an
equivalent unit-weight `TC0GateOp`. -/
def acc0GateToTC0 : ACC0GateOp → TC0GateOp
  | .const b => .const b
  | .input idx => .input idx
  | .neg s => .neg s
  | .andGate srcs => .ltf srcs (List.replicate srcs.length 1) (srcs.length : Int)
  | .orGate srcs => .ltf srcs (List.replicate srcs.length 1) 1
  | .modGate _ => .const false

/-- Translates an `ACC0Circuit m` into a unit-weight `TC0Circuit`. -/
def acc0CircuitToTC0 {m : Nat} (C : ACC0Circuit m) : TC0Circuit :=
  { varCount := C.varCount
    gates := C.gates.map acc0GateToTC0
    output := C.output }

/-- Input fan-in wire count of an `ACC0GateOp`. -/
def acc0GateFanIn : ACC0GateOp → Nat
  | .const _ | .input _ => 0
  | .neg _ => 1
  | .andGate srcs | .orGate srcs | .modGate srcs => srcs.length

private theorem ltfWireSum_replicate_one_atlas (prev : List Bool) (srcs : List Nat) :
    ltfWireSum prev srcs (List.replicate srcs.length (1 : Int)) =
      ((srcs.filter (PNP.OracleCircuit.lookup prev)).length : Int) := by
  induction srcs with
  | nil => simp [ltfWireSum, intSum]
  | cons s ss ih =>
      simp only [List.length_cons, List.replicate_succ, List.zip_cons_cons, ltfWireSum,
        intSum_cons, List.filter_cons] at ih ⊢
      cases hs : PNP.OracleCircuit.lookup prev s
      · simp [ih]
      · simp [ih]; omega

private theorem filter_length_ge_len_iff (srcs : List Nat) (p : Nat → Bool) :
    decide (srcs.length ≤ (srcs.filter p).length) = srcs.all p := by
  induction srcs with
  | nil => rfl
  | cons a as ih =>
      simp only [List.filter_cons, List.length_cons, List.all_cons]
      have hle := List.length_filter_le p as
      cases hpa : p a with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
          exact decide_eq_false (by omega)
      | true =>
          simp only [↓reduceIte, List.length_cons, Bool.true_and, Nat.add_le_add_iff_right]
          exact ih

private theorem filter_length_ge_one_iff (srcs : List Nat) (p : Nat → Bool) :
    decide (1 ≤ (srcs.filter p).length) = srcs.any p := by
  induction srcs with
  | nil => rfl
  | cons a as ih =>
      simp only [List.filter_cons, List.any_cons]
      cases hpa : p a with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
          exact ih
      | true =>
          simp only [↓reduceIte, List.length_cons, Bool.true_or]
          exact decide_eq_true (by omega)

private theorem tc0Depths_acc0ToTC0 (gs : List ACC0GateOp)
    (hpure : ∀ g ∈ gs, acc0GateIsPure g = true) :
    tc0Depths (gs.map acc0GateToTC0) = acc0Depths gs := by
  suffices hgen : ∀ (l : List ACC0GateOp) (ds : List Nat),
      (∀ g ∈ l, acc0GateIsPure g = true) →
      (l.map acc0GateToTC0).foldl (fun acc g => acc ++ [tc0GateDepth acc g]) ds =
      l.foldl (fun acc g => acc ++ [acc0GateDepth acc g]) ds from
    hgen gs [] hpure
  intro l
  induction l with
  | nil => intro ds _; rfl
  | cons g gs ih =>
      intro ds hgs
      simp only [List.map_cons, List.foldl_cons]
      have hg0 := hgs g (by simp)
      have hd : tc0GateDepth ds (acc0GateToTC0 g) = acc0GateDepth ds g := by
        cases g with
        | const _ | input _ | neg _ | andGate _ | orGate _ => rfl
        | modGate _ => simp [acc0GateIsPure] at hg0
      rw [hd]
      exact ih _ fun g' hg' => hgs g' (by simp [hg'])

private theorem acc0GateToTC0_fanIn_eq (g : ACC0GateOp) (hp : acc0GateIsPure g = true) :
    tc0GateFanIn (acc0GateToTC0 g) = acc0GateFanIn g := by
  cases g with
  | const _ | input _ | neg _ | andGate _ | orGate _ => rfl
  | modGate _ => simp [acc0GateIsPure] at hp

private theorem tc0WireCount_acc0ToTC0_le (gs : List ACC0GateOp)
    (hpure : ∀ g ∈ gs, acc0GateIsPure g = true) (M : Nat)
    (hfan : ∀ g ∈ gs, acc0GateFanIn g ≤ M) :
    tc0WireCount { varCount := 0, gates := gs.map acc0GateToTC0, output := 0 } ≤
      gs.length * (1 + M) := by
  dsimp only [tc0WireCount]
  suffices hgen : ∀ (l : List ACC0GateOp) (init : Nat),
      (∀ g ∈ l, acc0GateIsPure g = true) →
      (∀ g ∈ l, acc0GateFanIn g ≤ M) →
      (l.map acc0GateToTC0).foldl (fun acc g => acc + 1 + tc0GateFanIn g) init ≤
        init + l.length * (1 + M) from
    le_trans (hgen gs 0 hpure hfan) (Nat.le_of_eq (Nat.zero_add _))
  intro l
  induction l with
  | nil => intro init _ _; simp
  | cons g ls ih =>
      intro init hp hf
      simp only [List.map_cons, List.foldl_cons, List.length_cons]
      have hfeq := acc0GateToTC0_fanIn_eq g (hp g (by simp))
      have hfm := hf g (by simp)
      have ih' := ih (init + 1 + tc0GateFanIn (acc0GateToTC0 g))
        (fun g' hg' => hp g' (by simp [hg'])) (fun g' hg' => hf g' (by simp [hg']))
      rw [Nat.succ_mul]
      omega

/-- Specification of `acc0CircuitToTC0`: for any pure, well-formed `ACC0Circuit m` whose gate
fan-ins are bounded by `M`, `acc0CircuitToTC0 C` preserves `WellFormed`, `varCount`, `depth`,
`gates.length`, and word evaluation, with `maxAbsWeight ≤ 1` and total wires
`tc0WireCount ≤ C.gates.length * (1 + M)`. -/
theorem acc0CircuitToTC0_spec {m : Nat} (C : ACC0Circuit m) (hC : C.WellFormed)
    (hpure : acc0CircuitIsPure C) (M : Nat) (hfan : ∀ g ∈ C.gates, acc0GateFanIn g ≤ M) :
    let T := acc0CircuitToTC0 C
    T.WellFormed ∧ T.varCount = C.varCount ∧ T.depth = C.depth ∧
    T.gates.length = C.gates.length ∧ T.maxAbsWeight ≤ 1 ∧
    tc0WireCount T ≤ C.gates.length * (1 + M) ∧
    ∀ x : Word, T.eval x = C.eval x := by
  refine ⟨⟨by simpa [acc0CircuitToTC0] using hC.1, fun ⟨i, hi⟩ => ?_⟩, rfl, ?_,
    by simp [acc0CircuitToTC0], ?_, ?_, fun x => ?_⟩
  · have hi' : i < C.gates.length := by simpa [acc0CircuitToTC0] using hi
    simp only [acc0CircuitToTC0, List.getElem_map]
    have hgi := hC.2 ⟨i, hi'⟩
    have hpi := hpure _ (List.getElem_mem hi')
    cases hgc : C.gates[i] with
    | const _ | input _ | neg _ =>
        rw [hgc] at hgi; simp only [acc0GateToTC0]; exact hgi
    | andGate srcs =>
        rw [hgc] at hgi
        simp only [PNP.WilliamsACC0Bridge.ACC0GateOp.valid] at hgi
        simp only [acc0GateToTC0, PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp.valid,
          Bool.and_eq_true, decide_eq_true_eq, List.length_replicate, true_and]
        exact hgi
    | orGate srcs =>
        rw [hgc] at hgi
        simp only [PNP.WilliamsACC0Bridge.ACC0GateOp.valid] at hgi
        simp only [acc0GateToTC0, PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp.valid,
          Bool.and_eq_true, decide_eq_true_eq, List.length_replicate, true_and]
        exact hgi
    | modGate _ => rw [hgc] at hpi; simp [acc0GateIsPure] at hpi
  · dsimp only [PNP.ThresholdAndNaturalProofsFrontier.TC0Circuit.depth,
      PNP.WilliamsACC0Bridge.ACC0Circuit.depth, acc0CircuitToTC0]
    rw [tc0Depths_acc0ToTC0 C.gates hpure]
  · dsimp only [PNP.ThresholdAndNaturalProofsFrontier.TC0Circuit.maxAbsWeight, acc0CircuitToTC0]
    suffices hm : ∀ (l : List ACC0GateOp) (init : Nat), init ≤ 1 →
        (l.map acc0GateToTC0).foldl
          (fun acc g => match g with
            | .ltf _ ws _ => max acc (ws.foldl (fun k w => max k w.natAbs) 0)
            | _ => acc) init ≤ 1 from
      hm C.gates 0 (Nat.zero_le 1)
    intro l
    induction l with
    | nil => intro init hi; exact hi
    | cons g gs ih =>
        intro init hi
        simp only [List.map_cons, List.foldl_cons]
        apply ih
        have hrep1 : ∀ (k acc : Nat), acc ≤ 1 →
            (List.replicate k (1 : Int)).foldl (fun m w => max m w.natAbs) acc ≤ 1 := by
          intro k
          induction k with
          | zero => intro acc hacc; exact hacc
          | succ k ihk =>
              intro acc hacc
              rw [List.replicate_succ, List.foldl_cons]
              exact ihk _ (max_le hacc (le_refl 1))
        cases g with
        | const _ | input _ | neg _ | modGate _ => exact hi
        | andGate srcs =>
            dsimp only [acc0GateToTC0]
            exact max_le hi (hrep1 srcs.length 0 (Nat.zero_le 1))
        | orGate srcs =>
            dsimp only [acc0GateToTC0]
            exact max_le hi (hrep1 srcs.length 0 (Nat.zero_le 1))
  · exact tc0WireCount_acc0ToTC0_le C.gates hpure M hfan
  · dsimp only [PNP.ThresholdAndNaturalProofsFrontier.TC0Circuit.eval,
      PNP.WilliamsACC0Bridge.ACC0Circuit.eval, acc0CircuitToTC0]
    suffices hev : ∀ (gs : List ACC0GateOp) (prev : List Bool),
        (∀ g ∈ gs, acc0GateIsPure g = true) →
        tc0EvalGates x (gs.map acc0GateToTC0) prev = acc0EvalGates m x gs prev by
      rw [hev C.gates [] hpure]
    intro gs
    induction gs with
    | nil => intro prev _; rfl
    | cons g gs ih =>
        intro prev hgs
        simp only [tc0EvalGates, acc0EvalGates, List.map_cons, List.foldl_cons]
        have hg0 := hgs g (by simp)
        have hge : (acc0GateToTC0 g).eval x prev = g.eval m x prev := by
          cases g with
          | const _ | input _ | neg _ => rfl
          | andGate srcs =>
              dsimp only [acc0GateToTC0, PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp.eval,
                PNP.WilliamsACC0Bridge.ACC0GateOp.eval]
              rw [ltfWireSum_replicate_one_atlas]
              simpa [Int.ofNat_le] using
                filter_length_ge_len_iff srcs (PNP.OracleCircuit.lookup prev)
          | orGate srcs =>
              dsimp only [acc0GateToTC0, PNP.ThresholdAndNaturalProofsFrontier.TC0GateOp.eval,
                PNP.WilliamsACC0Bridge.ACC0GateOp.eval]
              rw [ltfWireSum_replicate_one_atlas]
              simpa [Int.ofNat_le] using
                filter_length_ge_one_iff srcs (PNP.OracleCircuit.lookup prev)
          | modGate _ => simp [acc0GateIsPure] at hg0
        rw [hge]
        exact ih _ fun g' hg' => hgs g' (by simp [hg'])

private theorem clauseLits_length (vc : Nat) (vs : List Nat) (mask : Nat) :
    (clauseLits vc vs mask).length = vs.length := by
  induction vs generalizing mask with
  | nil => rfl
  | cons _ _ ih => simp [clauseLits, ih]

private theorem makeAndGates_length_atlas (off : Nat) (lens : List Nat) :
    (makeAndGates off lens).length = lens.length := by
  induction lens generalizing off with
  | nil => rfl
  | cons _ _ ih => simp [makeAndGates, ih]

private theorem makeAndGates_fanIn_le :
    ∀ (off : Nat) (lens : List Nat) (g : ACC0GateOp),
      g ∈ makeAndGates off lens → acc0GateFanIn g ≤ lens.sum
  | _, [], _, hg => by simp [makeAndGates] at hg
  | off, len :: lens, g, hg => by
      simp only [makeAndGates, List.mem_cons] at hg
      rcases hg with rfl | hg'
      · simp [acc0GateFanIn, List.sum_cons]
      · exact le_trans (makeAndGates_fanIn_le (off + len) lens g hg') (by simp [List.sum_cons])

private theorem compileDNFofLocal_fanIn_le (vc : Nat) (hvc1 : 1 ≤ vc)
    (D : List (List LocalFormula)) (hvars : ∀ fs ∈ D, ∀ φ ∈ fs, φ.vars.length ≤ vc) :
    ∀ g ∈ (compileDNFofLocal vc D).gates,
      acc0GateFanIn g ≤ max vc (compileDNFofLocal vc D).gates.length := by
  intro g hg
  let pre := preambleGates vc
  let chunks := D.map fun fs => (fs.map (compileCNFClauses vc)).flatten
  let clauses := chunks.flatten
  let ands := makeAndGates (2 * vc) (chunks.map List.length)
  let outGate := ACC0GateOp.orGate ((List.range D.length).map fun i => 2 * vc + clauses.length + i)
  change g ∈ pre ++ clauses ++ ands ++ [outGate] at hg
  have hlen_tot : (compileDNFofLocal vc D).gates.length =
      pre.length + clauses.length + ands.length + 1 := by
    change (pre ++ clauses ++ ands ++ [outGate]).length = _
    simp only [List.length_append, List.length_singleton]
  have hands_len : ands.length = D.length := by
    dsimp only [ands, chunks]; rw [makeAndGates_length_atlas, List.length_map, List.length_map]
  simp only [List.mem_append, List.mem_singleton] at hg
  rcases hg with ((hg_pre | hg_cl) | hg_and) | rfl
  · simp only [pre, preambleGates, List.mem_append, List.mem_map] at hg_pre
    rcases hg_pre with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · exact Nat.zero_le _
    · exact le_trans hvc1 (le_max_left _ _)
  · simp only [clauses, chunks, List.mem_flatten, List.mem_map] at hg_cl
    rcases hg_cl with ⟨ch, ⟨fs, hfs, rfl⟩, hg_ch⟩
    simp only [List.mem_flatten, List.mem_map] at hg_ch
    rcases hg_ch with ⟨cl, ⟨φ, hφ, rfl⟩, hg_cl⟩
    simp only [compileCNFClauses, List.mem_map, List.mem_filter] at hg_cl
    rcases hg_cl with ⟨mask, _, rfl⟩
    have hfl : acc0GateFanIn (.orGate (clauseLits vc φ.vars mask)) = φ.vars.length := by
      dsimp only [acc0GateFanIn]; exact clauseLits_length vc φ.vars mask
    rw [hfl]
    exact le_trans (hvars fs hfs φ hφ) (le_max_left _ _)
  · have hf := makeAndGates_fanIn_le (2 * vc) (chunks.map List.length) g hg_and
    have hsum : (chunks.map List.length).sum = clauses.length := by
      dsimp only [clauses]; rw [← List.length_flatten]
    rw [hsum] at hf
    exact le_trans hf (le_trans (by omega : clauses.length ≤ (compileDNFofLocal vc D).gates.length)
      (le_max_right _ _))
  · have hfo : acc0GateFanIn outGate = D.length := by
      simp [outGate, acc0GateFanIn]
    rw [hfo, ← hands_len]
    exact le_trans (by omega : ands.length ≤ (compileDNFofLocal vc D).gates.length)
      (le_max_right _ _)

private theorem three_pow_csPasses_bound_atlas {k n : Nat} (hn : 8 ≤ n) (hk3 : 3 ≤ cos15K n)
    (hk_eq : k = cos15K n) :
    2 * 3 ^ (csPasses k) ≤ Nat.log 2 (n / k) := by
  have hk_r : k = natRoot8 (Nat.log 2 n / 324) := by
    rw [hk_eq]
    dsimp only [cos15K] at hk3 ⊢; omega
  have h324 : 324 * k ^ 8 ≤ Nat.log 2 n := by
    set S := (Finset.range (Nat.log 2 n / 324 + 1)).filter fun r => r ^ 8 ≤ Nat.log 2 n / 324
    have hne : S.Nonempty := ⟨0, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.succ_pos _), by simp⟩⟩
    have h1 : (natRoot8 (Nat.log 2 n / 324)) ^ 8 ≤ Nat.log 2 n / 324 :=
      (Finset.mem_filter.mp (Finset.max'_mem S hne)).2
    rw [← hk_r] at h1
    exact le_trans (Nat.mul_le_mul_left 324 h1) (Nat.mul_div_le (Nat.log 2 n) 324)
  have h2pow_n : 2 ^ (324 * k ^ 8) ≤ n :=
    le_trans (Nat.pow_le_pow_right (by decide) h324)
      (Nat.pow_log_le_self 2 (by omega : n ≠ 0))
  have hk_le_pow : k ≤ 2 ^ k := Nat.le_of_lt Nat.lt_two_pow_self
  have hk_ge_1 : k ≤ 162 * k ^ 8 := by
    have hp : k ≤ k ^ 8 := Nat.le_self_pow (by decide : 8 ≠ 0) _
    omega
  have hk_le_324 : k ≤ 324 * k ^ 8 := by omega
  have hpow_div : 2 ^ (324 * k ^ 8 - k) ≤ n / k := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < k)]
    calc 2 ^ (324 * k ^ 8 - k) * k ≤ 2 ^ (324 * k ^ 8 - k) * 2 ^ k :=
          Nat.mul_le_mul_left _ hk_le_pow
      _ = 2 ^ ((324 * k ^ 8 - k) + k) := (Nat.pow_add 2 _ _).symm
      _ = 2 ^ (324 * k ^ 8) := by congr 1; omega
      _ ≤ n := h2pow_n
  have hlogN : 324 * k ^ 8 - k ≤ Nat.log 2 (n / k) :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by
      have hp : 1 ≤ 2 ^ (324 * k ^ 8 - k) := Nat.one_le_two_pow
      omega)).mpr hpow_div
  have hcs_lt : ¬(k ≤ 2) := by omega
  dsimp only [csPasses]
  simp only [hcs_lt, ↓reduceIte]
  have hclog_le : Nat.clog 2 k ≤ Nat.log 2 k + 1 := by
    have hlt2 : k ≤ 2 ^ (Nat.log 2 k + 1) :=
      le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k)
    exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hlt2
  have h3_bound : 3 ^ (4 * Nat.clog 2 k) ≤ 81 * k ^ 7 := by
    have hexp : 4 * Nat.clog 2 k ≤ 4 * Nat.log 2 k + 4 := by omega
    calc 3 ^ (4 * Nat.clog 2 k)
        ≤ 3 ^ (4 * Nat.log 2 k + 4) := Nat.pow_le_pow_right (by decide) hexp
      _ = 81 * (3 ^ 4) ^ (Nat.log 2 k) := by
          rw [Nat.pow_add, Nat.pow_mul, show 3 ^ 4 = 81 by decide, Nat.mul_comm]
      _ ≤ 81 * (2 ^ 7) ^ (Nat.log 2 k) :=
          Nat.mul_le_mul_left 81 (Nat.pow_le_pow_left (by decide : 3 ^ 4 ≤ 2 ^ 7) _)
      _ = 81 * (2 ^ Nat.log 2 k) ^ 7 := by rw [← Nat.pow_mul, Nat.mul_comm 7 _, Nat.pow_mul]
      _ ≤ 81 * k ^ 7 :=
          Nat.mul_le_mul_left 81 (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) 7)
  have hk7_le_k8 : k ^ 7 ≤ k ^ 8 := Nat.pow_le_pow_right (by omega) (by decide)
  have hfin : 2 * 3 ^ (4 * Nat.clog 2 k) ≤ 324 * k ^ 8 - k := by
    have := Nat.mul_le_mul_left 2 (le_trans h3_bound (Nat.mul_le_mul_left 81 hk7_le_k8))
    omega
  exact le_trans hfin hlogN

private theorem cos15AdditionDisjuncts_vars_le (k N : Nat) :
    ∀ fs ∈ cos15AdditionDisjuncts k N, ∀ φ ∈ fs, φ.vars.length ≤ 2 * 3 ^ (csPasses k) := by
  have hinit_V : ∀ row ∈ cos15InitialRows k N, ∀ φ ∈ row, φ.vars.length ≤ 1 := by
    intro row hr φ hφ
    simp only [cos15InitialRows, List.mem_map, List.mem_range] at hr
    rcases hr with ⟨_, _, rfl⟩
    simp only [List.mem_map, List.mem_range] at hφ
    rcases hφ with ⟨_, _, rfl⟩
    simp [LocalFormula.vars]
  have hinit_W : ∀ row ∈ cos15InitialRows k N, row.length ≤ N := by
    intro row hr
    simp only [cos15InitialRows, List.mem_map, List.mem_range] at hr
    rcases hr with ⟨_, _, rfl⟩; simp
  have hinit_vc : ∀ row ∈ cos15InitialRows k N, ∀ φ ∈ row, ∀ v ∈ φ.vars, v < k * N := by
    intro row hr φ hφ v hv
    simp only [cos15InitialRows, List.mem_map, List.mem_range] at hr
    rcases hr with ⟨a, ha, rfl⟩
    simp only [List.mem_map, List.mem_range] at hφ
    rcases hφ with ⟨b, hb, rfl⟩
    simp only [LocalFormula.vars, List.mem_singleton] at hv; subst hv
    have hlt : a * N + (N - 1 - b) < (a + 1) * N := by rw [Nat.succ_mul]; omega
    exact lt_of_lt_of_le hlt (Nat.mul_le_mul_right N ha)
  have hred := csReduce_spec k (cos15InitialRows k N) N (k * N) (by simp [cos15InitialRows])
    hinit_V hinit_W hinit_vc
  set red := csReduce k (cos15InitialRows k N)
  have hget_vars : ∀ (idx i : Nat),
      ((red.getD idx []).getD i (.const false)).vars.length ≤ 3 ^ (csPasses k) := by
    intro idx i
    simp only [List.getD_eq_getElem?_getD]
    cases hr : red[idx]? with
    | none => simp only [Option.getD_none, List.getElem?_nil]; exact Nat.zero_le _
    | some row =>
        have hmem := List.mem_of_getElem? hr
        simp only [Option.getD_some]
        cases hi : row[i]? with
        | none => simp only [Option.getD_none]; exact Nat.zero_le _
        | some φ =>
            simp only [Option.getD_some]
            exact hred.2.2.1 row hmem φ (List.mem_of_getElem? hi)
  intro fs hfs φ hφ
  simp only [cos15AdditionDisjuncts, List.mem_append, List.mem_map, List.mem_range] at hfs
  rcases hfs with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨j, _, rfl⟩
  · simp only [List.mem_singleton] at hφ; subst hφ
    exact le_trans (hget_vars 0 _) (by omega)
  · simp only [List.mem_singleton] at hφ; subst hφ
    exact le_trans (hget_vars 1 _) (by omega)
  · simp only [List.singleton_append, List.mem_cons, List.mem_map, List.mem_range] at hφ
    rcases hφ with rfl | ⟨t, _, rfl⟩ <;>
      (simp only [LocalFormula.vars, List.length_append]
       exact Nat.le_trans (Nat.add_le_add (hget_vars 0 _) (hget_vars 1 _)) (by omega))

/-- Compiles `cos15HardLang` into an explicit depth-`≤ 3`, polynomial-wire, unit-weight
`TC0Circuit` family, witnessing `InDepth3TC0 cos15HardLang`, `InTC0Wires cos15HardLang`,
`InTC0 cos15HardLang`, and `InPPoly cos15HardLang`. -/
theorem cos15_hardLang_in_depth3_tc0_and_ppoly :
    InDepth3TC0 cos15HardLang ∧
    PNP.Depth3TC0AndPRFFrontier.InTC0Wires cos15HardLang ∧
    InTC0 cos15HardLang ∧
    PNP.ConstructiveKarpLipton.InPPoly cos15HardLang := by
  let C : Nat → ACC0Circuit 2 := fun n =>
    if n < 8 then { varCount := n, gates := [.const false], output := 0 }
    else compileDNFofLocal n (cos15AdditionDisjuncts (cos15K n) (n / cos15K n))
  let T : Nat → TC0Circuit := fun n => acc0CircuitToTC0 (C n)
  have hT_spec : ∀ n,
      (T n).WellFormed ∧ (T n).varCount = n ∧ (T n).depth ≤ 3 ∧
      (T n).gates.length ≤ 120 * (n + 2) ^ 6 ∧
      tc0WireCount (T n) ≤ 120 * (n + 2) ^ 6 ∧
      (T n).maxAbsWeight ≤ 120 * (n + 2) ^ 6 ∧
      ∀ x ∈ PNP.ConstructiveKarpLipton.wordsOfLen n, (T n).eval x = cos15HardLang x := by
    intro n
    by_cases hn8 : n < 8
    · let C0 : ACC0Circuit 2 := { varCount := n, gates := [.const false], output := 0 }
      have hC0_wf : C0.WellFormed := ⟨Nat.zero_lt_one, fun ⟨i, hi⟩ => by
        have hi0 : i = 0 := Nat.lt_one_iff.mp (by simpa [C0] using hi)
        subst hi0; rfl⟩
      have hC0_pure : acc0CircuitIsPure C0 := fun g hg => by
        simp [C0] at hg; subst hg; rfl
      have hspec := acc0CircuitToTC0_spec C0 hC0_wf hC0_pure 0 (fun g hg => by
        simp [C0] at hg; subst hg; rfl)
      have hT_eq : T n = acc0CircuitToTC0 C0 := by simp [T, C, hn8, C0]
      have hpow6 : 1 ≤ (n + 2) ^ 6 := Nat.one_le_pow 6 (n + 2) (by omega)
      have hdep0 : C0.depth = 0 := by simp [C0, ACC0Circuit.depth, acc0Depths, acc0GateDepth]
      have hgate1 : C0.gates.length = 1 := rfl
      have hwire1 : tc0WireCount (acc0CircuitToTC0 C0) ≤ 1 := by
        simpa [hgate1] using hspec.2.2.2.2.2.1
      refine ⟨hT_eq ▸ hspec.1, hT_eq ▸ hspec.2.1,
        by rw [hT_eq, hspec.2.2.1, hdep0]; omega,
        by rw [hT_eq, hspec.2.2.2.1, hgate1]; omega,
        by rw [hT_eq]; exact le_trans hwire1 (by omega),
        by have hm := hspec.2.2.2.2.1; rw [hT_eq]; omega,
        fun x hx => ?_⟩
      have hlen : x.length = n := (PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff n x).mp hx
      rw [hT_eq, hspec.2.2.2.2.2.2 x]
      have hev0 : C0.eval x = false := rfl
      rw [hev0]
      simp [cos15HardLang, hlen, hn8]
    · have hn_ge8 : 8 ≤ n := Nat.not_lt.mp hn8
      set k := cos15K n
      set N := n / k
      have hk2 : 2 ≤ k := le_max_left 2 _
      have hk_mul : k * N ≤ n := Nat.mul_div_le n k
      have hlog : 2 * 3 ^ (csPasses k) ≤ Nat.log 2 N := by
        by_cases hk3 : 3 ≤ k
        · exact three_pow_csPasses_bound_atlas hn_ge8 hk3 rfl
        · have hk_eq2 : k = 2 := by omega
          have hN4 : 4 ≤ N := by dsimp only [N]; rw [hk_eq2]; omega
          have hc0 : csPasses k = 0 := by simp [csPasses, hk_eq2]
          rw [hc0]; simp only [pow_zero, Nat.mul_one]
          exact (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr hN4
      have hN4 : 4 ≤ N := by
        by_cases hk3 : 3 ≤ k
        · have hcs1 : 1 ≤ csPasses k := by
            have hnk : ¬(k ≤ 2) := by omega
            dsimp only [csPasses]; simp only [hnk, ↓reduceIte]
            have := Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < k)
            omega
          have h3p : 3 ≤ 3 ^ csPasses k :=
            le_trans (by decide : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by decide) hcs1)
          have hlog3 : 3 ≤ Nat.log 2 N := by omega
          have hN_ne : N ≠ 0 := by
            by_contra h0; rw [h0] at hlog3; simp at hlog3
          exact le_trans (by decide : 4 ≤ 2 ^ 3)
            (le_trans (Nat.pow_le_pow_right (by decide) hlog3) (Nat.pow_log_le_self 2 hN_ne))
        · have hk_eq2 : k = 2 := by omega
          dsimp only [N]; rw [hk_eq2]; omega
      have hlem := cos15_lemma4_1_depth3_ac0 k N n hN4 hk_mul hlog
      set C1 := compileDNFofLocal n (cos15AdditionDisjuncts k N)
      have hlog_le_n : Nat.log 2 N ≤ n := by
        by_cases hN0 : N = 0
        · simp [hN0]
        · have hlt : Nat.log 2 N < 2 ^ Nat.log 2 N := Nat.lt_two_pow_self
          have hleN : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 hN0
          have hNn : N ≤ n := Nat.div_le_self n k
          omega
      have hvars : ∀ fs ∈ cos15AdditionDisjuncts k N, ∀ φ ∈ fs, φ.vars.length ≤ n := by
        intro fs hfs φ hφ
        have hv1 := cos15AdditionDisjuncts_vars_le k N fs hfs φ hφ
        omega
      have hfan := compileDNFofLocal_fanIn_le n (by omega) (cos15AdditionDisjuncts k N) hvars
      have hspec := acc0CircuitToTC0_spec C1 hlem.1 hlem.2.2.2.1
        (max n C1.gates.length) hfan
      have hC_eq : C n = C1 := by dsimp only [C, C1, k, N]; simp [hn8]
      have hT_eq : T n = acc0CircuitToTC0 C1 := by simp [T, hC_eq]
      have hN_le : N ≤ n := Nat.div_le_self n k
      have hN2 : N ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hN_le 2
      have hN3 : (2 * N + N ^ 2) * N ≤ (2 * n + n ^ 2) * n := Nat.mul_le_mul (by omega) hN_le
      have hn3_bound : 2 * n + (2 * n + n ^ 2) * n + 3 * n + 1 ≤ 10 * (n + 2) ^ 3 := by
        have hm1 : 2 * n * n ≤ 2 * (n + 2) ^ 3 := by
          have h1 : n * n ≤ (n + 2) * (n + 2) := Nat.mul_le_mul (by omega) (by omega)
          have h2 : (n + 2) * (n + 2) ≤ (n + 2) * (n + 2) * (n + 2) :=
            Nat.le_mul_of_pos_right _ (by omega)
          have hpow3 : (n + 2) ^ 3 = (n + 2) * (n + 2) * (n + 2) := by
            rw [Nat.pow_succ, Nat.pow_two, Nat.mul_assoc]
          have : 2 * n * n = 2 * (n * n) := Nat.mul_assoc 2 n n
          omega
        have hm2 : n ^ 2 * n ≤ (n + 2) ^ 3 := by
          rw [← Nat.pow_succ]; exact Nat.pow_le_pow_left (by omega) 3
        have hm3 : (2 * n + n ^ 2) * n = 2 * n * n + n ^ 2 * n := Nat.add_mul _ _ _
        have h1_le : 1 ≤ (n + 2) ^ 3 := Nat.one_le_pow 3 (n + 2) (by omega)
        have hn_le : n ≤ (n + 2) ^ 3 :=
          le_trans (by omega : n ≤ n + 2) (Nat.le_self_pow (by decide : 3 ≠ 0) (n + 2))
        omega
      have hG_bound : C1.gates.length ≤ 10 * (n + 2) ^ 3 := by
        have hlen1 := hlem.2.2.2.2.1
        have hN3' : (2 * N + N ^ 2) * N + 3 * N ≤ (2 * n + n ^ 2) * n + 3 * n := by omega
        omega
      have hM_bound : max n C1.gates.length ≤ 10 * (n + 2) ^ 3 := by
        have hn_le : n ≤ (n + 2) ^ 3 :=
          le_trans (by omega : n ≤ n + 2) (Nat.le_self_pow (by decide : 3 ≠ 0) (n + 2))
        omega
      have hpow_pos : 1 ≤ (n + 2) ^ 3 := Nat.one_le_pow 3 (n + 2) (by omega)
      have hpow6_eq : (n + 2) ^ 3 * (n + 2) ^ 3 = (n + 2) ^ 6 := by
        rw [← Nat.pow_add]
      have hwire_bound : C1.gates.length * (1 + max n C1.gates.length) ≤ 120 * (n + 2) ^ 6 := by
        have h1 : 1 + max n C1.gates.length ≤ 11 * (n + 2) ^ 3 := by omega
        calc C1.gates.length * (1 + max n C1.gates.length)
            ≤ (10 * (n + 2) ^ 3) * (11 * (n + 2) ^ 3) := Nat.mul_le_mul hG_bound h1
          _ = (10 * 11) * ((n + 2) ^ 3 * (n + 2) ^ 3) := by ac_rfl
          _ = 110 * (n + 2) ^ 6 := by rw [show 10 * 11 = 110 by decide, hpow6_eq]
          _ ≤ 120 * (n + 2) ^ 6 := Nat.mul_le_mul_right _ (by decide)
      have hG6 : C1.gates.length ≤ 120 * (n + 2) ^ 6 :=
        le_trans hG_bound (by
          have : 10 * (n + 2) ^ 3 ≤ 10 * (n + 2) ^ 6 :=
            Nat.mul_le_mul_left 10 (Nat.pow_le_pow_right (by omega) (by decide))
          omega)
      have h6pos : 1 ≤ 120 * (n + 2) ^ 6 := by
        have := Nat.one_le_pow 6 (n + 2) (by omega); omega
      refine ⟨hT_eq ▸ hspec.1, (hT_eq ▸ hspec.2.1).trans hlem.2.1,
        by rw [hT_eq, hspec.2.2.1]; exact hlem.2.2.1,
        by rw [hT_eq, hspec.2.2.2.1]; exact hG6,
        by rw [hT_eq]; exact le_trans hspec.2.2.2.2.2.1 hwire_bound,
        by rw [hT_eq]; exact le_trans hspec.2.2.2.2.1 h6pos,
        fun x hx => ?_⟩
      have hlen : x.length = n := (PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff n x).mp hx
      rw [hT_eq, hspec.2.2.2.2.2.2 x]
      let xm : Mat k N := fun i j => PNP.OracleCircuit.lookup x (i.val * N + j.val)
      have hev := (hlem.2.2.2.2.2.2.2.2.2.2 x xm fun _ _ => rfl).1
      rw [hev]
      dsimp only [cos15HardLang]
      have hn8' : ¬x.length < 8 := hlen.symm ▸ hn8
      simp only [hn8', ↓reduceIte]
      have hk_len : cos15K x.length = k := congrArg cos15K hlen
      have hN_len : x.length / cos15K x.length = N := by rw [hlen]
      subst hlen
      rfl
  have hd3 : InDepth3TC0 cos15HardLang :=
    ⟨120, 6, T, fun n => (hT_spec n).1, fun n => (hT_spec n).2.1, fun n => (hT_spec n).2.2.1,
     fun n => (hT_spec n).2.2.2.1, fun n => (hT_spec n).2.2.2.2.1,
     fun n => (hT_spec n).2.2.2.2.2.1, fun n => (hT_spec n).2.2.2.2.2.2⟩
  have htw : PNP.Depth3TC0AndPRFFrontier.InTC0Wires cos15HardLang :=
    ⟨3, 120, 6, T, fun n => (hT_spec n).1, fun n => (hT_spec n).2.1, fun n => (hT_spec n).2.2.1,
     fun n => (hT_spec n).2.2.2.1, fun n => (hT_spec n).2.2.2.2.1,
     fun n => (hT_spec n).2.2.2.2.2.1, fun n => (hT_spec n).2.2.2.2.2.2⟩
  exact ⟨hd3, htw, inDepth3TC0_implies_inTC0 hd3, inDepth3TC0_implies_inPPoly hd3⟩

/-- Monotone circuit model bridge uniting `MonMajCircuit.toTC0Circuit_spec`, `monMaj_family_inTC0`,
`b2CircuitToMonMaj_spec`, and `depthLe1_to_const_or_weightedThresh`. -/
theorem cos15_monMaj_cross_model_bridge :
    (∀ C : MonMajCircuit, C.WellFormed →
      let T := C.toTC0Circuit
      T.WellFormed ∧ T.varCount = C.varCount ∧ T.depth = C.depth ∧
      T.gates.length = C.gates.length ∧ T.maxAbsWeight ≤ 1 ∧
      tc0WireCount T = C.gates.length + C.size ∧ ∀ x : Word, T.eval x = C.eval x) ∧
    (∀ (L : Word → Bool) (d A k : Nat) (C : Nat → MonMajCircuit),
      (∀ n, (C n).WellFormed) → (∀ n, (C n).varCount = n) → (∀ n, (C n).depth ≤ d) →
      (∀ n, (C n).gates.length ≤ A * (n + 2) ^ k) → 1 ≤ A →
      (∀ n, ∀ x ∈ PNP.ConstructiveKarpLipton.wordsOfLen n, (C n).eval x = L x) → InTC0 L) ∧
    (∀ C : PNP.NearMaxCircuitAndLinearBounds.B2Circuit,
      C.WellFormed → b2CircuitIsMonotone C →
      let M := b2CircuitToMonMaj C
      M.WellFormed ∧ M.varCount = C.varCount ∧ M.size ≤ 2 * C.size + 1 ∧
      ∀ z : Word, z.length = C.varCount → M.eval z = C.eval z) ∧
    (∀ {k N : Nat} (C : MonMajCircuit), C.WellFormed → C.varCount = k * N → C.depth ≤ 1 →
      (∃ b : Bool, ∀ x : Mat k N, C.eval (encodeMat x) = b) ∨
      ∃ g : WeightedThresh k N,
        g.totalWeight ≤ max C.size 1 ∧
        ∀ x : Mat k N, C.eval (encodeMat x) = g.eval x) :=
  ⟨fun C hC => C.toTC0Circuit_spec hC,
   fun _ d A k C hwf hvc hdep hsz hA hev => monMaj_family_inTC0 d A k C hwf hvc hdep hsz hA hev,
   fun C hC hm => b2CircuitToMonMaj_spec C hC hm,
   fun C hC hvc hdep => depthLe1_to_const_or_weightedThresh C hC hvc hdep⟩

/-! ## Section 3: Master `Type 0` `COS15` Atlas -/

/-- Comprehensive `Type 0` master atlas packaging every theorem, finite kernel witness, erratum
repair (`[COS15-E1]`–`[COS15-E4]`), cross-model compiler, and barrier bridge of Chen, Oliveira, and
Servedio (`STOC 2017`, `10.1145/3055399.3055425`; `arXiv:1508.03061`). -/
structure COS15MonotoneMajorityMasterAtlas : Type where
  -- (1) Concrete `U_{2,2}` and `U_{2,3}` explicit monotone majority witnesses.
  u22_u23_witnesses :
    ComputesAddition (singleThrAddCircuit 2 2) 2 2 ∧
    (singleThrAddCircuit 2 2).depth ≤ 1 ∧
    (singleThrAddCircuit 2 2).size = 6 ∧
    ComputesAddition (singleThrAddCircuit 2 3) 2 3 ∧
    (singleThrAddCircuit 2 3).depth ≤ 1 ∧
    (singleThrAddCircuit 2 3).size = 14 ∧
    ComputesAddition (buildCarryTreeCircuit 2 2 1 1) 2 2 ∧
    (buildCarryTreeCircuit 2 2 1 1).depth ≤ 2 ∧
    (buildCarryTreeCircuit 2 2 1 1).size ≤ 24
  -- (2) `[COS15-E1]`–`[COS15-E4]` explicit counterexamples, errata repairs, and budget witnesses.
  errata_and_sanity_witnesses :
    ((eventA 4 2 15 1 = false ∧ eventB_paperLiteral 4 15 1 = false ∧
        eventB 4 15 1 = true ∧ decide (2 ^ 4 ≤ 15 + 1) = true) ∧
      (∀ y z : Nat, y < 32 → z < 32 →
        (eventA 4 1 y z || eventB 4 y z) = decide (2 ^ 4 ≤ y + z))) ∧
    (let x : Mat 2 1 := fun _ _ => true;
      additionThresh 2 1 x = true ∧
      additionThresh 2 2 (padLSBMat (by decide : 1 ≤ 2) x) = true ∧
      additionThresh 2 2 (padMSBMat (by decide : 1 ≤ 2) x) = false) ∧
    (∀ d n ℓ : Nat, 1 ≤ n → 2 ≤ ℓ → ℓ - 1 < 2 ^ (cos15NStar d n ℓ)) ∧
    (cos15Eps 2 = 1 / 2 ^ 24 ∧ cos15Delta 2 2 = 1 / 2 ^ 24 ∧ 7 * cos15Delta 2 2 ≤ 1 / 256)
  -- (3) COS15 `Lemma 2.1` base-level depth-1 weighted-threshold advantage bounds (`YES_1, NO_1`,
  -- `YES'_1, NO'_1`) and column-dominance claims (`Claim 2.2`, `Claim 2.2'`).
  base_level_lemma2_1_and_claim2_2 :
    (∀ {n N1 : Nat} {ε : ℚ}, 1 ≤ n → ∀ (hN1 : 0 < N1), (n : ℚ) ≤ (N1 : ℚ) * ε →
      ∀ F : MonMajCircuit, F.WellFormed → F.varCount = 2 * N1 → F.depth ≤ 1 →
        F.size ≤ 2 ^ (n - 1) →
        (yes1Dist N1 hN1).prob (fun x => F.eval (encodeMat x)) +
          (no1Dist N1).prob (fun y => !(F.eval (encodeMat y))) ≤ 1 + ε) ∧
    (∀ {n N1 : Nat} {ε : ℚ}, 1 ≤ n → ∀ (hN1 : 0 < N1), (n : ℚ) ≤ (N1 : ℚ) * ε →
      ∀ F : MonMajCircuit, F.WellFormed → F.varCount = 2 * N1 → F.depth ≤ 1 →
        F.size ≤ 2 ^ (n - 1) →
        (yes1PrimeDist N1).prob (fun x => F.eval (encodeMat x)) +
          (no1PrimeDist N1 hN1).prob (fun y => !(F.eval (encodeMat y))) ≤ 1 + ε)
  -- (4) COS15 inductive distribution projections (`Fact 2.3`, `Fact 2.4`, `Lemma 2.5`,
  -- `Lemma 2.6`).
  inductive_distributions_and_hardwiring :
    (∀ {d n ℓ : Nat} (hn : 1 ≤ n), 1 ≤ ℓ → ℓ ≤ d →
      cos15N d n ℓ ≤ (2 * n) ^ ℓ * 2 ^ (12 * d) ∧
      cos15N d n ℓ ≤ (2 ^ 13 * n) ^ d) ∧
    (∀ {d n k : Nat} (hn : 1 ≤ n) (hk : 1 ≤ k),
      let prev := cos15LevelDists (d := d) hn k hk;
      (∀ x : Mat (k + 1) (n * cos15N d n k),
        (cos15YesStarDist hn prev).supp x →
          additionSum x = 2 ^ (n * cos15N d n k)) ∧
      (∀ y : Mat (k + 1) (n * cos15N d n k),
        (cos15NoStarDist hn prev).supp y →
          additionSum y = 2 ^ (n * cos15N d n k) - (k + 1))) ∧
    (∀ {d n k : Nat} (hn : 1 ≤ n) (F : MonMajCircuit),
      F.WellFormed → F.varCount = ((k + 2) + 1) * cos15N d n (k + 2) →
      let prev := cos15LevelDists (d := d) hn (k + 1) (by omega);
      let cur := cos15LevelDists (d := d) hn (k + 2) (by omega);
      ∃ Fstar : MonMajCircuit,
        Fstar.WellFormed ∧ Fstar.varCount = (k + 2) * (n * cos15N d n (k + 1)) ∧
        Fstar.size = F.size ∧ Fstar.depth = F.depth ∧
        cur.yes.prob (fun x => F.eval (encodeMat x)) +
          cur.no.prob (fun y => !(F.eval (encodeMat y))) ≤
        (cos15YesStarDist hn prev).prob (fun x => Fstar.eval (encodeMat x)) +
          (cos15NoStarDist hn prev).prob (fun y => !(Fstar.eval (encodeMat y))))
  -- (5) COS15 stopped-Azuma good-round tail (`Claim 2.9`), induction step (`Lemma 2.7`), and
  -- main depth-`d` monotone majority lower bound (`Theorem 1`).
  theorem1_addition_depth_lb :
    ∀ (d n N : Nat), 2 ≤ d → 2 ^ (60 * d) ≤ n → (2 ^ 13 * n) ^ d ≤ N →
      ∀ C : MonMajCircuit, ComputesAddition C d N → C.depth ≤ d →
        2 ^ (n / 2 ^ (60 * d)) < C.size
  -- (6) COS15 Section 3 base-`k` carry-tree upper bounds (`Claim 3.1`, `Lemma 3.2`,
  -- `buildCarryTreeCircuit_spec`, `singleThrAddCircuit_spec`, and `Theorem 2`).
  theorem2_addition_depth_ub :
    (∀ (k d N : Nat), 2 ≤ k → 2 ≤ d → 2 ≤ N →
      ∃ C : MonMajCircuit, ComputesAddition C k N ∧ C.depth ≤ d ∧
        (C.size : ℝ) ≤ (2 : ℝ) ^ (6 * ((N : ℝ) ^ (1 / (d : ℝ)) * Real.logb 2 (k : ℝ) +
          Real.logb 2 (N : ℝ)))) ∧
    (∀ (k n M b : Nat), 2 ≤ k → 2 ≤ n → k ≤ 2 ^ M →
      let C := buildCarryTreeCircuit k n M b;
      ComputesAddition C k (M * n ^ b) ∧ C.depth ≤ 1 + b ∧
      C.size ≤ n ^ b * ((k - 1) * k * (k * (2 ^ M - 1))) +
        (∑ j ∈ Finset.range b, n ^ j) * ((k - 1) * k * k ^ (n + 1))) ∧
    (∀ (k N : Nat),
      let C := singleThrAddCircuit k N;
      ComputesAddition C k N ∧ C.depth ≤ 1 ∧ C.size = k * (2 ^ N - 1))
  -- (7) COS15 Section 4.1 carry-save depth-3 pure `AC⁰` upper bound (`cos15_eventAB_iff`,
  -- `Lemma 4.1`) and strengthened Ajtai–Gurevich separation (`Theorem 3`).
  theorem3_ajtai_gurevich_and_lemma4_1 :
    (∀ N r y z : Nat, y < 2 ^ (N + r) → z < 2 ^ (N + r) →
      (eventA N r y z || eventB N y z) = decide (2 ^ N ≤ y + z)) ∧
    (∀ k N vc : Nat, 4 ≤ N → k * N ≤ vc → 2 * 3 ^ (csPasses k) ≤ Nat.log 2 N →
      let C := compileDNFofLocal vc (cos15AdditionDisjuncts k N);
      let A := acc0CircuitToAC0 C;
      C.WellFormed ∧ C.varCount = vc ∧ C.depth ≤ 3 ∧ acc0CircuitIsPure C ∧
      C.gates.length ≤ 2 * vc + (2 * N + N ^ 2) * N + 3 * N + 1 ∧
      A.WellFormed ∧ A.varCount = vc ∧ A.depth ≤ 3 ∧ A.gates.length = C.gates.length ∧
      (∀ g ∈ A.gates, match g with | .mod3 _ => False | _ => True) ∧
      (∀ (w : Word) (x : Mat k N),
        (∀ (i : Fin k) (j : Fin N), PNP.OracleCircuit.lookup w (i.val * N + j.val) = x i j) →
        C.eval w = additionThresh k N x ∧ A.eval w = additionThresh k N x)) ∧
    ((∀ m w₁ w₂, w₁ ∈ PNP.ConstructiveKarpLipton.wordsOfLen m →
        w₂ ∈ PNP.ConstructiveKarpLipton.wordsOfLen m →
        (∀ idx, PNP.OracleCircuit.lookup w₁ idx = true → PNP.OracleCircuit.lookup w₂ idx = true) →
        cos15HardLang w₁ = true → cos15HardLang w₂ = true) ∧
      InPureAC0 cos15HardLang ∧
      (∀ d A deg : Nat, 2 ≤ d → ∃ m : Nat,
        ∀ C : MonMajCircuit, C.WellFormed → C.varCount = m → C.depth ≤ d →
          (∀ w ∈ PNP.ConstructiveKarpLipton.wordsOfLen m, C.eval w = cos15HardLang w) →
          A * (m + 2) ^ deg < C.size))
  -- (8) Cross-model compilers and class inclusions: `cos15HardLang ∈ InDepth3TC0 ∩ InTC0Wires ∩
  -- InTC0 ∩ InPPoly`, `MonMajCircuit ↔ TC0Circuit`, and `B2Circuit → MonMajCircuit`.
  cross_model_and_ppoly_bridges :
    (InDepth3TC0 cos15HardLang ∧ PNP.Depth3TC0AndPRFFrontier.InTC0Wires cos15HardLang ∧
      InTC0 cos15HardLang ∧ PNP.ConstructiveKarpLipton.InPPoly cos15HardLang) ∧
    (∀ C : MonMajCircuit, C.WellFormed →
      let T := C.toTC0Circuit;
      T.WellFormed ∧ T.varCount = C.varCount ∧ T.depth = C.depth ∧
      T.gates.length = C.gates.length ∧ T.maxAbsWeight ≤ 1 ∧
      tc0WireCount T = C.gates.length + C.size ∧ ∀ x : Word, T.eval x = C.eval x) ∧
    (∀ C : PNP.NearMaxCircuitAndLinearBounds.B2Circuit,
      C.WellFormed → b2CircuitIsMonotone C →
      let M := b2CircuitToMonMaj C;
      M.WellFormed ∧ M.varCount = C.varCount ∧ M.size ≤ 2 * C.size + 1 ∧
      ∀ z : Word, z.length = C.varCount → M.eval z = C.eval z)
  -- (9) Unconditional companion bridges (`0` Peano consistency hypotheses): Barrington–Thérien
  -- aperiodic monoid equivalence (`BT88`), `PARITY ∉ PureAC0` vs. `ℤ/2ℤ`, Pich `V⁰ ⊊ VTC⁰`,
  -- constructive `diagonalHardLang ∉ P/poly`, Kannan `Σ₂^p` lower bound, and Allender–Koucký.
  companion_complexity_bridges :
    (∀ L : Word → Bool, InPureAC0 L ↔
      ∃ (M : Type) (_ : Monoid M) (_ : Fintype M) (_ : DecidableEq M),
        AperiodicMonoid M ∧ PolyMonoidComputes M L) ∧
    (¬ InPureAC0 PNP.AC0ParityLowerBound.parityWord ∧
      PolyMonoidComputes (Multiplicative (ZMod 2)) PNP.AC0ParityLowerBound.parityWord ∧
      ¬ ∃ (M : Type) (_ : Monoid M) (_ : Fintype M) (_ : DecidableEq M),
        AperiodicMonoid M ∧ PolyMonoidComputes M PNP.AC0ParityLowerBound.parityWord) ∧
    (Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
      IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm])) ∧
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      (∀ c k N₀ : Nat,
        let n := PNP.KannanTheorem.constructiveKannanIoWitness c k N₀;
        N₀ ≤ n ∧ n ≤ PNP.KannanTheorem.kannanWindowTop c k N₀ ∧
        ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
          (PNP.KannanTheorem.singleKannanLang c k) n (c * (n + 1) ^ k))) ∧
    ((∃ t : Nat, 1 ≤ t ∧
        (¬ PNP.AllenderKouckyTC0Amplification.InNearLinearTC0 t
            PNP.AllenderKouckySelfReducibility.wordProblemS5Word ∨
         ¬ PNP.AllenderKouckyTC0Amplification.InNearLinearTC0 t
            PNP.AlogtimeAndBFVP.bfvpWord)) →
      ∃ L : Word → Bool, PNP.SecondOrderBoundedArith.InNC1 L ∧ ¬ InTC0 L)

/-- Canonical `Type 0` instance of `COS15MonotoneMajorityMasterAtlas` assembling every `COS15`
theorem, `[COS15-E1]`–`[COS15-E4]` witness/repair, compiler, and constructive complexity bridge. -/
def cos15_monotone_majority_atlas : COS15MonotoneMajorityMasterAtlas where
  u22_u23_witnesses := u22_u23_tree_and_single_thr_witness
  errata_and_sanity_witnesses :=
    ⟨⟨e1_erratum_and_N4_exhaustive_witness.1, e1_erratum_and_N4_exhaustive_witness.2.2.2⟩,
     e2_lsb_vs_msb_padding_witness,
     e3_binary_guard_witness.2,
     e4_constant_budget_witness⟩
  base_level_lemma2_1_and_claim2_2 :=
    ⟨fun hn hN1 hε F hwf hvc hdep hsz => lemma2_1_pair1 hn hN1 hε F hwf hvc hdep hsz,
     fun hn hN1 hε F hwf hvc hdep hsz => lemma2_1_pair2 hn hN1 hε F hwf hvc hdep hsz⟩
  inductive_distributions_and_hardwiring :=
    ⟨fun hn h1 hd => fact2_3_width_bound hn h1 hd,
     fun hn hk => fact2_4_star_sums hn hk _,
     fun hn F hwf hvc => lemma2_6_unprimed_to_star hn F hwf hvc⟩
  theorem1_addition_depth_lb := cos15_theorem1_depth_lb
  theorem2_addition_depth_ub :=
    ⟨cos15_theorem2_depth_ub, buildCarryTreeCircuit_spec, singleThrAddCircuit_spec⟩
  theorem3_ajtai_gurevich_and_lemma4_1 :=
    ⟨cos15_eventAB_iff,
     cos15_lemma4_1_depth3_ac0,
     let ht3 := cos15_theorem3_ajtai_gurevich_strengthening
     ⟨ht3.1, ht3.2.1, ht3.2.2.2.2⟩⟩
  cross_model_and_ppoly_bridges :=
    ⟨cos15_hardLang_in_depth3_tc0_and_ppoly,
     cos15_monMaj_cross_model_bridge.1,
     cos15_monMaj_cross_model_bridge.2.2.1⟩
  companion_complexity_bridges :=
    let hpich := PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast
    let hgb := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
    let hak := PNP.AllenderKouckyTC0Amplification.allender_koucky_n_pow_1_plus_eps_separates_tc0_nc1
    ⟨bt88_ac0_aperiodic_equiv,
     ⟨inPureAC0_not_parity, zmod2_computes_parity, zmod2_not_simulated_by_aperiodic⟩,
     ⟨hpich.1.2.2.2.1, hpich.1.2.2.2.2.2⟩,
     ⟨hgb.2.1, fun c k => (hgb.2.2.2 c k).2⟩,
     fun h => (hak.1 h).2.2⟩

/-- `Prop`-level soundness witness for `COS15MonotoneMajorityMasterAtlas` (zero Peano
consistency hypotheses). -/
theorem cos15_monotone_majority_atlas_nonempty :
    Nonempty COS15MonotoneMajorityMasterAtlas :=
  ⟨cos15_monotone_majority_atlas⟩

/-! ## Section 4: Peano-Isolated Grand Barrier & Bounded-Arithmetic Companion -/

/-- **Peano-Isolated Grand Barrier Companion (`cos15_grand_barrier_companion`):**
Connects the unconditional `Type 0` `COS15` atlas (`cos15_monotone_majority_atlas_nonempty`) with:
1. `GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence` (zero-consistency 7-way SAT
   characterization);
2. `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` (relativization vs.
   non-extensional tableau compilation, `Peano ⊬ counterexampleWordwiseEqBstar`, Razborov–Rudich
   natural proofs, indirect diagonalization $\Theta(T^4)$, and Williams meta-complexity).

Note: `Entailment.Consistent Peano` is isolated strictly inside this companion theorem and never
enters `cos15_monotone_majority_atlas`. -/
theorem cos15_grand_barrier_companion
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    Nonempty COS15MonotoneMajorityMasterAtlas ∧
    ((¬PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
      (¬PNP.SATCertificate.satExists.Evalb (M := Nat) ![])) ∧
    ((FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexampleWordwiseEqBstar) ∧
      (∃ p₁ p₂ : PNP.BinaryMachine.Program,
        (∀ (x : PNP.BinaryMachine.Word) (m T : Nat) (w : PNP.BinaryMachine.Word),
          w.length = m →
          PNP.BinaryMachine.evaluate p₁ (x ++ w) T =
            PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
        (∀ (x : PNP.BinaryMachine.Word) (m T : Nat),
          PNP.SATCertificate.compileTableauWord p₁ x m T ≠
            PNP.SATCertificate.compileTableauWord p₂ x m T))) ∧
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    (∀ {B S D_bound T_fast : Nat → Nat},
      PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False) :=
  let h7 := PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence
  let hgb := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  ⟨cos15_monotone_majority_atlas_nonempty,
   h7.1,
   ⟨hgb.1.1.2.2.2.2.2.2, hgb.1.2⟩,
   hgb.2.1.1,
   hgb.2.2.2.1⟩

end PNP.COS15MonotoneMajorityAtlas
