/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BT88AperiodicMonoidAC0Equiv
import PNP.AllenderKouckyTC0Amplification
import PNP.CT19TC0BootstrappingCore

/-!
# Wire-Linear `AC⁰` (`WLAC⁰`), Inverse-Ackermann `λ_d(n)` Hierarchy, & `KPT '05` Wire Lower Bounds

This module formalizes the wire-complexity foundations for constant-depth unbounded-fan-in Boolean
circuits (`AC⁰`) following Koucký, Pudlák, and Thérien (*"Bounded-depth circuits: separating wires
from gates"*, *STOC 2005*, pp. 424–433, `doi:10.1145/1060590.1060629`) and Chandra, Fortune, and
Lipton (*STOC 1983*):

1. **Pure `AC⁰` Wire Complexity (`WLAC⁰`, `Section 1`):**
   - Defines `acc0GateFanIn`, `acc0WireCount` on `ACC0Circuit 2`, `pureAC0WireCount` on
     `AC0ParityLowerBound.AC0Circuit`, `AC0DepthWireBound d Wires L`, depth-explicit wire-linear
     `InWLAC0AtDepth d L`, and `InWLAC0 L`.
   - Proves unconditionally: `inWLAC0_implies_inPureAC0`, `inWLAC0_implies_inTC0Wires`,
     `inWLAC0_implies_inNearLinearTC0Wires` (`∀ t ≥ 1`), `inWLAC0_not_parity`, Boolean closure
     (`const`, `compl`, `and`, `or`), and linear bit-projection closure.
2. **Inverse-Ackermann Hierarchy `λ_d(n)` & `CFL` Prefix-OR Circuits (`Section 2`):**
   - Defines the fast-growing Ackermann hierarchy `ackFast d k` and its computable inverse
     `lambdaInv d n` (`λ_d(n)`), proving strict monotonicity, step growth `ackFast d k < ackFast (d+1) k`,
     unbounded asymptotic separation `∀ d C, ∃ N, C * lambdaInv (d + 1) N < lambdaInv d N`, and
     sub-root domination `∀ d C t, 1 ≤ t → ∃ N, C * lambdaInv d N < natCeilRoot t N`.
   - Constructs explicit depth-`2(d + 1)` pure `AC⁰` multi-output Prefix-OR circuits achieving the
     `O(n · λ_{d+1}(n))` Chandra–Fortune–Lipton wire upper bound unconditionally
     (`cflDepth2PrefixOR_spec` at depth `2`, `O(n log₂ n)` wires).
3. **Canonical Test Languages & Unconditional Depth-2 `Ω(n²)` Separations (`Section 3`):**
   - Formalizes `u2Word` (`U₂` ordered pair witness `∃ i ≤ j, x_{2i} ∧ x_{2j+1}`), `pairSplit`
     (`(⋁ (x_{2i} ∧ x_{2i+1})) ∧ (⋁ (y_{2j} ∧ y_{2j+1}))`), `d1_2_word` (`D_1^{(2)}`), `d1_3_word`
     (`D_1^{(3)}`), `r1_3_word` (`R_1^{(3)}`), and `kB2Word` (`K = (c + a c* b)*`).
   - Proves **unconditionally**: `d1_2_word_in_wlac0` (depth `2`, `≤ 8(n + 1)` wires),
     `pairSplit_in_wlac0_depth3` (depth `3`, `≤ 4(n + 1)` wires) vs. `pairSplit_not_in_wlac0_depth2`
     (`(n/4)² ≤ 2 W` wires at depth `≤ 2`), `u2Word_not_in_wlac0_depth2` (`(n/4)² ≤ 2 W` wires at
     depth `≤ 2`) vs. `u2Word_in_ac0_depth4_log` (`≤ 8(n + 1)(λ_1(n) + 3)` wires at depth `4`),
     yielding the unconditional strict depth separation `WLAC⁰_2 ⊊ WLAC⁰_3` and `WLAC⁰_2 ⊊ AC⁰`.
4. **`KPT '05` Depth-`d` `Ω(n λ_d(n))` Wire Lower Bounds & `DA ∩ NL` Hierarchy (`Section 4`):**
   - Parameterizes the depth-`d` Håstad-switching / Ramsey wire-elimination engine cleanly via
     `KPTWireEliminationPrinciple`, deriving `kpt05_kB2_not_in_wlac0` (`K ∉ WLAC⁰`),
     `kpt05_d1_3_not_in_wlac0` (`D_1^{(3)} ∉ WLAC⁰`), `kpt05_wlac0_strict_subset_pure_ac0`
     (`WLAC⁰ ⊊ AC⁰`), and the strict depth hierarchy `WLAC⁰_{2d} ⊊ WLAC⁰_{2d+2}`.

## Scope & Axiom Hygiene

- Sections 1–3 and the `λ_d(n)` / Prefix-OR upper-bound theorems of Section 2 are proved **100%
  unconditionally** using only Lean's standard axioms (`[propext, Quot.sound, Classical.choice]`;
  all `decide` witnesses are choice-free).
- General depth-`2d` `Ω(n λ_d(n))` lower bounds (`d ≥ 2`) and full `DA ∩ NL ⊆ WLAC⁰` in
  Section 4 are explicitly scoped under the named proposition `KPTWireEliminationPrinciple`.
-/

set_option autoImplicit false

namespace PNP.KPT05WireLinearAC0LowerBoundCore

open PNP.OracleCircuit (Word lookup)
open PNP.ConstructiveKarpLipton (wordsOfLen mem_wordsOfLen_iff)
open PNP.AC0ParityLowerBound (AC0GateOp AC0Circuit ac0EvalGates ac0GateDepth ac0Depths parityWord)
open PNP.ThresholdAndNaturalProofsFrontier (TC0GateOp TC0Circuit tc0EvalGates tc0GateDepth
  tc0Depths InTC0)
open PNP.Depth3TC0AndPRFFrontier (tc0GateFanIn tc0WireCount gates_length_le_wireCount)
open PNP.WilliamsACC0Bridge (ACC0GateOp ACC0Circuit acc0EvalGates acc0GateDepth acc0Depths
  ac0GateToACC0 ac0ToACC0)
open PNP.AllenderKouckyTC0Amplification (natCeilRoot natCeilRoot_pos le_pow_natCeilRoot
  natCeilRoot_min WireSrc evalWireSrcWord ACC0MultiCircuit appendACC0Subcircuit
  appendACC0Subcircuit_eval appendACC0Subcircuit_valid appendACC0Subcircuit_depths
  replicateLayerACC0 replicateLayerACC0_spec toMultiACC0_spec InTC0Wires
  InNearLinearTC0Wires acc0Depths_length)
open PNP.BT88MonoidProgramCore (acc0GateIsPure acc0CircuitIsPure acc0MultiIsPure
  acc0CircuitToMulti InACC0Cond)
open PNP.BT88AperiodicMonoidAC0Equiv (acc0CircuitToAC0 acc0CircuitToAC0_spec InPureAC0
  inPureAC0_not_parity)

/-! ## Section 1: Pure `AC⁰` Wire Complexity (`WLAC⁰`) & Live Class Bridges -/

/-- Fan-in (input wire count) of a single `ACC0GateOp` (`0` for `const`/`input`, `1` for `neg`,
and `srcs.length` for `andGate`/`orGate`/`modGate`). -/
def acc0GateFanIn : ACC0GateOp → Nat
  | .const _ => 0
  | .input _ => 0
  | .neg _ => 1
  | .andGate srcs => srcs.length
  | .orGate srcs => srcs.length
  | .modGate srcs => srcs.length

/-- Wire count of an `ACC0GateOp` list (`1 + acc0GateFanIn g` per gate, matching `tc0WireCount`). -/
def acc0GateListWires (gs : List ACC0GateOp) : Nat :=
  gs.foldl (fun acc g => acc + 1 + acc0GateFanIn g) 0

/-- Total wire count of a single-output `ACC0Circuit m`. -/
def acc0WireCount {m : Nat} (C : ACC0Circuit m) : Nat :=
  acc0GateListWires C.gates

/-- Total wire count of a multi-output `ACC0MultiCircuit m`. -/
def acc0MultiWireCount {m : Nat} (C : ACC0MultiCircuit m) : Nat :=
  acc0GateListWires C.gates

/-- Fan-in of an `AC0ParityLowerBound.AC0GateOp`. -/
def pureAC0GateFanIn : AC0GateOp → Nat
  | .const _ => 0
  | .input _ => 0
  | .neg _ => 1
  | .andGate srcs => srcs.length
  | .orGate srcs => srcs.length
  | .mod3 srcs => srcs.length

/-- Total wire count of an `AC0ParityLowerBound.AC0Circuit`. -/
def pureAC0WireCount (C : AC0Circuit) : Nat :=
  C.gates.foldl (fun acc g => acc + 1 + pureAC0GateFanIn g) 0

private theorem acc0GateListWires_foldl (gs : List ACC0GateOp) (init : Nat) :
    gs.foldl (fun acc g => acc + 1 + acc0GateFanIn g) init = init + acc0GateListWires gs := by
  induction gs generalizing init with
  | nil => simp [acc0GateListWires]
  | cons g gs ih =>
      simp only [acc0GateListWires, List.foldl_cons, Nat.zero_add] at ih ⊢
      rw [ih, ih (1 + acc0GateFanIn g)]; omega

private theorem acc0GateListWires_append (gs₁ gs₂ : List ACC0GateOp) :
    acc0GateListWires (gs₁ ++ gs₂) = acc0GateListWires gs₁ + acc0GateListWires gs₂ := by
  unfold acc0GateListWires; rw [List.foldl_append]; exact acc0GateListWires_foldl gs₂ _

private theorem acc0GateListWires_cons (g : ACC0GateOp) (gs : List ACC0GateOp) :
    acc0GateListWires (g :: gs) = 1 + acc0GateFanIn g + acc0GateListWires gs := by
  simpa [acc0GateListWires] using acc0GateListWires_append [g] gs

private theorem acc0GateListWires_map_eq (f : Nat → ACC0GateOp) (k : Nat)
    (hf : ∀ j, 1 + acc0GateFanIn (f j) = k) :
    ∀ xs : List Nat, acc0GateListWires (xs.map f) = k * xs.length
  | [] => by simp [acc0GateListWires]
  | a :: xs => by
      rw [List.map_cons, acc0GateListWires_cons, List.length_cons,
        acc0GateListWires_map_eq f k hf xs, hf a, Nat.mul_succ]; omega

/-- Every gate list has length at most its total wire count (`gs.length ≤ acc0GateListWires gs`). -/
theorem length_le_acc0GateListWires (gs : List ACC0GateOp) :
    gs.length ≤ acc0GateListWires gs := by
  induction gs with
  | nil => simp [acc0GateListWires]
  | cons g gs ih => rw [List.length_cons, acc0GateListWires_cons]; omega

/-- Every `ACC0Circuit m` has `C.gates.length ≤ acc0WireCount C`. -/
theorem gates_length_le_acc0WireCount {m : Nat} (C : ACC0Circuit m) :
    C.gates.length ≤ acc0WireCount C := length_le_acc0GateListWires C.gates

/-- `acc0CircuitToAC0 C` never increases wire count (`pureAC0WireCount ≤ acc0WireCount`). -/
theorem pureAC0WireCount_acc0CircuitToAC0_le {m : Nat} (C : ACC0Circuit m) :
    pureAC0WireCount (acc0CircuitToAC0 C) ≤ acc0WireCount C := by
  suffices h : ∀ (gs : List ACC0GateOp) (init : Nat),
      (gs.map PNP.BT88AperiodicMonoidAC0Equiv.acc0GateToAC0).foldl
        (fun acc g => acc + 1 + pureAC0GateFanIn g) init ≤
      gs.foldl (fun acc g => acc + 1 + acc0GateFanIn g) init from h C.gates 0
  intro gs; induction gs with
  | nil => intro _; exact Nat.le_refl _
  | cons g gs ih =>
      intro init
      have hg : pureAC0GateFanIn (PNP.BT88AperiodicMonoidAC0Equiv.acc0GateToAC0 g) ≤ acc0GateFanIn g := by
        cases g <;> simp [PNP.BT88AperiodicMonoidAC0Equiv.acc0GateToAC0, pureAC0GateFanIn, acc0GateFanIn]
      simp only [List.map_cons, List.foldl_cons]
      have hfold_mono : ∀ (l : List ACC0GateOp) {a b : Nat}, a ≤ b →
          l.foldl (fun acc g => acc + 1 + acc0GateFanIn g) a ≤
            l.foldl (fun acc g => acc + 1 + acc0GateFanIn g) b := by
        intro l; induction l with
        | nil => intro _ _ hab; exact hab
        | cons x l ihl => intro _ _ hab; simp only [List.foldl_cons]; exact ihl (by omega)
      exact Nat.le_trans (ih _) (hfold_mono gs (by omega))

/-- A language `L` has a pure `AC⁰` depth-`≤ d` circuit family with total wire bound `Wires`. -/
def AC0DepthWireBound (d : Nat) (Wires : Nat → Nat) (L : Word → Bool) : Prop :=
  ∃ C : Nat → ACC0Circuit 2,
    (∀ n, (C n).WellFormed) ∧ (∀ n, (C n).varCount = n) ∧ (∀ n, (C n).depth ≤ d) ∧
    (∀ n, acc0WireCount (C n) ≤ Wires n) ∧ (∀ n, acc0CircuitIsPure (C n)) ∧
    (∀ n, ∀ x ∈ wordsOfLen n, (C n).eval x = L x)

/-- Depth-explicit wire-linear `AC⁰` (`WLAC⁰_d`): languages computed by pure `AC⁰` families of
depth `≤ d` and linear wire count `acc0WireCount (C n) ≤ c * (n + 1)`. -/
def InWLAC0AtDepth (d : Nat) (L : Word → Bool) : Prop :=
  ∃ c : Nat, AC0DepthWireBound d (fun n => c * (n + 1)) L

/-- Wire-linear `AC⁰` (`WLAC⁰`): languages computed in `InWLAC0AtDepth d L` for some constant `d`. -/
def InWLAC0 (L : Word → Bool) : Prop := ∃ d : Nat, InWLAC0AtDepth d L

/-- Monotonicity of `AC0DepthWireBound` in depth and wire cap. -/
theorem ac0DepthWireBound_mono {d₁ d₂ : Nat} {W₁ W₂ : Nat → Nat} {L : Word → Bool}
    (hd : d₁ ≤ d₂) (hW : ∀ n, W₁ n ≤ W₂ n) (h : AC0DepthWireBound d₁ W₁ L) :
    AC0DepthWireBound d₂ W₂ L := by
  rcases h with ⟨C, hwf, hvc, hdep, hwc, hpur, hev⟩
  exact ⟨C, hwf, hvc, fun n => Nat.le_trans (hdep n) hd, fun n => Nat.le_trans (hwc n) (hW n), hpur, hev⟩

/-- Monotonicity of `InWLAC0AtDepth` in the depth cap `d`. -/
theorem inWLAC0AtDepth_mono {d₁ d₂ : Nat} {L : Word → Bool} (hd : d₁ ≤ d₂)
    (h : InWLAC0AtDepth d₁ L) : InWLAC0AtDepth d₂ L := by
  rcases h with ⟨c, hc⟩; exact ⟨c, ac0DepthWireBound_mono hd (fun _ => Nat.le_refl _) hc⟩

/-- Every `InWLAC0` language belongs to `BT88AperiodicMonoidAC0Equiv.InPureAC0`. -/
theorem inWLAC0_implies_inPureAC0 {L : Word → Bool} (h : InWLAC0 L) : InPureAC0 L := by
  rcases h with ⟨d, c, C, hwf, hvc, hdep, hwc, hpur, hev⟩
  refine ⟨d, c, 1, C, hwf, hvc, hdep, fun n => ?_, fun _ => hpur, hev⟩
  calc (C n).gates.length ≤ acc0WireCount (C n) := gates_length_le_acc0WireCount (C n)
    _ ≤ c * (n + 1) := hwc n
    _ ≤ c * (n + 2) ^ 1 := by rw [Nat.pow_one]; exact Nat.mul_le_mul_left c (by omega)

/-- Consequently, `parityWord` does not belong to `InWLAC0`. -/
theorem inWLAC0_not_parity : ¬ InWLAC0 parityWord :=
  fun h => inPureAC0_not_parity (inWLAC0_implies_inPureAC0 h)

/-- Translates a pure `ACC0GateOp` (`const`, `input`, `neg`, `andGate`, `orGate`) into an
equivalent unit-weight `TC0GateOp` (`ltf` with weights `1`). -/
def pureACC0GateToTC0 : ACC0GateOp → TC0GateOp
  | .const b => .const b | .input idx => .input idx | .neg s => .neg s
  | .andGate srcs => .ltf srcs (List.replicate srcs.length 1) (srcs.length : Int)
  | .orGate srcs => .ltf srcs (List.replicate srcs.length 1) 1 | .modGate _ => .const false

private theorem ltfWireSum_ones (prev : List Bool) :
    ∀ srcs : List Nat,
      PNP.ThresholdAndNaturalProofsFrontier.ltfWireSum prev srcs (List.replicate srcs.length 1) =
        ((srcs.filter (lookup prev)).length : Int)
  | [] => by simp [PNP.ThresholdAndNaturalProofsFrontier.ltfWireSum, PNP.ThresholdAndNaturalProofsFrontier.intSum]
  | s :: srcs => by
      simp only [List.length_cons, List.replicate_succ, PNP.ThresholdAndNaturalProofsFrontier.ltfWireSum,
        List.zip_cons_cons, PNP.ThresholdAndNaturalProofsFrontier.intSum_cons, List.filter_cons]
      have ih := ltfWireSum_ones prev srcs; dsimp only [PNP.ThresholdAndNaturalProofsFrontier.ltfWireSum] at ih
      rw [ih]; cases lookup prev s <;> simp [Nat.add_comm]

private theorem filter_length_eq_length_iff_all {α : Type} (p : α → Bool) :
    ∀ xs : List α, (xs.filter p).length = xs.length ↔ xs.all p = true
  | [] => by simp
  | x :: xs => by
      simp only [List.filter_cons, List.length_cons, List.all_cons]
      have hle : (xs.filter p).length ≤ xs.length := List.length_filter_le p xs
      have ih := filter_length_eq_length_iff_all p xs
      cases p x
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
        exact ⟨fun h => by omega, fun h => by cases h⟩
      · simp only [↓reduceIte, List.length_cons, Bool.true_and]
        exact ⟨fun h => ih.mp (by omega), fun h => by rw [ih.mpr h]⟩

private theorem filter_length_pos_iff_any {α : Type} (p : α → Bool) :
    ∀ xs : List α, 1 ≤ (xs.filter p).length ↔ xs.any p = true
  | [] => by simp
  | x :: xs => by
      simp only [List.filter_cons, List.any_cons]; have ih := filter_length_pos_iff_any p xs
      cases hpx : p x <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or, Bool.true_or, List.length_cons]
      · exact ih
      · exact ⟨fun _ => trivial, fun _ => by omega⟩

private theorem pureACC0GateToTC0_eval (x : Word) (prev : List Bool) (g : ACC0GateOp)
    (hp : acc0GateIsPure g = true) : (pureACC0GateToTC0 g).eval x prev = g.eval 2 x prev := by
  cases g with
  | const _ | input _ | neg _ => rfl
  | andGate srcs =>
      dsimp only [pureACC0GateToTC0, TC0GateOp.eval, ACC0GateOp.eval]
      rw [ltfWireSum_ones prev srcs, Bool.eq_iff_iff]; simp only [decide_eq_true_eq]
      have hle : (srcs.filter (lookup prev)).length ≤ srcs.length := List.length_filter_le _ _
      exact ⟨fun h => (filter_length_eq_length_iff_all (lookup prev) srcs).mp (by omega),
        fun h => by rw [(filter_length_eq_length_iff_all (lookup prev) srcs).mpr h]⟩
  | orGate srcs =>
      dsimp only [pureACC0GateToTC0, TC0GateOp.eval, ACC0GateOp.eval]
      rw [ltfWireSum_ones prev srcs, Bool.eq_iff_iff]; simp only [decide_eq_true_eq]
      exact ⟨fun h => (filter_length_pos_iff_any (lookup prev) srcs).mp (by omega),
        fun h => by have := (filter_length_pos_iff_any (lookup prev) srcs).mpr h; omega⟩
  | modGate _ => simp [acc0GateIsPure] at hp

private theorem pureACC0GateToTC0_valid (vc prev : Nat) (g : ACC0GateOp) (hp : acc0GateIsPure g = true) :
    (pureACC0GateToTC0 g).valid vc prev = g.valid vc prev := by
  cases g with
  | const _ | input _ | neg _ => rfl
  | andGate _ | orGate _ => simp [pureACC0GateToTC0, TC0GateOp.valid, ACC0GateOp.valid]
  | modGate _ => simp [acc0GateIsPure] at hp

private theorem pureACC0GateToTC0_depth (ds : List Nat) (g : ACC0GateOp) (hp : acc0GateIsPure g = true) :
    tc0GateDepth ds (pureACC0GateToTC0 g) = acc0GateDepth ds g := by
  cases g with | const _ | input _ | neg _ | andGate _ | orGate _ => rfl | modGate _ => simp [acc0GateIsPure] at hp

private theorem pureACC0GateToTC0_fanIn (g : ACC0GateOp) (hp : acc0GateIsPure g = true) :
    tc0GateFanIn (pureACC0GateToTC0 g) = acc0GateFanIn g := by
  cases g with | const _ | input _ | neg _ | andGate _ | orGate _ => rfl | modGate _ => simp [acc0GateIsPure] at hp

private def tc0GateAbsWeight : TC0GateOp → Nat
  | .ltf _ ws _ => ws.foldl (fun m w => max m w.natAbs) 0 | _ => 0

private theorem pureACC0GateToTC0_maxWeight (g : ACC0GateOp) (hp : acc0GateIsPure g = true) :
    tc0GateAbsWeight (pureACC0GateToTC0 g) ≤ 1 := by
  cases g with
  | const _ | input _ | neg _ => simp [pureACC0GateToTC0, tc0GateAbsWeight]
  | andGate srcs | orGate srcs =>
      dsimp only [pureACC0GateToTC0, tc0GateAbsWeight]
      suffices hs : ∀ (k init : Nat), init ≤ 1 →
          (List.replicate k (1 : Int)).foldl (fun acc w => max acc w.natAbs) init ≤ 1 from
        hs srcs.length 0 (by omega)
      intro k; induction k with
      | zero => intro init hi; simpa using hi
      | succ k ih => intro init hi; simp only [List.replicate_succ, List.foldl_cons]; exact ih _ (by omega)
  | modGate _ => simp [acc0GateIsPure] at hp

/-- Translates any pure `ACC0Circuit 2` into an equivalent unit-weight `TC0Circuit` preserving
exact depth and wire count (`maxAbsWeight ≤ 1`). -/
def pureACC0ToTC0 (C : ACC0Circuit 2) : TC0Circuit :=
  { varCount := C.varCount
    gates := C.gates.map pureACC0GateToTC0
    output := C.output }

/-- Exact preservation of well-formedness, depth, wire count, unit weights (`≤ 1`), and
semantics by `pureACC0ToTC0`. -/
theorem pureACC0ToTC0_spec (C : ACC0Circuit 2) (hC : C.WellFormed) (hp : acc0CircuitIsPure C) :
    let T := pureACC0ToTC0 C
    T.WellFormed ∧ T.varCount = C.varCount ∧ T.depth = C.depth ∧
    tc0WireCount T = acc0WireCount C ∧ T.maxAbsWeight ≤ 1 ∧
    (∀ x : Word, T.eval x = C.eval x) := by
  have hwf_map : (C.gates.map pureACC0GateToTC0).length = C.gates.length := List.length_map _
  have hwfT : (pureACC0ToTC0 C).WellFormed := by
    refine ⟨by simpa [pureACC0ToTC0, hwf_map] using hC.1, fun ⟨i, hi⟩ => ?_⟩
    have hi' : i < C.gates.length := by simpa [pureACC0ToTC0, hwf_map] using hi
    simp only [pureACC0ToTC0, List.getElem_map]
    rw [pureACC0GateToTC0_valid C.varCount i _ (hp _ (List.getElem_mem hi'))]; exact hC.2 ⟨i, hi'⟩
  have hdep_eq : tc0Depths (pureACC0ToTC0 C).gates = acc0Depths C.gates := by
    suffices h : ∀ (gs : List ACC0GateOp) (ds : List Nat), (∀ g ∈ gs, acc0GateIsPure g = true) →
        (gs.map pureACC0GateToTC0).foldl (fun acc g => acc ++ [tc0GateDepth acc g]) ds =
          gs.foldl (fun acc g => acc ++ [acc0GateDepth acc g]) ds from h C.gates [] hp
    intro gs; induction gs with | nil => intro _ _; rfl | cons g gs ih =>
      intro ds hpg; simp only [List.map_cons, List.foldl_cons, pureACC0GateToTC0_depth ds g (hpg g List.mem_cons_self)]
      exact ih _ fun u hu => hpg u (List.mem_cons_of_mem _ hu)
  have hwc_eq : tc0WireCount (pureACC0ToTC0 C) = acc0WireCount C := by
    suffices h : ∀ (gs : List ACC0GateOp) (init : Nat), (∀ g ∈ gs, acc0GateIsPure g = true) →
        (gs.map pureACC0GateToTC0).foldl (fun acc g => acc + 1 + tc0GateFanIn g) init =
          gs.foldl (fun acc g => acc + 1 + acc0GateFanIn g) init from h C.gates 0 hp
    intro gs; induction gs with | nil => intro _ _; rfl | cons g gs ih =>
      intro init hpg; simp only [List.map_cons, List.foldl_cons, pureACC0GateToTC0_fanIn g (hpg g List.mem_cons_self)]
      exact ih _ fun u hu => hpg u (List.mem_cons_of_mem _ hu)
  have hwt_le : (pureACC0ToTC0 C).maxAbsWeight ≤ 1 := by
    dsimp only [TC0Circuit.maxAbsWeight, pureACC0ToTC0]
    suffices h : ∀ (gs : List ACC0GateOp) (init : Nat), init ≤ 1 → (∀ g ∈ gs, acc0GateIsPure g = true) →
        (gs.map pureACC0GateToTC0).foldl (fun acc g => match g with
          | .ltf _ ws _ => max acc (ws.foldl (fun m w => max m w.natAbs) 0) | _ => acc) init ≤ 1 from
      h C.gates 0 (by omega) hp
    intro gs; induction gs with | nil => intro init hi _; simpa using hi | cons g gs ih =>
      intro init hi hpg; have hg := pureACC0GateToTC0_maxWeight g (hpg g List.mem_cons_self)
      simp only [List.map_cons, List.foldl_cons]
      cases g with
      | const _ | input _ | neg _ => exact ih init hi fun u hu => hpg u (List.mem_cons_of_mem _ hu)
      | andGate _ | orGate _ =>
          dsimp only [pureACC0GateToTC0, tc0GateAbsWeight] at hg ⊢
          exact ih (max init _) (by omega) fun u hu => hpg u (List.mem_cons_of_mem _ hu)
      | modGate _ => simp [acc0GateIsPure] at hpg
  have hev_eq : ∀ x : Word, (pureACC0ToTC0 C).eval x = C.eval x := fun x => by
    suffices h : ∀ (gs : List ACC0GateOp) (prev : List Bool), (∀ g ∈ gs, acc0GateIsPure g = true) →
        tc0EvalGates x (gs.map pureACC0GateToTC0) prev = acc0EvalGates 2 x gs prev by
      simp only [TC0Circuit.eval, ACC0Circuit.eval, pureACC0ToTC0]; rw [h C.gates [] hp]
    intro gs; induction gs with | nil => intro _ _; rfl | cons g gs ih =>
      intro prev hpg
      simp only [tc0EvalGates, acc0EvalGates, List.map_cons, List.foldl_cons,
        pureACC0GateToTC0_eval x prev g (hpg g List.mem_cons_self)]
      exact ih _ fun u hu => hpg u (List.mem_cons_of_mem _ hu)
  exact ⟨hwfT, rfl, by simp only [TC0Circuit.depth, ACC0Circuit.depth, hdep_eq], hwc_eq, hwt_le, hev_eq⟩

/-- Every `InWLAC0` language lies in `AllenderKouckyTC0Amplification.InTC0Wires` (with `O(n)`
wires and unit weights `≤ 1`). -/
theorem inWLAC0_implies_inTC0Wires {L : Word → Bool} (h : InWLAC0 L) : InTC0Wires L := by
  rcases h with ⟨d, c, C, hwf, hvc, hdep, hwc, hpur, hev⟩
  refine ⟨d, c + 1, 1, fun n => pureACC0ToTC0 (C n),
    fun n => (pureACC0ToTC0_spec (C n) (hwf n) (hpur n)).1,
    fun n => (pureACC0ToTC0_spec (C n) (hwf n) (hpur n)).2.1.trans (hvc n),
    fun n => (pureACC0ToTC0_spec (C n) (hwf n) (hpur n)).2.2.1 ▸ hdep n,
    fun n => ?_, fun n => ?_, fun n x hx => ?_⟩
  · rw [(pureACC0ToTC0_spec (C n) (hwf n) (hpur n)).2.2.2.1]
    have h1 := hwc n
    rw [Nat.pow_one]
    have hle : c * (n + 1) ≤ (c + 1) * (n + 2) := Nat.mul_le_mul (by omega) (by omega)
    exact Nat.le_trans h1 hle
  · have hwt := (pureACC0ToTC0_spec (C n) (hwf n) (hpur n)).2.2.2.2.1
    have hpos : 1 ≤ (c + 1) * (n + 2) ^ 1 := by
      rw [Nat.pow_one]; exact Nat.mul_pos (by omega) (by omega)
    dsimp only at hwt ⊢
    omega
  · rw [(pureACC0ToTC0_spec (C n) (hwf n) (hpur n)).2.2.2.2.2 x, hev n x hx]

/-- Every `InWLAC0` language lies in `InNearLinearTC0Wires t L` for every `t ≥ 1`. -/
theorem inWLAC0_implies_inNearLinearTC0Wires {L : Word → Bool} (h : InWLAC0 L)
    (t : Nat) (ht : 1 ≤ t) : InNearLinearTC0Wires t L := by
  rcases h with ⟨d, c, C, hwf, hvc, hdep, hwc, hpur, hev⟩
  refine ⟨d, c + 1, 1, fun n => pureACC0ToTC0 (C n),
    fun n => (pureACC0ToTC0_spec (C n) (hwf n) (hpur n)).1,
    fun n => (pureACC0ToTC0_spec (C n) (hwf n) (hpur n)).2.1.trans (hvc n),
    fun n => (pureACC0ToTC0_spec (C n) (hwf n) (hpur n)).2.2.1 ▸ hdep n,
    fun n => ?_, fun n => ?_, fun n x hx => ?_⟩
  · rw [(pureACC0ToTC0_spec (C n) (hwf n) (hpur n)).2.2.2.1]
    have hr : 1 ≤ natCeilRoot t (n + 2) := natCeilRoot_pos ht (by omega)
    have h1 : c * (n + 1) ≤ (c + 1) * (n + 2) := Nat.mul_le_mul (by omega) (by omega)
    exact Nat.le_trans (Nat.le_trans (hwc n) h1) (Nat.le_mul_of_pos_right _ hr)
  · have hwt := (pureACC0ToTC0_spec (C n) (hwf n) (hpur n)).2.2.2.2.1
    have hpos : 1 ≤ (c + 1) * (n + 2) ^ 1 := by
      rw [Nat.pow_one]; exact Nat.mul_pos (by omega) (by omega)
    dsimp only at hwt ⊢
    omega
  · rw [(pureACC0ToTC0_spec (C n) (hwf n) (hpur n)).2.2.2.2.2 x, hev n x hx]

private theorem acc0GateListWires_append_le (pre : List ACC0GateOp)
    (C : ACC0MultiCircuit 2) (inp : Nat → WireSrc) :
    acc0GateListWires (appendACC0Subcircuit pre C inp).1 ≤
      acc0GateListWires pre + 2 * C.varCount + 2 * acc0MultiWireCount C := by
  dsimp only [appendACC0Subcircuit, acc0MultiWireCount]
  rw [acc0GateListWires_append, acc0GateListWires_append]
  have had : acc0GateListWires ((List.range C.varCount).map fun j =>
      PNP.AllenderKouckyTC0Amplification.acc0AdaptGate (inp j)) ≤ 2 * C.varCount := by
    suffices h : ∀ xs : List Nat,
        acc0GateListWires (xs.map fun j =>
          PNP.AllenderKouckyTC0Amplification.acc0AdaptGate (inp j)) ≤ 2 * xs.length by
      simpa using h (List.range C.varCount)
    intro xs; induction xs with
    | nil => simp [acc0GateListWires]
    | cons x xs ih =>
        rw [List.map_cons, acc0GateListWires_cons, List.length_cons]
        have hf : acc0GateFanIn (PNP.AllenderKouckyTC0Amplification.acc0AdaptGate (inp x)) ≤ 1 := by
          cases inp x <;> simp [PNP.AllenderKouckyTC0Amplification.acc0AdaptGate, acc0GateFanIn]
        omega
  have hsh : acc0GateListWires (C.gates.map
      (PNP.AllenderKouckyTC0Amplification.shiftACC0Gate (pre.length + C.varCount) pre.length
        C.varCount inp)) ≤ 2 * acc0GateListWires C.gates := by
    suffices h : ∀ gs : List ACC0GateOp,
        acc0GateListWires (gs.map (PNP.AllenderKouckyTC0Amplification.shiftACC0Gate
          (pre.length + C.varCount) pre.length C.varCount inp)) ≤ 2 * acc0GateListWires gs from
      h C.gates
    intro gs; induction gs with
    | nil => simp [acc0GateListWires]
    | cons g gs ih =>
        rw [List.map_cons, acc0GateListWires_cons, acc0GateListWires_cons]
        have hf : 1 + acc0GateFanIn (PNP.AllenderKouckyTC0Amplification.shiftACC0Gate
            (pre.length + C.varCount) pre.length C.varCount inp g) ≤
            2 * (1 + acc0GateFanIn g) := by
          cases g with
          | const _ => simp [PNP.AllenderKouckyTC0Amplification.shiftACC0Gate, acc0GateFanIn]
          | input idx =>
              dsimp only [PNP.AllenderKouckyTC0Amplification.shiftACC0Gate]
              split_ifs
              · cases inp idx <;>
                  (dsimp only [PNP.AllenderKouckyTC0Amplification.acc0AdaptGate];
                   simp [acc0GateFanIn])
              · simp [acc0GateFanIn]
          | neg _ => simp [PNP.AllenderKouckyTC0Amplification.shiftACC0Gate, acc0GateFanIn]
          | andGate srcs | orGate srcs | modGate srcs =>
              simp [PNP.AllenderKouckyTC0Amplification.shiftACC0Gate, acc0GateFanIn]
              try omega
        omega
  omega

private theorem appendACC0Subcircuit_pure (pre : List ACC0GateOp) (C : ACC0MultiCircuit 2)
    (inp : Nat → WireSrc) (hpre : ∀ g ∈ pre, acc0GateIsPure g = true)
    (hC : acc0MultiIsPure C) :
    ∀ g ∈ (appendACC0Subcircuit pre C inp).1, acc0GateIsPure g = true := by
  intro g hg
  dsimp only [appendACC0Subcircuit] at hg
  rw [List.mem_append, List.mem_append] at hg
  rcases hg with (hg | hg) | hg
  · exact hpre g hg
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg
    cases inp j <;> rfl
  · obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
    have hp := hC g₀ hg₀
    cases g₀ with
    | const _ => rfl
    | input idx =>
        dsimp only [PNP.AllenderKouckyTC0Amplification.shiftACC0Gate]
        split_ifs
        · cases inp idx <;> rfl
        · rfl
    | neg _ | andGate _ | orGate _ => rfl
    | modGate _ => simp [acc0GateIsPure] at hp

/-- Wire-count invariant for `replicateLayerACC0`. -/
theorem replicateLayerACC0_wireCount (count : Nat) (pre : List ACC0GateOp)
    (C : ACC0MultiCircuit 2) (inpFn : Nat → Nat → WireSrc) :
    acc0GateListWires (replicateLayerACC0 count pre C inpFn).1 ≤
      acc0GateListWires pre + count * (2 * C.varCount + 2 * acc0MultiWireCount C) := by
  induction count with
  | zero => simp [replicateLayerACC0]
  | succ k ih =>
      have hstep : replicateLayerACC0 (k + 1) pre C inpFn =
          let res := appendACC0Subcircuit (replicateLayerACC0 k pre C inpFn).1 C (inpFn k)
          (res.1, (replicateLayerACC0 k pre C inpFn).2 ++ res.2) := by
        dsimp only [replicateLayerACC0]
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hstep]
      dsimp only
      have h1 := acc0GateListWires_append_le (replicateLayerACC0 k pre C inpFn).1 C (inpFn k)
      rw [Nat.succ_mul]
      omega

/-- Purity invariant for `replicateLayerACC0`. -/
theorem replicateLayerACC0_pure (count : Nat) (pre : List ACC0GateOp)
    (C : ACC0MultiCircuit 2) (inpFn : Nat → Nat → WireSrc)
    (hpre : ∀ g ∈ pre, acc0GateIsPure g = true) (hC : acc0MultiIsPure C) :
    ∀ g ∈ (replicateLayerACC0 count pre C inpFn).1, acc0GateIsPure g = true := by
  induction count with
  | zero => exact hpre
  | succ k ih =>
      have hstep : replicateLayerACC0 (k + 1) pre C inpFn =
          let res := appendACC0Subcircuit (replicateLayerACC0 k pre C inpFn).1 C (inpFn k)
          (res.1, (replicateLayerACC0 k pre C inpFn).2 ++ res.2) := by
        dsimp only [replicateLayerACC0]
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hstep]
      exact appendACC0Subcircuit_pure _ C (inpFn k) ih hC

/-- Constant Boolean languages lie in `InWLAC0AtDepth 0`. -/
theorem inWLAC0_const (b : Bool) : InWLAC0AtDepth 0 (fun _ => b) :=
  ⟨1, fun n => { varCount := n, gates := [.const b], output := 0 },
    fun n => ⟨by simp, fun ⟨i, hi⟩ => by simp at hi; subst hi; rfl⟩,
    fun _ => rfl, fun n => by simp [ACC0Circuit.depth, acc0Depths, acc0GateDepth],
    fun n => by simp [acc0WireCount, acc0GateListWires, acc0GateFanIn],
    fun _ _ hg => by rw [List.mem_singleton.mp hg]; rfl,
    fun _ _ _ => rfl⟩

/-- `InWLAC0AtDepth d` is closed under Boolean negation with zero depth or wire overhead beyond
one extra `neg` gate (`+1` wire). -/
theorem inWLAC0AtDepth_compl {d : Nat} {L : Word → Bool} (h : InWLAC0AtDepth d L) :
    InWLAC0AtDepth d (fun x => !(L x)) := by
  rcases h with ⟨c, C, hwf, hvc, hdep, hwc, hpur, hev⟩
  refine ⟨c + 2, fun n =>
    { varCount := (C n).varCount, gates := (C n).gates ++ [.neg (C n).output], output := (C n).gates.length },
    fun n => ?_, fun n => hvc n, fun n => ?_, fun n => ?_, fun n => ?_, fun n x hx => ?_⟩
  · refine ⟨by simp, fun ⟨i, hi⟩ => ?_⟩
    rw [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < (C n).gates.length
    · simp only [List.getElem_append_left hlt]; exact (hwf n).2 ⟨i, hlt⟩
    · have hieq : i = (C n).gates.length := by omega
      subst hieq; simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
      exact decide_eq_true (hwf n).1
  · have hstep : acc0Depths ((C n).gates ++ [.neg (C n).output]) =
        acc0Depths (C n).gates ++ [(acc0Depths (C n).gates).getD (C n).output 0] := by
      simp [acc0Depths, List.foldl_append, acc0GateDepth]
    change (acc0Depths ((C n).gates ++ [.neg (C n).output])).foldl max 0 ≤ d
    rw [hstep, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hfold : (acc0Depths (C n).gates).foldl max 0 ≤ d := hdep n
    have hget : (acc0Depths (C n).gates).getD (C n).output 0 ≤ (acc0Depths (C n).gates).foldl max 0 := by
      have hlen : (C n).output < (acc0Depths (C n).gates).length := by rw [acc0Depths_length]; exact (hwf n).1
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
      suffices hf : ∀ (xs : List Nat) (init m : Nat), m ∈ xs → m ≤ xs.foldl max init from
        hf _ 0 _ (List.getElem_mem hlen)
      intro xs; induction xs with | nil => intro _ _ hm; cases hm | cons a xs ih =>
        intro init m hm; rcases List.mem_cons.mp hm with rfl | hm
        · simp only [List.foldl_cons]
          suffices hmono : ∀ (ys : List Nat) (z : Nat), z ≤ ys.foldl max z from
            le_trans (le_max_right init m) (hmono xs _)
          intro ys; induction ys with | nil => intro z; exact Nat.le_refl z | cons y ys ihy =>
            intro z; simp only [List.foldl_cons]; exact le_trans (le_max_left z y) (ihy _)
        · exact ih _ _ hm
    omega
  · have hwc_n := hwc n; dsimp only [acc0WireCount] at hwc_n ⊢
    rw [acc0GateListWires_append, show acc0GateListWires [.neg (C n).output] = 2 from by
      simp [acc0GateListWires, acc0GateFanIn], Nat.add_mul]; omega
  · intro g hg; rcases List.mem_append.mp hg with hg | hg
    · exact hpur n g hg
    · rw [List.mem_singleton.mp hg]; rfl
  · dsimp only [ACC0Circuit.eval]; rw [acc0EvalGates, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hlen : (acc0EvalGates 2 x (C n).gates []).length = (C n).gates.length := by
      have : ∀ (gs : List ACC0GateOp) (p : List Bool), (acc0EvalGates 2 x gs p).length = p.length + gs.length := by
        intro gs; induction gs with | nil => intro p; simp [acc0EvalGates] | cons g gs ih =>
          intro p; simp only [acc0EvalGates, List.foldl_cons] at ih ⊢; rw [ih]; simp; omega
      simpa using this (C n).gates []
    let nv := (ACC0GateOp.neg (C n).output).eval 2 x (acc0EvalGates 2 x (C n).gates [])
    change lookup (acc0EvalGates 2 x (C n).gates [] ++ [nv]) (C n).gates.length = !(L x)
    rw [show lookup (acc0EvalGates 2 x (C n).gates [] ++ [nv]) (C n).gates.length = nv from by
      dsimp only [lookup]; rw [← hlen, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem?_cons_zero, Option.getD_some]]
    have hev_n := hev n x hx; dsimp only [ACC0Circuit.eval] at hev_n; dsimp only [nv, ACC0GateOp.eval]; rw [hev_n]

/-- `InWLAC0` is closed under Boolean negation. -/
theorem inWLAC0_compl {L : Word → Bool} (h : InWLAC0 L) : InWLAC0 (fun x => !(L x)) :=
  let ⟨d, hd⟩ := h; ⟨d, inWLAC0AtDepth_compl hd⟩

/-- Binary Boolean combination (`op = true` gives `&&`, `op = false` gives `||`) of two `InWLAC0`
languages lies in `InWLAC0`, with depth `max d₁ d₂ + 1` and linear wire bound. -/
theorem inWLAC0_combine {d₁ d₂ : Nat} {L₁ L₂ : Word → Bool} (isAnd : Bool)
    (h₁ : InWLAC0AtDepth d₁ L₁) (h₂ : InWLAC0AtDepth d₂ L₂) :
    InWLAC0AtDepth (max d₁ d₂ + 1) (fun x => if isAnd then L₁ x && L₂ x else L₁ x || L₂ x) := by
  rcases h₁ with ⟨c₁, C₁, hwf₁, hvc₁, hdep₁, hwc₁, hpur₁, hev₁⟩
  rcases h₂ with ⟨c₂, C₂, hwf₂, hvc₂, hdep₂, hwc₂, hpur₂, hev₂⟩
  let combCirc (n : Nat) : ACC0Circuit 2 :=
    let res₁ := appendACC0Subcircuit [] (acc0CircuitToMulti (C₁ n)) (fun j => .input j)
    let res₂ := appendACC0Subcircuit res₁.1 (acc0CircuitToMulti (C₂ n)) (fun j => .input j)
    let o₁ := res₁.2.headD 0; let o₂ := res₂.2.headD 0
    let topG := if isAnd then ACC0GateOp.andGate [o₁, o₂] else ACC0GateOp.orGate [o₁, o₂]
    { varCount := n, gates := res₂.1 ++ [topG], output := res₂.1.length }
  have hspec : ∀ n : Nat,
      (combCirc n).WellFormed ∧ (combCirc n).varCount = n ∧ (combCirc n).depth ≤ max d₁ d₂ + 1 ∧
      acc0WireCount (combCirc n) ≤ (2 * c₁ + 2 * c₂ + 8) * (n + 1) ∧
      acc0CircuitIsPure (combCirc n) ∧
      (∀ x ∈ wordsOfLen n, (combCirc n).eval x =
        if isAnd then L₁ x && L₂ x else L₁ x || L₂ x) := by
    intro n
    let M₁ := acc0CircuitToMulti (C₁ n); let M₂ := acc0CircuitToMulti (C₂ n)
    have hm₁ := toMultiACC0_spec (C₁ n) (hwf₁ n); have hm₂ := toMultiACC0_spec (C₂ n) (hwf₂ n)
    have hvcM₁ : M₁.varCount = n := hm₁.2.1.trans (hvc₁ n)
    have hvcM₂ : M₂.varCount = n := hm₂.2.1.trans (hvc₂ n)
    let res₁ := appendACC0Subcircuit [] M₁ (fun j => .input j)
    let res₂ := appendACC0Subcircuit res₁.1 M₂ (fun j => .input j)
    have hv₁ := appendACC0Subcircuit_valid n [] M₁ (fun j => .input j)
      (fun idx => absurd idx.isLt (Nat.not_lt_zero _)) hm₁.1 (fun j hj => by rw [hvcM₁] at hj; exact hj)
    have hv₂ := appendACC0Subcircuit_valid n res₁.1 M₂ (fun j => .input j)
      hv₁.2.1 hm₂.1 (fun j hj => by rw [hvcM₂] at hj; exact hj)
    have hhead_lt : ∀ (outs : List Nat) (bound : Nat),
        (∀ o ∈ outs, o < bound) → outs.length = 1 → outs.headD 0 < bound := fun outs bound ho hl => by
      cases outs with | nil => cases hl | cons a _ => exact ho a List.mem_cons_self
    have ho₁_lt : res₁.2.headD 0 < res₁.1.length := hhead_lt _ _ hv₁.1 (hv₁.2.2.2.trans hm₁.2.2.1)
    have ho₂_lt : res₂.2.headD 0 < res₂.1.length := hhead_lt _ _ hv₂.1 (hv₂.2.2.2.trans hm₂.2.2.1)
    have hr12_le : res₁.1.length ≤ res₂.1.length := by dsimp only [res₂] at *; have := hv₂.2.2.1; omega
    let topG := if isAnd then ACC0GateOp.andGate [res₁.2.headD 0, res₂.2.headD 0]
      else ACC0GateOp.orGate [res₁.2.headD 0, res₂.2.headD 0]
    have hwfC : (combCirc n).WellFormed := by
      let cWire : ACC0Circuit 2 := { varCount := n, gates := res₂.1 ++ [topG], output := res₂.1.length }
      change cWire.WellFormed; refine ⟨by simp [cWire], fun ⟨i, hi⟩ => ?_⟩
      dsimp only [cWire] at hi ⊢; rw [List.length_append, List.length_singleton] at hi
      by_cases hlt : i < res₂.1.length
      · rw [List.getElem_append_left hlt]; exact hv₂.2.1 ⟨i, hlt⟩
      · have hieq : i = res₂.1.length := by omega
        subst hieq; simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
        dsimp only [topG]; cases isAnd <;> simp only [Bool.false_eq_true, ↓reduceIte, ACC0GateOp.valid,
          List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] <;>
          exact ⟨Nat.lt_of_lt_of_le ho₁_lt hr12_le, ho₂_lt⟩
    have hm₁d : M₁.depth = (C₁ n).depth := hm₁.2.2.2.1
    have hm₂d : M₂.depth = (C₂ n).depth := hm₂.2.2.2.1
    have hd₁ := appendACC0Subcircuit_depths 0 0 d₁ [] M₁ (fun j => .input j) (Nat.zero_le _)
      (fun _ h => absurd h (Nat.not_lt_zero _)) (fun _ h => by simp [acc0Depths] at h)
      (by rw [hm₁d, Nat.zero_add]; exact hdep₁ n) (fun _ _ => trivial)
    have hd₂ := appendACC0Subcircuit_depths 0 0 (max d₁ d₂) res₁.1 M₂ (fun j => .input j)
      (Nat.zero_le _) (fun _ h => absurd h (Nat.not_lt_zero _))
      (fun d hd => le_trans (hd₁.2 d hd) (le_max_left _ _))
      (by rw [hm₂d, Nat.zero_add]; exact le_trans (hdep₂ n) (le_max_right _ _)) (fun _ _ => trivial)
    have hdepC : (combCirc n).depth ≤ max d₁ d₂ + 1 := by
      change (acc0Depths (res₂.1 ++ [topG])).foldl max 0 ≤ max d₁ d₂ + 1
      have hds : acc0Depths (res₂.1 ++ [topG]) =
          acc0Depths res₂.1 ++ [acc0GateDepth (acc0Depths res₂.1) topG] := by
        simp [acc0Depths, List.foldl_append]
      rw [hds, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hfold₂ : (acc0Depths res₂.1).foldl max 0 ≤ max d₁ d₂ := by
        suffices hs : ∀ (xs : List Nat) (init : Nat), init ≤ max d₁ d₂ →
            (∀ u ∈ xs, u ≤ max d₁ d₂) → xs.foldl max init ≤ max d₁ d₂ from hs _ 0 (Nat.zero_le _) hd₂.2
        intro xs; induction xs with | nil => intro init hi _; simpa using hi | cons a xs ih =>
          intro init hi hxs; simp only [List.foldl_cons]
          exact ih _ (by have := hxs a List.mem_cons_self; omega) fun u hu => hxs u (List.mem_cons_of_mem _ hu)
      have hgetD_le : ∀ w, (acc0Depths res₂.1).getD w 0 ≤ max d₁ d₂ := fun w => by
        by_cases hw : w < (acc0Depths res₂.1).length
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hw, Option.getD_some]
          exact hd₂.2 _ (List.getElem_mem hw)
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hw)]; exact Nat.zero_le _
      have htop_dep : acc0GateDepth (acc0Depths res₂.1) topG ≤ max d₁ d₂ + 1 := by
        dsimp only [topG]; cases isAnd <;>
          (simp only [Bool.false_eq_true, ↓reduceIte, acc0GateDepth, List.foldl_cons, List.foldl_nil]
           have := hgetD_le (res₁.2.headD 0); have := hgetD_le (res₂.2.headD 0); omega)
      omega
    have hwcC : acc0WireCount (combCirc n) ≤ (2 * c₁ + 2 * c₂ + 8) * (n + 1) := by
      change acc0GateListWires (res₂.1 ++ [topG]) ≤ (2 * c₁ + 2 * c₂ + 8) * (n + 1)
      rw [acc0GateListWires_append]
      have hw₁ := acc0GateListWires_append_le [] M₁ (fun j => .input j)
      have hw₂ := acc0GateListWires_append_le res₁.1 M₂ (fun j => .input j)
      have htopw : acc0GateListWires [topG] = 3 := by
        dsimp only [topG]; cases isAnd <;> simp [acc0GateListWires, acc0GateFanIn]
      have h1_le := hwc₁ n; have h2_le := hwc₂ n
      dsimp only at h1_le h2_le
      change acc0GateListWires res₁.1 ≤ 0 + 2 * M₁.varCount + 2 * acc0WireCount (C₁ n) at hw₁
      change acc0GateListWires res₂.1 ≤
        acc0GateListWires res₁.1 + 2 * M₂.varCount + 2 * acc0WireCount (C₂ n) at hw₂
      rw [hvcM₁] at hw₁; rw [hvcM₂] at hw₂
      rw [htopw, Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]; omega
    have hpurC : acc0CircuitIsPure (combCirc n) := fun g hg => by
      dsimp only [combCirc] at hg; rcases List.mem_append.mp hg with hg | hg
      · exact appendACC0Subcircuit_pure _ M₂ _
          (appendACC0Subcircuit_pure [] M₁ _ (fun _ h => by cases h) (hpur₁ n)) (hpur₂ n) g hg
      · rw [List.mem_singleton.mp hg]; cases isAnd <;> rfl
    have hevC : ∀ x ∈ wordsOfLen n, (combCirc n).eval x =
        if isAnd then L₁ x && L₂ x else L₁ x || L₂ x := fun x hx => by
      have hxlen : x.length = n := (mem_wordsOfLen_iff n x).mp hx
      have he₁ := appendACC0Subcircuit_eval [] M₁ (fun j => .input j) hm₁.1 (fun _ _ => trivial) x
      have he₂ := appendACC0Subcircuit_eval res₁.1 M₂ (fun j => .input j) hm₂.1 (fun _ _ => trivial) x
      have hev_inp : ∀ (prev : List Bool) (vc : Nat), vc = n →
          evalWireSrcWord x prev vc (fun j => .input j) = x := fun prev vc hvc_eq => by
        rw [hvc_eq]; apply List.ext_getElem?; intro j
        by_cases hj : j < n
        · simp [evalWireSrcWord, hj, WireSrc.eval, lookup, hxlen]
        · rw [List.getElem?_eq_none (by simp [evalWireSrcWord]; omega),
            List.getElem?_eq_none (by rw [hxlen]; omega)]
      have hsub_out : ∀ {C : ACC0Circuit 2} {pre : List ACC0GateOp} {L : Word → Bool}
          (hwf : C.WellFormed) (hvc : C.varCount = n)
          (he : (appendACC0Subcircuit pre (acc0CircuitToMulti C) (fun j => .input j)).2.map
            (lookup (acc0EvalGates 2 x (appendACC0Subcircuit pre (acc0CircuitToMulti C) (fun j => .input j)).1 [])) =
            (acc0CircuitToMulti C).eval (evalWireSrcWord x (acc0EvalGates 2 x pre [])
              (acc0CircuitToMulti C).varCount (fun j => .input j)))
          (hevL : C.eval x = L x),
          lookup (acc0EvalGates 2 x (appendACC0Subcircuit pre (acc0CircuitToMulti C) (fun j => .input j)).1 [])
            ((appendACC0Subcircuit pre (acc0CircuitToMulti C) (fun j => .input j)).2.headD 0) = L x := by
        intro C pre L hwf hvc he hevL; have hmt := toMultiACC0_spec C hwf
        have hv : (acc0CircuitToMulti C).varCount = n := hmt.2.1.trans hvc
        have hevm : (acc0CircuitToMulti C).eval x = [C.eval x] := hmt.2.2.2.2.2 x
        rw [hev_inp _ _ hv, hevm, hevL] at he
        cases ho : (appendACC0Subcircuit pre (acc0CircuitToMulti C) (fun j => .input j)).2 with
        | nil => exfalso; have hlen := congrArg List.length he; simp [ho] at hlen
        | cons a _ => rw [ho, List.map_cons, List.cons.injEq] at he; rw [List.headD_cons, he.1]
      have hres₁_out : lookup (acc0EvalGates 2 x res₁.1 []) (res₁.2.headD 0) = L₁ x :=
        hsub_out (hwf₁ n) (hvc₁ n) he₁.2 (hev₁ n x hx)
      have hres₂_out : lookup (acc0EvalGates 2 x res₂.1 []) (res₂.2.headD 0) = L₂ x :=
        hsub_out (hwf₂ n) (hvc₂ n) he₂.2 (hev₂ n x hx)
      have hkeep : lookup (acc0EvalGates 2 x res₂.1 []) (res₁.2.headD 0) = L₁ x := by
        rw [he₂.1 _ ho₁_lt]; exact hres₁_out
      dsimp only [combCirc, ACC0Circuit.eval]
      rw [acc0EvalGates, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hlen₂ : (acc0EvalGates 2 x res₂.1 []).length = res₂.1.length := by
        have : ∀ (gs : List ACC0GateOp) (p : List Bool), (acc0EvalGates 2 x gs p).length = p.length + gs.length := by
          intro gs; induction gs with | nil => intro p; simp [acc0EvalGates] | cons g gs ih =>
            intro p; simp only [acc0EvalGates, List.foldl_cons] at ih ⊢; rw [ih]; simp; omega
        simpa using this res₂.1 []
      let outVal := topG.eval 2 x (acc0EvalGates 2 x res₂.1 [])
      have hlk : lookup (acc0EvalGates 2 x res₂.1 [] ++ [outVal]) res₂.1.length = outVal := by
        dsimp only [lookup]
        rw [← hlen₂, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, Option.getD_some]
      change lookup (acc0EvalGates 2 x res₂.1 [] ++ [outVal]) res₂.1.length = _
      rw [hlk]; dsimp only [outVal, topG]
      cases isAnd
      · simp only [Bool.false_eq_true, ↓reduceIte, ACC0GateOp.eval, List.any_cons, List.any_nil, Bool.or_false]
        rw [hkeep, hres₂_out]
      · simp only [↓reduceIte, ACC0GateOp.eval, List.all_cons, List.all_nil, Bool.and_true]
        rw [hkeep, hres₂_out]
    exact ⟨hwfC, rfl, hdepC, hwcC, hpurC, hevC⟩
  exact ⟨2 * c₁ + 2 * c₂ + 8, combCirc, fun n => (hspec n).1, fun n => (hspec n).2.1,
    fun n => (hspec n).2.2.1, fun n => (hspec n).2.2.2.1, fun n => (hspec n).2.2.2.2.1,
    fun n => (hspec n).2.2.2.2.2⟩

/-- `InWLAC0` is closed under Boolean conjunction. -/
theorem inWLAC0_and {L₁ L₂ : Word → Bool} (h₁ : InWLAC0 L₁) (h₂ : InWLAC0 L₂) :
    InWLAC0 (fun x => L₁ x && L₂ x) :=
  let ⟨_, hd₁⟩ := h₁; let ⟨_, hd₂⟩ := h₂; ⟨_, inWLAC0_combine true hd₁ hd₂⟩

/-- `InWLAC0` is closed under Boolean disjunction. -/
theorem inWLAC0_or {L₁ L₂ : Word → Bool} (h₁ : InWLAC0 L₁) (h₂ : InWLAC0 L₂) :
    InWLAC0 (fun x => L₁ x || L₂ x) :=
  let ⟨_, hd₁⟩ := h₁; let ⟨_, hd₂⟩ := h₂; ⟨_, inWLAC0_combine false hd₁ hd₂⟩

/-! ## Section 2: Inverse-Ackermann `λ_d(n)` Hierarchy & `CFL` Prefix-OR Circuits -/

/-- Structural helper iterating a monotone step `f` for `ackFast (d + 1)`. -/
def ackStep (f : Nat → Nat) : Nat → Nat
  | 0 => 2
  | k + 1 => f (ackStep f k)

/-- Fast-growing Ackermann hierarchy `ackFast d k` (`d = 0` gives `2 * (k + 1)`, `d = 1` grows
exponentially as `2^(k+2) - 2`, `d = 2` is tower-exponential, etc.), defined via structural
recursion so kernel `decide` reduces concrete values without `WellFounded.fix`. -/
def ackFast : Nat → Nat → Nat
  | 0, k => 2 * (k + 1)
  | d + 1, k => ackStep (ackFast d) k

/-- `ackFast d k` is strictly positive and at least `2 * (k + 1)` for all `d, k`. -/
theorem ackFast_ge_double_succ : ∀ d k : Nat, 2 * (k + 1) ≤ ackFast d k
  | 0, k => by simp [ackFast]
  | d + 1, 0 => by simp [ackFast, ackStep]
  | d + 1, k + 1 => by
      have := ackFast_ge_double_succ (d + 1) k; have := ackFast_ge_double_succ d (ackFast (d + 1) k)
      change 2 * (k + 2) ≤ ackFast d (ackFast (d + 1) k); omega

/-- `ackFast d` is strictly increasing in its second argument `k`. -/
theorem ackFast_strictMono (d : Nat) : ∀ {k₁ k₂ : Nat}, k₁ < k₂ → ackFast d k₁ < ackFast d k₂ := by
  cases d with
  | zero => intro k₁ k₂ h; simp only [ackFast]; omega
  | succ d =>
      intro k₁ k₂ h
      suffices hs : ∀ k : Nat, ackFast (d + 1) k < ackFast (d + 1) (k + 1) by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt h; clear h
        induction m with
        | zero => exact hs k₁
        | succ m ihm => exact Nat.lt_trans ihm (hs (k₁ + m + 1))
      intro k; have := ackFast_ge_double_succ (d + 1) k
      change ackFast (d + 1) k < ackFast d (ackFast (d + 1) k)
      have := ackFast_ge_double_succ d (ackFast (d + 1) k); omega

/-- Monotonicity of `ackFast d` in `k`. -/
theorem ackFast_mono_k (d : Nat) {k₁ k₂ : Nat} (h : k₁ ≤ k₂) : ackFast d k₁ ≤ ackFast d k₂ := by
  rcases Nat.eq_or_lt_of_le h with rfl | hlt
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (ackFast_strictMono d hlt)

/-- Level growth: `ackFast d k ≤ ackFast (d + 1) k` for all `d, k`, with strict inequality for
`k ≥ 1`. -/
theorem ackFast_le_next (d : Nat) : ∀ k : Nat, ackFast d k ≤ ackFast (d + 1) k
  | 0 => by cases d <;> simp [ackFast, ackStep]
  | k + 1 => by
      have := ackFast_ge_double_succ (d + 1) k
      change ackFast d (k + 1) ≤ ackFast d (ackFast (d + 1) k); exact ackFast_mono_k d (by omega)

/-- Strict level separation: `ackFast d k < ackFast (d + 1) k` for every `d` and every `k ≥ 1`. -/
theorem ackFast_lt_next (d : Nat) {k : Nat} (hk : 1 ≤ k) : ackFast d k < ackFast (d + 1) k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; have := ackFast_ge_double_succ (d + 1) m
  change ackFast d (m + 1) < ackFast d (ackFast (d + 1) m); exact ackFast_strictMono d (by omega)

/-- Inverse-Ackermann hierarchy `λ_d(n)` (`lambdaInv d n`), defined as the least `k ≤ n` such
that `n ≤ ackFast d k` (computable and choice-free). -/
def lambdaInv (d n : Nat) : Nat :=
  (List.range (n + 1)).find? (fun k => decide (n ≤ ackFast d k)) |>.getD n

private theorem find_range_spec (p : Nat → Bool) :
    ∀ (m k : Nat), k < m → p k = true →
      ∃ r : Nat, (List.range m).find? p = some r ∧ r < m ∧ r ≤ k ∧ p r = true ∧
        ∀ j < r, p j = false := by
  intro m; induction m with
  | zero => intro _ hk _; exact absurd hk (Nat.not_lt_zero _)
  | succ m ih =>
      intro k hk hpk; rw [List.range_succ, List.find?_append]
      by_cases hex : ∃ j < m, p j = true
      · obtain ⟨j, hjm, hpj⟩ := hex; obtain ⟨r, hr_eq, hrm, _, hpr, hmin⟩ := ih j hjm hpj
        rw [hr_eq]; refine ⟨r, rfl, Nat.lt_succ_of_lt hrm, ?_, hpr, hmin⟩
        by_contra hgt; exact absurd (hmin k (Nat.lt_of_not_le hgt)) (by rw [hpk]; decide)
      · have hnone : (List.range m).find? p = none := by
          rw [List.find?_eq_none]; intro x hx hp_x; exact hex ⟨x, List.mem_range.mp hx, hp_x⟩
        have hkm : k = m := by by_contra hne; exact hex ⟨k, by omega, hpk⟩
        subst hkm; rw [hnone]; simp only [Option.none_or, List.find?_cons, hpk]
        refine ⟨k, rfl, Nat.lt_succ_self k, Nat.le_refl k, hpk, fun j hj => ?_⟩
        by_contra hf; exact hex ⟨j, hj, Bool.eq_true_of_not_eq_false hf⟩

/-- Every `k` satisfies `k ≤ ackFast d k`. -/
theorem ackFast_ge_self (d k : Nat) : k ≤ ackFast d k := by
  cases d with
  | zero => simp [ackFast]; omega
  | succ d => exact le_trans (by omega) (ackFast_ge_double_succ (d + 1) k)

/-- Exact specification of `lambdaInv d n`: `n ≤ ackFast d (lambdaInv d n)`, `lambdaInv d n ≤ n`,
and minimality (`∀ j < lambdaInv d n, ackFast d j < n`). -/
theorem lambdaInv_spec (d n : Nat) :
    n ≤ ackFast d (lambdaInv d n) ∧ lambdaInv d n ≤ n ∧ ∀ j < lambdaInv d n, ackFast d j < n := by
  obtain ⟨r, hr_eq, _, hr_le, hpr, hmin⟩ :=
    find_range_spec (fun k => decide (n ≤ ackFast d k)) (n + 1) n (Nat.lt_succ_self n)
      (decide_eq_true (ackFast_ge_self d n))
  have hlam : lambdaInv d n = r := by dsimp only [lambdaInv]; rw [hr_eq]; rfl
  rw [hlam]; exact ⟨of_decide_eq_true hpr, hr_le, fun j hj => Nat.lt_of_not_le (of_decide_eq_false (hmin j hj))⟩

/-- Universal characterization: `n ≤ ackFast d k → lambdaInv d n ≤ k`. -/
theorem lambdaInv_le_of_le {d n k : Nat} (hk : n ≤ ackFast d k) : lambdaInv d n ≤ k := by
  by_contra hlt; have := (lambdaInv_spec d n).2.2 k (Nat.lt_of_not_le hlt); omega

/-- Strictly-below bound: `ackFast d k < n → k < lambdaInv d n`. -/
theorem lambdaInv_gt_of_ackFast_lt {d n k : Nat} (hk : ackFast d k < n) : k < lambdaInv d n := by
  by_contra hle; have := ackFast_mono_k d (Nat.le_of_not_lt hle); have := (lambdaInv_spec d n).1; omega

/-- Monotonicity of `lambdaInv d n` in `n`. -/
theorem lambdaInv_mono_n (d : Nat) {n₁ n₂ : Nat} (h : n₁ ≤ n₂) : lambdaInv d n₁ ≤ lambdaInv d n₂ :=
  lambdaInv_le_of_le (le_trans h (lambdaInv_spec d n₂).1)

/-- Monotonicity of `ackFast d k` in the level parameter `d`. -/
theorem ackFast_mono_d {d₁ d₂ : Nat} (hd : d₁ ≤ d₂) (k : Nat) : ackFast d₁ k ≤ ackFast d₂ k := by
  induction hd with | refl => exact Nat.le_refl _ | step _ ih => exact le_trans ih (ackFast_le_next _ k)

/-- Antitonicity of `lambdaInv d n` in the depth index `d`. -/
theorem lambdaInv_antimono_d {d₁ d₂ : Nat} (hd : d₁ ≤ d₂) (n : Nat) : lambdaInv d₂ n ≤ lambdaInv d₁ n :=
  lambdaInv_le_of_le (le_trans (lambdaInv_spec d₁ n).1 (ackFast_mono_d hd _))

/-- Exact closed form `ackFast 1 k = 2 ^ (k + 2) - 2`. -/
theorem ackFast_one_eq (k : Nat) : ackFast 1 k = 2 ^ (k + 2) - 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
      have hstep : ackFast 1 (k + 1) = 2 * (ackFast 1 k + 1) := rfl; rw [hstep, ih]
      have hp : 2 ≤ 2 ^ (k + 2) :=
        Nat.le_trans (by decide) (Nat.pow_le_pow_right (by decide) (by omega : 2 ≤ k + 2))
      have hpow : 2 ^ (k + 1 + 2) = 2 * 2 ^ (k + 2) := by
        rw [show k + 1 + 2 = (k + 2) + 1 from by omega, Nat.pow_succ]; omega
      omega

/-- Quadratic lower bound `m * m + 2 ≤ ackFast 1 m`. -/
theorem ackFast_one_sq_lb : ∀ m : Nat, m * m + 2 ≤ ackFast 1 m
  | 0 | 1 | 2 => by decide
  | m + 3 => by
      have ih := ackFast_one_sq_lb (m + 2); have hstep : ackFast 1 (m + 3) = 2 * (ackFast 1 (m + 2) + 1) := rfl
      rw [hstep]; have := Nat.mul_le_mul_right (m + 2) (by omega : 2 ≤ m + 2)
      have : (m + 3) * (m + 3) = (m + 2) * (m + 2) + 2 * (m + 2) + 1 := by ring
      omega

/-- Unbounded growth of every inverse-Ackermann function `lambdaInv d`. -/
theorem lambdaInv_unbounded (d M : Nat) : ∃ N : Nat, M ≤ lambdaInv d N :=
  ⟨ackFast d M + 1, Nat.le_of_lt (lambdaInv_gt_of_ackFast_lt (Nat.lt_succ_self _))⟩

/-- Super-constant ratio gap `∀ d C, ∃ N, C * lambdaInv (d + 1) N < lambdaInv d N`
(`λ_{d+1}(n) = o(λ_d(n))`). -/
theorem lambdaInv_ratio_unbounded (d C : Nat) : ∃ N : Nat, C * lambdaInv (d + 1) N < lambdaInv d N := by
  let m := C + 2; let N := ackFast (d + 1) (m + 1)
  have h1 : lambdaInv (d + 1) N ≤ m + 1 := lambdaInv_le_of_le (Nat.le_refl N)
  have hN : N = ackFast d (ackFast (d + 1) m) := rfl
  have hpos : 1 ≤ ackFast (d + 1) m := le_trans (by omega) (ackFast_ge_self (d + 1) m)
  have h2 : ackFast (d + 1) m ≤ lambdaInv d N := by
    have := lambdaInv_gt_of_ackFast_lt (hN ▸ ackFast_strictMono d (by omega : ackFast (d + 1) m - 1 < _))
    omega
  have h3 : m * m + 2 ≤ ackFast (d + 1) m :=
    le_trans (ackFast_one_sq_lb m) (ackFast_mono_d (Nat.succ_le_succ (Nat.zero_le d)) m)
  have hprod : C * (m + 1) < m * m + 2 := by dsimp only [m]; rw [Nat.mul_add, Nat.add_mul, Nat.mul_add]; omega
  exact ⟨N, Nat.lt_of_le_of_lt (Nat.mul_le_mul_left C h1) (Nat.lt_of_lt_of_le hprod (le_trans h3 h2))⟩

/-- Choice-free `decide` witness verifying exact small `lambdaInv d n` thresholds at levels
`d = 0, 1, 2`. -/
theorem witness_lambdaInv_thresholds :
    lambdaInv 0 6 = 2 ∧ lambdaInv 1 6 = 1 ∧ lambdaInv 1 7 = 2 ∧ lambdaInv 2 14 = 1 := by decide

private theorem shiftRight_pos_of_testBit {x b : Nat} (h : x.testBit b = true) : 1 ≤ x >>> b := by
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at h; rw [Nat.shiftRight_eq_div_pow]
  by_contra hle; rw [Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp (Nat.lt_of_not_le hle))] at h; simp at h

/-! ## Section 2b: Constructive `Prefix-OR` Upper Bounds (`CFL '83` Depth `2(d+1)`, `O(n λ_{d+1}(n))`) -/

/-- Boolean prefix-OR word of `x`: output `i` is `true` iff `∃ j ≤ i, x[j]? = some true`. -/
def prefixORWord (x : Word) : Word :=
  (List.range x.length).map fun i => (List.range (i + 1)).any fun j => x.getD j false

/-- Exact bit specification of `prefixORWord`. -/
theorem lookup_prefixORWord (x : Word) {i : Nat} (hi : i < x.length) :
    lookup (prefixORWord x) i = true ↔ ∃ j ≤ i, lookup x j = true := by
  dsimp only [prefixORWord, lookup]
  rw [List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some, List.any_eq_true]
  exact ⟨fun ⟨j, hj, hb⟩ => ⟨j, Nat.le_of_lt_succ (List.mem_range.mp hj), by rwa [List.getD_eq_getElem?_getD] at hb⟩,
    fun ⟨j, hji, hb⟩ => ⟨j, List.mem_range.mpr (Nat.lt_succ_of_le hji), by rwa [List.getD_eq_getElem?_getD]⟩⟩

private theorem natLog2_add_one_bound (n : Nat) : Nat.log2 n + 1 ≤ lambdaInv 1 n + 2 := by
  have hk := (lambdaInv_spec 1 n).1; rw [ackFast_one_eq] at hk
  have hp : 1 ≤ 2 ^ (lambdaInv 1 n + 2) := Nat.one_le_pow _ 2 (by decide)
  by_cases hn : n = 0
  · subst hn; simp
  · have := (Nat.log2_lt hn).mpr (by omega : n < 2 ^ (lambdaInv 1 n + 2)); omega

private theorem bit_decomp_lt :
    ∀ (k a b : Nat), a < 2 ^ k → b < 2 ^ k → a < b →
      ∃ bit < k, b.testBit bit = true ∧ (b >>> bit - 1) * 2 ^ bit ≤ a ∧ a < (b >>> bit) * 2 ^ bit
  | 0, _, b, _, hb, _ => by simp at hb; omega
  | k + 1, a, b, ha, hb, hab => by
      have ha_div : a / 2 ^ k < 2 := by rw [Nat.pow_succ] at ha; exact Nat.div_lt_of_lt_mul (by omega)
      have hb_div : b / 2 ^ k < 2 := by rw [Nat.pow_succ] at hb; exact Nat.div_lt_of_lt_mul (by omega)
      have hb_tb : b.testBit k = decide (b / 2 ^ k = 1) := by
        rw [Nat.testBit_eq_decide_div_mod_eq]; cases hq : b / 2 ^ k with
        | zero => simp | succ q => have hq0 : q = 0 := (by omega); subst hq0; simp
      by_cases hdiff : b / 2 ^ k = a / 2 ^ k
      · have hlt_mod : a % 2 ^ k < b % 2 ^ k := by
          have ha_eq := Nat.div_add_mod a (2 ^ k); have hb_eq := Nat.div_add_mod b (2 ^ k)
          rw [← hdiff] at ha_eq; omega
        obtain ⟨bit, hbit_k, hbit_t, hlo, hhi⟩ := bit_decomp_lt k (a % 2 ^ k) (b % 2 ^ k)
          (Nat.mod_lt _ (Nat.two_pow_pos k)) (Nat.mod_lt _ (Nat.two_pow_pos k)) hlt_mod
        have hk_eq : k = (k - bit) + bit := by omega
        have hb_div_eq : b = (b / 2 ^ k * 2 ^ (k - bit)) * 2 ^ bit + b % 2 ^ k := by
          rw [Nat.mul_assoc, ← Nat.pow_add, ← hk_eq, Nat.mul_comm (b / 2 ^ k)]; exact (Nat.div_add_mod b (2 ^ k)).symm
        have hb_shift : b >>> bit = (b / 2 ^ k) * 2 ^ (k - bit) + ((b % 2 ^ k) >>> bit) := by
          rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]; (conv_lhs => rw [hb_div_eq])
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos bit), Nat.add_comm]
        have hb_mul_eq : (b / 2 ^ k) * 2 ^ k = (b / 2 ^ k) * 2 ^ (k - bit) * 2 ^ bit := by
          rw [Nat.mul_assoc, ← Nat.pow_add, ← hk_eq]
        have ha_decomp : a = (b / 2 ^ k) * 2 ^ k + a % 2 ^ k := by
          rw [hdiff, Nat.mul_comm]; exact (Nat.div_add_mod a (2 ^ k)).symm
        refine ⟨bit, Nat.lt_succ_of_lt hbit_k, ?_, ?_, ?_⟩
        · have hm : (b % 2 ^ k).testBit bit = b.testBit bit :=
            Nat.testBit_mod_two_pow b k bit |>.symm ▸ by simp [hbit_k]
          rw [← hm]; exact hbit_t
        · rw [hb_shift, Nat.add_sub_assoc (shiftRight_pos_of_testBit hbit_t), Nat.add_mul, ← hb_mul_eq, ha_decomp]
          exact Nat.add_le_add_left hlo _
        · rw [hb_shift, Nat.add_mul, ← hb_mul_eq, ha_decomp]; exact Nat.add_lt_add_left hhi _
      · have hle_div : a / 2 ^ k ≤ b / 2 ^ k := Nat.div_le_div_right (Nat.le_of_lt hab)
        have ha0 : a / 2 ^ k = 0 := by cases hqa : a / 2 ^ k <;> cases hqb : b / 2 ^ k <;> simp_all
        have hb1 : b / 2 ^ k = 1 := by
          cases hqb : b / 2 ^ k with | zero => simp_all | succ q => simp_all; try omega
        refine ⟨k, Nat.lt_succ_self k, by rw [hb_tb, hb1]; rfl, by rw [Nat.shiftRight_eq_div_pow, hb1]; simp, ?_⟩
        rw [Nat.shiftRight_eq_div_pow, hb1, Nat.one_mul]; exact Nat.lt_of_div_eq_zero (Nat.two_pow_pos k) ha0

/-- Gate offset of level `b` inside the dyadic block layer of `cflDepth2PrefixOR n`. -/
def dyadicLevelOffset (n b : Nat) : Nat := ((List.range b).map fun l => n / 2 ^ l).sum

private theorem dyadicLevelOffset_succ (n b : Nat) :
    dyadicLevelOffset n (b + 1) = dyadicLevelOffset n b + n / 2 ^ b := by
  simp [dyadicLevelOffset, List.range_succ, List.sum_append]

/-- Aligned dyadic block gate index `(b, p)` in `cflDepth2PrefixOR n`. -/
def dyadicBlockIdx (n b p : Nat) : Nat := n + dyadicLevelOffset n b + p

/-- Gate list for level `b` aligned dyadic blocks of size `2 ^ b` in `[0 .. n - 1]`. -/
def dyadicLevelGates (n b : Nat) : List ACC0GateOp :=
  (List.range (n / 2 ^ b)).map fun p => ACC0GateOp.orGate ((List.range (2 ^ b)).map fun r => p * 2 ^ b + r)

/-- All aligned dyadic block OR gates for `cflDepth2PrefixOR n`. -/
def dyadicAllBlockGates (n : Nat) : List ACC0GateOp :=
  ((List.range (Nat.log2 n + 1)).map fun b => dyadicLevelGates n b).flatten

private theorem dyadicAllBlockGates_length (n : Nat) :
    (dyadicAllBlockGates n).length = dyadicLevelOffset n (Nat.log2 n + 1) := by
  dsimp only [dyadicAllBlockGates, dyadicLevelOffset]
  suffices h : ∀ m : Nat, (((List.range m).map fun b => dyadicLevelGates n b).flatten).length =
      ((List.range m).map fun b => n / 2 ^ b).sum from h (Nat.log2 n + 1)
  intro m; induction m with
  | zero => simp
  | succ m ih =>
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.flatten_append,
        List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append, ih, List.map_append,
        List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]
      simp [dyadicLevelGates]

private theorem dyadicLevelOffset_mono (n : Nat) {a b : Nat} (hab : a ≤ b) :
    dyadicLevelOffset n a ≤ dyadicLevelOffset n b := by
  induction hab with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [dyadicLevelOffset_succ]; exact Nat.le_trans ih (Nat.le_add_right _ _)

private theorem dyadicAllBlockGates_mem (n : Nat) {g : ACC0GateOp} (hg : g ∈ dyadicAllBlockGates n) :
    ∃ b < Nat.log2 n + 1, ∃ p < n / 2 ^ b,
      g = ACC0GateOp.orGate ((List.range (2 ^ b)).map fun r => p * 2 ^ b + r) := by
  dsimp only [dyadicAllBlockGates] at hg; rw [List.mem_flatten] at hg
  obtain ⟨lv, hlv_mem, hg_lv⟩ := hg; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hlv_mem
  dsimp only [dyadicLevelGates] at hg_lv; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hg_lv
  exact ⟨b, List.mem_range.mp hb, p, List.mem_range.mp hp, rfl⟩

private theorem dyadicAllBlockGates_getElem (n b p : Nat) (hb : b < Nat.log2 n + 1) (hp : p < n / 2 ^ b) :
    (dyadicAllBlockGates n).get ⟨dyadicLevelOffset n b + p, by
      rw [dyadicAllBlockGates_length]
      have h1 : dyadicLevelOffset n b + p < dyadicLevelOffset n (b + 1) := by rw [dyadicLevelOffset_succ]; omega
      exact lt_of_lt_of_le h1 (dyadicLevelOffset_mono n hb)⟩ =
      ACC0GateOp.orGate ((List.range (2 ^ b)).map fun r => p * 2 ^ b + r) := by
  dsimp only [dyadicAllBlockGates]
  suffices h : ∀ (m b p : Nat) (hb : b < m) (hp : p < n / 2 ^ b)
      (hblen : dyadicLevelOffset n b + p < (((List.range m).map fun l => dyadicLevelGates n l).flatten).length),
      (((List.range m).map fun l => dyadicLevelGates n l).flatten).get ⟨dyadicLevelOffset n b + p, hblen⟩ =
        ACC0GateOp.orGate ((List.range (2 ^ b)).map fun r => p * 2 ^ b + r) from h (Nat.log2 n + 1) b p hb hp _
  intro m; induction m with
  | zero => intro _ _ hb; exact absurd hb (Nat.not_lt_zero _)
  | succ m ih =>
      intro b p hb hp hblen
      let flat := ((List.range (m + 1)).map fun l => dyadicLevelGates n l).flatten
      change flat[dyadicLevelOffset n b + p]'hblen = _
      have hlen_prefix : ∀ k, (((List.range k).map fun l => dyadicLevelGates n l).flatten).length =
          dyadicLevelOffset n k := fun k => by
        induction k with
        | zero => simp [dyadicLevelOffset]
        | succ k ihk =>
            rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.flatten_append,
              List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append, ihk,
              dyadicLevelOffset_succ]; simp [dyadicLevelGates]
      let prev := ((List.range m).map fun l => dyadicLevelGates n l).flatten
      have hsplit : flat = prev ++ dyadicLevelGates n m := by
        dsimp only [flat, prev]
        rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.flatten_append,
          List.flatten_cons, List.flatten_nil, List.append_nil]
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hb) with hbm | rfl
      · have hlt : dyadicLevelOffset n b + p < prev.length := by
          dsimp only [prev]; rw [hlen_prefix m]
          exact lt_of_lt_of_le (by rw [dyadicLevelOffset_succ]; omega) (dyadicLevelOffset_mono n hbm)
        simp only [hsplit] at hblen ⊢; rw [List.getElem_append_left hlt]; exact ih b p hbm hp hlt
      · have hge : prev.length = dyadicLevelOffset n b := hlen_prefix b
        simp only [hsplit] at hblen ⊢; rw [List.getElem_append_right (by rw [hge]; exact Nat.le_add_right _ _)]
        simp [dyadicLevelGates, hge]

private theorem acc0EvalGates_len (m : Nat) (x : Word) (gs : List ACC0GateOp) (p : List Bool) :
    (acc0EvalGates m x gs p).length = p.length + gs.length := by
  induction gs generalizing p with
  | nil => simp [acc0EvalGates]
  | cons g gs ih =>
      simp only [acc0EvalGates, List.foldl_cons] at ih ⊢
      rw [ih, List.length_append, List.length_singleton, List.length_cons]; omega

private theorem acc0EvalGates_take_prefix (m : Nat) (x : Word) (gs : List ACC0GateOp) (init : List Bool) :
    ∀ w < init.length, lookup (acc0EvalGates m x gs init) w = lookup init w := by
  induction gs generalizing init with
  | nil => intro _ _; rfl
  | cons g gs ih =>
      intro w hw; have h1 := ih (init ++ [g.eval m x init]) w (by simp; omega)
      change lookup (acc0EvalGates m x gs (init ++ [g.eval m x init])) w = lookup init w
      rw [h1]; dsimp only [lookup]; rw [List.getElem?_append_left hw]

private theorem acc0GateOp_eval_congr {m : Nat} (x v₁ v₂ : Word) (g : ACC0GateOp) (totalVars bound : Nat)
    (hg : g.valid totalVars bound = true) (hv : ∀ s < bound, lookup v₁ s = lookup v₂ s) :
    g.eval m x v₁ = g.eval m x v₂ := by
  cases g with
  | const _ | input _ => rfl
  | neg s => simp only [ACC0GateOp.valid, decide_eq_true_eq] at hg; dsimp only [ACC0GateOp.eval]; rw [hv s hg]
  | andGate srcs =>
      simp only [ACC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] at hg
      dsimp only [ACC0GateOp.eval]; rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
      constructor <;> intro h s hs <;> [rw [← hv s (hg s hs)]; rw [hv s (hg s hs)]] <;> exact h s hs
  | orGate srcs =>
      simp only [ACC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] at hg
      dsimp only [ACC0GateOp.eval]; rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
      constructor <;> rintro ⟨s, hs, hbs⟩ <;> refine ⟨s, hs, ?_⟩ <;>
        [rw [← hv s (hg s hs)]; rw [hv s (hg s hs)]] <;> exact hbs
  | modGate srcs =>
      simp only [ACC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] at hg
      dsimp only [ACC0GateOp.eval]
      rw [show srcs.filter (fun s => lookup v₁ s) = srcs.filter (fun s => lookup v₂ s) from
        List.filter_congr fun s hs => by rw [hv s (hg s hs)]]

private theorem acc0EvalGates_at_idx (m : Nat) (x : Word) (gs : List ACC0GateOp) (init : List Bool)
    (k : Nat) (hk : k < gs.length) :
    lookup (acc0EvalGates m x gs init) (init.length + k) =
      (gs[k]'hk).eval m x (acc0EvalGates m x (gs.take k) init) := by
  induction gs generalizing init k with
  | nil => exact absurd hk (Nat.not_lt_zero _)
  | cons g gs ih =>
      cases k with
      | zero =>
          change lookup (acc0EvalGates m x gs (init ++ [g.eval m x init])) (init.length + 0) = g.eval m x init
          rw [Nat.add_zero, acc0EvalGates_take_prefix m x gs (init ++ [g.eval m x init]) init.length (by simp)]
          dsimp only [lookup]; rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero, Option.getD_some]
      | succ k =>
          have h1 := ih (init ++ [g.eval m x init]) k (Nat.lt_of_succ_lt_succ hk)
          have hlen : (init ++ [g.eval m x init]).length + k = init.length + (k + 1) := by simp; omega
          change lookup (acc0EvalGates m x gs (init ++ [g.eval m x init])) (init.length + (k + 1)) = _
          rw [← hlen, h1]; rfl

private theorem acc0EvalGates_fixedpoint (m totalVars : Nat) (x : Word) (gs : List ACC0GateOp)
    (hwf : ∀ i : Fin gs.length, (gs[i.val]).valid totalVars i.val = true) (k : Nat) (hk : k < gs.length) :
    lookup (acc0EvalGates m x gs []) k = (gs[k]'hk).eval m x (acc0EvalGates m x gs []) := by
  have htake : gs = gs.take k ++ gs.drop k := (List.take_append_drop k gs).symm
  have h1 := acc0EvalGates_at_idx m x gs [] k hk; rw [List.length_nil, Nat.zero_add] at h1; rw [h1]
  apply acc0GateOp_eval_congr x _ _ (gs[k]'hk) totalVars k (hwf ⟨k, hk⟩)
  intro s hs; conv_rhs => rw [htake]; dsimp only [acc0EvalGates]; rw [List.foldl_append]
  have hlen : (acc0EvalGates m x (gs.take k) []).length = k := by
    rw [acc0EvalGates_len, List.length_nil, Nat.zero_add, List.length_take]; exact Nat.min_eq_left (Nat.le_of_lt hk)
  exact (acc0EvalGates_take_prefix m x (gs.drop k) (acc0EvalGates m x (gs.take k) []) s (by omega)).symm

private theorem acc0Depths_len_eq (gs : List ACC0GateOp) : (acc0Depths gs).length = gs.length := acc0Depths_length gs

private theorem acc0Depths_at_idx (gs : List ACC0GateOp) :
    ∀ k (hk : k < gs.length), (acc0Depths gs).getD k 0 = acc0GateDepth ((acc0Depths gs).take k) (gs[k]'hk) := by
  intro k hk
  have htake : gs = gs.take k ++ gs.drop k := (List.take_append_drop k gs).symm
  have hlen : (acc0Depths (gs.take k)).length = k := by
    rw [acc0Depths_len_eq, List.length_take]; exact Nat.min_eq_left (Nat.le_of_lt hk)
  have hdrop : gs.drop k = gs[k]'hk :: gs.drop (k + 1) := List.drop_eq_getElem_cons hk
  have hpre : ∀ (zs : List ACC0GateOp) (p : List Nat) (w : Nat),
      w < p.length → (zs.foldl (fun ds g => ds ++ [acc0GateDepth ds g]) p).getD w 0 = p.getD w 0 := by
    intro zs; induction zs with
    | nil => intro _ _ _; rfl
    | cons z zs ih =>
        intro p w hw; rw [List.foldl_cons, ih (p ++ [acc0GateDepth p z]) w (by simp; omega)]
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hw]
  have hsplit : ∀ (zs : List ACC0GateOp) (p : List Nat),
      (zs.foldl (fun ds g => ds ++ [acc0GateDepth ds g]) p).take p.length = p := by
    intro zs; induction zs with
    | nil => intro p; simp
    | cons z zs ih =>
        intro p; rw [List.foldl_cons]; have h1 := ih (p ++ [acc0GateDepth p z])
        rw [List.length_append, List.length_singleton] at h1
        have h2 := congrArg (List.take p.length) h1
        rw [List.take_take, Nat.min_eq_left (Nat.le_succ _), List.take_left] at h2; exact h2
  have htake_eq : (acc0Depths gs).take k = acc0Depths (gs.take k) := by
    (conv_lhs => rw [htake]); dsimp only [acc0Depths]; rw [List.foldl_append]
    have hsp := hsplit (gs.drop k) (acc0Depths (gs.take k))
    (conv_lhs => arg 1; rw [← hlen]); exact hsp
  rw [htake_eq]; (conv_lhs => rw [htake, hdrop]); dsimp only [acc0Depths]; rw [List.foldl_append, List.foldl_cons]
  have hsub := hpre (gs.drop (k + 1))
    (acc0Depths (gs.take k) ++ [acc0GateDepth (acc0Depths (gs.take k)) (gs[k]'hk)]) k (by simp [hlen])
  dsimp only [acc0Depths] at hsub; rw [hsub]; simp only [List.getD_eq_getElem?_getD]
  have hlen_f : (List.foldl (fun ds g => ds ++ [acc0GateDepth ds g]) [] (gs.take k)).length = k := hlen
  rw [List.getElem?_append_right (by rw [hlen_f]), hlen_f, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

private theorem acc0Depths_foldl_max_le {xs : List Nat} {init M : Nat}
    (hi : init ≤ M) (hxs : ∀ u ∈ xs, u ≤ M) : xs.foldl max init ≤ M := by
  induction xs generalizing init with
  | nil => simpa using hi
  | cons a xs ih =>
      simp only [List.foldl_cons]
      exact ih (Nat.max_le.mpr ⟨hi, hxs a List.mem_cons_self⟩) fun u hu => hxs u (List.mem_cons_of_mem _ hu)

private theorem acc0Depths_getD_take_lt (gs : List ACC0GateOp) (k s : Nat) (hs_k : s < k) (hs_len : s < gs.length) :
    ((acc0Depths gs).take k).getD s 0 = (acc0Depths gs).getD s 0 := by
  have hlt_gs : s < (acc0Depths gs).length := by rw [acc0Depths_len_eq]; exact hs_len
  have hlt_take : s < ((acc0Depths gs).take k).length := by rw [List.length_take]; exact Nat.lt_min.mpr ⟨hs_k, hlt_gs⟩
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_take,
    List.getElem?_eq_getElem hlt_gs, List.getElem_take, Option.getD_some]

/-- Constructive `CFL '83` depth-2 dyadic `Prefix-OR` multi-output circuit on `n` inputs with
`O(n log₂ n)` wires. -/
def cflDepth2PrefixOR (n : Nat) : ACC0MultiCircuit 2 :=
  let L := Nat.log2 n + 1
  let inGates := (List.range n).map ACC0GateOp.input
  let blockGates := dyadicAllBlockGates n
  let outGates := (List.range n).map fun i => ACC0GateOp.orGate
    (((List.range L).filter fun b => (i + 1).testBit b).map fun b => dyadicBlockIdx n b ((i + 1) >>> b - 1))
  { varCount := n, gates := inGates ++ blockGates ++ outGates
    outputs := (List.range n).map fun i => n + blockGates.length + i }

private theorem cflDepth2PrefixOR_gates_length (n : Nat) :
    (cflDepth2PrefixOR n).gates.length = n + dyadicLevelOffset n (Nat.log2 n + 1) + n := by
  dsimp only [cflDepth2PrefixOR]
  rw [List.length_append, List.length_append, List.length_map, List.length_range,
    dyadicAllBlockGates_length, List.length_map, List.length_range]

private theorem cflDepth2_gate_lt_in {n k : Nat} (hk : k < (cflDepth2PrefixOR n).gates.length) (hkn : k < n) :
    (cflDepth2PrefixOR n).gates[k]'hk = ACC0GateOp.input k := by
  dsimp only [cflDepth2PrefixOR] at hk ⊢
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
    List.getElem_map, List.getElem_range]

private theorem cflDepth2_gate_mid_mem {n k : Nat} (hk : k < (cflDepth2PrefixOR n).gates.length)
    (hkn : ¬ k < n) (hkb : k < n + (dyadicAllBlockGates n).length) :
    (cflDepth2PrefixOR n).gates[k]'hk ∈ dyadicAllBlockGates n := by
  dsimp only [cflDepth2PrefixOR] at hk ⊢
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
  exact List.getElem_mem (by simp; omega)

private theorem cflDepth2_gate_mid_idx {n b p : Nat} (hb : b < Nat.log2 n + 1) (hp : p < n / 2 ^ b)
    (hk : dyadicBlockIdx n b p < (cflDepth2PrefixOR n).gates.length) :
    (cflDepth2PrefixOR n).gates[dyadicBlockIdx n b p]'hk =
      ACC0GateOp.orGate ((List.range (2 ^ b)).map fun r => p * 2 ^ b + r) := by
  have h1 : dyadicLevelOffset n b + p < dyadicLevelOffset n (b + 1) := by rw [dyadicLevelOffset_succ]; omega
  have h2 : dyadicLevelOffset n b + p < (dyadicAllBlockGates n).length := by
    rw [dyadicAllBlockGates_length]; exact lt_of_lt_of_le h1 (dyadicLevelOffset_mono n hb)
  dsimp only [cflDepth2PrefixOR] at hk ⊢
  rw [List.getElem_append_left (by dsimp only [dyadicBlockIdx]; simp; omega),
    List.getElem_append_right (by dsimp only [dyadicBlockIdx]; simp; omega)]
  have hsub : dyadicBlockIdx n b p - ((List.range n).map ACC0GateOp.input).length = dyadicLevelOffset n b + p := by
    rw [List.length_map, List.length_range]; dsimp only [dyadicBlockIdx]; omega
  simp only [hsub]; simpa [List.get_eq_getElem] using dyadicAllBlockGates_getElem n b p hb hp

private theorem cflDepth2_gate_out_mem {n k : Nat} (hk : k < (cflDepth2PrefixOR n).gates.length)
    (hkb : ¬ k < n + (dyadicAllBlockGates n).length) :
    ∃ i < n, (cflDepth2PrefixOR n).gates[k]'hk = ACC0GateOp.orGate
      (((List.range (Nat.log2 n + 1)).filter fun b => (i + 1).testBit b).map fun b =>
        dyadicBlockIdx n b ((i + 1) >>> b - 1)) := by
  dsimp only [cflDepth2PrefixOR] at hk ⊢
  rw [List.getElem_append_right (by rw [List.length_append, List.length_map, List.length_range]; omega)]
  have hlt_out : k - ((List.range n).map ACC0GateOp.input ++ dyadicAllBlockGates n).length < n := by
    simp only [List.length_append, List.length_map, List.length_range] at hk ⊢; omega
  refine ⟨_, hlt_out, ?_⟩; rw [List.getElem_map, List.getElem_range]

private theorem cflDepth2_gate_out_idx {n i : Nat} (_hi : i < n)
    (hk : n + (dyadicAllBlockGates n).length + i < (cflDepth2PrefixOR n).gates.length) :
    (cflDepth2PrefixOR n).gates[n + (dyadicAllBlockGates n).length + i]'hk = ACC0GateOp.orGate
      (((List.range (Nat.log2 n + 1)).filter fun b => (i + 1).testBit b).map fun b =>
        dyadicBlockIdx n b ((i + 1) >>> b - 1)) := by
  dsimp only [cflDepth2PrefixOR] at hk ⊢
  rw [List.getElem_append_right (by rw [List.length_append, List.length_map, List.length_range]; omega)]
  have hsub : n + (dyadicAllBlockGates n).length + i -
      ((List.range n).map ACC0GateOp.input ++ dyadicAllBlockGates n).length = i := by
    rw [List.length_append, List.length_map, List.length_range]; omega
  simp only [hsub, List.getElem_map, List.getElem_range]

/-- Exact specification of `cflDepth2PrefixOR`: well-formed, pure `AC⁰`, `depth ≤ 2`,
`≤ 4 * (n + 1) * (lambdaInv 1 n + 3)` wires, and computes `prefixORWord x`. -/
theorem cflDepth2PrefixOR_spec (n : Nat) :
    (cflDepth2PrefixOR n).WellFormed ∧
    (cflDepth2PrefixOR n).varCount = n ∧
    (cflDepth2PrefixOR n).outputs.length = n ∧
    (cflDepth2PrefixOR n).depth ≤ 2 ∧
    acc0MultiWireCount (cflDepth2PrefixOR n) ≤ 4 * (n + 1) * (lambdaInv 1 n + 3) ∧
    acc0MultiIsPure (cflDepth2PrefixOR n) ∧
    (∀ x, x.length = n → (cflDepth2PrefixOR n).eval x = prefixORWord x) := by
  have hgate_len : (cflDepth2PrefixOR n).gates.length = n + (dyadicAllBlockGates n).length + n := by
    rw [cflDepth2PrefixOR_gates_length, dyadicAllBlockGates_length]
  have hout_valid_src : ∀ i < n, ∀ b ∈ (List.range (Nat.log2 n + 1)).filter (fun b => (i + 1).testBit b),
      b < Nat.log2 n + 1 ∧ ((i + 1) >>> b - 1) < n / 2 ^ b ∧
      dyadicBlockIdx n b ((i + 1) >>> b - 1) < n + (dyadicAllBlockGates n).length := by
    intro i hi b hb; rw [List.mem_filter, List.mem_range] at hb; rcases hb with ⟨hbL, htb⟩
    have hsh_pos : 1 ≤ (i + 1) >>> b := shiftRight_pos_of_testBit htb
    have hmul : ((i + 1) >>> b) * 2 ^ b ≤ n := by
      rw [Nat.shiftRight_eq_div_pow]; exact le_trans (Nat.div_mul_le_self (i + 1) (2 ^ b)) hi
    have hdiv : (i + 1) >>> b ≤ n / 2 ^ b := (Nat.le_div_iff_mul_le (Nat.two_pow_pos b)).mpr hmul
    have h1 : dyadicLevelOffset n b + ((i + 1) >>> b - 1) < dyadicLevelOffset n (b + 1) := by
      rw [dyadicLevelOffset_succ]; omega
    have h2 : dyadicLevelOffset n (b + 1) ≤ (dyadicAllBlockGates n).length := by
      rw [dyadicAllBlockGates_length]; exact dyadicLevelOffset_mono n hbL
    exact ⟨hbL, by omega, by dsimp only [dyadicBlockIdx]; omega⟩
  have hwf : (cflDepth2PrefixOR n).WellFormed := by
    refine ⟨fun o ho => ?_, fun ⟨k, hk⟩ => ?_⟩
    · dsimp only [cflDepth2PrefixOR] at ho; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ho
      rw [List.mem_range] at hi; rw [hgate_len]; omega
    · by_cases hkn : k < n
      · rw [cflDepth2_gate_lt_in hk hkn]; change ACC0GateOp.valid n k (ACC0GateOp.input k) = true
        simp [ACC0GateOp.valid, hkn]
      · by_cases hkb : k < n + (dyadicAllBlockGates n).length
        · obtain ⟨b, _, p, hp, hgeq⟩ := dyadicAllBlockGates_mem n (cflDepth2_gate_mid_mem hk hkn hkb)
          rw [hgeq]; simp only [ACC0GateOp.valid, List.all_eq_true, List.mem_map, List.mem_range, decide_eq_true_eq]
          rintro s ⟨r, hr, rfl⟩
          have hmul : (p + 1) * 2 ^ b ≤ n := le_trans (Nat.mul_le_mul_right _ hp) (Nat.div_mul_le_self n (2 ^ b))
          rw [Nat.add_mul, Nat.one_mul] at hmul; omega
        · obtain ⟨i, hi, hgeq⟩ := cflDepth2_gate_out_mem hk hkb; rw [hgeq]
          simp only [ACC0GateOp.valid, List.all_eq_true, List.mem_map, decide_eq_true_eq]
          rintro s ⟨b, hb, rfl⟩; exact lt_of_lt_of_le (hout_valid_src i hi b hb).2.2 (by omega)
  have hvc : (cflDepth2PrefixOR n).varCount = n := rfl
  have houtlen : (cflDepth2PrefixOR n).outputs.length = n := by dsimp only [cflDepth2PrefixOR]; simp
  have hdep : (cflDepth2PrefixOR n).depth ≤ 2 := by
    let gs := (cflDepth2PrefixOR n).gates
    have hfold_bound : ∀ (M : Nat) (srcs ds : List Nat), (∀ s ∈ srcs, ds.getD s 0 ≤ M) →
        srcs.foldl (fun acc s => max acc (ds.getD s 0)) 0 ≤ M := fun M srcs ds hs => by
      suffices h : ∀ init ≤ M, srcs.foldl (fun acc s => max acc (ds.getD s 0)) init ≤ M from h 0 (Nat.zero_le M)
      induction srcs with
      | nil => intro init hi; simpa using hi
      | cons s srcs ihs =>
          intro init hi; rw [List.foldl_cons]
          exact ihs (fun u hu => hs u (List.mem_cons_of_mem _ hu)) _ (Nat.max_le.mpr ⟨hi, hs s List.mem_cons_self⟩)
    have hd_in : ∀ j < n, (acc0Depths gs).getD j 0 ≤ 0 := fun j hjn => by
      have hjgs : j < gs.length := by change j < (cflDepth2PrefixOR n).gates.length; rw [hgate_len]; omega
      rw [acc0Depths_at_idx gs j hjgs, cflDepth2_gate_lt_in hjgs hjn]; rfl
    have hd_blk : ∀ j < n + (dyadicAllBlockGates n).length, (acc0Depths gs).getD j 0 ≤ 1 := fun j hj => by
      by_cases hjn : j < n
      · exact le_trans (hd_in j hjn) (Nat.zero_le 1)
      · have hjgs : j < gs.length := by change j < (cflDepth2PrefixOR n).gates.length; rw [hgate_len]; omega
        obtain ⟨b, _, p, hp, hgeq⟩ := dyadicAllBlockGates_mem n (cflDepth2_gate_mid_mem hjgs hjn hj)
        rw [acc0Depths_at_idx gs j hjgs, hgeq, acc0GateDepth]
        have := hfold_bound 0 ((List.range (2 ^ b)).map fun r => p * 2 ^ b + r)
          ((acc0Depths gs).take j) fun s hs => by
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs; rw [List.mem_range] at hr
          have hmul : (p + 1) * 2 ^ b ≤ n := le_trans (Nat.mul_le_mul_right _ hp) (Nat.div_mul_le_self n (2 ^ b))
          rw [Nat.add_mul, Nat.one_mul] at hmul
          rw [acc0Depths_getD_take_lt gs j (p * 2 ^ b + r) (by omega)
            (by change _ < (cflDepth2PrefixOR n).gates.length; rw [hgate_len]; omega)]
          exact hd_in _ (by omega)
        omega
    have hd_all : ∀ k < gs.length, (acc0Depths gs).getD k 0 ≤ 2 := fun k hk => by
      by_cases hkb : k < n + (dyadicAllBlockGates n).length
      · exact le_trans (hd_blk k hkb) (by omega)
      · obtain ⟨i, hi, hgeq⟩ := cflDepth2_gate_out_mem hk hkb
        rw [acc0Depths_at_idx gs k hk, hgeq, acc0GateDepth]
        have := hfold_bound 1 _ _ fun s hs => by
          obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hs; have hsb := (hout_valid_src i hi b hb).2.2
          rw [acc0Depths_getD_take_lt gs k (dyadicBlockIdx n b ((i + 1) >>> b - 1)) (by omega) (by omega)]
          exact hd_blk _ hsb
        omega
    change (acc0Depths gs).foldl max 0 ≤ 2; apply acc0Depths_foldl_max_le (Nat.zero_le 2)
    intro d hd; obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hd
    have hd_all_k := hd_all k (by rw [← acc0Depths_len_eq gs]; exact hk)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at hd_all_k
    rw [← hget]; exact hd_all_k
  have hwc : acc0MultiWireCount (cflDepth2PrefixOR n) ≤ 4 * (n + 1) * (lambdaInv 1 n + 3) := by
    let inGates := (List.range n).map ACC0GateOp.input
    let blockGates := dyadicAllBlockGates n
    let outGates := (List.range n).map fun i => ACC0GateOp.orGate
      (((List.range (Nat.log2 n + 1)).filter fun b => (i + 1).testBit b).map fun b =>
        dyadicBlockIdx n b ((i + 1) >>> b - 1))
    dsimp only [acc0MultiWireCount, cflDepth2PrefixOR]; rw [acc0GateListWires_append, acc0GateListWires_append]
    have hwin : acc0GateListWires inGates = n := by
      simpa [inGates, Nat.one_mul] using acc0GateListWires_map_eq ACC0GateOp.input 1 (fun _ => rfl) (List.range n)
    have hwblk : acc0GateListWires blockGates ≤ (Nat.log2 n + 1) * (2 * n) := by
      have hlv : ∀ b : Nat, acc0GateListWires (dyadicLevelGates n b) ≤ 2 * n := fun b => by
        dsimp only [dyadicLevelGates]
        rw [acc0GateListWires_map_eq _ (1 + 2 ^ b) (fun _ => by simp [acc0GateFanIn]),
          List.length_range, Nat.mul_comm (1 + 2 ^ b), Nat.mul_add, Nat.mul_one]
        have := Nat.div_le_self n (2 ^ b); have := Nat.div_mul_le_self n (2 ^ b); omega
      suffices hall : ∀ m : Nat,
          acc0GateListWires (((List.range m).map fun b => dyadicLevelGates n b).flatten) ≤ m * (2 * n) from
        hall (Nat.log2 n + 1)
      intro m; induction m with | zero => simp [acc0GateListWires] | succ m ih =>
        rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.flatten_append,
          List.flatten_cons, List.flatten_nil, List.append_nil, acc0GateListWires_append, Nat.succ_mul]
        have := hlv m; omega
    have hwout : acc0GateListWires outGates ≤ n * (Nat.log2 n + 2) := by
      dsimp only [outGates]
      suffices h : ∀ xs : List Nat, acc0GateListWires (xs.map fun i => ACC0GateOp.orGate
          (((List.range (Nat.log2 n + 1)).filter fun b => (i + 1).testBit b).map fun b =>
            dyadicBlockIdx n b ((i + 1) >>> b - 1))) ≤ xs.length * (Nat.log2 n + 2) by
        simpa using h (List.range n)
      intro xs; induction xs with | nil => simp [acc0GateListWires] | cons i xs ih =>
        rw [List.map_cons, acc0GateListWires_cons, List.length_cons, Nat.succ_mul]
        have hfl := List.length_filter_le (fun b => (i + 1).testBit b) (List.range (Nat.log2 n + 1))
        simp only [acc0GateFanIn, List.length_map, List.length_range] at *; omega
    have hlog := natLog2_add_one_bound n
    have hcomb : n + (Nat.log2 n + 1) * (2 * n) + n * (Nat.log2 n + 2) ≤ 4 * (n + 1) * (Nat.log2 n + 2) := by
      have h1 : (Nat.log2 n + 1) * (2 * n) = 2 * (n * Nat.log2 n) + 2 * n := by ring
      have h2 : n * (Nat.log2 n + 2) = n * Nat.log2 n + 2 * n := by ring
      have h3 : 4 * (n + 1) * (Nat.log2 n + 2) = 4 * (n * Nat.log2 n) + 8 * n + 4 * Nat.log2 n + 8 := by ring
      omega
    exact le_trans (by change acc0GateListWires inGates + acc0GateListWires blockGates +
      acc0GateListWires outGates ≤ _; omega) (le_trans hcomb (Nat.mul_le_mul_left _ (by omega)))
  have hpur : acc0MultiIsPure (cflDepth2PrefixOR n) := fun g hg => by
    dsimp only [cflDepth2PrefixOR] at hg; rw [List.mem_append, List.mem_append] at hg
    rcases hg with (hg | hg) | hg
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg; rfl
    · obtain ⟨_, _, _, _, rfl⟩ := dyadicAllBlockGates_mem n hg; rfl
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg; rfl
  have hev : ∀ x, x.length = n → (cflDepth2PrefixOR n).eval x = prefixORWord x := by
    intro x hxlen
    let vals := acc0EvalGates 2 x (cflDepth2PrefixOR n).gates []
    have hvals_len : vals.length = (cflDepth2PrefixOR n).gates.length := by
      dsimp only [vals]; rw [acc0EvalGates_len, List.length_nil, Nat.zero_add]
    have hfix : ∀ k (hk : k < (cflDepth2PrefixOR n).gates.length),
        lookup vals k = ((cflDepth2PrefixOR n).gates[k]'hk).eval 2 x vals := fun k hk =>
      acc0EvalGates_fixedpoint 2 n x _ hwf.2 k hk
    have hval_in : ∀ j < n, lookup vals j = lookup x j := fun j hj => by
      have hjk : j < (cflDepth2PrefixOR n).gates.length := by rw [hgate_len]; omega
      rw [hfix j hjk, cflDepth2_gate_lt_in hjk hj]; rfl
    have hval_blk : ∀ b p, b < Nat.log2 n + 1 → p < n / 2 ^ b →
        (lookup vals (dyadicBlockIdx n b p) = true ↔ ∃ r < 2 ^ b, lookup x (p * 2 ^ b + r) = true) :=
      fun b p hb hp => by
      have h1 : dyadicLevelOffset n b + p < dyadicLevelOffset n (b + 1) := by
        rw [dyadicLevelOffset_succ]; omega
      have hblt : dyadicBlockIdx n b p < n + (dyadicAllBlockGates n).length := by
        dsimp only [dyadicBlockIdx]; rw [dyadicAllBlockGates_length]
        have h2 : dyadicLevelOffset n (b + 1) ≤ dyadicLevelOffset n (Nat.log2 n + 1) :=
          dyadicLevelOffset_mono n hb
        omega
      have hk : dyadicBlockIdx n b p < (cflDepth2PrefixOR n).gates.length := by rw [hgate_len]; omega
      rw [hfix _ hk, cflDepth2_gate_mid_idx hb hp hk]; dsimp only [ACC0GateOp.eval]; rw [List.any_eq_true]
      have hmul : (p + 1) * 2 ^ b ≤ n := le_trans (Nat.mul_le_mul_right _ hp) (Nat.div_mul_le_self n (2 ^ b))
      rw [Nat.add_mul, Nat.one_mul] at hmul
      constructor
      · rintro ⟨s, hs, hbs⟩; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs; rw [List.mem_range] at hr
        exact ⟨r, hr, hval_in (p * 2 ^ b + r) (by omega) ▸ hbs⟩
      · rintro ⟨r, hr, hbx⟩; refine ⟨p * 2 ^ b + r, List.mem_map.mpr ⟨r, List.mem_range.mpr hr, rfl⟩, ?_⟩
        rw [hval_in (p * 2 ^ b + r) (by omega)]; exact hbx
    have hval_out : ∀ i < n, lookup vals (n + (dyadicAllBlockGates n).length + i) = lookup (prefixORWord x) i :=
      fun i hi => by
      have hk : n + (dyadicAllBlockGates n).length + i < (cflDepth2PrefixOR n).gates.length := by
        rw [hgate_len]; omega
      rw [Bool.eq_iff_iff, lookup_prefixORWord x (hxlen ▸ hi), hfix _ hk, cflDepth2_gate_out_idx hi hk]
      dsimp only [ACC0GateOp.eval]; rw [List.any_eq_true]
      constructor
      · rintro ⟨s, hs, hbs⟩; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hs
        have ⟨hbL, hplt, _⟩ := hout_valid_src i hi b hb; rw [List.mem_filter, List.mem_range] at hb
        obtain ⟨r, hr, hbx⟩ := (hval_blk b ((i + 1) >>> b - 1) hbL hplt).mp hbs
        refine ⟨((i + 1) >>> b - 1) * 2 ^ b + r, ?_, hbx⟩
        have hpos := shiftRight_pos_of_testBit hb.2
        have hmul : ((i + 1) >>> b) * 2 ^ b ≤ i + 1 := by
          rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_mul_le_self (i + 1) (2 ^ b)
        have hsub1 : ((i + 1) >>> b - 1) * 2 ^ b + 2 ^ b = ((i + 1) >>> b) * 2 ^ b := by
          rw [← Nat.succ_mul]; congr 1; omega
        omega
      · rintro ⟨j, hji, hxj⟩
        have hpowL : n < 2 ^ (Nat.log2 n + 1) := by
          by_cases hn : n = 0
          · subst hn; simp
          · exact Nat.lt_log2_self
        obtain ⟨b, hbL, htb, hlo, hhi⟩ := bit_decomp_lt (Nat.log2 n + 1) j (i + 1) (by omega) (by omega) (by omega)
        have hb_mem : b ∈ (List.range (Nat.log2 n + 1)).filter fun b => (i + 1).testBit b :=
          List.mem_filter.mpr ⟨List.mem_range.mpr hbL, htb⟩
        have hplt : (i + 1) >>> b - 1 < n / 2 ^ b := (hout_valid_src i hi b hb_mem).2.1
        refine ⟨dyadicBlockIdx n b ((i + 1) >>> b - 1), List.mem_map.mpr ⟨b, hb_mem, rfl⟩,
          (hval_blk b _ hbL hplt).mpr ⟨j - ((i + 1) >>> b - 1) * 2 ^ b, ?_, by rwa [Nat.add_sub_cancel' hlo]⟩⟩
        have hpos := shiftRight_pos_of_testBit htb
        have hsub1 : ((i + 1) >>> b - 1) * 2 ^ b + 2 ^ b = ((i + 1) >>> b) * 2 ^ b := by
          rw [← Nat.succ_mul]; congr 1; omega
        omega
    apply List.ext_getElem; · dsimp only [ACC0MultiCircuit.eval, cflDepth2PrefixOR, prefixORWord]; simp [hxlen]
    · intro i hi1 hi2
      have hin : i < n := by dsimp only [ACC0MultiCircuit.eval, cflDepth2PrefixOR] at hi1; simp at hi1; exact hi1
      dsimp only [ACC0MultiCircuit.eval]; let outs := (cflDepth2PrefixOR n).outputs.map (lookup vals)
      have hout_lt : i < outs.length := hi1
      have hout_get : (cflDepth2PrefixOR n).outputs[i]'(by dsimp only [cflDepth2PrefixOR]; simp [hin]) =
          n + (dyadicAllBlockGates n).length + i := by dsimp only [cflDepth2PrefixOR]; simp
      have hmap : outs[i]'hout_lt = lookup (prefixORWord x) i := by
        dsimp only [outs]; rw [List.getElem_map, hout_get]; exact hval_out i hin
      let pz := prefixORWord x
      have hpr : pz[i]'hi2 = lookup pz i := by
        dsimp only [lookup]; rw [List.getElem?_eq_getElem hi2, Option.getD_some]
      exact hmap.trans hpr.symm
  exact ⟨hwf, hvc, houtlen, hdep, hwc, hpur, hev⟩

/-! ## Section 3: Explicit Languages, Depth-2 `Ω(n²)` Wire Lower Bounds, & Depth Separation -/

/-- Bounded-height-2 Dyck-1 `D_1^{(2)} = ε ∪ a(ab + ba)*b` encoded over `{false = a, true = b}`:
even-length words starting with `a`, ending with `b`, and flipping polarity across each interior
adjacent boundary `(2j + 1, 2j + 2)`. -/
def d1_2_word (x : Word) : Bool :=
  if x.length = 0 then true
  else if x.length % 2 = 1 then false
  else !(x.getD 0 false) && x.getD (x.length - 1) false &&
    (List.range ((x.length - 2) / 2)).all fun j =>
      x.getD (2 * j + 1) false != x.getD (2 * j + 2) false

/-- Explicit depth-2 wire-linear pure `AC⁰` circuit for `d1_2_word`. -/
def d1_2_circuit (n : Nat) : ACC0Circuit 2 :=
  if n = 0 then
    { varCount := 0, gates := [.const true], output := 0 }
  else if n % 2 = 1 then
    { varCount := n, gates := [.const false], output := 0 }
  else
    let k := (n - 2) / 2
    let inGates := (List.range n).map ACC0GateOp.input
    let negGates := (List.range n).map ACC0GateOp.neg
    let c1Gates := (List.range k).map fun j =>
      ACC0GateOp.orGate [2 * j + 1, 2 * j + 2]
    let c2Gates := (List.range k).map fun j =>
      ACC0GateOp.orGate [n + (2 * j + 1), n + (2 * j + 2)]
    let clauses := [n + 0, n - 1] ++ (List.range (2 * k)).map (2 * n + ·)
    { varCount := n
      gates := inGates ++ negGates ++ c1Gates ++ c2Gates ++ [.andGate clauses]
      output := 2 * n + 2 * k }

private theorem kpt_foldl_max_getD_le (M : Nat) (srcs : List Nat) (ds : List Nat)
    (hs : ∀ s ∈ srcs, ds.getD s 0 ≤ M) :
    srcs.foldl (fun acc s => max acc (ds.getD s 0)) 0 ≤ M := by
  suffices h : ∀ init ≤ M, srcs.foldl (fun acc s => max acc (ds.getD s 0)) init ≤ M from
    h 0 (Nat.zero_le M)
  induction srcs with
  | nil => intro init hi; simpa using hi
  | cons s srcs ih =>
      intro init hi
      rw [List.foldl_cons]
      exact ih (fun u hu => hs u (List.mem_cons_of_mem _ hu)) _
        (Nat.max_le.mpr ⟨hi, hs s List.mem_cons_self⟩)

private theorem d1_2_circuit_varCount (n : Nat) : (d1_2_circuit n).varCount = n := by
  by_cases hn0 : n = 0
  · subst hn0; rfl
  · by_cases hodd : n % 2 = 1 <;> dsimp only [d1_2_circuit] <;> simp [hn0, hodd]

private theorem d1_2_circuit_gates_len {n : Nat} (hn0 : ¬ n = 0) (hodd : ¬ n % 2 = 1) :
    (d1_2_circuit n).gates.length = 2 * n + 2 * ((n - 2) / 2) + 1 := by
  dsimp only [d1_2_circuit]
  simp only [hn0, hodd, ↓reduceIte, List.length_append, List.length_map, List.length_range,
    List.length_singleton]
  omega

private theorem d1_2_gate_at {n idx : Nat} (hn0 : ¬ n = 0) (hodd : ¬ n % 2 = 1)
    (hidx : idx < (d1_2_circuit n).gates.length) :
    (idx < n → (d1_2_circuit n).gates[idx]'hidx = ACC0GateOp.input idx) ∧
    (n ≤ idx → idx < 2 * n → (d1_2_circuit n).gates[idx]'hidx = ACC0GateOp.neg (idx - n)) ∧
    (2 * n ≤ idx → idx < 2 * n + (n - 2) / 2 →
      (d1_2_circuit n).gates[idx]'hidx =
        ACC0GateOp.orGate [2 * (idx - 2 * n) + 1, 2 * (idx - 2 * n) + 2]) ∧
    (2 * n + (n - 2) / 2 ≤ idx → idx < 2 * n + 2 * ((n - 2) / 2) →
      (d1_2_circuit n).gates[idx]'hidx =
        ACC0GateOp.orGate [n + (2 * (idx - (2 * n + (n - 2) / 2)) + 1),
          n + (2 * (idx - (2 * n + (n - 2) / 2)) + 2)]) ∧
    (idx = 2 * n + 2 * ((n - 2) / 2) →
      (d1_2_circuit n).gates[idx]'hidx =
        ACC0GateOp.andGate ([n + 0, n - 1] ++ (List.range (2 * ((n - 2) / 2))).map (2 * n + ·))) := by
  dsimp only [d1_2_circuit] at hidx ⊢
  simp only [hn0, hodd, ↓reduceIte] at hidx ⊢
  refine ⟨fun h1 => ?_, fun h1 h2 => ?_, fun h2 h3 => ?_, fun h3 h4 => ?_, fun h4 => ?_⟩
  · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
      List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
      List.getElem_map, List.getElem_range]
  · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
      List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
    have hsub : idx - ((List.range n).map ACC0GateOp.input).length = idx - n := by simp
    simp only [hsub, List.getElem_map, List.getElem_range]
  · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
      List.getElem_append_right (by simp; omega)]
    have hsub : idx - ((List.range n).map ACC0GateOp.input ++
        (List.range n).map ACC0GateOp.neg).length = idx - 2 * n := by simp; omega
    simp only [hsub, List.getElem_map, List.getElem_range]
  · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
    have hsub : idx - (((List.range n).map ACC0GateOp.input ++ (List.range n).map ACC0GateOp.neg) ++
        (List.range ((n - 2) / 2)).map fun j =>
          ACC0GateOp.orGate [2 * j + 1, 2 * j + 2]).length = idx - (2 * n + (n - 2) / 2) := by
      simp; omega
    simp only [hsub, List.getElem_map, List.getElem_range]
  · rw [List.getElem_append_right (by simp; omega)]
    have hsub : idx - (((List.range n).map ACC0GateOp.input ++ (List.range n).map ACC0GateOp.neg) ++
        ((List.range ((n - 2) / 2)).map fun j => ACC0GateOp.orGate [2 * j + 1, 2 * j + 2]) ++
        ((List.range ((n - 2) / 2)).map fun j =>
          ACC0GateOp.orGate [n + (2 * j + 1), n + (2 * j + 2)])).length = 0 := by
      simp; omega
    simp only [hsub, List.getElem_cons_zero]

private theorem d1_2_circuit_wf (n : Nat) : (d1_2_circuit n).WellFormed := by
  by_cases hn0 : n = 0
  · subst hn0; simp [d1_2_circuit, ACC0Circuit.WellFormed, ACC0GateOp.valid]
  · by_cases hodd : n % 2 = 1
    · dsimp only [d1_2_circuit]; simp [hn0, hodd, ACC0Circuit.WellFormed, ACC0GateOp.valid]
    · have hn2 : 2 ≤ n := by omega
      have hglen := d1_2_circuit_gates_len hn0 hodd
      refine ⟨by rw [hglen]; dsimp only [d1_2_circuit]; simp only [hn0, hodd, ↓reduceIte]; omega,
        fun ⟨idx, hidx⟩ => ?_⟩
      change ((d1_2_circuit n).gates[idx]'hidx).valid ((d1_2_circuit n).varCount) idx = true
      rw [d1_2_circuit_varCount]; have hga := d1_2_gate_at hn0 hodd hidx
      by_cases h1 : idx < n
      · rw [hga.1 h1]; simp [ACC0GateOp.valid, h1]
      · by_cases h2 : idx < 2 * n
        · rw [hga.2.1 (by omega) h2]; simp [ACC0GateOp.valid]; omega
        · by_cases h3 : idx < 2 * n + (n - 2) / 2
          · rw [hga.2.2.1 (by omega) h3]; simp [ACC0GateOp.valid]; omega
          · by_cases h4 : idx < 2 * n + 2 * ((n - 2) / 2)
            · rw [hga.2.2.2.1 (by omega) h4]; simp [ACC0GateOp.valid]; omega
            · rw [hga.2.2.2.2 (by omega)]
              simp only [ACC0GateOp.valid, List.all_eq_true, decide_eq_true_eq, List.mem_append,
                List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_range]
              rintro s ((rfl | rfl) | ⟨u, hu, rfl⟩) <;> omega

/-- **Unconditional `D_1^{(2)} ∈ WLAC⁰_2` (`d1_2_word_in_wlac0`):**
`d1_2_word` is computed by a pure `AC⁰` circuit of depth `≤ 2` with `≤ 8 * (n + 1)` wires. -/
theorem d1_2_word_in_wlac0 : InWLAC0AtDepth 2 d1_2_word := by
  refine ⟨8, d1_2_circuit, d1_2_circuit_wf, d1_2_circuit_varCount, fun n => ?_, fun n => ?_,
    fun n => ?_, fun n x hx => ?_⟩
  · by_cases hn0 : n = 0
    · subst hn0; simp [d1_2_circuit, ACC0Circuit.depth, acc0Depths, acc0GateDepth]
    · by_cases hodd : n % 2 = 1
      · dsimp only [d1_2_circuit]; simp [hn0, hodd, ACC0Circuit.depth, acc0Depths, acc0GateDepth]
      · have hn2 : 2 ≤ n := by omega
        let k := (n - 2) / 2
        let gs := (d1_2_circuit n).gates
        have hglen : gs.length = 2 * n + 2 * k + 1 := d1_2_circuit_gates_len hn0 hodd
        have hd_2n : ∀ j < 2 * n, (acc0Depths gs).getD j 0 ≤ 0 := fun j hj => by
          have hjg : j < gs.length := by rw [hglen]; omega
          have hga := d1_2_gate_at hn0 hodd hjg
          by_cases hjn : j < n
          · rw [acc0Depths_at_idx gs j hjg, hga.1 hjn]; rfl
          · rw [acc0Depths_at_idx gs j hjg, hga.2.1 (by omega) hj, acc0GateDepth,
              acc0Depths_getD_take_lt gs j (j - n) (by omega) (by rw [hglen]; omega)]
            have hjng : j - n < gs.length := by rw [hglen]; omega
            rw [acc0Depths_at_idx gs (j - n) hjng, (d1_2_gate_at hn0 hodd hjng).1 (by omega)]; rfl
        have hd_c : ∀ j, 2 * n ≤ j → j < 2 * n + 2 * k → (acc0Depths gs).getD j 0 ≤ 1 := fun j hj1 hj2 => by
          have hjg : j < gs.length := by rw [hglen]; omega
          have hga := d1_2_gate_at hn0 hodd hjg
          rw [acc0Depths_at_idx gs j hjg]
          by_cases hjk : j < 2 * n + k
          · rw [hga.2.2.1 hj1 hjk, acc0GateDepth]
            exact Nat.add_le_add_left (kpt_foldl_max_getD_le 0 _ _ fun s hs => by
              rw [List.mem_cons, List.mem_singleton] at hs
              have hsn : s < 2 * n := by rcases hs with rfl | rfl <;> omega
              rw [acc0Depths_getD_take_lt gs j s (by omega) (by rw [hglen]; omega)]; exact hd_2n s hsn) 1
          · rw [hga.2.2.2.1 (by omega) hj2, acc0GateDepth]; dsimp only [k] at hj2 ⊢
            exact Nat.add_le_add_left (kpt_foldl_max_getD_le 0 _ _ fun s hs => by
              rw [List.mem_cons, List.mem_singleton] at hs
              have hsn : s < 2 * n := by rcases hs with rfl | rfl <;> omega
              rw [acc0Depths_getD_take_lt gs j s (by omega) (by rw [hglen]; omega)]; exact hd_2n s hsn) 1
        change (acc0Depths gs).foldl max 0 ≤ 2
        apply acc0Depths_foldl_max_le (Nat.zero_le 2)
        intro d hd; obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hd
        have hidx' : idx < gs.length := by rw [← acc0Depths_len_eq gs]; exact hidx
        have hle : (acc0Depths gs).getD idx 0 ≤ 2 := by
          rw [hglen] at hidx'
          by_cases h1 : idx < 2 * n
          · exact le_trans (hd_2n idx h1) (by omega)
          · by_cases h2 : idx < 2 * n + 2 * k
            · exact le_trans (hd_c idx (by omega) h2) (by omega)
            · have hidxg : idx < gs.length := by rw [hglen]; omega
              rw [acc0Depths_at_idx gs idx hidxg, (d1_2_gate_at hn0 hodd hidxg).2.2.2.2 (by omega), acc0GateDepth]
              refine Nat.add_le_add_left (kpt_foldl_max_getD_le 1
                ([n + 0, n - 1] ++ (List.range (2 * ((n - 2) / 2))).map (2 * n + ·))
                ((acc0Depths gs).take idx) fun s hs => ?_) 1
              rw [List.mem_append, List.mem_cons, List.mem_singleton, List.mem_map] at hs
              rcases hs with (hs | hs) | ⟨u, hu, rfl⟩
              · rw [hs, acc0Depths_getD_take_lt gs idx (n + 0) (by omega) (by rw [hglen]; omega)]
                exact le_trans (hd_2n (n + 0) (by omega)) (by omega)
              · rw [hs, acc0Depths_getD_take_lt gs idx (n - 1) (by omega) (by rw [hglen]; omega)]
                exact le_trans (hd_2n (n - 1) (by omega)) (by omega)
              · rw [List.mem_range] at hu
                rw [acc0Depths_getD_take_lt gs idx (2 * n + u) (by omega) (by rw [hglen]; omega)]
                exact hd_c (2 * n + u) (by omega) (by omega)
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some] at hle
        rw [← hget]; exact hle
  · by_cases hn0 : n = 0
    · subst hn0; simp [d1_2_circuit, acc0WireCount, acc0GateListWires, acc0GateFanIn]
    · by_cases hodd : n % 2 = 1
      · simp [d1_2_circuit, hn0, hodd, acc0WireCount, acc0GateListWires, acc0GateFanIn]; omega
      · have hn2 : 2 ≤ n := by omega
        let k := (n - 2) / 2
        have hnk : n = 2 * k + 2 := by omega
        dsimp only [acc0WireCount, d1_2_circuit]
        simp only [hn0, hodd, ↓reduceIte]
        rw [acc0GateListWires_append, acc0GateListWires_append, acc0GateListWires_append,
          acc0GateListWires_append,
          acc0GateListWires_map_eq _ 1 (fun _ => rfl),
          acc0GateListWires_map_eq _ 2 (fun _ => rfl),
          acc0GateListWires_map_eq _ 3 (fun _ => by simp [acc0GateFanIn]),
          acc0GateListWires_map_eq _ 3 (fun _ => by simp [acc0GateFanIn]),
          List.length_range, List.length_range]
        have hw5 : acc0GateListWires [ACC0GateOp.andGate ([n + 0, n - 1] ++
            (List.range (2 * k)).map (2 * n + ·))] = 3 + 2 * k := by
          simp [acc0GateListWires, acc0GateFanIn]; omega
        rw [hw5]; omega
  · intro g hg
    by_cases hn0 : n = 0
    · subst hn0; simp [d1_2_circuit] at hg; subst hg; rfl
    · by_cases hodd : n % 2 = 1
      · simp [d1_2_circuit, hn0, hodd] at hg; subst hg; rfl
      · dsimp only [d1_2_circuit] at hg
        simp only [hn0, hodd, ↓reduceIte, List.mem_append, List.mem_map, List.mem_singleton] at hg
        rcases hg with ((((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | rfl) <;> rfl
  · have hlenx : x.length = n := (mem_wordsOfLen_iff n x).mp hx
    by_cases hn0 : n = 0
    · subst hn0; have hx0 : x = [] := List.length_eq_zero_iff.mp hlenx; subst hx0; rfl
    · by_cases hodd : n % 2 = 1
      · dsimp only [ACC0Circuit.eval, d1_2_circuit, d1_2_word]
        simp [hn0, hodd, hlenx, acc0EvalGates, ACC0GateOp.eval, lookup]
      · have hn2 : 2 ≤ n := by omega
        let k := (n - 2) / 2
        have hnk : n = 2 * k + 2 := by omega
        have hwfC := d1_2_circuit_wf n
        dsimp only [ACC0Circuit.WellFormed] at hwfC
        rw [d1_2_circuit_varCount] at hwfC
        let vals := acc0EvalGates 2 x (d1_2_circuit n).gates []
        have hglen := d1_2_circuit_gates_len hn0 hodd
        have hfix : ∀ idx (hidx : idx < (d1_2_circuit n).gates.length),
            lookup vals idx = ((d1_2_circuit n).gates[idx]'hidx).eval 2 x vals :=
          fun idx hidx => acc0EvalGates_fixedpoint 2 n x _ hwfC.2 idx hidx
        have hvin : ∀ j (hj : j < n), lookup vals j = lookup x j := fun j hj => by
          have hidx : j < (d1_2_circuit n).gates.length := by rw [hglen]; omega
          rw [hfix j hidx, (d1_2_gate_at hn0 hodd hidx).1 hj]; rfl
        have hvneg : ∀ j (hj : j < n), lookup vals (n + j) = !(lookup x j) := fun j hj => by
          have hidx : n + j < (d1_2_circuit n).gates.length := by rw [hglen]; omega
          rw [hfix _ hidx, (d1_2_gate_at hn0 hodd hidx).2.1 (by omega) (by omega),
            show n + j - n = j from by omega]; simp [ACC0GateOp.eval, hvin j hj]
        have hvc1 : ∀ j (hj : j < k), lookup vals (2 * n + j) =
            (lookup x (2 * j + 1) || lookup x (2 * j + 2)) := fun j hj => by
          have hidx : 2 * n + j < (d1_2_circuit n).gates.length := by rw [hglen]; omega
          rw [hfix _ hidx, (d1_2_gate_at hn0 hodd hidx).2.2.1 (by omega) (by omega),
            show 2 * n + j - 2 * n = j from by omega]
          simp [ACC0GateOp.eval, hvin (2 * j + 1) (by omega), hvin (2 * j + 2) (by omega)]
        have hvc2 : ∀ j (hj : j < k), lookup vals (2 * n + k + j) =
            (!(lookup x (2 * j + 1)) || !(lookup x (2 * j + 2))) := fun j hj => by
          have hidx : 2 * n + k + j < (d1_2_circuit n).gates.length := by rw [hglen]; omega
          rw [hfix _ hidx, (d1_2_gate_at hn0 hodd hidx).2.2.2.1 (by omega) (by omega),
            show 2 * n + k + j - (2 * n + (n - 2) / 2) = j from by omega]
          simp [ACC0GateOp.eval, hvneg (2 * j + 1) (by omega), hvneg (2 * j + 2) (by omega)]
        have htop_eval : lookup vals (2 * n + 2 * k) = d1_2_word x := by
          have hidx : 2 * n + 2 * k < (d1_2_circuit n).gates.length := by rw [hglen]; omega
          rw [hfix _ hidx, (d1_2_gate_at hn0 hodd hidx).2.2.2.2 rfl]
          dsimp only [ACC0GateOp.eval, d1_2_word]; rw [Bool.eq_iff_iff]
          simp only [hlenx, hn0, hodd, ↓reduceIte, List.all_eq_true, List.mem_append,
            List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_range, Bool.and_eq_true]
          have hxor : ∀ a b : Bool, (a != b) = ((a || b) && (!a || !b)) := by decide
          constructor
          · intro h; refine ⟨⟨?_, ?_⟩, fun j hj => ?_⟩
            · have h0 := h (n + 0) (Or.inl (Or.inl rfl)); rw [hvneg 0 (by omega)] at h0; exact h0
            · have hn1 := h (n - 1) (Or.inl (Or.inr rfl)); rw [hvin (n - 1) (by omega)] at hn1; exact hn1
            · have h1 := h (2 * n + j) (Or.inr ⟨j, by omega, rfl⟩)
              have h2 := h (2 * n + (k + j)) (Or.inr ⟨k + j, by omega, rfl⟩)
              rw [hvc1 j hj] at h1
              rw [show 2 * n + (k + j) = 2 * n + k + j from by omega, hvc2 j hj] at h2
              change (lookup x (2 * j + 1) != lookup x (2 * j + 2)) = true
              rw [hxor, Bool.and_eq_true]; exact ⟨h1, h2⟩
          · rintro ⟨⟨h0, hn1⟩, hall⟩ s hs
            rcases hs with (hs | hs) | ⟨u, hu, rfl⟩
            · rw [hs, hvneg 0 (by omega)]; exact h0
            · rw [hs, hvin (n - 1) (by omega)]; exact hn1
            · by_cases huk : u < k
              · have hu' := hall u huk; change (lookup x _ != lookup x _) = true at hu'
                rw [hxor, Bool.and_eq_true] at hu'; rw [hvc1 u huk]; exact hu'.1
              · have hlt_k : u - k < k := by omega
                have hu' := hall (u - k) hlt_k; change (lookup x _ != lookup x _) = true at hu'
                rw [hxor, Bool.and_eq_true] at hu'
                rw [show 2 * n + u = 2 * n + k + (u - k) from by omega, hvc2 (u - k) hlt_k]; exact hu'.2
        change lookup vals (d1_2_circuit n).output = d1_2_word x
        rw [show (d1_2_circuit n).output = 2 * n + 2 * k from by dsimp only [d1_2_circuit, k]; simp [hn0, hodd]]
        exact htop_eval

/-- Split-half adjacent-pair OR language `pairSplit`: `true` iff `∃ i < n/4` with
`x[2i] = x[2i+1] = true` AND `∃ j < n/4` with `x[2(n/4) + 2j] = x[2(n/4) + 2j + 1] = true`. -/
def pairSplit (x : Word) : Bool :=
  let m := x.length / 4
  ((List.range m).any fun i => x.getD (2 * i) false && x.getD (2 * i + 1) false) &&
    ((List.range m).any fun j => x.getD (2 * m + 2 * j) false && x.getD (2 * m + 2 * j + 1) false)

/-- Explicit depth-3 wire-linear pure `AC⁰` circuit for `pairSplit`. -/
def pairSplit_circuit (n : Nat) : ACC0Circuit 2 :=
  match n / 4 with
  | 0 => { varCount := n, gates := [.const false], output := 0 }
  | m' + 1 =>
      let m := m' + 1
      let inGates := (List.range n).map ACC0GateOp.input
      let xPairs := (List.range m).map fun i => ACC0GateOp.andGate [2 * i, 2 * i + 1]
      let yPairs := (List.range m).map fun j =>
        ACC0GateOp.andGate [2 * m + 2 * j, 2 * m + 2 * j + 1]
      let orX := ACC0GateOp.orGate ((List.range m).map (n + ·))
      let orY := ACC0GateOp.orGate ((List.range m).map (n + m + ·))
      let top := ACC0GateOp.andGate [n + 2 * m, n + 2 * m + 1]
      { varCount := n
        gates := inGates ++ xPairs ++ yPairs ++ [orX, orY, top]
        output := n + 2 * m + 2 }

private theorem pairSplit_circuit_varCount (n : Nat) : (pairSplit_circuit n).varCount = n := by
  dsimp only [pairSplit_circuit]
  cases h : n / 4 <;> rfl

private theorem pairSplit_gates_len {n m' : Nat} (hm : n / 4 = m' + 1) :
    (pairSplit_circuit n).gates.length = n + 2 * (m' + 1) + 3 := by
  dsimp only [pairSplit_circuit]
  rw [hm]
  simp only [List.length_append, List.length_map, List.length_range, List.length_cons,
    List.length_nil]
  omega

private theorem pairSplit_gate_at {n m' idx : Nat} (hm : n / 4 = m' + 1) :
    ∀ hidx : idx < (pairSplit_circuit n).gates.length,
    (idx < n → (pairSplit_circuit n).gates[idx]'hidx = ACC0GateOp.input idx) ∧
    (n ≤ idx → idx < n + (m' + 1) →
      (pairSplit_circuit n).gates[idx]'hidx = ACC0GateOp.andGate [2 * (idx - n), 2 * (idx - n) + 1]) ∧
    (n + (m' + 1) ≤ idx → idx < n + 2 * (m' + 1) →
      (pairSplit_circuit n).gates[idx]'hidx =
        ACC0GateOp.andGate [2 * (m' + 1) + 2 * (idx - (n + (m' + 1))),
          2 * (m' + 1) + 2 * (idx - (n + (m' + 1))) + 1]) ∧
    (idx = n + 2 * (m' + 1) →
      (pairSplit_circuit n).gates[idx]'hidx =
        ACC0GateOp.orGate ((List.range (m' + 1)).map (n + ·))) ∧
    (idx = n + 2 * (m' + 1) + 1 →
      (pairSplit_circuit n).gates[idx]'hidx =
        ACC0GateOp.orGate ((List.range (m' + 1)).map (n + (m' + 1) + ·))) ∧
    (idx = n + 2 * (m' + 1) + 2 →
      (pairSplit_circuit n).gates[idx]'hidx =
        ACC0GateOp.andGate [n + 2 * (m' + 1), n + 2 * (m' + 1) + 1]) := by
  dsimp only [pairSplit_circuit]
  rw [hm]
  intro hidx
  refine ⟨fun h1 => ?_, fun h1 h2 => ?_, fun h2 h3 => ?_, fun h3 => ?_, fun h4 => ?_, fun h5 => ?_⟩
  · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
      List.getElem_append_left (by simp; omega), List.getElem_map, List.getElem_range]
  · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
      List.getElem_append_right (by simp; omega)]
    have hsub : idx - ((List.range n).map ACC0GateOp.input).length = idx - n := by simp
    simp only [hsub, List.getElem_map, List.getElem_range]
  · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
    have hsub : idx - ((List.range n).map ACC0GateOp.input ++
        (List.range (m' + 1)).map fun i => ACC0GateOp.andGate [2 * i, 2 * i + 1]).length =
        idx - (n + (m' + 1)) := by simp
    simp only [hsub, List.getElem_map, List.getElem_range]
  · rw [List.getElem_append_right (by simp; omega)]
    have hsub : idx - (((List.range n).map ACC0GateOp.input ++
        (List.range (m' + 1)).map fun i => ACC0GateOp.andGate [2 * i, 2 * i + 1]) ++
        (List.range (m' + 1)).map fun j =>
          ACC0GateOp.andGate [2 * (m' + 1) + 2 * j, 2 * (m' + 1) + 2 * j + 1]).length = 0 := by
      simp; omega
    simp only [hsub, List.getElem_cons_zero]
  · rw [List.getElem_append_right (by simp; omega)]
    have hsub : idx - (((List.range n).map ACC0GateOp.input ++
        (List.range (m' + 1)).map fun i => ACC0GateOp.andGate [2 * i, 2 * i + 1]) ++
        (List.range (m' + 1)).map fun j =>
          ACC0GateOp.andGate [2 * (m' + 1) + 2 * j, 2 * (m' + 1) + 2 * j + 1]).length = 1 := by
      simp; omega
    simp only [hsub]; rfl
  · rw [List.getElem_append_right (by simp; omega)]
    have hsub : idx - (((List.range n).map ACC0GateOp.input ++
        (List.range (m' + 1)).map fun i => ACC0GateOp.andGate [2 * i, 2 * i + 1]) ++
        (List.range (m' + 1)).map fun j =>
          ACC0GateOp.andGate [2 * (m' + 1) + 2 * j, 2 * (m' + 1) + 2 * j + 1]).length = 2 := by
      simp; omega
    simp only [hsub]; rfl

private theorem pairSplit_circuit_wf (n : Nat) : (pairSplit_circuit n).WellFormed := by
  cases hm : n / 4 with
  | zero => dsimp only [pairSplit_circuit]; rw [hm]; simp [ACC0Circuit.WellFormed, ACC0GateOp.valid]
  | succ m' =>
      have hmn : 4 * (m' + 1) ≤ n := hm ▸ Nat.mul_div_le n 4
      have hglen := pairSplit_gates_len hm
      refine ⟨?_, fun ⟨idx, hidx⟩ => ?_⟩
      · have hout : (pairSplit_circuit n).output = n + 2 * (m' + 1) + 2 := by
          dsimp only [pairSplit_circuit]; rw [hm]
        omega
      · change ((pairSplit_circuit n).gates[idx]'hidx).valid ((pairSplit_circuit n).varCount) idx = true
        rw [pairSplit_circuit_varCount]
        have hga := pairSplit_gate_at hm hidx
        by_cases h1 : idx < n
        · rw [hga.1 h1]; simp [ACC0GateOp.valid, h1]
        · by_cases h2 : idx < n + (m' + 1)
          · rw [hga.2.1 (by omega) h2]
            simp only [ACC0GateOp.valid, List.all_cons, List.all_nil, Bool.and_true,
              Bool.and_eq_true, decide_eq_true_eq]; omega
          · by_cases h3 : idx < n + 2 * (m' + 1)
            · rw [hga.2.2.1 (by omega) h3]
              simp only [ACC0GateOp.valid, List.all_cons, List.all_nil, Bool.and_true,
                Bool.and_eq_true, decide_eq_true_eq]; omega
            · by_cases h4 : idx = n + 2 * (m' + 1)
              · rw [hga.2.2.2.1 h4]
                simp only [ACC0GateOp.valid, List.all_eq_true, List.mem_map, List.mem_range,
                  decide_eq_true_eq]
                rintro _ ⟨i, hi, rfl⟩; omega
              · by_cases h5 : idx = n + 2 * (m' + 1) + 1
                · rw [hga.2.2.2.2.1 h5]
                  simp only [ACC0GateOp.valid, List.all_eq_true, List.mem_map, List.mem_range,
                    decide_eq_true_eq]
                  rintro _ ⟨j, hj, rfl⟩; omega
                · have hieq : idx = n + 2 * (m' + 1) + 2 := by rw [hglen] at hidx; omega
                  rw [hga.2.2.2.2.2 hieq]
                  simp only [ACC0GateOp.valid, List.all_cons, List.all_nil, Bool.and_true,
                    Bool.and_eq_true, decide_eq_true_eq]; omega

/-- **Unconditional `pairSplit ∈ WLAC⁰_3` (`pairSplit_in_wlac0_depth3`):**
`pairSplit` is computed by a pure `AC⁰` circuit of depth `≤ 3` with `≤ 4 * (n + 1)` wires. -/
theorem pairSplit_in_wlac0_depth3 : InWLAC0AtDepth 3 pairSplit := by
  refine ⟨4, pairSplit_circuit, pairSplit_circuit_wf, pairSplit_circuit_varCount,
    fun n => ?_, fun n => ?_, fun n => ?_, fun n x hx => ?_⟩
  · cases hm : n / 4 with
    | zero =>
        dsimp only [pairSplit_circuit]; rw [hm]
        simp [ACC0Circuit.depth, acc0Depths, acc0GateDepth]
    | succ m' =>
        let m := m' + 1
        have hmn : 4 * m ≤ n := by have h1 := Nat.mul_div_le n 4; rw [hm] at h1; dsimp only [m]; omega
        let gs := (pairSplit_circuit n).gates
        have hglen : gs.length = n + 2 * m + 3 := pairSplit_gates_len hm
        have hd0 : ∀ k, k < n → (acc0Depths gs).getD k 0 ≤ 0 := fun k hk => by
          have hkg : k < gs.length := by rw [hglen]; omega
          rw [acc0Depths_at_idx gs k hkg, (pairSplit_gate_at hm hkg).1 hk]; rfl
        have hd1 : ∀ k, k < n + 2 * m → (acc0Depths gs).getD k 0 ≤ 1 := fun k hk => by
          by_cases hkn : k < n
          · exact le_trans (hd0 k hkn) (by omega)
          · have hkg : k < gs.length := by rw [hglen]; omega
            have hga := pairSplit_gate_at hm hkg
            rw [acc0Depths_at_idx gs k hkg]
            by_cases hkm : k < n + m
            · rw [hga.2.1 (by omega) hkm, acc0GateDepth]
              have hf := kpt_foldl_max_getD_le 0 [2 * (k - n), 2 * (k - n) + 1]
                ((acc0Depths gs).take k) fun s hs => by
                  rw [List.mem_cons, List.mem_singleton] at hs
                  have hsn : s < n := by rcases hs with rfl | rfl <;> omega
                  rw [acc0Depths_getD_take_lt gs k s (by omega) (by rw [hglen]; omega)]
                  exact hd0 s hsn
              exact Nat.add_le_add_left hf 1
            · rw [hga.2.2.1 (by omega) hk, acc0GateDepth]
              have hf := kpt_foldl_max_getD_le 0
                [2 * (m' + 1) + 2 * (k - (n + (m' + 1))), 2 * (m' + 1) + 2 * (k - (n + (m' + 1))) + 1]
                ((acc0Depths gs).take k) fun s hs => by
                  rw [List.mem_cons, List.mem_singleton] at hs
                  have hsn : s < n := by rcases hs with rfl | rfl <;> omega
                  rw [acc0Depths_getD_take_lt gs k s (by omega) (by rw [hglen]; omega)]
                  exact hd0 s hsn
              exact Nat.add_le_add_left hf 1
        have hd2_ox : (acc0Depths gs).getD (n + 2 * m) 0 ≤ 2 := by
          have hkg : n + 2 * m < gs.length := by rw [hglen]; omega
          rw [acc0Depths_at_idx gs (n + 2 * m) hkg, (pairSplit_gate_at hm hkg).2.2.2.1 rfl, acc0GateDepth]
          dsimp only [m]
          have hf := kpt_foldl_max_getD_le 1 ((List.range (m' + 1)).map (n + ·))
            ((acc0Depths gs).take (n + 2 * (m' + 1))) fun s hs => by
              obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs; rw [List.mem_range] at hi
              rw [acc0Depths_getD_take_lt gs (n + 2 * (m' + 1)) (n + i) (by omega) (by rw [hglen]; omega)]
              exact hd1 _ (by omega)
          exact Nat.add_le_add_left hf 1
        have hd2_oy : (acc0Depths gs).getD (n + 2 * m + 1) 0 ≤ 2 := by
          have hkg : n + 2 * m + 1 < gs.length := by rw [hglen]; omega
          rw [acc0Depths_at_idx gs (n + 2 * m + 1) hkg,
            (pairSplit_gate_at hm hkg).2.2.2.2.1 rfl, acc0GateDepth]
          dsimp only [m]
          have hf := kpt_foldl_max_getD_le 1 ((List.range (m' + 1)).map (n + (m' + 1) + ·))
            ((acc0Depths gs).take (n + 2 * (m' + 1) + 1)) fun s hs => by
              obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hs; rw [List.mem_range] at hj
              rw [acc0Depths_getD_take_lt gs (n + 2 * (m' + 1) + 1) (n + (m' + 1) + j)
                (by omega) (by rw [hglen]; omega)]
              exact hd1 _ (by omega)
          exact Nat.add_le_add_left hf 1
        change (acc0Depths gs).foldl max 0 ≤ 3; apply acc0Depths_foldl_max_le (Nat.zero_le 3)
        intro d hd; obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hd
        have hk' : k < gs.length := by rw [← acc0Depths_len_eq gs]; exact hk
        have hk_le : (acc0Depths gs).getD k 0 ≤ 3 := by
          rw [hglen] at hk'
          by_cases h1 : k < n + 2 * m
          · exact le_trans (hd1 k h1) (by omega)
          · by_cases h2 : k = n + 2 * m
            · subst h2; exact le_trans hd2_ox (by omega)
            · by_cases h3 : k = n + 2 * m + 1
              · subst h3; exact le_trans hd2_oy (by omega)
              · have hkg : n + 2 * m + 2 < gs.length := by rw [hglen]; omega
                rw [show k = n + 2 * m + 2 from by omega, acc0Depths_at_idx gs _ hkg,
                  (pairSplit_gate_at hm hkg).2.2.2.2.2 rfl, acc0GateDepth]; dsimp only [m]
                exact Nat.add_le_add_left (kpt_foldl_max_getD_le 2 _ _ fun s hs => by
                  rw [List.mem_cons, List.mem_singleton] at hs; rcases hs with rfl | rfl
                  · rw [acc0Depths_getD_take_lt gs _ _ (by omega) (by rw [hglen]; omega)]; exact hd2_ox
                  · rw [acc0Depths_getD_take_lt gs _ _ (by omega) (by rw [hglen]; omega)]; exact hd2_oy) 1
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at hk_le
        rw [← hget]; exact hk_le
  · cases hm : n / 4 with
    | zero =>
        dsimp only [acc0WireCount, pairSplit_circuit]; rw [hm]
        simp [acc0GateListWires, acc0GateFanIn]; omega
    | succ m' =>
        let m := m' + 1
        have hmn : 4 * m ≤ n := by have h1 := Nat.mul_div_le n 4; rw [hm] at h1; dsimp only [m]; omega
        dsimp only [acc0WireCount, pairSplit_circuit]; rw [hm]
        rw [acc0GateListWires_append, acc0GateListWires_append, acc0GateListWires_append,
          acc0GateListWires_map_eq _ 1 (fun _ => rfl),
          acc0GateListWires_map_eq _ 3 (fun _ => by simp [acc0GateFanIn]),
          acc0GateListWires_map_eq _ 3 (fun _ => by simp [acc0GateFanIn]),
          List.length_range, List.length_range]
        have hw4 : acc0GateListWires [ACC0GateOp.orGate ((List.range m).map (n + ·)),
            ACC0GateOp.orGate ((List.range m).map (n + m + ·)),
            ACC0GateOp.andGate [n + 2 * m, n + 2 * m + 1]] = 2 * m + 5 := by
          simp [acc0GateListWires, acc0GateFanIn]; omega
        rw [hw4]; omega
  · intro g hg
    cases hm : n / 4 with
    | zero => dsimp only [pairSplit_circuit] at hg; rw [hm] at hg; simp at hg; subst hg; rfl
    | succ m' =>
        dsimp only [pairSplit_circuit] at hg; rw [hm] at hg
        simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with (((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | rfl | rfl | rfl) <;> rfl
  · have hlenx : x.length = n := (mem_wordsOfLen_iff n x).mp hx
    cases hm : n / 4 with
    | zero =>
        dsimp only [ACC0Circuit.eval, pairSplit_circuit, pairSplit]
        rw [hm, hlenx, hm]; rfl
    | succ m' =>
        let m := m' + 1
        have hmn : 4 * m ≤ n := by have h1 := Nat.mul_div_le n 4; rw [hm] at h1; dsimp only [m]; omega
        have hwfC := pairSplit_circuit_wf n
        dsimp only [ACC0Circuit.WellFormed] at hwfC
        rw [pairSplit_circuit_varCount] at hwfC
        let vals := acc0EvalGates 2 x (pairSplit_circuit n).gates []
        have hglen : (pairSplit_circuit n).gates.length = n + 2 * m + 3 := pairSplit_gates_len hm
        have hfix : ∀ idx (hidx : idx < (pairSplit_circuit n).gates.length),
            lookup vals idx = ((pairSplit_circuit n).gates[idx]'hidx).eval 2 x vals :=
          fun idx hidx => acc0EvalGates_fixedpoint 2 n x _ hwfC.2 idx hidx
        have hvin : ∀ k (hk : k < n), lookup vals k = lookup x k := fun k hk => by
          have hidx : k < (pairSplit_circuit n).gates.length := by rw [hglen]; omega
          rw [hfix k hidx, (pairSplit_gate_at hm hidx).1 hk]; rfl
        have hvxp : ∀ i < m, lookup vals (n + i) = (lookup x (2 * i) && lookup x (2 * i + 1)) := fun i hi => by
          have hidx : n + i < (pairSplit_circuit n).gates.length := by rw [hglen]; omega
          rw [hfix _ hidx, (pairSplit_gate_at hm hidx).2.1 (by omega) (by omega), show n + i - n = i from by omega]
          simp [ACC0GateOp.eval, hvin (2 * i) (by omega), hvin (2 * i + 1) (by omega)]
        have hvyp : ∀ j < m,
            lookup vals (n + m + j) = (lookup x (2 * m + 2 * j) && lookup x (2 * m + 2 * j + 1)) := fun j hj => by
          have hidx : n + m + j < (pairSplit_circuit n).gates.length := by rw [hglen]; omega
          rw [hfix _ hidx, (pairSplit_gate_at hm hidx).2.2.1 (by omega) (by omega),
            show n + m + j - (n + m) = j from by omega]; dsimp only [m]
          simp [ACC0GateOp.eval, hvin (2 * (m' + 1) + 2 * j) (by omega), hvin (2 * (m' + 1) + 2 * j + 1) (by omega)]
        have hvox : lookup vals (n + 2 * m) =
            (List.range m).any (fun i => x.getD (2 * i) false && x.getD (2 * i + 1) false) := by
          have hidx : n + 2 * m < (pairSplit_circuit n).gates.length := by rw [hglen]; omega
          rw [hfix (n + 2 * m) hidx, (pairSplit_gate_at hm hidx).2.2.2.1 rfl, Bool.eq_iff_iff]
          simp only [ACC0GateOp.eval, List.any_eq_true, List.mem_map, List.mem_range]
          constructor
          · rintro ⟨_, ⟨i, hi, rfl⟩, hbs⟩; refine ⟨i, hi, ?_⟩; rwa [hvxp i hi] at hbs
          · rintro ⟨i, hi, hbs⟩; refine ⟨n + i, ⟨i, hi, rfl⟩, ?_⟩; rwa [hvxp i hi]
        have hvoy : lookup vals (n + 2 * m + 1) =
            (List.range m).any (fun j => x.getD (2 * m + 2 * j) false && x.getD (2 * m + 2 * j + 1) false) := by
          have hidx : n + 2 * m + 1 < (pairSplit_circuit n).gates.length := by rw [hglen]; omega
          rw [hfix (n + 2 * m + 1) hidx, (pairSplit_gate_at hm hidx).2.2.2.2.1 rfl, Bool.eq_iff_iff]
          simp only [ACC0GateOp.eval, List.any_eq_true, List.mem_map, List.mem_range]
          constructor
          · rintro ⟨_, ⟨j, hj, rfl⟩, hbs⟩; refine ⟨j, hj, ?_⟩; rwa [hvyp j hj] at hbs
          · rintro ⟨j, hj, hbs⟩; refine ⟨n + m + j, ⟨j, hj, rfl⟩, ?_⟩; rwa [hvyp j hj]
        have hidx_top : n + 2 * m + 2 < (pairSplit_circuit n).gates.length := by rw [hglen]; omega
        have htop_eval : lookup vals (n + 2 * m + 2) = pairSplit x := by
          rw [hfix (n + 2 * m + 2) hidx_top, (pairSplit_gate_at hm hidx_top).2.2.2.2.2 rfl]
          dsimp only [ACC0GateOp.eval, pairSplit]
          dsimp only [m] at hvox hvoy
          simp only [hlenx, hm, List.all_cons, List.all_nil, Bool.and_true, hvox, hvoy]
        change lookup vals (pairSplit_circuit n).output = pairSplit x
        have hout_eq : (pairSplit_circuit n).output = n + 2 * m + 2 := by
          dsimp only [pairSplit_circuit, m]; rw [hm]
        rw [hout_eq]; exact htop_eval

/-- Ordered-pair monoid language `u2Word`: `true` iff `∃ i ≤ j < x.length / 2` with
`x[2*i] = true` and `x[2*j + 1] = true`. -/
def u2Word (x : Word) : Bool :=
  (List.range (x.length / 2)).any fun i =>
    (List.range (x.length / 2)).any fun j =>
      decide (i ≤ j) && x.getD (2 * i) false && x.getD (2 * j + 1) false

/-- Height-`≤ 3` Dyck-1 language `d1_3_word` over `{false = a, true = b}` (state `some h` tracks
surplus `h ∈ {0, 1, 2, 3}`, `none` rejects overflow/underflow). -/
def d1_3_word (x : Word) : Bool :=
  let step : Option (Fin 4) → Bool → Option (Fin 4)
    | none, _ => none
    | some 0, false => some 1
    | some 1, false => some 2
    | some 2, false => some 3
    | some 3, false => none
    | some 0, true => none
    | some 1, true => some 0
    | some 2, true => some 1
    | some 3, true => some 2
  x.foldl step (some 0) == some 0

/-- Height-`≤ 3` asymmetric counter language `r1_3_word` over `{false = a, true = b}`
(`a: +1`, `b: -2` inside `{0, 1, 2, 3}`, accepting at `0`): period `3` inside `S(μ)` separates
stable-semigroup `QLDA` (`∈ QLDA`) from both `DA` and the faulty monoid-idempotent variant. -/
def r1_3_word (x : Word) : Bool :=
  let step : Option (Fin 4) → Bool → Option (Fin 4)
    | none, _ => none
    | some 0, false => some 1
    | some 1, false => some 2
    | some 2, false => some 3
    | some 3, false => none
    | some 0, true => none
    | some 1, true => none
    | some 2, true => some 0
    | some 3, true => some 1
  x.foldl step (some 0) == some 0

/-- 2-bit block encoding of the neutral-letter Brandt word problem `kB2Word`
(`00 ↦ c` neutral, `01 ↦ a`, `10 ↦ b`, `11 ↦ sink`), recognizing `(c* a c* b c*)*`. -/
def kB2Word (x : Word) : Bool :=
  let rec go : Option Bool → Word → Bool
    | none, _ => false
    | some st, [] => !st
    | some _, [_] => false
    | some st, b₀ :: b₁ :: rest =>
        let nxt := match (b₀, b₁), st with
          | (false, false), _ => some st
          | (false, true), false => some true
          | (true, false), true => some false
          | _, _ => none
        go nxt rest
  go (some false) x

/-- Every pure `AC⁰` circuit family with `O(n · (λ₁(n) + 3))` wires belongs to `InPureAC0`. -/
theorem inPureAC0_of_ac0DepthWireBound_log {d A : Nat} {L : Word → Bool}
    (h : AC0DepthWireBound d (fun n => A * (n + 1) * (lambdaInv 1 n + 3)) L) :
    InPureAC0 L := by
  rcases h with ⟨C, hwf, hvc, hdep, hwc, hpure, hev⟩
  refine ⟨d, 4 * A, 2, C, hwf, hvc, hdep, fun n => ?_, fun _ => hpure, hev⟩
  have hlam : lambdaInv 1 n ≤ n := (lambdaInv_spec 1 n).2.1
  have h1 : (n + 1) * (lambdaInv 1 n + 3) ≤ 4 * (n + 2) ^ 2 := by
    have h2 : lambdaInv 1 n + 3 ≤ 4 * (n + 2) := by omega
    calc (n + 1) * (lambdaInv 1 n + 3) ≤ (n + 2) * (4 * (n + 2)) := Nat.mul_le_mul (by omega) h2
      _ = 4 * (n + 2) ^ 2 := by ring
  exact le_trans (gates_length_le_acc0WireCount (C n))
    (le_trans (hwc n) (by
      calc A * (n + 1) * (lambdaInv 1 n + 3) = A * ((n + 1) * (lambdaInv 1 n + 3)) := Nat.mul_assoc _ _ _
        _ ≤ A * (4 * (n + 2) ^ 2) := Nat.mul_le_mul_left A h1
        _ = 4 * A * (n + 2) ^ 2 := by ring))

/-- Input index remapper for `ACC0GateOp`. -/
private def remapInputOp (f : Nat → Nat) : ACC0GateOp → ACC0GateOp
  | .input v => .input (f v)
  | g => g

private theorem remapInputOp_pure (f : Nat → Nat) (g : ACC0GateOp) :
    acc0GateIsPure (remapInputOp f g) = acc0GateIsPure g := by cases g <;> rfl

private theorem remapInputOp_wires (f : Nat → Nat) (gs : List ACC0GateOp) :
    acc0GateListWires (gs.map (remapInputOp f)) = acc0GateListWires gs := by
  suffices h : ∀ (gs : List ACC0GateOp) (init : Nat),
      (gs.map (remapInputOp f)).foldl (fun acc g => acc + 1 + acc0GateFanIn g) init =
        gs.foldl (fun acc g => acc + 1 + acc0GateFanIn g) init by
    simpa [acc0GateListWires] using h gs 0
  intro gs; induction gs with
  | nil => intro _; rfl
  | cons g gs ih =>
      intro init; simp only [List.map_cons, List.foldl_cons]
      have hfi : acc0GateFanIn (remapInputOp f g) = acc0GateFanIn g := by cases g <;> rfl
      rw [hfi]; exact ih _

private theorem acc0Depths_append_fold (gs₁ gs₂ : List ACC0GateOp) :
    acc0Depths (gs₁ ++ gs₂) = gs₂.foldl (fun ds g => ds ++ [acc0GateDepth ds g]) (acc0Depths gs₁) :=
  List.foldl_append

private theorem acc0Depths_fold_map_remap (f : Nat → Nat) (gs : List ACC0GateOp) (ds : List Nat) :
    (gs.map (remapInputOp f)).foldl (fun d g => d ++ [acc0GateDepth d g]) ds =
      gs.foldl (fun d g => d ++ [acc0GateDepth d g]) ds := by
  induction gs generalizing ds with
  | nil => rfl
  | cons g gs ih =>
      simp only [List.map_cons, List.foldl_cons]
      have hd : acc0GateDepth ds (remapInputOp f g) = acc0GateDepth ds g := by cases g <;> rfl
      rw [hd]; exact ih _

private theorem acc0EvalGates_map_remap {m : Nat} {x y : Word} {f : Nat → Nat}
    (gs : List ACC0GateOp)
    (hf : ∀ g ∈ gs, ∀ v, g = ACC0GateOp.input v → lookup x (f v) = lookup y v)
    (prev : List Bool) :
    acc0EvalGates m x (gs.map (remapInputOp f)) prev = acc0EvalGates m y gs prev := by
  induction gs generalizing prev with
  | nil => rfl
  | cons g gs ih =>
      simp only [acc0EvalGates, List.map_cons, List.foldl_cons] at ih ⊢
      have hev : (remapInputOp f g).eval m x prev = g.eval m y prev := by
        cases g with
        | input v => exact hf (.input v) List.mem_cons_self v rfl
        | const _ | neg _ | andGate _ | orGate _ | modGate _ => rfl
      rw [hev]
      exact ih (fun g' hg' => hf g' (List.mem_cons_of_mem _ hg')) _

private theorem acc0EvalGates_append_lookup_lt (m : Nat) (x : Word)
    (gs₂ : List ACC0GateOp) : ∀ (prev : List Bool) (k : Nat), k < prev.length →
      lookup (acc0EvalGates m x gs₂ prev) k = lookup prev k := by
  induction gs₂ with
  | nil => intro _ _ _; rfl
  | cons g gs₂ ih =>
      intro prev k hk
      rw [acc0EvalGates, List.foldl_cons]
      have hlen : k < (prev ++ [g.eval m x prev]).length := by simp; omega
      have hsub := ih (prev ++ [g.eval m x prev]) k hlen
      rw [acc0EvalGates] at hsub; rw [hsub]
      dsimp only [lookup]
      rw [List.getElem?_append_left hk]

private theorem acc0Depths_append_getD_lt (gs₂ : List ACC0GateOp) :
    ∀ (ds : List Nat) (k : Nat), k < ds.length →
      (gs₂.foldl (fun d g => d ++ [acc0GateDepth d g]) ds).getD k 0 = ds.getD k 0 := by
  induction gs₂ with
  | nil => intro _ _ _; rfl
  | cons g gs₂ ih =>
      intro ds k hk
      rw [List.foldl_cons]
      have hlen : k < (ds ++ [acc0GateDepth ds g]).length := by simp; omega
      rw [ih (ds ++ [acc0GateDepth ds g]) k hlen]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

/-- Explicit depth-4 `O(n log₂ n)`-wire pure `AC⁰` circuit computing `u2Word` via `cflDepth2PrefixOR`. -/
def u2Word_circuit_d4 (n : Nat) : ACC0Circuit 2 :=
  match n / 2 with
  | 0 => { varCount := n, gates := [.const false], output := 0 }
  | m' + 1 =>
      let m := m' + 1
      let pref := cflDepth2PrefixOR m
      let pLen := pref.gates.length
      let prefGates := pref.gates.map (remapInputOp (2 * ·))
      let oddGates := (List.range m).map fun j => ACC0GateOp.input (2 * j + 1)
      let pairAnds := (List.range m).map fun j =>
        ACC0GateOp.andGate [pref.outputs.getD j 0, pLen + j]
      let top := ACC0GateOp.orGate ((List.range m).map (pLen + m + ·))
      { varCount := n
        gates := prefGates ++ oddGates ++ pairAnds ++ [top]
        output := pLen + 2 * m }

private theorem u2Word_circuit_d4_varCount (n : Nat) : (u2Word_circuit_d4 n).varCount = n := by
  dsimp only [u2Word_circuit_d4]; cases n / 2 <;> rfl

private theorem le_foldl_max_of_mem {a : Nat} {ds : List Nat} (ha : a ∈ ds) :
    ∀ init : Nat, a ≤ ds.foldl max init := by
  induction ds with
  | nil => intro _; nomatch ha
  | cons d ds ih =>
      intro init; rw [List.foldl_cons]
      rcases List.mem_cons.mp ha with rfl | hmem
      · exact le_trans (Nat.le_max_right init a) (le_foldl_max_zero_or_init _ _)
      · exact ih hmem _
where
  le_foldl_max_zero_or_init : ∀ (xs : List Nat) (init : Nat), init ≤ xs.foldl max init
    | [], init => Nat.le_refl _
    | x :: xs, init => by
        rw [List.foldl_cons]
        exact le_trans (Nat.le_max_left init x) (le_foldl_max_zero_or_init xs _)

private theorem acc0Depths_prefix_getD_lt (gs₁ gs₂ : List ACC0GateOp) (k : Nat) (hk : k < gs₁.length) :
    (acc0Depths (gs₁ ++ gs₂)).getD k 0 = (acc0Depths gs₁).getD k 0 := by
  rw [acc0Depths_append_fold]
  exact acc0Depths_append_getD_lt gs₂ (acc0Depths gs₁) k (by rw [acc0Depths_len_eq]; exact hk)

private theorem u2Word_d4_gates_len {n m' : Nat} (hm : n / 2 = m' + 1) :
    (u2Word_circuit_d4 n).gates.length =
      (cflDepth2PrefixOR (m' + 1)).gates.length + 2 * (m' + 1) + 1 := by
  dsimp only [u2Word_circuit_d4]; rw [hm]
  simp only [List.length_append, List.length_map, List.length_range, List.length_singleton]; omega

private theorem u2Word_d4_gate_at {n m' idx : Nat} (hm : n / 2 = m' + 1) :
    ∀ hidx : idx < (u2Word_circuit_d4 n).gates.length,
    let pref := cflDepth2PrefixOR (m' + 1)
    let pLen := pref.gates.length
    (∀ hi : idx < pLen,
      (u2Word_circuit_d4 n).gates[idx]'hidx = remapInputOp (2 * ·) (pref.gates[idx]'hi)) ∧
    (pLen ≤ idx → idx < pLen + (m' + 1) →
      (u2Word_circuit_d4 n).gates[idx]'hidx = ACC0GateOp.input (2 * (idx - pLen) + 1)) ∧
    (pLen + (m' + 1) ≤ idx → idx < pLen + 2 * (m' + 1) →
      (u2Word_circuit_d4 n).gates[idx]'hidx =
        ACC0GateOp.andGate [pref.outputs.getD (idx - (pLen + (m' + 1))) 0,
          pLen + (idx - (pLen + (m' + 1)))]) ∧
    (idx = pLen + 2 * (m' + 1) →
      (u2Word_circuit_d4 n).gates[idx]'hidx =
        ACC0GateOp.orGate ((List.range (m' + 1)).map (pLen + (m' + 1) + ·))) := by
  dsimp only [u2Word_circuit_d4]; rw [hm]; intro hidx
  refine ⟨fun hi => ?_, fun h1 h2 => ?_, fun h2 h3 => ?_, fun h3 => ?_⟩
  · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
      List.getElem_append_left (by simp; exact hi), List.getElem_map]
  · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
      List.getElem_append_right (by simp; exact h1)]
    have hsub : idx - ((cflDepth2PrefixOR (m' + 1)).gates.map (remapInputOp (2 * ·))).length =
        idx - (cflDepth2PrefixOR (m' + 1)).gates.length := by simp
    simp only [hsub, List.getElem_map, List.getElem_range]
  · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
    have hsub : idx - (((cflDepth2PrefixOR (m' + 1)).gates.map (remapInputOp (2 * ·))) ++
        (List.range (m' + 1)).map fun j => ACC0GateOp.input (2 * j + 1)).length =
        idx - ((cflDepth2PrefixOR (m' + 1)).gates.length + (m' + 1)) := by
      simp only [List.length_append, List.length_map, List.length_range]
    simp only [hsub, List.getElem_map, List.getElem_range]
  · rw [List.getElem_append_right (by simp; omega)]
    have hsub : idx - ((((cflDepth2PrefixOR (m' + 1)).gates.map (remapInputOp (2 * ·))) ++
        (List.range (m' + 1)).map fun j => ACC0GateOp.input (2 * j + 1)) ++
        (List.range (m' + 1)).map fun j =>
          ACC0GateOp.andGate [(cflDepth2PrefixOR (m' + 1)).outputs.getD j 0,
            (cflDepth2PrefixOR (m' + 1)).gates.length + j]).length = 0 := by simp; omega
    simp only [hsub, List.getElem_cons_zero]

private theorem u2Word_circuit_d4_wf (n : Nat) : (u2Word_circuit_d4 n).WellFormed := by
  cases hm : n / 2 with
  | zero => dsimp only [u2Word_circuit_d4]; rw [hm]; simp [ACC0Circuit.WellFormed, ACC0GateOp.valid]
  | succ m' =>
      have hmn : 2 * (m' + 1) ≤ n := by have h1 := Nat.mul_div_le n 2; rw [hm] at h1; omega
      obtain ⟨⟨hwf_out, hwf_gs⟩, hvc_p, hout_len, _, _, _, _⟩ := cflDepth2PrefixOR_spec (m' + 1)
      have hglen := u2Word_d4_gates_len hm
      refine ⟨?_, fun ⟨idx, hidx⟩ => ?_⟩
      · have hout : (u2Word_circuit_d4 n).output =
            (cflDepth2PrefixOR (m' + 1)).gates.length + 2 * (m' + 1) := by
          dsimp only [u2Word_circuit_d4]; rw [hm]
        rw [hout, hglen]; omega
      · change ((u2Word_circuit_d4 n).gates[idx]'hidx).valid (u2Word_circuit_d4 n).varCount idx = true
        rw [u2Word_circuit_d4_varCount]; have hga := u2Word_d4_gate_at hm hidx
        by_cases h1 : idx < (cflDepth2PrefixOR (m' + 1)).gates.length
        · rw [hga.1 h1]; have hvi := hwf_gs ⟨idx, h1⟩; rw [hvc_p] at hvi
          cases hgi : (cflDepth2PrefixOR (m' + 1)).gates[idx]'h1 with
          | input v =>
              rw [hgi] at hvi; simp only [ACC0GateOp.valid, decide_eq_true_eq] at hvi
              simp only [remapInputOp, ACC0GateOp.valid, decide_eq_true_eq]; omega
          | const _ | neg _ | andGate _ | orGate _ | modGate _ => rw [hgi] at hvi; exact hvi
        · by_cases h2 : idx < (cflDepth2PrefixOR (m' + 1)).gates.length + (m' + 1)
          · rw [hga.2.1 (by omega) h2]; simp only [ACC0GateOp.valid, decide_eq_true_eq]; omega
          · by_cases h3 : idx < (cflDepth2PrefixOR (m' + 1)).gates.length + 2 * (m' + 1)
            · rw [hga.2.2.1 (by omega) h3]
              simp only [ACC0GateOp.valid, List.all_cons, List.all_nil, Bool.and_true,
                Bool.and_eq_true, decide_eq_true_eq]
              have hj_lt : idx - ((cflDepth2PrefixOR (m' + 1)).gates.length + (m' + 1)) <
                  (cflDepth2PrefixOR (m' + 1)).outputs.length := by rw [hout_len]; omega
              have ho_lt := hwf_out ((cflDepth2PrefixOR (m' + 1)).outputs.getD
                  (idx - ((cflDepth2PrefixOR (m' + 1)).gates.length + (m' + 1))) 0) (by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt, Option.getD_some]
                exact List.getElem_mem hj_lt)
              exact ⟨lt_of_lt_of_le ho_lt (by omega), by omega⟩
            · rw [hga.2.2.2 (by rw [hglen] at hidx; omega)]
              simp only [ACC0GateOp.valid, List.all_eq_true, List.mem_map, List.mem_range, decide_eq_true_eq]
              rintro _ ⟨j, hj, rfl⟩; omega

/-- **Depth-4 `O(n log₂ n)`-Wire `AC⁰` Upper Bound (`u2Word_in_ac0_depth4_log`):**
`u2Word` is computed at depth `≤ 4` with `≤ 8 * (n + 1) * (lambdaInv 1 n + 3)` wires (`O(n log₂ n)`). -/
theorem u2Word_in_ac0_depth4_log :
    AC0DepthWireBound 4 (fun n => 8 * (n + 1) * (lambdaInv 1 n + 3)) u2Word := by
  refine ⟨u2Word_circuit_d4, u2Word_circuit_d4_wf, u2Word_circuit_d4_varCount, fun n => ?_,
    fun n => ?_, fun n g hg => ?_, fun n x hx => ?_⟩
  · cases hm : n / 2 with
    | zero => dsimp only [u2Word_circuit_d4]; rw [hm]; simp [ACC0Circuit.depth, acc0Depths, acc0GateDepth]
    | succ m' =>
        obtain ⟨⟨hwf_out, _⟩, _, hout_len, hdep_p, _, _, _⟩ := cflDepth2PrefixOR_spec (m' + 1)
        have hglen := u2Word_d4_gates_len hm
        have hd_p : ∀ k, k < (cflDepth2PrefixOR (m' + 1)).gates.length →
            (acc0Depths (u2Word_circuit_d4 n).gates).getD k 0 ≤ 2 := fun k hk => by
          have hgs_eq : (u2Word_circuit_d4 n).gates =
              (cflDepth2PrefixOR (m' + 1)).gates.map (remapInputOp (2 * ·)) ++
              (((List.range (m' + 1)).map fun j => ACC0GateOp.input (2 * j + 1)) ++
              ((List.range (m' + 1)).map fun j =>
                ACC0GateOp.andGate [(cflDepth2PrefixOR (m' + 1)).outputs.getD j 0,
                  (cflDepth2PrefixOR (m' + 1)).gates.length + j]) ++
              [ACC0GateOp.orGate ((List.range (m' + 1)).map
                ((cflDepth2PrefixOR (m' + 1)).gates.length + (m' + 1) + ·))]) := by
            dsimp only [u2Word_circuit_d4]; rw [hm]; dsimp only; simp only [List.append_assoc]
          rw [hgs_eq, acc0Depths_prefix_getD_lt _ _ k (by simp [hk])]
          dsimp only [acc0Depths]
          rw [acc0Depths_fold_map_remap (2 * ·) (cflDepth2PrefixOR (m' + 1)).gates []]
          have hk' : k < (acc0Depths (cflDepth2PrefixOR (m' + 1)).gates).length := by
            rw [acc0Depths_len_eq]; exact hk
          let ds := acc0Depths (cflDepth2PrefixOR (m' + 1)).gates
          have hmem : ds[k]'hk' ∈ ds := List.getElem_mem hk'
          change ds.getD k 0 ≤ 2
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]
          exact le_trans (le_foldl_max_of_mem hmem 0) hdep_p
        have hd_o : ∀ k, (cflDepth2PrefixOR (m' + 1)).gates.length ≤ k →
            k < (cflDepth2PrefixOR (m' + 1)).gates.length + (m' + 1) →
            (acc0Depths (u2Word_circuit_d4 n).gates).getD k 0 ≤ 0 := fun k hk1 hk2 => by
          have hgk' : k < (u2Word_circuit_d4 n).gates.length := by rw [hglen]; omega
          rw [acc0Depths_at_idx _ k hgk', (u2Word_d4_gate_at hm hgk').2.1 hk1 hk2]; rfl
        have hd_pa : ∀ k, (cflDepth2PrefixOR (m' + 1)).gates.length + (m' + 1) ≤ k →
            k < (cflDepth2PrefixOR (m' + 1)).gates.length + 2 * (m' + 1) →
            (acc0Depths (u2Word_circuit_d4 n).gates).getD k 0 ≤ 3 := fun k hk1 hk2 => by
          have hgk' : k < (u2Word_circuit_d4 n).gates.length := by rw [hglen]; omega
          have hj_lt : k - ((cflDepth2PrefixOR (m' + 1)).gates.length + (m' + 1)) <
              (cflDepth2PrefixOR (m' + 1)).outputs.length := by rw [hout_len]; omega
          have ho_lt := hwf_out ((cflDepth2PrefixOR (m' + 1)).outputs.getD
              (k - ((cflDepth2PrefixOR (m' + 1)).gates.length + (m' + 1))) 0) (by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt, Option.getD_some]
            exact List.getElem_mem hj_lt)
          rw [acc0Depths_at_idx _ k hgk', (u2Word_d4_gate_at hm hgk').2.2.1 hk1 hk2, acc0GateDepth]
          refine Nat.add_le_add_left (kpt_foldl_max_getD_le 2 _ _ fun s hs => ?_) 1
          rw [List.mem_cons, List.mem_singleton] at hs
          rcases hs with rfl | rfl
          · rw [acc0Depths_getD_take_lt _ k _ (by omega) (by rw [hglen]; omega)]
            exact hd_p _ ho_lt
          · rw [acc0Depths_getD_take_lt _ k _ (by omega) (by rw [hglen]; omega)]
            exact le_trans (hd_o _ (by omega) (by omega)) (by omega)
        change (acc0Depths (u2Word_circuit_d4 n).gates).foldl max 0 ≤ 4
        apply acc0Depths_foldl_max_le (Nat.zero_le 4)
        intro d hd; obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hd
        have hk' : k < (u2Word_circuit_d4 n).gates.length := by rw [← acc0Depths_len_eq]; exact hk
        have hle : (acc0Depths (u2Word_circuit_d4 n).gates).getD k 0 ≤ 4 := by
          rw [hglen] at hk'
          by_cases h1 : k < (cflDepth2PrefixOR (m' + 1)).gates.length
          · exact le_trans (hd_p k h1) (by omega)
          · by_cases h2 : k < (cflDepth2PrefixOR (m' + 1)).gates.length + (m' + 1)
            · exact le_trans (hd_o k (by omega) h2) (by omega)
            · by_cases h3 : k < (cflDepth2PrefixOR (m' + 1)).gates.length + 2 * (m' + 1)
              · exact le_trans (hd_pa k (by omega) h3) (by omega)
              · have hgk' : k < (u2Word_circuit_d4 n).gates.length := by rw [hglen]; omega
                rw [acc0Depths_at_idx _ k hgk', (u2Word_d4_gate_at hm hgk').2.2.2 (by omega), acc0GateDepth]
                refine Nat.add_le_add_left (kpt_foldl_max_getD_le 3 _ _ fun s hs => ?_) 1
                obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hs; rw [List.mem_range] at hj
                rw [acc0Depths_getD_take_lt _ k _ (by omega) (by rw [hglen]; omega)]
                exact hd_pa _ (by omega) (by omega)
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at hle
        rw [← hget]; exact hle
  · cases hm : n / 2 with
    | zero =>
        dsimp only [u2Word_circuit_d4, acc0WireCount]; rw [hm]
        simp only [acc0GateListWires, acc0GateFanIn, List.foldl_cons, List.foldl_nil, Nat.zero_add,
          Nat.add_zero]
        have hmul : 8 * 3 ≤ 8 * (n + 1) * (lambdaInv 1 n + 3) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 8 (Nat.succ_pos n)) (Nat.le_add_left 3 _)
        omega
    | succ m' =>
        have hmn : 2 * (m' + 1) ≤ n := by have h1 := Nat.mul_div_le n 2; rw [hm] at h1; omega
        obtain ⟨_, _, _, _, hwc_p, _, _⟩ := cflDepth2PrefixOR_spec (m' + 1)
        dsimp only [acc0WireCount, u2Word_circuit_d4]; rw [hm]
        rw [acc0GateListWires_append, acc0GateListWires_append, acc0GateListWires_append, remapInputOp_wires]
        rw [acc0GateListWires_map_eq _ 1 (fun _ => rfl), List.length_range,
          acc0GateListWires_map_eq _ 3 (fun _ => by simp [acc0GateFanIn]), List.length_range]
        have hw3 : acc0GateListWires [ACC0GateOp.orGate ((List.range (m' + 1)).map
            ((cflDepth2PrefixOR (m' + 1)).gates.length + (m' + 1) + ·))] = m' + 2 := by
          simp [acc0GateListWires, acc0GateFanIn]; omega
        change acc0MultiWireCount (cflDepth2PrefixOR (m' + 1)) + _ + _ + _ ≤ 8 * (n + 1) * (lambdaInv 1 n + 3)
        rw [hw3]
        have hlam : lambdaInv 1 (m' + 1) ≤ lambdaInv 1 n := lambdaInv_mono_n 1 (by omega)
        have hstep : 4 * ((m' + 1) + 1) * (lambdaInv 1 (m' + 1) + 3) ≤ 4 * (n + 1) * (lambdaInv 1 n + 3) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 4 (by omega)) (by omega)
        have htail : 1 * (m' + 1) + 3 * (m' + 1) + (m' + 2) ≤ 4 * (n + 1) * (lambdaInv 1 n + 3) :=
          le_trans (by omega) (Nat.mul_le_mul_left (4 * (n + 1)) (by omega : 3 ≤ lambdaInv 1 n + 3))
        have hdbl : 4 * (n + 1) * (lambdaInv 1 n + 3) + 4 * (n + 1) * (lambdaInv 1 n + 3) =
            8 * (n + 1) * (lambdaInv 1 n + 3) := by
          rw [← Nat.add_mul]; congr 1; omega
        rw [← hdbl, show acc0MultiWireCount (cflDepth2PrefixOR (m' + 1)) +
            1 * (m' + 1) + 3 * (m' + 1) + (m' + 2) =
            acc0MultiWireCount (cflDepth2PrefixOR (m' + 1)) +
            (1 * (m' + 1) + 3 * (m' + 1) + (m' + 2)) from by omega]
        exact Nat.add_le_add (le_trans hwc_p hstep) htail
  · cases hm : n / 2 with
    | zero => dsimp only [u2Word_circuit_d4] at hg; rw [hm] at hg; simp at hg; subst hg; rfl
    | succ m' =>
        obtain ⟨_, _, _, _, _, hpur_p, _⟩ := cflDepth2PrefixOR_spec (m' + 1)
        dsimp only [u2Word_circuit_d4] at hg; rw [hm] at hg
        simp only [List.mem_append, List.mem_map, List.mem_singleton] at hg
        rcases hg with (((⟨g0, hg0, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | rfl)
        · rw [remapInputOp_pure]; exact hpur_p g0 hg0
        · rfl
        · rfl
        · rfl
  · have hlenx : x.length = n := (mem_wordsOfLen_iff n x).mp hx
    cases hm : n / 2 with
    | zero => dsimp only [ACC0Circuit.eval, u2Word_circuit_d4, u2Word]; rw [hm, hlenx, hm]; rfl
    | succ m' =>
        obtain ⟨⟨hwf_out, hwf_gs⟩, hvc_p, hout_len, _, _, _, hev_p⟩ := cflDepth2PrefixOR_spec (m' + 1)
        let prefGates := (cflDepth2PrefixOR (m' + 1)).gates.map (remapInputOp (2 * ·))
        let evenX : Word := (List.range (m' + 1)).map fun i => lookup x (2 * i)
        have heven_len : evenX.length = m' + 1 := by simp [evenX]
        have hpref_ev := hev_p evenX heven_len
        have hwfC := u2Word_circuit_d4_wf n
        dsimp only [ACC0Circuit.WellFormed] at hwfC; rw [u2Word_circuit_d4_varCount] at hwfC
        let vals := acc0EvalGates 2 x (u2Word_circuit_d4 n).gates []
        have hglen := u2Word_d4_gates_len hm
        have hfix : ∀ idx (hidx : idx < (u2Word_circuit_d4 n).gates.length),
            lookup vals idx = ((u2Word_circuit_d4 n).gates[idx]'hidx).eval 2 x vals :=
          fun idx hidx => acc0EvalGates_fixedpoint 2 n x _ hwfC.2 idx hidx
        have heval_pref : acc0EvalGates 2 x prefGates [] =
            acc0EvalGates 2 evenX (cflDepth2PrefixOR (m' + 1)).gates [] := by
          apply acc0EvalGates_map_remap; rintro g hg v rfl
          obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hg
          have hvi := hwf_gs ⟨i, hi⟩; rw [hget, ACC0GateOp.valid, hvc_p, decide_eq_true_eq] at hvi
          simp [evenX, lookup, List.getElem?_map, List.getElem?_range hvi]
        have hv_pref : ∀ k (hk : k < (cflDepth2PrefixOR (m' + 1)).gates.length),
            lookup vals k = lookup (acc0EvalGates 2 evenX (cflDepth2PrefixOR (m' + 1)).gates []) k := by
          intro k hk
          have hlen_ep : (acc0EvalGates 2 x prefGates []).length =
              (cflDepth2PrefixOR (m' + 1)).gates.length := by
            simpa [prefGates] using acc0EvalGates_len 2 x prefGates []
          have hgs_eq : (u2Word_circuit_d4 n).gates = prefGates ++
              (((List.range (m' + 1)).map fun j => ACC0GateOp.input (2 * j + 1)) ++
              ((List.range (m' + 1)).map fun j =>
                ACC0GateOp.andGate [(cflDepth2PrefixOR (m' + 1)).outputs.getD j 0,
                  (cflDepth2PrefixOR (m' + 1)).gates.length + j]) ++
              [ACC0GateOp.orGate ((List.range (m' + 1)).map
                ((cflDepth2PrefixOR (m' + 1)).gates.length + (m' + 1) + ·))]) := by
            dsimp only [u2Word_circuit_d4, prefGates]; rw [hm]; dsimp only; simp only [List.append_assoc]
          dsimp only [vals]; rw [hgs_eq, acc0EvalGates, List.foldl_append]
          change lookup (acc0EvalGates 2 x _ (acc0EvalGates 2 x prefGates [])) k = _
          rw [acc0EvalGates_append_lookup_lt 2 x _ _ k (by rw [hlen_ep]; exact hk), heval_pref]
        have hv_por : ∀ j < m' + 1,
            lookup vals ((cflDepth2PrefixOR (m' + 1)).outputs.getD j 0) =
              lookup (prefixORWord evenX) j := fun j hj => by
          have hj_out : j < (cflDepth2PrefixOR (m' + 1)).outputs.length := by rw [hout_len]; exact hj
          have hp_len : j < (prefixORWord evenX).length := by simp [prefixORWord, heven_len]; omega
          have ho_lt := hwf_out ((cflDepth2PrefixOR (m' + 1)).outputs.getD j 0) (by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_out, Option.getD_some]
            exact List.getElem_mem hj_out)
          rw [hv_pref _ ho_lt]
          let outs := (cflDepth2PrefixOR (m' + 1)).outputs.map
            (lookup (acc0EvalGates 2 evenX (cflDepth2PrefixOR (m' + 1)).gates []))
          let por := prefixORWord evenX
          have hget : outs[j]'(by simp [outs, hj_out]) = por[j]'hp_len := by
            have h1 := congrArg (fun l => l[j]?) hpref_ev; dsimp only [ACC0MultiCircuit.eval] at h1
            change outs[j]? = por[j]? at h1
            rw [List.getElem?_eq_getElem (by simp [outs, hj_out]), List.getElem?_eq_getElem hp_len] at h1
            exact Option.some.inj h1
          dsimp only [outs, por] at hget; rw [List.getElem_map] at hget
          rw [show lookup (acc0EvalGates 2 evenX (cflDepth2PrefixOR (m' + 1)).gates [])
              ((cflDepth2PrefixOR (m' + 1)).outputs.getD j 0) = lookup (acc0EvalGates 2 evenX
                (cflDepth2PrefixOR (m' + 1)).gates []) ((cflDepth2PrefixOR (m' + 1)).outputs[j]'hj_out) from by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_out, Option.getD_some],
            show lookup (prefixORWord evenX) j = por[j]'hp_len from by
              dsimp only [lookup, por]; rw [List.getElem?_eq_getElem hp_len, Option.getD_some]]
          exact hget
        have hv_pa : ∀ j < m' + 1,
            lookup vals ((cflDepth2PrefixOR (m' + 1)).gates.length + (m' + 1) + j) =
              (decide (∃ i ≤ j, lookup x (2 * i) = true) && lookup x (2 * j + 1)) := fun j hj => by
          have hidx_o : (cflDepth2PrefixOR (m' + 1)).gates.length + j <
              (u2Word_circuit_d4 n).gates.length := by rw [hglen]; omega
          have hv_odd : lookup vals ((cflDepth2PrefixOR (m' + 1)).gates.length + j) = lookup x (2 * j + 1) := by
            rw [hfix _ hidx_o, (u2Word_d4_gate_at hm hidx_o).2.1 (by omega) (by omega),
              show (cflDepth2PrefixOR (m' + 1)).gates.length + j -
                (cflDepth2PrefixOR (m' + 1)).gates.length = j from by omega]; rfl
          have hidx : (cflDepth2PrefixOR (m' + 1)).gates.length + (m' + 1) + j <
              (u2Word_circuit_d4 n).gates.length := by rw [hglen]; omega
          rw [hfix _ hidx, (u2Word_d4_gate_at hm hidx).2.2.1 (by omega) (by omega),
            show (cflDepth2PrefixOR (m' + 1)).gates.length + (m' + 1) + j -
              ((cflDepth2PrefixOR (m' + 1)).gates.length + (m' + 1)) = j from by omega]
          simp only [ACC0GateOp.eval, List.all_cons, List.all_nil, Bool.and_true, hv_por j hj, hv_odd]
          congr 1; rw [Bool.eq_iff_iff, lookup_prefixORWord evenX (by rw [heven_len]; exact hj)]
          have hiff : (∃ i ≤ j, lookup evenX i = true) ↔ (∃ i ≤ j, lookup x (2 * i) = true) := by
            constructor <;> rintro ⟨i, hij, hi⟩ <;> exact ⟨i, hij, by
              simpa [evenX, lookup, List.getElem?_map, List.getElem?_range (by omega : i < m' + 1)] using hi⟩
          exact ⟨fun h => decide_eq_true (hiff.mp h), fun h => hiff.mpr (of_decide_eq_true h)⟩
        have htop_idx : (cflDepth2PrefixOR (m' + 1)).gates.length + 2 * (m' + 1) <
            (u2Word_circuit_d4 n).gates.length := by rw [hglen]; omega
        have hout_eq : (u2Word_circuit_d4 n).output =
            (cflDepth2PrefixOR (m' + 1)).gates.length + 2 * (m' + 1) := by
          dsimp only [u2Word_circuit_d4]; rw [hm]
        change lookup vals (u2Word_circuit_d4 n).output = u2Word x
        rw [hout_eq, hfix _ htop_idx, (u2Word_d4_gate_at hm htop_idx).2.2.2 rfl]
        dsimp only [ACC0GateOp.eval, u2Word]; rw [hlenx, hm, Bool.eq_iff_iff]
        simp only [List.any_eq_true, List.mem_map, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨_, ⟨j, hj, rfl⟩, hpa⟩
          rw [hv_pa j hj, Bool.and_eq_true, decide_eq_true_eq] at hpa
          obtain ⟨⟨i, hij, hxi⟩, hxj⟩ := hpa; exact ⟨i, by omega, j, hj, ⟨hij, hxi⟩, hxj⟩
        · rintro ⟨i, _, j, hj, ⟨hij, hxi⟩, hxj⟩
          exact ⟨_, ⟨j, hj, rfl⟩, by rw [hv_pa j hj, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨i, hij, hxi⟩, hxj⟩⟩

/-- `u2Word` lies unconditionally in pure `AC⁰` via `u2Word_in_ac0_depth4_log`. -/
theorem u2Word_in_pure_ac0 : InPureAC0 u2Word :=
  inPureAC0_of_ac0DepthWireBound_log u2Word_in_ac0_depth4_log

/-! ### Depth-2 Pure `AC⁰` CNF/DNF Wire Counting & Unconditional `Ω(n²)` Lower Bounds -/

private inductive KPTLit
  | const (b : Bool)
  | var (pos : Bool) (idx : Nat)
  deriving DecidableEq

private def KPTLit.eval (x : Word) : KPTLit → Bool
  | .const b => b
  | .var pos idx => if pos then lookup x idx else !(lookup x idx)

private def kptDedup {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: xs => if a ∈ xs then kptDedup xs else a :: kptDedup xs

private theorem mem_kptDedup {α : Type} [DecidableEq α] {x : α} :
    ∀ {xs : List α}, x ∈ kptDedup xs ↔ x ∈ xs
  | [] => Iff.rfl
  | a :: xs => by
      dsimp only [kptDedup]; split_ifs with ha
      · rw [mem_kptDedup]; exact ⟨fun h => List.mem_cons_of_mem _ h,
          fun h => (List.mem_cons.mp h).elim (fun e => e ▸ ha) id⟩
      · simp [mem_kptDedup]

private theorem kptDedup_nodup {α : Type} [DecidableEq α] : ∀ xs : List α, (kptDedup xs).Nodup
  | [] => List.nodup_nil
  | a :: xs => by
      dsimp only [kptDedup]; split_ifs with ha
      · exact kptDedup_nodup xs
      · rw [List.nodup_cons]; exact ⟨fun h => ha (mem_kptDedup.mp h), kptDedup_nodup xs⟩

private theorem list_sum_map_erase {α : Type} [DecidableEq α] (f : α → Nat) :
    ∀ {x : α} {ys : List α}, x ∈ ys → (ys.map f).sum = f x + ((ys.erase x).map f).sum
  | _, [], h => nomatch h
  | x, y :: ys, h => by
      rw [List.erase_cons]
      cases hbe : (y == x) with
      | true => have hyx : y = x := beq_iff_eq.mp hbe; subst hyx; simp
      | false =>
          have hxy : x ≠ y := fun he => by
            rw [he, beq_self_eq_true] at hbe; exact Bool.noConfusion hbe
          have hmem : x ∈ ys := (List.mem_cons.mp h).resolve_left hxy
          simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
          rw [list_sum_map_erase f hmem]; omega

private theorem nodup_map_sum_le {α : Type} [DecidableEq α] (f : α → Nat) :
    ∀ {xs ys : List α}, xs.Nodup → (∀ x ∈ xs, x ∈ ys) → (xs.map f).sum ≤ (ys.map f).sum
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, ys, hnd, hsub => by
      rw [List.nodup_cons] at hnd
      have hx : x ∈ ys := hsub x List.mem_cons_self
      have hxs : ∀ z ∈ xs, z ∈ ys.erase x := fun z hz =>
        (List.mem_erase_of_ne (fun (h : z = x) => hnd.1 (h ▸ hz))).mpr
          (hsub z (List.mem_cons_of_mem _ hz))
      rw [List.map_cons, List.sum_cons, list_sum_map_erase f hx]
      exact Nat.add_le_add_left (nodup_map_sum_le f hnd.2 hxs) _

private theorem nodup_length_le {α : Type} [DecidableEq α] {xs ys : List α}
    (hnd : xs.Nodup) (hsub : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  simpa using nodup_map_sum_le (fun _ => 1) hnd hsub

private theorem acc0GateListWires_eq_range_sum (gs : List ACC0GateOp) :
    acc0GateListWires gs = ((List.range gs.length).map fun i =>
      Option.elim (gs[i]?) 0 (fun g => 1 + acc0GateFanIn g)).sum := by
  induction gs using List.reverseRecOn with
  | nil => simp [acc0GateListWires]
  | append_singleton gs g ih =>
      rw [acc0GateListWires_append, acc0GateListWires_cons, acc0GateListWires]
      simp only [List.length_append, List.length_singleton, List.range_succ, List.map_append,
        List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      let gs' := gs ++ [g]
      have hlast : gs'[gs.length]? = some g := by
        dsimp only [gs']; rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
      have hcongr : (List.range gs.length).map (fun i =>
          Option.elim (gs'[i]?) 0 (fun g => 1 + acc0GateFanIn g)) =
          (List.range gs.length).map (fun i =>
          Option.elim (gs[i]?) 0 (fun g => 1 + acc0GateFanIn g)) := by
        apply List.map_congr_left; intro i hi; rw [List.mem_range] at hi
        dsimp only [gs']; rw [List.getElem?_append_left hi]
      change acc0GateListWires gs + (1 + acc0GateFanIn g + 0) =
        ((List.range gs.length).map fun i => Option.elim (gs'[i]?) 0 (fun g => 1 + acc0GateFanIn g)).sum +
        (Option.elim (gs'[gs.length]?) 0 (fun g => 1 + acc0GateFanIn g) + 0)
      rw [hcongr, hlast, ← ih]; simp

private def stripNeg (gs : List ACC0GateOp) : Nat → Nat × Bool
  | 0 => (0, false)
  | i + 1 =>
      match gs[i + 1]? with
      | some (.neg s) =>
          if s ≤ i then let r := stripNeg gs s; (r.1, !r.2) else (i + 1, false)
      | _ => (i + 1, false)

private theorem stripNeg_le (gs : List ACC0GateOp) : ∀ i, (stripNeg gs i).1 ≤ i := by
  intro i; induction i using Nat.strongRecOn with | _ i ih =>
  cases i with
  | zero => simp [stripNeg]
  | succ j =>
      unfold stripNeg
      cases hg : gs[j + 1]? with
      | none => exact Nat.le_refl _
      | some g => cases g with
        | neg s =>
            dsimp only
            split_ifs with hs
            · exact le_trans (ih s (by omega)) (by omega)
            · exact Nat.le_refl _
        | const _ | input _ | andGate _ | orGate _ | modGate _ => exact Nat.le_refl _

private theorem stripNeg_spec {vc : Nat} (gs : List ACC0GateOp)
    (hwf : ∀ i : Fin gs.length, (gs[i.val]).valid vc i.val = true) :
    ∀ i, i < gs.length →
      let r := stripNeg gs i
      (match gs[r.1]? with | some (.neg _) => False | some _ => True | none => False) ∧
      (acc0Depths gs).getD r.1 0 = (acc0Depths gs).getD i 0 ∧
      ∀ x, lookup (acc0EvalGates 2 x gs []) i =
        (if r.2 then !(lookup (acc0EvalGates 2 x gs []) r.1) else lookup (acc0EvalGates 2 x gs []) r.1) := by
  intro i; induction i using Nat.strongRecOn with | _ i ih =>
  intro hi; cases i with
  | zero =>
      have hv := hwf ⟨0, hi⟩
      refine ⟨?_, by simp [stripNeg], fun x => by simp [stripNeg]⟩
      rw [show (stripNeg gs 0).1 = 0 from by simp [stripNeg], List.getElem?_eq_getElem hi]
      cases hg : gs[0]'hi <;> simp [hg, ACC0GateOp.valid] at hv ⊢
  | succ j =>
      have hge := List.getElem?_eq_getElem hi
      have hv := hwf ⟨j + 1, hi⟩
      cases hg : gs[j + 1]'hi with
      | neg s =>
          have hsj : s ≤ j := by simp only [hg, ACC0GateOp.valid, decide_eq_true_eq] at hv; omega
          have hsn : stripNeg gs (j + 1) = ((stripNeg gs s).1, !(stripNeg gs s).2) := by
            conv_lhs => unfold stripNeg
            rw [hge, hg]; dsimp only; simp only [hsj, ↓reduceIte]
          obtain ⟨hnn, hdep, hev⟩ := ih s (by omega) (by omega)
          refine ⟨?_, ?_, fun x => ?_⟩
          · rw [hsn]; exact hnn
          · rw [hsn]; dsimp only
            rw [hdep, acc0Depths_at_idx gs (j + 1) hi, hg, acc0GateDepth,
              acc0Depths_getD_take_lt gs (j + 1) s (by omega) (by omega)]
          · rw [hsn]; dsimp only
            have hfx := acc0EvalGates_fixedpoint 2 vc x gs hwf (j + 1) hi
            rw [hfx, hg]; dsimp only [ACC0GateOp.eval]; rw [hev x]
            cases (stripNeg gs s).2 <;>
              simp only [Bool.not_not, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      | const _ | input _ | andGate _ | orGate _ | modGate _ =>
          have hsn : stripNeg gs (j + 1) = (j + 1, false) := by
            conv_lhs => unfold stripNeg
            rw [hge, hg]
          refine ⟨?_, by simp [hsn], fun x => by simp [hsn]⟩
          rw [hsn, hge, hg]; trivial

private def KPTLit.flip : KPTLit → KPTLit
  | .const b => .const !b
  | .var pos idx => .var (!pos) idx

private theorem KPTLit.eval_flip (x : Word) (l : KPTLit) : l.flip.eval x = !(l.eval x) := by
  cases l with
  | const _ => rfl
  | var pos _ => dsimp only [KPTLit.flip, KPTLit.eval]; cases pos <;> simp

private def litOfDepthZero (gs : List ACC0GateOp) (i : Nat) : KPTLit :=
  let r := stripNeg gs i
  match gs[r.1]? with
  | some (.const b) => .const (if r.2 then !b else b)
  | some (.input v) => .var (!r.2) v
  | _ => .const false

private theorem litOfDepthZero_eval {vc : Nat} (gs : List ACC0GateOp)
    (hwf : ∀ i : Fin gs.length, (gs[i.val]).valid vc i.val = true)
    (hpure : ∀ g ∈ gs, acc0GateIsPure g = true) :
    ∀ i, i < gs.length → (acc0Depths gs).getD i 0 = 0 →
      ∀ x, (litOfDepthZero gs i).eval x = lookup (acc0EvalGates 2 x gs []) i := by
  intro i hi hdep0 x
  obtain ⟨hnn, hdep, hev⟩ := stripNeg_spec gs hwf i hi
  have hr_lt : (stripNeg gs i).1 < gs.length := lt_of_le_of_lt (stripNeg_le gs i) hi
  rw [hev x]; dsimp only [litOfDepthZero]; rw [List.getElem?_eq_getElem hr_lt] at hnn ⊢
  have hfx := acc0EvalGates_fixedpoint 2 vc x gs hwf _ hr_lt
  cases hgr : gs[(stripNeg gs i).1]'hr_lt with
  | neg _ => rw [hgr] at hnn; exact False.elim hnn
  | modGate _ => have hpm := hpure _ (hgr ▸ List.getElem_mem hr_lt); simp [acc0GateIsPure] at hpm
  | andGate _ | orGate _ =>
      have hpos : 1 ≤ (acc0Depths gs).getD (stripNeg gs i).1 0 := by
        rw [acc0Depths_at_idx gs _ hr_lt, hgr, acc0GateDepth]; omega
      omega
  | const _ => rw [hfx, hgr]; cases (stripNeg gs i).2 <;> simp [KPTLit.eval, ACC0GateOp.eval]
  | input _ => rw [hfx, hgr]; cases (stripNeg gs i).2 <;> simp [KPTLit.eval, ACC0GateOp.eval]

private def litSigned (gs : List ACC0GateOp) (neg : Bool) (s : Nat) : KPTLit :=
  if neg then (litOfDepthZero gs s).flip else litOfDepthZero gs s

private theorem litSigned_eval {vc : Nat} (gs : List ACC0GateOp)
    (hwf : ∀ i : Fin gs.length, (gs[i.val]).valid vc i.val = true)
    (hpure : ∀ g ∈ gs, acc0GateIsPure g = true) {s : Nat}
    (hs : s < gs.length) (hdep : (acc0Depths gs).getD s 0 = 0) (neg : Bool) (x : Word) :
    (litSigned gs neg s).eval x =
      (if neg then !(lookup (acc0EvalGates 2 x gs []) s) else lookup (acc0EvalGates 2 x gs []) s) := by
  cases neg <;> simp [litSigned, KPTLit.eval_flip, litOfDepthZero_eval gs hwf hpure s hs hdep]

private def itemsOfSigned (wantOr : Bool) (gs : List ACC0GateOp) (r : Nat × Bool) :
    List (List KPTLit) :=
  match gs[r.1]? with
  | some (.const b) => if (if r.2 then !b else b) == wantOr then [] else [[]]
  | some (.input v) => [[KPTLit.var (!r.2) v]]
  | some (.orGate srcs) =>
      let lits := srcs.map (litSigned gs r.2)
      if (!r.2) == wantOr then [lits] else lits.map ([·])
  | some (.andGate srcs) =>
      let lits := srcs.map (litSigned gs r.2)
      if r.2 == wantOr then [lits] else lits.map ([·])
  | _ => [[]]

private def outerEval (wantOr : Bool) (x : Word) (items : List (List KPTLit)) : Bool :=
  if wantOr then items.all (·.any (·.eval x)) else items.any (·.all (·.eval x))

private def itemListWeight (items : List (List KPTLit)) : Nat :=
  (items.map fun cl => max 1 cl.length).sum

private theorem outerEval_append (wantOr : Bool) (x : Word) (a b : List (List KPTLit)) :
    outerEval wantOr x (a ++ b) =
      (if wantOr then outerEval true x a && outerEval true x b
       else outerEval false x a || outerEval false x b) := by
  cases wantOr <;> simp [outerEval, List.all_append, List.any_append]

private theorem outerEval_flatten (wantOr : Bool) (x : Word) :
    ∀ xs : List (List (List KPTLit)), outerEval wantOr x xs.flatten =
      (if wantOr then xs.all (outerEval true x) else xs.any (outerEval false x))
  | [] => by cases wantOr <;> rfl
  | a :: xs => by
      change outerEval wantOr x (a ++ xs.flatten) = _
      cases wantOr <;> simp [outerEval_append, outerEval_flatten]

private theorem itemListWeight_flatten :
    ∀ xs : List (List (List KPTLit)), itemListWeight xs.flatten = (xs.map itemListWeight).sum
  | [] => rfl
  | a :: xs => by
      change itemListWeight (a ++ xs.flatten) = itemListWeight a + (xs.map itemListWeight).sum
      dsimp only [itemListWeight]; rw [List.map_append, List.sum_append]
      exact congrArg (_ + ·) (itemListWeight_flatten xs)

private theorem bool_not_any {α : Type} (p : α → Bool) :
    ∀ xs : List α, (!(xs.any p)) = xs.all (fun a => !(p a))
  | [] => rfl
  | a :: xs => by dsimp only [List.any_cons, List.all_cons]; cases p a <;> [exact bool_not_any p xs; rfl]

private theorem bool_not_all {α : Type} (p : α → Bool) :
    ∀ xs : List α, (!(xs.all p)) = xs.any (fun a => !(p a))
  | [] => rfl
  | a :: xs => by dsimp only [List.all_cons, List.any_cons]; cases p a <;> [rfl; exact bool_not_all p xs]

private theorem kpt_le_foldl_max_init (ds : List Nat) :
    ∀ (ts : List Nat) (m : Nat), m ≤ ts.foldl (fun acc t => max acc (ds.getD t 0)) m
  | [], _ => Nat.le_refl _
  | u :: us, m => by
      rw [List.foldl_cons]; exact le_trans (Nat.le_max_left m _) (kpt_le_foldl_max_init ds us _)

private theorem kpt_le_foldl_max_getD {ds : List Nat} {s : Nat} {srcs : List Nat} (hs : s ∈ srcs) :
    ∀ init : Nat, ds.getD s 0 ≤ srcs.foldl (fun acc t => max acc (ds.getD t 0)) init := by
  induction srcs with
  | nil => nomatch hs
  | cons t ts ih =>
      intro init; rw [List.foldl_cons]
      rcases List.mem_cons.mp hs with rfl | hmem
      · exact le_trans (Nat.le_max_right init (ds.getD s 0)) (kpt_le_foldl_max_init ds ts _)
      · exact ih hmem _

private theorem kpt_list_all_congr {α : Type} {f g : α → Bool} :
    ∀ {xs : List α}, (∀ a ∈ xs, f a = g a) → xs.all f = xs.all g
  | [], _ => rfl
  | a :: xs, h => by
      dsimp only [List.all_cons]; rw [h a List.mem_cons_self,
        kpt_list_all_congr fun b hb => h b (List.mem_cons_of_mem _ hb)]

private theorem kpt_list_any_congr {α : Type} {f g : α → Bool} :
    ∀ {xs : List α}, (∀ a ∈ xs, f a = g a) → xs.any f = xs.any g
  | [], _ => rfl
  | a :: xs, h => by
      dsimp only [List.any_cons]; rw [h a List.mem_cons_self,
        kpt_list_any_congr fun b hb => h b (List.mem_cons_of_mem _ hb)]

private theorem itemsOfSigned_eval {vc : Nat} (gs : List ACC0GateOp)
    (hwf : ∀ i : Fin gs.length, (gs[i.val]).valid vc i.val = true)
    (hpure : ∀ g ∈ gs, acc0GateIsPure g = true) (wantOr : Bool) :
    ∀ r : Nat × Bool, r.1 < gs.length → (acc0Depths gs).getD r.1 0 ≤ 1 →
    (match gs[r.1]? with | some (.neg _) => False | some _ => True | none => False) →
    ∀ x, outerEval wantOr x (itemsOfSigned wantOr gs r) =
      (if r.2 then !(lookup (acc0EvalGates 2 x gs []) r.1) else lookup (acc0EvalGates 2 x gs []) r.1) := by
  rintro ⟨r1, r2⟩ hr hdep hnn x; dsimp only [itemsOfSigned]
  rw [List.getElem?_eq_getElem hr] at hnn ⊢
  have hfx := acc0EvalGates_fixedpoint 2 vc x gs hwf _ hr
  have src_prop : ∀ srcs, (gs[r1]'hr = ACC0GateOp.orGate srcs ∨ gs[r1]'hr = ACC0GateOp.andGate srcs) →
      ∀ s ∈ srcs, s < r1 ∧ (acc0Depths gs).getD s 0 = 0 := by
    intro srcs hgt s hs; have hvi := hwf ⟨r1, hr⟩
    have hslt : s < r1 := by
      rcases hgt with h | h <;>
        (rw [h, ACC0GateOp.valid, List.all_eq_true] at hvi; exact decide_eq_true_eq.mp (hvi s hs))
    have hfz : srcs.foldl (fun acc t => max acc (((acc0Depths gs).take r1).getD t 0)) 0 = 0 := by
      rw [acc0Depths_at_idx gs r1 hr] at hdep
      rcases hgt with h | h <;> (rw [h, acc0GateDepth] at hdep; omega)
    have hs0 := Nat.eq_zero_of_le_zero (hfz ▸ kpt_le_foldl_max_getD hs 0)
    rw [acc0Depths_getD_take_lt gs r1 s hslt (by omega)] at hs0; exact ⟨hslt, hs0⟩
  cases hgr : gs[r1]'hr with
  | neg _ => rw [hgr] at hnn; exact False.elim hnn
  | modGate _ => have hpm := hpure _ (hgr ▸ List.getElem_mem hr); simp [acc0GateIsPure] at hpm
  | const b => rw [hfx, hgr]; cases r2 <;> cases b <;> cases wantOr <;> rfl
  | input _ => rw [hfx, hgr]; cases r2 <;> simp [outerEval, KPTLit.eval, ACC0GateOp.eval]
  | orGate srcs =>
      rw [hfx, hgr]; dsimp only [ACC0GateOp.eval]
      have hls : ∀ s ∈ srcs, (litSigned gs r2 s).eval x =
          if r2 then !(lookup (acc0EvalGates 2 x gs []) s) else lookup (acc0EvalGates 2 x gs []) s := by
        intro s hs; have ⟨hslt, hs0⟩ := src_prop srcs (Or.inl hgr) s hs
        exact litSigned_eval gs hwf hpure (lt_trans hslt hr) hs0 r2 x
      cases r2 <;> cases wantOr
      · simp [outerEval, List.any_map]; exact kpt_list_any_congr fun s hs => by simpa using hls s hs
      · simp [outerEval, List.any_map]; exact kpt_list_any_congr fun s hs => by simpa using hls s hs
      · simp [outerEval, List.all_map, bool_not_any]; exact kpt_list_all_congr fun s hs => by simpa using hls s hs
      · simp [outerEval, List.all_map, bool_not_any]; exact kpt_list_all_congr fun s hs => by simpa using hls s hs
  | andGate srcs =>
      rw [hfx, hgr]; dsimp only [ACC0GateOp.eval]
      have hls : ∀ s ∈ srcs, (litSigned gs r2 s).eval x =
          if r2 then !(lookup (acc0EvalGates 2 x gs []) s) else lookup (acc0EvalGates 2 x gs []) s := by
        intro s hs; have ⟨hslt, hs0⟩ := src_prop srcs (Or.inr hgr) s hs
        exact litSigned_eval gs hwf hpure (lt_trans hslt hr) hs0 r2 x
      cases r2 <;> cases wantOr
      · simp [outerEval, List.all_map]; exact kpt_list_all_congr fun s hs => by simpa using hls s hs
      · simp [outerEval, List.all_map]; exact kpt_list_all_congr fun s hs => by simpa using hls s hs
      · simp [outerEval, List.any_map, bool_not_all]; exact kpt_list_any_congr fun s hs => by simpa using hls s hs
      · simp [outerEval, List.any_map, bool_not_all]; exact kpt_list_any_congr fun s hs => by simpa using hls s hs

private theorem itemsOfSigned_weight (wantOr : Bool) (gs : List ACC0GateOp) :
    ∀ r : Nat × Bool, r.1 < gs.length →
    itemListWeight (itemsOfSigned wantOr gs r) ≤
      Option.elim (gs[r.1]?) 0 (fun g => 1 + acc0GateFanIn g) := by
  have hun : ∀ xs : List KPTLit, itemListWeight (xs.map ([·])) = xs.length := fun xs => by
    induction xs with
    | nil => rfl
    | cons _ xs ih =>
        dsimp only [itemListWeight] at ih ⊢
        simp only [List.map_cons, List.sum_cons, List.length_cons, List.length_nil,
          Nat.zero_add, Nat.max_self, ih]; omega
  rintro ⟨r1, r2⟩ hr; dsimp only [itemsOfSigned]; rw [List.getElem?_eq_getElem hr]
  cases gs[r1]'hr with
  | const b =>
      dsimp only [Option.elim, acc0GateFanIn]
      cases r2 <;> cases b <;> cases wantOr <;> simp [itemListWeight]
  | input _ | neg _ | modGate _ =>
      dsimp only [Option.elim, acc0GateFanIn]; simp [itemListWeight]
  | orGate srcs | andGate srcs =>
      dsimp only [Option.elim, acc0GateFanIn]
      split_ifs
      · simp [itemListWeight]
      · rw [hun, List.length_map]; omega

private theorem pairs_fst_nodup_of_eq_snd (b : Bool) :
    ∀ {ps : List (Nat × Bool)}, ps.Nodup → (∀ p ∈ ps, p.2 = b) → (ps.map Prod.fst).Nodup
  | [], _, _ => List.nodup_nil
  | p :: ps, hnd, hb => by
      rw [List.nodup_cons] at hnd; rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, pairs_fst_nodup_of_eq_snd b hnd.2 fun q hq => hb q (List.mem_cons_of_mem _ hq)⟩
      rintro hp; obtain ⟨q, hq, hq1⟩ := List.mem_map.mp hp
      exact hnd.1 ((Prod.ext hq1 ((hb q (List.mem_cons_of_mem _ hq)).trans (hb p List.mem_cons_self).symm)) ▸ hq)

private theorem sum_map_eq_filter_bool (f : Nat × Bool → Nat) :
    ∀ ps : List (Nat × Bool), (ps.map f).sum =
      ((ps.filter (·.2 == false)).map f).sum + ((ps.filter (·.2 == true)).map f).sum
  | [] => rfl
  | p :: ps => by
      have ih := sum_map_eq_filter_bool f ps
      simp only [List.map_cons, List.sum_cons]
      cases hb : p.2 <;>
        (rw [List.filter_cons, show (p.2 == false) = !p.2 from by cases p.2 <;> rfl,
          List.filter_cons, show (p.2 == true) = p.2 from by cases p.2 <;> rfl, hb];
         simp only [↓reduceIte, Bool.false_eq_true, Bool.not_false, Bool.not_true,
          List.map_cons, List.sum_cons]; omega)

private theorem pureAC0_depth2_branch {C : ACC0Circuit 2} (hwf : C.WellFormed)
    (hpure : ∀ g ∈ C.gates, acc0GateIsPure g = true) (wantOr flipChild : Bool)
    (topSrcs : List Nat) (hcs : ∀ c ∈ topSrcs, c < C.gates.length ∧ (acc0Depths C.gates).getD c 0 ≤ 1)
    (hev : ∀ x, C.eval x = (if wantOr then topSrcs.all (fun c =>
        let v := lookup (acc0EvalGates 2 x C.gates []) c; if flipChild then !v else v)
      else topSrcs.any (fun c =>
        let v := lookup (acc0EvalGates 2 x C.gates []) c; if flipChild then !v else v))) :
    ∃ items : List (List KPTLit),
      (∀ x, outerEval wantOr x items = C.eval x) ∧ itemListWeight items ≤ 2 * acc0WireCount C := by
  let enc : Nat → Nat × Bool := fun c =>
    let q := stripNeg C.gates c; (q.1, if flipChild then !q.2 else q.2)
  let pairs := kptDedup (topSrcs.map enc)
  refine ⟨(pairs.map (itemsOfSigned wantOr C.gates)).flatten, fun x => ?_, ?_⟩
  · rw [outerEval_flatten, hev x]
    have hitem : ∀ c ∈ topSrcs, outerEval wantOr x (itemsOfSigned wantOr C.gates (enc c)) =
        (let v := lookup (acc0EvalGates 2 x C.gates []) c; if flipChild then !v else v) := by
      intro c hc
      obtain ⟨hnn, hdep, hevc⟩ := stripNeg_spec C.gates hwf.2 c (hcs c hc).1
      have hdep_q : (acc0Depths C.gates).getD (enc c).1 0 ≤ 1 := by
        dsimp only [enc]; rw [hdep]; exact (hcs c hc).2
      have hq_lt : (enc c).1 < C.gates.length := lt_of_le_of_lt (stripNeg_le C.gates c) (hcs c hc).1
      have hnn' : match C.gates[(enc c).1]? with
          | some (.neg _) => False | some _ => True | none => False := hnn
      rw [itemsOfSigned_eval C.gates hwf.2 hpure wantOr (enc c) hq_lt hdep_q hnn' x, hevc x]
      have hqb : ∀ (a b v : Bool), (if (if a then !b else b) then !v else v) =
          (if a then !(if b then !v else v) else if b then !v else v) := by decide
      exact hqb flipChild (stripNeg C.gates c).2 _
    cases wantOr with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]; rw [Bool.eq_iff_iff]
        simp only [pairs, List.any_eq_true, List.mem_map, mem_kptDedup]
        constructor
        · rintro ⟨_, ⟨_, ⟨c, hc, rfl⟩, rfl⟩, hsat⟩; exact ⟨c, hc, (hitem c hc).symm.trans hsat⟩
        · rintro ⟨c, hc, hsat⟩; exact ⟨_, ⟨enc c, ⟨c, hc, rfl⟩, rfl⟩, (hitem c hc).trans hsat⟩
    | true =>
        simp only [↓reduceIte]; rw [Bool.eq_iff_iff]
        simp only [pairs, List.all_eq_true, List.mem_map, mem_kptDedup]
        constructor
        · intro h c hc; exact (hitem c hc).symm.trans (h _ ⟨enc c, ⟨c, hc, rfl⟩, rfl⟩)
        · rintro h _ ⟨_, ⟨c, hc, rfl⟩, rfl⟩; exact (hitem c hc).trans (h c hc)
  · rw [itemListWeight_flatten, List.map_map]
    let w : Nat → Nat := fun i => Option.elim (C.gates[i]?) 0 (fun g => 1 + acc0GateFanIn g)
    have hpair_lt : ∀ p ∈ pairs, p.1 < C.gates.length := fun p hp => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (mem_kptDedup.mp hp)
      exact lt_of_le_of_lt (stripNeg_le C.gates c) (hcs c hc).1
    have hle_sum : (pairs.map (itemListWeight ∘ itemsOfSigned wantOr C.gates)).sum ≤
        (pairs.map fun p => w p.1).sum := by
      suffices ∀ ps : List (Nat × Bool), (∀ p ∈ ps, p.1 < C.gates.length) →
          (ps.map (itemListWeight ∘ itemsOfSigned wantOr C.gates)).sum ≤ (ps.map fun p => w p.1).sum from
        this pairs hpair_lt
      intro ps; induction ps with
      | nil => intro _; simp
      | cons p ps ih =>
          intro hps; simp only [List.map_cons, List.sum_cons, Function.comp_apply]
          exact Nat.add_le_add (itemsOfSigned_weight wantOr C.gates p (hps p List.mem_cons_self))
            (ih fun q hq => hps q (List.mem_cons_of_mem _ hq))
    have hsplit : ∀ b : Bool,
        ((pairs.filter (·.2 == b)).map (fun p => w p.1)).sum ≤ acc0WireCount C := fun b => by
      let sub := pairs.filter (·.2 == b)
      have hnd : (sub.map Prod.fst).Nodup := pairs_fst_nodup_of_eq_snd b
        ((kptDedup_nodup _).filter _) (fun p hp => beq_iff_eq.mp (List.mem_filter.mp hp).2)
      have hmem : ∀ i ∈ sub.map Prod.fst, i ∈ List.range C.gates.length := fun i hi => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hi
        exact List.mem_range.mpr (hpair_lt p (List.mem_filter.mp hp).1)
      have hle := nodup_map_sum_le w hnd hmem
      rw [List.map_map, ← acc0GateListWires_eq_range_sum C.gates] at hle; exact hle
    have hs := sum_map_eq_filter_bool (fun p => w p.1) pairs
    have hf := hsplit false; have ht := hsplit true; omega

private theorem pureAC0_depth2_decomp {C : ACC0Circuit 2} (hwf : C.WellFormed)
    (hdep : C.depth ≤ 2) (hpure : ∀ g ∈ C.gates, acc0GateIsPure g = true) :
    (∃ cnf : List (List KPTLit),
        (∀ x, (cnf.map (·.any (·.eval x))).all id = C.eval x) ∧
        itemListWeight cnf ≤ 2 * acc0WireCount C) ∨
    (∃ dnf : List (List KPTLit),
        (∀ x, (dnf.map (·.all (·.eval x))).any id = C.eval x) ∧
        itemListWeight dnf ≤ 2 * acc0WireCount C) := by
  obtain ⟨hnn, hdepeq, hev⟩ := stripNeg_spec C.gates hwf.2 C.output hwf.1
  have hr_lt : (stripNeg C.gates C.output).1 < C.gates.length :=
    lt_of_le_of_lt (stripNeg_le C.gates C.output) hwf.1
  have hr_dep : (acc0Depths C.gates).getD (stripNeg C.gates C.output).1 0 ≤ 2 := by
    rw [hdepeq]; let ds := acc0Depths C.gates
    have hlo : C.output < ds.length := by rw [acc0Depths_len_eq]; exact hwf.1
    have hmem : ds[C.output]'hlo ∈ ds := List.getElem_mem hlo
    change ds.getD C.output 0 ≤ 2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlo, Option.getD_some]
    exact le_trans (le_foldl_max_of_mem hmem 0) hdep
  have child_prop : ∀ topSrcs,
      (C.gates[(stripNeg C.gates C.output).1]'hr_lt = ACC0GateOp.andGate topSrcs ∨
       C.gates[(stripNeg C.gates C.output).1]'hr_lt = ACC0GateOp.orGate topSrcs) →
      ∀ c ∈ topSrcs, c < C.gates.length ∧ (acc0Depths C.gates).getD c 0 ≤ 1 := by
    intro topSrcs hgt c hc; have hvi := hwf.2 ⟨(stripNeg C.gates C.output).1, hr_lt⟩
    have hclt : c < (stripNeg C.gates C.output).1 := by
      rcases hgt with h | h <;>
        (rw [h, ACC0GateOp.valid, List.all_eq_true] at hvi; exact decide_eq_true_eq.mp (hvi c hc))
    have hmx : topSrcs.foldl (fun acc t =>
        max acc (((acc0Depths C.gates).take (stripNeg C.gates C.output).1).getD t 0)) 0 ≤ 1 := by
      rw [acc0Depths_at_idx C.gates _ hr_lt] at hr_dep
      rcases hgt with h | h <;> (rw [h, acc0GateDepth] at hr_dep; omega)
    have hc1 := le_trans (kpt_le_foldl_max_getD hc 0) hmx
    rw [acc0Depths_getD_take_lt C.gates _ c hclt (by omega)] at hc1; exact ⟨lt_trans hclt hr_lt, hc1⟩
  rw [List.getElem?_eq_getElem hr_lt] at hnn
  have hlen_w : 1 ≤ acc0WireCount C :=
    le_trans (Nat.lt_of_le_of_lt (Nat.zero_le _) hwf.1) (gates_length_le_acc0WireCount C)
  cases hgr : C.gates[(stripNeg C.gates C.output).1]'hr_lt with
  | neg _ => rw [hgr] at hnn; exact False.elim hnn
  | modGate _ => have hpm := hpure _ (hgr ▸ List.getElem_mem hr_lt); simp [acc0GateIsPure] at hpm
  | const _ | input _ =>
      have hd0 : (acc0Depths C.gates).getD C.output 0 = 0 := by
        rw [← hdepeq, acc0Depths_at_idx C.gates _ hr_lt, hgr, acc0GateDepth]
      refine Or.inl ⟨[[litOfDepthZero C.gates C.output]], fun x => ?_, ?_⟩
      · simp [litOfDepthZero_eval C.gates hwf.2 hpure C.output hwf.1 hd0 x, ACC0Circuit.eval]
      · simp [itemListWeight]; omega
  | andGate topSrcs =>
      have hcs := child_prop topSrcs (Or.inl hgr)
      cases hr2 : (stripNeg C.gates C.output).2 with
      | false =>
          obtain ⟨cnf, hevc, hw⟩ := pureAC0_depth2_branch hwf hpure true false topSrcs hcs fun x => by
            dsimp only [ACC0Circuit.eval]; rw [hev x, hr2]
            have hfx := acc0EvalGates_fixedpoint 2 C.varCount x C.gates hwf.2 _ hr_lt
            rw [hfx, hgr]; simp [ACC0GateOp.eval]
          exact Or.inl ⟨cnf, fun x => by simpa [outerEval] using hevc x, hw⟩
      | true =>
          obtain ⟨dnf, hevd, hw⟩ := pureAC0_depth2_branch hwf hpure false true topSrcs hcs fun x => by
            dsimp only [ACC0Circuit.eval]; rw [hev x, hr2]
            have hfx := acc0EvalGates_fixedpoint 2 C.varCount x C.gates hwf.2 _ hr_lt
            rw [hfx, hgr]; simp only [ACC0GateOp.eval, Bool.false_eq_true, ↓reduceIte]; rw [bool_not_all]
          exact Or.inr ⟨dnf, fun x => by simpa [outerEval] using hevd x, hw⟩
  | orGate topSrcs =>
      have hcs := child_prop topSrcs (Or.inr hgr)
      cases hr2 : (stripNeg C.gates C.output).2 with
      | false =>
          obtain ⟨dnf, hevd, hw⟩ := pureAC0_depth2_branch hwf hpure false false topSrcs hcs fun x => by
            dsimp only [ACC0Circuit.eval]; rw [hev x, hr2]
            have hfx := acc0EvalGates_fixedpoint 2 C.varCount x C.gates hwf.2 _ hr_lt
            rw [hfx, hgr]; simp [ACC0GateOp.eval]
          exact Or.inr ⟨dnf, fun x => by simpa [outerEval] using hevd x, hw⟩
      | true =>
          obtain ⟨cnf, hevc, hw⟩ := pureAC0_depth2_branch hwf hpure true true topSrcs hcs fun x => by
            dsimp only [ACC0Circuit.eval]; rw [hev x, hr2]
            have hfx := acc0EvalGates_fixedpoint 2 C.varCount x C.gates hwf.2 _ hr_lt
            rw [hfx, hgr]; simp only [ACC0GateOp.eval, ↓reduceIte]; rw [bool_not_any]
          exact Or.inl ⟨cnf, fun x => by simpa [outerEval] using hevc x, hw⟩

private theorem lookup_zipWith_all (op : Bool → Bool → Bool) (h0 : op false false = false)
    (x y : Word) (h : x.length = y.length) (k : Nat) :
    lookup (List.zipWith op x y) k = op (lookup x k) (lookup y k) := by
  by_cases hk : k < x.length
  · have hzl : k < (List.zipWith op x y).length := by simp [← h, hk]
    simp only [lookup, List.getElem?_eq_getElem hzl, List.getElem?_eq_getElem hk,
      List.getElem?_eq_getElem (h ▸ hk), Option.getD_some, List.getElem_zipWith]
  · have hzl : (List.zipWith op x y).length ≤ k := by simp [← h]; omega
    simp only [lookup, List.getElem?_eq_none hzl, List.getElem?_eq_none (by omega : x.length ≤ k),
      List.getElem?_eq_none (by omega : y.length ≤ k), Option.getD_none, h0]

private theorem term_eval_zipAnd (t : List KPTLit) {x y : Word} (h : x.length = y.length)
    (hx : t.all (·.eval x) = true) (hy : t.all (·.eval y) = true) :
    t.all (·.eval (List.zipWith (· && ·) x y)) = true := by
  rw [List.all_eq_true] at hx hy ⊢; intro l hl
  have h1 := hx l hl; have h2 := hy l hl
  cases l with
  | const _ => exact h1
  | var p v =>
      dsimp only [KPTLit.eval] at h1 h2 ⊢; rw [lookup_zipWith_all (· && ·) rfl x y h v]
      cases p <;> cases hxv : lookup x v <;> cases hyv : lookup y v <;> simp [hxv, hyv] at h1 h2 ⊢

private theorem clause_eval_zipOr (cl : List KPTLit) {x y : Word} (h : x.length = y.length)
    (hx : cl.any (·.eval x) = false) (hy : cl.any (·.eval y) = false) :
    cl.any (·.eval (List.zipWith (· || ·) x y)) = false := by
  simp only [Bool.eq_false_iff, ne_eq, List.any_eq_true] at hx hy ⊢
  rintro ⟨l, hl, hs⟩
  have h1 : l.eval x = false := Bool.eq_false_iff.mpr fun h' => hx ⟨l, hl, h'⟩
  have h2 : l.eval y = false := Bool.eq_false_iff.mpr fun h' => hy ⟨l, hl, h'⟩
  cases l with
  | const _ => exact absurd (h1.symm.trans hs) (by decide)
  | var p v =>
      dsimp only [KPTLit.eval] at h1 h2 hs; rw [lookup_zipWith_all (· || ·) rfl x y h v] at hs
      cases p <;> cases hxv : lookup x v <;> cases hyv : lookup y v <;> simp [hxv, hyv] at h1 h2 hs

private def setBitTrue (x : Word) (k : Nat) : Word :=
  (List.range x.length).map fun i => if i = k then true else lookup x i

private theorem lookup_setBitTrue {x : Word} {k : Nat} (hk : k < x.length) (i : Nat) :
    lookup (setBitTrue x k) i = if i = k then true else lookup x i := by
  by_cases hi : i < x.length
  · have hl : i < (setBitTrue x k).length := by simp [setBitTrue, hi]
    rw [lookup, List.getElem?_eq_getElem hl, Option.getD_some]; simp [setBitTrue]
  · have hl : (setBitTrue x k).length ≤ i := by simp [setBitTrue]; omega
    have hne : i ≠ k := by omega
    rw [lookup, List.getElem?_eq_none hl, Option.getD_none, lookup,
      List.getElem?_eq_none (by omega : x.length ≤ i), Option.getD_none]
    simp only [hne, ↓reduceIte]

private theorem mem_var_true_of_flip_true (cl : List KPTLit) {x : Word} {k : Nat}
    (hk : k < x.length) (hf : cl.any (·.eval x) = false)
    (ht : cl.any (·.eval (setBitTrue x k)) = true) : KPTLit.var true k ∈ cl := by
  simp only [Bool.eq_false_iff, ne_eq, List.any_eq_true] at hf; rw [List.any_eq_true] at ht
  obtain ⟨l, hl, hs⟩ := ht; have h1 : l.eval x = false := Bool.eq_false_iff.mpr fun h => hf ⟨l, hl, h⟩
  cases l with
  | const _ => exact absurd (h1.symm.trans hs) (by decide)
  | var p v =>
      dsimp only [KPTLit.eval] at h1 hs; rw [lookup_setBitTrue hk v] at hs
      by_cases hv : v = k
      · subst hv; cases p
        · simp at hs
        · exact hl
      · simp only [hv, ↓reduceIte] at hs; exact absurd (h1.symm.trans hs) (by decide)

private theorem cnf_false_clause {cnf : List (List KPTLit)} {x : Word}
    (h : (cnf.map (·.any (·.eval x))).all id = false) :
    ∃ cl ∈ cnf, cl.any (·.eval x) = false := by
  by_contra hall
  have ht : (cnf.map (·.any (·.eval x))).all id = true := by
    rw [List.all_eq_true]; rintro _ hm; obtain ⟨cl, hcl, rfl⟩ := List.mem_map.mp hm
    exact Bool.eq_true_of_not_eq_false fun hf => hall ⟨cl, hcl, hf⟩
  exact absurd (ht.symm.trans h) (by decide)

private theorem dnf_true_term {dnf : List (List KPTLit)} {x : Word}
    (h : (dnf.map (·.all (·.eval x))).any id = true) :
    ∃ t ∈ dnf, t.all (·.eval x) = true := by
  rw [List.any_eq_true] at h; obtain ⟨_, hm, ht⟩ := h
  obtain ⟨t, htd, rfl⟩ := List.mem_map.mp hm; exact ⟨t, htd, ht⟩

private theorem length_le_itemListWeight : ∀ xs : List (List KPTLit), xs.length ≤ itemListWeight xs
  | [] => Nat.zero_le _
  | a :: xs => by
      have ih := length_le_itemListWeight xs
      simp only [itemListWeight, List.length_cons, List.map_cons, List.sum_cons] at ih ⊢; omega

private theorem kpt_nodup_map_inj {α β : Type} {xs : List α} (hnd : xs.Nodup) (f : α → β)
    (hinj : ∀ a₁ ∈ xs, ∀ a₂ ∈ xs, f a₁ = f a₂ → a₁ = a₂) : (xs.map f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
      rw [List.nodup_cons] at hnd; rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hnd.2 fun b₁ hb₁ b₂ hb₂ =>
        hinj b₁ (List.mem_cons_of_mem _ hb₁) b₂ (List.mem_cons_of_mem _ hb₂)⟩
      rintro hm; obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hm
      exact hnd.1 ((hinj b (List.mem_cons_of_mem _ hb) a List.mem_cons_self hfb) ▸ hb)

private theorem kpt_grid_inj_le {β : Type} [DecidableEq β] {k : Nat} {ys : List β}
    (f : Nat → Nat → β) (hmem : ∀ a < k, ∀ b < k, f a b ∈ ys)
    (hinj : ∀ a₁ < k, ∀ b₁ < k, ∀ a₂ < k, ∀ b₂ < k, f a₁ b₁ = f a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂) :
    k * k ≤ ys.length := by
  by_cases hk : k = 0
  · subst hk; exact Nat.zero_le _
  · let g : Nat → β := fun i => f (i / k) (i % k)
    have hnd : ((List.range (k * k)).map g).Nodup :=
      kpt_nodup_map_inj List.nodup_range g fun i₁ hi₁ i₂ hi₂ heq => by
        rw [List.mem_range] at hi₁ hi₂
        have ⟨hd, hm⟩ := hinj (i₁ / k) (Nat.div_lt_of_lt_mul hi₁) (i₁ % k) (Nat.mod_lt _ (by omega))
          (i₂ / k) (Nat.div_lt_of_lt_mul hi₂) (i₂ % k) (Nat.mod_lt _ (by omega)) heq
        rw [← Nat.div_add_mod i₁ k, ← Nat.div_add_mod i₂ k, hd, hm]
    have hle := nodup_length_le hnd fun b hb => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb; rw [List.mem_range] at hi
      exact hmem _ (Nat.div_lt_of_lt_mul hi) _ (Nat.mod_lt _ (by omega))
    simpa [List.length_map, List.length_range] using hle

private theorem not_linear_of_quad_lb {L : Word → Bool}
    (h : ∀ {C : ACC0Circuit 2} {n : Nat}, 16 ≤ n → C.WellFormed → C.varCount = n → C.depth ≤ 2 →
      (∀ g ∈ C.gates, acc0GateIsPure g = true) → (∀ x ∈ wordsOfLen n, C.eval x = L x) →
      (n / 4) * (n / 4) ≤ 2 * acc0WireCount C) : ¬ InWLAC0AtDepth 2 L := by
  rintro ⟨A, C, hwf, hvc, hdep, hwc, hpure, hev⟩
  let m := 8 * A + 4; let n := 4 * m
  have hq := h (C := C n) (n := n) (by omega) (hwf n) (hvc n) (hdep n) (hpure n) (hev n)
  have hw := hwc n; dsimp only at hw; have hdiv : n / 4 = m := by dsimp only [n]; omega
  rw [hdiv] at hq
  have hle : m * m ≤ 2 * (A * (n + 1)) := by omega
  have h1 : m * m = 8 * A * m + 4 * m := by dsimp only [m]; rw [Nat.add_mul]
  have h2 : 2 * (A * (n + 1)) = 8 * A * m + 2 * A := by dsimp only [n]; ring
  rw [h1, h2] at hle; dsimp only [m] at hle; omega

/-- **Unconditional Depth-2 Quadratic Wire Lower Bound for `u2Word`:**
Every depth-`≤ 2` pure `AC⁰` circuit computing `u2Word` on inputs of length `n ≥ 16` requires
`(n / 4)² ≤ 2 · acc0WireCount C` wires (`Ω(n²)`). -/
theorem u2Word_depth2_wire_lb {C : ACC0Circuit 2} {n : Nat} (hn : 16 ≤ n) (hwf : C.WellFormed)
    (hvc : C.varCount = n) (hdep : C.depth ≤ 2) (hpure : ∀ g ∈ C.gates, acc0GateIsPure g = true)
    (hev : ∀ x ∈ wordsOfLen n, C.eval x = u2Word x) : (n / 4) * (n / 4) ≤ 2 * acc0WireCount C := by
  let m := n / 2; let k := m / 2
  have hk_eq : k = n / 4 := by dsimp only [k, m]; omega
  rcases pureAC0_depth2_decomp hwf hdep hpure with ⟨cnf, hevc, hw⟩ | ⟨dnf, hevd, hw⟩
  · let negW : Nat → Word := fun r => (List.range n).map fun p =>
      if p < 2 * m then (if p % 2 = 0 then decide (2 * r < p / 2) else decide (p / 2 < 2 * r)) else false
    have hneg_len : ∀ r, (negW r).length = n := fun r => by simp [negW]
    have hneg_lkp : ∀ r p, p < 2 * m → lookup (negW r) p =
        (if p % 2 = 0 then decide (2 * r < p / 2) else decide (p / 2 < 2 * r)) := fun r p hp => by
      have hp' : p < (negW r).length := by rw [hneg_len]; omega
      rw [lookup, List.getElem?_eq_getElem hp', Option.getD_some]; simp [negW, hp]
    have hneg_val : ∀ r, u2Word (negW r) = false := fun r => by
      rw [Bool.eq_false_iff]; intro ht; dsimp only [u2Word] at ht
      rw [hneg_len, List.any_eq_true] at ht
      obtain ⟨i, hi, ht⟩ := ht; rw [List.any_eq_true] at ht; obtain ⟨j, hj, hb⟩ := ht
      rw [List.mem_range] at hi hj; simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      have he : lookup (negW r) (2 * i) = true := hb.1.2
      have ho : lookup (negW r) (2 * j + 1) = true := hb.2
      rw [hneg_lkp r (2 * i) (by omega)] at he; rw [hneg_lkp r (2 * j + 1) (by omega)] at ho
      simp only [Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right _ (by decide : 0 < 2),
        decide_eq_true_eq] at he
      simp only [show (2 * j + 1) % 2 ≠ 0 from by omega, ↓reduceIte,
        show (2 * j + 1) / 2 = j from by omega, decide_eq_true_eq] at ho; omega
    have hex_cl : ∀ r < k, ∃ cl ∈ cnf, cl.any (·.eval (negW r)) = false := fun r _ =>
      cnf_false_clause (by rw [hevc, hev _ ((mem_wordsOfLen_iff n _).mpr (hneg_len r)), hneg_val r])
    let clOf : Nat → List KPTLit := fun r => if h : r < k then Classical.choose (hex_cl r h) else []
    have hcl_spec : ∀ r (hr : r < k), clOf r ∈ cnf ∧ (clOf r).any (·.eval (negW r)) = false :=
      fun r hr => by simp only [clOf, hr, ↓reduceDIte]; exact Classical.choose_spec (hex_cl r hr)
    have hflip_mem : ∀ r (hr : r < k) (p : Nat), p < n → u2Word (setBitTrue (negW r) p) = true →
        KPTLit.var true p ∈ clOf r := fun r hr p hp hu => by
      have hfl : (setBitTrue (negW r) p).length = n := by simp [setBitTrue, hneg_len]
      have hce := hevc (setBitTrue (negW r) p)
      rw [hev _ ((mem_wordsOfLen_iff n _).mpr hfl), hu, List.all_eq_true] at hce
      exact mem_var_true_of_flip_true (clOf r) (by rw [hneg_len]; exact hp) (hcl_spec r hr).2
        (hce _ (List.mem_map.mpr ⟨clOf r, (hcl_spec r hr).1, rfl⟩))
    have hcl_even : ∀ r (hr : r < k) (a : Nat), a < 2 * r → KPTLit.var true (2 * a) ∈ clOf r :=
      fun r hr a ha => by
        apply hflip_mem r hr (2 * a) (by omega); dsimp only [u2Word]
        rw [show (setBitTrue (negW r) (2 * a)).length = n from by simp [setBitTrue, hneg_len],
          List.any_eq_true]
        refine ⟨a, List.mem_range.mpr (by omega), List.any_eq_true.mpr ⟨a, List.mem_range.mpr (by omega), ?_⟩⟩
        have h1 : lookup (setBitTrue (negW r) (2 * a)) (2 * a) = true := by
          rw [lookup_setBitTrue (by rw [hneg_len]; omega)]; simp
        have h2 : lookup (setBitTrue (negW r) (2 * a)) (2 * a + 1) = true := by
          rw [lookup_setBitTrue (by rw [hneg_len]; omega)]
          simp only [show 2 * a + 1 ≠ 2 * a from by omega, ↓reduceIte, hneg_lkp r (2 * a + 1) (by omega),
            show (2 * a + 1) % 2 ≠ 0 from by omega, show (2 * a + 1) / 2 = a from by omega, decide_eq_true ha]
        change (decide (a ≤ a) && lookup _ (2 * a) && lookup _ (2 * a + 1)) = true; simp [h1, h2]
    have hcl_odd : ∀ r (hr : r < k) (b : Nat), 2 * r < b → b < m →
        KPTLit.var true (2 * b + 1) ∈ clOf r := fun r hr b hrb hbm => by
      apply hflip_mem r hr (2 * b + 1) (by omega); dsimp only [u2Word]
      rw [show (setBitTrue (negW r) (2 * b + 1)).length = n from by simp [setBitTrue, hneg_len],
        List.any_eq_true]
      refine ⟨b, List.mem_range.mpr hbm, List.any_eq_true.mpr ⟨b, List.mem_range.mpr hbm, ?_⟩⟩
      have h1 : lookup (setBitTrue (negW r) (2 * b + 1)) (2 * b) = true := by
        rw [lookup_setBitTrue (by rw [hneg_len]; omega)]
        simp only [show 2 * b ≠ 2 * b + 1 from by omega, ↓reduceIte, hneg_lkp r (2 * b) (by omega),
          Nat.mul_mod_right, Nat.mul_div_right _ (by decide : 0 < 2), decide_eq_true hrb]
      have h2 : lookup (setBitTrue (negW r) (2 * b + 1)) (2 * b + 1) = true := by
        rw [lookup_setBitTrue (by rw [hneg_len]; omega)]; simp
      change (decide (b ≤ b) && lookup _ (2 * b) && lookup _ (2 * b + 1)) = true; simp [h1, h2]
    have hcl_len : ∀ r (hr : r < k), k ≤ (clOf r).length := fun r hr => by
      let idx : Nat → KPTLit := fun t =>
        if t < 2 * r then KPTLit.var true (2 * t) else KPTLit.var true (2 * (t + 1) + 1)
      have hnd : ((List.range (m - 1)).map idx).Nodup :=
        kpt_nodup_map_inj List.nodup_range idx fun t₁ _ t₂ _ heq => by
          dsimp only [idx] at heq; split_ifs at heq <;> (injection heq with _ hv; omega)
      have hle := nodup_length_le hnd fun l hl => by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hl; rw [List.mem_range] at ht; dsimp only [idx]
        split_ifs with hlt
        · exact hcl_even r hr t hlt
        · exact hcl_odd r hr (t + 1) (by omega) (by omega)
      simp only [List.length_map, List.length_range] at hle; omega
    have hcl_nodup : ((List.range k).map clOf).Nodup :=
      kpt_nodup_map_inj List.nodup_range clOf fun r₁ hr₁ r₂ hr₂ heq => by
        rw [List.mem_range] at hr₁ hr₂
        have hlt_ne : ∀ a b, a < b → b < k → clOf a ≠ clOf b := fun a b hab hbk h => by
          have hm := hcl_even b hbk (2 * a + 1) (by omega); rw [← h] at hm
          have hf := (hcl_spec a (lt_trans hab hbk)).2; simp only [Bool.eq_false_iff, ne_eq, List.any_eq_true] at hf
          apply hf ⟨KPTLit.var true (2 * (2 * a + 1)), hm, ?_⟩
          dsimp only [KPTLit.eval]; rw [hneg_lkp a (2 * (2 * a + 1)) (by omega)]
          simp [Nat.mul_mod_right]
        by_contra hne; rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · exact hlt_ne r₁ r₂ hlt hr₂ heq
        · exact hlt_ne r₂ r₁ hgt hr₁ heq.symm
    have hsum_le := nodup_map_sum_le (fun cl : List KPTLit => max 1 cl.length) hcl_nodup fun cl hcl => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hcl; exact (hcl_spec r (List.mem_range.mp hr)).1
    have hlb : k * k ≤ (((List.range k).map clOf).map fun cl => max 1 cl.length).sum := by
      rw [List.map_map]
      suffices ∀ xs : List Nat, (∀ r ∈ xs, r < k) → xs.length * k ≤
          (xs.map ((fun cl : List KPTLit => max 1 cl.length) ∘ clOf)).sum by
        simpa [List.length_range] using this (List.range k) fun r hr => List.mem_range.mp hr
      intro xs; induction xs with
      | nil => intro _; simp
      | cons r xs ih =>
          intro hxs; simp only [List.length_cons, Nat.succ_mul, List.map_cons, List.sum_cons, Function.comp_apply]
          have := hcl_len r (hxs r List.mem_cons_self)
          have := ih fun q hq => hxs q (List.mem_cons_of_mem _ hq); omega
    rw [← hk_eq]; exact le_trans hlb (le_trans hsum_le hw)
  · let posW : Nat → Nat → Word := fun a b =>
      (List.range n).map fun p => decide (p = 2 * a ∨ p = 2 * (k + b) + 1)
    have hpos_len : ∀ a b, (posW a b).length = n := fun _ _ => by simp [posW]
    have hpos_lkp : ∀ a b p, p < n → lookup (posW a b) p = decide (p = 2 * a ∨ p = 2 * (k + b) + 1) :=
      fun a b p hp => by
        have hp' : p < (posW a b).length := by rw [hpos_len]; exact hp
        rw [lookup, List.getElem?_eq_getElem hp', Option.getD_some]; simp [posW]
    have hex_t : ∀ a < k, ∀ b < k, ∃ t ∈ dnf, t.all (·.eval (posW a b)) = true := fun a ha b hb =>
      dnf_true_term (by
        rw [hevd, hev _ ((mem_wordsOfLen_iff n _).mpr (hpos_len a b))]
        dsimp only [u2Word]; rw [hpos_len, List.any_eq_true]
        refine ⟨a, List.mem_range.mpr (by omega), List.any_eq_true.mpr ⟨k + b, List.mem_range.mpr (by omega), ?_⟩⟩
        change (decide (a ≤ k + b) && lookup (posW a b) (2 * a) && lookup (posW a b) (2 * (k + b) + 1)) = true
        rw [hpos_lkp a b (2 * a) (by omega), hpos_lkp a b (2 * (k + b) + 1) (by omega)]; simp; omega)
    let tOf : Nat → Nat → List KPTLit := fun a b =>
      if h : a < k ∧ b < k then Classical.choose (hex_t a h.1 b h.2) else []
    have ht_spec : ∀ a b (ha : a < k) (hb : b < k), tOf a b ∈ dnf ∧ (tOf a b).all (·.eval (posW a b)) = true :=
      fun a b ha hb => by simp only [tOf, ha, hb, and_self, ↓reduceDIte]; exact Classical.choose_spec (hex_t a ha b hb)
    have hcard : k * k ≤ dnf.length := kpt_grid_inj_le tOf (fun a ha b hb => (ht_spec a b ha hb).1)
      fun a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ heq => by
        let z := List.zipWith (· && ·) (posW a₁ b₁) (posW a₂ b₂)
        have hzl : z.length = n := by simp [z, hpos_len]
        have htz : (tOf a₁ b₁).all (·.eval z) = true := term_eval_zipAnd (tOf a₁ b₁) (by rw [hpos_len, hpos_len])
          (ht_spec a₁ b₁ ha₁ hb₁).2 (heq ▸ (ht_spec a₂ b₂ ha₂ hb₂).2)
        have huz : u2Word z = true := by
          rw [← hev z ((mem_wordsOfLen_iff n z).mpr hzl), ← hevd z, List.any_eq_true]
          exact ⟨true, List.mem_map.mpr ⟨tOf a₁ b₁, (ht_spec a₁ b₁ ha₁ hb₁).1, htz⟩, rfl⟩
        dsimp only [u2Word] at huz; rw [hzl, List.any_eq_true] at huz
        obtain ⟨i, hi, huz⟩ := huz; rw [List.any_eq_true] at huz; obtain ⟨j, hj, hb⟩ := huz
        rw [List.mem_range] at hi hj; simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
        have he : lookup z (2 * i) = true := hb.1.2
        have ho : lookup z (2 * j + 1) = true := hb.2
        rw [lookup_zipWith_all (· && ·) rfl _ _ (by rw [hpos_len, hpos_len]),
          hpos_lkp a₁ b₁ (2 * i) (by omega), hpos_lkp a₂ b₂ (2 * i) (by omega)] at he
        rw [lookup_zipWith_all (· && ·) rfl _ _ (by rw [hpos_len, hpos_len]),
          hpos_lkp a₁ b₁ (2 * j + 1) (by omega), hpos_lkp a₂ b₂ (2 * j + 1) (by omega)] at ho
        simp only [Bool.and_eq_true, decide_eq_true_eq] at he ho; omega
    rw [← hk_eq]; exact le_trans hcard (le_trans (length_le_itemListWeight dnf) hw)

/-- `u2Word` is NOT computable by depth-2 wire-linear pure `AC⁰` circuits. -/
theorem u2Word_not_in_wlac0_depth2 : ¬ InWLAC0AtDepth 2 u2Word :=
  not_linear_of_quad_lb u2Word_depth2_wire_lb

/-- **Unconditional Depth-2 Quadratic Wire Lower Bound for `pairSplit`:**
Every depth-`≤ 2` pure `AC⁰` circuit computing `pairSplit` on inputs of length `n ≥ 16` requires
`(n / 4)² ≤ 2 · acc0WireCount C` wires (`Ω(n²)`). -/
theorem pairSplit_depth2_wire_lb {C : ACC0Circuit 2} {n : Nat} (hn : 16 ≤ n) (hwf : C.WellFormed)
    (hvc : C.varCount = n) (hdep : C.depth ≤ 2) (hpure : ∀ g ∈ C.gates, acc0GateIsPure g = true)
    (hev : ∀ x ∈ wordsOfLen n, C.eval x = pairSplit x) : (n / 4) * (n / 4) ≤ 2 * acc0WireCount C := by
  let m := n / 4
  have hm4 : 4 ≤ m := by dsimp only [m]; omega
  rcases pureAC0_depth2_decomp hwf hdep hpure with ⟨cnf, hevc, hw⟩ | ⟨dnf, hevd, hw⟩
  · let negP : Word → Word := fun u => (List.range n).map fun p =>
      if p < 2 * m then (if p % 2 = 0 then lookup u (p / 2) else !(lookup u (p / 2)))
      else decide (p < 4 * m)
    have hnp_len : ∀ u, (negP u).length = n := fun _ => by simp [negP]
    have hnp_lkp : ∀ u p, p < n → lookup (negP u) p =
        (if p < 2 * m then (if p % 2 = 0 then lookup u (p / 2) else !(lookup u (p / 2)))
         else decide (p < 4 * m)) := fun u p hp => by
      have hp' : p < (negP u).length := by rw [hnp_len]; exact hp
      rw [lookup, List.getElem?_eq_getElem hp', Option.getD_some]; simp [negP]
    have hex_cl : ∀ u ∈ wordsOfLen m, ∃ cl ∈ cnf, cl.any (·.eval (negP u)) = false := fun u _ =>
      cnf_false_clause (by
        rw [hevc, hev _ ((mem_wordsOfLen_iff n _).mpr (hnp_len u))]
        dsimp only [pairSplit]; rw [hnp_len, Bool.and_eq_false_iff]; left
        simp only [Bool.eq_false_iff, ne_eq, List.any_eq_true]
        rintro ⟨i, hi, hb⟩; rw [List.mem_range] at hi; simp only [Bool.and_eq_true] at hb
        have h1 : lookup (negP u) (2 * i) = true := hb.1
        have h2 : lookup (negP u) (2 * i + 1) = true := hb.2
        rw [hnp_lkp u (2 * i) (by omega)] at h1; rw [hnp_lkp u (2 * i + 1) (by omega)] at h2
        simp only [show 2 * i < 2 * m from by omega, show 2 * i + 1 < 2 * m from by omega, ↓reduceIte,
          Nat.mul_mod_right, show (2 * i + 1) % 2 ≠ 0 from by omega,
          Nat.mul_div_right _ (by decide : 0 < 2), show (2 * i + 1) / 2 = i from by omega] at h1 h2
        rw [h1] at h2; cases h2)
    let clOf : Word → List KPTLit := fun u => if h : u ∈ wordsOfLen m then Classical.choose (hex_cl u h) else []
    have hcl_spec : ∀ u (hu : u ∈ wordsOfLen m), clOf u ∈ cnf ∧ (clOf u).any (·.eval (negP u)) = false :=
      fun u hu => by simp only [clOf, hu, ↓reduceDIte]; exact Classical.choose_spec (hex_cl u hu)
    have hnd : ((wordsOfLen m).map clOf).Nodup :=
      kpt_nodup_map_inj (ConstructiveKarpLipton.wordsOfLen_nodup m) clOf fun u₁ hu₁ u₂ hu₂ heq => by
        by_contra hne
        have hl1 : u₁.length = m := (mem_wordsOfLen_iff m u₁).mp hu₁
        have hl2 : u₂.length = m := (mem_wordsOfLen_iff m u₂).mp hu₂
        have hex_i : ∃ i < m, lookup u₁ i ≠ lookup u₂ i := by
          by_contra hall; apply hne
          apply List.ext_getElem (hl1.trans hl2.symm); intro i h1 h2
          have hi : lookup u₁ i = lookup u₂ i := by
            by_contra hd; exact hall ⟨i, hl1 ▸ h1, hd⟩
          simp only [lookup, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.getD_some] at hi
          exact hi
        obtain ⟨i, hi, hdiff⟩ := hex_i
        let z := List.zipWith (· || ·) (negP u₁) (negP u₂)
        have hzl : z.length = n := by simp [z, hnp_len]
        have hcz : (clOf u₁).any (·.eval z) = false := clause_eval_zipOr (clOf u₁) (by rw [hnp_len, hnp_len])
          (hcl_spec u₁ hu₁).2 (heq ▸ (hcl_spec u₂ hu₂).2)
        have hpz : pairSplit z = true := by
          dsimp only [pairSplit]; rw [hzl, Bool.and_eq_true, List.any_eq_true, List.any_eq_true]
          refine ⟨⟨i, List.mem_range.mpr hi, ?_⟩, ⟨0, List.mem_range.mpr (by omega), ?_⟩⟩
          · change (lookup z (2 * i) && lookup z (2 * i + 1)) = true
            rw [lookup_zipWith_all (· || ·) rfl _ _ (by rw [hnp_len, hnp_len]),
              lookup_zipWith_all (· || ·) rfl _ _ (by rw [hnp_len, hnp_len]),
              hnp_lkp u₁ (2 * i) (by omega), hnp_lkp u₂ (2 * i) (by omega),
              hnp_lkp u₁ (2 * i + 1) (by omega), hnp_lkp u₂ (2 * i + 1) (by omega)]
            simp only [show 2 * i < 2 * m from by omega, show 2 * i + 1 < 2 * m from by omega, ↓reduceIte,
              Nat.mul_mod_right, show (2 * i + 1) % 2 ≠ 0 from by omega,
              Nat.mul_div_right _ (by decide : 0 < 2), show (2 * i + 1) / 2 = i from by omega]
            cases h1 : lookup u₁ i <;> cases h2 : lookup u₂ i <;> simp_all
          · change (lookup z (2 * m + 2 * 0) && lookup z (2 * m + 2 * 0 + 1)) = true
            rw [Nat.mul_zero, Nat.add_zero, lookup_zipWith_all (· || ·) rfl _ _ (by rw [hnp_len, hnp_len]),
              lookup_zipWith_all (· || ·) rfl _ _ (by rw [hnp_len, hnp_len]),
              hnp_lkp u₁ (2 * m) (by omega), hnp_lkp u₁ (2 * m + 1) (by omega)]
            simp [show ¬(2 * m + 1 < 2 * m) from by omega,
              show 2 * m < 4 * m from by omega, show 2 * m + 1 < 4 * m from by omega]
        have hce := hevc z; rw [hev z ((mem_wordsOfLen_iff n z).mpr hzl), hpz, List.all_eq_true] at hce
        exact absurd (hcz.symm.trans (hce _ (List.mem_map.mpr ⟨clOf u₁, (hcl_spec u₁ hu₁).1, rfl⟩))) (by decide)
    have hpow_le : 2 ^ m ≤ cnf.length := by
      have hle := nodup_length_le hnd fun cl hcl => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hcl; exact (hcl_spec u hu).1
      simpa [List.length_map, ConstructiveKarpLipton.wordsOfLen_length] using hle
    have hsq_pow : ∀ t, 4 ≤ t → t * t ≤ 2 ^ t := fun t ht => by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' ht
      induction r with
      | zero => decide
      | succ r ih =>
          have h1 : (r + 1 + 4) * (r + 1 + 4) = (r + 4) * (r + 4) + 2 * (r + 4) + 1 := by ring
          have h2 : 2 * (r + 4) + 1 ≤ (r + 4) * (r + 4) := by
            have := Nat.mul_le_mul_right (r + 4) (by omega : 3 ≤ r + 4); omega
          rw [h1, show r + 1 + 4 = (r + 4) + 1 from by omega, Nat.pow_succ]; omega
    exact le_trans (hsq_pow m hm4) (le_trans hpow_le (le_trans (length_le_itemListWeight cnf) hw))
  · let posP : Nat → Nat → Word := fun a b => (List.range n).map fun p =>
      decide (p = 2 * a ∨ p = 2 * a + 1 ∨ p = 2 * m + 2 * b ∨ p = 2 * m + 2 * b + 1)
    have hpp_len : ∀ a b, (posP a b).length = n := fun _ _ => by simp [posP]
    have hpp_lkp : ∀ a b p, p < n → lookup (posP a b) p =
        decide (p = 2 * a ∨ p = 2 * a + 1 ∨ p = 2 * m + 2 * b ∨ p = 2 * m + 2 * b + 1) := fun a b p hp => by
      have hp' : p < (posP a b).length := by rw [hpp_len]; exact hp
      rw [lookup, List.getElem?_eq_getElem hp', Option.getD_some]; simp [posP]
    have hex_t : ∀ a < m, ∀ b < m, ∃ t ∈ dnf, t.all (·.eval (posP a b)) = true := fun a ha b hb =>
      dnf_true_term (by
        rw [hevd, hev _ ((mem_wordsOfLen_iff n _).mpr (hpp_len a b))]
        dsimp only [pairSplit]; rw [hpp_len, Bool.and_eq_true, List.any_eq_true, List.any_eq_true]
        refine ⟨⟨a, List.mem_range.mpr ha, ?_⟩, ⟨b, List.mem_range.mpr hb, ?_⟩⟩
        · change (lookup _ (2 * a) && lookup _ (2 * a + 1)) = true
          rw [hpp_lkp a b (2 * a) (by omega), hpp_lkp a b (2 * a + 1) (by omega)]; simp
        · change (lookup _ (2 * m + 2 * b) && lookup _ (2 * m + 2 * b + 1)) = true
          rw [hpp_lkp a b (2 * m + 2 * b) (by omega), hpp_lkp a b (2 * m + 2 * b + 1) (by omega)]; simp)
    let tOf : Nat → Nat → List KPTLit := fun a b =>
      if h : a < m ∧ b < m then Classical.choose (hex_t a h.1 b h.2) else []
    have ht_spec : ∀ a b (ha : a < m) (hb : b < m), tOf a b ∈ dnf ∧ (tOf a b).all (·.eval (posP a b)) = true :=
      fun a b ha hb => by simp only [tOf, ha, hb, and_self, ↓reduceDIte]; exact Classical.choose_spec (hex_t a ha b hb)
    have hcard : m * m ≤ dnf.length := kpt_grid_inj_le tOf (fun a ha b hb => (ht_spec a b ha hb).1)
      fun a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ heq => by
        let z := List.zipWith (· && ·) (posP a₁ b₁) (posP a₂ b₂)
        have hzl : z.length = n := by simp [z, hpp_len]
        have htz : (tOf a₁ b₁).all (·.eval z) = true := term_eval_zipAnd (tOf a₁ b₁) (by rw [hpp_len, hpp_len])
          (ht_spec a₁ b₁ ha₁ hb₁).2 (heq ▸ (ht_spec a₂ b₂ ha₂ hb₂).2)
        have hpz : pairSplit z = true := by
          rw [← hev z ((mem_wordsOfLen_iff n z).mpr hzl), ← hevd z, List.any_eq_true]
          exact ⟨true, List.mem_map.mpr ⟨tOf a₁ b₁, (ht_spec a₁ b₁ ha₁ hb₁).1, htz⟩, rfl⟩
        dsimp only [pairSplit] at hpz; rw [hzl, Bool.and_eq_true, List.any_eq_true, List.any_eq_true] at hpz
        obtain ⟨⟨i, hi, hbi⟩, ⟨j, hj, hbj⟩⟩ := hpz
        rw [List.mem_range] at hi hj; simp only [Bool.and_eq_true] at hbi hbj
        have h1 : lookup z (2 * i) = true := hbi.1; have h2 : lookup z (2 * m + 2 * j) = true := hbj.1
        rw [lookup_zipWith_all (· && ·) rfl _ _ (by rw [hpp_len, hpp_len]),
          hpp_lkp a₁ b₁ (2 * i) (by omega), hpp_lkp a₂ b₂ (2 * i) (by omega)] at h1
        rw [lookup_zipWith_all (· && ·) rfl _ _ (by rw [hpp_len, hpp_len]),
          hpp_lkp a₁ b₁ (2 * m + 2 * j) (by omega), hpp_lkp a₂ b₂ (2 * m + 2 * j) (by omega)] at h2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2; omega
    exact le_trans hcard (le_trans (length_le_itemListWeight dnf) hw)

/-- `pairSplit` is NOT computable by depth-2 wire-linear pure `AC⁰` circuits. -/
theorem pairSplit_not_in_wlac0_depth2 : ¬ InWLAC0AtDepth 2 pairSplit :=
  not_linear_of_quad_lb pairSplit_depth2_wire_lb

/-- **Unconditional Depth-2 vs. Depth-3 Wire-Linear Separation:** `WLAC⁰_2 ⊊ WLAC⁰_3` witnessed by
`pairSplit`. -/
theorem wlac0_depth2_strict_subset_depth3 :
    (∀ L : Word → Bool, InWLAC0AtDepth 2 L → InWLAC0AtDepth 3 L) ∧
    ∃ L : Word → Bool, InWLAC0AtDepth 3 L ∧ ¬ InWLAC0AtDepth 2 L :=
  ⟨fun _ ⟨A, C, hwf, hvc, hdep, hwc, hp, hev⟩ =>
     ⟨A, C, hwf, hvc, fun n => le_trans (hdep n) (by decide), hwc, hp, hev⟩,
   ⟨pairSplit, pairSplit_in_wlac0_depth3, pairSplit_not_in_wlac0_depth2⟩⟩

/-! ## Section 4: KPT '05 Depth-`2d` Wire-Elimination Principle & Conditional Consequences -/

/-- **Koucký–Pudlák–Thérien (`2005`) Depth-`2d` Wire-Elimination Principle:**
Packages the three depth-`2d` wire-elimination lower bounds from Koucký, Pudlák, and Thérien
(*STOC 2005*, `doi:10.1145/1060590.1060629`) beyond the unconditionally proved depth-2 quadratic
barrier (`u2Word_depth2_wire_lb`, `pairSplit_depth2_wire_lb`):
1. Depth-`2d` pure `AC⁰` circuits for `d1_3_word` require `Ω(n · λ_d(n))` wires;
2. No constant-depth wire-linear pure `AC⁰` family computes `kB2Word`;
3. Strict constant-depth hierarchy `InWLAC0AtDepth (2 * d) ⊊ InWLAC0AtDepth (2 * d + 2)`. -/
def KPTWireEliminationPrinciple : Prop :=
  (∀ d ≥ 1, ∃ c ≥ 1, ∃ n₀ : Nat, ∀ n ≥ n₀, ∀ C : ACC0Circuit 2,
    C.WellFormed → C.varCount = n → C.depth ≤ 2 * d →
    (∀ g ∈ C.gates, acc0GateIsPure g = true) →
    (∀ x ∈ wordsOfLen n, C.eval x = d1_3_word x) →
    (n + 1) * lambdaInv d n ≤ c * (acc0WireCount C + 1)) ∧
  (∀ d : Nat, ¬ InWLAC0AtDepth (2 * d) kB2Word) ∧
  (∀ d : Nat, ∃ L : Word → Bool, InWLAC0AtDepth (2 * d + 2) L ∧ ¬ InWLAC0AtDepth (2 * d) L)

/-- Under `KPTWireEliminationPrinciple`, `d1_3_word ∉ InWLAC0`. -/
theorem kpt05_d1_3_not_in_wlac0 (hKPT : KPTWireEliminationPrinciple) : ¬ InWLAC0 d1_3_word := by
  rintro ⟨d, A, C, hwf, hvc, hdep, hwc, hp, hev⟩
  let d' := max 1 d
  obtain ⟨c, hc, n₀, hlb⟩ := hKPT.1 d' (Nat.le_max_left 1 d)
  obtain ⟨n₁, hlam₁⟩ := lambdaInv_unbounded d' (c * (A + 1) + 1)
  let n := max n₀ n₁
  have hlam : c * (A + 1) + 1 ≤ lambdaInv d' n :=
    le_trans hlam₁ (lambdaInv_mono_n d' (Nat.le_max_right n₀ n₁))
  have h1 := hlb n (Nat.le_max_left n₀ n₁) (C n) (hwf n) (hvc n)
    (le_trans (hdep n) (by dsimp only [d']; omega)) (hp n) (hev n)
  have h2 : acc0WireCount (C n) + 1 ≤ (A + 1) * (n + 1) := by
    have hwn := hwc n; dsimp only at hwn; rw [Nat.add_mul, Nat.one_mul]; omega
  have h3 : (n + 1) * (c * (A + 1) + 1) ≤ c * ((A + 1) * (n + 1)) :=
    le_trans (Nat.mul_le_mul_left (n + 1) hlam) (le_trans h1 (Nat.mul_le_mul_left c h2))
  have h4 : c * ((A + 1) * (n + 1)) = (n + 1) * (c * (A + 1)) := by ring
  rw [h4, Nat.mul_add, Nat.mul_one] at h3; omega

/-- Under `KPTWireEliminationPrinciple`, `kB2Word ∉ InWLAC0`. -/
theorem kpt05_kB2_not_in_wlac0 (hKPT : KPTWireEliminationPrinciple) : ¬ InWLAC0 kB2Word := by
  rintro ⟨d, A, C, hwf, hvc, hdep, hwc, hp, hev⟩
  exact hKPT.2.1 d ⟨A, C, hwf, hvc, fun n => le_trans (hdep n) (by omega), hwc, hp, hev⟩

/-- Under `KPTWireEliminationPrinciple`, `WLAC⁰` has a strict constant-depth hierarchy. -/
theorem kpt05_strict_depth_hierarchy (hKPT : KPTWireEliminationPrinciple) :
    ∀ d : Nat, ∃ L : Word → Bool, InWLAC0AtDepth (2 * d + 2) L ∧ ¬ InWLAC0AtDepth (2 * d) L :=
  hKPT.2.2

/-- Given `KPTWireEliminationPrinciple` and `InPureAC0 kB2Word`, `WLAC⁰` is strictly contained in
pure `AC⁰` (`InWLAC0 ⊊ InPureAC0`). -/
theorem kpt05_wlac0_strict_subset_pure_ac0_of (hKPT : KPTWireEliminationPrinciple)
    (hkAC0 : InPureAC0 kB2Word) :
    (∀ L : Word → Bool, InWLAC0 L → InPureAC0 L) ∧
    ∃ L : Word → Bool, InPureAC0 L ∧ ¬ InWLAC0 L :=
  ⟨fun _ => inWLAC0_implies_inPureAC0, ⟨kB2Word, hkAC0, kpt05_kB2_not_in_wlac0 hKPT⟩⟩

end PNP.KPT05WireLinearAC0LowerBoundCore
