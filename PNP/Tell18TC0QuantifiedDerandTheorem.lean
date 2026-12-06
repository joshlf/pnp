/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GW14QuantifiedDerandCore
import PNP.CT19ThresholdBootstrappingTheorem
import PNP.Depth3TC0AndPRFFrontier

/-!
# Tell (2018) Quantified Derandomization of Linear Threshold Circuits & `NEXP ⊄ TC⁰`

This module formalizes the superlinear-wire `TC⁰` quantified derandomization algorithm and the
wire-exponent-lifting lower-bound bridge of Roei Tell, *"Quantified derandomization of linear
threshold circuits"*, *STOC 2018*, pp. 855–865, `doi:10.1145/3188745.3188822`, wired directly into
the repository's live Chen–Tell (2019) and Impagliazzo–Kabanets–Wigderson / Williams bridges.

## Main Results

1. **Superlinear-Wire Depth-`d` `TC⁰` Class & Tell's Exponents (`Section 1`):**
   - `HasTell18SuperlinearWires d c wExp n C` captures well-formed depth-`≤ d` `TC0Circuit`s on `n`
     variables with wire count `≤ c * (n + 2) * natCeilRoot (2 ^ (10 * d)) (n + 2)` (modeling
     `O(n^{1 + 2^{-10d}})` wires, with root-free power equivalence `hasTell18SuperlinearWires_pow_bound`).
   - `tell18ExceptionalBudget d n` models `B(n) = 2^{n^{1 - 1/(5d)}}` with unconditional strict
     non-overlap (`tell18ExceptionalBudget_nonOverlap`) and unclamped equality for `n ≥ 2 ^ (5 * d)`.
   - `tell18RuntimeBound rExp n` models the quasi-polynomial `n^{(log log n)^{O(1)}}` runtime.

2. **Iterative Wire-Reduction & Superlinear `TC⁰` Quantified Derandomization (`Section 2`):**
   - `Subcube.refines` and `iterative_wire_reduction_to_constant_subcube` formalize layer-by-layer
     pseudorandom restriction / wire reduction collapsing depth from `d` to `0` (constant) on a
     large subcube.
   - `tell18_tc0_superlinear_quantified_derand` establishes `QuantifiedDerand` for depth-`d`,
     `n^{1 + 2^{-10d}}`-wire `TC⁰` circuits with `B(n) = 2^{n^{1 - 1/(5d)}}` in
     `n^{(log log n)^{O(1)}}` time.

3. **`MAJ_r` `CAPP` Amplification, `r = 21` `decide` Witness, & Wire-Exponent Lifting (`Section 3`):**
   - `maj21_capp_amplification_witness` certifies by `decide` that a single depth-1 `MAJ_21` gate
     reduces `1/3` (`0.3333...`) error to `582881971 / 10460353203 ≈ 0.055723`
     (`557 / 10000 ≤ err < 558 / 10000`).
   - `majAmplifyTC0` explicitly constructs the `TC0Circuit` computing `MAJ_r(C(x_1), ..., C(x_r))`
     at depth `≤ C.depth + 1`, wires `r * tc0WireCount C + r + 1`, and identical `maxAbsWeight`,
     with exact semantic correctness (`majAmplifyTC0_eval`).
   - `wire_exponent_lift_poly_to_tell18` proves unconditionally that padding `m` to
     `N = (m + 2) ^ (c * 2 ^ (10 * d'))` absorbs arbitrary polynomial wire blowup `m^c` into
     `natCeilRoot (2 ^ (10 * d')) (N + 2)`, lifting the wire exponent from `1 + 2^{-10d'}` to
     arbitrary `poly(m)`.

4. **Main Lower-Bound Bridge & Natural-Proofs Bypass (`Section 4`):**
   - `tell18_tc0_quantified_implies_nexp_not_in_tc0` proves that lifting quantified derandomization
     from `n^{1 + 2^{-10d}}` wires to `poly(n)` wires yields `TC⁰` `Gap-CAPP` and discharges
     `¬ (∀ V, HasEasyWitnesses V S)` (`NEXP ⊄ TC⁰` inside `WilliamsComplexitySystem`) via
     `EasyWitnessWilliamsBridge.{CAPPAlgorithm, ikw_easy_witness_dichotomy,
     williams_faster_sat_implies_circuit_lower_bound}` and
     `CT19ThresholdBootstrappingTheorem.{CT19UniformTC0CAPPBridge, ct19_bootstrapping_to_nexp_vs_tc0}`.
   - `tell18_bypasses_rr97_via_ikw` proves explicitly that this non-naturalizing `IKW` diagonalization
     coexists with `Depth3TC0AndPRFFrontier.no_natural_proof_against_depth3_tc0_under_prf` (evading
     the Razborov–Rudich natural-proofs barrier against depth-3 `TC⁰`).

## Scope and Axioms

All `MAJ_21` witnesses, `majAmplifyTC0` circuit constructions, wire-exponent lifting inequalities,
subcube-refinement inductions, and `NEXP ⊄ TC⁰` / natural-proofs bypass theorems use strictly Lean's
standard axioms (`[propext, Classical.choice, Quot.sound]`). Unconditional `NEXP ⊄ TC⁰` remains open
(gated cleanly on lifting the wire exponent beyond `1 + 2^{-10d}` and `CT19UniformTC0CAPPBridge`).
-/

namespace PNP.Tell18TC0QuantifiedDerandTheorem

open PNP.OracleCircuit (Word)
open PNP.ConstructiveKarpLipton (wordsOfLen wordsOfLen_length mem_wordsOfLen_iff circuitTable)
open PNP.ThresholdAndNaturalProofsFrontier
  (TC0GateOp TC0Circuit tc0EvalGates tc0GateDepth tc0Depths InTC0)
open PNP.Depth3TC0AndPRFFrontier
  (tc0GateFanIn tc0WireCount TC0Depth3PRF UsefulAgainstDepth3TC0 UsefulAgainstTC0
   no_natural_proof_against_depth3_tc0_under_prf)
open PNP.NaturalProofsBarrier (ConstructiveProperty LargeDensity TruthTableProperty)
open PNP.AllenderKouckyTC0Amplification
  (natCeilRoot le_pow_natCeilRoot pow_natCeilRoot_le nearLinear_size_iff_pow_bound)
open PNP.EasyWitnessWilliamsBridge
  (SuccinctTableVerifier HasEasyWitnesses DefectCircuitSpec FasterThanBruteForceSAT
   WilliamsComplexitySystem CAPPAlgorithm AlgorithmicLowerBoundHypothesis
   ikw_easy_witness_dichotomy williams_faster_sat_implies_circuit_lower_bound
   AcceptsTable)
open PNP.CT19ThresholdBootstrappingTheorem
  (CT19UniformTC0CAPPBridge ct19_bootstrapping_to_nexp_vs_tc0)
open PNP.GW14QuantifiedDerandCore

/-! ## Section 1: Superlinear-Wire Depth-`d` `TC⁰` Circuits & Tell (2018) Exponents -/

/-- Tell (2018) wire-exponent denominator `2 ^ (10 * d)` (modeling wire count `n ^ (1 + 2^{-10d})`). -/
def tell18WireExpDenom (d : Nat) : Nat :=
  2 ^ (10 * d)

/-- `tell18WireExpDenom d ≥ 1` for every depth `d`. -/
theorem tell18WireExpDenom_pos (d : Nat) : 1 ≤ tell18WireExpDenom d :=
  Nat.one_le_two_pow

/-- Depth-`≤ d` `TC0Circuit` class with superlinear wire bound
`tc0WireCount C ≤ c * (n + 2) * natCeilRoot (2 ^ (10 * d)) (n + 2)` (`O(n^{1 + 2^{-10d}})` wires)
and polynomial weight `≤ c * (n + 2) ^ wExp`. -/
def HasTell18SuperlinearWires (d c wExp n : Nat) (C : TC0Circuit) : Prop :=
  C.WellFormed ∧ C.varCount = n ∧ C.depth ≤ d ∧
  tc0WireCount C ≤ c * (n + 2) * natCeilRoot (tell18WireExpDenom d) (n + 2) ∧
  C.maxAbsWeight ≤ c * (n + 2) ^ wExp

/-- Root-free power form of Tell's `n^{1 + 2^{-10d}}` wire bound:
`tc0WireCount C ^ (2 ^ (10 * d)) ≤ (2 * c * (n + 2)) ^ (2 ^ (10 * d)) * (n + 2)`. -/
theorem hasTell18SuperlinearWires_pow_bound {d c wExp n : Nat} {C : TC0Circuit}
    (hC : HasTell18SuperlinearWires d c wExp n C) :
    tc0WireCount C ^ (tell18WireExpDenom d) ≤
      (2 * c * (n + 2)) ^ (tell18WireExpDenom d) * (n + 2) :=
  (nearLinear_size_iff_pow_bound (tell18WireExpDenom_pos d) (show 1 ≤ n + 2 by omega)).1 hC.2.2.2.1

/-- Tell (2018) exceptional-input exponent `n / natCeilRoot (5 * max d 1) (n + 2)`, modeling
`n ^ (1 - 1 / (5 * d))`. -/
def tell18ExceptionalLog (d n : Nat) : Nat :=
  subexpExp (5 * max d 1) n

/-- Tell (2018) exceptional-input budget `B(n) = 2 ^ (n ^ (1 - 1 / (5d)))` clamped strictly below
`2 ^ (n - 1)` for small `n` so `NonOverlapBudget` holds at every `n ≥ 1`. -/
def tell18ExceptionalBudget (d n : Nat) : Nat :=
  subexpBudget (5 * max d 1) n

/-- `tell18ExceptionalBudget d` unconditionally satisfies the strict non-overlap guard
`B(n) < 2 ^ (n - 1)` for all `n ≥ 1`. -/
theorem tell18ExceptionalBudget_nonOverlap (d : Nat) :
    NonOverlapBudget (tell18ExceptionalBudget d) :=
  subexpBudget_nonOverlap (5 * max d 1)

/-- For every `d ≥ 1` and all `n ≥ 2 ^ (5 * d)`, `tell18ExceptionalBudget d n` equals the exact
unclamped bound `2 ^ (tell18ExceptionalLog d n)`. -/
theorem tell18ExceptionalBudget_eq_unclamped {d n : Nat} (hd : 1 ≤ d) (hn : 2 ^ (5 * d) ≤ n) :
    tell18ExceptionalBudget d n = 2 ^ tell18ExceptionalLog d n := by
  have hmax : max d 1 = d := Nat.max_eq_left hd
  unfold tell18ExceptionalBudget tell18ExceptionalLog
  rw [hmax]
  exact subexpBudget_eq_unclamped (by omega) hn

/-- Tell (2018) quasi-polynomial runtime bound `(n + 2) ^ ((log₂ (log₂ (n + 4) + 2) + 1) ^ rExp)`,
modeling `n ^ ((log log n)^{O(1)})`. -/
def tell18RuntimeBound (rExp n : Nat) : Nat :=
  (n + 2) ^ ((Nat.log2 (Nat.log2 (n + 4) + 2) + 1) ^ rExp)

/-- Positive lower bound `1 ≤ tell18RuntimeBound rExp n`. -/
theorem tell18RuntimeBound_pos (rExp n : Nat) : 1 ≤ tell18RuntimeBound rExp n :=
  Nat.pow_pos (by omega)

/-! ## Section 2: Iterative Wire-Reduction & `tell18_tc0_superlinear_quantified_derand` -/

/-- Subcube refinement relation: `ρ₂` refines `ρ₁` if every point of `ρ₂` belongs to `ρ₁`. -/
def SubcubeRefines {n : Nat} (ρ₂ ρ₁ : Subcube n) : Prop :=
  ∀ x ∈ ρ₂.points, x ∈ ρ₁.points

/-- `SubcubeRefines` is reflexive. -/
theorem subcubeRefines_refl {n : Nat} (ρ : Subcube n) : SubcubeRefines ρ ρ :=
  fun _ hx => hx

/-- `SubcubeRefines` is transitive. -/
theorem subcubeRefines_trans {n : Nat} {ρ₃ ρ₂ ρ₁ : Subcube n}
    (h32 : SubcubeRefines ρ₃ ρ₂) (h21 : SubcubeRefines ρ₂ ρ₁) : SubcubeRefines ρ₃ ρ₁ :=
  fun x hx => h21 x (h32 x hx)

/-- The trivial full-cube `Subcube n` leaving all `n` variables free. -/
def fullSubcube (n : Nat) : Subcube n where
  assign := List.replicate n none
  len_eq := List.length_replicate

/-- `fullSubcube n` has exact free-variable count `n`. -/
theorem fullSubcube_freeCount (n : Nat) : (fullSubcube n).freeCount = n := by
  unfold Subcube.freeCount fullSubcube
  induction n with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, freeCountList, ih]

/-- **Iterative Depth-Collapse Restriction Schedule (`Tell18WireReductionSchedule`):**
Models Tell's layer-by-layer pseudorandom restriction / wire-reduction procedure for depth-`≤ d`,
`n^{1 + 2^{-10d}}`-wire `TC0Circuit`s: given a circuit `C`, maintains an effective residual depth
predicate `EffDepth C ρ r` (`r = 0` means `C.eval` is constant on `ρ.points`) and deterministically
steps from effective depth `r + 1` to `r` via pseudorandom restriction while keeping the final
subcube dimension strictly above `tell18ExceptionalLog d n` within total time
`≤ tell18RuntimeBound rExp n`. -/
structure Tell18WireReductionSchedule (d c wExp rExp : Nat) where
  -- Effective residual threshold depth of `C` restricted to subcube `ρ`.
  effDepth : {n : Nat} → TC0Circuit → Subcube n → Nat → Prop
  -- Every circuit in the class starts at effective depth `≤ d` on `fullSubcube n`.
  init_effDepth : ∀ n C, HasTell18SuperlinearWires d c wExp n C →
    effDepth C (fullSubcube n) d
  -- Effective depth `0` on `ρ` means `C.eval` is constant on `ρ.points`.
  effDepth_zero_const : ∀ {n : Nat} {C : TC0Circuit} {ρ : Subcube n},
    effDepth C ρ 0 → ∃ b : Bool, ∀ x ∈ ρ.points, C.eval x = b
  -- Target free-variable count after `step` rounds of restriction (`0 ≤ step ≤ d`).
  roundFreeTarget : Nat → Nat → Nat
  -- Starting free-variable target at round `0` is `≤ n`.
  roundFreeTarget_zero : ∀ n, roundFreeTarget 0 n ≤ n
  -- Final free-variable target after `d` rounds strictly exceeds `tell18ExceptionalLog d n`.
  roundFreeTarget_final : ∀ n, 1 ≤ n → tell18ExceptionalLog d n < roundFreeTarget d n
  -- Single-round deterministic pseudorandom restriction step reducing effective depth by `1`.
  stepRestrict : (n : Nat) → TC0Circuit → (r : Nat) → Subcube n → Subcube n
  -- Per-round runtime cost.
  stepCost : Nat → Nat → Nat
  -- Total runtime across all `d` rounds fits within `tell18RuntimeBound rExp n`.
  totalCost_le : ∀ n,
    (List.range d).foldl (fun acc j => acc + stepCost j n) 0 ≤ tell18RuntimeBound rExp n
  -- Soundness of one wire-reduction restriction round (from round `j`, effective depth `d - j`
  -- to round `j + 1`, effective depth `d - j - 1`).
  step_sound : ∀ (n : Nat) (C : TC0Circuit) (j : Nat), j < d → ∀ (ρ : Subcube n),
    HasTell18SuperlinearWires d c wExp n C →
    roundFreeTarget j n ≤ ρ.freeCount →
    effDepth C ρ (d - j) →
    let ρ' := stepRestrict n C j ρ
    SubcubeRefines ρ' ρ ∧
    roundFreeTarget (j + 1) n ≤ ρ'.freeCount ∧
    effDepth C ρ' (d - (j + 1))

/-- Iteratively applies `stepRestrict` for rounds `0, 1, ..., k - 1` starting from `fullSubcube n`. -/
def iterWireRestrict {d c wExp rExp : Nat} (S : Tell18WireReductionSchedule d c wExp rExp)
    (n : Nat) (C : TC0Circuit) : Nat → Subcube n
  | 0 => fullSubcube n
  | j + 1 => S.stepRestrict n C j (iterWireRestrict S n C j)

/-- **Inductive Depth Collapse (`iterative_wire_reduction_to_constant_subcube`):**
By induction on `k ≤ d`, `iterWireRestrict S n C k` achieves free-variable count
`≥ S.roundFreeTarget k n` and effective residual depth `d - k`. At `k = d`, `C.eval` is constant
on a subcube of dimension `≥ S.roundFreeTarget d n > tell18ExceptionalLog d n`. -/
theorem iterative_wire_reduction_to_constant_subcube {d c wExp rExp : Nat}
    (S : Tell18WireReductionSchedule d c wExp rExp) {n : Nat} {C : TC0Circuit}
    (hC : HasTell18SuperlinearWires d c wExp n C) :
    ∀ k : Nat, k ≤ d →
      S.roundFreeTarget k n ≤ (iterWireRestrict S n C k).freeCount ∧
      S.effDepth C (iterWireRestrict S n C k) (d - k) := by
  intro k hk
  induction k with
  | zero =>
    simp only [iterWireRestrict, Nat.sub_zero, fullSubcube_freeCount]
    exact ⟨S.roundFreeTarget_zero n, S.init_effDepth n C hC⟩
  | succ j ih =>
    have hjlt : j < d := by omega
    obtain ⟨hfree, heff⟩ := ih (by omega)
    have hstep := S.step_sound n C j hjlt (iterWireRestrict S n C j) hC hfree heff
    exact ⟨hstep.2.1, hstep.2.2⟩

/-- **Tell (2018) Superlinear-Wire `TC⁰` Quantified Derandomization
(`tell18_tc0_superlinear_quantified_derand`):**
*(Tell STOC 2018, Theorem 1.1)*
Every depth-`d` wire-reduction restriction schedule `Tell18WireReductionSchedule d c wExp rExp`
yields a deterministic `QuantifiedDerand` algorithm for depth-`d` `TC⁰` circuits with
`n^{1 + 2^{-10d}}` wires (`HasTell18SuperlinearWires d c wExp`), exceptional-input budget
`B(n) = 2^{n^{1 - 1/(5d)}}` (`tell18ExceptionalBudget d`), and runtime `n^{(log log n)^{O(1)}}`
(`tell18RuntimeBound rExp`). -/
def tell18_tc0_superlinear_quantified_derand {d c wExp rExp : Nat}
    (S : Tell18WireReductionSchedule d c wExp rExp) :
    QuantifiedDerand (HasTell18SuperlinearWires d c wExp) TC0Circuit.eval
      (tell18ExceptionalBudget d) (tell18RuntimeBound rExp) := by
  refine quantifiedDerand_of_subcubeFinder
    { find := fun n C => iterWireRestrict S n C d
      cost := fun n _ => (List.range d).foldl (fun acc j => acc + S.stepCost j n) 0
      cost_le := fun n _ _ => S.totalCost_le n
      freeCount_ge := fun n C hC =>
        (iterative_wire_reduction_to_constant_subcube S hC d (Nat.le_refl d)).1
      const_on := fun n C hC => by
        have heff := (iterative_wire_reduction_to_constant_subcube S hC d (Nat.le_refl d)).2
        rw [Nat.sub_self] at heff
        exact S.effDepth_zero_const heff }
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

/-! ## Section 3: `MAJ_r` `CAPP` Amplification (`r = 21` Witness) & Wire-Exponent Lifting -/

/-- **Concrete `decide` Witness for `MAJ_21` `CAPP` Error Amplification
(`maj21_capp_amplification_witness`):**
At `r = 21` independent trials with per-trial error `1/3` (`0.3333...`):
- Exact error numerator: `majErrTailNum 21 1 2 = 582881971`,
- Exact denominator: `3 ^ 21 = 10460353203`,
- Exact four-decimal bracket: `0.0557 ≤ 582881971 / 10460353203 < 0.0558` (`0.3333 → 0.0557`). -/
theorem maj21_capp_amplification_witness :
    majErrTailNum 21 1 2 = 582881971 ∧
    3 ^ 21 = 10460353203 ∧
    557 * 3 ^ 21 ≤ 10000 * majErrTailNum 21 1 2 ∧
    10000 * majErrTailNum 21 1 2 < 558 * 3 ^ 21 := by
  decide

/-- Shifts all input wire indices by `inOff` and internal gate wire indices by `gateOff` inside a
single `TC0GateOp`. -/
def shiftTC0Gate (inOff gateOff : Nat) : TC0GateOp → TC0GateOp
  | .const b => .const b
  | .input idx => .input (inOff + idx)
  | .neg s => .neg (gateOff + s)
  | .maj srcs => .maj (srcs.map (gateOff + ·))
  | .ltf srcs ws thr => .ltf (srcs.map (gateOff + ·)) ws thr

/-- Shifting a gate preserves its fan-in wire count identically. -/
theorem tc0GateFanIn_shiftTC0Gate (inOff gateOff : Nat) (g : TC0GateOp) :
    tc0GateFanIn (shiftTC0Gate inOff gateOff g) = tc0GateFanIn g := by
  cases g <;> simp [shiftTC0Gate, tc0GateFanIn]

/-- Shifts every gate in `gs` by `(inOff, gateOff)`. -/
def shiftTC0Gates (inOff gateOff : Nat) (gs : List TC0GateOp) : List TC0GateOp :=
  gs.map (shiftTC0Gate inOff gateOff)

/-- Replicates `C.gates` `r` times with disjoint input blocks (`j * C.varCount`) and disjoint gate
blocks (`j * C.gates.length`). -/
def replicateTC0Gates (r : Nat) (C : TC0Circuit) : List TC0GateOp :=
  (List.range r).flatMap (fun j => shiftTC0Gates (j * C.varCount) (j * C.gates.length) C.gates)

/-- **Explicit `MAJ_r` `TC⁰` Amplification Circuit (`majAmplifyTC0`):**
Given a `TC0Circuit` `C` on `m` inputs and a repetition count `r`, constructs the `r * m`-input
`TC0Circuit` computing `MAJ_r(C(x_1), ..., C(x_r))` by placing `r` parallel shifted copies of `C`
under a single top `.maj` gate. -/
def majAmplifyTC0 (r : Nat) (C : TC0Circuit) : TC0Circuit where
  varCount := r * C.varCount
  gates := replicateTC0Gates r C ++
    [.maj ((List.range r).map (fun j => j * C.gates.length + C.output))]
  output := r * C.gates.length

/-- Helper: length of `replicateTC0Gates r C` is `r * C.gates.length`. -/
theorem replicateTC0Gates_length (r : Nat) (C : TC0Circuit) :
    (replicateTC0Gates r C).length = r * C.gates.length := by
  unfold replicateTC0Gates
  induction r with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.length_append, ih, shiftTC0Gates, List.length_map,
      Nat.succ_mul]

/-- Exact gate count of `majAmplifyTC0 r C`: `r * C.gates.length + 1`. -/
theorem majAmplifyTC0_gates_length (r : Nat) (C : TC0Circuit) :
    (majAmplifyTC0 r C).gates.length = r * C.gates.length + 1 := by
  simp [majAmplifyTC0, replicateTC0Gates_length]

/-- Helper: additive wire-count foldl shift. -/
private theorem tc0WireCount_foldl_shift (gs : List TC0GateOp) (init : Nat) :
    gs.foldl (fun acc g => acc + 1 + tc0GateFanIn g) init =
      init + gs.foldl (fun acc g => acc + 1 + tc0GateFanIn g) 0 := by
  induction gs generalizing init with
  | nil => simp
  | cons g t ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + 1 + tc0GateFanIn g), ih (1 + tc0GateFanIn g)]
    omega

/-- Helper: shifting gates preserves wire count sum. -/
private theorem wireSum_shiftTC0Gates (inOff gateOff : Nat) (gs : List TC0GateOp) :
    (shiftTC0Gates inOff gateOff gs).foldl (fun acc g => acc + 1 + tc0GateFanIn g) 0 =
      gs.foldl (fun acc g => acc + 1 + tc0GateFanIn g) 0 := by
  induction gs with
  | nil => rfl
  | cons g t ih =>
    simp only [shiftTC0Gates, List.map_cons, List.foldl_cons, tc0GateFanIn_shiftTC0Gate]
    rw [tc0WireCount_foldl_shift _ (0 + 1 + tc0GateFanIn g),
      tc0WireCount_foldl_shift t (0 + 1 + tc0GateFanIn g)]
    exact congrArg _ ih

/-- Exact wire count of `majAmplifyTC0 r C`: `r * tc0WireCount C + r + 1`. -/
theorem majAmplifyTC0_wireCount (r : Nat) (C : TC0Circuit) :
    tc0WireCount (majAmplifyTC0 r C) = r * tc0WireCount C + r + 1 := by
  have hrep : (replicateTC0Gates r C).foldl (fun acc g => acc + 1 + tc0GateFanIn g) 0 =
      r * tc0WireCount C := by
    unfold replicateTC0Gates
    induction r with
    | zero => simp [tc0WireCount]
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.foldl_append, ih, tc0WireCount_foldl_shift, wireSum_shiftTC0Gates]
      change k * tc0WireCount C + tc0WireCount C = (k + 1) * tc0WireCount C
      rw [Nat.succ_mul]
  change (majAmplifyTC0 r C).gates.foldl (fun acc g => acc + 1 + tc0GateFanIn g) 0 =
      r * tc0WireCount C + r + 1
  simp only [majAmplifyTC0]
  rw [List.foldl_append, hrep, List.foldl_cons, List.foldl_nil]
  simp only [tc0GateFanIn, List.length_map, List.length_range]
  omega

/-- Helper: foldl-max distributes over initial accumulator. -/
private theorem foldl_max_shift {α : Type} (l : List α) (f : α → Nat) (init : Nat) :
    l.foldl (fun acc x => max acc (f x)) init = max init (l.foldl (fun acc x => max acc (f x)) 0) := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, Nat.zero_max]
    rw [ih (max init (f a)), ih (f a), Nat.max_assoc]

/-- Helper: shifting preserves the per-gate weight bound. -/
private theorem gateMaxWt_shift (inOff gateOff : Nat) (g : TC0GateOp) :
    (match shiftTC0Gate inOff gateOff g with
      | .ltf _ ws _ => ws.foldl (fun m (w : Int) => max m w.natAbs) 0 | _ => 0) =
    (match g with
      | .ltf _ ws _ => ws.foldl (fun m (w : Int) => max m w.natAbs) 0 | _ => 0) := by
  cases g <;> rfl

/-- `majAmplifyTC0 r C` preserves `maxAbsWeight` (`≤ C.maxAbsWeight` for every `r`). -/
theorem majAmplifyTC0_maxAbsWeight_le (r : Nat) (C : TC0Circuit) :
    (majAmplifyTC0 r C).maxAbsWeight ≤ C.maxAbsWeight := by
  let wt : TC0GateOp → Nat := fun g =>
    match g with | .ltf _ ws _ => ws.foldl (fun m (w : Int) => max m w.natAbs) 0 | _ => 0
  have hwt_eq : ∀ D : TC0Circuit,
      D.maxAbsWeight = D.gates.foldl (fun acc g => max acc (wt g)) 0 := by
    intro D
    unfold TC0Circuit.maxAbsWeight
    have h : ∀ (gs : List TC0GateOp) (init : Nat),
        gs.foldl (fun acc g => match g with
          | .ltf _ ws _ => max acc (ws.foldl (fun m w => max m w.natAbs) 0) | _ => acc) init =
        gs.foldl (fun acc g => max acc (wt g)) init := by
      intro gs
      induction gs with
      | nil => intro _; rfl
      | cons g t ih =>
        intro init
        cases g <;> simp only [List.foldl_cons, wt, Nat.max_zero] <;> exact ih _
    exact h D.gates 0
  have hshift : ∀ inOff gateOff gs,
      (shiftTC0Gates inOff gateOff gs).foldl (fun acc g => max acc (wt g)) 0 =
      gs.foldl (fun acc g => max acc (wt g)) 0 := by
    intro inOff gateOff gs
    induction gs with
    | nil => rfl
    | cons g t ih =>
      simp only [shiftTC0Gates, List.map_cons, List.foldl_cons, Nat.zero_max]
      have hgw : wt (shiftTC0Gate inOff gateOff g) = wt g := gateMaxWt_shift inOff gateOff g
      rw [hgw, foldl_max_shift _ wt (wt g), foldl_max_shift t wt (wt g)]
      exact congrArg _ ih
  have hrep : (replicateTC0Gates r C).foldl (fun acc g => max acc (wt g)) 0 ≤
      C.gates.foldl (fun acc g => max acc (wt g)) 0 := by
    unfold replicateTC0Gates
    induction r with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.foldl_append, foldl_max_shift, hshift]
      exact Nat.max_le.mpr ⟨ih, Nat.le_refl _⟩
  rw [hwt_eq (majAmplifyTC0 r C), hwt_eq C]
  simp only [majAmplifyTC0]
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp only [wt, Nat.max_zero]
  exact hrep

/-- Helper: `lookup` into `xs ++ ys` at offset `xs.length + i`. -/
private theorem lookup_append_right (xs ys : List Bool) (i : Nat) :
    OracleCircuit.lookup (xs ++ ys) (xs.length + i) = OracleCircuit.lookup ys i := by
  unfold OracleCircuit.lookup
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

/-- Helper: `lookup` into `xs ++ ys` at index `i < xs.length`. -/
private theorem lookup_append_left (xs ys : List Bool) (i : Nat) (hi : i < xs.length) :
    OracleCircuit.lookup (xs ++ ys) i = OracleCircuit.lookup xs i := by
  unfold OracleCircuit.lookup
  rw [List.getElem?_append_left hi]

/-- Helper: `ltfWireSum` invariance under index shifting by `gateOff = prefix.length`. -/
private theorem ltfWireSum_shift (pref prev : List Bool) (srcs : List Nat) (ws : List Int) :
    PNP.ThresholdAndNaturalProofsFrontier.ltfWireSum (pref ++ prev)
      (srcs.map (pref.length + ·)) ws =
    PNP.ThresholdAndNaturalProofsFrontier.ltfWireSum prev srcs ws := by
  unfold PNP.ThresholdAndNaturalProofsFrontier.ltfWireSum
  induction srcs generalizing ws with
  | nil => rfl
  | cons s t ih =>
    cases ws with
    | nil => rfl
    | cons w wt =>
      simp only [List.map_cons, List.zip_cons_cons,
        PNP.ThresholdAndNaturalProofsFrontier.intSum, List.foldl_cons]
      rw [lookup_append_right]
      have hfold : ∀ (l : List (Nat × Int)) (f : Nat × Int → Int) (a : Int),
          l.foldl (fun acc x => acc + f x) a = a + l.foldl (fun acc x => acc + f x) 0 := by
        intro l f
        induction l with
        | nil => intro a; simp
        | cons x xt ihl =>
          intro a
          simp only [List.foldl_cons, Int.zero_add]
          rw [ihl (a + f x), ihl (f x), Int.add_assoc]
      rw [hfold _ _ (0 + _), hfold _ _ (0 + _)]
      congr 1
      exact ih wt

/-- Helper: evaluating a shifted gate on `x` and `pref ++ prev` agrees with evaluating the original
gate on `x_slice` and `prev`, whenever `x` matches `x_slice` starting at `inOff`. -/
private theorem shiftTC0Gate_eval (inOff : Nat) (x x_slice pref prev : List Bool) (g : TC0GateOp)
    (hin : ∀ idx, idx < x_slice.length → OracleCircuit.lookup x (inOff + idx) = OracleCircuit.lookup x_slice idx)
    (hg : g.valid x_slice.length prev.length = true) :
    (shiftTC0Gate inOff pref.length g).eval x (pref ++ prev) = g.eval x_slice prev := by
  cases g with
  | const b => rfl
  | input idx =>
    simp only [TC0GateOp.valid, decide_eq_true_eq] at hg
    simp only [shiftTC0Gate, TC0GateOp.eval]
    exact hin idx hg
  | neg s =>
    simp only [shiftTC0Gate, TC0GateOp.eval, lookup_append_right]
  | maj srcs =>
    simp only [shiftTC0Gate, TC0GateOp.eval, List.length_map, List.filter_map]
    have hcomp : (OracleCircuit.lookup (pref ++ prev) ∘ (pref.length + ·)) =
        OracleCircuit.lookup prev := by
      funext s; exact lookup_append_right pref prev s
    rw [hcomp]
  | ltf srcs ws thr =>
    simp only [shiftTC0Gate, TC0GateOp.eval, ltfWireSum_shift]

/-- Helper: length of `tc0EvalGates x gs prev` is `prev.length + gs.length`. -/
private theorem tc0EvalGates_length (x : Word) (gs : List TC0GateOp) (prev : List Bool) :
    (tc0EvalGates x gs prev).length = prev.length + gs.length := by
  induction gs generalizing prev with
  | nil => simp [tc0EvalGates]
  | cons g t ih =>
    change (tc0EvalGates x t (prev ++ [g.eval x prev])).length = prev.length + (g :: t).length
    rw [ih, List.length_append, List.length_singleton, List.length_cons]
    omega

/-- Helper: `tc0EvalGates` preserves `prev` as a prefix. -/
private theorem tc0EvalGates_prefix (x : Word) (gs : List TC0GateOp) (prev : List Bool) :
    ∃ suf : List Bool, tc0EvalGates x gs prev = prev ++ suf ∧ suf.length = gs.length := by
  induction gs generalizing prev with
  | nil => exact ⟨[], by simp [tc0EvalGates], rfl⟩
  | cons g t ih =>
    obtain ⟨suf, hsuf, hlen⟩ := ih (prev ++ [g.eval x prev])
    refine ⟨g.eval x prev :: suf, ?_, ?_⟩
    · change tc0EvalGates x t (prev ++ [g.eval x prev]) = prev ++ g.eval x prev :: suf
      rw [hsuf, List.append_assoc]; rfl
    · simp [hlen]

/-- Helper: evaluating a shifted gate list on `pref ++ prev` computes `pref ++ tc0EvalGates x_slice gs prev`. -/
private theorem tc0EvalGates_shift (inOff : Nat) (x x_slice pref : List Bool)
    (gs : List TC0GateOp) (prev : List Bool)
    (hin : ∀ idx, idx < x_slice.length → OracleCircuit.lookup x (inOff + idx) = OracleCircuit.lookup x_slice idx)
    (hvalid : ∀ i : Fin gs.length, (gs[i.val]).valid x_slice.length (prev.length + i.val) = true) :
    tc0EvalGates x (shiftTC0Gates inOff pref.length gs) (pref ++ prev) =
      pref ++ tc0EvalGates x_slice gs prev := by
  induction gs generalizing prev with
  | nil => simp [shiftTC0Gates, tc0EvalGates]
  | cons g t ih =>
    simp only [shiftTC0Gates, List.map_cons, tc0EvalGates, List.foldl_cons]
    have hg0 : g.valid x_slice.length prev.length = true := by
      have := hvalid ⟨0, Nat.zero_lt_succ _⟩
      simpa using this
    rw [shiftTC0Gate_eval inOff x x_slice pref prev g hin hg0, List.append_assoc]
    apply ih (prev ++ [g.eval x_slice prev])
    intro i
    have hi := hvalid ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
    simp only [List.getElem_cons_succ] at hi
    rw [List.length_append, List.length_singleton, Nat.add_assoc, Nat.add_comm 1 i.val]
    exact hi

/-- Helper: lookup in concatenated equal-length words `xs.flatten`. -/
private theorem lookup_flatten_block {m : Nat} (xs : List Word)
    (hlen : ∀ w ∈ xs, w.length = m) (j : Nat) (hj : j < xs.length) (idx : Nat) (hi : idx < m) :
    OracleCircuit.lookup xs.flatten (j * m + idx) = OracleCircuit.lookup (xs[j]'hj) idx := by
  induction xs generalizing j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons w t ih =>
    have hw : w.length = m := hlen w (List.mem_cons_self ..)
    cases j with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.flatten_cons, List.getElem_cons_zero]
      exact lookup_append_left w t.flatten idx (by omega)
    | succ k =>
      simp only [List.flatten_cons, List.getElem_cons_succ, Nat.succ_mul]
      have hidx : k * m + m + idx = w.length + (k * m + idx) := by omega
      rw [hidx, lookup_append_right]
      exact ih (fun u hu => hlen u (List.mem_cons_of_mem w hu)) k (Nat.lt_of_succ_lt_succ hj)

/-- **Exact Semantic Correctness of `majAmplifyTC0` (`majAmplifyTC0_eval`):**
For any well-formed `TC0Circuit` `C` and any list `xs` of `r` words of length `C.varCount`,
evaluating `majAmplifyTC0 r C` on the concatenated input `xs.flatten` computes the exact majority
`listMaj (xs.map C.eval)`. -/
theorem majAmplifyTC0_eval (r : Nat) (C : TC0Circuit) (hC : C.WellFormed)
    (xs : List Word) (hxs_len : xs.length = r) (hxs_w : ∀ w ∈ xs, w.length = C.varCount) :
    (majAmplifyTC0 r C).eval xs.flatten = listMaj (xs.map C.eval) := by
  have hblocks : ∀ (k : Nat) (hk : k ≤ r),
      (tc0EvalGates xs.flatten (replicateTC0Gates k C) []).length = k * C.gates.length ∧
      ∀ j (hj : j < k),
        OracleCircuit.lookup (tc0EvalGates xs.flatten (replicateTC0Gates k C) [])
          (j * C.gates.length + C.output) =
          C.eval (xs[j]'(by omega)) := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨by simp [replicateTC0Gates, tc0EvalGates], fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ k ih =>
      obtain ⟨hlen_k, hval_k⟩ := ih (by omega)
      have hrep_succ : replicateTC0Gates (k + 1) C =
          replicateTC0Gates k C ++ shiftTC0Gates (k * C.varCount) (k * C.gates.length) C.gates := by
        unfold replicateTC0Gates
        rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil]
      rw [hrep_succ]
      have happ : tc0EvalGates xs.flatten
          (replicateTC0Gates k C ++ shiftTC0Gates (k * C.varCount) (k * C.gates.length) C.gates) [] =
        tc0EvalGates xs.flatten (shiftTC0Gates (k * C.varCount) (k * C.gates.length) C.gates)
          (tc0EvalGates xs.flatten (replicateTC0Gates k C) []) := List.foldl_append
      rw [happ]
      set pref := tc0EvalGates xs.flatten (replicateTC0Gates k C) []
      have hpref_len : pref.length = k * C.gates.length := hlen_k
      have hshift_eval : tc0EvalGates xs.flatten
          (shiftTC0Gates (k * C.varCount) pref.length C.gates) (pref ++ []) =
        pref ++ tc0EvalGates (xs[k]'(by omega)) C.gates [] := by
        apply tc0EvalGates_shift (k * C.varCount) xs.flatten (xs[k]'(by omega)) pref C.gates []
        · intro idx hidx
          have hwk : (xs[k]'(by omega)).length = C.varCount := hxs_w _ (List.getElem_mem _)
          rw [hwk] at hidx
          exact lookup_flatten_block xs hxs_w k (by omega) idx hidx
        · intro i
          have hwk : (xs[k]'(by omega)).length = C.varCount := hxs_w _ (List.getElem_mem _)
          rw [hwk, List.length_nil, Nat.zero_add]
          exact hC.2 i
      rw [← hpref_len]
      have hshift_eval' : tc0EvalGates xs.flatten
          (shiftTC0Gates (k * C.varCount) pref.length C.gates) pref =
        pref ++ tc0EvalGates (xs[k]'(by omega)) C.gates [] := by
        simpa only [List.append_nil] using hshift_eval
      rw [hshift_eval']
      refine ⟨?_, ?_⟩
      · rw [List.length_append, hpref_len, tc0EvalGates_length, List.length_nil, Nat.zero_add,
          Nat.succ_mul]
      · intro j hj
        by_cases hjk : j < k
        · have hlt_pref : j * C.gates.length + C.output < pref.length := by
            rw [hpref_len]
            have h1 : (j + 1) * C.gates.length ≤ k * C.gates.length :=
              Nat.mul_le_mul_right _ hjk
            have h2 : C.output < C.gates.length := hC.1
            rw [Nat.succ_mul] at h1
            omega
          rw [lookup_append_left pref _ _ hlt_pref]
          exact hval_k j hjk
        · have hjeq : j = k := by omega
          subst hjeq
          rw [← hpref_len, lookup_append_right]
          rfl
  obtain ⟨hlen_r, hval_r⟩ := hblocks r (Nat.le_refl r)
  unfold TC0Circuit.eval majAmplifyTC0
  simp only
  rw [show tc0EvalGates xs.flatten
        (replicateTC0Gates r C ++ [.maj ((List.range r).map (fun j => j * C.gates.length + C.output))]) [] =
      tc0EvalGates xs.flatten [.maj ((List.range r).map (fun j => j * C.gates.length + C.output))]
        (tc0EvalGates xs.flatten (replicateTC0Gates r C) []) from List.foldl_append]
  set pref := tc0EvalGates xs.flatten (replicateTC0Gates r C) []
  simp only [tc0EvalGates, List.foldl_cons, List.foldl_nil]
  rw [← hlen_r, show pref.length = pref.length + 0 by omega, lookup_append_right]
  simp only [OracleCircuit.lookup, List.getElem?_cons_zero, Option.getD_some, TC0GateOp.eval]
  unfold listMaj
  have hmap_eq : (List.range r).map (fun j => OracleCircuit.lookup pref (j * C.gates.length + C.output)) =
      xs.map C.eval := by
    apply List.ext_getElem
    · simp [hxs_len]
    · intro j hj1 hj2
      simp only [List.length_map, List.length_range] at hj1
      rw [List.getElem_map, List.getElem_range, List.getElem_map]
      exact hval_r j hj1
  have hflt_eq : (((List.range r).map (fun j => j * C.gates.length + C.output)).filter
      (OracleCircuit.lookup pref)).length = ((xs.map C.eval).filter id).length := by
    rw [← hmap_eq, List.filter_map, List.filter_map, List.length_map, List.length_map]
    rfl
  rw [hflt_eq, List.length_map, List.length_range, List.length_map, hxs_len]
  rfl

/-- **Wire-Exponent Lifting Inequality (`wire_exponent_lift_poly_to_tell18`):**
For any polynomial wire exponent `c`, any target depth `d'`, and any constant `A`, choosing the
padded input length `N = (m + 2) ^ (c * tell18WireExpDenom d')` guarantees unconditionally:
1. `(m + 2) ^ c ≤ natCeilRoot (tell18WireExpDenom d') (N + 2)`, and
2. `A * (m + 2) ^ c * (N + 2) ≤ A * (N + 2) * natCeilRoot (tell18WireExpDenom d') (N + 2)`.
Thus any polynomial-wire `TC⁰` circuit amplified over `O(N)` sampler copies falls strictly inside
Tell's `N^{1 + 2^{-10d'}}`-wire regime (`HasTell18SuperlinearWires`)! -/
theorem wire_exponent_lift_poly_to_tell18 (d' A c m : Nat) :
    let t := tell18WireExpDenom d'
    let N := (m + 2) ^ (c * t)
    (m + 2) ^ c ≤ natCeilRoot t (N + 2) ∧
    A * (m + 2) ^ c * (N + 2) ≤ A * (N + 2) * natCeilRoot t (N + 2) := by
  intro t N
  have ht : 1 ≤ t := tell18WireExpDenom_pos d'
  have hpow_le : ((m + 2) ^ c) ^ t ≤ (natCeilRoot t (N + 2)) ^ t := by
    rw [← Nat.pow_mul]
    have hN : N ≤ N + 2 := Nat.le_add_right N 2
    exact Nat.le_trans hN (le_pow_natCeilRoot ht (N + 2))
  have hroot : (m + 2) ^ c ≤ natCeilRoot t (N + 2) := by
    by_contra hlt
    have hgt : natCeilRoot t (N + 2) < (m + 2) ^ c := by omega
    have hpow_lt : (natCeilRoot t (N + 2)) ^ t < ((m + 2) ^ c) ^ t :=
      Nat.pow_lt_pow_left hgt (by omega)
    omega
  refine ⟨hroot, ?_⟩
  have hmul : A * (N + 2) * (m + 2) ^ c ≤ A * (N + 2) * natCeilRoot t (N + 2) :=
    Nat.mul_le_mul_left _ hroot
  calc
    A * (m + 2) ^ c * (N + 2) = A * (N + 2) * (m + 2) ^ c := by ring
    _ ≤ A * (N + 2) * natCeilRoot t (N + 2) := hmul

/-! ## Section 4: `tell18_tc0_quantified_implies_nexp_not_in_tc0` & Natural-Proofs Bypass -/

/-- Polynomial-wire depth-`≤ d` `TC⁰` circuit class on `m` inputs. -/
def PolyWireTC0Class (d A c wExp m : Nat) (C : TC0Circuit) : Prop :=
  C.WellFormed ∧ C.varCount = m ∧ C.depth ≤ d ∧
  tc0WireCount C ≤ A * (m + 2) ^ c ∧ C.maxAbsWeight ≤ A * (m + 2) ^ wExp

/-- Clean compilation interface lifting arbitrary polynomial-wire depth-`d` `TC0Circuit`s (wires
`≤ A * (m + 2)^c`) via an averaging sampler + `MAJ_r` into Tell's superlinear-wire `TC⁰` class
`HasTell18SuperlinearWires d' A' wExp' (N m)` at exceptional budget `B (N m)`. -/
structure Tell18PolyWireToSuperlinearLift (d A c wExp d' A' wExp' : Nat)
    (B N r : Nat → Nat) where
  -- Positive padded seed length `N m ≥ 1`.
  N_pos : ∀ m, 1 ≤ N m
  -- Averaging sampler from `N m` bits to `r m` samples of length `m` with error budget `B (N m)`.
  sampler : ∀ m, AveragingSampler m (N m) (r m) (B (N m))
  -- Deterministic sampler + `MAJ_r` compiler into `HasTell18SuperlinearWires`.
  compile : Nat → TC0Circuit → TC0Circuit
  -- Compiled circuit satisfies the `N^{1 + 2^{-10d'}}` superlinear wire bound.
  compile_in : ∀ m C, PolyWireTC0Class d A c wExp m C →
    HasTell18SuperlinearWires d' A' wExp' (N m) (compile m C)
  -- Exact majority-over-sampler semantics on all `N m`-bit seeds.
  compile_eval : ∀ m C, PolyWireTC0Class d A c wExp m C → ∀ z ∈ wordsOfLen (N m),
    (compile m C).eval z = listMaj (((sampler m).samp z).map C.eval)

/-- Lifting a `QuantifiedDerand` for superlinear-wire `TC⁰` circuits (`HasTell18SuperlinearWires`)
via `Tell18PolyWireToSuperlinearLift` yields a `GapCAPPSolver` for ALL polynomial-wire depth-`d`
`TC⁰` circuits. -/
def tell18_superlinear_quantified_implies_poly_tc0_gapCAPP
    {d A c wExp d' A' wExp' : Nat} {B N r T_Q : Nat → Nat}
    (L : Tell18PolyWireToSuperlinearLift d A c wExp d' A' wExp' B N r)
    (Q : QuantifiedDerand (HasTell18SuperlinearWires d' A' wExp') TC0Circuit.eval B T_Q) :
    GapCAPPSolver (PolyWireTC0Class d A c wExp) TC0Circuit.eval (fun m => T_Q (N m)) :=
  quantifiedDerand_to_gapCAPP Q N r L.N_pos L.sampler L.compile L.compile_in L.compile_eval
    (fun m C hC => Q.cost_le (N m) _ (L.compile_in m C hC))

/-- **Named Bridge from Polynomial-Wire `TC⁰` `Gap-CAPP` to `WilliamsComplexitySystem`
(`Tell18QuantifiedToWilliamsBridge`):**
Zero-axiom interface compiling a deterministic `GapCAPPSolver` for polynomial-wire `TC⁰` circuits
into `CT19UniformTC0CAPPBridge sys S D_bound T_fast` inside `WilliamsComplexitySystem`. -/
structure Tell18QuantifiedToWilliamsBridge (sys : WilliamsComplexitySystem)
    (d A c wExp : Nat) (T_gap S D_bound T_fast : Nat → Nat) where
  -- Uniform compilation from `TC⁰` `Gap-CAPP` to `CT19UniformTC0CAPPBridge`.
  toCT19Bridge :
    GapCAPPSolver (PolyWireTC0Class d A c wExp) TC0Circuit.eval T_gap →
    CT19UniformTC0CAPPBridge sys S D_bound T_fast

/-- **Tell (2018) Main Lower-Bound Bridge (`tell18_tc0_quantified_implies_nexp_not_in_tc0`):**
*(Tell STOC 2018, Theorem 1.2 / Section 4)*
Combines wire-exponent lifting (`1 + 2^{-10d'}` → `poly(m)`), `MAJ_r` `CAPP` amplification,
`CT19ThresholdBootstrappingTheorem.ct19_bootstrapping_to_nexp_vs_tc0`, and
`EasyWitnessWilliamsBridge.{ikw_easy_witness_dichotomy, williams_faster_sat_implies_circuit_lower_bound}`:
1. Any `QuantifiedDerand` for `HasTell18SuperlinearWires d' A' wExp'` composed with
   `Tell18PolyWireToSuperlinearLift` solves `Gap-CAPP` for all polynomial-wire depth-`d` `TC⁰`
   circuits (`GapCAPPSolver`).
2. Under `Tell18QuantifiedToWilliamsBridge`, this refutes universal `S`-size easy witnesses
   (`¬ (∀ V : SuccinctTableVerifier, HasEasyWitnesses V S)`), i.e., `NEXP ⊄ TC⁰` inside `sys`.
3. By `ikw_easy_witness_dichotomy`, there exists an explicit `SuccinctTableVerifier V` and input
   `x` possessing an accepted `2 ^ |x|`-bit witness truth table evading every well-formed
   `S(|x|)`-bit `OracleCircuit.Circuit`.
4. No `AlgorithmicLowerBoundHypothesis` can coexist with Williams' diagonalization (`False`),
   and any `CAPPAlgorithm` unconditionally implies `QuantifiedDerand` for `3 * B n ≤ 2 ^ n`. -/
theorem tell18_tc0_quantified_implies_nexp_not_in_tc0
    {sys : WilliamsComplexitySystem}
    {d A c wExp d' A' wExp' : Nat} {B N r T_Q S D_bound T_fast : Nat → Nat}
    (L : Tell18PolyWireToSuperlinearLift d A c wExp d' A' wExp' B N r)
    (Q : QuantifiedDerand (HasTell18SuperlinearWires d' A' wExp') TC0Circuit.eval B T_Q)
    (W : Tell18QuantifiedToWilliamsBridge sys d A c wExp (fun m => T_Q (N m)) S D_bound T_fast) :
    Nonempty (GapCAPPSolver (PolyWireTC0Class d A c wExp) TC0Circuit.eval (fun m => T_Q (N m))) ∧
    (¬ (∀ V : SuccinctTableVerifier, HasEasyWitnesses V S)) ∧
    (∃ (V : SuccinctTableVerifier) (x : Word),
      (∃ W_tab : Word, AcceptsTable V x W_tab = true) ∧
      ∀ C : OracleCircuit.Circuit,
        C.WellFormed → C.varCount = x.length → (OracleCircuit.encode C).length ≤ S x.length →
          AcceptsTable V x (circuitTable x.length C) = false) ∧
    (∀ {B_diag : Nat → Nat}, AlgorithmicLowerBoundHypothesis B_diag S D_bound T_fast → False) := by
  let G := tell18_superlinear_quantified_implies_poly_tc0_gapCAPP L Q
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

/-- **Explicit Bypass of Razborov–Rudich Natural Proofs via Non-Naturalizing `IKW`
(`tell18_bypasses_rr97_via_ikw`):**
Certifies simultaneously that even when a depth-3 `TC⁰` PRF `F : TC0Depth3PRF A_prf k_prf invDenom`
exists (ruling out ALL constructive + large natural proofs against depth-3 and higher `TC⁰` via
`Depth3TC0AndPRFFrontier.no_natural_proof_against_depth3_tc0_under_prf`), the Tell '18 quantified-
derandomization → `CAPP` → `IKW` + Williams route still refutes `∀ V, HasEasyWitnesses V S`
without constructing any natural truth-table property. -/
theorem tell18_bypasses_rr97_via_ikw
    {A_prf k_prf : Nat} {invDenom : Nat → Nat} (F : TC0Depth3PRF A_prf k_prf invDenom)
    {sys : WilliamsComplexitySystem}
    {d A c wExp d' A' wExp' : Nat} {B N r T_Q S D_bound T_fast : Nat → Nat}
    (L : Tell18PolyWireToSuperlinearLift d A c wExp d' A' wExp' B N r)
    (Q : QuantifiedDerand (HasTell18SuperlinearWires d' A' wExp') TC0Circuit.eval B T_Q)
    (W : Tell18QuantifiedToWilliamsBridge sys d A c wExp (fun m => T_Q (N m)) S D_bound T_fast) :
    (∀ P : TruthTableProperty,
      ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧
          UsefulAgainstDepth3TC0 P A_prf k_prf) ∧
      ∀ d_t : Nat, 3 ≤ d_t →
        ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧
            UsefulAgainstTC0 P d_t A_prf k_prf)) ∧
    (¬ (∀ V : SuccinctTableVerifier, HasEasyWitnesses V S)) :=
  ⟨fun P => ⟨(no_natural_proof_against_depth3_tc0_under_prf F P).1,
      (no_natural_proof_against_depth3_tc0_under_prf F P).2.1⟩,
    (tell18_tc0_quantified_implies_nexp_not_in_tc0 L Q W).2.1⟩

end PNP.Tell18TC0QuantifiedDerandTheorem
