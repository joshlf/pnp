/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Lingas18NormCircuitTermCore
import PNP.Lingas18SemanticImplicantCore
import PNP.Lingas18ConjunctionDepthTheorem
import PNP.NearMaxCircuitAndLinearBounds
import PNP.HeytingFPBinaryBridge
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Normalized Boolean Circuit Conjunction-Depth Lower Bounds Atlas (Lingas18)

Master synthesis of the strictly additive, zero-black-box formalization of Andrzej Lingas,
*"Small Normalized Boolean Circuits for Semi-disjoint Bilinear Forms Require Logarithmic
Conjunction-depth"* (*CCC '18*, `10.4230/LIPIcs.CCC.2018.26`; ECCC TR18-108,
`https://eccc.weizmann.ac.il/report/2018/108/`; *TCS* '20, `10.1016/j.tcs.2020.03.005`),
**Sections 2–4** (`§4.1`, excluding Section 5 algebraic-algorithm upper bounds), built with
`0` direct Mathlib imports in the Atlas and uniting all three core modules with
`NearMaxCircuitAndLinearBounds`, kernel `decide` witnesses, clocked `Type 0` `BMPolyTimeFn`
deciders, and the four-barrier fence:

1. **Module 1 (`PNP.Lingas18NormCircuitTermCore`):** Normalized Boolean circuits, formal term
   sets `T(g)`, conjunction-depth `Lemma 4` (`|t| ≤ 2^d`), semi-disjoint bilinear forms
   (`Conv_n`, `BMM_n`), monotone depth-`1` upper bound (`Fact 1`), monotone prime-implicant
   characterization (`Lemma 2`), discrete `0`-restriction expectation (`Lemma 3`), and the
   explicit `11`-gate `[Lingas18-E1]` counterexample refuting printed syntactic `Lemma 6`.
2. **Module 2 (`PNP.Lingas18SemanticImplicantCore`):** `1`-irreducible circuit reduction across
   both `AND` and `OR` gates (`[Lingas18-E3]`), repaired **semantic** single-variable implicant
   bound (`Lemma 5`, reconvergent-DAG induction over `C[h ← 1]`), repaired **semantic** `S_g`
   accounting (`Lemma 6`: `|S_g| ≤ a_1 b_2 + b_1 a_2 ≤ k^2`), and global prime-implicant charge
   `≤ A · k^2`.
3. **Module 3 (`PNP.Lingas18ConjunctionDepthTheorem`):** Pure-`Nat`/`ℚ` discrete binomial bound
   `(1 - 1/k)^(k-2) > 1/3` (`2 ≤ k`, `[Lingas18-E2]`), `Theorem 7` (`2 ≤ k`) and `Theorem 8`
   (`1 ≤ d`), `Corollaries 9–10` (`Conv_n` `> (1/3) n^(2 - 4ε)` and `BMM_n` `> (1/3) n^(3 - 4ε)`
   beating every linear gate-elimination bound `kStep · N + b₀`), constructive De Morgan
   normalization (`≤ 2x`), `NormCircuit ↔ U_2 B2Circuit` compilation bridges into
   `NearMaxCircuitAndLinearBounds`, and the contrast against `gate_elimination_potential_barrier`.
-/

set_option autoImplicit false

namespace PNP.Lingas18NormConjunctionDepthAtlas

open PNP.Lingas18
open PNP.NearMaxCircuitAndLinearBounds

/-! ## Section 1: Core Modules 1–3 Unified Packages -/

/-- **Module 1 Package (`lingas18_module1_term_core`):**
Bundles conjunction-depth `Lemma 4`, `Conv_n`/`BMM_n` semi-disjointness & prime-implicant counts,
`Fact 1` depth-`1` monotone realization, `Lemma 2` monotone prime implicants, `Lemma 3` discrete
`0`-restriction expectation, and the explicit `11`-gate `[Lingas18-E1]` refutation of printed
syntactic `Lemma 6`. -/
theorem lingas18_module1_term_core :
    (type_of% @lingas18_lemma4_gate) ∧
    (type_of% @lingas18_lemma4_conjDepth_lits_le) ∧
    (type_of% @convForm_isSemiDisjoint) ∧
    (type_of% @convForm_totalPrimeImplicants) ∧
    (type_of% @bmmForm_isSemiDisjoint) ∧
    (type_of% @bmmForm_totalPrimeImplicants) ∧
    (type_of% @lingas18_fact1_monotone_depth1) ∧
    (type_of% @lingas18_lemma2_monotone_prime_implicant) ∧
    (type_of% @lingas18_lemma2_bilinear) ∧
    (type_of% @lingas18_lemma3_zero_restriction) ∧
    (type_of% @lingas18_lemma3_bilinear) ∧
    (type_of% @e1CounterexampleCircuit_wellFormed) ∧
    (type_of% @e1CounterexampleCircuit_computes) ∧
    (type_of% @e1CounterexampleCircuit_oneIrreducible) ∧
    (type_of% @lingas18_e1_syntactic_lemma6_refutation) :=
  ⟨@lingas18_lemma4_gate,
   @lingas18_lemma4_conjDepth_lits_le,
   @convForm_isSemiDisjoint,
   @convForm_totalPrimeImplicants,
   @bmmForm_isSemiDisjoint,
   @bmmForm_totalPrimeImplicants,
   @lingas18_fact1_monotone_depth1,
   @lingas18_lemma2_monotone_prime_implicant,
   @lingas18_lemma2_bilinear,
   @lingas18_lemma3_zero_restriction,
   @lingas18_lemma3_bilinear,
   @e1CounterexampleCircuit_wellFormed,
   @e1CounterexampleCircuit_computes,
   @e1CounterexampleCircuit_oneIrreducible,
   @lingas18_e1_syntactic_lemma6_refutation⟩

/-- **Module 2 Package (`lingas18_module2_semantic_core`):**
Bundles `1`-irreducible circuit reduction over both `AND` and `OR` gates (`[Lingas18-E3]`),
repaired semantic `Lemma 5` (`|Z_h| ≤ k`), repaired semantic `Lemma 6` (`|S_g| ≤ a_1 b_2 + b_1 a_2
≤ k^2`, `[Lingas18-E1]`), global prime-implicant charging (`≤ A · k^2`), and verification of the
repaired bound on `e1CounterexampleCircuit`. -/
theorem lingas18_module2_semantic_core :
    (type_of% @exists_oneIrreducible_reduction) ∧
    (type_of% @lingas18_lemma5_semantic) ∧
    (type_of% @semSingleVarImpSet_card_le_of_ne_const_true) ∧
    (type_of% @bilinearForm_primeImplicantPair) ∧
    (type_of% @lingasSg_mem_semantic_cross_pairs) ∧
    (type_of% @lingas18_lemma6_semantic) ∧
    (type_of% @lingas18_singleTermRep_exists_andGate) ∧
    (type_of% @lingas18_singleTermRep_card_le_andGates_mul_sq) ∧
    (type_of% @e1CounterexampleCircuit_semantic_lemma6_verified) :=
  ⟨@exists_oneIrreducible_reduction,
   @lingas18_lemma5_semantic,
   @semSingleVarImpSet_card_le_of_ne_const_true,
   @bilinearForm_primeImplicantPair,
   @lingasSg_mem_semantic_cross_pairs,
   @lingas18_lemma6_semantic,
   @lingas18_singleTermRep_exists_andGate,
   @lingas18_singleTermRep_card_le_andGates_mul_sq,
   @e1CounterexampleCircuit_semantic_lemma6_verified⟩

/-- **Module 3 Package (`lingas18_module3_conjunction_depth_theorem`):**
Bundles the exact discrete binomial bound `(1 - 1/k)^(k-2) > 1/3` (`[Lingas18-E2]`), guarded
`Theorems 7–8`, `Corollaries 9–10` for `Conv_n` and `BMM_n` (rational-exponent, exact-power, and
superlinear-over-linear forms), De Morgan normalization (`≤ 2x`), `NormCircuit ↔ U_2 B2Circuit`
compilation bridges, and the contrast against `gate_elimination_potential_barrier`. -/
theorem lingas18_module3_conjunction_depth_theorem :
    (type_of% @lingas18_one_sub_inv_pow_gt_one_third) ∧
    (type_of% @lingas18_theorem7) ∧
    (type_of% @lingas18_theorem7_one_third) ∧
    (type_of% @lingas18_theorem7_nat) ∧
    (type_of% @lingas18_theorem8) ∧
    (type_of% @lingas18_theorem8_one_third) ∧
    (type_of% @lingas18_corollary9_conv_rational) ∧
    (type_of% @lingas18_corollary9_conv_exact_power) ∧
    (type_of% @lingas18_corollary9_conv_beats_linear) ∧
    (type_of% @lingas18_corollary10_bmm_rational) ∧
    (type_of% @lingas18_corollary10_bmm_exact_power) ∧
    (type_of% @lingas18_corollary10_bmm_beats_linear) ∧
    (type_of% @deMorganToNorm_spec) ∧
    (type_of% @normToB2Slice_spec) ∧
    (type_of% @u2B2ToNorm_spec) ∧
    (type_of% @lingas18_surpasses_gate_elimination_potential_barrier) :=
  ⟨@lingas18_one_sub_inv_pow_gt_one_third,
   @lingas18_theorem7,
   @lingas18_theorem7_one_third,
   @lingas18_theorem7_nat,
   @lingas18_theorem8,
   @lingas18_theorem8_one_third,
   @lingas18_corollary9_conv_rational,
   @lingas18_corollary9_conv_exact_power,
   @lingas18_corollary9_conv_beats_linear,
   @lingas18_corollary10_bmm_rational,
   @lingas18_corollary10_bmm_exact_power,
   @lingas18_corollary10_bmm_beats_linear,
   @deMorganToNorm_spec,
   @normToB2Slice_spec,
   @u2B2ToNorm_spec,
   @lingas18_surpasses_gate_elimination_potential_barrier⟩

/-! ## Section 2: Concrete Kernel `decide` Witnesses & Depth-`1` Bilinear Circuits -/

/-- Unpack the low `m` bits of natural number `idx` into a Boolean assignment `Fin m → Bool`. -/
def unpackBits (m : Nat) (idx : Nat) (k : Fin m) : Bool :=
  (idx / 2 ^ k.val) % 2 == 1

/-- Convert a Boolean assignment `Fin m → Bool` into a `Word` of length `m`. -/
def wordOfFinBits (m : Nat) (α : Fin m → Bool) : PNP.HeytingRefutationLattice.Word :=
  (List.finRange m).map α

/-- Decidable verifier checking `e1CounterexampleCircuit` (`11` gates, `5` AND, `2` OR) against
`x_0 ∧ y_0` across all `4` inputs in `{0,1}^2` and checking its exact structural counts. -/
def e1CounterexampleDecideOk : Bool :=
  (e1CounterexampleCircuit.gates.length == 11) &&
  (e1CounterexampleCircuit.andGateCount == 5) &&
  (e1CounterexampleCircuit.orGateCount == 2) &&
  (e1CounterexampleCircuit.nonInputSize == 7) &&
  (List.finRange 4).all fun idx =>
    let α := unpackBits 2 idx.val
    e1CounterexampleCircuit.evalOut ⟨0, by decide⟩ α ==
      (α ⟨0, by decide⟩ && α ⟨1, by decide⟩)

/-- Explicit `Fact 1` depth-`1` monotone normalized circuit for `Conv_2` (`2 + 2` inputs, `3`
outputs, `4` AND-gates, `1` OR-gate). -/
def conv2Depth1Circuit : NormCircuit (2 + 2) (2 * 2 - 1) :=
  { gates :=
      [ .lit ⟨0, by decide⟩ true,  -- 0: x_0
        .lit ⟨1, by decide⟩ true,  -- 1: x_1
        .lit ⟨2, by decide⟩ true,  -- 2: y_0
        .lit ⟨3, by decide⟩ true,  -- 3: y_1
        .and 0 2,                  -- 4: x_0 ∧ y_0
        .and 0 3,                  -- 5: x_0 ∧ y_1
        .and 1 2,                  -- 6: x_1 ∧ y_0
        .or 5 6,                   -- 7: (x_0 ∧ y_1) ∨ (x_1 ∧ y_0)
        .and 1 3 ]                 -- 8: x_1 ∧ y_1
    outGate := fun o =>
      match o.val with
      | 0 => 4
      | 1 => 7
      | _ => 8 }

/-- Explicit `Fact 1` depth-`1` monotone normalized circuit for `Conv_3` (`3 + 3` inputs, `5`
outputs, `9` AND-gates, `4` OR-gates). -/
def conv3Depth1Circuit : NormCircuit (3 + 3) (2 * 3 - 1) :=
  { gates :=
      [ .lit ⟨0, by decide⟩ true,  -- 0: x_0
        .lit ⟨1, by decide⟩ true,  -- 1: x_1
        .lit ⟨2, by decide⟩ true,  -- 2: x_2
        .lit ⟨3, by decide⟩ true,  -- 3: y_0
        .lit ⟨4, by decide⟩ true,  -- 4: y_1
        .lit ⟨5, by decide⟩ true,  -- 5: y_2
        .and 0 3,                  -- 6: x_0 ∧ y_0
        .and 0 4,                  -- 7: x_0 ∧ y_1
        .and 1 3,                  -- 8: x_1 ∧ y_0
        .and 0 5,                  -- 9: x_0 ∧ y_2
        .and 1 4,                  -- 10: x_1 ∧ y_1
        .and 2 3,                  -- 11: x_2 ∧ y_0
        .and 1 5,                  -- 12: x_1 ∧ y_2
        .and 2 4,                  -- 13: x_2 ∧ y_1
        .and 2 5,                  -- 14: x_2 ∧ y_2
        .or 7 8,                   -- 15: out 1
        .or 9 10,                  -- 16: partial out 2
        .or 16 11,                 -- 17: out 2
        .or 12 13 ]                -- 18: out 3
    outGate := fun o =>
      match o.val with
      | 0 => 6
      | 1 => 15
      | 2 => 17
      | 3 => 18
      | _ => 14 }

/-- Explicit `Fact 1` depth-`1` monotone normalized circuit for `BMM_2` (`4 + 4` inputs, `4`
outputs, `8` AND-gates, `4` OR-gates). -/
def bmm2Depth1Circuit : NormCircuit (2 * 2 + 2 * 2) (2 * 2) :=
  { gates :=
      [ .lit ⟨0, by decide⟩ true,  -- 0: A_{0,0}
        .lit ⟨1, by decide⟩ true,  -- 1: A_{0,1}
        .lit ⟨2, by decide⟩ true,  -- 2: A_{1,0}
        .lit ⟨3, by decide⟩ true,  -- 3: A_{1,1}
        .lit ⟨4, by decide⟩ true,  -- 4: B_{0,0}
        .lit ⟨5, by decide⟩ true,  -- 5: B_{0,1}
        .lit ⟨6, by decide⟩ true,  -- 6: B_{1,0}
        .lit ⟨7, by decide⟩ true,  -- 7: B_{1,1}
        .and 0 4,                  -- 8: A_{0,0} ∧ B_{0,0}
        .and 1 6,                  -- 9: A_{0,1} ∧ B_{1,0}
        .or 8 9,                   -- 10: C_{0,0}
        .and 0 5,                  -- 11: A_{0,0} ∧ B_{0,1}
        .and 1 7,                  -- 12: A_{0,1} ∧ B_{1,1}
        .or 11 12,                 -- 13: C_{0,1}
        .and 2 4,                  -- 14: A_{1,0} ∧ B_{0,0}
        .and 3 6,                  -- 15: A_{1,1} ∧ B_{1,0}
        .or 14 15,                 -- 16: C_{1,0}
        .and 2 5,                  -- 17: A_{1,0} ∧ B_{0,1}
        .and 3 7,                  -- 18: A_{1,1} ∧ B_{1,1}
        .or 17 18 ]                -- 19: C_{1,1}
    outGate := fun o =>
      match o.val with
      | 0 => 10
      | 1 => 13
      | 2 => 16
      | _ => 19 }

/-- Direct Boolean evaluation of `Conv_2` output `o` on `α : Fin 4 → Bool`. -/
def conv2SpecEval (o : Fin 3) (α : Fin 4 → Bool) : Bool :=
  match o.val with
  | 0 => α ⟨0, by decide⟩ && α ⟨2, by decide⟩
  | 1 => (α ⟨0, by decide⟩ && α ⟨3, by decide⟩) || (α ⟨1, by decide⟩ && α ⟨2, by decide⟩)
  | _ => α ⟨1, by decide⟩ && α ⟨3, by decide⟩

/-- Direct Boolean evaluation of `Conv_3` output `o` on `α : Fin 6 → Bool`. -/
def conv3SpecEval (o : Fin 5) (α : Fin 6 → Bool) : Bool :=
  match o.val with
  | 0 => α ⟨0, by decide⟩ && α ⟨3, by decide⟩
  | 1 => (α ⟨0, by decide⟩ && α ⟨4, by decide⟩) || (α ⟨1, by decide⟩ && α ⟨3, by decide⟩)
  | 2 => (α ⟨0, by decide⟩ && α ⟨5, by decide⟩) || (α ⟨1, by decide⟩ && α ⟨4, by decide⟩) ||
         (α ⟨2, by decide⟩ && α ⟨3, by decide⟩)
  | 3 => (α ⟨1, by decide⟩ && α ⟨5, by decide⟩) || (α ⟨2, by decide⟩ && α ⟨4, by decide⟩)
  | _ => α ⟨2, by decide⟩ && α ⟨5, by decide⟩

/-- Direct Boolean evaluation of `BMM_2` output `o` on `α : Fin 8 → Bool`. -/
def bmm2SpecEval (o : Fin 4) (α : Fin 8 → Bool) : Bool :=
  match o.val with
  | 0 => (α ⟨0, by decide⟩ && α ⟨4, by decide⟩) || (α ⟨1, by decide⟩ && α ⟨6, by decide⟩)
  | 1 => (α ⟨0, by decide⟩ && α ⟨5, by decide⟩) || (α ⟨1, by decide⟩ && α ⟨7, by decide⟩)
  | 2 => (α ⟨2, by decide⟩ && α ⟨4, by decide⟩) || (α ⟨3, by decide⟩ && α ⟨6, by decide⟩)
  | _ => (α ⟨2, by decide⟩ && α ⟨5, by decide⟩) || (α ⟨3, by decide⟩ && α ⟨7, by decide⟩)

/-- Decidable full-truth-table, monotonicity, and `B2Circuit` compilation round-trip checker for
`conv2Depth1Circuit` across all `16` inputs in `{0,1}^4`. -/
def conv2Depth1DecideOk : Bool :=
  let b2Mid := normToB2Slice conv2Depth1Circuit ⟨1, by decide⟩
  let rtMid := u2B2ToNorm b2Mid
  (conv2Depth1Circuit.andGateCount == 4) &&
  (conv2Depth1Circuit.orGateCount == 1) &&
  (conv2Depth1Circuit.gates.all NormGate.isMonotone) &&
  (b2Mid.size ≤ conv2Depth1Circuit.nonInputSize) &&
  (rtMid.nonInputSize ≤ 2 * b2Mid.size) &&
  (List.finRange 16).all fun idx =>
    let α := unpackBits 4 idx.val
    let w := wordOfFinBits 4 α
    ((List.finRange 3).all fun o =>
      conv2Depth1Circuit.evalOut o α == conv2SpecEval o α) &&
    (b2Mid.eval w == conv2SpecEval ⟨1, by decide⟩ α) &&
    (rtMid.evalOut ⟨0, by decide⟩ α == conv2SpecEval ⟨1, by decide⟩ α)

/-- Decidable full-truth-table and monotonicity checker for `conv3Depth1Circuit`
(`9` AND-gates, `4` OR-gates) across all `64` inputs in `{0,1}^6`. -/
def conv3Depth1DecideOk : Bool :=
  (conv3Depth1Circuit.andGateCount == 9) &&
  (conv3Depth1Circuit.orGateCount == 4) &&
  (conv3Depth1Circuit.gates.all NormGate.isMonotone) &&
  (List.finRange 64).all fun idx =>
    let α := unpackBits 6 idx.val
    (List.finRange 5).all fun o =>
      conv3Depth1Circuit.evalOut o α == conv3SpecEval o α

/-- Decidable full-truth-table and monotonicity checker for `bmm2Depth1Circuit`
(`8` AND-gates, `4` OR-gates) across all `16 × 16 = 256` inputs in `{0,1}^8`. -/
def bmm2Depth1DecideOk : Bool :=
  (bmm2Depth1Circuit.andGateCount == 8) &&
  (bmm2Depth1Circuit.orGateCount == 4) &&
  (bmm2Depth1Circuit.gates.all NormGate.isMonotone) &&
  (List.finRange 16).all fun hi =>
    (List.finRange 16).all fun lo =>
      let α := unpackBits 8 (16 * hi.val + lo.val)
      (List.finRange 4).all fun o =>
        bmm2Depth1Circuit.evalOut o α == bmm2SpecEval o α

/-- `conv2Depth1Circuit` is well-formed and has output conjunction-depth `≤ 1`. -/
theorem conv2Depth1Circuit_wf_and_depth :
    conv2Depth1Circuit.WellFormed ∧ conv2Depth1Circuit.outConjDepth ≤ 1 := by
  have hwf : conv2Depth1Circuit.WellFormed := by
    refine ⟨fun o => by match o with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => simp [conv2Depth1Circuit], fun v hv => ?_⟩
    match v with
    | 0 | 1 | 2 | 3 => trivial
    | 4 | 5 | 6 | 7 | 8 => simp [conv2Depth1Circuit]
    | v + 9 => simp [conv2Depth1Circuit] at hv
  refine ⟨hwf, Finset.sup_le fun o _ => ?_⟩
  have h0 : conv2Depth1Circuit.gateConjDepth 0 = 0 := conv2Depth1Circuit.gateConjDepth_lit rfl
  have h1 : conv2Depth1Circuit.gateConjDepth 1 = 0 := conv2Depth1Circuit.gateConjDepth_lit rfl
  have h2 : conv2Depth1Circuit.gateConjDepth 2 = 0 := conv2Depth1Circuit.gateConjDepth_lit rfl
  have h3 : conv2Depth1Circuit.gateConjDepth 3 = 0 := conv2Depth1Circuit.gateConjDepth_lit rfl
  have h4 : conv2Depth1Circuit.gateConjDepth 4 = 1 := by
    rw [conv2Depth1Circuit.gateConjDepth_and hwf rfl, h0, h2]; rfl
  have h5 : conv2Depth1Circuit.gateConjDepth 5 = 1 := by
    rw [conv2Depth1Circuit.gateConjDepth_and hwf rfl, h0, h3]; rfl
  have h6 : conv2Depth1Circuit.gateConjDepth 6 = 1 := by
    rw [conv2Depth1Circuit.gateConjDepth_and hwf rfl, h1, h2]; rfl
  have h7 : conv2Depth1Circuit.gateConjDepth 7 = 1 := by
    rw [conv2Depth1Circuit.gateConjDepth_or hwf rfl, h5, h6]; rfl
  have h8 : conv2Depth1Circuit.gateConjDepth 8 = 1 := by
    rw [conv2Depth1Circuit.gateConjDepth_and hwf rfl, h1, h3]; rfl
  match o with
  | ⟨0, _⟩ => show conv2Depth1Circuit.gateConjDepth 4 ≤ 1; omega
  | ⟨1, _⟩ => show conv2Depth1Circuit.gateConjDepth 7 ≤ 1; omega
  | ⟨2, _⟩ => show conv2Depth1Circuit.gateConjDepth 8 ≤ 1; omega

/-- `conv3Depth1Circuit` is well-formed and has output conjunction-depth `≤ 1`. -/
theorem conv3Depth1Circuit_wf_and_depth :
    conv3Depth1Circuit.WellFormed ∧ conv3Depth1Circuit.outConjDepth ≤ 1 := by
  have hwf : conv3Depth1Circuit.WellFormed := by
    refine ⟨fun o => by match o with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ => simp [conv3Depth1Circuit], fun v hv => ?_⟩
    match v with
    | 0 | 1 | 2 | 3 | 4 | 5 => trivial
    | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 => simp [conv3Depth1Circuit]
    | v + 19 => simp [conv3Depth1Circuit] at hv
  refine ⟨hwf, Finset.sup_le fun o _ => ?_⟩
  have h0 : conv3Depth1Circuit.gateConjDepth 0 = 0 := conv3Depth1Circuit.gateConjDepth_lit rfl
  have h1 : conv3Depth1Circuit.gateConjDepth 1 = 0 := conv3Depth1Circuit.gateConjDepth_lit rfl
  have h2 : conv3Depth1Circuit.gateConjDepth 2 = 0 := conv3Depth1Circuit.gateConjDepth_lit rfl
  have h3 : conv3Depth1Circuit.gateConjDepth 3 = 0 := conv3Depth1Circuit.gateConjDepth_lit rfl
  have h4 : conv3Depth1Circuit.gateConjDepth 4 = 0 := conv3Depth1Circuit.gateConjDepth_lit rfl
  have h5 : conv3Depth1Circuit.gateConjDepth 5 = 0 := conv3Depth1Circuit.gateConjDepth_lit rfl
  have h6 : conv3Depth1Circuit.gateConjDepth 6 = 1 := by
    rw [conv3Depth1Circuit.gateConjDepth_and hwf rfl, h0, h3]; rfl
  have h7 : conv3Depth1Circuit.gateConjDepth 7 = 1 := by
    rw [conv3Depth1Circuit.gateConjDepth_and hwf rfl, h0, h4]; rfl
  have h8 : conv3Depth1Circuit.gateConjDepth 8 = 1 := by
    rw [conv3Depth1Circuit.gateConjDepth_and hwf rfl, h1, h3]; rfl
  have h9 : conv3Depth1Circuit.gateConjDepth 9 = 1 := by
    rw [conv3Depth1Circuit.gateConjDepth_and hwf rfl, h0, h5]; rfl
  have h10 : conv3Depth1Circuit.gateConjDepth 10 = 1 := by
    rw [conv3Depth1Circuit.gateConjDepth_and hwf rfl, h1, h4]; rfl
  have h11 : conv3Depth1Circuit.gateConjDepth 11 = 1 := by
    rw [conv3Depth1Circuit.gateConjDepth_and hwf rfl, h2, h3]; rfl
  have h12 : conv3Depth1Circuit.gateConjDepth 12 = 1 := by
    rw [conv3Depth1Circuit.gateConjDepth_and hwf rfl, h1, h5]; rfl
  have h13 : conv3Depth1Circuit.gateConjDepth 13 = 1 := by
    rw [conv3Depth1Circuit.gateConjDepth_and hwf rfl, h2, h4]; rfl
  have h14 : conv3Depth1Circuit.gateConjDepth 14 = 1 := by
    rw [conv3Depth1Circuit.gateConjDepth_and hwf rfl, h2, h5]; rfl
  have h15 : conv3Depth1Circuit.gateConjDepth 15 = 1 := by
    rw [conv3Depth1Circuit.gateConjDepth_or hwf rfl, h7, h8]; rfl
  have h16 : conv3Depth1Circuit.gateConjDepth 16 = 1 := by
    rw [conv3Depth1Circuit.gateConjDepth_or hwf rfl, h9, h10]; rfl
  have h17 : conv3Depth1Circuit.gateConjDepth 17 = 1 := by
    rw [conv3Depth1Circuit.gateConjDepth_or hwf rfl, h16, h11]; rfl
  have h18 : conv3Depth1Circuit.gateConjDepth 18 = 1 := by
    rw [conv3Depth1Circuit.gateConjDepth_or hwf rfl, h12, h13]; rfl
  match o with
  | ⟨0, _⟩ => show conv3Depth1Circuit.gateConjDepth 6 ≤ 1; omega
  | ⟨1, _⟩ => show conv3Depth1Circuit.gateConjDepth 15 ≤ 1; omega
  | ⟨2, _⟩ => show conv3Depth1Circuit.gateConjDepth 17 ≤ 1; omega
  | ⟨3, _⟩ => show conv3Depth1Circuit.gateConjDepth 18 ≤ 1; omega
  | ⟨4, _⟩ => show conv3Depth1Circuit.gateConjDepth 14 ≤ 1; omega

/-- `bmm2Depth1Circuit` is well-formed and has output conjunction-depth `≤ 1`. -/
theorem bmm2Depth1Circuit_wf_and_depth :
    bmm2Depth1Circuit.WellFormed ∧ bmm2Depth1Circuit.outConjDepth ≤ 1 := by
  have hwf : bmm2Depth1Circuit.WellFormed := by
    refine ⟨fun o => by match o with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => simp [bmm2Depth1Circuit], fun v hv => ?_⟩
    match v with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => trivial
    | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 => simp [bmm2Depth1Circuit]
    | v + 20 => simp [bmm2Depth1Circuit] at hv
  refine ⟨hwf, Finset.sup_le fun o _ => ?_⟩
  have h0 : bmm2Depth1Circuit.gateConjDepth 0 = 0 := bmm2Depth1Circuit.gateConjDepth_lit rfl
  have h1 : bmm2Depth1Circuit.gateConjDepth 1 = 0 := bmm2Depth1Circuit.gateConjDepth_lit rfl
  have h2 : bmm2Depth1Circuit.gateConjDepth 2 = 0 := bmm2Depth1Circuit.gateConjDepth_lit rfl
  have h3 : bmm2Depth1Circuit.gateConjDepth 3 = 0 := bmm2Depth1Circuit.gateConjDepth_lit rfl
  have h4 : bmm2Depth1Circuit.gateConjDepth 4 = 0 := bmm2Depth1Circuit.gateConjDepth_lit rfl
  have h5 : bmm2Depth1Circuit.gateConjDepth 5 = 0 := bmm2Depth1Circuit.gateConjDepth_lit rfl
  have h6 : bmm2Depth1Circuit.gateConjDepth 6 = 0 := bmm2Depth1Circuit.gateConjDepth_lit rfl
  have h7 : bmm2Depth1Circuit.gateConjDepth 7 = 0 := bmm2Depth1Circuit.gateConjDepth_lit rfl
  have h8 : bmm2Depth1Circuit.gateConjDepth 8 = 1 := by
    rw [bmm2Depth1Circuit.gateConjDepth_and hwf rfl, h0, h4]; rfl
  have h9 : bmm2Depth1Circuit.gateConjDepth 9 = 1 := by
    rw [bmm2Depth1Circuit.gateConjDepth_and hwf rfl, h1, h6]; rfl
  have h10 : bmm2Depth1Circuit.gateConjDepth 10 = 1 := by
    rw [bmm2Depth1Circuit.gateConjDepth_or hwf rfl, h8, h9]; rfl
  have h11 : bmm2Depth1Circuit.gateConjDepth 11 = 1 := by
    rw [bmm2Depth1Circuit.gateConjDepth_and hwf rfl, h0, h5]; rfl
  have h12 : bmm2Depth1Circuit.gateConjDepth 12 = 1 := by
    rw [bmm2Depth1Circuit.gateConjDepth_and hwf rfl, h1, h7]; rfl
  have h13 : bmm2Depth1Circuit.gateConjDepth 13 = 1 := by
    rw [bmm2Depth1Circuit.gateConjDepth_or hwf rfl, h11, h12]; rfl
  have h14 : bmm2Depth1Circuit.gateConjDepth 14 = 1 := by
    rw [bmm2Depth1Circuit.gateConjDepth_and hwf rfl, h2, h4]; rfl
  have h15 : bmm2Depth1Circuit.gateConjDepth 15 = 1 := by
    rw [bmm2Depth1Circuit.gateConjDepth_and hwf rfl, h3, h6]; rfl
  have h16 : bmm2Depth1Circuit.gateConjDepth 16 = 1 := by
    rw [bmm2Depth1Circuit.gateConjDepth_or hwf rfl, h14, h15]; rfl
  have h17 : bmm2Depth1Circuit.gateConjDepth 17 = 1 := by
    rw [bmm2Depth1Circuit.gateConjDepth_and hwf rfl, h2, h5]; rfl
  have h18 : bmm2Depth1Circuit.gateConjDepth 18 = 1 := by
    rw [bmm2Depth1Circuit.gateConjDepth_and hwf rfl, h3, h7]; rfl
  have h19 : bmm2Depth1Circuit.gateConjDepth 19 = 1 := by
    rw [bmm2Depth1Circuit.gateConjDepth_or hwf rfl, h17, h18]; rfl
  match o with
  | ⟨0, _⟩ => show bmm2Depth1Circuit.gateConjDepth 10 ≤ 1; omega
  | ⟨1, _⟩ => show bmm2Depth1Circuit.gateConjDepth 13 ≤ 1; omega
  | ⟨2, _⟩ => show bmm2Depth1Circuit.gateConjDepth 16 ≤ 1; omega
  | ⟨3, _⟩ => show bmm2Depth1Circuit.gateConjDepth 19 ≤ 1; omega

/-- Decidable pure-`Nat` witness checking `k^(k - 2) < 3 * (k - 1)^(k - 2)` (equivalent to
`(1 - 1/k)^(k - 2) > 1/3`, `[Lingas18-E2]`). -/
def oneThirdBinomialNatCheck (k : Nat) : Bool :=
  decide (k ^ (k - 2) < 3 * (k - 1) ^ (k - 2))

/-- **Kernel `decide` & Concrete Lingas18 Witnesses (`lingas18_kernel_decide_witnesses`):**
1. `[Lingas18-E1]` `11`-gate counterexample: `e1CounterexampleDecideOk = true` (`decide`), paired
   with `@lingas18_e1_syntactic_lemma6_refutation` and
   `@e1CounterexampleCircuit_semantic_lemma6_verified`;
2. `Conv_2` depth-`1` monotone circuit (`4` AND, `1` OR) + `normToB2Slice` + `u2B2ToNorm`
   round-trip verified across all `16` inputs (`conv2Depth1DecideOk = true`, `decide`, plus
   `conv2Depth1Circuit_wf_and_depth`);
3. `Conv_3` depth-`1` monotone circuit (`9` AND, `4` OR) verified across all `64` inputs
   (`conv3Depth1DecideOk = true`, `decide`, plus `conv3Depth1Circuit_wf_and_depth`);
4. `BMM_2` depth-`1` monotone circuit (`8` AND, `4` OR) verified across all `256` inputs
   (`bmm2Depth1DecideOk = true`, `decide`, plus `bmm2Depth1Circuit_wf_and_depth`);
5. Exact `[Lingas18-E2]` binomial inequality `k^(k - 2) < 3 * (k - 1)^(k - 2)` verified by `decide`
   at `k = 2, 3, 4, 8, 16`. -/
theorem lingas18_kernel_decide_witnesses :
    (e1CounterexampleDecideOk = true ∧
      type_of% @lingas18_e1_syntactic_lemma6_refutation ∧
      type_of% @e1CounterexampleCircuit_semantic_lemma6_verified) ∧
    (conv2Depth1DecideOk = true ∧ type_of% @conv2Depth1Circuit_wf_and_depth ∧
      conv3Depth1DecideOk = true ∧ type_of% @conv3Depth1Circuit_wf_and_depth ∧
      bmm2Depth1DecideOk = true ∧ type_of% @bmm2Depth1Circuit_wf_and_depth) ∧
    (oneThirdBinomialNatCheck 2 = true ∧ oneThirdBinomialNatCheck 3 = true ∧
      oneThirdBinomialNatCheck 4 = true ∧ oneThirdBinomialNatCheck 8 = true ∧
      oneThirdBinomialNatCheck 16 = true) :=
  ⟨⟨by decide, @lingas18_e1_syntactic_lemma6_refutation,
    @e1CounterexampleCircuit_semantic_lemma6_verified⟩,
   ⟨by decide, @conv2Depth1Circuit_wf_and_depth,
    by decide, @conv3Depth1Circuit_wf_and_depth,
    by decide, @bmm2Depth1Circuit_wf_and_depth⟩,
   ⟨by decide, by decide, by decide, by decide, by decide⟩⟩

/-! ## Section 3: Live Cross-Module Bridge into `NearMaxCircuitAndLinearBounds` -/

/-- **Published Cross-Module Anchors Bridge (`lingas18_cross_module_anchors_bridge`):**
Connects Lingas's superlinear normalized conjunction-depth bounds (`Conv_n`, `BMM_n`) and
constructive `NormCircuit ↔ U_2 B2Circuit` bridges directly to `NearMaxCircuitAndLinearBounds`
(`b2_gate_elim_two_n_bound`, `u2_parity_three_n_bound`, `gate_elimination_potential_barrier`,
and `exp_gap_over_linear_barrier`). -/
theorem lingas18_cross_module_anchors_bridge :
    (type_of% @deMorganToNorm_spec) ∧
    (type_of% @normToB2Slice_spec) ∧
    (type_of% @u2B2ToNorm_spec) ∧
    (type_of% @lingas18_surpasses_gate_elimination_potential_barrier) ∧
    (type_of% @PNP.NearMaxCircuitAndLinearBounds.b2_gate_elim_two_n_bound) ∧
    (type_of% @PNP.NearMaxCircuitAndLinearBounds.u2_parity_three_n_bound) ∧
    (type_of% @PNP.NearMaxCircuitAndLinearBounds.gate_elimination_potential_barrier) ∧
    (type_of% @PNP.NearMaxCircuitAndLinearBounds.exp_gap_over_linear_barrier) :=
  ⟨@deMorganToNorm_spec,
   @normToB2Slice_spec,
   @u2B2ToNorm_spec,
   @lingas18_surpasses_gate_elimination_potential_barrier,
   @PNP.NearMaxCircuitAndLinearBounds.b2_gate_elim_two_n_bound,
   @PNP.NearMaxCircuitAndLinearBounds.u2_parity_three_n_bound,
   @PNP.NearMaxCircuitAndLinearBounds.gate_elimination_potential_barrier,
   @PNP.NearMaxCircuitAndLinearBounds.exp_gap_over_linear_barrier⟩

/-! ## Section 4: Constructive Clocked `Type 0` `BMPolyTimeFn` Deciders -/

/-- Extract the `k`-th bit window (`[]` or `[b]`) of a binary `Word`. -/
def wordBitWindow : Nat → PNP.HeytingRefutationLattice.Word → PNP.HeytingRefutationLattice.Word
  | 0, w => match w with | [] => [] | b :: _ => [b]
  | k + 1, w => wordBitWindow k w.tail

/-- `wordBitWindow k` lies in `CorePolyTimeFn` for every fixed bit position `k`. -/
theorem core_wordBitWindow (k : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (wordBitWindow k) := by
  induction k with
  | zero => exact PNP.HeytingFPBinaryBridge.core_headBit
  | succ _ ih =>
      exact (PNP.HeytingFPBinaryBridge.core_comp ih
        PNP.HeytingFPBinaryBridge.core_tailW).of_eq fun _ => rfl

/-- Boolean indicator testing whether the `k`-th bit of `w : Word` is `true`. -/
def wordBitBool (k : Nat) (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  wordBitWindow k w == [true]

/-- Single-bit output of `wordBitBool k` lies in `CorePolyTimeFn`. -/
theorem core_wordBitBool (k : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [wordBitBool k w]) :=
  (PNP.HeytingFPBinaryBridge.core_eq (core_wordBitWindow k)
    (PNP.HeytingFPBinaryBridge.core_const [true])).of_eq fun _ => rfl

/-- Fixed-depth decision-tree evaluator reading `rem` bits starting at `idx` and invoking `leaf`. -/
def bitTreeEval (leaf : Nat → Bool) (idx rem acc : Nat)
    (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  match rem with
  | 0 => leaf acc
  | r + 1 =>
      if wordBitBool idx w then bitTreeEval leaf (idx + 1) r (2 * acc + 1) w
      else bitTreeEval leaf (idx + 1) r (2 * acc) w

/-- Every fixed-depth `bitTreeEval` lies in `CorePolyTimeFn`. -/
theorem core_bitTreeEval (leaf : Nat → Bool) (idx rem acc : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [bitTreeEval leaf idx rem acc w]) := by
  induction rem generalizing idx acc with
  | zero => exact PNP.HeytingFPBinaryBridge.core_const [leaf acc]
  | succ r ih =>
      exact (PNP.HeytingFPBinaryBridge.core_iteBool (core_wordBitBool idx)
        (ih (idx + 1) (2 * acc + 1)) (ih (idx + 1) (2 * acc))).of_eq fun w => by
          dsimp only [bitTreeEval]; cases wordBitBool idx w <;> rfl

/-- Single-step unfolding identity for `bitTreeEval`. -/
theorem bitTreeEval_step (leaf : Nat → Bool) (idx r acc : Nat)
    (w : PNP.HeytingRefutationLattice.Word) :
    bitTreeEval leaf idx (r + 1) acc w =
      bitTreeEval leaf (idx + 1) r (2 * acc + (wordBitBool idx w).toNat) w := by
  dsimp only [bitTreeEval]; cases wordBitBool idx w <;> rfl

/-- Leaf decoder for `Conv_2` middle output `(x_0 ∧ y_1) ∨ (x_1 ∧ y_0)` from `4`-bit accumulator. -/
def conv2MidLeafBool (acc : Nat) : Bool :=
  conv2SpecEval ⟨1, by decide⟩ fun j => decide ((acc / 2 ^ (3 - j.val)) % 2 = 1)

/-- Leaf decoder for `Conv_3` middle output `(x_0 ∧ y_2) ∨ (x_1 ∧ y_1) ∨ (x_2 ∧ y_0)` from `6`-bit
accumulator. -/
def conv3MidLeafBool (acc : Nat) : Bool :=
  conv3SpecEval ⟨2, by decide⟩ fun j => decide ((acc / 2 ^ (5 - j.val)) % 2 = 1)

/-- Leaf decoder for `BMM_2` entry `C_{0,0} = (A_{0,0} ∧ B_{0,0}) ∨ (A_{0,1} ∧ B_{1,0})` from
`8`-bit accumulator. -/
def bmm2Entry00LeafBool (acc : Nat) : Bool :=
  bmm2SpecEval ⟨0, by decide⟩ fun j => decide ((acc / 2 ^ (7 - j.val)) % 2 = 1)

/-- Constructive `Type 0` clocked decider on `Word` evaluating `Conv_2` middle output (`4` bits). -/
def conv2MidWord (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  bitTreeEval conv2MidLeafBool 0 4 0 w

/-- Constructive `Type 0` clocked decider on `Word` evaluating `Conv_3` middle output (`6` bits). -/
def conv3MidWord (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  bitTreeEval conv3MidLeafBool 0 6 0 w

/-- Constructive `Type 0` clocked decider on `Word` evaluating `BMM_2` entry `C_{0,0}` (`8` bits). -/
def bmm2Entry00Word (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  bitTreeEval bmm2Entry00LeafBool 0 8 0 w

/-- Concrete embedding of `4` bits into `Fin 4 → Bool`. -/
def wordBitsTo4 (b0 b1 b2 b3 : Bool) : Fin 4 → Bool :=
  fun i => match i.val with | 0 => b0 | 1 => b1 | 2 => b2 | _ => b3

/-- Concrete embedding of `6` bits into `Fin 6 → Bool`. -/
def wordBitsTo6 (b0 b1 b2 b3 b4 b5 : Bool) : Fin 6 → Bool :=
  fun i => match i.val with
    | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | _ => b5

/-- Concrete embedding of `8` bits into `Fin 8 → Bool`. -/
def wordBitsTo8 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : Fin 8 → Bool :=
  fun i => match i.val with
    | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5 | 6 => b6 | _ => b7

/-- Constructive clocked `CorePolyTimeFn`, `BMPolyTimeFn`, and `PolyTimeFn` certificates for
`conv2MidWord`, `conv3MidWord`, and `bmm2Entry00Word`. -/
theorem lingas18_type0_deciders_clocked_polytime :
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [conv2MidWord w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [conv2MidWord w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [conv2MidWord w])) ∧
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [conv3MidWord w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [conv3MidWord w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [conv3MidWord w])) ∧
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [bmm2Entry00Word w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [bmm2Entry00Word w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [bmm2Entry00Word w])) := by
  have h1 := core_bitTreeEval conv2MidLeafBool 0 4 0
  have h2 := core_bitTreeEval conv3MidLeafBool 0 6 0
  have h3 := core_bitTreeEval bmm2Entry00LeafBool 0 8 0
  exact ⟨⟨h1, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h1, h1.toPolyTimeFn⟩,
   ⟨h2, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h2, h2.toPolyTimeFn⟩,
   ⟨h3, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h3, h3.toPolyTimeFn⟩⟩

/-- Exact pointwise agreement of `conv2MidWord`, `conv3MidWord`, and `bmm2Entry00Word` with
`conv2Depth1Circuit`, `conv3Depth1Circuit`, and `bmm2Depth1Circuit` across all `16`, `64`, and
`256` input bit tuples respectively. -/
theorem lingas18_type0_deciders_agree :
    (∀ b0 b1 b2 b3 : Bool,
      conv2MidWord [b0, b1, b2, b3] =
        conv2Depth1Circuit.evalOut ⟨1, by decide⟩ (wordBitsTo4 b0 b1 b2 b3)) ∧
    (∀ b0 b1 b2 b3 b4 b5 : Bool,
      conv3MidWord [b0, b1, b2, b3, b4, b5] =
        conv3Depth1Circuit.evalOut ⟨2, by decide⟩ (wordBitsTo6 b0 b1 b2 b3 b4 b5)) ∧
    (∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
      bmm2Entry00Word [b0, b1, b2, b3, b4, b5, b6, b7] =
        bmm2Depth1Circuit.evalOut ⟨0, by decide⟩ (wordBitsTo8 b0 b1 b2 b3 b4 b5 b6 b7)) := by
  refine ⟨fun b0 b1 b2 b3 => ?_, fun b0 b1 b2 b3 b4 b5 => ?_,
    fun b0 b1 b2 b3 b4 b5 b6 b7 => ?_⟩
  · cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
  · dsimp only [conv3MidWord]
    have hb0 : wordBitBool 0 [b0, b1, b2, b3, b4, b5] = b0 := by cases b0 <;> rfl
    have hb1 : wordBitBool 1 [b0, b1, b2, b3, b4, b5] = b1 := by cases b1 <;> rfl
    have hb2 : wordBitBool 2 [b0, b1, b2, b3, b4, b5] = b2 := by cases b2 <;> rfl
    have hb3 : wordBitBool 3 [b0, b1, b2, b3, b4, b5] = b3 := by cases b3 <;> rfl
    have hb4 : wordBitBool 4 [b0, b1, b2, b3, b4, b5] = b4 := by cases b4 <;> rfl
    have hb5 : wordBitBool 5 [b0, b1, b2, b3, b4, b5] = b5 := by cases b5 <;> rfl
    rw [bitTreeEval_step, hb0, bitTreeEval_step, hb1, bitTreeEval_step, hb2,
      bitTreeEval_step, hb3, bitTreeEval_step, hb4, bitTreeEval_step, hb5]
    dsimp only [bitTreeEval, conv3MidLeafBool, conv3SpecEval]
    have hlt : ∀ x : Bool, x.toNat ≤ 1 := fun x => by cases x <;> decide
    have h0 := hlt b0; have h1 := hlt b1; have h2 := hlt b2
    have h3 := hlt b3; have h4 := hlt b4; have h5 := hlt b5
    have hbit : ∀ (j : Fin 6),
        decide ((((((((0 + b0.toNat) * 2 + b1.toNat) * 2 + b2.toNat) * 2 + b3.toNat) * 2 +
          b4.toNat) * 2 + b5.toNat) / 2 ^ (5 - j.val)) % 2 = 1) =
          wordBitsTo6 b0 b1 b2 b3 b4 b5 j := by
      intro j; match j with
      | ⟨0, _⟩ => cases b0 <;> simp [wordBitsTo6] <;> omega
      | ⟨1, _⟩ => cases b1 <;> simp [wordBitsTo6] <;> omega
      | ⟨2, _⟩ => cases b2 <;> simp [wordBitsTo6] <;> omega
      | ⟨3, _⟩ => cases b3 <;> simp [wordBitsTo6] <;> omega
      | ⟨4, _⟩ => cases b4 <;> simp [wordBitsTo6] <;> omega
      | ⟨5, _⟩ => cases b5 <;> simp [wordBitsTo6]
    have heq_spec :
        conv3Depth1Circuit.evalOut ⟨2, by decide⟩ (wordBitsTo6 b0 b1 b2 b3 b4 b5) =
          conv3SpecEval ⟨2, by decide⟩ (wordBitsTo6 b0 b1 b2 b3 b4 b5) := by
      rfl
    rw [heq_spec]
    dsimp only [conv3SpecEval]
    have hacc :
        (2 * (2 * (2 * (2 * (2 * (2 * 0 + b0.toNat) + b1.toNat) + b2.toNat) + b3.toNat) +
          b4.toNat) + b5.toNat) =
        ((((((0 + b0.toNat) * 2 + b1.toNat) * 2 + b2.toNat) * 2 + b3.toNat) * 2 +
          b4.toNat) * 2 + b5.toNat) := by omega
    rw [hacc]
    rw [hbit ⟨0, by decide⟩, hbit ⟨5, by decide⟩, hbit ⟨1, by decide⟩, hbit ⟨4, by decide⟩,
      hbit ⟨2, by decide⟩, hbit ⟨3, by decide⟩]
  · dsimp only [bmm2Entry00Word]
    have hb0 : wordBitBool 0 [b0, b1, b2, b3, b4, b5, b6, b7] = b0 := by cases b0 <;> rfl
    have hb1 : wordBitBool 1 [b0, b1, b2, b3, b4, b5, b6, b7] = b1 := by cases b1 <;> rfl
    have hb2 : wordBitBool 2 [b0, b1, b2, b3, b4, b5, b6, b7] = b2 := by cases b2 <;> rfl
    have hb3 : wordBitBool 3 [b0, b1, b2, b3, b4, b5, b6, b7] = b3 := by cases b3 <;> rfl
    have hb4 : wordBitBool 4 [b0, b1, b2, b3, b4, b5, b6, b7] = b4 := by cases b4 <;> rfl
    have hb5 : wordBitBool 5 [b0, b1, b2, b3, b4, b5, b6, b7] = b5 := by cases b5 <;> rfl
    have hb6 : wordBitBool 6 [b0, b1, b2, b3, b4, b5, b6, b7] = b6 := by cases b6 <;> rfl
    have hb7 : wordBitBool 7 [b0, b1, b2, b3, b4, b5, b6, b7] = b7 := by cases b7 <;> rfl
    rw [bitTreeEval_step, hb0, bitTreeEval_step, hb1, bitTreeEval_step, hb2,
      bitTreeEval_step, hb3, bitTreeEval_step, hb4, bitTreeEval_step, hb5,
      bitTreeEval_step, hb6, bitTreeEval_step, hb7]
    dsimp only [bitTreeEval, bmm2Entry00LeafBool, bmm2SpecEval]
    have hlt : ∀ x : Bool, x.toNat ≤ 1 := fun x => by cases x <;> decide
    have h0 := hlt b0; have h1 := hlt b1; have h2 := hlt b2; have h3 := hlt b3
    have h4 := hlt b4; have h5 := hlt b5; have h6 := hlt b6; have h7 := hlt b7
    have hbit : ∀ (j : Fin 8),
        decide ((((((((((0 + b0.toNat) * 2 + b1.toNat) * 2 + b2.toNat) * 2 + b3.toNat) * 2 +
          b4.toNat) * 2 + b5.toNat) * 2 + b6.toNat) * 2 + b7.toNat) / 2 ^ (7 - j.val)) % 2 = 1) =
          wordBitsTo8 b0 b1 b2 b3 b4 b5 b6 b7 j := by
      intro j; match j with
      | ⟨0, _⟩ => cases b0 <;> simp [wordBitsTo8] <;> omega
      | ⟨1, _⟩ => cases b1 <;> simp [wordBitsTo8] <;> omega
      | ⟨2, _⟩ => cases b2 <;> simp [wordBitsTo8] <;> omega
      | ⟨3, _⟩ => cases b3 <;> simp [wordBitsTo8] <;> omega
      | ⟨4, _⟩ => cases b4 <;> simp [wordBitsTo8] <;> omega
      | ⟨5, _⟩ => cases b5 <;> simp [wordBitsTo8] <;> omega
      | ⟨6, _⟩ => cases b6 <;> simp [wordBitsTo8] <;> omega
      | ⟨7, _⟩ => cases b7 <;> simp [wordBitsTo8]
    have heq_spec :
        bmm2Depth1Circuit.evalOut ⟨0, by decide⟩ (wordBitsTo8 b0 b1 b2 b3 b4 b5 b6 b7) =
          bmm2SpecEval ⟨0, by decide⟩ (wordBitsTo8 b0 b1 b2 b3 b4 b5 b6 b7) := by
      rfl
    rw [heq_spec]
    dsimp only [bmm2SpecEval]
    have hacc :
        (2 * (2 * (2 * (2 * (2 * (2 * (2 * (2 * 0 + b0.toNat) + b1.toNat) + b2.toNat) +
          b3.toNat) + b4.toNat) + b5.toNat) + b6.toNat) + b7.toNat) =
        ((((((((0 + b0.toNat) * 2 + b1.toNat) * 2 + b2.toNat) * 2 + b3.toNat) * 2 +
          b4.toNat) * 2 + b5.toNat) * 2 + b6.toNat) * 2 + b7.toNat) := by omega
    rw [hacc]
    rw [hbit ⟨0, by decide⟩, hbit ⟨4, by decide⟩, hbit ⟨1, by decide⟩, hbit ⟨6, by decide⟩]
    rfl

/-! ## Section 5: Peano-Free Four-Barrier Fence, Master Package, & Isolated Capstone -/

/-- **Peano-Free Four-Barrier Fence & `Type 0` Lattice Bridge
(`lingas18_four_barriers_and_type0_peano_free`):**
Couples the clocked `Type 0` `BMPolyTimeFn` deciders, `decide` witnesses, and
`HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis` with relativization / algebrization
(`AlgebrizationBarrier`), Razborov–Rudich natural proofs (`NaturalProofsBarrier`), Pich
`VTC⁰`/`VNC¹` unprovability (`PichVTC0AndVNC1Unprovability`), and choice-free constructive
separations (`GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`). -/
theorem lingas18_four_barriers_and_type0_peano_free :
    (type_of% @lingas18_type0_deciders_clocked_polytime) ∧
    (type_of% @lingas18_type0_deciders_agree) ∧
    (type_of% @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis) ∧
    (type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np) ∧
    (type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis) ∧
    (type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast) ∧
    (type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free) :=
  ⟨@lingas18_type0_deciders_clocked_polytime,
   @lingas18_type0_deciders_agree,
   @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis,
   @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np,
   @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf,
   @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast,
   @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩

/-- Master **Lingas18 Normalized Conjunction-Depth Package** uniting Modules 1–3, kernel `decide`
witnesses (`[Lingas18-E1]`, `Conv_2`/`Conv_3`/`BMM_2` depth-`1` circuits, `[Lingas18-E2]`
binomial checks), `NearMaxCircuitAndLinearBounds` cross-module bridges, clocked `Type 0` deciders,
and the Peano-free four-barrier fence. -/
structure Lingas18NormConjunctionDepthPackage : Prop where
  -- Module 1 (`NormCircuit`, `T(g)`, `Lemma 4`, `Fact 1`, `Lemmas 2–3`, `[Lingas18-E1]` refutation).
  module1TermCore : type_of% @lingas18_module1_term_core
  -- Module 2 (`1`-irreducibility `[Lingas18-E3]`, repaired semantic `Lemmas 5–6`, `≤ A · k^2`).
  module2SemanticCore : type_of% @lingas18_module2_semantic_core
  -- Module 3 (`(1-1/k)^(k-2) > 1/3`, `Theorems 7–8`, `Corollaries 9–10`, `B_2` bridges).
  module3ConjunctionDepthTheorem : type_of% @lingas18_module3_conjunction_depth_theorem
  -- Kernel `decide` witnesses (`[Lingas18-E1]`, `Conv_2`/`Conv_3`/`BMM_2`, `[Lingas18-E2]`).
  decideWitnesses : type_of% @lingas18_kernel_decide_witnesses
  -- Live cross-module bridge into `NearMaxCircuitAndLinearBounds`.
  crossModuleAnchors : type_of% @lingas18_cross_module_anchors_bridge
  -- Constructive `Type 0` clocked deciders & Peano-free four-barrier fence.
  type0AndBarriersPeanoFree : type_of% @lingas18_four_barriers_and_type0_peano_free

/-- **Peano-Free Master Atlas (`lingas18_norm_conjunction_depth_peano_free_atlas`):**
Constructive witness of `Lingas18NormConjunctionDepthPackage` with zero Peano consistency
assumption. -/
theorem lingas18_norm_conjunction_depth_peano_free_atlas :
    Lingas18NormConjunctionDepthPackage where
  module1TermCore := lingas18_module1_term_core
  module2SemanticCore := lingas18_module2_semantic_core
  module3ConjunctionDepthTheorem := lingas18_module3_conjunction_depth_theorem
  decideWitnesses := lingas18_kernel_decide_witnesses
  crossModuleAnchors := lingas18_cross_module_anchors_bridge
  type0AndBarriersPeanoFree := lingas18_four_barriers_and_type0_peano_free

/-- **Isolated Peano-Consistent Grand Capstone (`lingas18_norm_conjunction_depth_grand_capstone`):**
The sole theorem in the Lingas18 formalization assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing
`Lingas18NormConjunctionDepthPackage` with
`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem lingas18_norm_conjunction_depth_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    Lingas18NormConjunctionDepthPackage ∧
    (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨lingas18_norm_conjunction_depth_peano_free_atlas,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.Lingas18NormConjunctionDepthAtlas
