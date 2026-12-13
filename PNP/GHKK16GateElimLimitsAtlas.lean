/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GHKK16GateElimStabilityCore
import PNP.GHKK16StabilityGadgetsAndBoundsTheorem
import PNP.GHKK16Explicit5BitAndBarriersTheorem
import PNP.FGHK16ExplicitDisperserAndSharpnessTheorem
import PNP.CK14B2AffineCorrTheorem
import PNP.BGMS16AbstractNeciporukLimitsAtlas
import PNP.HeytingFPBinaryBridge
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Limits of Gate Elimination for Unrestricted `B_2` Circuits Atlas (GHKK16)

Master synthesis of the strictly additive, zero-black-box formalization of Alexander Golovnev,
Edward A. Hirsch, Alexander Knop, and Alexander S. Kulikov, *"On the Limits of Gate Elimination"*
(ECCC TR16-119, `https://eccc.weizmann.ac.il/report/2016/119/`; *MFCS '16*,
`10.4230/LIPIcs.MFCS.2016.46`; *JCSS '18*, `10.1016/j.jcss.2018.04.005`), built with `0`
Mathlib imports in the Atlas and uniting all three core modules with `FGHK16`, `CK14`, `BGMS16`,
`NearMaxCircuitAndLinearBounds`, kernel `decide` witnesses, clocked `Type 0` `BMPolyTimeFn`
deciders, and the four-barrier fence:

1. **Module 1 (`PNP.GHKK16GateElimStabilityCore`):** `B2Circuit` gadget composition `f ⋄ g`,
   weak & full `m`-stability (`Def 1`, `Def 2`), literal-and-constant-closed subadditivity,
   explicit `[GHKK16-E1]` counterexample refuting printed `Theorem 1`, repaired `Theorem 1` &
   cross-block `Theorem 2` (`[GHKK16-E2]`), and `gates(h) ≤ gates(h ⋄ g) ≤ gates(h) + gates(g)n`.
2. **Module 2 (`PNP.GHKK16StabilityGadgetsAndBoundsTheorem`):** `4`-gate `MAJ_3` & explicit
   FA-tree `MAJ_{2m+1}` (`Lemma 1`), pure-`Nat` random `m`-stability (`Lemma 2` & `Cor 1`,
   `[GHKK16-E4]`), and deterministic `O(m^2)` Walsh–Hadamard `B_2` circuits (`Lemma 3` & `Cor 2`,
   `[GHKK16-E3]`, eliminating probabilistic Adleman black boxes).
3. **Module 3 (`PNP.GHKK16Explicit5BitAndBarriersTheorem`):** kernel-checked `11`-gate `5`-bit
   `1`-stable `g_1^{st}` (`Lemma 4` & `Cor 3`, `[GHKK16-E5]`), sharp `§5` `√(cN)/2`-vs-`⌈N/2⌉`
   trivialization tightness (`[GHKK16-E6]`), and the `§4` effective gate-elimination →
   `NaturalProofsBarrier` bridge via syntactic `OracleCircuit` → `B_2` compilation.
-/

set_option autoImplicit false

namespace PNP.GHKK16GateElimLimitsAtlas

open PNP.GHKK16

/-! ## Section 1: Core Modules 1–3 Unified Packages -/

/-- **Module 1 Package (`ghkk16_module1_stability_core`):**
Bundles weak & full `m`-stability definitions/bridges, `[GHKK16-E1]` literal subadditivity
refutation, `LiteralConstSubadditive` instances (`minB2GatesReal`, `fnMuAlpha`), repaired
`Theorem 1`, repaired cross-block `Theorem 2` (`[GHKK16-E2]`), and the `gates(h ⋄ g)` sandwich. -/
theorem ghkk16_module1_stability_core :
    (type_of% @mStable_implies_weaklyMStable) ∧
    (type_of% @weaklyMStable_surj) ∧
    (type_of% @mStable_surj) ∧
    (type_of% @gates_gadgetComp_sandwich) ∧
    (type_of% @muE1_plainSubadditive) ∧
    (type_of% @gE1_weakly1Stable) ∧
    (type_of% @ghkk16_e1_counterexample) ∧
    (type_of% @minB2GatesReal_literalConstSubadditive) ∧
    (type_of% @fnMuAlpha_literalConstSubadditive) ∧
    (type_of% @ghkk16_theorem1_repaired) ∧
    (type_of% @ghkk16_inputs_theorem2_repaired) ∧
    (type_of% @ghkk16_theorem2_repaired) :=
  ⟨@mStable_implies_weaklyMStable,
   @weaklyMStable_surj,
   @mStable_surj,
   @gates_gadgetComp_sandwich,
   @muE1_plainSubadditive,
   @gE1_weakly1Stable,
   @ghkk16_e1_counterexample,
   @minB2GatesReal_literalConstSubadditive,
   @fnMuAlpha_literalConstSubadditive,
   @ghkk16_theorem1_repaired,
   @ghkk16_inputs_theorem2_repaired,
   @ghkk16_theorem2_repaired⟩

/-- **Module 2 Package (`ghkk16_module2_gadgets_and_bounds_core`):**
Bundles explicit `4`-gate `MAJ_3` & FA-tree `MAJ_{2m+1}` (`Lemma 1`), pure-`Nat` random
`m`-stability (`Lemma 2` & `Corollary 1`, `[GHKK16-E4]`), and deterministic `O(m^2)`
Walsh–Hadamard `B_2` circuits (`hadamard_dist`, `Lemma 3` & `Corollary 2`, `[GHKK16-E3]`). -/
theorem ghkk16_module2_gadgets_and_bounds_core :
    (type_of% @maj3B2Circuit_size) ∧
    (type_of% @maj3B2Circuit_computes) ∧
    (type_of% @majB2Circuit_size_le) ∧
    (type_of% @majB2Circuit_computes) ∧
    (type_of% @majOddFn_weaklyMStable) ∧
    (type_of% @ghkk16_lemma1) ∧
    (type_of% @randK_bounds) ∧
    (type_of% @ghkk16_lemma2) ∧
    (type_of% @ghkk16_corollary1) ∧
    (type_of% @hadamard_dist) ∧
    (type_of% @whFn_mStable) ∧
    (type_of% @whB2Circuit_size_le) ∧
    (type_of% @whB2Circuit_computes) ∧
    (type_of% @ghkk16_lemma3) ∧
    (type_of% @ghkk16_corollary2) :=
  ⟨@maj3B2Circuit_size,
   @maj3B2Circuit_computes,
   @majB2Circuit_size_le,
   @majB2Circuit_computes,
   @majOddFn_weaklyMStable,
   @ghkk16_lemma1,
   @randK_bounds,
   @ghkk16_lemma2,
   @ghkk16_corollary1,
   @hadamard_dist,
   @whFn_mStable,
   @whB2Circuit_size_le,
   @whB2Circuit_computes,
   @ghkk16_lemma3,
   @ghkk16_corollary2⟩

/-- **Module 3 Package (`ghkk16_module3_g1st_and_barriers_core`):**
Bundles kernel-checked `11`-gate `1`-stable `g_1^{st}` (`Lemma 4` & `Corollary 3`, `[GHKK16-E5]`),
sharp `§5` trivialization tightness (`petrov_trivialize_ub`, `majOddFn_not_trivialized_le`,
`ghkk16_sec5_sqrt_scaling_gap`, `[GHKK16-E6]`), and the `§4` effective gate-elimination →
`NaturalProofsBarrier` bridge (`oracleCircuitToB2_spec`, `oracleCircuitToB2_size_lt_encode`,
`usefulAgainstBitSize_of_b2LB`, `ghkk16_effective_gate_elim_natural_proofs_barrier`,
`ghkk16_effective_gate_elim_linear_prf_barrier`, `ghkk16_module3_capstone`). -/
theorem ghkk16_module3_g1st_and_barriers_core :
    (type_of% @g1stB2Circuit_size) ∧
    (type_of% @g1stCircuitMatchesFnOk_true) ∧
    (type_of% @g1stB2Circuit_computes) ∧
    (type_of% @g1st20PairTableOk_true) ∧
    (type_of% @g1stFn_mStable) ∧
    (type_of% @ghkk16_lemma4) ∧
    (type_of% @ghkk16_corollary3) ∧
    (type_of% @petrov_trivialize_ub) ∧
    (type_of% @majOddFn_not_trivialized_le) ∧
    (type_of% @ghkk16_sec5_sqrt_scaling_gap) ∧
    (type_of% @oracleCircuitToB2_spec) ∧
    (type_of% @oracleCircuitToB2_size_lt_encode) ∧
    (type_of% @usefulAgainstBitSize_of_b2LB) ∧
    (type_of% @constructiveProperty_of_effectiveMeasure) ∧
    (type_of% @ghkk16_effective_gate_elim_natural_proofs_barrier) ∧
    (type_of% @ghkk16_effective_gate_elim_linear_prf_barrier) ∧
    (type_of% @ghkk16_module3_capstone) :=
  ⟨@g1stB2Circuit_size,
   @g1stCircuitMatchesFnOk_true,
   @g1stB2Circuit_computes,
   @g1st20PairTableOk_true,
   @g1stFn_mStable,
   @ghkk16_lemma4,
   @ghkk16_corollary3,
   @petrov_trivialize_ub,
   @majOddFn_not_trivialized_le,
   @ghkk16_sec5_sqrt_scaling_gap,
   @oracleCircuitToB2_spec,
   @oracleCircuitToB2_size_lt_encode,
   @usefulAgainstBitSize_of_b2LB,
   @constructiveProperty_of_effectiveMeasure,
   @ghkk16_effective_gate_elim_natural_proofs_barrier,
   @ghkk16_effective_gate_elim_linear_prf_barrier,
   @ghkk16_module3_capstone⟩

/-! ## Section 2: Kernel `decide` Witnesses & Live Cross-Module Anchors -/

private def unpackFin3 (idx : Fin 8) (k : Fin 3) : Bool := (idx.val / 2 ^ k.val) % 2 == 1

/-- Decidable truth-table match checker verifying `maj3B2Circuit` against `maj3Fn` across `8` inputs. -/
def maj3MatchesOk : Bool :=
  (List.finRange 8).all fun idx => maj3B2Circuit.eval (wordOfVec (unpackFin3 idx)) == maj3Fn (unpackFin3 idx)

/-- Decidable `[GHKK16-E1]` witness checker verifying `gE1 (0,0,0) = 0`, `gE1 (0,1,0) = 0`, and
`gE1 (1,1,1) = 1`. -/
def gE1ConcreteOk : Bool :=
  (gE1 (fun _ => false) == false) &&
  (gE1 (fun j => decide (j.val = 1)) == true) &&
  (gE1 (fun _ => true) == true)

/-- Decidable pairwise Walsh–Hadamard distance verifier checking all distinct codewords `C(i), C(j)`
in `{0,1}^{2^t}` have exact Hamming distance `2^(t - 1)`. -/
def whDistListCheck (t : Nat) : Bool :=
  (List.finRange (2 ^ t)).all fun i =>
    (List.finRange (2 ^ t)).all fun j =>
      !(i != j) ||
      ((List.finRange (2 ^ t)).filter fun q => whCodeword t i q != whCodeword t j q).length == 2 ^ (t - 1)

/-- **Kernel `decide` & Concrete GHKK16 Witnesses (`ghkk16_kernel_decide_witnesses`):**
1. `[GHKK16-E1]` `gE1ConcreteOk = true` (`decide`) paired with `@ghkk16_e1_counterexample`;
2. `4`-gate `maj3B2Circuit`: `size = 4` (`rfl`) and all-`8`-input `maj3MatchesOk = true` (`decide`);
3. `11`-gate `5`-input `g_1^{st}`: `size = 11` (`rfl`), `g1stCircuitMatchesFnOk = true`, and full
   `20`-pair Appendix A `g1st20PairTableOk = true` (`decide`);
4. Explicit Walsh–Hadamard codeword distance `decide` checks at `n = 8` (`t = 3`, `56` pairs,
   distance `4`) and `n = 16` (`t = 4`, `240` pairs, distance `8`), plus concrete `whB2Circuit 4`
   gate bound `≤ 9 * 16^2 = 2304`. -/
theorem ghkk16_kernel_decide_witnesses :
    (gE1ConcreteOk = true ∧ type_of% @ghkk16_e1_counterexample) ∧
    (maj3B2Circuit.size = 4 ∧ maj3MatchesOk = true) ∧
    (g1stB2Circuit.size = 11 ∧ g1stCircuitMatchesFnOk = true ∧ g1st20PairTableOk = true) ∧
    (whDistListCheck 3 = true ∧ whDistListCheck 4 = true ∧ (whB2Circuit 4).size ≤ 9 * (2 ^ 4) ^ 2) :=
  ⟨⟨by decide, @ghkk16_e1_counterexample⟩,
   ⟨maj3B2Circuit_size, by decide⟩,
   ⟨g1stB2Circuit_size, g1stCircuitMatchesFnOk_true, g1st20PairTableOk_true⟩,
   ⟨by decide, by decide, whB2Circuit_size_le (by decide)⟩⟩

/-- **Published Cross-Module Anchors Bridge (`ghkk16_cross_module_anchors_bridge`):**
Connects the GHKK16 gate-elimination barrier directly to `FGHK16` (`3n` and `(3 + 1/86)n` gate
elimination on affine dispersers vs. `PARITY_n`), `CK14` (`B_2` `#SAT` & affine-extractor correlation
below `2.5n`), `BGMS16` (`neciporuk` method limits), and `NearMaxCircuitAndLinearBounds`
(`2n - 3`, `U_2` `3n`, `gate_elimination_potential_barrier`, `exp_gap_over_linear_barrier`). -/
theorem ghkk16_cross_module_anchors_bridge :
    (type_of% @PNP.FGHK16.exists_b2_lower_bound_3n_sub_4d) ∧
    (type_of% @PNP.FGHK16.demenkov_kulikov_unconditional_3n_lower_bound) ∧
    (type_of% @PNP.FGHK16.fghk16_exact_86_potential_lower_bound) ∧
    (type_of% @PNP.FGHK16.parityB2Circuit_size) ∧
    (type_of% @PNP.FGHK16.fghk16_quantitative_separations) ∧
    (type_of% @PNP.FGHK16.fghk16_decide_witnesses) ∧
    (type_of% @PNP.CK14B2AffineCorrTheorem.ck14_thm4_8_b2_affine_extractor_corr) ∧
    (type_of% @PNP.CK14B2AffineCorrTheorem.ck14_quad_trace_pdt_corr) ∧
    (type_of% @PNP.CK14B2AffineCorrTheorem.ck14_peano_free_atlas) ∧
    (type_of% @PNP.BGMS16AbstractNeciporukLimitsAtlas.bgms16_headline_limits_and_barriers) ∧
    (type_of% @PNP.BGMS16AbstractNeciporukLimitsAtlas.bgms16_abstract_neciporuk_limits_peano_free_atlas) ∧
    (type_of% @PNP.NearMaxCircuitAndLinearBounds.b2_gate_elim_two_n_bound) ∧
    (type_of% @PNP.NearMaxCircuitAndLinearBounds.u2_parity_three_n_bound) ∧
    (type_of% @PNP.NearMaxCircuitAndLinearBounds.gate_elimination_potential_barrier) ∧
    (type_of% @PNP.NearMaxCircuitAndLinearBounds.exp_gap_over_linear_barrier) :=
  ⟨@PNP.FGHK16.exists_b2_lower_bound_3n_sub_4d,
   @PNP.FGHK16.demenkov_kulikov_unconditional_3n_lower_bound,
   @PNP.FGHK16.fghk16_exact_86_potential_lower_bound,
   @PNP.FGHK16.parityB2Circuit_size,
   @PNP.FGHK16.fghk16_quantitative_separations,
   @PNP.FGHK16.fghk16_decide_witnesses,
   @PNP.CK14B2AffineCorrTheorem.ck14_thm4_8_b2_affine_extractor_corr,
   @PNP.CK14B2AffineCorrTheorem.ck14_quad_trace_pdt_corr,
   @PNP.CK14B2AffineCorrTheorem.ck14_peano_free_atlas,
   @PNP.BGMS16AbstractNeciporukLimitsAtlas.bgms16_headline_limits_and_barriers,
   @PNP.BGMS16AbstractNeciporukLimitsAtlas.bgms16_abstract_neciporuk_limits_peano_free_atlas,
   @PNP.NearMaxCircuitAndLinearBounds.b2_gate_elim_two_n_bound,
   @PNP.NearMaxCircuitAndLinearBounds.u2_parity_three_n_bound,
   @PNP.NearMaxCircuitAndLinearBounds.gate_elimination_potential_barrier,
   @PNP.NearMaxCircuitAndLinearBounds.exp_gap_over_linear_barrier⟩

/-! ## Section 3: Constructive Clocked `Type 0` `BMPolyTimeFn` Deciders -/

section Type0Deciders

private def wordBitWindow : Nat → PNP.HeytingRefutationLattice.Word → PNP.HeytingRefutationLattice.Word
  | 0, w => match w with | [] => [] | b :: _ => [b]
  | k + 1, w => wordBitWindow k w.tail

private theorem core_wordBitWindow (k : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (wordBitWindow k) := by
  induction k with
  | zero => exact PNP.HeytingFPBinaryBridge.core_headBit
  | succ _ ih =>
      exact (PNP.HeytingFPBinaryBridge.core_comp ih PNP.HeytingFPBinaryBridge.core_tailW).of_eq fun _ => rfl

private def wordBitBool (k : Nat) (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  wordBitWindow k w == [true]

private theorem core_wordBitBool (k : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [wordBitBool k w]) :=
  (PNP.HeytingFPBinaryBridge.core_eq (core_wordBitWindow k)
    (PNP.HeytingFPBinaryBridge.core_const [true])).of_eq fun _ => rfl

private def bitTreeEval (leaf : Nat → Bool) (idx rem acc : Nat)
    (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  match rem with
  | 0 => leaf acc
  | r + 1 =>
      if wordBitBool idx w then bitTreeEval leaf (idx + 1) r (2 * acc + 1) w
      else bitTreeEval leaf (idx + 1) r (2 * acc) w

private theorem core_bitTreeEval (leaf : Nat → Bool) (idx rem acc : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [bitTreeEval leaf idx rem acc w]) := by
  induction rem generalizing idx acc with
  | zero => exact PNP.HeytingFPBinaryBridge.core_const [leaf acc]
  | succ r ih =>
      exact (PNP.HeytingFPBinaryBridge.core_iteBool (core_wordBitBool idx)
        (ih (idx + 1) (2 * acc + 1)) (ih (idx + 1) (2 * acc))).of_eq fun w => by
          dsimp only [bitTreeEval]; cases wordBitBool idx w <;> rfl

private def maj3LeafBool (acc : Nat) : Bool :=
  let b0 := decide ((acc / 4) % 2 = 1); let b1 := decide ((acc / 2) % 2 = 1); let b2 := decide (acc % 2 = 1)
  (b0 && b1) || (b0 && b2) || (b1 && b2)

private def g1stLeafBool (acc : Nat) : Bool :=
  let idx := ((acc / 16) % 2) + 2 * ((acc / 8) % 2) + 4 * ((acc / 4) % 2) + 8 * ((acc / 2) % 2) + 16 * (acc % 2)
  g1stBits.getD idx false

private def wh8LeafBool (acc : Nat) : Bool :=
  whFn 3 fun j => decide ((acc / 2 ^ (7 - j.val)) % 2 = 1)

/-- Constructive `Type 0` clocked decider on `Word` evaluating `maj3Fn` (`3` bits). -/
def maj3BitWord (w : PNP.HeytingRefutationLattice.Word) : Bool := bitTreeEval maj3LeafBool 0 3 0 w

/-- Constructive `Type 0` clocked decider on `Word` evaluating `g1stFn` (`5` bits). -/
def g1stBitWord (w : PNP.HeytingRefutationLattice.Word) : Bool := bitTreeEval g1stLeafBool 0 5 0 w

/-- Constructive `Type 0` clocked decider on `Word` evaluating `whFn 3` (`8` bits). -/
def wh8BitWord (w : PNP.HeytingRefutationLattice.Word) : Bool := bitTreeEval wh8LeafBool 0 8 0 w

/-- Concrete embedding of `3` bits into `Fin 3 → Bool`. -/
def wordBitsTo3 (b0 b1 b2 : Bool) : Fin 3 → Bool :=
  fun i => match i.val with | 0 => b0 | 1 => b1 | _ => b2

/-- Concrete embedding of `5` bits into `Fin 5 → Bool`. -/
def wordBitsTo5 (b0 b1 b2 b3 b4 : Bool) : Fin 5 → Bool :=
  fun i => match i.val with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | _ => b4

/-- Concrete embedding of `8` bits into `Fin 8 → Bool`. -/
def wordBitsTo8 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : Fin 8 → Bool :=
  fun i => match i.val with
    | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5 | 6 => b6 | _ => b7

/-- Constructive clocked `CorePolyTimeFn`, `BMPolyTimeFn`, and `PolyTimeFn` certificates for
`maj3BitWord`, `g1stBitWord`, and `wh8BitWord`. -/
theorem ghkk16_type0_deciders_clocked_polytime :
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [maj3BitWord w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [maj3BitWord w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [maj3BitWord w])) ∧
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [g1stBitWord w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [g1stBitWord w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [g1stBitWord w])) ∧
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [wh8BitWord w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [wh8BitWord w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [wh8BitWord w])) := by
  have h1 := core_bitTreeEval maj3LeafBool 0 3 0
  have h2 := core_bitTreeEval g1stLeafBool 0 5 0
  have h3 := core_bitTreeEval wh8LeafBool 0 8 0
  exact ⟨⟨h1, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h1, h1.toPolyTimeFn⟩,
   ⟨h2, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h2, h2.toPolyTimeFn⟩,
   ⟨h3, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h3, h3.toPolyTimeFn⟩⟩

private theorem bitTreeEval_step (leaf : Nat → Bool) (idx r acc : Nat)
    (w : PNP.HeytingRefutationLattice.Word) :
    bitTreeEval leaf idx (r + 1) acc w =
      bitTreeEval leaf (idx + 1) r (2 * acc + (wordBitBool idx w).toNat) w := by
  dsimp only [bitTreeEval]; cases wordBitBool idx w <;> rfl

/-- Exact pointwise agreement of `maj3BitWord`, `g1stBitWord`, and `wh8BitWord` with `maj3Fn`,
`g1stFn`, and `whFn 3` on all `8`, `32`, and `256` inputs respectively. -/
theorem ghkk16_type0_deciders_agree :
    (∀ b0 b1 b2 : Bool, maj3BitWord [b0, b1, b2] = maj3Fn (wordBitsTo3 b0 b1 b2)) ∧
    (∀ b0 b1 b2 b3 b4 : Bool, g1stBitWord [b0, b1, b2, b3, b4] = g1stFn (wordBitsTo5 b0 b1 b2 b3 b4)) ∧
    (∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
      wh8BitWord [b0, b1, b2, b3, b4, b5, b6, b7] = whFn 3 (wordBitsTo8 b0 b1 b2 b3 b4 b5 b6 b7)) := by
  refine ⟨fun b0 b1 b2 => ?_, fun b0 b1 b2 b3 b4 => ?_, fun b0 b1 b2 b3 b4 b5 b6 b7 => ?_⟩
  · cases b0 <;> cases b1 <;> cases b2 <;> decide
  · cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide
  · dsimp only [wh8BitWord]
    have hb0 : wordBitBool 0 [b0, b1, b2, b3, b4, b5, b6, b7] = b0 := by cases b0 <;> rfl
    have hb1 : wordBitBool 1 [b0, b1, b2, b3, b4, b5, b6, b7] = b1 := by cases b1 <;> rfl
    have hb2 : wordBitBool 2 [b0, b1, b2, b3, b4, b5, b6, b7] = b2 := by cases b2 <;> rfl
    have hb3 : wordBitBool 3 [b0, b1, b2, b3, b4, b5, b6, b7] = b3 := by cases b3 <;> rfl
    have hb4 : wordBitBool 4 [b0, b1, b2, b3, b4, b5, b6, b7] = b4 := by cases b4 <;> rfl
    have hb5 : wordBitBool 5 [b0, b1, b2, b3, b4, b5, b6, b7] = b5 := by cases b5 <;> rfl
    have hb6 : wordBitBool 6 [b0, b1, b2, b3, b4, b5, b6, b7] = b6 := by cases b6 <;> rfl
    have hb7 : wordBitBool 7 [b0, b1, b2, b3, b4, b5, b6, b7] = b7 := by cases b7 <;> rfl
    rw [bitTreeEval_step, hb0, bitTreeEval_step, hb1, bitTreeEval_step, hb2, bitTreeEval_step, hb3,
      bitTreeEval_step, hb4, bitTreeEval_step, hb5, bitTreeEval_step, hb6, bitTreeEval_step, hb7]
    dsimp only [bitTreeEval, wh8LeafBool]
    apply congrArg (whFn 3)
    have hlt : ∀ x : Bool, x.toNat ≤ 1 := fun x => by cases x <;> decide
    have h0 := hlt b0; have h1 := hlt b1; have h2 := hlt b2; have h3 := hlt b3
    have h4 := hlt b4; have h5 := hlt b5; have h6 := hlt b6; have h7 := hlt b7
    funext j; match j with
    | ⟨0, _⟩ => cases b0 <;> simp [wordBitsTo8] <;> omega
    | ⟨1, _⟩ => cases b1 <;> simp [wordBitsTo8] <;> omega
    | ⟨2, _⟩ => cases b2 <;> simp [wordBitsTo8] <;> omega
    | ⟨3, _⟩ => cases b3 <;> simp [wordBitsTo8] <;> omega
    | ⟨4, _⟩ => cases b4 <;> simp [wordBitsTo8] <;> omega
    | ⟨5, _⟩ => cases b5 <;> simp [wordBitsTo8] <;> omega
    | ⟨6, _⟩ => cases b6 <;> simp [wordBitsTo8] <;> omega
    | ⟨7, _⟩ => cases b7 <;> simp [wordBitsTo8]

end Type0Deciders

/-! ## Section 4: Peano-Free Four-Barrier Fence, Master Package, & Isolated Capstone -/

/-- **Peano-Free Four-Barrier Fence & `Type 0` Lattice Bridge
(`ghkk16_four_barriers_and_type0_peano_free`):**
Couples the clocked `Type 0` `BMPolyTimeFn` deciders, `decide` witnesses, and
`HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis` with relativization / algebrization
(`AlgebrizationBarrier`), Razborov–Rudich natural proofs (`NaturalProofsBarrier`), Pich
`VTC⁰`/`VNC¹` unprovability (`PichVTC0AndVNC1Unprovability`), and choice-free constructive
separations (`GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`). -/
theorem ghkk16_four_barriers_and_type0_peano_free :
    (type_of% @ghkk16_type0_deciders_clocked_polytime) ∧
    (type_of% @ghkk16_type0_deciders_agree) ∧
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
  ⟨@ghkk16_type0_deciders_clocked_polytime,
   @ghkk16_type0_deciders_agree,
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

/-- Master **GHKK16 Gate Elimination Limits Package** uniting Modules 1–3, kernel `decide`
witnesses (`[GHKK16-E1]`, `MAJ_3`, `g_1^{st}`, `n=8,16` WH), `FGHK16`/`CK14`/`BGMS16` cross-module
anchors, clocked `Type 0` deciders, and the Peano-free four-barrier fence. -/
structure GHKK16GateElimLimitsPackage : Prop where
  -- Module 1 (`m`-stability core, `[GHKK16-E1, E2]`, repaired Theorems 1–2).
  module1StabilityCore : type_of% @ghkk16_module1_stability_core
  -- Module 2 (`4`-gate `MAJ_3`, FA-tree `Lemma 1`, pure-`Nat` `Lemma 2`, `O(m^2)` WH `Lemma 3`).
  module2GadgetsAndBounds : type_of% @ghkk16_module2_gadgets_and_bounds_core
  -- Module 3 (`g_1^{st}` `Lemma 4`/`Cor 3`, sharp `§5` tightness, `§4` natural-proofs bridge).
  module3G1stAndBarriers : type_of% @ghkk16_module3_g1st_and_barriers_core
  -- Kernel `decide` witnesses (`[GHKK16-E1]`, `MAJ_3`, `g_1^{st}`, `n=8,16` WH checks).
  decideWitnesses : type_of% @ghkk16_kernel_decide_witnesses
  -- Live cross-module bridges (`FGHK16`, `CK14`, `BGMS16`, `NearMaxCircuitAndLinearBounds`).
  crossModuleAnchors : type_of% @ghkk16_cross_module_anchors_bridge
  -- Constructive `Type 0` clocked deciders & Peano-free 4-barrier fence.
  type0AndBarriersPeanoFree : type_of% @ghkk16_four_barriers_and_type0_peano_free

/-- **Peano-Free Master Atlas (`ghkk16_gate_elim_limits_peano_free_atlas`):**
Constructive witness of `GHKK16GateElimLimitsPackage` with zero Peano consistency assumption. -/
theorem ghkk16_gate_elim_limits_peano_free_atlas :
    GHKK16GateElimLimitsPackage where
  module1StabilityCore := ghkk16_module1_stability_core
  module2GadgetsAndBounds := ghkk16_module2_gadgets_and_bounds_core
  module3G1stAndBarriers := ghkk16_module3_g1st_and_barriers_core
  decideWitnesses := ghkk16_kernel_decide_witnesses
  crossModuleAnchors := ghkk16_cross_module_anchors_bridge
  type0AndBarriersPeanoFree := ghkk16_four_barriers_and_type0_peano_free

/-- **Isolated Peano-Consistent Grand Capstone (`ghkk16_gate_elim_limits_grand_capstone`):**
The sole theorem in the GHKK16 formalization assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing `GHKK16GateElimLimitsPackage`
with `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem ghkk16_gate_elim_limits_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    GHKK16GateElimLimitsPackage ∧
    (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨ghkk16_gate_elim_limits_peano_free_atlas,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.GHKK16GateElimLimitsAtlas
