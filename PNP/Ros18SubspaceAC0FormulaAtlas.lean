/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Ros18LinearSubspaceStretchCore
import PNP.Ros18SubspaceInvariantFormulaTheorem
import PNP.HeytingFPBinaryBridge
import PNP.AlgebrizationBarrier
import PNP.MachineAlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.AlgebraicNaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.SATTimeSpaceTradeoff
import PNP.EasyWitnessWilliamsBridge
import PNP.GrandBarrierSynthesis

/-!
# Subspace-Invariant `AC⁰` Formula Lower Bounds Atlas (`Ros18`)

This integration atlas unifies the complete `0`-black-box formalization of Benjamin Rossman,
*Subspace-Invariant `AC⁰` Formulas*, *Logical Methods in Computer Science* **15**(3):3:1–3:12
(2019), `https://doi.org/10.23638/LMCS-15(3:3)2019` (`arXiv:1806.04831`), with `Type 0` clocked
`CorePolyTimeFn`/`BMPolyTimeFn` computational bridges and the four major complexity-theoretic
barriers in `PNP`.

It imports zero Mathlib modules directly (`PNP.*` only), keeps all four core, formula, `Type 0`,
and four-barrier pillars completely free of Peano consistency assumptions, and isolates
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to the final grand capstone
theorem.

## Five-Section Architecture

1. **Pillar 1 — Orthogonal Duality & Low-Stretch Linear Projections (`Ros18` §§2–3):**
   Unites `PNP.Ros18LinearSubspaceStretchCore`: exact `𝔽₂^n` orthogonal complement involution
   `(U^⊥)^⊥ = U`, even-weight parity duality `P^⊥ = span {1^n}`, greedy low-stretch projection
   (`Lemma 3.1`), `L2`/`L4` orthogonal duality (`Lemma 3.3`), repaired `Lemma 3.4` with explicit
   minimizing witness, `Lemma 3.5`, and finite `decide` witnesses.
2. **Pillar 2 — `PARITY_n` Upper Bounds, Tight `Theorem 1.1`, Cycle Space, & Linear Queries:**
   Unites `PNP.Ros18SubspaceInvariantFormulaTheorem`: bidirectional `AC0Formula`/`RosFormula`
   bridge, `Proposition 2.1`, `Lemma 4.1`, weighted AM-GM (`Lemma 4.2`) with repaired Eq. (4.3)
   and `(2, 1, 1/2)` falsification counterexample (`[Ros18-E1]`), `Theorem 1.1`
   `size F ≥ 2^{d (m^{1/d} - 1)}`, `§5.1` cycle-space bounds with `K₃, K₄, C₅, K₅` witnesses
   (`[Ros18-E3]`), and `§5.2` `d`-round linear-query lower bounds `≥ d (m^{1/d} - 1)`.
3. **Pillar 3 — `Type 0` Clocked `BinaryMachine` Witness & Heyting Lattice Bridge:**
   Compiles a concrete `Type 0` even-parity decision predicate on 4-bit binary words matching
   `evenWeightSubspace 4` (`P ⊆ 𝔽₂⁴`) and `!PARITY_4` through `CorePolyTimeFn`, `BMPolyTimeFn`,
   and `PolyTimeFn`, together with `bm_heyting_search_lattice_synthesis`.
4. **Pillar 4 — Peano-Free Four-Barrier & Bounded Arithmetic Synthesis:**
   Connects relativization/algebrization, Boolean/algebraic natural proofs, Pich's `VTC⁰`/`VNC¹`
   unprovability barriers, indirect diagonalization, Williams's `n + G` frontier, and
   `GrandBarrierSynthesis.unconditional_constructive_separations_choice_free` without Peano.
5. **Section 5 — Isolated Peano-Consistent Grand Capstone:**
   The **sole** declaration assuming `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`.
-/

set_option autoImplicit false

namespace PNP.Ros18SubspaceAC0FormulaAtlas

open PNP.Ros18LinearSubspaceStretchCore
open PNP.Ros18SubspaceInvariantFormulaTheorem

/-! ## Section 1: Orthogonal Duality & Low-Stretch Linear Projections (`§§2–3`) -/

section Pillar1

/-- **Pillar 1 (`ros18_subspace_stretch_pillar`):**
Unites the finite-dimensional `𝔽₂`-linear-algebraic core (`§§2–3`): orthogonal involution
`(U^⊥)^⊥ = U`, even-weight parity duality, greedy projection stretch (`Lemma 3.1`), `L4`
duality (`Lemma 3.3`), repaired `Lemma 3.4` and dual extension (`Lemma 3.5`), and kernel-checked
`decide` witnesses over `𝔽₂³` and `𝔽₂⁴`. -/
theorem ros18_subspace_stretch_pillar :
    type_of% @finrank_add_finrank_perpSubspace ∧
    type_of% @perpSubspace_antitone ∧
    type_of% @perpSubspace_perpSubspace ∧
    type_of% @perpSubspace_le_iff ∧
    type_of% @perpSubspace_lt_iff ∧
    type_of% @perpSubspace_sup ∧
    type_of% @perpSubspace_inf ∧
    type_of% @perpSubspace_evenWeightSubspace ∧
    type_of% @exists_minHammingSdiff_witness ∧
    type_of% @minHammingSdiff_pos_of_lt ∧
    type_of% @minHammingSdiff_antitone_left ∧
    type_of% @minHammingSdiff_evenWeightSubspace_top ∧
    type_of% @exists_proj_stretch_le ∧
    type_of% @IsL2Pair.add_mem_of_notMem ∧
    type_of% @isL4Quad_perp ∧
    type_of% @exists_l4Quad_extend_right ∧
    type_of% @exists_l4Quad_extend_right_real ∧
    type_of% @exists_l4Quad_extend_left ∧
    type_of% @exists_l4Quad_extend_left_real ∧
    type_of% @isL2Pair_evenWeightSubspace_top ∧
    type_of% @f2_even_weight_4_decide_witness ∧
    type_of% @f2_l4_dim3_decide_witness :=
  ⟨@finrank_add_finrank_perpSubspace,
   @perpSubspace_antitone,
   @perpSubspace_perpSubspace,
   @perpSubspace_le_iff,
   @perpSubspace_lt_iff,
   @perpSubspace_sup,
   @perpSubspace_inf,
   perpSubspace_evenWeightSubspace,
   @exists_minHammingSdiff_witness,
   @minHammingSdiff_pos_of_lt,
   @minHammingSdiff_antitone_left,
   @minHammingSdiff_evenWeightSubspace_top,
   @exists_proj_stretch_le,
   @IsL2Pair.add_mem_of_notMem,
   @isL4Quad_perp,
   @exists_l4Quad_extend_right,
   @exists_l4Quad_extend_right_real,
   @exists_l4Quad_extend_left,
   @exists_l4Quad_extend_left_real,
   @isL2Pair_evenWeightSubspace_top,
   f2_even_weight_4_decide_witness,
   f2_l4_dim3_decide_witness⟩

end Pillar1

/-! ## Section 2: `PARITY_n` Upper Bounds, Tight `Theorem 1.1`, & Applications (`§§2, 4–5`) -/

section Pillar2

/-- **Pillar 2 (`ros18_subspace_invariant_formula_pillar`):**
Unites the `AC0Formula`/`RosFormula` bridge, `P`-invariant `PARITY_n` upper bounds
(`Proposition 2.1`), depth-`2` lower bound (`Lemma 4.1`), weighted AM-GM (`Lemma 4.2`) with
repaired Eq. (4.3) and printed-typo counterexample (`[Ros18-E1]`), `Theorem 1.1`
(`2^{d (m^{1/d} - 1)} ≤ F.size`), `§5.1` cycle-space formula bounds with `K₃, K₄, C₅, K₅`
witnesses (`[Ros18-E3]`), and `§5.2` `d`-round linear-query lower bounds. -/
theorem ros18_subspace_invariant_formula_pillar :
    type_of% @RosFormula.eval_act ∧
    type_of% @RosFormula.eval_dual ∧
    type_of% @IsSubspaceInvariant.semInvariant ∧
    type_of% @IsSubspaceInvariant.const_on_subspace ∧
    type_of% @IsSubspaceInvariant.const_on_sdiff_of_l2 ∧
    type_of% @IsSubspaceInvariant.exists_sep_bool_of_l2 ∧
    type_of% @RosFormula.toAC0Formula_eval ∧
    type_of% @RosFormula.size_le_toAC0Formula_gateCount ∧
    type_of% @RosFormula.ofAC0Formula_eval ∧
    type_of% @RosFormula.ofAC0Formula_size_le ∧
    type_of% @parity_pInvariant_upper_bound_exact_root ∧
    type_of% @parity_pInvariant_upper_bound ∧
    type_of% @isL2Pair_sup_singleton ∧
    type_of% @depth2_subspace_nonconst_lb ∧
    type_of% @am_gm_power_ineq_pos ∧
    type_of% @am_gm_power_ineq ∧
    type_of% @eq43_repaired_am_gm ∧
    type_of% @eq43_printed_typo_counterexample ∧
    type_of% @subspaceInv_ac0_formula_lb ∧
    type_of% @parity_pInvariant_ac0_formula_lb ∧
    type_of% @ac0Formula_subspaceInv_lb ∧
    type_of% @perpSubspace_cycleSpace_eq_cutSpace ∧
    type_of% @cutSize_le_maxCut ∧
    type_of% @exists_cutSize_eq_maxCut ∧
    type_of% @isL2Pair_evenCycleSpace_cycleSpace ∧
    type_of% @minHammingSdiff_cycleSpace_eq_sub_maxCut ∧
    type_of% @cycleSpace_ac0_formula_lb ∧
    type_of% @cycleSpace_small_graph_witnesses ∧
    type_of% @cycleSpace_k4_k5_explicit_bounds ∧
    type_of% @linearQuery_subspace_search_lb :=
  ⟨@RosFormula.eval_act,
   @RosFormula.eval_dual,
   @IsSubspaceInvariant.semInvariant,
   @IsSubspaceInvariant.const_on_subspace,
   @IsSubspaceInvariant.const_on_sdiff_of_l2,
   @IsSubspaceInvariant.exists_sep_bool_of_l2,
   @RosFormula.toAC0Formula_eval,
   @RosFormula.size_le_toAC0Formula_gateCount,
   @RosFormula.ofAC0Formula_eval,
   @RosFormula.ofAC0Formula_size_le,
   parity_pInvariant_upper_bound_exact_root,
   parity_pInvariant_upper_bound,
   @isL2Pair_sup_singleton,
   @depth2_subspace_nonconst_lb,
   @am_gm_power_ineq_pos,
   @am_gm_power_ineq,
   @eq43_repaired_am_gm,
   eq43_printed_typo_counterexample,
   @subspaceInv_ac0_formula_lb,
   @parity_pInvariant_ac0_formula_lb,
   @ac0Formula_subspaceInv_lb,
   @perpSubspace_cycleSpace_eq_cutSpace,
   @cutSize_le_maxCut,
   @exists_cutSize_eq_maxCut,
   @isL2Pair_evenCycleSpace_cycleSpace,
   @minHammingSdiff_cycleSpace_eq_sub_maxCut,
   @cycleSpace_ac0_formula_lb,
   cycleSpace_small_graph_witnesses,
   cycleSpace_k4_k5_explicit_bounds,
   @linearQuery_subspace_search_lb⟩

end Pillar2

/-! ## Section 3: `Type 0` Clocked `BinaryMachine` Witness & Heyting Lattice Bridge -/

section Pillar3

private def wordBitAt : Nat → PNP.HeytingRefutationLattice.Word → PNP.HeytingRefutationLattice.Word
  | 0, w => match w with | [] => [] | b :: _ => [b]
  | k + 1, w => wordBitAt k w.tail

private theorem core_wordBitAt (k : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (wordBitAt k) := by
  induction k with
  | zero => exact PNP.HeytingFPBinaryBridge.core_headBit
  | succ _ ih =>
      exact (PNP.HeytingFPBinaryBridge.core_comp ih PNP.HeytingFPBinaryBridge.core_tailW).of_eq
        fun _ => rfl

private def wordBitIsTrue (k : Nat) (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  wordBitAt k w == [true]

private theorem core_wordBitIsTrue (k : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [wordBitIsTrue k w]) :=
  (PNP.HeytingFPBinaryBridge.core_eq (core_wordBitAt k)
    (PNP.HeytingFPBinaryBridge.core_const [true])).of_eq fun _ => rfl

private def evenParityPopLeaf (acc : Nat) : Bool :=
  let b0 : Nat := if (acc / 8) % 2 = 1 then 1 else 0
  let b1 : Nat := if (acc / 4) % 2 = 1 then 1 else 0
  let b2 : Nat := if (acc / 2) % 2 = 1 then 1 else 0
  let b3 : Nat := if acc % 2 = 1 then 1 else 0
  decide ((b0 + b1 + b2 + b3) % 2 = 0)

private def fourBitDecider (leaf : Nat → Bool) (idx rem acc : Nat)
    (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  match rem with
  | 0 => leaf acc
  | r + 1 =>
      if wordBitIsTrue idx w then fourBitDecider leaf (idx + 1) r (2 * acc + 1) w
      else fourBitDecider leaf (idx + 1) r (2 * acc) w

private theorem core_fourBitDecider (leaf : Nat → Bool) (idx rem acc : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [fourBitDecider leaf idx rem acc w]) := by
  induction rem generalizing idx acc with
  | zero => exact PNP.HeytingFPBinaryBridge.core_const [leaf acc]
  | succ r ih =>
      exact (PNP.HeytingFPBinaryBridge.core_iteBool (core_wordBitIsTrue idx)
        (ih (idx + 1) (2 * acc + 1)) (ih (idx + 1) (2 * acc))).of_eq fun w => by
          dsimp only [fourBitDecider]
          cases wordBitIsTrue idx w <;> rfl

/-- Constructive `Type 0` decider for `evenWeightSubspace 4` (`P ⊆ 𝔽₂⁴`) on `Word`, returning
`true` iff the first four bits have even Hamming weight (`!PARITY_4`). -/
def isEvenParity4Word (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  fourBitDecider evenParityPopLeaf 0 4 0 w

/-- Exact kernel-checked agreement of `isEvenParity4Word` with `evenWeightSubspace 4` membership
(and its complement with `PARITY_4`) across all `16` four-bit words `[b₀, b₁, b₂, b₃]`. -/
theorem ros18_type0_even_parity_word_exact (b₀ b₁ b₂ b₃ : Bool) :
    isEvenParity4Word [b₀, b₁, b₂, b₃] =
      decide (((if b₀ then 1 else 0) + (if b₁ then 1 else 0) +
        (if b₂ then 1 else 0) + (if b₃ then 1 else 0)) % 2 = 0) ∧
    (!(isEvenParity4Word [b₀, b₁, b₂, b₃])) =
      decide (((if b₀ then 1 else 0) + (if b₁ then 1 else 0) +
        (if b₂ then 1 else 0) + (if b₃ then 1 else 0)) % 2 = 1) := by
  revert b₀ b₁ b₂ b₃
  decide

/-- `isEvenParity4Word` belongs constructively to `CorePolyTimeFn`, `BMPolyTimeFn`, and
`PolyTimeFn`. -/
theorem ros18_type0_even_parity_clocked_polytime :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [isEvenParity4Word w]) ∧
    PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [isEvenParity4Word w]) ∧
    PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [isEvenParity4Word w]) := by
  have h : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [isEvenParity4Word w]) :=
    core_fourBitDecider evenParityPopLeaf 0 4 0
  exact ⟨h, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h, h.toPolyTimeFn⟩

/-- **Pillar 3 (`ros18_type0_clocked_witness_pillar`):**
Combines the constructive `Type 0` even-parity `CorePolyTimeFn`/`BMPolyTimeFn` witness
with `HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis`. -/
theorem ros18_type0_clocked_witness_pillar :
    type_of% @ros18_type0_even_parity_word_exact ∧
    type_of% @ros18_type0_even_parity_clocked_polytime ∧
    type_of% @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis :=
  ⟨@ros18_type0_even_parity_word_exact,
   ros18_type0_even_parity_clocked_polytime,
   @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis⟩

end Pillar3

/-! ## Section 4: Peano-Free Four-Barrier & Bounded Arithmetic Synthesis -/

section Pillar4

/-- **Pillar 4 (`ros18_peano_free_barriers_synthesis`):**
Connects the `Ros18` subspace-invariant `AC⁰` formula lower bounds and `Type 0` bridge directly
to all four formal complexity-theoretic barriers and choice-free constructive separations without
assuming `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`:
1. Relativization & algebrization (`AlgebrizationBarrier`, `MachineAlgebrizationBarrier`);
2. Boolean & algebraic natural proofs (`NaturalProofsBarrier`, `AlgebraicNaturalProofs`);
3. Bounded-arithmetic circuit lower-bound unprovability (`PichVTC0AndVNC1Unprovability`);
4. Indirect diagonalization (`SATTimeSpaceTradeoff`), Williams `n + G` frontier
   (`EasyWitnessWilliamsBridge`), and `unconditional_constructive_separations_choice_free`. -/
theorem ros18_peano_free_barriers_synthesis :
    type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis ∧
    type_of% @PNP.MachineAlgebrizationBarrier.machine_three_barriers_grand_synthesis ∧
    type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier ∧
    type_of% @PNP.AlgebraicNaturalProofs.algebraic_natural_proofs_barrier ∧
    type_of% @PNP.AlgebraicNaturalProofs.vp_algebraic_natural_proofs_barrier ∧
    type_of% @PNP.AlgebraicNaturalProofs.five_barriers_p_vs_np_and_vp_synthesis ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast ∧
    (∀ (p : PNP.BinaryMachine.Program) (x : PNP.OracleCircuit.Word) (m T : Nat),
      200 * T ^ 4 ≤ (PNP.SATCertificate.compileTableauWord p x m T).length) ∧
    PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 ∧
    (∀ {B S D_bound T_fast : Nat → Nat},
      PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False) ∧
    type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free :=
  ⟨PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   PNP.MachineAlgebrizationBarrier.machine_three_barriers_grand_synthesis,
   PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.AlgebraicNaturalProofs.algebraic_natural_proofs_barrier,
   fun H => PNP.AlgebraicNaturalProofs.vp_algebraic_natural_proofs_barrier H,
   PNP.AlgebraicNaturalProofs.five_barriers_p_vs_np_and_vp_synthesis,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant,
   PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast,
   fun p x m T => (PNP.SATTimeSpaceTradeoff.compileTableauWord_quartic_lower_bound p x m T).2,
   PNP.SATTimeSpaceTradeoff.indirect_diag_barrier_model,
   fun {_ _ _ _} => PNP.EasyWitnessWilliamsBridge.williams_faster_sat_implies_circuit_lower_bound,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩

end Pillar4

/-! ## Section 5: Single Peano-Consistent Grand Capstone -/

section PeanoGrandCapstone

/-- **Grand Synthesis Capstone (`ros18_subspace_ac0_formula_peano_grand_capstone`):**
The **sole** declaration across all three `Ros18` modules requiring
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`: combines all four Peano-free
pillars (`ros18_subspace_stretch_pillar`, `ros18_subspace_invariant_formula_pillar`,
`ros18_type0_clocked_witness_pillar`, and `ros18_peano_free_barriers_synthesis`) with
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem ros18_subspace_ac0_formula_peano_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    type_of% @ros18_subspace_stretch_pillar ∧
    type_of% @ros18_subspace_invariant_formula_pillar ∧
    type_of% @ros18_type0_clocked_witness_pillar ∧
    type_of% @ros18_peano_free_barriers_synthesis ∧
    type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis :=
  ⟨ros18_subspace_stretch_pillar,
   ros18_subspace_invariant_formula_pillar,
   ros18_type0_clocked_witness_pillar,
   ros18_peano_free_barriers_synthesis,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PeanoGrandCapstone

end PNP.Ros18SubspaceAC0FormulaAtlas
