/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ClockedResXorSETHRepairCore
import PNP.RangeAvoidanceAndResXorAtlas
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Clocked Complexity-Class Soundness Repair — Stage 2i Unified `Res(⊕)` & `SETH` Atlas

This zero-Mathlib atlas consolidates the clean-room additive soundness repair for the unclocked
`k`-SAT and `SETH` formulation in `PNP.ResXorStiflingBoundedDepthLB` and
`PNP.RangeAvoidanceAndResXorAtlas` (without modifying any existing repository file), re-anchors
all sound range-avoidance and `Res(⊕)` bridges, and fences the repaired `ClockedSETH` transfer
against all four live classical complexity-theoretic barriers with
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly isolated to the final
capstone theorem:

1. **Constructive Unclocked Refutations (`Section 1a`):**
   - `bruteForceKSAT` (`timeBound := fun _ => 0`) witnesses
     `resxor_unclocked_seth_is_false : ¬ ResXorStiflingBoundedDepthLB.SETH` and
     `resxor_unclocked_compiler_trivial` (`coeff := 0, deg := 0`), confirming the legacy unclocked
     `SETH` antecedent is constructively `False`.

2. **Genuine `BinaryMachine`-Clocked `k`-SAT, Anti-Collapse, & `2`-SAT Criterion (`Section 1b`):**
   - `ClockedKSATAlgo k` executes concrete `BinaryMachine.Program` tables on canonical prefix-free
     words `encodeCNFWord cnf := SATCertificate.encodeFormula (CNF.toFormula cnf)` under the
     strictly multiplicative budget `t ≤ A.timeBound n * (cnf.length + n + 1) ^ A.overheadDeg`.
   - Prefix-horizon indistinguishability (`binaryMachine_prefix_indistinguishable`,
     `evaluate_encodeCNFWord_prefix_blind`) establishes `clockedKSAT_cannot_run_in_zero_steps`,
     strictly positive time bounds (`1 ≤ A.timeBound n`, `clockedKSAT_timeBound_pos`), and
     strictly positive compiler overhead (`1 ≤ comp.coeff`, `clocked_compiler_coeff_pos`).
   - `ClockedSETH` quantifies over `∃ k ≥ 3` (Impagliazzo–Paturi *JCSS* 2001,
     `https://doi.org/10.1006/jcss.2000.1727`), justified constructively by the `2 * n`-vertex
     implication-graph `2`-SAT decider (`solve2SAT_correct`, `krom_2sat_implication_criterion`),
     while `zeroSATClockedAlgo` witnesses non-trivial inhabitedness on `0`-CNFs.

3. **Repaired `ClockedSETH → 2^{(1-ε)n}` Transfer & Sound Range-Avoidance Bridges (`Section 1c`):**
   - `clocked_ei25_seth_implies_bounded_depth_resxor_exp_lb` (Efremenko–Itsykson *CCC* 2025,
     `https://doi.org/10.4230/LIPIcs.CCC.2025.8`, `ECCC TR25-188`) restores the exponential
     `LayeredResXorProof` lower bound with `3 ≤ k`, paired with `binaryDepthResXor_to_layeredResXor`,
     unconditional `Maj₅` `2`-stifling (`maj5_two_stifle` vs. `maj3_not_two_stifle`), Alekseev–
     Itsykson (*STOC* 2025, `https://doi.org/10.1145/3717823.3718150`, `ECCC TR24-128`) regular
     `Res(⊕)` `2^{3k}` bounds, `binary_depth_resxor_pebMaj3_lb`, `dagResXor_p_simulates_dagRes`,
     and all sound bridges from `PNP.RangeAvoidanceAndResXorAtlas` (excluding legacy unclocked `SETH`).

4. **Four Peano-Free Complexity Barrier Anchors & Isolated Peano Capstone (`Sections 2–3`):**
   - Section 2 connects Section 1 without Peano consistency to `AlgebrizationBarrier`,
     `NaturalProofsBarrier`, `PichVTC0AndVNC1Unprovability`, and
     `GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence`, leaving `P` vs. `NP` and
     unconditional super-polynomial `Res(⊕)` lower bounds completely open.
   - Section 3 defines `clocked_class_soundness_repair_stage2i_peano_capstone` as the **sole**
     declaration carrying `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`.
-/

set_option autoImplicit false

namespace PNP.ClockedClassSoundnessRepairStage2iAtlas

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

open PNP.PigeonholeTreeResolution
open PNP.SATCertificate
open PNP.ResXorLinearAlgebraCore
open PNP.BoundedDepthFregeAndInterpolation (dagResSystem)
open PNP.BussFregePHP (PSimulates)
open PNP.TreeResXorAndAtlas
open PNP.ResXorStiflingBoundedDepthLB
open PNP.RangeAvoidanceAndResXorAtlas
open PNP.ClockedResXorSETHRepairCore

/-! ## Section 1: Stage 2i Soundness-Repair Synthesis & Sound Range-Avoidance Bridges -/

/-- **Stage 2i Legacy Refutation Ledger (`stage2i_unclocked_resxor_seth_refutation_ledger`):**
Consolidates the constructive refutation of the legacy unclocked `Res(⊕)` `SETH` predicate, trivial
unconditional inhabitation of `ResXorStiflingBoundedDepthLB.BoundedDepthResXorSearchCompiler k d`
(`coeff = 0`, `deg = 0`), zero-time compilation of arbitrary layered proof bounds, and the
brute-force decider witness `bruteForceKSAT` (`timeBound n = 0`). -/
theorem stage2i_unclocked_resxor_seth_refutation_ledger :
    (¬ PNP.ResXorStiflingBoundedDepthLB.SETH) ∧
    (∀ k d : Nat,
      Nonempty (PNP.ResXorStiflingBoundedDepthLB.BoundedDepthResXorSearchCompiler k d)) ∧
    (∀ k : Nat, ∀ {n : Nat} (cnf : CNF n), IsKCNF k n cnf →
      ((bruteForceKSAT k).decideSat cnf = true ↔ ∃ a : F2Vec n, cnf.eval a = true) ∧
      (bruteForceKSAT k).timeBound n = 0) ∧
    (∀ (k d : Nat) (S : Nat → Nat),
      (∀ {n : Nat} (cnf : CNF n), IsKCNF k n cnf → cnf.Unsatisfiable →
        ∃ π : LayeredResXorProof cnf d, π.size ≤ S n) →
      ∃ A : PNP.ResXorStiflingBoundedDepthLB.KSATAlgo k, ∀ n : Nat, A.timeBound n = 0) :=
  ⟨resxor_unclocked_seth_is_false,
   resxor_unclocked_seth_collapse_summary.2.1,
   resxor_unclocked_seth_collapse_summary.2.2,
   fun k d S hS => resxor_unclocked_compiler_zero_time k d S hS⟩

/-- **Stage 2i Clocked `k`-SAT Anti-Collapse & `2`-SAT Criterion Ledger
(`stage2i_clocked_ksat_anticollapse_ledger`):**
Bundles canonical `encodeCNFWord` prefix decoding and `satWord` equivalence, `BinaryMachine`
prefix-horizon indistinguishability (`t ≤ n`), zero-step impossibility, strictly multiplicative
`timeBound` positivity (`1 ≤ A.timeBound n`, `n < A.timeBound n * (2 + n + 1) ^ A.overheadDeg`),
positive clocked compiler overhead (`1 ≤ comp.coeff`), the executable `0`-CNF decider
`zeroSATClockedAlgo`, and the constructive implication-graph `2`-SAT decider `solve2SAT`
justifying `∃ k ≥ 3` in `ClockedSETH`. -/
theorem stage2i_clocked_ksat_anticollapse_ledger :
    (∀ {n : Nat} (cnf : CNF n),
      SATCertificate.decodeFormula (encodeCNFWord cnf) = some ⟨n, CNF.toFormula cnf⟩ ∧
      (SATCertificate.satWord (encodeCNFWord cnf) = true ↔ ∃ a : F2Vec n, cnf.eval a = true)) ∧
    (∀ (p : BinaryMachine.Program) (u b₁ b₂ : BinaryMachine.Word), 0 < u.length →
      ∀ t : Nat, t + 1 ≤ u.length →
      BinaryMachine.evaluate p (u ++ b₁) t = BinaryMachine.evaluate p (u ++ b₂) t) ∧
    (∀ (p : BinaryMachine.Program) (n t : Nat), t ≤ n →
      ∀ (cnf₁ cnf₂ : CNF n),
        BinaryMachine.evaluate p (encodeCNFWord cnf₁) t =
          BinaryMachine.evaluate p (encodeCNFWord cnf₂) t) ∧
    (∀ {k : Nat}, 1 ≤ k → ∀ (A : ClockedKSATAlgo k),
      (¬ ∃ (b₁ b₂ : Bool),
        BinaryMachine.evaluate A.prog (encodeCNFWord (canonicalSatUnitCNF 1)) 0 = some b₁ ∧
        (b₁ = true ↔ ∃ a : F2Vec 1, (canonicalSatUnitCNF 1).eval a = true) ∧
        BinaryMachine.evaluate A.prog (encodeCNFWord (canonicalUnsatUnitCNF 1)) 0 = some b₂ ∧
        (b₂ = true ↔ ∃ a : F2Vec 1, (canonicalUnsatUnitCNF 1).eval a = true)) ∧
      (∀ n : Nat, 1 ≤ A.timeBound n ∧ n < A.timeBound n * (2 + n + 1) ^ A.overheadDeg)) ∧
    (∀ {k d : Nat}, 1 ≤ k → 1 ≤ d →
      ∀ (comp : ClockedBoundedDepthResXorSearchCompiler k d), 1 ≤ comp.coeff) ∧
    (Nonempty (ClockedKSATAlgo 0) ∧
      BinaryMachine.evaluate zeroSATProg (encodeCNFWord ([] : CNF 0)) 2 = some true ∧
      BinaryMachine.evaluate zeroSATProg (encodeCNFWord ([[]] : CNF 0)) 2 = some false) ∧
    (∀ {n : Nat} (cnf : CNF n), IsKCNF 2 n cnf →
      (solve2SAT cnf = true ↔ ∃ a : F2Vec n, cnf.eval a = true) ∧
      ((∃ a : F2Vec n, cnf.eval a = true) ↔
        ([] ∉ cnf ∧ ∀ v : Fin n,
          ¬ (litReach cnf ⟨v, true⟩ ⟨v, false⟩ = true ∧
             litReach cnf ⟨v, false⟩ ⟨v, true⟩ = true)))) ∧
    (type_of% @witness_solve2SAT_exec) :=
  ⟨fun cnf => ⟨encodeCNFWord_decode cnf, encodeCNFWord_satWord_iff cnf⟩,
   fun p u b₁ b₂ hu t ht => binaryMachine_prefix_indistinguishable p u b₁ b₂ hu t ht,
   clocked_ksat_repair_and_anticollapse_summary.1,
   fun hk A => ⟨clockedKSAT_cannot_run_in_zero_steps hk A, clockedKSAT_timeBound_pos hk A⟩,
   clocked_ksat_repair_and_anticollapse_summary.2.2.1,
   ⟨⟨zeroSATClockedAlgo⟩, witness_zeroSATProg_exec.1, witness_zeroSATProg_exec.2⟩,
   fun cnf hk => ⟨solve2SAT_correct cnf hk, krom_2sat_implication_criterion cnf hk⟩,
   witness_solve2SAT_exec⟩

/-- **Stage 2i Repaired Transfer & Unconditional `Res(⊕)` Synthesis
(`stage2i_repaired_resxor_transfer_and_stifling_ledger`):**
Unites the repaired `ClockedSETH` (`∃ k ≥ 3`) → `2^{(1-ε)n}` `LayeredResXorProof` exponential
lower bound (`clocked_ei25_seth_implies_bounded_depth_resxor_exp_lb`), the stratified
`BinaryDepthResXorProof → LayeredResXorProof` embedding (`binaryDepthResXor_to_layeredResXor`),
unconditional `Maj₅` `2`-stifling vs. `Maj₃` non-`2`-stifling sharpness, `2`-pivot `𝔽₂` RREF
lifting, Regular `Res(⊕)` `2^{3k}` lower bounds (`ai25_regularResXor_stifling_exp_lb`),
unconditional binary-depth `pebMaj3CNF h` bounds (`h - 2 ≤ d`), `DAG-Res(⊕)` `p`-simulation of
`DAGRes`, linear `GF(2)` refutation size, and finite executable witnesses. -/
theorem stage2i_repaired_resxor_transfer_and_stifling_ledger :
    (ClockedSETH → ∀ (d num den : Nat), 0 < num → num < den →
      ∃ k : Nat, 3 ≤ k ∧ (ClockedBoundedDepthResXorSearchCompiler k d → ∀ C : Nat,
        ∃ (n : Nat) (cnf : CNF n), IsKCNF k n cnf ∧ cnf.Unsatisfiable ∧
          ∀ π : LayeredResXorProof cnf d, C * 2 ^ ((den - num) * n) < π.size ^ den)) ∧
    (∀ {n d : Nat} {cnf : CNF n} (π : BinaryDepthResXorProof cnf d),
      ∃ π' : LayeredResXorProof cnf (d + 1),
        π'.size ≤ (d + 2) * cnf.length + (d + 1) * π.proof.steps.length) ∧
    ((∀ (b : Fin 5 → Bool) (s : Bool) (p₁ p₂ : Fin 5),
        (∀ j : Fin 5, j ≠ p₁ → j ≠ p₂ → b j = s) → maj5 b = s) ∧
      (∃ (b : Fin 3 → Bool) (s : Bool) (p₁ p₂ : Fin 3),
        (∀ j : Fin 3, j ≠ p₁ → j ≠ p₂ → b j = s) ∧ maj3 b ≠ s)) ∧
    (∀ {N : Nat} {B : List (Fin (5 * N) × LinLit (5 * N))}, IsRREF B →
      (∀ v : Fin N, blockPivotCount B v ≤ 2) → ∀ σ : Fin N → Bool,
      ∃ a : F2Vec (5 * N), (∀ pr ∈ B, pr.2.eval a = true) ∧
        ∀ v : Fin N, maj5 (fun j => a (maj5Var N v j)) = σ v) ∧
    (∀ {N k : Nat}, 3 * k ≤ 5 * N → ∀ {F : CNF N} (π : RegularResXorDAG (maj5LiftCNF F))
      (botNodes : List (Fin π.size)), botNodes.Nodup →
      (∀ a : F2Vec (5 * N), ∃ v ∈ botNodes, (π.clause v).eval a = false) →
      (∀ v ∈ botNodes, match rrefBuild (List.finRange (5 * N)) ((π.clause v).map LinLit.neg) with
        | none => True
        | some B => ∃ S_blk : List (Fin N), S_blk.Nodup ∧ k ≤ S_blk.length ∧
            ∀ b ∈ S_blk, 3 ≤ blockPivotCount B b) →
      2 ^ (3 * k) ≤ π.size) ∧
    (∀ (h d : Nat) (hh : 2 ≤ h), BinaryDepthResXorProof (pebMaj3CNF h (by omega)) d →
      h - 2 ≤ d) ∧
    (PSimulates dagResXorSystem dagResSystem ∧
      (∀ {n : Nat} (cnf : CNF n) (ls : List (Lit n)), (∀ l ∈ ls, [l] ∈ cnf) →
        isLinTautCert (ls.map fun l => (litToLinLit l).neg)
          (ls.map fun l => (litToLinLit l).neg) = true →
        ∃ π : DAGResXorProof cnf, π.size ≤ 2 * ls.length + 1)) ∧
    (maj5 (fun j => if j.val = 0 ∨ j.val = 1 then false else true) = true ∧
      maj3 (fun j => decide (j.val = 2)) = false) :=
  ⟨clocked_ei25_seth_and_unconditional_resxor_synthesis.1,
   fun π => binaryDepthResXor_to_layeredResXor π,
   clocked_ei25_seth_and_unconditional_resxor_synthesis.2.1,
   clocked_ei25_seth_and_unconditional_resxor_synthesis.2.2.1,
   clocked_ei25_seth_and_unconditional_resxor_synthesis.2.2.2.1,
   clocked_ei25_seth_and_unconditional_resxor_synthesis.2.2.2.2.1,
   clocked_ei25_seth_and_unconditional_resxor_synthesis.2.2.2.2.2.1,
   clocked_ei25_seth_and_unconditional_resxor_synthesis.2.2.2.2.2.2.2.2⟩

/-- **Sound `RangeAvoidanceAndResXorAtlas` Bridges (`stage2i_sound_range_avoidance_bridges`):**
Collects every sound theorem from `PNP.RangeAvoidanceAndResXorAtlas`—GLW `GV → NC⁰_4-AVOID` and
`NC⁰_2 ∈ P`, RWZ `LPN`/demi-bit/`PV₁ ⊊ APC₁` and `TFNP` lattice reductions, `TreeRes(⊕) ⊊_p
DAG-Res(⊕)`, `TreeFrege ≡_p DAGFrege`, `AVOID` totality, intuitionistic circuit-bound separation,
`RREF` solution counting, all three sharpness contrasts, and the finite `decide` bundle—while
explicitly excluding the broken unclocked `SETH → ...` projection replaced by
`stage2i_repaired_resxor_transfer_and_stifling_ledger`. -/
theorem stage2i_sound_range_avoidance_bridges :
    (type_of% bridge_tree_resxor_and_atlas.1.1) ∧
    (type_of% bridge_tree_resxor_and_atlas.1.2.1) ∧
    (type_of% bridge_tree_resxor_and_atlas.2) ∧
    (type_of% @bridge_avoid_and_intuitionistic_bounds) ∧
    (type_of% @bridge_range_avoidance_and_nkt_asymmetry) ∧
    (type_of% @bridge_weak_pigeonhole_tfnp_subclasses) ∧
    (type_of% @bridge_resxor_linear_algebra_core) ∧
    (type_of% @range_avoidance_and_resxor_three_sharpness_contrasts) ∧
    (type_of% @witness_atlas_finite_decide_bundle) ∧
    (type_of% range_avoidance_and_resxor_atlas.1) ∧
    (type_of% range_avoidance_and_resxor_atlas.2.1) ∧
    (type_of% range_avoidance_and_resxor_atlas.2.2.2) :=
  ⟨bridge_tree_resxor_and_atlas.1.1,
   bridge_tree_resxor_and_atlas.1.2.1,
   bridge_tree_resxor_and_atlas.2,
   bridge_avoid_and_intuitionistic_bounds,
   bridge_range_avoidance_and_nkt_asymmetry,
   bridge_weak_pigeonhole_tfnp_subclasses,
   bridge_resxor_linear_algebra_core,
   range_avoidance_and_resxor_three_sharpness_contrasts,
   witness_atlas_finite_decide_bundle,
   range_avoidance_and_resxor_atlas.1,
   range_avoidance_and_resxor_atlas.2.1,
   range_avoidance_and_resxor_atlas.2.2.2⟩

/-! ## Section 2: Four Peano-Free Complexity Barrier Anchors & Unified Master Atlas -/

/-- **Four Peano-Free Classical Barrier Anchors (`stage2i_four_peano_free_barriers`):**
Fences Stage 2i against all four live complexity-theoretic barrier modules strictly without
assuming Peano consistency:
1. **Relativization & Algebrization (`AlgebrizationBarrier`):**
   `algebrization_prevents_p_eq_np_and_p_neq_np` and `three_barriers_p_vs_np_synthesis`.
2. **Razborov–Rudich Natural Proofs (`NaturalProofsBarrier`):**
   `razborov_rudich_natural_proofs_barrier` and `firstHardTable_useful_yet_anti_large`.
3. **Bounded-Arithmetic Unprovability & Witnessing (`PichVTC0AndVNC1Unprovability`):**
   `vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf`,
   `vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf`,
   `vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf`,
   `vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant`,
   `vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant`, and
   `v0_vtc0_vnc1_unconditional_witnessing_contrast`.
4. **Seven-Way `¬ InP satWord` Equivalence (`GrandBarrierSynthesis`):**
   `seven_way_not_inP_satWord_equivalence`, leaving `SATCertificate.InP satWord` unresolved. -/
theorem stage2i_four_peano_free_barriers :
    (type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np) ∧
    (type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis) ∧
    (type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier) ∧
    (type_of% @PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf) ∧
    (type_of%
      @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf) ∧
    (type_of%
      @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant) ∧
    (type_of%
      @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast) ∧
    (type_of% @PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence) :=
  ⟨PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np,
   PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant,
   PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast,
   PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence⟩

/-- **Peano-Free Stage 2i Unified Atlas (`stage2i_peano_free_master_atlas`):**
Master Peano-free theorem uniting:
- Section 1a: constructive unclocked `Res(⊕)` `SETH` and compiler refutations;
- Section 1b: genuine `BinaryMachine`-clocked anti-collapse, prefix-horizon blindness, strictly
  multiplicative budget positivity, `zeroSATClockedAlgo`, and constructive `2`-SAT decidability;
- Section 1c: repaired `ClockedSETH` (`∃ k ≥ 3`) → `2^{(1-ε)n}` `LayeredResXorProof` bounds,
  `Maj₅` `2`-stifling, Regular `Res(⊕)` `2^{3k}`, binary-depth `pebMaj3CNF`, `DAG-Res(⊕)`, and
  all sound `RangeAvoidanceAndResXorAtlas` bridges;
- Section 2: all four Peano-free classical complexity barrier anchors. -/
theorem stage2i_peano_free_master_atlas :
    (type_of% @stage2i_unclocked_resxor_seth_refutation_ledger) ∧
    (type_of% @stage2i_clocked_ksat_anticollapse_ledger) ∧
    (type_of% @stage2i_repaired_resxor_transfer_and_stifling_ledger) ∧
    (type_of% @stage2i_sound_range_avoidance_bridges) ∧
    (type_of% @stage2i_four_peano_free_barriers) :=
  ⟨stage2i_unclocked_resxor_seth_refutation_ledger,
   stage2i_clocked_ksat_anticollapse_ledger,
   stage2i_repaired_resxor_transfer_and_stifling_ledger,
   stage2i_sound_range_avoidance_bridges,
   stage2i_four_peano_free_barriers⟩

/-! ## Section 3: Strictly Isolated Peano-Conditional Stage 2i Capstone -/

/-- **Strictly Isolated Stage 2i Peano Capstone
(`clocked_class_soundness_repair_stage2i_peano_capstone`):**
The **sole** declaration across Stage 2i carrying
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`: pairs the Peano-free master
atlas `stage2i_peano_free_master_atlas` with
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` (relativization oracle
wordwise unprovability, Razborov–Rudich anti-largeness, indirect-diagonalization quartic tableau
ceiling, Williams `n + G` Tseitin frontier, and `NP`/`coNP` `Kt` polarity), keeping unrelativized
`P` vs. `NP` and unconditional `Res(⊕)` lower bounds completely open. -/
theorem clocked_class_soundness_repair_stage2i_peano_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% @stage2i_peano_free_master_atlas) ∧
    (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨stage2i_peano_free_master_atlas,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.ClockedClassSoundnessRepairStage2iAtlas
