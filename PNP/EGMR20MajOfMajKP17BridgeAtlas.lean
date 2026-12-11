/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.EGMR20MajOfMajEightFifthsLBTheorem
import PNP.KP17ConstantDepthMajorityAtlas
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
# EGMR '20 Majority-of-Majorities `n^{4/5}` & `KP17` Bridge Atlas

Capstone synthesis of Christian Engels, Mohit Garg, Kazuhisa Makino, and Anup Rao, *On Expressing
Majority as a Majority of Majorities* (*SIAM J. Discrete Math.* 34(2):1303–1314, 2020,
`https://doi.org/10.1137/18m1223599`; ECCC `TR17-174`,
`https://eccc.weizmann.ac.il/report/2017/174/`), with zero external black-boxes, zero `Spec`
wrappers, and **zero direct Mathlib imports** in this atlas module:

1. **Pillar 1 — Hoeffding Mid, Beck–Fiala Criticality, `n^{4/5}` Bound & `KP17` Exponent Jump
   (`Section 1`):**
   - `EGMR20HoeffdingBernoulliMidCore`: zero-black-box `[Hoe56]` `Theorem 3` (`Step A + Step B`),
     MVT Stirling bounds (`Proposition 2`), `[TR17-174-E1]` repaired `Theorem 4`
     (`hoeffdingConst0 = 1/5`), and `bernoulliProb_signedSubsetSum_near_mean_ge`.
   - `EGMR20BeckFialaCriticalDiscrepancyCore`: `[TR17-174-E2]` guarded `Lemma 7`
     (`l < n - 1`, `T ∩ R(g) = ∅`), `Claim 8`, and `[TR17-174-E3]` `n ≥ 103` repaired `Lemma 6`.
   - `EGMR20MajOfMajEightFifthsLBTheorem`: `[TR17-174-E0]` unbiased constant-free distinct-input
     `UnbiasedMajDepth2`, `toMajDepth2` (`maxBottomWeight ≤ 1`), biased `MajDepth2` separation, and
     `Theorem 1` (`k ≥ 10^{-10} n^{4/5}`), bridging directly to
     `KP17DepthThreeWalkTheorem.corollary15_majDepth2_unweighted_rpow_lb` (`0.7 → 4/5` exponent
     upgrade on `UnbiasedMajDepth2`).
2. **Pillar 2 — Kernel-Checked `decide` Witnesses (`Section 2`):**
   - `smallUnbiasedMaj3 : UnbiasedMajDepth2 3 3` vs `kp17_biased_majDepth2_witness` on `MAJ_3`.
   - Exact `[TR17-174-E6]` `n = 3, k = 2` non-monotonicity counterexample (`20820 < 20832` for
     naive pairwise averaging), `[TR17-174-E1]` `(2n)^n ≤ 2(2n - 1)^n` for `n = 1..9`, and
     `[TR17-174-E3]` `7 * 102 ≤ 720 < 7 * 103`.
3. **Pillar 3 — Constructive `Type 0` Clocked `BinaryMachine` & Heyting Lattice Bridge (`Section 3`):**
   - `isMaj3Word` verified via `decide` against `smallUnbiasedMaj3.eval` and
     `kp17_biased_majDepth2_witness.eval`, belonging constructively to `CorePolyTimeFn`,
     `BMPolyTimeFn`, and `PolyTimeFn`, paired with `HeytingFPBinaryBridge`.
4. **Pillar 4 & Section 5 — Four-Barrier Bridge & Isolated Peano Grand Capstone:**
   - Unconditional Peano-free synthesis across algebrization, natural proofs, bounded arithmetic,
     and indirect diagonalization (`egmr20_peano_free_barriers_synthesis`), plus the sole theorem
     assuming `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`
     (`egmr20_maj_of_maj_peano_grand_capstone`).
-/

set_option autoImplicit false

namespace PNP.EGMR20MajOfMajKP17BridgeAtlas

open PNP.KP17MajorityFormulaPrelimsCore
open PNP.KP17DepthThreeWalkTheorem
open PNP.EGMR20HoeffdingBernoulliMidCore
open PNP.EGMR20BeckFialaCriticalDiscrepancyCore
open PNP.EGMR20MajOfMajEightFifthsLBTheorem

/-! ## Section 1: EGMR '20 `n^{4/5}` Synthesis & `KP17` `0.7 → 4/5` Exponent Specialization -/

section Pillar1

/-- **KP17 Corollary 15 vs EGMR '20 Theorem 1 Specialization (`egmr20_unbiased_kp17_specialization`):**
Every unbiased constant-free distinct-input depth-2 majority circuit `C : UnbiasedMajDepth2 n k`
computing `majN n` (`2 ≤ n`) projects cleanly into `KP17`'s `MajDepth2 n k` with
`maxBottomWeight ≤ 1`, inheriting `KP17 Corollary 15` (`Ω(n^{7/10} (log n)^{-1/5})`) while
strictly strengthening the lower bound on `UnbiasedMajDepth2` to `EGMR '20 Theorem 1` (`Ω(n^{4/5})`)
via `egmr20_theorem1_majDepth2_lb` and `egmr20_theorem1_majDepth2_rpow_lb`. -/
theorem egmr20_unbiased_kp17_specialization {n k : Nat} (hn : 2 ≤ n)
    (C : UnbiasedMajDepth2 n k) (hC : ∀ A : Assign n, C.eval A = majN n A) :
    (∀ A : Assign n, C.toMajDepth2.eval A = majN n A) ∧
    C.toMajDepth2.maxBottomWeight ≤ 1 ∧
    (kp17WalkConst14 * (n : ℝ) ^ 7 ≤ (k : ℝ) ^ 10 * (Real.log (n : ℝ)) ^ 2) ∧
    (kp17WalkConst14Rpow * (n : ℝ) ^ ((7 : ℝ) / 10) * (Real.log (n : ℝ)) ^ (-(1 : ℝ) / 5) ≤
      (k : ℝ)) ∧
    (egmrConstPoly * (n : ℝ) ^ 4 ≤ (k : ℝ) ^ 5) ∧
    (egmrConstRpow * (n : ℝ) ^ ((4 : ℝ) / 5) ≤ (k : ℝ)) := by
  have hEval : ∀ A : Assign n, C.toMajDepth2.eval A = majN n A := fun A => by
    rw [C.toMajDepth2_eval, hC A]
  have hUnw : C.toMajDepth2.maxBottomWeight ≤ 1 := C.toMajDepth2_maxBottomWeight_le_one
  exact ⟨hEval, hUnw,
    corollary15_majDepth2_unweighted_lb hn C.toMajDepth2 hEval hUnw,
    corollary15_majDepth2_unweighted_rpow_lb hn C.toMajDepth2 hEval hUnw,
    egmr20_theorem1_majDepth2_lb hn C hC,
    egmr20_theorem1_majDepth2_rpow_lb hn C hC⟩

/-- **Pillar 1 (`egmr20_maj_of_maj_eight_fifths_pillar`):**
Peano-free master mathematical package uniting `EGMR '20` (`Theorem 3`, `Proposition 2`, repaired
`Theorem 4` `[TR17-174-E1]`, guarded `Lemma 7` `[TR17-174-E2]`, `Claim 8`, repaired `Lemma 6`
`[TR17-174-E3]`, `[TR17-174-E0]` `UnbiasedMajDepth2` vs `MajDepth2`, `Theorem 1` poly & `rpow`),
the `egmr20_unbiased_kp17_specialization` exponent jump, and
`KP17ConstantDepthMajorityAtlas.kp17_peano_free_master_atlas`. -/
theorem egmr20_maj_of_maj_eight_fifths_pillar :
    (type_of% @hoeffding_theorem3_bernoulli_interval_min) ∧
    (type_of% @proposition2_stirling_bounds) ∧
    (type_of% @hoeffding_theorem4_central_interval_lb) ∧
    (type_of% @bernoulliProb_signedSubsetSum_near_mean_ge) ∧
    (type_of% @beckFiala_lemma7_critical_lb) ∧
    (type_of% @egmr20_claim8_expected_critical_le) ∧
    (type_of% @lemma6_n103_threshold_ineq) ∧
    (type_of% @lemma6_e3_n102_vs_n103_boundary) ∧
    (type_of% @egmr20_lemma6_critical_witness) ∧
    (type_of% @UnbiasedMajDepth2.toMajDepth2_eval) ∧
    (type_of% @UnbiasedMajDepth2.toMajDepth2_maxBottomWeight_le_one) ∧
    (type_of% @kp17_biased_majDepth2_spec) ∧
    (type_of% @egmr20_theorem1_majDepth2_lb) ∧
    (type_of% @egmr20_theorem1_majDepth2_rpow_lb) ∧
    (type_of% @egmr20_unbiased_kp17_specialization) ∧
    PNP.KP17ConstantDepthMajorityAtlas.KP17ConstantDepthMajorityPackage :=
  ⟨@hoeffding_theorem3_bernoulli_interval_min,
   @proposition2_stirling_bounds,
   @hoeffding_theorem4_central_interval_lb,
   @bernoulliProb_signedSubsetSum_near_mean_ge,
   @beckFiala_lemma7_critical_lb,
   @egmr20_claim8_expected_critical_le,
   @lemma6_n103_threshold_ineq,
   @lemma6_e3_n102_vs_n103_boundary,
   @egmr20_lemma6_critical_witness,
   @UnbiasedMajDepth2.toMajDepth2_eval,
   @UnbiasedMajDepth2.toMajDepth2_maxBottomWeight_le_one,
   @kp17_biased_majDepth2_spec,
   @egmr20_theorem1_majDepth2_lb,
   @egmr20_theorem1_majDepth2_rpow_lb,
   @egmr20_unbiased_kp17_specialization,
   PNP.KP17ConstantDepthMajorityAtlas.kp17_peano_free_master_atlas⟩

end Pillar1

/-! ## Section 2: Kernel-Checked `decide` Witnesses & Refuted Arithmetic Inequalities -/

section Pillar2

/-- Concrete unbiased constant-free distinct-input `UnbiasedMajDepth2 3 3` circuit computing `MAJ_3`
via bottom gates `[0, 1, 2]`, `[0]`, `[1]` and top wires `[0, 1, 2]`. -/
def smallUnbiasedMaj3 : UnbiasedMajDepth2 3 3 where
  bottomWires := [[0, 1, 2], [0], [1]]
  topWires := [0, 1, 2]
  bottom_len := by decide
  bottom_nonempty := by decide
  bottom_nodup := by decide
  bottom_fanIn := by decide
  top_nonempty := by decide
  top_fanIn := by decide

/-- **Pillar 2 (`egmr20_concrete_decide_witnesses`):**
Kernel-checked `decide` witnesses spanning circuits and `[TR17-174-E1, E3, E6]`:
1. `smallUnbiasedMaj3 : UnbiasedMajDepth2 3 3` and `kp17_biased_majDepth2_witness : MajDepth2 3 3`
   both compute `MAJ_3` on all `8` inputs in `{0, 1}^3`;
2. `[TR17-174-E6]` `n = 3, k = 2` counterexample refuting naive pairwise averaging for `[Hoe56]`
   `Theorem 3`: at `(26/33, 30/33, 10/33)` (`sum = 2`), averaging `(26, 30) ↦ (28, 28)` increases
   `33^3 * Pr[S = 2]` from `20820` to `20832` (above uniform `15972 = 33^3 * 12/27`);
3. `[TR17-174-E1]` discrete exponential ratio `(2n)^n ≤ 2 * (2n - 1)^n` verified across `n = 1..9`;
4. `[TR17-174-E3]` `n ≥ 103` resampling threshold `7 * 102 = 714 ≤ 720 < 721 = 7 * 103`. -/
theorem egmr20_concrete_decide_witnesses :
    (∀ b0 b1 b2 : Bool,
      let x : Fin 3 → Bool := fun v => [b0, b1, b2].getD v.1 false
      smallUnbiasedMaj3.eval x = ((b0 && b1) || (b0 && b2) || (b1 && b2)) ∧
      kp17_biased_majDepth2_witness.eval x = ((b0 && b1) || (b0 && b2) || (b1 && b2))) ∧
    (26 + 30 + 10 = 2 * 33 ∧
      26 * 30 * (33 - 10) + 26 * (33 - 30) * 10 + (33 - 26) * 30 * 10 = 20820 ∧
      28 * 28 * (33 - 10) + 28 * (33 - 28) * 10 + (33 - 28) * 28 * 10 = 20832 ∧
      3 * 22 * 22 * (33 - 22) = 15972 ∧
      20820 < 20832 ∧ 15972 < 20820) ∧
    (∀ n ∈ ([1, 2, 3, 4, 5, 6, 7, 8, 9] : List Nat),
      (2 * n) ^ n ≤ 2 * (2 * n - 1) ^ n) ∧
    (7 * 102 ≤ 720 ∧ 720 < 7 * 103) := by
  decide

end Pillar2

/-! ## Section 3: `Type 0` Clocked `BinaryMachine` Witnesses & Heyting Lattice Bridge -/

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

private def nBitDecider (leaf : Nat → Bool) (idx rem acc : Nat)
    (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  match rem with
  | 0 => leaf acc
  | r + 1 =>
      if wordBitIsTrue idx w then nBitDecider leaf (idx + 1) r (2 * acc + 1) w
      else nBitDecider leaf (idx + 1) r (2 * acc) w

private theorem core_nBitDecider (leaf : Nat → Bool) (idx rem acc : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [nBitDecider leaf idx rem acc w]) := by
  induction rem generalizing idx acc with
  | zero => exact PNP.HeytingFPBinaryBridge.core_const [leaf acc]
  | succ r ih =>
      exact (PNP.HeytingFPBinaryBridge.core_iteBool (core_wordBitIsTrue idx)
        (ih (idx + 1) (2 * acc + 1)) (ih (idx + 1) (2 * acc))).of_eq fun w => by
          dsimp only [nBitDecider]
          cases wordBitIsTrue idx w <;> rfl

private def maj3PopLeaf (acc : Nat) : Bool :=
  let b0 : Bool := (acc / 4) % 2 == 1
  let b1 : Bool := (acc / 2) % 2 == 1
  let b2 : Bool := acc % 2 == 1
  (b0 && b1) || (b0 && b2) || (b1 && b2)

/-- Constructive `Type 0` clocked decider for `MAJ_3` on binary `Word`s. -/
def isUnbiasedMaj3Word (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  nBitDecider maj3PopLeaf 0 3 0 w

/-- Exact kernel-checked agreement of `isUnbiasedMaj3Word` with both `smallUnbiasedMaj3.eval` and
`kp17_biased_majDepth2_witness.eval` across all `8` 3-bit strings. -/
theorem egmr20_type0_maj3_word_exact :
    ∀ b0 b1 b2 : Bool,
      let x : Fin 3 → Bool := fun v => [b0, b1, b2].getD v.1 false
      isUnbiasedMaj3Word [b0, b1, b2] = smallUnbiasedMaj3.eval x ∧
      isUnbiasedMaj3Word [b0, b1, b2] = kp17_biased_majDepth2_witness.eval x := by
  decide

/-- `isUnbiasedMaj3Word` belongs constructively to `CorePolyTimeFn`, `BMPolyTimeFn`, and
`PolyTimeFn`. -/
theorem egmr20_type0_clocked_polytime :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [isUnbiasedMaj3Word w]) ∧
    PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [isUnbiasedMaj3Word w]) ∧
    PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [isUnbiasedMaj3Word w]) := by
  have hmaj3 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [isUnbiasedMaj3Word w]) :=
    core_nBitDecider maj3PopLeaf 0 3 0
  exact ⟨hmaj3, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp hmaj3,
    hmaj3.toPolyTimeFn⟩

/-- **Pillar 3 (`egmr20_type0_clocked_witness_pillar`):**
Combines the constructive `Type 0` `isUnbiasedMaj3Word` `CorePolyTimeFn`/`BMPolyTimeFn` witness
with `HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis`. -/
theorem egmr20_type0_clocked_witness_pillar :
    type_of% @egmr20_type0_maj3_word_exact ∧
    type_of% @egmr20_type0_clocked_polytime ∧
    type_of% @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis :=
  ⟨egmr20_type0_maj3_word_exact,
   egmr20_type0_clocked_polytime,
   @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis⟩

end Pillar3

/-! ## Section 4: Peano-Free Four-Barrier & Bounded Arithmetic Synthesis -/

section Pillar4

/-- **Pillar 4 (`egmr20_peano_free_barriers_synthesis`):**
Connects the `EGMR '20` `n^{4/5}` majority lower bound, `KP17` specialization, and `Type 0`
witnesses directly to all four formal complexity-theoretic barriers and choice-free constructive
separations without assuming `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`:
1. Relativization & algebrization (`AlgebrizationBarrier`, `MachineAlgebrizationBarrier`);
2. Boolean & algebraic natural proofs (`NaturalProofsBarrier`, `AlgebraicNaturalProofs`);
3. Bounded-arithmetic circuit lower-bound unprovability (`PichVTC0AndVNC1Unprovability`);
4. Indirect diagonalization (`SATTimeSpaceTradeoff`), Williams `n + G` frontier
   (`EasyWitnessWilliamsBridge`), and `unconditional_constructive_separations_choice_free`. -/
theorem egmr20_peano_free_barriers_synthesis :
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

/-- **Grand Synthesis Capstone (`egmr20_maj_of_maj_peano_grand_capstone`):**
The **sole** declaration across all four `EGMR20` modules requiring
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`: combines all four Peano-free
pillars (`egmr20_maj_of_maj_eight_fifths_pillar`, `egmr20_concrete_decide_witnesses`,
`egmr20_type0_clocked_witness_pillar`, and `egmr20_peano_free_barriers_synthesis`) with
`PNP.KP17ConstantDepthMajorityAtlas.kp17_peano_consistent_grand_capstone` and
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem egmr20_maj_of_maj_peano_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    type_of% @egmr20_maj_of_maj_eight_fifths_pillar ∧
    type_of% @egmr20_concrete_decide_witnesses ∧
    type_of% @egmr20_type0_clocked_witness_pillar ∧
    type_of% @egmr20_peano_free_barriers_synthesis ∧
    type_of% @PNP.KP17ConstantDepthMajorityAtlas.kp17_peano_consistent_grand_capstone ∧
    type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis :=
  ⟨egmr20_maj_of_maj_eight_fifths_pillar,
   egmr20_concrete_decide_witnesses,
   egmr20_type0_clocked_witness_pillar,
   egmr20_peano_free_barriers_synthesis,
   PNP.KP17ConstantDepthMajorityAtlas.kp17_peano_consistent_grand_capstone,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PeanoGrandCapstone

end PNP.EGMR20MajOfMajKP17BridgeAtlas
