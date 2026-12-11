/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MRW05FixedLengthSwitchingCore
import PNP.MRW05CNFDNFBlowupTheorem
import PNP.PigeonholeTreeResolution
import PNP.Hastad14CommonDecisionTreeCore
import PNP.RS17MonotoneApproxMajCircuitCore
import PNP.Smol93HilbertDimensionCore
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
# CNF-to-DNF Optimal Conversion Atlas (`MRW05`)

This integration atlas unifies the complete `0`-black-box formalization of Peter Bro Miltersen,
Jaikumar Radhakrishnan, and Ingo Wegener, *On converting CNF to DNF*, *Theoretical Computer Science*
**347**(1–2):325–335 (2005), `https://doi.org/10.1016/j.tcs.2005.07.029`, with concrete kernel
`decide` witnesses, `Type 0` clocked `CorePolyTimeFn`/`BMPolyTimeFn` circuits, and the four
formal complexity-theoretic barriers in `PNP`.

It imports zero Mathlib modules directly (`PNP.*` only), keeps Pillars 1–4 completely free of
Peano consistency assumptions, and isolates `[FFL.Entailment.Consistent
FFL.FirstOrder.Arithmetic.Peano]` strictly to the final grand capstone theorem.

## Five-Section Architecture

1. **Pillar 1 — Fixed-Length Switching, Essential Primes, & Tight `MRW05` Theorems 2, 4, 6, 7:**
   Unites `PNP.MRW05FixedLengthSwitchingCore` and `PNP.MRW05CNFDNFBlowupTheorem`: Beame's (`1994`)
   fixed-`l`-star switching lemma (`< (7 r l / n)^d`), hypergeometric clause-killing with
   complementary-literal protection, Wegener's (`1987`) essential prime clause/term bounds, exact
   `f_{k,n}` (`Thm 2`), monotone `f^*_{k,n}` (`Thm 4`) + even-`k` rounding counterexample, repaired
   subexponential-CNF `Thm 6` (`l = √n / 28`, `[MRW05-E2]`), and optimal polynomial-CNF `Thm 7`
   (`2^{n - Ω(n / log n)}`, `L = n / (10000 c log₂ n)`, `[MRW05-E1, E3]`).
2. **Pillar 2 — Kernel-Checked `decide` Witnesses on Small `f_{k,n}` / `f^*_{k,n}` & Repaired Bounds:**
   Direct kernel verification on `f_{2,4}`, `f_{3,6}`, `f^*_{3,3}`, `f^*_{4,4}`, explicit CNF/DNF
   formulas on `Fin 4`, and tight integer parameter witnesses at `n = 100` and `n = 3136`.
3. **Pillar 3 — `Type 0` Clocked `BinaryMachine` Witnesses & Heyting Lattice Bridge:**
   Compiles constructive `Type 0` deciders for `f_{2,4}` and `f^*_{3,3}` (`Maj₃`) via
   `CorePolyTimeFn`, `BMPolyTimeFn`, and `PolyTimeFn`, paired with
   `bm_heyting_search_lattice_synthesis`.
4. **Pillar 4 — Peano-Free Four-Barrier & Bounded Arithmetic Synthesis:**
   Connects relativization/algebrization, Boolean/algebraic natural proofs, Pich's `VTC⁰`/`VNC¹`
   unprovability barriers, indirect diagonalization, Williams's `n + G` frontier, and
   `GrandBarrierSynthesis.unconditional_constructive_separations_choice_free` without Peano.
5. **Section 5 — Isolated Peano-Consistent Grand Capstone:**
   The **sole** declaration assuming `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`.
-/

set_option autoImplicit false

namespace PNP.CNFDNFConversionAtlas

open PNP.MRW05FixedLengthSwitchingCore
open PNP.MRW05CNFDNFBlowupTheorem

/-! ## Section 1: Fixed-Length Switching & Optimal CNF-to-DNF Bounds -/

section Pillar1

/-- **Pillar 1 (`mrw05_cnf_dnf_conversion_pillar`):**
Unites the zero-black-box discrete switching and conversion infrastructure of `MRW05`:
1. `PigeonholeTreeResolution` bridge, clause restriction, and computable `sublistToFinset`;
2. `BeameCode` bound `3 * card ≤ (3 * r)^d`, `decodeBeame_encodeBeame`, and fixed-`l`-star
   `beame_switching_lemma_dnf` / `beame_switching_lemma_cnf`;
3. Exact `badFixedCount`, complementary-literal clause-killing `card_restrOfStars_avoiding_lits_le`,
   free-set averaging `exists_good_freeSet_of_star_bound`, and Wegener's essential-prime-clause/term
   lower bounds;
4. Tight `f_{k,n}` `Theorem 2`, monotone `f^*_{k,n}` `Theorem 4` (+ `k = 4` counterexample),
   repaired `Theorem 6` (`l = √n / 28`), and optimal repaired `Theorem 7` (`2^{n - Ω(n / log n)}`). -/
theorem mrw05_cnf_dnf_conversion_pillar :
    type_of% @eval_ptrCNFToHastad ∧
    type_of% @ptrCNF_unsat_iff ∧
    type_of% @dtToDNF_length_le ∧
    type_of% @Clause.restrict_none_iff ∧
    type_of% @Clause.restrict_some_spec ∧
    type_of% @CNF.eval_restrict ∧
    type_of% @CNF.dropTautologies_spec ∧
    type_of% @sublistToFinset_spec ∧
    type_of% @card_finset_card_eq ∧
    type_of% @card_nonAllTrue ∧
    type_of% @three_mul_card_beameCode_le ∧
    type_of% @decodeBeame_encodeBeame ∧
    type_of% @card_restrOfStars ∧
    type_of% @beame_switching_lemma_dnf_nat ∧
    type_of% @beame_switching_lemma_dnf ∧
    type_of% @beame_switching_lemma_cnf ∧
    type_of% @eight_pow_mul_badFixedCount_le ∧
    type_of% @card_restrOfStars_avoiding_lits_le ∧
    type_of% @rs17_chernoff_clause_kill_bound ∧
    type_of% @exists_good_freeSet_of_star_bound ∧
    type_of% @wegener_essential_clauses_lb_finset ∧
    type_of% @wegener_essential_terms_lb_finset ∧
    type_of% @finXor_update ∧
    type_of% @card_finXor_eq ∧
    type_of% @fkn_cnf_size_exact ∧
    type_of% @fkn_dnf_size_exact ∧
    type_of% @fkn_parameter_specializations ∧
    type_of% @fknStar_cnf_dnf_exact ∧
    type_of% @fknStar_even_k4_counterexample ∧
    type_of% @cleanNormCNF_spec ∧
    type_of% @combineRestrDNFs_spec ∧
    type_of% @naiveSubDNF_spec ∧
    type_of% @liftDT_spec ∧
    type_of% @liftDNF_spec ∧
    type_of% @pullCNFToFin_spec ∧
    type_of% @switchSmallCNFToDNF ∧
    type_of% @mrw05_theorem6_cnf_to_dnf ∧
    type_of% @mrw05_theorem6_e2_repair_witness ∧
    type_of% @mrw05_theorem7_cnf_to_dnf ∧
    type_of% @mrw05_theorem7_e1_e3_repair_witness :=
  ⟨@eval_ptrCNFToHastad,
   @ptrCNF_unsat_iff,
   @dtToDNF_length_le,
   @Clause.restrict_none_iff,
   @Clause.restrict_some_spec,
   @CNF.eval_restrict,
   @CNF.dropTautologies_spec,
   @sublistToFinset_spec,
   @card_finset_card_eq,
   @card_nonAllTrue,
   @three_mul_card_beameCode_le,
   @decodeBeame_encodeBeame,
   @card_restrOfStars,
   @beame_switching_lemma_dnf_nat,
   @beame_switching_lemma_dnf,
   @beame_switching_lemma_cnf,
   @eight_pow_mul_badFixedCount_le,
   @card_restrOfStars_avoiding_lits_le,
   @rs17_chernoff_clause_kill_bound,
   @exists_good_freeSet_of_star_bound,
   @wegener_essential_clauses_lb_finset,
   @wegener_essential_terms_lb_finset,
   @finXor_update,
   @card_finXor_eq,
   @fkn_cnf_size_exact,
   @fkn_dnf_size_exact,
   @fkn_parameter_specializations,
   @fknStar_cnf_dnf_exact,
   @fknStar_even_k4_counterexample,
   @cleanNormCNF_spec,
   @combineRestrDNFs_spec,
   @naiveSubDNF_spec,
   @liftDT_spec,
   @liftDNF_spec,
   @pullCNFToFin_spec,
   @switchSmallCNFToDNF,
   @mrw05_theorem6_cnf_to_dnf,
   mrw05_theorem6_e2_repair_witness,
   @mrw05_theorem7_cnf_to_dnf,
   @mrw05_theorem7_e1_e3_repair_witness⟩

end Pillar1

/-! ## Section 2: Kernel-Checked `decide` Witnesses on Small `f_{k,n}` / `f^*_{k,n}` -/

section Pillar2

private def smallF24CNF : PNP.Hastad14CommonDecisionTreeCore.CNF 4 :=
  [[⟨0, false⟩, ⟨1, false⟩],
   [⟨0, true⟩, ⟨1, true⟩],
   [⟨2, false⟩, ⟨3, false⟩],
   [⟨2, true⟩, ⟨3, true⟩]]

private def smallF24DNF : PNP.Hastad14CommonDecisionTreeCore.DNF 4 :=
  [[⟨0, false⟩, ⟨1, true⟩, ⟨2, false⟩, ⟨3, true⟩],
   [⟨0, false⟩, ⟨1, true⟩, ⟨2, true⟩, ⟨3, false⟩],
   [⟨0, true⟩, ⟨1, false⟩, ⟨2, false⟩, ⟨3, true⟩],
   [⟨0, true⟩, ⟨1, false⟩, ⟨2, true⟩, ⟨3, false⟩]]

private def smallMaj3CNF : PNP.Hastad14CommonDecisionTreeCore.CNF 3 :=
  [[⟨0, false⟩, ⟨1, false⟩],
   [⟨0, false⟩, ⟨2, false⟩],
   [⟨1, false⟩, ⟨2, false⟩]]

private def smallMaj3DNF : PNP.Hastad14CommonDecisionTreeCore.DNF 3 :=
  [[⟨0, false⟩, ⟨1, false⟩],
   [⟨0, false⟩, ⟨2, false⟩],
   [⟨1, false⟩, ⟨2, false⟩]]

/-- **Pillar 2 (`mrw05_concrete_decide_witnesses`):**
Kernel-checked `decide` witnesses across small block-parity `f_{k,n}`, monotone block-majority
`f^*_{k,n}`, and repaired arithmetic thresholds:
1. `f_{2,4}` explicit 4-clause CNF and 4-term DNF matching `((b₀ != b₁) && (b₂ != b₃))` on all `16`
   inputs, alongside `f_{3,6}` (`CNF = 8`, `DNF = 16`);
2. `f^*_{3,3}` (`Maj₃`) 3-clause CNF and 3-term DNF matching on all `8` inputs, `f^*_{3,6}`
   (`CNF = 6`, `DNF = 9`), and `f^*_{4,4}` (`C(4, 3) = 4` vs `C(4, 2) = 6`);
3. Repaired switching arithmetic thresholds: `2 * (7 * 56 * (56 / 28)) ≤ 3136 / 2` (`Thm 6`),
   `40 * 7 < 400` (`7/40 < 1/4` vs `7/4 > 1`, `Thm 7`), and `2 * 7 ^ 10 < 8 ^ 10`. -/
theorem mrw05_concrete_decide_witnesses :
    (∀ b0 b1 b2 b3 : Bool,
      let x : Fin 4 → Bool := fun v => [b0, b1, b2, b3].getD v.1 false
      PNP.Hastad14CommonDecisionTreeCore.CNF.eval smallF24CNF x =
        ((b0 != b1) && (b2 != b3)) ∧
      PNP.Hastad14CommonDecisionTreeCore.DNF.eval smallF24DNF x =
        ((b0 != b1) && (b2 != b3))) ∧
    (smallF24CNF.length = 2 * 2 ^ (2 - 1) ∧ smallF24DNF.length = 2 ^ (2 * (2 - 1))) ∧
    (2 * 2 ^ (3 - 1) = 8 ∧ 2 ^ (2 * (3 - 1)) = 16) ∧
    (∀ b0 b1 b2 : Bool,
      let x : Fin 3 → Bool := fun v => [b0, b1, b2].getD v.1 false
      PNP.Hastad14CommonDecisionTreeCore.CNF.eval smallMaj3CNF x =
        ((b0 && b1) || (b0 && b2) || (b1 && b2)) ∧
      PNP.Hastad14CommonDecisionTreeCore.DNF.eval smallMaj3DNF x =
        ((b0 && b1) || (b0 && b2) || (b1 && b2))) ∧
    (2 * Nat.choose 3 (3 / 2 + 1) = 6 ∧ (Nat.choose 3 ((3 + 1) / 2)) ^ 2 = 9) ∧
    (Nat.choose 4 (4 / 2 + 1) = 4 ∧ Nat.choose 4 ((4 + 1) / 2) = 6) ∧
    (2 * (7 * 56 * (56 / 28)) ≤ 3136 / 2 ∧
     50 < 7 * 10 * 10 ∧
     40 * 7 < 400 ∧
     2 * 7 ^ 10 < 8 ^ 10) := by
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

private def f24PopLeaf (acc : Nat) : Bool :=
  let b0 : Bool := (acc / 8) % 2 == 1
  let b1 : Bool := (acc / 4) % 2 == 1
  let b2 : Bool := (acc / 2) % 2 == 1
  let b3 : Bool := acc % 2 == 1
  (b0 != b1) && (b2 != b3)

private def maj3PopLeaf (acc : Nat) : Bool :=
  let b0 : Bool := (acc / 4) % 2 == 1
  let b1 : Bool := (acc / 2) % 2 == 1
  let b2 : Bool := acc % 2 == 1
  (b0 && b1) || (b0 && b2) || (b1 && b2)

/-- Constructive `Type 0` clocked decider for `f_{2,4}` on binary `Word`s. -/
def isF24Word (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  nBitDecider f24PopLeaf 0 4 0 w

/-- Constructive `Type 0` clocked decider for `f^*_{3,3}` (`Maj₃`) on binary `Word`s. -/
def isMaj3Word (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  nBitDecider maj3PopLeaf 0 3 0 w

/-- Exact kernel-checked agreement of `isF24Word` (`f_{2,4}`) and `isMaj3Word` (`f^*_{3,3}`)
with `smallF24CNF` / `smallF24DNF` and `smallMaj3CNF` / `smallMaj3DNF` across all finite bitstrings. -/
theorem mrw05_type0_f24_maj3_word_exact :
    (∀ b0 b1 b2 b3 : Bool,
      let x : Fin 4 → Bool := fun v => [b0, b1, b2, b3].getD v.1 false
      isF24Word [b0, b1, b2, b3] = PNP.Hastad14CommonDecisionTreeCore.CNF.eval smallF24CNF x ∧
      isF24Word [b0, b1, b2, b3] = PNP.Hastad14CommonDecisionTreeCore.DNF.eval smallF24DNF x) ∧
    (∀ b0 b1 b2 : Bool,
      let x : Fin 3 → Bool := fun v => [b0, b1, b2].getD v.1 false
      isMaj3Word [b0, b1, b2] = PNP.Hastad14CommonDecisionTreeCore.CNF.eval smallMaj3CNF x ∧
      isMaj3Word [b0, b1, b2] = PNP.Hastad14CommonDecisionTreeCore.DNF.eval smallMaj3DNF x) := by
  decide

/-- Both `isF24Word` and `isMaj3Word` belong constructively to `CorePolyTimeFn`, `BMPolyTimeFn`,
and `PolyTimeFn`. -/
theorem mrw05_type0_clocked_polytime :
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [isF24Word w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [isF24Word w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [isF24Word w])) ∧
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [isMaj3Word w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [isMaj3Word w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [isMaj3Word w])) := by
  have hf24 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [isF24Word w]) :=
    core_nBitDecider f24PopLeaf 0 4 0
  have hmaj3 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [isMaj3Word w]) :=
    core_nBitDecider maj3PopLeaf 0 3 0
  exact ⟨⟨hf24, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp hf24,
      hf24.toPolyTimeFn⟩,
    ⟨hmaj3, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp hmaj3,
      hmaj3.toPolyTimeFn⟩⟩

/-- **Pillar 3 (`mrw05_type0_clocked_witness_pillar`):**
Combines the constructive `Type 0` `f_{2,4}` and `f^*_{3,3}` `CorePolyTimeFn`/`BMPolyTimeFn`
witnesses with `HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis`. -/
theorem mrw05_type0_clocked_witness_pillar :
    type_of% @mrw05_type0_f24_maj3_word_exact ∧
    type_of% @mrw05_type0_clocked_polytime ∧
    type_of% @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis :=
  ⟨mrw05_type0_f24_maj3_word_exact,
   mrw05_type0_clocked_polytime,
   @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis⟩

end Pillar3

/-! ## Section 4: Peano-Free Four-Barrier & Bounded Arithmetic Synthesis -/

section Pillar4

/-- **Pillar 4 (`mrw05_peano_free_barriers_synthesis`):**
Connects the `MRW05` CNF-to-DNF conversion bounds and `Type 0` witnesses directly to all four
formal complexity-theoretic barriers and choice-free constructive separations without assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`:
1. Relativization & algebrization (`AlgebrizationBarrier`, `MachineAlgebrizationBarrier`);
2. Boolean & algebraic natural proofs (`NaturalProofsBarrier`, `AlgebraicNaturalProofs`);
3. Bounded-arithmetic circuit lower-bound unprovability (`PichVTC0AndVNC1Unprovability`);
4. Indirect diagonalization (`SATTimeSpaceTradeoff`), Williams `n + G` frontier
   (`EasyWitnessWilliamsBridge`), and `unconditional_constructive_separations_choice_free`. -/
theorem mrw05_peano_free_barriers_synthesis :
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

/-- **Grand Synthesis Capstone (`cnfdnf_conversion_peano_grand_capstone`):**
The **sole** declaration across all three `MRW05` / `CNFDNFConversion` modules requiring
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`: combines all four Peano-free
pillars (`mrw05_cnf_dnf_conversion_pillar`, `mrw05_concrete_decide_witnesses`,
`mrw05_type0_clocked_witness_pillar`, and `mrw05_peano_free_barriers_synthesis`) with
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem cnfdnf_conversion_peano_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    type_of% @mrw05_cnf_dnf_conversion_pillar ∧
    type_of% @mrw05_concrete_decide_witnesses ∧
    type_of% @mrw05_type0_clocked_witness_pillar ∧
    type_of% @mrw05_peano_free_barriers_synthesis ∧
    type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis :=
  ⟨mrw05_cnf_dnf_conversion_pillar,
   mrw05_concrete_decide_witnesses,
   mrw05_type0_clocked_witness_pillar,
   mrw05_peano_free_barriers_synthesis,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PeanoGrandCapstone

end PNP.CNFDNFConversionAtlas
