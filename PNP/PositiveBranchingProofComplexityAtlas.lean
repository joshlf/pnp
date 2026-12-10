/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PositiveBranchingSequentCore
import PNP.PositiveThresholdCountingCore
import PNP.PositiveThresholdCountingAndPHP
import PNP.PositiveNegNormalFormCore
import PNP.PositiveThreshDecCore
import PNP.PositiveELNDTSimulationTheorem
import PNP.BDK20ExtendedBPFregeSimulationTheorem
import PNP.MonotoneSequentMLKCore
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis
import PNP.HeytingFPBinaryBridge

/-!
# Das–Delkos (2025) Positive Branching Program Proof Complexity Atlas

Capstone synthesis of Anupam Das and Avgerinos Delkos, *Proof complexity of positive branching
programs*, *Logical Methods in Computer Science* **21(1):23** (published `2025-03-11`,
`https://doi.org/10.46298/lmcs-21(1:23)2025`), establishing polynomial-size positive branching
program (`eLNDT+`) proofs of the pigeonhole principle `PHP_n` (`Theorem 5.2`) and the full
polynomial simulation `eLNDT+ ≤_p eLNDT` over positive sequents (`Theorem 6.1`):

1. **Pillar 1 — Positive Branching Programs, `eLNDT+` Sequent Core, Completeness, & Deep
   Inference (`PNP.PositiveBranchingSequentCore`):**
   - Formalizes `GraphNBP` positive closure (`Proposition 3.9`:
     `GraphNBP.posClosure_eq_monotoneClosure`), monotonicity of positive eNDT formulas
     (`Proposition 3.14`: `eval_mono_of_isPosENDT`), fail-closed Kahn topological extension
     compilation (`topoCompileNamedExtEnv_pos` and stage-inversion witness
     `dd25_e1_stage_inversion_witness`), and the faithful embedding `PosELNDTProof.toELNDT`
     (`Example 3.15`: `PosELNDTProof.size_toELNDT_le`, `posELNDT_sound`).
   - Enforces the atomic identity restriction (`dd25_e2_nonAtomic_axId_rejected`), proves
     cut-free `LNDT+` soundness and completeness (`Propositions 3.17–3.18`:
     `dnf_valid_iff_posSeq_valid`, `posLNDT_sound_and_complete`), polynomial-size generalized
     identities (`Proposition 3.20`: `posELNDT_prop320_genId`), direct constructive medial
     derivations (`Example 3.22`: `posBuf_ex322_medial_fwd`, `posBuf_ex322_medial_bwd`), and
     deep-inference context lifting (`Corollary 3.23`: `posBuf_cor323_deepInf`).
2. **Pillar 2 — Exact & Threshold Counting Formulas, Symmetry, & Polynomial `PHP_n` Proofs
   (`PNP.PositiveThresholdCountingCore`, `PNP.PositiveThresholdCountingAndPHP`):**
   - Formalizes exact counting formulas `e^p_k` (`Proposition 4.3`: `hasExact_eval_eq`) and
     threshold formulas `t^p_k` (`Corollary 4.5`: `hasThresh_eval_eq`, explicit empty-list
     `k ≠ 0` semantics `threshFn_nil_ne_zero`).
   - Proves threshold boundary/monotonicity (`Proposition 4.6 (1)–(3)`: `posBuf_prop46_1`,
     `posBuf_prop46_2`, `posBuf_prop46_2_le`, `posBuf_prop46_3`), single-element pulling
     (`Lemma 4.7`: `posBuf_lemma47_pull`), and full polynomial permutation symmetry
     (`Theorem 4.8`: `posBuf_thm48_perm`).
   - Proves threshold addition/splitting (`Lemma 5.4 (1)–(2)`), singleton equivalence (`Eq. 5.1`),
     and `PHP_n` row/column counting (`Lemmas 5.5, 5.7, 5.8`, `Propositions 5.6, 5.9`), yielding
     polynomial-size `eLNDT+` proofs of `PHP_n` both on live repository `MonoSequent` encodings
     (`posELNDT_thm52_phpMonotoneSequent`) and on the paper's `Definition 5.1` DNF sequent
     (`posELNDT_thm52_phpDef51`, `Theorem 5.2`).
3. **Pillar 3 — Positive-Negative Normal Form, Generalised Threshold Decisions, & `eLNDT+ ≤_p eLNDT`
   (`PNP.PositiveNegNormalFormCore`, `PNP.PositiveThreshDecCore`,
   `PNP.PositiveELNDTSimulationTheorem`):**
   - Formalizes the negative-normal-form system `eLNDT+_-` (`posNegELNDT_sound`), semantic
     preservation `eval_toPosNeg`, `Lemma 6.4 (1)–(4)`, the normal-form simulation
     (`Theorem 6.3`: `posNegELNDT_thm63`), and full bidirectional equivalence `A ↔ A⁻`
     (`Corollary 6.5`: `posNegBuf_cor65_equiv`, `posNegELNDT_cor65`, including the explicit `, p`
     side-formula in `P⁻, p ⊢ X ∨ Y`).
   - Formalizes depth-1 size-5 generalised threshold decisions (`Definition 6.6`: `HasThreshDec`,
     `hasThreshDec_eval_eq`, `allocThreshDec`) and `Proposition 6.8 (1)–(4)` with explicit
     `p = []`, `k ≠ 0` base case (`posBuf_prop68_nil_ne_zero`, `posBuf_prop68`).
   - Formalizes threshold substitution `·^k` with non-expansion `size_transFormK_le`, two-pass
     topological compilation `compileProofK`, intermediate system `eLNDT+_k(P)` and `Lemma 6.12`
     (`posELNDTK_lemma612`, expanding `t^{p̂_v}_k ⊢ t^{p̂_v}_k` via `Proposition 3.20`),
     `Proposition 6.13` (`posBuf_prop613`), `Lemma 6.14` (`posBuf_lemma614`), and **`Theorem 6.1`**
     (`posELNDT_thm61_from_posNeg`, `posELNDT_thm61_p_simulates_eLNDT` looping over `0 ≤ k ≤ m`
     with `m + 2` cuts).
4. **Comparative `BDK20`/`MLK` Bridge, Physical `Type 0` Witnesses, Peano-Free Four-Barrier Fence,
   & Isolated Peano Capstone (`Sections 1–3`):**
   - Bridges live Das–Delkos (2025) theorems with `BDK20ExtendedBPFregeSimulationTheorem`
     (`https://doi.org/10.4230/LIPIcs.CSL.2020.12`) and `MonotoneSequentMLKCore` (`MLK`/`MEF`).
   - Provides constructive clocked `Type 0` `BinaryMachine` realizations via
     `PNP.HeytingFPBinaryBridge`, packages the Peano-free four-barrier fence, and isolates
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to
     `dd25_peano_consistent_grand_barrier_capstone`.

## References

- Anupam Das and Avgerinos Delkos (2025), *Proof complexity of positive branching programs*,
  *Logical Methods in Computer Science* **21(1):23** (`2025-03-11`,
  `https://doi.org/10.46298/lmcs-21(1:23)2025`).
- Sam Buss, Anupam Das, and Alexander Knop (2020), *Proof Complexity of Systems of (Non-Deterministic)
  Decision Trees and Branching Programs*, *CSL 2020*, LIPIcs Vol. 152, Art. 12
  (`https://doi.org/10.4230/LIPIcs.CSL.2020.12`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.PositiveBranchingProofComplexityAtlas

/-! ## Section 1: Pillars 1–3, Flagship Headline, & `BDK20`/`MLK` Comparative Bridge -/

/-- **Pillar 1 (`dd25_pillar1_pos_bp_and_elndt_core`):**
positive branching program closure (`Proposition 3.9`), positive eNDT monotonicity
(`Proposition 3.14`), Kahn topological extension compilation (`Remarks 4.2, 6.7, 6.10`) with
stage-inversion witness, faithful `PosELNDTProof → ELNDTProof` embedding (`Example 3.15`) and
soundness, atomic identity restriction, cut-free `LNDT+` completeness (`Propositions 3.17–3.18`),
generalized identities (`Proposition 3.20`), medial equivalence (`Example 3.22`), and deep-inference
lifting (`Corollary 3.23`). -/
theorem dd25_pillar1_pos_bp_and_elndt_core :
    (type_of% @PNP.PositiveBranchingSequentCore.GraphNBP.posClosure_eq_monotoneClosure) ∧
    (type_of% @PNP.PositiveBranchingSequentCore.eval_mono_of_isPosENDT) ∧
    (type_of% @PNP.PositiveBranchingSequentCore.topoCompileNamedExtEnv_pos) ∧
    (type_of% @PNP.PositiveBranchingSequentCore.dd25_e1_stage_inversion_witness) ∧
    (type_of% @PNP.PositiveBranchingSequentCore.PosELNDTProof.size_toELNDT_le) ∧
    (type_of% @PNP.PositiveBranchingSequentCore.posELNDT_sound) ∧
    (type_of% @PNP.PositiveBranchingSequentCore.dd25_e2_nonAtomic_axId_rejected) ∧
    (type_of% @PNP.PositiveBranchingSequentCore.dnf_valid_iff_posSeq_valid) ∧
    (type_of% @PNP.PositiveBranchingSequentCore.posLNDT_sound_and_complete) ∧
    (type_of% @PNP.PositiveBranchingSequentCore.posELNDT_prop320_genId) ∧
    (type_of% @PNP.PositiveBranchingSequentCore.posBuf_ex322_medial_fwd) ∧
    (type_of% @PNP.PositiveBranchingSequentCore.posBuf_ex322_medial_bwd) ∧
    (type_of% @PNP.PositiveBranchingSequentCore.posBuf_cor323_deepInf) :=
  ⟨@PNP.PositiveBranchingSequentCore.GraphNBP.posClosure_eq_monotoneClosure,
   @PNP.PositiveBranchingSequentCore.eval_mono_of_isPosENDT,
   @PNP.PositiveBranchingSequentCore.topoCompileNamedExtEnv_pos,
   @PNP.PositiveBranchingSequentCore.dd25_e1_stage_inversion_witness,
   @PNP.PositiveBranchingSequentCore.PosELNDTProof.size_toELNDT_le,
   @PNP.PositiveBranchingSequentCore.posELNDT_sound,
   @PNP.PositiveBranchingSequentCore.dd25_e2_nonAtomic_axId_rejected,
   @PNP.PositiveBranchingSequentCore.dnf_valid_iff_posSeq_valid,
   @PNP.PositiveBranchingSequentCore.posLNDT_sound_and_complete,
   @PNP.PositiveBranchingSequentCore.posELNDT_prop320_genId,
   @PNP.PositiveBranchingSequentCore.posBuf_ex322_medial_fwd,
   @PNP.PositiveBranchingSequentCore.posBuf_ex322_medial_bwd,
   @PNP.PositiveBranchingSequentCore.posBuf_cor323_deepInf⟩

/-- **Pillar 2 (`dd25_pillar2_threshold_counting_and_php`):**
exact and threshold counting formulas (`Proposition 4.3`, `Corollary 4.5`), threshold boundary and
monotonicity derivations (`Proposition 4.6 (1)–(3)`), element pulling and polynomial permutation
symmetry (`Lemma 4.7`, `Theorem 4.8`), threshold addition/splitting (`Lemma 5.4 (1)–(2)`), singleton
equivalence (`Eq. 5.1`), `PHP_n` row/column counting (`Lemmas 5.5, 5.7, 5.8`,
`Propositions 5.6, 5.9`), and polynomial-size `eLNDT+` proofs of `PHP_n` (`Theorem 5.2`). -/
theorem dd25_pillar2_threshold_counting_and_php :
    (type_of% @PNP.PositiveThresholdCountingCore.hasExact_eval_eq) ∧
    (type_of% @PNP.PositiveThresholdCountingCore.hasThresh_eval_eq) ∧
    (type_of% @PNP.PositiveThresholdCountingCore.threshFn_nil_ne_zero) ∧
    (type_of% @PNP.PositiveThresholdCountingCore.posBuf_prop46_1) ∧
    (type_of% @PNP.PositiveThresholdCountingCore.posBuf_prop46_2) ∧
    (type_of% @PNP.PositiveThresholdCountingCore.posBuf_prop46_2_le) ∧
    (type_of% @PNP.PositiveThresholdCountingCore.posBuf_prop46_3) ∧
    (type_of% @PNP.PositiveThresholdCountingCore.posBuf_lemma47_pull) ∧
    (type_of% @PNP.PositiveThresholdCountingCore.posBuf_thm48_perm) ∧
    (type_of% @PNP.PositiveThresholdCountingAndPHP.posBuf_lemma54_1) ∧
    (type_of% @PNP.PositiveThresholdCountingAndPHP.posBuf_lemma54_2) ∧
    (type_of% @PNP.PositiveThresholdCountingAndPHP.posBuf_eq51) ∧
    (type_of% @PNP.PositiveThresholdCountingAndPHP.posBuf_lemma55) ∧
    (type_of% @PNP.PositiveThresholdCountingAndPHP.posBuf_lemma57) ∧
    (type_of% @PNP.PositiveThresholdCountingAndPHP.posBuf_lemma58) ∧
    (type_of% @PNP.PositiveThresholdCountingAndPHP.posBuf_prop56_rows) ∧
    (type_of% @PNP.PositiveThresholdCountingAndPHP.posBuf_prop59_cols) ∧
    (type_of% @PNP.PositiveThresholdCountingAndPHP.posELNDT_thm52_phpMonotoneSequent) ∧
    (type_of% @PNP.PositiveThresholdCountingAndPHP.posELNDT_thm52_phpDef51) :=
  ⟨@PNP.PositiveThresholdCountingCore.hasExact_eval_eq,
   @PNP.PositiveThresholdCountingCore.hasThresh_eval_eq,
   @PNP.PositiveThresholdCountingCore.threshFn_nil_ne_zero,
   @PNP.PositiveThresholdCountingCore.posBuf_prop46_1,
   @PNP.PositiveThresholdCountingCore.posBuf_prop46_2,
   @PNP.PositiveThresholdCountingCore.posBuf_prop46_2_le,
   @PNP.PositiveThresholdCountingCore.posBuf_prop46_3,
   @PNP.PositiveThresholdCountingCore.posBuf_lemma47_pull,
   @PNP.PositiveThresholdCountingCore.posBuf_thm48_perm,
   @PNP.PositiveThresholdCountingAndPHP.posBuf_lemma54_1,
   @PNP.PositiveThresholdCountingAndPHP.posBuf_lemma54_2,
   @PNP.PositiveThresholdCountingAndPHP.posBuf_eq51,
   @PNP.PositiveThresholdCountingAndPHP.posBuf_lemma55,
   @PNP.PositiveThresholdCountingAndPHP.posBuf_lemma57,
   @PNP.PositiveThresholdCountingAndPHP.posBuf_lemma58,
   @PNP.PositiveThresholdCountingAndPHP.posBuf_prop56_rows,
   @PNP.PositiveThresholdCountingAndPHP.posBuf_prop59_cols,
   @PNP.PositiveThresholdCountingAndPHP.posELNDT_thm52_phpMonotoneSequent,
   @PNP.PositiveThresholdCountingAndPHP.posELNDT_thm52_phpDef51⟩

/-- **Pillar 3 (`dd25_pillar3_elndt_psim_theorem`):**
positive-negative normal form `eLNDT+_-` (`Lemma 6.4 (1)–(4)`, `Theorem 6.3`, `Corollary 6.5`),
generalised threshold decisions (`Definition 6.6`, `Proposition 6.8 (1)–(4)` with explicit `p = []`,
`k ≠ 0` base case), non-expanding threshold substitution `·^k` and two-pass topological compiler
(`Definition 6.9`, `Remarks 6.7 & 6.10`), intermediate simulation `eLNDT+_k(P)` (`Lemma 6.12`),
threshold elimination (`Proposition 6.13`, `Lemma 6.14`), and the polynomial simulation
`eLNDT+ ≤_p eLNDT` over positive sequents (`Theorem 6.1`). -/
theorem dd25_pillar3_elndt_psim_theorem :
    (type_of% @PNP.PositiveNegNormalFormCore.posNegELNDT_sound) ∧
    (type_of% @PNP.PositiveNegNormalFormCore.eval_toPosNeg) ∧
    (type_of% @PNP.PositiveNegNormalFormCore.posNegBuf_lemma64_1) ∧
    (type_of% @PNP.PositiveNegNormalFormCore.posNegBuf_lemma64_2) ∧
    (type_of% @PNP.PositiveNegNormalFormCore.posNegBuf_lemma64_3) ∧
    (type_of% @PNP.PositiveNegNormalFormCore.posNegBuf_lemma64_4) ∧
    (type_of% @PNP.PositiveNegNormalFormCore.posNegELNDT_thm63) ∧
    (type_of% @PNP.PositiveNegNormalFormCore.posNegBuf_cor65_equiv) ∧
    (type_of% @PNP.PositiveNegNormalFormCore.posNegELNDT_cor65) ∧
    (type_of% @PNP.PositiveThreshDecCore.hasThreshDec_eval_eq) ∧
    (type_of% @PNP.PositiveThreshDecCore.allocThreshDec) ∧
    (type_of% @PNP.PositiveThreshDecCore.posBuf_prop68_nil_ne_zero) ∧
    (type_of% @PNP.PositiveThreshDecCore.posBuf_prop68) ∧
    (type_of% @PNP.PositiveELNDTSimulationTheorem.size_transFormK_le) ∧
    (type_of% @PNP.PositiveELNDTSimulationTheorem.transFormK_eq_self_of_posFree) ∧
    (type_of% @PNP.PositiveELNDTSimulationTheorem.compileProofK) ∧
    (type_of% @PNP.PositiveELNDTSimulationTheorem.posELNDTK_lemma612) ∧
    (type_of% @PNP.PositiveELNDTSimulationTheorem.posBuf_prop613) ∧
    (type_of% @PNP.PositiveELNDTSimulationTheorem.posBuf_lemma614) ∧
    (type_of% @PNP.PositiveELNDTSimulationTheorem.posELNDT_thm61_from_posNeg) ∧
    (type_of% @PNP.PositiveELNDTSimulationTheorem.posELNDT_thm61_p_simulates_eLNDT) :=
  ⟨@PNP.PositiveNegNormalFormCore.posNegELNDT_sound,
   @PNP.PositiveNegNormalFormCore.eval_toPosNeg,
   @PNP.PositiveNegNormalFormCore.posNegBuf_lemma64_1,
   @PNP.PositiveNegNormalFormCore.posNegBuf_lemma64_2,
   @PNP.PositiveNegNormalFormCore.posNegBuf_lemma64_3,
   @PNP.PositiveNegNormalFormCore.posNegBuf_lemma64_4,
   @PNP.PositiveNegNormalFormCore.posNegELNDT_thm63,
   @PNP.PositiveNegNormalFormCore.posNegBuf_cor65_equiv,
   @PNP.PositiveNegNormalFormCore.posNegELNDT_cor65,
   @PNP.PositiveThreshDecCore.hasThreshDec_eval_eq,
   @PNP.PositiveThreshDecCore.allocThreshDec,
   @PNP.PositiveThreshDecCore.posBuf_prop68_nil_ne_zero,
   @PNP.PositiveThreshDecCore.posBuf_prop68,
   @PNP.PositiveELNDTSimulationTheorem.size_transFormK_le,
   @PNP.PositiveELNDTSimulationTheorem.transFormK_eq_self_of_posFree,
   @PNP.PositiveELNDTSimulationTheorem.compileProofK,
   @PNP.PositiveELNDTSimulationTheorem.posELNDTK_lemma612,
   @PNP.PositiveELNDTSimulationTheorem.posBuf_prop613,
   @PNP.PositiveELNDTSimulationTheorem.posBuf_lemma614,
   @PNP.PositiveELNDTSimulationTheorem.posELNDT_thm61_from_posNeg,
   @PNP.PositiveELNDTSimulationTheorem.posELNDT_thm61_p_simulates_eLNDT⟩

/-- **Flagship Das–Delkos (2025) Headline Theorem (`dd25_flagship_posbp_headline`):**
flat projection combining positive branching program closure (`Proposition 3.9`), `LNDT+`
soundness/completeness (`Proposition 3.18`), generalized identities and deep inference
(`Proposition 3.20`, `Corollary 3.23`), threshold permutation symmetry (`Theorem 4.8`),
polynomial-size `eLNDT+` proofs of `PHP_n` (`Theorem 5.2` on both `MonoSequent` and `Def. 5.1`),
normal-form simulation (`Theorem 6.3`, `Corollary 6.5`), and the flagship polynomial simulation
`eLNDT+ ≤_p eLNDT` over positive sequents (`Theorem 6.1`). -/
theorem dd25_flagship_posbp_headline :
    (type_of% @PNP.PositiveBranchingSequentCore.GraphNBP.posClosure_eq_monotoneClosure) ∧
    (type_of% @PNP.PositiveBranchingSequentCore.posLNDT_sound_and_complete) ∧
    (type_of% @PNP.PositiveBranchingSequentCore.posELNDT_prop320_genId) ∧
    (type_of% @PNP.PositiveBranchingSequentCore.posBuf_cor323_deepInf) ∧
    (type_of% @PNP.PositiveThresholdCountingCore.posBuf_thm48_perm) ∧
    (type_of% @PNP.PositiveThresholdCountingAndPHP.posELNDT_thm52_phpMonotoneSequent) ∧
    (type_of% @PNP.PositiveThresholdCountingAndPHP.posELNDT_thm52_phpDef51) ∧
    (type_of% @PNP.PositiveNegNormalFormCore.posNegELNDT_thm63) ∧
    (type_of% @PNP.PositiveNegNormalFormCore.posNegELNDT_cor65) ∧
    (type_of% @PNP.PositiveELNDTSimulationTheorem.posELNDT_thm61_p_simulates_eLNDT) :=
  ⟨@PNP.PositiveBranchingSequentCore.GraphNBP.posClosure_eq_monotoneClosure,
   @PNP.PositiveBranchingSequentCore.posLNDT_sound_and_complete,
   @PNP.PositiveBranchingSequentCore.posELNDT_prop320_genId,
   @PNP.PositiveBranchingSequentCore.posBuf_cor323_deepInf,
   @PNP.PositiveThresholdCountingCore.posBuf_thm48_perm,
   @PNP.PositiveThresholdCountingAndPHP.posELNDT_thm52_phpMonotoneSequent,
   @PNP.PositiveThresholdCountingAndPHP.posELNDT_thm52_phpDef51,
   @PNP.PositiveNegNormalFormCore.posNegELNDT_thm63,
   @PNP.PositiveNegNormalFormCore.posNegELNDT_cor65,
   @PNP.PositiveELNDTSimulationTheorem.posELNDT_thm61_p_simulates_eLNDT⟩

/-- **Das–Delkos (2025) vs. `BDK20` & `MLK`/`MEF` Comparative Proof-Complexity Bridge
(`dd25_vs_bdk20_mlk_comparative_bridge`):**
simultaneously exhibits:
1. Das–Delkos (2025) `eLNDT+` soundness, polynomial `PHP_n` proofs (`Theorem 5.2`), and the
   positive-sequent polynomial simulation `eLNDT+ ≤_p eLNDT` (`Theorem 6.1`),
2. `BDK20ExtendedBPFregeSimulationTheorem` polynomial simulations `eLNDT ≤_p LK`/`dagFrege` and
   quasi-polynomial reverse simulations `LK`/`dagFrege ≤_qp eLNDT`, and
3. `MonotoneSequentMLKCore` monotone and classical sequent soundness (`MLK`, `LK`, `MEF`, `EF`). -/
theorem dd25_vs_bdk20_mlk_comparative_bridge :
    (type_of% @PNP.PositiveBranchingSequentCore.posELNDT_sound) ∧
    (type_of% @PNP.PositiveThresholdCountingAndPHP.posELNDT_thm52_phpMonotoneSequent) ∧
    (type_of% @PNP.PositiveELNDTSimulationTheorem.posELNDT_thm61_p_simulates_eLNDT) ∧
    (type_of% @PNP.BDK20ExtendedBPFregeSimulation.eLNDT_p_simulates_lk) ∧
    (type_of% @PNP.BDK20ExtendedBPFregeSimulation.eLNDT_p_simulates_dagFrege) ∧
    (type_of% @PNP.BDK20ExtendedBPFregeSimulation.lk_qp_simulates_eLNDT) ∧
    (type_of% @PNP.BDK20ExtendedBPFregeSimulation.dagFrege_qp_simulates_eLNDT) ∧
    (type_of% @PNP.BDK20ExtendedBPFregeSimulation.bdk20_extended_bp_frege_synthesis) ∧
    (type_of% @PNP.MonotoneSequentMLK.mlk_sound) ∧
    (type_of% @PNP.MonotoneSequentMLK.lk_sound) ∧
    (type_of% @PNP.MonotoneSequentMLK.mef_sound) ∧
    (type_of% @PNP.MonotoneSequentMLK.efSeq_sound) :=
  ⟨@PNP.PositiveBranchingSequentCore.posELNDT_sound,
   @PNP.PositiveThresholdCountingAndPHP.posELNDT_thm52_phpMonotoneSequent,
   @PNP.PositiveELNDTSimulationTheorem.posELNDT_thm61_p_simulates_eLNDT,
   @PNP.BDK20ExtendedBPFregeSimulation.eLNDT_p_simulates_lk,
   @PNP.BDK20ExtendedBPFregeSimulation.eLNDT_p_simulates_dagFrege,
   @PNP.BDK20ExtendedBPFregeSimulation.lk_qp_simulates_eLNDT,
   @PNP.BDK20ExtendedBPFregeSimulation.dagFrege_qp_simulates_eLNDT,
   @PNP.BDK20ExtendedBPFregeSimulation.bdk20_extended_bp_frege_synthesis,
   @PNP.MonotoneSequentMLK.mlk_sound,
   @PNP.MonotoneSequentMLK.lk_sound,
   @PNP.MonotoneSequentMLK.mef_sound,
   @PNP.MonotoneSequentMLK.efSeq_sound⟩

/-! ## Section 2: Physical `Type 0` Witnesses, Four-Barrier Fence, & Master Atlas Package -/

/-- Helper converting a `BMPolyTimeFn` Boolean indicator into a `BMDecidableInP` witness. -/
private theorem dd25_bmPolyTimeBool_to_bmDecidableInP
    {L : PNP.HeytingRefutationLattice.Word → Bool}
    (h : PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun x => [L x])) :
    PNP.HeytingFPBinaryBridge.BMDecidableInP L := by
  rcases h with ⟨w⟩
  refine ⟨⟨w.prog, w.coeff, w.deg, fun x => ?_⟩⟩
  have hspec := w.spec x
  dsimp only [PNP.HeytingFPBinaryBridge.evalTransducer,
    PNP.HeytingFPBinaryBridge.haltWordOutput, PNP.HeytingFPBinaryBridge.isHaltConfig] at hspec
  dsimp only [PNP.BinaryMachine.evaluate, PNP.BinaryMachine.haltOutput]
  cases hl : PNP.BinaryMachine.lookup w.prog
      (PNP.BinaryMachine.boundedRun w.prog (w.coeff * (x.length + 1) ^ w.deg)
        (PNP.BinaryMachine.initial x)).1.1
      (PNP.BinaryMachine.boundedRun w.prog (w.coeff * (x.length + 1) ^ w.deg)
        (PNP.BinaryMachine.initial x)).1.2.2.1 with
  | none => simp [hl] at hspec
  | some ins =>
      simp only [hl] at hspec
      by_cases h0 : ins.2 = 0
      · simp only [h0, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hspec
        dsimp only [PNP.HeytingFPBinaryBridge.tapeWord] at hspec
        cases hhd : (PNP.BinaryMachine.boundedRun w.prog (w.coeff * (x.length + 1) ^ w.deg)
            (PNP.BinaryMachine.initial x)).1.2.2.1 with
        | none => simp [hhd, PNP.HeytingFPBinaryBridge.readTapePrefix] at hspec
        | some b =>
            simp only [hhd, PNP.HeytingFPBinaryBridge.readTapePrefix, List.cons.injEq] at hspec
            simp [h0, hspec.1]
      · simp [h0] at hspec

/-- Canonical `Type 0` identity-sequent pair language on self-delimiting binary words: accepts
well-formed pairs `pairWord x y` representing syntactic identity sequents `x ⊢ x` (`x = y`). -/
def dd25IdentityPairLang (u : PNP.HeytingRefutationLattice.Word) : Bool :=
  PNP.HeytingRefutationLattice.isPairWord u &&
    (PNP.HeytingRefutationLattice.fstWord u == PNP.HeytingRefutationLattice.sndWord u)

/-- Canonical `Type 0` symmetrizing transducer on `Word`: swaps paired sequent sides and maps
unpaired words into canonical identity pairs (`dd25IdentityPairLang` fixed points). -/
def dd25SymmetrizePair (u : PNP.HeytingRefutationLattice.Word) :
    PNP.HeytingRefutationLattice.Word :=
  if PNP.HeytingRefutationLattice.isPairWord u then
    PNP.HeytingRefutationLattice.pairWord
      (PNP.HeytingRefutationLattice.sndWord u)
      (PNP.HeytingRefutationLattice.fstWord u)
  else
    PNP.HeytingRefutationLattice.pairWord u u

/-- **Physical `Type 0` `BinaryMachine` Realizations (`dd25_type0_binaryMachine_witnesses`):**
constructive polynomial-time `BinaryMachine` decider (`BMDecidableInP dd25IdentityPairLang`) and
transducer (`BMPolyTimeFn dd25SymmetrizePair`) via `PNP.HeytingFPBinaryBridge`, preserving
identity-pair symmetry without `OracleRAM` or classical choice axioms. -/
theorem dd25_type0_binaryMachine_witnesses :
    PNP.HeytingFPBinaryBridge.BMDecidableInP dd25IdentityPairLang ∧
    PNP.HeytingFPBinaryBridge.BMPolyTimeFn dd25SymmetrizePair ∧
    (∀ u : PNP.HeytingRefutationLattice.Word,
      dd25IdentityPairLang u = true → dd25SymmetrizePair u = u) ∧
    (∀ u : PNP.HeytingRefutationLattice.Word,
      PNP.HeytingRefutationLattice.isPairWord u = false →
      dd25IdentityPairLang (dd25SymmetrizePair u) = true) := by
  have hdec_fn : PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun u => [dd25IdentityPairLang u]) := by
    refine (PNP.HeytingFPBinaryBridge.bmPolyTimeFn_iteBool
      PNP.HeytingFPBinaryBridge.bmPolyTimeFn_isPairWord
      (PNP.HeytingFPBinaryBridge.bmPolyTimeFn_eq
        PNP.HeytingFPBinaryBridge.bmPolyTimeFn_fst
        PNP.HeytingFPBinaryBridge.bmPolyTimeFn_snd)
      (PNP.HeytingFPBinaryBridge.bmPolyTimeFn_const [false])).of_eq fun u => ?_
    dsimp only [dd25IdentityPairLang]
    cases PNP.HeytingRefutationLattice.isPairWord u <;> rfl
  have hsym_fn : PNP.HeytingFPBinaryBridge.BMPolyTimeFn dd25SymmetrizePair :=
    PNP.HeytingFPBinaryBridge.bmPolyTimeFn_iteBool
      PNP.HeytingFPBinaryBridge.bmPolyTimeFn_isPairWord
      (PNP.HeytingFPBinaryBridge.bmPolyTimeFn_pair
        PNP.HeytingFPBinaryBridge.bmPolyTimeFn_snd
        PNP.HeytingFPBinaryBridge.bmPolyTimeFn_fst)
      (PNP.HeytingFPBinaryBridge.bmPolyTimeFn_pair
        PNP.HeytingFPBinaryBridge.bmPolyTimeFn_id
        PNP.HeytingFPBinaryBridge.bmPolyTimeFn_id)
  refine ⟨dd25_bmPolyTimeBool_to_bmDecidableInP hdec_fn, hsym_fn, ?_, ?_⟩
  · intro u hu
    dsimp only [dd25IdentityPairLang] at hu
    rw [Bool.and_eq_true, beq_iff_eq] at hu
    have hpair : PNP.HeytingRefutationLattice.pairWord (PNP.HeytingRefutationLattice.fstWord u)
        (PNP.HeytingRefutationLattice.sndWord u) = u := by
      simpa [PNP.HeytingRefutationLattice.isPairWord, beq_iff_eq] using hu.1
    rw [← hu.2] at hpair
    dsimp only [dd25SymmetrizePair]
    simp only [hu.1, ↓reduceIte, ← hu.2, hpair]
  · intro u hu
    simp only [dd25SymmetrizePair, dd25IdentityPairLang, hu, Bool.false_eq_true, ↓reduceIte,
      PNP.HeytingRefutationLattice.isPairWord_pairWord,
      PNP.HeytingRefutationLattice.fstWord_pairWord,
      PNP.HeytingRefutationLattice.sndWord_pairWord, beq_self_eq_true, Bool.and_self]

/-- **Peano-Free Four-Barrier Fence (`dd25_four_barriers_peano_free`):**
couples the relativization and algebrization barriers, Razborov–Rudich natural proofs barrier,
Pich `VTC⁰`/`VNC¹` bounded-arithmetic unprovability and unconditional witnessing contrast, and
choice-free constructive separations with zero Peano consistency assumptions. -/
theorem dd25_four_barriers_peano_free :
    (type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis) ∧
    (type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np) ∧
    (type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast) ∧
    (type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free) :=
  ⟨@PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant,
   @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast,
   @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩

/-- Master **Das–Delkos (2025) Positive Branching Program Proof Complexity Atlas** package uniting
Pillars 1–3, the flat headline projection, the `BDK20`/`MLK` comparative bridge, constructive
`Type 0` `BinaryMachine` realizations, and the Peano-free four-barrier fence. -/
structure DD25PositiveBranchingAtlasPackage : Prop where
  -- Pillar 1: positive branching program closure, `eLNDT+` core, completeness, `Prop 3.20`, `Cor 3.23`.
  pillar1PosBpAndElndtCore : type_of% @dd25_pillar1_pos_bp_and_elndt_core
  -- Pillar 2: exact/threshold counting (`§4`), permutation symmetry (`Thm 4.8`), and `PHP_n` (`Thm 5.2`).
  pillar2ThresholdCountingAndPhp : type_of% @dd25_pillar2_threshold_counting_and_php
  -- Pillar 3: `eLNDT+_-` (`§6.2`), threshold decisions (`§6.3`), and `eLNDT+ ≤_p eLNDT` (`Thm 6.1`).
  pillar3ElndtPsimTheorem : type_of% @dd25_pillar3_elndt_psim_theorem
  -- Flat flagship projection of the paper's main theorems.
  headline : type_of% @dd25_flagship_posbp_headline
  -- Side-by-side bridge with `BDK20` (`eLNDT` vs `LK`/`dagFrege`) and `MLK`/`MEF`.
  bdk20MlkBridge : type_of% @dd25_vs_bdk20_mlk_comparative_bridge
  -- Physical `Type 0` `BinaryMachine` decider and symmetrizing transducer.
  type0BinaryMachineWitnesses : type_of% @dd25_type0_binaryMachine_witnesses
  -- Peano-free four-barrier fence (relativization, algebrization, natural proofs, `VTC⁰`/`VNC¹`).
  fourBarriersPeanoFree : type_of% @dd25_four_barriers_peano_free

/-- **Peano-Free Master Atlas (`dd25_peano_free_master_atlas`):**
constructive witness of `DD25PositiveBranchingAtlasPackage` over standard Lean foundations with
zero Peano consistency assumptions. -/
theorem dd25_peano_free_master_atlas : DD25PositiveBranchingAtlasPackage where
  pillar1PosBpAndElndtCore := dd25_pillar1_pos_bp_and_elndt_core
  pillar2ThresholdCountingAndPhp := dd25_pillar2_threshold_counting_and_php
  pillar3ElndtPsimTheorem := dd25_pillar3_elndt_psim_theorem
  headline := dd25_flagship_posbp_headline
  bdk20MlkBridge := dd25_vs_bdk20_mlk_comparative_bridge
  type0BinaryMachineWitnesses := dd25_type0_binaryMachine_witnesses
  fourBarriersPeanoFree := dd25_four_barriers_peano_free

/-! ## Section 3: Concrete `decide` Boundary Witnesses & Isolated Peano Grand Capstone -/

/-- Concrete `decide` boundary witnesses exercising exact/threshold counting semantics
(including the `p = []`, `k ≠ 0` edge cases `k = 1` and `k = -1`), positive-negative syntax
predicates, and stage-inversion acyclicity detection. -/
theorem dd25_concrete_decide_witnesses :
    (PNP.PositiveThresholdCountingCore.threshFn ([] : List (Fin 2)) 0 (fun _ => false) = true) ∧
    (PNP.PositiveThresholdCountingCore.threshFn ([] : List (Fin 2)) 1 (fun _ => true) = false) ∧
    (PNP.PositiveThresholdCountingCore.threshFn ([] : List (Fin 2)) (-1) (fun _ => true) = false) ∧
    (PNP.PositiveThresholdCountingCore.threshFn
      ([⟨0, by omega⟩, ⟨1, by omega⟩] : List (Fin 2)) 1 (fun i => i.1 == 0) = true) ∧
    (PNP.PositiveThresholdCountingCore.threshFn
      ([⟨0, by omega⟩, ⟨1, by omega⟩] : List (Fin 2)) 2 (fun i => i.1 == 0) = false) ∧
    (PNP.PositiveThresholdCountingCore.exactFn
      ([⟨0, by omega⟩, ⟨1, by omega⟩] : List (Fin 2)) 1 (fun i => i.1 == 0) = true) ∧
    (PNP.PositiveThresholdCountingCore.exactFn
      ([⟨0, by omega⟩, ⟨1, by omega⟩] : List (Fin 2)) 2 (fun i => i.1 == 0) = false) ∧
    (PNP.PositiveBranchingSequentCore.isPosENDT
      (PNP.PositiveBranchingSequentCore.pdecForm (.const false) (⟨0, by omega⟩ : Fin 2)
        (.atom (PNP.PositiveBranchingSequentCore.posLit ⟨1, by omega⟩))) = true) ∧
    (PNP.PositiveBranchingSequentCore.isPosNegENDT
      (PNP.PositiveBranchingSequentCore.pdecLitForm (.const false)
        (PNP.PositiveBranchingSequentCore.negVarLit (⟨0, by omega⟩ : Fin 2))
        (.const true)) = true) ∧
    (PNP.BDK20ExtendedBPCore.acyclicENDTDefs
      [PNP.BDK20ExtendedBPCore.ENDTForm.or (.ext 1)
          (.atom (PNP.PositiveBranchingSequentCore.posLit (⟨1, by omega⟩ : Fin 2))),
        PNP.PositiveBranchingSequentCore.pdecForm (.const false) (⟨0, by omega⟩ : Fin 2)
          (.atom (PNP.PositiveBranchingSequentCore.posLit ⟨0, by omega⟩))] = false) := by
  decide

/-- **Isolated Peano-Consistent Grand Barrier Capstone
(`dd25_peano_consistent_grand_barrier_capstone`):**
the *sole* theorem across the Das–Delkos (2025) seven-module suite assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing the Peano-free master atlas
with the repository's four-barrier and escape-route synthesis
(`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`). -/
theorem dd25_peano_consistent_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% @dd25_peano_free_master_atlas) ∧
    (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨@dd25_peano_free_master_atlas,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.PositiveBranchingProofComplexityAtlas
