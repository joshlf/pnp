/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.RecursiveMarkovChainLFPCore
import PNP.OneExitRMCQualitativeAndSqrtSumCore
import PNP.MonotonePolynomialNewtonConvergenceCore
import PNP.GR62CFGLeastFixedPointCore
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Master Atlas: Recursive Markov Chains, SCFGs & Monotone-Polynomial Newton Analysis

This zero-direct-Mathlib synthesis module integrates our three Recursive Markov Chain (RMC),
Stochastic Context-Free Grammar (SCFG), and monotone-polynomial Newton analysis formalizations:

1. `PNP.RecursiveMarkovChainLFPCore` (monotone polynomial systems `MonoPolySys n` over
   `ℝ_{\ge 0}^n`, Kleene monotone convergence `tendsto_kleeneIter_lfpSys`, least fixed point
   existence and minimality `evalSys_lfpSys` / `subStochastic_lfp_exists_inUnitBox`, exact
   symbolic Jacobian and multivariate Taylor sandwich `evalSys_taylor_lower` /
   `evalSys_taylor_upper`, exact quadratic Taylor identity `evalSys_quad_identity`, multi-exit
   and 1-exit RMC compilation `isSubStochastic_generalRMCToPolySys_oneExit` /
   `oneExitRMCToPolySys_spec`, bidirectional SCFG–1-exit RMC least-fixed-point preservation
   `scfgTermProb_eq_lfpSys` / `oneExitRMCToSCFG_preserves_lfp`, live Ginsburg–Rice CFG support
   equivalence `scfg_lfp_pos_iff_support_nonempty`, stochastic irrational SCFG witness
   `q* = 1 - √2 / 2` (`irrational_scfg_lfp_eq` / `irrational_scfg_lfp_irrational`), and the
   doubly-exponentially small termination probability family `q_k = 2^{-2^{k-1}}` with concrete
   `q_8 = 2^{-128}` (`ey09_doubly_exp_lfp_exact` / `ey09_q8_eq_two_pow_neg_128`)),
2. `PNP.OneExitRMCQualitativeAndSqrtSumCore` (strict upper Taylor convexity gap for nonlinear
   polynomials `evalPoly_strict_taylor_upper`, multivariate qualitative termination trichotomy
   via Jacobian linear witnesses `qualitative_subcritical_lfp_eq_one`,
   `qualitative_critical_irreducible_lfp_eq_one`, `qualitative_supercritical_lfp_lt_one`,
   single-variable dichotomy `oneVar_stochastic_qualitative_dichotomy`, necessity of nonlinear
   branching `linear_loop_counterexample`, sound computable rational LP certificates
   `rationalSubcriticalCert_sound` / `rationalSupercriticalCert_sound`, and exact
   polynomial-size `SqrtSum`-hardness reduction `ey09_sqrtSum_reduces_to_oneExitRMC_threshold`
   with verified witness `sqrtSumWitness23_verified`),
3. `PNP.MonotonePolynomialNewtonConvergenceCore` (nonnegative M-matrix inverses via constructive
   Neumann series `mmatrix_inv_exists_of_contractive`, monotone inverse comparison
   `mmatrix_inv_le_of_le`, explicit `2 × 2` M-matrix inverse `isMMatrixInv_inv2x2`, global
   monotone Newton step invariants `ekl10_newton_step_invariants`, Kleene domination and global
   convergence `ekl10_newton_dominates_kleene_and_converges`, canonical contractive trajectory
   existence `contractive_has_newton_trajectory`, decomposed block-triangular SCC Newton
   equivalence `ekl10_decomposed_lfp_eq_global_lfp`, general quadratic convergence
   `kle07_quadratic_step_bound` / `kle07_quadratic_doubly_exp_decay`, bit-precision iteration
   bound `esy12_bit_precision_iterations`, exact rational Newton convergence `< 10^{-30}` in 6
   steps on irrational SCFG `q* = 1 - √2 / 2` (`irrational_scfg_newton_lt_10_neg_30_in_6_steps`),
   exact singular critical linear rate `2^{-k}` (`kle07_singular_linear_rate_exact`),
   impossibility of quadratic rate on singular systems (`kle07_singular_not_quadratic`), slow
   Kleene lower bound `1 / (k + 1)` and exponential Newton-vs-Kleene separation
   (`kleene_critical_slow_lower_bound` / `newton_exponentially_beats_kleene_critical`), and 2D
   coupled M-matrix Newton convergence `< 10^{-20}` in 7 steps
   (`coupled2D_mmatrix_newton_lt_10_neg_20_in_7_steps`)),

with the live Ginsburg–Rice algebraic CFG least-fixed-point anchor
(`PNP.GR62CFGLeastFixedPointCore`) and all four Peano-free classical `P` vs. `NP` complexity
barriers, culminating in a single strictly isolated
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` grand capstone.

## Scope, External Deductions & Primary Literature

- **External prior-art deductions:** Strictly deducts and credits upstream-closed
  `facebookresearch/atlas-lean` modules `BinaryGrammarTermination.lean`,
  `ProbabilisticTermination.lean`, and `MultitypeGaltonWatson.lean`, `TauCetiProject/TauCeti`
  `GaltonWatson/Extinction.lean`, `google-deepmind/formal-papers` `PosSLP.lean` /
  `BSSPosSLP.lean`, and live `PNP.GR62CFGLeastFixedPointCore` (`gr62_cfl_iff_lfp_poly_system`).
- **Primary peer-reviewed literature (verified DOIs):**
  - K. Etessami and M. Yannakakis, *Recursive Markov Chains, Stochastic Grammars, and Monotone
    Systems of Nonlinear Equations*, *Journal of the ACM* **56**(1):1–66 (2009),
    `doi:10.1145/1462153.1462154`.
  - S. Kiefer, M. Luttenberger, and J. Esparza, *On the Convergence of Newton's Method for
    Monotone Systems of Polynomial Equations*, *STOC '07*, pp. 217–226 (2007),
    `doi:10.1145/1250790.1250822`.
  - J. Esparza, S. Kiefer, and M. Luttenberger, *Newtonian Program Analysis*, *Journal of the
    ACM* **57**(6):1–47 (2010), `doi:10.1145/1857914.1857917`.
  - K. Etessami, A. Stewart, and M. Yannakakis, *Polynomial Time Algorithms for Branching
    Markov Decision Processes and Probabilistic Min(Max) Polynomial Bellman Equations*,
    *STOC '12*, pp. 579–588 (2012), `doi:10.1145/2213977.2214030`.
  - J. Esparza, A. Kučera, and R. Mayr, *Model Checking Probabilistic Pushdown Automata*,
    *Logical Methods in Computer Science* **2**(1:2) (2006), `doi:10.2168/LMCS-2(1:2)2006`.
-/

set_option autoImplicit false

namespace PNP.RecursiveMarkovChainsAndNewtonAtlas

open PNP.RecursiveMarkovChainLFPCore
open PNP.OneExitRMCQualitativeAndSqrtSumCore
open PNP.MonotonePolynomialNewtonConvergenceCore

/-! ## Section 1: RMC, SCFG & Monotone Polynomial LFP Core Atlas (Peano-Free) -/

/-- **RMC, SCFG & Least-Fixed-Point Core Atlas (Peano-Free):**
packages Kleene monotone convergence, least-fixed-point existence on `[0, 1]^n`, exact symbolic
Jacobian Taylor bounds and quadratic decomposition, multi-exit and 1-exit RMC compilation,
SCFG↔1-exit RMC LFP preservation, the irrational SCFG witness `q* = 1 - √2 / 2`, and the
`EY '09` doubly-exponentially small termination probability family `q_k = 2^{-2^{k-1}}` with
concrete `q_8 = 2^{-128}`. -/
theorem rmc_scfg_lfp_core_atlas :
    (type_of% @tendsto_kleeneIter_lfpSys) ∧
    (type_of% @evalSys_lfpSys) ∧
    (type_of% @subStochastic_lfp_exists_inUnitBox) ∧
    (type_of% @evalSys_taylor_lower) ∧
    (type_of% @evalSys_taylor_upper) ∧
    (type_of% @evalSys_quad_identity) ∧
    (type_of% @isQuadraticSys_generalRMCToPolySys) ∧
    (type_of% @isSubStochastic_generalRMCToPolySys_oneExit) ∧
    (type_of% @oneExitRMCToPolySys_spec) ∧
    (type_of% @scfgTermProb_eq_lfpSys) ∧
    (type_of% @oneExitRMCToSCFG_preserves_lfp) ∧
    (type_of% @irrationalSCFG_isStochastic) ∧
    (type_of% @irrational_scfg_lfp_eq) ∧
    (type_of% @irrational_scfg_lfp_irrational) ∧
    (type_of% @ey09_doubly_exp_lfp_exact) ∧
    (type_of% @ey09_q8_eq_two_pow_neg_128) :=
  ⟨@tendsto_kleeneIter_lfpSys,
   @evalSys_lfpSys,
   @subStochastic_lfp_exists_inUnitBox,
   @evalSys_taylor_lower,
   @evalSys_taylor_upper,
   @evalSys_quad_identity,
   @isQuadraticSys_generalRMCToPolySys,
   @isSubStochastic_generalRMCToPolySys_oneExit,
   @oneExitRMCToPolySys_spec,
   @scfgTermProb_eq_lfpSys,
   @oneExitRMCToSCFG_preserves_lfp,
   irrationalSCFG_isStochastic,
   irrational_scfg_lfp_eq,
   irrational_scfg_lfp_irrational,
   @ey09_doubly_exp_lfp_exact,
   ey09_q8_eq_two_pow_neg_128⟩

/-! ## Section 2: 1-Exit RMC Qualitative Decidability & `SqrtSum`-Hardness Atlas (Peano-Free) -/

/-- **1-Exit RMC Qualitative Termination & `SqrtSum`-Hardness Atlas (Peano-Free):**
packages strict nonlinear convexity, multivariate subcritical/critical/supercritical qualitative
termination theorems, single-variable dichotomy, linear-loop counterexample, sound computable
rational LP certificates, and the exact polynomial-size `SqrtSum`-hardness reduction with its
verified concrete instance. -/
theorem one_exit_rmc_qualitative_and_sqrtsum_atlas :
    (type_of% @evalPoly_strict_taylor_upper) ∧
    (type_of% @qualitative_subcritical_lfp_eq_one) ∧
    (type_of% @qualitative_critical_irreducible_lfp_eq_one) ∧
    (type_of% @qualitative_supercritical_lfp_lt_one) ∧
    (type_of% @oneVar_stochastic_qualitative_dichotomy) ∧
    (type_of% @linear_loop_counterexample) ∧
    (type_of% @rationalSubcriticalCert_sound) ∧
    (type_of% @rationalSupercriticalCert_sound) ∧
    (type_of% @sqrtSumSCFG_spec) ∧
    (type_of% @sqrtSumSCFG_lfp_root) ∧
    (type_of% @ey09_sqrtSum_reduces_to_oneExitRMC_threshold) ∧
    (type_of% @sqrtSumWitness23_verified) :=
  ⟨@evalPoly_strict_taylor_upper,
   @qualitative_subcritical_lfp_eq_one,
   @qualitative_critical_irreducible_lfp_eq_one,
   @qualitative_supercritical_lfp_lt_one,
   @oneVar_stochastic_qualitative_dichotomy,
   linear_loop_counterexample,
   @rationalSubcriticalCert_sound,
   @rationalSupercriticalCert_sound,
   @sqrtSumSCFG_spec,
   @sqrtSumSCFG_lfp_root,
   @ey09_sqrtSum_reduces_to_oneExitRMC_threshold,
   sqrtSumWitness23_verified⟩

/-! ## Section 3: Monotone-Polynomial Newton Convergence & Decomposed SCC Atlas (Peano-Free) -/

/-- **Monotone-Polynomial Newton Convergence Atlas (Peano-Free):**
packages constructive Neumann-series M-matrix inverses, monotone inverse comparison, `EKL '10`
step invariants, Kleene domination and global convergence, decomposed block-triangular SCC
equivalence, `KLE '07` quadratic convergence and `ESY '12` bit-precision bounds, exact rational
Newton convergence `< 10^{-30}` in 6 steps on `q* = 1 - √2 / 2`, exact singular critical linear
rate `2^{-k}` vs. Kleene `1 / (k + 1)` exponential separation, and 2D coupled M-matrix Newton
convergence `< 10^{-20}` in 7 steps. -/
theorem monotone_polynomial_newton_convergence_atlas :
    (type_of% @mmatrix_inv_le_of_le) ∧
    (type_of% @mmatrix_inv_exists_of_contractive) ∧
    (type_of% @isMMatrixInv_inv2x2) ∧
    (type_of% @ekl10_newton_step_invariants) ∧
    (type_of% @ekl10_newton_dominates_kleene_and_converges) ∧
    (type_of% @contractive_has_newton_trajectory) ∧
    (type_of% @ekl10_decomposed_lfp_eq_global_lfp) ∧
    (type_of% @kle07_quadratic_step_bound) ∧
    (type_of% @kle07_quadratic_doubly_exp_decay) ∧
    (type_of% @esy12_bit_precision_iterations) ∧
    (type_of% @irrSCFGNewtonQ_checkpoints) ∧
    (type_of% @irrational_scfg_newton_lt_10_neg_30_in_6_steps) ∧
    (type_of% @kle07_singular_linear_rate_exact) ∧
    (type_of% @kle07_singular_not_quadratic) ∧
    (type_of% @kleene_critical_slow_lower_bound) ∧
    (type_of% @newton_exponentially_beats_kleene_critical) ∧
    (type_of% @coupled2D_mmatrix_newton_lt_10_neg_20_in_7_steps) :=
  ⟨@mmatrix_inv_le_of_le,
   @mmatrix_inv_exists_of_contractive,
   @isMMatrixInv_inv2x2,
   @ekl10_newton_step_invariants,
   @ekl10_newton_dominates_kleene_and_converges,
   @contractive_has_newton_trajectory,
   @ekl10_decomposed_lfp_eq_global_lfp,
   @kle07_quadratic_step_bound,
   @kle07_quadratic_doubly_exp_decay,
   @esy12_bit_precision_iterations,
   irrSCFGNewtonQ_checkpoints,
   irrational_scfg_newton_lt_10_neg_30_in_6_steps,
   kle07_singular_linear_rate_exact,
   @kle07_singular_not_quadratic,
   kleene_critical_slow_lower_bound,
   @newton_exponentially_beats_kleene_critical,
   coupled2D_mmatrix_newton_lt_10_neg_20_in_7_steps⟩

/-! ## Section 4: Live Ginsburg–Rice CFG Bridge & Classical Barrier Fence (Peano-Free) -/

/-- **Live Ginsburg–Rice Algebraic CFG Bridge (Peano-Free):**
links our quantitative SCFG support theorem (`scfg_lfp_pos_iff_support_nonempty` and
`scfg_kleene_pos_iff_support_tree`) directly with the live algebraic language-equation fixed-point
theorems of `PNP.GR62CFGLeastFixedPointCore`:
1. `gr62_cfl_iff_lfp_poly_system` (context-free languages as least fixed points of polynomial
   language systems);
2. `gr62_right_linear_system_eq_regular` (Gauss–Arden elimination for right-linear systems);
3. `unique_fixpoint_rightLinearSys` (`ε`-free right-linear uniqueness). -/
theorem live_gr62_cfg_lfp_bridge :
    (type_of% @scfg_kleene_pos_iff_support_tree) ∧
    (type_of% @scfg_lfp_pos_iff_support_nonempty) ∧
    (type_of% @PNP.GR62CFGLeastFixedPointCore.gr62_cfl_iff_lfp_poly_system) ∧
    (type_of% @PNP.GR62CFGLeastFixedPointCore.gr62_right_linear_system_eq_regular) ∧
    (type_of% @PNP.GR62CFGLeastFixedPointCore.unique_fixpoint_rightLinearSys) :=
  ⟨@scfg_kleene_pos_iff_support_tree,
   @scfg_lfp_pos_iff_support_nonempty,
   @PNP.GR62CFGLeastFixedPointCore.gr62_cfl_iff_lfp_poly_system,
   @PNP.GR62CFGLeastFixedPointCore.gr62_right_linear_system_eq_regular,
   @PNP.GR62CFGLeastFixedPointCore.unique_fixpoint_rightLinearSys⟩

/-- **Four Classical `P` vs. `NP` Complexity Barriers Fence (Peano-Free):**
records explicit neutrality and barrier awareness across:
1. `PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis`;
2. `PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`;
3. `PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant`;
4. `PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast`;
5. `PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`. -/
theorem four_classical_barriers_peano_free_fence :
    (type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis) ∧
    (type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast) ∧
    (type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free) :=
  ⟨PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant,
   PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩

/-! ## Section 5: Master Peano-Free Atlas & Strictly Isolated Peano-Conditional Capstone -/

/-- **Unified Peano-Free RMC, SCFG & Monotone-Polynomial Newton Master Atlas
(`rmc_scfg_newton_peano_free_atlas`):**
combines the RMC/SCFG LFP core atlas, the 1-exit RMC qualitative decidability & `SqrtSum`-hardness
atlas, the monotone-polynomial Newton convergence atlas, the live Ginsburg–Rice CFG bridge, and
the Peano-free four-barrier fence. -/
theorem rmc_scfg_newton_peano_free_atlas :
    (type_of% @rmc_scfg_lfp_core_atlas) ∧
    (type_of% @one_exit_rmc_qualitative_and_sqrtsum_atlas) ∧
    (type_of% @monotone_polynomial_newton_convergence_atlas) ∧
    (type_of% @live_gr62_cfg_lfp_bridge) ∧
    (type_of% @four_classical_barriers_peano_free_fence) :=
  ⟨rmc_scfg_lfp_core_atlas,
   one_exit_rmc_qualitative_and_sqrtsum_atlas,
   monotone_polynomial_newton_convergence_atlas,
   live_gr62_cfg_lfp_bridge,
   four_classical_barriers_peano_free_fence⟩

/-- **Strictly Isolated Peano-Conditional Grand Capstone:**
the **sole** declaration across all four modules assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`: pairs
`rmc_scfg_newton_peano_free_atlas`,
`PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`, and
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` while keeping unrelativized
`P` versus `NP` completely open and neutral. -/
theorem rmc_scfg_newton_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% @rmc_scfg_newton_peano_free_atlas) ∧
    (type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free) ∧
    (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨rmc_scfg_newton_peano_free_atlas,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.RecursiveMarkovChainsAndNewtonAtlas
