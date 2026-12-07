/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AHIMyopicDrunkenDPLLCore
import PNP.AHIPlantedLinearSatHardnessCore
import PNP.AHISatisfiableDPLLExpLBTheorem
import PNP.PRGProofComplexityABSRWAtlas

/-!
# Atlas: Exponential Lower Bounds for DPLL Algorithms on Satisfiable Formulas (AHI 2006)

This capstone atlas unites our four-module mechanization of Alekhnovich, Hirsch, and Itsykson
(*ICALP* 2004; *Journal of Automated Reasoning* 35(1–3):51–72, 2006) establishing unconditional
`2^{Ω(n)}` running-time lower bounds for satisfiable-instance `DPLL` algorithms (`DrunkenDPLL` and
`K`-Myopic `DPLL`) on satisfiable planted `𝔽₂`-expander linear-system formulas
`plantedLinearCNF (explicitFullRankExpanderMat n) α*`, contrasted against polynomial-time `𝔽₂`
Gaussian elimination (`UnrestrictedDPLL`) and unsatisfiable `DAGRes`/`TreeRes` hardness:

1. **Pillar I — Operational SAT-`DPLL` Models & Wrong-Branch Reduction
   (`ahi_sat_dpll_semantics_pillar`):**
   - `DPLLSatTree`, `dpllTreeToRestrictedRefutation`, `failed_dpllSatTree_gives_res_proofs`, and
     `dpll_wrong_branch_treeRes_cost` (first-wrong-branch reduction to `DPLLRefutation`,
     `TreeResProof`, and `DAGResProof` size).
   - Executable operational semantics for `DrunkenDPLL` (`drunkenRun`, `drunkenRun_valid`),
     `K`-Myopic `DPLL` (`evalMyopicQuery_spec`, `myopicRun`, `myopicRun_valid`), and `UnrestrictedDPLL`
     (`unrestrictedRun`, `unrestrictedRun_valid`).

2. **Pillar II — Full-Column-Rank Boundary Expander, Indistinguishability, & Wrong-Branch Hardness
   (`ahi_planted_expander_hardness_pillar`):**
   - `explicitFullRankExpanderMat n` (`n ≥ 2000`, `72 * n` rows, exact row weight `9`,
     `(n / 40000000, 6)`-vertex expansion, `(n / 40000000, 3)`-boundary expansion, and full column
     rank `Function.Injective (f2MatVec _)`).
   - `plantedLinearCNF_sat`, `plantedLinearCNF_unique_sat`, `plantedLinearCNF_props`, and
     `f2LinearSystemCNF_skel_eq`.
   - Exact `50/50` local indistinguishability (`ahi_local_indistinguishability`), closure bound
     `forcedVar_card_bound`, `unitRows_card_bound`, `greedyExpandCore_spec`, and
     `planted_wrong_branch_dagRes_exp_lb`.

3. **Pillar III — Exponential `2^{Ω(n)}` Lower Bounds for `DrunkenDPLL` & `K`-Myopic `DPLL`
   (`ahi_drunken_myopic_exp_lb_pillar`):**
   - `ahi_drunken_dpll_sat_exp_lb` (Theorem 1): for every `n ≥ 2560000000` (`r := n / 40000000 ≥ 64`)
     and every planted assignment `α*`, at most a `2 ^ (-(r / 16))` fraction of coin sequences
     terminate in fewer than `2 ^ (r / 8)` steps.
   - `makeMyopicView_eq_on_aff`, `myopic_sat_exp_lb_aux`, and `ahi_myopic_dpll_sat_exp_lb`
     (Theorem 2): for every `n ≥ 2560000000`, `1 ≤ K ≤ r / 16`, and every adaptive `K`-myopic
     heuristic, at most a `2 ^ (-(r / (4 * K + 16)))` fraction of planted formulas finish in fewer
     than `2 ^ (r / 8)` steps.

4. **Pillar IV — `𝔽₂` Gaussian Solver, UNSAT Contrast, & Published Bridges
   (`ahi_contrasts_and_published_bridges_pillar`):**
   - Computable `f2GaussSolve` (`f2GaussSolve_sound`, `f2GaussSolve_complete_of_exists`,
     `f2GaussSolveOps_bound`) powering `gaussianDPLLHeuristic_poly_steps` (`≤ n + 1` steps on
     every `plantedLinearCNF A α*` via `unrestrictedRun`).
   - Unsatisfiable contrast (`f2LinearSystem_exists_unsat_rhs`, `f2LinearSystem_unsat_dagRes_exp_lb`,
     `ahi_sat_vs_unsat_dpll_and_poly_gaussian`) separating satisfiable `DrunkenDPLL`/`MyopicDPLL`
     hardness from `UnrestrictedDPLL` and `Res(⊕)`/`AC⁰[2]`-Frege refutations.
   - Live bridges to `BSWWidthSizeAndExpanderRes.expanderKCNF_families_exp_dagRes_lb`,
     `PRGProofComplexityABSRWAtlas.prg_proof_complexity_absrw_grand_atlas`, and
     `ABSRWGenerator.explicitABSRWGen_not_hardFor_ac02Frege`.

## Scope & Parameter Notes

- Full-column-rank expander existence `explicitFullRankExpanderMat n` uses a noncomputable finite
  probabilistic selection over `8`-subset pinned rows (`m = 72 * n`, `d = 9`, `r = n / 40000000`)
  for `n ≥ 2000`, yielding an explicit linear-in-`n` threshold `n ≥ 2560000000` (`r ≥ 64`) and
  myopic query range `1 ≤ K ≤ r / 16` without optimizing constant factors.
- On satisfiable planted instances `plantedLinearCNF A α*`, `DrunkenDPLL` and `MyopicDPLL K` both
  return `result = true` with exponential expected and high-probability step counts, whereas
  `UnrestrictedDPLL` equipped with computable `f2GaussSolve` finishes in `≤ n + 1` steps using
  `O(m * n ^ 2)` Gaussian operations, and inconsistent linear systems `f2LinearSystemCNF A bBad`
  force `2^{Ω(n)}` `UnrestrictedDPLL` and `DAGRes` size while collapsing in `Res(⊕)` and depth-`6`
  `AC⁰[2]`-Frege.

## References

- Michael Alekhnovich, Edward A. Hirsch, and Dmitry Itsykson (2006), *"Exponential lower bounds for
  the running time of DPLL algorithms on satisfiable formulas"*, J. Automated Reasoning
  35(1–3):51–72, `doi:10.1007/s10817-005-9006-x` (*ICALP* 2004, LNCS 3142, pp. 84–96).
- Michael Alekhnovich, Eli Ben-Sasson, Alexander A. Razborov, and Avi Wigderson (2004),
  *"Pseudorandom generators in propositional proof complexity"*, SIAM J. Comput. 34(1):67–88.
- Eli Ben-Sasson and Avi Wigderson (2001), *"Short proofs are narrow — resolution made simple"*,
  J. ACM 48(2):149–169 (*STOC* 1999).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace PNP.SatisfiableDPLLLowerBoundsAHI05Atlas

open PNP.AHIMyopicDrunkenDPLLCore
open PNP.AHIPlantedLinearSatHardnessCore
open PNP.AHISatisfiableDPLLExpLBTheorem

/-- **Pillar I (`ahi_sat_dpll_semantics_pillar`):**
packages the operational `DPLLSatTree` trace semantics, first-wrong-branch reductions to
`DPLLRefutation`/`TreeResProof`/`DAGResProof`, and valid operational runners for `DrunkenDPLL`,
`K`-Myopic `DPLL`, and `UnrestrictedDPLL`. -/
theorem ahi_sat_dpll_semantics_pillar :
    (∀ {n : Nat} {cnf : PigeonholeTreeResolution.CNF n}
      (ρ : PigeonholeTreeResolution.PartialAssign n) (d : PigeonholeTreeResolution.DPLLTree n),
      d.isValid cnf ρ = true →
        Nonempty (PigeonholeTreeResolution.DPLLRefutation (restrictCNF ρ cnf))) ∧
    (type_of% @failed_dpllSatTree_gives_res_proofs) ∧
    (type_of% @dpll_wrong_branch_treeRes_cost) ∧
    (type_of% @drunkenRun_valid) ∧
    (type_of% @evalMyopicQuery_spec) ∧
    (type_of% @myopicRun_valid) ∧
    (type_of% @unrestrictedRun_valid) :=
  ⟨fun ρ d h => ⟨dpllTreeToRestrictedRefutation ρ d h⟩,
   @failed_dpllSatTree_gives_res_proofs,
   @dpll_wrong_branch_treeRes_cost,
   @drunkenRun_valid,
   @evalMyopicQuery_spec,
   @myopicRun_valid,
   @unrestrictedRun_valid⟩

/-- **Pillar II (`ahi_planted_expander_hardness_pillar`):**
packages the full-column-rank weight-`9` `(n / 40000000, 3)`-boundary expander
`explicitFullRankExpanderMat`, unique-solution `plantedLinearCNF` properties, exact `50/50` local
indistinguishability, linear boundary-expansion forced-variable closure, and the wrong-branch
exponential `DAGRes`/`TreeRes` lower bound. -/
theorem ahi_planted_expander_hardness_pillar :
    (type_of% @explicitFullRankExpanderMat_exactRowWeight) ∧
    (type_of% @explicitFullRankExpanderMat_rowWeight_le_9) ∧
    (type_of% @explicitFullRankExpanderMat_vertex_expander) ∧
    (type_of% @explicitFullRankExpanderMat_boundary_expander) ∧
    (type_of% @explicitFullRankExpanderMat_injective) ∧
    (type_of% @explicitFullRankExpanderMat_colNonempty) ∧
    (type_of% @plantedLinearCNF_sat) ∧
    (type_of% @plantedLinearCNF_unique_sat) ∧
    (type_of% @plantedLinearCNF_props) ∧
    (type_of% @f2LinearSystemCNF_skel_eq) ∧
    (type_of% @ahi_local_indistinguishability) ∧
    (type_of% @forcedVar_card_bound) ∧
    (type_of% @unitRows_card_bound) ∧
    (type_of% @greedyExpandCore_spec) ∧
    (type_of% @planted_wrong_branch_dagRes_exp_lb) :=
  ⟨@explicitFullRankExpanderMat_exactRowWeight,
   @explicitFullRankExpanderMat_rowWeight_le_9,
   @explicitFullRankExpanderMat_vertex_expander,
   @explicitFullRankExpanderMat_boundary_expander,
   @explicitFullRankExpanderMat_injective,
   @explicitFullRankExpanderMat_colNonempty,
   @plantedLinearCNF_sat,
   @plantedLinearCNF_unique_sat,
   @plantedLinearCNF_props,
   @f2LinearSystemCNF_skel_eq,
   @ahi_local_indistinguishability,
   @forcedVar_card_bound,
   @unitRows_card_bound,
   @greedyExpandCore_spec,
   @planted_wrong_branch_dagRes_exp_lb⟩

/-- **Pillar III (`ahi_drunken_myopic_exp_lb_pillar`):**
packages AHI's two main exponential lower bounds on satisfiable planted CNFs:
`ahi_drunken_dpll_sat_exp_lb` for `DrunkenDPLL` and `ahi_myopic_dpll_sat_exp_lb` (with view
invariance `makeMyopicView_eq_on_aff` and recursive affine invariant `myopic_sat_exp_lb_aux`) for
`K`-Myopic `DPLL`. -/
theorem ahi_drunken_myopic_exp_lb_pillar :
    (type_of% @ahi_drunken_dpll_sat_exp_lb) ∧
    (type_of% @makeMyopicView_eq_on_aff) ∧
    (type_of% @myopic_sat_exp_lb_aux) ∧
    (type_of% @ahi_myopic_dpll_sat_exp_lb) :=
  ⟨@ahi_drunken_dpll_sat_exp_lb,
   @makeMyopicView_eq_on_aff,
   @myopic_sat_exp_lb_aux,
   @ahi_myopic_dpll_sat_exp_lb⟩

/-- **Pillar IV (`ahi_contrasts_and_published_bridges_pillar`):**
joins computable `𝔽₂` Gaussian elimination, `gaussianDPLLHeuristic_poly_steps`, UNSAT
`UnrestrictedDPLL`/`DAGRes` hardness vs. `Res(⊕)`/`AC⁰[2]`-Frege refutations, and live bridges to
`BSWWidthSizeAndExpanderRes`, `PRGProofComplexityABSRWAtlas`, and `ABSRWAC02UpperBounds`. -/
theorem ahi_contrasts_and_published_bridges_pillar :
    (type_of% @f2GaussSolveOps_bound) ∧
    (type_of% @f2GaussSolve_sound) ∧
    (type_of% @f2GaussSolve_complete_of_exists) ∧
    (type_of% @gaussianDPLLHeuristic_poly_steps) ∧
    (type_of% @f2LinearSystem_exists_unsat_rhs) ∧
    (type_of% @f2LinearSystem_unsat_dagRes_exp_lb) ∧
    (type_of% @ahi_sat_vs_unsat_dpll_and_poly_gaussian) ∧
    (type_of% @PNP.BSWWidthSizeAndExpanderRes.expanderKCNF_families_exp_dagRes_lb) ∧
    (type_of% @PNP.PRGProofComplexityABSRWAtlas.prg_proof_complexity_absrw_grand_atlas) ∧
    (type_of% @PNP.ABSRWGenerator.explicitABSRWGen_not_hardFor_ac02Frege) :=
  ⟨@f2GaussSolveOps_bound,
   @f2GaussSolve_sound,
   @f2GaussSolve_complete_of_exists,
   @gaussianDPLLHeuristic_poly_steps,
   @f2LinearSystem_exists_unsat_rhs,
   @f2LinearSystem_unsat_dagRes_exp_lb,
   @ahi_sat_vs_unsat_dpll_and_poly_gaussian,
   PNP.BSWWidthSizeAndExpanderRes.expanderKCNF_families_exp_dagRes_lb,
   PNP.PRGProofComplexityABSRWAtlas.prg_proof_complexity_absrw_grand_atlas,
   PNP.ABSRWGenerator.explicitABSRWGen_not_hardFor_ac02Frege⟩

/-- **AHI (2006) Satisfiable-Formula DPLL Lower Bounds Grand Atlas
(`satisfiable_dpll_lower_bounds_ahi05_atlas`):**
unified four-pillar theorem uniting operational SAT-`DPLL` semantics, full-column-rank planted
expander hardness, `2^{Ω(n)}` `DrunkenDPLL` and `K`-Myopic `DPLL` satisfiable lower bounds,
computable `𝔽₂` Gaussian `UnrestrictedDPLL` solving, UNSAT contrasts, and published proof-complexity
atlases. -/
theorem satisfiable_dpll_lower_bounds_ahi05_atlas :
    (type_of% @ahi_sat_dpll_semantics_pillar) ∧
    (type_of% @ahi_planted_expander_hardness_pillar) ∧
    (type_of% @ahi_drunken_myopic_exp_lb_pillar) ∧
    (type_of% @ahi_contrasts_and_published_bridges_pillar) :=
  ⟨ahi_sat_dpll_semantics_pillar,
   ahi_planted_expander_hardness_pillar,
   ahi_drunken_myopic_exp_lb_pillar,
   ahi_contrasts_and_published_bridges_pillar⟩

end PNP.SatisfiableDPLLLowerBoundsAHI05Atlas
