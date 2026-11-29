# Artifact Correspondence Map

Every definition, theorem, and table entry in `main.tex` maps 1-to-1 to verified Lean 4 declarations in `joshlf/pnp` (commit `514476a`, `leanprover/lean4:v4.34.0`), audited with zero `sorry`s and zero custom axioms. Here `C-Free` denotes `[propext, Quot.sound]` (or `[propext]` / `#[]`) without `Classical.choice`, as reported directly by `Lean.collectAxioms`.

| Paper Item | Lean Module (`PNP/`) | Exact Declaration(s) | Lines | Axiom Footprint |
| :--- | :--- | :--- | :--- | :--- |
| `IsZeroPoly` vs. `MvPolynomial` & `ZMod 2` | `IdealProofSystemCore.lean` | `isZeroPoly_iff_toMvPoly_eq_zero`, `boolAxiom_not_isZeroPoly_zmod2` | L342, L1353 | `[propext, Classical.choice, Quot.sound]` |
| `IPS` & `IPS_LIN` definitions & soundness | `IdealProofSystemCore.lean` | `IPSProof`, `LinearIPSProof`, `ips_sound` | L1526--1565, L1640--1660 | `[propext, Quot.sound]` / `[propext]` |
| CNF $\IPS$ soundness & system | `IdealProofSystemCore.lean` | `ips_cnf_sound`, `ipsCNFSystem` | L1574--1605 | `[propext, Classical.choice, Quot.sound]` |
| `IPS` simulation of `NS` | `IdealProofSystemCore.lean` | `ips_p_simulates_ns` | L2483--2505 | `[propext, Quot.sound]` |
| `IPS` simulation of `F2`-PC | `IdealProofSystemCore.lean` | `f2pc_to_ips_and_linearIPS`, `ips_p_simulates_f2pc` | L3251--3296 | `[propext, Classical.choice, Quot.sound]` |
| $O(n^3)$ `IPS` / `IPS_LIN` refutation of `PHP_n` | `IdealProofSystemSimulations.lean` | `ips_proves_php_poly_size`, `linearIPS_proves_php_poly_size` | L1766--1820 | `[propext, Classical.choice, Quot.sound]` |
| 4D-grid Tseitin `NS` / `IPS_LIN` / `IPS` over `ZMod 2` | `IdealProofSystemSimulations.lean` | `ips_proves_gridTseitin_poly_size` | L2095--2125 | `[propext, Classical.choice, Quot.sound]` |
| `IPS` & `IPS_LIN` $p$-simulation of `EF` & `Frege` | `IdealProofSystemSimulations.lean` | `ips_simulates_efProof_poly`, `ips_p_simulates_ef`, `ips_p_simulates_frege` | L3247--3310 | `[propext, Classical.choice, Quot.sound]` |
| `IPS` $p$-simulation of Gentzen `PK` & strict dominance | `IdealProofSystemAndValiant.lean` | `ips_p_simulates_pkFrege`, `ips_strictly_stronger_than_treeRes_rat`, `_dagRes_zmod2`, `_ac0Frege_rat` | L1219--1300 | `[propext, Classical.choice, Quot.sound]` |
| Valiant `VP`, `VNP`, canonical $\IPS$ $\VNP$ family | `IdealProofSystemAndValiant.lean` | `InVP`, `InVNP`, `canonicalIPSVNPFamily` | L1519--1585, L2340--2365 | `[propext, Quot.sound]` |
| Ryser `Permanent` & `VP != VNP` bridge | `IdealProofSystemAndValiant.lean` | `permanent_in_vnp`, `grochow_pitassi_ips_lb_implies_vp_ne_vnp`, `grochow_pitassi_polyDeg_ips_lb_implies_vp_ne_vnp` | L1961--1980, L2581--2615 | `[propext, Classical.choice, Quot.sound]` |
| `PITOracle` & `unSatWord` soundness | `IdealProofSystemAndValiant.lean` | `PITOracle`, `pitChecksIPS_sound_unSatWord` | L2618--2715 | `[propext]` / `[propext, Quot.sound]` |
| `IPS` optimality & hierarchy synthesis | `IdealProofSystemAndValiant.lean` | `ips_cookReckhow_optimality_bridge`, `ips_hierarchy_synthesis` | L2763--2819 | `[propext, Classical.choice, Quot.sound]` |
| Zero-cancellation & Kronecker support | `MonotoneAlgebraicCore.lean` | `monomialSupport`, `monomialSupport_eq_of_eval_int` | L869--1190 | `[propext, Classical.choice, Quot.sound]` |
| Balanced monotone rectangle decomposition | `MonotoneAlgebraicCore.lean` | `balanced_monotone_rectangle_decomposition`, `mvp_subset_vp`, `mvp_subset_mvnp`, `not_inMVP_of_exp_lower_bound` | L1723--2052 | `[propext, Classical.choice, Quot.sound]` |
| Jerrum--Snir `Permanent` LB & `mVP ⊊ mVNP` | `JerrumSnirMonotoneSeparations.lean` | `perm_rect_card_le`, `perm_monotone_exp_lower_bound`, `mvp_strict_subset_mvnp` | L930--1605 | `[propext, Classical.choice, Quot.sound]` |
| Bird `O(n^4)` det, Tutte Matrix-Tree, & `mVP ⊊ VP` | `JerrumSnirMonotoneSeparations.lean` | `det_reducedDirLaplacian_eq_arb`, `arborescenceGenCirc_spec`, `arb_rect_card_bound`, `arborescence_monotone_exp_lower_bound`, `mvp_strict_subset_vp` | L2419--3387 | `[propext, Classical.choice, Quot.sound]` |
| Boolean vs. algebraic monotone synthesis | `JerrumSnirMonotoneSeparations.lean` | `monotone_vs_general_boolean_and_algebraic_synthesis` | L3408--3445 | `[propext, Classical.choice, Quot.sound]` |
| Monomial index helpers & Bird DAG | `AlgebraicNaturalProofsCore.lean` | `allBoundedExps`, `birdDetDAG` | L82--110, L1720--1755 | `[propext]` |
| Coefficient space & unconditional rank LBs | `AlgebraicNaturalProofsCore.lean` | `coeffVec`, `polyOfCoeffVec`, `setMultilinear_exp_lower_bound`, `homogeneous_depth3_exp_lower_bound` | L423--435, L2636--3095 | `[propext, Classical.choice, Quot.sound]` |
| Certified rank-method algebraic naturalization | `AlgebraicNaturalProofsCore.lean` | `minorDetDAG`, `minorDetDAG_eval_eq_det`, `rankMethod_is_algebraic_natural_proof` | L3122--3190 | `[propext, Classical.choice, Quot.sound]` |
| Algebraic natural proofs barrier & Win--Win | `AlgebraicNaturalProofsBarrier.lean` | `AlgNaturalProof`, `SuccinctHittingSet`, `algebraic_natural_proofs_barrier`, `alg_natural_proof_iff_no_universal_hitting_set`, `alg_natural_proof_or_finite_hitting_set_dichotomy` | L65--277 | `[propext, Classical.choice, Quot.sound]` |
| `ZMod p` Schwartz--Zippel density & sparse evasion | `AlgebraicNaturalProofsBarrier.lean` | `algNaturalProof_dense_over_zmod`, `algNaturalProof_implies_half_coeff_density`, `singleton_diagProd_useful_yet_evades_alg_natural_proof` | L347--480 | `[propext, Classical.choice, Quot.sound]` |
| Five-barriers Boolean × algebraic grand synthesis | `AlgebraicNaturalProofsBarrier.lean` | `five_barriers_p_vs_np_and_vp_synthesis` | L494--572 | `[propext, Classical.choice, Quot.sound]` |
