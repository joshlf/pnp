# Artifact Correspondence Map

Every definition, theorem, and table entry in `main.tex` maps 1-to-1 to verified Lean 4 declarations in `joshlf/pnp` (commit `d5b322f`, `leanprover/lean4:v4.34.0`), audited with zero `sorry`s and zero custom axioms. Here `C-Free` denotes `[propext, Quot.sound]` (or `#[]`) without `Classical.choice`.

| Paper Item | Lean Module (`PNP/`) | Exact Declaration(s) | Lines | Axiom Footprint |
| :--- | :--- | :--- | :--- | :--- |
| `IsZeroPoly` vs. `MvPolynomial` & `ZMod 2` | `IdealProofSystemCore.lean` | `isZeroPoly_iff_toMvPoly_eq_zero`, `boolAxiom_not_isZeroPoly_zmod2` | L342--350, L1410--1425 | `[propext, Quot.sound]` |
| `IPS` & `IPS_LIN` definitions & soundness | `IdealProofSystemCore.lean` | `IPSProof`, `LinearIPSProof`, `ips_sound`, `ips_cnf_sound`, `ipsCNFSystem` | L1598--1738 | `[propext, Quot.sound]` |
| `IPS` simulation of `NS` & `F2`-PC | `IdealProofSystemCore.lean` | `ips_p_simulates_ns`, `f2pc_to_ips_and_linearIPS`, `ips_p_simulates_f2pc` | L2626--2645, L3445--3491 | `[propext, Quot.sound]` |
| $O(n^3)$ `IPS` / `IPS_LIN` refutation of `PHP_n` | `IdealProofSystemSimulations.lean` | `ips_proves_php_poly_size`, `linearIPS_proves_php_poly_size` | L1733--1758 | `[propext, Quot.sound]` |
| 4D-grid Tseitin `NS` / `IPS_LIN` / `IPS` over `ZMod 2` | `IdealProofSystemSimulations.lean` | `ips_proves_gridTseitin_poly_size` | L2062--2090 | `[propext, Quot.sound]` |
| `IPS` & `IPS_LIN` $p$-simulation of `EF` & `Frege` | `IdealProofSystemSimulations.lean` | `ips_simulates_efProof_poly`, `ips_p_simulates_ef`, `ips_p_simulates_frege` | L3250--3319 | `[propext, Quot.sound]` (`ef`) / choice (`frege`) |
| `IPS` $p$-simulation of Gentzen `PK` & strict dominance | `IdealProofSystemAndValiant.lean` | `ips_p_simulates_pkFrege`, `ips_strictly_stronger_than_treeRes_rat`, `_dagRes_zmod2`, `_ac0Frege_rat` | L1244--1325 | `[propext, Quot.sound, Classical.choice]` |
| Valiant `VP`, `VNP`, Ryser `Permanent`, & `VP ≠ VNP` bridge | `IdealProofSystemAndValiant.lean` | `InVP`, `InVNP`, `permanent_in_vnp`, `canonicalIPSVNPFamily`, `grochow_pitassi_ips_lb_implies_vp_ne_vnp` | L1544--1612, L1911--1925, L2366--2645 | `[propext, Quot.sound]` |
| `PITOracle` `IPS` verification & optimality bridge | `IdealProofSystemAndValiant.lean` | `PITOracle`, `pitChecksIPS_sound_unSatWord`, `ips_cookReckhow_optimality_bridge`, `ips_hierarchy_synthesis` | L2650--2849 | `[propext, Quot.sound, Classical.choice]` |
| Zero-cancellation & Kronecker support | `MonotoneAlgebraicCore.lean` | `monomialSupport`, `monomialSupport_eq_of_eval_int` | L869--1190 | `[propext, Quot.sound]` |
| Balanced monotone rectangle decomposition | `MonotoneAlgebraicCore.lean` | `balanced_monotone_rectangle_decomposition`, `mvp_subset_vp`, `mvp_subset_mvnp`, `not_inMVP_of_exp_lower_bound` | L1723--2052 | `[propext, Quot.sound]` |
| Jerrum--Snir `Permanent` LB & `mVP ⊊ mVNP` | `JerrumSnirMonotoneSeparations.lean` | `perm_rect_card_le`, `perm_monotone_exp_lower_bound`, `mvp_strict_subset_mvnp` | L930--1605 | `[propext, Quot.sound, Classical.choice]` |
| Bird `O(n^4)` det, Tutte Matrix-Tree, & `mVP ⊊ VP` | `JerrumSnirMonotoneSeparations.lean` | `det_reducedDirLaplacian_eq_arb`, `arborescenceGenCirc_spec`, `arb_rect_card_bound`, `arborescence_monotone_exp_lower_bound`, `mvp_strict_subset_vp` | L2419--3387 | `[propext, Quot.sound, Classical.choice]` |
| Boolean vs. algebraic monotone synthesis | `JerrumSnirMonotoneSeparations.lean` | `monotone_vs_general_boolean_and_algebraic_synthesis` | L3408--3445 | `[propext, Quot.sound, Classical.choice]` |
| Coefficient space & unconditional rank LBs | `AlgebraicNaturalProofsCore.lean` | `allBoundedExps`, `coeffVec`, `polyOfCoeffVec`, `birdDetDAG`, `setMultilinear_exp_lower_bound`, `homogeneous_depth3_exp_lower_bound` | L82--110, L423--435, L1720--3095 | `[propext, Quot.sound, Classical.choice]` |
| Certified rank-method algebraic naturalization | `AlgebraicNaturalProofsCore.lean` | `minorDetDAG`, `minorDetDAG_eval_eq_det`, `rankMethod_is_algebraic_natural_proof` | L3122--3190 | `[propext, Quot.sound, Classical.choice]` |
| Algebraic natural proofs barrier & Win--Win | `AlgebraicNaturalProofsBarrier.lean` | `AlgNaturalProof`, `SuccinctHittingSet`, `algebraic_natural_proofs_barrier`, `alg_natural_proof_iff_no_universal_hitting_set`, `alg_natural_proof_or_finite_hitting_set_dichotomy` | L65--277 | `[propext, Quot.sound, Classical.choice]` |
| `ZMod p` Schwartz--Zippel density & sparse evasion | `AlgebraicNaturalProofsBarrier.lean` | `algNaturalProof_dense_over_zmod`, `algNaturalProof_implies_half_coeff_density`, `singleton_diagProd_useful_yet_evades_alg_natural_proof` | L320--480 | `[propext, Quot.sound, Classical.choice]` |
| Five-barriers Boolean × algebraic grand synthesis | `AlgebraicNaturalProofsBarrier.lean` | `five_barriers_p_vs_np_and_vp_synthesis` | L494--572 | `[propext, Quot.sound, Classical.choice]` |
