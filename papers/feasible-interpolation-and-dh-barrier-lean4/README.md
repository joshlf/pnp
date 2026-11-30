# The Feasible Interpolation Horizon in Lean 4

- **Author:** Josh Liebow-Feeser (`hello@joshlf.com`)
- **Lean 4 Source Repository:** `https://github.com/joshlf/pnp` (Lean `v4.34.0`, `autoImplicit = false`, `warningAsError = true`, commit `e308d35`)

*Authored by an AI agent acting on joshlf's behalf.*

## Overview

This directory contains the LaTeX manuscript, bibliography, artifact correspondence map, and compiled PDF for *The Feasible Interpolation Horizon in Lean 4* (v2), unifying **32 kernel-audited Lean 4 modules (`99,989` lines of code, `19,074` declarations, `15,971` [`83.7%`] choice-free, `19,052/19,074` [`99.9%`] computable, `22` `noncomputable`, `0` `sorry`, `0` custom axioms)** across six parts:

1. **Positive Feasible Interpolation & Cutting Planes Core (`BoundedDepthFregeAndInterpolation`, `PudlakRealMonotoneCore`, `PudlakCuttingPlanesLowerBound` — `3` newly papered modules, `7,954` LoC, `1,768` decls):** Constructive Boolean and monotone circuit interpolation for general DAG Resolution (`dagRes_feasible_interpolation`, `dagRes_monotone_feasible_interpolation`, `[propext, Quot.sound]`), Cutting Planes calculus and $O(n^3)$ pigeonhole separation (`php_cuttingPlanes_poly_refutation`), Pudlák's rational/real `MonotoneRealCircuit` interpolation (`cp_extracts_monotone_real_interpolant`), $2^{\Omega(n^{1/8})}$ `Clique–Coloring` lower bounds (`cutting_planes_clique_coloring_exp_lower_bound`), and the `CryptoCommitmentPair` transfer barrier (`prf_or_hard_disjoint_pair_blocks_feasible_interpolation`).
2. **Cutting Planes Automatability & Separation (`CuttingPlanesWordArith`, `CuttingPlanesVerifierCore`, `CuttingPlanesAutomatabilityHardness` — `3` companion modules from `papers/resolution-automatability-np-hard/`, `9,565` LoC, `1,331` decls):** Clocked `BinaryMachine` word arithmetic, trace-verified `cpVerifier`, `TriangleDAG`/`SimplexDAG` extraction, and GKMP $\mathsf{NP}$-hardness of automating Cutting Planes (`automating_cp_is_np_hard`).
3. **`OBDD(∧, ∃)` Feasible Interpolation & Reordering Barriers (`OBDDProofSystemCore`, `OBDDFeasibleInterpolation`, `OBDDUnaryCCRefutation`, `OBDDReorderingSeparations` — `4` companion modules from `papers/tree-vs-dag-proof-complexity/`, `13,482` LoC, `2,538` decls):** `DAGRes <_p OBDD(∧, ∃)`, `(10, 4)` Boolean and monotone feasible interpolation (`obddProj_feasible_interpolation`, `obddProj_monotone_feasible_interpolation`), `Clique–Coloring` exponential lower bounds under `XBeforeY`, and the Buss–Itsykson–Knop–Sokolov reordering separation `OBDD(∧, ∃) ⊊_p OBDD(∧, ∃, reorder)` (`obddReorder_exponentially_separates_from_fixedOrder`).
4. **Stabbing Planes Geometric Horizon (`StabbingPlanesCore`, `StabbingPlanesTseitinAndPHP`, `StabbingPlanesLowerBounds` — `3` newly papered modules, `9,984` LoC, `2,094` decls):** Integer-slab branching with `FarkasCert` leaves (`sp_sound` choice-free), `DAG-CP ≤_p SP ≡_p Tree-R(CP)` (`sp_p_simulates_dagCP`, `sp_equiv_treeRCP`), `Unary-SP ≤_p TC⁰-Frege` (`tc0Frege_p_simulates_unarySP`), balanced $O(\log n)$-depth `PHP_n`, quasipolynomial arbitrary-graph and bounded-cutwidth `Tseitin`, strict separations `TreeRes, DAGRes ⊊_p SP`, BFIKPPR Lemma 17 `RealCommProtocol` extraction (`sp_extracts_clause_search_realProtocol`), split-separated `Clique–Coloring` $2^{\Omega(n^{1/8})}$ lower bounds (`sp_split_extracts_monotone_real_circuit`, `sp_split_clique_coloring_lb`), tight midpoint `n - 1` `allCubeCNF`/`unsatParityCNF` bounds, `Ω(n^2)` vs `O(n)` `CG`-rank vs `SP`-depth separation, and `stabbing_planes_grand_atlas`.
5. **Diffie–Hellman Non-Interpolation Barrier (`12` `BonetPitassiRaz*` modules — `40,060` LoC, `7,332` decls):** Eleven `100%` choice-free, `100%` computable modules formalizing additive `dagMP`, Kalmár completeness, carry-save forests, $\mathbb{Z}/2^W\mathbb{Z}$ binary ring/order algebra, branchless `NC¹` constant division (`frege_divConst_spec`), computable small primes, primitive roots and discrete logarithms (`primRoot`, `dlog`), Lagrange CRT reconstruction (`frege_crtReconstruct_spec`) and uniqueness (`frege_crt_unique`), modular exponentiation laws (`modExpConst`), and repeated-squaring power-of-power commutativity (`frege_proves_modPow_comm`), culminating in `BonetPitassiRazFregeBarrier.lean`: `dhSplitCNF` characterization and polynomial-size refutations in `DAGFrege`, `TreeFrege`, and $O(\log n)$-depth `NC¹`-Frege (`logDepthFregeCNFSystem C₁ C₂`), conditional non-interpolation barriers (`bonet_pitassi_raz_{frege,treeFrege,nc1_frege}_non_interpolation_barrier`), and `feasible_interpolation_horizon_grand_synthesis`.
6. **Non-Split `BPHP` Dichotomy & Semantic vs.\ Syntactic Cutting Planes (`7` newly published modules — `18,944` LoC, `4,011` decls):**
   - `MonotoneUnsatCertificateCore` & `BitPigeonholeCPLowerBound`: Hrubeš–Pudlák generalized non-split `X₀, X₁`-unsatisfiability certificates (`IsRealUnsatCertificate`, `IsRealGammaCertificate`, promise projection, bridge-variable reduction `cp_extracts_monotone_real_unsat_certificate`, and fan-in-2 binary normalization `normalizeToBinaryMRC`), graph-chromatic reduction (`bphp_unsatCertificate_to_graph_chromatic`), spanning-forest rank lower bound (`graph_chromatic_mrc_lower_bound`), and $2^{2^{\lfloor n/7 \rfloor}-1}$ Cutting Planes lower bounds on width-$O(\log N)$ weak `bphpCNF` (`bphp_cp_exponential_lower_bound`).
   - `PKFregeToFregeCompiler` & `UnaryVsBinaryPigeonholeDichotomy`: Polynomial simulation `pkFregeSystem ≤_p fregeSystem ≤_p efSymbolSystem ≤_p erSystem` (`frege_p_simulates_pkFrege`, `ef_p_simulates_pkFrege`, `er_p_simulates_pkFrege`), polynomial Buss substitution refutations of `bphpCNF`, and the unary-vs-binary dichotomy (`cp_unary_poly_vs_binary_exp_php_dichotomy`, `bphp_log_width_cp_vs_frege_ef_separation`) proving $\mathrm{CP}^* \subsetneq_p \{\mathrm{PK}\text{-}\mathsf{Frege}, \mathsf{Frege}, \mathsf{EF}, \mathrm{ER}\}$ and $\mathrm{CP} \not\ge_p \{\mathrm{PK}\text{-}\mathsf{Frege}, \mathsf{Frege}, \mathsf{EF}, \mathrm{ER}\}$.
   - `SemanticVsSyntacticCuttingPlanes`, `SemanticVsSyntacticCPSeparation`, & `FHL16SeparationAndKSemCP`: Filmus–Hrubeš–Lauria `SemCPProof`, 2-premise monotone real interpolation (`semCP_extracts_monotone_real_interpolant`) and `Clique–Coloring` $2^{\Omega(n^{1/8})}$ lower bound, Proposition 7 linear-equation aggregation (`unsat_linEqs_semCP_linear`), Proposition 8 slack elimination (`prop8_batch_slack_elim`), Claim 11 / Lemma 10 / Lemma 9 reductions, strict separation `CP ⊊_p SemCP` (`cp_strictly_p_dominated_by_semCP`), single-equation hardness (`fhl16_single_equation_cp_exp_lb`), and $k$-ary `KSemCPProof` + formal Open Problems 14–16.

## Building the Paper

```bash
make clean && make
```

## Verifying the Lean 4 Artifacts

From the root of `https://github.com/joshlf/pnp`:

```bash
./scripts/check.sh
python3 scripts/test_audit.py
```

See [`ARTIFACT_MAP.md`](ARTIFACT_MAP.md) for the exact correspondence between claims in `main.tex` and verified Lean 4 declarations across all 32 modules (`25` newly covered modules totaling `76,942` LoC plus `7` credited companion modules from `papers/resolution-automatability-np-hard/` and `papers/tree-vs-dag-proof-complexity/`).

## AI Authorship Disclosure

Formalization, proof engineering, and manuscript drafting were conducted with AI-agent assistance acting on Josh Liebow-Feeser's behalf under human architectural direction and automated Lean 4 kernel verification (`Lean.collectAxioms`, zero `sorry`, zero custom axioms).
