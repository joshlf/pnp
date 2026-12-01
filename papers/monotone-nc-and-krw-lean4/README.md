# Monotone NC Hierarchy Separations, Formula Balancing, and Communication Lifting in Lean 4

- **Author:** Josh Liebow-Feeser (`hello@joshlf.com`)
- **Lean 4 Source Repository:** `https://github.com/joshlf/pnp` (Lean `v4.34.0`, `autoImplicit = false`, `warningAsError = true`, snapshot `f7e04a6`)

*Authored by an AI agent acting on joshlf's behalf.*

## Overview

This directory contains the LaTeX manuscript, bibliography, artifact correspondence map, and compiled PDF for *Monotone NC Hierarchy Separations, Formula Balancing, and the Karchmer--Raz--Wigderson Composition Program in Lean 4* (v5), covering 26 kernel-audited modules (`42,524` lines of code, `9,177` declarations, `6,773` exported, `3,611` [`39.3%`] zero-axiom, `7,426` [`80.9%`] choice-free, `9,154/9,177` [`99.75%`] computable, `23` `noncomputable`, `0` `sorry`, `0` custom axioms):

1. **Monotone Karchmer--Wigderson, `CLIQUE` Bounds, & Approximation Barriers (`MonotoneKWAndRazborovBarrier.lean`, `3,487` LoC):** Erdős--Rado sunflower lemma, Razborov--Alon--Boppana `2^Ω(n^{1/8})` lower bound, choice-free monotone KW depth duality, exponential `DAGRes` Clique--Coloring bounds, and an explicit formal barrier showing parity linear interpolation breaks monotone lattice approximation under negation.
2. **Spira Formula Balancing (`SpiraFormulaBalancing.lean`, `1,960` LoC):** Verified shared centroid-balancing infrastructure (`depth ≤ 6 log2(|φ|+2) + 4`, quartic size blowup) with `[propext, Quot.sound]` Bonet--Buss Frege equivalence derivations.
3. **Raz--McKenzie Lifting & Monotone `NC` Hierarchy (`MonotoneNCHierarchy{Core,Separations}`, `PyramidPebblingAndDARTCore`, `RazMcKenzieLiftingTheorem` — `4,699` LoC):** Non-uniform `mNC^i`, `mNC`, `mP`, `mNL`, monotone Savitch `mNL ⊆ mNC^2`, deterministic pure-integer `DARTState` central-moment density lifting over `PyrGen(h, M^5)`, and strict separations `mNC^i ⊊ mNC^{i+1}`, `mNC ⊊ mP`, and `mNL ⊊ mP`.
4. **KRW Composition Program & Non-Monotone Obstructions (`KRWBlockCompositionCore`, `UniversalRelationKRWLowerBound`, `MultiplexorAndKRWToPNotInNC1`, `KRWMonotoneVsNonMonotoneBarrier` — `7,624` LoC):** Choice-free non-monotone KW depth and leaf-size dualities, `NC^1 = PolyLeafDeMorgan`, Khrapchenko's `parity ⋄ parity` bound, GMWW `t`-agreeing matrix bounds over `GaloisField 2 n` for `R_g ⋄ U_n` and `U_m ⋄ U_n`, universal multiplexor (`muxLanguage ∈ NC^1`), clocked `BinaryMachine` `krwIteratedTarget ∈ InBM_P` giving conditional `KRWConjecture → P ⊄ NC^1` and superpolynomial formula size, and explicit `OR_2 ⋄ XOR_2` conflicting-block and negation-cancellation obstructions.
5. **Deficiency Calculus, Semi-Monotone GMWW Composition, Dinur--Meir Top-Down Formula Bounds, & KRW Atlas (`PredictabilityAndDeficiencyCore`, `SemiMonotoneKRWComposition`, `DinurMeirTopDownFormulaDepth`, `KRWFormulaDepthHorizonAtlas` — `7,346` LoC):** Finite-domain rectangular min-entropy deficiency calculus and predictable-block conditioning; monotone leaf-count KW duality and Spira balancing (`≤ 4 log2(L) + 5`); unconditional GMWW lower bounds for semi-monotone `mKW(f) ⋄ U_k` and deficiency-based non-monotone `KW(f) ⋄ U_k`; arbitrary outer `f` composition with `PARITY_k` and sharp `OR_2 ⋄ XOR_2` bounds (`L ≥ 8`, `D ≥ 3`); Dinur--Meir `TopDownPotential`, arbitrary-`(f, g)` compositional Khrapchenko, variable-restriction shrinkage, noise-resilient `f ⋄ PARITY_k` bounds, and `KRWGMWWHorizonAtlas`.
6. **DAG-Like GGKS Communication Lifting, Monotone Circuits, & Unified Atlas (`RectangleDAGCore`, `GGKSResolutionLifting`, `MonotoneCircuitFromResolutionLB`, `CommunicationLiftingGrandAtlas` — `6,785` LoC, `1,409` decls, `99.93%` computable):** Exact equivalences `RectDAG ↔ MonotoneCircuit` and `TriangleDAG ↔ MonotoneRealCircuit` alongside `CPProof` / degree-`≤ 1` `MultiSimplexDAG` extraction; pure-finite GGKS density-restoring partition and Bob fiber cleanup compiling narrow `RectDAG`s for `liftedSearchCNF F (M^5)` into bounded-width `DAGResProof` (`ggks_rectDAG_width_simulation`, `ggks_rectDAG_size_lb_from_res_width`); unconditional exponential monotone circuit lower bounds (`monotoneCircuit_exp_lb_from_res_width`) on lifted 4D grid Tseitin, `PHP_n`, and ABSRW boundary expanders; Cutting Planes and degree-`≤ 1` `MultiSimplexDAG` lifting (`ggks_cp_size_lb_from_res_width`, `liftedTseitin_cp_exp_lb`, `liftedPHP_cp_exp_lb`); and the unified `communication_lifting_grand_atlas`.
7. **Alternating Log-Time Formula Evaluation (`BFVP ∈ ALOGTIME = NC^1`), `CVP` `P`-Completeness, & Four-Way Collapse (`AlogtimeAndBFVPCore`, `BussFormulaPebblingCore`, `BFVPNC1Completeness`, `FormulaEvalAndNC1Atlas` — `6,513` LoC, `2,177` decls, `100.0%` computable, `94.9%` choice-free):** 1-hole formula context algebra `FormulaCtx` and 2-bit truth tables `UnaryBoolFn`; `RATM` and alternating evaluation-tree `AltTree` characterization `InRATMAlogtime ↔ InAlogtime ↔ InNC1 ↔ InLogDepthCircuit` and uniform `InUniformAlogtime ↔ InUniformNC1`; Buss's `1/3`–`2/3` centroid and `2`/`3`/`4`-way context splitting (`bussCentroid_spec`, `bussCtxSplit_spec`), `2 log2 |F| + 2`-round alternating pebble game (`bussGame_correct_tight`, `buss_bfvp_in_alogtime`), linear-size `≤ 32|F|` / depth `≤ 10 log2|F| + 10` DAG/formula balancing (`bussToCircuit`, `bussToNC1Formula`) matching `SpiraFormulaBalancing.spiraBalance`; unconditional `NC^1`-completeness of complete-binary-tree `bfvpWord` (`bfvp_is_nc1_complete`) under `ProjReduces` and `NC1Reduces`; Ladner `P`-completeness of `cvpWord` (`cvp_in_BM_P`, `cvp_is_p_complete`) and unconditional 4-way collapse `ProjReduces cvpWord bfvpWord ↔ NC1Reduces cvpWord bfvpWord ↔ P ⊆ NC^1 ↔ P/poly ⊆ NC^1` (`cvp_reduces_to_bfvp_iff_p_eq_nc1`); plus `alogtime_seven_tier_complexity_tower`, `VNC^1 = V^1` reverse-mathematics transfer, `KRW` barrier coupling, and `alogtime_bfvp_nc1_grand_atlas`.
8. **Karchmer--Wigderson $\Theta(\log^2 N)$ `s-t` Connectivity Depth & Explicit $\mNC^1 \subsetneq \mNL \subseteq \mNC^2$ (`STConnMonotoneKWGameCore`, `KWPathCutRoundElimination`, `STConnMonotoneDepthLowerBound`, `MonotoneDepthConnectivityAtlas` — `4,110` LoC, `671` decls, `100.0%` computable, `79.7%` choice-free):** Directed (`stConnFn`) and undirected (`undirSTConnFn`) `s-t` connectivity inside non-uniform `InMonotoneNL ⊆ mNC^2` (`stConnFamily_in_mNL`, `undirSTConnFamily_in_mNL`), Savitch `≤ Nat.clog 2 n * (Nat.clog 2 n + 1) (+ 1)` monotone formula upper bounds (`savitchDirFormula`, `savitchUndirFormula`), monotone KW path--cut game duality (`SolvesDirPathCut`, `SolvesUndirPathCut`, `monotone_formula_depth_ge_pathCut_cc`, `stConn_monoFormula_to_dirPathCut`, `undirSTConn_monoFormula_to_undirPathCut`), deterministic `PathCutDARTState` interval-halving round elimination (`kw_pathCut_round_elimination`, `kw_pathCut_omega_log_sq`), unconditional `(Nat.log 2 N)^2 ≤ 5202 * depth` (`N ≥ 2^47`) and `N^(Nat.log 2 N / 67626) ≤ monoLeafSize φ` (`N ≥ 2^52`) lower bounds for both directed and undirected `s-t` connectivity (`stConn_not_in_mNC1`, `undirSTConn_not_in_mNC1`, `stConn_separates_mNC1_from_mNL`, `undirSTConn_separates_mNC1_from_mNL`), and the unified `monotone_depth_connectivity_grand_atlas`.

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

See [`ARTIFACT_MAP.md`](ARTIFACT_MAP.md) for the exact correspondence between paper claims and Lean 4 declarations (including the complete inventory of all `23` `noncomputable` declarations).

## AI Authorship Disclosure

Formalization, proof engineering, and manuscript drafting were conducted with AI-agent assistance acting on Josh Liebow-Feeser's behalf under human architectural direction and automated Lean 4 kernel verification (`Lean.collectAxioms`, zero `sorry`, zero custom axioms).
