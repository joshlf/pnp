# Monotone NC Hierarchy Separations, Formula Balancing, and Communication Lifting in Lean 4

- **Author:** Josh Liebow-Feeser (`hello@joshlf.com`)
- **Lean 4 Source Repository:** `https://github.com/joshlf/pnp` (Lean `v4.34.0`, `autoImplicit = false`, `warningAsError = true`, snapshot `b1859d1`)

*Authored by an AI agent acting on joshlf's behalf.*

## Overview

This directory contains the LaTeX manuscript, bibliography, artifact correspondence map, and compiled PDF for *Monotone NC Hierarchy Separations, Formula Balancing, and the Karchmer--Raz--Wigderson Composition Program in Lean 4* (v3), covering 18 kernel-audited modules (`31,899` lines of code, `6,332` declarations, `4,340` exported, `2,221` [`35.1%`] zero-axiom, `4,828` [`76.2%`] choice-free, `6,309/6,332` [`99.64%`] computable, `23` `noncomputable`, `0` `sorry`, `0` custom axioms):

1. **Monotone Karchmer--Wigderson, `CLIQUE` Bounds, & Approximation Barriers (`MonotoneKWAndRazborovBarrier.lean`, `3,487` LoC):** Erdős--Rado sunflower lemma, Razborov--Alon--Boppana `2^Ω(n^{1/8})` lower bound, choice-free monotone KW depth duality, exponential `DAGRes` Clique--Coloring bounds, and an explicit formal barrier showing parity linear interpolation breaks monotone lattice approximation under negation.
2. **Spira Formula Balancing (`SpiraFormulaBalancing.lean`, `1,960` LoC):** Verified shared centroid-balancing infrastructure (`depth ≤ 6 log2(|φ|+2) + 4`, quartic size blowup) with `[propext, Quot.sound]` Bonet--Buss Frege equivalence derivations.
3. **Raz--McKenzie Lifting & Monotone `NC` Hierarchy (`MonotoneNCHierarchy{Core,Separations}`, `PyramidPebblingAndDARTCore`, `RazMcKenzieLiftingTheorem` — `4,699` LoC):** Non-uniform `mNC^i`, `mNC`, `mP`, `mNL`, monotone Savitch `mNL ⊆ mNC^2`, deterministic pure-integer `DARTState` central-moment density lifting over `PyrGen(h, M^5)`, and strict separations `mNC^i ⊊ mNC^{i+1}`, `mNC ⊊ mP`, and `mNL ⊊ mP`.
4. **KRW Composition Program & Non-Monotone Obstructions (`KRWBlockCompositionCore`, `UniversalRelationKRWLowerBound`, `MultiplexorAndKRWToPNotInNC1`, `KRWMonotoneVsNonMonotoneBarrier` — `7,623` LoC):** Choice-free non-monotone KW depth and leaf-size dualities, `NC^1 = PolyLeafDeMorgan`, Khrapchenko's `parity ⋄ parity` bound, GMWW `t`-agreeing matrix bounds over `GaloisField 2 n` for `R_g ⋄ U_n` and `U_m ⋄ U_n`, universal multiplexor (`muxLanguage ∈ NC^1`), clocked `BinaryMachine` `krwIteratedTarget ∈ InBM_P` giving conditional `KRWConjecture → P ⊄ NC^1` and superpolynomial formula size, and explicit `OR_2 ⋄ XOR_2` conflicting-block and negation-cancellation obstructions.
5. **Deficiency Calculus, Semi-Monotone GMWW Composition, Dinur--Meir Top-Down Formula Bounds, & KRW Atlas (`PredictabilityAndDeficiencyCore`, `SemiMonotoneKRWComposition`, `DinurMeirTopDownFormulaDepth`, `KRWFormulaDepthHorizonAtlas` — `7,345` LoC):** Finite-domain rectangular min-entropy deficiency calculus and predictable-block conditioning; monotone leaf-count KW duality and Spira balancing (`≤ 4 log2(L) + 5`); unconditional GMWW lower bounds for semi-monotone `mKW(f) ⋄ U_k` and deficiency-based non-monotone `KW(f) ⋄ U_k`; arbitrary outer `f` composition with `PARITY_k` and sharp `OR_2 ⋄ XOR_2` bounds (`L ≥ 8`, `D ≥ 3`); Dinur--Meir `TopDownPotential`, arbitrary-`(f, g)` compositional Khrapchenko, variable-restriction shrinkage, noise-resilient `f ⋄ PARITY_k` bounds, and `KRWGMWWHorizonAtlas`.
6. **DAG-Like GGKS Communication Lifting, Monotone Circuits, & Unified Atlas (`RectangleDAGCore`, `GGKSResolutionLifting`, `MonotoneCircuitFromResolutionLB`, `CommunicationLiftingGrandAtlas` — `6,785` LoC, `1,411` decls, `99.93%` computable):** Exact equivalences `RectDAG ↔ MonotoneCircuit` and `TriangleDAG ↔ MonotoneRealCircuit` alongside `CPProof` / degree-`≤ 1` `MultiSimplexDAG` extraction; pure-finite GGKS density-restoring partition and Bob fiber cleanup compiling narrow `RectDAG`s for `liftedSearchCNF F (M^5)` into bounded-width `DAGResProof` (`ggks_rectDAG_width_simulation`, `ggks_rectDAG_size_lb_from_res_width`); unconditional exponential monotone circuit lower bounds (`monotoneCircuit_exp_lb_from_res_width`) on lifted 4D grid Tseitin, `PHP_n`, and ABSRW boundary expanders; Cutting Planes and degree-`≤ 1` `MultiSimplexDAG` lifting (`ggks_cp_size_lb_from_res_width`, `liftedTseitin_cp_exp_lb`, `liftedPHP_cp_exp_lb`); and the unified `communication_lifting_grand_atlas`.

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
