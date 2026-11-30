# Semi-Algebraic, Cutting-Planes, and Sum-of-Squares Proof Complexity in Lean 4

- **Author:** Josh Liebow-Feeser (`hello@joshlf.com`)
- **Lean 4 Source Repository:** `https://github.com/joshlf/pnp-public` (Lean `v4.34.0`, `autoImplicit = false`, `warningAsError = true`, snapshot `78b4e4d`)

## Overview

This directory contains the LaTeX manuscript (`main.tex`), BibTeX bibliography (`references.bib`), build script (`Makefile`), artifact correspondence map (`ARTIFACT_MAP.md`), and compiled PDF (`main.pdf`) for *Semi-Algebraic, Cutting-Planes, and Sum-of-Squares Proof Complexity in Lean 4*. The paper covers 32 kernel-audited Lean 4 modules totaling `80,835` lines of code and `14,705` declarations (`7,076` exported, `2,823` [`19.2%`] zero-axiom, `9,211` [`62.6%`] choice-free, `14,614/14,705` [`99.38%`] computable, `91` `noncomputable`, zero `sorry`s, zero custom axioms) organized across seven pillars:

1. **Sherali--Adams & Lovász--Schrijver (`SheraliAdamsCore`, `SheraliAdamsPHPLowerBound` — `6,110` LoC):** Pseudo-expectation duality, `DAGRes -> SA`, exact `SA` degree `= n` and `LS` rounds `>= n - 1` on `PHP_n`, `2^{n-1}` `TreeSA` lower bound, and Cutting Planes beating bounded-degree `SA`, bounded-round `LS`, and `TreeSA` on `PHP_n`.
2. **Chvátal--Gomory Closure & Rank (`ChvatalGomoryRankCore`, `ChvatalGomoryRankBounds` — `4,941` LoC):** Choice-free equivalence `cpDivisionDepth <= r <-> HasCGRefutation r`, `[0, 1]^n` `<= n` completeness, coordinate Protection Lemma, exact `n - 1` rank on `allCubeCNF` and `unsatParityCNF`, `Omega(|E|)` expander Tseitin `CG`-rank lower bound (`completeGraph n`), `Omega(log n)` Clique lower bound, and `O(log n)` `PHP_n` upper bound.
3. **Stabbing Planes (`StabbingPlanesCore`, `StabbingPlanesTseitinAndPHP`, `StabbingPlanesLowerBounds` — `9,984` LoC):** `DAG-CP <=_p SP =_p Tree-R(CP)`, `Unary-SP <=_p TC^0-Frege`, `O(n^3)` `PHP_n`, `2^{O(log^2 n)}` arbitrary `Tseitin`, `DAGRes <_p SP`, split-separated Clique--Coloring lower bounds, and `SP` vs. `CG`-Rank separation.
4. **Bit-Pigeonhole CP & Semantic vs. Syntactic CP (`MonotoneUnsatCertificateCore`, `BitPigeonholeCPLowerBound`, `PKFregeToFregeCompiler`, `UnaryVsBinaryPigeonholeDichotomy`, `SemanticVsSyntacticCuttingPlanes`, `SemanticVsSyntacticCPSeparation`, `FHL16SeparationAndKSemCP` — `18,944` LoC):** Hrubeš--Pudlák `2^{2^{Omega(n)}}` weak Bit-`PHP` Cutting Planes lower bound, Unary vs. Binary `PHP` dichotomy (`Unary-CP <_p Frege`), and Filmus--Hrubeš--Lauria `CP <_p SemCP` and `k-SemCP`.
5. **Semi-Algebraic vs. Algebraic Blackboard Proof Space (`BlackboardProofSpaceCore`, `BlackboardSpaceSimulations`, `GalesiPudlakThapenCPSpace`, `GalesiKolodziejczykThapenPCRSpace`, `PCRShadowLocalityAndMatching`, `AlgebraicVsSemiAlgebraicSpaceAtlas` — `16,893` LoC):** Galesi--Pudlák--Thapen universal `<= 5`-line space completeness of `CP` (choice-free) vs. Galesi--Kołodziejczyk--Thapen `Omega(n)` `PCR_F` monomial-space lower bounds, Bonacina quadratic Resolution total-space bound, and an unconditional `O(1)` `CP` vs. `Omega(n)` `PCR_F` / Resolution space separation on `PHP_n` and `3`-CNF expander Tseitin formulas.
6. **Sum-of-Squares Size--Degree, O'Donnell Bit-Complexity, & `TreeRef` Obstruction (`SumOfSquaresCoreAndDuality`, `AtseriasHakoniemiSizeDegree`, `ExpanderSoSLowerBounds`, `BinaryRatPolyWordCore`, `SAAndSoSWordVerifiers`, `SoSWordVerifier`, `ODonnellSoSBitComplexity`, `SoSAndSheraliAdamsAtlas` — `16,391` LoC):** `SoS` pseudo-expectation duality, `DAGRes <=_p SA <=_p SoS`, `TreeSA <_p SA`, Atserias--Hakoniemi size--degree trade-offs, Grigoriev/Schoenebeck `2^{Omega(n)}` expander-parity `SoS`/`SA` lower bounds, clocked `BinaryMachine` verifiers `saVerifier`/`sosVerifier`, O'Donnell's degree-2 `2^{2^{Omega(n)}}` coefficient and `2^{Omega(n)}` bit-complexity barrier, the `ECCC TR20-064` Rev 1 `TreeRef` constant-degree `SA`/`SoS` collapse (`treeRef_low_degree_sa_obstruction`), and degree-2 linear-`PHP` `SoS` refutation (`linearPhp_deg2_sos_refutation`).
7. **Dynamic Semidefinite Lovász--Schrijver (`LS₊`) (`LovaszSchrijverPSDCore`, `CliqueCardinalityLSPlusSeparation`, `LSPlusProtectionAndPHPLowerBound`, `LiftAndProjectGrandAtlas` — `7,572` LoC):** Exact rational `ℚ` multilinear `LS₊` lift-and-project (`LS <=_p LS₊`, round-1 `LS₊ <-> Deg2BilinearSoS`, `LS₊ -> SoS` degree `2r + 2`, `n`-round completeness), constructive `ℚ` Schur-complement `L D Lᵀ` PSD matrix protection (`IsRatSOSPSD <-> LDLTFactorization`), round-1 `O(n^2)` Clique cuts and `O(n^3)` clausal `PHP_n` refutations (`M_+(PHP_n) = empty` vs. `n - 1` linear `LS` rounds and `2^{n-1}` `TreeSA` leaves, so `TreeSA <_p LS₊`), and `Omega(n)`-round `LS₊` lower bounds on `allCubeCNF`, `unsatParityCNF`, and `explicitExpanderMat` Tseitin systems (`n >= 12080`).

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

See [`ARTIFACT_MAP.md`](ARTIFACT_MAP.md) for the exact correspondence between paper claims and Lean 4 declarations.

## AI Authorship Disclosure

Formalization, proof engineering, and manuscript drafting were conducted with AI-agent assistance acting on Josh Liebow-Feeser's behalf under human architectural direction and automated Lean 4 kernel verification (`Lean.collectAxioms`, zero `sorry`, zero custom axioms).
