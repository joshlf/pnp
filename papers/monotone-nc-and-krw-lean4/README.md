# Monotone NC Hierarchy Separations, Formula Balancing, and the Karchmer--Raz--Wigderson Composition Program in Lean 4

- **Author:** Josh Liebow-Feeser (`hello@joshlf.com`)
- **Lean 4 Source Repository:** `https://github.com/joshlf/pnp` (Lean `v4.34.0`, `autoImplicit = false`, `warningAsError = true`)

## Overview

This directory contains the LaTeX manuscript, bibliography, artifact correspondence map, and compiled PDF for *Monotone NC Hierarchy Separations, Formula Balancing, and the Karchmer--Raz--Wigderson Composition Program in Lean 4*, covering 10 kernel-audited modules (`17,770` lines of code, `3,880` declarations, `3,146` [`81.1%`] choice-free, `3,880/3,880` [`100.0%`] computable, `0` `noncomputable`, `0` `sorry`, `0` custom axioms):

1. **Monotone Karchmer--Wigderson, `CLIQUE` Bounds, & Approximation Barriers (`MonotoneKWAndRazborovBarrier.lean`, `3,487` LoC):** Erdős--Rado sunflower lemma, Razborov--Alon--Boppana `2^Ω(n^{1/8})` lower bound, choice-free monotone KW depth duality, exponential `DAGRes` Clique--Coloring bounds, and an explicit formal barrier showing parity linear interpolation breaks monotone lattice approximation under negation.
2. **Spira Formula Balancing (`SpiraFormulaBalancing.lean`, `1,960` LoC):** Verified shared centroid-balancing infrastructure (`depth ≤ 6 log2(|φ|+2) + 4`, quartic size blowup) with `[propext, Quot.sound]` Bonet--Buss Frege equivalence derivations.
3. **Raz--McKenzie Lifting & Monotone `NC` Hierarchy (`MonotoneNCHierarchy{Core,Separations}`, `PyramidPebblingAndDARTCore`, `RazMcKenzieLiftingTheorem` — `4,699` LoC):** Non-uniform `mNC^i`, `mNC`, `mP`, `mNL`, monotone Savitch `mNL ⊆ mNC^2`, deterministic pure-integer `DARTState` central-moment density lifting over `PyrGen(h, M^5)`, and strict separations `mNC^i ⊊ mNC^{i+1}`, `mNC ⊊ mP`, and `mNL ⊊ mP`.
4. **KRW Composition Program & Non-Monotone Obstructions (`KRWBlockCompositionCore`, `UniversalRelationKRWLowerBound`, `MultiplexorAndKRWToPNotInNC1`, `KRWMonotoneVsNonMonotoneBarrier` — `7,624` LoC):** Choice-free non-monotone KW depth and leaf-size dualities, `NC^1 = PolyLeafDeMorgan`, Khrapchenko's `parity ⋄ parity` bound, GMWW18 `t`-agreeing matrix bounds over `GaloisField 2 n` for `R_g ⋄ U_n` and `U_m ⋄ U_n`, universal multiplexor (`muxLanguage ∈ NC^1`), clocked `BinaryMachine` `krwIteratedTarget ∈ InBM_P` giving conditional `KRWConjecture → P ⊄ NC^1` and superpolynomial formula size, and explicit `OR_2 ⋄ XOR_2` conflicting-block and negation-cancellation obstructions.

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
