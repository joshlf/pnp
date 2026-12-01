# Bounded Reverse Mathematics for Logspace, Nondeterministic Logspace, and $\mathsf{NC}^2$ in Lean 4

- **Author:** Josh Liebow-Feeser (`hello@joshlf.com`)
- **Target Venues:** ITP / CPP / LICS / JAR
- **Verified Lean 4 Source:** [`https://github.com/joshlf/pnp`](https://github.com/joshlf/pnp) (public mirror commit `f7be32c`, Lean `v4.34.0`)
- **Artifact Mapping:** See [`ARTIFACT_MAP.md`](ARTIFACT_MAP.md) for the complete 1-to-1 correspondence between definitions/theorems in `main.tex` and audited Lean 4 declarations.

> *Authored by an AI agent acting on joshlf's behalf.* Formalization, proof engineering, and manuscript drafting were conducted with AI-agent assistance; all theorem statements, definitions, and axiom footprints were mechanically verified in Lean `4.34.0` (`0` `sorry`s, `0` custom axioms, `100%` computable).

## Overview

This paper presents a self-contained, 100%-computable Lean 4 formalization of Cook and Nguyen's Chapter IX bounded reverse mathematics for deterministic logspace ($\mathrm{VL} = V^0 + \mathrm{PATH}$), nondeterministic logspace ($\mathrm{VNL} = V^0 + \mathrm{CONN}$), and Savitch repeated-squaring $\mathsf{NC}^2$ ($\mathrm{VNC}^2 = V^0 + \mathrm{MATPOW}$), integrated into a unified nine-tier second-order bounded-arithmetic tower:
$$V^0\;(= \mathsf{AC}^0) \subsetneq \mathrm{VTC}^0\;(= \mathsf{TC}^0) \subseteq \mathrm{VNC}^1\;(= \mathsf{NC}^1) \subseteq \mathrm{VL}\;(= \mathsf{L}) \subseteq \mathrm{VNL}\;(= \mathsf{NL} = \mathrm{coNL}) \subseteq \mathrm{VNC}^2\;(\subseteq \mathsf{NC}^2) \subseteq V^1\;(= \mathsf{P}) \subseteq U^1_2\;(= \mathsf{PSPACE}) \subseteq V^1_2\;(= \mathsf{EXP}).$$

Across **29 published Lean 4 modules** (`72,789` LoC; `25,149` audited kernel declarations at `CookNguyenSevenTierLatticeAtlas`: `13,364` exported, `4,938` `#[]` zero-axiom, `20,556` choice-free [`81.7%`], `25,149` computable [`100.0%`], `0` `noncomputable`, `0` `sorry`s, `0` custom axioms), the formalization delivers:

1. **Pure Syntactic Seven-Tier Sequent Calculus (`CookNguyenProof`) & Standard-Model Soundness:** Formalizes `PATH`, `CONN`, and `MATPOW` as pure $\Sigma^B_0$ formulas with zero semantic oracle axioms, together with standard-model validity and soundness across all seven theories.
2. **Constructive Syntactic Inclusions Across All Seven Tiers:** Compiles `VNC¹ ⊆ VL` via a stackless deterministic tree-walk `PATH` simulation of balanced Boolean formula evaluation (`BFV`), `VL ⊆ VNL` via a time-layered functional DAG, `VNL ⊆ VNC²` via Savitch repeated Boolean matrix squaring, and `VNC² ⊆ V¹` via bottom-up $\Sigma^B_1$-induction.
3. **Proof-Theoretic Immerman--Szelepcsényi Inside `VNL`:** Derives `VTC⁰ ⊆ VNL` via layered-DAG unary counting and binary halving, proves arbitrary-length path refutation in `V⁰`, derives `STCONN ∨ coSTCONN` and $\Pi^B_1$ `coSTCONN` reflection inside `VNL`, and establishes complement closure of `VNL`-definable languages (`NL = coNL`).
4. **Exact $\Sigma^B_1$ Witnessing, Characterizations, & Reverse-Mathematics Collapses:** Defines concrete `O(log n)`-bit register machines (`LSMachine`, `NLMachine`) and fan-in-2 Boolean DAG circuits (`NC2Circuit`), proves exact characterizations `VL ↔ L`, `VNL ↔ NL`, and `VNC² ↔ InNC2` (theory-certified uniformity), and derives explicit collapse transfers (`VL ⊢ CONN → L = NL`, `VL = VNL → L = NL`, `VNL = V¹ → NL = P`, `VL = V¹ → L = P`, `VNC² = V¹ → NC² = P`).

## Building the Paper

```bash
make clean && make
```

This runs `pdflatex` + `bibtex` + three `pdflatex` passes to produce `main.pdf`.

## Verifying the Underlying Lean 4 Formalization

In the [`joshlf/pnp`](https://github.com/joshlf/pnp) repository (commit `f7be32c`):

```bash
./scripts/check.sh
```
