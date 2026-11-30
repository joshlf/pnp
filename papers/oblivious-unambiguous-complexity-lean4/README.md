# Uniform Input-Oblivious and Unambiguous Complexity Hierarchies on Clocked Turing Machines in Lean 4

- **Author:** Josh Liebow-Feeser (`hello@joshlf.com`)
- **Target Venues:** CCC / STOC / FOCS / ITP / CPP
- **Lean 4 Source Repository:** `https://github.com/joshlf/pnp` (audited snapshot commit `a67333c`, Lean `v4.34.0`)

## Overview

This directory contains the LaTeX source, bibliography, artifact correspondence map, and compiled PDF for *Uniform Input-Oblivious and Unambiguous Complexity Hierarchies on Clocked Turing Machines in Lean 4*, grounded in 24 kernel-audited Lean 4 modules (`67,024` lines of code, `10,408` declarations, `853` exported, `1,011` [`9.7%`] empty axiom closure `#[]`, `8,586` [`82.5%`] choice-free, `10,396/10,408` [`99.88%`] computable, `12` `noncomputable`, `0` `sorry`, `0` custom axioms):

1. **Uniform Input-Oblivious Lattice & Ultimate Karp–Lipton Collapse (`UniformOMCollapseCore`, `UniformOMLattice`, `UniformOMCollapse` — `9,410` LoC, `2,003` decls, `100.0%` computable):** Single-program clocked `BinaryMachine` definitions of `ONP`, `prONP`, `OMA`, `OMIN`, `OM`, `OM_OGTD`, and `O₂^p = ONP^{prONP}`, physical circuit evaluation (`evalCircuitProg`) and `SAT` downward self-reduction (`satSelfReduceProg`), Hirsch–Volkovich (`TR26-328`) and Hirsch–Volkovich–Williams (`TR26-250`) ultimate Karp–Lipton collapse `NP ⊆ P/poly → PH ⊆ OM` (`uniform_bm_ultimate_karp_lipton_collapse_to_OM`), weight-2/1 Adleman derandomization `OMA ⊆ P/poly`, and the computable finite-window dichotomy (`constructive_uniform_bm_om_window_dichotomy`).
2. **Input-Oblivious Unambiguous Classes, Single-Query Reductions, & `SOUP` Lowness (`UniformOUPCore`, `UniformOUHHierarchy`, `UniformOUHCollapse`, `UniformOUHMainTheorems` — `13,341` LoC, `2,353` decls, `100.0%` computable):** Uniform clocked `BinaryMachine` and `ClockedOracleMachine` formalization of `UP`, `OUP`, `prOUP`, and `SOUP = OUP ∩ coOUP` (`oup_containment_lattice`), `SOUP` self-lowness `OUP^{SOUP} = OUP` and `SOUP^{SOUP} = SOUP` (`TR26-352` Prop. 6.6(2)), and single-query promise-to-language equivalences `OUP^{prOUP[1]} = OUP^{OUP[1]}` and `UP^{prUP[1]} = UP^{UP[1]}` (`TR26-352` Thm. 6.5).
3. **`OUH` Tally/Parallel Collapse & Canonical `OGTD[NP] = P/OptP` (`UniformOUHTallyCollapse`, `UniformOUHTallyClosure`, `UniformOUHCanonicalCollapse`, `UniformOUHCanonicalOptP`, `UniformOUHCanonicalEquiv` — `16,013` LoC, `2,276` decls, `2,271` computable, `5` `noncomputable`):** Proposition 2.6 (`P^T = P_∥^T` and `T ∈ ONP` for tally `NP` sets), `OUH ⊆ P^{TALLY ∩ NP}` (`Thm. 4.1`), `OUH ⊆ P_∥^{ONP}` (`Cor. 4.2`), and the canonical four-way equivalence `OGTD[NP] ↔ P/OptP ↔ OUGTD[FP^{ONP}, coONP, P] ↔ OGTD[ONP]` (`Lem. 3.1`, `Cor. 3.2`).
4. **Loose Promise-Oracle Hierarchy `OUH_•`, `OUM ⊆ OM`, `P/poly` Ceiling, & Choice-Free Window Dichotomy (`UniformOUHLoose{OptP,OptPSound,Collapse,Evaluators,TreeExtract,EvalTrees,CertStep,CertCompile,Main,Decide}`, `UniformOUHSynth`, `UniformOUHKarpLipton` — `28,260` LoC, `3,776` decls, `3,769` computable, `7` `noncomputable`):** Certified-run resolution-tree `OptP` tower compilation proving `OUH_• ⊆ P^{prOUH} ⊆ OGTD[NP]` (`Thm. 5.1`), `OUM ⊆ OM` and `OUH_• ⊆ OUM ∩ P^{ONP}` (`Cor. 5.3`), unconditional `P/poly` ceiling across all 11 uniform `OUP`/`OUH`/`OUM`/`OGTD` classes (`uniform_bm_ouh_ppoly_ceiling`, `diagonalHardLang_outside_ouh_lattice`), `satWord` / `satWordBin` Karp–Lipton bridges (`uniform_bm_np_in_ouh_collapses_ph`), and the strict `[propext, Quot.sound]` choice-free finite-window circuit dichotomy (`choice_free_oup_window_circuit_dichotomy`).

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

See [`ARTIFACT_MAP.md`](ARTIFACT_MAP.md) for the complete 1-to-1 mapping between paper claims and Lean 4 declarations.

## AI Authorship Disclosure

Formalization, proof engineering, and manuscript drafting were conducted with AI-agent assistance acting on Josh Liebow-Feeser's behalf under human architectural direction and automated Lean 4 kernel verification (`Lean.collectAxioms`, `Lean.isNoncomputable`, zero `sorry`, zero custom axioms).
