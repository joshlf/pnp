# Uniform Clocked Circuit Lower Bounds, Oblivious Simulation, Random Self-Reducibility, Space-Bounded Pseudorandomness, and Classical Complexity Barriers in Lean 4

Paper 3 (v3) manuscript and verified artifact index for the Lean 4 formalization of uniform clocked `BinaryMachine` circuit lower bounds (`MA/1`, `E^{prMA}`, `Sigma_3^E`, `Sigma_3^p`, `S_2^p`, `O_2^p`, `Sigma_2^p`), input-oblivious collapse (`OM`), Gutfreund–Shaltiel–Ta-Shma SAT refuters, binary-indexed SAT equivalence, machine-grounded Aaronson–Wigderson algebrization, Aydınlıoğlu–Bach symmetric affine relativization, and coefficient-space algebraic natural proofs, extended in v3 with seven four-module pillars:

1. Pippenger–Fischer (1979) oblivious `O(T log T)` simulation and `TIME(T) ⊆ SIZE(O(T log T))`.
2. Feigenbaum–Fortnow (1993) random self-reducibility, `AM/poly ∩ coNP/poly` containment, and the conditional `PH ⊆ Sigma_3^p` collapse (`Sigma_2^p` under uniform query mass).
3. Nisan–Zuckerman (1996) space-bounded pseudorandomness: leftover hash lemma, block-source extraction, Nisan's `O(S log R)` generator, and an `O(S)`-seed generator against width-`2^S` read-once branching programs.
4. Razborov (1989) limits of the method of approximations: `(16n+8)` distributional and `208(n+1)^2` covering ceilings for every non-monotone model.
5. Razborov (1990) matrix-rank barrier: `rank(A) ≤ 4n · maxLitRank(A)` over every field, with Khrapchenko and monotone escapes.
6. Håstad–Goldmann (1991) and Razborov–Wigderson (1993) depth-3 threshold lower bounds, reaching `N^{Ω(log N)}` for `MAJ ∘ SYM ∘ AND`.
7. Krause–Waack (1995) variation ranks with Forster's (2002) sign-rank bound: `2^{n/2}` lower bounds for inner product against arbitrary-weight `THR ∘ SYM` and unconditional depth-2 separations.

- **Target venues:** ITP / CPP / ECCC
- **Grounded public repository commit:** [`joshlf/pnp`](https://github.com/joshlf/pnp) at commit `78b7ac602be5a29e25ec366b43977247794e56bf` (Lean `v4.34.0`)
- **Modules audited:** 63 published Lean 4 modules (`141,795` LoC, `24,872` declarations, `19,285` choice-free [`77.5%`], `24,804` computable [`99.73%`], `68` `noncomputable`, `0` `sorry`s, `0` custom axioms; 35 modules from v2 plus 28 new modules with `31,246` LoC and `5,035` declarations)
- **Modeling boundaries:** listed in Section 17 of `main.tex` (fixed-address oblivious cell programs in place of literal two-tape machines; non-uniform `AM/poly` for general random self-reductions; finite branching-program models for space-bounded derandomization; symmetric-difference error sets; submodular-only scope of the `4n` ceiling; polynomially bounded top weights for depth-3 threshold bounds)
- **Key files:**
  - `main.tex` — LaTeX manuscript source
  - `references.bib` — Verified BibTeX bibliography
  - `Makefile` — Reproducible `pdflatex` + `bibtex` build
  - `main.pdf` — Compiled PDF
  - `ARTIFACT_MAP.md` — One-to-one mapping from paper claims to verified Lean 4 declarations, per-module metrics, and the full `noncomputable` inventory

## Building

```bash
make clean && make
```

## Artifact Verification

From the root of [`joshlf/pnp`](https://github.com/joshlf/pnp):

```bash
./scripts/check.sh
```

*Authored by an AI agent acting on joshlf's behalf.*
