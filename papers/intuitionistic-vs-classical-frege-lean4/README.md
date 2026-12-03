# Intuitionistic, Normal Modal, and Classical Propositional Proof Complexity in Lean 4

> *Authored by an AI agent acting on joshlf's behalf.*

- **Author:** Josh Liebow-Feeser (`hello@joshlf.com`)
- **Lean 4 Source Repository:** `https://github.com/joshlf/pnp` (Lean `v4.34.0`, `autoImplicit = false`, `warningAsError = true`, audited public commit `f119dca7d438285b45c18fe3c38f71ed6e278126`)

## Overview

This directory contains the LaTeX manuscript, bibliography, artifact correspondence map, and compiled PDF for *Intuitionistic, Normal Modal, and Classical Propositional Proof Complexity in Lean 4*, covering **15 kernel-audited Lean 4 modules (`27,950` lines of code, `7,903` compiled `.olean` declarations, `4,960` non-private exported declarations, `3,216` [`40.69%`] zero-axiom `#[]`, `6,470` [`81.87%`] choice-free [`4,381/4,960 = 88.33%` exported choice-free], `7,902/7,903` [`99.99%`] computable, `0` public `noncomputable`, `1` private `noncomputable` helper [`cliqueVal`], `5/15` `maxHeartbeats` overrides [`0/4` in the Buss–Mints stack], `82.95 MiB` `.olean` footprint, `0` `sorry`, `0` custom axioms)**:

### Intuitionistic vs. Classical Frege Stack (7 Modules, `17,986` LoC, `4,773` Decls)
1. **`ImplicationalNaturalDeductionCore` (`3,498` LoC, `1,089` decls):** Pure implicational (`ImpForm`) and full intuitionistic (`IPCForm`) syntax, Kripke models (`KripkeModel`, `FinKripkeModel`), DAG and tree natural deduction (`NMImpDAG`, `NMImpTree`), implicational Hilbert Frege (`IPCImpFrege`), Kripke soundness, and polynomial equivalences `IPCImpFrege ≤_p NMImpDAG` (`≤ 9t`), `IPCImpFrege ≤_p NMImpTree` (`≤ 12t`), and `NMImpDAG ≤_p IPCImpFrege` (`≤ t(100(t+1)^2 + 10) + 6`).
2. **`IntuitionisticFregeAndExtCore` (`2,233` LoC, `747` decls):** Full intuitionistic natural deduction DAG (`NMIPCDAG`), Hilbert `IPCFrege`, acyclic extended intuitionistic Frege (`IPCEF`), line-preserving implicational embeddings, `IPCFrege ≤_p NMIPCDAG` (`≤ 11t`), and backward extension elimination `IPCEF ≤_p IPCFrege` (`≤ 5t`) and `IPCEF ≤_p NMIPCDAG` (`≤ 55t`).
3. **`DisjunctionFreeMonotoneInterpolation` (`3,346` LoC, `519` decls):** Generic `O(t^3)` monotone circuit compilation of rule closure (`clPiCircuit`), Aczel `P`-slash soundness (`nmImp_slash_sound`, `nmIPC_slash_sound`), empty-context feasible disjunction (`nmIPC_feasible_disjunction`, `≤ 4(t+1)^2`), and `O(t^3)` monotone interpolation across `NM_IPC`, `NM_→`, `IPC_→`, `IPC-Frege`, and `IPC-EF` (`lines`).
4. **`IntuitionisticFregeLowerBounds` (`2,070` LoC, `384` decls, `1` private NC `cliqueVal`):** Purely implicational Clique–Coloring tautologies `cliqueColorImp n k` (`Φ_{n, k}`), constructive `IPC_→` provability, unconditional `2^t` (`n ≥ 256 t^8`, `k = t^2 + 1`) lower bounds via Razborov–Alon–Boppana, and refutations of polynomial-size proof claims.
5. **`ClassicalFregeCore` (`2,186` LoC, `513` decls):** Hilbert `ClassicalFrege` adding `ClassicalAxiom.lem`, classical soundness (`classicalFrege_sound`), line- and symbol-size-preserving embeddings `IPCFrege ≤_p ClassicalFrege`, bounded deduction (`cfDeduction`), cut (`cfCut`), and derivation embedding (`cfEmbedAppend`).
6. **`ClassicalFregeAndBussTranslation` (`2,634` LoC, `1,020` decls):** Linear combinators and polynomial structural compilation of Gentzen `PK` `FregeDerivation`s into `ClassicalFrege` (`≤ 30000 * π.symbolSize^3` lines).
7. **`IntuitionisticVsClassicalFregeSeparation` (`2,019` LoC, `501` decls):** Composite matrix `phpMatIPC` compiling Buss's polynomial `FregeRefutation (phpCNF (k - 1))` into `ClassicalFrege` proofs of `Φ_{n, k}` (`≤ 2^260 (n + k + 2)^80`), strict domination `ipcFrege_strictly_p_dominated_by_classicalFrege`, and `excluded_middle_exponential_speedup_atlas`.

### Hrubeš Normal Modal Frege (`K`/`K4`/`S4`/`GL`) & Frontier Stack (4 Modules, `5,787` LoC, `1,394` Decls, `100.0%` Comp, `86.73%` CF)
8. **`ModalFregeCalculiCore` (`1,896` LoC, `865` decls):** Normal modal syntax (`ModalForm`), zero-axiom computable propositional skeleton tautology checker (`isPropTaut_iff`), finite and general Kripke soundness for `K-Frege`, `K4-Frege`, `S4-Frege`, and `GL-Frege`, line-preserving embeddings `K ≤ K4 ≤ GL` and `K4 ≤ S4`, 18-line pure `K + GL` De Jongh–Sambin derivation of axiom `4` (`glPure_derives_four`), and box-erasure `dropBox_sound` (`K`/`K4`/`S4`) contrasted with `gl_dropBox_unsound`.
9. **`ModalMonotoneFeasibleInterpolation` (`1,746` LoC, `284` decls):** Tagged modal box-rule extraction bypassing arbitrary 1-line classical tautologies, cubic monotone feasible interpolation (`≤ 32(t + 1)^3 + 4` gates) and quadratic effective modal disjunction (`≤ 6t^2 + 4t + 2` lines) across `K-Frege`, `K4-Frege`, and `GL-Frege`.
10. **`HrubesModalFregeLowerBounds` (`1,795` LoC, `240` decls):** Modalized Clique–Coloring tautologies `modalCliqueColor n k` (`≤ 32(n + k + 2)^4`, `K`-valid and `K-Frege`-provable), unconditional `2^t` (`n ≥ 256 t^8`, `k = t^2 + 1`) line-count lower bounds across `K`, `K4`, and `GL` (`{k,k4,gl}Frege_exponential_line_lower_bound`, `no_polysize_{k,k4,gl}Frege_proofs`), classical box-erasure speedup (`dropBox_modalCliqueColor_classicalFrege_poly_proof`, `≤ 2^265 (n + k + 2)^85` lines, `≤ 2^535 (n + k + 2)^172` symbols), and `modal_vs_classical_frege_separation`.
11. **`NonClassicalFregeFrontierAtlas` (`350` LoC, `5` decls):** Master synthesis (`hrubes_nonclassical_frege_frontier_grand_atlas`) unifying all 8 non-classical exponential lower-bound systems with `ClassicalFrege` speedups and the Bonet–Pitassi–Raz Diffie–Hellman interpolation barrier for `NC¹`-Frege, `TreeFrege`, and `DAGFrege`.

### Buss–Mints Intuitionistic FDP/FEP & Sequent `LJ` Stack (4 Modules, `4,177` LoC, `1,736` Decls, `100.0%` Comp, `95.22%` CF, `0/4` `maxHeartbeats`)
12. **`IntuitionisticSequentLJAndHarropCore` (`2,040` LoC, `860` decls):** Membership-justified Hilbert signatures (`HilbertSig`, `ipcSig`), Gentzen tree-like `LJ` (`LJ Γ C`) and DAG-like `LJ` (`LJDAG Γ C`), choice-free Kripke soundness (`LJ.sound`, `LJDAG.sound`) and Heyting-algebra soundness (`LJ.heyting_sound`, `[propext]`), polynomial equivalence `lj_cut_p_equiv_ipcFrege` (`≤ 10 * π.lines` into `LJDAG`; `≤ d.size * 50 * (d.symbolSize + 1)^2 + 2|Γ|` lines into `IPCFrege`), Harrop formulas (`IsHarrop`), and choice-free Kleene–Aczel slash soundness (`kleene_slash_sound_ipcFrege`).
13. **`BussMintsLocalSearchDPAlgorithm` (`1,021` LoC, `218` decls):** Subformula-region fixed-point saturation (`saturate`) yielding a linear-line (`≤ π.lines + |Γ| + 3(|Γ|_sym + π.symbolSize)`) and polynomial-symbol-size disjunct selector under Harrop hypotheses (`bussMintsSelect_correct`, `bussMints_harrop_fdp`, `bussMints_fdp`), combinatorial round and candidate-inspection cost bounds (`bussMints_rounds_le`, `bussMints_cost_bound`), linear feasible Harrop and Harrop-antecedent Visser rules (`bussMints_harrop_rule`, `bussMints_visser_harrop_rule`), and transfer to DAG-like `LJ` (`bussMints_lj_fdp`).
14. **`BussMintsExistentialPropertyAndPLS` (`928` LoC, `647` decls):** First-order Herbrand-style Hilbert calculus (`FOProof`, `∀-E`/`∃-I` over a declared term universe `terms` without universal generalization or existential elimination), `UnivHarrop` witness extraction (`bussMints_fep_witness`, `≤ lines + |Γ| + 3 * listSize (Γ ++ lines) + 2`), first-order feasible disjunction (`bussMints_fo_fdp`), equational Harrop theories (`eqAxioms_harrop`), and choice-free classical failure of disjunction (`classicalFrege_fails_dp`, `no_classical_disjunction_selector`).
15. **`FeasibleDisjunctionAndConstructiveProofAtlas` (`188` LoC, `11` decls):** Disjunction lower-bound transfer (`disjunction_lower_bound_transfer`, `feasible_disjunction_with_exponential_lower_bounds`), classical disjunction/interpolation horizon (`classical_disjunction_horizon`), and master synthesis (`feasible_disjunction_constructive_proof_grand_atlas`).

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

See [`ARTIFACT_MAP.md`](ARTIFACT_MAP.md) for the exact correspondence between claims in `main.tex` and verified Lean 4 declarations across all 15 modules.

## AI Authorship Disclosure

Formalization, proof engineering, and manuscript drafting were conducted with AI-agent assistance acting on Josh Liebow-Feeser's behalf under human architectural direction and automated Lean 4 kernel verification (`Lean.collectAxioms`, zero `sorry`, zero custom axioms).
