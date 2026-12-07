/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BijectivePebbleGameAndCountingLogicCore
import PNP.AtseriasManevaSAToCountingLogicSandwich
import PNP.AtseriasManevaCFISheraliAdamsLowerBound
import PNP.ResolutionWidthGameAndSAAtlas
import PNP.SoSAndSheraliAdamsAtlas

/-!
# Sherali–Adams Relaxations, Counting Logic `C^k`, Weisfeiler–Leman, & CFI Lower-Bound Atlas

This capstone module synthesizes the four-module mechanization of Albert Atserias and Elitza Maneva,
*"Sherali–Adams Relaxations and Indistinguishability in Counting Logics"* (*SIAM J. Comput.*
42(1):112–137, 2013, `doi:10.1137/120867834`), uniting finite-model-theoretic counting logics,
Hella's bijective pebble game, `k`-dimensional oblivious Weisfeiler–Leman color refinement, the
level-`k` Sherali–Adams LP sandwich theorem, and unconditional linear `Ω(N)` lower bounds on
explicit unlabeled Cai–Fürer–Immerman (`CFI`) graphs, alongside our published semi-algebraic and
existential-pebble-game atlases (`PNP.ResolutionWidthGameAndSAAtlas`, `PNP.SoSAndSheraliAdamsAtlas`):

1. **Pillar I — Three-Way Finite-Model-Theoretic Equivalence (`Section 1`):**
   - Exact equivalence `CountingLogicEquiv G H k ↔ DuplicatorWinsBijPebble G H k ↔
     KWLIndistinguishable G H k` (`countingLogic_bijPebble_kwl_equiv`), backed by computable
     Scott–Hintikka characteristic formulas (`evalCfg_charFormula_iff`) and exact round-by-round
     `k-OWL` color characterization (`wlColor_eq_iff_duplicatorWinsRounds`).

2. **Pillar II — Atserias–Maneva Sherali–Adams ↔ Counting Logic Sandwich & `graphIsoCNF` Bridge
   (`Section 2`):**
   - Exact equivalence `Nonempty (SALevelSolution G H k) ↔ DuplicatorWinsBijPebble G H k ↔
     CountingLogicEquiv G H k ↔ KWLIndistinguishable G H k`, proved in Direction 1 via Hall's
     marriage / Birkhoff–von Neumann positive-bijection extraction on doubly-stochastic rational
     matrices (`doubly_stochastic_has_pos_bijection`) and in Direction 2 via uniform orbit
     averaging (`bijPebble_implies_saLevel`).
   - Exact `±1` sandwich for the linear matrix-commutation relaxation `SALinearIsoSolution`
     (`AX = XB`): `Nonempty (SALinearIsoSolution G H (k + 1)) → CountingLogicEquiv G H k` and
     `CountingLogicEquiv G H (k + 1) → Nonempty (SALinearIsoSolution G H k)`.
   - Propositional `graphIsoCNF G H : CNF (n * n)` faithfulness (`graphIsoCNF_sat_iff_iso`,
     `graphIsoCNF_unsat_iff_not_iso`), `BlockConsistentLocalDist` lifting to
     `SAPseudoExpectation (k - 1) (graphIsoCNF G H)` (`saLevel_gives_saPseudoExpectation`), and the
     propositional degree lower-bound bridge `bijPebble_blocks_saProof`.

3. **Pillar III — Unconditional Linear `Ω(N)` CFI Sherali–Adams, `DAGRes`, `C^{Ω(N)}`, &
   `Ω(N)-WL` Lower Bounds (`Section 3`):**
   - Over the 3-regularized explicit expander `explicitCubicExpander n := cubicGraph
     (explicitMGTGraph n)` (`M ≤ 26 * n`), the unlabeled non-isomorphic CFI graph pair
     `(cfiExpanderGraph0 n, cfiExpanderGraph1 n)` on `N = cfiNumV (explicitCubicExpander n)`
     vertices (`0 < N ≤ 182 * n`, `k = n / 256`, hence `N ≤ 46592 * (k + 1)` for every `n ≥ 256`)
     satisfies:
     - strict non-isomorphism `IsEmpty (GraphIso G₀ G₁)` against all unlabeled bijections
       (`3 ≠ 5` degree separation, edge-twin matching, 3-edge uniqueness, and global `𝔽₂` parity),
     - `(graphIsoCNF G₀ G₁).Unsatisfiable`,
     - `DuplicatorWinsBijPebble G₀ G₁ k`, `CountingLogicEquiv G₀ G₁ k`,
       `KWLIndistinguishable G₀ G₁ k`,
     - `Nonempty (SALevelSolution G₀ G₁ k)`, `Nonempty (SALinearIsoSolution G₀ G₁ (k - 1))`, and
       `Nonempty (SAPseudoExpectation (k - 1) (graphIsoCNF G₀ G₁))`,
     - `∀ π : SAProof (graphIsoCNF G₀ G₁), k ≤ π.degree` (unconditional linear `Ω(N)`
       Sherali–Adams degree lower bound), and
     - `∀ π : DAGResProof (graphIsoCNF G₀ G₁), k - 1 ≤ π.width` (via `dagResToSA`).

4. **Pillar IV — Cross-Atlas Synthesis with Existential Pebble Games, `SA`, & `SoS` (`Section 4`):**
   - Unites Atserias–Maneva's bijective `k`-pebble game / `C^k` / `k-OWL` / `SA_k` Graph Isomorphism
     hierarchy with Atserias–Dalmau's existential `(k + 1)`-pebble game / Resolution width duality
     (`resolution_width_pebble_and_sa_atlas`) and the semi-algebraic size–degree–bit-complexity
     atlas (`sos_sherali_adams_tradeoff_and_bit_complexity_atlas`).

## Indexing, Constant, & Scope Notes

- **Oblivious `k-WL` (`k-OWL`) vs. Folklore `k-WL`:** `KWLIndistinguishable G H k` formalizes
  oblivious `k`-dimensional Weisfeiler–Leman (`k-OWL`) over `k`-tuples, which matches `C^k` and
  Hella's Bijective `k`-Pebble Game at the exact same index `k` (corresponding to folklore
  `(k - 1)`-WL for `k ≥ 2`, following Grohe and Otto 2015).
- **Exact vs. `±1` Sherali–Adams Levels:** `SALevelSolution G H k` (local pseudo-distributions over
  partial bijections of size `≤ k` supported on partial isomorphisms) is exactly equivalent to `C^k`
  at level `k`, while the linear matrix-commutation system `SALinearIsoSolution G H k` (`AX = XB`)
  sandwiches `C^k` within `±1` level (`SALinearIso_{k+1} → C^k → SALinearIso_{k-1}`).
- **Explicit Linear Constant:** The CFI expander construction achieves `k = n / 256` on
  `N ≤ 182 * n` vertices (`N ≤ 46592 * (k + 1)` for `n ≥ 256`), giving an explicit unconditional
  linear ratio `Ω(N)` without optimizing the leading constant.
- **Relationship to Atserias–Hakoniemi Size–Degree Trade-offs:** `graphIsoCNF G₀ G₁` has `N^2`
  variables and `SA` degree `Ω(N) = Ω(√(N^2))`, sitting right at the square-root threshold of
  `sa_degree_to_saSize_lb` (`2 ^ Ω((d - k)^2 / n_vars)`); exponential `2 ^ Ω(n)` `SA` and `SoS`
  size lower bounds over `O(n)` variables are provided alongside via `explicitExpanderMat` in
  `PNP.SoSAndSheraliAdamsAtlas`.
- **Axioms & Scope Boundaries:** All four modules use only standard Lean axioms
  `[propext, Classical.choice, Quot.sound]`; `PNP.BijectivePebbleGameAndCountingLogicCore` has 100%
  computable definitions, while `Classical.choose` is used in Hall/Birkhoff–von Neumann extraction
  and robber-escape witnesses in Modules 2–3. Graph Isomorphism quasipolynomial upper bounds and
  Sum-of-Squares degree bounds on CFI graphs are outside the scope of this four-module chain.

## References

- Albert Atserias and Elitza Maneva (2013), *Sherali–Adams relaxations and indistinguishability in
  counting logics*, SIAM J. Comput. 42(1):112–137 (`doi:10.1137/120867834`).
- Jin-Yi Cai, Martin Fürer, and Neil Immerman (1992), *An optimal lower bound on the number of
  variables for graph identification*, Combinatorica 12(4):389–410.
- Lauri Hella (1996), *Logical hierarchies in PTIME*, Information and Computation 129(1):1–19.
- Martin Grohe and Martin Otto (2015), *Pebble games and linear equations*, J. Symb. Log.
  80(3):797–823.
- Albert Atserias and Víctor Dalmau (2008), *A combinatorial characterization of resolution width*,
  J. Comput. System Sci. 74(3):323–334.
- Albert Atserias and Tuomas Hakoniemi (2021), *Size–degree trade-offs for Sums-of-Squares and
  Positivstellensatz proofs*, SIAM J. Comput. 50(5):1596–1623.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.SheraliAdamsCountingLogicAtlas

open PNP.FiniteSearch
open PNP.GraphOrderingPrincipleCore
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.SheraliAdamsCore
open PNP.SheraliAdamsPHPLowerBound
open PNP.SumOfSquaresCoreAndDuality
open PNP.ExistentialPebbleConsistencyCore
open PNP.AtseriasDalmauWidthDuality
open PNP.BerkholzResolutionWidthHardness
open PNP.BijectivePebbleGameAndCountingLogicCore
open PNP.AtseriasManevaSAToCountingLogicSandwich
open PNP.AtseriasManevaCFISheraliAdamsLowerBound
open PNP.ResolutionWidthGameAndSAAtlas
open PNP.SoSAndSheraliAdamsAtlas
open PNP.BinaryRatPolyWordCore
open PNP.SAAndSoSWordVerifiers
open PNP.SoSWordVerifier
open PNP.ODonnellSoSBitComplexity
open PNP.TreeRefAndBlockDegreeLB
open PNP.ExtendedFregeTFNPWitnessing (f2MatVec)
open PNP.ABSRWGenerator (explicitExpanderMat)
open PNP.SATCertificate hiding Word
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.PudlakCuttingPlanesLowerBound
open PNP.MonotoneCircuitFromResolutionLB
open PNP.GGKSResolutionLifting

/-! ## Section 1: Pillar I — Finite-Model-Theoretic Core (`C^k ↔ BijPebble_k ↔ k-OWL`) -/

/-- **Pillar I — Three-Way Equivalence Between Counting Logic `C^k`, Hella's Bijective `k`-Pebble
Game, and `k`-Dimensional Oblivious Weisfeiler–Leman (`am13_pillar1_counting_pebble_wl_equiv`):**
For every `n, k : Nat` and simple graphs `G, H : SimpleGraphSpec n`:
1. `CountingLogicEquiv G H k ↔ DuplicatorWinsBijPebble G H k`,
2. `DuplicatorWinsBijPebble G H k ↔ KWLIndistinguishable G H k`,
3. Round-by-round Scott–Hintikka characteristic formulas certify `evalCfg H (charFormula G k r a) b
   = true ↔ DuplicatorWinsRounds G H k r (combineCfg a b)` on all domain-matched configurations,
4. Round-by-round `k-OWL` colors certify `wlColor G k r a = wlColor H k r b ↔
   DuplicatorWinsRounds G H k r (tupleConfig a b)` on all `k`-tuples. -/
theorem am13_pillar1_counting_pebble_wl_equiv :
    (∀ {n : Nat} (G H : SimpleGraphSpec n) (k : Nat),
      (CountingLogicEquiv G H k ↔ DuplicatorWinsBijPebble G H k) ∧
      (DuplicatorWinsBijPebble G H k ↔ KWLIndistinguishable G H k)) ∧
    (∀ {n k : Nat} (r : Nat) (G H : SimpleGraphSpec n) {a b : OneCfg n k},
      SameDom a b →
      (evalCfg H (charFormula G k r a) b = true ↔
        DuplicatorWinsRounds G H k r (combineCfg a b))) ∧
    (∀ {n k : Nat} (r : Nat) (G H : SimpleGraphSpec n) (a b : Fin k → Fin n),
      wlColor G k r a = wlColor H k r b ↔
        DuplicatorWinsRounds G H k r (tupleConfig a b)) :=
  ⟨fun {_} G H k => countingLogic_bijPebble_kwl_equiv G H k,
   fun {_ _} r G H {_ _} hdom => evalCfg_charFormula_iff r G H hdom,
   fun {_ _} r G H a b => wlColor_eq_iff_duplicatorWinsRounds r G H a b⟩

/-! ## Section 2: Pillar II — Atserias–Maneva Sherali–Adams Sandwich & Propositional CNF Bridge -/

/-- `graphIsoCNF G H` is unsatisfiable if and only if `G` and `H` are non-isomorphic. -/
theorem graphIsoCNF_unsat_iff_not_iso {n : Nat} (G H : SimpleGraphSpec n) :
    (graphIsoCNF G H).Unsatisfiable ↔ IsEmpty (GraphIso G H) := by
  constructor
  · intro huns
    refine ⟨fun e => ?_⟩
    obtain ⟨a, ha⟩ := (graphIsoCNF_sat_iff_iso G H).mpr ⟨e⟩
    rw [huns a] at ha
    cases ha
  · intro hne a
    cases hev : (graphIsoCNF G H).eval a with
    | false => rfl
    | true =>
        obtain ⟨e⟩ := (graphIsoCNF_sat_iff_iso G H).mp ⟨a, hev⟩
        exact False.elim (hne.false e)

/-- **Pillar II — Atserias–Maneva Sherali–Adams ↔ Counting Logic Sandwich & Propositional `SA`
Bridge (`am13_pillar2_sa_counting_sandwich_and_cnf_bridge`):**
Bundles:
1. Hall / Birkhoff–von Neumann positive-bijection extraction for rational doubly-stochastic matrices
   (`doubly_stochastic_has_pos_bijection`),
2. The exact equivalence `Nonempty (SALevelSolution G H k) ↔ DuplicatorWinsBijPebble G H k ↔
   CountingLogicEquiv G H k ↔ KWLIndistinguishable G H k`,
3. The `±1` sandwich for the linear matrix-commutation system `SALinearIsoSolution` (`AX = XB`):
   `SALinearIso_{k+1} → C^k` and `C^{k+1} → SALinearIso_k`,
4. Propositional `graphIsoCNF G H` faithfulness (`sat ↔ iso` and `unsat ↔ non-iso`),
5. Lifting any `SALevelSolution G H k` (`n ≥ 1`, `k ≥ 1`) to `SAPseudoExpectation (k - 1)
   (graphIsoCNF G H)` and blocking every propositional `SAProof (graphIsoCNF G H)` of degree `< k`.
-/
theorem am13_pillar2_sa_counting_sandwich_and_cnf_bridge :
    (∀ {n : Nat} (M : Fin n → Fin n → ℚ),
      (∀ u v, 0 ≤ M u v) →
      (∀ u, (∑ v : Fin n, M u v) = 1) →
      (∀ v, (∑ u : Fin n, M u v) = 1) →
      ∃ f : FinBij n, ∀ u : Fin n, 0 < M u (f.toFun u)) ∧
    (∀ {n : Nat} (G H : SimpleGraphSpec n) (k : Nat),
      (Nonempty (SALevelSolution G H k) ↔ DuplicatorWinsBijPebble G H k) ∧
      (Nonempty (SALevelSolution G H k) ↔ CountingLogicEquiv G H k) ∧
      (Nonempty (SALevelSolution G H k) ↔ KWLIndistinguishable G H k) ∧
      (Nonempty (SALinearIsoSolution G H (k + 1)) → CountingLogicEquiv G H k) ∧
      (CountingLogicEquiv G H (k + 1) → Nonempty (SALinearIsoSolution G H k))) ∧
    (∀ {n : Nat} (G H : SimpleGraphSpec n),
      ((∃ a : Assignment (n * n), (graphIsoCNF G H).eval a = true) ↔ Nonempty (GraphIso G H)) ∧
      ((graphIsoCNF G H).Unsatisfiable ↔ IsEmpty (GraphIso G H))) ∧
    (∀ {n k : Nat}, 0 < n → 1 ≤ k → ∀ {G H : SimpleGraphSpec n},
      DuplicatorWinsBijPebble G H k →
      Nonempty (SAPseudoExpectation (k - 1) (graphIsoCNF G H)) ∧
      ∀ π : SAProof (graphIsoCNF G H), k ≤ π.degree) := by
  refine ⟨fun {_} M hnn hrow hcol => doubly_stochastic_has_pos_bijection M hnn hrow hcol,
    fun {_} G H k => atserias_maneva_sandwich_theorem G H k,
    fun {_} G H => ⟨graphIsoCNF_sat_iff_iso G H, graphIsoCNF_unsat_iff_not_iso G H⟩,
    fun {_ _} hn hk {_ _} hwin => ?_⟩
  obtain ⟨S⟩ := bijPebble_implies_saLevel hwin
  exact ⟨⟨saLevel_gives_saPseudoExpectation hn hk S⟩,
    fun π => bijPebble_blocks_saProof hn hk hwin π⟩

/-! ## Section 3: Pillar III — Unconditional Linear `Ω(N)` CFI Lower Bounds -/

/-- For every `n ≥ 256`, `graphIsoCNF (cfiExpanderGraph0 n) (cfiExpanderGraph1 n)` is unsatisfiable
yet admits a level-`(n / 256 - 1)` propositional Sherali–Adams pseudo-expectation. -/
theorem cfi_graphIso_unsat_and_pseudoExpectation (n : Nat) (hn : 256 ≤ n) :
    let G₀ := cfiExpanderGraph0 n (by omega)
    let G₁ := cfiExpanderGraph1 n (by omega)
    (graphIsoCNF G₀ G₁).Unsatisfiable ∧
    Nonempty (SAPseudoExpectation (n / 256 - 1) (graphIsoCNF G₀ G₁)) := by
  intro G₀ G₁
  obtain ⟨hpos, _, _, hne_iso, hwin, _, _, hsa, _, _⟩ :=
    atserias_maneva_cfi_linear_sa_lower_bound n hn
  obtain ⟨S⟩ := hsa
  have hk_pos : 1 ≤ n / 256 := by omega
  exact ⟨(graphIsoCNF_unsat_iff_not_iso G₀ G₁).mpr hne_iso,
    ⟨saLevel_gives_saPseudoExpectation hpos hk_pos S⟩⟩

/-- Every `DAGResProof` refutation of `graphIsoCNF (cfiExpanderGraph0 n) (cfiExpanderGraph1 n)`
(`n ≥ 256`) requires linear width `≥ n / 256 - 1 = Ω(N)`, via `dagResToSA` and the linear
Sherali–Adams degree lower bound. -/
theorem cfi_graphIso_dagRes_width_lb (n : Nat) (hn : 256 ≤ n) :
    let G₀ := cfiExpanderGraph0 n (by omega)
    let G₁ := cfiExpanderGraph1 n (by omega)
    ∀ π : DAGResProof (graphIsoCNF G₀ G₁), n / 256 - 1 ≤ π.width := by
  intro G₀ G₁ π
  obtain ⟨_, _, _, _, _, _, _, _, _, hsa_lb⟩ := atserias_maneva_cfi_linear_sa_lower_bound n hn
  have hsim := (dagRes_le_p_sa_le_p_sos.1 π).2.1
  have hdeg := hsa_lb (dagResToSA π)
  omega

/-- **Pillar III — Unconditional Linear `Ω(N)` CFI Sherali–Adams, `DAGRes`, `C^{Ω(N)}`, &
`Ω(N)-WL` Lower Bounds (`am13_pillar3_cfi_linear_lower_bounds`):**
For every `n ≥ 256`, the explicit unlabeled simple CFI graph pair `(G₀, G₁)` on
`N = cfiNumV (explicitCubicExpander n)` vertices (`0 < N ≤ 182 * n`, `k = n / 256 ≥ 1`,
`N ≤ 46592 * (k + 1)`) satisfies all 10 unconditional separation and lower-bound properties. -/
theorem am13_pillar3_cfi_linear_lower_bounds (n : Nat) (hn : 256 ≤ n) :
    let G₀ := cfiExpanderGraph0 n (by omega)
    let G₁ := cfiExpanderGraph1 n (by omega)
    let k := n / 256
    0 < cfiNumV (explicitCubicExpander n) ∧
    cfiNumV (explicitCubicExpander n) ≤ 182 * n ∧
    cfiNumV (explicitCubicExpander n) ≤ 46592 * (k + 1) ∧
    IsEmpty (GraphIso G₀ G₁) ∧
    (graphIsoCNF G₀ G₁).Unsatisfiable ∧
    DuplicatorWinsBijPebble G₀ G₁ k ∧
    CountingLogicEquiv G₀ G₁ k ∧
    KWLIndistinguishable G₀ G₁ k ∧
    Nonempty (SALevelSolution G₀ G₁ k) ∧
    Nonempty (SALinearIsoSolution G₀ G₁ (k - 1)) ∧
    Nonempty (SAPseudoExpectation (k - 1) (graphIsoCNF G₀ G₁)) ∧
    (∀ π : SAProof (graphIsoCNF G₀ G₁), k ≤ π.degree) ∧
    (∀ π : DAGResProof (graphIsoCNF G₀ G₁), k - 1 ≤ π.width) := by
  intro G₀ G₁ k
  obtain ⟨hpos, hle, hlin, hne_iso, hwin, hck, hkwl, hsa, hlin_sa, hsa_lb⟩ :=
    atserias_maneva_cfi_linear_sa_lower_bound n hn
  obtain ⟨hunsat, hpe⟩ := cfi_graphIso_unsat_and_pseudoExpectation n hn
  have hdag_w := cfi_graphIso_dagRes_width_lb n hn
  exact ⟨hpos, hle, hlin, hne_iso, hunsat, hwin, hck, hkwl, hsa, hlin_sa, hpe, hsa_lb, hdag_w⟩

/-! ## Section 4: Pillar IV — Grand Sherali–Adams, Counting Logic, & Pebble-Game Atlas -/

/-- **Grand Sherali–Adams, Counting Logic `C^k`, Weisfeiler–Leman, & Pebble-Game Proof-Complexity
Atlas (`sherali_adams_counting_logic_grand_atlas`):**
Master five-pillar synthesis uniting our Atserias–Maneva (2013) mechanization (Modules 1–3) with
the published Atserias–Dalmau existential-pebble / Resolution-width atlas
(`PNP.ResolutionWidthGameAndSAAtlas`) and the Sherali–Adams / Sum-of-Squares size–degree–bit
atlas (`PNP.SoSAndSheraliAdamsAtlas`):
1. **Pillar I — Finite-Model-Theoretic Core:** Exact 3-way equivalence
   `C^k ↔ BijPebble_k ↔ k-OWL` (`am13_pillar1_counting_pebble_wl_equiv`).
2. **Pillar II — Atserias–Maneva Sandwich & Propositional `SA` Bridge:** Exact `SALevelSolution_k`
   equivalence, `±1` `SALinearIsoSolution` sandwich, `graphIsoCNF` faithfulness, and
   `SAPseudoExpectation` degree lower-bound bridge (`am13_pillar2_sa_counting_sandwich_and_cnf_bridge`).
3. **Pillar III — Unconditional Linear `Ω(N)` CFI Graph Isomorphism Lower Bounds:** Explicit
   unlabeled non-isomorphic CFI graphs (`N ≤ 182 * n`, `k = n / 256`, `N ≤ 46592 * (k + 1)`)
   fooling `BijPebble_k`, `C^k`, `k-OWL`, `SALevelSolution_k`, `SALinearIsoSolution_{k-1}`, and
   `SAPseudoExpectation (k - 1)`, forcing `k ≤ π.degree` for all `SAProof (graphIsoCNF G₀ G₁)` and
   `k - 1 ≤ π.width` for all `DAGResProof (graphIsoCNF G₀ G₁)` (`am13_pillar3_cfi_linear_lower_bounds`).
4. **Pillar IV — Existential Pebble Games, Atserias–Dalmau Resolution Width, `PHP_n`, & Grid
   Tseitin (`resolution_width_pebble_and_sa_atlas`):** Contrasts the bijective `k`-pebble game
   characterizing `C^k` and `SA_k` on Graph Isomorphism with the existential `(k + 1)`-pebble game
   characterizing narrow Resolution width and `KConsistencyFamily` on general CNFs.
5. **Pillar V — Semi-Algebraic Proof Hierarchy, Atserias–Hakoniemi Trade-offs, & Verifier
   Complexity (`sos_sherali_adams_tradeoff_and_bit_complexity_atlas`):** Unites `DAGRes ≤_p SA ≤_p
   SoS`, `TreeSA ⊊_p SA`, linear-axiom degree-`2` `SoS` `PHP` vs. degree-`n` CNF `SA` `PHP`,
   Atserias–Hakoniemi size–degree trade-offs and `2 ^ Ω(n)` expander `SA`/`SoS` size lower bounds,
   clocked binary verifiers (`saVerifier`, `sosVerifier`), O'Donnell `SoS` bit-complexity, and the
   `TreeRef` low-degree collapse obstruction. -/
theorem sherali_adams_counting_logic_grand_atlas :
    -- Pillar I: Three-way equivalence C^k <-> BijPebble_k <-> k-OWL
    ((∀ {n : Nat} (G H : SimpleGraphSpec n) (k : Nat),
      (CountingLogicEquiv G H k ↔ DuplicatorWinsBijPebble G H k) ∧
      (DuplicatorWinsBijPebble G H k ↔ KWLIndistinguishable G H k)) ∧
     (∀ {n k : Nat} (r : Nat) (G H : SimpleGraphSpec n) {a b : OneCfg n k},
      SameDom a b →
      (evalCfg H (charFormula G k r a) b = true ↔
        DuplicatorWinsRounds G H k r (combineCfg a b))) ∧
     (∀ {n k : Nat} (r : Nat) (G H : SimpleGraphSpec n) (a b : Fin k → Fin n),
      wlColor G k r a = wlColor H k r b ↔
        DuplicatorWinsRounds G H k r (tupleConfig a b))) ∧
    -- Pillar II: Atserias–Maneva Sandwich Theorem & Propositional SA Bridge
    ((∀ {n : Nat} (G H : SimpleGraphSpec n) (k : Nat),
      (Nonempty (SALevelSolution G H k) ↔ DuplicatorWinsBijPebble G H k) ∧
      (Nonempty (SALevelSolution G H k) ↔ CountingLogicEquiv G H k) ∧
      (Nonempty (SALevelSolution G H k) ↔ KWLIndistinguishable G H k) ∧
      (Nonempty (SALinearIsoSolution G H (k + 1)) → CountingLogicEquiv G H k) ∧
      (CountingLogicEquiv G H (k + 1) → Nonempty (SALinearIsoSolution G H k))) ∧
     (∀ {n : Nat} (G H : SimpleGraphSpec n),
      ((∃ a : Assignment (n * n), (graphIsoCNF G H).eval a = true) ↔ Nonempty (GraphIso G H)) ∧
      ((graphIsoCNF G H).Unsatisfiable ↔ IsEmpty (GraphIso G H))) ∧
     (∀ {n k : Nat}, 0 < n → 1 ≤ k → ∀ {G H : SimpleGraphSpec n},
      DuplicatorWinsBijPebble G H k →
      Nonempty (SAPseudoExpectation (k - 1) (graphIsoCNF G H)) ∧
      ∀ π : SAProof (graphIsoCNF G H), k ≤ π.degree)) ∧
    -- Pillar III: Unconditional Linear Ω(N) Unlabeled CFI Lower Bounds
    (∀ (n : Nat) (hn : 256 ≤ n),
      let G₀ := cfiExpanderGraph0 n (by omega)
      let G₁ := cfiExpanderGraph1 n (by omega)
      let k := n / 256
      0 < cfiNumV (explicitCubicExpander n) ∧
      cfiNumV (explicitCubicExpander n) ≤ 182 * n ∧
      cfiNumV (explicitCubicExpander n) ≤ 46592 * (k + 1) ∧
      IsEmpty (GraphIso G₀ G₁) ∧
      (graphIsoCNF G₀ G₁).Unsatisfiable ∧
      DuplicatorWinsBijPebble G₀ G₁ k ∧
      CountingLogicEquiv G₀ G₁ k ∧
      KWLIndistinguishable G₀ G₁ k ∧
      Nonempty (SALevelSolution G₀ G₁ k) ∧
      Nonempty (SALinearIsoSolution G₀ G₁ (k - 1)) ∧
      Nonempty (SAPseudoExpectation (k - 1) (graphIsoCNF G₀ G₁)) ∧
      (∀ π : SAProof (graphIsoCNF G₀ G₁), k ≤ π.degree) ∧
      (∀ π : DAGResProof (graphIsoCNF G₀ G₁), k - 1 ≤ π.width)) ∧
    -- Pillar IV: Existential Pebble Games, Atserias–Dalmau Width Duality, & SA Sandwich
    ((∀ (n k : Nat) (F : CNF n),
      (HasNarrowWidthRefutation F k ↔ SpoilerWinsPebbleGame F (k + 1)) ∧
      (HasNarrowWidthRefutation F k ↔ IsEmpty (KConsistencyFamily F (k + 1))) ∧
      (SpoilerWinsPebbleGame F (k + 1) ↔
        SpoilerWinsInRounds F (k + 1) (2 ^ (k + 1) * binomLe n (k + 1)) = true) ∧
      (allPartAssignsLe n (k + 1)).length ≤ 2 ^ (k + 1) * binomLe n (k + 1)) ∧
     (∀ (n k : Nat) (F : CNF n), cnfWidth F ≤ k →
      (Nonempty (SAPseudoExpectation (k + 1) F) → Nonempty (KConsistencyFamily F (k + 1))) ∧
      (Nonempty (KConsistencyFamily F (k + 1)) ↔ ¬ HasNarrowWidthRefutation F k) ∧
      (HasNarrowWidthRefutation F k →
        (∃ σ : SAProof F, σ.denom = 1 ∧ σ.degree ≤ k + 1) ∧
        IsEmpty (SAPseudoExpectation (k + 1) F)))) ∧
    -- Pillar V: Semi-Algebraic Hierarchy, Expander 2^Ω(n) SA/SoS Bounds, & Clocked Verifiers
    ((∀ n : Nat,
      (∃ π : LinearPHPSoSRefutation n,
        π.degree ≤ 2 ∧ π.termCount ≤ 8 * (n + 1) ^ 3 ∧ (phpCNF n).Unsatisfiable) ∧
      (∀ π : SAProof (phpCNF n), n ≤ π.degree) ∧
      (∃ π : SAProof (phpCNF n),
        π.degree = n ∧ π.denom = 1 ∧ π.termCount ≤ 2 * (n + 1) ^ 3 ∧
        π.size ≤ 64 * (n + 1) ^ 4) ∧
      (∀ T : TreeSAProof (phpCNF n), 2 ^ (n - 1) ≤ T.leaves ∧ 2 ^ (n - 1) ≤ T.size)) ∧
     (∃ C : Nat, 1 ≤ C ∧ ∀ (n : Nat) (_hn : C ≤ n) (b : Fin (2 * n) → Bool),
      (∀ x : Fin n → Bool, f2MatVec (explicitExpanderMat n) x ≠ b) →
      (f2LinearSystemCNF (explicitExpanderMat n) b).Unsatisfiable ∧
      (∀ π : SoSProof (f2LinearSystemCNF (explicitExpanderMat n) b),
        2 ^ (n / C) ≤ π.monomialSize ∧ 2 ^ (n / C) ≤ π.size) ∧
      (∀ π : SAProof (f2LinearSystemCNF (explicitExpanderMat n) b),
        2 ^ (n / C) ≤ π.termCount ∧ 2 ^ (n / C) ≤ π.size))) := by
  obtain ⟨_, hs2, hcnf2, hsa2⟩ := am13_pillar2_sa_counting_sandwich_and_cnf_bridge
  obtain ⟨had1, _, _, hsa3, _⟩ := resolution_width_pebble_and_sa_atlas
  obtain ⟨hphp5, _, ⟨_, _, hexp5⟩, _⟩ := sos_sherali_adams_tradeoff_and_bit_complexity_atlas
  exact ⟨am13_pillar1_counting_pebble_wl_equiv,
    ⟨hs2, hcnf2, hsa2⟩,
    fun n hn => am13_pillar3_cfi_linear_lower_bounds n hn,
    ⟨had1, hsa3⟩,
    ⟨hphp5, hexp5⟩⟩

end PNP.SheraliAdamsCountingLogicAtlas
