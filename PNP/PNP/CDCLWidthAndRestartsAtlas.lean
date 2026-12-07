/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CDCLClauseLearning1UIPCore
import PNP.AFTBoundedWidthCDCLSimulation
import PNP.AFTBoundedTreeWidthAndRestartBounds
import PNP.CDCLRestartsEquivDAGRes
import PNP.BranchWidthResolutionDichotomyAtlas
import PNP.ProofAutomatabilityAlgorithmsAtlas

/-!
# Capstone Atlas: `CDCL` Clause-Learning, Bounded-Width Resolution, Treewidth, & Restarts

This capstone module synthesizes our full formalization of Atserias, Fichte, & Thurley (*JAIR*
40:353–373, 2011) and Pipatsrisawat & Darwiche (*AIJ* 175(2):512–525, 2011) with the surrounding
proof-complexity infrastructure (`CDCL+Restarts ≡_p DAGRes`, the 6-tier SAT-solver lattice, the
Alekhnovich–Razborov branchwidth dichotomy, and the automatability vs. `NP`-hardness atlas):

1. **Asserting Clause-Learning & RUP Absorption Engine (`Section 1`):**
   - `cdcl_asserting_learning_and_rup_core_synthesis` unites implication-graph acyclicity and
     level-unique decisions (`trailWF_implication_acyclic`, `trailWF_decision_unique_at_level`),
     conflict-bounded `CDCL → DAGRes` translation (`cdclRefutation_to_dagRes_conflicts`),
     concrete `1-UIP` (`firstUIPScheme`) and `Last-UIP` (`lastUIPDecisionScheme`) asserting
     schemes, the `1`-empowering absorption characterization, and the universal clause-absorption
     engine (`aft_absorb_clause`) valid for EVERY `AssertingLearningScheme S`.

2. **Deterministic Guided & Oblivious Randomized Width-`k` Simulation (`Section 2`):**
   - `cdcl_bounded_width_simulation_and_random_automation` packages both:
     - deterministic guided width-`k` simulation (`aft_cdcl_simulates_width_k_det`,
       `aft_cdcl_simulates_narrowWidth_poly`) in `min (π.size) ((2n+1)^k) · k(n+1) + 1` conflicts;
     - oblivious randomized `CDCL` with restarts (`aft_random_cdcl_single_trial_hit_prob`,
       `aft_random_cdcl_expected_trials_le`, `aft_random_cdcl_width_k_prob`,
       `aft_random_cdcl_width_k_whp`, `aft_random_cdcl_automates_narrowWidth`, and
       `randomCDCLRun_valid_refutation`), proving via pure finite counting over the `(2n)^k`
       uniform decision tapes that `r * T₀` trials (`T₀ = n ^ {O(k)}`) refute any width-`k`
       unsatisfiable CNF with probability `≥ 1 - 2 ^ (-r)`.

3. **Bounded-Treewidth / CSP Upper Bounds & Unconditional `2^{Ω(n)}` Lower Bounds (`Section 3`):**
   - `cdcl_structural_upper_bounds_synthesis` collects polynomial / FPT `CDCL` upper bounds
     (guided and oblivious randomized) for bounded-branchwidth CNFs, bounded-carving-width /
     bounded-treewidth / forest / path / cycle / strip Tseitin formulas, Spoiler-winning pebble
     games (`k`-consistency), and majority / semilattice / `2-SAT` / `Horn-3-SAT` CSPs.
   - `cdcl_unconditional_exponential_lower_bounds_synthesis` collects the BSW width-to-conflict
     bridge (`bsw_width_to_cdcl_conflicts_lb`) and unconditional `2^{Ω(n)}` conflict lower bounds
     for ALL `CDCLRefutation`s (arbitrary restarts, heuristics, and learning schemes) on random
     `k`-CNF / `3`-CNF, explicit expander bijective PHP, `3D` grid and Margulis–Gabber–Galil
     expander Tseitin formulas, and explicit `Mod_2`/`Mod_3`/universal expander `k`-CNFs.

4. **Grand Synthesis Atlas (`Section 4`):**
   - `aft_cdcl_width_and_restarts_grand_atlas` connects all of the above in one theorem alongside
     `cdcl_equiv_dagRes`, `sat_solver_resolution_lattice_synthesis`,
     `alekhnovich_razborov_branchwidth_resolution_grand_atlas`, and
     `proof_automatability_algorithms_vs_hardness_atlas`.

## References

- Albert Atserias, Johannes Klaus Fichte, and Marc Thurley (2011), *Clause-learning algorithms
  with many restarts and bounded-width resolution*, J. Artif. Intell. Res. 40, 353–373.
- Knot Pipatsrisawat and Adnan Darwiche (2011), *On the power of clause-learning SAT solvers as
  resolution engines*, Artif. Intell. 175(2), 512–525.
- Michael Alekhnovich and Alexander A. Razborov (2011), *Satisfiability, branch-width and
  Tseitin tautologies*, Comput. Complexity 20(4), 649–678.
- Eli Ben-Sasson and Avi Wigderson (2001), *Short proofs are narrow — resolution made simple*,
  J. ACM 48(2), 149–169.
-/

set_option maxHeartbeats 800000

namespace PNP.CDCLWidthAndRestartsAtlas

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.CDCLAssertingLearningCore
open PNP.CDCLRestartsEquivDAGRes
open PNP.CDCLClauseLearning1UIPCore
open PNP.AFTBoundedWidthCDCLSimulation
open PNP.AFTBoundedTreeWidthAndRestartBounds
open PNP.AtseriasDalmauWidthDuality
open PNP.GraphBranchWidthAndTreeWidthCore
open PNP.CanonicalGraphWidthFamilies
open PNP.BoundedBranchWidthFPTResolution
open PNP.BranchWidthResolutionDichotomyAtlas
open PNP.CSPProofComplexityCore
open PNP.ExistentialPebbleConsistencyCore
open PNP.BerkholzResolutionWidthHardness (IsHornCNF)
open PNP.BoundedWidthCSPResolutionAndSA
open PNP.BSWWidthSizeAndExpanderRes
open PNP.BoundaryExpanderKCNFCore
open PNP.HrubesPudlakRandomCNFCPLB
open PNP.RandomKCNFExpansionConcentrationCore
open PNP.ChvatalSzemerediRandomResLB
open PNP.OntoAndBijectivePHPCore
open PNP.GraphBijectivePHPExpanderResLB
open PNP.GraphOrderingPrincipleCore
open PNP.AlekhnovichRazborovTseitinWidthLB
open PNP.SATCertificate (satWord InP)
open PNP.ProofAutomatabilityCore (Automatable)
open PNP.ProofAutomatabilityAlgorithmsAtlas

/-! ## Section 1: `1-UIP` & `Last-UIP` Asserting Clause-Learning & RUP Absorption Core -/

/-- **Pillar 1 — Asserting Clause-Learning & RUP Absorption Core Synthesis:**
combines implication-graph acyclicity and level-unique decisions, conflict-bounded
`CDCL → DAGRes` translation (`≤ cnf.length + 1 + cdclConflicts σ * (n + 1)`), the `1`-empowering
absorption characterization, and the universal bounded-conflict clause-absorption theorem
(`aft_absorb_clause`) instantiated both generically for ANY `AssertingLearningScheme S` and
concretely for `1-UIP` (`firstUIPScheme`) and `Last-UIP` (`lastUIPDecisionScheme`). -/
theorem cdcl_asserting_learning_and_rup_core_synthesis :
    (∀ {n : Nat} {db : List (Clause n)} {tr : List (TrailEntry n)},
      trailWF db tr = true →
      (∀ u v : Fin n, ImplicationEdge db tr u v → ¬ ImpReachable db tr v u) ∧
      (∀ e₁ e₂ : TrailEntry n, e₁ ∈ tr → e₂ ∈ tr →
        e₁.reason? = none → e₂.reason? = none →
        e₁.level = e₂.level → e₁ = e₂)) ∧
    (∀ {n : Nat} {cnf : CNF n} (σ : CDCLRefutation cnf),
      ∃ δ : DAGResProof cnf, δ.size ≤ cnf.length + 1 + cdclConflicts σ * (n + 1)) ∧
    (∀ {n : Nat} (db : List (Clause n)) (C : Clause n),
      UPAbsorbed db C ↔ IsAbsorbed db C ∧ ∀ l ∈ C, ¬ IsOneEmpowering db C l) ∧
    (∀ {n : Nat} (S : AssertingLearningScheme n) {db : List (Clause n)} {C : Clause n},
      IsAbsorbed db C →
      let out := aftAbsorbClause S C db
      cdclStepsValid { db := db, tr := [] } out.1 = true ∧
      (cdclExec { db := db, tr := [] } out.1).db = out.2 ∧
      (cdclExec { db := db, tr := [] } out.1).tr = [] ∧
      (∀ d ∈ db, d ∈ out.2) ∧
      cdclConflictCount out.1 ≤ clauseWidth C * (n + 1) ∧
      out.1.length ≤ clauseWidth C * (n + 1) * (n + 2) ∧
      UPAbsorbed out.2 C) ∧
    (∀ {n : Nat} {db : List (Clause n)} {C : Clause n},
      IsAbsorbed db C →
      UPAbsorbed (aftAbsorbClause (firstUIPScheme n) C db).2 C ∧
      UPAbsorbed (aftAbsorbClause (lastUIPDecisionScheme n) C db).2 C) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n db tr hwf
    exact ⟨fun _ _ => trailWF_implication_acyclic hwf, fun _ _ h1 h2 hd1 hd2 hl =>
      trailWF_decision_unique_at_level hwf h1 h2 hd1 hd2 hl⟩
  · intro n cnf σ
    exact cdclRefutation_to_dagRes_conflicts σ
  · intro n db C
    exact upAbsorbed_iff_absorbed_and_not_empowering
  · intro n S db C habs
    exact aft_absorb_clause S habs
  · intro n db C habs
    exact ⟨(aft_absorb_clause (firstUIPScheme n) habs).2.2.2.2.2.2,
      (aft_absorb_clause (lastUIPDecisionScheme n) habs).2.2.2.2.2.2⟩

/-! ## Section 2: Deterministic Guided & Oblivious Randomized Width-`k` Simulation -/

/-- **Pillar 2 — Bounded-Width `CDCL` Simulation & Oblivious Randomized Automatability:**
for ANY asserting learning scheme `S` (including `firstUIPScheme` and `lastUIPDecisionScheme`):
1. Deterministic guided `CDCL` simulates any `DAGResProof cnf` of narrow width `≤ k` in at most
   `min (π.size) ((2 * n + 1) ^ k) * (k * (n + 1)) + 1` conflicts;
2. Every `HasNarrowWidthRefutation cnf k` admits a polynomial-conflict guided `CDCL` refutation;
3. Oblivious randomized `CDCL` with restarts over uniform length-`k` decision tapes makes
   `≥ 1 / (2n)^k` expected progress per trial, has expected stopping time
   `≤ (aftMaxPot π + 1) * (2n)^k`, achieves `1 - 2 ^ (-r)` success probability in `r * T₀`
   trials (`T₀ = n ^ {O(k)}`), and yields a genuine `CDCLRefutation cnf` on every winning run. -/
theorem cdcl_bounded_width_simulation_and_random_automation :
    (∀ {n k : Nat} (S : AssertingLearningScheme n) {cnf : CNF n} (π : DAGResProof cnf),
      narrowWidth π ≤ k →
      let σ := aftGuidedCDCLRefutation S π
      cdclConflicts σ ≤ π.size * (k * (n + 1)) + 1 ∧
      cdclConflicts σ ≤ (2 * n + 1) ^ k * (k * (n + 1)) + 1 ∧
      σ.size ≤ π.size * (k * (n + 1) * (n + 2)) + (n + 1) ∧
      σ.size ≤ (2 * n + 1) ^ k * (k * (n + 1) * (n + 2)) + (n + 1)) ∧
    (∀ {n k : Nat} {cnf : CNF n},
      HasNarrowWidthRefutation cnf k →
      ∃ σ : CDCLRefutation cnf,
        cdclConflicts σ ≤ (2 * n + 1) ^ k * (k * (n + 1)) + 1 ∧
        σ.size ≤ (2 * n + 1) ^ k * (k * (n + 1) * (n + 2)) + (n + 1)) ∧
    (∀ {n k : Nat} (_ : 0 < n) (S : AssertingLearningScheme n) {cnf : CNF n}
      (π : DAGResProof cnf), narrowWidth π ≤ k → ∀ T : Nat,
      randomCDCLTotalUnrefuted S k cnf T ≤
        ((2 * n) ^ k) ^ T * ((aftMaxPot π + 1) * (2 * n) ^ k) ∧
      T * randomCDCLFailCount S k cnf T ≤
        ((aftMaxPot π + 1) * (2 * n) ^ k) * ((2 * n) ^ k) ^ T) ∧
    (∀ {n k : Nat} (_ : 0 < n) (S : AssertingLearningScheme n) {cnf : CNF n},
      HasNarrowWidthRefutation cnf k → ∀ r : Nat,
      ∃ T₀ : Nat,
        T₀ ≤ 2 * ((2 * n + 1) ^ k * k * (n + 1) + 1) * (2 * n) ^ k ∧
        2 ^ r * randomCDCLFailCount S k cnf (r * T₀) ≤ ((2 * n) ^ k) ^ (r * T₀)) ∧
    (∀ {n : Nat} (S : AssertingLearningScheme n) {cnf : CNF n} (ωs : List (List (Lit n))),
      (randomCDCLRun S cnf ωs).2.any List.isEmpty = true →
      ∃ σ : CDCLRefutation cnf,
        cdclConflicts σ ≤ ωs.length ∧ σ.size ≤ ωs.length * (n + 2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n k S cnf π hnw
    have h := aft_cdcl_simulates_width_k_det S π hnw
    exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  · intro n k cnf href
    exact aft_cdcl_simulates_narrowWidth_poly (firstUIPScheme n) href
  · intro n k hn S cnf π hnw T
    exact ⟨aft_random_cdcl_expected_trials_le hn S π hnw T,
      (aft_random_cdcl_width_k_prob hn S π hnw T).1⟩
  · intro n k hn S cnf href r
    exact aft_random_cdcl_automates_narrowWidth hn S href r
  · intro n S cnf ωs hwin
    exact randomCDCLRun_valid_refutation S ωs hwin

/-! ## Section 3: Structural Upper Bounds & Unconditional `2^{Ω(n)}` Lower Bounds -/

/-- **Pillar 3a — Bounded-Branchwidth, Treewidth, Pebble-Game, & CSP `CDCL` Upper Bounds:**
collects polynomial / FPT guided and oblivious randomized `CDCL` upper bounds across bounded-
branchwidth CNFs, bounded-treewidth / carving-width / forest / path / cycle / strip Tseitin
formulas, Spoiler-winning pebble games, and majority / semilattice / `2-SAT` / `Horn-3-SAT` /
`Horn-3-CNF` instances. -/
theorem cdcl_structural_upper_bounds_synthesis :
    (∀ {n w : Nat} (S : AssertingLearningScheme n) (F : CNF n),
      F.Unsatisfiable → HasCNFBranchWidth F w →
      let k := 3 * w / 2
      (∃ σ : CDCLRefutation F,
        cdclConflicts σ ≤ 5 * F.length * 2 ^ k * (k * (n + 1)) + 1 ∧
        cdclConflicts σ ≤ (2 * n + 1) ^ k * (k * (n + 1)) + 1) ∧
      (0 < n → ∀ r : Nat, ∃ T₀ : Nat,
        T₀ ≤ 2 * (5 * F.length * 2 ^ k * k * (n + 1) + 1) * (2 * n) ^ k ∧
        2 ^ r * randomCDCLFailCount S k F (r * T₀) ≤ ((2 * n) ^ k) ^ (r * T₀))) ∧
    (∀ (G : TseitinGraph) (charge : Fin G.numV → Bool),
      totalCharge G charge = true →
      ∀ {Δ tw : Nat}, TseitinHasMaxDeg G Δ → HasTreeWidth (tseitinToHypergraph G) tw →
      ∀ S : AssertingLearningScheme G.numE,
      let k := 3 * (Δ * max 1 (tw + 1)) / 2
      let F := tseitinCNF G charge
      (∃ σ : CDCLRefutation F,
        cdclConflicts σ ≤ 5 * G.numV * 2 ^ (Δ + k) * (k * (G.numE + 1)) + 1) ∧
      (0 < G.numE → ∀ r : Nat, ∃ T₀ : Nat,
        T₀ ≤ 2 * ((2 * G.numE + 1) ^ k * k * (G.numE + 1) + 1) * (2 * G.numE) ^ k ∧
        2 ^ r * randomCDCLFailCount S k F (r * T₀) ≤ ((2 * G.numE) ^ k) ^ (r * T₀))) ∧
    (∀ {n k : Nat} (S : AssertingLearningScheme n) {F : CNF n},
      (SpoilerWinsPebbleGame F (k + 1) ∨ IsEmpty (KConsistencyFamily F (k + 1))) →
      (∃ σ : CDCLRefutation F,
        cdclConflicts σ ≤ (2 * n + 1) ^ k * (k * (n + 1)) + 1) ∧
      (0 < n → ∀ r : Nat, ∃ T₀ : Nat,
        T₀ ≤ 2 * ((2 * n + 1) ^ k * k * (n + 1) + 1) * (2 * n) ^ k ∧
        2 ^ r * randomCDCLFailCount S k F (r * T₀) ≤ ((2 * n) ^ k) ^ (r * T₀))) ∧
    (∀ {d n : Nat} {Γ : RelTemplate d} (_ : 0 < d), HasMajority Γ →
      ∀ (I : CSPInstance Γ n), CSPUnsat I → ∀ S : AssertingLearningScheme (n * d),
      let K := max 3 Γ.maxArity * d - 1
      let F := cspToCNF I
      (∃ σ : CDCLRefutation F,
        cdclConflicts σ ≤ (2 * (n * d) + 1) ^ K * (K * (n * d + 1)) + 1) ∧
      (0 < n * d → ∀ r : Nat, ∃ T₀ : Nat,
        T₀ ≤ 2 * ((2 * (n * d) + 1) ^ K * K * (n * d + 1) + 1) * (2 * (n * d)) ^ K ∧
        2 ^ r * randomCDCLFailCount S K F (r * T₀) ≤ ((2 * (n * d)) ^ K) ^ (r * T₀))) ∧
    (∀ {d n : Nat} {Γ : RelTemplate d} (_ : 0 < d), HasSemilattice Γ →
      ∀ (I : CSPInstance Γ n), CSPUnsat I → ∀ S : AssertingLearningScheme (n * d),
      let K := max 1 Γ.maxArity * d - 1
      let F := cspToCNF I
      (∃ σ : CDCLRefutation F,
        cdclConflicts σ ≤ (2 * (n * d) + 1) ^ K * (K * (n * d + 1)) + 1) ∧
      (0 < n * d → ∀ r : Nat, ∃ T₀ : Nat,
        T₀ ≤ 2 * ((2 * (n * d) + 1) ^ K * K * (n * d + 1) + 1) * (2 * (n * d)) ^ K ∧
        2 ^ r * randomCDCLFailCount S K F (r * T₀) ≤ ((2 * (n * d)) ^ K) ^ (r * T₀))) ∧
    (∀ {n : Nat} {F : CNF n}, IsHornCNF F = true → cnfWidth F ≤ 3 → F.Unsatisfiable →
      ∀ S : AssertingLearningScheme n,
      (∃ σ : CDCLRefutation F,
        cdclConflicts σ ≤ (2 * n + 1) ^ 2 * (2 * (n + 1)) + 1) ∧
      (0 < n → ∀ r : Nat, ∃ T₀ : Nat,
        T₀ ≤ 2 * ((2 * n + 1) ^ 2 * 2 * (n + 1) + 1) * (2 * n) ^ 2 ∧
        2 ^ r * randomCDCLFailCount S 2 F (r * T₀) ≤ ((2 * n) ^ 2) ^ (r * T₀))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n w S F hu hbw
    have h := cdcl_boundedBranchWidth_ub S F hu hbw
    exact ⟨⟨h.1.choose, h.1.choose_spec.1, h.1.choose_spec.2.1⟩,
      fun hn r => let ⟨T₀, hT, _, hp⟩ := h.2 hn r; ⟨T₀, hT, hp⟩⟩
  · intro G ch hch Δ tw hdeg htw S
    have h := cdcl_boundedTreeWidth_tseitin_ub G ch hch hdeg htw S
    exact ⟨⟨h.1.choose, h.1.choose_spec.1⟩,
      fun hn r => let ⟨T₀, _, hT, hp⟩ := h.2 hn r; ⟨T₀, hT, hp⟩⟩
  · intro n k S F hwin
    have h := cdcl_pebbleGame_width_k_ub S hwin
    exact ⟨⟨h.1.choose, h.1.choose_spec.1⟩, h.2⟩
  · intro d n Γ hd hmaj I hu S
    have h := cdcl_majority_csp_poly_ub hd hmaj I hu S
    exact ⟨⟨h.1.choose, h.1.choose_spec.1⟩, h.2⟩
  · intro d n Γ hd hsl I hu S
    have h := cdcl_semilattice_csp_poly_ub hd hsl I hu S
    exact ⟨⟨h.1.choose, h.1.choose_spec.1⟩, h.2⟩
  · intro n F hH hw hu S
    have h := cdcl_horn3CNF_poly_ub hH hw hu S
    exact ⟨⟨h.1.choose, h.1.choose_spec.1⟩, h.2⟩

/-- **Pillar 3b — Unconditional `2^{Ω(n)}` `CDCL+Restarts` Conflict Lower Bounds:**
under arbitrary restart schedules, decision heuristics, and clause-learning schemes, EVERY
`CDCLRefutation` obeys the Ben-Sasson–Wigderson width-to-conflict trade-off and requires
exponentially many conflicts on random `k`-CNF / `3`-CNF, explicit expander bijective PHP,
`3D` grid and Margulis–Gabber–Galil expander Tseitin formulas, and explicit `Mod_2` / `Mod_3` /
universal expander `k`-CNF families. -/
theorem cdcl_unconditional_exponential_lower_bounds_synthesis :
    (∀ {n : Nat} (cnf : CNF n) (σ : CDCLRefutation cnf),
      2 ^ ((minDAGResWidth cnf - cnfWidth cnf) ^ 2 / (8 * n)) ≤
        cnf.length + 1 + cdclConflicts σ * (n + 1)) ∧
    (∀ {n k Δ : Nat}, 3 ≤ k → (2 : ℝ) ^ k * Real.log 2 ≤ (Δ : ℝ) →
      randomKCNFDAGThreshold k Δ ≤ n →
      (∀ F ∈ goodRandomKCNFs n k Δ,
        F.toCNF.Unsatisfiable ∧
        ∀ σ : CDCLRefutation F.toCNF,
          2 ^ (n / randomKCNFDAGSizeConst k Δ) ≤
            F.toCNF.length + 1 + cdclConflicts σ * (n + 1)) ∧
      (Finset.univ \ goodRandomKCNFs n k Δ).card * n ≤
        goodRandomKCNFBadConst k Δ * Fintype.card (KCNF n k (Δ * n))) ∧
    (∀ {n : Nat}, 6400000 ≤ n →
      let G := explicitExpanderBipartiteGraph n
      let F := graphBijectivePHPCNF G
      ∀ σ : CDCLRefutation F,
        2 ^ (n / expGraphResConst) ≤ F.length + 1 + cdclConflicts σ * (G.numEdges + 1)) ∧
    (∀ (m : Nat), 2 ≤ m → ∀ charge : Fin (grid3Graph m).numV → Bool,
      totalCharge (grid3Graph m) charge = true →
      ∀ σ : CDCLRefutation (tseitinCNF (grid3Graph m) charge),
        2 ^ ((m * m / 9 - 6) ^ 2 / (24 * (m * m * m))) ≤
          (tseitinCNF (grid3Graph m) charge).length + 1 +
            cdclConflicts σ * ((grid3Graph m).numE + 1)) ∧
    (∀ (n : Nat), 64 ≤ n →
      ∀ charge : Fin (simpleGraphToTseitin (explicitMGTGraph n)).numV → Bool,
      totalCharge (simpleGraphToTseitin (explicitMGTGraph n)) charge = true →
      let G := simpleGraphToTseitin (explicitMGTGraph n)
      ∀ σ : CDCLRefutation (tseitinCNF G charge),
        2 ^ ((n / 93 - 22) ^ 2 / (176 * n)) ≤
          (tseitinCNF G charge).length + 1 + cdclConflicts σ * (G.numE + 1)) ∧
    (∃ C : Nat, 1 ≤ C ∧ ∀ n : Nat, C ≤ n →
      (∀ σ : CDCLRefutation (expanderMod2CNF n),
        2 ^ (n / C) ≤ (expanderMod2CNF n).length + 1 + cdclConflicts σ * (n + 1)) ∧
      (∀ σ : CDCLRefutation (expanderMod3CNF n),
        2 ^ (n / C) ≤ (expanderMod3CNF n).length + 1 + cdclConflicts σ * (2 * n + 1)) ∧
      (∀ σ : CDCLRefutation (universalExpanderKCNF n),
        2 ^ (n / C) ≤
          (universalExpanderKCNF n).length + 1 + cdclConflicts σ * (3 * n + 1 + 1))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, expanderKCNF_families_exp_cdcl_lb⟩
  · intro n cnf σ
    exact (bsw_width_to_cdcl_conflicts_lb cnf).1 σ
  · intro n k Δ hk hΔ hn
    have h := chvatal_szemeredi_random_kcnf_cdcl_exp_lb hk hΔ hn
    exact ⟨h.1, h.2.2⟩
  · intro n hn
    exact explicitExpanderGraphPHP_cdcl_exp_lb hn
  · intro m hm ch hodd
    exact (grid3_tseitin_cdcl_exp_lb m hm ch hodd (firstUIPScheme _)).1
  · intro n hn ch hodd
    exact (explicit_mgt_tseitin_cdcl_exp_lb n hn ch hodd).2.2.2.2

/-! ## Section 4: Unified Grand Atlas (`CDCL` Width, Restarts, Dichotomy, & Automatability) -/

/-- **Atserias–Fichte–Thurley (2011) `CDCL` Width, Restarts, & Proof-Complexity Grand Atlas:**
unifies all five formal pillars in a single kernel-checked synthesis theorem:
1. `1-UIP` / `Last-UIP` asserting clause-learning & conflict-bounded `CDCL → DAGRes` translation;
2. Deterministic guided and oblivious randomized width-`k` `CDCL` simulation & w.h.p.
   automatability;
3. Bounded-branchwidth / treewidth `CDCL` upper bounds;
4. Unconditional BSW width-to-conflict lower bound and explicit expander `2^{Ω(n)}` lower bounds;
5. Integration with `CDCL+Restarts ≡_p DAGRes`, deterministic BSW subexponential automatability,
   and the `NP`-hardness wall for polynomial automatability of resolution. -/
theorem aft_cdcl_width_and_restarts_grand_atlas :
    -- Pillar 1: Conflict-bounded CDCL -> DAGRes translation
    (∀ {n : Nat} {cnf : CNF n} (σ : CDCLRefutation cnf),
      ∃ δ : DAGResProof cnf, δ.size ≤ cnf.length + 1 + cdclConflicts σ * (n + 1)) ∧
    -- Pillar 2: Deterministic guided + oblivious randomized width-k CDCL simulation
    (∀ {n k : Nat} (S : AssertingLearningScheme n) {cnf : CNF n},
      HasNarrowWidthRefutation cnf k →
      (∃ σ : CDCLRefutation cnf,
        cdclConflicts σ ≤ (2 * n + 1) ^ k * (k * (n + 1)) + 1 ∧
        σ.size ≤ (2 * n + 1) ^ k * (k * (n + 1) * (n + 2)) + (n + 1)) ∧
      (0 < n → ∀ r : Nat, ∃ T₀ : Nat,
        T₀ ≤ 2 * ((2 * n + 1) ^ k * k * (n + 1) + 1) * (2 * n) ^ k ∧
        2 ^ r * randomCDCLFailCount S k cnf (r * T₀) ≤ ((2 * n) ^ k) ^ (r * T₀))) ∧
    -- Pillar 3: Bounded-branchwidth CDCL upper bounds (guided + oblivious randomized)
    (∀ {n w : Nat} (S : AssertingLearningScheme n) (F : CNF n),
      F.Unsatisfiable → HasCNFBranchWidth F w →
      let k := 3 * w / 2
      (∃ σ : CDCLRefutation F,
        cdclConflicts σ ≤ 5 * F.length * 2 ^ k * (k * (n + 1)) + 1 ∧
        cdclConflicts σ ≤ (2 * n + 1) ^ k * (k * (n + 1)) + 1) ∧
      (0 < n → ∀ r : Nat, ∃ T₀ : Nat,
        T₀ ≤ 2 * (5 * F.length * 2 ^ k * k * (n + 1) + 1) * (2 * n) ^ k ∧
        2 ^ r * randomCDCLFailCount S k F (r * T₀) ≤ ((2 * n) ^ k) ^ (r * T₀))) ∧
    -- Pillar 4: Unconditional BSW width-to-conflict lower bound + expander 2^{Ω(n)} lower bounds
    ((∀ {n : Nat} (cnf : CNF n) (σ : CDCLRefutation cnf),
        2 ^ ((minDAGResWidth cnf - cnfWidth cnf) ^ 2 / (8 * n)) ≤
          cnf.length + 1 + cdclConflicts σ * (n + 1)) ∧
      (∃ C : Nat, 1 ≤ C ∧ ∀ n : Nat, C ≤ n →
        ∀ σ : CDCLRefutation (expanderMod2CNF n),
          2 ^ (n / C) ≤ (expanderMod2CNF n).length + 1 + cdclConflicts σ * (n + 1))) ∧
    -- Pillar 5: CDCL+Restarts ≡_p DAGRes + deterministic BSW automatability vs. NP-hardness wall
    ((PNP.BussFregePHP.PSimulates cdclSystem
        PNP.BoundedDepthFregeAndInterpolation.dagResSystem ∧
      PNP.BussFregePHP.PSimulates
        PNP.BoundedDepthFregeAndInterpolation.dagResSystem cdclSystem) ∧
      (∀ {n : Nat} (F : CNF n) (π : DAGResProof F),
        let wStar := min (cnfWidth F + Nat.sqrt (8 * n * (Nat.log2 π.size + 1))) (2 * n)
        ∃ π' : DAGResProof F,
          PNP.BSWWidthBoundedResAutomator.bswWidthAutomate F wStar = some π' ∧
          π'.width ≤ wStar ∧
          π'.size ≤ (2 * n + 1) ^ (wStar + 1)) ∧
      (Automatable PNP.DAGResolutionVerifier.dagResVerifier → InP satWord)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n cnf σ
    exact cdclRefutation_to_dagRes_conflicts σ
  · intro n k S cnf href
    exact ⟨aft_cdcl_simulates_narrowWidth_poly S href,
      fun hn r => aft_random_cdcl_automates_narrowWidth hn S href r⟩
  · intro n w S F hu hbw
    have h := cdcl_boundedBranchWidth_ub S F hu hbw
    exact ⟨⟨h.1.choose, h.1.choose_spec.1, h.1.choose_spec.2.1⟩,
      fun hn r => let ⟨T₀, hT, _, hp⟩ := h.2 hn r; ⟨T₀, hT, hp⟩⟩
  · refine ⟨fun cnf σ => (bsw_width_to_cdcl_conflicts_lb cnf).1 σ, ?_⟩
    obtain ⟨C, hC, hall⟩ := expanderKCNF_families_exp_cdcl_lb
    exact ⟨C, hC, fun n hn => (hall n hn).1⟩
  · refine ⟨cdcl_equiv_dagRes, ?_, automatability_np_hardness_wall.1⟩
    intro n F π
    obtain ⟨π', ha, hw, hs, _⟩ := dagRes_subexp_automation F π
    exact ⟨π', ha, hw, hs⟩

end PNP.CDCLWidthAndRestartsAtlas
