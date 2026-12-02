/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AFTBoundedWidthCDCLSimulation
import PNP.BoundedBranchWidthFPTResolution
import PNP.BranchWidthResolutionDichotomyAtlas
import PNP.AtseriasDalmauWidthDuality
import PNP.BoundedWidthCSPResolutionAndSA
import PNP.BSWWidthSizeAndExpanderRes
import PNP.ChvatalSzemerediRandomResLB
import PNP.GraphBijectivePHPExpanderResLB
import PNP.AlekhnovichRazborovTseitinWidthLB

/-!
# Bounded-Treewidth, CSP, & Exponential `CDCL` Conflict Lower Bounds

This module derives concrete upper and lower bounds on `CDCL` with restarts and arbitrary
asserting clause-learning schemes (including `1-UIP` and `Last-UIP`), completing the structural
applications and lower-bound halves of Atserias, Fichte, & Thurley (*JAIR* 2011):

1. **Bounded-Branchwidth, Carving-Width, & Treewidth `CDCL` Upper Bounds (`Section 1`):**
   - `cdcl_boundedBranchWidth_ub`: every unsatisfiable `F : CNF n` with branchwidth `w`
     (`HasCNFBranchWidth F w`, narrow resolution width `k = 3 * w / 2`) admits:
     - a deterministic guided `CDCLRefutation F` under ANY `AssertingLearningScheme S` with at
       most `min (5 * F.length * 2 ^ k) ((2 * n + 1) ^ k) * (k * (n + 1)) + 1` conflicts (FPT in
       `w`, linear in `|F|` for fixed `w`, polynomial in `n` for bounded `w`); and
     - when `0 < n`, an oblivious randomized `CDCL` with restarts (`randomCDCLFailCount S k F`)
       refuting `F` with probability `≥ 1 - 2 ^ (-r)` in `r * T₀` trials where
       `T₀ = n ^ {O(w)}`.
   - `cdcl_boundedCarvingWidth_tseitin_ub`, `cdcl_boundedTreeWidth_tseitin_ub`,
     `cdcl_forest_tseitin_ub`, and `cdcl_path_cycle_strip_tseitin_ub`: explicit `CDCL` conflict
     upper bounds (both guided FPT/linear-in-`n` and oblivious randomized w.h.p.) for Tseitin
     formulas on bounded-carving-width, bounded-treewidth, acyclic, path, cycle, and `k × n`
     strip graphs (Atserias–Fichte–Thurley Theorem 12).

2. **Pebble-Game Width-`k` & Bounded-Width `CSP(Γ)` `CDCL` Upper Bounds (`Section 2`):**
   - `cdcl_pebbleGame_width_k_ub`: via Atserias–Dalmau width duality, whenever Spoiler wins the
     `(k + 1)`-pebble existential game (equivalently `IsEmpty (KConsistencyFamily F (k + 1))`),
     `CDCL` refutes `F` in `O(k * n ^ (k + 1))` guided conflicts and `O(r * n ^ (2 * k + 1))`
     oblivious randomized restart trials w.h.p.
   - `cdcl_majority_csp_poly_ub`, `cdcl_twoSat_csp_poly_ub`, `cdcl_semilattice_csp_poly_ub`,
     `cdcl_horn3_csp_poly_ub`, and `cdcl_horn3CNF_poly_ub`: every unsatisfiable bounded-width
     `CSP(Γ)` over a majority or semilattice template (including `2-SAT`, `Horn-3-SAT`, and
     direct `Horn-3-CNF`) admits polynomial-conflict guided `CDCL` and polynomial-trial oblivious
     randomized `CDCL` refutations under any asserting learning scheme.

3. **BSW Width-to-Conflict Bridge & Unconditional `2^{Ω(n)}` `CDCL` Conflict Lower Bounds
   (`Section 3`):**
   - `cdcl_conflicts_lb_of_dagRes_lb` and `bsw_width_to_cdcl_conflicts_lb`: combining
     `cdclRefutation_to_dagRes_conflicts` (`∃ δ : DAGResProof cnf, δ.size ≤ cnf.length + 1 +
     cdclConflicts σ * (n + 1)`) with the Ben-Sasson–Wigderson width-size trade-off yields an
     unconditional conflict lower bound for EVERY `σ : CDCLRefutation cnf` regardless of restart
     schedule, decision heuristic, or learning scheme:
     `2 ^ ((minDAGResWidth cnf - cnfWidth cnf) ^ 2 / (8 * n)) ≤ cnf.length + 1 +
     cdclConflicts σ * (n + 1)`.
   - Concrete unconditional `2^{Ω(n)}` `CDCL+Restarts` conflict lower bounds across five
     classical hard families:
     - `chvatal_szemeredi_random_kcnf_cdcl_exp_lb` & `random_3cnf_cdcl_exp_lb` (random `k`-CNF
       and random `3`-CNF above the unsatisfiability threshold, w.h.p.),
     - `explicitExpanderGraphPHP_cdcl_exp_lb` (explicit constant-degree expander bijective PHP),
     - `grid3_tseitin_cdcl_exp_lb` & `explicit_mgt_tseitin_cdcl_exp_lb` (`3D` grid and explicit
       Margulis–Gabber–Galil expander Tseitin formulas), and
     - `expanderKCNF_families_exp_cdcl_lb` (explicit `Mod_2`, `Mod_3`, and universal expander
       `k`-CNF families).

## References

- Albert Atserias, Johannes Klaus Fichte, and Marc Thurley (2011), *Clause-learning algorithms
  with many restarts and bounded-width resolution*, J. Artif. Intell. Res. 40, 353–373.
- Albert Atserias and Víctor Dalmau (2008), *A combinatorial characterization of resolution
  width*, J. Comput. System Sci. 74(3), 323–334.
- Michael Alekhnovich and Alexander A. Razborov (2011), *Satisfiability, branch-width and
  Tseitin tautologies*, Comput. Complexity 20(4), 649–678.
- Eli Ben-Sasson and Avi Wigderson (2001), *Short proofs are narrow — resolution made simple*,
  J. ACM 48(2), 149–169.
- Vašek Chvátal and Endre Szemerédi (1988), *Many hard examples for resolution*, J. ACM
  35(4), 759–768.
-/

set_option maxHeartbeats 800000

namespace PNP.AFTBoundedTreeWidthAndRestartBounds

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.CDCLAssertingLearningCore
open PNP.CDCLRestartsEquivDAGRes
open PNP.CDCLClauseLearning1UIPCore
open PNP.AFTBoundedWidthCDCLSimulation
open PNP.AtseriasDalmauWidthDuality
open PNP.GraphBranchWidthAndTreeWidthCore
open PNP.CanonicalGraphWidthFamilies
open PNP.BoundedBranchWidthFPTResolution
open PNP.BranchWidthResolutionDichotomyAtlas
open PNP.CSPProofComplexityCore
open PNP.ExistentialPebbleConsistencyCore
open PNP.ResolutionWidthGameAndSAAtlas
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

/-! ## Section 1: Bounded-Branchwidth, Carving-Width, & Treewidth `CDCL` Upper Bounds -/

private theorem guided_and_random_of_dagRes {n k B : Nat} (S : AssertingLearningScheme n)
    {F : CNF n} (π : DAGResProof F) (hnw : narrowWidth π ≤ k) (hsz : π.size ≤ B) :
    (∃ σ : CDCLRefutation F,
      cdclConflicts σ ≤ B * (k * (n + 1)) + 1 ∧
      cdclConflicts σ ≤ (2 * n + 1) ^ k * (k * (n + 1)) + 1 ∧
      σ.size ≤ B * (k * (n + 1) * (n + 2)) + (n + 1) ∧
      σ.size ≤ (2 * n + 1) ^ k * (k * (n + 1) * (n + 2)) + (n + 1)) ∧
    (0 < n → ∀ r : Nat, ∃ T₀ : Nat,
      T₀ ≤ 2 * (B * k * (n + 1) + 1) * (2 * n) ^ k ∧
      T₀ ≤ 2 * ((2 * n + 1) ^ k * k * (n + 1) + 1) * (2 * n) ^ k ∧
      2 ^ r * randomCDCLFailCount S k F (r * T₀) ≤ ((2 * n) ^ k) ^ (r * T₀)) := by
  have hdet := aft_cdcl_simulates_width_k_det S π hnw
  refine ⟨⟨aftGuidedCDCLRefutation S π, ?_, hdet.2.2.1, ?_, hdet.2.2.2.2⟩, ?_⟩
  · exact Nat.le_trans hdet.2.1 (Nat.add_le_add_right (Nat.mul_le_mul_right _ hsz) 1)
  · exact Nat.le_trans hdet.2.2.2.1 (Nat.add_le_add_right (Nat.mul_le_mul_right _ hsz) (n + 1))
  · intro hn r
    have hwhp := aft_random_cdcl_width_k_whp hn S π hnw r
    have hpot := (aftMaxPot_le π hnw).1
    have hpotB : aftMaxPot π ≤ B * k * (n + 1) :=
      Nat.le_trans hpot (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hsz))
    refine ⟨2 * ((aftMaxPot π + 1) * (2 * n) ^ k), ?_, hwhp.2, hwhp.1⟩
    have h1 : (aftMaxPot π + 1) * (2 * n) ^ k ≤ (B * k * (n + 1) + 1) * (2 * n) ^ k :=
      Nat.mul_le_mul_right _ (Nat.succ_le_succ hpotB)
    simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 2 h1

/-- **Bounded-Branchwidth `CDCL` Upper Bound (`cdcl_boundedBranchWidth_ub`):**
for ANY asserting learning scheme `S` (including `1-UIP` and `Last-UIP`) and any unsatisfiable
`F : CNF n` with branchwidth `w` (`HasCNFBranchWidth F w`), setting `k := 3 * w / 2`:
1. Guided `CDCL` refutes `F` in `≤ 5 * F.length * 2 ^ k * (k * (n + 1)) + 1` conflicts (FPT in
   `w`, linear in `|F|`) AND `≤ (2 * n + 1) ^ k * (k * (n + 1)) + 1` conflicts;
2. When `0 < n`, oblivious randomized `CDCL` with restarts refutes `F` with probability
   `≥ 1 - 2 ^ (-r)` within `r * T₀` uniform length-`k` restart trials, where `T₀ = n ^ {O(w)}`. -/
theorem cdcl_boundedBranchWidth_ub {n w : Nat} (S : AssertingLearningScheme n)
    (F : CNF n) (hunsat : F.Unsatisfiable) (hbw : HasCNFBranchWidth F w) :
    let k := 3 * w / 2
    (∃ σ : CDCLRefutation F,
      cdclConflicts σ ≤ 5 * F.length * 2 ^ k * (k * (n + 1)) + 1 ∧
      cdclConflicts σ ≤ (2 * n + 1) ^ k * (k * (n + 1)) + 1 ∧
      σ.size ≤ 5 * F.length * 2 ^ k * (k * (n + 1) * (n + 2)) + (n + 1) ∧
      σ.size ≤ (2 * n + 1) ^ k * (k * (n + 1) * (n + 2)) + (n + 1)) ∧
    (0 < n → ∀ r : Nat, ∃ T₀ : Nat,
      T₀ ≤ 2 * (5 * F.length * 2 ^ k * k * (n + 1) + 1) * (2 * n) ^ k ∧
      T₀ ≤ 2 * ((2 * n + 1) ^ k * k * (n + 1) + 1) * (2 * n) ^ k ∧
      2 ^ r * randomCDCLFailCount S k F (r * T₀) ≤ ((2 * n) ^ k) ^ (r * T₀)) := by
  obtain ⟨π, hnw, _, hsz⟩ := boundedBranchWidth_dagRes_fpt F hunsat hbw
  exact guided_and_random_of_dagRes S π hnw hsz

/-- **Bounded-Carving-Width Tseitin `CDCL` Upper Bound (`cdcl_boundedCarvingWidth_tseitin_ub`):**
for any Tseitin formula `tseitinCNF G charge` with odd total charge, max degree `Δ`, and carving
width `cw` (`k := 3 * cw / 2`), ANY asserting learning scheme `S` gives both an FPT-in-`(Δ, cw)`
guided `CDCL` conflict bound and an oblivious randomized `CDCL` w.h.p. bound. -/
theorem cdcl_boundedCarvingWidth_tseitin_ub (G : TseitinGraph)
    (charge : Fin G.numV → Bool) (hcharge : totalCharge G charge = true)
    {Δ cw : Nat} (hdeg : TseitinHasMaxDeg G Δ) (hcw : HasCarvingWidth G cw)
    (S : AssertingLearningScheme G.numE) :
    let k := 3 * cw / 2
    let F := tseitinCNF G charge
    (∃ σ : CDCLRefutation F,
      cdclConflicts σ ≤ 5 * G.numV * 2 ^ (Δ + k) * (k * (G.numE + 1)) + 1 ∧
      cdclConflicts σ ≤ (2 * G.numE + 1) ^ k * (k * (G.numE + 1)) + 1 ∧
      σ.size ≤ 5 * G.numV * 2 ^ (Δ + k) * (k * (G.numE + 1) * (G.numE + 2)) + (G.numE + 1) ∧
      σ.size ≤ (2 * G.numE + 1) ^ k * (k * (G.numE + 1) * (G.numE + 2)) + (G.numE + 1)) ∧
    (0 < G.numE → ∀ r : Nat, ∃ T₀ : Nat,
      T₀ ≤ 2 * (5 * G.numV * 2 ^ (Δ + k) * k * (G.numE + 1) + 1) * (2 * G.numE) ^ k ∧
      T₀ ≤ 2 * ((2 * G.numE + 1) ^ k * k * (G.numE + 1) + 1) * (2 * G.numE) ^ k ∧
      2 ^ r * randomCDCLFailCount S k F (r * T₀) ≤ ((2 * G.numE) ^ k) ^ (r * T₀)) := by
  obtain ⟨π, hnw, _, hsz⟩ := bounded_carvingWidth_tseitin_dagRes_ub G charge hcharge hdeg hcw
  exact guided_and_random_of_dagRes S π hnw hsz

/-- **Atserias–Fichte–Thurley (2011) Bounded-Treewidth Tseitin `CDCL` Upper Bound
(`cdcl_boundedTreeWidth_tseitin_ub`):**
for any Tseitin formula `tseitinCNF G charge` with odd total charge, max degree `Δ`, and
hypergraph treewidth `tw` (`k := 3 * (Δ * max 1 (tw + 1)) / 2`), ANY asserting learning scheme
`S` (including `1-UIP`) achieves both FPT-in-`(Δ, tw)` guided `CDCL` conflicts and
`G.numE ^ {O(Δ * tw)}` oblivious randomized `CDCL` trials with probability `≥ 1 - 2 ^ (-r)`. -/
theorem cdcl_boundedTreeWidth_tseitin_ub (G : TseitinGraph)
    (charge : Fin G.numV → Bool) (hcharge : totalCharge G charge = true)
    {Δ tw : Nat} (hdeg : TseitinHasMaxDeg G Δ)
    (htw : HasTreeWidth (tseitinToHypergraph G) tw)
    (S : AssertingLearningScheme G.numE) :
    let k := 3 * (Δ * max 1 (tw + 1)) / 2
    let F := tseitinCNF G charge
    (∃ σ : CDCLRefutation F,
      cdclConflicts σ ≤ 5 * G.numV * 2 ^ (Δ + k) * (k * (G.numE + 1)) + 1 ∧
      cdclConflicts σ ≤ (2 * G.numE + 1) ^ k * (k * (G.numE + 1)) + 1 ∧
      σ.size ≤ 5 * G.numV * 2 ^ (Δ + k) * (k * (G.numE + 1) * (G.numE + 2)) + (G.numE + 1) ∧
      σ.size ≤ (2 * G.numE + 1) ^ k * (k * (G.numE + 1) * (G.numE + 2)) + (G.numE + 1)) ∧
    (0 < G.numE → ∀ r : Nat, ∃ T₀ : Nat,
      T₀ ≤ 2 * (5 * G.numV * 2 ^ (Δ + k) * k * (G.numE + 1) + 1) * (2 * G.numE) ^ k ∧
      T₀ ≤ 2 * ((2 * G.numE + 1) ^ k * k * (G.numE + 1) + 1) * (2 * G.numE) ^ k ∧
      2 ^ r * randomCDCLFailCount S k F (r * T₀) ≤ ((2 * G.numE) ^ k) ^ (r * T₀)) := by
  obtain ⟨π, hnw, _, hsz⟩ := bounded_treewidth_tseitin_dagRes_ub G charge hcharge hdeg htw
  exact guided_and_random_of_dagRes S π hnw hsz

/-- **Acyclic / Forest Tseitin `CDCL` Upper Bound (`cdcl_forest_tseitin_ub`):**
every odd-charged Tseitin formula on an acyclic graph of max degree `Δ` admits both
FPT-in-`Δ` guided `CDCL` refutations and `G.numE ^ {O(Δ)}` oblivious randomized `CDCL` trials. -/
theorem cdcl_forest_tseitin_ub (G : TseitinGraph) (hacyc : IsAcyclicGraph G)
    (charge : Fin G.numV → Bool) (hcharge : totalCharge G charge = true)
    {Δ : Nat} (hdeg : TseitinHasMaxDeg G Δ) (S : AssertingLearningScheme G.numE) :
    let k := 3 * Δ
    let F := tseitinCNF G charge
    (∃ σ : CDCLRefutation F,
      cdclConflicts σ ≤ 5 * G.numV * 2 ^ (4 * Δ) * (k * (G.numE + 1)) + 1 ∧
      cdclConflicts σ ≤ (2 * G.numE + 1) ^ k * (k * (G.numE + 1)) + 1 ∧
      σ.size ≤ 5 * G.numV * 2 ^ (4 * Δ) * (k * (G.numE + 1) * (G.numE + 2)) + (G.numE + 1) ∧
      σ.size ≤ (2 * G.numE + 1) ^ k * (k * (G.numE + 1) * (G.numE + 2)) + (G.numE + 1)) ∧
    (0 < G.numE → ∀ r : Nat, ∃ T₀ : Nat,
      T₀ ≤ 2 * (5 * G.numV * 2 ^ (4 * Δ) * k * (G.numE + 1) + 1) * (2 * G.numE) ^ k ∧
      T₀ ≤ 2 * ((2 * G.numE + 1) ^ k * k * (G.numE + 1) + 1) * (2 * G.numE) ^ k ∧
      2 ^ r * randomCDCLFailCount S k F (r * T₀) ≤ ((2 * G.numE) ^ k) ^ (r * T₀)) := by
  obtain ⟨π, hnw, _, hsz⟩ := forest_tseitin_dagRes_ub G hacyc charge hcharge hdeg
  exact guided_and_random_of_dagRes S π hnw hsz

/-- **Path, Cycle, & `k × n` Strip Tseitin `CDCL` Upper Bounds
(`cdcl_path_cycle_strip_tseitin_ub`):**
concrete polynomial-conflict guided `CDCL` bounds (under ANY asserting learning scheme `S`) and
oblivious randomized w.h.p. bounds on canonical bounded-treewidth graph families (`pathGraph`,
`cycleGraph`, and `stripGraph`). -/
theorem cdcl_path_cycle_strip_tseitin_ub :
    (∀ (n : Nat) (charge : Fin n → Bool),
      totalCharge (pathGraph n) charge = true →
      ∀ S : AssertingLearningScheme (pathGraph n).numE,
      let F := tseitinCNF (pathGraph n) charge
      (∃ σ : CDCLRefutation F,
        cdclConflicts σ ≤ 1280 * n * (6 * ((pathGraph n).numE + 1)) + 1 ∧
        σ.size ≤ 1280 * n * (6 * ((pathGraph n).numE + 1) * ((pathGraph n).numE + 2)) +
          ((pathGraph n).numE + 1)) ∧
      (0 < (pathGraph n).numE → ∀ r : Nat, ∃ T₀ : Nat,
        T₀ ≤ 2 * (1280 * n * 6 * ((pathGraph n).numE + 1) + 1) * (2 * (pathGraph n).numE) ^ 6 ∧
        2 ^ r * randomCDCLFailCount S 6 F (r * T₀) ≤
          ((2 * (pathGraph n).numE) ^ 6) ^ (r * T₀))) ∧
    (∀ (n : Nat) (charge : Fin n → Bool),
      totalCharge (cycleGraph n) charge = true →
      ∀ S : AssertingLearningScheme (cycleGraph n).numE,
      let F := tseitinCNF (cycleGraph n) charge
      (∃ σ : CDCLRefutation F,
        cdclConflicts σ ≤ 10240 * n * (9 * ((cycleGraph n).numE + 1)) + 1 ∧
        σ.size ≤ 10240 * n * (9 * ((cycleGraph n).numE + 1) * ((cycleGraph n).numE + 2)) +
          ((cycleGraph n).numE + 1)) ∧
      (0 < (cycleGraph n).numE → ∀ r : Nat, ∃ T₀ : Nat,
        T₀ ≤ 2 * (10240 * n * 9 * ((cycleGraph n).numE + 1) + 1) * (2 * (cycleGraph n).numE) ^ 9 ∧
        2 ^ r * randomCDCLFailCount S 9 F (r * T₀) ≤
          ((2 * (cycleGraph n).numE) ^ 9) ^ (r * T₀))) ∧
    (∀ (k n : Nat) (charge : Fin (stripGraph k n).numV → Bool),
      totalCharge (stripGraph k n) charge = true →
      ∀ S : AssertingLearningScheme (stripGraph k n).numE,
      let w := 6 * (k + 1)
      let B := 5 * (k * n) * 2 ^ (6 * k + 10)
      let F := tseitinCNF (stripGraph k n) charge
      (∃ σ : CDCLRefutation F,
        cdclConflicts σ ≤ B * (w * ((stripGraph k n).numE + 1)) + 1 ∧
        σ.size ≤ B * (w * ((stripGraph k n).numE + 1) * ((stripGraph k n).numE + 2)) +
          ((stripGraph k n).numE + 1)) ∧
      (0 < (stripGraph k n).numE → ∀ r : Nat, ∃ T₀ : Nat,
        T₀ ≤ 2 * (B * w * ((stripGraph k n).numE + 1) + 1) * (2 * (stripGraph k n).numE) ^ w ∧
        2 ^ r * randomCDCLFailCount S w F (r * T₀) ≤
          ((2 * (stripGraph k n).numE) ^ w) ^ (r * T₀))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n charge hch S
    obtain ⟨π, hw, hsz⟩ := pathGraph_tseitin_dagRes_linear n charge hch
    have h := guided_and_random_of_dagRes S π (Nat.le_trans (narrowWidth_le_width π) hw) hsz
    exact ⟨⟨h.1.choose, h.1.choose_spec.1, h.1.choose_spec.2.2.1⟩,
      fun hn r => let ⟨T₀, hT, _, hp⟩ := h.2 hn r; ⟨T₀, hT, hp⟩⟩
  · intro n charge hch S
    obtain ⟨π, hw, hsz⟩ := cycleGraph_tseitin_dagRes_linear n charge hch
    have h := guided_and_random_of_dagRes S π (Nat.le_trans (narrowWidth_le_width π) hw) hsz
    exact ⟨⟨h.1.choose, h.1.choose_spec.1, h.1.choose_spec.2.2.1⟩,
      fun hn r => let ⟨T₀, hT, _, hp⟩ := h.2 hn r; ⟨T₀, hT, hp⟩⟩
  · intro k n charge hch S
    obtain ⟨π, hw, hsz⟩ := stripGraph_tseitin_dagRes_linear k n charge hch
    have h := guided_and_random_of_dagRes S π (Nat.le_trans (narrowWidth_le_width π) hw) hsz
    exact ⟨⟨h.1.choose, h.1.choose_spec.1, h.1.choose_spec.2.2.1⟩,
      fun hn r => let ⟨T₀, hT, _, hp⟩ := h.2 hn r; ⟨T₀, hT, hp⟩⟩

/-! ## Section 2: Pebble-Game Width-`k` & Bounded-Width `CSP(Γ)` `CDCL` Upper Bounds -/

/-- **Pebble-Game & `k`-Consistency `CDCL` Upper Bound (`cdcl_pebbleGame_width_k_ub`):**
via Atserias–Dalmau width duality, if Spoiler wins the `(k + 1)`-pebble existential game on `F`
(equivalently, `F` admits no `(k + 1)`-consistency family), then ANY asserting learning scheme
`S` yields both:
1. a guided `CDCL` refutation with `≤ (2 * n + 1) ^ k * (k * (n + 1)) + 1` conflicts; and
2. for `0 < n`, an oblivious randomized `CDCL` with restarts refuting `F` with probability
   `≥ 1 - 2 ^ (-r)` in `r * T₀` trials where `T₀ ≤ 2 * ((2 * n + 1) ^ k * k * (n + 1) + 1) *
   (2 * n) ^ k`. -/
theorem cdcl_pebbleGame_width_k_ub {n k : Nat} (S : AssertingLearningScheme n)
    {F : CNF n}
    (hwin : SpoilerWinsPebbleGame F (k + 1) ∨ IsEmpty (KConsistencyFamily F (k + 1))) :
    (∃ σ : CDCLRefutation F,
      cdclConflicts σ ≤ (2 * n + 1) ^ k * (k * (n + 1)) + 1 ∧
      σ.size ≤ (2 * n + 1) ^ k * (k * (n + 1) * (n + 2)) + (n + 1)) ∧
    (0 < n → ∀ r : Nat, ∃ T₀ : Nat,
      T₀ ≤ 2 * ((2 * n + 1) ^ k * k * (n + 1) + 1) * (2 * n) ^ k ∧
      2 ^ r * randomCDCLFailCount S k F (r * T₀) ≤ ((2 * n) ^ k) ^ (r * T₀)) := by
  have hdu := atserias_dalmau_width_duality F k
  have href : HasNarrowWidthRefutation F k := hwin.elim hdu.1.mpr hdu.2.1.mpr
  exact ⟨aft_cdcl_simulates_narrowWidth_poly S href,
    fun hn r => aft_random_cdcl_automates_narrowWidth hn S href r⟩

/-- **Majority-Polymorphism `CSP(Γ)` Polynomial `CDCL` Upper Bound
(`cdcl_majority_csp_poly_ub`):**
for any finite-domain template `Γ` (`0 < d`) admitting a majority polymorphism (`HasMajority Γ`)
and any unsatisfiable instance `I : CSPInstance Γ n`, setting `K := max 3 Γ.maxArity * d - 1`,
ANY asserting learning scheme `S` refutes `cspToCNF I` in `O((n * d) ^ (K + 1))` guided `CDCL`
conflicts and in `O(r * (n * d) ^ (2 * K + 1))` oblivious randomized restart trials w.h.p. -/
theorem cdcl_majority_csp_poly_ub {d n : Nat} {Γ : RelTemplate d}
    (hd : 0 < d) (hmaj : HasMajority Γ) (I : CSPInstance Γ n) (hunsat : CSPUnsat I)
    (S : AssertingLearningScheme (n * d)) :
    let K := max 3 Γ.maxArity * d - 1
    let F := cspToCNF I
    (∃ σ : CDCLRefutation F,
      cdclConflicts σ ≤ (2 * (n * d) + 1) ^ K * (K * (n * d + 1)) + 1 ∧
      σ.size ≤ (2 * (n * d) + 1) ^ K * (K * (n * d + 1) * (n * d + 2)) + (n * d + 1)) ∧
    (0 < n * d → ∀ r : Nat, ∃ T₀ : Nat,
      T₀ ≤ 2 * ((2 * (n * d) + 1) ^ K * K * (n * d + 1) + 1) * (2 * (n * d)) ^ K ∧
      2 ^ r * randomCDCLFailCount S K F (r * T₀) ≤ ((2 * (n * d)) ^ K) ^ (r * T₀)) := by
  have hm := majority_csp_has_width3_poly_dagRes_and_sa hd hmaj I hunsat
  exact ⟨aft_cdcl_simulates_narrowWidth_poly S hm.2.1,
    fun hn r => aft_random_cdcl_automates_narrowWidth hn S hm.2.1 r⟩

/-- **`2-SAT` `CSP` Polynomial `CDCL` Upper Bound (`cdcl_twoSat_csp_poly_ub`):**
every unsatisfiable `2-SAT` CSP instance admits guided `CDCL` in `O(n ^ 6)` conflicts and
oblivious randomized `CDCL` w.h.p. in `O(r * n ^ 11)` restart trials under ANY asserting scheme. -/
theorem cdcl_twoSat_csp_poly_ub {n : Nat}
    (I : CSPInstance twoSatTemplate n) (hunsat : CSPUnsat I)
    (S : AssertingLearningScheme (n * 2)) :
    let F := cspToCNF I
    (∃ σ : CDCLRefutation F,
      cdclConflicts σ ≤ (2 * (n * 2) + 1) ^ 5 * (5 * (n * 2 + 1)) + 1 ∧
      σ.size ≤ (2 * (n * 2) + 1) ^ 5 * (5 * (n * 2 + 1) * (n * 2 + 2)) + (n * 2 + 1)) ∧
    (0 < n → ∀ r : Nat, ∃ T₀ : Nat,
      T₀ ≤ 2 * ((2 * (n * 2) + 1) ^ 5 * 5 * (n * 2 + 1) + 1) * (2 * (n * 2)) ^ 5 ∧
      2 ^ r * randomCDCLFailCount S 5 F (r * T₀) ≤ ((2 * (n * 2)) ^ 5) ^ (r * T₀)) := by
  have h2 := twoSat_csp_width3_poly_dagRes_and_sa I hunsat
  exact ⟨aft_cdcl_simulates_narrowWidth_poly S h2.2.1,
    fun hn r => aft_random_cdcl_automates_narrowWidth (by omega) S h2.2.1 r⟩

/-- **Semilattice-Polymorphism `CSP(Γ)` Polynomial `CDCL` Upper Bound
(`cdcl_semilattice_csp_poly_ub`):**
for any finite-domain template `Γ` (`0 < d`) admitting a semilattice polymorphism and any
unsatisfiable instance `I : CSPInstance Γ n`, setting `K := max 1 Γ.maxArity * d - 1`, ANY
asserting learning scheme `S` refutes `cspToCNF I` in `O((n * d) ^ (K + 1))` guided conflicts
and `O(r * (n * d) ^ (2 * K + 1))` oblivious randomized restart trials w.h.p. -/
theorem cdcl_semilattice_csp_poly_ub {d n : Nat} {Γ : RelTemplate d}
    (hd : 0 < d) (hsl : HasSemilattice Γ) (I : CSPInstance Γ n) (hunsat : CSPUnsat I)
    (S : AssertingLearningScheme (n * d)) :
    let K := max 1 Γ.maxArity * d - 1
    let F := cspToCNF I
    (∃ σ : CDCLRefutation F,
      cdclConflicts σ ≤ (2 * (n * d) + 1) ^ K * (K * (n * d + 1)) + 1 ∧
      σ.size ≤ (2 * (n * d) + 1) ^ K * (K * (n * d + 1) * (n * d + 2)) + (n * d + 1)) ∧
    (0 < n * d → ∀ r : Nat, ∃ T₀ : Nat,
      T₀ ≤ 2 * ((2 * (n * d) + 1) ^ K * K * (n * d + 1) + 1) * (2 * (n * d)) ^ K ∧
      2 ^ r * randomCDCLFailCount S K F (r * T₀) ≤ ((2 * (n * d)) ^ K) ^ (r * T₀)) := by
  have hs := semilattice_csp_unit_prop_poly_dagRes hd hsl I hunsat
  exact ⟨aft_cdcl_simulates_narrowWidth_poly S hs.2.1,
    fun hn r => aft_random_cdcl_automates_narrowWidth hn S hs.2.1 r⟩

/-- **`Horn-3-SAT` `CSP` Polynomial `CDCL` Upper Bound (`cdcl_horn3_csp_poly_ub`):**
every unsatisfiable `Horn-3-SAT` CSP instance admits guided `CDCL` in `O(n ^ 6)` conflicts and
oblivious randomized `CDCL` w.h.p. in `O(r * n ^ 11)` restart trials under ANY asserting scheme. -/
theorem cdcl_horn3_csp_poly_ub {n : Nat}
    (I : CSPInstance horn3Template n) (hunsat : CSPUnsat I)
    (S : AssertingLearningScheme (n * 2)) :
    let F := cspToCNF I
    (∃ σ : CDCLRefutation F,
      cdclConflicts σ ≤ (2 * (n * 2) + 1) ^ 5 * (5 * (n * 2 + 1)) + 1 ∧
      σ.size ≤ (2 * (n * 2) + 1) ^ 5 * (5 * (n * 2 + 1) * (n * 2 + 2)) + (n * 2 + 1)) ∧
    (0 < n → ∀ r : Nat, ∃ T₀ : Nat,
      T₀ ≤ 2 * ((2 * (n * 2) + 1) ^ 5 * 5 * (n * 2 + 1) + 1) * (2 * (n * 2)) ^ 5 ∧
      2 ^ r * randomCDCLFailCount S 5 F (r * T₀) ≤ ((2 * (n * 2)) ^ 5) ^ (r * T₀)) := by
  have hh := horn3_csp_unit_prop_poly_dagRes I hunsat
  exact ⟨aft_cdcl_simulates_narrowWidth_poly S hh.2.1,
    fun hn r => aft_random_cdcl_automates_narrowWidth (by omega) S hh.2.1 r⟩

/-- **Direct `Horn-3-CNF` Polynomial `CDCL` Upper Bound (`cdcl_horn3CNF_poly_ub`):**
every unsatisfiable `Horn-3-CNF` formula `F : CNF n` admits guided `CDCL` in at most
`(2 * n + 1) ^ 2 * (2 * (n + 1)) + 1` conflicts (`O(n ^ 3)`) and oblivious randomized `CDCL`
w.h.p. in `O(r * n ^ 5)` restart trials under ANY asserting learning scheme. -/
theorem cdcl_horn3CNF_poly_ub {n : Nat} {F : CNF n}
    (hHorn : IsHornCNF F = true) (hw3 : cnfWidth F ≤ 3) (hunsat : F.Unsatisfiable)
    (S : AssertingLearningScheme n) :
    (∃ σ : CDCLRefutation F,
      cdclConflicts σ ≤ (2 * n + 1) ^ 2 * (2 * (n + 1)) + 1 ∧
      σ.size ≤ (2 * n + 1) ^ 2 * (2 * (n + 1) * (n + 2)) + (n + 1)) ∧
    (0 < n → ∀ r : Nat, ∃ T₀ : Nat,
      T₀ ≤ 2 * ((2 * n + 1) ^ 2 * 2 * (n + 1) + 1) * (2 * n) ^ 2 ∧
      2 ^ r * randomCDCLFailCount S 2 F (r * T₀) ≤ ((2 * n) ^ 2) ^ (r * T₀)) := by
  have hh := horn3CNF_unit_prop_poly_dagRes_and_sa hHorn hw3 hunsat
  exact ⟨aft_cdcl_simulates_narrowWidth_poly S hh.1,
    fun hn r => aft_random_cdcl_automates_narrowWidth hn S hh.1 r⟩

/-! ## Section 3: BSW Width-to-Conflict Bridge & Unconditional `2^{Ω(n)}` `CDCL` Lower Bounds -/

/-- **General `DAGRes`-to-`CDCL` Conflict Lower-Bound Transfer
(`cdcl_conflicts_lb_of_dagRes_lb`):**
if every `DAGResProof cnf` has size at least `L`, then EVERY `σ : CDCLRefutation cnf` (under
arbitrary restarts, decision orderings, and clause-learning schemes) satisfies
`L ≤ cnf.length + 1 + cdclConflicts σ * (n + 1)` and `L ≤ cnf.length + 1 + σ.size * (n + 1)`. -/
theorem cdcl_conflicts_lb_of_dagRes_lb {n L : Nat} {cnf : CNF n}
    (hlb : ∀ δ : DAGResProof cnf, L ≤ δ.size) (σ : CDCLRefutation cnf) :
    L ≤ cnf.length + 1 + cdclConflicts σ * (n + 1) ∧
    L ≤ cnf.length + 1 + σ.size * (n + 1) := by
  obtain ⟨δ, hδ⟩ := cdclRefutation_to_dagRes_conflicts σ
  have hL := Nat.le_trans (hlb δ) hδ
  have hcs := cdclConflicts_le_size σ
  exact ⟨hL, Nat.le_trans hL (Nat.add_le_add_left (Nat.mul_le_mul_right _ hcs) _)⟩

/-- **Ben-Sasson–Wigderson Width-to-`CDCL`-Conflicts Trade-Off
(`bsw_width_to_cdcl_conflicts_lb`):**
for EVERY `cnf : CNF n` and EVERY `σ : CDCLRefutation cnf` (arbitrary restarts and learning),
large resolution refutation width forces exponentially many `CDCL` conflicts:
`2 ^ ((minDAGResWidth cnf - cnfWidth cnf) ^ 2 / (8 * n)) ≤ cnf.length + 1 +
cdclConflicts σ * (n + 1)`. -/
theorem bsw_width_to_cdcl_conflicts_lb {n : Nat} (cnf : CNF n) :
    (∀ σ : CDCLRefutation cnf,
      2 ^ ((minDAGResWidth cnf - cnfWidth cnf) ^ 2 / (8 * n)) ≤
        cnf.length + 1 + cdclConflicts σ * (n + 1)) ∧
    (∀ w : Nat, (∀ π : DAGResProof cnf, w ≤ π.width) →
      ∀ σ : CDCLRefutation cnf,
        2 ^ ((w - cnfWidth cnf) ^ 2 / (8 * n)) ≤
          cnf.length + 1 + cdclConflicts σ * (n + 1)) := by
  have hbsw := bsw_general_width_size_tradeoff cnf
  exact ⟨fun σ => (cdcl_conflicts_lb_of_dagRes_lb hbsw.2.1 σ).1,
    fun w hw σ => (cdcl_conflicts_lb_of_dagRes_lb (hbsw.2.2.2 w hw) σ).1⟩

/-- **Chvátal–Szemerédi Random `k`-CNF `2^{Ω(n)}` `CDCL+Restarts` Conflict Lower Bound
(`chvatal_szemeredi_random_kcnf_cdcl_exp_lb`):**
for `k ≥ 3`, clause density `Δ ≥ 2 ^ k * ln 2`, and `n ≥ randomKCNFDAGThreshold k Δ`, with high
probability over `KCNF n k (Δ * n)`, EVERY `CDCLRefutation F.toCNF` (arbitrary restarts,
decision heuristic, and clause-learning scheme) requires `2 ^ (n / randomKCNFDAGSizeConst k Δ)`
conflicts up to the polynomial factor `F.toCNF.length + 1` and `n + 1`. -/
theorem chvatal_szemeredi_random_kcnf_cdcl_exp_lb {n k Δ : Nat}
    (hk : 3 ≤ k) (hΔ_thresh : (2 : ℝ) ^ k * Real.log 2 ≤ (Δ : ℝ))
    (hn : randomKCNFDAGThreshold k Δ ≤ n) :
    (∀ F ∈ goodRandomKCNFs n k Δ,
      F.toCNF.Unsatisfiable ∧
      ∀ σ : CDCLRefutation F.toCNF,
        2 ^ (n / randomKCNFDAGSizeConst k Δ) ≤
          F.toCNF.length + 1 + cdclConflicts σ * (n + 1)) ∧
    (satKCNFs n k (Δ * n)).card * 2 ^ (n / unsatDecayBase k Δ) ≤
      Fintype.card (KCNF n k (Δ * n)) ∧
    (Finset.univ \ goodRandomKCNFs n k Δ).card * n ≤
      goodRandomKCNFBadConst k Δ * Fintype.card (KCNF n k (Δ * n)) := by
  obtain ⟨hgood, hsat, hbad⟩ := chvatal_szemeredi_random_kcnf_dagRes_exp_lb hk hΔ_thresh hn
  refine ⟨fun F hF => ?_, hsat, by convert hbad⟩
  obtain ⟨hunsat, hdag, _⟩ := hgood F hF
  exact ⟨hunsat, fun σ => (cdcl_conflicts_lb_of_dagRes_lb (fun δ => (hdag δ).2) σ).1⟩

/-- **Random `3`-CNF `2^{Ω(n)}` `CDCL+Restarts` Conflict Lower Bound
(`random_3cnf_cdcl_exp_lb`):**
for clause density `Δ ≥ 6` and `n ≥ randomKCNFDAGThreshold 3 Δ`, w.h.p. EVERY
`CDCLRefutation F.toCNF` requires `2 ^ (n / randomKCNFDAGSizeConst 3 Δ)` conflicts up to
`F.toCNF.length + 1` and `n + 1`. -/
theorem random_3cnf_cdcl_exp_lb {n Δ : Nat} (hΔ : 6 ≤ Δ)
    (hn : randomKCNFDAGThreshold 3 Δ ≤ n) :
    (∀ F ∈ goodRandomKCNFs n 3 Δ,
      F.toCNF.Unsatisfiable ∧
      ∀ σ : CDCLRefutation F.toCNF,
        2 ^ (n / randomKCNFDAGSizeConst 3 Δ) ≤
          F.toCNF.length + 1 + cdclConflicts σ * (n + 1)) ∧
    (satKCNFs n 3 (Δ * n)).card * 2 ^ (n / (2 * 7 ^ Δ)) ≤
      Fintype.card (KCNF n 3 (Δ * n)) ∧
    (Finset.univ \ goodRandomKCNFs n 3 Δ).card * n ≤
      goodRandomKCNFBadConst 3 Δ * Fintype.card (KCNF n 3 (Δ * n)) := by
  obtain ⟨hgood, hsat, hbad⟩ := random_3cnf_dagRes_exp_lb hΔ hn
  refine ⟨fun F hF => ?_, hsat, by convert hbad⟩
  obtain ⟨hunsat, hdag, _⟩ := hgood F hF
  exact ⟨hunsat, fun σ => (cdcl_conflicts_lb_of_dagRes_lb (fun δ => (hdag δ).2) σ).1⟩

/-- **Explicit Expander Graph Bijective PHP `2^{Ω(n)}` `CDCL+Restarts` Conflict Lower Bound
(`explicitExpanderGraphPHP_cdcl_exp_lb`):**
for `6400000 ≤ n`, EVERY `CDCLRefutation` (arbitrary restarts and clause-learning) of the
explicit constant-degree bipartite expander bijective PHP formula requires `2 ^ (n /
expGraphResConst)` conflicts up to the linear formula size and variable count. -/
theorem explicitExpanderGraphPHP_cdcl_exp_lb {n : Nat} (hn : 6400000 ≤ n) :
    let G := explicitExpanderBipartiteGraph n
    let F := graphBijectivePHPCNF G
    ∀ σ : CDCLRefutation F,
      2 ^ (n / expGraphResConst) ≤ F.length + 1 + cdclConflicts σ * (G.numEdges + 1) := by
  intro G F σ
  exact (cdcl_conflicts_lb_of_dagRes_lb (explicitExpanderGraphPHP_dagRes_exp_lb hn).2 σ).1

/-- **`3D` Grid Tseitin `2^{Ω(m)}` `CDCL+Restarts` Conflict Lower Bound vs. Upper Bound
(`grid3_tseitin_cdcl_exp_lb`):**
on the `m × m × m` `3D` grid (`m ≥ 2`), EVERY `CDCLRefutation` requires `2 ^ ((m * m / 9 - 6) ^ 2
/ (24 * m ^ 3))` conflicts (exponential in `m = N ^ (1/3)`), while guided `CDCL` under ANY
asserting learning scheme `S` refutes it in `≤ 5 * m ^ 3 * 2 ^ (9 * m ^ 2 + 15) * (9 * (m ^ 2 +
1) * ((grid3Graph m).numE + 1)) + 1` conflicts. -/
theorem grid3_tseitin_cdcl_exp_lb (m : Nat) (hm : 2 ≤ m)
    (charge : Fin (grid3Graph m).numV → Bool)
    (hodd : totalCharge (grid3Graph m) charge = true)
    (S : AssertingLearningScheme (grid3Graph m).numE) :
    let G := grid3Graph m
    let F := tseitinCNF G charge
    (∀ σ : CDCLRefutation F,
      2 ^ ((m * m / 9 - 6) ^ 2 / (24 * (m * m * m))) ≤
        F.length + 1 + cdclConflicts σ * (G.numE + 1)) ∧
    (∃ σ₀ : CDCLRefutation F,
      cdclConflicts σ₀ ≤
        5 * (m * m * m) * 2 ^ (9 * m * m + 15) * (9 * (m * m + 1) * (G.numE + 1)) + 1) := by
  obtain ⟨hlb, π₀, hw₀, hsz₀⟩ := grid3_tseitin_dagRes_exp_lb m hm charge hodd
  have hub := guided_and_random_of_dagRes S π₀ (Nat.le_trans (narrowWidth_le_width π₀) hw₀) hsz₀
  exact ⟨fun σ => (cdcl_conflicts_lb_of_dagRes_lb (fun δ => (hlb δ).2) σ).1,
    ⟨hub.1.choose, hub.1.choose_spec.1⟩⟩

/-- **Explicit Margulis–Gabber–Galil Expander Tseitin `2^{Ω(n)}` `CDCL+Restarts` Conflict Lower
Bound (`explicit_mgt_tseitin_cdcl_exp_lb`):**
for `64 ≤ n`, EVERY `CDCLRefutation` (arbitrary restarts and clause learning) of the explicit
degree-`≤ 22` expander Tseitin formula `tseitinCNF (simpleGraphToTseitin (explicitMGTGraph n))
charge` requires `2 ^ ((n / 93 - 22) ^ 2 / (176 * n))` conflicts up to the linear formula size
and `G.numE + 1`. -/
theorem explicit_mgt_tseitin_cdcl_exp_lb (n : Nat) (hn : 64 ≤ n)
    (charge : Fin (simpleGraphToTseitin (explicitMGTGraph n)).numV → Bool)
    (hodd : totalCharge (simpleGraphToTseitin (explicitMGTGraph n)) charge = true) :
    let G := simpleGraphToTseitin (explicitMGTGraph n)
    let F := tseitinCNF G charge
    TseitinHasMaxDeg G 22 ∧
    G.numE ≤ 22 * n ∧
    n / 93 ≤ carvingWidth G ∧
    n / 2046 ≤ branchWidth (tseitinToHypergraph G) ∧
    ∀ σ : CDCLRefutation F,
      2 ^ ((n / 93 - 22) ^ 2 / (176 * n)) ≤ F.length + 1 + cdclConflicts σ * (G.numE + 1) := by
  obtain ⟨hdeg, hE, hcw, hbw, hlb⟩ := explicit_mgt_tseitin_dagRes_exp_lb n hn charge hodd
  exact ⟨hdeg, hE, hcw, hbw,
    fun σ => (cdcl_conflicts_lb_of_dagRes_lb (fun δ => (hlb δ).2) σ).1⟩

/-- **Explicit Boundary-Expander `k`-CNF `2^{Ω(n)}` `CDCL+Restarts` Conflict Lower Bounds
(`expanderKCNF_families_exp_cdcl_lb`):**
there exists a uniform constant `C ≥ 1` such that for all `n ≥ C`, EVERY `CDCLRefutation`
(arbitrary restarts and learning) of `expanderMod2CNF n`, `expanderMod3CNF n`, and
`universalExpanderKCNF n` requires `2 ^ (n / C)` conflicts up to the linear formula size and
variable count. -/
theorem expanderKCNF_families_exp_cdcl_lb :
    ∃ C : Nat, 1 ≤ C ∧ ∀ (n : Nat), C ≤ n →
      (∀ σ : CDCLRefutation (expanderMod2CNF n),
        2 ^ (n / C) ≤ (expanderMod2CNF n).length + 1 + cdclConflicts σ * (n + 1)) ∧
      (∀ σ : CDCLRefutation (expanderMod3CNF n),
        2 ^ (n / C) ≤ (expanderMod3CNF n).length + 1 + cdclConflicts σ * (2 * n + 1)) ∧
      (∀ σ : CDCLRefutation (universalExpanderKCNF n),
        2 ^ (n / C) ≤
          (universalExpanderKCNF n).length + 1 + cdclConflicts σ * (3 * n + 1 + 1)) := by
  obtain ⟨C, hC, hall⟩ := expanderKCNF_families_exp_dagRes_lb
  refine ⟨C, hC, fun n hn => ?_⟩
  obtain ⟨h2, h3, hu⟩ := hall n hn
  exact ⟨fun σ => (cdcl_conflicts_lb_of_dagRes_lb (fun δ => (h2 δ).2) σ).1,
    fun σ => (cdcl_conflicts_lb_of_dagRes_lb (fun δ => (h3 δ).2) σ).1,
    fun σ => (cdcl_conflicts_lb_of_dagRes_lb (fun δ => (hu δ).2) σ).1⟩

end PNP.AFTBoundedTreeWidthAndRestartBounds
