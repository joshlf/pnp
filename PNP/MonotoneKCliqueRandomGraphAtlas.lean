/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import PNP.BoundedDepthFregeAndInterpolation
import PNP.MonotoneKWAndRazborovBarrier
import PNP.MonotoneNCHierarchyCore
import PNP.MonotoneNCHierarchySeparations
import PNP.MonotoneVsNonMonotoneProofsAtlas
import PNP.AC0ParityLowerBound
import PNP.RossmanThresholdGraphPatternCore
import PNP.RossmanQuasiSunflowersAndBoundedApprox
import PNP.RossmanAverageCaseKCliqueMonotoneLB

/-!
# Capstone Atlas: Monotone Complexity of `k`-Clique on Random Graphs (Rossman 2014)

This capstone atlas bundles the complete four-module Lean 4 mechanization of Benjamin Rossman's
paper *"The Monotone Complexity of `k`-Clique on Random Graphs"*, *SIAM Journal on Computing*
**43**(1):256–279 (2014), `doi:10.1137/110839059` (preliminary version in *FOCS 2010*,
`doi:10.1109/focs.2010.26`), together with the surrounding monotone and constant-depth circuit
complexity landscape in `PNP`.

## Architecture Across the Four Modules

1. `PNP.RossmanThresholdGraphPatternCore`:
   - Finite Erdős–Rényi probability model `G(n, p)` over `UGraph n := UndirEdge n → Bool`,
     independent graph-union coupling (`erProb_union_indep`), FKG for decreasing events,
     and the finite extended Janson inequality (`janson_extended`).
   - Balanced subgraph density `m(K_k) = (k - 1) / 2` (`maxSubgraphDensity_cliqueEdges`),
     threshold potential `Φ_k(H) = |V*(H)| - (2 / (k - 1)) |E(H)|` with exact parabola bounds
     `Φ_k(H) ≥ 4 / 3` on nonempty small patterns (`|V*(H)| ≤ k / 2`) and `Φ_k(H) ≥ (k + 1) / 4`
     on all medium patterns (`thresholdPotential_small_ge`, `thresholdPotential_medium_ge`).
   - Exact threshold `k`-clique first- and second-moment bounds (`erExpect_cliqueCount`,
     `erExpect_cliqueCount_sq_threshold_le`, `erProb_kClique_theta_one`) and Cauchy–Schwarz
     planted-clique false-negative reduction (`planted_clique_false_neg_sq_le`).
2. `PNP.RossmanQuasiSunflowersAndBoundedApprox`:
   - Rossman's **quasi-sunflower lemma** (`rossman_quasi_sunflower_lemma`) and explicit
     quantitative contrast (`classical_sunflower_vs_quasi_sunflower_contrast`) against classical
     Erdős–Rado sunflowers (`erdos_rado_sunflower`), demonstrating why `p`-biased quasi-sunflowers
     succeed for **constant** `k ≥ 4` at `p = Θ_k(n^{-2/(k-1)})`.
   - Section 6 closure operator `closureFn` over small-or-medium patterns with lattice laws,
     Janson error bound (`closureFn_error_le`), minterm support bound
     (`closureFn_minterms_smallOrMedium`), closed minterm weight bound (`closed_minterm_weight_le`),
     and the gate-by-gate master circuit approximation theorem (`rossman_circuit_approx_master`).
3. `PNP.RossmanAverageCaseKCliqueMonotoneLB`:
   - **Rossman Theorem 1** (`rossman_monotone_kclique_dichotomy`, `rossman_monotone_kclique_size_lb`):
     unconditional `Ω_k(n^{k/4 + 1/8})` (and strictly `> n^{k/4}`) monotone circuit lower bound
     for every constant `k ≥ 4`, absorbing all `(log n)^{C(k,2)}` factors into the `+ 1/4`
     medium-pattern potential surplus.
   - **Single-threshold one-sided / exact lower bound** (`rossman_single_threshold_one_sided_lb`)
     at exact `p = n^{-2/(k-1)}`.
   - **Rossman Theorem 1.2** (`rossman_two_threshold_average_case_lb`): two-threshold average-case
     lower bound over `(p₁, p₂) = ((1 - 1/k²) p_th, p₁ + q - p₁ q)` with `Pr_{p₁}[k-Clique] ≥ 1/16`,
     `Pr_{p₂}[¬k-Clique] ≥ 1/2`, and strict `> n^{k/4}` (`Ω_k(n^{k/4 + 1/8})`) monotone circuit
     lower bound for every well-formed circuit with `FN₁ ≤ 1/4096` and `FP₂ ≤ 1/8`.
   - **Corollaries & hierarchy**: constant-`k` monotone formula depth (`> (k/4) log₂ n`),
     monotone Karchmer–Wigderson game depth (`rossman_kw_depth_lb`), unbounded-fan-in monotone
     `AC⁰` wire lower bound (`rossman_monoAC0_wire_lb`), explicit `O(n^k)` brute-force `mNC^1`
     monotone circuit upper bound (`bruteForceKCliqueCircuit_exists`), and unconditional fixed-`k`
     monotone clique size hierarchy (`fixed_k_monotone_clique_hierarchy`).
4. `PNP.MonotoneKCliqueRandomGraphAtlas` (this module):
   - Packages M1–M3 in `RossmanKCliqueRandomGraphAtlas`, proves concrete small-`k` witnesses
     (`k = 4`, `k = 5`, and `k₁ = 2` vs. `k₂ = 9` fixed-`k` hierarchy), and unifies the entire
     development with the published `PNP` monotone circuit, `mNC` hierarchy, monotone Frege, and
     `AC⁰` parity lower-bound atlases in `monotone_kclique_random_graph_grand_atlas`.

## Scope, Constants, and Prior Art Notes

- **Unconditional regime:** All main lower bounds hold unconditionally for every constant `k ≥ 4`
  and every `n` above explicit closed-form thresholds in `rossmanConst k c₀` and
  `thresholdConst k`, with complete kernel-checked proofs using only the three standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`).
- **Two-threshold vs. single-threshold average-case error:** As observed by Rossman (2014,
  Section 1), a single-threshold monotone circuit can achieve two-sided `o(1)` error against a
  single `G(n, p)` by thresholding global edge count, so Theorem 1.2 (`rossman_two_threshold_average_case_lb`)
  proves the two-sided average-case lower bound over the closely spaced threshold pair `p₁ < p₂`
  (both `Θ_k(n^{-2/(k-1)})`), while one-sided / exact circuits are handled directly at exact
  `p = n^{-2/(k-1)}` (`rossman_single_threshold_one_sided_lb`).
- **Exact exponent:** The `+ 1/4` potential surplus on medium patterns (`Φ_k(H) ≥ (k + 1) / 4`)
  yields strict `Ω_k(n^{k/4 + 1/8})` and `> n^{k/4}` cleanly without polylog loss. Subsequent
  literature (Cavalar–Kumar–Rossman 2020/2025) sharpens the monotone exponent toward `n^{k/2}`
  for constant `k`; in constant-depth non-monotone `AC⁰`, Rossman (2008, *STOC*) independently
  established `Ω(n^{k/4})` for constant `k`-Clique.
-/

namespace PNP.MonotoneKCliqueRandomGraphAtlas

open PNP.FiniteSearch
open PNP.BoundedDepthFregeAndInterpolation
open PNP.MonotoneKWAndRazborovBarrier
open PNP.MonotoneNCHierarchyCore
open PNP.MonotoneNCHierarchySeparations
open PNP.MonotoneSequentMLK
open PNP.MEFMonotoneThreshold
open PNP.MonotoneVsNonMonotoneProofsAtlas
open PNP.ConstructiveKarpLipton
open PNP.AC0ParityLowerBound
open PNP.RossmanThresholdGraphPatternCore
open PNP.RossmanQuasiSunflowersAndBoundedApprox
open PNP.RossmanAverageCaseKCliqueMonotoneLB

/-! ## Section 1: Packaged Rossman (2014) Monotone `k`-Clique Atlas Structure -/

/-- Structured capstone bundle collecting the core unconditional theorems across Modules 1–3 of
the Rossman (2014) monotone `k`-Clique on random graphs mechanization. -/
structure RossmanKCliqueRandomGraphAtlas where
  -- M1: Exact maximum subgraph density `m(K_k) = (k - 1) / 2` of every `k`-clique (`k ≥ 2`).
  clique_max_density :
    ∀ {n : Nat} {S : Finset (Fin n)}, 2 ≤ S.card →
      maxSubgraphDensity (cliqueEdges S) = ((S.card : ℝ) - 1) / 2
  -- M1: Finite extended Janson inequality over arbitrary finite product spaces.
  extended_janson :
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℝ}, 0 ≤ p → p ≤ 1 →
      ∀ F : Finset (Finset ι),
        let μ := ∑ A ∈ F, p ^ A.card
        let Δoff := ∑ A ∈ F, ∑ B ∈ F.filter (fun B => B ≠ A ∧ (A ∩ B).Nonempty), p ^ (A ∪ B).card
        bernoulliProb p (fun x => ∀ A ∈ F, ¬ ∀ i ∈ A, x i = true) ≤
          Real.exp (-(μ ^ 2 / (2 * (μ + Δoff))))
  -- M1: `Θ(1)` `k`-clique existence & non-existence probability at the threshold density.
  threshold_kclique_theta_one :
    ∀ {n k : Nat}, 4 ≤ k → 2 * k ≤ n →
      ∀ {c p μ₀ : ℝ}, 0 < c → 0 < p → p ≤ 1 → 0 < μ₀ →
        p = c * (n : ℝ) ^ (-(2 : ℝ) / ((k : ℝ) - 1)) →
        μ₀ ≤ (n.choose k : ℝ) * p ^ (k.choose 2) →
        (n.choose k : ℝ) * p ^ (k.choose 2) ≤ (1 : ℝ) / 2 →
        (k : ℝ) ^ (2 * k + 1) * (max 1 c⁻¹) ^ (k.choose 2) ≤ (n : ℝ) →
        μ₀ / 2 ≤ erProb n p (fun G => kCliqueBool n k G = true) ∧
        (1 : ℝ) / 2 ≤ erProb n p (fun G => kCliqueBool n k G = false)
  -- M2: Rossman's `p`-biased quasi-sunflower lemma on edge-pattern families.
  quasi_sunflower :
    ∀ {n w : Nat} {p γ : ℝ}, 0 < p → p ≤ 1 → 1 ≤ γ →
      ∀ F : Finset (Finset (UndirEdge n)), (∀ A ∈ F, A.card ≤ w) →
        (2 ^ (w + 2) * γ) ^ w < thresholdWeight p F →
        ∃ B : Finset (UndirEdge n),
          (∃ A ∈ F, B ⊂ A) ∧ IsQuasiSunflower p γ (F.filter fun A => B ⊆ A) B
  -- M2: Quantitative separation of classical Erdős–Rado vs. Rossman quasi-sunflower thresholds.
  sunflower_vs_quasi_sunflower :
    ∀ {e r : Nat} {p γ : ℝ}, 2 ≤ e → 2 ≤ r → 0 < p → 1 ≤ γ →
      γ ≤ p ^ e * (r : ℝ) →
      (γ / 2) ^ e * (p⁻¹) ^ (e * (e - 1)) ≤ p ^ e * (sunflowerThreshold e r : ℝ)
  -- M2: Master gate-by-gate Section 6 closure/trimming circuit approximation theorem.
  circuit_approx_master :
    ∀ {n k : Nat}, 4 ≤ k → k ≤ n →
      ∀ {c₀ p γ : ℝ}, 0 < c₀ → 0 < p → p ≤ 1 → 1 ≤ γ →
        p + Real.exp (-γ) < 1 →
        p = c₀ * (n : ℝ) ^ (-(2 : ℝ) / ((k : ℝ) - 1)) →
        ∀ C : MonotoneCircuit (n * n), C.WellFormed →
          let A := approxCircuit n k p γ C
          let Mcoeff : ℝ :=
            ((k + 1 : Nat) : ℝ) * ((k.choose 2 + 1 : Nat) : ℝ) *
              (2 ^ (k.choose 2 + 2) * γ) ^ (k.choose 2) *
              (max 1 c₀⁻¹) ^ (k.choose 2) * (k : ℝ) ^ k
          erProb n p (fun G => A.trimmed G = true ∧ C.eval (graphToAssign G) = false) ≤
              (C.size : ℝ) * ((smallOrMediumPatterns n k).card : ℝ) * Real.exp (-γ) ∧
            randomCliqueProb n k (fun K => C.eval (graphToAssign K) = true ∧ A.trimmed K = false) ≤
              (C.size : ℝ) * Mcoeff * (n : ℝ) ^ (-(((k : ℝ) + 1) / 4)) ∧
            ((∀ G : UGraph n, A.trimmed G = true) ∨
              randomCliqueProb n k (fun K => A.trimmed K = true) ≤ Mcoeff * (n : ℝ) ^ (-(4 : ℝ) / 3))
  -- M3: Rossman Theorem 1 (`Ω_k(n^{k/4 + 1/8})` and `> n^{k/4}` monotone circuit LB).
  theorem1_size_lb :
    ∀ {n k : Nat}, 4 ≤ k → 2 * k ≤ n →
      ∀ {c₀ p ε : ℝ}, 0 < c₀ → 0 < p → p ≤ 1 / 2 → 0 < ε →
        p = c₀ * (n : ℝ) ^ (-(2 : ℝ) / ((k : ℝ) - 1)) →
        2 * rossmanConst k c₀ / ε ≤ (n : ℝ) ^ ((1 : ℝ) / 8) →
        ∀ C : MonotoneCircuit (n * n), C.WellFormed →
          ε ≤ randomCliqueProb n k (fun K => C.eval (graphToAssign K) = true) →
          (n : ℝ) ^ (-(k : ℝ)) < erProb n p (fun G => C.eval (graphToAssign G) = false) →
          (ε / (2 * rossmanConst k c₀)) * (n : ℝ) ^ ((k : ℝ) / 4 + 1 / 8) < (C.size : ℝ) ∧
          (n : ℝ) ^ ((k : ℝ) / 4) < (C.size : ℝ)
  -- M3: Single-threshold one-sided / exact LB at `p = n^{-2/(k-1)}`.
  single_threshold_one_sided_lb :
    ∀ {n k : Nat}, 4 ≤ k → 2 * k ≤ n →
      2 * rossmanConst k 1 ≤ (n : ℝ) ^ ((1 : ℝ) / 8) →
      ∀ C : MonotoneCircuit (n * n), C.WellFormed →
        (∀ S : Finset (Fin n), S.card = k → C.eval (cliqueAssign S) = true) →
        erProb n ((n : ℝ) ^ (-(2 : ℝ) / ((k : ℝ) - 1)))
          (fun G => C.eval (graphToAssign G) = true ∧ kCliqueBool n k G = false) ≤ 1 / 2 →
        (1 / (2 * rossmanConst k 1)) * (n : ℝ) ^ ((k : ℝ) / 4 + 1 / 8) < (C.size : ℝ) ∧
        (n : ℝ) ^ ((k : ℝ) / 4) < (C.size : ℝ)
  -- M3: Rossman Theorem 1.2 two-threshold average-case `G(n, p)` monotone LB.
  theorem1_2_two_threshold_lb :
    ∀ {n k : Nat}, 4 ≤ k → 2 * k * k ≤ n →
      thresholdConst k * (n : ℝ) ^ (-(2 : ℝ) / ((k : ℝ) - 1)) ≤ 1 / 2 →
      (k : ℝ) ^ (2 * k + 1) *
        (max 1 ((1 - 1 / (k : ℝ) ^ 2) * thresholdConst k)⁻¹) ^ (k.choose 2) ≤ (n : ℝ) →
      4 * rossmanConst k (thresholdConst k / (k : ℝ) ^ 2) ≤ (n : ℝ) ^ ((1 : ℝ) / 8) →
      let p_th := thresholdConst k * (n : ℝ) ^ (-(2 : ℝ) / ((k : ℝ) - 1))
      let p₁ := (1 - 1 / (k : ℝ) ^ 2) * p_th
      let q := (1 / (k : ℝ) ^ 2) * p_th
      let p₂ := p₁ + q - p₁ * q
      (1 : ℝ) / 16 ≤ erProb n p₁ (fun G => kCliqueBool n k G = true) ∧
      (1 : ℝ) / 2 ≤ erProb n p₂ (fun G => kCliqueBool n k G = false) ∧
      ∀ C : MonotoneCircuit (n * n), C.WellFormed →
        erProb n p₁ (fun G => C.eval (graphToAssign G) = false ∧ kCliqueBool n k G = true) ≤ 1 / 4096 →
        erProb n p₂ (fun G => C.eval (graphToAssign G) = true ∧ kCliqueBool n k G = false) ≤ 1 / 8 →
        (1 / (4 * rossmanConst k (thresholdConst k / (k : ℝ) ^ 2))) *
          (n : ℝ) ^ ((k : ℝ) / 4 + 1 / 8) < (C.size : ℝ) ∧
        (n : ℝ) ^ ((k : ℝ) / 4) < (C.size : ℝ)
  -- M3: Constant-`k` monotone formula depth, KW depth, and monotone `AC⁰` wire LBs.
  formula_kw_ac0_lbs :
    (∀ {n k : Nat}, 4 ≤ k → 2 * k ≤ n →
      ∀ {c₀ p ε : ℝ}, 0 < c₀ → 0 < p → p ≤ 1 / 2 → 0 < ε →
        p = c₀ * (n : ℝ) ^ (-(2 : ℝ) / ((k : ℝ) - 1)) →
        2 * rossmanConst k c₀ / ε ≤ (n : ℝ) ^ ((1 : ℝ) / 8) →
        ∀ φ : MonoFormula (n * n),
          ε ≤ randomCliqueProb n k (fun K => φ.eval (graphToAssign K) = true) →
          (n : ℝ) ^ (-(k : ℝ)) < erProb n p (fun G => φ.eval (graphToAssign G) = false) →
          (n : ℝ) ^ ((k : ℝ) / 4) < ((2 : ℝ) ^ φ.depth)) ∧
    (∀ {n k : Nat}, 4 ≤ k → 2 * k ≤ n →
      ∀ {c₀ p ε : ℝ}, 0 < c₀ → 0 < p → p ≤ 1 / 2 → 0 < ε →
        p = c₀ * (n : ℝ) ^ (-(2 : ℝ) / ((k : ℝ) - 1)) →
        2 * rossmanConst k c₀ / ε ≤ (n : ℝ) ^ ((1 : ℝ) / 8) →
        ∀ (f : Assignment (n * n) → Bool) (π : KWProtocol (n * n)), π.SolvesMonoKW f →
          ε ≤ randomCliqueProb n k (fun K => f (graphToAssign K) = true) →
          (n : ℝ) ^ (-(k : ℝ)) < erProb n p (fun G => f (graphToAssign G) = false) →
          (n : ℝ) ^ ((k : ℝ) / 4) < ((2 : ℝ) ^ π.depth)) ∧
    (∀ {n k : Nat}, 4 ≤ k → 2 * k ≤ n →
      ∀ {c₀ p ε : ℝ}, 0 < c₀ → 0 < p → p ≤ 1 / 2 → 0 < ε →
        p = c₀ * (n : ℝ) ^ (-(2 : ℝ) / ((k : ℝ) - 1)) →
        2 * rossmanConst k c₀ / ε ≤ (n : ℝ) ^ ((1 : ℝ) / 8) →
        ∀ C : MonoAC0Circuit (n * n), C.WellFormed →
          ε ≤ randomCliqueProb n k (fun K => C.eval (graphToAssign K) = true) →
          (n : ℝ) ^ (-(k : ℝ)) < erProb n p (fun G => C.eval (graphToAssign G) = false) →
          (ε / (2 * rossmanConst k c₀)) * (n : ℝ) ^ ((k : ℝ) / 4 + 1 / 8) < (C.wireCount : ℝ) ∧
          (n : ℝ) ^ ((k : ℝ) / 4) < (C.wireCount : ℝ))
  -- M3: Explicit brute-force `O(n^k)` `mNC^1` monotone circuit upper bound for `k`-Clique.
  brute_force_upper_bound :
    ∀ n k : Nat,
      ∃ C : MonotoneCircuit (n * n),
        C.WellFormed ∧
        (∀ G : UGraph n, C.eval (graphToAssign G) = kCliqueBool n k G) ∧
        C.size ≤ (k.choose 2 + 1) * n.choose k ∧
        circuitDepth C ≤ (Nat.log 2 (k.choose 2 + 1) + 1) + (Nat.log 2 (n.choose k + 1) + 1)
  -- M3: Unconditional fixed-`k` monotone circuit size hierarchy (`k₁`-Clique vs. `k₂`-Clique).
  fixed_k_hierarchy :
    ∀ {n k₁ k₂ : Nat}, 2 ≤ k₁ → 4 * k₁ + 1 ≤ k₂ → 2 * k₂ * k₂ ≤ n →
      thresholdConst k₂ * (n : ℝ) ^ (-(2 : ℝ) / ((k₂ : ℝ) - 1)) ≤ 1 / 2 →
      (k₂ : ℝ) ^ (2 * k₂ + 1) *
        (max 1 ((1 - 1 / (k₂ : ℝ) ^ 2) * thresholdConst k₂)⁻¹) ^ (k₂.choose 2) ≤ (n : ℝ) →
      4 * rossmanConst k₂ (thresholdConst k₂ / (k₂ : ℝ) ^ 2) ≤ (n : ℝ) ^ ((1 : ℝ) / 8) →
      (∃ C₁ : MonotoneCircuit (n * n),
        C₁.WellFormed ∧
        (∀ G : UGraph n, C₁.eval (graphToAssign G) = kCliqueBool n k₁ G) ∧
        C₁.size ≤ n ^ k₁ ∧
        circuitDepth C₁ ≤ (Nat.log 2 (k₁.choose 2 + 1) + 1) + (Nat.log 2 (n.choose k₁ + 1) + 1)) ∧
      (let p_th := thresholdConst k₂ * (n : ℝ) ^ (-(2 : ℝ) / ((k₂ : ℝ) - 1))
       let p₁ := (1 - 1 / (k₂ : ℝ) ^ 2) * p_th
       let q := (1 / (k₂ : ℝ) ^ 2) * p_th
       let p₂ := p₁ + q - p₁ * q
       ∀ C₂ : MonotoneCircuit (n * n), C₂.WellFormed →
         erProb n p₁ (fun G => C₂.eval (graphToAssign G) = false ∧ kCliqueBool n k₂ G = true) ≤ 1 / 4096 →
         erProb n p₂ (fun G => C₂.eval (graphToAssign G) = true ∧ kCliqueBool n k₂ G = false) ≤ 1 / 8 →
         n ^ k₁ < C₂.size)

/-- Canonical proof of `RossmanKCliqueRandomGraphAtlas`, assembling all proven theorems
from Modules 1–3 with zero axioms beyond Lean's standard three. -/
theorem rossmanKCliqueRandomGraphAtlas : RossmanKCliqueRandomGraphAtlas where
  clique_max_density := @maxSubgraphDensity_cliqueEdges
  extended_janson := @janson_extended
  threshold_kclique_theta_one := @erProb_kClique_theta_one
  quasi_sunflower := @rossman_quasi_sunflower_lemma
  sunflower_vs_quasi_sunflower := @classical_sunflower_vs_quasi_sunflower_contrast
  circuit_approx_master := @rossman_circuit_approx_master
  theorem1_size_lb := @rossman_monotone_kclique_size_lb
  single_threshold_one_sided_lb := @rossman_single_threshold_one_sided_lb
  theorem1_2_two_threshold_lb := @rossman_two_threshold_average_case_lb
  formula_kw_ac0_lbs :=
    ⟨@rossman_monoFormula_depth_lb, @rossman_kw_depth_lb, @rossman_monoAC0_wire_lb⟩
  brute_force_upper_bound := bruteForceKCliqueCircuit_exists
  fixed_k_hierarchy := @fixed_k_monotone_clique_hierarchy

/-! ## Section 2: Concrete Small-`k` Instantiations (`k = 4`, `k = 5`, `2`-Clique vs. `9`-Clique) -/

/-- **Concrete `k = 4` Superlinear Average-Case Monotone Circuit Lower Bound (`Ω(n^{9/8}) > n`):**
Specializing Rossman Theorem 1.2 to `4`-Clique at threshold density `Θ(n^{-2/3})` shows that every
well-formed monotone circuit achieving `FN₁ ≤ 1/4096` and `FP₂ ≤ 1/8` needs strictly more than `n`
gates (and `Ω(n^{9/8})` gates). -/
theorem rossman_k4_monotone_superlinear_lb {n : Nat} (hn32 : 32 ≤ n)
    (hp4_half : thresholdConst 4 * (n : ℝ) ^ (-(2 : ℝ) / 3) ≤ 1 / 2)
    (hn4_second :
      (4 : ℝ) ^ 9 * (max 1 ((1 - 1 / (4 : ℝ) ^ 2) * thresholdConst 4)⁻¹) ^ 6 ≤ (n : ℝ))
    (hn4_thresh :
      4 * rossmanConst 4 (thresholdConst 4 / (4 : ℝ) ^ 2) ≤ (n : ℝ) ^ ((1 : ℝ) / 8)) :
    let p_th := thresholdConst 4 * (n : ℝ) ^ (-(2 : ℝ) / 3)
    let p₁ := (1 - 1 / (4 : ℝ) ^ 2) * p_th
    let q := (1 / (4 : ℝ) ^ 2) * p_th
    let p₂ := p₁ + q - p₁ * q
    (1 : ℝ) / 16 ≤ erProb n p₁ (fun G => kCliqueBool n 4 G = true) ∧
    (1 : ℝ) / 2 ≤ erProb n p₂ (fun G => kCliqueBool n 4 G = false) ∧
    ∀ C : MonotoneCircuit (n * n), C.WellFormed →
      erProb n p₁ (fun G => C.eval (graphToAssign G) = false ∧ kCliqueBool n 4 G = true) ≤ 1 / 4096 →
      erProb n p₂ (fun G => C.eval (graphToAssign G) = true ∧ kCliqueBool n 4 G = false) ≤ 1 / 8 →
      (1 / (4 * rossmanConst 4 (thresholdConst 4 / (4 : ℝ) ^ 2))) *
        (n : ℝ) ^ ((9 : ℝ) / 8) < (C.size : ℝ) ∧
      n < C.size := by
  intro p_th p₁ q p₂
  have hnorm : ((4 : Nat) : ℝ) - 1 = 3 := by norm_num
  have hch4 : (4 : Nat).choose 2 = 6 := by decide
  have hp4' : thresholdConst 4 * (n : ℝ) ^ (-(2 : ℝ) / (((4 : Nat) : ℝ) - 1)) ≤ 1 / 2 := by
    rw [hnorm]; exact hp4_half
  have hn4' : ((4 : Nat) : ℝ) ^ (2 * 4 + 1) *
      (max 1 ((1 - 1 / ((4 : Nat) : ℝ) ^ 2) * thresholdConst 4)⁻¹) ^ ((4 : Nat).choose 2) ≤
      (n : ℝ) := by
    rw [hch4]; norm_num at hn4_second ⊢; exact hn4_second
  obtain ⟨h1, h2, hlb⟩ := rossman_two_threshold_average_case_lb (n := n) (k := 4) (le_refl 4)
    (by omega) hp4' hn4' hn4_thresh
  refine ⟨by rw [hnorm] at h1; exact h1, by rw [hnorm] at h2; exact h2, ?_⟩
  intro C hWF hFN₁ hFP₂
  have hres := hlb C hWF (by rw [hnorm]; exact hFN₁) (by rw [hnorm]; exact hFP₂)
  have hexp98 : ((4 : Nat) : ℝ) / 4 + 1 / 8 = (9 : ℝ) / 8 := by norm_num
  have hexp1 : ((4 : Nat) : ℝ) / 4 = 1 := by norm_num
  refine ⟨by have h := hres.1; rw [hexp98] at h; exact h, ?_⟩
  have hltR : (n : ℝ) < (C.size : ℝ) := by
    have h := hres.2; rw [hexp1, Real.rpow_one] at h; exact h
  exact Nat.cast_lt.mp hltR

/-- **Concrete `k = 5` Average-Case Monotone Circuit Lower Bound (`Ω(n^{11/8}) > n^{5/4}`):**
Specializes Rossman Theorem 1.2 to `5`-Clique at threshold density `Θ(n^{-1/2})`. -/
theorem rossman_k5_monotone_lb {n : Nat} (hn50 : 50 ≤ n)
    (hp5_half : thresholdConst 5 * (n : ℝ) ^ (-(1 : ℝ) / 2) ≤ 1 / 2)
    (hn5_second :
      (5 : ℝ) ^ 11 * (max 1 ((1 - 1 / (5 : ℝ) ^ 2) * thresholdConst 5)⁻¹) ^ 10 ≤ (n : ℝ))
    (hn5_thresh :
      4 * rossmanConst 5 (thresholdConst 5 / (5 : ℝ) ^ 2) ≤ (n : ℝ) ^ ((1 : ℝ) / 8)) :
    let p_th := thresholdConst 5 * (n : ℝ) ^ (-(1 : ℝ) / 2)
    let p₁ := (1 - 1 / (5 : ℝ) ^ 2) * p_th
    let q := (1 / (5 : ℝ) ^ 2) * p_th
    let p₂ := p₁ + q - p₁ * q
    (1 : ℝ) / 16 ≤ erProb n p₁ (fun G => kCliqueBool n 5 G = true) ∧
    (1 : ℝ) / 2 ≤ erProb n p₂ (fun G => kCliqueBool n 5 G = false) ∧
    ∀ C : MonotoneCircuit (n * n), C.WellFormed →
      erProb n p₁ (fun G => C.eval (graphToAssign G) = false ∧ kCliqueBool n 5 G = true) ≤ 1 / 4096 →
      erProb n p₂ (fun G => C.eval (graphToAssign G) = true ∧ kCliqueBool n 5 G = false) ≤ 1 / 8 →
      (1 / (4 * rossmanConst 5 (thresholdConst 5 / (5 : ℝ) ^ 2))) *
        (n : ℝ) ^ ((11 : ℝ) / 8) < (C.size : ℝ) ∧
      (n : ℝ) ^ ((5 : ℝ) / 4) < (C.size : ℝ) := by
  intro p_th p₁ q p₂
  have hnorm : -(2 : ℝ) / (((5 : Nat) : ℝ) - 1) = -(1 : ℝ) / 2 := by norm_num
  have hch5 : (5 : Nat).choose 2 = 10 := by decide
  have hp5' : thresholdConst 5 * (n : ℝ) ^ (-(2 : ℝ) / (((5 : Nat) : ℝ) - 1)) ≤ 1 / 2 := by
    rw [hnorm]; exact hp5_half
  have hn5' : ((5 : Nat) : ℝ) ^ (2 * 5 + 1) *
      (max 1 ((1 - 1 / ((5 : Nat) : ℝ) ^ 2) * thresholdConst 5)⁻¹) ^ ((5 : Nat).choose 2) ≤
      (n : ℝ) := by
    rw [hch5]; norm_num at hn5_second ⊢; exact hn5_second
  obtain ⟨h1, h2, hlb⟩ := rossman_two_threshold_average_case_lb (n := n) (k := 5) (by omega)
    (by omega) hp5' hn5' hn5_thresh
  refine ⟨by rw [hnorm] at h1; exact h1, by rw [hnorm] at h2; exact h2, ?_⟩
  intro C hWF hFN₁ hFP₂
  have hres := hlb C hWF (by rw [hnorm]; exact hFN₁) (by rw [hnorm]; exact hFP₂)
  have hexp118 : ((5 : Nat) : ℝ) / 4 + 1 / 8 = (11 : ℝ) / 8 := by norm_num
  have hexp54 : ((5 : Nat) : ℝ) / 4 = (5 : ℝ) / 4 := by norm_num
  exact ⟨by have h := hres.1; rw [hexp118] at h; exact h,
    by have h := hres.2; rw [hexp54] at h; exact h⟩

/-- **Concrete Fixed-`k` Separation Witness (`2`-Clique vs. `9`-Clique):**
For all sufficiently large `n`:
1. `2`-Clique (existence of any edge) is computed EXACTLY by a well-formed monotone circuit of
   size `≤ n ^ 2` and depth `O(log n)`,
2. EVERY well-formed monotone circuit deciding `9`-Clique on average over the Rossman threshold
   pair `(p₁, p₂)` requires strictly more than `n ^ 2` gates (`> n^{9/4}`). -/
theorem rossman_k2_vs_k9_monotone_hierarchy {n : Nat} (hn162 : 162 ≤ n)
    (hp9_half : thresholdConst 9 * (n : ℝ) ^ (-(1 : ℝ) / 4) ≤ 1 / 2)
    (hn9_second :
      (9 : ℝ) ^ 19 * (max 1 ((1 - 1 / (9 : ℝ) ^ 2) * thresholdConst 9)⁻¹) ^ 36 ≤ (n : ℝ))
    (hn9_thresh :
      4 * rossmanConst 9 (thresholdConst 9 / (9 : ℝ) ^ 2) ≤ (n : ℝ) ^ ((1 : ℝ) / 8)) :
    (∃ C₁ : MonotoneCircuit (n * n),
      C₁.WellFormed ∧
      (∀ G : UGraph n, C₁.eval (graphToAssign G) = kCliqueBool n 2 G) ∧
      C₁.size ≤ n ^ 2 ∧
      circuitDepth C₁ ≤ (Nat.log 2 (2 + 0) + 1) + (Nat.log 2 (n.choose 2 + 1) + 1)) ∧
    (let p_th := thresholdConst 9 * (n : ℝ) ^ (-(1 : ℝ) / 4)
     let p₁ := (1 - 1 / (9 : ℝ) ^ 2) * p_th
     let q := (1 / (9 : ℝ) ^ 2) * p_th
     let p₂ := p₁ + q - p₁ * q
     ∀ C₂ : MonotoneCircuit (n * n), C₂.WellFormed →
       erProb n p₁ (fun G => C₂.eval (graphToAssign G) = false ∧ kCliqueBool n 9 G = true) ≤ 1 / 4096 →
       erProb n p₂ (fun G => C₂.eval (graphToAssign G) = true ∧ kCliqueBool n 9 G = false) ≤ 1 / 8 →
       n ^ 2 < C₂.size) := by
  have hnorm : -(2 : ℝ) / (((9 : Nat) : ℝ) - 1) = -(1 : ℝ) / 4 := by norm_num
  have hch9 : (9 : Nat).choose 2 = 36 := by decide
  have hch2 : (2 : Nat).choose 2 + 1 = 2 := by decide
  have hp9' : thresholdConst 9 * (n : ℝ) ^ (-(2 : ℝ) / (((9 : Nat) : ℝ) - 1)) ≤ 1 / 2 := by
    rw [hnorm]; exact hp9_half
  have hn9' : ((9 : Nat) : ℝ) ^ (2 * 9 + 1) *
      (max 1 ((1 - 1 / ((9 : Nat) : ℝ) ^ 2) * thresholdConst 9)⁻¹) ^ ((9 : Nat).choose 2) ≤
      (n : ℝ) := by
    rw [hch9]; norm_num at hn9_second ⊢; exact hn9_second
  obtain ⟨hUB, hLB⟩ := fixed_k_monotone_clique_hierarchy (n := n) (k₁ := 2) (k₂ := 9)
    (le_refl 2) (by omega) (by omega) hp9' hn9' hn9_thresh
  refine ⟨?_, ?_⟩
  · obtain ⟨C₁, hWF₁, hev₁, hsz₁, hdep₁⟩ := hUB
    refine ⟨C₁, hWF₁, hev₁, hsz₁, ?_⟩
    simpa [hch2] using hdep₁
  · intro p_th p₁ q p₂ C₂ hWF₂ hFN₁ hFP₂
    exact hLB C₂ hWF₂ (by rw [hnorm]; exact hFN₁) (by rw [hnorm]; exact hFP₂)

/-! ## Section 3: Unified Grand Atlas Synthesis Across Monotone & `AC⁰` Complexity -/

/-- **Grand Atlas: Monotone `k`-Clique on Random Graphs in the `PNP` Circuit & Proof Landscape:**
Unifies the complete Rossman (2014) average-case constant-`k` monotone lower-bound theory (M1–M3)
with the four published surrounding monotone and constant-depth lower-bound atlases:
1. `RossmanKCliqueRandomGraphAtlas` (inhabited unconditionally: threshold density & extended Janson,
   quasi-sunflowers & Section 6 bounded-pattern approximation, Theorem 1 `Ω(n^{k/4+1/8})`,
   Theorem 1.2 two-threshold average-case `G(n, p)`, single-threshold 1-sided, formula / KW /
   monotone `AC⁰` wire LBs, `O(n^k)` `mNC^1` upper bound, and fixed-`k` hierarchy),
2. `rossman_vs_alon_boppana_and_ac0_comparison` (explicit simultaneous witness of constant-`k = 4`
   average-case Rossman vs. growing-`k = t² + 1` worst-case Razborov–Alon–Boppana),
3. `monotone_kw_razborov_barrier_synthesis` (Erdős–Rado sunflower, Razborov–Alon–Boppana
   `2^{Ω(n^{1/8})}`, KW monotone depth equivalence, `DAGRes` `Clique–Coloring`, `PARITY` barrier),
4. `monotone_vs_nonmonotone_nc_barrier_atlas` (strict `mNC^i ⊊ mNC^{i+1}`, `mNC ⊊ mP`, `mNL ⊊ mP`,
   and Spira balancing `NC¹ = Formula`),
5. `atserias_galesi_pudlak_mlk_grand_atlas` (monotone vs. classical Frege `MLK`/`MEF` simulations
   and `PHP` upper bounds),
6. `parity_not_in_AC0` (unconditional Razborov–Smolensky `PARITY ∉ AC⁰[3] ⊇ AC⁰`). -/
theorem monotone_kclique_random_graph_grand_atlas :
    RossmanKCliqueRandomGraphAtlas ∧
    -- (1) Concrete `k = 4` superlinear average-case LB vs. growing-`k` Razborov–Alon–Boppana
    (∀ {n t : Nat}, 2 ≤ t → 256 * t ^ 8 ≤ n → 32 ≤ n →
      thresholdConst 4 * (n : ℝ) ^ (-(2 : ℝ) / 3) ≤ 1 / 2 →
      (4 : ℝ) ^ 9 * (max 1 ((1 - 1 / (4 : ℝ) ^ 2) * thresholdConst 4)⁻¹) ^ 6 ≤ (n : ℝ) →
      4 * rossmanConst 4 (thresholdConst 4 / (4 : ℝ) ^ 2) ≤ (n : ℝ) ^ ((1 : ℝ) / 8) →
      (let p_th := thresholdConst 4 * (n : ℝ) ^ (-(2 : ℝ) / 3)
       let p₁ := (1 - 1 / (4 : ℝ) ^ 2) * p_th
       let q := (1 / (4 : ℝ) ^ 2) * p_th
       let p₂ := p₁ + q - p₁ * q
       ∀ C : MonotoneCircuit (n * n), C.WellFormed →
         erProb n p₁ (fun G => C.eval (graphToAssign G) = false ∧ kCliqueBool n 4 G = true) ≤ 1 / 4096 →
         erProb n p₂ (fun G => C.eval (graphToAssign G) = true ∧ kCliqueBool n 4 G = false) ≤ 1 / 8 →
         n < C.size) ∧
      (∀ C : MonotoneCircuit (n * n), SeparatesCliqueColoring n (t ^ 2 + 1) C → 2 ^ t ≤ C.size)) ∧
    -- (2) Razborov–Alon–Boppana worst-case growing-`k`, Erdős–Rado, KW, `DAGRes`, & `PARITY`
    ((∀ (α : Type) [DecidableEq α] (ℓ p : Nat), 1 ≤ p →
        ∀ F : Finset (Finset α), (∀ A ∈ F, A.card ≤ ℓ) →
          ℓ.factorial * (p - 1) ^ ℓ < F.card →
          ∃ S ⊆ F, ∃ core : Finset α, S.card = p ∧ IsSunflower S core) ∧
     (∀ t n : Nat, 2 ≤ t → 256 * t ^ 8 ≤ n →
        ∀ C : MonotoneCircuit (n * n), ComputesClique n (t ^ 2 + 1) C → 2 ^ t ≤ C.size) ∧
     (∀ (n : Nat) (_ : 0 < n) (f : Assignment n → Bool) (d : Nat),
        (∃ π : KWProtocol n, π.depth ≤ d ∧ π.SolvesMonoKW f) ↔
        (∃ φ : MonoFormula n, φ.depth ≤ d ∧ ∀ x, φ.eval x = f x))) ∧
    -- (3) Strict monotone `NC` hierarchy (`mNC^i ⊊ mNC^{i+1}`, `mNC ⊊ mP`, `mNL ⊊ mP`)
    ((∀ i : Nat, 1 ≤ i →
        ∃ F : BoolFamily, IsMonotoneFamily F ∧
          InMonotoneNCLevel (i + 1) F ∧ ¬ InMonotoneNCLevel i F) ∧
     (∃ F : BoolFamily, IsMonotoneFamily F ∧ InMonotoneP F ∧ ¬ InMonotoneNC F) ∧
     ((∀ F : BoolFamily, InMonotoneNL F → InMonotoneP F) ∧
       (∃ F : BoolFamily, IsMonotoneFamily F ∧ InMonotoneP F ∧ ¬ InMonotoneNL F))) ∧
    -- (4) Atserias–Galesi–Pudlák monotone Frege (`MLK`/`MEF`) soundness & simulations
    ((∀ {S : MonoSequent}, MLKProof S → ∀ α, S.eval α = true) ∧
     (∀ {S : MonoSequent}, MEFProof S → ∀ α, S.eval α = true) ∧
     (∀ F : Nat → MonoSequent, PolyVarMonoFamily F →
        ((¬ HasQuasiPolyMLK F) ↔ (¬ HasQuasiPolyLK F))) ∧
     (∀ F : Nat → MonoSequent, PolyVarMonoFamily F →
        ((¬ HasPolyMEF F) ↔ (¬ HasPolyEF F)))) ∧
    -- (5) Unconditional constant-depth non-monotone `AC⁰` lower bound (`PARITY ∉ AC⁰`)
    (∀ (d A k : Nat) (C : Nat → AC0Circuit),
      (∀ n, (C n).WellFormed) →
      (∀ n, (C n).varCount = n) →
      (∀ n, (C n).depth ≤ d) →
      (∀ n, (C n).gates.length ≤ A * (n + 2) ^ k) →
      ¬ (∀ n, ∀ x ∈ wordsOfLen n, (C n).eval x = parityWord x)) := by
  have hKW := monotone_kw_razborov_barrier_synthesis
  have hNC := monotone_vs_nonmonotone_nc_barrier_atlas
  have hAGP := atserias_galesi_pudlak_mlk_grand_atlas
  refine ⟨rossmanKCliqueRandomGraphAtlas, ?_, ?_, ?_, ?_, ?_⟩
  · intro n t ht hn_ab hn32 hp4 hn4s hn4t
    exact rossman_vs_alon_boppana_and_ac0_comparison ht hn_ab hn32 hp4 hn4s hn4t
  · exact ⟨hKW.1, hKW.2.1, hKW.2.2.1⟩
  · exact ⟨hNC.1, hNC.2.1, hNC.2.2.1⟩
  · exact ⟨hAGP.1.1, hAGP.1.2, hAGP.2.2.2.2.1.1, hAGP.2.2.2.2.1.2⟩
  · intro d A k C hwf hvc hdep hsz
    exact parity_not_in_AC0 d A k C hwf hvc hdep hsz

end PNP.MonotoneKCliqueRandomGraphAtlas
