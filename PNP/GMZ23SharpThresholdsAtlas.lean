/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GMZ23BiasedInfluenceAndDebiasingCore
import PNP.GMZ23LinearCliqueThresholdCore
import PNP.GMZ23PlantedCliqueAndAoNTheorem

/-!
# Sharp Thresholds Imply `AC⁰` Lower Bounds Atlas: Gamarnik–Mossel–Zadik (2023)

This capstone atlas assembles the four-module Lean 4 formalization of the scoped theorems of
David Gamarnik, Elchanan Mossel, and Ilias Zadik, *Sharp Thresholds Imply Circuit Lower Bounds:
from random 2-SAT to Planted Clique* (`arXiv:2311.04204v3`,
`doi:10.48550/arXiv.2311.04204`), along the strictly additive four-module chain:

1. **`PNP.GMZ23BiasedInfluenceAndDebiasingCore` (Section 5 & Theorem 2.2):**
   - `p`-biased product measure `muPMF`, exact finite-difference Russo–Margulis derivative
     `hasDerivAt_expectP`, and Lemma 5.3 (`abs_expectP_sub_le_of_totalSensP_le`).
   - Inline `(p, q)`-biased random restriction `R_{p, q} = Pre(r, a, b) ∘ R_{p'}` switching
     reduction over Boppana's switching engine, proving `gmz23_biased_ac0_totalSens_le` on
     `q ∈ [1/4, 3/4]` with zero black-box axioms or external `[FJS91]`/`[BL15]` citations.
   - Depth-1 debiasing layer `composeDebias` and Lemma 5.2 (`gmz23_lemma5_2_debias_params`) with
     widened debiasing interval `[1/3, 3/4]` (counterexample `gmz23_debias_counterexample_49_100`
     at `p₀ = 49 / 100`) and exact `r_N = Θ(γ / L)` perturbation scaling.
   - **Theorem 2.2** (`gmz23_sharp_threshold_ac0_lb`): sharp-threshold depth/size dichotomy for
     `DeMorganAC0` circuits.
2. **`PNP.GMZ23LinearCliqueThresholdCore` (Sections 3.1, 6, 10, Lemma 6.1 & Theorem 3.4):**
   - Self-contained finite vertex-exposure Azuma–Hoeffding concentration inequality
     (`azuma_hoeffding_vertex_exposure`) via purely finite induction, proving `α(G)` concentration
     in `G(n, d / n)`.
   - Isolated-vertex concentration (`gmz23_lemma10_2_isolated_vertices`, Lemma 10.2) and repaired
     isolated-edge concentration (`gmz23_lemma10_1_isolated_edges`, Lemma 10.1, correcting
     `n(n-1) p (1-p)^{2n-2}` to exact `C(n, 2) p (1-p)^{2n-4}` with finite witness
     `gmz23_lemma10_1_factor2_witness`).
   - Elementary `[Fri90]`-free **Lemma 6.1** (`gmz23_lemma6_1_linear_clique`) via isolated
     vertices, first-moment bound, IVT, union coupling, and isolated matching edges.
   - **Theorem 3.4** (`gmz23_linear_clique_ac0_lb`): average-case `AC⁰` lower bound for linear
     `k = Θ(n)` cliques.
3. **`PNP.GMZ23PlantedCliqueAndAoNTheorem` (Sections 4, 7, 8, 9, Lemma 8.1, Theorems 4.5 & 4.7):**
   - Multi-output `MultiDeMorganAC0` circuits and fixed-subset equality reduction
     `fixedSubsetEqualityCircuit` (exact size `2 * s + 1`, depth `≤ d + 1`).
   - **Theorem 4.5** (`gmz23_hidden_subset_aon_ac0_lb`): Hidden Subset All-or-Nothing phenomenon
     implies `AC⁰` depth/size lower bounds.
   - **Lemma 8.1** (`gmz23_lemma8_1_planted_clique_aon`): All-or-Nothing phenomenon for dense
     planted `k`-clique (`32 log n ≤ k ≤ n^{1/3 - δ}`), combining the repaired Eq. `(9.18)`
     `δ' := δ / 3` summation boundary (`gmz23_eq9_18_delta_gap_witness`) in the "All" regime with
     the exact likelihood ratio (`plantedClique_likelihood_ratio`) and universal Bayes upper bound
     (`plantedClique_recoveryProb_le`) in the "Nothing" regime.
   - **Theorem 4.7** (`gmz23_planted_clique_ac0_lb`): `AC⁰` lower bound for dense super-logarithmic
     planted `k`-clique.
4. **`PNP.GMZ23SharpThresholdsAtlas` (This Module):**
   - Zero direct `Mathlib` imports; packages finite witnesses, verified errata repairs, core
     analytical pillars, and the master theorem `gmz23_sharp_thresholds_ac0_atlas`.

## Scope Accounting

- **Included:** Theorems `2.2`, `3.4`, `4.5`, and `4.7`; Lemmas `5.1`, `5.2`, `5.3`, `5.4`,
  `6.1`, `8.1`, `10.1`, and `10.2`.
- **Excluded by design:** Theorem `2.8` (Friedgut coarse-threshold converse) and Theorem `3.7`
  (random 2-SAT threshold application).
-/

set_option autoImplicit false

namespace PNP.GMZ23SharpThresholdsAtlas

open PNP.Boppana97AverageSensitivityCore
open PNP.Boppana97DNFInfluenceBoundCore
open PNP.Boppana97AC0AvgSensTheorem
open PNP.RossmanAC0
open PNP.GMZ23BiasedInfluenceAndDebiasingCore
open PNP.GMZ23LinearCliqueThresholdCore
open PNP.GMZ23PlantedCliqueAndAoNTheorem

/-! ## Section 1: Concrete Finite Witnesses and Verified Paper-Errata Repairs -/

/-- Two-bit identity multi-output `DeMorganAC0` circuit (`C(x) = x`) on `Fin 2`. -/
def idMultiCircuit2 : MultiDeMorganAC0 2 2 where
  gates := [.lit ⟨0, true⟩, .lit ⟨1, true⟩]
  outputs := fun j => j.val

/-- Concrete finite witness for `fixedSubsetEqualityCircuit` on `idMultiCircuit2` with hidden
subset `S = (true, false)`: verifies exact size `5`, well-formedness, depth `≤ 1`, and exact
evaluation `C_S(X) = decide ((S ∨ X) = S)` on all `X : Fin 2 → Bool`. -/
theorem gmz23_fixedSubset_circuit_witness :
    let S : Fin 2 → Bool := fun j => decide (j.val = 0)
    let C' := fixedSubsetEqualityCircuit idMultiCircuit2 S
    C'.gates.length = 5 ∧
    C'.WellFormed ∧
    C'.depth ≤ 1 ∧
    ∀ X : Fin 2 → Bool, C'.eval X = decide (obs S X = S) := by
  intro S C'
  have hwf : idMultiCircuit2.WellFormed := by
    refine ⟨fun j => j.isLt, fun i => ?_⟩
    fin_cases i <;> rfl
  have hdep : idMultiCircuit2.depth = 0 := by decide
  have heval_id : ∀ x : Fin 2 → Bool, idMultiCircuit2.eval x = x := by
    intro x
    funext j
    fin_cases j <;> rfl
  obtain ⟨hlen, hwf', hdep', heval'⟩ := fixedSubsetEqualityCircuit_spec idMultiCircuit2 hwf S
  refine ⟨hlen, hwf', by dsimp only [C']; omega, fun X => ?_⟩
  rw [heval' X, heval_id]

/-- Concrete finite witness checking `cliqueEdgeVec` injectivity on `K₄` triangles (`k = 3`),
`card_overlapSets`, and `card_edge 4 = 6`. -/
theorem gmz23_finite_graph_witness :
    Fintype.card (Edge 4) = 6 ∧
    Set.InjOn (cliqueEdgeVec (n := 4)) (kSets 4 3 : Set (Finset (Fin 4))) ∧
    ∀ S ∈ kSets 4 3, (overlapSets 4 3 S 2).card = 3 := by
  refine ⟨by rw [card_edge]; decide, cliqueEdgeVec_injOn (by omega), fun S hS => ?_⟩
  rw [card_overlapSets hS (by omega)]
  decide

/-- Consolidated errata-repair verification bundle for GMZ23:
1. **Eq. (5.13) debiasing interval witness:** at `p₀ = 49 / 100`, `L = ⌈log₂(100/49)⌉ = 2` yields
   `p₁ = 7 / 10 > 2 / 3`, proving `[1 / 3, 2 / 3]` must be widened to `[1 / 3, 3 / 4]`.
2. **Lemma 10.1 factor-2 & exponent witness:** on `K₄` at `p = 1 / 2`, exact
   `𝔼[|isolEdges G|] = C(4, 2) * (1/2) * (1/2)^4 = 3 / 16` (not `3 / 32`).
3. **Eq. (9.18) lower summation-index witness:** at `δ = 1 / 6`, `δ' = δ / 3 = 1 / 18`, `k = 18`,
   `(1 - δ)(1 - δ'/3) < 1 - 2δ'` holds while `⌊(1 - δ) k⌋ = 15 < 17 = ⌊(1 - δ') k⌋`, proving
   Eq. `(9.18)` must start at `M + 1` (`δ'`), not `δ`. -/
theorem gmz23_verified_errata_repairs :
    (Nat.ceil (Real.logb 2 (1 / (49 / 100 : ℝ))) = 2 ∧
      ((49 / 100 : ℝ) ^ ((2 : ℝ)⁻¹)) = 7 / 10 ∧
      (2 / 3 : ℝ) < 7 / 10 ∧ (7 / 10 : ℝ) < 3 / 4) ∧
    erExpect (1 / 2 : ℝ) (fun G : Graph 4 => ((isolEdges G).card : ℝ)) = 3 / 16 ∧
    (let δ : ℝ := 1 / 6
     let δ' : ℝ := δ / 3
     (1 - δ) * (1 - δ' / 3) < 1 - 2 * δ' ∧
     Nat.floor ((1 - δ) * (18 : ℝ)) = 15 ∧
     Nat.floor ((1 - δ') * (18 : ℝ)) = 17) :=
  ⟨gmz23_debias_counterexample_49_100,
   gmz23_lemma10_1_factor2_witness,
   gmz23_eq9_18_delta_gap_witness⟩

/-! ## Section 2: Analytical, Debiasing, and Random-Graph Threshold Pillars -/

/-- **GMZ23 Analytical & Debiasing Core Bundle (Lemmas 5.2, 5.3, and inline `R_{p, q}` Switching):**
Combines:
1. Inline `(p, q)`-biased `AC⁰` total-sensitivity bound on `q ∈ [1/4, 3/4]`
   (`totalSensP q C.eval ≤ (1920 * (log₂ s + 1)) ^ (d + 1)`),
2. One-sided Russo–Margulis jump inequality (Lemma 5.3),
3. Widened `[1/3, 3/4]` debiasing parameter lemma with exact `r_N = Θ(γ / L)` perturbation scaling
   (Lemma 5.2). -/
theorem gmz23_analytical_pillars :
    (∀ {n d s : ℕ} {q : ℝ},
      1 / 4 ≤ q → q ≤ 3 / 4 → 1 ≤ s →
      ∀ (C : DeMorganAC0 n), C.WellFormed → C.depth ≤ d → C.gates.length ≤ s →
      totalSensP q C.eval ≤ (1920 * (Real.logb 2 (s : ℝ) + 1)) ^ (d + 1)) ∧
    (∀ {n : ℕ} (f : (Fin n → Bool) → Bool) {a b B : ℝ},
      0 ≤ a → a ≤ b → b ≤ 1 →
      (∀ q ∈ Set.Icc a b, totalSensP q f ≤ B) →
      |expectP b f - expectP a f| ≤ B * (b - a)) ∧
    (∀ {p₀ γ : ℝ}, 0 < p₀ → p₀ ≤ 1 / 2 → 0 < γ → γ ≤ 1 / 3 →
      let L : ℕ := Nat.ceil (Real.logb 2 (1 / p₀))
      let p₁ : ℝ := p₀ ^ ((L : ℝ)⁻¹)
      let p_lo : ℝ := (p₀ * (1 - γ)) ^ ((L : ℝ)⁻¹)
      1 ≤ L ∧ (L : ℝ) < Real.logb 2 (1 / p₀) + 1 ∧
      p₁ ^ L = p₀ ∧ p_lo ^ L = p₀ * (1 - γ) ∧
      1 / 2 ≤ p₁ ∧ p₁ < 3 / 4 ∧ 1 / 3 ≤ p_lo ∧ p_lo < p₁ ∧
      γ / (2 * (L : ℝ)) ≤ p₁ - p_lo ∧ p₁ - p_lo ≤ (3 / 2 : ℝ) * (γ / (L : ℝ))) :=
  ⟨fun {_ _ _ _} => gmz23_biased_ac0_totalSens_le,
   fun {_} f {_ _ _} => abs_expectP_sub_le_of_totalSensP_le f,
   fun {_ _} => gmz23_lemma5_2_debias_params⟩

/-- **GMZ23 Random-Graph & Planted-Clique Threshold Bundle (Lemmas 6.1, 8.1, 10.1, 10.2):**
Combines:
1. Self-contained vertex-exposure Azuma–Hoeffding concentration (`azuma_hoeffding_vertex_exposure`),
2. Frieze-free linear `k = Θ(n)` clique sharp transition (`gmz23_lemma6_1_linear_clique`, Lemma 6.1),
3. Dense planted `k`-clique AoN phenomenon (`gmz23_lemma8_1_planted_clique_aon`, Lemma 8.1),
4. Universal Bayes upper bound in the planted `k`-clique "Nothing" regime
   (`plantedClique_recoveryProb_le`). -/
theorem gmz23_threshold_pillars :
    (∀ {n : ℕ} (_ : 1 ≤ n) {p lam : ℝ}, 0 ≤ p → p ≤ 1 → 0 < lam →
      ∀ {X : Graph n → ℝ}, VertexLipschitz X →
      erProb p (fun G => lam ≤ |X G - erExpect p X|) ≤
        2 * Real.exp (-(lam ^ 2 / (2 * (n : ℝ))))) ∧
    (∀ {c_lo c_hi ξ γ : ℝ},
      0 < c_lo → c_lo ≤ c_hi → c_hi < 1 → 0 < ξ → ξ < 1 / 2 → 0 < γ → γ < 1 / 2 →
      ∃ (d₁ d₂ : ℝ) (N₀ : ℕ), 0 < d₁ ∧ d₁ ≤ d₂ ∧ 4 ≤ N₀ ∧
        ∀ n k : ℕ, N₀ ≤ n →
          c_lo * (n : ℝ) ≤ (k : ℝ) → (k : ℝ) ≤ c_hi * (n : ℝ) →
          (∃ d ∈ Set.Icc d₁ d₂, erProb (n := n) (1 - d / (n : ℝ)) (HasKClique k) = 1 - ξ) ∧
          (∀ d : ℝ, 0 ≤ d → d ≤ (n : ℝ) →
            erProb (n := n) (1 - d / (n : ℝ)) (HasKClique k) = 1 - ξ →
            d₁ ≤ d ∧ d ≤ d₂ ∧
            erProb (n := n) (1 - d / (n : ℝ) - (n : ℝ) ^ (-(3 / 2 : ℝ) + γ)) (HasKClique k) ≤ ξ)) ∧
    (∀ {δ : ℝ}, 0 < δ → δ < 1 / 3 →
      ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ (n k : ℕ), N₀ ≤ n →
        32 * Real.log (n : ℝ) ≤ (k : ℝ) → (k : ℝ) ≤ (n : ℝ) ^ (1 / 3 - δ) →
        ∃ (hkn : k ≤ n) (hk2 : 2 ≤ k),
          let p_star : ℝ := ((n.choose k : ℝ)) ^ (-(((k.choose 2 : ℕ) : ℝ)⁻¹))
          let ε₀ : ℝ := 14 / ((k.choose 2 : ℕ) : ℝ)
          let p_IT : ℝ := (1 - ε₀) * p_star
          let ε_aon : ℝ := 3 * ε₀
          0 < p_IT ∧ p_IT < 1 ∧
          Real.log (n : ℝ) / (2 * (k : ℝ)) ≤ 1 - p_IT ∧ 1 - p_IT ≤ 1 / 2 ∧
          ε_aon ≤ 168 / (k : ℝ) ^ 2 ∧
          ExhibitsAoN (plantedCliquePrior n k hkn hk2) p_IT ε_aon) ∧
    (∀ {n k : ℕ} (hkn : k ≤ n) (hk2 : 2 ≤ k) {p : ℝ}, 0 < p → p ≤ 1 →
      ∀ A : (Fin (n.choose 2) → Bool) → (Fin (n.choose 2) → Bool),
      recoveryProb (plantedCliquePrior n k hkn hk2) p A ≤
        1 / ((n.choose k : ℝ) * p ^ (k.choose 2))) :=
  ⟨fun {_} hn {_ _} hp0 hp1 hlam {_} => azuma_hoeffding_vertex_exposure hn hp0 hp1 hlam,
   fun {_ _ _ _} => gmz23_lemma6_1_linear_clique,
   fun {_} => gmz23_lemma8_1_planted_clique_aon,
   fun {_ _} hkn hk2 {_} => plantedClique_recoveryProb_le hkn hk2⟩

/-! ## Section 3: Master Capstone Theorem (`Thms 2.2, 3.4, 4.5, 4.7`) -/

/-- **Master GMZ23 Sharp-Thresholds-Imply-`AC⁰`-Lower-Bounds Atlas (`Thms 2.2, 3.4, 4.5, 4.7`):**
Certifies all four flagship GMZ23 `AC⁰` lower-bound theorems together with their underlying
errata-repaired sharp-threshold and All-or-Nothing foundations:
1. **GMZ23 Theorem 2.2 (`gmz23_sharp_threshold_ac0_lb`):** Sharp thresholds of `DeMorganAC0`
   circuits imply exponential size or `Ω(log Q / log log N)` depth lower bounds.
2. **GMZ23 Theorem 3.4 (`gmz23_linear_clique_ac0_lb`):** Average-case `AC⁰` lower bound for
   linear-sized `k = Θ(n)` cliques in `G(n, p)`.
3. **GMZ23 Theorem 4.5 (`gmz23_hidden_subset_aon_ac0_lb`):** Hidden Subset All-or-Nothing
   phenomenon implies `AC⁰` lower bounds.
4. **GMZ23 Theorem 4.7 (`gmz23_planted_clique_ac0_lb`):** `AC⁰` lower bound for dense
   super-logarithmic planted `k`-clique (`(log₂ n)^M ≤ k ≤ n^{1/3 - δ}`). -/
theorem gmz23_sharp_thresholds_ac0_atlas :
    -- 1. GMZ23 Theorem 2.2: Sharp Thresholds => AC⁰ Lower Bounds
    (∀ {N d s : ℕ}, 1 ≤ s →
      ∀ (C : DeMorganAC0 N), C.WellFormed → C.depth ≤ d → C.gates.length ≤ s →
      ∀ {p_c ε δ K : ℝ}, 0 < p_c → p_c < 1 →
      0 < ε → ε ≤ 1 / 6 → ε * p_c ≤ (1 - p_c) / 6 → 0 < δ →
      δ ≤ |expectP ((1 + ε) * p_c) C.eval - expectP ((1 - ε) * p_c) C.eval| →
      (16 ≤ N ∧
        (4 : ℝ) * (2 * (N : ℝ) * (K * Real.logb 2 (N : ℝ) + 1)) ≤
          Real.exp ((Real.log 2 / 5760) * (Real.logb 2 (N : ℝ)) ^ (2 : ℝ))) →
      (N : ℝ) ^ (-K) ≤ min p_c (1 - p_c) →
      1 ≤ δ * (1 - p_c) / (ε * Real.logb 2 (1 / min p_c (1 - p_c))) →
      let β := min p_c (1 - p_c)
      let Q := δ * (1 - p_c) / (ε * Real.logb 2 (1 / β))
      Real.logb 2 Q / (2 * Real.logb 2 (Real.logb 2 (N : ℝ))) - 3 ≤ (d : ℝ) ∨
      (1 / 4 : ℝ) * Real.exp ((Real.log 2 / 5760) * Q ^ (((d + 3 : ℕ) : ℝ)⁻¹)) ≤ (s : ℝ)) ∧
    -- 2. GMZ23 Theorem 3.4: Linear-Sized k = Θ(n) Clique AC⁰ Lower Bound
    (∀ {c_lo c_hi ξ γ : ℝ},
      0 < c_lo → c_lo ≤ c_hi → c_hi < 1 → 0 < ξ → ξ < 1 / 2 → 0 < γ → γ < 1 / 8 →
      ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ (n k d s : ℕ), N₀ ≤ n →
        c_lo * (n : ℝ) ≤ (k : ℝ) → (k : ℝ) ≤ c_hi * (n : ℝ) → 1 ≤ s →
        ∀ (C : DeMorganAC0 (n.choose 2)), C.WellFormed → C.depth ≤ d → C.gates.length ≤ s →
        ∀ {p₁ p₂ η : ℝ}, 0 < p₁ → p₁ < 1 → 0 < p₂ → p₂ < 1 → η ≤ (1 - 2 * ξ) / 4 →
        ComputesOnAverage (fun x => hasKCliqueBool k (graphOfVec x)) ξ η p₁ p₂ C →
        (1 / 4 - γ) * (Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ))) ≤ (d : ℝ) ∨
        Real.exp ((n : ℝ) ^ ((1 / 2 - 2 * γ) / ((d + 3 : ℕ) : ℝ))) ≤ (s : ℝ)) ∧
    -- 3. GMZ23 Theorem 4.5: Hidden Subset All-or-Nothing => AC⁰ Lower Bounds
    (∀ {N d s : ℕ}, 1 ≤ s →
      ∀ (P : HiddenPrior N) {p_IT ε K : ℝ},
      0 < p_IT → p_IT < 1 → 0 < ε → ε ≤ 1 / 12 → ε * p_IT ≤ (1 - p_IT) / 12 →
      1 ≤ K → 120000 * (K + 1) ≤ Real.logb 2 (N : ℝ) →
      (N : ℝ) ^ (-K) ≤ min p_IT (1 - p_IT) →
      5 ≤ (1 - p_IT) / (ε * Real.logb 2 (1 / min p_IT (1 - p_IT))) →
      ExhibitsAoN P p_IT ε →
      ∀ (C : MultiDeMorganAC0 N N), C.WellFormed → C.depth ≤ d → C.gates.length ≤ s →
      SolvesHiddenSubset P p_IT C.eval →
      let β := min p_IT (1 - p_IT)
      let Q₀ := (1 - p_IT) / (ε * Real.logb 2 (1 / β))
      Real.logb 2 Q₀ / (2 * Real.logb 2 (Real.logb 2 (N : ℝ))) - 6 ≤ (d : ℝ) ∨
      (1 / 12 : ℝ) * Real.exp ((Real.log 2 / 28800) * Q₀ ^ (((d + 6 : ℕ) : ℝ)⁻¹)) ≤ (s : ℝ)) ∧
    -- 4. GMZ23 Theorem 4.7: Dense Super-Logarithmic Planted k-Clique AC⁰ Lower Bound
    (∀ {δ η : ℝ}, 0 < δ → δ < 1 / 3 → 0 < η → η < 1 / 4 →
      ∃ (M : ℝ) (N₀ : ℕ), 1 ≤ M ∧ 16 ≤ N₀ ∧
        ∀ (n k d s : ℕ), N₀ ≤ n →
          (Real.logb 2 (n : ℝ)) ^ M ≤ (k : ℝ) → (k : ℝ) ≤ (n : ℝ) ^ (1 / 3 - δ) → 1 ≤ s →
          ∃ (hkn : k ≤ n) (hk2 : 2 ≤ k) (p_IT : ℝ),
            0 < p_IT ∧ p_IT < 1 ∧
            ExhibitsAoN (plantedCliquePrior n k hkn hk2) p_IT (42 / ((k.choose 2 : ℕ) : ℝ)) ∧
            ∀ (C : MultiDeMorganAC0 (n.choose 2) (n.choose 2)),
              C.WellFormed → C.depth ≤ d → C.gates.length ≤ s →
              SolvesHiddenSubset (plantedCliquePrior n k hkn hk2) p_IT C.eval →
              (1 / 2 - η) * (Real.logb 2 (k : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ))) ≤ (d : ℝ) ∨
              (1 / 12 : ℝ) *
                Real.exp ((Real.log 2 / 19353600) * (k : ℝ) ^ (((d + 6 : ℕ) : ℝ)⁻¹)) ≤ (s : ℝ)) :=
  ⟨fun {_ _ _} hs C hwf hdep hlen {_ _ _ _} =>
     gmz23_sharp_threshold_ac0_lb hs C hwf hdep hlen,
   fun {_ _ _ _} => gmz23_linear_clique_ac0_lb,
   fun {_ _ _} hs P {_ _ _} => gmz23_hidden_subset_aon_ac0_lb hs P,
   fun {_ _} => gmz23_planted_clique_ac0_lb⟩

end PNP.GMZ23SharpThresholdsAtlas
