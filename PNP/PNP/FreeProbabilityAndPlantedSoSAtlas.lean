/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FreeProbNonCrossingCumulantsCore
import PNP.BBvHFreeMatrixConcentrationCore
import PNP.BHKKMPPlantedCliqueGraphMatrixSoSCore
import PNP.SumOfSquaresCoreAndDuality
import PNP.AtseriasHakoniemiSizeDegree
import PNP.BISIndependentSetCNFCore
import PNP.BeyersdorffGalesiLauriaCliqueDPLLLB
import PNP.ExpanderSoSLowerBounds
import PNP.PichVTC0AndVNC1Unprovability
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Atlas: Free Probability, Matrix Concentration, and Planted-Clique Sum-of-Squares

This atlas connects the three modules on free cumulants, linear matrix concentration, and
planted-clique pseudo-moments with the sum-of-squares, resolution, and barrier developments
elsewhere in this library.

1. **`PNP.FreeProbNonCrossingCumulantsCore`.** Non-crossing partitions with `|NC(n)| = C_n`
   (`n ≤ 7`), Speicher's Möbius values `(-1)^(n-1) C_{n-1}` (`n ≤ 6`), the free moment–cumulant
   formula with symbolic inversion up to order `4`, `R`-transform additivity, semicircle, free
   Poisson, and Wigner `⊞` Marchenko–Pastur moments, and Kreweras / Fuss–Catalan checks.
2. **`PNP.BBvHFreeMatrixConcentrationCore`.** Exact variance parameters `σ(X)` and `v(X)` of the
   commuting diagonal and Wigner linear models, the comparison of the Khintchine and BBvH bounds
   (Khintchine sharper in the commuting control, BBvH asymptotically free when `v ≪ σ`), and the
   linear-only guard.
3. **`PNP.BHKKMPPlantedCliqueGraphMatrixSoSCore`.** Minimum-vertex-separator exponents of graph
   matrices, the Feige–Krauthgamer degree-two pseudo-moments with an exact threshold and the
   `n = 16` rook-graph witnesses, an unconditional degree-two `SoSPseudoExpectation` for every
   `cliqueCNF`, and conditional transfer of pseudo-calibrated certificates to `SoS` degree and
   size lower bounds.

The bridges are `bridge_free_cumulants_and_matrix_models` (free cumulants, the BBvH linear
regime, and graph-matrix norm exponents), `bridge_planted_clique_sos_vs_resolution` (to
`SumOfSquaresCoreAndDuality`, `AtseriasHakoniemiSizeDegree`, `BISIndependentSetCNFCore`, and
`BeyersdorffGalesiLauriaCliqueDPLLLB`), and `bridge_scope_guards` (to `ExpanderSoSLowerBounds`,
`PichVTC0AndVNC1Unprovability`, and `NaturalProofsBarrier`). The unconditional package is
`free_probability_and_planted_sos_atlas`. Only `bridge_peano_barrier` and the capstone
`free_probability_and_planted_sos_capstone` assume the consistency of Peano arithmetic, which
they use solely through `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`.

## Scope

See the scope sections of the three modules. The BBvH inequality, the Ahn–Medarametla–Potechin
norm bounds, and the BHKKMP positivity analysis for random graphs are not formalized; the
planted-clique `SoS` size lower bounds here are conditional on a pseudo-calibrated certificate,
except at degree two. Whether planted cliques of size `o(√n)` can be found in polynomial time,
and whether Frege or extended Frege refute `cliqueCNF` of random graphs efficiently, remain open;
nothing here bears on `P` versus `NP`.
-/

namespace PNP.FreeProbabilityAndPlantedSoSAtlas

open PNP.FreeProbNonCrossingCumulantsCore
open PNP.BBvHFreeMatrixConcentrationCore
open PNP.BHKKMPPlantedCliqueGraphMatrixSoSCore
open PNP.PigeonholeTreeResolution hiding Word
open PNP.SumOfSquaresCoreAndDuality
open PNP.GraphOrderingPrincipleCore (SimpleGraphSpec)
open PNP.BISIndependentSetCNFCore

/-! ## Bridge 1: Free Cumulants, the Linear BBvH Regime, and Graph-Matrix Exponents -/

/-- **Free cumulants versus linear and polynomial random matrices.**
1. The semicircle law (free cumulants `κ₂ = 1`) has moments `1, 0, 1, 0, 2, 0, 5`, and free
   cumulants linearize free convolution (`R`-transform additivity to order `4`).
2. The Wigner linear model has `σ(X)² = 2d + 2` and `v(X)² = 4`, the regime `v ≪ σ` in which the
   BBvH bound approaches `‖X_free‖ = 2σ`; the commuting diagonal model has `v(X) = σ(X) = 1`.
3. The single-edge graph matrix has norm exponent `1/2` (the Wigner `√n` scale) and is linear in
   the edge signs, while the two-edge path shape has exponent `1` and a degree-two chaos entry
   that no linear model realizes, so its norm needs minimum-vertex-separator bounds. -/
theorem bridge_free_cumulants_and_matrix_models :
    ((List.range 7).map (momentOfCumulants semicircleCumulant) = [1, 0, 1, 0, 2, 0, 5]) ∧
      (∀ m₁ m₂ : ℕ → ℤ, rTransformCoeffs (freeAdd m₁ m₂) 4 =
        List.zipWith (· + ·) (rTransformCoeffs m₁ 4) (rTransformCoeffs m₂ 4)) ∧
      (∀ d : ℕ, 0 < d → (wignerModel d).varianceMatrix = ((2 * d + 2 : ℕ) : ℚ) • 1 ∧
        (wignerModel d).HasCovBound 4 ∧ (wignerModel d).AttainsCov 4) ∧
      (∀ d : ℕ, 0 < d → (diagonalModel d).varianceMatrix = 1 ∧
        (diagonalModel d).HasCovBound 1 ∧ (diagonalModel d).AttainsCov 1) ∧
      edgeShape.ampTwiceExponent = 1 ∧ pathShape.ampTwiceExponent = 2 ∧
      ¬ IsAffineOnSigns (fun g : Fin 2 → ℚ =>
        graphMatrixEntry pathShape 3 (twoEdgeSigns (g 0) (g 1)) [0] [2]) ∧
      (∀ {d : ℕ} (X : LinearMatrixModel d (Fin 2)) (a b : Fin d),
        ¬ ∀ g : Fin 2 → ℚ, (∀ i, g i = 1 ∨ g i = -1) → X.eval g a b = g 0 * g 1) :=
  ⟨semicircle_moments.1, rTransform_freeAdd,
    fun _ hd => ⟨wignerModel_variance, (wignerModel_cov hd).1, (wignerModel_cov hd).2⟩,
    fun _ hd => ⟨diagonalModel_variance, (diagonalModel_cov hd).1, (diagonalModel_cov hd).2⟩,
    by decide, by decide,
    pathShape_entry_not_affine, fun X a b => no_linear_model_realizes_chaos X a b⟩

/-! ## Bridge 2: Planted-Clique `SoS` versus Resolution -/

/-- **`SoS` versus resolution on clique formulas.**
1. Every `cliqueCNF G k` on `n ≥ 2` vertices has a degree-two pseudo-expectation, so every `SoS`
   refutation has degree at least `3`.
2. A degree-`D` pseudo-calibrated certificate (`D ≥ 4`, `k n ≥ 1`) forces `SoS` monomial size
   `2^(((D - 2) / 4)² / (2 (k n + D)))` (Atserias–Hakoniemi).
3. By contrast, tree resolution refutes `cliqueCNF G k` for clique-free `G` in size
   `2 (n + 1)^k`, while on the Turán graph it needs size `(n / (k - 1))^(k - 1)`
   (Beyersdorff–Galesi–Lauria), and parameterized DAG resolution strictly dominates parameterized
   tree resolution. -/
theorem bridge_planted_clique_sos_vs_resolution :
    (∀ {n : ℕ} (k : ℕ) (G : SimpleGraphSpec n), 2 ≤ n →
      ∀ π : SoSProof (cliqueCNF G k), 3 ≤ π.degree) ∧
      (∀ {n k D : ℕ} {G : SimpleGraphSpec n}, 0 < k * n → 4 ≤ D →
        SoSPseudoExpectation D (cliqueCNF G k) → ∀ π : SoSProof (cliqueCNF G k),
          2 ^ (((D - 2) / 4) ^ 2 / (2 * (k * n + D))) ≤ π.monomialSize) ∧
      (∀ {n k : ℕ} (G : SimpleGraphSpec n), ¬ HasClique G k →
        ∃ t : TreeResProof (cliqueCNF G k), t.tree.size ≤ 2 * (n + 1) ^ k) ∧
      (∀ n k : ℕ, 2 ≤ k → ∀ t : TreeResProof (PNP.BeyersdorffGalesiLauriaCliqueDPLLLB.paramCliqueCNF
          (PNP.BeyersdorffGalesiLauriaCliqueDPLLLB.turanGraph n (k - 1)) k),
        (n / (k - 1)) ^ (k - 1) ≤ t.tree.size) ∧
      PNP.ParameterizedProofSystemsCore.StrictlyFPTDominates
        PNP.ParameterizedProofSystemsCore.fptDAGResSystem
        PNP.ParameterizedProofSystemsCore.fptTreeResSystem :=
  ⟨fun k G hn π => clique_sos_degree_ge_three k G hn π,
    fun hkn hD E π => certificate_size_lb hkn hD E π,
    fun G hno => clique_resolution_upper_bound G hno,
    PNP.BeyersdorffGalesiLauriaCliqueDPLLLB.turanClique_treeRes_lower_bound,
    PNP.BeyersdorffGalesiLauriaCliqueDPLLLB.fptDAGRes_strictlyDominates_fptTreeRes⟩

/-! ## Bridge 3: Scope Guards -/

/-- **Scope guards.**
1. Unconditional `2^Ω(n)` `SoS` lower bounds are available for expander parity systems
   (`ExpanderSoSLowerBounds`), in contrast with the conditional planted-clique bounds here.
2. The planted-clique threshold `n^(1/2 - c √(D / log n))` never exceeds `√n`.
3. In the commuting regime the BBvH bound is lossy by `t³ / 4` against Khintchine.
4. The natural-proofs switched hard table collapses exactly when its trigger fires
   (`NaturalProofsBarrier`), and `V⁰` cannot prove witnessed circuit lower bounds
   (`PichVTC0AndVNC1Unprovability`): lower-bound proofs face barriers independent of the
   `SoS` results here. -/
theorem bridge_scope_guards :
    (∃ C : Nat, 1 ≤ C ∧ ∀ (n : Nat) (_hn : C ≤ n) (b : Fin (2 * n) → Bool),
      (∀ x : Fin n → Bool, PNP.ExtendedFregeTFNPWitnessing.f2MatVec
        (PNP.ABSRWGenerator.explicitExpanderMat n) x ≠ b) →
      (PNP.AC02FregeWRPBarrier.f2LinearSystemCNF
        (PNP.ABSRWGenerator.explicitExpanderMat n) b).Unsatisfiable ∧
      ∀ π : SoSProof (PNP.AC02FregeWRPBarrier.f2LinearSystemCNF
          (PNP.ABSRWGenerator.explicitExpanderMat n) b),
        2 ^ (n / C) ≤ π.monomialSize ∧ 2 ^ (n / C) ≤ π.size) ∧
      (∀ {n D c : ℝ}, 1 ≤ n → 0 ≤ c → bhkkmpCliqueSize n D c ≤ Real.sqrt n) ∧
      (∀ {C t : ℝ}, 1 ≤ C → 2 ≤ t → nckBound 1 t + t ^ 3 / 4 ≤ bbvhBound 2 1 1 C t) ∧
      (∀ n : Nat, 4 ≤ n →
        (PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
          (PNP.ConstructiveKarpLipton.evalTable n
            (PNP.NaturalProofsBarrier.switchedHardTable n (2 ^ n - 1))) n (2 ^ n - 1) ↔
          PNP.NaturalProofsBarrier.switchedCollapseTrigger n = true)) :=
  ⟨PNP.ExpanderSoSLowerBounds.expander_sos_exp_monomial_size_lb,
    fun hn hc => bhkkmpCliqueSize_le_sqrt hn hc,
    fun hC ht => commuting_control_bbvh_lossy hC ht,
    PNP.NaturalProofsBarrier.switchedHardTable_collapses_iff⟩

/-! ## Unconditional Synthesis -/

/-- The packaged statement of this atlas (no consistency hypothesis). -/
structure FreeProbabilityAndPlantedSoSAtlasPackage : Prop where
  -- `|NC(n)| = C_n` for `n ≤ 7`.
  catalan : (List.range 8).map (fun n => (ncWords n).length) = (List.range 8).map catalanNum
  -- Speicher's Möbius values `μ(0_n, 1_n) = (-1)^(n-1) C_{n-1}` for `1 ≤ n ≤ 6`.
  mobius : (List.range 6).map (fun n => mobiusBottomTop (n + 1)) =
    (List.range 6).map (fun n => (-1) ^ n * (catalanNum n : ℤ))
  -- Free moment–cumulant inversion up to order `4`.
  inversion : ∀ κ : ℕ → ℤ, freeCumulant (momentOfCumulants κ) 4 = κ 4
  -- The Wigner `⊞` Marchenko–Pastur moments.
  wignerMP : (List.range 7).map
      (momentOfCumulants fun s => semicircleCumulant s + freePoissonCumulant 1 s) =
    [1, 1, 3, 8, 26, 87, 308]
  -- Khintchine is never weaker than BBvH in the commuting control.
  commuting : ∀ {C t : ℝ}, 1 ≤ C → 0 ≤ t → nckBound 1 t ≤ bbvhBound 2 1 1 C t
  -- BBvH approaches the free norm when `v C² t⁶ ≤ ε² σ`.
  asymptoticallyFree : ∀ {F v σ C t ε : ℝ}, 0 ≤ ε → 0 ≤ σ → 0 ≤ C → 0 ≤ t →
    v * C ^ 2 * t ^ 6 ≤ ε ^ 2 * σ → bbvhBound F v σ C t ≤ F + ε * σ
  -- Feige–Krauthgamer pseudo-moments on the rook graph: PSD for `k ≤ 4`, not for `k = 5`.
  rookFK : (∀ {p : ℚ}, 0 ≤ p → p ≤ 1 / 4 → ∀ a v, 0 ≤ fkForm p rookChi a v) ∧
    fkForm (5 / 16) rookChi 0 rookRect < 0
  -- The naive truncation fails at `k = 3` where Feige–Krauthgamer succeeds.
  naive : naiveForm (3 / 16) rookChi 0 rookRect < 0 ∧ 0 < fkForm (3 / 16) rookChi 0 rookRect
  -- Choice-free integer versions of the rook witnesses.
  rookInteger : 0 < fkScaledInt 3 rookRectInt ∧ fkScaledInt 5 rookRectInt < 0 ∧
    naiveScaledInt 3 0 rookRectInt < 0 ∧ naiveScaledInt 4 1 (fun _ => 0) < 0
  -- Every `SoS` refutation of a clique formula on `n ≥ 2` vertices has degree at least `3`.
  sosDegree : ∀ {n : ℕ} (k : ℕ) (G : SimpleGraphSpec n), 2 ≤ n →
    ∀ π : SoSProof (cliqueCNF G k), 3 ≤ π.degree

/-- **Unconditional atlas.** All fields of `FreeProbabilityAndPlantedSoSAtlasPackage` hold. -/
theorem free_probability_and_planted_sos_atlas : FreeProbabilityAndPlantedSoSAtlasPackage where
  catalan := ncWords_card_eq_catalan
  mobius := speicher_mobius_values
  inversion := fun κ => (freeCumulant_momentOfCumulants κ).2.2.2
  wignerMP := wigner_freeAdd_freePoisson_moments
  commuting := fun hC ht => commuting_control_nck_sharper hC ht
  asymptoticallyFree := fun hε hσ hC ht h => bbvh_asymptotically_free hε hσ hC ht h
  rookFK := ⟨fun hp hp4 a v => rook_fk_psd hp hp4 a v, rook_fk_not_psd⟩
  naive := ⟨rook_naive_not_psd.1, rook_naive_not_psd.2.1⟩
  rookInteger := rook_integer_witnesses
  sosDegree := fun k G hn π => clique_sos_degree_ge_three k G hn π

/-! ## Peano Bridge and Capstone -/

/-- **Peano bridge.** Under the consistency of Peano arithmetic, the four-barrier synthesis of
`GrandBarrierSynthesis` yields a concrete `Π₁` sentence about the counterexample oracle that
Peano arithmetic does not prove. -/
theorem bridge_peano_barrier [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar :=
  PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.2.2.2.2.2.2

/-- **Capstone.** The unconditional atlas together with the Peano bridge. The consistency
hypothesis is used only by the Peano bridge. -/
theorem free_probability_and_planted_sos_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    FreeProbabilityAndPlantedSoSAtlasPackage ∧
      FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar :=
  ⟨free_probability_and_planted_sos_atlas, bridge_peano_barrier⟩

end PNP.FreeProbabilityAndPlantedSoSAtlas
