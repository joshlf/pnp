/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.TropicalSemiringNonSubtractionCore
import PNP.Fredman76AndWilliams14PolyMethodAPSP
import PNP.ReplacementPathsAnd2SSPSubcubicEquiv
import PNP.FM71BoolMatrixAndClosureCore
import PNP.FM71CircuitAndComplexityTheorem
import PNP.WilliamsPolynomialMethod
import PNP.HK71TwoByTwoRankSevenTheorem
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Subcubic APSP, Tropical Non-Subtraction Barrier, and Complexity Barrier Atlas

This atlas unifies the formalizations of:

1. `PNP.TropicalSemiringNonSubtractionCore`: the tropical `(min, +)` semiring, exact `n³`
   `+` and `n³ - n²` `min` lower bounds for subtraction-free tropical circuits (`TropCirc`
   over `ℤ ∪ {+∞}` and `FinTropCirc` over `ℤ`: Kerr '70, Pratt '75, Paterson '75, Schnorr '76,
   Jukna '15), and explicit contrast with ring-subtraction `BMM` (`FM71.bmm_via_int_matmul`,
   `FM71.fm71_monotone_bmm_requires_n_cubed_and`, `FM71.fm71_monotone_vs_nonmonotone_separation`,
   and `HK71TwoByTwoRankSevenTheorem.hk71_strassen69_two_by_two_exact_rank`).
2. `PNP.Fredman76AndWilliams14PolyMethodAPSP`: Fredman's ('76) `O(n^{2.5})` comparison
   decision-tree upper bound via difference tournaments, hyperplane sign-pattern bounds, and
   weighted binary search, together with Williams' ('14/'18) and Chan–Williams' ('16/'20)
   deterministic `n³ / 2^{Ω(√log n)}` `APSP` algorithm via low-degree bit-comparison /
   parity-compression polynomials and rectangular matrix multiplication (`Coppersmith '97` /
   `Le Gall '12`), bridged with `PNP.WilliamsPolynomialMethod`.
3. `PNP.ReplacementPathsAnd2SSPSubcubicEquiv`: Vassilevska Williams–Williams ('10/'18)
   subcubic equivalences beyond `cslib-frontier`'s `APSP ↔ MinPlus ↔ NegTri` triangle
   (`NegTri ↔ Replacement Paths` with mandatory `W > 3M` guard, `NegTri ↔ 2-SSP` with
   mandatory `Nodup` simple-path guard, and `NegTri ↔ MinWeightCycle`, each with negative
   controls and `decide` witnesses).
4. Live anchors (`NaturalProofsBarrier`, `GrandBarrierSynthesis`): separating the fully
   unconditional complexity synthesis (`unconditional_subcubic_apsp_and_tropical_barrier_atlas`)
   from the single final capstone theorem isolating `[FFL.Entailment.Consistent Peano]`
   (`subcubic_apsp_tropical_barrier_grand_capstone`).
-/

namespace PNP.SubcubicAPSPBarrierAtlas

universe u

open PNP.FM71
open PNP.TropicalSemiring
open PNP.FredmanWilliamsAPSP
open PNP.SubcubicEquivalences
open PNP.WilliamsPolynomialMethod
open PNP.NaturalProofsBarrier
open PNP.GrandBarrierSynthesis

/-! ## Section 1: Unconditional Tropical Barrier, Subcubic Upper Bounds, and Equivalences -/

/-- **Unconditional Tropical vs. Ring-Subtraction & Monotone Complexity Pillar:**
Bundles the `n³` subtraction-free tropical circuit lower bound (`TropCirc` and `FinTropCirc`),
the `2 × 2` concrete separation against Strassen's exact rank `7` (`HK71`), the integer ring
reduction (`FM71.bmm_via_int_matmul`), and asymptotic non-monotone separation (`FM71`). -/
theorem atlas_pillar_tropical_vs_ring_subtraction :
    (∀ (n : ℕ) (C : TropCirc n n n), C.ComputesTropMatMul →
      n ^ 3 ≤ C.plusCount ∧ (1 ≤ n → n ^ 2 * (n - 1) ≤ C.minCount)) ∧
    (∀ (r p q : ℕ) (hp : 1 ≤ p) (C : FinTropCirc r p q), C.ComputesFinTropMatMul hp →
      r * p * q ≤ C.plusCount ∧ r * q * (p - 1) ≤ C.minCount) ∧
    (∀ C : MonoCirc 2 2 2, C.ComputesBmm → 8 ≤ C.andCount) ∧
    (∀ F : Type u, [Field F] →
      PNP.HK71BilinearTensorRankCore.bilinearRank
        (PNP.HK71BilinearTensorRankCore.matMulTensor F 2 2 2) = 7) ∧
    (∀ {m p n : ℕ} (A : BoolRect m p) (B : BoolRect p n) (i : Fin m) (j : Fin n),
      bmmMul A B i j = true ↔ 0 < intMatMul (matToInt A) (matToInt B) i j) ∧
    (∀ {p q K : ℕ}, 1 ≤ q → p < 3 * q →
      ∀ (bmmC : ∀ n : ℕ, BmmCirc n),
        (∀ n : ℕ, 1 ≤ n → (bmmC n).gates.length ^ q ≤ K * n ^ p) →
        ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (T : TropCirc n n n), T.ComputesTropMatMul →
          (bmmC n).gates.length < T.plusCount) :=
  ⟨trop_square_cubic_lb,
   finTrop_rect_exact_lb,
   fun C hC => fm71_monotone_bmm_requires_n_cubed_and 2 C hC,
   tropical_vs_ring_subtraction_contrast.{u}.2.1,
   tropical_vs_ring_subtraction_contrast.{u}.2.2.1,
   tropical_vs_ring_subtraction_contrast.{u}.2.2.2⟩

/-- **Unconditional Subcubic APSP Upper Bounds & Polynomial-Method Pillar:**
Bundles Fredman's ('76) `O(n^{2.5})` comparison decision-tree bound (beating every tropical
circuit for `n ≥ 181^2`), Chan–Williams' ('16/'20) deterministic `n³ / 2^{Ω(√log n)}` `APSP`
theorem under rectangular matrix multiplication, the exact `AND_n` degree-`n` wall
(`andAll_unique_degree_n`), and Williams' SAT-to-`NEXP` polynomial-batching bridge
(`williams_polynomial_batch_implies_nexp_lower_bound`). -/
theorem atlas_pillar_subcubic_upper_bounds_and_poly_method (RMM : RectMatMulModel) :
    (∀ n : ℕ, 1 ≤ n → fredmanComparisonBudget n ≤ 180 * n ^ 2 * (Nat.sqrt n + 1)) ∧
    (∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (C : TropCirc n n n), C.ComputesTropMatMul →
      fredmanComparisonBudget n < C.plusCount) ∧
    (∀ n : ℕ, 1 ≤ n →
      cwDeterministicAPSPCost RMM n * cwBlockSize n ≤
        2 * RMM.C_mm * n ^ 3 * (Nat.log2 n + 1) ^ RMM.c_mm) ∧
    (∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (C : TropCirc n n n), C.ComputesTropMatMul →
      cwDeterministicAPSPCost RMM n < C.plusCount) ∧
    (∀ (n : ℕ) (p : F2Poly n),
      (∀ mask < 2 ^ n, p.eval mask = andAll n mask) →
      1 ≤ n → ¬HasDegreeAtMost n (n - 1) p.coeffs) ∧
    (∀ (_sys : PNP.EasyWitnessWilliamsBridge.WilliamsComplexitySystem)
        {S D_bound splitK T_poly : ℕ → ℕ},
      (∀ V : PNP.EasyWitnessWilliamsBridge.SuccinctTableVerifier,
        PNP.EasyWitnessWilliamsBridge.HasEasyWitnesses V S) →
      (∀ V : PNP.EasyWitnessWilliamsBridge.SuccinctTableVerifier,
        PNP.EasyWitnessWilliamsBridge.DefectCircuitSpec V D_bound) →
      AdmitsPolynomialBatchSAT D_bound splitK T_poly →
      (∃ n₀ : ℕ, ∀ n ≥ n₀,
        (S n + (T_poly n + (n - splitK n + 1) * 2 ^ (n - splitK n)) + D_bound n + n + 1) *
          (n + 1) * (n + 1) < 2 ^ n) →
      False) :=
  ⟨fredman76_apsp_comparison_bound,
   fredman76_beats_tropical_circuit_lb,
   (chan_williams16_deterministic_subcubic_apsp RMM).1,
   (chan_williams16_deterministic_subcubic_apsp RMM).2,
   (williams14_chan16_apsp_vs_poly_method_bridge RMM).1,
   (williams14_chan16_apsp_vs_poly_method_bridge RMM).2.1⟩

/-- **Unconditional Subcubic Equivalences & Mandatory-Guard Negative-Control Pillar:**
Packages `NegTri ↔ Replacement Paths` (`W > 3M`), `NegTri ↔ 2-SSP` (`Nodup` simple paths),
`NegTri ↔ MinWeightCycle` (`W > 3M`), and both kernel-checked negative controls (`W = 2 ≤ 3M`
and non-simple walk `[1, 0, 1, 2]`). -/
theorem atlas_pillar_subcubic_equivalences :
    (∀ {n : ℕ} (tri : TriGraph n) (M W : ℕ), tri.Bounded M → 3 * M < W →
      (HasNegTri tri ↔
        ∃ (i : Fin n) (vs : List (Fin (3 * n + 1))),
          IsValidWalk (rpGraph tri M W) ⟨0, by omega⟩ ⟨n, by omega⟩ vs ∧
          ((⟨i.val, by omega⟩ : Fin (3 * n + 1)), ⟨i.val + 1, by omega⟩) ∉
            walkEdges ⟨0, by omega⟩ vs ∧
          tropLe (tropWalkWeight (rpGraph tri M W) ⟨0, by omega⟩ vs)
            (.finite (((n + 1) * W + 3 * M : ℤ) - 1))) ∧
      (HasNegTri tri ↔
        ∃ Q : List (Fin (3 * n + 1)),
          IsSimplePath (rpGraph tri M W) ⟨0, by omega⟩ ⟨n, by omega⟩ Q ∧
          Q ≠ rpSpinePath n ∧
          tropLe (tropWalkWeight (rpGraph tri M W) ⟨0, by omega⟩ Q)
            (.finite (((n + 1) * W + 3 * M : ℤ) - 1))) ∧
      (HasNegTri tri ↔
        ∃ v vs, IsSimpleCycle (triCycleGraph tri M W) v vs ∧
          tropLe (simpleCycleWeight (triCycleGraph tri M W) v vs)
            (.finite ((3 * W + 3 * M : ℤ) - 1)))) ∧
    (¬HasNegTri negControlTri ∧
      IsValidWalk (rpGraph negControlTri 2 2) ⟨0, by decide⟩ ⟨2, by decide⟩
        [rpV ⟨0, by decide⟩, rpY ⟨0, by decide⟩, ⟨2, by decide⟩]) ∧
    (¬HasNegTri negControlTri ∧
      ¬((⟨0, by decide⟩ ::
        ([⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] :
          List (Fin (3 * 2 + 1)))).Nodup) ∧
      tropWalkWeight (rpGraphWithBackEdge negControlTri 2 7) ⟨0, by decide⟩
        [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] = .finite 1) :=
  ⟨fun tri M W hb hW => subcubic_equiv_summary tri M W hb hW,
   ⟨rp_neg_control_W_le_3M.1, rp_neg_control_W_le_3M.2.2.1⟩,
   ⟨twoSSP_nonsimple_neg_control.1, twoSSP_nonsimple_neg_control.2.2.2.1,
     twoSSP_nonsimple_neg_control.2.2.2.2⟩⟩

/-- **Unconditional Subcubic APSP, Tropical Barrier & Natural-Proofs Synthesis:**
Unites all three unconditional pillars (`atlas_pillar_tropical_vs_ring_subtraction`,
`atlas_pillar_subcubic_upper_bounds_and_poly_method`, `atlas_pillar_subcubic_equivalences`)
with the unconditional constructive complexity barriers (`razborov_rudich_natural_proofs_barrier`,
`firstHardTable_useful_yet_anti_large`, `compileTableauWord_non_extensional`, and
`unconditional_constructive_separations_choice_free`), using zero consistency assumptions. -/
theorem unconditional_subcubic_apsp_and_tropical_barrier_atlas (RMM : RectMatMulModel) :
    -- Pillar 1: Tropical non-subtraction `n³` barrier vs. Strassen rank-7 & ring subtraction:
    ((∀ (n : ℕ) (C : TropCirc n n n), C.ComputesTropMatMul →
        n ^ 3 ≤ C.plusCount ∧ (1 ≤ n → n ^ 2 * (n - 1) ≤ C.minCount)) ∧
      (∀ F : Type u, [Field F] →
        PNP.HK71BilinearTensorRankCore.bilinearRank
          (PNP.HK71BilinearTensorRankCore.matMulTensor F 2 2 2) = 7)) ∧
    -- Pillar 2: Fredman `O(n^{2.5})` & Chan–Williams deterministic `n³ / 2^{Ω(√log n)}`:
    ((∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (C : TropCirc n n n), C.ComputesTropMatMul →
        fredmanComparisonBudget n < C.plusCount) ∧
      (∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (C : TropCirc n n n), C.ComputesTropMatMul →
        cwDeterministicAPSPCost RMM n < C.plusCount)) ∧
    -- Pillar 3: Subcubic equivalences (`NegTri ↔ RP ↔ 2-SSP ↔ MinWeightCycle`) + negative controls:
    ((∀ {n : ℕ} (tri : TriGraph n) (M W : ℕ), tri.Bounded M → 3 * M < W →
        (HasNegTri tri ↔
          ∃ Q : List (Fin (3 * n + 1)),
            IsSimplePath (rpGraph tri M W) ⟨0, by omega⟩ ⟨n, by omega⟩ Q ∧
            Q ≠ rpSpinePath n ∧
            tropLe (tropWalkWeight (rpGraph tri M W) ⟨0, by omega⟩ Q)
              (.finite (((n + 1) * W + 3 * M : ℤ) - 1)))) ∧
      ¬HasNegTri negControlTri) ∧
    -- Pillar 4: Unconditional Natural-Proofs barrier, anti-largeness & constructive separations:
    ((∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S), PRFSecure F invDenom →
        ∀ P : TruthTableProperty,
          ¬(ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
      (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
        UsefulAgainstBitSize (isFirstHardProp S) S ∧
        (∀ n : Nat, S n + 1 ≤ 2 ^ n → uniformHits (isFirstHardProp S) n = 1)) ∧
      ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) :=
  ⟨⟨atlas_pillar_tropical_vs_ring_subtraction.{u}.1,
     atlas_pillar_tropical_vs_ring_subtraction.{u}.2.2.2.1⟩,
   ⟨(atlas_pillar_subcubic_upper_bounds_and_poly_method RMM).2.1,
     (atlas_pillar_subcubic_upper_bounds_and_poly_method RMM).2.2.2.1⟩,
   ⟨fun tri M W hb hW => (atlas_pillar_subcubic_equivalences.1 tri M W hb hW).2.1,
     atlas_pillar_subcubic_equivalences.2.1.1⟩,
   ⟨razborov_rudich_natural_proofs_barrier,
     fun S hS => let h := firstHardTable_useful_yet_anti_large S hS; ⟨h.1, h.2.1⟩,
     unconditional_constructive_separations_choice_free.2.1⟩⟩

/-! ## Section 2: Final Capstone Isolating `[FFL.Entailment.Consistent Peano]` -/

/-- **Final Grand Capstone (`subcubic_apsp_tropical_barrier_grand_capstone`):**
Unites the fully unconditional Subcubic APSP, Tropical Non-Subtraction, Polynomial-Method,
and Subcubic-Equivalences Atlas (`unconditional_subcubic_apsp_and_tropical_barrier_atlas`)
with the arithmetic-consistency-sensitive barrier synthesis
(`NaturalProofsBarrier.pa_cannot_prove_no_contradiction_trigger` and
`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`), strictly isolating
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` to this single final theorem. -/
theorem subcubic_apsp_tropical_barrier_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]
    (RMM : RectMatMulModel) :
    -- (1) Full unconditional tropical-barrier & subcubic APSP pillars:
    ((∀ (n : ℕ) (C : TropCirc n n n), C.ComputesTropMatMul →
        n ^ 3 ≤ C.plusCount ∧ (1 ≤ n → n ^ 2 * (n - 1) ≤ C.minCount)) ∧
      (∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (C : TropCirc n n n), C.ComputesTropMatMul →
        fredmanComparisonBudget n < C.plusCount) ∧
      (∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (C : TropCirc n n n), C.ComputesTropMatMul →
        cwDeterministicAPSPCost RMM n < C.plusCount) ∧
      (∀ {n : ℕ} (tri : TriGraph n) (M W : ℕ), tri.Bounded M → 3 * M < W →
        (HasNegTri tri ↔
          ∃ v vs, IsSimpleCycle (triCycleGraph tri M W) v vs ∧
            tropLe (simpleCycleWeight (triCycleGraph tri M W) v vs)
              (.finite ((3 * W + 3 * M : ℤ) - 1))))) ∧
    -- (2) Gödel-II unprovability of uniform non-collapse guards & four-barrier synthesis:
    ((FFL.FirstOrder.Arithmetic.Peano ⊬ switchedNonCollapsePiSentence) ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
          False)) :=
  have hu := unconditional_subcubic_apsp_and_tropical_barrier_atlas.{0} RMM
  have hpa := pa_cannot_prove_no_contradiction_trigger
  have h4 := four_barrier_and_escape_route_synthesis
  ⟨⟨hu.1.1, hu.2.1.1, hu.2.1.2,
     fun tri M W hb hW => (atlas_pillar_subcubic_equivalences.1 tri M W hb hW).2.2⟩,
   ⟨hpa.2.2.2.1, h4.2.2.2.1⟩⟩

end PNP.SubcubicAPSPBarrierAtlas
