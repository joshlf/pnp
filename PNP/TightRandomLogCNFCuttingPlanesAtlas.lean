/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Sokolov24TwoWidthTriangleDAGCore
import PNP.Sokolov24BottleneckCountingLB
import PNP.Sokolov24RandomLogCNFCuttingPlanes
import PNP.CuttingPlanesVerifierCore
import PNP.HrubesPudlakRandomCNFCPLB
import PNP.CuttingPlanesRealInterpolationAtlas
import PNP.CommunicationLiftingGrandAtlas
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Tight Random `Θ(log n)`-CNF Semantic Cutting Planes Lower Bounds Atlas

Capstone synthesis of Dmitry Sokolov's *Random `(log n)`-CNF Are Hard for Cutting Planes (Again)*
(*STOC 2024*, pp. 2008–2015, `https://doi.org/10.1145/3618260.3649636`; ECCC Report TR23-086)
across three core modules and surrounding published Cutting Planes, communication-lifting, and
complexity-theoretic barrier atlases:

1. **Pillar 1 — Polymorphic `TriangleDAGOver R`, Semantic `CP`, 2-Width, and Peeling Core
   (`PNP.Sokolov24TwoWidthTriangleDAGCore`):**
   - Formalizes `TriangleOver R α β` and `TriangleDAGOver R α β γ Rel` over arbitrary
     `[LinearOrder R]`, covering both live `Int`-valued `CuttingPlanesVerifierCore.TriangleDAG` and
     real-valued semantic Cutting Planes (`SemCPProof`), together with finite order-embedding back
     into `Int` (`triangleDAGOverToIntTriangleDAG`) and `OrderDual R` `X ↔ Y` symmetry.
   - Formalizes real-coefficient semantic Cutting Planes (`RealLineq`, `SemCPProof`), proves
     unconditional soundness (`semCPProof_sound`), embeds live syntactic `CPProof`
     (`cpProofToSemCPProof`), and proves Sokolov Lemma A.3 (`semCPProof_to_triangleDAGOver`,
     `semCPProof_to_indexedTriangleDAGOver`, `cpProof_to_indexedTriangleDAGOver`).
   - Formalizes `DeltaGoodPartition`, maximal clause rectangles `clauseRectX`/`clauseRectY` with
     exact falsifying-set counting (`card_falsifying_set_X_le`, `card_falsifying_set_Y_le`),
     pruned-domain coverage (`pruned_dag_covered_by_psi`), 2-width (`twoWidthX`/`twoWidthY`),
     monochromatic rectangle equivalence (`coversSliceX_iff_monochromatic_rects`), union
     subadditivity (Remark 4.3), and the Algorithm 1 peeling process with pre- and post-iteration
     invariants (Remark 4.4) and exact domain lower bound `(9 / 20) * 2 ^ min(|V_x|, |V_y|)`
     (`peel_domain_real_lb`).

2. **Pillar 2 — Algorithm 2 Bottleneck Path Counting and Deterministic Theorem 4.1
   (`PNP.Sokolov24BottleneckCountingLB`):**
   - Formalizes the maximal-endpoint dominance lemma (`exists_max_b_covers_all_active_x`), active
     clauses of minimum covers (`min_coverY_every_clause_active`), and the bounded-branching
     Algorithm 2 tree (`alg2Paths`) yielding `≤ (2 * d) ^ d` paths, each carrying a strictly
     pairwise-distinct (`P.Nodup`) `d`-element clause subset (`alg2Paths_spec`,
     `alg2Paths_toFinset_card`).
   - Proves the negative control `non_maximal_subrect_distinctness_failure`, demonstrating why
     restricting `ℳ` to maximal clause rectangles `{R_i | i ∈ ψ}` is essential for strict
     distinctness without changing 2-width.
   - Proves exact bipartite expansion projection subtraction (`expander_projX_ge`,
     `expander_projY_ge`), both `X`-side and `OrderDual R` `Y`-side slice-counting bounds
     (`highWidthX_card_le_of_path_bound`, `highWidthY_card_le_of_path_bound`), per-node peeling
     preimage counting (`peel_preimage_card_le`), and **Sokolov Theorem 4.1** in exact-ratio,
     general-balance, exact-balanced `B ≤ 1`, and `10 * √n`-balance forms for `TriangleDAGOver R`,
     `SemCPProof`, and live syntactic `CPProof`.

3. **Pillar 3 — Random `Θ(log n)`-CNF Expansion, `δ`-Good Partitions, and Tight `2 ^ Ω(n)` Bounds
   (`PNP.Sokolov24RandomLogCNFCuttingPlanes`):**
   - Formalizes the exact finite uniform `Δ`-CNF space `𝔉(m, n, Δ)` (`DeltaCNF n m Δ`) and proves
     marginal graph factorization (`card_deltaCNF_graph_pred`) and **Chvátal–Szemerédi Theorem 1.2**
     (`random_deltaCNF_sat_prob_le`).
   - Proves elementary binary-entropy binomial-tail bounds (`sum_choose_le_two_pow_binEntropy`,
     `binEntropy_one_hundredth_lt`, `binEntropy_le_five_sqrt`, `exists_delta_for_c_gt_one`),
     two-sided symmetric Hoeffding balance `2 * exp (-50) < 1 / 25` for all `n ≥ 1`
     (`hoeffding_partition_imbalance`), and the telescoping exact-balanced hypergeometric-vs-binomial
     inequality (`hypergeom_le_two_mul_binom`, `balancedSide_small_x_prob_le`).
   - Proves **Sokolov Lemma 3.1 / Theorem A.2** (`random_deltaGraph_not_expander_prob_le`,
     `random_deltaCNF_not_expander_quantitative`) with explicit `e * (2 * e) ^ Δ < 3 * 2 ^ (3 * Δ)`
     and `s = 1` zero-failure guard (`singleton_never_fails_expansion`), plus **Lemma 3.2** in both
     coin-flip `10 * √n` (`sokolov24_lem32_coinflip_good_partition`) and exact-balanced `B = 1`
     (`sokolov24_lem32_balanced_good_partition`) variants.
   - Proves **Sokolov Theorem 4.2(1)** (`sokolov24_thm42_general_c_gt_1`: `2 ^ (n ^ β)` for every
     `c > 1`), **Sokolov Theorem 1.3 / Theorem 4.2(2)** (`sokolov24_thm13_thm42_tight_c_gt_800`:
     tight `2 ^ (lam * n) = 2 ^ Ω(n)` for every `c > 800`), and the non-vacuous canonical
     instantiation `sokolov24_thm13_canonical_log_cnf` (`c = 801`, `α = 1`, `Δ = ⌈801 * log₂ n⌉`,
     `m = n * 2 ^ Δ`).

4. **Cross-Paradigm Upgrade (`2 ^ Ω(n ^ (1 / 8)) → 2 ^ Ω(n)`) and Four-Barrier Synthesis:**
   - Places Sokolov's tight `2 ^ Ω(n)` semantic Cutting Planes lower bound directly alongside
     Hrubeš–Pudlák's `2 ^ Ω(n ^ (1 / 8))` random `Θ(log n)`-CNF syntactic `CP` lower bound
     (`PNP.HrubesPudlakRandomCNFCPLB.hrubes_pudlak_random_kcnf_cp_exp_lb`), the Cutting Planes
     real-interpolation and random-SAT atlas, the communication-lifting grand atlas, and
     `CuttingPlanesVerifierCore` triangle/simplex extraction.
   - Couples the Peano-free master atlas with all four complexity-theoretic barrier fences
     (relativization/algebrization, Razborov–Rudich natural proofs, Pich `VTC⁰`/`VNC¹`
     unprovability, and choice-free constructive separations), isolating the single
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` assumption strictly to the final
     grand capstone.

## Prior Art and Attribution

External Lean 4 formalizations of semantic Cutting Planes and triangle-DAG communication protocols
include `cslib-community/cslib-frontier` (`CuttingPlanes/SemanticLowerBound.lean` and
`RealWPluck/{TriangleDAG,HarnikRazTriangleDAG}.lean`). This formalization is self-contained inside
the `PNP` hierarchy and connects Sokolov's bottleneck-counting framework directly to the repository's
`CPProof`, `TriangleDAG`, `HrubesPudlakRandomCNFCPLB`, and four-barrier syntheses.

## Scope

- All theorems in the Peano-free master atlas rely strictly on standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`) with zero custom axioms and zero Peano consistency hypotheses.
- Only the final theorem `tight_random_logCNF_cp_grand_capstone` assumes
  `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` in order to pair the Peano-free
  atlas with `PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`.

## References

- Dmitry Sokolov (2024), *Random `(log n)`-CNF Are Hard for Cutting Planes (Again)*,
  *STOC 2024*, pp. 2008–2015 (`https://doi.org/10.1145/3618260.3649636`); ECCC Report TR23-086.
- Pavel Hrubeš and Pavel Pudlák (2017), *Random Formulas, Monotone Circuits, and Interpolation*,
  *FOCS 2017*, pp. 121–131 (`https://doi.org/10.1109/FOCS.2017.20`).
- Pavel Pudlák (1997), *Lower Bounds for Resolution and Cutting Plane Proofs and Monotone
  Computations*, *J. Symbolic Logic* 62(3), pp. 981–998.
- Vašek Chvátal and Endre Szemerédi (1988), *Many Hard Examples for Resolution*,
  *J. ACM* 35(4), pp. 759–768 (`https://doi.org/10.1145/48014.48016`).
- Ankit Garg, Mika Göös, Pritish Kamath, and Dmitry Sokolov (2018), *Monotone Circuit Lower Bounds
  from Resolution*, *STOC 2018*, pp. 902–911.
-/

set_option autoImplicit false

namespace PNP.TightRandomLogCNFCuttingPlanesAtlas

open scoped Classical
open PNP.FiniteSearch (Assignment)
open PNP.BoundedDepthFregeAndInterpolation (CPProof)
open PNP.Sokolov24TwoWidthTriangleDAGCore
open PNP.Sokolov24BottleneckCountingLB
open PNP.Sokolov24RandomLogCNFCuttingPlanes

/-! ## Section 1: Pillar 1 — Polymorphic `TriangleDAGOver R`, Semantic `CP`, 2-Width, & Peeling -/

/-- **Pillar 1 (`sokolov24_pillar1_twoWidth_triangleDAG_core`):**
Bundles polymorphic `TriangleOver R` / `TriangleDAGOver R` order embeddings and `Int` realization,
real-coefficient `SemCPProof` soundness and syntactic `CPProof` embedding, Sokolov Lemma A.3
triangle-DAG extraction, maximal clause rectangle falsifying-set bounds, pruned-domain coverage,
2-width monochromatic-rectangle equivalence and union subadditivity (Remark 4.3), and the
Algorithm 1 peeling invariants (Remark 4.4) and exact `(9 / 20) * 2 ^ min(|V_x|, |V_y|)` domain
lower bound. -/
theorem sokolov24_pillar1_twoWidth_triangleDAG_core :
    (type_of% @TriangleOver.mapOrder_mem_iff) ∧
    (type_of% @triangleOverToIntTriangle_mem_iff) ∧
    (type_of% @cpLineqToRealLineq_sat_iff) ∧
    (type_of% @clauseToRealLineq_sound) ∧
    (type_of% @semCPProof_sound) ∧
    (type_of% @semCPProof_to_triangleDAGOver) ∧
    (type_of% @semCPProof_to_indexedTriangleDAGOver) ∧
    (type_of% @cpProof_to_indexedTriangleDAGOver) ∧
    (type_of% @card_falsifying_set_X_le) ∧
    (type_of% @card_falsifying_set_Y_le) ∧
    (type_of% @pruned_dag_covered_by_psi) ∧
    (type_of% @coversSliceX_iff_monochromatic_rects) ∧
    (type_of% @twoWidthX_union_le) ∧
    (type_of% @twoWidthY_union_le) ∧
    (type_of% @sum_peelErase_eq_removed) ∧
    (type_of% @peel_post_invariant) ∧
    (type_of% @peel_pre_invariant) ∧
    (type_of% @peel_domain_real_lb) :=
  ⟨@TriangleOver.mapOrder_mem_iff,
   @triangleOverToIntTriangle_mem_iff,
   @cpLineqToRealLineq_sat_iff,
   @clauseToRealLineq_sound,
   @semCPProof_sound,
   @semCPProof_to_triangleDAGOver,
   @semCPProof_to_indexedTriangleDAGOver,
   @cpProof_to_indexedTriangleDAGOver,
   @card_falsifying_set_X_le,
   @card_falsifying_set_Y_le,
   @pruned_dag_covered_by_psi,
   @coversSliceX_iff_monochromatic_rects,
   @twoWidthX_union_le,
   @twoWidthY_union_le,
   @sum_peelErase_eq_removed,
   @peel_post_invariant,
   @peel_pre_invariant,
   @peel_domain_real_lb⟩

/-! ## Section 2: Pillar 2 — Algorithm 2 Bottleneck Counting & Deterministic Theorem 4.1 -/

/-- **Pillar 2 (`sokolov24_pillar2_bottleneck_counting_lb`):**
Bundles Algorithm 2 maximal-endpoint dominance, active minimum-cover clauses, the `(2 * d) ^ d`
path-branching bound and strict `P.Nodup` distinctness invariant (`alg2Paths_spec`,
`alg2Paths_toFinset_card`), the non-maximal subrectangle distinctness counterexample
(`non_maximal_subrect_distinctness_failure`), bipartite expansion projection subtraction, `X`-side
and `OrderDual R` `Y`-side slice-counting bounds, per-node peeling preimage counting, and all forms
of Sokolov Theorem 4.1 (`exact_ratio`, `general_balance`, `unit_balance`, `sqrt_balance`,
`semCP_lb`, `cp_lb`). -/
theorem sokolov24_pillar2_bottleneck_counting_lb :
    (type_of% @exists_max_b_covers_all_active_x) ∧
    (type_of% @min_coverY_every_clause_active) ∧
    (type_of% @alg2Paths_card_le) ∧
    (type_of% @alg2Paths_spec) ∧
    (type_of% @alg2Paths_toFinset_card) ∧
    (type_of% @exists_alg2Path_of_twoWidthX_gt) ∧
    (type_of% @highWidthX_subset_biUnion_alg2Paths) ∧
    (type_of% @non_maximal_subrect_distinctness_failure) ∧
    (type_of% @expander_projX_ge) ∧
    (type_of% @expander_projY_ge) ∧
    (type_of% @highWidthX_card_le_of_path_bound) ∧
    (type_of% @highWidthY_card_le_of_path_bound) ∧
    (type_of% @peel_preimage_card_le) ∧
    (type_of% @sokolov24_thm41_exact_ratio) ∧
    (type_of% @sokolov24_thm41_general_balance) ∧
    (type_of% @sokolov24_thm41_unit_balance) ∧
    (type_of% @sokolov24_thm41_sqrt_balance) ∧
    (type_of% @sokolov24_thm41_semCP_lb) ∧
    (type_of% @sokolov24_thm41_cp_lb) :=
  ⟨@exists_max_b_covers_all_active_x,
   @min_coverY_every_clause_active,
   @alg2Paths_card_le,
   @alg2Paths_spec,
   @alg2Paths_toFinset_card,
   @exists_alg2Path_of_twoWidthX_gt,
   @highWidthX_subset_biUnion_alg2Paths,
   @non_maximal_subrect_distinctness_failure,
   @expander_projX_ge,
   @expander_projY_ge,
   @highWidthX_card_le_of_path_bound,
   @highWidthY_card_le_of_path_bound,
   @peel_preimage_card_le,
   @sokolov24_thm41_exact_ratio,
   @sokolov24_thm41_general_balance,
   @sokolov24_thm41_unit_balance,
   @sokolov24_thm41_sqrt_balance,
   @sokolov24_thm41_semCP_lb,
   @sokolov24_thm41_cp_lb⟩

/-! ## Section 3: Pillar 3 — Random `Θ(log n)`-CNF Expansion, Good Partitions, & Theorems 1.3 / 4.2 -/

/-- **Pillar 3 (`sokolov24_pillar3_random_logCNF_cp`):**
Bundles the exact finite `𝔉(m, n, Δ)` distribution, Chvátal–Szemerédi Theorem 1.2, binary-entropy
and Hoeffding/hypergeometric tail inequalities, Lemma 3.1 / Theorem A.2 random-CNF expansion with
`s = 1` guard, Lemma 3.2 `δ`-good partition existence (both coin-flip `10 * √n` and exact-balanced
`B = 1`), and Sokolov's main probabilistic lower bounds (Theorem 4.2(1) for `c > 1`, tight
Theorem 1.3 / 4.2(2) for `c > 800`, and canonical `c = 801` instantiation). -/
theorem sokolov24_pillar3_random_logCNF_cp :
    (type_of% @card_deltaCNF) ∧
    (type_of% @card_deltaCNF_graph_pred) ∧
    (type_of% @random_deltaCNF_sat_prob_le) ∧
    (type_of% @sum_choose_le_two_pow_binEntropy) ∧
    (type_of% @binEntropy_one_hundredth_lt) ∧
    (type_of% @binEntropy_le_five_sqrt) ∧
    (type_of% @exists_delta_for_c_gt_one) ∧
    (type_of% @hoeffding_partition_imbalance) ∧
    (type_of% @two_mul_exp_neg_fifty_lt) ∧
    (type_of% @hypergeom_le_two_mul_binom) ∧
    (type_of% @balancedSide_small_x_prob_le) ∧
    (type_of% @exp_mul_two_exp_pow_lt) ∧
    (type_of% @singleton_never_fails_expansion) ∧
    (type_of% @prob_subset_fails_expansion_le) ∧
    (type_of% @random_deltaGraph_not_expander_prob_le) ∧
    (type_of% @random_deltaCNF_not_expander_quantitative) ∧
    (type_of% @sokolov24_lem32_coinflip_good_partition) ∧
    (type_of% @sokolov24_lem32_balanced_good_partition) ∧
    (type_of% @sokolov24_thm42_general_c_gt_1) ∧
    (type_of% @sokolov24_thm13_thm42_tight_c_gt_800) ∧
    (type_of% @sokolov24_thm13_canonical_log_cnf) :=
  ⟨@card_deltaCNF,
   @card_deltaCNF_graph_pred,
   @random_deltaCNF_sat_prob_le,
   @sum_choose_le_two_pow_binEntropy,
   @binEntropy_one_hundredth_lt,
   @binEntropy_le_five_sqrt,
   @exists_delta_for_c_gt_one,
   @hoeffding_partition_imbalance,
   @two_mul_exp_neg_fifty_lt,
   @hypergeom_le_two_mul_binom,
   @balancedSide_small_x_prob_le,
   @exp_mul_two_exp_pow_lt,
   @singleton_never_fails_expansion,
   @prob_subset_fails_expansion_le,
   @random_deltaGraph_not_expander_prob_le,
   @random_deltaCNF_not_expander_quantitative,
   @sokolov24_lem32_coinflip_good_partition,
   @sokolov24_lem32_balanced_good_partition,
   @sokolov24_thm42_general_c_gt_1,
   @sokolov24_thm13_thm42_tight_c_gt_800,
   @sokolov24_thm13_canonical_log_cnf⟩

/-! ## Section 4: Flat Flagship Headline & Cross-Paradigm Cutting Planes Bridges -/

/-- **Flat Flagship Headline (`sokolov24_tight_random_logCNF_cp_headline`):**
Explicit flat projection of Sokolov's four main theorems:
1. **Theorem 4.1 (Deterministic Triangle-DAG & Semantic/Syntactic `CP` Lower Bound):** for any
   `(r, Δ, (1 - δ / 2) * Δ)`-expander with a `δ`-good partition `G`, every `TriangleDAGOver R`,
   `SemCPProof`, and `CPProof` requires size `≥ 2 ^ (k * Δ * δ / 4 - B)` (and `≥ 2 ^ (k * Δ * δ / 4)`
   when `B ≤ 1`);
2. **Theorem 4.2(1) (`c > 1` General Regime):** with high probability over `𝔉(m, n, Δ)`, random
   formulas are unsatisfiable and require `2 ^ (n ^ β)` size (`β > 0`) in `TriangleDAGOver R`,
   `SemCPProof`, and `CPProof`;
3. **Theorem 1.3 / Theorem 4.2(2) (`c > 800` Tight Exponential Regime):** with high probability
   `1 - O(1 / n²) - (2 * exp (-α)) ^ n`, random `Θ(log n)`-CNFs are unsatisfiable and require tight
   `2 ^ (lam * n) = 2 ^ Ω(n)` size in `TriangleDAGOver R`, `SemCPProof`, and `CPProof`;
4. **Canonical Non-Vacuous Instantiation (`c = 801`, `α = 1`, `Δ = ⌈801 * log₂ n⌉`,
   `m = n * 2 ^ Δ`):** concrete explicit parameter family satisfying every threshold for all
   `n ≥ N₁`. -/
theorem sokolov24_tight_random_logCNF_cp_headline :
    (∀ {R : Type} [LinearOrder R] {n m r Δ : Nat} {φ : IndexedCNF n m} {δ B : ℝ},
      IsBipartiteExpander φ r Δ ((1 - δ / 2) * (Δ : ℝ)) →
      ∀ (G : DeltaGoodPartition φ Δ δ B)
        (D : TriangleDAGOver R (XDom G.side) (YDom G.side) (Fin m) (IndexedSearchRel φ G.side))
        {k : Nat}, 2 ≤ k → k ≤ r → 16 ≤ (Δ : ℝ) * δ →
        (k : ℝ) ≤ (2 : ℝ) ^ ((Δ : ℝ) * δ / 8) →
        (2 : ℝ) ^ ((k : ℝ) * (Δ : ℝ) * δ / 4 - B) ≤ (D.size : ℝ) ∧
        (B ≤ 1 → (2 : ℝ) ^ ((k : ℝ) * (Δ : ℝ) * δ / 4) ≤ (D.size : ℝ))) ∧
    (∀ {α α_max c : ℝ}, Real.log 2 < α → α ≤ α_max → 1 < c →
      ∃ (δ κ β : ℝ) (N₀ : Nat),
        0 < δ ∧ δ ≤ 1 / 2 ∧ 0 < κ ∧ 0 < β ∧ 2 * Real.exp (-α) < 1 ∧
        ∀ (n Δ m : Nat), N₀ ≤ n →
          c * Real.logb 2 (n : ℝ) ≤ (Δ : ℝ) → (Δ : ℝ) ≤ (κ / 4) * (n : ℝ) →
          α * (n : ℝ) * (2 : ℝ) ^ Δ ≤ (m : ℝ) → (m : ℝ) ≤ α_max * (n : ℝ) * (2 : ℝ) ^ Δ →
          let bad := Finset.univ.filter (fun φ : DeltaCNF n m Δ =>
            (∃ a : Assignment n, φ.toCNF.eval a = true) ∨
            ¬ IsBipartiteExpander φ.toIndexedCNF (Nat.floor (κ * (n : ℝ) / (Δ : ℝ))) Δ
                ((1 - δ / 2) * (Δ : ℝ)))
          (bad.card : ℝ) / (Fintype.card (DeltaCNF n m Δ) : ℝ) ≤
            18 * α_max ^ 2 / (n : ℝ) ^ 2 + (2 * Real.exp (-α)) ^ n ∧
          ∀ φ : DeltaCNF n m Δ, φ ∉ bad →
            φ.toCNF.Unsatisfiable ∧
            (∃ G : DeltaGoodPartition φ.toIndexedCNF Δ δ 1,
              ∀ (R : Type) [LinearOrder R]
                (D : TriangleDAGOver R (XDom G.side) (YDom G.side) (Fin m)
                  (IndexedSearchRel φ.toIndexedCNF G.side)),
                (2 : ℝ) ^ ((n : ℝ) ^ β) ≤ (D.size : ℝ)) ∧
            (∀ π : SemCPProof φ.toCNF, (2 : ℝ) ^ ((n : ℝ) ^ β) ≤ (π.size : ℝ)) ∧
            (∀ ρ : CPProof φ.toCNF, (2 : ℝ) ^ ((n : ℝ) ^ β) ≤ (ρ.size : ℝ))) ∧
    (∀ {α α_max c : ℝ}, Real.log 2 < α → α ≤ α_max → 800 < c →
      ∃ (κ lam : ℝ) (N₀ : Nat),
        0 < κ ∧ 0 < lam ∧ 2 * Real.exp (-α) < 1 ∧
        ∀ (n Δ m : Nat), N₀ ≤ n →
          c * Real.logb 2 (n : ℝ) ≤ (Δ : ℝ) → (Δ : ℝ) ≤ (κ / 4) * (n : ℝ) →
          α * (n : ℝ) * (2 : ℝ) ^ Δ ≤ (m : ℝ) → (m : ℝ) ≤ α_max * (n : ℝ) * (2 : ℝ) ^ Δ →
          let bad := Finset.univ.filter (fun φ : DeltaCNF n m Δ =>
            (∃ a : Assignment n, φ.toCNF.eval a = true) ∨
            ¬ IsBipartiteExpander φ.toIndexedCNF (Nat.floor (κ * (n : ℝ) / (Δ : ℝ))) Δ
                ((1 - (1 / 100 : ℝ) / 2) * (Δ : ℝ)))
          (bad.card : ℝ) / (Fintype.card (DeltaCNF n m Δ) : ℝ) ≤
            18 * α_max ^ 2 / (n : ℝ) ^ 2 + (2 * Real.exp (-α)) ^ n ∧
          ∀ φ : DeltaCNF n m Δ, φ ∉ bad →
            φ.toCNF.Unsatisfiable ∧
            (∃ G : DeltaGoodPartition φ.toIndexedCNF Δ (1 / 100 : ℝ) (10 * Real.sqrt (n : ℝ)),
              ∀ (R : Type) [LinearOrder R]
                (D : TriangleDAGOver R (XDom G.side) (YDom G.side) (Fin m)
                  (IndexedSearchRel φ.toIndexedCNF G.side)),
                (2 : ℝ) ^ (lam * (n : ℝ)) ≤ (D.size : ℝ)) ∧
            (∀ π : SemCPProof φ.toCNF, (2 : ℝ) ^ (lam * (n : ℝ)) ≤ (π.size : ℝ)) ∧
            (∀ ρ : CPProof φ.toCNF, (2 : ℝ) ^ (lam * (n : ℝ)) ≤ (ρ.size : ℝ))) ∧
    (∃ (κ lam : ℝ) (N₁ : Nat),
      0 < κ ∧ 0 < lam ∧ 2 * Real.exp (-1) < 1 ∧
      ∀ n : Nat, N₁ ≤ n →
        let Δ := Nat.ceil ((801 : ℝ) * Real.logb 2 (n : ℝ))
        let m := n * 2 ^ Δ
        let bad := Finset.univ.filter (fun φ : DeltaCNF n m Δ =>
          (∃ a : Assignment n, φ.toCNF.eval a = true) ∨
          ¬ IsBipartiteExpander φ.toIndexedCNF (Nat.floor (κ * (n : ℝ) / (Δ : ℝ))) Δ
              ((1 - (1 / 100 : ℝ) / 2) * (Δ : ℝ)))
        (bad.card : ℝ) / (Fintype.card (DeltaCNF n m Δ) : ℝ) ≤
          18 / (n : ℝ) ^ 2 + (2 * Real.exp (-1)) ^ n ∧
        ∀ φ : DeltaCNF n m Δ, φ ∉ bad →
          φ.toCNF.Unsatisfiable ∧
          (∀ π : SemCPProof φ.toCNF, (2 : ℝ) ^ (lam * (n : ℝ)) ≤ (π.size : ℝ)) ∧
          (∀ ρ : CPProof φ.toCNF, (2 : ℝ) ^ (lam * (n : ℝ)) ≤ (ρ.size : ℝ))) :=
  ⟨by
      intro _ _ _ _ _ _ _ _ _ hexp G D _ hk2 hkr hΔδ hk_le
      exact ⟨sokolov24_thm41_general_balance hexp G D hk2 hkr hΔδ hk_le,
        fun hB1 => sokolov24_thm41_unit_balance hB1 hexp G D hk2 hkr hΔδ hk_le⟩,
   fun hα hle hc => sokolov24_thm42_general_c_gt_1 hα hle hc,
   fun hα hle hc => sokolov24_thm13_thm42_tight_c_gt_800 hα hle hc,
   sokolov24_thm13_canonical_log_cnf⟩

/-- **Cross-Paradigm Upgrade & Cutting Planes / Lifting Bridges
(`random_cnf_cp_upgrade_and_lifting_bridges`):**
Pairs Sokolov's tight `2 ^ Ω(n)` semantic Cutting Planes lower bound directly alongside:
1. Hrubeš–Pudlák's `2 ^ Ω(n ^ (1 / 8))` random `Θ(log n)`-CNF syntactic `CP` lower bound
   (`hrubes_pudlak_random_kcnf_cp_exp_lb`), documenting the exponential exponent upgrade
   `2 ^ Ω(n ^ (1 / 8)) → 2 ^ Ω(n)` and extension from syntactic `CP` to full real-coefficient
   semantic `CP` and arbitrary `[LinearOrder R]` triangle DAGs;
2. The full Cutting Planes real-interpolation and random-SAT atlas
   (`cutting_planes_real_interpolation_and_random_sat_atlas`);
3. The communication-lifting grand atlas (`communication_lifting_grand_atlas`); and
4. Live `CuttingPlanesVerifierCore` `TriangleDAG` and `SimplexDAG` extraction
   (`cp_extracts_triangleDAG`, `cp_extracts_simplexDAG`). -/
theorem random_cnf_cp_upgrade_and_lifting_bridges :
    (type_of% @PNP.HrubesPudlakRandomCNFCPLB.hrubes_pudlak_random_kcnf_cp_exp_lb) ∧
    (type_of% @PNP.CuttingPlanesRealInterpolationAtlas.cutting_planes_real_interpolation_and_random_sat_atlas) ∧
    (type_of% @PNP.CommunicationLiftingGrandAtlas.communication_lifting_grand_atlas) ∧
    (type_of% @PNP.CuttingPlanesVerifierCore.cp_extracts_triangleDAG) ∧
    (type_of% @PNP.CuttingPlanesVerifierCore.cp_extracts_simplexDAG) :=
  ⟨@PNP.HrubesPudlakRandomCNFCPLB.hrubes_pudlak_random_kcnf_cp_exp_lb,
   @PNP.CuttingPlanesRealInterpolationAtlas.cutting_planes_real_interpolation_and_random_sat_atlas,
   @PNP.CommunicationLiftingGrandAtlas.communication_lifting_grand_atlas,
   @PNP.CuttingPlanesVerifierCore.cp_extracts_triangleDAG,
   @PNP.CuttingPlanesVerifierCore.cp_extracts_simplexDAG⟩

/-! ## Section 5: Peano-Free Four-Barrier Fence, Master Atlas, & Isolated Peano Capstone -/

/-- **Peano-Free Four-Barrier Fence (`sokolov24_four_barriers_peano_free`):**
Couples the relativization/algebrization synthesis, Razborov–Rudich natural proofs barrier, Pich
`VTC⁰`/`VNC¹` bounded-arithmetic unprovability and unconditional witnessing contrast, and
choice-free constructive separations with zero Peano consistency assumption. -/
theorem sokolov24_four_barriers_peano_free :
    (type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis) ∧
    (type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast) ∧
    (type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free) :=
  ⟨@PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant,
   @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast,
   @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩

/-- Master **Tight Random `Θ(log n)`-CNF Semantic Cutting Planes Atlas** package uniting
Pillars 1–3, the flat flagship headline, the Hrubeš–Pudlák upgrade and Cutting Planes / lifting
bridges, and the Peano-free four-barrier fence. -/
structure TightRandomLogCNFCuttingPlanesAtlasPackage : Prop where
  -- Pillar 1: Polymorphic `TriangleDAGOver R`, semantic `CP`, 2-width, and Algorithm 1 peeling.
  pillar1TwoWidthCore : type_of% @sokolov24_pillar1_twoWidth_triangleDAG_core
  -- Pillar 2: Algorithm 2 bottleneck path counting, negative control, and Theorem 4.1.
  pillar2BottleneckLB : type_of% @sokolov24_pillar2_bottleneck_counting_lb
  -- Pillar 3: Random `Θ(log n)`-CNF expansion, `δ`-good partitions, and Theorems 1.3 / 4.2.
  pillar3RandomLogCNF : type_of% @sokolov24_pillar3_random_logCNF_cp
  -- Flat flagship projection of Theorems 4.1, 4.2(1), 1.3 / 4.2(2), and canonical `c = 801`.
  headline : type_of% @sokolov24_tight_random_logCNF_cp_headline
  -- Cross-paradigm upgrade (`2 ^ Ω(n ^ (1 / 8)) → 2 ^ Ω(n)`) and Cutting Planes / lifting bridges.
  upgradeAndBridges : type_of% @random_cnf_cp_upgrade_and_lifting_bridges
  -- Peano-free four-barrier fence (relativization, algebrization, natural proofs, `VTC⁰`/`VNC¹`).
  fourBarriersPeanoFree : type_of% @sokolov24_four_barriers_peano_free

/-- **Peano-Free Master Atlas (`tight_random_logCNF_cp_peano_free_master_atlas`):**
Constructive witness of `TightRandomLogCNFCuttingPlanesAtlasPackage` over standard Lean foundations
with zero Peano consistency assumption. -/
theorem tight_random_logCNF_cp_peano_free_master_atlas :
    TightRandomLogCNFCuttingPlanesAtlasPackage where
  pillar1TwoWidthCore := sokolov24_pillar1_twoWidth_triangleDAG_core
  pillar2BottleneckLB := sokolov24_pillar2_bottleneck_counting_lb
  pillar3RandomLogCNF := sokolov24_pillar3_random_logCNF_cp
  headline := sokolov24_tight_random_logCNF_cp_headline
  upgradeAndBridges := random_cnf_cp_upgrade_and_lifting_bridges
  fourBarriersPeanoFree := sokolov24_four_barriers_peano_free

/-- **Isolated Peano-Conditional Grand Capstone (`tight_random_logCNF_cp_grand_capstone`):**
The sole theorem in the Sokolov random `Θ(log n)`-CNF Cutting Planes suite assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing the Peano-free master atlas
with the full four-barrier and escape-route synthesis (`four_barrier_and_escape_route_synthesis`). -/
theorem tight_random_logCNF_cp_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% @tight_random_logCNF_cp_peano_free_master_atlas) ∧
    (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨@tight_random_logCNF_cp_peano_free_master_atlas,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.TightRandomLogCNFCuttingPlanesAtlas
