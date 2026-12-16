/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DashD21LatticeSplitClosuresCore
import PNP.DashD21CroppedCubeAndTseitinCertCore
import PNP.DashD21TseitinLinearRankTheorem

/-!
# Dash–Dubey (2024) Split-Closure & Lattice-Closure Linear Rank Atlas

This atlas bundles the complete four-module formalization of Sanjeeb Dash & Yatharth Dubey,
*On Polytopes with Linear Rank with respect to Generalizations of the Split Closure*
(`arXiv:2110.04344v2 [math.OC]` / *Discrete Optimization* 51, 2024,
`doi:10.1016/j.disopt.2023.100821`), proved with zero black-box axioms, zero measure theory,
and zero direct Mathlib imports in this atlas module.

## Module Architecture

1. `PNP.DashD21LatticeSplitClosuresCore`:
   - `t`-branch split closure (`tSplitClosure`), `t`-dimensional lattice closure (`tLatticeClosure`),
     and `1`-dimensional knapsack closure (`oneKnapsackClosure`).
   - Equation (2) (`tLC ⊆ tSC`), Theorem 2 (`≤ ⌈n / t⌉`), Lemma 1 (`𝔽₂` minimal-support column
     selection), Theorem 3 (`t`-rounding of `tLC`/`tSC` with repaired `mod 2` parity identity and
     `1 ≤ |J| ≤ t` support guard), Lemma 2, and Theorem 5 (`1`-rounding of `1KC` with direct
     `d = 1` midpoint base case).
2. `PNP.DashD21CroppedCubeAndTseitinCertCore`:
   - Cropped cube `P_n` (`n ≥ 1`), Theorem 4 & Corollary 3 (exact `tLC`/`tSC` rank `⌈n / t⌉`
     and `1KC` rank `n`).
   - `0/1` Tseitin polytope `P_{TS(G)}`, Lemma 3 (`ℚ`-average `1/2` via `𝔽₂` kernel involution),
     Lemma 4 (with required non-empty subset guard `∅ ≠ X ⊆ U` and negative control), and
     universal `∀`-path `{0, 1/2}`-certificate tree soundness, blue-leaf deletion, existential-path
     refutation, and Figure 1 witness.
3. `PNP.DashD21TseitinLinearRankTheorem`:
   - Lemma 5, Theorem 1 (repaired exact odd-`|V|` floor bound `⌈(c - (t + 1)) ⌊|V|/2⌋ / t⌉ + 1`
     plus recovery of the paper's un-floored formula for `c ≤ 3t + 1`), and Corollary 1 (`t = 1`).
   - Odd complete-graph witness `K_{2m+1}` and `K_9` odd-`|V|` counterexample witness (`13 < 27/2`).
   - Deterministic 3-regime simple-graph blow-up `H = G_{simple}[K_r] \ {w_0}` over Urquhart's
     explicit 8-regular `1/80`-expander family (`r = 2 * 3841 * (t + 2) + 1`, odd `N = 2mr - 1`,
     `Δ(H) ≤ 9r - 1`), plus zero-coordinate padding yielding Corollary 2 (`O_t(n)` facets and
     `Ω_t(n)` `tLC`/`tSC` rank for all `n ≥ n₀(t)`).
4. `PNP.DashD21SplitRankAtlas` (this file):
   - Unified `DashD21SplitRankPackage` / `dashD21_complete_atlas` bundle and concrete / `decide`
     witnesses (`K_9` odd-`|V|` witness, Figure 1 + existential-path refutation, and cropped cube
     `n = 3, t = 2`).
-/

namespace PNP.DashD21SplitRankAtlas

open scoped Matrix
open PNP.RationalPolyhedronBitSizeCore
open PNP.DashD21LatticeSplitClosuresCore
open PNP.DashD21CroppedCubeAndTseitinCertCore
open PNP.DashD21TseitinLinearRankTheorem

/-- Unified theorem package bundling all core theorems, lemmas, corollaries, and formal repairs
of Dash & Dubey (2024). -/
structure DashD21SplitRankPackage : Prop where
  -- Equation (2): `tLC(P) ⊆ tSC(P)`.
  eq2_tLattice_subset_tSplit :
    ∀ {n t : ℕ} (P : Set (Fin n → ℚ)),
      tLatticeClosure t P ⊆ tSplitClosure t P
  -- Theorem 2: for convex `P ⊆ [0, 1]^n`, `tLC`-rank `≤ tSC`-rank `≤ ⌈n / t⌉`.
  theorem2_upper_bound :
    ∀ {n t : ℕ} {P : Set (Fin n → ℚ)},
      1 ≤ t → P ⊆ unitCube n → Convex ℚ P →
        closureRank (tLatticeClosure t) P ≤ closureRank (tSplitClosure t) P ∧
        closureRank (tSplitClosure t) P ≤ ceilDiv n t
  -- Lemma 1: `𝔽₂` minimal-support column selection (`|J| ≤ t`).
  lemma1_f2_minimal_support :
    ∀ {t n : ℕ} (A : Matrix (Fin t) (Fin n) (ZMod 2))
      (S : Finset (Fin n)) (b : Fin t → ZMod 2),
      (∀ i : Fin t, ∑ j ∈ S, A i j = b i) →
        ∃ J : Finset (Fin n), J ⊆ S ∧ J.card ≤ t ∧ ∀ i : Fin t, ∑ j ∈ J, A i j = b i
  -- Theorem 3 (`tLC`): `t`-rounding of the `t`-dimensional lattice closure (`1 ≤ |J| ≤ t`).
  theorem3_tLattice_hasTRounding :
    ∀ {n t : ℕ} (_ht : 1 ≤ t), HasTRounding (n := n) t (tLatticeClosure t)
  -- Theorem 3 (`tSC`): `t`-rounding of the `t`-branch split closure (`1 ≤ |J| ≤ t`).
  theorem3_tSplit_hasTRounding :
    ∀ {n t : ℕ} (_ht : 1 ≤ t), HasTRounding (n := n) t (tSplitClosure t)
  -- Lemma 2: pigeonhole complementary `0/1` pair averaging to `(1/2, ..., 1/2)`.
  lemma2_complementary_pair :
    ∀ {n : ℕ} (_hn : 1 ≤ n) (Y : Finset (Fin n → ℚ)),
      (∀ y ∈ Y, y ∈ boolCube n) → 2 ^ (n - 1) + 1 ≤ Y.card →
        ∃ y₁ ∈ Y, ∃ y₂ ∈ Y, (1 / 2 : ℚ) • y₁ + (1 / 2 : ℚ) • y₂ = allHalf n
  -- Theorem 5: `1`-rounding of the `1`-dimensional knapsack closure `1KC`.
  theorem5_oneKnapsack_hasTRounding :
    ∀ {n : ℕ}, HasTRounding (n := n) 1 (oneKnapsackClosure (n := n))
  -- Theorem 4: exact `tLC`-rank `⌈n / t⌉` of the cropped cube `P_n`.
  theorem4_croppedCube_tLatticeRank :
    ∀ {n t : ℕ} (_hn : 1 ≤ n) (_ht : 1 ≤ t),
      allHalf n ∈ iterClosure (tLatticeClosure t) (ceilDiv n t - 1) (croppedCube n) ∧
      closureRank (tLatticeClosure t) (croppedCube n) = ceilDiv n t
  -- Corollary 3: exact `tSC`-rank `⌈n / t⌉` of the cropped cube `P_n`.
  corollary3_croppedCube_tSplitRank :
    ∀ {n t : ℕ} (_hn : 1 ≤ n) (_ht : 1 ≤ t),
      closureRank (tSplitClosure t) (croppedCube n) = ceilDiv n t
  -- Exact `1KC`-rank `n` of the cropped cube `P_n` (`n ≥ 1`).
  croppedCube_oneKnapsackRank :
    ∀ {n : ℕ} (_hn : 1 ≤ n),
      closureRank (oneKnapsackClosure (n := n)) (croppedCube n) = n
  -- Tseitin polytope rational polyhedrality and odd-`|V|` integer-hull emptiness.
  tseitin_polytope_basic :
    ∀ (G : FinGraph),
      IsRationalPolyhedron (tseitinPolytope G) ∧
      (Odd G.numV → integerHull (tseitinPolytope G) = ∅)
  -- Lemma 3: `ℚ`-average `1/2` over full-coordinate `𝔽₂` affine solution sets.
  lemma3_f2_average_half :
    ∀ {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
      (A : α → β → ZMod 2) (b : α → ZMod 2) (S : Finset (β → ZMod 2)),
      (∀ x : β → ZMod 2, x ∈ S ↔ ∀ i, ∑ j, A i j * x j = b i) →
      (∀ j : β, (∃ y ∈ S, y j = 0) ∧ (∃ y' ∈ S, y' j = 1)) →
        ∀ j : β, ∑ x ∈ S, zmod2ToRat (x j) = (S.card : ℚ) * (1 / 2 : ℚ)
  -- Lemma 4: parity solvability under `∅ ≠ X ⊆ U` boundary guard plus empty-set necessity.
  lemma4_parity_solvable_and_guard :
    (∀ (G : FinGraph) (U : Finset (Fin G.numV)),
      (∀ X : Finset (Fin G.numV), X.Nonempty → X ⊆ U → 0 < (G.edgeBoundary X).card) →
        ∀ b : Fin G.numV → ZMod 2,
          ∃ w : Fin G.numE → ZMod 2, ∀ u ∈ U, ∑ e ∈ G.incEdges u, w e = b u) ∧
    (∀ (G : FinGraph) (U : Finset (Fin G.numV)),
      ¬ (∀ X : Finset (Fin G.numV), X ⊆ U → 0 < (G.edgeBoundary X).card))
  -- Universal `∀`-path certificate tree soundness and blue-leaf deletion.
  certTree_soundness_and_pruning :
    (∀ {n t : ℕ} {P : Set (Fin n → ℚ)} {T : HalfIntTree n},
      1 ≤ t → P ⊆ unitCube n → Convex ℚ P → IsValidCertTree P t T →
        T.root ∈ iterClosure (tLatticeClosure t) (minRedCount T) P ∧
        T.root ∈ iterClosure (tSplitClosure t) (minRedCount T) P) ∧
    (∀ {n t : ℕ} {P : Set (Fin n → ℚ)} (T : HalfIntTree n),
      IsAuxCertTree P t T →
        (pruneBlueLeaves T).root = T.root ∧
        minRedCount (pruneBlueLeaves T) = minRedCount T ∧
        IsValidCertTree P t (pruneBlueLeaves T))
  -- Refutation of existential-path certificate wording on `cylCroppedCube2`.
  existential_path_refutation :
    IsValidCertTree cylCroppedCube2 1 existentialCounterexampleTree ∧
    maxRedCount existentialCounterexampleTree = 2 ∧
    minRedCount existentialCounterexampleTree = 1 ∧
    allHalf 3 ∉ iterClosure (tLatticeClosure 1) 2 cylCroppedCube2
  -- Lemma 5: existence of a universal `{0, 1/2}`-certificate tree for Tseitin polytopes.
  lemma5_valid_certTree :
    ∀ {G : FinGraph} {t : ℕ} {c : ℚ},
      1 ≤ t → Odd G.numV → 3 ≤ G.numV → ((t + 1 : ℕ) : ℚ) < c →
      HasRatEdgeExpansion G c →
        ∃ T : HalfIntTree G.numE,
          T.root = allHalf G.numE ∧
          IsValidCertTree (tseitinPolytope G) t T ∧
          exactCertRedBound G.numV t c ≤ minRedCount T
  -- Theorem 1 (repaired exact odd-`|V|` floor bound): `tLC` and `tSC` rank lower bounds.
  theorem1_tseitin_rank_lb :
    ∀ {G : FinGraph} {t : ℕ} {c : ℚ},
      1 ≤ t → Odd G.numV → 3 ≤ G.numV → ((t + 1 : ℕ) : ℚ) < c →
      HasRatEdgeExpansion G c →
        exactCertRedBound G.numV t c + 1 ≤
          closureRank (tLatticeClosure t) (tseitinPolytope G) ∧
        exactCertRedBound G.numV t c + 1 ≤
          closureRank (tSplitClosure t) (tseitinPolytope G)
  -- Theorem 1 paper-formula recovery for `d`-regular graphs with `c ≤ 3t + 1`.
  theorem1_regular_paper_recovery :
    ∀ {G : FinGraph} {t d : ℕ} {c : ℚ},
      1 ≤ t → 1 ≤ d → Odd G.numV → 3 ≤ G.numV → G.IsRegular d →
      ((t + 1 : ℕ) : ℚ) < c → c ≤ (3 * t + 1 : ℚ) → HasRatEdgeExpansion G c →
        ((c - ((t + 1 : ℕ) : ℚ)) * (G.numV : ℚ)) / (2 * (t : ℚ)) ≤
          (closureRank (tLatticeClosure t) (tseitinPolytope G) : ℚ) ∧
        ((c - ((t + 1 : ℕ) : ℚ)) * (G.numE : ℚ)) / ((d * t : ℕ) : ℚ) ≤
          (closureRank (tLatticeClosure t) (tseitinPolytope G) : ℚ)
  -- Corollary 1 (`t = 1` split-closure rank lower bound on Tseitin polytopes).
  corollary1_splitRank_lb :
    ∀ {G : FinGraph} {c : ℚ},
      Odd G.numV → 3 ≤ G.numV → (2 : ℚ) < c → HasRatEdgeExpansion G c →
        exactCertRedBound G.numV 1 c + 1 ≤ closureRank splitClosure (tseitinPolytope G)
  -- Odd complete-graph witness `K_{2m+1}`.
  completeGraph_odd_rank_witness :
    ∀ {m t : ℕ}, 1 ≤ t → t + 1 ≤ m →
      ceilDiv ((m - t) * m) t + 1 ≤
        closureRank (tLatticeClosure t) (tseitinPolytope (completeGraph (2 * m + 1))) ∧
      ceilDiv ((m - t) * m) t + 1 ≤
        closureRank (tSplitClosure t) (tseitinPolytope (completeGraph (2 * m + 1)))
  -- Deterministic simple-graph blow-up expander family `H = G_{simple}[K_r] \ {w_0}`.
  zeroBB_expander_family :
    ∀ {t m : ℕ}, 1 ≤ t → 80 ≤ m →
      let r := 2 * (3841 * (t + 2)) + 1
      ∃ H : FinGraph,
        H.IsSimple ∧
        H.numV = 2 * m * r - 1 ∧
        Odd H.numV ∧
        H.IsBoundedDeg (9 * r - 1) ∧
        H.numE ≤ (9 * r - 1) * m * r ∧
        HasRatEdgeExpansion H ((t + 2 : ℕ) : ℚ) ∧
        ceilDiv (m * r - 1) t + 1 ≤ closureRank (tLatticeClosure t) (tseitinPolytope H) ∧
        ceilDiv (m * r - 1) t + 1 ≤ closureRank (tSplitClosure t) (tseitinPolytope H)
  -- Corollary 2 (`t ≥ 1`): `O_t(n)` facets and `Ω_t(n)` `tLC`/`tSC` rank for all `n ≥ n₀(t)`.
  corollary2_linear_rank_linear_facets :
    ∀ {t : ℕ}, 1 ≤ t →
      ∃ (n₀ C_facet C_rank : ℕ), 0 < C_rank ∧
        ∀ n ≥ n₀, ∃ P : Set (Fin n → ℚ),
          P ⊆ unitCube n ∧
          integerHull P = ∅ ∧
          (∃ (m : ℕ) (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
            m ≤ C_facet * n ∧ P = {x | A *ᵥ x ≤ b}) ∧
          n ≤ C_rank * closureRank (tLatticeClosure t) P ∧
          n ≤ C_rank * closureRank (tSplitClosure t) P
  -- Corollary 2 (`t = 1`): `O(n)` facets and `Ω(n)` split-closure rank for all `n ≥ n₀`.
  corollary2_splitRank_linear_facets :
    ∃ (n₀ C_facet C_rank : ℕ), 0 < C_rank ∧
      ∀ n ≥ n₀, ∃ P : Set (Fin n → ℚ),
        P ⊆ unitCube n ∧
        integerHull P = ∅ ∧
        (∃ (m : ℕ) (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
          m ≤ C_facet * n ∧ P = {x | A *ᵥ x ≤ b}) ∧
        n ≤ C_rank * closureRank splitClosure P

/-- **Complete Dash–Dubey (2024) Atlas Theorem:** Every theorem, lemma, corollary, and proof
repair in `DashD21SplitRankPackage` holds unconditionally. -/
theorem dashD21_complete_atlas : DashD21SplitRankPackage where
  eq2_tLattice_subset_tSplit := fun P => tLatticeClosure_subset_tSplitClosure _ P
  theorem2_upper_bound := fun ht hPsub hPconv => theorem2_rank_le_ceilDiv ht hPsub hPconv
  lemma1_f2_minimal_support := fun A S b hS => lemma1_f2_minimal_support A S b hS
  theorem3_tLattice_hasTRounding := fun ht => theorem3_tLatticeClosure_hasTRounding ht
  theorem3_tSplit_hasTRounding := fun ht => theorem3_tSplitClosure_hasTRounding ht
  lemma2_complementary_pair := fun hn Y hYb hYc => lemma2_complementary_pair_rat hn Y hYb hYc
  theorem5_oneKnapsack_hasTRounding := theorem5_oneKnapsackClosure_hasTRounding
  theorem4_croppedCube_tLatticeRank := fun hn ht => theorem4_croppedCube_tLatticeRank_eq hn ht
  corollary3_croppedCube_tSplitRank := fun hn ht => corollary3_croppedCube_tSplitRank_eq hn ht
  croppedCube_oneKnapsackRank := fun hn => croppedCube_oneKnapsackRank_eq hn
  tseitin_polytope_basic := fun G =>
    ⟨tseitinPolytope_isRationalPolyhedron G, tseitinPolytope_integerHull_empty_of_odd⟩
  lemma3_f2_average_half := fun A b S hS hboth =>
    lemma3_f2_solutions_sum_eq_half A b S hS hboth
  lemma4_parity_solvable_and_guard :=
    ⟨lemma4_graph_parity_solvable, lemma4_empty_guard_necessary⟩
  certTree_soundness_and_pruning :=
    ⟨fun ht hPsub hPconv hT =>
      ⟨certTree_root_mem_tLatticeClosure ht hPsub hPconv hT,
       certTree_root_mem_tSplitClosure ht hPsub hPconv hT⟩,
     fun T hT =>
      ⟨pruneBlueLeaves_root T, pruneBlueLeaves_minRedCount T, pruneBlueLeaves_valid T hT⟩⟩
  existential_path_refutation := existential_path_certTree_unsound
  lemma5_valid_certTree := fun ht hodd hV3 hc hexp =>
    lemma5_exists_valid_certTree ht hodd hV3 hc hexp
  theorem1_tseitin_rank_lb := fun ht hodd hV3 hc hexp =>
    theorem1_tseitin_tLatticeRank_lb ht hodd hV3 hc hexp
  theorem1_regular_paper_recovery := fun ht hd hodd hV3 hreg hc hc_ub hexp =>
    theorem1_regular_paper_form ht hd hodd hV3 hreg hc hc_ub hexp
  corollary1_splitRank_lb := fun hodd hV3 hc hexp =>
    corollary1_tseitin_splitRank_lb hodd hV3 hc hexp
  completeGraph_odd_rank_witness := fun ht hm => completeGraph_odd_rank_lb ht hm
  zeroBB_expander_family := fun ht hm => exists_zeroBB_tseitin_expander_rank ht hm
  corollary2_linear_rank_linear_facets := fun ht => corollary2_linear_rank_linear_facets ht
  corollary2_splitRank_linear_facets := corollary2_splitRank_linear_facets

/-! ## Concrete & `decide`-Verified Witnesses -/

/-- **Concrete `K_9` Odd-`|V|` Counterexample Witness:** On `K_9` (`|V| = 9`, `t = 1`, `c = 5`),
the repaired exact certificate lower bound is `12 + 1 = 13`, strictly below the un-floored
formula `(5 - 2) * 9 / 2 = 27 / 2 = 13.5`, and `13 ≤ splitRank(P_{TS(K_9)})`. -/
theorem dashD21_k9_odd_v_witness :
    HasRatEdgeExpansion (completeGraph 9) (5 : ℚ) ∧
    exactCertRedBound 9 1 (5 : ℚ) = 12 ∧
    ((exactCertRedBound 9 1 (5 : ℚ) + 1 : ℕ) : ℚ) < (((5 : ℚ) - 2) * 9) / 2 ∧
    13 ≤ closureRank splitClosure (tseitinPolytope (completeGraph 9)) :=
  k9_odd_v_bound_witness

/-- **Concrete Figure 1 & Existential-Path Refutation Witness:** The Figure 1 tree has
`minRedCount = 1` and `maxRedCount = 2`, and the explicit valid 3D certificate tree
`existentialCounterexampleTree` for `cylCroppedCube2` has `maxRedCount = 2` while
`allHalf 3 ∉ 1LC²(cylCroppedCube2)`. -/
theorem dashD21_fig1_and_existential_witness :
    minRedCount fig1Tree = 1 ∧
    maxRedCount fig1Tree = 2 ∧
    IsValidCertTree cylCroppedCube2 1 existentialCounterexampleTree ∧
    maxRedCount existentialCounterexampleTree = 2 ∧
    minRedCount existentialCounterexampleTree = 1 ∧
    allHalf 3 ∉ iterClosure (tLatticeClosure 1) 2 cylCroppedCube2 :=
  ⟨fig1Tree_minRedCount_eq_one_and_maxRedCount_eq_two.1,
   fig1Tree_minRedCount_eq_one_and_maxRedCount_eq_two.2,
   existential_path_certTree_unsound.1,
   existential_path_certTree_unsound.2.1,
   existential_path_certTree_unsound.2.2.1,
   existential_path_certTree_unsound.2.2.2⟩

/-- **Concrete Cropped-Cube `n = 3, t = 2` Witness:** For `P_3` (`n = 3`, `t = 2`),
`allHalf 3 ∈ 2LC¹(P_3)`, `2LC`-rank and `2SC`-rank equal `⌈3 / 2⌉ = 2`, and `1KC`-rank equals
`3`. -/
theorem dashD21_croppedCube_3_2_witness :
    allHalf 3 ∈ iterClosure (tLatticeClosure 2) 1 (croppedCube 3) ∧
    closureRank (tLatticeClosure 2) (croppedCube 3) = 2 ∧
    closureRank (tSplitClosure 2) (croppedCube 3) = 2 ∧
    closureRank (oneKnapsackClosure (n := 3)) (croppedCube 3) = 3 := by
  have h4 := theorem4_croppedCube_tLatticeRank_eq (n := 3) (t := 2) (by decide) (by decide)
  have hc3 := corollary3_croppedCube_tSplitRank_eq (n := 3) (t := 2) (by decide) (by decide)
  have h1kc := croppedCube_oneKnapsackRank_eq (n := 3) (by decide)
  have hceil : ceilDiv 3 2 = 2 := by decide
  rw [hceil] at h4 hc3
  exact ⟨h4.1, h4.2, hc3, h1kc⟩

/-- **Pure `decide` Arithmetic & Tree-Depth Checks:** Kernel-decidable sanity checks for
`ceilDiv 3 2 = 2`, the `K_9` odd-`|V|` bound `ceilDiv ((4 - 1) * 4) 1 + 1 = 13`, and the exact
universal/existential red depths of `fig1Tree` and `existentialCounterexampleTree`. -/
theorem dashD21_decide_witnesses :
    ceilDiv 3 2 = 2 ∧
    ceilDiv ((4 - 1) * 4) 1 + 1 = 13 ∧
    minRedCount fig1Tree = 1 ∧
    maxRedCount fig1Tree = 2 ∧
    minRedCount existentialCounterexampleTree = 1 ∧
    maxRedCount existentialCounterexampleTree = 2 := by
  decide

end PNP.DashD21SplitRankAtlas
