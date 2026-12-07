/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.KUW88ParallelSearchTheorem
import PNP.GraphIndependentSetProofComplexityAtlas
import PNP.NisanZuckermanExtractorCore
import PNP.BasisFormulaBalancing
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis
import Mathlib.Tactic

/-!
# Parallel Search (`KUW88`) Cross-Repository Synthesis Atlas

This atlas integrates the full formalization of Karp, Upfal, and Wigderson (*The complexity of
parallel search*, *J. Comput. System Sci.* 36(2):225-253, 1988,
`doi:10.1016/0022-0000(88)90027-x`; FOCS '85, pp. 541-550, `doi:10.1109/sfcs.1985.57`) across all
five live foundational complexity modules in `PNP/`:

1. **Explicit-Graph (`NC²` Pair-Query) vs. Black-Box Independence Oracles
   (`GraphIndependentSetProofComplexityAtlas`, `Section 1`):**
   - `graphOfIndep G` embeds any `SimpleGraphSpec n` as an `IndepSys n` (`IsIndSet G S`).
   - `graphOfIndep_pair_determines` proves that all pair queries `{u, v}` (`≤ n²` queries in
     1 parallel round) uniquely determine `graphOfIndep G` and `G.adj`, explaining why
     Karp–Wigderson (1985) and Luby (1985) graph MIS algorithms achieve `NC²` (`O(log² n)` time)
     in the explicit graph model without contradicting KUW88's `Ω(n / log(2p))` LFMIS
     and `Ω((n / log(2 p n))^{1/3})` independence-oracle lower bounds (`chainPairIndepSys`,
     `thresholdPartitionMatroid`).
   - `kuw_vs_bis_sparse_graph_contrast` bridges directly to
     `graph_independent_set_proof_complexity_grand_atlas`: sparse graphs with `edgeCount G ≤ Δ * n`
     simultaneously admit deterministic greedy independent sets of size `≥ n / (36 * Δ)` and
     `O(√n)` randomized basis search via `kuwRandSearch n`, whereas `indSetCNF G k` when
     `α(G) < k` forces `2 ^ Ω(n)` `DAGRes` / `TreeRes` / `CDCL` refutations.
2. **`O(log |φ|)` Formula Balancing & Exact `ℚ` Probability Bridges
   (`BasisFormulaBalancing` & `NisanZuckermanExtractorCore`, `Section 2`):**
   - Contrasts `O(log φ.formSize)` parallel Boolean formula depth (`dyadicToBForm_bounds`)
     against black-box `Ω(n / log(2p))` LFMIS and `Ω((n / log(2 p n))^{1/3})` independence
     oracle depth (`kuw_vs_basis_balancing_and_lhl`).
   - Connects the exact `ℚ` probability & Cauchy–Schwarz (`sum_sq_le_card_mul_sum_sq`) foundation
     shared by `kuwRandSearch` (`kuw_round_expected_progress`) and Nisan–Zuckerman LHL / `k`-wise
     independence (`twoUniversal_lhl_minEntropy`, `kWise_zero_prob_le`).
3. **Adversary Transcript Diagonalization & Four-Barrier Panorama
   (`SelfReduciblePSPACE` & `GrandBarrierSynthesis`, `Section 3`):**
   - Parallels the query-preserving adversary flips in `chainPair_queries_agree_of_avoiding` and
     `eval_eq_idealEval_of_agree` with the `bstarQBF` collapsing-oracle refutation
     (`no_uniform_qbf_collapsing_solver_unbounded_fuel`, `no_uniform_qbf_collapsing_solver`).
   - Connects white-box non-extensionality (`compileTableauWord_non_extensional` in
     `four_barrier_and_escape_route_synthesis`) to KUW88's structural escapes (`matroid_rank`
     1-round collapse and explicit graph pair-recoverability).
4. **Master Unification Theorem (`parallel_search_kuw88_grand_atlas`, `Section 4`):**
   - Packages the entire KUW88 separation and 5-module bridge into a single zero-`sorry`,
     zero-`native_decide` repository atlas theorem.

Honest scope & prior-art note:
- KUW88's `Ω(n / log(2p))` deterministic bound holds for lexicographically first basis search
  (`kuw88_det_lfmis_lower_bound`), while unordered basis search on matroids / partition matroids
  has the proved `Ω((n / log(2 p n))^{1/3})` randomized and deterministic bound
  (`kuw88_rand_partition_matroid_lower_bound`), matching Khanna–Putterman–Song (2025) on partition
  matroids (`Õ(n^{1/3})` vs. general independence-system `O(√n)` upper bound `kuwRandSearch`).
- `cslib-frontier` contains distinct matroid and matching query modules
  (`Algorithms/Lean/Query/Matroid/IndepQuery.lean` and `Algorithms/Matching/MVV.lean`).
-/

namespace PNP.ParallelSearchKUW88Atlas

open PNP.NisanZuckermanExtractorCore
open PNP.KUW88IndependenceOracleCore
open PNP.KUW88DeterministicAndRandLBCore
open PNP.KUW88ParallelSearchTheorem
open PNP.GraphOrderingPrincipleCore
open PNP.GraphKColoringCNFCore (edgeCount)
open PNP.IndependentSetAndVertexCoverCNFCore
open PNP.GraphIndependentSetProofComplexityAtlas
open PNP.BasisFormulaBalancing
open PNP.GeneralFregeRobustness
open PNP.SelfReduciblePSPACE
open PNP.GrandBarrierSynthesis
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-! ## Section 1: Explicit-Graph (`NC²` Contrast) & `GraphIndependentSetProofComplexityAtlas` Bridge -/

/-- Canonical embedding of a finite graph `G : SimpleGraphSpec n` as an independence system
whose independent sets are `IsIndSet G`. -/
def graphOfIndep {n : ℕ} (G : SimpleGraphSpec n) : IndepSys n :=
  graphIndepSys G.adj

/-- Exact equivalence between independence in `graphOfIndep G` and `IsIndSet G`. -/
theorem graphOfIndep_indep_iff {n : ℕ} (G : SimpleGraphSpec n) (S : Finset (Fin n)) :
    (graphOfIndep G).indep S = true ↔ IsIndSet G S := by
  unfold graphOfIndep graphIndepSys IsIndSet
  simp

/-- A pair `{u, v}` is an independent set of `G` iff `G.adj u v = false`. -/
theorem isIndSet_pair_iff {n : ℕ} (G : SimpleGraphSpec n) (u v : Fin n) :
    IsIndSet G {u, v} ↔ G.adj u v = false := by
  constructor
  · intro h
    exact h u (Finset.mem_insert_self u {v})
      v (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
  · intro huv a ha b hb
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact G.irrefl _
      · rw [Finset.mem_singleton.mp hb']; exact huv
    · rw [Finset.mem_singleton.mp ha']
      rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact (G.symm _ _).trans huv
      · rw [Finset.mem_singleton.mp hb']; exact G.irrefl v

/-- Every `graphOfIndep G` (and in fact the full graph `G.adj`) is uniquely determined in `1`
parallel round of `n²` pair queries `{u, v}` (`2`-locality), explaining why Karp–Wigderson
(1985) and Luby (1985) MIS algorithms run in `NC²` (`O(log² n)` time) in the explicit-graph
model despite KUW88's black-box `Ω(n / log(2p))` LFMIS and `Ω((n / log(2 p n))^{1/3})`
unordered independence-oracle lower bounds. -/
theorem graphOfIndep_pair_determines {n : ℕ} (G₁ G₂ : SimpleGraphSpec n)
    (hpairs : ∀ u v : Fin n,
      (graphOfIndep G₁).indep {u, v} = (graphOfIndep G₂).indep {u, v}) :
    G₁.adj = G₂.adj ∧ graphOfIndep G₁ = graphOfIndep G₂ := by
  have hadj : ∀ u v : Fin n, G₁.adj u v = G₂.adj u v := by
    intro u v
    have h := Bool.eq_iff_iff.mp (hpairs u v)
    rw [graphOfIndep_indep_iff, graphOfIndep_indep_iff, isIndSet_pair_iff, isIndSet_pair_iff] at h
    exact Bool.eq_iff_iff.mpr (by
      constructor
      · intro hu1
        by_contra hu2
        have hfalse := Bool.eq_false_iff.mpr hu2
        have ht := h.mpr hfalse
        rw [hu1] at ht
        exact Bool.false_ne_true ht.symm
      · intro hu2
        by_contra hu1
        have hfalse := Bool.eq_false_iff.mpr hu1
        have ht := h.mp hfalse
        rw [hu2] at ht
        exact Bool.false_ne_true ht.symm)
  have heq_adj : G₁.adj = G₂.adj := funext fun u => funext fun v => hadj u v
  refine ⟨heq_adj, ?_⟩
  ext S
  simp [graphOfIndep, graphIndepSys, heq_adj]

/-- One-round `n²`-query parallel extractor recovering a basis of `graphOfIndep G`? More directly,
contrasts explicit-graph pair-recoverability, BIS sparse-graph independent sets & `2 ^ Ω(n)`
`DAGRes`/`CDCL` refutation bounds, and KUW88 `O(√n)` randomized basis search. -/
structure KUWVsBISSparseGraphPackage : Prop where
  -- Explicit-graph `2`-locality: `n²` pair queries in 1 round recover `G.adj` and `graphOfIndep G`.
  explicit_graph_pair_recovery :
    ∀ {n : ℕ} (G₁ G₂ : SimpleGraphSpec n),
      (∀ u v : Fin n, (graphOfIndep G₁).indep {u, v} = (graphOfIndep G₂).indep {u, v}) →
      G₁.adj = G₂.adj ∧ graphOfIndep G₁ = graphOfIndep G₂
  -- Every `graphOfIndep G` admits a `≥ 2/3`-success `O(√n)` randomized MIS via `kuwRandSearch n`.
  graph_kuw_sqrt_basis_search :
    ∀ {n : ℕ} (G : SimpleGraphSpec n),
      (2 : ℚ) / 3 ≤ (kuwRandSearch n).successProb (graphOfIndep G)
  -- Sparse `|W| ≥ n / 2` subsets always contain a deterministic greedy `n / (36 * Δ)` IS.
  sparse_subset_greedy_indSet :
    ∀ {n Δ : ℕ} (G : SimpleGraphSpec n), 1 ≤ Δ → 1 ≤ n → edgeCount G ≤ Δ * n →
      ∀ W : Finset (Fin n), n ≤ 2 * W.card →
        ∃ I : Finset (Fin n), I ⊆ W ∧ IsIndSet G I ∧ n / (36 * Δ) ≤ I.card
  -- Complete BIS (2007) + Turan + random `k`-SAT / `k`-colorability proof-complexity atlas.
  bis_grand_atlas : GraphIndependentSetProofComplexityAtlasPackage

/-- Proof of `kuw_vs_bis_sparse_graph_contrast` uniting explicit-graph pair recovery,
`kuwRandSearch` on `graphOfIndep G`, and `graph_independent_set_proof_complexity_grand_atlas`. -/
theorem kuw_vs_bis_sparse_graph_contrast : KUWVsBISSparseGraphPackage where
  explicit_graph_pair_recovery := @graphOfIndep_pair_determines
  graph_kuw_sqrt_basis_search := fun G => kuwRandSearch_rounds_bound _ (graphOfIndep G)
  sparse_subset_greedy_indSet :=
    graph_independent_set_proof_complexity_grand_atlas.sparseLB.sparse_subset_indSet
  bis_grand_atlas := graph_independent_set_proof_complexity_grand_atlas

/-! ## Section 2: `O(log |φ|)` Dyadic Formula Balancing & Exact `ℚ` Probability Bridges -/

/-- Bridges `BasisFormulaBalancing` (`O(log |φ|)` white-box `NC¹` formula depth vs. KUW88
black-box parallel oracle lower bounds) and `NisanZuckermanExtractorCore` (`ℚ`-valued Cauchy–Schwarz
and Leftover Hash / `k`-wise independence bounds alongside `kuwRandSearch`). -/
structure KUWVsFormulaBalancingAndLHLPackage : Prop where
  -- Arbitrary Boolean bases compile to polynomial-size, logarithmic-depth binary formulas (`NC¹`).
  dyadic_formula_log_depth :
    ∀ {B : ConnectiveSig} (φ : BasisForm B),
      (dyadicToBForm φ).bDepth ≤ (12 + 3 * B.maxArity) * Nat.log2 φ.formSize ∧
      (dyadicToBForm φ).bSize ≤ 40 * 3 ^ B.maxArity * φ.formSize ^ (8 + 2 * B.maxArity)
  -- Contrast: black-box LFMIS oracle search requires `Ω(n / log(2p))` rounds (`p = poly(n)`).
  black_box_lfmis_lb :
    ∀ {m p r : ℕ}, r * (Nat.log 2 p + 1) < m →
      ∀ alg : ParQueryAlg (2 * m) p r,
        ∃ σ : Fin m → Bool,
          ¬ IsLexFirstBasis (chainPairIndepSys σ) (alg.eval (chainPairIndepSys σ))
  -- Exact `ℚ` Cauchy–Schwarz `L₂`-to-`TV` bound shared with `kuwRandSearch`'s `ℚ` engine.
  rational_cauchy_schwarz_tv :
    ∀ {α : Type} [Fintype α] [Nonempty α] (D : NisanZuckermanExtractorCore.Dist α),
      4 * (tvDist D (unifDist α)) ^ 2 ≤ (Fintype.card α : ℚ) * colProb D - 1
  -- Unconditional Leftover Hash Lemma from `H_∞(D) ≥ k` in exact `ℚ` arithmetic.
  two_universal_lhl :
    ∀ {σ α γ : Type} [Fintype σ] [Fintype α] [Fintype γ]
      [Nonempty σ] [Nonempty γ] [DecidableEq σ] [DecidableEq α] [DecidableEq γ]
      (H : σ → α → γ), IsAlmostTwoUniversal H 0 → ∀ (D : NisanZuckermanExtractorCore.Dist α)
      {m k t : Nat}, HasMinEntropy D k → Fintype.card γ ≤ 2 ^ m → m + 2 * t ≤ k →
      tvDist (lhlJointDist H D) (unifDist (σ × γ)) ≤ (1 : ℚ) / (2 : ℚ) ^ (t + 1)
  -- `2r`-th central moment concentration bound for `k`-wise independent polynomial hashes.
  kwise_poly_concentration :
    ∀ {p r t : Nat} [Fact p.Prime], 1 ≤ r → t ≤ p → 1 ≤ t →
      ∀ (B : ZMod p → Bool),
      let μ : ℚ := probEvent (unifDist (ZMod p)) B
      0 < μ →
      probEvent (unifDist (Fin (2 * r) → ZMod p))
        (fun a => decide (∀ u : Fin t, B (polyEvalZMod a (u.1 : ZMod p)) = false)) ≤
        ((t : ℚ) ^ r * (r : ℚ) ^ (2 * r)) / ((t : ℚ) * μ) ^ (2 * r)

/-- Proof of `kuw_vs_basis_balancing_and_lhl`. -/
theorem kuw_vs_basis_balancing_and_lhl : KUWVsFormulaBalancingAndLHLPackage where
  dyadic_formula_log_depth := @dyadicToBForm_bounds
  black_box_lfmis_lb := @kuw88_det_lfmis_lower_bound
  rational_cauchy_schwarz_tv := @four_mul_tvDist_unif_sq_le
  two_universal_lhl := @twoUniversal_lhl_minEntropy
  kwise_poly_concentration := @kWise_zero_prob_le

/-! ## Section 3: Black-Box Adversary Diagonalization & Four-Barrier Panorama -/

/-- Bridges `SelfReduciblePSPACE` (`bstarQBF` fresh-block transcript diagonalization) and
`GrandBarrierSynthesis` (all 3 capstones: constructive `[propext, Quot.sound]` core + `Π₂⁰`
conservativity panorama, 7-way `¬InP satWord` equivalence, and 4-barrier synthesis) with
KUW88's query-preserving adversary flips and non-black-box oracle escapes. -/
structure KUWBarrierAndPSPACEBridgePackage : Prop where
  -- Transcript-agreement oracle diagonalization for `TQBF^A` (unbounded alternate fuel).
  qbf_collapsing_refutation_unbounded :
    ¬ ∃ e : ℕ,
      (∃ c₀ k₀ : Nat, ∀ x : Word, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e bstarQBF x (c₀ * (x.length + 1) ^ k₀) = some b ∧
        (b = true ↔ OracleQBF.Sat bstarQBF x)) ∧
      (∀ A : Word → Bool, QBFCollapsingOracle A → ∀ x : Word, ∃ t : Nat, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x t = some b ∧ (b = true ↔ OracleQBF.Sat A x))
  -- Polynomial-clock `TQBF^A` collapsing-oracle refutation.
  qbf_collapsing_refutation_poly :
    ¬ ∃ e : Nat, ∀ A : Word → Bool, QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ OracleQBF.Sat A x)
  -- Capstone 1A (`[propext, Quot.sound]` constructive circuit-LB core).
  constructive_choice_free_core :
    (∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
      PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
    ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
    (∀ c k : Nat,
      PNP.KannanTheorem.InPolySigma3 (PNP.KannanTheorem.kannanHardLang c k) ∧
      ∀ n ≥ 2 ^ (c + k + 5),
        ¬PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
          (PNP.KannanTheorem.kannanHardLang c k) n (c * (n + 1) ^ k)) ∧
    (∀ c k : Nat,
      PNP.KannanTheorem.InPolySigma2 (PNP.KannanTheorem.singleKannanLang c k) ∧
      ∀ N₀ : Nat,
        let n := PNP.KannanTheorem.constructiveKannanIoWitness c k N₀
        N₀ ≤ n ∧ n ≤ PNP.KannanTheorem.kannanWindowTop c k N₀ ∧
          ¬PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
            (PNP.KannanTheorem.singleKannanLang c k) n (c * (n + 1) ^ k))
  -- Capstone 1B (`Π₂⁰` conservativity, `ClassLevelPolyAdvice`, `PPP^O`, `k`-induction panorama).
  conservativity_panorama :
    ∀ [Entailment.Consistent Peano],
      ((∀ (R : ArithmeticSemisentence 2),
          PNP.BoundedTranslation.Bounded R →
          ((Peano ⊢ ∀¹ (∃¹ R)) ↔
            (PNP.StandardRoot.Heyting ⊢
              ∀¹ (∃¹ PNP.StandardRoot.intuitionisticReading R)))) ∧
        (Peano ⊢ PNP.Pi2AdviceVsSigma2Uniform.ClassLevelPolyAdvice) ∧
        (PNP.StandardRoot.Heyting ⊢ ∼∼(∃¹ PNP.StandardRoot.intuitionisticReading
          PNP.Pi2AdviceVsSigma2Uniform.switchedAdviceCert)) ∧
        (PNP.StandardRoot.Heyting ⊬ ∃¹ PNP.StandardRoot.intuitionisticReading
          PNP.Pi2AdviceVsSigma2Uniform.switchedAdviceCert))
  -- Capstone 2: 7-way `¬InP satWord` equivalence (neutral on `P vs NP`).
  seven_way_not_inP :
    ((¬SATCertificate.InP SATCertificate.satWord) ↔
      (¬SATCertificate.satExists.Evalb (M := Nat) ![])) ∧
    ((¬SATCertificate.satExists.Evalb (M := Nat) ![]) ↔
      PNP.CounterexampleSearch.HasComputableBound PNP.SATPerturbation.satCheck) ∧
    (PNP.CounterexampleSearch.HasComputableBound PNP.SATPerturbation.satCheck ↔
      ComputablePred (PNP.CounterexampleSearch.Correct PNP.SATPerturbation.satCheck)) ∧
    (ComputablePred (PNP.CounterexampleSearch.Correct PNP.SATPerturbation.satCheck) ↔
      ∀ w : Nat, ∃ m : Nat, ∃ y ∈ PNP.UniformSATRefuter.gstRefuterCandidates w m,
        PNP.CodedClockedFamily.run w y ≠ some (SATCertificate.satWord y)) ∧
    ((∀ w : Nat, ∃ m : Nat, ∃ y ∈ PNP.UniformSATRefuter.gstRefuterCandidates w m,
        PNP.CodedClockedFamily.run w y ≠ some (SATCertificate.satWord y)) ↔
      (∀ w N₀ : Nat, ∃ xs : Word, N₀ ≤ xs.length ∧
        PNP.CodedClockedFamily.run w xs ≠ some (SATCertificate.satWord xs))) ∧
    ((∀ w N₀ : Nat, ∃ xs : Word, N₀ ≤ xs.length ∧
        PNP.CodedClockedFamily.run w xs ≠ some (SATCertificate.satWord xs)) ↔
      (∀ w N₀ : Nat, ∃ xs : Word, N₀ ≤ xs.length ∧
        PNP.UniformSATRefuter.hasLocalDefect w xs = true))
  -- Capstone 3: white-box non-extensionality & Razborov–Rudich natural proofs vs. anti-largeness.
  barrier_escapes :
    ∀ [Entailment.Consistent Peano],
      (∃ p₁ p₂ : BinaryMachine.Program,
        (∀ (x : Word) (m T : Nat) (w : Word), w.length = m →
          BinaryMachine.evaluate p₁ (x ++ w) T = BinaryMachine.evaluate p₂ (x ++ w) T) ∧
        (∀ (x : Word) (m T : Nat),
          SATCertificate.compileTableauWord p₁ x m T ≠
            SATCertificate.compileTableauWord p₂ x m T)) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S))

/-- Proof of `kuw_vs_grand_barrier_and_pspace`. -/
theorem kuw_vs_grand_barrier_and_pspace : KUWBarrierAndPSPACEBridgePackage where
  qbf_collapsing_refutation_unbounded := no_uniform_qbf_collapsing_solver_unbounded_fuel
  qbf_collapsing_refutation_poly := no_uniform_qbf_collapsing_solver
  constructive_choice_free_core := unconditional_constructive_separations_choice_free
  conservativity_panorama := fun [Entailment.Consistent Peano] =>
    unconditional_proved_separations_and_conservativity_panorama.2.2.1
  seven_way_not_inP := seven_way_not_inP_satWord_equivalence
  barrier_escapes := fun [Entailment.Consistent Peano] =>
    let h4 := four_barrier_and_escape_route_synthesis
    ⟨h4.1.2, h4.2.1.1⟩

/-! ## Section 4: Master KUW88 Parallel-Search & Cross-Repository Atlas -/

/-- Master bundled atlas combining the complete KUW88 parallel search separation theorem, the
small kernel-verified witnesses, the explicit-graph `NC²` / BIS proof-complexity contrast, the
`O(log |φ|)` formula-balancing & LHL bridge, and the `SelfReduciblePSPACE` / `GrandBarrierSynthesis`
oracle-and-barrier panorama. -/
structure ParallelSearchKUW88AtlasPackage : Prop where
  -- Core KUW88 `O(√n)` UB, `Ω(n / log(2p))` LFMIS LB, `Ω̃(n^{1/3})` partition-matroid LB,
  -- 1-round matroid rank-oracle collapse, and naive-rule counterexamples.
  kuw88_separation : KUW88ParallelSearchSeparationPackage
  -- Explicit kernel-checked `n = 4` witness (zero `native_decide`).
  witness_n4 :
    IsBasis (uniformIndepSys 4 2) (finPrefix 4 2) ∧
    (∀ alg : ParQueryAlg 4 1 1,
      ∃ σ : Fin 2 → Bool, ¬ IsLexFirstBasis (chainPairIndepSys σ) (alg.eval (chainPairIndepSys σ)))
  -- Explicit kernel-checked `n = 6` witness (zero `native_decide`).
  witness_n6 :
    (blindThresholdAlg 6 2).SolvesBasis (uniformIndepSys 6 2) ∧
    (let f : Fin 6 → Fin 3 := fun x => ⟨x.val / 2, by omega⟩
     (pairDistinguishAlg 6).SolvesBasis (naiveUnitOrPrefixSys f ⟨1, by omega⟩)) ∧
    (∀ alg : ParQueryAlg 6 2 1,
      ∃ σ : Fin 3 → Bool, ¬ IsLexFirstBasis (chainPairIndepSys σ) (alg.eval (chainPairIndepSys σ)))
  -- Explicit-graph `NC²` contrast and `GraphIndependentSetProofComplexityAtlas` bridge.
  bis_graph_bridge : KUWVsBISSparseGraphPackage
  -- `O(log |φ|)` dyadic formula balancing & `NisanZuckermanExtractorCore` `ℚ` probability bridge.
  balancing_lhl_bridge : KUWVsFormulaBalancingAndLHLPackage
  -- `SelfReduciblePSPACE` & `GrandBarrierSynthesis` four-barrier bridge.
  barrier_pspace_bridge : KUWBarrierAndPSPACEBridgePackage

/-- **Grand Parallel Search (`KUW88`) Synthesis Atlas (`parallel_search_kuw88_grand_atlas`):**
unified repository-wide theorem anchoring Karp, Upfal, and Wigderson (1988) inside `PNP/`. -/
theorem parallel_search_kuw88_grand_atlas : ParallelSearchKUW88AtlasPackage where
  kuw88_separation := kuw88_parallel_search_separation
  witness_n4 := kuw88_small_witness_n4
  witness_n6 := kuw88_small_witness_n6
  bis_graph_bridge := kuw_vs_bis_sparse_graph_contrast
  balancing_lhl_bridge := kuw_vs_basis_balancing_and_lhl
  barrier_pspace_bridge := kuw_vs_grand_barrier_and_pspace

end PNP.ParallelSearchKUW88Atlas
