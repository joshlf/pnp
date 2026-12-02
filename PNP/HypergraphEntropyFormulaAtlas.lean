/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PNP.KornerHypergraphEntropyCore
import PNP.NewmanWigdersonFormulaCoverCore
import PNP.NewmanWigdersonFormulaSizeLB
import PNP.MonotoneKWAndRazborovBarrier
import PNP.SemiMonotoneKRWComposition
import PNP.DinurMeirTopDownFormulaDepth
import PNP.UniversalRelationKRWLowerBound
import PNP.FormulaEvalAndNC1Atlas
import PNP.KRWFormulaDepthHorizonAtlas
import PNP.BatcherMonotoneThresholdProofs

/-!
# Grand Atlas: Korner Hypergraph Entropy, Newman-Wigderson Formula Size, & `NC¹` / `KRW` Horizon

Synthesizes the full four-module formalization of Newman-Wigderson (*SIAM J. Discrete Math.*
8(4):536-542, 1995, `doi:10.1137/s0895480190283595`), *Lower Bounds on Formula Size of Boolean
Functions Using Hypergraph Entropy*, together with the repository's existing formula, sorting-network,
monotone-circuit, top-down potential, `ALOGTIME = NC¹`, and `KRW` stacks:

1. **Korner Hypergraph Entropy & Classical Covering Bounds (`KornerEntropyCoveringPackage`):**
   - Vertex-packing polytope `VP(G)` and mutual-information equivalence for `hypergraphEntropy`,
     subadditivity under hyperedge unions (`hypergraphEntropy_union_le`,
     `hypergraphEntropy_biUnion_le`), exact complete / `k`-uniform / bipartite evaluations, and
     `k`-colorable / `k`-partite upper bounds (`log₂(k / (k - 1))`).
   - Exact Hansel (1964) / Krichevskii (1964) bipartite covering bounds (both standard and
     unbalanced binary-entropy forms), bounded-independence covering bounds, Fredman-Komlos (1984)
     `Ω(k n ln(n / k))` `k`-partite covering bounds, and Korner `c`-colorable covering bounds.

2. **Newman-Wigderson Formula Size Bounds & Razborov `4n` Barrier
   (`NewmanWigdersonFormulaComplexityPackage`):**
   - Tight `Θ(n log n)` monotone formula complexity for `Th^n_2` (`minMonoLeafSize_th2_tight`)
     and exact equality `minMonoLeafSize (thFn (2 ^ m) 2) = m * 2 ^ m` (`1 ≤ m`), alongside the
     uniform `Ω(n log n)` monotone lower bound across all non-trivial thresholds `2 ≤ k ≤ n - 1`.
   - Unconditional Khrapchenko `k * (n - k + 1)` `DeMorganFormula` lower bounds for `Th^n_k` and
     `Exact_k` (giving `Ω(n²)` for Majority and `Ω(n log n)` for logarithmic thresholds
     `Nat.clog 2 n ≤ k ≤ n + 1 - Nat.clog 2 n`), bounded-negation `DeMorganFormula` lower bounds for
     `Th^n_2`, generic bipartite/`k`-partite cover-witness bridges, and Karchmer-Wigderson leaf/depth
     corollaries.
   - Razborov's submodular `4n` upper barrier (`razborov_submodular_barrier_4n`) and unconditional
     separation witnesses (`Th^{32}_2`, `Th^{17}_9`, `PARITY_5`) proving that neither formula size
     nor `khrapchenkoMeasure` can be submodular.

3. **Cross-Repository Bridges (`FormulaComplexityCrossBridgePackage`):**
   - Connects `BatcherMonotoneThreshold.divConqTH` (`O(log² n)` depth, `n^{O(log n)}` AST size for
     arbitrary threshold `k`) directly to `thFn n k` (`eval_divConqTH_eq_thFn`) and contrasts it
     at `k = 2` with the optimal `O(n log n)` construction `th2DivConqMonoFormula`.
   - Integrates Spira monotone balancing (`mono_spira_balance`), Khrapchenko `PARITY_n` leaf/depth
     bounds, Erdős-Rado sunflowers & Razborov-Alon-Boppana `CLIQUE` vs. `PARITY` inapproximability,
     `BFVP ∈ ALOGTIME = NC¹` & the seven-tier uniform tower (`FormulaEvalAndNC1Atlas`), and the
     complete `KRW` / `GMWW` / Dinur-Meir horizon (`KRWFormulaDepthHorizonAtlas`).

## Honest Scope Notes

All theorems in this atlas hold unconditionally over Lean's standard axioms
`[propext, Classical.choice, Quot.sound]`. For non-monotone `DeMorganFormula`s over `{∧, ∨, ¬}`:
- Khrapchenko unconditionally proves `Ω(n²)` at Majority and `Ω(n log n)` whenever
  `⌈log₂ n⌉ ≤ k ≤ n + 1 - ⌈log₂ n⌉`;
- For fixed constant `k = 2` (`Th^n_2`), hypergraph entropy gives `n log₂ n` for `MonoFormula`
  and `(n - |S|) log₂(n - |S|)` when negated variables are bounded (`|S|` variables), as well as
  the general cover-witness bridge `deMorgan_of_bipartiteCover_lb`, while proving an unconditional
  `Ω(n log n)` lower bound for fixed `k = 2` on unrestricted `DeMorganFormula`s remains open beyond
  Hodes-Specker / Pudlak `Ω(n log log n)` and is not claimed here.
-/

namespace PNP

namespace HypergraphEntropyFormulaAtlas

open Finset
open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.HypergraphEntropy
open PNP.NewmanWigdersonFormulaCover
open PNP.NewmanWigdersonFormulaSizeLB
open PNP.DAGResolutionWidthSize (DAGResProof)
open PNP.BoundedDepthFregeAndInterpolation (MonotoneCircuit)
open PNP.MonotoneKWAndRazborovBarrier
  (MonoFormula parityFn KWProtocol cliqueColoringSplitCNF ComputesClique
   IsSunflower parityInterpCircuit monotone_kw_razborov_barrier_synthesis
   approximator_cannot_close_under_negation)
open PNP.KRWBlockCompositionCore
  (DeMorganFormula minDeMorganLeafSize minDeMorganDepth CommProtocol SolvesKW
   blockComp NonConstant blockIdx blockOff)
open PNP.KRWMonotoneVsNonMonotoneBarrier (IsMonotone kwMonoRel or2Fn xor2Fn
  witnessX witnessY strongKWCompRel)
open PNP.SemiMonotoneKRWComposition
  (monoLeafSize minMonoLeafSize minMonoDepth mono_spira_balance
   SolvesSemiMonoUniv)
open PNP.UniversalRelationKRWLowerBound
  (parity_leafSize_lb parity_depth_lb)
open PNP.DinurMeirTopDownFormulaDepth (khrapchenkoPotential)
open PNP.MonotoneNCHierarchyCore
  (BoolFamily IsMonotoneFamily InMonotoneNCLevel InMonotoneP InMonotoneNC)
open PNP.AlogtimeAndBFVP
  (InUniformAlogtime bfvpWord cvpWord ProjReduces NC1Reduces)
open PNP.MultiplexorAndKRWToPNotInNC1 (KRWConjecture)
open PNP.FormulaEvalAndNC1Atlas
  (alogtime_seven_tier_complexity_tower vnc1_eq_v1_implies_cvp_reduces_to_bfvp)
open PNP.KRWFormulaDepthHorizonAtlas
  (KRWGMWWHorizonAtlas krw_gmww_monotone_depth_horizon_atlas
   monotone_vs_nonmonotone_composition_dichotomy)
open PNP.BatcherMonotoneThreshold
  (divConqTH inputLeaf leafWeight eval_divConqTHOf_iff size_divConqTHOf_le
   inputLeaf_size_maxVar)

section KornerEntropySection

/-- **Package 1: Korner Hypergraph Entropy & Entropy-Covering Theorems.**
Collects Shannon/KL foundations, packing-polytope vs. mutual-information equivalence,
subadditivity under edge union, exact evaluations on complete / `k`-uniform / bipartite graphs,
and the Hansel, Fredman-Komlos, and Korner hypergraph covering bounds. -/
structure KornerEntropyCoveringPackage : Prop where
  -- Gibbs' inequality for sub-normalized measures.
  kl_nonneg : ∀ {V : Type} [Fintype V] (p q : V → ℝ),
    (∀ v, 0 ≤ p v) → (∀ v, 0 ≤ q v) → (∀ v, 0 < p v → 0 < q v) →
    ∑ v : V, q v ≤ ∑ v : V, p v → 0 ≤ klDiv p q
  -- Log-sum inequality on finite nonnegative families.
  log_sum : ∀ {ι : Type} (s : Finset ι) (p q : ι → ℝ),
    (∀ i ∈ s, 0 ≤ p i) → (∀ i ∈ s, 0 ≤ q i) → (∀ i ∈ s, 0 < p i → 0 < q i) →
    (∑ i ∈ s, p i) * Real.logb 2 ((∑ i ∈ s, p i) / (∑ i ∈ s, q i)) ≤
      ∑ i ∈ s, p i * Real.logb 2 (p i / q i)
  -- Equivalence of `VP(G)` optimization and Korner's mutual-information definition.
  entropy_eq_mutualInfo : ∀ {V : Type} [Fintype V] [DecidableEq V]
    (G : Hypergraph V) (P : FinDist V),
    hypergraphEntropy G P = mutualInfoHypergraphEntropy G P
  -- Subadditivity under binary and finitary hyperedge unions.
  entropy_subadd_union : ∀ {V : Type} [Fintype V] [DecidableEq V]
    (G₁ G₂ : Hypergraph V) (P : FinDist V),
    hypergraphEntropy (G₁.union G₂) P ≤ hypergraphEntropy G₁ P + hypergraphEntropy G₂ P
  entropy_subadd_biUnion : ∀ {V ι : Type} [Fintype V] [DecidableEq V] [DecidableEq ι]
    (s : Finset ι) (G : ι → Hypergraph V) (P : FinDist V),
    hypergraphEntropy (Hypergraph.biUnion s G) P ≤ ∑ i ∈ s, hypergraphEntropy (G i) P
  -- Exact uniform entropy on `K_n` and `K_n^{(k)}`.
  entropy_completeGraph_uniform : ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V],
    hypergraphEntropy (Hypergraph.completeGraph V) (FinDist.uniform V) =
      Real.logb 2 (Fintype.card V)
  entropy_completeKHypergraph_uniform : ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    {k : ℕ} (hk : 2 ≤ k), k ≤ Fintype.card V →
    hypergraphEntropy (Hypergraph.completeKHypergraph V k hk) (FinDist.uniform V) =
      Real.logb 2 ((Fintype.card V : ℝ) / (k - 1 : ℝ))
  -- Exact bipartite entropy formula `P(L ∪ R) * h₂(P(L) / P(L ∪ R))`.
  entropy_bipartite_exact : ∀ {V : Type} [Fintype V] [DecidableEq V]
    (L R : Finset V) (hLR : Disjoint L R) (P : FinDist V),
    hypergraphEntropy (Hypergraph.bipartite L R hLR) P =
      P.weight (L ∪ R) * binaryEntropy (P.weight L / P.weight (L ∪ R))
  -- General `c`-colorable and sharp `k`-partite hypergraph entropy upper bounds.
  entropy_kColorable_le : ∀ {V : Type} [Fintype V] [DecidableEq V]
    {G : Hypergraph V} {S : Finset V} {c : ℕ}, 1 ≤ c → ∀ {C : Fin c → Finset V},
    IsKColorableOn G S C → ∀ P : FinDist V,
    hypergraphEntropy G P ≤ P.weight S * Real.logb 2 (c : ℝ)
  entropy_kPartite_le : ∀ {V : Type} [Fintype V] [DecidableEq V]
    {G : Hypergraph V} {k : ℕ}, 2 ≤ k → ∀ {parts : Fin k → Finset V},
    IsKPartiteOn G parts → ∀ P : FinDist V,
    hypergraphEntropy G P ≤
      P.weight (Finset.univ.biUnion parts) * Real.logb 2 ((k : ℝ) / (k - 1 : ℝ))
  -- Hansel's lemma (unbalanced binary-entropy form and standard linear-weight form).
  hansel_binaryEntropy : ∀ {V : Type} [Fintype V] [DecidableEq V]
    {cover : List (BipartiteCoverPiece V)},
    IsBipartiteCover (Hypergraph.completeGraph V) cover →
    (Fintype.card V : ℝ) * Real.logb 2 (Fintype.card V) ≤
      (cover.map fun p =>
        (p.size : ℝ) * binaryEntropy ((p.left.card : ℝ) / (p.size : ℝ))).sum
  hansel_bipartite : ∀ {V : Type} [Fintype V] [DecidableEq V]
    {cover : List (BipartiteCoverPiece V)},
    IsBipartiteCover (Hypergraph.completeGraph V) cover →
    (Fintype.card V : ℝ) * Real.logb 2 (Fintype.card V) ≤
      ((cover.map BipartiteCoverPiece.size).sum : ℝ)
  -- Bounded-independence bipartite covering bound.
  bipartite_indep : ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Hypergraph V} {α : ℝ}, 1 ≤ α →
    (∀ I : Finset V, IsIndepSet G I → (I.card : ℝ) ≤ α) →
    ∀ {cover : List (BipartiteCoverPiece V)}, IsBipartiteCover G cover →
    (Fintype.card V : ℝ) * Real.logb 2 ((Fintype.card V : ℝ) / α) ≤
      ((cover.map BipartiteCoverPiece.size).sum : ℝ)
  -- Fredman-Komlos / Korner `k`-partite covering bounds (both log₂ and ln forms).
  fredman_komlos : ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    {k : ℕ} (hk : 2 ≤ k), k ≤ Fintype.card V →
    ∀ {cover : List (KPartiteCoverPiece V k)},
    IsKPartiteCover (Hypergraph.completeKHypergraph V k hk) cover →
    (Fintype.card V : ℝ) * Real.logb 2 ((Fintype.card V : ℝ) / (k - 1 : ℝ)) ≤
      ((cover.map KPartiteCoverPiece.size).sum : ℝ) * Real.logb 2 ((k : ℝ) / (k - 1 : ℝ))
  fredman_komlos_ln : ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    {k : ℕ} (hk : 2 ≤ k), k ≤ Fintype.card V →
    ∀ {cover : List (KPartiteCoverPiece V k)},
    IsKPartiteCover (Hypergraph.completeKHypergraph V k hk) cover →
    ((k : ℝ) - 1) * (Fintype.card V : ℝ) *
      Real.log ((Fintype.card V : ℝ) / ((k : ℝ) - 1)) ≤
      ((cover.map KPartiteCoverPiece.size).sum : ℝ)
  -- Korner `c`-colorable hypergraph covering bound.
  korner_colorable : ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    {k c : ℕ} (hk : 2 ≤ k), k ≤ Fintype.card V → 1 ≤ c →
    ∀ {cover : List (KColorableCoverPiece V c)},
    (∀ e ∈ (Hypergraph.completeKHypergraph V k hk).edges,
      ∃ piece ∈ cover, e ∈ piece.graph.edges) →
    (Fintype.card V : ℝ) * Real.logb 2 ((Fintype.card V : ℝ) / (k - 1 : ℝ)) ≤
      ((cover.map KColorableCoverPiece.size).sum : ℝ) * Real.logb 2 (c : ℝ)

/-- Unconditional proof of all Korner hypergraph-entropy and covering components in
`KornerEntropyCoveringPackage`. -/
theorem korner_entropy_covering_package : KornerEntropyCoveringPackage where
  kl_nonneg := klDiv_nonneg
  log_sum := logSum_ineq
  entropy_eq_mutualInfo := hypergraphEntropy_eq_mutualInfoHypergraphEntropy
  entropy_subadd_union := hypergraphEntropy_union_le
  entropy_subadd_biUnion := hypergraphEntropy_biUnion_le
  entropy_completeGraph_uniform := hypergraphEntropy_completeGraph_uniform
  entropy_completeKHypergraph_uniform := hypergraphEntropy_completeKHypergraph_uniform
  entropy_bipartite_exact := hypergraphEntropy_bipartite_eq_binaryEntropy
  entropy_kColorable_le := fun hc _ hC P => hypergraphEntropy_isKColorableOn_le hc hC P
  entropy_kPartite_le := fun hk _ hP P => hypergraphEntropy_isKPartiteOn_le hk hP P
  hansel_binaryEntropy := hansel_lemma_binaryEntropy
  hansel_bipartite := hansel_lemma
  bipartite_indep := bipartiteCover_indepCard_le_bound
  fredman_komlos := fredman_komlos_kPartite_bound
  fredman_komlos_ln := fredman_komlos_kPartite_ln_bound
  korner_colorable := korner_kColorable_cover_bound

end KornerEntropySection

section NewmanWigdersonSection

/-- **Package 2: Newman-Wigderson Formula Size Lower Bounds, Tight `Th^n_2` Constructions, &
Razborov `4n` Submodular Barrier.** -/
structure NewmanWigdersonFormulaComplexityPackage : Prop where
  -- Tight `Θ(n log n)` monotone leaf size & depth for `Th^n_2`, exact at powers of 2.
  th2_monotone_lb : ∀ n : ℕ, (n : ℝ) * Real.logb 2 n ≤ (minMonoLeafSize (thFn n 2) : ℝ)
  th2_monotone_ub : ∀ {n : ℕ}, 2 ≤ n →
    (∀ x : Assignment n, (th2DivConqMonoFormula n).eval x = thFn n 2 x) ∧
    minMonoLeafSize (thFn n 2) ≤ n * Nat.clog 2 n ∧
    (th2DivConqMonoFormula n).depth ≤ 2 * Nat.clog 2 n
  th2_monotone_tight : ∀ {n : ℕ}, 2 ≤ n →
    (n : ℝ) * Real.logb 2 n ≤ (minMonoLeafSize (thFn n 2) : ℝ) ∧
    (minMonoLeafSize (thFn n 2) : ℝ) ≤ ((n * Nat.clog 2 n : ℕ) : ℝ) ∧
    minMonoDepth (thFn n 2) ≤ 2 * Nat.clog 2 n
  th2_pow_two_exact : ∀ {m : ℕ}, 1 ≤ m → minMonoLeafSize (thFn (2 ^ m) 2) = m * 2 ^ m
  -- Uniform `Ω(n log n)` monotone lower bound and dual symmetry across `2 ≤ k ≤ n - 1`.
  thk_monotone_uniform_lb : ∀ {n k : ℕ}, 2 ≤ k → k + 1 ≤ n →
    ((n / 2 + 1 : ℕ) : ℝ) * Real.logb 2 (n / 2 + 1 : ℕ) ≤
      (minMonoLeafSize (thFn n k) : ℝ)
  thk_monotone_dual_eq : ∀ {n k : ℕ}, 1 ≤ k → k ≤ n →
    minMonoLeafSize (thFn n (n + 1 - k)) = minMonoLeafSize (thFn n k)
  -- Unconditional `DeMorganFormula` Khrapchenko bounds (`k * (n - k + 1)`), Majority, log regime.
  thk_deMorgan_khrapchenko : ∀ {n k : ℕ}, 1 ≤ k → k ≤ n →
    k * (n - k + 1) ≤ minDeMorganLeafSize (thFn n k)
  exactk_deMorgan_khrapchenko : ∀ {n k : ℕ}, 1 ≤ k → k ≤ n →
    k * (n - k + 1) ≤ minDeMorganLeafSize (exactFn n k)
  majority_quadratic : ∀ {n : ℕ}, 2 ≤ n →
    (n / 2) * ((n + 1) / 2) ≤ minDeMorganLeafSize (thFn n (n / 2))
  thk_deMorgan_log_regime : ∀ {n k : ℕ}, 2 ≤ n →
    Nat.clog 2 n ≤ k → k + Nat.clog 2 n ≤ n + 1 →
    Nat.clog 2 n * (n + 1 - Nat.clog 2 n) ≤ minDeMorganLeafSize (thFn n k)
  -- Bounded-negation `Th^n_2` bound and generic hypergraph cover-witness bridges.
  deMorgan_bounded_neg_th2 : ∀ {n : ℕ} (φ : DeMorganFormula n),
    (∀ x : Assignment n, φ.eval x = thFn n 2 x) →
    ((n - (deMorganNegVars φ).card : ℕ) : ℝ) *
      Real.logb 2 (n - (deMorganNegVars φ).card : ℕ) ≤ (φ.leafSize : ℝ)
  deMorgan_cover_bridges :
    (∀ {n : ℕ} (φ : DeMorganFormula n) (cover : List (BipartiteCoverPiece (Fin n))),
      IsBipartiteCover (Hypergraph.completeGraph (Fin n)) cover →
      (cover.map BipartiteCoverPiece.size).sum ≤ φ.leafSize →
      (n : ℝ) * Real.logb 2 n ≤ (φ.leafSize : ℝ)) ∧
    (∀ {n k : ℕ} (hk : 2 ≤ k), k ≤ n →
      ∀ (φ : DeMorganFormula n) (cover : List (KPartiteCoverPiece (Fin n) k)),
        IsKPartiteCover (Hypergraph.completeKHypergraph (Fin n) k hk) cover →
        (cover.map KPartiteCoverPiece.size).sum ≤ φ.leafSize →
        ((k : ℝ) - 1) * (n : ℝ) * Real.log ((n : ℝ) / ((k : ℝ) - 1)) ≤ (φ.leafSize : ℝ))
  -- Karchmer-Wigderson protocol leaf/depth corollaries.
  kw_bridges :
    (∀ {n : ℕ}, 0 < n → ∀ π : CommProtocol (Assignment n) (Assignment n) (Fin n),
      π.SolvesRel (fun x y => thFn n 2 x = true ∧ thFn n 2 y = false) kwMonoRel →
      (n : ℝ) * Real.logb 2 n ≤ (π.leafCount : ℝ)) ∧
    (∀ {n k : ℕ}, 1 ≤ k → k ≤ n →
      (∀ π : CommProtocol (Assignment n) (Assignment n) (Fin n),
        SolvesKW π (thFn n k) → k * (n - k + 1) ≤ π.leafCount) ∧
      Nat.clog 2 (k * (n - k + 1)) ≤ minDeMorganDepth (thFn n k))
  -- Razborov's `4n` submodular barrier and unconditional explicit counterexamples.
  razborov_4n_barrier :
    (∀ {n : ℕ} {μ : (Assignment n → Bool) → ℝ}, IsSubmodularMeasure μ →
      ∀ f : Assignment n → Bool, μ f ≤ 4 * (n : ℝ)) ∧
    (∀ {n : ℕ}, 1 ≤ n → ∀ {μ : (Assignment n → Bool) → ℝ},
      (∀ f, 0 ≤ μ f) →
      (∀ f g, μ (fun x => f x || g x) + μ (fun x => f x && g x) ≤ μ f + μ g) →
      (∀ i : Fin n, μ (fun x => x i) ≤ 1 ∧ μ (fun x => !(x i)) ≤ 1) →
      ∀ f : Assignment n → Bool, μ f ≤ 4 * (n : ℝ) + 4)
  barrier_witnesses :
    (let f : Assignment 2 → Bool := fun x => x 0
     let g : Assignment 2 → Bool := fun x => x 1
     (minDeMorganLeafSize f + minDeMorganLeafSize g <
       minDeMorganLeafSize (fun x => f x || g x) + minDeMorganLeafSize (fun x => f x && g x)) ∧
     (minMonoLeafSize f + minMonoLeafSize g <
       minMonoLeafSize (fun x => f x || g x) + minMonoLeafSize (fun x => f x && g x))) ∧
    (∃ f g : Assignment 2 → Bool, khrapchenkoMeasure f + khrapchenkoMeasure g <
      khrapchenkoMeasure (fun x => f x || g x) + khrapchenkoMeasure (fun x => f x && g x)) ∧
    ((4 * (32 : ℝ) < (minMonoLeafSize (thFn 32 2) : ℝ) ∧
      ¬ IsSubmodularMeasure (fun f : Assignment 32 → Bool => (minMonoLeafSize f : ℝ))) ∧
     (4 * (17 : ℝ) < (minDeMorganLeafSize (thFn 17 9) : ℝ) ∧
      4 * (5 : ℝ) < (minDeMorganLeafSize (parityFn 5) : ℝ) ∧
      ¬ IsSubmodularMeasure (fun f : Assignment 17 → Bool => (minDeMorganLeafSize f : ℝ))) ∧
     (4 * (17 : ℝ) < khrapchenkoMeasure (thFn 17 9) ∧
      ¬ IsSubmodularMeasure (@khrapchenkoMeasure 17)))

/-- Unconditional proof of all Newman-Wigderson formula-size, Khrapchenko, KW-protocol, and
Razborov `4n` barrier theorems in `NewmanWigdersonFormulaComplexityPackage`. -/
theorem newman_wigderson_formula_complexity_package :
    NewmanWigdersonFormulaComplexityPackage where
  th2_monotone_lb := minMonoLeafSize_th2_lb
  th2_monotone_ub := fun hn => ⟨eval_th2DivConqMonoFormula _, minMonoLeafSize_th2_ub hn⟩
  th2_monotone_tight := minMonoLeafSize_th2_tight
  th2_pow_two_exact := minMonoLeafSize_th2_pow_two_eq
  thk_monotone_uniform_lb := minMonoLeafSize_thFn_uniform_lb
  thk_monotone_dual_eq := minMonoLeafSize_thFn_dual_eq
  thk_deMorgan_khrapchenko := minDeMorganLeafSize_thFn_khrapchenko
  exactk_deMorgan_khrapchenko := minDeMorganLeafSize_exactFn_khrapchenko
  majority_quadratic := minDeMorganLeafSize_majority_quadratic
  thk_deMorgan_log_regime := minDeMorganLeafSize_thFn_log_regime
  deMorgan_bounded_neg_th2 := deMorgan_boundedNeg_th2_lb
  deMorgan_cover_bridges :=
    ⟨deMorgan_of_bipartiteCover_lb, fun hk hkn φ cover hcov hsz =>
      deMorgan_of_kPartiteCover_lb hk hkn φ cover hcov hsz⟩
  kw_bridges := ⟨kw_mono_th2_leafCount_lb, kw_deMorgan_thFn_khrapchenko_lb⟩
  razborov_4n_barrier :=
    ⟨fun hμ => razborov_submodular_barrier_4n hμ,
     fun hn _ h0 hsub hlit => razborov_submodular_barrier_unnormalized hn h0 hsub hlit⟩
  barrier_witnesses :=
    ⟨formulaSize_not_submodular, khrapchenkoMeasure_not_submodular,
     complexity_measures_break_4n_barrier⟩

end NewmanWigdersonSection

section CrossRepoBridges

/-- Natural embedding of a `Fin n` Boolean assignment `x` into `ℕ → Bool` (padding `false` above
`n`). -/
def padAssignment {n : ℕ} (x : Assignment n) : ℕ → Bool :=
  fun i => if hi : i < n then x ⟨i, hi⟩ else false

private lemma leafWeight_inputLeaf_eq_filter_card {n : ℕ} (x : Assignment n) (off : ℕ) :
    ∀ len : ℕ, leafWeight (inputLeaf n) (padAssignment x) off len =
      (Finset.univ.filter fun i : Fin n => off ≤ i.1 ∧ i.1 < off + len ∧ x i = true).card
  | 0 => by
      have hflt : (Finset.univ.filter fun i : Fin n => off ≤ i.1 ∧ i.1 < off + 0 ∧ x i = true) =
          ∅ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]; omega
      simp only [Nat.add_zero] at hflt
      simp [leafWeight, hflt]
  | len + 1 => by
      have ih := leafWeight_inputLeaf_eq_filter_card x off len
      dsimp only [leafWeight]
      rw [ih]
      let S₀ := Finset.univ.filter fun i : Fin n => off ≤ i.1 ∧ i.1 < off + len ∧ x i = true
      let S₁ := Finset.univ.filter fun i : Fin n =>
        off ≤ i.1 ∧ i.1 < off + (len + 1) ∧ x i = true
      change S₀.card + (if (inputLeaf n (off + len)).eval (padAssignment x) then 1 else 0) =
        S₁.card
      by_cases hlt : off + len < n
      · have hev : (inputLeaf n (off + len)).eval (padAssignment x) = x ⟨off + len, hlt⟩ := by
          simp [inputLeaf, PNP.MonotoneSequentMLK.MonoForm.eval, padAssignment, hlt]
        rw [hev]
        by_cases hx : x ⟨off + len, hlt⟩ = true
        · have hnot : ⟨off + len, hlt⟩ ∉ S₀ := by
            simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and]; omega
          have hins : S₁ = insert ⟨off + len, hlt⟩ S₀ := by
            ext i
            simp only [S₁, S₀, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨h1, h2, hxi⟩
              by_cases heq : i.1 = off + len
              · left; exact Fin.ext heq
              · right; exact ⟨h1, by omega, hxi⟩
            · rintro (rfl | ⟨h1, h2, hxi⟩)
              · exact ⟨Nat.le_add_right _ _, Nat.lt_succ_self _, hx⟩
              · exact ⟨h1, by omega, hxi⟩
          simp only [hx, ↓reduceIte, hins, Finset.card_insert_of_notMem hnot]
        · have hxf : x ⟨off + len, hlt⟩ = false := Bool.eq_false_iff.mpr hx
          have heqS : S₁ = S₀ := by
            ext i
            simp only [S₁, S₀, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨h1, h2, hxi⟩
              refine ⟨h1, ?_, hxi⟩
              by_contra hge
              have hval : i.1 = off + len := by omega
              have hi_eq : i = ⟨off + len, hlt⟩ := Fin.ext hval
              exact hx (hi_eq ▸ hxi)
            · rintro ⟨h1, h2, hxi⟩; exact ⟨h1, by omega, hxi⟩
          simp only [hxf, Bool.false_eq_true, ↓reduceIte, add_zero, heqS]
      · have hev : (inputLeaf n (off + len)).eval (padAssignment x) = false := by
          simp [inputLeaf, PNP.MonotoneSequentMLK.MonoForm.eval, hlt]
        have heqS : S₁ = S₀ := by
          ext i
          simp only [S₁, S₀, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨h1, h2, hxi⟩; refine ⟨h1, ?_, hxi⟩; omega
          · rintro ⟨h1, h2, hxi⟩; exact ⟨h1, by omega, hxi⟩
        simp [hev, heqS]

/-- **Batcher Divide-and-Conquer Threshold Equivalence & Quasi-Polynomial AST Size Bound:**
For every `n h k : ℕ` with `n ≤ 2 ^ h`, `BatcherMonotoneThreshold.divConqTH n h 0 k` evaluates
exactly to `thFn n k x` under `padAssignment x` and has AST size at most `(2 ^ (h + 2)) ^ (h + 1)`.
At `k = 2`, this `n^{O(log n)}` universal threshold construction contrasts directly with
`th2DivConqMonoFormula n` of leaf size `≤ n * Nat.clog 2 n` and depth `≤ 2 * Nat.clog 2 n`. -/
theorem eval_divConqTH_eq_thFn {n h k : ℕ} (hn : n ≤ 2 ^ h) :
    (∀ x : Assignment n,
      (divConqTH n h 0 k).eval (padAssignment x) = thFn n k x) ∧
    (divConqTH n h 0 k).size ≤ (2 ^ (h + 2)) ^ (h + 1) := by
  refine ⟨fun x => ?_, ?_⟩
  · have hev := eval_divConqTHOf_iff (inputLeaf n) (padAssignment x) h 0 k
    have hwt : leafWeight (inputLeaf n) (padAssignment x) 0 (2 ^ h) = hammingWeight x := by
      rw [leafWeight_inputLeaf_eq_filter_card]
      unfold hammingWeight
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_le, Nat.zero_add]
      constructor
      · exact fun h => h.2
      · intro hx; exact ⟨lt_of_lt_of_le i.2 hn, hx⟩
    rw [hwt] at hev
    change (divConqTH n h 0 k).eval (padAssignment x) = decide (k ≤ hammingWeight x)
    cases hLHS : (divConqTH n h 0 k).eval (padAssignment x) with
    | true =>
        have hk : k ≤ hammingWeight x := hev.mp hLHS
        simp [hk]
    | false =>
        have hk : ¬(k ≤ hammingWeight x) := by
          intro hle
          have ht := hev.mpr hle
          rw [ht] at hLHS
          cases hLHS
        simp [hk]
  · exact size_divConqTHOf_le (inputLeaf n) (fun i => (inputLeaf_size_maxVar n i).1) h 0 k

/-- **Package 3: Cross-Repository Bridges Across Sorting Thresholds, Spira Balancing, Monotone
`CLIQUE`, Dinur-Meir Potentials, `ALOGTIME = NC¹`, and `KRW` Composition.** -/
structure FormulaComplexityCrossBridgePackage : Prop where
  -- Direct `divConqTH` (`n^{O(log n)}` for all `k`) vs. `th2DivConqMonoFormula` (`O(n log n)` at `k=2`).
  batcher_vs_th2_divConq :
    (∀ {n h k : ℕ}, n ≤ 2 ^ h →
      (∀ x : Assignment n, (divConqTH n h 0 k).eval (padAssignment x) = thFn n k x) ∧
      (divConqTH n h 0 k).size ≤ (2 ^ (h + 2)) ^ (h + 1)) ∧
    (∀ {n : ℕ}, 2 ≤ n →
      (∀ x : Assignment n, (th2DivConqMonoFormula n).eval x = thFn n 2 x) ∧
      minMonoLeafSize (thFn n 2) ≤ n * Nat.clog 2 n ∧
      (th2DivConqMonoFormula n).depth ≤ 2 * Nat.clog 2 n)
  -- Constructive Spira balancing and Khrapchenko `PARITY_n` leaf/depth bounds.
  spira_and_parity :
    (∀ {n : ℕ} (φ : MonoFormula n),
      ∃ ψ : MonoFormula n, (∀ x, ψ.eval x = φ.eval x) ∧ ψ.depth ≤ 4 * Nat.log2 (monoLeafSize φ) + 5) ∧
    (∀ n : ℕ, n ^ 2 ≤ minDeMorganLeafSize (parityFn n)) ∧
    (∀ {n : ℕ}, 0 < n → 2 * Nat.log2 n ≤ minDeMorganDepth (parityFn n))
  -- Erdős-Rado sunflowers, `CLIQUE` `2^{Ω(n^{1/8})}`, `KW_m` depth, `DAGRes`, `PARITY` barrier.
  monotone_kw_razborov :
    (∀ (α : Type) [DecidableEq α] (ℓ p : ℕ), 1 ≤ p →
      ∀ F : Finset (Finset α), (∀ A ∈ F, A.card ≤ ℓ) →
        ℓ.factorial * (p - 1) ^ ℓ < F.card →
        ∃ S ⊆ F, ∃ core : Finset α, S.card = p ∧ IsSunflower S core) ∧
    (∀ t n : ℕ, 2 ≤ t → 256 * t ^ 8 ≤ n →
      ∀ C : MonotoneCircuit (n * n),
        ComputesClique n (t ^ 2 + 1) C → 2 ^ t ≤ C.size) ∧
    (∀ (n : ℕ) (_ : 0 < n) (f : Assignment n → Bool) (d : ℕ),
      (∃ π : KWProtocol n, π.depth ≤ d ∧ π.SolvesMonoKW f) ↔
      (∃ φ : MonoFormula n, φ.depth ≤ d ∧ ∀ x, φ.eval x = f x)) ∧
    (∀ t n : ℕ, 2 ≤ t → 256 * t ^ 8 ≤ n →
      ∀ π : DAGResProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF,
        2 ^ (t - 1) ≤ π.size) ∧
    (∀ m : ℕ, 2 ≤ m →
      (parityInterpCircuit m).size = 4 * m ∧
      (∀ x, (parityInterpCircuit m).eval x = parityFn m x) ∧
      ∀ C : MonotoneCircuit m,
        2 ^ (m - 2) ≤ (Finset.univ.filter (fun x => C.eval x ≠ parityFn m x)).card)
  -- Negation breaks Razborov-Alon-Boppana monotone approximators across comparable witnesses.
  approximator_negation_break : ∀ {m : ℕ} {g : Assignment m → Bool} {x y : Assignment m},
    (∀ i : Fin m, x i = true → y i = true) → g x = false → g y = true →
    ∀ C : MonotoneCircuit m, C.eval x ≠ !g x ∨ C.eval y ≠ !g y
  -- Uniform seven-tier tower embedding `ALOGTIME = NC¹` and `VNC¹ = V¹` reverse-math transfer.
  alogtime_nc1_bridge :
    ((∀ L, PNP.SecondOrderBoundedArith.InUniformAC0 L →
        PNP.SecondOrderBoundedArith.InUniformTC0 L) ∧
     (PNP.SecondOrderBoundedArith.InUniformTC0 PNP.AC0ParityLowerBound.parityWord ∧
       ¬ PNP.SecondOrderBoundedArith.InUniformAC0 PNP.AC0ParityLowerBound.parityWord) ∧
     (∀ L, PNP.SecondOrderBoundedArith.InUniformTC0 L → InUniformAlogtime L) ∧
     (∀ L, InUniformAlogtime L ↔ PNP.SecondOrderBoundedArith.InUniformNC1 L) ∧
     (∀ L, InUniformAlogtime L → PNP.VLVNLSecondOrder.InL L) ∧
     (∀ L, PNP.VLVNLSecondOrder.InL L → PNP.VLVNLSecondOrder.InNL L) ∧
     (∀ L, PNP.VLVNLSecondOrder.InNL L ↔ PNP.VLVNLSecondOrder.InNL (fun x => !L x)) ∧
     (∀ L, PNP.VLVNLSecondOrder.InNL L → PNP.VLVNLSecondOrder.InNC2 L) ∧
     (∀ L, PNP.VLVNLSecondOrder.InNL L → PNP.VLVNLSecondOrder.InNC2Circuit L) ∧
     (∀ L, PNP.VLVNLSecondOrder.InNC2 L → PNP.SecondOrderBoundedArith.InBM_P L)) ∧
    ((∀ (lenTerm : PNP.ParisWilkieAC0FregeIndependence.NumTerm)
        (φ : PNP.ParisWilkieAC0FregeIndependence.SigmaB0Form),
        Nonempty (PNP.SecondOrderBoundedArith.V1Proof [] [] [.bExStr 1 lenTerm φ]) →
        Nonempty (PNP.SecondOrderBoundedArith.VNC1Proof [] [] [.bExStr 1 lenTerm φ])) →
      (∀ L : PNP.OracleCircuit.Word → Bool, PNP.SecondOrderBoundedArith.InBM_P L →
        InUniformAlogtime L ∧
        PNP.SecondOrderBoundedArith.InUniformNC1 L ∧
        PNP.SecondOrderBoundedArith.InNC1 L) ∧
      ProjReduces cvpWord bfvpWord ∧
      NC1Reduces cvpWord bfvpWord)
  -- Full `KRW` / `GMWW` / Dinur-Meir monotone vs. non-monotone formula-depth horizon atlas.
  krw_horizon : KRWGMWWHorizonAtlas

/-- Unconditional proof of all cross-repository bridges in `FormulaComplexityCrossBridgePackage`. -/
theorem formula_complexity_cross_bridge_package : FormulaComplexityCrossBridgePackage where
  batcher_vs_th2_divConq :=
    ⟨fun hn => eval_divConqTH_eq_thFn hn,
     fun hn => ⟨eval_th2DivConqMonoFormula _, minMonoLeafSize_th2_ub hn⟩⟩
  spira_and_parity := ⟨mono_spira_balance, parity_leafSize_lb, parity_depth_lb⟩
  monotone_kw_razborov := monotone_kw_razborov_barrier_synthesis
  approximator_negation_break := fun hxy hgx hgy C =>
    approximator_cannot_close_under_negation hxy hgx hgy C
  alogtime_nc1_bridge :=
    ⟨alogtime_seven_tier_complexity_tower, vnc1_eq_v1_implies_cvp_reduces_to_bfvp⟩
  krw_horizon := krw_gmww_monotone_depth_horizon_atlas

end CrossRepoBridges

section GrandAtlas

/-- **Grand Hypergraph-Entropy & Formula-Complexity Atlas (`KornerNewmanWigdersonAtlas`):**
Unifies all three verified pillars into a single self-contained certificate:
1. Korner hypergraph entropy, mutual-information equivalence, and hypergraph covering bounds
   (Hansel, Fredman-Komlos, Korner);
2. Newman-Wigderson monotone `Θ(n log n)` `Th^n_2` tightness, uniform `Ω(n log n)` `Th^n_k`,
   unconditional Khrapchenko `DeMorganFormula` bounds, bounded-negation `Th^n_2`, KW protocol
   bridges, and Razborov's `4n` submodular barrier with explicit separation witnesses;
3. Cross-repository bridges connecting Batcher `divConqTH`, Spira balancing, `PARITY`, `CLIQUE`,
   `BFVP ∈ ALOGTIME = NC¹`, Dinur-Meir top-down potentials, and the `KRW` / `GMWW` composition
   horizon. -/
structure KornerNewmanWigdersonAtlas : Prop where
  -- Pillar 1: Korner hypergraph entropy and covering lemmas.
  korner_covering : KornerEntropyCoveringPackage
  -- Pillar 2: Newman-Wigderson formula lower bounds, tightness, and Razborov `4n` barrier.
  newman_wigderson : NewmanWigdersonFormulaComplexityPackage
  -- Pillar 3: Cross-repository bridges to Batcher, Spira, `CLIQUE`, `ALOGTIME = NC¹`, & `KRW`.
  cross_bridges : FormulaComplexityCrossBridgePackage

/-- **Grand Synthesis Theorem (`hypergraph_entropy_newman_wigderson_grand_atlas`):**
All three pillars of `KornerNewmanWigdersonAtlas` hold unconditionally. -/
theorem hypergraph_entropy_newman_wigderson_grand_atlas : KornerNewmanWigdersonAtlas where
  korner_covering := korner_entropy_covering_package
  newman_wigderson := newman_wigderson_formula_complexity_package
  cross_bridges := formula_complexity_cross_bridge_package

/-- **Headline Honest Dichotomy (`newman_wigderson_honest_dichotomy_summary`):**
Packages the sharpest verified separations side by side:
1. Exact `Θ(n log n)` monotone complexity of `Th^n_2` (`minMonoLeafSize (thFn (2 ^ m) 2) = m * 2^m`)
   plus uniform `Ω(n log n)` monotone lower bounds across `2 ≤ k ≤ n - 1`;
2. `Batcher` universal `divConqTH` (`n^{O(log n)}`) vs. `O(n log n)` `th2DivConqMonoFormula`;
3. Unconditional `DeMorganFormula` Khrapchenko bounds (`Ω(n²)` Majority, `Ω(n log n)` logarithmic
   thresholds, plus bounded-negation `Th^n_2` and hypergraph-cover bridges) without falsely
   claiming fixed-`k = 2` unconditional De Morgan `Ω(n log n)`;
4. Razborov's `4n` submodular barrier alongside explicit `> 4n` non-submodular witnesses
   (`Th^{32}_2`, `Th^{17}_9`, `PARITY_5`);
5. The full `KRW` / `GMWW` / Dinur-Meir monotone vs. non-monotone composition dichotomy. -/
theorem newman_wigderson_honest_dichotomy_summary :
    (∀ {n : ℕ}, 2 ≤ n →
      (n : ℝ) * Real.logb 2 n ≤ (minMonoLeafSize (thFn n 2) : ℝ) ∧
      (minMonoLeafSize (thFn n 2) : ℝ) ≤ ((n * Nat.clog 2 n : ℕ) : ℝ) ∧
      minMonoDepth (thFn n 2) ≤ 2 * Nat.clog 2 n) ∧
    (∀ {m : ℕ}, 1 ≤ m → minMonoLeafSize (thFn (2 ^ m) 2) = m * 2 ^ m) ∧
    (∀ {n k : ℕ}, 2 ≤ k → k + 1 ≤ n →
      ((n / 2 + 1 : ℕ) : ℝ) * Real.logb 2 (n / 2 + 1 : ℕ) ≤
        (minMonoLeafSize (thFn n k) : ℝ)) ∧
    (∀ {n h k : ℕ}, n ≤ 2 ^ h →
      (∀ x : Assignment n, (divConqTH n h 0 k).eval (padAssignment x) = thFn n k x) ∧
      (divConqTH n h 0 k).size ≤ (2 ^ (h + 2)) ^ (h + 1)) ∧
    (∀ {n k : ℕ}, 1 ≤ k → k ≤ n →
      k * (n - k + 1) ≤ minDeMorganLeafSize (thFn n k) ∧
      k * (n - k + 1) ≤ minDeMorganLeafSize (exactFn n k)) ∧
    (∀ {n : ℕ} (φ : DeMorganFormula n),
      (∀ x : Assignment n, φ.eval x = thFn n 2 x) →
      ((n - (deMorganNegVars φ).card : ℕ) : ℝ) *
        Real.logb 2 (n - (deMorganNegVars φ).card : ℕ) ≤ (φ.leafSize : ℝ)) ∧
    (∀ {n : ℕ} {μ : (Assignment n → Bool) → ℝ}, IsSubmodularMeasure μ →
      ∀ f : Assignment n → Bool, μ f ≤ 4 * (n : ℝ)) ∧
    ((4 * (32 : ℝ) < (minMonoLeafSize (thFn 32 2) : ℝ) ∧
      ¬ IsSubmodularMeasure (fun f : Assignment 32 → Bool => (minMonoLeafSize f : ℝ))) ∧
     (4 * (17 : ℝ) < (minDeMorganLeafSize (thFn 17 9) : ℝ) ∧
      4 * (5 : ℝ) < (minDeMorganLeafSize (parityFn 5) : ℝ) ∧
      ¬ IsSubmodularMeasure (fun f : Assignment 17 → Bool => (minDeMorganLeafSize f : ℝ))) ∧
     (4 * (17 : ℝ) < khrapchenkoMeasure (thFn 17 9) ∧
      ¬ IsSubmodularMeasure (@khrapchenkoMeasure 17))) ∧
    ((∀ i : ℕ, 1 ≤ i →
      ∃ F : BoolFamily, IsMonotoneFamily F ∧
        InMonotoneNCLevel (i + 1) F ∧ ¬ InMonotoneNCLevel i F) ∧
     (∃ F : BoolFamily, IsMonotoneFamily F ∧ InMonotoneP F ∧ ¬ InMonotoneNC F) ∧
     (∀ {m k : ℕ}, 0 < m → 0 < k → ∀ (f : Assignment m → Bool), IsMonotone f → NonConstant f →
       ∀ (p : CommProtocol ((Fin m → Assignment k) × Assignment m)
         ((Fin m → Assignment k) × Assignment m) (Option (Fin m × Fin k))),
       SolvesSemiMonoUniv f k p →
       minMonoDepth f + 4 * k ≤
         4 * p.depth + 4 * ((8 * (m / k) + 8) * (Nat.clog 2 m + 3)) + 5) ∧
     (∀ {m k : ℕ}, 0 < m → 0 < k → ∀ (f : Assignment m → Bool) (g : Assignment k → Bool)
       (A_f B_f : Finset (Assignment m)) (G₁ G₀ : Finset (Assignment k)),
       (∀ a ∈ A_f, f a = true) → (∀ b ∈ B_f, f b = false) →
       (∀ u ∈ G₁, g u = true) → (∀ v ∈ G₀, g v = false) →
       khrapchenkoPotential A_f B_f * khrapchenkoPotential G₁ G₀ ≤
         (minDeMorganLeafSize (blockComp f g) : ℚ)) ∧
     (8 ≤ minDeMorganLeafSize (blockComp or2Fn xor2Fn) ∧
       3 ≤ minDeMorganDepth (blockComp or2Fn xor2Fn)) ∧
     (∃ (π : CommProtocol (Assignment (2 * 2)) (Assignment (2 * 2)) (Fin (2 * 2))),
       SolvesKW π (blockComp or2Fn xor2Fn) ∧
       blockComp or2Fn xor2Fn witnessX = true ∧
       blockComp or2Fn xor2Fn witnessY = false ∧
       let e := π.run witnessX witnessY
       let ans := (blockIdx (by decide : 0 < 2) e, blockOff (by decide : 0 < 2) e)
       witnessX e ≠ witnessY e ∧ ¬ strongKWCompRel xor2Fn witnessX witnessY ans) ∧
     (KRWConjecture → ∃ L : PNP.ConstructiveKarpLipton.Word → Bool,
       PNP.SecondOrderBoundedArith.InBM_P L ∧ ¬ PNP.SecondOrderBoundedArith.InNC1 L)) := by
  have ha := hypergraph_entropy_newman_wigderson_grand_atlas
  exact ⟨ha.newman_wigderson.th2_monotone_tight,
    ha.newman_wigderson.th2_pow_two_exact,
    ha.newman_wigderson.thk_monotone_uniform_lb,
    fun hn => ha.cross_bridges.batcher_vs_th2_divConq.1 hn,
    fun hk1 hkn =>
      ⟨ha.newman_wigderson.thk_deMorgan_khrapchenko hk1 hkn,
       ha.newman_wigderson.exactk_deMorgan_khrapchenko hk1 hkn⟩,
    ha.newman_wigderson.deMorgan_bounded_neg_th2,
    ha.newman_wigderson.razborov_4n_barrier.1,
    ha.newman_wigderson.barrier_witnesses.2.2,
    monotone_vs_nonmonotone_composition_dichotomy⟩

end GrandAtlas

end HypergraphEntropyFormulaAtlas

end PNP
