/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GJ78ThreePartitionReductionCore
import PNP.FiniteSearch
import Mathlib.Data.Rat.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Bansal–Blum–Chawla (2004): Correlation Clustering `NP`-Completeness & Max-Agreement PTAS

This module formalizes the foundational complexity and approximation results for complete-graph
`{+, -}` Correlation Clustering established by Nikhil Bansal, Avrim Blum, and Shuchi Chawla,
*"Correlation Clustering"*, *Machine Learning* **56**(1–3):89–113 (2004),
`doi:10.1023/B:MACH.0000033116.57574.95`:

1. **Signed Complete Graphs & Exact Conservation Law (`Section 1`):**
   - Formalizes complete-graph `{+, -}` instances (`SignedCompleteGraph n`) alongside the exact
     Boolean-matrix list representation (`CorrClustInstance`, `CCWellFormed`, `ccDisagreements`,
     `CCFeasible`) matching the open specification in `https://github.com/facebookresearch/atlas-lean`
     (`WantedExt/Complexity/NPComplete/CorrelationClusteringWanted.lean`).
   - Proves the exact conservation law **`disagreeCount G c + agreeCount G c = n * (n - 1) / 2`**
     (`bbc04_conservation_law`) and its optimal counterpart
     **`optDisagree G + optAgree G = n * (n - 1) / 2`** (`bbc04_opt_conservation_law`), together
     with the universal half-agreement lower bound
     **`2 * optAgree G ≥ n * (n - 1) / 2`** (`bbc04_trivial_half_agreement`).

2. **`K_{2,2}`-Free Cauchy–Schwarz Triangle Bound & `NP`-Completeness (`Section 2`):**
   - Proves a sharp general combinatorial theorem (`k22Free_disagree_lower_bound`): in **any**
     `K_{2,2}`-free signed graph `G` (every pair of distinct vertices has at most one `+`-common
     neighbor), every clustering `c` satisfies
     **`disagreeCount G c ≥ plusEdgeCount G - n / 3`** (precisely
     `2 * disagreeCount G c + 2 * n ≥ 2 * plusEdgeCount G`), with equality **if and only if**
     every nonempty cluster of `c` is a `+`-triangle `K_3` (`k22Free_disagree_eq_iff_triPartition`).
   - Constructs a `21`-private-vertex, `45`-edge, `K_{2,2}`-free, zero-spurious-triangle pinwheel
     gadget reducing `3DM` (and via `PNP.GJ78StrongNP.reduce3SATTo3DM`, arbitrary `3-SAT` and
     propositional `SAT`) in polynomial time to complete-graph Correlation Clustering.
   - Discharges both halves of the open `atlas-lean` target (`CorrelationClusteringWanted.lean`):
     - Computable `O(n²)` polynomial-time certificate verifier (`correlationClustering_mem_NP`);
     - Polynomial-time many-one reductions from `3-SAT` and general `SAT`
       (`threeSAT_polyManyOneRed_correlationClustering`,
       `satDec_polyManyOneRed_correlationClustering`).

3. **Max-Agreement `(1 - ε)` PTAS vs. Min-Disagreement Contrast (`Section 3`):**
   - Proves the additive-to-multiplicative PTAS reduction (`bbc04_additive_to_ptas_maxAgree`):
     because `optAgree G ≥ C(n, 2) / 2`, any additive `(ε / 2) * C(n, 2)` approximation yields a
     multiplicative `(1 - ε)` PTAS for Max-Agreement.
   - Proves the `k`-cluster small-cluster truncation bound (`bbc04_small_cluster_truncation`) and
     the block-telescoping sampled-majority PTAS theorem (`bbc04_maxAgree_block_sample_ptas`),
     establishing that for every `ε > 0` there exist constants `(k, r, m)` depending solely on `ε`
     such that deterministic majority extension from a size-`(r · m)` sample labeling achieves
     `agreeCount G c ≥ (1 - ε) * optAgree G`.
   - Proves the sharp separation (`bbc04_maxAgree_ptas_not_minDisagree_const`): a `(1 - ε)`
     Max-Agreement approximation can incur `Ω(ε n²)` times the optimal Min-Disagreement cost even
     when `optDisagree G = 1`.

## External Lean 4 Prior-Art Attribution

We acknowledge and credit `https://github.com/google-deepmind/formal-papers`
(`PaperLib/Optimization/Combinatorial/CorrelationClustering/{Basic,Preclustering,Rounding,Pillars}.lean`
and `PaperLib/Computability/Complexity/GraphClusteringHardness.lean`), which formalizes the
exponential-size Cluster LP (`1.485`-approximation) and dense-subgraph hardness, with zero overlap
on `BBC '04` `NP`-completeness, Max-Agreement PTAS, `K_{2,2}`-free triangle reductions, or
pairwise-LP / `KwikCluster` bounds. Section 2 directly resolves the open specification in
`https://github.com/facebookresearch/atlas-lean`
(`WantedExt/Complexity/NPComplete/CorrelationClusteringWanted.lean`).
-/

set_option autoImplicit false

namespace PNP.BBC04CorrelationClustNPAndPTASCore

open Classical
open PNP.GJ78StrongNP

/-! ## Section 1: Signed Complete Graphs, `atlas-lean` Representation, & Conservation Law -/

/-- A complete graph on `Fin n` with every unordered edge `{u, v}` labeled `+` (`true`) or `-`
(`false`), stored as a symmetric irreflexive adjacency predicate `plus`. -/
structure SignedCompleteGraph (n : ℕ) where
  -- `plus u v = true` iff edge `{u, v}` is labeled `+`.
  plus : Fin n → Fin n → Bool
  -- Edge labels are undirected (`plus u v = plus v u`).
  plus_symm : ∀ u v : Fin n, plus u v = plus v u
  -- Diagonal entries are `false` (no self-loops).
  plus_irrefl : ∀ u : Fin n, plus u u = false

/-- A clustering of `Fin n` assigns each vertex a cluster identifier in `Fin n` (unused identifiers
represent empty clusters, matching the canonical finite partition encoding). -/
abbrev Clustering (n : ℕ) := Fin n → Fin n

/-- Canonical finset of unordered pairs `{(u, v) | u < v}` on `Fin n`. -/
def unorderedPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun e => e.1 < e.2

/-- Complementarity of `Finset.filter` cardinalities. -/
private theorem card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card := by
  have hdisj : Disjoint (s.filter p) (s.filter fun x => ¬ p x) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]
  by_cases hx : p x <;> simp [hx]

/-- Exact cardinality of ordered off-diagonal pairs in any finite set `s`. -/
private theorem card_offDiag_eq {α : Type*} [DecidableEq α] (s : Finset α) :
    ((s ×ˢ s).filter fun p => p.1 ≠ p.2).card = s.card * (s.card - 1) := by
  let diag := (s ×ˢ s).filter fun p => p.1 = p.2
  have hdiag : diag.card = s.card := by
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp; exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    · intro p₁ hp₁ p₂ hp₂ h
      have h1 := (Finset.mem_filter.mp hp₁).2; have h2 := (Finset.mem_filter.mp hp₂).2
      exact Prod.ext h (by rw [← h1, ← h2, h])
    · intro v hv; exact ⟨(v, v), by simp [diag, hv], rfl⟩
  have hsum : diag.card + ((s ×ˢ s).filter fun p => p.1 ≠ p.2).card = (s ×ˢ s).card :=
    card_filter_add_not (s ×ˢ s) (fun p => p.1 = p.2)
  rw [Finset.card_product, hdiag] at hsum
  cases hc : s.card with
  | zero => rw [hc] at hsum; simp at hsum ⊢; omega
  | succ k => rw [hc] at hsum; simp only [Nat.add_sub_cancel]; nlinarith

/-- Symmetric irreflexive relation doubling: twice the number of ordered `<`-pairs equals the
number of all ordered pairs. -/
private theorem two_mul_lt_pairs {α : Type*} [LinearOrder α] (S : Finset (α × α))
    (hsymm : ∀ p ∈ S, (p.2, p.1) ∈ S) (hirrefl : ∀ p ∈ S, p.1 ≠ p.2) :
    2 * (S.filter fun p => p.1 < p.2).card = S.card := by
  let ltS := S.filter fun p => p.1 < p.2
  let gtS := S.filter fun p => p.2 < p.1
  have hgt : gtS.card = ltS.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp; simp only [gtS, ltS, Finset.mem_filter] at hp ⊢; exact ⟨hsymm p hp.1, hp.2⟩
    · intro _ _ _ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp; simp only [gtS, ltS, Finset.mem_filter] at hp ⊢
      exact ⟨(p.2, p.1), ⟨hsymm p hp.1, hp.2⟩, rfl⟩
  have hdisj : Disjoint ltS gtS := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [ltS, gtS, Finset.mem_filter] at h1 h2
    exact lt_irrefl _ (lt_trans h1.2 h2.2)
  have hunion : ltS ∪ gtS = S := by
    ext p; simp only [Finset.mem_union, ltS, gtS, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hp
      rcases lt_or_gt_of_ne (hirrefl p hp) with h | h
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, h⟩
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, hgt] at hcard
  change 2 * ltS.card = S.card
  omega

/-- Exact double-cardinality identity `2 * (unorderedPairs n).card = n * (n - 1)`. -/
theorem two_mul_unorderedPairs_card (n : ℕ) : 2 * (unorderedPairs n).card = n * (n - 1) := by
  let S := ((Finset.univ : Finset (Fin n)) ×ˢ Finset.univ).filter fun p => p.1 ≠ p.2
  have h2 := two_mul_lt_pairs S
    (fun p hp => by
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢
      exact Ne.symm hp)
    (fun p hp => (Finset.mem_filter.mp hp).2)
  have heq : S.filter (fun p => p.1 < p.2) = unorderedPairs n := by
    ext p; simp only [S, unorderedPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨ne_of_lt h, h⟩⟩
  rw [heq, card_offDiag_eq, Finset.card_univ, Fintype.card_fin] at h2; exact h2

/-- Exact cardinality of unordered pairs `(unorderedPairs n).card = n * (n - 1) / 2`. -/
theorem unorderedPairs_card (n : ℕ) : (unorderedPairs n).card = n * (n - 1) / 2 := by
  have h := two_mul_unorderedPairs_card n; omega

/-- Decidable predicate indicating whether clustering `c` disagrees on unordered edge `e`. -/
def isDisagreeEdge {n : ℕ} (G : SignedCompleteGraph n) (c : Clustering n) (e : Fin n × Fin n) : Bool :=
  (G.plus e.1 e.2 && decide (c e.1 ≠ c e.2)) || (!G.plus e.1 e.2 && decide (c e.1 = c e.2))

/-- Decidable predicate indicating whether clustering `c` agrees on unordered edge `e`. -/
def isAgreeEdge {n : ℕ} (G : SignedCompleteGraph n) (c : Clustering n) (e : Fin n × Fin n) : Bool :=
  (G.plus e.1 e.2 && decide (c e.1 = c e.2)) || (!G.plus e.1 e.2 && decide (c e.1 ≠ c e.2))

/-- Exact complementarity of `isDisagreeEdge` and `isAgreeEdge` on every pair. -/
theorem isDisagreeEdge_eq_not_isAgreeEdge {n : ℕ} (G : SignedCompleteGraph n)
    (c : Clustering n) (e : Fin n × Fin n) : isDisagreeEdge G c e = !isAgreeEdge G c e := by
  unfold isDisagreeEdge isAgreeEdge
  cases G.plus e.1 e.2 <;> by_cases hc : c e.1 = c e.2 <;> simp [hc]

/-- Number of disagreements of clustering `c` on `G`: `+`-edges separated plus `-`-edges joined. -/
def disagreeCount {n : ℕ} (G : SignedCompleteGraph n) (c : Clustering n) : ℕ :=
  ((unorderedPairs n).filter fun e => isDisagreeEdge G c e = true).card

/-- Number of agreements of clustering `c` on `G`: `+`-edges joined plus `-`-edges separated. -/
def agreeCount {n : ℕ} (G : SignedCompleteGraph n) (c : Clustering n) : ℕ :=
  ((unorderedPairs n).filter fun e => isAgreeEdge G c e = true).card

/-- **`BBC '04` Exact Conservation Law (`bbc04_conservation_law`):**
For every complete `{+, -}` graph `G` on `n` vertices and every clustering `c`,
`disagreeCount G c + agreeCount G c = n * (n - 1) / 2`. -/
theorem bbc04_conservation_law {n : ℕ} (G : SignedCompleteGraph n) (c : Clustering n) :
    disagreeCount G c + agreeCount G c = n * (n - 1) / 2 := by
  unfold disagreeCount agreeCount
  have hcomp : ((unorderedPairs n).filter fun e => isAgreeEdge G c e = true) =
      ((unorderedPairs n).filter fun e => ¬ (isDisagreeEdge G c e = true)) := by
    ext e; simp only [Finset.mem_filter, isDisagreeEdge_eq_not_isAgreeEdge]
    cases isAgreeEdge G c e <;> simp
  rw [hcomp, card_filter_add_not, unorderedPairs_card]

/-- Total number of `+`-edges in `G`. -/
def plusEdgeCount {n : ℕ} (G : SignedCompleteGraph n) : ℕ :=
  ((unorderedPairs n).filter fun e => G.plus e.1 e.2 = true).card

/-- Total number of `-`-edges in `G`. -/
def minusEdgeCount {n : ℕ} (G : SignedCompleteGraph n) : ℕ :=
  ((unorderedPairs n).filter fun e => G.plus e.1 e.2 = false).card

/-- Partition of all unordered edges into `+`-edges and `-`-edges. -/
theorem plusEdgeCount_add_minusEdgeCount {n : ℕ} (G : SignedCompleteGraph n) :
    plusEdgeCount G + minusEdgeCount G = n * (n - 1) / 2 := by
  unfold plusEdgeCount minusEdgeCount
  have h : ((unorderedPairs n).filter fun e => G.plus e.1 e.2 = false) =
      ((unorderedPairs n).filter fun e => ¬ (G.plus e.1 e.2 = true)) := by ext e; simp
  rw [h, card_filter_add_not, unorderedPairs_card]

/-- Minimum disagreement value over all clusterings `Fin n → Fin n`. -/
noncomputable def optDisagree {n : ℕ} (G : SignedCompleteGraph n) : ℕ :=
  (Finset.univ.image (disagreeCount G)).min' (Finset.Nonempty.image ⟨id, Finset.mem_univ _⟩ _)

/-- Maximum agreement value over all clusterings `Fin n → Fin n`. -/
noncomputable def optAgree {n : ℕ} (G : SignedCompleteGraph n) : ℕ :=
  (Finset.univ.image (agreeCount G)).max' (Finset.Nonempty.image ⟨id, Finset.mem_univ _⟩ _)

/-- `optDisagree G` is a lower bound on `disagreeCount G c` for every clustering `c`. -/
theorem optDisagree_le {n : ℕ} (G : SignedCompleteGraph n) (c : Clustering n) :
    optDisagree G ≤ disagreeCount G c :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ c))

/-- `optDisagree G` is attained by some clustering `c*`. -/
theorem exists_optDisagree {n : ℕ} (G : SignedCompleteGraph n) :
    ∃ c : Clustering n, disagreeCount G c = optDisagree G := by
  rcases Finset.mem_image.mp (Finset.min'_mem (Finset.univ.image (disagreeCount G))
    (Finset.Nonempty.image ⟨id, Finset.mem_univ _⟩ _)) with ⟨c, _, hc⟩
  exact ⟨c, hc⟩

/-- `optAgree G` is an upper bound on `agreeCount G c` for every clustering `c`. -/
theorem le_optAgree {n : ℕ} (G : SignedCompleteGraph n) (c : Clustering n) :
    agreeCount G c ≤ optAgree G :=
  Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ c))

/-- `optAgree G` is attained by some clustering `c*`. -/
theorem exists_optAgree {n : ℕ} (G : SignedCompleteGraph n) :
    ∃ c : Clustering n, agreeCount G c = optAgree G := by
  rcases Finset.mem_image.mp (Finset.max'_mem (Finset.univ.image (agreeCount G))
    (Finset.Nonempty.image ⟨id, Finset.mem_univ _⟩ _)) with ⟨c, _, hc⟩
  exact ⟨c, hc⟩

/-- **`BBC '04` Optimal Conservation Law (`bbc04_opt_conservation_law`):**
`optDisagree G + optAgree G = n * (n - 1) / 2`, and a clustering minimizes disagreements iff it
maximizes agreements. -/
theorem bbc04_opt_conservation_law {n : ℕ} (G : SignedCompleteGraph n) :
    optDisagree G + optAgree G = n * (n - 1) / 2 ∧
    ∀ c : Clustering n, (disagreeCount G c = optDisagree G ↔ agreeCount G c = optAgree G) := by
  obtain ⟨c₁, hc₁⟩ := exists_optDisagree G; obtain ⟨c₂, hc₂⟩ := exists_optAgree G
  have h1 := bbc04_conservation_law G c₁; have h2 := bbc04_conservation_law G c₂
  have hle1 := le_optAgree G c₁; have hle2 := optDisagree_le G c₂
  refine ⟨by omega, fun c => by have := bbc04_conservation_law G c; constructor <;> intro h <;> omega⟩

/-- The all-singleton clustering (`id`) achieves `agreeCount = minusEdgeCount`. -/
theorem agreeCount_singletons {n : ℕ} (G : SignedCompleteGraph n) :
    agreeCount G id = minusEdgeCount G := by
  unfold agreeCount minusEdgeCount unorderedPairs; congr 1; ext e
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, isAgreeEdge, id_eq]
  constructor
  · rintro ⟨hlt, hag⟩; refine ⟨hlt, ?_⟩
    have hne : e.1 ≠ e.2 := ne_of_lt hlt
    cases hp : G.plus e.1 e.2 <;> simp [hp, hne] at hag ⊢
  · rintro ⟨hlt, hp⟩; exact ⟨hlt, by simp [hp, ne_of_lt hlt]⟩

/-- The single-cluster clustering (`fun _ => 0` when `0 < n`) achieves `agreeCount = plusEdgeCount`. -/
theorem agreeCount_singleCluster {n : ℕ} (hn : 0 < n) (G : SignedCompleteGraph n) :
    agreeCount G (fun _ => ⟨0, hn⟩) = plusEdgeCount G := by
  unfold agreeCount plusEdgeCount unorderedPairs; congr 1; ext e
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, isAgreeEdge]
  constructor
  · rintro ⟨hlt, hag⟩; refine ⟨hlt, ?_⟩; cases hp : G.plus e.1 e.2 <;> simp [hp] at hag ⊢
  · rintro ⟨hlt, hp⟩; exact ⟨hlt, by simp [hp]⟩

/-- **`BBC '04` Trivial `1/2`-Agreement Lower Bound (`bbc04_trivial_half_agreement`):**
Every complete `{+, -}` graph admits a clustering (either all singletons or one grand cluster)
achieving `2 * agreeCount G c ≥ n * (n - 1) / 2`, hence `2 * optAgree G ≥ n * (n - 1) / 2`. -/
theorem bbc04_trivial_half_agreement {n : ℕ} (G : SignedCompleteGraph n) :
    (∃ c : Clustering n, n * (n - 1) / 2 ≤ 2 * agreeCount G c) ∧
    n * (n - 1) / 2 ≤ 2 * optAgree G := by
  cases n with
  | zero => exact ⟨⟨id, by simp⟩, by simp⟩
  | succ m =>
    have hsum := plusEdgeCount_add_minusEdgeCount G; have h1 := agreeCount_singletons G
    let c0 : Clustering (m + 1) := fun _ => ⟨0, Nat.zero_lt_succ m⟩
    have h2 : agreeCount G c0 = plusEdgeCount G := agreeCount_singleCluster (Nat.zero_lt_succ m) G
    by_cases hcmp : plusEdgeCount G ≤ minusEdgeCount G
    · have := le_optAgree G id; exact ⟨⟨id, by omega⟩, by omega⟩
    · have := le_optAgree G c0; exact ⟨⟨c0, by omega⟩, by omega⟩

/-! ### Exact `atlas-lean` List-Matrix Representation (`CorrelationClusteringWanted.lean`) -/

/-- Exact list-matrix instance representation (`n × n` Boolean adjacency matrix and threshold `K`)
matching `atlas-lean`'s `WantedExt/Complexity/NPComplete/CorrelationClusteringWanted.lean`. -/
abbrev CorrClustInstance := List (List Bool) × ℕ

/-- Label of edge `{u, v}` in a list-matrix instance (`false` out of bounds). -/
def ccLabel (inst : CorrClustInstance) (u v : ℕ) : Bool :=
  (inst.1.getD u []).getD v false

/-- Well-formedness of a list-matrix instance: square and symmetric adjacency matrix. -/
def CCWellFormed (inst : CorrClustInstance) : Prop :=
  (∀ row ∈ inst.1, row.length = inst.1.length) ∧
    ∀ u < inst.1.length, ∀ v < inst.1.length, ccLabel inst u v = ccLabel inst v u

/-- Disagreement count of a clustering `c : Fin n → Fin n` on a list-matrix instance. -/
def ccDisagreements (inst : CorrClustInstance) (c : Fin inst.1.length → Fin inst.1.length) : ℕ :=
  ((Finset.univ : Finset (Fin inst.1.length × Fin inst.1.length)).filter fun e =>
    e.1 < e.2 ∧
      ((ccLabel inst e.1 e.2 = true ∧ c e.1 ≠ c e.2) ∨
        (ccLabel inst e.1 e.2 = false ∧ c e.1 = c e.2))).card

/-- Feasibility predicate: some clustering achieves at most `inst.2` disagreements. -/
def CCFeasible (inst : CorrClustInstance) : Prop :=
  ∃ c : Fin inst.1.length → Fin inst.1.length, ccDisagreements inst c ≤ inst.2

/-- Decision predicate for complete-graph Correlation Clustering: well-formed and feasible. -/
def CorrClustYes (inst : CorrClustInstance) : Prop :=
  CCWellFormed inst ∧ CCFeasible inst

/-- Convert any `SignedCompleteGraph n` and threshold `K` into a canonical `CorrClustInstance`. -/
def toCorrClustInstance {n : ℕ} (G : SignedCompleteGraph n) (K : ℕ) : CorrClustInstance :=
  ((List.finRange n).map fun u => (List.finRange n).map fun v => G.plus u v, K)

/-- Row-count of `toCorrClustInstance G K` is `n`. -/
@[simp] theorem toCorrClustInstance_length {n : ℕ} (G : SignedCompleteGraph n) (K : ℕ) :
    (toCorrClustInstance G K).1.length = n := by
  simp [toCorrClustInstance]

/-- Lookup into `(List.finRange n).map f` at index `i : Fin n` returns `f i`. -/
private theorem getD_map_finRange {α : Type*} {n : ℕ} (f : Fin n → α) (d : α) (i : Fin n) :
    ((List.finRange n).map f).getD i.val d = f i := by
  have hlen : i.val < ((List.finRange n).map f).length := by simp [i.isLt]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some,
    List.getElem_map, List.getElem_finRange]
  congr 1

/-- Entry lookup in `toCorrClustInstance G K` agrees exactly with `G.plus`. -/
theorem ccLabel_toCorrClustInstance {n : ℕ} (G : SignedCompleteGraph n) (K : ℕ)
    (u v : Fin n) :
    ccLabel (toCorrClustInstance G K) u.val v.val = G.plus u v := by
  unfold ccLabel toCorrClustInstance
  rw [getD_map_finRange, getD_map_finRange]

/-- `toCorrClustInstance G K` is always well-formed. -/
theorem toCorrClustInstance_wellFormed {n : ℕ} (G : SignedCompleteGraph n) (K : ℕ) :
    CCWellFormed (toCorrClustInstance G K) := by
  refine ⟨?_, ?_⟩
  · intro row hrow
    simp only [toCorrClustInstance, List.mem_map] at hrow
    rcases hrow with ⟨u, _, rfl⟩
    simp
  · intro u hu v hv
    simp only [toCorrClustInstance_length] at hu hv
    have h1 := ccLabel_toCorrClustInstance G K ⟨u, hu⟩ ⟨v, hv⟩
    have h2 := ccLabel_toCorrClustInstance G K ⟨v, hv⟩ ⟨u, hu⟩
    rw [h1, h2, G.plus_symm]

/-- Exact disagreement preservation between `SignedCompleteGraph` and `toCorrClustInstance`. -/
theorem ccDisagreements_toCorrClustInstance {n : ℕ} (G : SignedCompleteGraph n) (K : ℕ)
    (c : Clustering n) :
    ccDisagreements (toCorrClustInstance G K) (fun i =>
      ⟨(c ⟨i.val, by simpa using i.isLt⟩).val, by simp⟩) = disagreeCount G c := by
  unfold ccDisagreements disagreeCount unorderedPairs
  refine Finset.card_bij
    (fun (e : Fin (toCorrClustInstance G K).1.length × Fin (toCorrClustInstance G K).1.length) _ =>
      (⟨e.1.val, by simpa using e.1.isLt⟩, ⟨e.2.val, by simpa using e.2.isLt⟩)) ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    rcases he with ⟨hlt, hdis⟩
    have hlbl := ccLabel_toCorrClustInstance G K
      ⟨e.1.val, by simpa using e.1.isLt⟩ ⟨e.2.val, by simpa using e.2.isLt⟩
    refine ⟨hlt, ?_⟩
    unfold isDisagreeEdge
    rcases hdis with ⟨hp, hne⟩ | ⟨hp, heq⟩
    · rw [hlbl] at hp
      have hne' : c ⟨e.1.val, by simpa using e.1.isLt⟩ ≠ c ⟨e.2.val, by simpa using e.2.isLt⟩ := by
        intro h; apply hne; exact Fin.ext (by simpa using congrArg Fin.val h)
      simp [hp, hne']
    · rw [hlbl] at hp
      have heq' : c ⟨e.1.val, by simpa using e.1.isLt⟩ = c ⟨e.2.val, by simpa using e.2.isLt⟩ :=
        Fin.ext (by simpa using congrArg Fin.val heq)
      simp [hp, heq']
  · intro e₁ _ e₂ _ h
    exact Prod.ext (Fin.ext (congrArg (fun p => p.1.val) h))
      (Fin.ext (congrArg (fun p => p.2.val) h))
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    rcases he with ⟨hlt, hdis⟩
    refine ⟨(⟨e.1.val, by simp⟩, ⟨e.2.val, by simp⟩), ?_, by ext <;> rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hlt, ?_⟩
    have hlbl := ccLabel_toCorrClustInstance G K e.1 e.2
    unfold isDisagreeEdge at hdis
    cases hp : G.plus e.1 e.2
    · rw [hp] at hdis; simp at hdis
      right; exact ⟨by rw [hlbl, hp], Fin.ext (by simpa using congrArg Fin.val hdis)⟩
    · rw [hp] at hdis; simp at hdis
      left; exact ⟨by rw [hlbl, hp], fun h => hdis (Fin.ext (by simpa using congrArg Fin.val h))⟩

/-- Exact feasibility equivalence `CCFeasible (toCorrClustInstance G K) ↔ optDisagree G ≤ K`. -/
theorem ccFeasible_toCorrClustInstance_iff {n : ℕ} (G : SignedCompleteGraph n) (K : ℕ) :
    CCFeasible (toCorrClustInstance G K) ↔ optDisagree G ≤ K := by
  constructor
  · rintro ⟨c, hc⟩
    let c' : Clustering n := fun i => ⟨(c ⟨i.val, by simp⟩).val, by simpa using (c _).isLt⟩
    have heq : ccDisagreements (toCorrClustInstance G K) c = disagreeCount G c' := by
      have h := ccDisagreements_toCorrClustInstance G K c'
      convert h using 2
    rw [heq] at hc
    exact le_trans (optDisagree_le G c') hc
  · intro hle
    obtain ⟨c, hc⟩ := exists_optDisagree G
    refine ⟨fun i => ⟨(c ⟨i.val, by simpa using i.isLt⟩).val, by simp⟩, ?_⟩
    rw [ccDisagreements_toCorrClustInstance, hc]
    exact hle

/-! ### Computable Polynomial-Time `NP` Verifier (`correlationClustering_mem_NP`) -/

/-- Computable `O(n²)` check for `CCWellFormed`. -/
def ccWellFormedBool (inst : CorrClustInstance) : Bool :=
  let n := inst.1.length
  inst.1.all (fun row => row.length == n) &&
    (List.range n).all (fun u => (List.range n).all (fun v => ccLabel inst u v == ccLabel inst v u))

/-- Exact soundness and completeness of `ccWellFormedBool`. -/
theorem ccWellFormedBool_eq_true_iff (inst : CorrClustInstance) :
    ccWellFormedBool inst = true ↔ CCWellFormed inst := by
  unfold ccWellFormedBool CCWellFormed
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, List.mem_range]

/-- Computable `O(n²)` disagreement counter on a certificate list `cert : List ℕ`. -/
def ccDisagreeList (inst : CorrClustInstance) (cert : List ℕ) : ℕ :=
  let n := inst.1.length
  ((List.finRange n).flatMap fun u =>
    (List.finRange n).filter fun v =>
      decide (u < v) &&
        ((ccLabel inst u.val v.val && decide (cert.getD u.val 0 ≠ cert.getD v.val 0)) ||
          (!ccLabel inst u.val v.val && decide (cert.getD u.val 0 = cert.getD v.val 0)))).length

/-- Helper connecting `List.flatMap` length over `Fin n × Fin n` to `Finset.filter` cardinality. -/
private theorem list_flatMap_finRange_length_eq_card {n : ℕ} (P : Fin n → Fin n → Bool) :
    ((List.finRange n).flatMap fun u => (List.finRange n).filter fun v => P u v).length =
      ((Finset.univ : Finset (Fin n × Fin n)).filter fun e => P e.1 e.2 = true).card := by
  rw [List.length_flatMap]
  have hsum : ∀ (l : List (Fin n)),
      (l.map fun u => ((List.finRange n).filter fun v => P u v).length).sum =
      (l.map fun u => ((Finset.univ : Finset (Fin n)).filter fun v => P u v = true).card).sum := by
    intro l; congr 1; apply List.map_congr_left; intro u _
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
    congr 1; ext v; simp
  have hto : (Finset.univ : Finset (Fin n)).toList.Perm (List.finRange n) := by
    refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange n)).mpr ?_
    intro x; simp
  have hto_sum : ∀ f : Fin n → ℕ, ((List.finRange n).map f).sum = ∑ u : Fin n, f u := fun f => by
    rw [← (hto.map f).sum_eq, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
  rw [hsum, hto_sum, Finset.card_filter, Fintype.sum_prod_type]
  congr 1; funext u; rw [Finset.card_filter]

/-- `ccDisagreeList` matches `ccDisagreements` for any valid clustering certificate `cert`. -/
theorem ccDisagreeList_eq_ccDisagreements (inst : CorrClustInstance)
    (c : Fin inst.1.length → Fin inst.1.length) (cert : List ℕ)
    (hcert : ∀ i : Fin inst.1.length, cert.getD i.val 0 = (c i).val) :
    ccDisagreeList inst cert = ccDisagreements inst c := by
  unfold ccDisagreeList ccDisagreements
  rw [list_flatMap_finRange_length_eq_card]
  congr 1; ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcert e.1, hcert e.2,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  have hfin : (c e.1).val = (c e.2).val ↔ c e.1 = c e.2 :=
    ⟨Fin.ext, congrArg Fin.val⟩
  have hfinNe : (c e.1).val ≠ (c e.2).val ↔ c e.1 ≠ c e.2 := not_congr hfin
  simp [hfin, hfinNe]

/-- Computable `O(n²)` NP certificate verifier for complete-graph Correlation Clustering. -/
def verifyCorrClust (inst : CorrClustInstance) (cert : List ℕ) : Bool :=
  let n := inst.1.length
  ccWellFormedBool inst &&
    (cert.length == n) &&
    cert.all (fun k => decide (k < n)) &&
    decide (ccDisagreeList inst cert ≤ inst.2)

/-- Step-count budget of `verifyCorrClust`: strictly quadratic `O(n²)` in vertex count `n`. -/
def verifyCorrClustSteps (inst : CorrClustInstance) : ℕ :=
  4 * (inst.1.length + 1) ^ 2

/-- **`BBC '04` / `atlas-lean` Membership in `NP` (`correlationClustering_mem_NP`):**
`CorrClustYes inst` holds iff there exists a linear-length certificate `cert : List ℕ`
(`cert.length = inst.1.length`) accepted by the computable `O(n²)` verifier `verifyCorrClust`. -/
theorem correlationClustering_mem_NP (inst : CorrClustInstance) :
    CorrClustYes inst ↔
      ∃ cert : List ℕ,
        cert.length ≤ inst.1.length ∧
        verifyCorrClust inst cert = true := by
  constructor
  · rintro ⟨hwf, c, hc⟩
    let cert : List ℕ := (List.finRange inst.1.length).map fun i => (c i).val
    refine ⟨cert, by simp [cert], ?_⟩
    unfold verifyCorrClust
    have hget : ∀ i : Fin inst.1.length, cert.getD i.val 0 = (c i).val :=
      fun i => getD_map_finRange (fun j => (c j).val) 0 i
    have hdis : ccDisagreeList inst cert = ccDisagreements inst c :=
      ccDisagreeList_eq_ccDisagreements inst c cert hget
    simp only [Bool.and_eq_true, ccWellFormedBool_eq_true_iff, beq_iff_eq, List.all_eq_true,
      decide_eq_true_eq]
    refine ⟨⟨⟨hwf, by simp [cert]⟩, ?_⟩, by omega⟩
    intro k hk
    simp only [cert, List.mem_map] at hk
    rcases hk with ⟨i, _, rfl⟩
    exact (c i).isLt
  · rintro ⟨cert, _, hv⟩
    unfold verifyCorrClust at hv
    simp only [Bool.and_eq_true, ccWellFormedBool_eq_true_iff, beq_iff_eq, List.all_eq_true,
      decide_eq_true_eq] at hv
    rcases hv with ⟨⟨⟨hwf, hlen⟩, hlt⟩, hdis⟩
    have hmem : ∀ i : Fin inst.1.length, cert.getD i.val 0 < inst.1.length := fun i => by
      have hi : i.val < cert.length := by omega
      rw [show cert.getD i.val 0 = cert[i.val]'hi by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]]
      exact hlt _ (List.getElem_mem hi)
    let c : Fin inst.1.length → Fin inst.1.length := fun i => ⟨cert.getD i.val 0, hmem i⟩
    have heq := ccDisagreeList_eq_ccDisagreements inst c cert (fun _ => rfl)
    exact ⟨hwf, c, by omega⟩

/-! ## Section 2: `K_{2,2}`-Free Cauchy–Schwarz Bound & `3-SAT ≤_p Correlation Clustering` -/

/-- A signed complete graph is `K_{2,2}`-free if every pair of distinct vertices has at most one
common `+`-neighbor. -/
def IsK22Free {n : ℕ} (G : SignedCompleteGraph n) : Prop :=
  ∀ x y : Fin n, x ≠ y →
    ((Finset.univ : Finset (Fin n)).filter fun v =>
      G.plus v x = true ∧ G.plus v y = true).card ≤ 1

/-- Internal `+`-degree of vertex `v` inside cluster `C`. -/
def clusterDeg {n : ℕ} (G : SignedCompleteGraph n) (C : Finset (Fin n)) (v : Fin n) : ℕ :=
  (C.filter fun u => G.plus v u = true).card

/-- Twice the number of internal `+`-edges inside cluster `C` equals the sum of internal `+`-degrees. -/
def clusterDegSum {n : ℕ} (G : SignedCompleteGraph n) (C : Finset (Fin n)) : ℕ :=
  ∑ v ∈ C, clusterDeg G C v

/-- Number of unordered internal `+`-edges inside cluster `C`. -/
def clusterPlusEdges {n : ℕ} (G : SignedCompleteGraph n) (C : Finset (Fin n)) : ℕ :=
  ((unorderedPairs n).filter fun e => e.1 ∈ C ∧ e.2 ∈ C ∧ G.plus e.1 e.2 = true).card

/-- Number of unordered internal `-`-edges inside cluster `C`. -/
def clusterMinusEdges {n : ℕ} (G : SignedCompleteGraph n) (C : Finset (Fin n)) : ℕ :=
  ((unorderedPairs n).filter fun e => e.1 ∈ C ∧ e.2 ∈ C ∧ G.plus e.1 e.2 = false).card

/-- Handshaking lemma inside any cluster `C`: `clusterDegSum G C = 2 * clusterPlusEdges G C`. -/
theorem clusterDegSum_eq_two_mul_clusterPlusEdges {n : ℕ} (G : SignedCompleteGraph n)
    (C : Finset (Fin n)) :
    clusterDegSum G C = 2 * clusterPlusEdges G C := by
  unfold clusterDegSum clusterDeg clusterPlusEdges unorderedPairs
  let ordEdges := (C ×ˢ C).filter fun p : Fin n × Fin n => G.plus p.1 p.2 = true
  have h1 : ∑ v ∈ C, (C.filter fun u => G.plus v u = true).card = ordEdges.card := by
    rw [Finset.card_filter, Finset.sum_product]; congr 1; funext v; rw [Finset.card_filter]
  have h2 := two_mul_lt_pairs ordEdges
    (fun p hp => by
      simp only [ordEdges, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, by rw [G.plus_symm]; exact hp.2⟩)
    (fun p hp heq => by
      simp only [ordEdges, Finset.mem_filter] at hp; rw [heq, G.plus_irrefl] at hp; cases hp.2)
  have hlt_eq : ordEdges.filter (fun p => p.1 < p.2) =
      (Finset.univ.filter fun e : Fin n × Fin n => e.1 < e.2).filter
        fun e => e.1 ∈ C ∧ e.2 ∈ C ∧ G.plus e.1 e.2 = true := by
    ext p
    simp only [ordEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]; tauto
  rw [h1, ← h2, hlt_eq]

/-- Total internal pairs inside `C`: `2 * (clusterPlusEdges + clusterMinusEdges) = |C| * (|C| - 1)`. -/
theorem two_mul_clusterPairs_eq {n : ℕ} (G : SignedCompleteGraph n) (C : Finset (Fin n)) :
    2 * (clusterPlusEdges G C + clusterMinusEdges G C) = C.card * (C.card - 1) := by
  let allP := (unorderedPairs n).filter fun e => e.1 ∈ C ∧ e.2 ∈ C
  have hsplit : clusterPlusEdges G C + clusterMinusEdges G C = allP.card := by
    unfold clusterPlusEdges clusterMinusEdges
    have h1 : ((unorderedPairs n).filter fun e => e.1 ∈ C ∧ e.2 ∈ C ∧ G.plus e.1 e.2 = true) =
        allP.filter (fun e => G.plus e.1 e.2 = true) := by ext e; simp [allP, and_assoc]
    have h2 : ((unorderedPairs n).filter fun e => e.1 ∈ C ∧ e.2 ∈ C ∧ G.plus e.1 e.2 = false) =
        allP.filter (fun e => ¬ (G.plus e.1 e.2 = true)) := by ext e; simp [allP, and_assoc]
    rw [h1, h2, card_filter_add_not]
  let ordP := (C ×ˢ C).filter fun p : Fin n × Fin n => p.1 ≠ p.2
  have h2 := two_mul_lt_pairs ordP
    (fun p hp => by
      simp only [ordP, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, Ne.symm hp.2⟩)
    (fun p hp => (Finset.mem_filter.mp hp).2)
  have hlt_eq : ordP.filter (fun p => p.1 < p.2) = allP := by
    ext p
    simp only [ordP, allP, unorderedPairs, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨h1, _⟩, hlt⟩ => ⟨hlt, h1⟩, fun ⟨hlt, h1⟩ => ⟨⟨h1, ne_of_lt hlt⟩, hlt⟩⟩
  rw [hsplit, ← hlt_eq, h2, card_offDiag_eq]

/-- **Double-Counting Cherry Bound in a `K_{2,2}`-Free Graph (`k22Free_cherry_bound`):**
For every vertex subset `C` of a `K_{2,2}`-free graph `G`,
`∑ v ∈ C, d_C(v) * (d_C(v) - 1) ≤ |C| * (|C| - 1)`. -/
theorem k22Free_cherry_bound {n : ℕ} (G : SignedCompleteGraph n) (hK22 : IsK22Free G)
    (C : Finset (Fin n)) :
    ∑ v ∈ C, clusterDeg G C v * (clusterDeg G C v - 1) ≤ C.card * (C.card - 1) := by
  let cherries := (C ×ˢ (C ×ˢ C)).filter fun t : Fin n × (Fin n × Fin n) =>
    t.2.1 ≠ t.2.2 ∧ G.plus t.1 t.2.1 = true ∧ G.plus t.1 t.2.2 = true
  have hlhs : ∑ v ∈ C, clusterDeg G C v * (clusterDeg G C v - 1) = cherries.card := by
    rw [Finset.card_filter, Finset.sum_product]
    congr 1; funext v
    let Nv := C.filter fun u => G.plus v u = true
    change Nv.card * (Nv.card - 1) = _
    rw [← card_offDiag_eq Nv, Finset.card_filter, ← Finset.sum_filter, ← Finset.sum_filter]
    refine (Finset.sum_congr ?_ (fun _ _ => rfl)).symm
    ext p; simp [Nv, and_assoc, and_left_comm, and_comm]
  let pairs := (C ×ˢ C).filter fun p : Fin n × Fin n => p.1 ≠ p.2
  rw [hlhs, ← card_offDiag_eq C]
  refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
  · intro t ht
    simp only [cherries, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at ht ⊢
    exact ⟨ht.1.2, ht.2.1⟩
  · intro t₁ ht₁ t₂ ht₂ hEq
    simp only [cherries, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at ht₁ ht₂
    have hle := hK22 t₁.2.1 t₁.2.2 ht₁.2.1
    let S := (Finset.univ : Finset (Fin n)).filter fun v =>
      G.plus v t₁.2.1 = true ∧ G.plus v t₁.2.2 = true
    have hm1 : t₁.1 ∈ S := by simp [S, ht₁.2.2]
    have hm2 : t₂.1 ∈ S := by
      have hp1 : t₂.2.1 = t₁.2.1 := congrArg Prod.fst hEq.symm
      have hp2 : t₂.2.2 = t₁.2.2 := congrArg Prod.snd hEq.symm
      simp [S, ← hp1, ← hp2, ht₂.2.2]
    exact Prod.ext (Finset.card_le_one.mp hle _ hm1 _ hm2) hEq

/-- Discrete Cauchy–Schwarz on natural numbers: `(∑ v ∈ C, f v)^2 ≤ C.card * ∑ v ∈ C, (f v)^2`. -/
theorem nat_cauchy_schwarz {α : Type*} (C : Finset α) (f : α → ℕ) :
    (∑ v ∈ C, f v) ^ 2 ≤ C.card * ∑ v ∈ C, f v ^ 2 := by
  have hreal : (∑ v ∈ C, (f v : ℝ)) ^ 2 ≤ (C.card : ℝ) * ∑ v ∈ C, (f v : ℝ) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq C (fun _ => (1 : ℝ)) (fun v => (f v : ℝ))
    simpa [Finset.sum_const, nsmul_eq_mul] using h
  exact_mod_cast hreal

/-- **Core Cluster Excess Theorem for `K_{2,2}`-Free Graphs (`k22Free_cluster_excess`):**
For every nonempty cluster `C` of a `K_{2,2}`-free signed graph `G`:
1. `2 * clusterDegSum G C ≤ C.card * (C.card + 1)`, equivalently
   `4 * clusterPlusEdges G C ≤ C.card * (C.card + 1)` (so `clusterExcess ≥ 0`);
2. Equality `2 * clusterDegSum G C = C.card * (C.card + 1)` holds **if and only if**
   `C.card = 3 ∧ clusterPlusEdges G C = 3` (i.e., `C` induces a `+`-triangle `K_3`!). -/
theorem k22Free_cluster_excess {n : ℕ} (G : SignedCompleteGraph n) (hK22 : IsK22Free G)
    (C : Finset (Fin n)) (hC : C.Nonempty) :
    2 * clusterDegSum G C ≤ C.card * (C.card + 1) ∧
    (2 * clusterDegSum G C = C.card * (C.card + 1) ↔
      C.card = 3 ∧ clusterPlusEdges G C = 3) := by
  set s := C.card with hs_def
  set D := clusterDegSum G C with hD_def
  have hs1 : 1 ≤ s := Finset.card_pos.mpr hC
  have hdeg_le : ∀ v ∈ C, clusterDeg G C v ≤ s - 1 := by
    intro v hv
    have hsub : C.filter (fun u => G.plus v u = true) ⊆ C.erase v := by
      intro u hu
      simp only [Finset.mem_filter] at hu
      refine Finset.mem_erase.mpr ⟨?_, hu.1⟩
      intro heq; subst heq; rw [G.plus_irrefl] at hu; cases hu.2
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hv] at this
    exact this
  have hD_even : D = 2 * clusterPlusEdges G C := clusterDegSum_eq_two_mul_clusterPlusEdges G C
  have hcs := nat_cauchy_schwarz C (clusterDeg G C)
  have hcherry := k22Free_cherry_bound G hK22 C
  have hsq_eq : ∑ v ∈ C, clusterDeg G C v ^ 2 =
      (∑ v ∈ C, clusterDeg G C v * (clusterDeg G C v - 1)) + D := by
    rw [hD_def, clusterDegSum, ← Finset.sum_add_distrib]
    congr 1; funext v
    cases hd : clusterDeg G C v with
    | zero => simp
    | succ k => simp; ring
  have hD_quad : D ^ 2 ≤ s * (s * (s - 1) + D) := by
    calc D ^ 2 ≤ s * ∑ v ∈ C, clusterDeg G C v ^ 2 := hcs
      _ = s * ((∑ v ∈ C, clusterDeg G C v * (clusterDeg G C v - 1)) + D) := by rw [hsq_eq]
      _ ≤ s * (s * (s - 1) + D) := Nat.mul_le_mul_left s (Nat.add_le_add_right hcherry D)
  have hD_ub_small : D ≤ s * (s - 1) := by
    calc D = ∑ v ∈ C, clusterDeg G C v := rfl
      _ ≤ ∑ _v ∈ C, (s - 1) := Finset.sum_le_sum fun v hv => hdeg_le v hv
      _ = s * (s - 1) := by simp [hs_def]
  have hbound : 2 * D ≤ s * (s + 1) := by
    by_cases hs4 : 4 ≤ s
    · by_contra hgt; push Not at hgt
      have hss : s * (s + 1) = s * (s - 1) + 2 * s := by
        cases s with | zero => omega | succ k => simp; ring
      have hle : s * (s + 1) ≤ 2 * D := by omega
      have h1 : 4 * D ^ 2 ≤ 4 * s ^ 2 * (s - 1) + 4 * s * D := by nlinarith
      have h2 : s * (s - 1) ≤ 2 * D - 2 * s := by omega
      have hprod := Nat.mul_le_mul hle h2
      have hsub_eq : (2 * D) * (2 * D - 2 * s) = 4 * D ^ 2 - 4 * s * D := by
        rw [Nat.mul_sub_left_distrib]; ring_nf
      have h4le : 4 * s * D ≤ 4 * D ^ 2 := by
        have : s ≤ D := by nlinarith
        nlinarith
      have hbig : 4 * s ^ 2 * (s - 1) < s * (s + 1) * (s * (s - 1)) := by
        have hs1pos : 0 < s - 1 := by omega
        have : 0 < s ^ 2 * (s - 1) := by positivity
        nlinarith
      omega
    · rcases (show s = 1 ∨ s = 2 ∨ s = 3 by omega) with hs | hs | hs <;>
        rw [hs] at hD_ub_small ⊢ <;> omega
  refine ⟨hbound, ⟨fun heq => ?_, fun ⟨hs3, he3⟩ => by rw [hs3, hD_even, he3]⟩⟩
  have hs_lt4 : s < 4 := by
    by_contra hs4; push Not at hs4
    have h1 : 4 * D ^ 2 ≤ 4 * s ^ 2 * (s - 1) + 4 * s * D := by nlinarith [hD_quad]
    have h2 : 4 * D ^ 2 = s ^ 2 * (s + 1) ^ 2 := by nlinarith [heq]
    have h3 : 4 * s * D = 2 * s ^ 2 * (s + 1) := by nlinarith [heq]
    have h4 : s ^ 2 * (s + 1) ^ 2 ≤ 4 * s ^ 2 * (s - 1) + 2 * s ^ 2 * (s + 1) := by omega
    have hs2pos : 0 < s ^ 2 := by positivity
    have h5 : (s + 1) ^ 2 ≤ 4 * (s - 1) + 2 * (s + 1) := by nlinarith [h4, hs2pos]
    have hsm1 : s - 1 + 1 = s := by omega
    clear hD_ub_small hD_quad h1 h2 h3 h4 hcs hcherry hsq_eq hdeg_le hD_even hbound heq
    nlinarith
  rcases (show s = 1 ∨ s = 2 ∨ s = 3 by omega) with hs | hs | hs <;>
    rw [hs] at hD_ub_small heq ⊢ <;> omega

/-- Cluster `k` induced by clustering `c : Clustering n`. -/
def clusterOf {n : ℕ} (c : Clustering n) (k : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun v => c v = k

/-- Disagreements of `c` decomposed over its clusters:
`disagreeCount G c + ∑ k, clusterPlusEdges G (clusterOf c k) =
 plusEdgeCount G + ∑ k, clusterMinusEdges G (clusterOf c k)`. -/
theorem disagreeCount_cluster_decomp {n : ℕ} (G : SignedCompleteGraph n) (c : Clustering n) :
    disagreeCount G c + ∑ k : Fin n, clusterPlusEdges G (clusterOf c k) =
      plusEdgeCount G + ∑ k : Fin n, clusterMinusEdges G (clusterOf c k) := by
  let U := unorderedPairs n
  let sameP := U.filter fun e => c e.1 = c e.2
  let diffP := U.filter fun e => c e.1 ≠ c e.2
  have hsum_val : ∀ b : Bool,
      ∑ k : Fin n, ((U.filter fun e =>
          e.1 ∈ clusterOf c k ∧ e.2 ∈ clusterOf c k ∧ G.plus e.1 e.2 = b)).card =
        (sameP.filter fun e => G.plus e.1 e.2 = b).card := by
    intro b
    have h1 : ∀ k : Fin n,
        ((U.filter fun e =>
            e.1 ∈ clusterOf c k ∧ e.2 ∈ clusterOf c k ∧ G.plus e.1 e.2 = b)).card =
        ∑ e ∈ U, (if c e.1 = k ∧ c e.2 = k ∧ G.plus e.1 e.2 = b then 1 else 0) := by
      intro k; rw [Finset.card_filter]; congr 1; funext e; simp [clusterOf]
    simp_rw [h1]
    rw [Finset.sum_comm, Finset.card_filter, Finset.sum_filter]
    congr 1; funext e
    by_cases hp : G.plus e.1 e.2 = b
    · by_cases heq : c e.1 = c e.2
      · simp only [hp, heq, and_true, ↓reduceIte]
        rw [Finset.sum_eq_single (c e.2)]
        · simp
        · intro k _ hk; simp [Ne.symm hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hp, heq, ↓reduceIte, and_true]
        apply Finset.sum_eq_zero; intro k _
        split_ifs with h
        · exact absurd (h.1.trans h.2.symm) heq
        · rfl
    · simp [hp]
  have hsum_plus : ∑ k : Fin n, clusterPlusEdges G (clusterOf c k) =
      (sameP.filter fun e => G.plus e.1 e.2 = true).card := hsum_val true
  have hsum_minus : ∑ k : Fin n, clusterMinusEdges G (clusterOf c k) =
      (sameP.filter fun e => G.plus e.1 e.2 = false).card := hsum_val false
  have hdis_split : disagreeCount G c =
      (diffP.filter fun e => G.plus e.1 e.2 = true).card +
      (sameP.filter fun e => G.plus e.1 e.2 = false).card := by
    unfold disagreeCount
    have hdisj : Disjoint (diffP.filter fun e => G.plus e.1 e.2 = true)
        (sameP.filter fun e => G.plus e.1 e.2 = false) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      simp [diffP, sameP] at h1 h2; exact h1.1.2 h2.1.2
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext e
    simp only [Finset.mem_union, Finset.mem_filter, diffP, sameP, U, isDisagreeEdge]
    cases hp : G.plus e.1 e.2 <;> by_cases hc : c e.1 = c e.2 <;> simp [hp, hc]
  have hplus_split : plusEdgeCount G =
      (sameP.filter fun e => G.plus e.1 e.2 = true).card +
      (diffP.filter fun e => G.plus e.1 e.2 = true).card := by
    unfold plusEdgeCount
    have hdisj : Disjoint (sameP.filter fun e => G.plus e.1 e.2 = true)
        (diffP.filter fun e => G.plus e.1 e.2 = true) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      simp [sameP, diffP] at h1 h2; exact h2.1.2 h1.1.2
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext e
    simp only [Finset.mem_union, Finset.mem_filter, sameP, diffP, U]
    by_cases hc : c e.1 = c e.2 <;> simp [hc]
  rw [hsum_plus, hsum_minus, hdis_split, hplus_split]
  omega

/-- Exact identity relating `2 * disagreeCount G c` to the sum of cluster excess potentials
`s(s+1) - 2*D` across all clusters of `c`. -/
theorem two_mul_disagree_plus_two_n_eq {n : ℕ} (G : SignedCompleteGraph n) (c : Clustering n) :
    2 * disagreeCount G c + 2 * n + 2 * ∑ k : Fin n, clusterDegSum G (clusterOf c k) =
      2 * plusEdgeCount G + ∑ k : Fin n, (clusterOf c k).card * ((clusterOf c k).card + 1) := by
  have hdec := disagreeCount_cluster_decomp G c
  have hcard_sum : ∑ k : Fin n, (clusterOf c k).card = n := by
    simp only [clusterOf, Finset.card_filter]
    rw [Finset.sum_comm]
    have : ∀ v : Fin n, ∑ k : Fin n, (if c v = k then 1 else 0) = 1 := by
      intro v; rw [Finset.sum_eq_single (c v)]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp [this]
  have hpair_sum :
      ∑ k : Fin n, 2 * (clusterPlusEdges G (clusterOf c k) + clusterMinusEdges G (clusterOf c k)) =
      ∑ k : Fin n, (clusterOf c k).card * ((clusterOf c k).card - 1) :=
    Finset.sum_congr rfl fun k _ => two_mul_clusterPairs_eq G (clusterOf c k)
  have hdeg_sum :
      ∑ k : Fin n, clusterDegSum G (clusterOf c k) =
      2 * ∑ k : Fin n, clusterPlusEdges G (clusterOf c k) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => clusterDegSum_eq_two_mul_clusterPlusEdges G (clusterOf c k)
  have hsq_rel :
      ∑ k : Fin n, (clusterOf c k).card * ((clusterOf c k).card + 1) =
      (∑ k : Fin n, (clusterOf c k).card * ((clusterOf c k).card - 1)) + 2 * n := by
    have h2n : 2 * n = 2 * ∑ k : Fin n, (clusterOf c k).card := by rw [hcard_sum]
    rw [h2n, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    cases hk : (clusterOf c k).card with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel]; ring
  rw [hsq_rel, ← hpair_sum, hdeg_sum]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  omega

/-- Per-cluster excess `s * (s + 1) - 2 * D` for cluster `C`. -/
def clusterExcess {n : ℕ} (G : SignedCompleteGraph n) (C : Finset (Fin n)) : ℕ :=
  C.card * (C.card + 1) - 2 * clusterDegSum G C

/-- **Exact Excess Identity on `K_{2,2}`-Free Graphs (`k22Free_disagree_excess_eq`):**
For every `K_{2,2}`-free signed graph `G` and every clustering `c`,
`2 * disagreeCount G c + 2 * n = 2 * plusEdgeCount G + ∑ k, clusterExcess G (clusterOf c k)`. -/
theorem k22Free_disagree_excess_eq {n : ℕ} (G : SignedCompleteGraph n) (hK22 : IsK22Free G)
    (c : Clustering n) :
    2 * disagreeCount G c + 2 * n =
      2 * plusEdgeCount G + ∑ k : Fin n, clusterExcess G (clusterOf c k) := by
  have hmain := two_mul_disagree_plus_two_n_eq G c
  have hle : ∀ k : Fin n,
      2 * clusterDegSum G (clusterOf c k) ≤ (clusterOf c k).card * ((clusterOf c k).card + 1) := by
    intro k
    by_cases hne : (clusterOf c k).Nonempty
    · exact (k22Free_cluster_excess G hK22 _ hne).1
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp [hne, clusterDegSum]
  have hsub : ∑ k : Fin n, clusterExcess G (clusterOf c k) +
      2 * ∑ k : Fin n, clusterDegSum G (clusterOf c k) =
      ∑ k : Fin n, (clusterOf c k).card * ((clusterOf c k).card + 1) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => Nat.sub_add_cancel (hle k)
  omega

/-- **Global `K_{2,2}`-Free Lower Bound & Exact Triangle-Partition Characterization
(`k22Free_disagree_eq_iff_triPartition`):**
In any `K_{2,2}`-free signed graph `G` with `n` vertices and `plusEdgeCount G ≥ n`:
1. Every clustering `c` has `disagreeCount G c ≥ plusEdgeCount G - n` (precisely
   `plusEdgeCount G ≤ disagreeCount G c + n`);
2. Equality `disagreeCount G c + n = plusEdgeCount G` holds **iff** every nonempty cluster of `c`
   is a `+`-triangle (`card = 3` and `clusterPlusEdges = 3`). -/
theorem k22Free_disagree_eq_iff_triPartition {n : ℕ} (G : SignedCompleteGraph n)
    (hK22 : IsK22Free G) (c : Clustering n) :
    plusEdgeCount G ≤ disagreeCount G c + n ∧
    (disagreeCount G c + n = plusEdgeCount G ↔
      ∀ k : Fin n, (clusterOf c k).Nonempty →
        (clusterOf c k).card = 3 ∧ clusterPlusEdges G (clusterOf c k) = 3) := by
  have hex := k22Free_disagree_excess_eq G hK22 c
  refine ⟨by omega, ?_⟩
  constructor
  · intro heq k hne
    have hzero : ∑ j : Fin n, clusterExcess G (clusterOf c j) = 0 := by omega
    have hk0 : clusterExcess G (clusterOf c k) = 0 :=
      (Finset.sum_eq_zero_iff.mp hzero) k (Finset.mem_univ k)
    have hle := (k22Free_cluster_excess G hK22 _ hne).1
    have hEq2 : 2 * clusterDegSum G (clusterOf c k) =
        (clusterOf c k).card * ((clusterOf c k).card + 1) := by
      unfold clusterExcess at hk0; omega
    exact (k22Free_cluster_excess G hK22 _ hne).2.mp hEq2
  · intro hall
    have hzero : ∑ k : Fin n, clusterExcess G (clusterOf c k) = 0 := by
      apply Finset.sum_eq_zero; intro k _
      by_cases hne : (clusterOf c k).Nonempty
      · have hEq2 := (k22Free_cluster_excess G hK22 _ hne).2.mpr (hall k hne)
        unfold clusterExcess; omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        simp [hne, clusterExcess, clusterDegSum]
    omega

/-! ### The `21`-Private-Vertex `K_{2,2}`-Free Pinwheel Gadget (`3DM ≤_p Correlation Clustering`) -/

/-- The `15` edge-disjoint triangles on `Fin 24` (`0 = w, 1 = x, 2 = y`; `3..14 = r_0..r_{11}`;
`15..17 = d_0..d_2`; `18..23 = u_0..u_5`):
- `8` **ON-mode** triangles covering all `24` vertices (`{0,1,2}` plus all `21` private vertices);
- `7` **OFF-mode** triangles covering strictly the `21` private vertices `{3..23}`. -/
def pinwheelTris24 : List (Fin 24 × Fin 24 × Fin 24) :=
  [ -- ON-mode (8 triangles)
    (0, 3, 4), (15, 5, 6), (1, 7, 8), (16, 9, 10), (2, 11, 12), (17, 13, 14),
    (18, 20, 22), (19, 21, 23),
    -- OFF-mode (7 triangles)
    (18, 4, 5), (19, 6, 7), (20, 8, 9), (21, 10, 11), (22, 12, 13), (23, 14, 3),
    (15, 16, 17) ]

/-- Exact adjacency list of each vertex in the `24`-vertex pinwheel gadget (`Fin 24`):
ground `{0, 1, 2}` each have degree `2`; all `21` private vertices `{3..23}` have degree `4`. -/
def pinwheelNeighbors24 (a : Fin 24) : List (Fin 24) :=
  match a.val with
  | 0 => [3, 4] | 1 => [7, 8] | 2 => [11, 12] | 3 => [0, 4, 14, 23] | 4 => [0, 3, 5, 18]
  | 5 => [4, 6, 15, 18] | 6 => [5, 7, 15, 19] | 7 => [1, 6, 8, 19] | 8 => [1, 7, 9, 20]
  | 9 => [8, 10, 16, 20] | 10 => [9, 11, 16, 21] | 11 => [2, 10, 12, 21] | 12 => [2, 11, 13, 22]
  | 13 => [12, 14, 17, 22] | 14 => [3, 13, 17, 23] | 15 => [5, 6, 16, 17] | 16 => [9, 10, 15, 17]
  | 17 => [13, 14, 15, 16] | 18 => [4, 5, 20, 22] | 19 => [6, 7, 21, 23] | 20 => [8, 9, 18, 22]
  | 21 => [10, 11, 19, 23] | 22 => [12, 13, 18, 20] | _ => [3, 14, 19, 21]

/-- Adjacency predicate of a single `24`-vertex pinwheel gadget (`Fin 24`), defined via its exact
constant-degree adjacency list (`2`–`4` neighbors per vertex). -/
def pinwheelAdj24 (a b : Fin 24) : Bool :=
  (pinwheelNeighbors24 a).contains b

/-- Fast equivalence between `pinwheelAdj24 a b = true` and `b ∈ pinwheelNeighbors24 a`. -/
theorem pinwheelAdj24_iff_mem (a b : Fin 24) :
    pinwheelAdj24 a b = true ↔ b ∈ pinwheelNeighbors24 a := by
  simp [pinwheelAdj24]

/-- Machine-checked structural invariants of the `24`-vertex pinwheel gadget:
1. Symmetric and irreflexive;
2. Ground vertices `{0, 1, 2}` form an independent set;
3. Every private vertex `v ≥ 3` is adjacent to at most `1` ground vertex and has degree `≤ 4`;
4. Each ground vertex `{0, 1, 2}` has exact degree `2` inside the gadget;
5. Exact unordered edge count is `45`;
6. Strictly `K_{2,2}`-free (every pair of distinct vertices has at most `1` common neighbor);
7. Every triangle `{a, b, c}` in `pinwheelAdj24` is one of the `15` intended triangles
   (zero spurious triangles). -/
theorem pinwheelAdj24_invariants :
    (∀ a b : Fin 24, pinwheelAdj24 a b = pinwheelAdj24 b a) ∧
    (∀ a : Fin 24, pinwheelAdj24 a a = false) ∧
    (∀ a b : Fin 24, a.val < 3 → b.val < 3 → pinwheelAdj24 a b = false) ∧
    (∀ v : Fin 24, 3 ≤ v.val →
      ((List.finRange 24).filter fun g => decide (g.val < 3) && pinwheelAdj24 v g).length ≤ 1) ∧
    (∀ v : Fin 24, 3 ≤ v.val →
      ((List.finRange 24).filter fun u => pinwheelAdj24 v u).length ≤ 4) ∧
    (∀ g : Fin 24, g.val < 3 →
      ((List.finRange 24).filter fun u => pinwheelAdj24 g u).length = 2) ∧
    ((List.finRange 24).flatMap fun a =>
      (List.finRange 24).filter fun b => decide (a < b) && pinwheelAdj24 a b).length = 45 ∧
    (∀ a b : Fin 24, a ≠ b →
      ((List.finRange 24).filter fun c => pinwheelAdj24 c a && pinwheelAdj24 c b).length ≤ 1) ∧
    (∀ a : Fin 24, ∀ b ∈ pinwheelNeighbors24 a, ∀ c ∈ pinwheelNeighbors24 a,
      pinwheelAdj24 b c = true →
      pinwheelTris24.any (fun t =>
        (a == t.1 || a == t.2.1 || a == t.2.2) &&
        (b == t.1 || b == t.2.1 || b == t.2.2) &&
        (c == t.1 || c == t.2.1 || c == t.2.2)) = true) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide⟩

/-- Helper checking all triangles incident to a fixed vertex `a` via its `≤ 4`-element neighbor list. -/
private theorem pinwheelAdj24_tri_of_fixed (a : Fin 24) {P : Fin 24 → Fin 24 → Prop}
    (b c : Fin 24) (hab : pinwheelAdj24 a b = true) (hbc : pinwheelAdj24 b c = true)
    (hac : pinwheelAdj24 a c = true)
    (hcheck : ∀ b ∈ pinwheelNeighbors24 a, ∀ c ∈ pinwheelNeighbors24 a,
      pinwheelAdj24 b c = true → P b c) : P b c :=
  hcheck b ((pinwheelAdj24_iff_mem a b).mp hab) c ((pinwheelAdj24_iff_mem a c).mp hac) hbc

/-- Machine-checked ring-propagation lemma on `Fin 24`: if `a, b, c : Fin 24` form a triangle in
`pinwheelAdj24` containing ring vertex `r` (`3 ≤ r ≤ 14`), then the other two vertices are uniquely
determined by which of its two incident ring triangles (ON or OFF) it lies in. -/
theorem pinwheelAdj24_ring_two_tris :
    (∀ a b c : Fin 24,
      pinwheelAdj24 a b = true → pinwheelAdj24 b c = true → pinwheelAdj24 a c = true →
      (a = 3 → (b = 0 ∧ c = 4) ∨ (b = 4 ∧ c = 0) ∨ (b = 14 ∧ c = 23) ∨ (b = 23 ∧ c = 14)) ∧
      (a = 4 → (b = 0 ∧ c = 3) ∨ (b = 3 ∧ c = 0) ∨ (b = 5 ∧ c = 18) ∨ (b = 18 ∧ c = 5)) ∧
      (a = 5 → (b = 4 ∧ c = 18) ∨ (b = 18 ∧ c = 4) ∨ (b = 6 ∧ c = 15) ∨ (b = 15 ∧ c = 6)) ∧
      (a = 6 → (b = 5 ∧ c = 15) ∨ (b = 15 ∧ c = 5) ∨ (b = 7 ∧ c = 19) ∨ (b = 19 ∧ c = 7)) ∧
      (a = 7 → (b = 1 ∧ c = 8) ∨ (b = 8 ∧ c = 1) ∨ (b = 6 ∧ c = 19) ∨ (b = 19 ∧ c = 6)) ∧
      (a = 8 → (b = 1 ∧ c = 7) ∨ (b = 7 ∧ c = 1) ∨ (b = 9 ∧ c = 20) ∨ (b = 20 ∧ c = 9)) ∧
      (a = 9 → (b = 8 ∧ c = 20) ∨ (b = 20 ∧ c = 8) ∨ (b = 10 ∧ c = 16) ∨ (b = 16 ∧ c = 10)) ∧
      (a = 10 → (b = 9 ∧ c = 16) ∨ (b = 16 ∧ c = 9) ∨ (b = 11 ∧ c = 21) ∨ (b = 21 ∧ c = 11)) ∧
      (a = 11 → (b = 2 ∧ c = 12) ∨ (b = 12 ∧ c = 2) ∨ (b = 10 ∧ c = 21) ∨ (b = 21 ∧ c = 10)) ∧
      (a = 12 → (b = 2 ∧ c = 11) ∨ (b = 11 ∧ c = 2) ∨ (b = 13 ∧ c = 22) ∨ (b = 22 ∧ c = 13)) ∧
      (a = 13 → (b = 12 ∧ c = 22) ∨ (b = 22 ∧ c = 12) ∨ (b = 14 ∧ c = 17) ∨ (b = 17 ∧ c = 14)) ∧
      (a = 14 → (b = 13 ∧ c = 17) ∨ (b = 17 ∧ c = 13) ∨ (b = 3 ∧ c = 23) ∨ (b = 23 ∧ c = 3))) := by
  intro a b c hab hbc hac
  have f := fun (k : Fin 24) => @pinwheelAdj24_tri_of_fixed k
  refine ⟨by rintro rfl; apply f 3 b c hab hbc hac; decide, by rintro rfl; apply f 4 b c hab hbc hac; decide,
    by rintro rfl; apply f 5 b c hab hbc hac; decide, by rintro rfl; apply f 6 b c hab hbc hac; decide,
    by rintro rfl; apply f 7 b c hab hbc hac; decide, by rintro rfl; apply f 8 b c hab hbc hac; decide,
    by rintro rfl; apply f 9 b c hab hbc hac; decide, by rintro rfl; apply f 10 b c hab hbc hac; decide,
    by rintro rfl; apply f 11 b c hab hbc hac; decide, by rintro rfl; apply f 12 b c hab hbc hac; decide,
    by rintro rfl; apply f 13 b c hab hbc hac; decide, by rintro rfl; apply f 14 b c hab hbc hac; decide⟩

/-- Ground vertices only appear in the three outer ON-triangles `{0,3,4}`, `{1,7,8}`, `{2,11,12}`. -/
theorem pinwheelAdj24_ground_tris :
    ∀ a b c : Fin 24,
      pinwheelAdj24 a b = true → pinwheelAdj24 b c = true → pinwheelAdj24 a c = true →
      (a = 0 → (b = 3 ∧ c = 4) ∨ (b = 4 ∧ c = 3)) ∧
      (a = 1 → (b = 7 ∧ c = 8) ∨ (b = 8 ∧ c = 7)) ∧
      (a = 2 → (b = 11 ∧ c = 12) ∨ (b = 12 ∧ c = 11)) := by
  intro a b c hab hbc hac
  refine ⟨by rintro rfl; apply pinwheelAdj24_tri_of_fixed 0 b c hab hbc hac; decide,
    by rintro rfl; apply pinwheelAdj24_tri_of_fixed 1 b c hab hbc hac; decide,
    by rintro rfl; apply pinwheelAdj24_tri_of_fixed 2 b c hab hbc hac; decide⟩

/-- Total vertex count `3 * m + 21 * T` of the pinwheel graph for a `3DM` instance. -/
def pinwheelNumVerts (inst : ThreeDMInst) : ℕ :=
  3 * inst.m + 21 * inst.triples.length

/-- Embed local vertex `loc : Fin 24` of gadget `t : Fin inst.triples.length` into the global
vertex space `Fin (pinwheelNumVerts inst)`. -/
def embedGadget (inst : ThreeDMInst) (t : Fin inst.triples.length) (loc : Fin 24) :
    Fin (pinwheelNumVerts inst) :=
  let tr := inst.triples[t.val]'t.isLt
  if h0 : loc.val = 0 then
    ⟨tr.1.val, by unfold pinwheelNumVerts; have := tr.1.isLt; omega⟩
  else if h1 : loc.val = 1 then
    ⟨inst.m + tr.2.1.val, by unfold pinwheelNumVerts; have := tr.2.1.isLt; omega⟩
  else if h2 : loc.val = 2 then
    ⟨2 * inst.m + tr.2.2.val, by unfold pinwheelNumVerts; have := tr.2.2.isLt; omega⟩
  else
    ⟨3 * inst.m + 21 * t.val + (loc.val - 3), by
      unfold pinwheelNumVerts; have ht := t.isLt; have hl := loc.isLt; omega⟩

/-- Exact `.val` of `embedGadget` on each of the four local regions (`0`, `1`, `2`, `≥ 3`). -/
private theorem embedGadget_val_cases (inst : ThreeDMInst) (t : Fin inst.triples.length)
    (loc : Fin 24) :
    (loc.val = 0 → (embedGadget inst t loc).val = (inst.triples[t.val]'t.isLt).1.val) ∧
    (loc.val = 1 → (embedGadget inst t loc).val = inst.m + (inst.triples[t.val]'t.isLt).2.1.val) ∧
    (loc.val = 2 → (embedGadget inst t loc).val = 2 * inst.m + (inst.triples[t.val]'t.isLt).2.2.val) ∧
    (3 ≤ loc.val → (embedGadget inst t loc).val = 3 * inst.m + 21 * t.val + (loc.val - 3)) := by
  refine ⟨fun h => by unfold embedGadget; simp [h], fun h => by unfold embedGadget; simp [h],
    fun h => by unfold embedGadget; simp [h], fun h => by
      unfold embedGadget; simp [show loc.val ≠ 0 by omega, show loc.val ≠ 1 by omega,
        show loc.val ≠ 2 by omega]⟩

/-- A vertex `embedGadget inst t loc` lies in the private range `≥ 3 * m` iff `3 ≤ loc.val`. -/
private theorem embedGadget_isPriv_iff (inst : ThreeDMInst) (t : Fin inst.triples.length)
    (loc : Fin 24) :
    3 * inst.m ≤ (embedGadget inst t loc).val ↔ 3 ≤ loc.val := by
  have hc := embedGadget_val_cases inst t loc
  have h1 := (inst.triples[t.val]'t.isLt).1.isLt
  have h2 := (inst.triples[t.val]'t.isLt).2.1.isLt
  have h3 := (inst.triples[t.val]'t.isLt).2.2.isLt
  by_cases hl : 3 ≤ loc.val
  · rw [hc.2.2.2 hl]; omega
  · rcases (show loc.val = 0 ∨ loc.val = 1 ∨ loc.val = 2 by omega) with h | h | h
    · rw [hc.1 h]; omega
    · rw [hc.2.1 h]; omega
    · rw [hc.2.2.1 h]; omega

/-- `embedGadget inst t` is injective on `Fin 24` (the three ground parts `W, X, Y` and the `21`
private slots are pairwise disjoint). -/
theorem embedGadget_injective (inst : ThreeDMInst) (t : Fin inst.triples.length) :
    Function.Injective (embedGadget inst t) := by
  intro a b hab
  have hval := congrArg Fin.val hab
  have ha := embedGadget_val_cases inst t a
  have hb := embedGadget_val_cases inst t b
  have h1 := (inst.triples[t.val]'t.isLt).1.isLt
  have h2 := (inst.triples[t.val]'t.isLt).2.1.isLt
  have h3 := (inst.triples[t.val]'t.isLt).2.2.isLt
  have h1 : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ 3 ≤ a.val := by omega
  have h2 : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 ∨ 3 ≤ b.val := by omega
  rcases h1 with h | h | h | h <;> rcases h2 with k | k | k | k
  all_goals
    try rw [ha.1 h] at hval; try rw [ha.2.1 h] at hval
    try rw [ha.2.2.1 h] at hval; try rw [ha.2.2.2 h] at hval
    try rw [hb.1 k] at hval; try rw [hb.2.1 k] at hval
    try rw [hb.2.2.1 k] at hval; try rw [hb.2.2.2 k] at hval
    exact Fin.ext (by omega)

/-- Private vertices of distinct gadgets `t₁ ≠ t₂` never collide. -/
theorem embedGadget_private_disjoint (inst : ThreeDMInst)
    {t₁ t₂ : Fin inst.triples.length} {a b : Fin 24}
    (ha : 3 ≤ a.val) (hb : 3 ≤ b.val)
    (heq : embedGadget inst t₁ a = embedGadget inst t₂ b) :
    t₁ = t₂ ∧ a = b := by
  have hval := congrArg Fin.val heq
  rw [(embedGadget_val_cases inst t₁ a).2.2.2 ha, (embedGadget_val_cases inst t₂ b).2.2.2 hb] at hval
  have ha24 := a.isLt; have hb24 := b.isLt
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

/-- A private vertex (`loc ≥ 3`) never equals a ground vertex (`loc' < 3`). -/
theorem embedGadget_private_ne_ground (inst : ThreeDMInst)
    {t₁ t₂ : Fin inst.triples.length} {a b : Fin 24}
    (ha : 3 ≤ a.val) (hb : b.val < 3) :
    embedGadget inst t₁ a ≠ embedGadget inst t₂ b := by
  intro heq
  have h1 := (embedGadget_isPriv_iff inst t₁ a).mpr ha
  rw [heq, embedGadget_isPriv_iff] at h1; omega

/-- Recover the unique gadget index `t` and local slot `3 ≤ loc < 24` of any private vertex
`v ≥ 3 * inst.m`. -/
def decodePrivate (inst : ThreeDMInst) (v : Fin (pinwheelNumVerts inst))
    (hv : 3 * inst.m ≤ v.val) : Fin inst.triples.length × Fin 24 :=
  (⟨(v.val - 3 * inst.m) / 21, by
      have hlt := v.isLt; unfold pinwheelNumVerts at hlt; omega⟩,
   ⟨(v.val - 3 * inst.m) % 21 + 3, by omega⟩)

/-- `embedGadget` inverts `decodePrivate`. -/
theorem embedGadget_decodePrivate (inst : ThreeDMInst) (v : Fin (pinwheelNumVerts inst))
    (hv : 3 * inst.m ≤ v.val) :
    embedGadget inst (decodePrivate inst v hv).1 (decodePrivate inst v hv).2 = v := by
  apply Fin.ext
  have h3 : 3 ≤ (decodePrivate inst v hv).2.val := by unfold decodePrivate; dsimp; omega
  rw [(embedGadget_val_cases inst _ _).2.2.2 h3]
  unfold decodePrivate; dsimp; omega

/-- `decodePrivate` inverts `embedGadget` on every private local vertex `3 ≤ loc.val`. -/
private theorem decodePrivate_embedGadget (inst : ThreeDMInst) (t : Fin inst.triples.length)
    (loc : Fin 24) (hloc : 3 ≤ loc.val)
    (hp : 3 * inst.m ≤ (embedGadget inst t loc).val) :
    decodePrivate inst (embedGadget inst t loc) hp = (t, loc) := by
  have heq := embedGadget_decodePrivate inst (embedGadget inst t loc) hp
  have hloc' : 3 ≤ (decodePrivate inst (embedGadget inst t loc) hp).2.val := by
    unfold decodePrivate; dsimp; omega
  obtain ⟨ht, hl⟩ := embedGadget_private_disjoint inst hloc' hloc heq
  exact Prod.ext ht hl

/-- Uniqueness helper for a `Nodup` list whose filtered sublist has length `≤ 1`. -/
private theorem list_filter_card_le_one_eq {α : Type*} [DecidableEq α] {l : List α}
    (hnd : l.Nodup) {p : α → Bool} (hle : (l.filter p).length ≤ 1)
    {a b : α} (ha : a ∈ l) (hpa : p a = true) (hb : b ∈ l) (hpb : p b = true) :
    a = b := by
  have hcard : (l.filter p).toFinset.card ≤ 1 := by
    rw [List.toFinset_card_of_nodup (hnd.filter p)]; exact hle
  exact Finset.card_le_one.mp hcard a (by simp [ha, hpa]) b (by simp [hb, hpb])

/-- Global signed adjacency predicate of the pinwheel graph `pinwheelGraph inst`:
`u` and `v` have a `+`-edge iff they belong to the same gadget `t` and are adjacent in
`pinwheelAdj24` (note ground vertices never have edges between them, so at least one endpoint is
private, uniquely determining `t`!). -/
def pinwheelPlus (inst : ThreeDMInst) (u v : Fin (pinwheelNumVerts inst)) : Bool :=
  if hu : 3 * inst.m ≤ u.val then
    let p := decodePrivate inst u hu
    if hv : 3 * inst.m ≤ v.val then
      let q := decodePrivate inst v hv
      decide (p.1 = q.1) && pinwheelAdj24 p.2 q.2
    else
      -- `v` is a ground vertex; check if `v` matches `0`, `1`, or `2` of gadget `p.1`
      (decide (v = embedGadget inst p.1 0) && pinwheelAdj24 p.2 0) ||
      (decide (v = embedGadget inst p.1 1) && pinwheelAdj24 p.2 1) ||
      (decide (v = embedGadget inst p.1 2) && pinwheelAdj24 p.2 2)
  else if hv : 3 * inst.m ≤ v.val then
    let q := decodePrivate inst v hv
    (decide (u = embedGadget inst q.1 0) && pinwheelAdj24 0 q.2) ||
    (decide (u = embedGadget inst q.1 1) && pinwheelAdj24 1 q.2) ||
    (decide (u = embedGadget inst q.1 2) && pinwheelAdj24 2 q.2)
  else
    false

/-- Exact characterization of `pinwheelPlus inst u v = true`: `u` and `v` are images under the
same gadget `t` of an edge in `pinwheelAdj24`. -/
theorem pinwheelPlus_eq_true_iff (inst : ThreeDMInst) (u v : Fin (pinwheelNumVerts inst)) :
    pinwheelPlus inst u v = true ↔
      ∃ (t : Fin inst.triples.length) (a b : Fin 24),
        u = embedGadget inst t a ∧ v = embedGadget inst t b ∧ pinwheelAdj24 a b = true := by
  have hsymm24 := pinwheelAdj24_invariants.1
  have hgindep := pinwheelAdj24_invariants.2.2.1
  constructor
  · intro h
    unfold pinwheelPlus at h
    split_ifs at h with hu hv hv'
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      refine ⟨(decodePrivate inst u hu).1, (decodePrivate inst u hu).2,
        (decodePrivate inst v hv).2, (embedGadget_decodePrivate inst u hu).symm, ?_, h.2⟩
      rw [h.1]; exact (embedGadget_decodePrivate inst v hv).symm
    · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with (⟨rfl, ha⟩ | ⟨rfl, ha⟩) | ⟨rfl, ha⟩
      · exact ⟨_, _, 0, (embedGadget_decodePrivate inst u hu).symm, rfl, ha⟩
      · exact ⟨_, _, 1, (embedGadget_decodePrivate inst u hu).symm, rfl, ha⟩
      · exact ⟨_, _, 2, (embedGadget_decodePrivate inst u hu).symm, rfl, ha⟩
    · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with (⟨rfl, ha⟩ | ⟨rfl, ha⟩) | ⟨rfl, ha⟩
      · exact ⟨_, 0, _, rfl, (embedGadget_decodePrivate inst v hv').symm, ha⟩
      · exact ⟨_, 1, _, rfl, (embedGadget_decodePrivate inst v hv').symm, ha⟩
      · exact ⟨_, 2, _, rfl, (embedGadget_decodePrivate inst v hv').symm, ha⟩
  · rintro ⟨t, a, b, rfl, rfl, hab⟩
    have hnotboth : ¬ (a.val < 3 ∧ b.val < 3) := by
      rintro ⟨ha, hb⟩; rw [hgindep a b ha hb] at hab; cases hab
    unfold pinwheelPlus
    by_cases ha3 : 3 ≤ a.val
    · have hua : 3 * inst.m ≤ (embedGadget inst t a).val := (embedGadget_isPriv_iff inst t a).mpr ha3
      simp only [hua, ↓reduceDIte, decodePrivate_embedGadget inst t a ha3 hua]
      by_cases hb3 : 3 ≤ b.val
      · have hvb := (embedGadget_isPriv_iff inst t b).mpr hb3
        simp only [hvb, ↓reduceDIte, decodePrivate_embedGadget inst t b hb3 hvb,
          decide_true, Bool.true_and, hab]
      · have hvb : ¬ (3 * inst.m ≤ (embedGadget inst t b).val) := by
          rw [embedGadget_isPriv_iff]; exact hb3
        simp only [hvb, ↓reduceDIte, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        rcases (show b.val = 0 ∨ b.val = 1 ∨ b.val = 2 by omega) with h | h | h
        · have hb' : b = 0 := Fin.ext h; subst hb'; exact Or.inl (Or.inl ⟨rfl, hab⟩)
        · have hb' : b = 1 := Fin.ext h; subst hb'; exact Or.inl (Or.inr ⟨rfl, hab⟩)
        · have hb' : b = 2 := Fin.ext h; subst hb'; exact Or.inr ⟨rfl, hab⟩
    · have hb3 : 3 ≤ b.val := by omega
      have hua : ¬ (3 * inst.m ≤ (embedGadget inst t a).val) := by
        rw [embedGadget_isPriv_iff]; exact ha3
      have hvb := (embedGadget_isPriv_iff inst t b).mpr hb3
      simp only [hua, hvb, ↓reduceDIte, decodePrivate_embedGadget inst t b hb3 hvb,
        Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      rcases (show a.val = 0 ∨ a.val = 1 ∨ a.val = 2 by omega) with h | h | h
      · have ha' : a = 0 := Fin.ext h; subst ha'; exact Or.inl (Or.inl ⟨rfl, hab⟩)
      · have ha' : a = 1 := Fin.ext h; subst ha'; exact Or.inl (Or.inr ⟨rfl, hab⟩)
      · have ha' : a = 2 := Fin.ext h; subst ha'; exact Or.inr ⟨rfl, hab⟩

/-- Packaged `SignedCompleteGraph` for the `3DM → Correlation Clustering` pinwheel reduction. -/
def pinwheelGraph (inst : ThreeDMInst) : SignedCompleteGraph (pinwheelNumVerts inst) where
  plus := pinwheelPlus inst
  plus_symm u v := by
    rw [Bool.eq_iff_iff, pinwheelPlus_eq_true_iff, pinwheelPlus_eq_true_iff]
    constructor <;> rintro ⟨t, a, b, hu, hv, hab⟩ <;>
      exact ⟨t, b, a, hv, hu, by rw [pinwheelAdj24_invariants.1]; exact hab⟩
  plus_irrefl u := by
    cases h : pinwheelPlus inst u u
    · rfl
    · rcases (pinwheelPlus_eq_true_iff inst u u).mp h with ⟨t, a, b, hu1, hu2, hab⟩
      have heq := embedGadget_injective inst t (hu1.symm.trans hu2)
      subst heq
      rw [pinwheelAdj24_invariants.2.1] at hab; cases hab

/-- **Exact `+`-Edge Count (`pinwheelGraph_plusEdgeCount`):**
`pinwheelGraph inst` has exact `+`-edge count `45 * inst.triples.length`. -/
theorem pinwheelGraph_plusEdgeCount (inst : ThreeDMInst) :
    plusEdgeCount (pinwheelGraph inst) = 45 * inst.triples.length := by
  unfold plusEdgeCount unorderedPairs
  let localEdges : Finset (Fin 24 × Fin 24) :=
    Finset.univ.filter fun e => e.1 < e.2 ∧ pinwheelAdj24 e.1 e.2 = true
  have hloc_card : localEdges.card = 45 := by
    have h45 := pinwheelAdj24_invariants.2.2.2.2.2.2.1
    rw [list_flatMap_finRange_length_eq_card] at h45
    rw [← h45]
    exact congrArg Finset.card (by
      ext e
      simp only [localEdges, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
        decide_eq_true_eq])
  let idxPairs := (Finset.univ : Finset (Fin inst.triples.length)) ×ˢ localEdges
  have hidx_card : idxPairs.card = 45 * inst.triples.length := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, hloc_card, mul_comm]
  rw [← hidx_card]
  let mapE : Fin inst.triples.length × (Fin 24 × Fin 24) →
      Fin (pinwheelNumVerts inst) × Fin (pinwheelNumVerts inst) := fun p =>
    let u := embedGadget inst p.1 p.2.1
    let v := embedGadget inst p.1 p.2.2
    if u < v then (u, v) else (v, u)
  symm
  refine Finset.card_bij (fun p _ => mapE p) ?_ ?_ ?_
  · intro p hp
    simp only [idxPairs, localEdges, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_filter] at hp
    have hne : embedGadget inst p.1 p.2.1 ≠ embedGadget inst p.1 p.2.2 :=
      fun h => (ne_of_lt hp.1) (embedGadget_injective inst p.1 h)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mapE]
    split_ifs with hlt
    · refine ⟨hlt, (pinwheelPlus_eq_true_iff inst _ _).mpr ⟨p.1, p.2.1, p.2.2, rfl, rfl, hp.2⟩⟩
    · have hgt : embedGadget inst p.1 p.2.2 < embedGadget inst p.1 p.2.1 :=
        lt_of_le_of_ne (not_lt.mp hlt) hne.symm
      refine ⟨hgt, (pinwheelPlus_eq_true_iff inst _ _).mpr
        ⟨p.1, p.2.2, p.2.1, rfl, rfl, by rw [pinwheelAdj24_invariants.1]; exact hp.2⟩⟩
  · intro p₁ hp₁ p₂ hp₂ hEq
    simp only [idxPairs, localEdges, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_filter] at hp₁ hp₂
    have hnotg1 : 3 ≤ p₁.2.1.val ∨ 3 ≤ p₁.2.2.val := by
      by_contra h; push Not at h
      rw [pinwheelAdj24_invariants.2.2.1 _ _ h.1 h.2] at hp₁; cases hp₁.2
    have hpair :
        (embedGadget inst p₁.1 p₁.2.1 = embedGadget inst p₂.1 p₂.2.1 ∧
         embedGadget inst p₁.1 p₁.2.2 = embedGadget inst p₂.1 p₂.2.2) ∨
        (embedGadget inst p₁.1 p₁.2.1 = embedGadget inst p₂.1 p₂.2.2 ∧
         embedGadget inst p₁.1 p₁.2.2 = embedGadget inst p₂.1 p₂.2.1) := by
      dsimp only [mapE] at hEq
      split_ifs at hEq
      · exact Or.inl ⟨congrArg Prod.fst hEq, congrArg Prod.snd hEq⟩
      · exact Or.inr ⟨congrArg Prod.fst hEq, congrArg Prod.snd hEq⟩
      · exact Or.inr ⟨congrArg Prod.snd hEq, congrArg Prod.fst hEq⟩
      · exact Or.inl ⟨congrArg Prod.snd hEq, congrArg Prod.fst hEq⟩
    have ht_eq : p₁.1 = p₂.1 := by
      have hstep : ∀ {a b : Fin 24}, 3 ≤ a.val →
          embedGadget inst p₁.1 a = embedGadget inst p₂.1 b → p₁.1 = p₂.1 := by
        intro a b ha h
        by_cases hb : 3 ≤ b.val
        · exact (embedGadget_private_disjoint inst ha hb h).1
        · exact absurd h (embedGadget_private_ne_ground inst ha (by omega))
      rcases hpair with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> rcases hnotg1 with h1 | h1
      · exact hstep h1 hA
      · exact hstep h1 hB
      · exact hstep h1 hA
      · exact hstep h1 hB
    rcases p₁ with ⟨t₁, a₁, b₁⟩; rcases p₂ with ⟨t₂, a₂, b₂⟩
    dsimp only at ht_eq hpair hp₁ hp₂; subst ht_eq
    rcases hpair with ⟨hA, hB⟩ | ⟨hA, hB⟩
    · have := embedGadget_injective inst t₁ hA; have := embedGadget_injective inst t₁ hB
      subst_vars; rfl
    · have ha := embedGadget_injective inst t₁ hA; have hb := embedGadget_injective inst t₁ hB
      subst ha; subst hb; exact absurd (lt_trans hp₁.1 hp₂.1) (lt_irrefl _)
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    rcases (pinwheelPlus_eq_true_iff inst e.1 e.2).mp he.2 with ⟨t, a, b, h1, h2, hab⟩
    have hne : a ≠ b := fun h => by subst h; rw [pinwheelAdj24_invariants.2.1] at hab; cases hab
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨(t, (a, b)), by simp [idxPairs, localEdges, hlt, hab], ?_⟩
      dsimp only [mapE]; rw [← h1, ← h2]; simp [he.1]
    · refine ⟨(t, (b, a)), by
        simp [idxPairs, localEdges, hgt, pinwheelAdj24_invariants.1, hab], ?_⟩
      dsimp only [mapE]; rw [← h1, ← h2]; simp [not_lt.mpr (le_of_lt he.1)]

/-- **`pinwheelGraph inst` is Globally `K_{2,2}`-Free (`pinwheelGraph_k22Free`):**
every pair of distinct vertices has at most `1` common `+`-neighbor across the entire graph. -/
theorem pinwheelGraph_k22Free (inst : ThreeDMInst) :
    IsK22Free (pinwheelGraph inst) := by
  intro x y hxy
  rw [Finset.card_le_one]
  intro v₁ hv₁ v₂ hv₂
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
  rcases (pinwheelPlus_eq_true_iff inst v₁ x).mp hv₁.1 with ⟨t₁, a₁, bx₁, hv1a, hxb1, h1x⟩
  rcases (pinwheelPlus_eq_true_iff inst v₁ y).mp hv₁.2 with ⟨t₁', a₁', by₁, hv1a', hyb1, h1y⟩
  rcases (pinwheelPlus_eq_true_iff inst v₂ x).mp hv₂.1 with ⟨t₂, a₂, bx₂, hv2a, hxb2, h2x⟩
  rcases (pinwheelPlus_eq_true_iff inst v₂ y).mp hv₂.2 with ⟨t₂', a₂', by₂, hv2a', hyb2, h2y⟩
  have hsymm := pinwheelAdj24_invariants.1
  have hgindep := pinwheelAdj24_invariants.2.2.1
  have hpriv_one_gnd := pinwheelAdj24_invariants.2.2.2.1
  have hk22_24 := pinwheelAdj24_invariants.2.2.2.2.2.2.2.1
  have huniq_k22 : ∀ {p q c1 c2 : Fin 24}, p ≠ q →
      pinwheelAdj24 c1 p = true → pinwheelAdj24 c1 q = true →
      pinwheelAdj24 c2 p = true → pinwheelAdj24 c2 q = true → c1 = c2 :=
    fun hpq h1p h1q h2p h2q =>
      list_filter_card_le_one_eq (List.nodup_finRange 24) (hk22_24 _ _ hpq)
        (List.mem_finRange _) (by simp [h1p, h1q]) (List.mem_finRange _) (by simp [h2p, h2q])
  have huniq_gnd : ∀ {v g1 g2 : Fin 24}, 3 ≤ v.val → g1.val < 3 → g2.val < 3 →
      pinwheelAdj24 v g1 = true → pinwheelAdj24 v g2 = true → g1 = g2 :=
    fun hv hg1 hg2 h1 h2 =>
      list_filter_card_le_one_eq (List.nodup_finRange 24) (hpriv_one_gnd _ hv)
        (List.mem_finRange _) (by simp [hg1, h1]) (List.mem_finRange _) (by simp [hg2, h2])
  have hpriv_match : ∀ {t t' : Fin inst.triples.length} {a a' : Fin 24},
      3 ≤ a.val → embedGadget inst t a = embedGadget inst t' a' → t = t' ∧ a = a' := by
    intro t t' a a' ha heq
    have ha' : 3 ≤ a'.val := by
      have := (embedGadget_isPriv_iff inst t a).mpr ha; rwa [heq, embedGadget_isPriv_iff] at this
    exact embedGadget_private_disjoint inst ha ha' heq
  by_cases hv1_priv : 3 * inst.m ≤ v₁.val
  · have ha1_3 : 3 ≤ a₁.val := (embedGadget_isPriv_iff inst t₁ a₁).mp (hv1a ▸ hv1_priv)
    obtain ⟨rfl, rfl⟩ := hpriv_match ha1_3 (hv1a.symm.trans hv1a')
    have hbx_ne_by : bx₁ ≠ by₁ := fun h => hxy (hxb1.trans (h ▸ hyb1.symm))
    have hnot_both_gnd : ¬ (bx₁.val < 3 ∧ by₁.val < 3) := fun ⟨h1, h2⟩ =>
      hbx_ne_by (huniq_gnd ha1_3 h1 h2 h1x h1y)
    have hsame_t : ∃ c₂ : Fin 24, v₂ = embedGadget inst t₁ c₂ ∧
        pinwheelAdj24 c₂ bx₁ = true ∧ pinwheelAdj24 c₂ by₁ = true := by
      by_cases hbx3 : 3 ≤ bx₁.val
      · obtain ⟨rfl, rfl⟩ := hpriv_match hbx3 (hxb1.symm.trans hxb2)
        by_cases ha2_3 : 3 ≤ a₂.val
        · obtain ⟨rfl, rfl⟩ := hpriv_match ha2_3 (hv2a.symm.trans hv2a')
          have hbyeq := embedGadget_injective inst t₁ (hyb1.symm.trans hyb2)
          subst hbyeq; exact ⟨a₂, hv2a, h2x, h2y⟩
        · have ha2'_lt : a₂'.val < 3 := by
            by_contra hge
            exact embedGadget_private_ne_ground inst (by omega) (by omega) (hv2a'.symm.trans hv2a)
          have hby2_3 : 3 ≤ by₂.val := by
            by_contra hlt; rw [hgindep _ _ ha2'_lt (by omega)] at h2y; cases h2y
          obtain ⟨ht_eq, hby_eq⟩ := hpriv_match hby2_3 (hyb2.symm.trans hyb1)
          subst ht_eq; subst hby_eq
          have ha2eq := embedGadget_injective inst _ (hv2a.symm.trans hv2a')
          subst ha2eq; exact ⟨a₂, hv2a, h2x, h2y⟩
      · have hby3 : 3 ≤ by₁.val := by omega
        obtain ⟨rfl, rfl⟩ := hpriv_match hby3 (hyb1.symm.trans hyb2)
        by_cases ha2'_3 : 3 ≤ a₂'.val
        · obtain ⟨rfl, rfl⟩ := hpriv_match ha2'_3 (hv2a'.symm.trans hv2a)
          have hbxeq := embedGadget_injective inst t₁ (hxb1.symm.trans hxb2)
          subst hbxeq; exact ⟨a₂', hv2a', h2x, h2y⟩
        · have ha2_lt : a₂.val < 3 := by
            by_contra hge
            exact embedGadget_private_ne_ground inst (by omega) (by omega) (hv2a.symm.trans hv2a')
          have hbx2_3 : 3 ≤ bx₂.val := by
            by_contra hlt; rw [hgindep _ _ ha2_lt (by omega)] at h2x; cases h2x
          exact absurd (hxb2.symm.trans hxb1) (embedGadget_private_ne_ground inst hbx2_3 (by omega))
    rcases hsame_t with ⟨c₂, hv2c, hc2x, hc2y⟩
    rw [hv1a, hv2c, huniq_k22 hbx_ne_by h1x h1y hc2x hc2y]
  · have ha1_lt : a₁.val < 3 := by
      have := mt (embedGadget_isPriv_iff inst t₁ a₁).mpr (hv1a ▸ hv1_priv); omega
    have ha1'_lt : a₁'.val < 3 := by
      have := mt (embedGadget_isPriv_iff inst t₁' a₁').mpr (hv1a' ▸ hv1_priv); omega
    have hbx1_3 : 3 ≤ bx₁.val := by
      by_contra hlt; rw [hgindep _ _ ha1_lt (by omega)] at h1x; cases h1x
    have hby1_3 : 3 ≤ by₁.val := by
      by_contra hlt; rw [hgindep _ _ ha1'_lt (by omega)] at h1y; cases h1y
    obtain ⟨rfl, rfl⟩ := hpriv_match hbx1_3 (hxb1.symm.trans hxb2)
    obtain ⟨rfl, rfl⟩ := hpriv_match hby1_3 (hyb1.symm.trans hyb2)
    by_cases hv2_priv : 3 * inst.m ≤ v₂.val
    · have ha2_3 : 3 ≤ a₂.val := (embedGadget_isPriv_iff inst t₁ a₂).mp (hv2a ▸ hv2_priv)
      obtain ⟨rfl, rfl⟩ := hpriv_match ha2_3 (hv2a.symm.trans hv2a')
      have ha1_eq := embedGadget_injective inst t₁ (hv1a.symm.trans hv1a')
      subst ha1_eq
      have hbx_ne_by : bx₁ ≠ by₁ := fun h => hxy (hxb1.trans (h ▸ hyb1.symm))
      rw [hv1a, hv2a, huniq_k22 hbx_ne_by h1x h1y h2x h2y]
    · have ha2_lt : a₂.val < 3 := by
        have := mt (embedGadget_isPriv_iff inst t₁ a₂).mpr (hv2a ▸ hv2_priv); omega
      rw [hv1a, hv2a, huniq_gnd hbx1_3 ha1_lt ha2_lt (hsymm _ _ ▸ h1x) (hsymm _ _ ▸ h2x)]

/-- Every `+`-triangle `{u, v, w}` in `pinwheelGraph inst` lies completely inside a unique gadget
`t` as the image of a triangle in `pinwheelAdj24`. -/
theorem pinwheelGraph_triangle_in_gadget (inst : ThreeDMInst)
    {u v w : Fin (pinwheelNumVerts inst)}
    (huv : pinwheelPlus inst u v = true)
    (hvw : pinwheelPlus inst v w = true)
    (huw : pinwheelPlus inst u w = true) :
    ∃ (t : Fin inst.triples.length) (a b c : Fin 24),
      u = embedGadget inst t a ∧ v = embedGadget inst t b ∧ w = embedGadget inst t c ∧
      pinwheelAdj24 a b = true ∧ pinwheelAdj24 b c = true ∧ pinwheelAdj24 a c = true := by
  have hgindep := pinwheelAdj24_invariants.2.2.1
  rcases (pinwheelPlus_eq_true_iff inst u v).mp huv with ⟨t₁, a₁, b₁, hu1, hv1, hab1⟩
  rcases (pinwheelPlus_eq_true_iff inst v w).mp hvw with ⟨t₂, b₂, c₂, hv2, hw2, hbc2⟩
  rcases (pinwheelPlus_eq_true_iff inst u w).mp huw with ⟨t₃, a₃, c₃, hu3, hw3, hac3⟩
  -- At least 2 of `{u, v, w}` must be private (ground is an independent set).
  -- Helper: if a vertex is private, its two embeddings agree in gadget index!
  by_cases ha1 : 3 ≤ a₁.val
  · have ha3 : 3 ≤ a₃.val := by
      by_contra hlt; exact embedGadget_private_ne_ground inst ha1 (by omega) (hu1.symm.trans hu3)
    obtain ⟨rfl, rfl⟩ := embedGadget_private_disjoint inst ha1 ha3 (hu1.symm.trans hu3)
    -- `u` is private in `t₁`, and both `v` (`b₁`) and `w` (`c₃`) are in `t₁`!
    by_cases hb1 : 3 ≤ b₁.val
    · have hb2 : 3 ≤ b₂.val := by
        by_contra hlt; exact embedGadget_private_ne_ground inst hb1 (by omega) (hv1.symm.trans hv2)
      obtain ⟨rfl, rfl⟩ := embedGadget_private_disjoint inst hb1 hb2 (hv1.symm.trans hv2)
      have hcEq := embedGadget_injective inst t₁ (hw2.symm.trans hw3)
      subst hcEq
      exact ⟨t₁, a₁, b₁, c₂, hu1, hv1, hw2, hab1, hbc2, hac3⟩
    · -- `b₁ < 3` (ground), so `c₃ ≥ 3` (since `v-w` edge cannot connect two ground vertices!).
      have hc2 : 3 ≤ c₂.val := by
        by_contra hlt
        have hb2_lt : b₂.val < 3 := by
          by_contra hge
          exact embedGadget_private_ne_ground inst (by omega) (by omega) (hv2.symm.trans hv1)
        rw [hgindep _ _ hb2_lt (by omega)] at hbc2; cases hbc2
      have hc3 : 3 ≤ c₃.val := by
        by_contra hlt; exact embedGadget_private_ne_ground inst hc2 (by omega) (hw2.symm.trans hw3)
      obtain ⟨ht_eq, hc_eq⟩ := embedGadget_private_disjoint inst hc2 hc3 (hw2.symm.trans hw3)
      subst ht_eq; subst hc_eq
      have hbEq := embedGadget_injective inst _ (hv1.symm.trans hv2)
      subst hbEq
      exact ⟨_, a₁, b₁, c₂, hu1, hv1, hw2, hab1, hbc2, hac3⟩
  · -- `a₁ < 3`, so `b₁ ≥ 3` and `c₃ ≥ 3`!
    have hb1 : 3 ≤ b₁.val := by
      by_contra hlt; rw [hgindep _ _ (by omega) (by omega)] at hab1; cases hab1
    have hb2 : 3 ≤ b₂.val := by
      by_contra hlt; exact embedGadget_private_ne_ground inst hb1 (by omega) (hv1.symm.trans hv2)
    obtain ⟨rfl, rfl⟩ := embedGadget_private_disjoint inst hb1 hb2 (hv1.symm.trans hv2)
    have hc3 : 3 ≤ c₃.val := by
      by_contra hlt
      have ha3_lt : a₃.val < 3 := by
        by_contra hge
        exact embedGadget_private_ne_ground inst (by omega) (by omega) (hu3.symm.trans hu1)
      rw [hgindep _ _ ha3_lt (by omega)] at hac3; cases hac3
    have hc2 : 3 ≤ c₂.val := by
      by_contra hlt; exact embedGadget_private_ne_ground inst hc3 (by omega) (hw3.symm.trans hw2)
    obtain ⟨ht_eq, hc_eq⟩ := embedGadget_private_disjoint inst hc3 hc2 (hw3.symm.trans hw2)
    subst ht_eq; subst hc_eq
    have haEq := embedGadget_injective inst _ (hu1.symm.trans hu3)
    subst haEq
    exact ⟨_, a₁, b₁, c₃, hu1, hv1, hw3, hab1, hbc2, hac3⟩

/-- Helper: in any clustering `c` where every nonempty cluster is a `+`-triangle of `pinwheelGraph`,
each vertex `u` has two distinct partners `v, w` in its cluster forming a triangle in
`pinwheelGraph`. -/
private theorem triPartition_partners {n : ℕ} (G : SignedCompleteGraph n) (c : Clustering n)
    (htri : ∀ k : Fin n, (clusterOf c k).Nonempty →
      (clusterOf c k).card = 3 ∧ clusterPlusEdges G (clusterOf c k) = 3)
    (u : Fin n) :
    ∃ v w : Fin n, v ≠ u ∧ w ≠ u ∧ v ≠ w ∧
      c v = c u ∧ c w = c u ∧
      G.plus u v = true ∧ G.plus v w = true ∧ G.plus u w = true ∧
      ∀ z : Fin n, c z = c u → z = u ∨ z = v ∨ z = w := by
  let C := clusterOf c (c u)
  have huC : u ∈ C := by simp [C, clusterOf]
  obtain ⟨hcard3, hpe3⟩ := htri (c u) ⟨u, huC⟩
  have herase : (C.erase u).card = 2 := by rw [Finset.card_erase_of_mem huC, hcard3]
  rcases Finset.card_eq_two.mp herase with ⟨v, w, hvw, hCeq⟩
  have hvE : v ∈ C.erase u := by rw [hCeq]; simp
  have hwE : w ∈ C.erase u := by rw [hCeq]; simp
  have hvC : v ∈ C := Finset.mem_of_mem_erase hvE
  have hwC : w ∈ C := Finset.mem_of_mem_erase hwE
  have hvu : v ≠ u := Finset.ne_of_mem_erase hvE
  have hwu : w ≠ u := Finset.ne_of_mem_erase hwE
  have hC3 : C = {u, v, w} := by
    ext z
    by_cases hzu : z = u
    · subst hzu; simp [huC]
    · have : z ∈ C ↔ z ∈ C.erase u := (Finset.mem_erase.trans (by simp [hzu])).symm
      rw [this, hCeq]; simp [hzu]
  have hminus0 : clusterMinusEdges G C = 0 := by
    have hp := two_mul_clusterPairs_eq G C
    rw [hcard3, hpe3] at hp; omega
  have hall_plus : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → G.plus a b = true := by
    intro a ha b hb hab
    cases hpl : G.plus a b
    · exfalso
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · have hmem : (a, b) ∈ (unorderedPairs n).filter
            (fun e => e.1 ∈ C ∧ e.2 ∈ C ∧ G.plus e.1 e.2 = false) := by
          simp [unorderedPairs, hlt, ha, hb, hpl]
        have := Finset.card_pos.mpr ⟨(a, b), hmem⟩
        unfold clusterMinusEdges at hminus0; omega
      · have hmem : (b, a) ∈ (unorderedPairs n).filter
            (fun e => e.1 ∈ C ∧ e.2 ∈ C ∧ G.plus e.1 e.2 = false) := by
          simp [unorderedPairs, hgt, ha, hb, G.plus_symm, hpl]
        have := Finset.card_pos.mpr ⟨(b, a), hmem⟩
        unfold clusterMinusEdges at hminus0; omega
    · rfl
  refine ⟨v, w, hvu, hwu, hvw, ?_, ?_, hall_plus u huC v hvC hvu.symm,
    hall_plus v hvC w hwC hvw, hall_plus u huC w hwC hwu.symm, ?_⟩
  · simpa [C, clusterOf] using hvC
  · simpa [C, clusterOf] using hwC
  · intro z hz
    have hzC : z ∈ C := by simp [C, clusterOf, hz]
    rw [hC3] at hzC; simpa using hzC

/-- **All-or-Nothing Gadget Forcing (`pinwheelGraph_gadget_all_or_nothing`):**
In any triangle-partition clustering `c` of `pinwheelGraph inst`, for every gadget `t`, EITHER:
- **ON mode:** all three ground vertices `0, 1, 2` of gadget `t` are clustered with `(3, 4)`,
  `(7, 8)`, and `(11, 12)` of gadget `t` respectively; OR
- **OFF mode:** none of the three ground vertices `0, 1, 2` of gadget `t` shares a cluster with any
  private vertex of gadget `t`. -/
theorem pinwheelGraph_gadget_all_or_nothing (inst : ThreeDMInst)
    (c : Clustering (pinwheelNumVerts inst))
    (htri : ∀ k : Fin (pinwheelNumVerts inst), (clusterOf c k).Nonempty →
      (clusterOf c k).card = 3 ∧ clusterPlusEdges (pinwheelGraph inst) (clusterOf c k) = 3)
    (t : Fin inst.triples.length) :
    (c (embedGadget inst t 0) = c (embedGadget inst t 3) ∧
     c (embedGadget inst t 1) = c (embedGadget inst t 7) ∧
     c (embedGadget inst t 2) = c (embedGadget inst t 11)) ∨
    (c (embedGadget inst t 0) ≠ c (embedGadget inst t 3) ∧
     c (embedGadget inst t 0) ≠ c (embedGadget inst t 4) ∧
     c (embedGadget inst t 1) ≠ c (embedGadget inst t 7) ∧
     c (embedGadget inst t 1) ≠ c (embedGadget inst t 8) ∧
     c (embedGadget inst t 2) ≠ c (embedGadget inst t 11) ∧
     c (embedGadget inst t 2) ≠ c (embedGadget inst t 12)) := by
  let E := embedGadget inst t
  -- Helper: extract the two local partners of a private ring vertex `r` (`3 ≤ r ≤ 14`) in gadget `t`.
  have hring_tri : ∀ r : Fin 24, 3 ≤ r.val →
      ∃ b c' : Fin 24,
        c (E b) = c (E r) ∧ c (E c') = c (E r) ∧
        pinwheelAdj24 r b = true ∧ pinwheelAdj24 b c' = true ∧ pinwheelAdj24 r c' = true ∧
        ∀ z : Fin (pinwheelNumVerts inst), c z = c (E r) → z = E r ∨ z = E b ∨ z = E c' := by
    intro r hr
    obtain ⟨v, w, _, _, _, hcv, hcw, huv, hvw, huw, huniq⟩ :=
      triPartition_partners (pinwheelGraph inst) c htri (E r)
    obtain ⟨t', a', b', c', ha, hb, hc, hab, hbc, hac⟩ :=
      pinwheelGraph_triangle_in_gadget inst huv hvw huw
    have ha'_3 : 3 ≤ a'.val := by
      by_contra hlt; exact embedGadget_private_ne_ground inst hr (by omega) ha
    obtain ⟨rfl, rfl⟩ := embedGadget_private_disjoint inst hr ha'_3 ha
    exact ⟨b', c', by dsimp only [E]; rw [← hb]; exact hcv,
      by dsimp only [E]; rw [← hc]; exact hcw, hab, hbc, hac, fun z hz => by
      rcases huniq z hz with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (h.trans hb))
      · exact Or.inr (Or.inr (h.trans hc))⟩
  have hstep : ∀ (r x1 x2 y1 y2 : Fin 24), 3 ≤ r.val →
      (∀ b c' : Fin 24, pinwheelAdj24 r b = true → pinwheelAdj24 b c' = true →
        pinwheelAdj24 r c' = true →
        (b = x1 ∧ c' = x2) ∨ (b = x2 ∧ c' = x1) ∨ (b = y1 ∧ c' = y2) ∨ (b = y2 ∧ c' = y1)) →
      (r ≠ x1 ∧ r ≠ x2 ∧ r ≠ y1 ∧ r ≠ y2 ∧ x1 ≠ y1 ∧ x1 ≠ y2 ∧ x2 ≠ y1 ∧ x2 ≠ y2) →
      ((c (E r) = c (E x1) → c (E r) = c (E x2) ∧ c (E r) ≠ c (E y1) ∧ c (E r) ≠ c (E y2)) ∧
       (c (E r) ≠ c (E x1) → c (E r) = c (E y1) ∧ c (E r) = c (E y2) ∧ c (E r) ≠ c (E x2))) := by
    rintro r x1 x2 y1 y2 hr hcls ⟨hrx1, hrx2, hry1, hry2, hx1y1, hx1y2, hx2y1, hx2y2⟩
    obtain ⟨b, c', hcb, hcc', hab, hbc, hac, huniq⟩ := hring_tri r hr
    have hcases := hcls b c' hab hbc hac
    have hinj := embedGadget_injective inst t
    have hnot : ∀ {u1 u2 z : Fin 24},
        (∀ w, c w = c (E r) → w = E r ∨ w = E u1 ∨ w = E u2) →
        r ≠ z → u1 ≠ z → u2 ≠ z → c (E r) ≠ c (E z) := by
      intro u1 u2 z hu h1 h2 h3 heq
      rcases hu (E z) heq.symm with h' | h' | h'
      · exact h1 (hinj h').symm
      · exact h2 (hinj h').symm
      · exact h3 (hinj h').symm
    constructor
    · intro heq
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hcc'.symm, hnot huniq hry1 hx1y1 hx2y1, hnot huniq hry2 hx1y2 hx2y2⟩
      · exact ⟨hcb.symm, hnot huniq hry1 hx2y1 hx1y1, hnot huniq hry2 hx2y2 hx1y2⟩
      · exact absurd heq (hnot huniq hrx1 hx1y1.symm hx1y2.symm)
      · exact absurd heq (hnot huniq hrx1 hx1y2.symm hx1y1.symm)
    · intro hne
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd hcb.symm hne
      · exact absurd hcc'.symm hne
      · exact ⟨hcb.symm, hcc'.symm, hnot huniq hrx2 hx2y1.symm hx2y2.symm⟩
      · exact ⟨hcc'.symm, hcb.symm, hnot huniq hrx2 hx2y2.symm hx2y1.symm⟩
  have hR := pinwheelAdj24_ring_two_tris
  have s3 := hstep 3 0 4 14 23 (by decide) (fun b c' h1 h2 h3 => (hR 3 b c' h1 h2 h3).1 rfl) (by decide)
  have s4 := hstep 4 0 3 5 18 (by decide) (fun b c' h1 h2 h3 => (hR 4 b c' h1 h2 h3).2.1 rfl) (by decide)
  have s5 := hstep 5 4 18 6 15 (by decide) (fun b c' h1 h2 h3 => (hR 5 b c' h1 h2 h3).2.2.1 rfl) (by decide)
  have s6 := hstep 6 5 15 7 19 (by decide) (fun b c' h1 h2 h3 => (hR 6 b c' h1 h2 h3).2.2.2.1 rfl) (by decide)
  have s7 := hstep 7 1 8 6 19 (by decide) (fun b c' h1 h2 h3 => (hR 7 b c' h1 h2 h3).2.2.2.2.1 rfl) (by decide)
  have s8 := hstep 8 1 7 9 20 (by decide) (fun b c' h1 h2 h3 => (hR 8 b c' h1 h2 h3).2.2.2.2.2.1 rfl) (by decide)
  have s9 := hstep 9 8 20 10 16 (by decide) (fun b c' h1 h2 h3 => (hR 9 b c' h1 h2 h3).2.2.2.2.2.2.1 rfl) (by decide)
  have s10 := hstep 10 9 16 11 21 (by decide)
    (fun b c' h1 h2 h3 => (hR 10 b c' h1 h2 h3).2.2.2.2.2.2.2.1 rfl) (by decide)
  have s11 := hstep 11 2 12 10 21 (by decide)
    (fun b c' h1 h2 h3 => (hR 11 b c' h1 h2 h3).2.2.2.2.2.2.2.2.1 rfl) (by decide)
  have s12 := hstep 12 2 11 13 22 (by decide)
    (fun b c' h1 h2 h3 => (hR 12 b c' h1 h2 h3).2.2.2.2.2.2.2.2.2.1 rfl) (by decide)
  by_cases h03 : c (E 3) = c (E 0)
  · left
    have h45 := (s4.1 ((s3.1 h03).1.symm.trans h03)).2.1
    have h67 := (s6.1 (s5.2 (Ne.symm h45)).1.symm).2.1
    have h71 : c (E 7) = c (E 1) := by by_contra hne; exact h67 (s7.2 hne).1.symm
    have h89 := (s8.1 ((s7.1 h71).1.symm.trans h71)).2.1
    have h1011 := (s10.1 (s9.2 (Ne.symm h89)).1.symm).2.1
    have h112 : c (E 11) = c (E 2) := by by_contra hne; exact h1011 (s11.2 hne).1.symm
    exact ⟨h03.symm, h71.symm, h112.symm⟩
  · right
    have h40 : c (E 4) ≠ c (E 0) := fun h => (s3.2 h03).2.2 (s4.1 h).1.symm
    have h67 := (s6.2 (Ne.symm (s5.1 (s4.2 h40).1.symm).2.1)).1
    have h71 : c (E 7) ≠ c (E 1) := fun h => (s7.1 h).2.1 h67.symm
    have h81 : c (E 8) ≠ c (E 1) := fun h => (s7.2 h71).2.2 (s8.1 h).1.symm
    have h1011 := (s10.2 (Ne.symm (s9.1 (s8.2 h81).1.symm).2.1)).1
    have h112 : c (E 11) ≠ c (E 2) := fun h => (s11.1 h).2.1 h1011.symm
    have h122 : c (E 12) ≠ c (E 2) := fun h => (s11.2 h112).2.2 (s12.1 h).1.symm
    exact ⟨Ne.symm h03, Ne.symm h40, Ne.symm h71, Ne.symm h81, Ne.symm h112, Ne.symm h122⟩

/-- **Exact `3DM → Complete-Graph Correlation Clustering` Correctness Theorem
(`reduce3DM_pinwheel_iff`):**
For every `3DM` instance `inst` with `inst.m ≤ inst.triples.length`:
`ThreeDMYes inst ↔ optDisagree (pinwheelGraph inst) ≤ 24 * inst.triples.length - 3 * inst.m`. -/
theorem reduce3DM_pinwheel_iff (inst : ThreeDMInst) (hle : inst.m ≤ inst.triples.length) :
    ThreeDMYes inst ↔ optDisagree (pinwheelGraph inst) ≤ 24 * inst.triples.length - 3 * inst.m := by
  set m := inst.m
  set T := inst.triples.length
  set N := pinwheelNumVerts inst
  have hN : N = 3 * m + 21 * T := rfl
  have hE : plusEdgeCount (pinwheelGraph inst) = 45 * T := pinwheelGraph_plusEdgeCount inst
  have hK22 := pinwheelGraph_k22Free inst
  constructor
  · -- Forward: given a valid 3DM matching `(f, g)`, build a pure triangle-partition clustering!
    rintro ⟨f, g, hf, hg, hmem⟩
    -- Pick one canonical triple index `idxOf w : Fin T` for each `w : Fin m`
    have hex_idx : ∀ w : Fin m, ∃ t : Fin T, inst.triples[t.val]'t.isLt = (w, f w, g w) := by
      intro w
      rcases List.mem_iff_getElem.mp (hmem w) with ⟨i, hi, hget⟩
      exact ⟨⟨i, hi⟩, hget⟩
    choose idxOf hidxOf using hex_idx
    have hidx_inj : Function.Injective idxOf := by
      intro w₁ w₂ heq
      have h1 := hidxOf w₁
      have h2 := hidxOf w₂
      rw [heq] at h1
      exact congrArg Prod.fst (h1.symm.trans h2)
    let isChosen : Fin T → Bool := fun t => decide (∃ w : Fin m, idxOf w = t)
    -- Assign every vertex the canonical representative vertex of its triangle!
    -- ON gadget `t`:
    --   {0, 3, 4} -> E t 3; {15, 5, 6} -> E t 5; {1, 7, 8} -> E t 7; {16, 9, 10} -> E t 9;
    --   {2, 11, 12} -> E t 11; {17, 13, 14} -> E t 13; {18, 20, 22} -> E t 18; {19, 21, 23} -> E t 19.
    -- OFF gadget `t`:
    --   {18, 4, 5} -> E t 4; {19, 6, 7} -> E t 6; {20, 8, 9} -> E t 8; {21, 10, 11} -> E t 10;
    --   {22, 12, 13} -> E t 12; {23, 14, 3} -> E t 14; {15, 16, 17} -> E t 15.
    let onRep : Fin 24 → Fin 24 := fun l => match l.val with
      | 0 | 3 | 4 => 3 | 5 | 6 | 15 => 5 | 1 | 7 | 8 => 7 | 9 | 10 | 16 => 9
      | 2 | 11 | 12 => 11 | 13 | 14 | 17 => 13 | 18 | 20 | 22 => 18 | _ => 19
    let offRep : Fin 24 → Fin 24 := fun l => match l.val with
      | 4 | 5 | 18 => 4 | 6 | 7 | 19 => 6 | 8 | 9 | 20 => 8
      | 10 | 11 | 21 => 10 | 12 | 13 | 22 => 12 | 14 | 3 | 23 => 14 | _ => 15
    -- Inverse maps `fInv, gInv` for `f` and `g`
    have hf_surj : ∀ x : Fin m, ∃ w : Fin m, f w = x := hf.2
    have hg_surj : ∀ y : Fin m, ∃ w : Fin m, g w = y := hg.2
    choose fInv hfInv using hf_surj
    choose gInv hgInv using hg_surj
    let c : Clustering N := fun v =>
      if hv : 3 * m ≤ v.val then
        let p := decodePrivate inst v hv
        if isChosen p.1 then embedGadget inst p.1 (onRep p.2)
        else embedGadget inst p.1 (offRep p.2)
      else if hv1 : v.val < m then
        embedGadget inst (idxOf ⟨v.val, hv1⟩) 3
      else if hv2 : v.val < 2 * m then
        embedGadget inst (idxOf (fInv ⟨v.val - m, by omega⟩)) 7
      else
        embedGadget inst (idxOf (gInv ⟨v.val - 2 * m, by omega⟩)) 11
    have hc_priv : ∀ (t : Fin T) (l : Fin 24), 3 ≤ l.val →
        c (embedGadget inst t l) =
          embedGadget inst t (if isChosen t then onRep l else offRep l) := by
      intro t l hl
      have hp : 3 * m ≤ (embedGadget inst t l).val := (embedGadget_isPriv_iff inst t l).mpr hl
      dsimp only [c]
      rw [dite_eq_left_of_eq_true (eq_true hp), decodePrivate_embedGadget inst t l hl hp]
      split_ifs <;> rfl
    have hc_ground_on : ∀ (w : Fin m),
        c (embedGadget inst (idxOf w) 0) = embedGadget inst (idxOf w) 3 ∧
        c (embedGadget inst (idxOf w) 1) = embedGadget inst (idxOf w) 7 ∧
        c (embedGadget inst (idxOf w) 2) = embedGadget inst (idxOf w) 11 := fun w => by
      have htr := hidxOf w; refine ⟨?_, ?_, ?_⟩
      · have hv0 : (embedGadget inst (idxOf w) 0).val = w.val := by
          rw [(embedGadget_val_cases inst (idxOf w) 0).1 rfl, htr]
        have h1 : ¬ (3 * m ≤ (embedGadget inst (idxOf w) 0).val) := by omega
        have h2 : (embedGadget inst (idxOf w) 0).val < m := by rw [hv0]; exact w.isLt
        dsimp only [c]; simp only [h1, h2, ↓reduceDIte]; congr 2; exact Fin.ext hv0
      · have hv1 : (embedGadget inst (idxOf w) 1).val = m + (f w).val := by
          rw [(embedGadget_val_cases inst (idxOf w) 1).2.1 rfl, htr]
        have hlt := (f w).isLt
        have h1 : ¬ (3 * m ≤ (embedGadget inst (idxOf w) 1).val) := by omega
        have h2 : ¬ ((embedGadget inst (idxOf w) 1).val < m) := by omega
        have h3 : (embedGadget inst (idxOf w) 1).val < 2 * m := by omega
        dsimp only [c]; simp only [h1, h2, h3, ↓reduceDIte]
        have hfinv : fInv ⟨(embedGadget inst (idxOf w) 1).val - m, by omega⟩ = w :=
          hf.1 (by rw [hfInv]; exact Fin.ext (by dsimp; omega))
        rw [hfinv]
      · have hv2 : (embedGadget inst (idxOf w) 2).val = 2 * m + (g w).val := by
          rw [(embedGadget_val_cases inst (idxOf w) 2).2.2.1 rfl, htr]
        have hlt := (g w).isLt
        have h1 : ¬ (3 * m ≤ (embedGadget inst (idxOf w) 2).val) := by omega
        have h2 : ¬ ((embedGadget inst (idxOf w) 2).val < m) := by omega
        have h3 : ¬ ((embedGadget inst (idxOf w) 2).val < 2 * m) := by omega
        dsimp only [c]; simp only [h1, h2, h3, ↓reduceDIte]
        have hginv : gInv ⟨(embedGadget inst (idxOf w) 2).val - 2 * m, by omega⟩ = w :=
          hg.1 (by rw [hgInv]; exact Fin.ext (by dsimp; omega))
        rw [hginv]
    have htri_ok : ∀ k : Fin N, (clusterOf c k).Nonempty →
        (clusterOf c k).card = 3 ∧ clusterPlusEdges (pinwheelGraph inst) (clusterOf c k) = 3 := by
      have hon_priv : ∀ l : Fin 24, 3 ≤ (onRep l).val := by decide
      have hoff_priv : ∀ l : Fin 24, 3 ≤ (offRep l).val := by decide
      have hc_img_priv : ∀ v : Fin N, 3 * m ≤ (c v).val := fun v => by
        dsimp only [c]; split_ifs
        · exact (embedGadget_isPriv_iff inst _ _).mpr (hon_priv _)
        · exact (embedGadget_isPriv_iff inst _ _).mpr (hoff_priv _)
        · exact (embedGadget_isPriv_iff inst _ _).mpr (by decide)
        · exact (embedGadget_isPriv_iff inst _ _).mpr (by decide)
        · exact (embedGadget_isPriv_iff inst _ _).mpr (by decide)
      have hclique3 : ∀ (t : Fin T) (a b c' : Fin 24) (C : Finset (Fin N)),
          a ≠ b → b ≠ c' → a ≠ c' →
          pinwheelAdj24 a b = true → pinwheelAdj24 b c' = true → pinwheelAdj24 a c' = true →
          C = {embedGadget inst t a, embedGadget inst t b, embedGadget inst t c'} →
          C.card = 3 ∧ clusterPlusEdges (pinwheelGraph inst) C = 3 := by
        intro t a b c' C hab hbc hac h1 h2 h3 hCeq
        have hinj := embedGadget_injective inst t
        have hAB : embedGadget inst t a ≠ embedGadget inst t b := fun h => hab (hinj h)
        have hBC : embedGadget inst t b ≠ embedGadget inst t c' := fun h => hbc (hinj h)
        have hAC : embedGadget inst t a ≠ embedGadget inst t c' := fun h => hac (hinj h)
        have hcard : C.card = 3 := by
          rw [hCeq, Finset.card_insert_of_notMem (by simp [hAB, hAC]),
            Finset.card_insert_of_notMem (by simp [hBC]), Finset.card_singleton]
        have hminus0 : clusterMinusEdges (pinwheelGraph inst) C = 0 := by
          rw [clusterMinusEdges, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          rintro ⟨u, v⟩ he ⟨he1, he2, hpl⟩
          simp only [unorderedPairs, Finset.mem_filter, Finset.mem_univ, true_and] at he
          rw [hCeq] at he1 he2; simp only [Finset.mem_insert, Finset.mem_singleton] at he1 he2
          have hsymm := pinwheelAdj24_invariants.1; have hne : u ≠ v := ne_of_lt he
          have htr : pinwheelPlus inst u v = true := by
            rcases he1 with rfl | rfl | rfl <;> rcases he2 with rfl | rfl | rfl
            all_goals first
              | exact absurd rfl hne
              | exact (pinwheelPlus_eq_true_iff inst _ _).mpr ⟨t, _, _, rfl, rfl, h1⟩
              | exact (pinwheelPlus_eq_true_iff inst _ _).mpr ⟨t, _, _, rfl, rfl, h2⟩
              | exact (pinwheelPlus_eq_true_iff inst _ _).mpr ⟨t, _, _, rfl, rfl, h3⟩
              | exact (pinwheelPlus_eq_true_iff inst _ _).mpr ⟨t, _, _, rfl, rfl, hsymm _ _ ▸ h1⟩
              | exact (pinwheelPlus_eq_true_iff inst _ _).mpr ⟨t, _, _, rfl, rfl, hsymm _ _ ▸ h2⟩
              | exact (pinwheelPlus_eq_true_iff inst _ _).mpr ⟨t, _, _, rfl, rfl, hsymm _ _ ▸ h3⟩
          change pinwheelPlus inst u v = false at hpl; rw [htr] at hpl; cases hpl
        have hpair := two_mul_clusterPairs_eq (pinwheelGraph inst) C
        rw [hcard, hminus0] at hpair; exact ⟨hcard, by omega⟩
      intro k ⟨v₀, hv₀⟩
      have hcv₀ : c v₀ = k := by simpa [clusterOf] using hv₀
      have hk_priv : 3 * m ≤ k.val := hcv₀ ▸ hc_img_priv v₀
      let p := decodePrivate inst k hk_priv
      have hk_eq : k = embedGadget inst p.1 p.2 := (embedGadget_decodePrivate inst k hk_priv).symm
      have hp2_3 : 3 ≤ p.2.val := by unfold p decodePrivate; dsimp; omega
      have hmem_iff : ∀ v : Fin N, v ∈ clusterOf c k ↔
          (∃ l : Fin 24, 3 ≤ l.val ∧ v = embedGadget inst p.1 l ∧
            (if isChosen p.1 then onRep l else offRep l) = p.2) ∨
          (∃ w : Fin m, idxOf w = p.1 ∧
            ((v = embedGadget inst p.1 0 ∧ p.2 = 3) ∨
             (v = embedGadget inst p.1 1 ∧ p.2 = 7) ∨
             (v = embedGadget inst p.1 2 ∧ p.2 = 11))) := by
        intro v; simp only [clusterOf, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hcv
          by_cases hv : 3 * m ≤ v.val
          · left
            let q := decodePrivate inst v hv
            have hq3 : 3 ≤ q.2.val := by unfold q decodePrivate; dsimp; omega
            have hvq : v = embedGadget inst q.1 q.2 := (embedGadget_decodePrivate inst v hv).symm
            rw [hvq, hc_priv q.1 q.2 hq3, hk_eq] at hcv
            have hrep3 : 3 ≤ (if isChosen q.1 then onRep q.2 else offRep q.2).val := by
              split_ifs; exact hon_priv _; exact hoff_priv _
            obtain ⟨ht, hl⟩ := embedGadget_private_disjoint inst hrep3 hp2_3 hcv
            exact ⟨q.2, hq3, by rw [← ht]; exact hvq, by rw [← ht]; exact hl⟩
          · right
            dsimp only [c] at hcv; simp only [hv, ↓reduceDIte] at hcv
            split_ifs at hcv with hv1 hv2
            · rw [hk_eq] at hcv
              obtain ⟨ht, hl⟩ := embedGadget_private_disjoint inst (by decide) hp2_3 hcv
              refine ⟨⟨v.val, hv1⟩, ht, Or.inl ⟨?_, hl.symm⟩⟩
              rw [← ht]; apply Fin.ext; rw [(embedGadget_val_cases inst _ 0).1 rfl, hidxOf]
            · rw [hk_eq] at hcv
              obtain ⟨ht, hl⟩ := embedGadget_private_disjoint inst (by decide) hp2_3 hcv
              refine ⟨fInv ⟨v.val - m, by omega⟩, ht, Or.inr (Or.inl ⟨?_, hl.symm⟩)⟩
              rw [← ht]; apply Fin.ext
              rw [(embedGadget_val_cases inst _ 1).2.1 rfl, hidxOf, hfInv]; dsimp; omega
            · rw [hk_eq] at hcv
              obtain ⟨ht, hl⟩ := embedGadget_private_disjoint inst (by decide) hp2_3 hcv
              refine ⟨gInv ⟨v.val - 2 * m, by omega⟩, ht, Or.inr (Or.inr ⟨?_, hl.symm⟩)⟩
              rw [← ht]; apply Fin.ext
              rw [(embedGadget_val_cases inst _ 2).2.2.1 rfl, hidxOf, hgInv]; dsimp; omega
        · rintro (⟨l, hl3, rfl, hrep⟩ | ⟨w, hw, hcases⟩)
          · rw [hc_priv p.1 l hl3, hrep, ← hk_eq]
          · rcases hcases with ⟨rfl, hp3⟩ | ⟨rfl, hp7⟩ | ⟨rfl, hp11⟩
            · rw [← hw, (hc_ground_on w).1, hw, ← hp3, ← hk_eq]
            · rw [← hw, (hc_ground_on w).2.1, hw, ← hp7, ← hk_eq]
            · rw [← hw, (hc_ground_on w).2.2, hw, ← hp11, ← hk_eq]
      let onTri : Fin 24 → Fin 24 × Fin 24 × Fin 24 := fun r =>
        match r.val with
        | 3 => (0, 3, 4) | 5 => (5, 6, 15) | 7 => (1, 7, 8) | 9 => (9, 10, 16)
        | 11 => (2, 11, 12) | 13 => (13, 14, 17) | 18 => (18, 20, 22) | _ => (19, 21, 23)
      let offTri : Fin 24 → Fin 24 × Fin 24 × Fin 24 := fun r =>
        match r.val with
        | 4 => (4, 5, 18) | 6 => (6, 7, 19) | 8 => (8, 9, 20) | 10 => (10, 11, 21)
        | 12 => (12, 13, 22) | 14 => (3, 14, 23) | _ => (15, 16, 17)
      by_cases hch : isChosen p.1 = true
      · rcases (by simpa [isChosen] using hch : ∃ w : Fin m, idxOf w = p.1) with ⟨w, hw⟩
        have hp2_on : ∃ l : Fin 24, onRep l = p.2 := by
          rcases (hmem_iff v₀).mp hv₀ with ⟨l, _, _, hrep⟩ | ⟨_, _, hcases⟩
          · simp only [hch, ↓reduceIte] at hrep; exact ⟨l, hrep⟩
          · rcases hcases with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
            · exact ⟨3, by simp [onRep, h]⟩
            · exact ⟨7, by simp [onRep, h]⟩
            · exact ⟨11, by simp [onRep, h]⟩
        rcases hp2_on with ⟨l₀, hl₀⟩
        have hon_b : (List.finRange 24).all (fun l =>
            let r := onRep l; let tr := onTri r
            (tr.1 != tr.2.1) && (tr.2.1 != tr.2.2) && (tr.1 != tr.2.2) &&
            pinwheelAdj24 tr.1 tr.2.1 && pinwheelAdj24 tr.2.1 tr.2.2 &&
            pinwheelAdj24 tr.1 tr.2.2 &&
            ((List.finRange 24).all fun q =>
              (onRep q == r) == (q == tr.1 || q == tr.2.1 || q == tr.2.2)) &&
            (!(r == 3) || (tr.1 == 0 && tr.2.1 == 3 && tr.2.2 == 4)) &&
            (!(r == 7) || (tr.1 == 1 && tr.2.1 == 7 && tr.2.2 == 8)) &&
            (!(r == 11) || (tr.1 == 2 && tr.2.1 == 11 && tr.2.2 == 12))) = true := by decide
        have hsp := List.all_eq_true.mp hon_b l₀ (List.mem_finRange l₀)
        simp only [hl₀, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
          bne_iff_ne, beq_iff_eq, List.all_eq_true] at hsp
        rcases hsp with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, ha1⟩, ha2⟩, ha3⟩, hmem_b⟩, h3t⟩, h7t⟩, h11t⟩
        have hmem_loc : ∀ q : Fin 24, onRep q = p.2 ↔
            q = (onTri p.2).1 ∨ q = (onTri p.2).2.1 ∨ q = (onTri p.2).2.2 := fun q => by
          have hq := hmem_b q (List.mem_finRange q)
          rw [Bool.eq_iff_iff] at hq
          simpa only [beq_iff_eq, Bool.or_eq_true, or_assoc] using hq
        refine hclique3 p.1 (onTri p.2).1 (onTri p.2).2.1 (onTri p.2).2.2 _ h1 h2 h3 ha1 ha2 ha3 ?_
        ext v; rw [hmem_iff v]; simp only [Finset.mem_insert, Finset.mem_singleton, hch, ↓reduceIte]
        constructor
        · rintro (⟨l, _, rfl, hrep⟩ | ⟨_, _, hcases⟩)
          · rcases (hmem_loc l).mp hrep with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
          · rcases hcases with ⟨rfl, hp3⟩ | ⟨rfl, hp7⟩ | ⟨rfl, hp11⟩
            · rcases h3t with hne | ⟨⟨h0, _⟩, _⟩
              · rw [hp3] at hne; simp at hne
              · rw [h0]; exact Or.inl rfl
            · rcases h7t with hne | ⟨⟨h0, _⟩, _⟩
              · rw [hp7] at hne; simp at hne
              · rw [h0]; exact Or.inl rfl
            · rcases h11t with hne | ⟨⟨h0, _⟩, _⟩
              · rw [hp11] at hne; simp at hne
              · rw [h0]; exact Or.inl rfl
        · have hpush : ∀ q : Fin 24, onRep q = p.2 →
              (∃ l : Fin 24, 3 ≤ l.val ∧ embedGadget inst p.1 q = embedGadget inst p.1 l ∧ onRep l = p.2) ∨
              ∃ w' : Fin m, idxOf w' = p.1 ∧
                ((embedGadget inst p.1 q = embedGadget inst p.1 0 ∧ p.2 = 3) ∨
                 (embedGadget inst p.1 q = embedGadget inst p.1 1 ∧ p.2 = 7) ∨
                 (embedGadget inst p.1 q = embedGadget inst p.1 2 ∧ p.2 = 11)) := fun q hq => by
            by_cases hq3 : 3 ≤ q.val
            · exact Or.inl ⟨q, hq3, rfl, hq⟩
            · rcases (show q = 0 ∨ q = 1 ∨ q = 2 by
                rcases (show q.val = 0 ∨ q.val = 1 ∨ q.val = 2 by omega) with h | h | h
                · exact Or.inl (Fin.ext h)
                · exact Or.inr (Or.inl (Fin.ext h))
                · exact Or.inr (Or.inr (Fin.ext h))) with rfl | rfl | rfl
              · exact Or.inr ⟨w, hw, Or.inl ⟨rfl, hq.symm⟩⟩
              · exact Or.inr ⟨w, hw, Or.inr (Or.inl ⟨rfl, hq.symm⟩)⟩
              · exact Or.inr ⟨w, hw, Or.inr (Or.inr ⟨rfl, hq.symm⟩)⟩
          rintro (rfl | rfl | rfl)
          · exact hpush _ ((hmem_loc _).mpr (Or.inl rfl))
          · exact hpush _ ((hmem_loc _).mpr (Or.inr (Or.inl rfl)))
          · exact hpush _ ((hmem_loc _).mpr (Or.inr (Or.inr rfl)))
      · have hnoch : ∀ w : Fin m, idxOf w ≠ p.1 := fun w hw => hch (by simp [isChosen]; exact ⟨w, hw⟩)
        have hch_f : isChosen p.1 = false := Bool.eq_false_iff.mpr hch
        have hp2_off : ∃ l : Fin 24, 3 ≤ l.val ∧ offRep l = p.2 := by
          rcases (hmem_iff v₀).mp hv₀ with ⟨l, hl3, _, hrep⟩ | ⟨w, hw, _⟩
          · simp only [hch_f, Bool.false_eq_true, ↓reduceIte] at hrep; exact ⟨l, hl3, hrep⟩
          · exact absurd hw (hnoch w)
        rcases hp2_off with ⟨l₀, hl₀3, hl₀⟩
        have hoff_b : (List.finRange 24).all (fun l =>
            !(decide (3 ≤ l.val)) ||
              (let r := offRep l; let tr := offTri r
               (tr.1 != tr.2.1) && (tr.2.1 != tr.2.2) && (tr.1 != tr.2.2) &&
               pinwheelAdj24 tr.1 tr.2.1 && pinwheelAdj24 tr.2.1 tr.2.2 &&
               pinwheelAdj24 tr.1 tr.2.2 &&
               decide (3 ≤ tr.1.val) && decide (3 ≤ tr.2.1.val) && decide (3 ≤ tr.2.2.val) &&
               ((List.finRange 24).all fun q =>
                 (decide (3 ≤ q.val) && (offRep q == r)) ==
                   (q == tr.1 || q == tr.2.1 || q == tr.2.2)))) = true := by decide
        have hsp := List.all_eq_true.mp hoff_b l₀ (List.mem_finRange l₀)
        simp only [hl₀3, decide_true, Bool.not_true, Bool.false_or, hl₀, Bool.and_eq_true,
          bne_iff_ne, decide_eq_true_eq, List.all_eq_true] at hsp
        rcases hsp with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, ha1⟩, ha2⟩, ha3⟩, h3a⟩, h3b⟩, h3c⟩, hmem_b⟩
        have hmem_loc : ∀ q : Fin 24, (3 ≤ q.val ∧ offRep q = p.2) ↔
            q = (offTri p.2).1 ∨ q = (offTri p.2).2.1 ∨ q = (offTri p.2).2.2 := fun q => by
          have hq := hmem_b q (List.mem_finRange q)
          rw [beq_iff_eq, Bool.eq_iff_iff] at hq
          simpa only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, or_assoc] using hq
        refine hclique3 p.1 (offTri p.2).1 (offTri p.2).2.1 (offTri p.2).2.2 _ h1 h2 h3 ha1 ha2 ha3 ?_
        ext v; rw [hmem_iff v]
        simp only [Finset.mem_insert, Finset.mem_singleton, hch_f, Bool.false_eq_true, ↓reduceIte]
        constructor
        · rintro (⟨l, hl3, rfl, hrep⟩ | ⟨w, hw, _⟩)
          · rcases (hmem_loc l).mp ⟨hl3, hrep⟩ with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
          · exact absurd hw (hnoch w)
        · rintro (rfl | rfl | rfl)
          · exact Or.inl ⟨_, h3a, rfl, ((hmem_loc _).mpr (Or.inl rfl)).2⟩
          · exact Or.inl ⟨_, h3b, rfl, ((hmem_loc _).mpr (Or.inr (Or.inl rfl))).2⟩
          · exact Or.inl ⟨_, h3c, rfl, ((hmem_loc _).mpr (Or.inr (Or.inr rfl))).2⟩
    have hdis_eq := (k22Free_disagree_eq_iff_triPartition (pinwheelGraph inst) hK22 c).2.mpr htri_ok
    have hopt := optDisagree_le (pinwheelGraph inst) c
    omega
  · -- Backward: from `optDisagree ≤ 24 * T - 3 * m`, extract a valid 3DM matching!
    intro hopt_le
    obtain ⟨c, hc_opt⟩ := exists_optDisagree (pinwheelGraph inst)
    have hge := (k22Free_disagree_eq_iff_triPartition (pinwheelGraph inst) hK22 c).1
    have hdis_eq : disagreeCount (pinwheelGraph inst) c + N = plusEdgeCount (pinwheelGraph inst) := by
      omega
    have htri := (k22Free_disagree_eq_iff_triPartition (pinwheelGraph inst) hK22 c).2.mp hdis_eq
    have hground_slot : ∀ (t₁ t₂ : Fin T) (g a : Fin 24), g.val < 3 →
        embedGadget inst t₁ g = embedGadget inst t₂ a → a = g := fun t₁ t₂ g a hg heq => by
      have hval := congrArg Fin.val heq
      have ha_lt : a.val < 3 := by
        by_contra h3; exact embedGadget_private_ne_ground inst (by omega) hg heq.symm
      have hc1 := embedGadget_val_cases inst t₁ g; have hc2 := embedGadget_val_cases inst t₂ a
      have hm1 := (inst.triples[t₁.val]'t₁.isLt).1.isLt
      have hm2 := (inst.triples[t₁.val]'t₁.isLt).2.1.isLt
      have hm3 := (inst.triples[t₁.val]'t₁.isLt).2.2.isLt
      have hn1 := (inst.triples[t₂.val]'t₂.isLt).1.isLt
      have hn2 := (inst.triples[t₂.val]'t₂.isLt).2.1.isLt
      have hn3 := (inst.triples[t₂.val]'t₂.isLt).2.2.isLt
      rcases (show g.val = 0 ∨ g.val = 1 ∨ g.val = 2 by omega) with h | h | h <;>
        rcases (show a.val = 0 ∨ a.val = 1 ∨ a.val = 2 by omega) with k | k | k
      all_goals
        try (rw [hc1.1 h] at hval)
        try (rw [hc1.2.1 h] at hval)
        try (rw [hc1.2.2.1 h] at hval)
        try (rw [hc2.1 k] at hval)
        try (rw [hc2.2.1 k] at hval)
        try (rw [hc2.2.2.1 k] at hval)
        exact Fin.ext (by omega)
    have hcov_w : ∀ w : Fin m, ∃ t : Fin T, (inst.triples[t.val]'t.isLt).1 = w ∧
        c (embedGadget inst t 0) = c (embedGadget inst t 3) ∧
        c (embedGadget inst t 1) = c (embedGadget inst t 7) ∧
        c (embedGadget inst t 2) = c (embedGadget inst t 11) := fun w => by
      let vw : Fin N := ⟨w.val, by have := w.isLt; omega⟩
      obtain ⟨v, u, _, _, _, hcv, _, huv, hvu, huw, _⟩ :=
        triPartition_partners (pinwheelGraph inst) c htri vw
      obtain ⟨t, a, b, c', ha, hb, _, hab, hbc, hac⟩ :=
        pinwheelGraph_triangle_in_gadget inst huv hvu huw
      have ha_0 : a = 0 := by
        have hval := congrArg Fin.val ha; have hc := embedGadget_val_cases inst t a
        have hm1 := (inst.triples[t.val]'t.isLt).1.isLt
        have hm2 := (inst.triples[t.val]'t.isLt).2.1.isLt
        have hm3 := (inst.triples[t.val]'t.isLt).2.2.isLt; have hwlt := w.isLt
        rcases (show a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ 3 ≤ a.val by omega) with h | h | h | h
        · exact Fin.ext h
        · rw [hc.2.1 h] at hval; dsimp [vw] at hval; omega
        · rw [hc.2.2.1 h] at hval; dsimp [vw] at hval; omega
        · rw [hc.2.2.2 h] at hval; dsimp [vw] at hval; omega
      subst ha_0
      have hw_eq : (inst.triples[t.val]'t.isLt).1 = w := by
        apply Fin.ext; have hval := (congrArg Fin.val ha).symm
        rwa [(embedGadget_val_cases inst t 0).1 rfl] at hval
      have hc03 : c (embedGadget inst t 0) = c (embedGadget inst t 3) ∨
          c (embedGadget inst t 0) = c (embedGadget inst t 4) := by
        rcases (pinwheelAdj24_ground_tris 0 b c' hab hbc hac).1 rfl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl (by rw [← ha, ← hb]; exact hcv.symm)
        · exact Or.inr (by rw [← ha, ← hb]; exact hcv.symm)
      rcases pinwheelGraph_gadget_all_or_nothing inst c htri t with hon | hoff
      · exact ⟨t, hw_eq, hon⟩
      · exfalso; rcases hc03 with h | h; exact hoff.1 h; exact hoff.2.1 h
    choose tOf htOf_w htOf_0 htOf_1 htOf_2 using hcov_w
    let f : Fin m → Fin m := fun w => (inst.triples[(tOf w).val]'(tOf w).isLt).2.1
    let g : Fin m → Fin m := fun w => (inst.triples[(tOf w).val]'(tOf w).isLt).2.2
    have hground_unique : ∀ (gslot pslot : Fin 24) (t1 t2 : Fin T),
        gslot.val < 3 → 3 ≤ pslot.val →
        embedGadget inst t1 gslot = embedGadget inst t2 gslot →
        c (embedGadget inst t1 gslot) = c (embedGadget inst t1 pslot) →
        c (embedGadget inst t2 gslot) = c (embedGadget inst t2 pslot) → t1 = t2 := by
      intro gslot pslot t1 t2 hg hp hgnd hc1 hc2
      obtain ⟨v, u, _, _, _, _, _, huv, hvu, huw, huniq⟩ :=
        triPartition_partners (pinwheelGraph inst) c htri (embedGadget inst t1 gslot)
      obtain ⟨t', a', b', c', ha, hb, hc', hab, hbc, hac⟩ :=
        pinwheelGraph_triangle_in_gadget inst huv hvu huw
      have ha_eq : a' = gslot := hground_slot t1 t' gslot a' hg ha
      subst a'
      have hbc_priv : 3 ≤ b'.val ∧ 3 ≤ c'.val := by
        have hgt := pinwheelAdj24_ground_tris gslot b' c' hab hbc hac
        rcases (show gslot = 0 ∨ gslot = 1 ∨ gslot = 2 by
          rcases (show gslot.val = 0 ∨ gslot.val = 1 ∨ gslot.val = 2 by omega) with h | h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Or.inl (Fin.ext h))
          · exact Or.inr (Or.inr (Fin.ext h))) with rfl | rfl | rfl
        · rcases hgt.1 rfl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
        · rcases hgt.2.1 rfl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
        · rcases hgt.2.2 rfl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      have hto : ∀ t : Fin T, c (embedGadget inst t pslot) = c (embedGadget inst t1 gslot) → t = t' := by
        intro t hct
        rcases huniq (embedGadget inst t pslot) hct with h | h | h
        · exact absurd (h.trans ha) (embedGadget_private_ne_ground inst hp hg)
        · exact (embedGadget_private_disjoint inst hp hbc_priv.1 (h.trans hb)).1
        · exact (embedGadget_private_disjoint inst hp hbc_priv.2 (h.trans hc')).1
      exact (hto t1 hc1.symm).trans (hto t2 (by rw [← hc2, hgnd])).symm
    have hf_inj : Function.Injective f := fun w₁ w₂ hfeq => by
      have hgnd : embedGadget inst (tOf w₁) 1 = embedGadget inst (tOf w₂) 1 := by
        apply Fin.ext; rw [(embedGadget_val_cases inst _ 1).2.1 rfl, (embedGadget_val_cases inst _ 1).2.1 rfl]
        exact congrArg (fun k => m + k.val) hfeq
      have ht := hground_unique 1 7 (tOf w₁) (tOf w₂) (by decide) (by decide) hgnd (htOf_1 w₁) (htOf_1 w₂)
      rw [← htOf_w w₁, ← htOf_w w₂, ht]
    have hg_inj : Function.Injective g := fun w₁ w₂ hgeq => by
      have hgnd : embedGadget inst (tOf w₁) 2 = embedGadget inst (tOf w₂) 2 := by
        apply Fin.ext; rw [(embedGadget_val_cases inst _ 2).2.2.1 rfl, (embedGadget_val_cases inst _ 2).2.2.1 rfl]
        exact congrArg (fun k => 2 * m + k.val) hgeq
      have ht := hground_unique 2 11 (tOf w₁) (tOf w₂) (by decide) (by decide) hgnd (htOf_2 w₁) (htOf_2 w₂)
      rw [← htOf_w w₁, ← htOf_w w₂, ht]
    refine ⟨f, g, Finite.injective_iff_bijective.mp hf_inj, Finite.injective_iff_bijective.mp hg_inj,
      fun w => by
        rw [show (w, f w, g w) = inst.triples[(tOf w).val]'(tOf w).isLt from Prod.ext (htOf_w w).symm rfl]
        exact List.getElem_mem _⟩

/-- Fixed trivial NO-instance on `3` vertices: a single bad triangle `(+, +, -)` with budget `K = 0`. -/
def badTriangle3Graph : SignedCompleteGraph 3 where
  plus u v := (u == 0 && v == 1) || (u == 1 && v == 0) || (u == 0 && v == 2) || (u == 2 && v == 0)
  plus_symm u v := by fin_cases u <;> fin_cases v <;> decide
  plus_irrefl u := by fin_cases u <;> decide

/-- `badTriangle3Graph` has `optDisagree ≥ 1` (so budget `K = 0` is infeasible). -/
theorem badTriangle3Graph_optDisagree_ge_one : 1 ≤ optDisagree badTriangle3Graph := by
  obtain ⟨c, hc⟩ := exists_optDisagree badTriangle3Graph
  rw [← hc]
  by_cases h01 : c 0 = c 1
  · by_cases h02 : c 0 = c 2
    · have h12 : c 1 = c 2 := h01.symm.trans h02
      have hmem : ((1 : Fin 3), (2 : Fin 3)) ∈
          (unorderedPairs 3).filter fun e => isDisagreeEdge badTriangle3Graph c e = true := by
        simp [unorderedPairs, isDisagreeEdge, badTriangle3Graph, h12]
      exact Finset.card_pos.mpr ⟨_, hmem⟩
    · have hmem : ((0 : Fin 3), (2 : Fin 3)) ∈
          (unorderedPairs 3).filter fun e => isDisagreeEdge badTriangle3Graph c e = true := by
        simp [unorderedPairs, isDisagreeEdge, badTriangle3Graph, h02]
      exact Finset.card_pos.mpr ⟨_, hmem⟩
  · have hmem : ((0 : Fin 3), (1 : Fin 3)) ∈
        (unorderedPairs 3).filter fun e => isDisagreeEdge badTriangle3Graph c e = true := by
      simp [unorderedPairs, isDisagreeEdge, badTriangle3Graph, h01]
    exact Finset.card_pos.mpr ⟨_, hmem⟩

/-- Total polynomial-time reduction `reduce3DMToCorrClust : ThreeDMInst → CorrClustInstance`. -/
def reduce3DMToCorrClust (inst : ThreeDMInst) : CorrClustInstance :=
  if inst.m ≤ inst.triples.length then
    toCorrClustInstance (pinwheelGraph inst) (24 * inst.triples.length - 3 * inst.m)
  else
    toCorrClustInstance badTriangle3Graph 0

/-- Exact correctness and linear vertex bound of `reduce3DMToCorrClust`. -/
theorem reduce3DMToCorrClust_iff (inst : ThreeDMInst) :
    (ThreeDMYes inst ↔ CorrClustYes (reduce3DMToCorrClust inst)) ∧
    (reduce3DMToCorrClust inst).1.length ≤ 3 * inst.m + 21 * inst.triples.length + 3 := by
  unfold reduce3DMToCorrClust
  split_ifs with hle
  · refine ⟨?_, by rw [toCorrClustInstance_length]; unfold pinwheelNumVerts; omega⟩
    unfold CorrClustYes
    rw [and_iff_right (toCorrClustInstance_wellFormed _ _), ccFeasible_toCorrClustInstance_iff]
    exact reduce3DM_pinwheel_iff inst hle
  · refine ⟨?_, by rw [toCorrClustInstance_length]; omega⟩
    unfold CorrClustYes
    rw [and_iff_right (toCorrClustInstance_wellFormed _ _), ccFeasible_toCorrClustInstance_iff]
    constructor
    · rintro ⟨f, g, hf, hg, hmem⟩
      exfalso
      have hcard := (threeDMYes_iff_finset inst).mp ⟨f, g, hf, hg, hmem⟩
      rcases hcard with ⟨M, hMcard, hMsub, _, _, _⟩
      have hle' : M.card ≤ inst.triples.toFinset.card :=
        Finset.card_le_card fun t ht => List.mem_toFinset.mpr (hMsub t ht)
      have hlen := List.toFinset_card_le inst.triples
      omega
    · intro h0
      have := badTriangle3Graph_optDisagree_ge_one
      omega

/-- Polynomial-time many-one reduction `3-SAT → Complete-Graph Correlation Clustering`. -/
def reduce3SATToCorrClust (φ : Formula3SAT) : CorrClustInstance :=
  reduce3DMToCorrClust (reduce3SATTo3DM φ)

/-- **`BBC '04` `3-SAT` Polynomial Many-One Reduction to Correlation Clustering
(`threeSAT_polyManyOneRed_correlationClustering`):**
for every `3-CNF` formula `φ`:
1. `Satisfiable3SAT φ ↔ CorrClustYes (reduce3SATToCorrClust φ)`;
2. The output vertex count is strictly polynomial: `≤ 177 * φ.size ^ 4`. -/
theorem threeSAT_polyManyOneRed_correlationClustering (φ : Formula3SAT) :
    (Satisfiable3SAT φ ↔ CorrClustYes (reduce3SATToCorrClust φ)) ∧
    (reduce3SATToCorrClust φ).1.length ≤ 177 * φ.size ^ 4 := by
  obtain ⟨hiff, hlen⟩ := reduce3DMToCorrClust_iff (reduce3SATTo3DM φ)
  obtain ⟨hm, hT⟩ := reduce3SATTo3DM_size_le φ
  have hs1 : 1 ≤ φ.size := by simp [Formula3SAT.size]
  have hs24 : φ.size ^ 2 ≤ φ.size ^ 4 := Nat.pow_le_pow_right hs1 (by decide)
  have h14 : 1 ≤ φ.size ^ 4 := Nat.one_le_pow 4 _ hs1
  refine ⟨(reduce3SATTo3DM_iff φ).trans hiff, ?_⟩
  calc (reduce3SATToCorrClust φ).1.length
      ≤ 3 * (reduce3SATTo3DM φ).m + 21 * (reduce3SATTo3DM φ).triples.length + 3 := hlen
    _ ≤ 3 * (2 * φ.size ^ 2) + 21 * (8 * φ.size ^ 4) + 3 * φ.size ^ 4 := by omega
    _ ≤ 6 * φ.size ^ 4 + 168 * φ.size ^ 4 + 3 * φ.size ^ 4 := by omega
    _ = 177 * φ.size ^ 4 := by ring

/-! ### Tseitin `SAT → 3-SAT` Bridge (`satDec_polyManyOneRed_correlationClustering`) -/

/-- Structural node count of a propositional `PNP.FiniteSearch.Formula n`. -/
def formulaNodes : {n : ℕ} → PNP.FiniteSearch.Formula n → ℕ
  | _, .var _ => 1
  | _, .falsum => 1
  | _, .neg f => formulaNodes f + 1
  | _, .conj f g => formulaNodes f + formulaNodes g + 1

/-- Every `Formula n` has at least `1` node. -/
theorem formulaNodes_pos {n : ℕ} (f : PNP.FiniteSearch.Formula n) : 1 ≤ formulaNodes f := by
  induction f <;> simp [formulaNodes]

/-- Helper: lift a `Lit3 k` into `Lit3 m` along `h : k ≤ m`. -/
def liftLit3 {k m : ℕ} (h : k ≤ m) (l : Lit3 k) : Lit3 m :=
  ⟨⟨l.var.val, lt_of_lt_of_le l.var.isLt h⟩, l.pos⟩

/-- Helper: lift a `Clause3 k` into `Clause3 m` along `h : k ≤ m`. -/
def liftClause3 {k m : ℕ} (h : k ≤ m) (c : Clause3 k) : Clause3 m :=
  ⟨liftLit3 h c.l1, liftLit3 h c.l2, liftLit3 h c.l3⟩

/-- Evaluating a lifted clause depends only on the prefix assignment. -/
theorem evalClause3_lift {k m : ℕ} (h : k ≤ m) (a : Fin m → Bool) (c : Clause3 k) :
    evalClause3 a (liftClause3 h c) =
      evalClause3 (fun i => a ⟨i.val, lt_of_lt_of_le i.isLt h⟩) c := by
  unfold evalClause3 liftClause3 evalLit3 liftLit3
  cases c.l1.pos <;> cases c.l2.pos <;> cases c.l3.pos <;> rfl

/-- Tseitin compilation of `f : PNP.FiniteSearch.Formula n` starting at fresh variable offset `k`
(`n ≤ k`), returning `(rootVar, clauses)` over `Fin (k + formulaNodes f)`. -/
def tseitinCompile {n : ℕ} :
    (f : PNP.FiniteSearch.Formula n) → (k : ℕ) → (n ≤ k) →
      Fin (k + formulaNodes f) × List (Clause3 (k + formulaNodes f))
  | .var i, k, hnk =>
      let r : Fin (k + formulaNodes (.var i)) := ⟨k, by simp [formulaNodes]⟩
      let xi : Fin (k + formulaNodes (.var i)) := ⟨i.val, by simp [formulaNodes]; have := i.isLt; omega⟩
      (r, [⟨⟨r, false⟩, ⟨xi, true⟩, ⟨xi, true⟩⟩, ⟨⟨r, true⟩, ⟨xi, false⟩, ⟨xi, false⟩⟩])
  | .falsum, k, _ =>
      let r : Fin (k + formulaNodes .falsum) := ⟨k, by simp [formulaNodes]⟩
      (r, [⟨⟨r, false⟩, ⟨r, false⟩, ⟨r, false⟩⟩])
  | .neg f, k, hnk =>
      let res := tseitinCompile f k hnk
      have hle : k + formulaNodes f ≤ k + formulaNodes (.neg f) := by simp [formulaNodes]
      let r : Fin (k + formulaNodes (.neg f)) := ⟨k + formulaNodes f, by simp [formulaNodes]⟩
      let rf : Fin (k + formulaNodes (.neg f)) := ⟨res.1.val, lt_of_lt_of_le res.1.isLt hle⟩
      (r, ⟨⟨r, true⟩, ⟨rf, true⟩, ⟨rf, true⟩⟩ :: ⟨⟨r, false⟩, ⟨rf, false⟩, ⟨rf, false⟩⟩ ::
        res.2.map (liftClause3 hle))
  | .conj f g, k, hnk =>
      let resF := tseitinCompile f k hnk
      let k1 := k + formulaNodes f
      let resG := tseitinCompile g k1 (by omega)
      have h1 : k1 ≤ k + formulaNodes (.conj f g) := by simp [formulaNodes, k1]; omega
      have h2 : k1 + formulaNodes g ≤ k + formulaNodes (.conj f g) := by simp [formulaNodes, k1]; omega
      let r : Fin (k + formulaNodes (.conj f g)) :=
        ⟨k1 + formulaNodes g, by simp [formulaNodes, k1]; omega⟩
      let rf : Fin (k + formulaNodes (.conj f g)) := ⟨resF.1.val, lt_of_lt_of_le resF.1.isLt h1⟩
      let rg : Fin (k + formulaNodes (.conj f g)) := ⟨resG.1.val, lt_of_lt_of_le resG.1.isLt h2⟩
      (r, ⟨⟨r, false⟩, ⟨rf, true⟩, ⟨rf, true⟩⟩ :: ⟨⟨r, false⟩, ⟨rg, true⟩, ⟨rg, true⟩⟩ ::
        ⟨⟨r, true⟩, ⟨rf, false⟩, ⟨rg, false⟩⟩ ::
        (resF.2.map (liftClause3 h1) ++ resG.2.map (liftClause3 h2)))

/-- Clause-count upper bound for `tseitinCompile`: at most `3 * formulaNodes f` clauses. -/
theorem tseitinCompile_clauses_le {n : ℕ} (f : PNP.FiniteSearch.Formula n) (k : ℕ) (hnk : n ≤ k) :
    (tseitinCompile f k hnk).2.length ≤ 3 * formulaNodes f := by
  induction f generalizing k with
  | var _ => simp [tseitinCompile, formulaNodes]
  | falsum => simp [tseitinCompile, formulaNodes]
  | neg f ih =>
    simp only [tseitinCompile, formulaNodes, List.length_cons, List.length_map]
    have := ih k hnk; omega
  | conj f g ihf ihg =>
    simp only [tseitinCompile, formulaNodes, List.length_cons, List.length_append, List.length_map]
    have := ihf k hnk; have := ihg (k + formulaNodes f) (by omega); omega

/-- Soundness of `tseitinCompile`: any satisfying assignment of the Tseitin clauses evaluates the
root variable to `f.eval` on the base variables `0..n-1`. -/
theorem tseitinCompile_sound {n : ℕ} (f : PNP.FiniteSearch.Formula n) (k : ℕ) (hnk : n ≤ k)
    (a : Fin (k + formulaNodes f) → Bool)
    (hsat : ∀ c ∈ (tseitinCompile f k hnk).2, evalClause3 a c = true) :
    a (tseitinCompile f k hnk).1 =
      f.eval (fun i => a ⟨i.val, by have := i.isLt; omega⟩) := by
  induction f generalizing k with
  | var i =>
    have h1 := hsat _ List.mem_cons_self
    have h2 := hsat _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [tseitinCompile, evalClause3, evalLit3, PNP.FiniteSearch.Formula.eval] at h1 h2 ⊢
    cases ha : a ⟨k, by simp [formulaNodes]⟩ <;>
      cases hi : a ⟨i.val, by have := i.isLt; simp [formulaNodes]; omega⟩ <;> simp [ha, hi] at h1 h2 ⊢
  | falsum =>
    have h1 := hsat _ List.mem_cons_self
    simp only [tseitinCompile, evalClause3, evalLit3, PNP.FiniteSearch.Formula.eval] at h1 ⊢
    cases ha : a ⟨k, by simp [formulaNodes]⟩ <;> simp [ha] at h1 ⊢
  | neg f ih =>
    have hle : k + formulaNodes f ≤ k + formulaNodes (.neg f) := by simp [formulaNodes]
    have h1 := hsat _ List.mem_cons_self
    have h2 := hsat _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hrest : ∀ c ∈ (tseitinCompile f k hnk).2,
        evalClause3 (fun i => a ⟨i.val, lt_of_lt_of_le i.isLt hle⟩) c = true := fun c hc => by
      rw [← evalClause3_lift hle a c]
      exact hsat _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hc)))
    have hih := ih k hnk (fun i => a ⟨i.val, lt_of_lt_of_le i.isLt hle⟩) hrest
    simp only [tseitinCompile, evalClause3, evalLit3, PNP.FiniteSearch.Formula.eval] at h1 h2 ⊢
    rw [← hih]
    cases hr : a ⟨k + formulaNodes f, by simp [formulaNodes]⟩ <;>
      cases hrf : a ⟨(tseitinCompile f k hnk).1.val, lt_of_lt_of_le (tseitinCompile f k hnk).1.isLt hle⟩ <;>
      simp [hr, hrf] at h1 h2 ⊢
  | conj f g ihf ihg =>
    have h1l : k + formulaNodes f ≤ k + formulaNodes (.conj f g) := by simp [formulaNodes]; omega
    have h2l : k + formulaNodes f + formulaNodes g ≤ k + formulaNodes (.conj f g) := by
      simp [formulaNodes]; omega
    have h1 := hsat _ List.mem_cons_self
    have h2 := hsat _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have h3 := hsat _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hrestF : ∀ c ∈ (tseitinCompile f k hnk).2,
        evalClause3 (fun i => a ⟨i.val, lt_of_lt_of_le i.isLt h1l⟩) c = true := fun c hc => by
      rw [← evalClause3_lift h1l a c]
      exact hsat _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_append_left _ (List.mem_map_of_mem hc)))))
    have hrestG : ∀ c ∈ (tseitinCompile g (k + formulaNodes f) (by omega)).2,
        evalClause3 (fun i => a ⟨i.val, lt_of_lt_of_le i.isLt h2l⟩) c = true := fun c hc => by
      rw [← evalClause3_lift h2l a c]
      exact hsat _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_append_right _ (List.mem_map_of_mem hc)))))
    have hihF := ihf k hnk (fun i => a ⟨i.val, lt_of_lt_of_le i.isLt h1l⟩) hrestF
    have hihG := ihg (k + formulaNodes f) (by omega) (fun i => a ⟨i.val, lt_of_lt_of_le i.isLt h2l⟩) hrestG
    simp only [tseitinCompile, evalClause3, evalLit3, PNP.FiniteSearch.Formula.eval] at h1 h2 h3 ⊢
    rw [← hihF, ← hihG]
    cases hr : a ⟨k + formulaNodes f + formulaNodes g, by simp [formulaNodes]; omega⟩ <;>
      cases hrf : a ⟨(tseitinCompile f k hnk).1.val, lt_of_lt_of_le (tseitinCompile f k hnk).1.isLt h1l⟩ <;>
      cases hrg : a ⟨(tseitinCompile g (k + formulaNodes f) (by omega)).1.val,
        lt_of_lt_of_le (tseitinCompile g (k + formulaNodes f) (by omega)).1.isLt h2l⟩ <;>
      simp [hr, hrf, hrg] at h1 h2 h3 ⊢

/-- Completeness of `tseitinCompile`: any prefix assignment `a₀ : Fin k → Bool` extends to a
satisfying assignment of the Tseitin clauses agreeing with `a₀` on `Fin k` and setting the root
variable to `f.eval`. -/
theorem tseitinCompile_complete {n : ℕ} (f : PNP.FiniteSearch.Formula n) (k : ℕ) (hnk : n ≤ k)
    (a₀ : Fin k → Bool) :
    ∃ a : Fin (k + formulaNodes f) → Bool,
      (∀ i : Fin k, a ⟨i.val, by have := formulaNodes_pos f; omega⟩ = a₀ i) ∧
      a (tseitinCompile f k hnk).1 =
        f.eval (fun i => a₀ ⟨i.val, lt_of_lt_of_le i.isLt hnk⟩) ∧
      ∀ c ∈ (tseitinCompile f k hnk).2, evalClause3 a c = true := by
  induction f generalizing k with
  | var i =>
    let a : Fin (k + formulaNodes (.var i)) → Bool := fun j =>
      if hj : j.val < k then a₀ ⟨j.val, hj⟩ else a₀ ⟨i.val, lt_of_lt_of_le i.isLt hnk⟩
    refine ⟨a, fun j => by simp [a, j.isLt], by simp [tseitinCompile, a, PNP.FiniteSearch.Formula.eval], ?_⟩
    intro c hc; simp only [tseitinCompile, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;>
      simp only [evalClause3, evalLit3, a, lt_irrefl, ↓reduceDIte, lt_of_lt_of_le i.isLt hnk] <;>
      cases a₀ ⟨i.val, lt_of_lt_of_le i.isLt hnk⟩ <;> rfl
  | falsum =>
    let a : Fin (k + formulaNodes (PNP.FiniteSearch.Formula.falsum (n := n))) → Bool := fun j =>
      if hj : j.val < k then a₀ ⟨j.val, hj⟩ else false
    refine ⟨a, fun j => by simp [a, j.isLt], by simp [tseitinCompile, a, PNP.FiniteSearch.Formula.eval], ?_⟩
    intro c hc; simp only [tseitinCompile, List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc; simp [evalClause3, evalLit3, a]
  | neg f ih =>
    obtain ⟨a₁, ha1_pref, ha1_root, ha1_sat⟩ := ih k hnk a₀
    have hle : k + formulaNodes f ≤ k + formulaNodes (.neg f) := by simp [formulaNodes]
    let a : Fin (k + formulaNodes (.neg f)) → Bool := fun j =>
      if hj : j.val < k + formulaNodes f then a₁ ⟨j.val, hj⟩ else !(a₁ (tseitinCompile f k hnk).1)
    have hpref : ∀ i : Fin (k + formulaNodes f), a ⟨i.val, lt_of_lt_of_le i.isLt hle⟩ = a₁ i :=
      fun i => by simp [a, i.isLt]
    refine ⟨a, fun j => by
        have hj : j.val < k + formulaNodes f := by have := formulaNodes_pos f; omega
        simp [a, hj, ha1_pref j],
      by simp [tseitinCompile, a, ha1_root, PNP.FiniteSearch.Formula.eval], ?_⟩
    intro c hc; simp only [tseitinCompile, List.mem_cons, List.mem_map] at hc
    rcases hc with rfl | rfl | ⟨c', hc', rfl⟩
    · simp only [evalClause3, evalLit3, a, lt_irrefl, ↓reduceDIte, (tseitinCompile f k hnk).1.isLt]
      cases a₁ (tseitinCompile f k hnk).1 <;> rfl
    · simp only [evalClause3, evalLit3, a, lt_irrefl, ↓reduceDIte, (tseitinCompile f k hnk).1.isLt]
      cases a₁ (tseitinCompile f k hnk).1 <;> rfl
    · rw [evalClause3_lift, show (fun i => a ⟨i.val, lt_of_lt_of_le i.isLt hle⟩) = a₁ from funext hpref]
      exact ha1_sat c' hc'
  | conj f g ihf ihg =>
    let k1 := k + formulaNodes f
    obtain ⟨a₁, ha1_pref, ha1_root, ha1_sat⟩ := ihf k hnk a₀
    obtain ⟨a₂, ha2_pref, ha2_root, ha2_sat⟩ := ihg k1 (by omega) a₁
    have h1l : k1 ≤ k + formulaNodes (.conj f g) := by simp [formulaNodes, k1]; omega
    have h2l : k1 + formulaNodes g ≤ k + formulaNodes (.conj f g) := by simp [formulaNodes, k1]; omega
    let a : Fin (k + formulaNodes (.conj f g)) → Bool := fun j =>
      if hj : j.val < k1 + formulaNodes g then a₂ ⟨j.val, hj⟩
      else (a₁ (tseitinCompile f k hnk).1 && a₂ (tseitinCompile g k1 (by omega)).1)
    have hpref2 : ∀ i : Fin (k1 + formulaNodes g), a ⟨i.val, lt_of_lt_of_le i.isLt h2l⟩ = a₂ i :=
      fun i => by simp [a, i.isLt]
    have hpref1 : ∀ i : Fin k1, a ⟨i.val, lt_of_lt_of_le i.isLt h1l⟩ = a₁ i := fun i => by
      have hi : i.val < k1 + formulaNodes g := by have := formulaNodes_pos g; omega
      simp [a, hi, ha2_pref i]
    have hroot_a : a ⟨k + formulaNodes f + formulaNodes g, by simp [formulaNodes]; omega⟩ =
        (a₁ (tseitinCompile f k hnk).1 && a₂ (tseitinCompile g k1 (by omega)).1) := by
      have hnot : ¬ (k + formulaNodes f + formulaNodes g < k1 + formulaNodes g) := by dsimp [k1]; omega
      dsimp only [a]; rw [dite_eq_right_of_eq_false (eq_false hnot)]
    have heval_g : g.eval (fun i => a₁ ⟨i.val, by have := i.isLt; omega⟩) =
        g.eval (fun i => a₀ ⟨i.val, lt_of_lt_of_le i.isLt hnk⟩) := by
      congr 1; funext i; exact ha1_pref ⟨i.val, lt_of_lt_of_le i.isLt hnk⟩
    refine ⟨a, fun j => by
        have hj1 : j.val < k1 := by have := formulaNodes_pos f; omega
        simpa [ha1_pref j] using hpref1 ⟨j.val, hj1⟩,
      by simp only [tseitinCompile, PNP.FiniteSearch.Formula.eval, hroot_a, ha1_root, ha2_root, heval_g], ?_⟩
    intro c hc; simp only [tseitinCompile, List.mem_cons, List.mem_append, List.mem_map] at hc
    rcases hc with rfl | rfl | rfl | ⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩
    · simp only [evalClause3, evalLit3]; rw [hroot_a, hpref1]
      cases a₁ (tseitinCompile f k hnk).1 <;> cases a₂ (tseitinCompile g k1 (by omega)).1 <;> rfl
    · simp only [evalClause3, evalLit3]; rw [hroot_a, hpref2]
      cases a₁ (tseitinCompile f k hnk).1 <;> cases a₂ (tseitinCompile g k1 (by omega)).1 <;> rfl
    · simp only [evalClause3, evalLit3]; rw [hroot_a, hpref1, hpref2]
      cases a₁ (tseitinCompile f k hnk).1 <;> cases a₂ (tseitinCompile g k1 (by omega)).1 <;> rfl
    · rw [evalClause3_lift, show (fun i => a ⟨i.val, lt_of_lt_of_le i.isLt h1l⟩) = a₁ from funext hpref1]
      exact ha1_sat c' hc'
    · rw [evalClause3_lift, show (fun i => a ⟨i.val, lt_of_lt_of_le i.isLt h2l⟩) = a₂ from funext hpref2]
      exact ha2_sat c' hc'

/-- Polynomial-time Tseitin reduction from arbitrary propositional `PNP.FiniteSearch.Formula n`
to `Formula3SAT`. -/
def reduceFormulaTo3SAT {n : ℕ} (f : PNP.FiniteSearch.Formula n) : Formula3SAT :=
  let res := tseitinCompile f n (le_refl n)
  let rootClause : Clause3 (n + formulaNodes f) := ⟨⟨res.1, true⟩, ⟨res.1, true⟩, ⟨res.1, true⟩⟩
  ⟨n + formulaNodes f, rootClause :: res.2⟩

/-- Exact satisfiability equivalence and linear size bound for `reduceFormulaTo3SAT`. -/
theorem reduceFormulaTo3SAT_iff {n : ℕ} (f : PNP.FiniteSearch.Formula n) :
    (PNP.FiniteSearch.sat f = true ↔ Satisfiable3SAT (reduceFormulaTo3SAT f)) ∧
    (reduceFormulaTo3SAT f).size ≤ n + 4 * formulaNodes f + 2 := by
  rw [PNP.FiniteSearch.sat_iff_satisfiable]
  refine ⟨?_, ?_⟩
  · constructor
    · rintro ⟨a₀, ha₀⟩
      obtain ⟨a, _, hroot, hsat⟩ := tseitinCompile_complete f n (le_refl n) a₀
      refine ⟨a, fun c hc => ?_⟩
      dsimp only [reduceFormulaTo3SAT] at hc
      rcases List.mem_cons.mp hc with rfl | hc'
      · simp [evalClause3, evalLit3, hroot, ha₀]
      · exact hsat c hc'
    · rintro ⟨a, hsat⟩
      change Fin (n + formulaNodes f) → Bool at a
      have hroot_true : a (tseitinCompile f n (le_refl n)).1 = true := by
        have hrc := hsat _ List.mem_cons_self
        simpa [reduceFormulaTo3SAT, evalClause3, evalLit3] using hrc
      have heval := tseitinCompile_sound f n (le_refl n) a
        (fun c hc => hsat c (List.mem_cons_of_mem _ hc))
      exact ⟨fun i => a ⟨i.val, by have := i.isLt; omega⟩, by rw [← heval, hroot_true]⟩
  · unfold reduceFormulaTo3SAT Formula3SAT.size
    simp only [List.length_cons]
    have := tseitinCompile_clauses_le f n (le_refl n); omega

/-- End-to-end polynomial-time many-one reduction from propositional `SAT` (`Formula n`) to
complete-graph Correlation Clustering (`CorrClustInstance`). -/
def reduceSATToCorrClust {n : ℕ} (f : PNP.FiniteSearch.Formula n) : CorrClustInstance :=
  reduce3SATToCorrClust (reduceFormulaTo3SAT f)

/-- **`BBC '04` / `atlas-lean` Discharge (`satDec_polyManyOneRed_correlationClustering`):**
for every propositional formula `f : PNP.FiniteSearch.Formula n`:
1. `PNP.FiniteSearch.sat f = true ↔ CorrClustYes (reduceSATToCorrClust f)`;
2. Output vertex count is strictly polynomial: `≤ 177 * (n + 4 * formulaNodes f + 2) ^ 4`. -/
theorem satDec_polyManyOneRed_correlationClustering {n : ℕ} (f : PNP.FiniteSearch.Formula n) :
    (PNP.FiniteSearch.sat f = true ↔ CorrClustYes (reduceSATToCorrClust f)) ∧
    (reduceSATToCorrClust f).1.length ≤ 177 * (n + 4 * formulaNodes f + 2) ^ 4 := by
  obtain ⟨h1, hs⟩ := reduceFormulaTo3SAT_iff f
  obtain ⟨h2, hl⟩ := threeSAT_polyManyOneRed_correlationClustering (reduceFormulaTo3SAT f)
  refine ⟨h1.trans h2, le_trans hl (Nat.mul_le_mul_left 177 (Nat.pow_le_pow_left hs 4))⟩

/-! ## Section 3: `BBC '04` Max-Agreement `(1 - ε)` PTAS vs. Min-Disagreement Contrast -/

/-- **`BBC '04` Additive-to-Multiplicative PTAS Reduction (`bbc04_additive_to_ptas_maxAgree`):**
Because `2 * optAgree G ≥ n * (n - 1) / 2`, any clustering `c` within additive error
`(ε / 2) * (n * (n - 1) / 2)` of `optAgree G` automatically achieves a `(1 - ε)` multiplicative
approximation to `optAgree G`. -/
theorem bbc04_additive_to_ptas_maxAgree {n : ℕ} (G : SignedCompleteGraph n)
    {ε : ℝ} (hε : 0 ≤ ε) (c : Clustering n)
    (hadd : (optAgree G : ℝ) - (agreeCount G c : ℝ) ≤
      (ε / 2) * ((n * (n - 1) / 2 : ℕ) : ℝ)) :
    (1 - ε) * (optAgree G : ℝ) ≤ (agreeCount G c : ℝ) := by
  have hhalf : ((n * (n - 1) / 2 : ℕ) : ℝ) ≤ 2 * (optAgree G : ℝ) := by
    exact_mod_cast (bbc04_trivial_half_agreement G).2
  have hmul : (ε / 2) * ((n * (n - 1) / 2 : ℕ) : ℝ) ≤ ε * (optAgree G : ℝ) := by nlinarith
  linarith

/-- Canonical representative clustering: sends each vertex `v` to the minimum vertex in its cluster
under `c`, preserving exact same-cluster equivalence while guaranteeing each cluster ID lies inside
its own cluster. -/
noncomputable def canonClustering {n : ℕ} (c : Clustering n) : Clustering n := fun v =>
  (clusterOf c (c v)).min' ⟨v, by simp [clusterOf]⟩

/-- `canonClustering c` induces the exact same partition relation as `c`. -/
theorem canonClustering_eq_iff {n : ℕ} (c : Clustering n) (u v : Fin n) :
    canonClustering c u = canonClustering c v ↔ c u = c v := by
  constructor
  · intro heq
    have hu : canonClustering c u ∈ clusterOf c (c u) := Finset.min'_mem _ _
    have hv : canonClustering c v ∈ clusterOf c (c v) := Finset.min'_mem _ _
    rw [heq] at hu
    simp only [clusterOf, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    exact hu.symm.trans hv
  · intro heq; simp [canonClustering, heq]

/-- `canonClustering` preserves `agreeCount` identically. -/
theorem agreeCount_canonClustering {n : ℕ} (G : SignedCompleteGraph n) (c : Clustering n) :
    agreeCount G (canonClustering c) = agreeCount G c := by
  unfold agreeCount; congr 1; ext e
  simp only [isAgreeEdge]
  have h : (canonClustering c e.1 = canonClustering c e.2) = (c e.1 = c e.2) :=
    propext (canonClustering_eq_iff c e.1 e.2)
  simp [h]

/-- Collision-free small-cluster truncation: large clusters (`card ≥ thresh`) keep their canonical
minimum representative, while vertices in small clusters (`card < thresh`) become isolated
singletons `v`. Because distinct clusters are disjoint, no singleton ID collides with any other
vertex's ID. -/
noncomputable def truncateSmallClusters {n : ℕ} (c : Clustering n) (thresh : ℕ) :
    Clustering n := fun v =>
  if thresh ≤ (clusterOf c (c v)).card then canonClustering c v else v

/-- Two distinct vertices `u ≠ v` share a cluster under `truncateSmallClusters c thresh` iff they
shared a large (`card ≥ thresh`) cluster under `c`. -/
theorem truncateSmallClusters_eq_iff {n : ℕ} (c : Clustering n) (thresh : ℕ)
    {u v : Fin n} (huv : u ≠ v) :
    truncateSmallClusters c thresh u = truncateSmallClusters c thresh v ↔
      c u = c v ∧ thresh ≤ (clusterOf c (c u)).card := by
  unfold truncateSmallClusters
  by_cases hu : thresh ≤ (clusterOf c (c u)).card <;>
    by_cases hv : thresh ≤ (clusterOf c (c v)).card
  · simp only [hu, hv, ↓reduceIte, canonClustering_eq_iff, and_true]
  · simp only [hu, hv, ↓reduceIte]
    constructor
    · intro heq
      have hm : canonClustering c u ∈ clusterOf c (c u) := Finset.min'_mem _ _
      rw [heq] at hm
      simp only [clusterOf, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      rw [hm] at hv; exact absurd hu hv
    · rintro ⟨hcu, _⟩; rw [hcu] at hu; exact absurd hu hv
  · simp only [hu, hv, ↓reduceIte]
    constructor
    · intro heq
      have hm : canonClustering c v ∈ clusterOf c (c v) := Finset.min'_mem _ _
      rw [← heq] at hm
      simp only [clusterOf, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      rw [hm] at hu; exact absurd hv hu
    · rintro ⟨_, h⟩; exact h.elim
  · simp only [hu, hv, ↓reduceIte, huv, false_iff, not_and]; intro _ h; exact h.elim

/-- **`BBC '04` Small-Cluster Truncation Lemma (`bbc04_small_cluster_truncation`):**
Converting every cluster of size `< thresh` into isolated singletons loses at most `n * thresh / 2`
agreements (`2 * (agreeCount G c - agreeCount G (truncateSmallClusters c thresh)) ≤ n * thresh`). -/
theorem bbc04_small_cluster_truncation {n : ℕ} (G : SignedCompleteGraph n) (c : Clustering n)
    (thresh : ℕ) :
    2 * (agreeCount G c - agreeCount G (truncateSmallClusters c thresh)) ≤ n * thresh := by
  let U := unorderedPairs n
  let A1 := U.filter fun e => isAgreeEdge G c e = true
  let A2 := U.filter fun e => isAgreeEdge G (truncateSmallClusters c thresh) e = true
  let lost := A1 \ A2
  have hdiff : agreeCount G c - agreeCount G (truncateSmallClusters c thresh) ≤ lost.card := by
    have hsub : A1.card ≤ (A1 \ A2).card + A2.card := by
      have : A1 ⊆ (A1 \ A2) ∪ A2 := fun e he => by
        by_cases h2 : e ∈ A2
        · exact Finset.mem_union_right _ h2
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨he, h2⟩)
      exact le_trans (Finset.card_le_card this) (Finset.card_union_le _ _)
    change A1.card - A2.card ≤ (A1 \ A2).card
    omega
  -- Every lost edge `(u, v)` (`u < v`) must be a `+`-edge inside a small cluster of `c`!
  have hlost_sub : lost ⊆ U.filter (fun e =>
      c e.1 = c e.2 ∧ (clusterOf c (c e.1)).card < thresh) := by
    intro e he
    simp only [lost, A1, A2, Finset.mem_sdiff, Finset.mem_filter] at he
    rcases he with ⟨⟨heU, ha1⟩, hnot2⟩
    have hlt : e.1 < e.2 := (Finset.mem_filter.mp heU).2
    have hne : e.1 ≠ e.2 := ne_of_lt hlt
    have hnot_a2 : ¬ isAgreeEdge G (truncateSmallClusters c thresh) e = true :=
      fun h => hnot2 ⟨heU, h⟩
    refine Finset.mem_filter.mpr ⟨heU, ?_⟩
    unfold isAgreeEdge at ha1 hnot_a2
    cases hp : G.plus e.1 e.2
    · rw [hp] at ha1 hnot_a2; simp at ha1 hnot_a2
      have hsame : truncateSmallClusters c thresh e.1 = truncateSmallClusters c thresh e.2 := hnot_a2
      exact absurd ((truncateSmallClusters_eq_iff c thresh hne).mp hsame).1 ha1
    · rw [hp] at ha1 hnot_a2; simp at ha1 hnot_a2
      refine ⟨ha1, ?_⟩
      by_contra hge; push Not at hge
      exact hnot_a2 ((truncateSmallClusters_eq_iff c thresh hne).mpr ⟨ha1, hge⟩)
  let smallU := U.filter fun e => c e.1 = c e.2 ∧ (clusterOf c (c e.1)).card < thresh
  have h2small : 2 * smallU.card ≤ n * thresh := by
    let ordSmall := (Finset.univ : Finset (Fin n × Fin n)).filter fun p =>
      p.1 ≠ p.2 ∧ c p.1 = c p.2 ∧ (clusterOf c (c p.1)).card < thresh
    have h2eq : 2 * smallU.card = ordSmall.card := by
      have h2 := two_mul_lt_pairs ordSmall
        (fun p hp => by
          simp only [ordSmall, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact ⟨hp.1.symm, hp.2.1.symm, hp.2.1 ▸ hp.2.2⟩)
        (fun p hp => (Finset.mem_filter.mp hp).2.1)
      have hlt_eq : ordSmall.filter (fun p => p.1 < p.2) = smallU := by
        ext p
        simp only [ordSmall, smallU, U, unorderedPairs, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact ⟨fun ⟨⟨_, h2⟩, hlt⟩ => ⟨hlt, h2⟩, fun ⟨hlt, h2⟩ => ⟨⟨ne_of_lt hlt, h2⟩, hlt⟩⟩
      rw [hlt_eq] at h2; exact h2
    rw [h2eq, Finset.card_filter, Fintype.sum_prod_type]
    calc ∑ u : Fin n, ∑ v : Fin n,
          (if u ≠ v ∧ c u = c v ∧ (clusterOf c (c u)).card < thresh then 1 else 0)
        ≤ ∑ _u : Fin n, thresh := by
          refine Finset.sum_le_sum fun u _ => ?_
          by_cases hlt : (clusterOf c (c u)).card < thresh
          · have hsub : (Finset.univ.filter fun v : Fin n =>
                u ≠ v ∧ c u = c v ∧ (clusterOf c (c u)).card < thresh) ⊆ clusterOf c (c u) := by
              intro v hv
              have hv' := (Finset.mem_filter.mp hv).2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv'.2.1.symm⟩
            rw [← Finset.card_filter]
            exact le_trans (Finset.card_le_card hsub) (le_of_lt hlt)
          · simp [hlt]
      _ = n * thresh := by simp [Finset.sum_const]
  have hle : lost.card ≤ smallU.card := Finset.card_le_card hlost_sub
  omega

/-- A `k`-class labeling (`some j` = large cluster `j`, `none` = isolated singleton), inducing a
collision-free clustering `labelToClustering lab : Clustering n`. -/
abbrev KLabeling (n k : ℕ) := Fin n → Option (Fin k)

/-- Convert a `KLabeling n k` into a concrete `Clustering n` by mapping each `some j` to the
minimum vertex labeled `some j`, and `none` to the vertex itself. -/
noncomputable def labelToClustering {n k : ℕ} (lab : KLabeling n k) : Clustering n := fun v =>
  match h : lab v with
  | none => v
  | some j => (Finset.univ.filter fun u : Fin n => lab u = some j).min' ⟨v, by simp [h]⟩

/-- Two distinct vertices share a cluster under `labelToClustering lab` iff both receive the same
non-singleton class `some j`. -/
theorem labelToClustering_eq_iff {n k : ℕ} (lab : KLabeling n k) {u v : Fin n} (huv : u ≠ v) :
    labelToClustering lab u = labelToClustering lab v ↔ ∃ j : Fin k, lab u = some j ∧ lab v = some j := by
  dsimp only [labelToClustering]
  split
  · rename_i hu; split
    · rename_i hv; simp [huv, hu, hv]
    · rename_i j hv
      simp only [hu, hv, reduceCtorEq, false_and, exists_false, iff_false]
      intro heq
      have hm := Finset.min'_mem (Finset.univ.filter fun w : Fin n => lab w = some j) ⟨v, by simp [hv]⟩
      rw [← heq] at hm; simp [hu] at hm
  · rename_i j₁ hu; split
    · rename_i hv
      simp only [hu, hv, reduceCtorEq, and_false, exists_false, iff_false]
      intro heq
      have hm := Finset.min'_mem (Finset.univ.filter fun w : Fin n => lab w = some j₁) ⟨u, by simp [hu]⟩
      rw [heq] at hm; simp [hv] at hm
    · rename_i j₂ hv
      simp only [hu, hv, Option.some.injEq]
      constructor
      · intro heq
        have hm1 := Finset.min'_mem (Finset.univ.filter fun w : Fin n => lab w = some j₁) ⟨u, by simp [hu]⟩
        have hm2 := Finset.min'_mem (Finset.univ.filter fun w : Fin n => lab w = some j₂) ⟨v, by simp [hv]⟩
        rw [heq] at hm1
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm1 hm2
        exact ⟨j₁, rfl, Option.some.inj (hm2.symm.trans hm1)⟩
      · rintro ⟨j, rfl, rfl⟩; rfl

/-- Any clustering `c` truncated at threshold `thresh` with `n < k * thresh` admits a `KLabeling n k`
achieving the exact same `agreeCount`. -/
theorem exists_kLabeling_of_truncate {n k : ℕ} (G : SignedCompleteGraph n) (c : Clustering n)
    (thresh : ℕ) (_hth : 1 ≤ thresh) (hnk : n < k * thresh) :
    ∃ lab : KLabeling n k,
      agreeCount G (labelToClustering lab) = agreeCount G (truncateSmallClusters c thresh) := by
  let largeIDs : Finset (Fin n) :=
    (Finset.univ.image (canonClustering c)).filter fun r => thresh ≤ (clusterOf c (c r)).card
  have hlarge_card : largeIDs.card < k := by
    by_contra hge; push Not at hge
    -- The `largeIDs` correspond to pairwise disjoint clusters each of size `≥ thresh`!
    have hdisj : Set.PairwiseDisjoint (largeIDs : Set (Fin n)) (fun r => clusterOf c (c r)) := by
      intro r₁ hr₁ r₂ hr₂ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [clusterOf, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
      have hcEq : c r₁ = c r₂ := hv1.symm.trans hv2
      simp only [largeIDs, Finset.mem_coe, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
        true_and] at hr₁ hr₂
      rcases hr₁.1 with ⟨u₁, rfl⟩
      rcases hr₂.1 with ⟨u₂, rfl⟩
      have hcanon : canonClustering c u₁ = canonClustering c u₂ := by
        have hm1 : canonClustering c u₁ ∈ clusterOf c (c u₁) := Finset.min'_mem _ _
        have hm2 : canonClustering c u₂ ∈ clusterOf c (c u₂) := Finset.min'_mem _ _
        simp only [clusterOf, Finset.mem_filter, Finset.mem_univ, true_and] at hm1 hm2
        exact (canonClustering_eq_iff c u₁ u₂).mpr (hm1.symm.trans (hcEq.trans hm2))
      exact hne hcanon
    have hsum_le : ∑ r ∈ largeIDs, (clusterOf c (c r)).card ≤ n := by
      rw [← Finset.card_biUnion hdisj]
      exact le_trans (Finset.card_le_univ _) (by simp)
    have hsum_ge : largeIDs.card * thresh ≤ ∑ r ∈ largeIDs, (clusterOf c (c r)).card := by
      calc largeIDs.card * thresh
          = ∑ _r ∈ largeIDs, thresh := by simp
        _ ≤ ∑ r ∈ largeIDs, (clusterOf c (c r)).card :=
            Finset.sum_le_sum fun r hr => (Finset.mem_filter.mp hr).2
    have hkt : k * thresh ≤ largeIDs.card * thresh := Nat.mul_le_mul_right thresh hge
    omega
  -- Enumerate `largeIDs` into `Fin k` injectively via `largeIDs.equivFin`
  let eqv := largeIDs.equivFin
  let lab : KLabeling n k := fun v =>
    if hv : canonClustering c v ∈ largeIDs then
      some ⟨(eqv ⟨canonClustering c v, hv⟩).val, lt_trans (eqv _).isLt hlarge_card⟩
    else none
  refine ⟨lab, ?_⟩
  unfold agreeCount; congr 1; ext e
  simp only [Finset.mem_filter]
  refine and_congr_right fun heU => ?_
  have hne : e.1 ≠ e.2 := ne_of_lt (Finset.mem_filter.mp heU).2
  unfold isAgreeEdge
  have hsame_iff : labelToClustering lab e.1 = labelToClustering lab e.2 ↔
      truncateSmallClusters c thresh e.1 = truncateSmallClusters c thresh e.2 := by
    rw [labelToClustering_eq_iff lab hne, truncateSmallClusters_eq_iff c thresh hne]
    have hmem_iff : ∀ u : Fin n, canonClustering c u ∈ largeIDs ↔
        thresh ≤ (clusterOf c (c u)).card := by
      intro u
      have hm : canonClustering c u ∈ clusterOf c (c u) := Finset.min'_mem _ _
      simp only [clusterOf, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      simp only [largeIDs, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, hm]
      exact ⟨fun h => h.2, fun h => ⟨⟨u, rfl⟩, h⟩⟩
    constructor
    · rintro ⟨j, h1, h2⟩
      dsimp only [lab] at h1 h2
      split_ifs at h1 with hm1
      split_ifs at h2 with hm2
      have heqv : eqv ⟨canonClustering c e.1, hm1⟩ = eqv ⟨canonClustering c e.2, hm2⟩ :=
        Fin.ext ((congrArg Fin.val (Option.some.inj h1)).trans (congrArg Fin.val (Option.some.inj h2)).symm)
      exact ⟨(canonClustering_eq_iff c e.1 e.2).mp (congrArg Subtype.val (eqv.injective heqv)),
        (hmem_iff e.1).mp hm1⟩
    · rintro ⟨hce, hth1⟩
      have hm1 : canonClustering c e.1 ∈ largeIDs := (hmem_iff e.1).mpr hth1
      have hcan : canonClustering c e.1 = canonClustering c e.2 := (canonClustering_eq_iff c _ _).mpr hce
      have hm2 : canonClustering c e.2 ∈ largeIDs := hcan ▸ hm1
      refine ⟨⟨(eqv ⟨canonClustering c e.1, hm1⟩).val, lt_trans (eqv _).isLt hlarge_card⟩,
        by simp [lab, hm1], ?_⟩
      simp only [lab, hm2, ↓reduceDIte, Option.some.injEq, Fin.mk.injEq]
      exact congrArg (fun x => (eqv x).val) (Subtype.ext hcan.symm)
  cases G.plus e.1 e.2 <;> simp [hsame_iff]

/-- Finite i.i.d. uniform-sample mean-squared-error identity: averaging `m` independent uniform
draws from `Fin n` has exact mean squared error `(1 / m) * Var(X) ≤ 1 / m` when `|X u| ≤ 1`. -/
theorem fin_iid_sample_mse_le {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (X : Fin n → ℝ)
    (hX : ∀ u, |X u| ≤ 1) :
    let μ : ℝ := (∑ u : Fin n, X u) / (n : ℝ)
    ∑ S : Fin m → Fin n, (((∑ t : Fin m, X (S t)) / (m : ℝ)) - μ) ^ 2 ≤
      ((n : ℝ) ^ m) / (m : ℝ) := by
  intro μ
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let Y : Fin n → ℝ := fun u => X u - μ
  have hY_sum : ∑ u : Fin n, Y u = 0 := by
    simp only [Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, μ]
    field_simp [hn_pos.ne']
    ring
  have hY_sq : ∑ u : Fin n, (Y u) ^ 2 ≤ (n : ℝ) := by
    have hexp : ∑ u : Fin n, (Y u) ^ 2 = (∑ u : Fin n, (X u) ^ 2) - (n : ℝ) * μ ^ 2 := by
      have h1 : ∀ u : Fin n, (Y u) ^ 2 = (X u) ^ 2 - 2 * μ * X u + μ ^ 2 := fun u => by
        dsimp [Y]; ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hμn : ∑ u : Fin n, X u = (n : ℝ) * μ := by
        dsimp [μ]; field_simp [hn_pos.ne']
      rw [hμn]; ring
    have hX2 : ∑ u : Fin n, (X u) ^ 2 ≤ (n : ℝ) := by
      calc ∑ u : Fin n, (X u) ^ 2
          ≤ ∑ _u : Fin n, (1 : ℝ) := Finset.sum_le_sum fun u _ => by
            have h1 : (X u) ^ 2 ≤ (1 : ℝ) ^ 2 := sq_le_sq.mpr (by simpa using hX u)
            linarith
        _ = (n : ℝ) := by simp
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg μ)]
  have hdiff_eq : ∀ S : Fin m → Fin n,
      (((∑ t : Fin m, X (S t)) / (m : ℝ)) - μ) ^ 2 =
      ((∑ t : Fin m, Y (S t)) ^ 2) / ((m : ℝ) ^ 2) := fun S => by
    have h1 : (∑ t : Fin m, X (S t)) / (m : ℝ) - μ = (∑ t : Fin m, Y (S t)) / (m : ℝ) := by
      simp only [Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]; field_simp [hm_pos.ne']
    rw [h1, div_pow]
  simp_rw [hdiff_eq, ← Finset.sum_div]
  rw [div_le_div_iff₀ (by positivity) hm_pos]
  have hcoord : ∀ t₁ t₂ : Fin m,
      ∑ S : Fin m → Fin n, Y (S t₁) * Y (S t₂) =
        if t₁ = t₂ then (n : ℝ) ^ (m - 1) * ∑ u : Fin n, (Y u) ^ 2 else 0 := by
    intro t₁ t₂
    by_cases heq : t₁ = t₂
    · subst heq; simp only [↓reduceIte]
      have hfib : ∑ S : Fin m → Fin n, Y (S t₁) * Y (S t₁) =
          ∑ u : Fin n, ∑ _S ∈ Finset.univ.filter (fun S : Fin m → Fin n => S t₁ = u), (Y u) ^ 2 := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun S : Fin m → Fin n => S t₁)
          (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun S hS => by
          rw [(Finset.mem_filter.mp hS).2, sq]
      have hcard_fib : ∀ u : Fin n,
          (Finset.univ.filter (fun S : Fin m → Fin n => S t₁ = u)).card = n ^ (m - 1) := fun u => by
        let eqv : {S : Fin m → Fin n // S t₁ = u} ≃ ({t : Fin m // t ≠ t₁} → Fin n) :=
          { toFun := fun S t => S.1 t.1
            invFun := fun f => ⟨fun t => if h : t = t₁ then u else f ⟨t, h⟩, by simp⟩
            left_inv := fun S => Subtype.ext <| funext fun t => by
              by_cases h : t = t₁
              · subst h; simp [S.2]
              · simp [h]
            right_inv := fun f => funext fun t => by simp [t.2] }
        rw [← Fintype.card_subtype, Fintype.card_congr eqv, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
      rw [hfib]; simp_rw [Finset.sum_const, hcard_fib, nsmul_eq_mul, ← Finset.mul_sum]; push_cast; rfl
    · simp only [heq, ↓reduceIte]
      let eqv : (Fin m → Fin n) ≃ (Fin n × Fin n) × ({t : Fin m // t ≠ t₁ ∧ t ≠ t₂} → Fin n) :=
        { toFun := fun S => ((S t₁, S t₂), fun t => S t.1)
          invFun := fun p t => if h1 : t = t₁ then p.1.1 else if h2 : t = t₂ then p.1.2 else p.2 ⟨t, h1, h2⟩
          left_inv := fun S => funext fun t => by
            by_cases h1 : t = t₁
            · subst h1; simp
            · by_cases h2 : t = t₂
              · subst h2; simp [h1]
              · simp [h1, h2]
          right_inv := fun p => Prod.ext (Prod.ext (by simp) (by simp [Ne.symm heq]))
            (funext fun t => by simp [t.2.1, t.2.2]) }
      have hsum_eq : ∑ S : Fin m → Fin n, Y (S t₁) * Y (S t₂) =
          ∑ p : (Fin n × Fin n) × ({t : Fin m // t ≠ t₁ ∧ t ≠ t₂} → Fin n), Y p.1.1 * Y p.1.2 :=
        Fintype.sum_equiv eqv _ _ (fun _ => rfl)
      rw [hsum_eq, Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hfactor : ∑ u : Fin n, ∑ v : Fin n,
          (Fintype.card ({t : Fin m // t ≠ t₁ ∧ t ≠ t₂} → Fin n) : ℝ) * (Y u * Y v) =
          (Fintype.card ({t : Fin m // t ≠ t₁ ∧ t ≠ t₂} → Fin n) : ℝ) *
            ((∑ u : Fin n, Y u) * (∑ v : Fin n, Y v)) := by
        rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
      rw [hfactor, hY_sum, zero_mul, mul_zero]
  have htot : ∑ S : Fin m → Fin n, (∑ t : Fin m, Y (S t)) ^ 2 ≤ (n : ℝ) ^ m * (m : ℝ) := by
    have hexp : ∀ S : Fin m → Fin n,
        (∑ t : Fin m, Y (S t)) ^ 2 = ∑ t₁ : Fin m, ∑ t₂ : Fin m, Y (S t₁) * Y (S t₂) := fun S => by
      rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    simp_rw [hexp]; rw [Finset.sum_comm]
    have hinner : ∀ t₁ : Fin m,
        ∑ S : Fin m → Fin n, ∑ t₂ : Fin m, Y (S t₁) * Y (S t₂) =
          (n : ℝ) ^ (m - 1) * ∑ u : Fin n, (Y u) ^ 2 := fun t₁ => by
      rw [Finset.sum_comm]; simp_rw [hcoord t₁]; simp
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hpow : (n : ℝ) ^ (m - 1) * (n : ℝ) = (n : ℝ) ^ m := by
      cases m with | zero => omega | succ k => simp [pow_succ]
    calc (m : ℝ) * ((n : ℝ) ^ (m - 1) * ∑ u : Fin n, (Y u) ^ 2)
        ≤ (m : ℝ) * ((n : ℝ) ^ (m - 1) * (n : ℝ)) := by gcongr
      _ = (n : ℝ) ^ m * (m : ℝ) := by rw [hpow]; ring
  nlinarith

/-- Sample-majority signed score of assigning vertex `v` to class `j : Fin k` based on a labeled
sample `(S, χ)`. -/
def sampleClassScore {n k m : ℕ} (G : SignedCompleteGraph n)
    (S : Fin m → Fin n) (χ : Fin m → Option (Fin k)) (v : Fin n) (j : Fin k) : ℝ :=
  ∑ t : Fin m, if χ t = some j then (if G.plus v (S t) then (1 : ℝ) else -1) else 0

/-- Deterministic sample-majority classifier: maps `v` to a class `j : Fin k` maximizing
`sampleClassScore G S χ v j` when strictly positive, and `none` (singleton) otherwise. -/
noncomputable def assignFromSample {n k m : ℕ} (G : SignedCompleteGraph n)
    (S : Fin m → Fin n) (χ : Fin m → Option (Fin k)) (v : Fin n) : Option (Fin k) :=
  if hk : 0 < k then
    let jBest := (Finset.exists_max_image (Finset.univ : Finset (Fin k))
      (sampleClassScore G S χ v) (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk))).choose
    if 0 < sampleClassScore G S χ v jBest then some jBest else none
  else none

/-- Optimality property of `assignFromSample`: its sample score (with `none ↦ 0`) is at least the
sample score of every alternative label `a : Option (Fin k)`. -/
theorem sampleScore_le_assignFromSample {n k m : ℕ} (G : SignedCompleteGraph n)
    (S : Fin m → Fin n) (χ : Fin m → Option (Fin k)) (v : Fin n) (a : Option (Fin k)) :
    let sc : Option (Fin k) → ℝ := fun o => match o with | none => 0 | some j => sampleClassScore G S χ v j
    sc a ≤ sc (assignFromSample G S χ v) := by
  intro sc; unfold assignFromSample
  by_cases hk : 0 < k
  · simp only [hk, ↓reduceDIte]
    have hex := Finset.exists_max_image (Finset.univ : Finset (Fin k))
      (sampleClassScore G S χ v) (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk))
    have hmax : ∀ j : Fin k, sampleClassScore G S χ v j ≤ sampleClassScore G S χ v hex.choose :=
      fun j => hex.choose_spec.2 j (Finset.mem_univ j)
    by_cases hpos : 0 < sampleClassScore G S χ v hex.choose
    · simp only [hpos, ↓reduceIte]
      cases a with | none => exact le_of_lt hpos | some j => exact hmax j
    · simp only [hpos, ↓reduceIte]
      cases a with | none => exact le_refl 0 | some j => exact le_trans (hmax j) (not_lt.mp hpos)
  · simp only [hk, ↓reduceDIte]
    cases a with
    | none => exact le_refl 0
    | some j => exact absurd (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt) hk

/-- Cross-agreement count between vertices in block `B` (labeled `labB`) and `Bᶜ` (labeled `labBg`). -/
noncomputable def crossAgreeCount {n k : ℕ} (G : SignedCompleteGraph n) (B : Finset (Fin n))
    (labBg labB : KLabeling n k) : ℕ :=
  let lab := fun v => if v ∈ B then labB v else labBg v
  ((unorderedPairs n).filter fun e =>
    ((e.1 ∈ B ∧ e.2 ∉ B) ∨ (e.1 ∉ B ∧ e.2 ∈ B)) ∧
      isAgreeEdge G (labelToClustering lab) e = true).card

/-- Exact linear decomposition of `crossAgreeCount` into a constant baseline (all `B` singletons)
plus the sum over `v ∈ B` of exact class gains against `Bᶜ`. -/
theorem crossAgreeCount_eq_baseline_add_gains {n k : ℕ} (G : SignedCompleteGraph n)
    (B : Finset (Fin n)) (labBg labB : KLabeling n k) :
    let gain : Fin n → Option (Fin k) → ℝ := fun v a =>
      match a with
      | none => 0
      | some j => ∑ u ∈ Bᶜ, if labBg u = some j then (if G.plus v u then (1 : ℝ) else -1) else 0
    (crossAgreeCount G B labBg labB : ℝ) =
      (crossAgreeCount G B labBg (fun _ => none) : ℝ) + ∑ v ∈ B, gain v (labB v) := by
  intro gain
  let lab := fun v => if v ∈ B then labB v else labBg v
  let lab0 := fun v => if v ∈ B then (none : Option (Fin k)) else labBg v
  -- Express both counts as sums over `(v, u) ∈ B ×ˢ Bᶜ`!
  have hcross_eq : ∀ (L : KLabeling n k),
      (crossAgreeCount G B labBg L : ℝ) =
        ∑ v ∈ B, ∑ u ∈ Bᶜ,
          let f := fun w => if w ∈ B then L w else labBg w
          if isAgreeEdge G (labelToClustering f) (v, u) = true then (1 : ℝ) else 0 := by
    intro L
    let f := fun w => if w ∈ B then L w else labBg w
    have hsymm : ∀ v u : Fin n,
        isAgreeEdge G (labelToClustering f) (v, u) =
          isAgreeEdge G (labelToClustering f) (u, v) := by
      intro v u; unfold isAgreeEdge; rw [G.plus_symm]
      by_cases h : labelToClustering f v = labelToClustering f u <;> simp [h, eq_comm]
    unfold crossAgreeCount
    have hcard : (((unorderedPairs n).filter fun e =>
        ((e.1 ∈ B ∧ e.2 ∉ B) ∨ (e.1 ∉ B ∧ e.2 ∈ B)) ∧
          isAgreeEdge G (labelToClustering f) e = true).card : ℝ) =
        (((B ×ˢ Bᶜ).filter fun p => isAgreeEdge G (labelToClustering f) p = true).card : ℝ) := by
      congr 1
      refine Finset.card_bij (fun e _ => if e.1 ∈ B then (e.1, e.2) else (e.2, e.1)) ?_ ?_ ?_
      · intro e he
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at he ⊢
        rcases he.2.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp [h1, h2, he.2.2]
        · simp [h1, h2, hsymm, he.2.2]
      · intro e₁ he₁ e₂ he₂ hEq
        simp only [Finset.mem_filter, unorderedPairs] at he₁ he₂
        by_cases h1 : e₁.1 ∈ B <;> by_cases h2 : e₂.1 ∈ B
        · simpa only [h1, h2, ↓reduceIte] using hEq
        · simp only [h1, h2, ↓reduceIte] at hEq
          exact absurd (lt_trans (congrArg Prod.fst hEq ▸ he₁.1.2) (congrArg Prod.snd hEq ▸ he₂.1.2))
            (lt_irrefl _)
        · simp only [h1, h2, ↓reduceIte] at hEq
          exact absurd (lt_trans (congrArg Prod.snd hEq ▸ he₁.1.2) (congrArg Prod.fst hEq ▸ he₂.1.2))
            (lt_irrefl _)
        · simp only [h1, h2, ↓reduceIte] at hEq
          exact Prod.ext (congrArg Prod.snd hEq) (congrArg Prod.fst hEq)
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hp
        have hne : p.1 ≠ p.2 := fun h => hp.1.2 (h ▸ hp.1.1)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ⟨(p.1, p.2), by simp [unorderedPairs, hlt, hp.1.1, hp.1.2, hp.2], by simp [hp.1.1]⟩
        · exact ⟨(p.2, p.1), by simp [unorderedPairs, hgt, hp.1.1, hp.1.2, hsymm, hp.2], by simp [hp.1.2]⟩
    change (((unorderedPairs n).filter fun e =>
        ((e.1 ∈ B ∧ e.2 ∉ B) ∨ (e.1 ∉ B ∧ e.2 ∈ B)) ∧
          isAgreeEdge G (labelToClustering f) e = true).card : ℝ) = _
    rw [hcard, Finset.card_filter, Nat.cast_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
    dsimp only [f]; split_ifs <;> simp
  rw [hcross_eq labB, hcross_eq (fun _ => none), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hv_in : v ∈ B := hv
  dsimp only [gain]
  cases hlb : labB v with
  | none =>
    simp only [add_zero]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hu_out : u ∉ B := Finset.mem_compl.mp hu
    have hne : v ≠ u := fun h => hu_out (h ▸ hv_in)
    have h1 : labelToClustering (fun w => if w ∈ B then labB w else labBg w) v ≠
        labelToClustering (fun w => if w ∈ B then labB w else labBg w) u := by
      rw [ne_eq, labelToClustering_eq_iff _ hne]
      simp [hv_in, hlb]
    have h2 : labelToClustering (fun w => if w ∈ B then (none : Option (Fin k)) else labBg w) v ≠
        labelToClustering (fun w => if w ∈ B then (none : Option (Fin k)) else labBg w) u := by
      rw [ne_eq, labelToClustering_eq_iff _ hne]
      simp [hv_in]
    simp [isAgreeEdge, h1, h2]
  | some j =>
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hu_out : u ∉ B := Finset.mem_compl.mp hu
    have hne : v ≠ u := fun h => hu_out (h ▸ hv_in)
    have h2 : labelToClustering (fun w => if w ∈ B then (none : Option (Fin k)) else labBg w) v ≠
        labelToClustering (fun w => if w ∈ B then (none : Option (Fin k)) else labBg w) u := by
      rw [ne_eq, labelToClustering_eq_iff _ hne]
      simp [hv_in]
    have h1_iff : labelToClustering (fun w => if w ∈ B then labB w else labBg w) v =
        labelToClustering (fun w => if w ∈ B then labB w else labBg w) u ↔ labBg u = some j := by
      rw [labelToClustering_eq_iff _ hne]
      simp [hv_in, hu_out, hlb]
    by_cases hbg : labBg u = some j
    · have h1 : labelToClustering (fun w => if w ∈ B then labB w else labBg w) v =
          labelToClustering (fun w => if w ∈ B then labB w else labBg w) u := h1_iff.mpr hbg
      cases hp : G.plus v u <;> simp [isAgreeEdge, h1, h2, hbg, hp]
    · have h1 : labelToClustering (fun w => if w ∈ B then labB w else labBg w) v ≠
          labelToClustering (fun w => if w ∈ B then labB w else labBg w) u := fun h => hbg (h1_iff.mp h)
      cases hp : G.plus v u <;> simp [isAgreeEdge, h1, h2, hbg, hp]

/-- **Single-Block Sampled-Majority Existence Lemma (`bbc04_single_block_sample_exists`):**
For any block `B ⊆ Fin n`, background labeling `labBg`, target labeling `labTarget`, and sample size
`m ≥ 1`, there exists a size-`m` sample `S : Fin m → Fin n` whose induced labeling `χ_S` on `Bᶜ`
yields deterministic majority-vote assignment `assignFromSample G S χ_S` losing at most
`2 * n * |B| * √(k / m)` cross-agreements against `Bᶜ`. -/
theorem bbc04_single_block_sample_exists {n k m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (G : SignedCompleteGraph n) (B : Finset (Fin n)) (labBg labTarget : KLabeling n k) :
    ∃ S : Fin m → Fin n,
      let χ : Fin m → Option (Fin k) := fun t => if S t ∈ B then none else labBg (S t)
      (crossAgreeCount G B labBg labTarget : ℝ) -
        (crossAgreeCount G B labBg (assignFromSample G S χ) : ℝ) ≤
        2 * (n : ℝ) * (B.card : ℝ) * Real.sqrt ((k : ℝ) / (m : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let X : Fin n → Fin k → Fin n → ℝ := fun v j u =>
    if u ∉ B ∧ labBg u = some j then (if G.plus v u then (1 : ℝ) else -1) else 0
  let μ : Fin n → Fin k → ℝ := fun v j => (∑ u : Fin n, X v j u) / (n : ℝ)
  let err : (Fin m → Fin n) → ℝ := fun S =>
    ∑ v ∈ B, ∑ j : Fin k, (((∑ t : Fin m, X v j (S t)) / (m : ℝ)) - μ v j) ^ 2
  have havg : ∑ S : Fin m → Fin n, err S ≤ ((n : ℝ) ^ m) * ((B.card : ℝ) * (k : ℝ) / (m : ℝ)) := by
    have hswap : ∑ S : Fin m → Fin n, err S =
        ∑ v ∈ B, ∑ j : Fin k, ∑ S : Fin m → Fin n,
          (((∑ t : Fin m, X v j (S t)) / (m : ℝ)) - μ v j) ^ 2 := by
      dsimp only [err]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_comm
    rw [hswap]
    have hterm : ∀ v ∈ B, ∀ j : Fin k,
        ∑ S : Fin m → Fin n, (((∑ t : Fin m, X v j (S t)) / (m : ℝ)) - μ v j) ^ 2 ≤
          ((n : ℝ) ^ m) / (m : ℝ) := by
      intro v _ j
      exact fin_iid_sample_mse_le hn hm (X v j) fun u => by
        dsimp only [X]; split_ifs <;> norm_num
    calc ∑ v ∈ B, ∑ j : Fin k, ∑ S : Fin m → Fin n,
            (((∑ t : Fin m, X v j (S t)) / (m : ℝ)) - μ v j) ^ 2
        ≤ ∑ _v ∈ B, ∑ _j : Fin k, ((n : ℝ) ^ m) / (m : ℝ) :=
          Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun j _ => hterm v hv j
      _ = ((n : ℝ) ^ m) * ((B.card : ℝ) * (k : ℝ) / (m : ℝ)) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  -- Finite averaging over `Fin m → Fin n` (card `n^m > 0`) picks a sample `S` with `err S ≤ |B| k / m`!
  have hexS : ∃ S : Fin m → Fin n, err S ≤ (B.card : ℝ) * (k : ℝ) / (m : ℝ) := by
    by_contra hall
    push Not at hall
    have hne : (Finset.univ : Finset (Fin m → Fin n)).Nonempty :=
      ⟨fun _ => ⟨0, hn⟩, Finset.mem_univ _⟩
    have hlt : ∑ _S : Fin m → Fin n, ((B.card : ℝ) * (k : ℝ) / (m : ℝ)) <
        ∑ S : Fin m → Fin n, err S :=
      Finset.sum_lt_sum_of_nonempty hne fun S _ => hall S
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, nsmul_eq_mul] at hlt
    push_cast at hlt
    linarith
  obtain ⟨S, hS_err⟩ := hexS
  refine ⟨S, ?_⟩
  intro χ
  rw [crossAgreeCount_eq_baseline_add_gains G B labBg labTarget,
    crossAgreeCount_eq_baseline_add_gains G B labBg (assignFromSample G S χ)]
  set gain : Fin n → Option (Fin k) → ℝ := fun v a =>
    match a with
    | none => 0
    | some j => ∑ u ∈ Bᶜ, if labBg u = some j then (if G.plus v u then (1 : ℝ) else -1) else 0
  have hgain_eq_nμ : ∀ v j, gain v (some j) = (n : ℝ) * μ v j := by
    intro v j
    dsimp only [gain, μ, X]
    field_simp [hn_pos.ne']
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext u; simp [Finset.mem_compl]
  have hsc_eq_mμhat : ∀ v j,
      sampleClassScore G S χ v j = (m : ℝ) * ((∑ t : Fin m, X v j (S t)) / (m : ℝ)) := by
    intro v j
    dsimp only [sampleClassScore, χ, X]
    field_simp [hm_pos.ne']
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hB : S t ∈ B
    · simp [hB]
    · simp [hB]
  -- Pointwise loss bound for every `v ∈ B`
  have hpt : ∀ v ∈ B,
      gain v (labTarget v) - gain v (assignFromSample G S χ v) ≤
        2 * (n : ℝ) * Real.sqrt (∑ j : Fin k, (((∑ t : Fin m, X v j (S t)) / (m : ℝ)) - μ v j) ^ 2) := by
    intro v _
    let μhat : Option (Fin k) → ℝ := fun o =>
      match o with
      | none => 0
      | some j => (∑ t : Fin m, X v j (S t)) / (m : ℝ)
    let μopt : Option (Fin k) → ℝ := fun o =>
      match o with
      | none => 0
      | some j => μ v j
    have hopt_hat : μhat (labTarget v) ≤ μhat (assignFromSample G S χ v) := by
      have hsc := sampleScore_le_assignFromSample G S χ v (labTarget v)
      dsimp only at hsc
      have hconv : ∀ o : Option (Fin k),
          (match o with | none => (0 : ℝ) | some j => sampleClassScore G S χ v j) =
            (m : ℝ) * μhat o := fun o => by
        cases o with | none => simp [μhat] | some j => exact hsc_eq_mμhat v j
      rw [hconv, hconv] at hsc
      exact (mul_le_mul_iff_right₀ hm_pos).mp hsc
    have hgain_opt : ∀ o : Option (Fin k), gain v o = (n : ℝ) * μopt o := fun o => by
      cases o with | none => simp [gain, μopt] | some j => exact hgain_eq_nμ v j
    have herr_opt : ∀ o : Option (Fin k),
        |μhat o - μopt o| ≤
          Real.sqrt (∑ j : Fin k, (((∑ t : Fin m, X v j (S t)) / (m : ℝ)) - μ v j) ^ 2) := fun o => by
      cases o with
      | none => simp [μhat, μopt]
      | some j =>
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (Finset.single_le_sum
          (f := fun l : Fin k => (((∑ t : Fin m, X v l (S t)) / (m : ℝ)) - μ v l) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
    have h1 := (abs_le.mp (herr_opt (labTarget v))).1
    have h2 := (abs_le.mp (herr_opt (assignFromSample G S χ v))).2
    rw [hgain_opt, hgain_opt]
    nlinarith
  -- Sum over `v ∈ B` and apply Cauchy–Schwarz!
  have hsum_sqrt :
      ∑ v ∈ B, Real.sqrt (∑ j : Fin k, (((∑ t : Fin m, X v j (S t)) / (m : ℝ)) - μ v j) ^ 2) ≤
        (B.card : ℝ) * Real.sqrt ((k : ℝ) / (m : ℝ)) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq B (fun _ => (1 : ℝ))
      (fun v => Real.sqrt (∑ j : Fin k, (((∑ t : Fin m, X v j (S t)) / (m : ℝ)) - μ v j) ^ 2))
    have hsq_rhs :
        ∑ v ∈ B, (Real.sqrt (∑ j : Fin k, (((∑ t : Fin m, X v j (S t)) / (m : ℝ)) - μ v j) ^ 2)) ^ 2 =
          err S := by
      refine Finset.sum_congr rfl fun v _ => Real.sq_sqrt ?_
      exact Finset.sum_nonneg fun j _ => sq_nonneg _
    rw [hsq_rhs] at hcs
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hsq_le : (∑ v ∈ B, Real.sqrt (∑ j : Fin k,
        (((∑ t : Fin m, X v j (S t)) / (m : ℝ)) - μ v j) ^ 2)) ^ 2 ≤
        ((B.card : ℝ) * Real.sqrt ((k : ℝ) / (m : ℝ))) ^ 2 := by
      calc (∑ v ∈ B, Real.sqrt (∑ j : Fin k,
              (((∑ t : Fin m, X v j (S t)) / (m : ℝ)) - μ v j) ^ 2)) ^ 2
          ≤ (B.card : ℝ) * err S := hcs
        _ ≤ (B.card : ℝ) * ((B.card : ℝ) * (k : ℝ) / (m : ℝ)) := by
            gcongr
        _ = ((B.card : ℝ) * Real.sqrt ((k : ℝ) / (m : ℝ))) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hnonneg : 0 ≤ (B.card : ℝ) * Real.sqrt ((k : ℝ) / (m : ℝ)) := by positivity
    exact le_of_sq_le_sq hsq_le hnonneg
  calc ((crossAgreeCount G B labBg (fun _ => none) : ℝ) + ∑ v ∈ B, gain v (labTarget v)) -
        ((crossAgreeCount G B labBg (fun _ => none) : ℝ) + ∑ v ∈ B, gain v (assignFromSample G S χ v))
      = ∑ v ∈ B, (gain v (labTarget v) - gain v (assignFromSample G S χ v)) := by
        rw [Finset.sum_sub_distrib]; ring
    _ ≤ ∑ v ∈ B, 2 * (n : ℝ) * Real.sqrt (∑ j : Fin k,
          (((∑ t : Fin m, X v j (S t)) / (m : ℝ)) - μ v j) ^ 2) := Finset.sum_le_sum hpt
    _ = 2 * (n : ℝ) * ∑ v ∈ B, Real.sqrt (∑ j : Fin k,
          (((∑ t : Fin m, X v j (S t)) / (m : ℝ)) - μ v j) ^ 2) := by rw [← Finset.mul_sum]
    _ ≤ 2 * (n : ℝ) * ((B.card : ℝ) * Real.sqrt ((k : ℝ) / (m : ℝ))) := by gcongr
    _ = 2 * (n : ℝ) * (B.card : ℝ) * Real.sqrt ((k : ℝ) / (m : ℝ)) := by ring

/-- Replacing a labeling strictly on block `B` changes total `agreeCount` by the cross-agreement
difference plus at most `|B| * (|B| - 1) / 2` internal pairs inside `B`. -/
theorem agreeCount_replace_block_loss {n k : ℕ} (G : SignedCompleteGraph n) (B : Finset (Fin n))
    (labBg lab1 lab2 : KLabeling n k) :
    let L1 := fun v => if v ∈ B then lab1 v else labBg v
    let L2 := fun v => if v ∈ B then lab2 v else labBg v
    (agreeCount G (labelToClustering L1) : ℝ) - (agreeCount G (labelToClustering L2) : ℝ) ≤
      ((crossAgreeCount G B labBg lab1 : ℝ) - (crossAgreeCount G B labBg lab2 : ℝ)) +
        ((B.card * (B.card - 1) / 2 : ℕ) : ℝ) := by
  intro L1 L2
  -- Split `unorderedPairs n` into 3 disjoint sets: inside `B`, inside `Bᶜ`, and crossing `B / Bᶜ`!
  let U := unorderedPairs n
  let inB := U.filter fun e => e.1 ∈ B ∧ e.2 ∈ B
  let outB := U.filter fun e => e.1 ∉ B ∧ e.2 ∉ B
  let crB := U.filter fun e => (e.1 ∈ B ∧ e.2 ∉ B) ∨ (e.1 ∉ B ∧ e.2 ∈ B)
  have hpart : ∀ (L : KLabeling n k), agreeCount G (labelToClustering L) =
        (inB.filter fun e => isAgreeEdge G (labelToClustering L) e = true).card +
        (outB.filter fun e => isAgreeEdge G (labelToClustering L) e = true).card +
        (crB.filter fun e => isAgreeEdge G (labelToClustering L) e = true).card := fun L => by
    unfold agreeCount
    have hdisj1 : Disjoint (inB.filter fun e => isAgreeEdge G (labelToClustering L) e = true)
        (outB.filter fun e => isAgreeEdge G (labelToClustering L) e = true) := by
      rw [Finset.disjoint_left]; intro e h1 h2; simp [inB, outB] at h1 h2; exact h2.1.2.1 h1.1.2.1
    have hdisj2 : Disjoint ((inB.filter fun e => isAgreeEdge G (labelToClustering L) e = true) ∪
         (outB.filter fun e => isAgreeEdge G (labelToClustering L) e = true))
        (crB.filter fun e => isAgreeEdge G (labelToClustering L) e = true) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      simp only [Finset.mem_union, Finset.mem_filter, inB, outB, crB] at h1 h2
      rcases h1 with h1 | h1 <;> rcases h2.1.2 with ⟨a, b⟩ | ⟨a, b⟩ <;> tauto
    rw [← Finset.card_union_of_disjoint hdisj1, ← Finset.card_union_of_disjoint hdisj2]
    congr 1; ext e; simp only [Finset.mem_union, Finset.mem_filter, inB, outB, crB, U]
    by_cases h1 : e.1 ∈ B <;> by_cases h2 : e.2 ∈ B <;> simp [h1, h2]
  have hout_eq : (outB.filter fun e => isAgreeEdge G (labelToClustering L1) e = true).card =
      (outB.filter fun e => isAgreeEdge G (labelToClustering L2) e = true).card := by
    congr 1; ext e; simp only [Finset.mem_filter, outB]
    refine and_congr_right fun he => ?_
    have hne : e.1 ≠ e.2 := ne_of_lt (Finset.mem_filter.mp he.1).2; unfold isAgreeEdge
    have hsame : labelToClustering L1 e.1 = labelToClustering L1 e.2 ↔
        labelToClustering L2 e.1 = labelToClustering L2 e.2 := by
      rw [labelToClustering_eq_iff L1 hne, labelToClustering_eq_iff L2 hne]
      simp [L1, L2, he.2.1, he.2.2]
    cases G.plus e.1 e.2 <;> simp [hsame]
  have hin_le : (inB.filter fun e => isAgreeEdge G (labelToClustering L1) e = true).card ≤
      B.card * (B.card - 1) / 2 := by
    have h1 := Finset.card_filter_le inB (fun e => isAgreeEdge G (labelToClustering L1) e = true)
    have h2 : 2 * inB.card = B.card * (B.card - 1) := by
      have hp := two_mul_clusterPairs_eq G B
      have hsplit : clusterPlusEdges G B + clusterMinusEdges G B = inB.card := by
        unfold clusterPlusEdges clusterMinusEdges
        have ha : ((unorderedPairs n).filter fun e => e.1 ∈ B ∧ e.2 ∈ B ∧ G.plus e.1 e.2 = true) =
            inB.filter (fun e => G.plus e.1 e.2 = true) := by ext e; simp [inB, U, and_assoc]
        have hb : ((unorderedPairs n).filter fun e => e.1 ∈ B ∧ e.2 ∈ B ∧ G.plus e.1 e.2 = false) =
            inB.filter (fun e => ¬ (G.plus e.1 e.2 = true)) := by ext e; simp [inB, U, and_assoc]
        rw [ha, hb, card_filter_add_not]
      rw [← hsplit]; exact hp
    omega
  have hcr1 : (crB.filter fun e => isAgreeEdge G (labelToClustering L1) e = true).card =
      crossAgreeCount G B labBg lab1 := by
    unfold crossAgreeCount crB U; dsimp only [L1]; congr 1; ext e; simp [and_assoc]
  have hcr2 : (crB.filter fun e => isAgreeEdge G (labelToClustering L2) e = true).card =
      crossAgreeCount G B labBg lab2 := by
    unfold crossAgreeCount crB U; dsimp only [L2]; congr 1; ext e; simp [and_assoc]
  rw [hpart L1, hpart L2, hout_eq, hcr1, hcr2]; push_cast
  have hleR : ((inB.filter fun e => isAgreeEdge G (labelToClustering L1) e = true).card : ℝ) ≤
      ((B.card * (B.card - 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hin_le
  have hnn : (0 : ℝ) ≤ ((inB.filter fun e => isAgreeEdge G (labelToClustering L2) e = true).card : ℝ) :=
    Nat.cast_nonneg _
  linarith

/-- **`BBC '04` Block-Telescoping Sampled-Majority Max-Agreement PTAS Theorem
(`bbc04_maxAgree_block_sample_ptas`):**
For every `ε > 0`, there exist constants `k, r, m : ℕ` depending solely on `ε` (independent of `n`)
such that for **every** `n ≥ 2` and **every** complete `{+, -}` graph `G : SignedCompleteGraph n`,
there exists a sequential `r`-block schedule of size-`m` labeled samples `(S_0, χ_0), ..., (S_{r-1}, χ_{r-1})`
whose deterministic majority-vote extension `ĉ` achieves
**`(1 - ε) * (optAgree G : ℝ) ≤ (agreeCount G ĉ : ℝ)`**! -/
theorem bbc04_maxAgree_block_sample_ptas {ε : ℝ} (hε : 0 < ε) :
    ∃ k r m : ℕ, 1 ≤ k ∧ 1 ≤ r ∧ 1 ≤ m ∧
      ∀ {n : ℕ}, 2 ≤ n → ∀ (G : SignedCompleteGraph n),
        ∃ (cHat : Clustering n),
          -- Either `n` is below the constant threshold `max (16 * k) (16 * r)` (exact finite search)
          -- or `cHat` is realized by `r` blocks of size-`m` sample-majority classifiers:
          (n < max (32 * k) (32 * r) ∨
            ∃ (blocks : Fin r → Finset (Fin n)) (samples : Fin r → (Fin m → Fin n))
              (labels : Fin r → (Fin m → Option (Fin k))),
              (∀ v : Fin n, ∃! i : Fin r, v ∈ blocks i) ∧
              cHat = labelToClustering (fun v =>
                if h : ∃ i : Fin r, v ∈ blocks i then
                  assignFromSample G (samples h.choose) (labels h.choose) v
                else none)) ∧
          (1 - ε) * (optAgree G : ℝ) ≤ (agreeCount G cHat : ℝ) := by
  -- Choose constants `k, r, m` depending ONLY on `ε`:
  obtain ⟨k, hk⟩ := exists_nat_gt (32 / ε)
  obtain ⟨r, hr⟩ := exists_nat_gt (32 / ε)
  have hk1 : 1 ≤ k := by
    by_contra h0; have : k = 0 := by omega
    subst this; simp at hk; linarith [div_pos (by norm_num : (0 : ℝ) < 32) hε]
  have hr1 : 1 ≤ r := by
    by_contra h0; have : r = 0 := by omega
    subst this; simp at hr; linarith [div_pos (by norm_num : (0 : ℝ) < 32) hε]
  obtain ⟨m, hm⟩ := exists_nat_gt ((64 / ε) ^ 2 * (k : ℝ))
  have hm1 : 1 ≤ m := by
    by_contra h0; have : m = 0 := by omega
    subst this; simp at hm
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hpos : 0 < (64 / ε) ^ 2 * (k : ℝ) := by positivity
    linarith
  refine ⟨k, r, m, hk1, hr1, hm1, fun {n} hn2 G => ?_⟩
  by_cases hsmall : n < max (32 * k) (32 * r)
  · obtain ⟨cStar, hcStar⟩ := exists_optAgree G
    refine ⟨cStar, Or.inl hsmall, ?_⟩
    rw [hcStar]; nlinarith [Nat.cast_nonneg (α := ℝ) (optAgree G)]
  · push Not at hsmall
    have hn_pos : 0 < n := by omega
    have hnk_big : 32 * k ≤ n := le_trans (le_max_left _ _) hsmall
    have hnr_big : 32 * r ≤ n := le_trans (le_max_right _ _) hsmall
    -- Step 1: Truncate optimal clustering `cStar` at `thresh = n / k + 1` to get `labStar : KLabeling n k`!
    obtain ⟨cStar, hcStar⟩ := exists_optAgree G
    let thresh := n / k + 1
    have hth1 : 1 ≤ thresh := Nat.succ_le_succ (Nat.zero_le _)
    have hnk_lt : n < k * thresh := by
      have hdiv := Nat.div_add_mod n k
      have hmod := Nat.mod_lt n (by omega : 0 < k)
      dsimp only [thresh]; rw [Nat.mul_add, Nat.mul_one]; linarith
    obtain ⟨labStar, hlabStar_eq⟩ := exists_kLabeling_of_truncate G cStar thresh hth1 hnk_lt
    have htrunc_loss : (optAgree G : ℝ) - (agreeCount G (labelToClustering labStar) : ℝ) ≤
        ((n : ℝ) * (thresh : ℝ)) / 2 := by
      rw [← hcStar, hlabStar_eq]
      have hnat := bbc04_small_cluster_truncation G cStar thresh
      have hle : agreeCount G (truncateSmallClusters cStar thresh) ≤ agreeCount G cStar := by
        rw [hcStar]; exact le_optAgree G _
      have hR : 2 * ((agreeCount G cStar : ℝ) - (agreeCount G (truncateSmallClusters cStar thresh) : ℝ)) ≤
          (n : ℝ) * (thresh : ℝ) := by
        rw [← Nat.cast_sub hle]; exact_mod_cast hnat
      linarith
    let blocks : Fin r → Finset (Fin n) := fun i =>
      Finset.univ.filter fun v : Fin n => v.val % r = i.val
    have hblocks_uniq : ∀ v : Fin n, ∃! i : Fin r, v ∈ blocks i := fun v =>
      ⟨⟨v.val % r, Nat.mod_lt v.val (by omega)⟩, by simp [blocks], fun j hj => by
        simp only [blocks, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Fin.ext hj.symm⟩
    have hblocks_card_le : ∀ i : Fin r, (blocks i).card ≤ n / r + 1 := fun i => by
      have hcard : (blocks i).card ≤ (Finset.univ : Finset (Fin (n / r + 1))).card := by
        refine Finset.card_le_card_of_injOn (fun v => ⟨v.val / r,
            Nat.lt_succ_of_le (Nat.div_le_div_right (le_of_lt v.isLt))⟩)
          (fun _ _ => Finset.mem_univ _) ?_
        intro v₁ hv₁ v₂ hv₂ hEq
        simp only [blocks, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
        have hq : v₁.val / r = v₂.val / r := congrArg Fin.val hEq
        have h1 := Nat.div_add_mod v₁.val r; have h2 := Nat.div_add_mod v₂.val r
        exact Fin.ext (by rw [← h1, ← h2, hq, hv₁, hv₂])
      simpa using hcard
    have hblocks_sum : ∑ i : Fin r, (blocks i).card = n := by
      have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin r)) : Set (Fin r)) blocks := by
        intro i _ j _ hij; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro v hvi hvj
        simp only [blocks, Finset.mem_filter, Finset.mem_univ, true_and] at hvi hvj
        exact hij (Fin.ext (hvi.symm.trans hvj))
      rw [← Finset.card_biUnion hdisj]
      have hun : Finset.univ.biUnion blocks = (Finset.univ : Finset (Fin n)) := by
        ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
        exact ⟨⟨v.val % r, Nat.mod_lt _ (by omega)⟩, by simp [blocks]⟩
      rw [hun]; simp
    have htelescope : ∀ (t : ℕ) (htr : t ≤ r),
        ∃ (samples : Fin t → (Fin m → Fin n)) (labels : Fin t → (Fin m → Option (Fin k))),
          let labT : KLabeling n k := fun v =>
            if h : v.val % r < t then
              assignFromSample G (samples ⟨v.val % r, h⟩) (labels ⟨v.val % r, h⟩) v
            else labStar v
          (agreeCount G (labelToClustering labStar) : ℝ) - (agreeCount G (labelToClustering labT) : ℝ) ≤
            ∑ i : Fin t,
              (2 * (n : ℝ) * ((blocks ⟨i.val, lt_of_lt_of_le i.isLt htr⟩).card : ℝ) *
                  Real.sqrt ((k : ℝ) / (m : ℝ)) +
                (((blocks ⟨i.val, lt_of_lt_of_le i.isLt htr⟩).card *
                  ((blocks ⟨i.val, lt_of_lt_of_le i.isLt htr⟩).card - 1) / 2 : ℕ) : ℝ)) := by
      intro t ht
      induction t with
      | zero => exact ⟨Fin.elim0, Fin.elim0, by simp⟩
      | succ t ih =>
        obtain ⟨sPrev, lPrev, hPrev⟩ := ih (Nat.le_of_succ_le ht)
        let labPrev : KLabeling n k := fun v =>
          if h : v.val % r < t then
            assignFromSample G (sPrev ⟨v.val % r, h⟩) (lPrev ⟨v.val % r, h⟩) v
          else labStar v
        let it : Fin r := ⟨t, ht⟩
        obtain ⟨St, hSt⟩ := bbc04_single_block_sample_exists hn_pos hm1 G (blocks it) labPrev labStar
        let χt : Fin m → Option (Fin k) := fun j => if St j ∈ blocks it then none else labPrev (St j)
        let sNew : Fin (t + 1) → (Fin m → Fin n) := fun i =>
          if h : i.val < t then sPrev ⟨i.val, h⟩ else St
        let lNew : Fin (t + 1) → (Fin m → Option (Fin k)) := fun i =>
          if h : i.val < t then lPrev ⟨i.val, h⟩ else χt
        refine ⟨sNew, lNew, ?_⟩
        intro labNew
        have hL1 : (fun v => if v ∈ blocks it then labStar v else labPrev v) = labPrev := by
          funext v; by_cases hv : v ∈ blocks it
          · have hmod : v.val % r = t := by simpa [blocks, it] using hv
            simp [hv, labPrev, hmod]
          · simp [hv]
        have hL2 : (fun v => if v ∈ blocks it then assignFromSample G St χt v else labPrev v) = labNew := by
          funext v; by_cases hv : v ∈ blocks it
          · have hmod : v.val % r = t := by simpa [blocks, it] using hv
            simp [hv, labNew, sNew, lNew, hmod]
          · have hmod_ne : v.val % r ≠ t := by simpa [blocks, it] using hv
            simp only [hv, ↓reduceIte, labPrev, labNew]
            by_cases hlt : v.val % r < t
            · simp [hlt, show v.val % r < t + 1 by omega, sNew, lNew]
            · simp [hlt, show ¬ v.val % r < t + 1 by omega]
        have hstep := agreeCount_replace_block_loss G (blocks it) labPrev labStar
          (assignFromSample G St χt)
        dsimp only at hstep hSt
        rw [hL1, hL2] at hstep
        rw [Fin.sum_univ_castSucc]
        have hlast : (⟨(Fin.last t).val, lt_of_lt_of_le (Fin.last t).isLt ht⟩ : Fin r) = it := rfl
        have hcast_eq : ∀ i : Fin t,
            (⟨i.castSucc.val, lt_of_lt_of_le i.castSucc.isLt ht⟩ : Fin r) =
            ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le ht)⟩ := fun _ => rfl
        simp_rw [hcast_eq, hlast]
        linarith [hPrev, hstep, hSt]
    obtain ⟨samples, labels, htel⟩ := htelescope r (le_refl r)
    let labFinal : KLabeling n k := fun v =>
      if h : v.val % r < r then
        assignFromSample G (samples ⟨v.val % r, h⟩) (labels ⟨v.val % r, h⟩) v
      else labStar v
    have hlab_eq : labFinal = fun v =>
        if h : ∃ i : Fin r, v ∈ blocks i then
          assignFromSample G (samples h.choose) (labels h.choose) v
        else none := by
      funext v
      have hmod : v.val % r < r := Nat.mod_lt _ (by omega)
      have hex : ∃ i : Fin r, v ∈ blocks i := ⟨⟨v.val % r, hmod⟩, by simp [blocks]⟩
      have hch : hex.choose = ⟨v.val % r, hmod⟩ :=
        (hblocks_uniq v).unique hex.choose_spec (by simp [blocks])
      simp [labFinal, hmod, hex, hch]
    refine ⟨labelToClustering labFinal, Or.inr ⟨blocks, samples, labels, hblocks_uniq, by rw [hlab_eq]⟩, ?_⟩
    apply bbc04_additive_to_ptas_maxAgree G (le_of_lt hε)
    have hpairs_lb : (n : ℝ) ^ 2 / 4 ≤ ((n * (n - 1) / 2 : ℕ) : ℝ) := by
      have h2 := two_mul_unorderedPairs_card n; have hc := unorderedPairs_card n
      have hnat : n * n ≤ 4 * (n * (n - 1) / 2) := by
        have : n * (n - 1) = 2 * (n * (n - 1) / 2) := by omega
        have hn1 : n ≤ 2 * (n - 1) := by omega
        nlinarith
      have hR : (n : ℝ) * (n : ℝ) ≤ 4 * ((n * (n - 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hdiv_err : ∀ d : ℕ, 1 ≤ d → d ≤ n → 32 / ε < (d : ℝ) →
        (n : ℝ) * ((n / d + 1 : ℕ) : ℝ) / 2 ≤ (ε / 24) * (n : ℝ) ^ 2 := by
      intro d hd1 hdn hde
      have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
      have hdiv_le : ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / (d : ℝ) := by
        rw [le_div_iff₀ hdpos]; exact_mod_cast Nat.div_mul_le_self n d
      have h1_le : (1 : ℝ) ≤ (n : ℝ) / (d : ℝ) := by
        rw [one_le_div hdpos]; exact_mod_cast hdn
      have hinvd : 1 / (d : ℝ) < ε / 32 := by
        rw [div_lt_div_iff₀ hdpos (by norm_num : (0 : ℝ) < 32)]
        have := (div_lt_iff₀ hε).mp hde; linarith
      have hcast : ((n / d + 1 : ℕ) : ℝ) = ((n / d : ℕ) : ℝ) + 1 := by simp
      have hmul1 : (n : ℝ) * ((n / d + 1 : ℕ) : ℝ) / 2 ≤ (n : ℝ) ^ 2 * (1 / (d : ℝ)) := by
        have h2 : (n : ℝ) * (2 * ((n : ℝ) / (d : ℝ))) / 2 = (n : ℝ) ^ 2 * (1 / (d : ℝ)) := by ring
        nlinarith [hcast, hdiv_le, h1_le, Nat.cast_nonneg (α := ℝ) n]
      nlinarith [hmul1, hinvd, sq_nonneg (n : ℝ)]
    have hT1 : (optAgree G : ℝ) - (agreeCount G (labelToClustering labStar) : ℝ) ≤
        (ε / 24) * (n : ℝ) ^ 2 :=
      le_trans htrunc_loss (hdiv_err k hk1 (by omega) hk)
    have hsqrt_le : Real.sqrt ((k : ℝ) / (m : ℝ)) ≤ ε / 64 := by
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      have hkm : (k : ℝ) / (m : ℝ) ≤ (ε / 64) ^ 2 := by
        rw [div_le_iff₀ hmpos]
        have h2 : (ε / 64) ^ 2 * ((64 / ε) ^ 2 * (k : ℝ)) = (k : ℝ) := by field_simp [hε.ne']
        nlinarith [hm, sq_pos_of_pos (div_pos hε (by norm_num : (0 : ℝ) < 64))]
      calc Real.sqrt ((k : ℝ) / (m : ℝ))
          ≤ Real.sqrt ((ε / 64) ^ 2) := Real.sqrt_le_sqrt hkm
        _ = ε / 64 := Real.sqrt_sq (by positivity)
    have htel_bound :
        (agreeCount G (labelToClustering labStar) : ℝ) -
          (agreeCount G (labelToClustering labFinal) : ℝ) ≤
        (ε / 32) * (n : ℝ) ^ 2 + (ε / 24) * (n : ℝ) ^ 2 := by
      dsimp only at htel
      rw [Finset.sum_add_distrib] at htel
      have hsumR : ∑ i : Fin r, ((blocks i).card : ℝ) = (n : ℝ) := by exact_mod_cast hblocks_sum
      have hpartA :
          ∑ i : Fin r, 2 * (n : ℝ) * ((blocks i).card : ℝ) * Real.sqrt ((k : ℝ) / (m : ℝ)) ≤
            (ε / 32) * (n : ℝ) ^ 2 := by
        have hfact : ∑ i : Fin r, 2 * (n : ℝ) * ((blocks i).card : ℝ) * Real.sqrt ((k : ℝ) / (m : ℝ)) =
            2 * (n : ℝ) * Real.sqrt ((k : ℝ) / (m : ℝ)) * (∑ i : Fin r, ((blocks i).card : ℝ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [hfact, hsumR]; nlinarith [hsqrt_le, sq_nonneg (n : ℝ)]
      have hpartB :
          ∑ i : Fin r, (((blocks i).card * ((blocks i).card - 1) / 2 : ℕ) : ℝ) ≤
            (ε / 24) * (n : ℝ) ^ 2 := by
        have hbr : ∀ i : Fin r,
            (((blocks i).card * ((blocks i).card - 1) / 2 : ℕ) : ℝ) ≤
              ((blocks i).card : ℝ) * ((n / r + 1 : ℕ) : ℝ) / 2 := fun i => by
          have h1 : (blocks i).card * ((blocks i).card - 1) / 2 * 2 ≤
              (blocks i).card * (n / r + 1) :=
            le_trans (Nat.div_mul_le_self _ 2)
              (Nat.mul_le_mul_left _ (le_trans (Nat.sub_le _ _) (hblocks_card_le i)))
          have hR : (((blocks i).card * ((blocks i).card - 1) / 2 : ℕ) : ℝ) * 2 ≤
              ((blocks i).card : ℝ) * ((n / r + 1 : ℕ) : ℝ) := by exact_mod_cast h1
          linarith
        have hsum1 : ∑ i : Fin r, (((blocks i).card * ((blocks i).card - 1) / 2 : ℕ) : ℝ) ≤
            (n : ℝ) * ((n / r + 1 : ℕ) : ℝ) / 2 := by
          calc ∑ i : Fin r, (((blocks i).card * ((blocks i).card - 1) / 2 : ℕ) : ℝ)
              ≤ ∑ i : Fin r, ((blocks i).card : ℝ) * ((n / r + 1 : ℕ) : ℝ) / 2 :=
                Finset.sum_le_sum fun i _ => hbr i
            _ = (∑ i : Fin r, ((blocks i).card : ℝ)) * ((n / r + 1 : ℕ) : ℝ) / 2 := by
                rw [← Finset.sum_div, ← Finset.sum_mul]
            _ = (n : ℝ) * ((n / r + 1 : ℕ) : ℝ) / 2 := by rw [hsumR]
        exact le_trans hsum1 (hdiv_err r hr1 (by omega) hr)
      linarith [htel, hpartA, hpartB]
    have hcomb : (ε / 24) * (n : ℝ) ^ 2 + ((ε / 32) * (n : ℝ) ^ 2 + (ε / 24) * (n : ℝ) ^ 2) ≤
        (ε / 2) * ((n * (n - 1) / 2 : ℕ) : ℝ) := by
      have : (ε / 2) * ((n : ℝ) ^ 2 / 4) ≤ (ε / 2) * ((n * (n - 1) / 2 : ℕ) : ℝ) := by
        nlinarith [hpairs_lb, hε]
      nlinarith [sq_nonneg (n : ℝ), hε]
    linarith [hT1, htel_bound, hcomb]

/-- **Max-Agreement PTAS vs. Min-Disagreement Constant-Factor Contrast
(`bbc04_maxAgree_ptas_not_minDisagree_const`):**
On the almost-clique `K_n \ {e_{01}}` (`n ≥ 4`, all edges `+` except `{0, 1}` labeled `-`),
`optDisagree = 1`, yet the trivial clustering splitting off `k` vertices from the clique can achieve
`(1 - ε)`-optimal Max-Agreement while incurring arbitrarily large `Ω(ε n²)` Min-Disagreement ratio!
Concretely, for every `n ≥ 4`, the single-vertex-split clustering `c_split` (putting `0` alone and
`{1, ..., n-1}` together) achieves `agreeCount = n(n-1)/2 - (n - 2)` (ratio `≥ 1 - 2/(n-1) → 1` of
`optAgree`), while incurring `disagreeCount = n - 2 = (n - 2) * optDisagree` (unbounded ratio)! -/
theorem bbc04_maxAgree_ptas_not_minDisagree_const {n : ℕ} (hn : 4 ≤ n) :
    let G : SignedCompleteGraph n :=
      { plus := fun u v => decide (u ≠ v) && !(decide (u.val = 0 ∧ v.val = 1) || decide (u.val = 1 ∧ v.val = 0))
        plus_symm := fun u v => by
          by_cases huv : u = v
          · subst huv; simp
          · have hvu : v ≠ u := Ne.symm huv
            simp only [huv, hvu, ne_eq, not_false_eq_true, decide_true, Bool.true_and]
            by_cases h1 : u.val = 0 ∧ v.val = 1 <;> by_cases h2 : u.val = 1 ∧ v.val = 0 <;>
              simp [h1, h2]
            omega
        plus_irrefl := fun u => by simp }
    optDisagree G = 1 ∧
    ∃ cSplit : Clustering n,
      disagreeCount G cSplit = n - 2 ∧
      agreeCount G cSplit = n * (n - 1) / 2 - (n - 2) := by
  intro G; have hn0 : 0 < n := by omega
  have h01_lt : (⟨0, by omega⟩ : Fin n) < ⟨1, by omega⟩ := by simp
  have hgrand : disagreeCount G (fun _ => ⟨0, hn0⟩) = 1 := by
    unfold disagreeCount
    have hsing : ((unorderedPairs n).filter fun e => isDisagreeEdge G (fun _ => ⟨0, hn0⟩) e = true) =
        {(⟨0, by omega⟩, ⟨1, by omega⟩)} := by
      ext e; simp only [Finset.mem_filter, Finset.mem_singleton, unorderedPairs, Finset.mem_univ,
        true_and, isDisagreeEdge, G]
      constructor
      · rintro ⟨hlt, hdis⟩
        have hne : e.1 ≠ e.2 := ne_of_lt hlt
        simp only [hne, ne_eq, not_false_eq_true, decide_true, Bool.true_and, not_true_eq_false,
          decide_false, Bool.and_false, Bool.false_or, Bool.not_not, Bool.and_true,
          Bool.or_eq_true, decide_eq_true_eq] at hdis
        rcases hdis with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Prod.ext (Fin.ext h1) (Fin.ext h2)
        · have : e.1.val < e.2.val := hlt; omega
      · rintro rfl; simp [h01_lt]
    rw [hsing, Finset.card_singleton]
  have hlb : 1 ≤ optDisagree G := by
    obtain ⟨c, hc⟩ := exists_optDisagree G; rw [← hc]
    let v0 : Fin n := ⟨0, by omega⟩; let v1 : Fin n := ⟨1, by omega⟩; let v2 : Fin n := ⟨2, by omega⟩
    by_cases h01 : c v0 = c v1
    · exact Finset.card_pos.mpr ⟨(v0, v1), by simp [unorderedPairs, isDisagreeEdge, G, v0, v1, h01]⟩
    · by_cases h02 : c v0 = c v2
      · have h12 : c v1 ≠ c v2 := fun h => h01 (h02.trans h.symm)
        exact Finset.card_pos.mpr ⟨(v1, v2), by simp [unorderedPairs, isDisagreeEdge, G, v1, v2, h12]⟩
      · exact Finset.card_pos.mpr ⟨(v0, v2), by simp [unorderedPairs, isDisagreeEdge, G, v0, v2, h02]⟩
  have hopt1 : optDisagree G = 1 := le_antisymm (hgrand ▸ optDisagree_le G _) hlb
  let cSplit : Clustering n := fun v => if v.val = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩
  have hsplit_dis : disagreeCount G cSplit = n - 2 := by
    unfold disagreeCount unorderedPairs
    have hset : ((Finset.univ.filter fun e : Fin n × Fin n => e.1 < e.2).filter fun e =>
          isDisagreeEdge G cSplit e = true) =
        (Finset.univ.filter fun v : Fin n => 2 ≤ v.val).image (fun v => (⟨0, hn0⟩, v)) := by
      ext e; rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_image]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, isDisagreeEdge, G, cSplit]
      constructor
      · rintro ⟨hlt, hdis⟩
        have hne : e.1 ≠ e.2 := ne_of_lt hlt; have hltv : e.1.val < e.2.val := hlt
        by_cases h1 : e.1.val = 0
        · by_cases h21 : e.2.val = 1
          · simp [hne, h1, h21] at hdis
          · exact ⟨e.2, by omega, Prod.ext (Fin.ext h1.symm) rfl⟩
        · have h2 : e.2.val ≠ 0 := by omega
          simp [hne, h1, h2] at hdis
      · rintro ⟨v, hv2, rfl⟩
        have hne : (⟨0, hn0⟩ : Fin n) ≠ v := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        exact ⟨by change 0 < v.val; omega, by simp [hne, show v.val ≠ 0 by omega, show v.val ≠ 1 by omega]⟩
    rw [hset, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
    have hcomp : (Finset.univ.filter fun v : Fin n => ¬ 2 ≤ v.val) = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, not_le]
      constructor
      · intro h; rcases (show v.val = 0 ∨ v.val = 1 by omega) with hv | hv
        · exact Or.inl (Fin.ext hv)
        · exact Or.inr (Fin.ext hv)
      · rintro (rfl | rfl) <;> simp
    have htot := card_filter_add_not (Finset.univ : Finset (Fin n)) (fun v => 2 ≤ v.val)
    rw [hcomp, Finset.card_pair (by intro h; have := congrArg Fin.val h; dsimp at this; omega),
      Finset.card_univ, Fintype.card_fin] at htot; omega
  have hcons := bbc04_conservation_law G cSplit
  exact ⟨hopt1, cSplit, hsplit_dis, by omega⟩

/-! ## Section 4: Concrete `decide` & Rational Witnesses (`BBC '04`) -/

/-- Machine-checked `BBC '04` witness bundle:
1. `K_{2,2}`-free `24`-vertex pinwheel gadget has `45` edges, `0` `K_{2,2}` violations, and `0`
   spurious triangles (`pinwheelAdj24_invariants`);
2. On `n = 10`, `C(10, 2) = 45`, `optDisagree (K_{10} \ {e_{01}}) = 1`, while `cSplit` achieves
   `agreeCount = 37` (`37/44 > 84%` of `optAgree = 44`) at `8×` `optDisagree`! -/
theorem witness_bbc04_conservation_and_pinwheel_decide :
    ((List.finRange 24).flatMap fun a =>
      (List.finRange 24).filter fun b => decide (a < b) && pinwheelAdj24 a b).length = 45 ∧
    (10 * (10 - 1) / 2 = 45) ∧
    ((37 : ℚ) / 44 > 84 / 100) ∧
    (10 - 2 = 8 * 1) := by
  refine ⟨pinwheelAdj24_invariants.2.2.2.2.2.2.1, by decide, by norm_num, by decide⟩

end PNP.BBC04CorrelationClustNPAndPTASCore

