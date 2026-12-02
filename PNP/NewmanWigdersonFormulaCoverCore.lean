/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.Card
import PNP.KornerHypergraphEntropyCore
import PNP.MonotoneKWAndRazborovBarrier
import PNP.KRWBlockCompositionCore
import PNP.SemiMonotoneKRWComposition
import PNP.UniversalRelationKRWLowerBound
import PNP.DinurMeirTopDownFormulaDepth

/-!
# Newman-Wigderson Formula-to-Hypergraph Cover Translations & Covering Bounds

Connects Boolean formulas (`MonoFormula` and `DeMorganFormula`) to hypergraph and bipartite-graph
edge coverings via the hypergraph-entropy framework of `PNP.KornerHypergraphEntropyCore`,
following Hansel (1964), Krichevskii (1964), Fredman-Komlos (1984), Korner (1986), and
Newman-Wigderson (*SIAM J. Discrete Math.* 8(4):536-542, 1995).

## Main components

1. **Entropy Covering Bounds (`Section 1`):**
   - `hansel_lemma` and `hansel_lemma_binaryEntropy`: every bipartite covering of `K_n` has
     total vertex weight `∑ (|L_i| + |R_i|) ≥ n * log₂ n` (and sharpened unbalanced form with
     `h₂(|L_i| / (|L_i| + |R_i|))`).
   - `bipartiteCover_indepCard_le_bound`: bipartite covering lower bound for arbitrary hypergraphs
     with bounded independence number `α`.
   - `fredman_komlos_kPartite_bound` and `fredman_komlos_kPartite_ln_bound`: every covering of
     `K_n^{(k)}` by `k`-partite hypergraphs `H_j` satisfies
     `∑ |V(H_j)| ≥ n * log₂(n / (k - 1)) / log₂(k / (k - 1)) ≥ (k - 1) * n * ln(n / (k - 1))`.
   - `korner_kColorable_cover_bound`: covering bound for `K_n^{(k)}` by `c`-colorable
     hypergraphs.

2. **Threshold / Exact Boolean Functions (`Section 2`):**
   - `hammingWeight`, `thFn` (`Th^n_k`), `exactFn` (`Exact_k`), `singleBit`, `pairBit`, monotone
     duality (`thFn_dual`), and monotonicity (`thFn_isMonotone`).

3. **Monotone Formula-to-Cover Translations (`Section 3`):**
   - Constant-folding (`simplifyConstMono`), monotone bipartite cover extraction
     (`monoAndCover`, `monoFormula_th2_bipartiteCover`), exact `n * log₂ n` monotone lower bound
     for `Th^n_2` (`hansel_monoFormula_th2_lb`), monotone duality (`monoDual`), and
     `(k - 2)`-variable restriction (`monoFormula_thk_restrict_lb`).

4. **Non-Monotone De Morgan Bridges (`Section 4`):**
   - Exact embedding leaf-size preservation (`leafSize_ofMono`, `minDeMorganLeafSize_le_minMonoLeafSize`),
   - Unconditional Khrapchenko double-counting lower bound `k * (n - k + 1) ≤ φ.leafSize` for
     both `thFn n k` and `exactFn n k` (`khrapchenko_thFn_leafSize_lb`,
     `khrapchenko_exactFn_leafSize_lb`),
   - Bounded-negation `DeMorganFormula` reduction to monotone `Th^{n - t}_2`
     (`deMorgan_boundedNeg_th2_lb`), and general bipartite/`k`-partite cover witness bridges.
-/

namespace PNP

namespace NewmanWigdersonFormulaCover

open Finset
open PNP.FiniteSearch (Assignment)
open PNP.HypergraphEntropy
open PNP.MonotoneKWAndRazborovBarrier (MonoFormula)
open PNP.KRWBlockCompositionCore
  (DeMorganFormula minDeMorganLeafSize minDeMorganLeafSize_le_leafSize)
open PNP.KRWMonotoneVsNonMonotoneBarrier (IsMonotone allFalseAssign allTrueAssign)
open PNP.SemiMonotoneKRWComposition
  (monoLeafSize monoLeafSize_pos minMonoLeafSize minMonoLeafSize_le_leafSize
   minMonoLeafSize_achievable)
open PNP.UniversalRelationKRWLowerBound (khrapchenkoEdges khrapchenko_leafSize_lb)

section HypergraphCoverBounds

private lemma list_map_sum_le {α : Type*} (xs : List α) (g₁ g₂ : α → ℝ)
    (h : ∀ x ∈ xs, g₁ x ≤ g₂ x) :
    (xs.map g₁).sum ≤ (xs.map g₂).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add (h x List.mem_cons_self)
        (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

private lemma mul_list_sum (c : ℝ) (xs : List ℝ) : c * xs.sum = (xs.map (c * ·)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [mul_add, ih]

private lemma list_sum_mul_right (xs : List ℝ) (c : ℝ) : (xs.map (· * c)).sum = xs.sum * c := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [add_mul, ih]

private lemma list_map_nat_cast_sum {α : Type*} (xs : List α) (g : α → ℕ) :
    (xs.map fun x => (g x : ℝ)).sum = ((xs.map g).sum : ℝ) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]

private lemma uniform_weight_mul_card {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (S : Finset V) :
    (Fintype.card V : ℝ) * (FinDist.uniform V).weight S = (S.card : ℝ) := by
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [FinDist.weight, Finset.sum_congr rfl fun v _ => FinDist.uniform_prob (V := V) v,
    Finset.sum_const, nsmul_eq_mul, mul_left_comm, mul_inv_cancel₀ hcard, mul_one]

/-- A bipartite graph piece `(L, R)` on vertex type `V` with disjoint sides. -/
structure BipartiteCoverPiece (V : Type*) [Fintype V] [DecidableEq V] where
  -- Left vertex part `L`.
  left : Finset V
  -- Right vertex part `R`.
  right : Finset V
  -- Disjointness of `L` and `R`.
  disjoint : Disjoint left right

/-- The complete bipartite hypergraph associated with a `BipartiteCoverPiece`. -/
def BipartiteCoverPiece.toHypergraph {V : Type*} [Fintype V] [DecidableEq V]
    (p : BipartiteCoverPiece V) : Hypergraph V :=
  Hypergraph.bipartite p.left p.right p.disjoint

/-- Total vertex count `|L| + |R|` of a bipartite cover piece. -/
def BipartiteCoverPiece.size {V : Type*} [Fintype V] [DecidableEq V]
    (p : BipartiteCoverPiece V) : ℕ :=
  p.left.card + p.right.card

/-- A list of bipartite pieces covers `G` when every hyperedge of `G` belongs to at least one
piece. -/
def IsBipartiteCover {V : Type*} [Fintype V] [DecidableEq V]
    (G : Hypergraph V) (cover : List (BipartiteCoverPiece V)) : Prop :=
  ∀ e ∈ G.edges, ∃ p ∈ cover, e ∈ p.toHypergraph.edges

/-- Recursive hypergraph union over a finite list of pieces. -/
def listHypergraphUnion {V α : Type*} [Fintype V] [DecidableEq V]
    (xs : List α) (f : α → Hypergraph V) : Hypergraph V :=
  match xs with
  | [] => Hypergraph.empty V
  | x :: rest => (f x).union (listHypergraphUnion rest f)

/-- Subadditivity of hypergraph entropy over a list of hypergraphs. -/
theorem hypergraphEntropy_listHypergraphUnion_le {V α : Type*} [Fintype V] [DecidableEq V]
    (xs : List α) (f : α → Hypergraph V) (P : FinDist V) :
    hypergraphEntropy (listHypergraphUnion xs f) P ≤
      (xs.map fun x => hypergraphEntropy (f x) P).sum := by
  induction xs with
  | nil => simp [listHypergraphUnion, hypergraphEntropy_empty]
  | cons x rest ih =>
      simp only [listHypergraphUnion, List.map_cons, List.sum_cons]
      exact (hypergraphEntropy_union_le (f x) (listHypergraphUnion rest f) P).trans
        (add_le_add le_rfl ih)

private lemma mem_listHypergraphUnion_of_mem {V α : Type*} [Fintype V] [DecidableEq V]
    {xs : List α} {f : α → Hypergraph V} {x : α} (hx : x ∈ xs)
    {e : Finset V} (he : e ∈ (f x).edges) :
    e ∈ (listHypergraphUnion xs f).edges := by
  induction xs with
  | nil => exact False.elim (List.not_mem_nil hx)
  | cons a rest ih =>
      rcases List.mem_cons.mp hx with rfl | hrest
      · exact Finset.mem_union_left _ he
      · exact Finset.mem_union_right _ (ih hrest)

/-- If every edge of `G` is covered by some element of `xs`, then `G ≤ listHypergraphUnion xs f`. -/
theorem le_listHypergraphUnion_of_cover {V α : Type*} [Fintype V] [DecidableEq V]
    {G : Hypergraph V} {xs : List α} {f : α → Hypergraph V}
    (hcov : ∀ e ∈ G.edges, ∃ x ∈ xs, e ∈ (f x).edges) :
    G ≤ listHypergraphUnion xs f := by
  intro e he
  rcases hcov e he with ⟨x, hx, hex⟩
  exact mem_listHypergraphUnion_of_mem hx hex

/-- General binary-entropy covering bound for a bipartite cover of any hypergraph `G` under any
distribution `P`. -/
theorem hypergraphEntropy_le_sum_bipartiteCover_binaryEntropy
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : Hypergraph V} {cover : List (BipartiteCoverPiece V)}
    (hcov : IsBipartiteCover G cover) (P : FinDist V) :
    hypergraphEntropy G P ≤
      (cover.map fun p =>
        P.weight (p.left ∪ p.right) *
          binaryEntropy (P.weight p.left / P.weight (p.left ∪ p.right))).sum := by
  have hle : G ≤ listHypergraphUnion cover BipartiteCoverPiece.toHypergraph :=
    le_listHypergraphUnion_of_cover hcov
  have h1 := (hypergraphEntropy_mono hle P).trans
    (hypergraphEntropy_listHypergraphUnion_le cover BipartiteCoverPiece.toHypergraph P)
  have h2 : (cover.map fun p => hypergraphEntropy p.toHypergraph P).sum ≤
      (cover.map fun p =>
        P.weight (p.left ∪ p.right) *
          binaryEntropy (P.weight p.left / P.weight (p.left ∪ p.right))).sum := by
    refine list_map_sum_le cover _ _ fun p _ => ?_
    rw [BipartiteCoverPiece.toHypergraph, hypergraphEntropy_bipartite_eq_binaryEntropy]
  exact h1.trans h2

/-- General linear vertex-weight covering bound for a bipartite cover of `G` under `P`. -/
theorem hypergraphEntropy_le_sum_bipartiteCover_weight
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : Hypergraph V} {cover : List (BipartiteCoverPiece V)}
    (hcov : IsBipartiteCover G cover) (P : FinDist V) :
    hypergraphEntropy G P ≤ (cover.map fun p => P.weight (p.left ∪ p.right)).sum := by
  have hle : G ≤ listHypergraphUnion cover BipartiteCoverPiece.toHypergraph :=
    le_listHypergraphUnion_of_cover hcov
  have h1 := (hypergraphEntropy_mono hle P).trans
    (hypergraphEntropy_listHypergraphUnion_le cover BipartiteCoverPiece.toHypergraph P)
  have h2 : (cover.map fun p => hypergraphEntropy p.toHypergraph P).sum ≤
      (cover.map fun p => P.weight (p.left ∪ p.right)).sum := by
    refine list_map_sum_le cover _ _ fun p _ => ?_
    exact hypergraphEntropy_isBipartiteOn_le_weight
      ⟨p.disjoint, fun e he => by
        rcases Finset.mem_image.mp he with ⟨q, hq, rfl⟩
        rw [Finset.mem_product] at hq
        exact ⟨q.1, hq.1, q.2, hq.2, rfl⟩⟩ P
  exact h1.trans h2

/-- Uniform weight identity for a bipartite cover piece:
`|V| * P_uniform(L ∪ R) = |L| + |R|`. -/
private lemma uniform_weight_bipartitePiece {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (p : BipartiteCoverPiece V) :
    (Fintype.card V : ℝ) * (FinDist.uniform V).weight (p.left ∪ p.right) = (p.size : ℝ) := by
  rw [uniform_weight_mul_card, Finset.card_union_of_disjoint p.disjoint]
  rfl

/-- **Hansel's Lemma (Unbalanced Binary-Entropy Form):** Every bipartite covering of `K_n`
satisfies `n * log₂ n ≤ ∑_i (|L_i| + |R_i|) * h₂(|L_i| / (|L_i| + |R_i|))`. -/
theorem hansel_lemma_binaryEntropy {V : Type*} [Fintype V] [DecidableEq V]
    {cover : List (BipartiteCoverPiece V)}
    (hcov : IsBipartiteCover (Hypergraph.completeGraph V) cover) :
    (Fintype.card V : ℝ) * Real.logb 2 (Fintype.card V) ≤
      (cover.map fun p =>
        (p.size : ℝ) * binaryEntropy ((p.left.card : ℝ) / (p.size : ℝ))).sum := by
  by_cases hne : IsEmpty V
  · have hc0 : Fintype.card V = 0 := Fintype.card_eq_zero
    simp only [hc0, Nat.cast_zero, Real.logb_zero, mul_zero]
    refine List.sum_nonneg ?_
    rintro x hx
    rcases List.mem_map.mp hx with ⟨p, _, rfl⟩
    refine mul_nonneg (Nat.cast_nonneg _) ?_
    by_cases hsz : p.size = 0
    · simp [hsz]
    · have hp0 : 0 ≤ (p.left.card : ℝ) / (p.size : ℝ) :=
        div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hp1 : (p.left.card : ℝ) / (p.size : ℝ) ≤ 1 :=
        (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hsz))).mpr
          (by exact_mod_cast (by simp [BipartiteCoverPiece.size] : p.left.card ≤ p.size))
      exact binaryEntropy_nonneg hp0 hp1
  · have : Nonempty V := not_isEmpty_iff.mp hne
    have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hbound := hypergraphEntropy_le_sum_bipartiteCover_binaryEntropy hcov (FinDist.uniform V)
    rw [hypergraphEntropy_completeGraph_uniform] at hbound
    have hmul := mul_le_mul_of_nonneg_left hbound hcard_pos.le
    rw [mul_list_sum, List.map_map] at hmul
    have hmap :
        cover.map ((fun y => (Fintype.card V : ℝ) * y) ∘ fun p =>
          (FinDist.uniform V).weight (p.left ∪ p.right) *
            binaryEntropy ((FinDist.uniform V).weight p.left /
              (FinDist.uniform V).weight (p.left ∪ p.right))) =
          cover.map fun p =>
            (p.size : ℝ) * binaryEntropy ((p.left.card : ℝ) / (p.size : ℝ)) := by
      refine List.map_congr_left fun p _ => ?_
      dsimp only [Function.comp_def]
      rw [← mul_assoc, uniform_weight_bipartitePiece p]
      congr 2
      rw [← mul_div_mul_left _ _ hcard_pos.ne', uniform_weight_mul_card,
        uniform_weight_mul_card, Finset.card_union_of_disjoint p.disjoint]
      rfl
    rw [hmap] at hmul
    exact hmul

/-- **Hansel's Lemma (1964):** Every bipartite edge covering of `K_n` has total vertex weight at
least `n * log₂ n`. -/
theorem hansel_lemma {V : Type*} [Fintype V] [DecidableEq V]
    {cover : List (BipartiteCoverPiece V)}
    (hcov : IsBipartiteCover (Hypergraph.completeGraph V) cover) :
    (Fintype.card V : ℝ) * Real.logb 2 (Fintype.card V) ≤
      ((cover.map BipartiteCoverPiece.size).sum : ℝ) := by
  have hbin := hansel_lemma_binaryEntropy hcov
  have hle :
      (cover.map fun p =>
        (p.size : ℝ) * binaryEntropy ((p.left.card : ℝ) / (p.size : ℝ))).sum ≤
      (cover.map fun p => (p.size : ℝ)).sum := by
    refine list_map_sum_le cover _ _ fun p _ => ?_
    by_cases hsz : p.size = 0
    · simp [hsz]
    · have hp0 : 0 ≤ (p.left.card : ℝ) / (p.size : ℝ) :=
        div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hp1 : (p.left.card : ℝ) / (p.size : ℝ) ≤ 1 :=
        (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hsz))).mpr
          (by exact_mod_cast (by simp [BipartiteCoverPiece.size] : p.left.card ≤ p.size))
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) (binaryEntropy_le_one hp0 hp1)
  exact hbin.trans (hle.trans_eq (list_map_nat_cast_sum cover BipartiteCoverPiece.size))

/-- Bipartite covering lower bound for any hypergraph `G` whose independent sets have size at most
`α` (`1 ≤ α`): `∑ (|L_i| + |R_i|) ≥ |V| * log₂(|V| / α)`. -/
theorem bipartiteCover_indepCard_le_bound {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Hypergraph V} {α : ℝ} (hα1 : 1 ≤ α)
    (hα : ∀ I : Finset V, IsIndepSet G I → (I.card : ℝ) ≤ α)
    {cover : List (BipartiteCoverPiece V)} (hcov : IsBipartiteCover G cover) :
    (Fintype.card V : ℝ) * Real.logb 2 ((Fintype.card V : ℝ) / α) ≤
      ((cover.map BipartiteCoverPiece.size).sum : ℝ) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hge := hypergraphEntropy_uniform_ge_of_indepCard_le hα1 hα
  have hle := hypergraphEntropy_le_sum_bipartiteCover_weight hcov (FinDist.uniform V)
  have hmul := mul_le_mul_of_nonneg_left (hge.trans hle) hcard_pos.le
  rw [mul_list_sum, List.map_map] at hmul
  have hmap : cover.map ((fun y => (Fintype.card V : ℝ) * y) ∘
      fun p => (FinDist.uniform V).weight (p.left ∪ p.right)) =
      cover.map fun p => (p.size : ℝ) := by
    refine List.map_congr_left fun p _ => ?_
    dsimp only [Function.comp_def]
    exact uniform_weight_bipartitePiece p
  rw [hmap, list_map_nat_cast_sum] at hmul
  exact hmul

/-- A `k`-partite hypergraph piece in a hypergraph covering. -/
structure KPartiteCoverPiece (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) where
  -- Underlying hypergraph on `V`.
  graph : Hypergraph V
  -- Disjoint `k`-partition witnessing `IsKPartiteOn`.
  parts : Fin k → Finset V
  -- Proof that `graph` is `k`-partite on `parts`.
  isKPartite : IsKPartiteOn graph parts

/-- Active vertex support `⋃_r parts r` of a `k`-partite cover piece. -/
def KPartiteCoverPiece.support {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (piece : KPartiteCoverPiece V k) : Finset V :=
  Finset.univ.biUnion piece.parts

/-- Active vertex count `|⋃_r parts r|` of a `k`-partite cover piece. -/
def KPartiteCoverPiece.size {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (piece : KPartiteCoverPiece V k) : ℕ :=
  piece.support.card

/-- A list of `k`-partite hypergraphs covers `G` when every edge of `G` belongs to at least one
piece. -/
def IsKPartiteCover {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (G : Hypergraph V) (cover : List (KPartiteCoverPiece V k)) : Prop :=
  ∀ e ∈ G.edges, ∃ piece ∈ cover, e ∈ piece.graph.edges

/-- **Fredman-Komlos / Korner Covering Bound:** Any covering of `K_n^{(k)}` (`2 ≤ k ≤ n`) by
`k`-partite hypergraphs `H_j` satisfies
`n * log₂(n / (k - 1)) ≤ (∑_j |V(H_j)|) * log₂(k / (k - 1))`. -/
theorem fredman_komlos_kPartite_bound {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ Fintype.card V)
    {cover : List (KPartiteCoverPiece V k)}
    (hcov : IsKPartiteCover (Hypergraph.completeKHypergraph V k hk) cover) :
    (Fintype.card V : ℝ) * Real.logb 2 ((Fintype.card V : ℝ) / (k - 1 : ℝ)) ≤
      ((cover.map KPartiteCoverPiece.size).sum : ℝ) * Real.logb 2 ((k : ℝ) / (k - 1 : ℝ)) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hle_union : Hypergraph.completeKHypergraph V k hk ≤
      listHypergraphUnion cover KPartiteCoverPiece.graph :=
    le_listHypergraphUnion_of_cover hcov
  have h1 := hypergraphEntropy_mono hle_union (FinDist.uniform V)
  have h2 := h1.trans (hypergraphEntropy_listHypergraphUnion_le cover KPartiteCoverPiece.graph _)
  rw [hypergraphEntropy_completeKHypergraph_uniform V hk hkn] at h2
  have h3 : (cover.map fun piece => hypergraphEntropy piece.graph (FinDist.uniform V)).sum ≤
      (cover.map fun piece =>
        (FinDist.uniform V).weight piece.support * Real.logb 2 ((k : ℝ) / (k - 1 : ℝ))).sum :=
    list_map_sum_le cover _ _ fun piece _ =>
      hypergraphEntropy_isKPartiteOn_le hk piece.isKPartite (FinDist.uniform V)
  have hmul := mul_le_mul_of_nonneg_left (h2.trans h3) hcard_pos.le
  rw [mul_list_sum, List.map_map] at hmul
  have hmap : cover.map ((fun y => (Fintype.card V : ℝ) * y) ∘ fun piece =>
      (FinDist.uniform V).weight piece.support * Real.logb 2 ((k : ℝ) / (k - 1 : ℝ))) =
      (cover.map fun piece => (piece.size : ℝ)).map
        (· * Real.logb 2 ((k : ℝ) / (k - 1 : ℝ))) := by
    rw [List.map_map]
    refine List.map_congr_left fun piece _ => ?_
    dsimp only [Function.comp_def]
    rw [← mul_assoc, uniform_weight_mul_card]
    rfl
  rw [hmap, list_sum_mul_right, list_map_nat_cast_sum] at hmul
  exact hmul

/-- **Explicit `Ω(k · n · ln(n / k))` Fredman-Komlos Covering Bound:** Using
`ln(k / (k - 1)) ≤ 1 / (k - 1)`, every `k`-partite cover of `K_n^{(k)}` (`2 ≤ k ≤ n`) obeys
`(k - 1) * n * ln(n / (k - 1)) ≤ ∑_j |V(H_j)|`. -/
theorem fredman_komlos_kPartite_ln_bound {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ Fintype.card V)
    {cover : List (KPartiteCoverPiece V k)}
    (hcov : IsKPartiteCover (Hypergraph.completeKHypergraph V k hk) cover) :
    ((k : ℝ) - 1) * (Fintype.card V : ℝ) *
        Real.log ((Fintype.card V : ℝ) / ((k : ℝ) - 1)) ≤
      ((cover.map KPartiteCoverPiece.size).sum : ℝ) := by
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hbase := fredman_komlos_kPartite_bound hk hkn hcov
  rw [Real.logb, Real.logb, ← mul_div_assoc, ← mul_div_assoc] at hbase
  have hln_le :
      (Fintype.card V : ℝ) * Real.log ((Fintype.card V : ℝ) / ((k : ℝ) - 1)) ≤
        ((cover.map KPartiteCoverPiece.size).sum : ℝ) *
          Real.log ((k : ℝ) / ((k : ℝ) - 1)) :=
    (div_le_div_iff_of_pos_right hlog2pos).mp hbase
  have hratio_pos : (0 : ℝ) < (k : ℝ) / ((k : ℝ) - 1) := div_pos hkpos hk1pos
  have hupper_log : Real.log ((k : ℝ) / ((k : ℝ) - 1)) ≤ 1 / ((k : ℝ) - 1) := by
    have h1 := Real.log_le_sub_one_of_pos hratio_pos
    have h2 : (k : ℝ) / ((k : ℝ) - 1) - 1 = 1 / ((k : ℝ) - 1) := by
      field_simp [hk1pos.ne']
      ring
    linarith
  have hS0 : (0 : ℝ) ≤ ((cover.map KPartiteCoverPiece.size).sum : ℝ) := Nat.cast_nonneg _
  have hchain :
      (Fintype.card V : ℝ) * Real.log ((Fintype.card V : ℝ) / ((k : ℝ) - 1)) ≤
        ((cover.map KPartiteCoverPiece.size).sum : ℝ) * (1 / ((k : ℝ) - 1)) :=
    hln_le.trans (mul_le_mul_of_nonneg_left hupper_log hS0)
  have hmul := mul_le_mul_of_nonneg_left hchain hk1pos.le
  have hrhs :
      ((k : ℝ) - 1) * (((cover.map KPartiteCoverPiece.size).sum : ℝ) * (1 / ((k : ℝ) - 1))) =
        ((cover.map KPartiteCoverPiece.size).sum : ℝ) := by
    field_simp [hk1pos.ne']
  rw [hrhs] at hmul
  linarith

/-- A `c`-colorable hypergraph piece on active vertex support `support`. -/
structure KColorableCoverPiece (V : Type*) [Fintype V] [DecidableEq V] (c : ℕ) where
  -- Underlying hypergraph on `V`.
  graph : Hypergraph V
  -- Active vertex support `S`.
  support : Finset V
  -- `c` color classes covering `S`.
  colors : Fin c → Finset V
  -- Proof that `graph` is `c`-colorable on `support`.
  isKColorable : IsKColorableOn graph support colors

/-- Active vertex count `|support|` of a `c`-colorable cover piece. -/
def KColorableCoverPiece.size {V : Type*} [Fintype V] [DecidableEq V] {c : ℕ}
    (piece : KColorableCoverPiece V c) : ℕ :=
  piece.support.card

/-- **Korner `c`-Colorable Hypergraph Covering Bound:** Any covering of `K_n^{(k)}` (`2 ≤ k ≤ n`)
by `c`-colorable hypergraphs (`1 ≤ c`) satisfies
`n * log₂(n / (k - 1)) ≤ (∑_j |support(H_j)|) * log₂ c`. -/
theorem korner_kColorable_cover_bound {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {k c : ℕ} (hk : 2 ≤ k) (hkn : k ≤ Fintype.card V) (hc : 1 ≤ c)
    {cover : List (KColorableCoverPiece V c)}
    (hcov : ∀ e ∈ (Hypergraph.completeKHypergraph V k hk).edges,
      ∃ piece ∈ cover, e ∈ piece.graph.edges) :
    (Fintype.card V : ℝ) * Real.logb 2 ((Fintype.card V : ℝ) / (k - 1 : ℝ)) ≤
      ((cover.map KColorableCoverPiece.size).sum : ℝ) * Real.logb 2 (c : ℝ) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hle := le_listHypergraphUnion_of_cover hcov
  have h1 := (hypergraphEntropy_mono hle (FinDist.uniform V)).trans
    (hypergraphEntropy_listHypergraphUnion_le cover KColorableCoverPiece.graph _)
  rw [hypergraphEntropy_completeKHypergraph_uniform V hk hkn] at h1
  have h2 : (cover.map fun piece => hypergraphEntropy piece.graph (FinDist.uniform V)).sum ≤
      (cover.map fun piece =>
        (FinDist.uniform V).weight piece.support * Real.logb 2 (c : ℝ)).sum :=
    list_map_sum_le cover _ _ fun piece _ =>
      hypergraphEntropy_isKColorableOn_le hc piece.isKColorable (FinDist.uniform V)
  have hmul := mul_le_mul_of_nonneg_left (h1.trans h2) hcard_pos.le
  rw [mul_list_sum, List.map_map] at hmul
  have hmap : cover.map ((fun y => (Fintype.card V : ℝ) * y) ∘ fun piece =>
      (FinDist.uniform V).weight piece.support * Real.logb 2 (c : ℝ)) =
      (cover.map fun piece => (piece.size : ℝ)).map (· * Real.logb 2 (c : ℝ)) := by
    rw [List.map_map]
    refine List.map_congr_left fun piece _ => ?_
    dsimp only [Function.comp_def]
    rw [← mul_assoc, uniform_weight_mul_card]
    rfl
  rw [hmap, list_sum_mul_right, list_map_nat_cast_sum] at hmul
  exact hmul

end HypergraphCoverBounds

section ThresholdFunctions

/-- Hamming weight (number of `true` coordinates) of an `n`-bit Boolean assignment. -/
def hammingWeight {n : ℕ} (x : Assignment n) : ℕ :=
  (Finset.univ.filter fun i : Fin n => x i = true).card

/-- `k`-threshold Boolean function `Th^n_k`: outputs `true` iff at least `k` input bits are `true`. -/
def thFn (n k : ℕ) (x : Assignment n) : Bool :=
  decide (k ≤ hammingWeight x)

/-- Exact-weight Boolean function `Exact_k`: outputs `true` iff exactly `k` input bits are `true`. -/
def exactFn (n k : ℕ) (x : Assignment n) : Bool :=
  decide (hammingWeight x = k)

/-- Weight-1 assignment `e_v` equal to `true` solely at index `v`. -/
def singleBit {n : ℕ} (v : Fin n) : Assignment n :=
  fun i => decide (i = v)

/-- Weight-2 assignment `e_{u, v}` equal to `true` on `{u, v}`. -/
def pairBit {n : ℕ} (u v : Fin n) : Assignment n :=
  fun i => decide (i = u ∨ i = v)

/-- Hamming weight never exceeds `n`. -/
theorem hammingWeight_le {n : ℕ} (x : Assignment n) : hammingWeight x ≤ n := by
  have h := Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => x i = true)
  simpa [hammingWeight] using h

/-- `hammingWeight (allFalseAssign n) = 0`. -/
@[simp] theorem hammingWeight_allFalse (n : ℕ) : hammingWeight (allFalseAssign n) = 0 := by
  simp [hammingWeight, allFalseAssign]

/-- `hammingWeight (allTrueAssign n) = n`. -/
@[simp] theorem hammingWeight_allTrue (n : ℕ) : hammingWeight (allTrueAssign n) = n := by
  simp [hammingWeight, allTrueAssign]

/-- `hammingWeight (singleBit v) = 1`. -/
@[simp] theorem hammingWeight_singleBit {n : ℕ} (v : Fin n) :
    hammingWeight (singleBit v) = 1 := by
  have hflt : (Finset.univ.filter fun i : Fin n => singleBit v i = true) = {v} := by
    ext i
    simp [singleBit]
  simp [hammingWeight, hflt]

/-- `hammingWeight (pairBit u v) = 2` whenever `u ≠ v`. -/
theorem hammingWeight_pairBit {n : ℕ} {u v : Fin n} (hne : u ≠ v) :
    hammingWeight (pairBit u v) = 2 := by
  have hflt : (Finset.univ.filter fun i : Fin n => pairBit u v i = true) = {u, v} := by
    ext i
    simp [pairBit]
  simp [hammingWeight, hflt, Finset.card_pair hne]

/-- Every threshold function `thFn n k` is monotone. -/
theorem thFn_isMonotone (n k : ℕ) : IsMonotone (thFn n k) := by
  intro x y hxy hx
  simp only [thFn, decide_eq_true_eq] at hx ⊢
  have hsub : (Finset.univ.filter fun i : Fin n => x i = true) ⊆
      Finset.univ.filter fun i : Fin n => y i = true := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hxy i hi
  exact hx.trans (Finset.card_le_card hsub)

/-- Complementary weight identity: `hammingWeight (fun i => !(x i)) + hammingWeight x = n`. -/
theorem hammingWeight_not_add {n : ℕ} (x : Assignment n) :
    hammingWeight (fun i => !(x i)) + hammingWeight x = n := by
  have hflt : (Finset.univ.filter fun i : Fin n => (!x i) = true) =
      Finset.univ.filter fun i : Fin n => ¬(x i = true) := by
    ext i
    cases hx : x i <;> simp [hx]
  unfold hammingWeight
  rw [hflt, add_comm, Finset.card_filter_add_card_filter_not]
  simp

/-- Monotone duality of threshold functions:
`thFn n k (fun i => !(x i)) = !(thFn n (n + 1 - k) x)` for `1 ≤ k ≤ n`. -/
theorem thFn_dual {n k : ℕ} (_hk1 : 1 ≤ k) (_hkn : k ≤ n) (x : Assignment n) :
    thFn n k (fun i => !(x i)) = !(thFn n (n + 1 - k) x) := by
  have hsum := hammingWeight_not_add x
  simp only [thFn]
  by_cases h : k ≤ hammingWeight (fun i => !(x i))
  · have hnot : ¬ (n + 1 - k ≤ hammingWeight x) := by omega
    simp [h, hnot]
  · have hy : n + 1 - k ≤ hammingWeight x := by omega
    simp [h, hy]

/-- Flipping a `true` bit `i` in `x` decreases `hammingWeight` by `1`. -/
theorem hammingWeight_update_false {n : ℕ} {x : Assignment n} {i : Fin n} (hxi : x i = true) :
    hammingWeight (Function.update x i false) + 1 = hammingWeight x := by
  let S := Finset.univ.filter fun j : Fin n => x j = true
  let T := Finset.univ.filter fun j : Fin n => Function.update x i false j = true
  have hTeq : T = S.erase i := by
    ext j
    simp only [T, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases hij : j = i
    · subst hij; simp
    · simp [hij]
  have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi⟩
  change T.card + 1 = S.card
  rw [hTeq]
  exact Finset.card_erase_add_one hiS

/-- Flipping a `false` bit `i` in `x` increases `hammingWeight` by `1`. -/
theorem hammingWeight_update_true {n : ℕ} {x : Assignment n} {i : Fin n} (hxi : x i = false) :
    hammingWeight (Function.update x i true) = hammingWeight x + 1 := by
  let S := Finset.univ.filter fun j : Fin n => x j = true
  let T := Finset.univ.filter fun j : Fin n => Function.update x i true j = true
  have hTeq : T = insert i S := by
    ext j
    simp only [T, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hij : j = i
    · subst hij; simp
    · simp [hij]
  have hiS : i ∉ S := by
    simp [S, hxi]
  change T.card = S.card + 1
  rw [hTeq, Finset.card_insert_of_notMem hiS]

end ThresholdFunctions

section MonotoneCoverTranslation

/-- Predicate asserting that a `MonoFormula n` contains no constant nodes. -/
def IsConstFreeMono {n : ℕ} : MonoFormula n → Prop
  | .const _ => False
  | .var _ => True
  | .and l r => IsConstFreeMono l ∧ IsConstFreeMono r
  | .or l r => IsConstFreeMono l ∧ IsConstFreeMono r

private def foldAndMono {n : ℕ} : MonoFormula n → MonoFormula n → MonoFormula n
  | .const false, _ => .const false
  | _, .const false => .const false
  | .const true, r' => r'
  | l', .const true => l'
  | l', r' => .and l' r'

private def foldOrMono {n : ℕ} : MonoFormula n → MonoFormula n → MonoFormula n
  | .const true, _ => .const true
  | _, .const true => .const true
  | .const false, r' => r'
  | l', .const false => l'
  | l', r' => .or l' r'

private theorem eval_foldAndMono {n : ℕ} (l r : MonoFormula n) (x : Assignment n) :
    (foldAndMono l r).eval x = (l.eval x && r.eval x) := by
  cases l with
  | const bl =>
      cases bl
      · simp [foldAndMono, MonoFormula.eval]
      · cases r <;> simp only [foldAndMono, MonoFormula.eval, Bool.true_and]
        rename_i br
        cases br <;> simp only [MonoFormula.eval]
  | var _ | and _ _ | or _ _ =>
      cases r with
      | const br => cases br <;> simp [foldAndMono, MonoFormula.eval]
      | var _ | and _ _ | or _ _ => simp [foldAndMono, MonoFormula.eval]

private theorem eval_foldOrMono {n : ℕ} (l r : MonoFormula n) (x : Assignment n) :
    (foldOrMono l r).eval x = (l.eval x || r.eval x) := by
  cases l with
  | const bl =>
      cases bl
      · cases r <;> simp only [foldOrMono, MonoFormula.eval, Bool.false_or]
        rename_i br
        cases br <;> simp only [MonoFormula.eval]
      · simp [foldOrMono, MonoFormula.eval]
  | var _ | and _ _ | or _ _ =>
      cases r with
      | const br => cases br <;> simp [foldOrMono, MonoFormula.eval]
      | var _ | and _ _ | or _ _ => simp [foldOrMono, MonoFormula.eval]

private theorem monoLeafSize_foldAndMono_le {n : ℕ} (l r : MonoFormula n) :
    monoLeafSize (foldAndMono l r) ≤ monoLeafSize l + monoLeafSize r := by
  have hl := monoLeafSize_pos l
  have hr := monoLeafSize_pos r
  cases l with
  | const bl =>
      cases bl <;> cases r with
      | const br => cases br <;> simp [foldAndMono, monoLeafSize]
      | var _ | and _ _ | or _ _ => simp [foldAndMono, monoLeafSize] at hl hr ⊢; try omega
  | var _ | and _ _ | or _ _ =>
      cases r with
      | const br => cases br <;> simp [foldAndMono, monoLeafSize] at hl hr ⊢; try omega
      | var _ | and _ _ | or _ _ => simp [foldAndMono, monoLeafSize]

private theorem monoLeafSize_foldOrMono_le {n : ℕ} (l r : MonoFormula n) :
    monoLeafSize (foldOrMono l r) ≤ monoLeafSize l + monoLeafSize r := by
  have hl := monoLeafSize_pos l
  have hr := monoLeafSize_pos r
  cases l with
  | const bl =>
      cases bl <;> cases r with
      | const br => cases br <;> simp [foldOrMono, monoLeafSize]
      | var _ | and _ _ | or _ _ => simp [foldOrMono, monoLeafSize] at hl hr ⊢; try omega
  | var _ | and _ _ | or _ _ =>
      cases r with
      | const br => cases br <;> simp [foldOrMono, monoLeafSize] at hl hr ⊢; try omega
      | var _ | and _ _ | or _ _ => simp [foldOrMono, monoLeafSize]

private theorem foldAndMono_const_or_constFree {n : ℕ} {l r : MonoFormula n}
    (hl : (∃ b, l = .const b) ∨ IsConstFreeMono l)
    (hr : (∃ b, r = .const b) ∨ IsConstFreeMono r) :
    (∃ b, foldAndMono l r = .const b) ∨ IsConstFreeMono (foldAndMono l r) := by
  rcases hl with ⟨bl, rfl⟩ | hlf
  · cases bl
    · exact Or.inl ⟨false, by cases r <;> rfl⟩
    · rcases hr with ⟨br, rfl⟩ | hrf
      · cases br
        · exact Or.inl ⟨false, rfl⟩
        · exact Or.inl ⟨true, rfl⟩
      · cases r with
        | const _ => exact hrf.elim
        | var _ | and _ _ | or _ _ => exact Or.inr hrf
  · rcases hr with ⟨br, rfl⟩ | hrf
    · cases br
      · cases l with
        | const _ => exact hlf.elim
        | var _ | and _ _ | or _ _ => exact Or.inl ⟨false, rfl⟩
      · cases l with
        | const _ => exact hlf.elim
        | var _ | and _ _ | or _ _ => exact Or.inr hlf
    · cases l <;> cases r
      all_goals
        try exact hlf.elim
        try exact hrf.elim
      all_goals exact Or.inr ⟨hlf, hrf⟩

private theorem foldOrMono_const_or_constFree {n : ℕ} {l r : MonoFormula n}
    (hl : (∃ b, l = .const b) ∨ IsConstFreeMono l)
    (hr : (∃ b, r = .const b) ∨ IsConstFreeMono r) :
    (∃ b, foldOrMono l r = .const b) ∨ IsConstFreeMono (foldOrMono l r) := by
  rcases hl with ⟨bl, rfl⟩ | hlf
  · cases bl
    · rcases hr with ⟨br, rfl⟩ | hrf
      · cases br
        · exact Or.inl ⟨false, rfl⟩
        · exact Or.inl ⟨true, rfl⟩
      · cases r with
        | const _ => exact hrf.elim
        | var _ | and _ _ | or _ _ => exact Or.inr hrf
    · exact Or.inl ⟨true, by cases r <;> rfl⟩
  · rcases hr with ⟨br, rfl⟩ | hrf
    · cases br
      · cases l with
        | const _ => exact hlf.elim
        | var _ | and _ _ | or _ _ => exact Or.inr hlf
      · cases l with
        | const _ => exact hlf.elim
        | var _ | and _ _ | or _ _ => exact Or.inl ⟨true, rfl⟩
    · cases l <;> cases r
      all_goals
        try exact hlf.elim
        try exact hrf.elim
      all_goals exact Or.inr ⟨hlf, hrf⟩

/-- Constant-folding simplification on `MonoFormula n`. -/
def simplifyConstMono {n : ℕ} : MonoFormula n → MonoFormula n
  | .const b => .const b
  | .var v => .var v
  | .and l r => foldAndMono (simplifyConstMono l) (simplifyConstMono r)
  | .or l r => foldOrMono (simplifyConstMono l) (simplifyConstMono r)

/-- `simplifyConstMono` preserves evaluation on all assignments. -/
theorem eval_simplifyConstMono {n : ℕ} :
    ∀ (φ : MonoFormula n) (x : Assignment n), (simplifyConstMono φ).eval x = φ.eval x
  | .const _, _ => rfl
  | .var _, _ => rfl
  | .and l r, x => by
      simp only [simplifyConstMono, eval_foldAndMono, MonoFormula.eval,
        eval_simplifyConstMono l x, eval_simplifyConstMono r x]
  | .or l r, x => by
      simp only [simplifyConstMono, eval_foldOrMono, MonoFormula.eval,
        eval_simplifyConstMono l x, eval_simplifyConstMono r x]

/-- `simplifyConstMono` never increases `monoLeafSize`. -/
theorem monoLeafSize_simplifyConstMono_le {n : ℕ} :
    ∀ φ : MonoFormula n, monoLeafSize (simplifyConstMono φ) ≤ monoLeafSize φ
  | .const _ => le_rfl
  | .var _ => le_rfl
  | .and l r => by
      have ihl := monoLeafSize_simplifyConstMono_le l
      have ihr := monoLeafSize_simplifyConstMono_le r
      exact (monoLeafSize_foldAndMono_le _ _).trans (by dsimp only [monoLeafSize]; omega)
  | .or l r => by
      have ihl := monoLeafSize_simplifyConstMono_le l
      have ihr := monoLeafSize_simplifyConstMono_le r
      exact (monoLeafSize_foldOrMono_le _ _).trans (by dsimp only [monoLeafSize]; omega)

/-- Every `simplifyConstMono φ` is either a Boolean constant or completely constant-free. -/
theorem simplifyConstMono_const_or_constFree {n : ℕ} :
    ∀ φ : MonoFormula n, (∃ b, simplifyConstMono φ = .const b) ∨ IsConstFreeMono (simplifyConstMono φ)
  | .const b => Or.inl ⟨b, rfl⟩
  | .var _ => Or.inr trivial
  | .and l r => foldAndMono_const_or_constFree
      (simplifyConstMono_const_or_constFree l) (simplifyConstMono_const_or_constFree r)
  | .or l r => foldOrMono_const_or_constFree
      (simplifyConstMono_const_or_constFree l) (simplifyConstMono_const_or_constFree r)

/-- Any non-constant `MonoFormula n` simplifies to a constant-free formula. -/
theorem simplifyConstMono_constFree_of_nonconst {n : ℕ} (φ : MonoFormula n)
    {x₀ x₁ : Assignment n} (hne : φ.eval x₀ ≠ φ.eval x₁) :
    IsConstFreeMono (simplifyConstMono φ) := by
  rcases simplifyConstMono_const_or_constFree φ with ⟨b, hb⟩ | hcf
  · have h0 : φ.eval x₀ = b := by
      rw [← eval_simplifyConstMono φ x₀, hb]; rfl
    have h1 : φ.eval x₁ = b := by
      rw [← eval_simplifyConstMono φ x₁, hb]; rfl
    exact False.elim (hne (h0.trans h1.symm))
  · exact hcf

/-- Singleton acceptance set `L(ψ) = { v | ψ(singleBit v) = true }`. -/
def monoSingletonSet {n : ℕ} (ψ : MonoFormula n) : Finset (Fin n) :=
  Finset.univ.filter fun v : Fin n => ψ.eval (singleBit v) = true

/-- Extract bipartite edge-covering pieces from all `.and` gates of a `MonoFormula n`. -/
def monoAndCover {n : ℕ} : MonoFormula n → List (BipartiteCoverPiece (Fin n))
  | .const _ => []
  | .var _ => []
  | .or l r => monoAndCover l ++ monoAndCover r
  | .and l r =>
      ⟨monoSingletonSet l \ monoSingletonSet r,
       monoSingletonSet r \ monoSingletonSet l,
       Finset.disjoint_left.mpr fun _ hv1 hv2 =>
         (Finset.mem_sdiff.mp hv2).2 (Finset.mem_sdiff.mp hv1).1⟩ ::
      (monoAndCover l ++ monoAndCover r)

/-- Key size accounting invariant: for every constant-free `ψ`, the bipartite cover weight plus
`|monoSingletonSet ψ|` is at most `monoLeafSize ψ`. -/
theorem monoAndCover_weight_add_singleton_le {n : ℕ} :
    ∀ ψ : MonoFormula n, IsConstFreeMono ψ →
      ((monoAndCover ψ).map BipartiteCoverPiece.size).sum + (monoSingletonSet ψ).card ≤
        monoLeafSize ψ
  | .const _, h => h.elim
  | .var v, _ => by
      have hsing : monoSingletonSet (.var v) = {v} := by
        ext u
        simp [monoSingletonSet, MonoFormula.eval, singleBit, eq_comm]
      simp [monoAndCover, hsing, monoLeafSize]
  | .or l r, ⟨hl, hr⟩ => by
      have ihl := monoAndCover_weight_add_singleton_le l hl
      have ihr := monoAndCover_weight_add_singleton_le r hr
      have hsing : monoSingletonSet (.or l r) = monoSingletonSet l ∪ monoSingletonSet r := by
        ext v
        simp [monoSingletonSet, MonoFormula.eval]
      have hcard : (monoSingletonSet (.or l r)).card ≤
          (monoSingletonSet l).card + (monoSingletonSet r).card := by
        rw [hsing]
        exact Finset.card_union_le _ _
      simp only [monoAndCover, List.map_append, List.sum_append, monoLeafSize]
      omega
  | .and l r, ⟨hl, hr⟩ => by
      have ihl := monoAndCover_weight_add_singleton_le l hl
      have ihr := monoAndCover_weight_add_singleton_le r hr
      have hsing : monoSingletonSet (.and l r) = monoSingletonSet l ∩ monoSingletonSet r := by
        ext v
        simp [monoSingletonSet, MonoFormula.eval]
      have hsplit_l : (monoSingletonSet l \ monoSingletonSet r).card +
          (monoSingletonSet l ∩ monoSingletonSet r).card = (monoSingletonSet l).card :=
        Finset.card_sdiff_add_card_inter _ _
      have hsplit_r : (monoSingletonSet r \ monoSingletonSet l).card +
          (monoSingletonSet r ∩ monoSingletonSet l).card = (monoSingletonSet r).card :=
        Finset.card_sdiff_add_card_inter _ _
      have hinter_comm : (monoSingletonSet r ∩ monoSingletonSet l).card =
          (monoSingletonSet l ∩ monoSingletonSet r).card := by
        rw [Finset.inter_comm]
      simp only [monoAndCover, List.map_cons, List.sum_cons, List.map_append, List.sum_append,
        BipartiteCoverPiece.size, monoLeafSize]
      rw [hsing]
      omega

/-- Key pair-edge coverage invariant: for every constant-free `ψ` and distinct `u ≠ v`, if
`ψ.eval (pairBit u v) = true`, then either `u` or `v` is accepted as a singleton by `ψ`, or
`{u, v}` is covered by some bipartite piece in `monoAndCover ψ`. -/
theorem monoAndCover_covers_pairs {n : ℕ} :
    ∀ (ψ : MonoFormula n), IsConstFreeMono ψ →
      ∀ {u v : Fin n}, u ≠ v → ψ.eval (pairBit u v) = true →
        u ∈ monoSingletonSet ψ ∨ v ∈ monoSingletonSet ψ ∨
          ∃ p ∈ monoAndCover ψ, ({u, v} : Finset (Fin n)) ∈ p.toHypergraph.edges
  | .const _, h, _, _, _, _ => h.elim
  | .var w, _, u, v, _, hev => by
      simp only [MonoFormula.eval, pairBit, decide_eq_true_eq] at hev
      rcases hev with rfl | rfl
      · left; simp [monoSingletonSet, MonoFormula.eval, singleBit]
      · right; left; simp [monoSingletonSet, MonoFormula.eval, singleBit]
  | .or l r, ⟨hl, hr⟩, u, v, huv, hev => by
      simp only [MonoFormula.eval, Bool.or_eq_true] at hev
      rcases hev with hltrue | hrtrue
      · rcases monoAndCover_covers_pairs l hl huv hltrue with hu | hv | ⟨p, hp, hedge⟩
        · left; simp only [monoSingletonSet, Finset.mem_filter, Finset.mem_univ, true_and,
            MonoFormula.eval, Bool.or_eq_true] at hu ⊢
          exact Or.inl hu
        · right; left; simp only [monoSingletonSet, Finset.mem_filter, Finset.mem_univ, true_and,
            MonoFormula.eval, Bool.or_eq_true] at hv ⊢
          exact Or.inl hv
        · right; right; exact ⟨p, List.mem_append_left _ hp, hedge⟩
      · rcases monoAndCover_covers_pairs r hr huv hrtrue with hu | hv | ⟨p, hp, hedge⟩
        · left; simp only [monoSingletonSet, Finset.mem_filter, Finset.mem_univ, true_and,
            MonoFormula.eval, Bool.or_eq_true] at hu ⊢
          exact Or.inr hu
        · right; left; simp only [monoSingletonSet, Finset.mem_filter, Finset.mem_univ, true_and,
            MonoFormula.eval, Bool.or_eq_true] at hv ⊢
          exact Or.inr hv
        · right; right; exact ⟨p, List.mem_append_right _ hp, hedge⟩
  | .and l r, ⟨hl, hr⟩, u, v, huv, hev => by
      simp only [MonoFormula.eval, Bool.and_eq_true] at hev
      rcases hev with ⟨hltrue, hrtrue⟩
      have mem_and_iff : ∀ w : Fin n,
          w ∈ monoSingletonSet (.and l r) ↔ w ∈ monoSingletonSet l ∧ w ∈ monoSingletonSet r :=
        fun w => by simp [monoSingletonSet, MonoFormula.eval, Bool.and_eq_true]
      by_cases hu : u ∈ monoSingletonSet (.and l r)
      · exact Or.inl hu
      · by_cases hv : v ∈ monoSingletonSet (.and l r)
        · exact Or.inr (Or.inl hv)
        · rcases monoAndCover_covers_pairs l hl huv hltrue with hul | hvl | ⟨p, hp, hedge⟩
          · rcases monoAndCover_covers_pairs r hr huv hrtrue with hur | hvr | ⟨q, hq, hqedge⟩
            · exact False.elim (hu ((mem_and_iff u).mpr ⟨hul, hur⟩))
            · have hur_not : u ∉ monoSingletonSet r := fun hur =>
                hu ((mem_and_iff u).mpr ⟨hul, hur⟩)
              have hvl_not : v ∉ monoSingletonSet l := fun hvl =>
                hv ((mem_and_iff v).mpr ⟨hvl, hvr⟩)
              right; right
              refine ⟨⟨monoSingletonSet l \ monoSingletonSet r,
                monoSingletonSet r \ monoSingletonSet l, _⟩,
                List.mem_cons_self, ?_⟩
              exact Finset.mem_image.mpr ⟨(u, v),
                Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨hul, hur_not⟩,
                  Finset.mem_sdiff.mpr ⟨hvr, hvl_not⟩⟩, rfl⟩
            · right; right
              exact ⟨q, List.mem_cons_of_mem _ (List.mem_append_right _ hq), hqedge⟩
          · rcases monoAndCover_covers_pairs r hr huv hrtrue with hur | hvr | ⟨q, hq, hqedge⟩
            · have hvr_not : v ∉ monoSingletonSet r := fun hvr =>
                hv ((mem_and_iff v).mpr ⟨hvl, hvr⟩)
              have hul_not : u ∉ monoSingletonSet l := fun hul =>
                hu ((mem_and_iff u).mpr ⟨hul, hur⟩)
              right; right
              refine ⟨⟨monoSingletonSet l \ monoSingletonSet r,
                monoSingletonSet r \ monoSingletonSet l, _⟩,
                List.mem_cons_self, ?_⟩
              have hpair : ({v, u} : Finset (Fin n)) = ({u, v} : Finset (Fin n)) :=
                Finset.pair_comm v u
              rw [← hpair]
              exact Finset.mem_image.mpr ⟨(v, u),
                Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨hvl, hvr_not⟩,
                  Finset.mem_sdiff.mpr ⟨hur, hul_not⟩⟩, rfl⟩
            · exact False.elim (hv ((mem_and_iff v).mpr ⟨hvl, hvr⟩))
            · right; right
              exact ⟨q, List.mem_cons_of_mem _ (List.mem_append_right _ hq), hqedge⟩
          · right; right
            exact ⟨p, List.mem_cons_of_mem _ (List.mem_append_left _ hp), hedge⟩

/-- Every `MonoFormula n` (`2 ≤ n`) computing `thFn n 2` induces a bipartite covering of `K_n`
whose total vertex weight is at most `monoLeafSize φ`. -/
theorem monoFormula_th2_bipartiteCover {n : ℕ} (hn : 2 ≤ n) (φ : MonoFormula n)
    (hφ : ∀ x : Assignment n, φ.eval x = thFn n 2 x) :
    ∃ cover : List (BipartiteCoverPiece (Fin n)),
      IsBipartiteCover (Hypergraph.completeGraph (Fin n)) cover ∧
      (cover.map BipartiteCoverPiece.size).sum ≤ monoLeafSize φ := by
  have hnonconst : φ.eval (allFalseAssign n) ≠ φ.eval (allTrueAssign n) := by
    rw [hφ, hφ]
    simp [thFn, hn]
  let ψ := simplifyConstMono φ
  have hcf : IsConstFreeMono ψ := simplifyConstMono_constFree_of_nonconst φ hnonconst
  have hψ : ∀ x : Assignment n, ψ.eval x = thFn n 2 x := fun x =>
    (eval_simplifyConstMono φ x).trans (hφ x)
  have hsing_empty : monoSingletonSet ψ = ∅ := by
    ext v
    simp [monoSingletonSet, hψ, thFn]
  have hcov : IsBipartiteCover (Hypergraph.completeGraph (Fin n)) (monoAndCover ψ) := by
    intro e he
    simp only [Hypergraph.completeGraph, Hypergraph.completeKHypergraph,
      Finset.mem_powersetCard] at he
    rcases Finset.card_eq_two.mp he.2 with ⟨u, v, huv, rfl⟩
    have hev : ψ.eval (pairBit u v) = true := by
      rw [hψ, thFn]
      simp [hammingWeight_pairBit huv]
    rcases monoAndCover_covers_pairs ψ hcf huv hev with hu | hv | ⟨p, hp, hedge⟩
    · rw [hsing_empty] at hu; exact (Finset.notMem_empty _ hu).elim
    · rw [hsing_empty] at hv; exact (Finset.notMem_empty _ hv).elim
    · exact ⟨p, hp, hedge⟩
  have hsz := monoAndCover_weight_add_singleton_le ψ hcf
  rw [hsing_empty, Finset.card_empty, add_zero] at hsz
  exact ⟨monoAndCover ψ, hcov, hsz.trans (monoLeafSize_simplifyConstMono_le φ)⟩

/-- **Hansel-Krichevskii-Newman-Wigderson Exact Monotone Lower Bound (`Th^n_2`):**
Every monotone formula computing `thFn n 2` has at least `n * log₂ n` leaves. -/
theorem hansel_monoFormula_th2_lb {n : ℕ} (φ : MonoFormula n)
    (hφ : ∀ x : Assignment n, φ.eval x = thFn n 2 x) :
    (n : ℝ) * Real.logb 2 n ≤ (monoLeafSize φ : ℝ) := by
  by_cases hn : 2 ≤ n
  · obtain ⟨cover, hcov, hsz⟩ := monoFormula_th2_bipartiteCover hn φ hφ
    have hhan := hansel_lemma hcov
    have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
    rw [hcard] at hhan
    exact hhan.trans (by exact_mod_cast hsz)
  · have hle1 : n ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with rfl | rfl <;> simp

/-- Monotone De Morgan dual of a `MonoFormula n` (swapping `and ↔ or` and negating constants). -/
def monoDual {n : ℕ} : MonoFormula n → MonoFormula n
  | .const b => .const (!b)
  | .var v => .var v
  | .and l r => .or (monoDual l) (monoDual r)
  | .or l r => .and (monoDual l) (monoDual r)

/-- Evaluation identity for `monoDual`: `(monoDual φ).eval x = !(φ.eval (fun i => !(x i)))`. -/
@[simp] theorem eval_monoDual {n : ℕ} (φ : MonoFormula n) (x : Assignment n) :
    (monoDual φ).eval x = !(φ.eval (fun i => !(x i))) := by
  induction φ with
  | const _ => rfl
  | var _ => simp [monoDual, MonoFormula.eval]
  | and l r ihl ihr => simp [monoDual, MonoFormula.eval, ihl, ihr, Bool.not_and]
  | or l r ihl ihr => simp [monoDual, MonoFormula.eval, ihl, ihr, Bool.not_or]

/-- `monoDual` preserves `monoLeafSize` exactly. -/
@[simp] theorem monoLeafSize_monoDual {n : ℕ} (φ : MonoFormula n) :
    monoLeafSize (monoDual φ) = monoLeafSize φ := by
  induction φ with
  | const _ => rfl
  | var _ => rfl
  | and l r ihl ihr => simp [monoDual, monoLeafSize, ihl, ihr]
  | or l r ihl ihr => simp [monoDual, monoLeafSize, ihl, ihr]

/-- Monotone dual symmetry: `minMonoLeafSize (thFn n (n + 1 - k)) = minMonoLeafSize (thFn n k)`
for `1 ≤ k ≤ n`. -/
theorem minMonoLeafSize_thFn_dual_eq {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    minMonoLeafSize (thFn n (n + 1 - k)) = minMonoLeafSize (thFn n k) := by
  have hk'1 : 1 ≤ n + 1 - k := by omega
  have hk'n : n + 1 - k ≤ n := by omega
  have hle1 : minMonoLeafSize (thFn n (n + 1 - k)) ≤ minMonoLeafSize (thFn n k) := by
    obtain ⟨φ, hleaf, hφ⟩ := minMonoLeafSize_achievable (thFn_isMonotone n k)
    have hcomp : ∀ x : Assignment n, (monoDual φ).eval x = thFn n (n + 1 - k) x := by
      intro x
      rw [eval_monoDual, hφ, thFn_dual hk1 hkn x, Bool.not_not]
    exact (minMonoLeafSize_le_leafSize (monoDual φ) hcomp).trans
      (by rw [monoLeafSize_monoDual, hleaf])
  have hle2 : minMonoLeafSize (thFn n k) ≤ minMonoLeafSize (thFn n (n + 1 - k)) := by
    obtain ⟨ψ, hleaf, hψ⟩ := minMonoLeafSize_achievable (thFn_isMonotone n (n + 1 - k))
    have hcomp : ∀ x : Assignment n, (monoDual ψ).eval x = thFn n k x := by
      intro x
      have hdu := thFn_dual hk'1 hk'n x
      have hk_id : n + 1 - (n + 1 - k) = k := by omega
      rw [hk_id] at hdu
      rw [eval_monoDual, hψ, hdu, Bool.not_not]
    exact (minMonoLeafSize_le_leafSize (monoDual ψ) hcomp).trans
      (by rw [monoLeafSize_monoDual, hleaf])
  exact le_antisymm hle1 hle2

/-- Restrict a `MonoFormula n` to the first `m` coordinates by setting indices `≥ m` to `true`. -/
def restrictPrefixTrueMono {n : ℕ} (m : ℕ) : MonoFormula n → MonoFormula m
  | .const b => .const b
  | .var v => if hv : v.1 < m then .var ⟨v.1, hv⟩ else .const true
  | .and l r => .and (restrictPrefixTrueMono m l) (restrictPrefixTrueMono m r)
  | .or l r => .or (restrictPrefixTrueMono m l) (restrictPrefixTrueMono m r)

/-- Assignment extension padding `y : Assignment m` with `true` on coordinates `≥ m`. -/
def extendTrueAssign (m n : ℕ) (y : Assignment m) : Assignment n :=
  fun v => if hv : v.1 < m then y ⟨v.1, hv⟩ else true

/-- Evaluation of `restrictPrefixTrueMono`. -/
theorem eval_restrictPrefixTrueMono {n m : ℕ} (φ : MonoFormula n) (y : Assignment m) :
    (restrictPrefixTrueMono m φ).eval y = φ.eval (extendTrueAssign m n y) := by
  induction φ with
  | const _ => rfl
  | var v =>
      dsimp only [restrictPrefixTrueMono, extendTrueAssign]
      by_cases hv : v.1 < m <;> simp [MonoFormula.eval, extendTrueAssign, hv]
  | and l r ihl ihr => simp [restrictPrefixTrueMono, MonoFormula.eval, ihl, ihr]
  | or l r ihl ihr => simp [restrictPrefixTrueMono, MonoFormula.eval, ihl, ihr]

/-- `restrictPrefixTrueMono` never increases `monoLeafSize`. -/
theorem monoLeafSize_restrictPrefixTrueMono_le {n m : ℕ} (φ : MonoFormula n) :
    monoLeafSize (restrictPrefixTrueMono m φ) ≤ monoLeafSize φ := by
  induction φ with
  | const _ => exact le_rfl
  | var _ => dsimp only [restrictPrefixTrueMono]; split_ifs <;> simp [monoLeafSize]
  | and l r ihl ihr => simp [restrictPrefixTrueMono, monoLeafSize]; omega
  | or l r ihl ihr => simp [restrictPrefixTrueMono, monoLeafSize]; omega

/-- Hamming weight identity for `extendTrueAssign`: adding `n - m` padded `true` bits when
`m ≤ n`. -/
theorem hammingWeight_extendTrueAssign {m n : ℕ} (hm : m ≤ n) (y : Assignment m) :
    hammingWeight (extendTrueAssign m n y) = hammingWeight y + (n - m) := by
  let S := Finset.univ.filter fun v : Fin n => extendTrueAssign m n y v = true
  let S_low := S.filter fun v : Fin n => v.1 < m
  let S_hi := S.filter fun v : Fin n => ¬(v.1 < m)
  have hsplit : S.card = S_low.card + S_hi.card :=
    (Finset.card_filter_add_card_filter_not (fun v : Fin n => v.1 < m) (s := S)).symm
  have hlow : S_low.card = hammingWeight y := by
    refine Finset.card_bij (fun v hv => ⟨v.1, (Finset.mem_filter.mp hv).2⟩) ?_ ?_ ?_
    · intro v hv
      have h1 := Finset.mem_filter.mp hv
      have h2 := Finset.mem_filter.mp h1.1
      simpa [S, extendTrueAssign, h1.2] using h2.2
    · intro _ _ _ _ hEq
      exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) hEq)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨⟨i.1, lt_of_lt_of_le i.2 hm⟩, ?_, rfl⟩
      simp [S_low, S, extendTrueAssign, i.2, hi]
  have hhi_eq : S_hi = Finset.univ.filter fun v : Fin n => m ≤ v.1 := by
    ext v
    simp only [S_hi, S, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : v.1 < m
    · simp [h, not_le.mpr h]
    · simp [h, extendTrueAssign, not_lt.mp h]
  have hhi : S_hi.card = n - m := by
    rw [hhi_eq]
    have hflt_tot : (Finset.univ.filter fun v : Fin n => v.1 < m).card +
        (Finset.univ.filter fun v : Fin n => ¬(v.1 < m)).card =
          (Finset.univ : Finset (Fin n)).card :=
      Finset.card_filter_add_card_filter_not (fun v : Fin n => v.1 < m)
    have hlt_card : (Finset.univ.filter fun v : Fin n => v.1 < m).card = m := by
      have hbij : (Finset.univ.filter fun v : Fin n => v.1 < m).card = (Finset.range m).card := by
        refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
        · intro v hv
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hv).2
        · intro a _ b _ hEq
          exact Fin.ext hEq
        · intro k hk
          have hkm : k < m := Finset.mem_range.mp hk
          exact ⟨⟨k, lt_of_lt_of_le hkm hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkm⟩, rfl⟩
      rw [hbij, Finset.card_range]
    have hneg_eq : (Finset.univ.filter fun v : Fin n => ¬(v.1 < m)) =
        Finset.univ.filter fun v : Fin n => m ≤ v.1 := by
      ext v; simp [not_lt]
    rw [hneg_eq, hlt_card, Finset.card_univ, Fintype.card_fin] at hflt_tot
    omega
  change S.card = hammingWeight y + (n - m)
  rw [hsplit, hlow, hhi]

/-- **Monotone `k`-Threshold Restriction Lower Bound:** Every monotone formula computing
`thFn n k` (`2 ≤ k ≤ n`) has leaf size at least `(n - k + 2) * log₂(n - k + 2)`. -/
theorem monoFormula_thk_restrict_lb {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) (φ : MonoFormula n)
    (hφ : ∀ x : Assignment n, φ.eval x = thFn n k x) :
    ((n - k + 2 : ℕ) : ℝ) * Real.logb 2 (n - k + 2 : ℕ) ≤ (monoLeafSize φ : ℝ) := by
  let m := n - k + 2
  have hm_le : m ≤ n := by omega
  have hn_sub : n - m = k - 2 := by omega
  let ψ := restrictPrefixTrueMono m φ
  have hψ : ∀ y : Assignment m, ψ.eval y = thFn m 2 y := by
    intro y
    rw [eval_restrictPrefixTrueMono φ y, hφ, thFn, thFn,
      hammingWeight_extendTrueAssign hm_le y, hn_sub]
    have hiff : k ≤ hammingWeight y + (k - 2) ↔ 2 ≤ hammingWeight y := by omega
    simp [hiff]
  have hlb := hansel_monoFormula_th2_lb ψ hψ
  exact hlb.trans (by exact_mod_cast monoLeafSize_restrictPrefixTrueMono_le φ)

end MonotoneCoverTranslation

section DeMorganBridges

/-- Exact leaf-size preservation for `DeMorganFormula.ofMono`. -/
@[simp] theorem leafSize_ofMono {n : ℕ} :
    ∀ φ : MonoFormula n, (DeMorganFormula.ofMono φ).leafSize = monoLeafSize φ
  | .const _ => rfl
  | .var _ => rfl
  | .and l r => by
      simp [DeMorganFormula.ofMono, DeMorganFormula.leafSize, monoLeafSize,
        leafSize_ofMono l, leafSize_ofMono r]
  | .or l r => by
      simp [DeMorganFormula.ofMono, DeMorganFormula.leafSize, monoLeafSize,
        leafSize_ofMono l, leafSize_ofMono r]

/-- Monotone formula complexity upper-bounds De Morgan formula complexity for any monotone
function. -/
theorem minDeMorganLeafSize_le_minMonoLeafSize {n : ℕ} {f : Assignment n → Bool}
    (hf : IsMonotone f) : minDeMorganLeafSize f ≤ minMonoLeafSize f := by
  obtain ⟨φ, hleaf, hev⟩ := minMonoLeafSize_achievable hf
  have hde := minDeMorganLeafSize_le_leafSize f (φ := DeMorganFormula.ofMono φ) (fun x => by
    rw [DeMorganFormula.eval_ofMono, hev])
  rw [leafSize_ofMono, hleaf] at hde
  exact hde

/-- Finite set of all `n`-bit assignments with exact Hamming weight `k`. -/
def weightSet (n k : ℕ) : Finset (Assignment n) :=
  Finset.univ.filter fun x : Assignment n => hammingWeight x = k

/-- For `k ≤ n`, `weightSet n k` is nonempty. -/
theorem weightSet_nonempty {n k : ℕ} (hkn : k ≤ n) : (weightSet n k).Nonempty := by
  let x₀ : Assignment n := fun i => decide (i.1 < k)
  refine ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  have hflt : (Finset.univ.filter fun i : Fin n => x₀ i = true) =
      Finset.univ.filter fun i : Fin n => i.1 < k := by
    ext i; simp [x₀]
  unfold hammingWeight
  rw [hflt]
  have hbij : (Finset.univ.filter fun i : Fin n => i.1 < k).card = (Finset.range k).card := by
    refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro a _ b _ hEq
      exact Fin.ext hEq
    · intro m hm
      have hmk : m < k := Finset.mem_range.mp hm
      exact ⟨⟨m, lt_of_lt_of_le hmk hkn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmk⟩, rfl⟩
  rw [hbij, Finset.card_range]

/-- Exact Khrapchenko edge count from `weightSet n k` to `weightSet n (k - 1)`:
`|E(W_k, W_{k-1})| = k * |W_k|`. -/
theorem khrapchenkoEdges_weightSet_left {n k : ℕ} (hk1 : 1 ≤ k) :
    (khrapchenkoEdges (weightSet n k) (weightSet n (k - 1))).card =
      k * (weightSet n k).card := by
  let A := weightSet n k
  let B := weightSet n (k - 1)
  let T : Assignment n → Finset (Fin n) :=
    fun x => Finset.univ.filter fun i : Fin n => x i = true
  have hTcard : ∀ x ∈ A, (T x).card = k := by
    intro x hx
    exact (Finset.mem_filter.mp hx).2
  have hbij : (khrapchenkoEdges A B).card = (A.sigma T).card := by
    refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
    · rintro ⟨x, i⟩ hp
      simp only [khrapchenkoEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        and_true] at hp
      have hxA : hammingWeight x = k := (Finset.mem_filter.mp hp.1).2
      have hyB : hammingWeight (Function.update x i (!x i)) = k - 1 :=
        (Finset.mem_filter.mp hp.2).2
      have hxi : x i = true := by
        cases hval : x i
        · have hup := hammingWeight_update_true hval
          have hnot : (!x i) = true := by simp [hval]
          rw [hnot] at hyB
          omega
        · rfl
      exact Finset.mem_sigma.mpr ⟨hp.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi⟩⟩
    · rintro ⟨x₁, i₁⟩ _ ⟨x₂, i₂⟩ _ hEq
      cases hEq
      rfl
    · rintro ⟨x, i⟩ hp
      rw [Finset.mem_sigma] at hp
      have hxi : x i = true := (Finset.mem_filter.mp hp.2).2
      have hxA : hammingWeight x = k := (Finset.mem_filter.mp hp.1).2
      have hyB : Function.update x i (!x i) ∈ B := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hnot : (!x i) = false := by simp [hxi]
        rw [hnot]
        have hup := hammingWeight_update_false hxi
        omega
      refine ⟨(x, i), ?_, rfl⟩
      simp only [khrapchenkoEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        and_true]
      exact ⟨hp.1, hyB⟩
  rw [hbij, Finset.card_sigma, Finset.sum_congr rfl hTcard, Finset.sum_const, smul_eq_mul,
    mul_comm]

/-- Exact Khrapchenko edge count from `weightSet n k` to `weightSet n (k - 1)` from the `k - 1`
side: `|E(W_k, W_{k-1})| = (n - k + 1) * |W_{k-1}|`. -/
theorem khrapchenkoEdges_weightSet_right {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (khrapchenkoEdges (weightSet n k) (weightSet n (k - 1))).card =
      (n - k + 1) * (weightSet n (k - 1)).card := by
  let A := weightSet n k
  let B := weightSet n (k - 1)
  let F : Assignment n → Finset (Fin n) :=
    fun y => Finset.univ.filter fun i : Fin n => y i = false
  have hFcard : ∀ y ∈ B, (F y).card = n - k + 1 := by
    intro y hy
    have hyw : hammingWeight y = k - 1 := (Finset.mem_filter.mp hy).2
    have hflt := Finset.card_filter_add_card_filter_not (fun i : Fin n => y i = true)
      (s := (Finset.univ : Finset (Fin n)))
    have hFeq : F y = Finset.univ.filter fun i : Fin n => ¬(y i = true) := by
      ext i; cases y i <;> simp [F]
    rw [← hFeq, Finset.card_univ, Fintype.card_fin] at hflt
    change hammingWeight y + (F y).card = n at hflt
    omega
  have hbij : (khrapchenkoEdges A B).card = (B.sigma F).card := by
    refine Finset.card_bij (fun p _ => ⟨Function.update p.1 p.2 (!p.1 p.2), p.2⟩) ?_ ?_ ?_
    · rintro ⟨x, i⟩ hp
      simp only [khrapchenkoEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        and_true] at hp
      have hxA : hammingWeight x = k := (Finset.mem_filter.mp hp.1).2
      have hyB : hammingWeight (Function.update x i (!x i)) = k - 1 :=
        (Finset.mem_filter.mp hp.2).2
      have hxi : x i = true := by
        cases hval : x i
        · have hup := hammingWeight_update_true hval
          have hnot : (!x i) = true := by simp [hval]
          rw [hnot] at hyB
          omega
        · rfl
      refine Finset.mem_sigma.mpr ⟨hp.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      simp [hxi]
    · rintro ⟨x₁, i₁⟩ _ ⟨x₂, i₂⟩ _ hEq
      have hi : i₁ = i₂ := congrArg Sigma.snd hEq
      subst hi
      have hf : Function.update x₁ i₁ (!x₁ i₁) = Function.update x₂ i₁ (!x₂ i₁) :=
        congrArg Sigma.fst hEq
      ext1
      · funext j
        by_cases hj : j = i₁
        · subst hj
          have hval := congrFun hf j
          simp only [Function.update_self] at hval
          cases h1 : x₁ j <;> cases h2 : x₂ j <;> simp_all
        · have hval := congrFun hf j
          simpa [Function.update_of_ne hj] using hval
      · rfl
    · rintro ⟨y, i⟩ hp
      rw [Finset.mem_sigma] at hp
      have hyi : y i = false := (Finset.mem_filter.mp hp.2).2
      have hyB : hammingWeight y = k - 1 := (Finset.mem_filter.mp hp.1).2
      let x := Function.update y i true
      have hxA : x ∈ A := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hammingWeight_update_true hyi]
        omega
      have hx_upd : Function.update x i (!x i) = y := by
        funext j
        by_cases hj : j = i
        · subst hj; simp [x, hyi]
        · simp [x, Function.update_of_ne hj]
      refine ⟨(x, i), ?_, ?_⟩
      · simp only [khrapchenkoEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          and_true, hx_upd]
        exact ⟨hxA, hp.1⟩
      · exact congrArg (fun z : Assignment n => (⟨z, i⟩ : Sigma fun _ : Assignment n => Fin n))
          hx_upd
  rw [hbij, Finset.card_sigma, Finset.sum_congr rfl hFcard, Finset.sum_const, smul_eq_mul,
    mul_comm]

/-- Core Khrapchenko lower bound for any `DeMorganFormula n` separating `weightSet n k` (`true`)
from `weightSet n (k - 1)` (`false`): `k * (n - k + 1) ≤ φ.leafSize`. -/
theorem khrapchenko_weightSlice_leafSize_lb {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (φ : DeMorganFormula n)
    (hA : ∀ x ∈ weightSet n k, φ.eval x = true)
    (hB : ∀ y ∈ weightSet n (k - 1), φ.eval y = false) :
    k * (n - k + 1) ≤ φ.leafSize := by
  let A := weightSet n k
  let B := weightSet n (k - 1)
  have hkh := khrapchenko_leafSize_lb φ A B hA hB
  have hL := khrapchenkoEdges_weightSet_left (n := n) hk1
  have hR := khrapchenkoEdges_weightSet_right hk1 hkn
  have hEsq : (khrapchenkoEdges A B).card ^ 2 = (k * (n - k + 1)) * A.card * B.card := by
    calc
      (khrapchenkoEdges A B).card ^ 2
          = (khrapchenkoEdges A B).card * (khrapchenkoEdges A B).card := sq _
      _ = (k * A.card) * ((n - k + 1) * B.card) := congrArg₂ (· * ·) hL hR
      _ = (k * (n - k + 1)) * A.card * B.card := by ring
  rw [hEsq] at hkh
  have hApos : 0 < A.card := (weightSet_nonempty hkn).card_pos
  have hBpos : 0 < B.card := (weightSet_nonempty (by omega : k - 1 ≤ n)).card_pos
  have hABpos : 0 < A.card * B.card := Nat.mul_pos hApos hBpos
  have hkh' : k * (n - k + 1) * (A.card * B.card) ≤ φ.leafSize * (A.card * B.card) := by
    simpa [Nat.mul_assoc] using hkh
  exact Nat.le_of_mul_le_mul_right hkh' hABpos

/-- **Unconditional Khrapchenko Lower Bound for `Th^n_k` (`DeMorganFormula`):**
For all `1 ≤ k ≤ n`, every `DeMorganFormula n` computing `thFn n k` has leaf size at least
`k * (n - k + 1)`. -/
theorem khrapchenko_thFn_leafSize_lb {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (φ : DeMorganFormula n) (hφ : ∀ x : Assignment n, φ.eval x = thFn n k x) :
    k * (n - k + 1) ≤ φ.leafSize :=
  khrapchenko_weightSlice_leafSize_lb hk1 hkn φ
    (fun x hx => by rw [hφ, thFn]; simp [(Finset.mem_filter.mp hx).2])
    (fun y hy => by
      rw [hφ, thFn]
      have hyw := (Finset.mem_filter.mp hy).2
      have hnot : ¬(k ≤ hammingWeight y) := by omega
      simp [hnot])

/-- **Unconditional Khrapchenko Lower Bound for `Exact_k` (`DeMorganFormula`):**
For all `1 ≤ k ≤ n`, every `DeMorganFormula n` computing `exactFn n k` has leaf size at least
`k * (n - k + 1)`. -/
theorem khrapchenko_exactFn_leafSize_lb {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (φ : DeMorganFormula n) (hφ : ∀ x : Assignment n, φ.eval x = exactFn n k x) :
    k * (n - k + 1) ≤ φ.leafSize :=
  khrapchenko_weightSlice_leafSize_lb hk1 hkn φ
    (fun x hx => by rw [hφ, exactFn]; simp [(Finset.mem_filter.mp hx).2])
    (fun y hy => by
      rw [hφ, exactFn]
      have hyw := (Finset.mem_filter.mp hy).2
      have hne : hammingWeight y ≠ k := by omega
      simp [hne])

/-- Finset of variables occurring negatively (as `.atom v false`) in a `DeMorganFormula n`. -/
def deMorganNegVars {n : ℕ} : DeMorganFormula n → Finset (Fin n)
  | .const _ => ∅
  | .atom _ true => ∅
  | .atom v false => {v}
  | .and l r => deMorganNegVars l ∪ deMorganNegVars r
  | .or l r => deMorganNegVars l ∪ deMorganNegVars r

/-- Total count of negated literal leaves in a `DeMorganFormula n`. -/
def deMorganNegLeafCount {n : ℕ} : DeMorganFormula n → ℕ
  | .const _ => 0
  | .atom _ true => 0
  | .atom _ false => 1
  | .and l r => deMorganNegLeafCount l + deMorganNegLeafCount r
  | .or l r => deMorganNegLeafCount l + deMorganNegLeafCount r

/-- `(deMorganNegVars φ).card ≤ deMorganNegLeafCount φ ≤ φ.leafSize`. -/
theorem deMorganNegVars_card_le_negLeafCount {n : ℕ} :
    ∀ φ : DeMorganFormula n,
      (deMorganNegVars φ).card ≤ deMorganNegLeafCount φ ∧ deMorganNegLeafCount φ ≤ φ.leafSize
  | .const _ => by simp [deMorganNegVars, deMorganNegLeafCount, DeMorganFormula.leafSize]
  | .atom _ true => by simp [deMorganNegVars, deMorganNegLeafCount, DeMorganFormula.leafSize]
  | .atom _ false => by simp [deMorganNegVars, deMorganNegLeafCount, DeMorganFormula.leafSize]
  | .and l r => by
      have ihl := deMorganNegVars_card_le_negLeafCount l
      have ihr := deMorganNegVars_card_le_negLeafCount r
      simp only [deMorganNegVars, deMorganNegLeafCount, DeMorganFormula.leafSize]
      have hu := Finset.card_union_le (deMorganNegVars l) (deMorganNegVars r)
      omega
  | .or l r => by
      have ihl := deMorganNegVars_card_le_negLeafCount l
      have ihr := deMorganNegVars_card_le_negLeafCount r
      simp only [deMorganNegVars, deMorganNegLeafCount, DeMorganFormula.leafSize]
      have hu := Finset.card_union_le (deMorganNegVars l) (deMorganNegVars r)
      omega

/-- Restrict a `DeMorganFormula n` by setting every variable in `S ⊇ deMorganNegVars φ` to `false`,
producing an equivalent `MonoFormula` on `{ v : Fin n // v ∉ S }`. -/
noncomputable def restrictDeMorganNeg {n : ℕ} (S : Finset (Fin n))
    (e : { v : Fin n // v ∉ S } ≃ Fin (Fintype.card { v : Fin n // v ∉ S })) :
    (φ : DeMorganFormula n) → deMorganNegVars φ ⊆ S →
      MonoFormula (Fintype.card { v : Fin n // v ∉ S })
  | .const b, _ => .const b
  | .atom v true, _ =>
      if hv : v ∈ S then .const false else .var (e ⟨v, hv⟩)
  | .atom _ false, _ => .const true
  | .and l r, h =>
      .and (restrictDeMorganNeg S e l (Finset.subset_union_left.trans h))
        (restrictDeMorganNeg S e r (Finset.subset_union_right.trans h))
  | .or l r, h =>
      .or (restrictDeMorganNeg S e l (Finset.subset_union_left.trans h))
        (restrictDeMorganNeg S e r (Finset.subset_union_right.trans h))

/-- Evaluation equivalence for `restrictDeMorganNeg`. -/
theorem eval_restrictDeMorganNeg {n : ℕ} (S : Finset (Fin n))
    (e : { v : Fin n // v ∉ S } ≃ Fin (Fintype.card { v : Fin n // v ∉ S }))
    (y : Assignment (Fintype.card { v : Fin n // v ∉ S })) :
    ∀ (φ : DeMorganFormula n) (h : deMorganNegVars φ ⊆ S),
      (restrictDeMorganNeg S e φ h).eval y =
        φ.eval (fun v => if hv : v ∈ S then false else y (e ⟨v, hv⟩))
  | .const _, _ => rfl
  | .atom v true, _ => by
      dsimp only [restrictDeMorganNeg, DeMorganFormula.eval]
      by_cases hv : v ∈ S
      · simp [hv, MonoFormula.eval]
      · simp [hv, MonoFormula.eval]
  | .atom v false, h => by
      have hv : v ∈ S := h (by simp [deMorganNegVars])
      simp [restrictDeMorganNeg, MonoFormula.eval, DeMorganFormula.eval, hv]
  | .and l r, h => by
      dsimp only [restrictDeMorganNeg, MonoFormula.eval, DeMorganFormula.eval]
      rw [eval_restrictDeMorganNeg S e y l (Finset.subset_union_left.trans h),
        eval_restrictDeMorganNeg S e y r (Finset.subset_union_right.trans h)]
  | .or l r, h => by
      dsimp only [restrictDeMorganNeg, MonoFormula.eval, DeMorganFormula.eval]
      rw [eval_restrictDeMorganNeg S e y l (Finset.subset_union_left.trans h),
        eval_restrictDeMorganNeg S e y r (Finset.subset_union_right.trans h)]

/-- `restrictDeMorganNeg` never increases leaf size. -/
theorem monoLeafSize_restrictDeMorganNeg_le {n : ℕ} (S : Finset (Fin n))
    (e : { v : Fin n // v ∉ S } ≃ Fin (Fintype.card { v : Fin n // v ∉ S })) :
    ∀ (φ : DeMorganFormula n) (h : deMorganNegVars φ ⊆ S),
      monoLeafSize (restrictDeMorganNeg S e φ h) ≤ φ.leafSize
  | .const _, _ => le_rfl
  | .atom _ true, _ => by
      dsimp only [restrictDeMorganNeg]
      split_ifs <;> simp [monoLeafSize, DeMorganFormula.leafSize]
  | .atom _ false, _ => by
      simp [restrictDeMorganNeg, monoLeafSize, DeMorganFormula.leafSize]
  | .and l r, h => by
      have ihl := monoLeafSize_restrictDeMorganNeg_le S e l (Finset.subset_union_left.trans h)
      have ihr := monoLeafSize_restrictDeMorganNeg_le S e r (Finset.subset_union_right.trans h)
      simp only [restrictDeMorganNeg, monoLeafSize, DeMorganFormula.leafSize]
      omega
  | .or l r, h => by
      have ihl := monoLeafSize_restrictDeMorganNeg_le S e l (Finset.subset_union_left.trans h)
      have ihr := monoLeafSize_restrictDeMorganNeg_le S e r (Finset.subset_union_right.trans h)
      simp only [restrictDeMorganNeg, monoLeafSize, DeMorganFormula.leafSize]
      omega

/-- **Bounded-Negation `DeMorganFormula` Lower Bound for `Th^n_2`:**
Setting all negative-literal variables `S = deMorganNegVars φ` to `false` reduces `φ` to a monotone
formula on `n - |S|` variables, proving
`(n - |deMorganNegVars φ|) * log₂(n - |deMorganNegVars φ|) ≤ φ.leafSize`. -/
theorem deMorgan_boundedNeg_th2_lb {n : ℕ} (φ : DeMorganFormula n)
    (hφ : ∀ x : Assignment n, φ.eval x = thFn n 2 x) :
    ((n - (deMorganNegVars φ).card : ℕ) : ℝ) *
        Real.logb 2 (n - (deMorganNegVars φ).card : ℕ) ≤
      (φ.leafSize : ℝ) := by
  let S := deMorganNegVars φ
  let V' := { v : Fin n // v ∉ S }
  let m := Fintype.card V'
  let e : V' ≃ Fin m := Fintype.equivFin V'
  let ψ := restrictDeMorganNeg S e φ Finset.Subset.rfl
  have hm_eq : m = n - S.card := by
    have hflt := Finset.card_filter_add_card_filter_not (fun v : Fin n => v ∈ S)
      (s := (Finset.univ : Finset (Fin n)))
    have hS_eq : (Finset.univ.filter fun v : Fin n => v ∈ S) = S := by
      ext v; simp
    have hcomp_eq : (Finset.univ.filter fun v : Fin n => v ∉ S).card = m := by
      rw [← Fintype.card_subtype]
    rw [hS_eq, hcomp_eq, Finset.card_univ, Fintype.card_fin] at hflt
    omega
  have hψ : ∀ y : Assignment m, ψ.eval y = thFn m 2 y := by
    intro y
    rw [eval_restrictDeMorganNeg S e y φ Finset.Subset.rfl, hφ, thFn, thFn]
    let xext : Assignment n := fun v => if hv : v ∈ S then false else y (e ⟨v, hv⟩)
    have hwt : hammingWeight xext = hammingWeight y := by
      refine Finset.card_bij
        (fun v hv => by
          have hmem := (Finset.mem_filter.mp hv).2
          have hvS : v ∉ S := by
            intro hvs
            simp [xext, hvs] at hmem
          exact e ⟨v, hvS⟩) ?_ ?_ ?_
      · intro v hv
        have hmem := (Finset.mem_filter.mp hv).2
        have hvS : v ∉ S := by
          intro hvs
          simp [xext, hvs] at hmem
        simp only [xext, hvS, ↓reduceDIte] at hmem
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
      · intro u _ v _ hEq
        exact congrArg Subtype.val (e.injective hEq)
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        let u : V' := e.symm i
        refine ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · simp only [xext, u.2, ↓reduceDIte]
          change y (e (e.symm i)) = true
          simpa using hi
        · simp [u]
    change decide (2 ≤ hammingWeight xext) = decide (2 ≤ hammingWeight y)
    rw [hwt]
  have hlb := hansel_monoFormula_th2_lb ψ hψ
  have hlb' : ((n - S.card : ℕ) : ℝ) * Real.logb 2 (n - S.card : ℕ) ≤ (monoLeafSize ψ : ℝ) :=
    hm_eq ▸ hlb
  exact hlb'.trans (by exact_mod_cast monoLeafSize_restrictDeMorganNeg_le S e φ Finset.Subset.rfl)

/-- Generic bipartite formula-cover bridge: any formula (monotone or De Morgan) whose leaf size
upper-bounds a bipartite covering of `K_n` inherits the `n * log₂ n` Hansel lower bound. -/
theorem deMorgan_of_bipartiteCover_lb {n : ℕ} (φ : DeMorganFormula n)
    (cover : List (BipartiteCoverPiece (Fin n)))
    (hcov : IsBipartiteCover (Hypergraph.completeGraph (Fin n)) cover)
    (hsz : (cover.map BipartiteCoverPiece.size).sum ≤ φ.leafSize) :
    (n : ℝ) * Real.logb 2 n ≤ (φ.leafSize : ℝ) := by
  have hhan := hansel_lemma hcov
  rw [Fintype.card_fin] at hhan
  exact hhan.trans (by exact_mod_cast hsz)

/-- Generic `k`-partite hypergraph-cover bridge: any formula whose leaf size upper-bounds a
`k`-partite covering of `K_n^{(k)}` (`2 ≤ k ≤ n`) inherits the Fredman-Komlos
`(k - 1) * n * ln(n / (k - 1))` lower bound. -/
theorem deMorgan_of_kPartiteCover_lb {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    (φ : DeMorganFormula n) (cover : List (KPartiteCoverPiece (Fin n) k))
    (hcov : IsKPartiteCover (Hypergraph.completeKHypergraph (Fin n) k hk) cover)
    (hsz : (cover.map KPartiteCoverPiece.size).sum ≤ φ.leafSize) :
    ((k : ℝ) - 1) * (n : ℝ) * Real.log ((n : ℝ) / ((k : ℝ) - 1)) ≤ (φ.leafSize : ℝ) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have hfk := fredman_komlos_kPartite_ln_bound hk (by rwa [Fintype.card_fin]) hcov
  rw [Fintype.card_fin] at hfk
  exact hfk.trans (by exact_mod_cast hsz)

end DeMorganBridges

end NewmanWigdersonFormulaCover

end PNP
