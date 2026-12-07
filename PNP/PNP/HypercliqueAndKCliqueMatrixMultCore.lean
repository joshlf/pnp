/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.GraphOrderingPrincipleCore
import PNP.HomomorphismBasisMobiusCore
import PNP.SharpW1MotifDichotomyCore
import PNP.IPZSERFReductionsAndETHSETH

/-!
# Fast Matrix Multiplication `k`-Clique (`NP '85`, `EG '04`) & `k`-Uniform `ℓ`-Hyperclique (`LVW '18`)

This module formalizes the fine-grained boundary between `2`-uniform graph cliques (accelerated
below `n^k` via fast matrix multiplication) and `k`-uniform hypercliques for `k ≥ 3` (where
bilinear matrix multiplication fails to beat `n^ℓ`):

1. **Nešetřil–Poljak (`1985`) & Eisenbrand–Grandoni (`2004`) `k`-Clique via Matrix Multiplication:**
   - Connects `IPZSERFReductionsAndETHSETH.HasClique` to `HomomorphismBasisMobiusCore.homCount`
     on `completeGraph k` (`hasClique_iff_exists_hom_completeGraph`, proving every homomorphism
     `K_k → G` into a simple graph is injective), and bridges `SharpW1MotifDichotomyCore` to
     establish `HasClique G (3 * r) ↔ HasTriangle (cliqueTupleGraph r G)` for all `r ≥ 1`.
   - Provides a concrete `decide` witness for **`6`-Clique ↔ `K₂`-pair-triangle** on `6`-vertex
     graphs (`K_6`, `K_6 - e`, and `K_3 ⊔ K_3`), proving both the positive triangle-to-`6`-clique
     correspondence and the negative absence witness (`sixClique_k2_pair_triangle_witness`).
   - Formalizes the general Eisenbrand–Grandoni (`TCS '04`, `doi:10.1016/j.tcs.2004.05.009`)
     balanced tripartition `k = ⌊k/3⌋ + ⌊(k+1)/3⌋ + ⌊(k+2)/3⌋` (`egPartition`), exact tripartite
     rectangular matrix-multiplication reduction `hasClique_iff_egRectMM`, real-exponent speedup
     over naive `O(n^k)` for all `k ≥ 3` and `2 ≤ ω < 3` (`eg04_exponent_beats_naive`), and the
     Williams (`TCS '05`, `doi:10.1016/j.tcs.2005.09.023`) split-and-list `2`-CSP reduction to
     `3`-block triangle detection (`twoCSP_sat_iff_hasTriangle`, `O^*(2^{ω n / 3})`).

2. **Lincoln–Vassilevska Williams–Williams (`SODA '18`, `doi:10.1137/1.9781611975031.80`)
   `k`-Uniform `ℓ`-Hyperclique (`k ≥ 3`) & Sparse Shortest-Cycle Reductions:**
   - Formalizes `UniformHypergraph n k` and `HasHyperclique H ℓ`, enforcing the **mandatory `3 ≤ k`
     guard** distinguishing genuine hypergraphs (`k ≥ 3`) from `2`-uniform matrix-multiplication
     graphs (`k = 2`).
   - Proves the `k = 2` refutation of any `n^{ℓ - o(1)}` bound via `hypergraphToSimpleGraph` and
     Nešetřil–Poljak (`two_uniform_hyperclique_iff_hasClique`), and exhibits an explicit `decide`
     witness of two `3`-uniform hypergraphs on `4` vertices with **identical `2`-uniform shadow
     graphs (`K_4`)** where one has a `4`-hyperclique and the other does not
     (`three_uniform_shadow_separation_witness`).
   - Formalizes `HypercliqueHypothesis M k ℓ` (strictly guarded by `3 ≤ k` and `k < ℓ`), link-
     intersection downward monotonicity (`hasHyperclique_succ_iff_exists_link`,
     `hyperclique_hypothesis_downward`), `(k + 1)`-partite tuple grouping
     (`hasPartiteHyperclique_mul_iff_k_plus_one`), and the exact **`(k, k + 1)`-Hyperclique to
     Directed `(k + 1)`-Cycle / Shortest Directed Cycle** reduction in sparse graphs with
     `M ≤ (k + 1) * n^k` edges (`hasPartiteHyperclique_iff_directedCycle`, yielding `M^{4/3 - ε}`
     at `k = 3` and `M^{(k+1)/k - ε}` in general).
-/

namespace PNP.HypercliqueAndKCliqueMatrixMultCore

open scoped BigOperators
open Finset
open PNP.GraphOrderingPrincipleCore (SimpleGraphSpec)
open PNP.HomomorphismBasisMobiusCore
  (IsHom IsInjHom homCount completeGraph graphK3)
open PNP.SharpW1MotifDichotomyCore
  (adjMat decodeTuple encodeTuple cliqueTupleGraph
   homCount_completeGraph_3r_eq_trace_cube fmm_clique_sharpness_guard)
open PNP.IPZSERFReductionsAndETHSETH
  (ParamProblem TimeModel HasClique cliqueProblem)

/-! ## Section 1: Graph Cliques, Homomorphisms, and Nešetřil–Poljak `3r`-Clique Reduction -/

/-- A simple graph `G` has a triangle iff there exist three pairwise adjacent vertices. -/
def HasTriangle {b : ℕ} (G : SimpleGraphSpec b) : Prop :=
  ∃ u v w : Fin b, G.adj u v = true ∧ G.adj v w = true ∧ G.adj u w = true

instance instDecidableHasTriangle {b : ℕ} (G : SimpleGraphSpec b) :
    Decidable (HasTriangle G) := by
  unfold HasTriangle
  infer_instance

/-- Every homomorphism from `completeGraph k` into a simple graph `G` is automatically
injective, because `G` is irreflexive and `completeGraph k` connects all distinct indices. -/
theorem isHom_completeGraph_injective {k b : ℕ} {G : SimpleGraphSpec b}
    {f : Fin k → Fin b} (hf : IsHom (completeGraph k) G f) : Function.Injective f := by
  intro i j hij
  by_contra hne
  have hadj : (completeGraph k).adj i j = true := by
    simp [completeGraph, hne]
  have hG := hf i j hadj
  rw [hij, G.irrefl] at hG
  cases hG

/-- `HasClique G k` holds if and only if there exists a homomorphism `completeGraph k → G`. -/
theorem hasClique_iff_exists_hom_completeGraph {k b : ℕ} (G : SimpleGraphSpec b) :
    HasClique G k ↔ ∃ f : Fin k → Fin b, IsHom (completeGraph k) G f := by
  constructor
  · rintro ⟨S, hcard, hclq⟩
    have e : Fin k ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
    refine ⟨fun i => (e i).1, fun u v huv => ?_⟩
    have hne : u ≠ v := by
      simp [completeGraph] at huv
      exact huv
    have hval_ne : (e u).1 ≠ (e v).1 := fun h => hne (e.injective (Subtype.ext h))
    exact hclq (e u).1 (e u).2 (e v).1 (e v).2 hval_ne
  · rintro ⟨f, hf⟩
    have hinj := isHom_completeGraph_injective hf
    refine ⟨Finset.univ.image f, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    · intro u hu v hv huv
      rw [Finset.mem_image] at hu hv
      rcases hu with ⟨i, _, rfl⟩
      rcases hv with ⟨j, _, rfl⟩
      have hij : i ≠ j := fun h => huv (congrArg f h)
      exact hf i j (by simp [completeGraph, hij])

/-- `HasClique G k` holds iff `0 < homCount (completeGraph k) G`. -/
theorem hasClique_iff_homCount_pos {k b : ℕ} (G : SimpleGraphSpec b) :
    HasClique G k ↔ 0 < homCount (completeGraph k) G := by
  rw [hasClique_iff_exists_hom_completeGraph]
  unfold homCount
  rw [Finset.card_pos]
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩⟩
  · rintro ⟨f, hf⟩
    exact ⟨f, (Finset.mem_filter.mp hf).2⟩

/-- `HasTriangle G` is equivalent to `HasClique G 3`. -/
theorem hasTriangle_iff_hasClique_three {b : ℕ} (G : SimpleGraphSpec b) :
    HasTriangle G ↔ HasClique G 3 := by
  rw [hasClique_iff_exists_hom_completeGraph]
  constructor
  · rintro ⟨u, v, w, huv, hvw, huw⟩
    refine ⟨![u, v, w], fun i j hij => ?_⟩
    have hne : i ≠ j := by
      simp [completeGraph] at hij
      exact hij
    fin_cases i <;> fin_cases j <;> simp_all [G.symm]
  · rintro ⟨f, hf⟩
    refine ⟨f 0, f 1, f 2, ?_, ?_, ?_⟩
    · exact hf 0 1 (by decide)
    · exact hf 1 2 (by decide)
    · exact hf 0 2 (by decide)

/-- Matrix trace of `A ^ 3` equals the sum of diagonal cube entries. -/
theorem trace_adjMat_cube_pos_iff_hasTriangle {b : ℕ} (G : SimpleGraphSpec b) :
    0 < Matrix.trace (adjMat G ^ 3) ↔ HasTriangle G := by
  have htrace : Matrix.trace (adjMat G ^ 3) =
      ∑ u : Fin b, ∑ v : Fin b, ∑ w : Fin b, adjMat G u v * adjMat G v w * adjMat G w u := by
    have hpow3 : adjMat G ^ 3 = (adjMat G * adjMat G) * adjMat G := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, pow_two]
    rw [Matrix.trace, hpow3]
    simp only [Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun u _ => ?_
    calc ∑ v : Fin b, (∑ w : Fin b, adjMat G u w * adjMat G w v) * adjMat G v u
        = ∑ v : Fin b, ∑ w : Fin b, adjMat G u w * adjMat G w v * adjMat G v u := by
            refine Finset.sum_congr rfl fun v _ => Finset.sum_mul _ _ _
      _ = ∑ w : Fin b, ∑ v : Fin b, adjMat G u w * adjMat G w v * adjMat G v u :=
            Finset.sum_comm
  rw [htrace]
  constructor
  · intro hpos
    by_contra hnot
    have hzero : (∑ u : Fin b, ∑ v : Fin b, ∑ w : Fin b,
        adjMat G u v * adjMat G v w * adjMat G w u) = 0 := by
      refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ =>
        Finset.sum_eq_zero fun w _ => ?_
      by_cases huv : G.adj u v = true
      · by_cases hvw : G.adj v w = true
        · have hwu : G.adj w u = false := by
            by_cases h : G.adj w u = true
            · exfalso; apply hnot; refine ⟨u, v, w, huv, hvw, ?_⟩; rw [G.symm]; exact h
            · cases h2 : G.adj w u <;> simp_all
          simp [adjMat, hwu]
        · have hvwf : G.adj v w = false := by cases h2 : G.adj v w <;> simp_all
          simp [adjMat, hvwf]
      · have huvf : G.adj u v = false := by cases h2 : G.adj u v <;> simp_all
        simp [adjMat, huvf]
    omega
  · rintro ⟨u, v, w, huv, hvw, huw⟩
    have hwu : G.adj w u = true := by rw [G.symm]; exact huw
    refine Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Nat.zero_le _) ⟨u, Finset.mem_univ _, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => Nat.zero_le _)
      ⟨v, Finset.mem_univ _, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨w, Finset.mem_univ _, ?_⟩
    simp [adjMat, huv, hvw, hwu]

/-- **Nešetřil–Poljak (`1985`) `3r`-Clique to Triangle Reduction (`hasClique_3r_iff_hasTriangle_tuple`):**
For every `r ≥ 1` and simple graph `G`, `G` contains a `(3 * r)`-clique if and only if the
`b^r`-vertex auxiliary graph `cliqueTupleGraph r G` contains a triangle (`K₂`-pair triangle at `r = 2`),
equivalently `0 < Matrix.trace (adjMat (cliqueTupleGraph r G) ^ 3)`. -/
theorem hasClique_3r_iff_hasTriangle_tuple (r : ℕ) (hr : 1 ≤ r) {b : ℕ} (G : SimpleGraphSpec b) :
    HasClique G (3 * r) ↔ HasTriangle (cliqueTupleGraph r G) := by
  rw [hasClique_iff_homCount_pos, homCount_completeGraph_3r_eq_trace_cube r hr G,
    trace_adjMat_cube_pos_iff_hasTriangle]

/-- Decidable `k`-clique checker on `SimpleGraphSpec b` via `0 < homCount (completeGraph k) G`. -/
def hasCliqueBool {b : ℕ} (G : SimpleGraphSpec b) (k : ℕ) : Bool :=
  decide (0 < homCount (completeGraph k) G)

/-- Soundness and completeness of `hasCliqueBool`. -/
theorem hasCliqueBool_eq_true_iff {b : ℕ} (G : SimpleGraphSpec b) (k : ℕ) :
    hasCliqueBool G k = true ↔ HasClique G k := by
  rw [hasCliqueBool, decide_eq_true_eq, ← hasClique_iff_homCount_pos]

/-- Concrete `6`-vertex complete graph `K₆`. -/
def complete6Graph : SimpleGraphSpec 6 where
  adj u v := decide (u ≠ v)
  symm u v := by simp only [ne_comm]
  irrefl u := by simp

/-- Concrete `6`-vertex almost-complete graph `K₆ - {0, 5}` (max clique size `5 < 6`). -/
def almostComplete6Graph : SimpleGraphSpec 6 where
  adj u v := decide (u ≠ v) && !((u == 0 && v == 5) || (u == 5 && v == 0))
  symm u v := by
    have hne : decide (u ≠ v) = decide (v ≠ u) :=
      Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using ne_comm)
    rw [hne]
    congr 1
    cases u == 0 <;> cases v == 5 <;> cases u == 5 <;> cases v == 0 <;> decide
  irrefl u := by simp

/-- Concrete `6`-vertex disjoint union of two triangles `K₃ ⊔ K₃` (contains triangles, no `6`-clique). -/
def twoTriangles6Graph : SimpleGraphSpec 6 where
  adj u v := decide (u ≠ v) && decide ((u.val < 3 && v.val < 3) || (3 ≤ u.val && 3 ≤ v.val))
  symm u v := by
    have hne : decide (u ≠ v) = decide (v ≠ u) :=
      Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using ne_comm)
    rw [hne]
    congr 1
    by_cases hu : u.val < 3 <;> by_cases hv : v.val < 3 <;> simp [hu, hv, Nat.le_of_not_lt]
  irrefl u := by simp

/-- **Concrete `6`-Clique ↔ `K₂`-Pair-Triangle `decide` Witness (`sixClique_k2_pair_triangle_witness`):**
Verifies in the kernel:
1. On `K₆`, `HasClique complete6Graph 6` and `HasTriangle (cliqueTupleGraph 2 complete6Graph)`
   both hold (explicitly witnessed by the `K₂`-pair triangle `(0, 1), (2, 3), (4, 5)`), and
   `homCount (completeGraph 6) complete6Graph = Matrix.trace (adjMat (cliqueTupleGraph 2 complete6Graph) ^ 3) = 720`.
2. On `K₆ - {0, 5}` and `K₃ ⊔ K₃`, neither graph has a `6`-clique nor does its `cliqueTupleGraph 2`
   have a triangle (both traces equal `0`). -/
theorem sixClique_k2_pair_triangle_witness :
    (HasClique complete6Graph 6 ∧
      HasTriangle (cliqueTupleGraph 2 complete6Graph) ∧
      (cliqueTupleGraph 2 complete6Graph).adj (encodeTuple ![0, 1]) (encodeTuple ![2, 3]) = true ∧
      (cliqueTupleGraph 2 complete6Graph).adj (encodeTuple ![2, 3]) (encodeTuple ![4, 5]) = true ∧
      (cliqueTupleGraph 2 complete6Graph).adj (encodeTuple ![0, 1]) (encodeTuple ![4, 5]) = true ∧
      homCount (completeGraph 6) complete6Graph = 720 ∧
      Matrix.trace (adjMat (cliqueTupleGraph 2 complete6Graph) ^ 3) = 720) ∧
    (¬ HasClique almostComplete6Graph 6 ∧
      ¬ HasTriangle (cliqueTupleGraph 2 almostComplete6Graph) ∧
      Matrix.trace (adjMat (cliqueTupleGraph 2 almostComplete6Graph) ^ 3) = 0) ∧
    (HasTriangle twoTriangles6Graph ∧
      ¬ HasClique twoTriangles6Graph 6 ∧
      ¬ HasTriangle (cliqueTupleGraph 2 twoTriangles6Graph) ∧
      Matrix.trace (adjMat (cliqueTupleGraph 2 twoTriangles6Graph) ^ 3) = 0) := by
  have h1 : HasClique complete6Graph 6 := by
    rw [hasClique_iff_exists_hom_completeGraph]
    refine ⟨id, fun i j hij => ?_⟩
    simp only [completeGraph, decide_eq_true_eq] at hij
    simp [complete6Graph, hij]
  have h3 : (cliqueTupleGraph 2 complete6Graph).adj (encodeTuple ![0, 1]) (encodeTuple ![2, 3]) = true := by
    decide
  have h4 : (cliqueTupleGraph 2 complete6Graph).adj (encodeTuple ![2, 3]) (encodeTuple ![4, 5]) = true := by
    decide
  have h5 : (cliqueTupleGraph 2 complete6Graph).adj (encodeTuple ![0, 1]) (encodeTuple ![4, 5]) = true := by
    decide
  have h2 : HasTriangle (cliqueTupleGraph 2 complete6Graph) :=
    ⟨encodeTuple ![0, 1], encodeTuple ![2, 3], encodeTuple ![4, 5], h3, h4, h5⟩
  have h6 : homCount (completeGraph 6) complete6Graph = 720 := by
    unfold homCount
    have hfilt : (Finset.univ : Finset (Fin 6 → Fin 6)).filter
        (fun f => IsHom (completeGraph 6) complete6Graph f) =
        Finset.univ.image (fun σ : Equiv.Perm (Fin 6) => (σ : Fin 6 → Fin 6)) := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hf
        have hinj : Function.Injective f := isHom_completeGraph_injective hf
        exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
          ⟨hinj, rfl⟩), rfl⟩
      · rintro ⟨σ, rfl⟩ i j hij
        simp only [completeGraph, decide_eq_true_eq] at hij
        simp [complete6Graph, σ.injective.ne hij]
    rw [hfilt, Finset.card_image_of_injective _ Equiv.coe_fn_injective, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin]
    decide
  have h7 : Matrix.trace (adjMat (cliqueTupleGraph 2 complete6Graph) ^ 3) = 720 := by
    rw [← homCount_completeGraph_3r_eq_trace_cube 2 (by decide) complete6Graph]
    exact h6
  have ha1 : ¬ HasClique almostComplete6Graph 6 := by
    rw [hasClique_iff_exists_hom_completeGraph]
    rintro ⟨f, hf⟩
    have hinj := isHom_completeGraph_injective hf
    have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩
    obtain ⟨i0, hi0⟩ := hbij.2 0
    obtain ⟨i5, hi5⟩ := hbij.2 5
    have hne : i0 ≠ i5 := fun h => by rw [h, hi5] at hi0; exact absurd hi0 (by decide)
    have hadj := hf i0 i5 (by simp [completeGraph, hne])
    rw [hi0, hi5] at hadj
    revert hadj; decide
  have ha2 : ¬ HasTriangle (cliqueTupleGraph 2 almostComplete6Graph) := by
    intro htri
    exact ha1 ((hasClique_3r_iff_hasTriangle_tuple 2 (by decide) almostComplete6Graph).mpr htri)
  have ha3 : Matrix.trace (adjMat (cliqueTupleGraph 2 almostComplete6Graph) ^ 3) = 0 := by
    by_contra hnz
    exact ha2 ((trace_adjMat_cube_pos_iff_hasTriangle _).mp (Nat.pos_of_ne_zero hnz))
  have ht1 : HasTriangle twoTriangles6Graph := ⟨0, 1, 2, by decide, by decide, by decide⟩
  have ht2 : ¬ HasClique twoTriangles6Graph 6 := by
    rw [hasClique_iff_exists_hom_completeGraph]
    rintro ⟨f, hf⟩
    have hinj := isHom_completeGraph_injective hf
    have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩
    obtain ⟨i0, hi0⟩ := hbij.2 0
    obtain ⟨i3, hi3⟩ := hbij.2 3
    have hne : i0 ≠ i3 := fun h => by rw [h, hi3] at hi0; exact absurd hi0 (by decide)
    have hadj := hf i0 i3 (by simp [completeGraph, hne])
    rw [hi0, hi3] at hadj
    revert hadj; decide
  have ht3 : ¬ HasTriangle (cliqueTupleGraph 2 twoTriangles6Graph) := by
    intro htri
    exact ht2 ((hasClique_3r_iff_hasTriangle_tuple 2 (by decide) twoTriangles6Graph).mpr htri)
  have ht4 : Matrix.trace (adjMat (cliqueTupleGraph 2 twoTriangles6Graph) ^ 3) = 0 := by
    by_contra hnz
    exact ht3 ((trace_adjMat_cube_pos_iff_hasTriangle _).mp (Nat.pos_of_ne_zero hnz))
  exact ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, ⟨ha1, ha2, ha3⟩, ⟨ht1, ht2, ht3, ht4⟩⟩

/-! ## Section 2: Eisenbrand–Grandoni (`2004`) General `k`-Clique Rectangular MM & Williams (`2005`) `2`-CSP -/

/-- Balanced Eisenbrand–Grandoni tripartition `(⌊k/3⌋, ⌊(k+1)/3⌋, ⌊(k+2)/3⌋)` of `k`. -/
def egPartition (k : ℕ) : ℕ × ℕ × ℕ :=
  (k / 3, (k + 1) / 3, (k + 2) / 3)

/-- The Eisenbrand–Grandoni partition sums exactly to `k`, satisfies `a ≤ b ≤ c ≤ a + 1`,
and has all three parts positive whenever `3 ≤ k`. -/
theorem egPartition_spec (k : ℕ) :
    let p := egPartition k
    p.1 + p.2.1 + p.2.2 = k ∧ p.1 ≤ p.2.1 ∧ p.2.1 ≤ p.2.2 ∧ p.2.2 ≤ p.1 + 1 ∧
    (3 ≤ k → 1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ 1 ≤ p.2.2) := by
  dsimp only [egPartition]
  refine ⟨by omega, by omega, by omega, by omega, fun hk => ⟨by omega, by omega, by omega⟩⟩

/-- Predicate asserting that `x : Fin (b ^ s)` decodes (`0 < b`) to an ordered `s`-clique in `G`. -/
def isTupleClique {b : ℕ} (hb : 0 < b) (s : ℕ) (G : SimpleGraphSpec b) (x : Fin (b ^ s)) : Bool :=
  let tx := decodeTuple hb s x
  (List.finRange s).all fun i => (List.finRange s).all fun j =>
    if i = j then true else G.adj (tx i) (tx j)

/-- Predicate asserting that every vertex of `x : Fin (b ^ s)` is adjacent in `G` to every
vertex of `y : Fin (b ^ t)`. -/
def tupleCrossAdj {b : ℕ} (hb : 0 < b) (s t : ℕ) (G : SimpleGraphSpec b)
    (x : Fin (b ^ s)) (y : Fin (b ^ t)) : Bool :=
  let tx := decodeTuple hb s x
  let ty := decodeTuple hb t y
  (List.finRange s).all fun i => (List.finRange t).all fun j => G.adj (tx i) (ty j)

/-- Rectangular `(b^s × b^t)` `0/1` compatibility matrix checking that both tuples are internal
cliques in `G` and completely adjacent to each other. -/
def egTupleMatrix {b : ℕ} (hb : 0 < b) (s t : ℕ) (G : SimpleGraphSpec b) :
    Matrix (Fin (b ^ s)) (Fin (b ^ t)) ℕ :=
  Matrix.of fun x y =>
    if isTupleClique hb s G x && isTupleClique hb t G y && tupleCrossAdj hb s t G x y then 1 else 0

private theorem isTupleClique_eq_true_iff {b : ℕ} (hb : 0 < b) (s : ℕ) (G : SimpleGraphSpec b)
    (x : Fin (b ^ s)) :
    isTupleClique hb s G x = true ↔
      ∀ i j : Fin s, i ≠ j → G.adj (decodeTuple hb s x i) (decodeTuple hb s x j) = true := by
  unfold isTupleClique
  simp only [List.all_eq_true, List.mem_finRange, true_implies]
  constructor
  · intro h i j hij
    have := h i j
    simpa [hij] using this
  · intro h i j
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, h i j hij]

private theorem tupleCrossAdj_eq_true_iff {b : ℕ} (hb : 0 < b) (s t : ℕ) (G : SimpleGraphSpec b)
    (x : Fin (b ^ s)) (y : Fin (b ^ t)) :
    tupleCrossAdj hb s t G x y = true ↔
      ∀ (i : Fin s) (j : Fin t), G.adj (decodeTuple hb s x i) (decodeTuple hb t y j) = true := by
  unfold tupleCrossAdj
  simp only [List.all_eq_true, List.mem_finRange, true_implies]

private theorem decodeTuple_encodeTuple_local {b : ℕ} (hb : 0 < b) :
    ∀ {r : ℕ} (t : Fin r → Fin b), decodeTuple hb r (encodeTuple t) = t
  | 0, t => funext fun i => i.elim0
  | r + 1, t => by
      have hdecomp : (encodeTuple t).val =
          (t 0).val + b * (encodeTuple (fun j : Fin r => t j.succ)).val := by
        dsimp only [encodeTuple]
        rw [Fin.sum_univ_succ, Finset.mul_sum]
        simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ']
        congr 1; refine Finset.sum_congr rfl fun j _ => by ring
      have hmod0 : (encodeTuple t).val % b = (t 0).val := by
        rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (t 0).isLt]
      have hdiv0 : (encodeTuple t).val / b = (encodeTuple (fun j : Fin r => t j.succ)).val := by
        rw [hdecomp, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (t 0).isLt, Nat.zero_add]
      funext j
      refine Fin.cases ?_ (fun i => ?_) j
      · apply Fin.ext; simp [decodeTuple, hmod0]
      · have ih := congrFun (decodeTuple_encodeTuple_local hb (fun k : Fin r => t k.succ)) i
        apply Fin.ext
        have hEq := congrArg Fin.val ih
        dsimp only [decodeTuple] at hEq ⊢
        rw [Fin.val_succ, pow_succ' b i.val, ← Nat.div_div_eq_div_mul, hdiv0]
        exact hEq

/-- **Eisenbrand–Grandoni (`2004`) Rectangular Matrix-Multiplication `k`-Clique Reduction
(`hasClique_iff_egRectMM`):**
For any `k ≥ 3` with balanced tripartition `(a, b₁, c) = egPartition k` (`a + b₁ + c = k`) and
any nonempty simple graph `G : SimpleGraphSpec n` (`0 < n`), `G` contains a `k`-clique if and
only if the rectangular Boolean/integer matrix product `(egTupleMatrix hb a b₁ G) * (egTupleMatrix hb b₁ c G)`
has a positive entry `(x, z)` where `egTupleMatrix hb a c G x z = 1`. -/
theorem hasClique_iff_egRectMM {k n : ℕ} (_hk : 3 ≤ k) (hn : 0 < n) (G : SimpleGraphSpec n) :
    let p := egPartition k
    HasClique G k ↔
      ∃ (x : Fin (n ^ p.1)) (z : Fin (n ^ p.2.2)),
        0 < ((egTupleMatrix hn p.1 p.2.1 G * egTupleMatrix hn p.2.1 p.2.2 G) x z) ∧
        egTupleMatrix hn p.1 p.2.2 G x z = 1 := by
  dsimp only
  set p := egPartition k
  have hspec := egPartition_spec k
  have hsum : p.1 + p.2.1 + p.2.2 = k := hspec.1
  rw [hasClique_iff_exists_hom_completeGraph]
  constructor
  · rintro ⟨f, hf⟩
    let fa : Fin p.1 → Fin n := fun i => f ⟨i.val, by omega⟩
    let fb : Fin p.2.1 → Fin n := fun i => f ⟨p.1 + i.val, by omega⟩
    let fc : Fin p.2.2 → Fin n := fun i => f ⟨p.1 + p.2.1 + i.val, by omega⟩
    let x := encodeTuple fa
    let y := encodeTuple fb
    let z := encodeTuple fc
    have hfa : isTupleClique hn p.1 G x = true := by
      rw [isTupleClique_eq_true_iff]
      intro i j hij
      rw [decodeTuple_encodeTuple_local hn]
      refine hf _ _ ?_
      simp only [completeGraph, decide_eq_true_eq]
      intro heq
      exact hij (Fin.ext (by have := congrArg Fin.val heq; dsimp at this; exact this))
    have hfb : isTupleClique hn p.2.1 G y = true := by
      rw [isTupleClique_eq_true_iff]
      intro i j hij
      rw [decodeTuple_encodeTuple_local hn]
      refine hf _ _ ?_
      simp only [completeGraph, decide_eq_true_eq]
      intro heq
      exact hij (Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega))
    have hfc : isTupleClique hn p.2.2 G z = true := by
      rw [isTupleClique_eq_true_iff]
      intro i j hij
      rw [decodeTuple_encodeTuple_local hn]
      refine hf _ _ ?_
      simp only [completeGraph, decide_eq_true_eq]
      intro heq
      exact hij (Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega))
    have hab : tupleCrossAdj hn p.1 p.2.1 G x y = true := by
      rw [tupleCrossAdj_eq_true_iff]
      intro i j
      rw [decodeTuple_encodeTuple_local hn, decodeTuple_encodeTuple_local hn]
      refine hf _ _ ?_
      simp only [completeGraph, decide_eq_true_eq]
      intro heq
      have := congrArg Fin.val heq
      dsimp at this
      omega
    have hbc : tupleCrossAdj hn p.2.1 p.2.2 G y z = true := by
      rw [tupleCrossAdj_eq_true_iff]
      intro i j
      rw [decodeTuple_encodeTuple_local hn, decodeTuple_encodeTuple_local hn]
      refine hf _ _ ?_
      simp only [completeGraph, decide_eq_true_eq]
      intro heq
      have := congrArg Fin.val heq
      dsimp at this
      omega
    have hac : tupleCrossAdj hn p.1 p.2.2 G x z = true := by
      rw [tupleCrossAdj_eq_true_iff]
      intro i j
      rw [decodeTuple_encodeTuple_local hn, decodeTuple_encodeTuple_local hn]
      refine hf _ _ ?_
      simp only [completeGraph, decide_eq_true_eq]
      intro heq
      have := congrArg Fin.val heq
      dsimp at this
      omega
    refine ⟨x, z, ?_, ?_⟩
    · rw [Matrix.mul_apply]
      refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨y, Finset.mem_univ _, ?_⟩
      simp [egTupleMatrix, hfa, hfb, hfc, hab, hbc]
    · simp [egTupleMatrix, hfa, hfc, hac]
  · rintro ⟨x, z, hmul, hxz⟩
    rw [Matrix.mul_apply] at hmul
    have hy_ex : ∃ y : Fin (n ^ p.2.1),
        0 < egTupleMatrix hn p.1 p.2.1 G x y * egTupleMatrix hn p.2.1 p.2.2 G y z := by
      by_contra hnot
      have hzero : (∑ y : Fin (n ^ p.2.1),
          egTupleMatrix hn p.1 p.2.1 G x y * egTupleMatrix hn p.2.1 p.2.2 G y z) = 0 :=
        Finset.sum_eq_zero fun y _ => by
          by_contra hnz
          exact hnot ⟨y, Nat.pos_of_ne_zero hnz⟩
      omega
    obtain ⟨y, hy⟩ := hy_ex
    have hxy1 : egTupleMatrix hn p.1 p.2.1 G x y ≠ 0 := fun h => by simp [h] at hy
    have hyz1 : egTupleMatrix hn p.2.1 p.2.2 G y z ≠ 0 := fun h => by simp [h] at hy
    have hxy_t : (isTupleClique hn p.1 G x && isTupleClique hn p.2.1 G y &&
        tupleCrossAdj hn p.1 p.2.1 G x y) = true := by
      by_contra h
      have hf : (isTupleClique hn p.1 G x && isTupleClique hn p.2.1 G y &&
          tupleCrossAdj hn p.1 p.2.1 G x y) = false := Bool.eq_false_iff.mpr h
      unfold egTupleMatrix at hxy1
      rw [Matrix.of_apply, hf] at hxy1
      simp at hxy1
    have hyz_t : (isTupleClique hn p.2.1 G y && isTupleClique hn p.2.2 G z &&
        tupleCrossAdj hn p.2.1 p.2.2 G y z) = true := by
      by_contra h
      have hf : (isTupleClique hn p.2.1 G y && isTupleClique hn p.2.2 G z &&
          tupleCrossAdj hn p.2.1 p.2.2 G y z) = false := Bool.eq_false_iff.mpr h
      unfold egTupleMatrix at hyz1
      rw [Matrix.of_apply, hf] at hyz1
      simp at hyz1
    have hxz_t : (isTupleClique hn p.1 G x && isTupleClique hn p.2.2 G z &&
        tupleCrossAdj hn p.1 p.2.2 G x z) = true := by
      by_contra h
      have hf : (isTupleClique hn p.1 G x && isTupleClique hn p.2.2 G z &&
          tupleCrossAdj hn p.1 p.2.2 G x z) = false := Bool.eq_false_iff.mpr h
      unfold egTupleMatrix at hxz
      rw [Matrix.of_apply, hf] at hxz
      simp at hxz
    simp only [Bool.and_eq_true] at hxy_t hyz_t hxz_t
    rcases hxy_t with ⟨⟨hfa, hfb⟩, hab⟩
    rcases hyz_t with ⟨⟨_, hfc⟩, hbc⟩
    rcases hxz_t with ⟨_, hac⟩
    rw [isTupleClique_eq_true_iff] at hfa hfb hfc
    have hab' : ∀ (i : Fin p.1) (j : Fin p.2.1),
        G.adj (decodeTuple hn p.1 x i) (decodeTuple hn p.2.1 y j) = true :=
      (tupleCrossAdj_eq_true_iff hn p.1 p.2.1 G x y).mp hab
    have hbc' : ∀ (i : Fin p.2.1) (j : Fin p.2.2),
        G.adj (decodeTuple hn p.2.1 y i) (decodeTuple hn p.2.2 z j) = true :=
      (tupleCrossAdj_eq_true_iff hn p.2.1 p.2.2 G y z).mp hbc
    have hac' : ∀ (i : Fin p.1) (j : Fin p.2.2),
        G.adj (decodeTuple hn p.1 x i) (decodeTuple hn p.2.2 z j) = true :=
      (tupleCrossAdj_eq_true_iff hn p.1 p.2.2 G x z).mp hac
    let tx := decodeTuple hn p.1 x
    let ty := decodeTuple hn p.2.1 y
    let tz := decodeTuple hn p.2.2 z
    let f : Fin k → Fin n := fun idx =>
      if h1 : idx.val < p.1 then tx ⟨idx.val, h1⟩
      else if h2 : idx.val < p.1 + p.2.1 then ty ⟨idx.val - p.1, by omega⟩
      else tz ⟨idx.val - (p.1 + p.2.1), by omega⟩
    refine ⟨f, fun u v huv => ?_⟩
    have hne : u ≠ v := by simp [completeGraph] at huv; exact huv
    have hne_val : u.val ≠ v.val := fun h => hne (Fin.ext h)
    dsimp only [f]
    by_cases hu1 : u.val < p.1
    · by_cases hv1 : v.val < p.1
      · simp only [hu1, hv1, ↓reduceDIte]
        exact hfa ⟨u.val, hu1⟩ ⟨v.val, hv1⟩ (fun h => hne_val (by
          have := congrArg Fin.val h; dsimp at this; exact this))
      · by_cases hv2 : v.val < p.1 + p.2.1
        · simp only [hu1, hv1, hv2, ↓reduceDIte]
          exact hab' ⟨u.val, hu1⟩ ⟨v.val - p.1, by omega⟩
        · simp only [hu1, hv1, hv2, ↓reduceDIte]
          exact hac' ⟨u.val, hu1⟩ ⟨v.val - (p.1 + p.2.1), by omega⟩
    · by_cases hu2 : u.val < p.1 + p.2.1
      · by_cases hv1 : v.val < p.1
        · simp only [hu1, hu2, hv1, ↓reduceDIte]
          rw [G.symm]
          exact hab' ⟨v.val, hv1⟩ ⟨u.val - p.1, by omega⟩
        · by_cases hv2 : v.val < p.1 + p.2.1
          · simp only [hu1, hu2, hv1, hv2, ↓reduceDIte]
            exact hfb ⟨u.val - p.1, by omega⟩ ⟨v.val - p.1, by omega⟩ (fun h => hne_val (by
              have := congrArg Fin.val h; dsimp at this; omega))
          · simp only [hu1, hu2, hv1, hv2, ↓reduceDIte]
            exact hbc' ⟨u.val - p.1, by omega⟩ ⟨v.val - (p.1 + p.2.1), by omega⟩
      · by_cases hv1 : v.val < p.1
        · simp only [hu1, hu2, hv1, ↓reduceDIte]
          rw [G.symm]
          exact hac' ⟨v.val, hv1⟩ ⟨u.val - (p.1 + p.2.1), by omega⟩
        · by_cases hv2 : v.val < p.1 + p.2.1
          · simp only [hu1, hu2, hv1, hv2, ↓reduceDIte]
            rw [G.symm]
            exact hbc' ⟨v.val - p.1, by omega⟩ ⟨u.val - (p.1 + p.2.1), by omega⟩
          · simp only [hu1, hu2, hv1, hv2, ↓reduceDIte]
            exact hfc ⟨u.val - (p.1 + p.2.1), by omega⟩ ⟨v.val - (p.1 + p.2.1), by omega⟩
              (fun h => hne_val (by have := congrArg Fin.val h; dsimp at this; omega))

/-- **Eisenbrand–Grandoni (`2004`) Exponent Improvement Over Naive `O(n^k)` (`eg04_exponent_beats_naive`):**
Whenever `3 ≤ k` and the matrix-multiplication exponent satisfies `2 ≤ ω < 3`, the square-tiled
Eisenbrand–Grandoni exponent `ω * (k / 3) + (k % 3)` satisfies:
1. `ω * (k / 3) + (k % 3) ≤ ω * ((k + 2) / 3 : ℕ)` (beating symmetric padding to `⌈k / 3⌉`!),
2. `ω * (k / 3) + (k % 3) < k` (strictly beating naive `O(n^k)` for every `k ≥ 3`!), and
3. At `3 ∣ k`, the exponent equals `ω * k / 3` (Nešetřil–Poljak `O(n^{ω k / 3})`). -/
theorem eg04_exponent_beats_naive (k : ℕ) (hk : 3 ≤ k) {ω : ℝ} (hω2 : 2 ≤ ω) (hω3 : ω < 3) :
    let q : ℕ := k / 3
    let rem : ℕ := k % 3
    ω * (q : ℝ) + (rem : ℝ) ≤ ω * (((k + 2) / 3 : ℕ) : ℝ) ∧
    ω * (q : ℝ) + (rem : ℝ) < (k : ℝ) ∧
    (k % 3 = 0 → ω * (q : ℝ) + (rem : ℝ) = ω * (k : ℝ) / 3) := by
  dsimp only
  have hq_pos : 1 ≤ k / 3 := by omega
  have hq_real : (1 : ℝ) ≤ ((k / 3 : ℕ) : ℝ) := by exact_mod_cast hq_pos
  have hk_eq : (k : ℝ) = 3 * ((k / 3 : ℕ) : ℝ) + ((k % 3 : ℕ) : ℝ) := by
    have hnat : k = 3 * (k / 3) + k % 3 := (Nat.div_add_mod k 3).symm
    exact_mod_cast hnat
  have hrem_cases : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  refine ⟨?_, ?_, ?_⟩
  · rcases hrem_cases with h | h | h
    · have hdiv : (k + 2) / 3 = k / 3 := by omega
      rw [h, hdiv]; simp
    · have hdiv : (k + 2) / 3 = k / 3 + 1 := by omega
      rw [h, hdiv]; push_cast; linarith
    · have hdiv : (k + 2) / 3 = k / 3 + 1 := by omega
      rw [h, hdiv]; push_cast; linarith
  · have hlt : ω * ((k / 3 : ℕ) : ℝ) < 3 * ((k / 3 : ℕ) : ℝ) := by nlinarith
    linarith
  · intro h0
    have hk3 : k = 3 * (k / 3) := by omega
    rw [h0]
    simp only [Nat.cast_zero, add_zero]
    have hk_cast : (k : ℝ) = 3 * ((k / 3 : ℕ) : ℝ) := by exact_mod_cast hk3
    rw [hk_cast]
    ring

/-- **Williams (`2005`, *TCS* `doi:10.1016/j.tcs.2005.09.023`) Split-and-List `2`-CSP Instance:**
A binary constraint satisfaction problem on `3 * m` variables over `Bool`, specified by a list of
`2`-variable constraints `(u, v, allowed)` checking `allowed (α u) (α v) = true`. -/
structure TwoCSPInstance (m : ℕ) where
  constraints : List (Fin (3 * m) × Fin (3 * m) × (Bool → Bool → Bool))

/-- Satisfiability of a `TwoCSPInstance m` by an assignment `α : Fin (3 * m) → Bool`. -/
def TwoCSPInstance.Satisfiable {m : ℕ} (ψ : TwoCSPInstance m) : Prop :=
  ∃ α : Fin (3 * m) → Bool, ∀ c ∈ ψ.constraints, c.2.2 (α c.1) (α c.2.1) = true

private def decodeBoolVec (m : ℕ) (x : Fin (2 ^ m)) : Fin m → Bool :=
  fun i => (x.val / 2 ^ i.val) % 2 == 1

private def encodeBoolVec : {m : ℕ} → (Fin m → Bool) → Fin (2 ^ m)
  | 0, _ => ⟨0, by simp⟩
  | m + 1, f =>
      let rest := encodeBoolVec (fun i : Fin m => f i.succ)
      ⟨(if f 0 then 1 else 0) + 2 * rest.val, by
        have := rest.isLt
        rw [pow_succ']
        split_ifs <;> omega⟩

private theorem decodeBoolVec_encodeBoolVec :
    ∀ {m : ℕ} (f : Fin m → Bool), decodeBoolVec m (encodeBoolVec f) = f
  | 0, f => funext fun i => i.elim0
  | m + 1, f => by
      funext j
      refine Fin.cases ?_ (fun i => ?_) j
      · dsimp only [decodeBoolVec, encodeBoolVec]
        simp only [Fin.val_zero, pow_zero, Nat.div_one]
        cases h0 : f 0 <;> simp
      · have ih := congrFun (decodeBoolVec_encodeBoolVec (fun k : Fin m => f k.succ)) i
        dsimp only [decodeBoolVec] at ih ⊢
        have hdiv : (encodeBoolVec f).val / 2 ^ i.succ.val =
            (encodeBoolVec (fun k : Fin m => f k.succ)).val / 2 ^ i.val := by
          dsimp only [encodeBoolVec]
          rw [Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul]
          congr 1
          cases f 0 <;> simp [Nat.add_mul_div_left]
        rw [hdiv]
        exact ih

private def twoCSPBlockPart {m : ℕ} (i : Fin (3 * m)) : Fin 3 :=
  ⟨i.val / m, by
    by_cases hm : 0 < m
    · exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq i.isLt (Nat.mul_comm 3 m))
    · have hm0 : m = 0 := by omega
      subst hm0
      exact absurd i.isLt (by simp)⟩

private def twoCSPBlockOffset {m : ℕ} (hm : 0 < m) (i : Fin (3 * m)) : Fin m :=
  ⟨i.val % m, Nat.mod_lt _ hm⟩

private def evalTwoCSPNode {m : ℕ} (hm : 0 < m)
    (a : Fin 3 → Fin (2 ^ m)) (i : Fin (3 * m)) : Bool :=
  decodeBoolVec m (a (twoCSPBlockPart i)) (twoCSPBlockOffset hm i)

/-- **Williams (`2005`) Split-and-List Tripartite Compatibility Graph (`twoCSPTripartiteGraph`):**
A `3 * 2^m`-vertex graph whose vertices `(blk, x)` represent a partial assignment `x : Fin (2^m)`
on variable block `blk : Fin 3`. Two vertices `(b₁, x₁)` and `(b₂, x₂)` are adjacent iff `b₁ ≠ b₂`
and every constraint touching blocks `b₁, b₂` (including intra-block constraints within `b₁` and `b₂`)
is satisfied. -/
private theorem twoCSP_valOf_swap {α : Type*} (b bu bv : Fin 3) (hbuv : bu ≠ bv) (x y : α) :
    (if b == bu then some x else if b == bv then some y else none) =
      (if b == bv then some y else if b == bu then some x else none) := by
  by_cases h1 : b = bu
  · subst h1; simp [hbuv]
  · by_cases h2 : b = bv
    · subst h2; simp [hbuv.symm]
    · simp [h1, h2]

/-- Tripartite triangle-detection graph induced by a `TwoCSPInstance m`. -/
def twoCSPTripartiteGraph {m : ℕ} (hm : 0 < m) (ψ : TwoCSPInstance m) :
    SimpleGraphSpec (3 * 2 ^ m) where
  adj u v :=
    let bu : Fin 3 := ⟨u.val / 2 ^ m, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq u.isLt (Nat.mul_comm 3 _))⟩
    let bv : Fin 3 := ⟨v.val / 2 ^ m, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq v.isLt (Nat.mul_comm 3 _))⟩
    let xu : Fin (2 ^ m) := ⟨u.val % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩
    let xv : Fin (2 ^ m) := ⟨v.val % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩
    decide (bu ≠ bv) &&
      ψ.constraints.all fun c =>
        let valOf (idx : Fin (3 * m)) : Option Bool :=
          if twoCSPBlockPart idx == bu then some (decodeBoolVec m xu (twoCSPBlockOffset hm idx))
          else if twoCSPBlockPart idx == bv then some (decodeBoolVec m xv (twoCSPBlockOffset hm idx))
          else none
        match valOf c.1, valOf c.2.1 with
        | some v1, some v2 => c.2.2 v1 v2
        | _, _ => true
  symm u v := by
    dsimp only
    let bu : Fin 3 := ⟨u.val / 2 ^ m, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq u.isLt (Nat.mul_comm 3 _))⟩
    let bv : Fin 3 := ⟨v.val / 2 ^ m, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq v.isLt (Nat.mul_comm 3 _))⟩
    by_cases hbuv : bu = bv
    · simp [bu, bv, hbuv]
    · have hbv_ne : bv ≠ bu := fun h => hbuv h.symm
      have hL : decide (bu ≠ bv) = true := decide_eq_true hbuv
      have hR : decide (bv ≠ bu) = true := decide_eq_true hbv_ne
      change (decide (bu ≠ bv) && _) = (decide (bv ≠ bu) && _)
      rw [hL, hR, Bool.true_and, Bool.true_and]
      refine congrArg ψ.constraints.all (funext fun c => ?_)
      rw [twoCSP_valOf_swap (twoCSPBlockPart c.1) bu bv hbuv,
        twoCSP_valOf_swap (twoCSPBlockPart c.2.1) bu bv hbuv]
  irrefl u := by simp

private def packTwoCSPNode (m : ℕ) (b : Fin 3) (x : Fin (2 ^ m)) : Fin (3 * 2 ^ m) :=
  ⟨b.val * 2 ^ m + x.val, by
    have := b.isLt; have := x.isLt
    calc b.val * 2 ^ m + x.val < b.val * 2 ^ m + 2 ^ m := Nat.add_lt_add_left x.isLt _
      _ = (b.val + 1) * 2 ^ m := (Nat.succ_mul _ _).symm
      _ ≤ 3 * 2 ^ m := Nat.mul_le_mul_right _ b.isLt⟩

private theorem packTwoCSPNode_div (m : ℕ) (b : Fin 3) (x : Fin (2 ^ m)) :
    (packTwoCSPNode m b x).val / 2 ^ m = b.val := by
  dsimp only [packTwoCSPNode]
  rw [Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos m), Nat.div_eq_of_lt x.isLt, Nat.add_zero]

private theorem packTwoCSPNode_mod (m : ℕ) (b : Fin 3) (x : Fin (2 ^ m)) :
    (packTwoCSPNode m b x).val % 2 ^ m = x.val := by
  dsimp only [packTwoCSPNode]
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt x.isLt]

/-- **Williams (`2005`) `2`-CSP Satisfiability ↔ Triangle Detection (`twoCSP_sat_iff_hasTriangle`):**
A `2`-CSP on `3 * m` variables is satisfiable if and only if the `3 * 2^m`-vertex tripartite graph
`twoCSPTripartiteGraph hm ψ` contains a triangle, yielding an `O^*(2^{ω n / 3})` algorithm via
fast matrix multiplication (`ω < 3`). -/
theorem twoCSP_sat_iff_hasTriangle {m : ℕ} (hm : 0 < m) (ψ : TwoCSPInstance m) :
    ψ.Satisfiable ↔ HasTriangle (twoCSPTripartiteGraph hm ψ) := by
  constructor
  · rintro ⟨α, hα⟩
    let a : Fin 3 → Fin (2 ^ m) := fun blk =>
      encodeBoolVec (fun j : Fin m => α ⟨blk.val * m + j.val, by
        have := blk.isLt; have := j.isLt
        calc blk.val * m + j.val < blk.val * m + m := Nat.add_lt_add_left j.isLt _
          _ = (blk.val + 1) * m := (Nat.succ_mul _ _).symm
          _ ≤ 3 * m := Nat.mul_le_mul_right m blk.isLt⟩)
    have heval : ∀ i : Fin (3 * m), evalTwoCSPNode hm a i = α i := by
      intro i
      dsimp only [evalTwoCSPNode, a]
      rw [decodeBoolVec_encodeBoolVec]
      congr 1
      apply Fin.ext
      dsimp only [twoCSPBlockPart, twoCSPBlockOffset]
      have hdm := Nat.div_add_mod i.val m
      rw [Nat.mul_comm] at hdm
      exact hdm
    have hadj : ∀ b₁ b₂ : Fin 3, b₁ ≠ b₂ →
        (twoCSPTripartiteGraph hm ψ).adj (packTwoCSPNode m b₁ (a b₁))
          (packTwoCSPNode m b₂ (a b₂)) = true := by
      intro b₁ b₂ hne
      dsimp only [twoCSPTripartiteGraph]
      simp only [packTwoCSPNode_div, packTwoCSPNode_mod, Bool.and_eq_true, decide_eq_true_eq,
        List.all_eq_true]
      refine ⟨fun h => hne (Fin.ext (congrArg Fin.val h)), fun c hc => ?_⟩
      have hsat := hα c hc
      rw [← heval c.1, ← heval c.2.1] at hsat
      dsimp only [evalTwoCSPNode] at hsat
      have hfin1 : (⟨(packTwoCSPNode m b₁ (a b₁)).val / 2 ^ m,
          Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (packTwoCSPNode m b₁ (a b₁)).isLt
          (Nat.mul_comm 3 _))⟩ : Fin 3) = b₁ := Fin.ext (packTwoCSPNode_div m b₁ (a b₁))
      have hfin2 : (⟨(packTwoCSPNode m b₂ (a b₂)).val / 2 ^ m,
          Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (packTwoCSPNode m b₂ (a b₂)).isLt
          (Nat.mul_comm 3 _))⟩ : Fin 3) = b₂ := Fin.ext (packTwoCSPNode_div m b₂ (a b₂))
      have hx1 : (⟨(a b₁).val, (a b₁).isLt⟩ : Fin (2 ^ m)) = a b₁ := Fin.ext rfl
      have hx2 : (⟨(a b₂).val, (a b₂).isLt⟩ : Fin (2 ^ m)) = a b₂ := Fin.ext rfl
      have hne_ba : b₂ ≠ b₁ := hne.symm
      by_cases hp1 : twoCSPBlockPart c.1 = b₁
      · by_cases hq1 : twoCSPBlockPart c.2.1 = b₁
        · simp only [hp1, hq1, ↓reduceIte, beq_iff_eq] at hsat ⊢; exact hsat
        · by_cases hq2 : twoCSPBlockPart c.2.1 = b₂
          · simp only [hp1, hq2, ↓reduceIte, beq_iff_eq, hne_ba] at hsat ⊢; exact hsat
          · simp [hp1, hq1, hq2]
      · by_cases hp2 : twoCSPBlockPart c.1 = b₂
        · by_cases hq1 : twoCSPBlockPart c.2.1 = b₁
          · simp only [hp2, hq1, ↓reduceIte, beq_iff_eq, hne_ba] at hsat ⊢; exact hsat
          · by_cases hq2 : twoCSPBlockPart c.2.1 = b₂
            · simp only [hp2, hq2, ↓reduceIte, beq_iff_eq, hne_ba] at hsat ⊢; exact hsat
            · simp [hp2, hq1, hq2]
        · simp [hp1, hp2]
    exact ⟨packTwoCSPNode m 0 (a 0), packTwoCSPNode m 1 (a 1), packTwoCSPNode m 2 (a 2),
      hadj 0 1 (by decide), hadj 1 2 (by decide), hadj 0 2 (by decide)⟩
  · rintro ⟨u, v, w, huv, hvw, huw⟩
    dsimp only [twoCSPTripartiteGraph] at huv hvw huw
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at huv hvw huw
    rcases huv with ⟨hbuv, hcuv⟩
    rcases hvw with ⟨hbvw, hcvw⟩
    rcases huw with ⟨hbuw, hcuw⟩
    let bu : Fin 3 := ⟨u.val / 2 ^ m, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq u.isLt (Nat.mul_comm 3 _))⟩
    let bv : Fin 3 := ⟨v.val / 2 ^ m, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq v.isLt (Nat.mul_comm 3 _))⟩
    let bw : Fin 3 := ⟨w.val / 2 ^ m, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq w.isLt (Nat.mul_comm 3 _))⟩
    change bu ≠ bv at hbuv
    change bv ≠ bw at hbvw
    change bu ≠ bw at hbuw
    let xu : Fin (2 ^ m) := ⟨u.val % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩
    let xv : Fin (2 ^ m) := ⟨v.val % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩
    let xw : Fin (2 ^ m) := ⟨w.val % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩
    have hall3 : ∀ b : Fin 3, b = bu ∨ b = bv ∨ b = bw := by
      intro b
      by_contra hnone
      simp only [not_or] at hnone
      let S : Finset (Fin 3) := {b, bu, bv, bw}
      have hb_not : b ∉ ({bu, bv, bw} : Finset (Fin 3)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact hnone
      have hbu_not : bu ∉ ({bv, bw} : Finset (Fin 3)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hbuv, hbuw⟩
      have hbv_not : bv ∉ ({bw} : Finset (Fin 3)) := by
        simp only [Finset.mem_singleton]
        exact hbvw
      have hcard4 : S.card = 4 := by
        dsimp only [S]
        rw [Finset.card_insert_of_notMem hb_not, Finset.card_insert_of_notMem hbu_not,
          Finset.card_insert_of_notMem hbv_not, Finset.card_singleton]
      have hle3 : S.card ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_le_univ S
      rw [Finset.card_univ, Fintype.card_fin] at hle3
      omega
    let α : Fin (3 * m) → Bool := fun i =>
      if twoCSPBlockPart i = bu then decodeBoolVec m xu (twoCSPBlockOffset hm i)
      else if twoCSPBlockPart i = bv then decodeBoolVec m xv (twoCSPBlockOffset hm i)
      else decodeBoolVec m xw (twoCSPBlockOffset hm i)
    refine ⟨α, fun c hc => ?_⟩
    have hc1 := hcuv c hc
    have hc2 := hcvw c hc
    have hc3 := hcuw c hc
    have hlookup_pair : ∀ (a b : Fin 3) (xa xb : Fin (2 ^ m)),
        (a = bu ∧ xa = xu ∨ a = bv ∧ xa = xv ∨ a = bw ∧ xa = xw) →
        (b = bu ∧ xb = xu ∨ b = bv ∧ xb = xv ∨ b = bw ∧ xb = xw) →
        a ≠ b →
        (∀ idx : Fin (3 * m),
          (twoCSPBlockPart idx = a ∨ twoCSPBlockPart idx = b) →
          (if twoCSPBlockPart idx == a then some (decodeBoolVec m xa (twoCSPBlockOffset hm idx))
           else if twoCSPBlockPart idx == b then some (decodeBoolVec m xb (twoCSPBlockOffset hm idx))
           else none) = some (α idx)) := by
      intro a b xa xb ha hb hab idx hidx
      rcases hidx with hia | hib
      · simp only [hia, beq_self_eq_true, ↓reduceIte]
        congr 1
        dsimp only [α]
        rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp [hia]
        · have hne_bu : bv ≠ bu := hbuv.symm
          simp [hia, hne_bu]
        · have hne_bu : bw ≠ bu := hbuw.symm
          have hne_bv : bw ≠ bv := hbvw.symm
          simp [hia, hne_bu, hne_bv]
      · simp only [hib, beq_iff_eq, hab.symm, ↓reduceIte]
        congr 1
        dsimp only [α]
        rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp [hib]
        · have hne_bu : bv ≠ bu := hbuv.symm
          simp [hib, hne_bu]
        · have hne_bu : bw ≠ bu := hbuw.symm
          have hne_bv : bw ≠ bv := hbvw.symm
          simp [hib, hne_bu, hne_bv]
    rcases hall3 (twoCSPBlockPart c.1) with h1 | h1 | h1 <;>
      rcases hall3 (twoCSPBlockPart c.2.1) with h2 | h2 | h2
    · rw [hlookup_pair bu bv xu xv (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inl ⟨rfl, rfl⟩)) hbuv c.1
        (Or.inl h1),
        hlookup_pair bu bv xu xv (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inl ⟨rfl, rfl⟩)) hbuv c.2.1
        (Or.inl h2)] at hc1
      exact hc1
    · rw [hlookup_pair bu bv xu xv (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inl ⟨rfl, rfl⟩)) hbuv c.1
        (Or.inl h1),
        hlookup_pair bu bv xu xv (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inl ⟨rfl, rfl⟩)) hbuv c.2.1
        (Or.inr h2)] at hc1
      exact hc1
    · rw [hlookup_pair bu bw xu xw (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inr ⟨rfl, rfl⟩)) hbuw c.1
        (Or.inl h1),
        hlookup_pair bu bw xu xw (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inr ⟨rfl, rfl⟩)) hbuw c.2.1
        (Or.inr h2)] at hc3
      exact hc3
    · rw [hlookup_pair bu bv xu xv (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inl ⟨rfl, rfl⟩)) hbuv c.1
        (Or.inr h1),
        hlookup_pair bu bv xu xv (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inl ⟨rfl, rfl⟩)) hbuv c.2.1
        (Or.inl h2)] at hc1
      exact hc1
    · rw [hlookup_pair bu bv xu xv (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inl ⟨rfl, rfl⟩)) hbuv c.1
        (Or.inr h1),
        hlookup_pair bu bv xu xv (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inl ⟨rfl, rfl⟩)) hbuv c.2.1
        (Or.inr h2)] at hc1
      exact hc1
    · rw [hlookup_pair bv bw xv xw (Or.inr (Or.inl ⟨rfl, rfl⟩)) (Or.inr (Or.inr ⟨rfl, rfl⟩)) hbvw c.1
        (Or.inl h1),
        hlookup_pair bv bw xv xw (Or.inr (Or.inl ⟨rfl, rfl⟩)) (Or.inr (Or.inr ⟨rfl, rfl⟩)) hbvw c.2.1
        (Or.inr h2)] at hc2
      exact hc2
    · rw [hlookup_pair bu bw xu xw (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inr ⟨rfl, rfl⟩)) hbuw c.1
        (Or.inr h1),
        hlookup_pair bu bw xu xw (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inr ⟨rfl, rfl⟩)) hbuw c.2.1
        (Or.inl h2)] at hc3
      exact hc3
    · rw [hlookup_pair bv bw xv xw (Or.inr (Or.inl ⟨rfl, rfl⟩)) (Or.inr (Or.inr ⟨rfl, rfl⟩)) hbvw c.1
        (Or.inr h1),
        hlookup_pair bv bw xv xw (Or.inr (Or.inl ⟨rfl, rfl⟩)) (Or.inr (Or.inr ⟨rfl, rfl⟩)) hbvw c.2.1
        (Or.inl h2)] at hc2
      exact hc2
    · rw [hlookup_pair bv bw xv xw (Or.inr (Or.inl ⟨rfl, rfl⟩)) (Or.inr (Or.inr ⟨rfl, rfl⟩)) hbvw c.1
        (Or.inr h1),
        hlookup_pair bv bw xv xw (Or.inr (Or.inl ⟨rfl, rfl⟩)) (Or.inr (Or.inr ⟨rfl, rfl⟩)) hbvw c.2.1
        (Or.inr h2)] at hc2
      exact hc2

/-! ## Section 3: `k`-Uniform `ℓ`-Hyperclique (`LVW '18`, `k ≥ 3` Mandatory Guard) -/

/-- A `k`-uniform hypergraph on `n` vertices (`Fin n`), represented by a permutation-invariant,
irreflexive Boolean hyperedge predicate on `Fin k → Fin n`. -/
structure UniformHypergraph (n k : ℕ) where
  -- Membership predicate for ordered `k`-tuples of vertices.
  edge : (Fin k → Fin n) → Bool
  -- Any tuple with repeated vertices is not a hyperedge.
  irrefl : ∀ f : Fin k → Fin n, (∃ i j : Fin k, i ≠ j ∧ f i = f j) → edge f = false
  -- Hyperedges are symmetric under all permutations of their `k` coordinates.
  symm : ∀ (σ : Equiv.Perm (Fin k)) (f : Fin k → Fin n), edge (f ∘ σ) = edge f

/-- `HasHyperclique H ℓ` holds when there exists an `ℓ`-element vertex subset `S` every
injective `k`-tuple of which forms a hyperedge of `H`. -/
def HasHyperclique {n k : ℕ} (H : UniformHypergraph n k) (ℓ : ℕ) : Prop :=
  ∃ g : Fin ℓ → Fin n, Function.Injective g ∧
    ∀ ι : Fin k → Fin ℓ, Function.Injective ι → H.edge (g ∘ ι) = true

instance instDecidableHasHyperclique {n k : ℕ} (H : UniformHypergraph n k) (ℓ : ℕ) :
    Decidable (HasHyperclique H ℓ) := by
  unfold HasHyperclique Function.Injective
  infer_instance

/-- Convert a `2`-uniform hypergraph into a `SimpleGraphSpec n`. -/
def hypergraphToSimpleGraph {n : ℕ} (H : UniformHypergraph n 2) : SimpleGraphSpec n where
  adj u v := H.edge ![u, v]
  symm u v := by
    have hs := H.symm (Equiv.swap 0 1) ![u, v]
    have hfun : (![u, v] ∘ (Equiv.swap (0 : Fin 2) 1)) = ![v, u] := by
      funext i
      fin_cases i <;> simp
    rw [hfun] at hs
    exact hs.symm
  irrefl u := H.irrefl ![u, u] ⟨0, 1, by decide, rfl⟩

/-- Convert a `SimpleGraphSpec n` into a `2`-uniform hypergraph. -/
def simpleGraphToUniformHypergraph {n : ℕ} (G : SimpleGraphSpec n) : UniformHypergraph n 2 where
  edge f := G.adj (f 0) (f 1)
  irrefl f := by
    rintro ⟨i, j, hij, heq⟩
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · have h01 : f 0 = f 1 := heq
      rw [h01, G.irrefl]
    · have h10 : f 1 = f 0 := heq
      rw [h10, G.irrefl]
    · exact absurd rfl hij
  symm σ f := by
    by_cases h0 : σ 0 = 0
    · have h1 : σ 1 = 1 := by
        have hlt : (σ 1).val < 2 := (σ 1).isLt
        have hne : (σ 1).val ≠ 0 := fun h => by
          have := σ.injective ((Fin.ext h).trans h0.symm)
          exact absurd this (by decide)
        exact Fin.ext (by omega)
      simp only [Function.comp_apply, h0, h1]
    · have h01 : σ 0 = 1 := by
        have hlt : (σ 0).val < 2 := (σ 0).isLt
        have hne : (σ 0).val ≠ 0 := fun h => h0 (Fin.ext h)
        exact Fin.ext (by omega)
      have h10 : σ 1 = 0 := by
        have hlt : (σ 1).val < 2 := (σ 1).isLt
        have hne : (σ 1).val ≠ 1 := fun h => by
          have := σ.injective ((Fin.ext h).trans h01.symm)
          exact absurd this (by decide)
        exact Fin.ext (by omega)
      simp only [Function.comp_apply, h01, h10, G.symm]

/-- **`k = 2` Collapse (`two_uniform_hyperclique_iff_hasClique`):**
At `k = 2`, `ℓ`-Hyperclique coincides identically with `ℓ`-Clique on `hypergraphToSimpleGraph H`,
so Nešetřil–Poljak / Eisenbrand–Grandoni matrix multiplication solves `(2, ℓ)`-Hyperclique in
`O(n^{ω ℓ / 3})` time (`ω < 3`), refuting any `n^{ℓ - o(1)}` lower bound when `k = 2`. -/
theorem two_uniform_hyperclique_iff_hasClique {n ℓ : ℕ} (H : UniformHypergraph n 2) :
    HasHyperclique H ℓ ↔ HasClique (hypergraphToSimpleGraph H) ℓ := by
  rw [hasClique_iff_exists_hom_completeGraph]
  constructor
  · rintro ⟨g, _, hg⟩
    refine ⟨g, fun u v huv => ?_⟩
    have hne : u ≠ v := by simp [completeGraph] at huv; exact huv
    have hι : Function.Injective (![u, v] : Fin 2 → Fin ℓ) := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exact absurd hij hne
      · exact absurd hij.symm hne
      · rfl
    have hfun : (g ∘ ![u, v]) = ![g u, g v] := by
      funext i; fin_cases i <;> rfl
    have hadj := hg ![u, v] hι
    rw [hfun] at hadj
    exact hadj
  · rintro ⟨g, hg⟩
    refine ⟨g, isHom_completeGraph_injective hg, fun ι hι => ?_⟩
    have hne : ι 0 ≠ ι 1 := fun h => absurd (hι h) (by decide)
    have hadj := hg (ι 0) (ι 1) (by simp [completeGraph, hne])
    dsimp only [hypergraphToSimpleGraph] at hadj
    have hfun : (g ∘ ι) = ![g (ι 0), g (ι 1)] := by
      funext i
      fin_cases i <;> rfl
    rw [hfun]
    exact hadj

/-- The `2`-shadow graph of a `k`-uniform hypergraph (`2 ≤ k`): `(u, v)` is an edge iff `u ≠ v`
and some `k`-hyperedge of `H` contains both `u` and `v`. -/
def hypergraphTwoShadow {n k : ℕ} (H : UniformHypergraph n k) : SimpleGraphSpec n where
  adj u v := decide (u ≠ v) &&
    decide (∃ f : Fin k → Fin n, H.edge f = true ∧ (∃ i, f i = u) ∧ (∃ j, f j = v))
  symm u v := by
    have hne : decide (u ≠ v) = decide (v ≠ u) :=
      Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using ne_comm)
    rw [hne]
    congr 1
    exact Bool.eq_iff_iff.mpr (by
      simp only [decide_eq_true_eq]
      exact ⟨fun ⟨f, hf, hi, hj⟩ => ⟨f, hf, hj, hi⟩,
        fun ⟨f, hf, hj, hi⟩ => ⟨f, hf, hi, hj⟩⟩)
  irrefl u := by simp

/-- Complete `4`-vertex `3`-uniform hypergraph `K₄^{(3)}`: every injective triple is an edge. -/
def complete3Hyper4 : UniformHypergraph 4 3 where
  edge f := decide (Function.Injective f)
  irrefl f := by
    rintro ⟨i, j, hij, heq⟩
    simp only [decide_eq_false_iff_not]
    exact fun h => hij (h heq)
  symm σ f := Bool.eq_iff_iff.mpr (by
    simp only [decide_eq_true_eq]
    exact ⟨fun h a b hab => σ.symm.injective (h (by simpa using hab)),
      fun h a b hab => σ.injective (h hab)⟩)

/-- `4`-vertex `3`-uniform hypergraph missing the single triple `{1, 2, 3}` (so `0` belongs to
every hyperedge, every pair co-occurs in a hyperedge, yet no `4`-hyperclique exists). -/
def punctured3Hyper4 : UniformHypergraph 4 3 where
  edge f := decide (Function.Injective f) && decide (∃ i : Fin 3, f i = 0)
  irrefl f := by
    rintro ⟨i, j, hij, heq⟩
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
    left
    exact fun h => hij (h heq)
  symm σ f := by
    have h1 : decide (Function.Injective (f ∘ σ)) = decide (Function.Injective f) :=
      complete3Hyper4.symm σ f
    have h2 : decide (∃ i : Fin 3, (f ∘ σ) i = 0) = decide (∃ i : Fin 3, f i = 0) :=
      Bool.eq_iff_iff.mpr (by
        simp only [decide_eq_true_eq]
        exact ⟨fun ⟨i, hi⟩ => ⟨σ i, hi⟩, fun ⟨i, hi⟩ => ⟨σ.symm i, by simpa using hi⟩⟩)
    rw [h1, h2]

/-- **Mandatory `k ≥ 3` vs. `k = 2` Shadow Separation Witness (`three_uniform_shadow_separation_witness`):**
`complete3Hyper4` (`K₄^{(3)}`) and `punctured3Hyper4` (`K₄^{(3)} \ {1, 2, 3}`) have **identical**
`2`-uniform shadow graphs (`K₄`: every pair of distinct vertices lies in at least one `3`-hyperedge),
yet `HasHyperclique complete3Hyper4 4` holds while `¬ HasHyperclique punctured3Hyper4 4`. -/
theorem three_uniform_shadow_separation_witness :
    (∀ u v : Fin 4,
      (hypergraphTwoShadow complete3Hyper4).adj u v =
        (hypergraphTwoShadow punctured3Hyper4).adj u v) ∧
    (∀ u v : Fin 4, u ≠ v → (hypergraphTwoShadow punctured3Hyper4).adj u v = true) ∧
    HasHyperclique complete3Hyper4 4 ∧
    ¬ HasHyperclique punctured3Hyper4 4 := by
  have h1 : ∀ u v : Fin 4,
      (hypergraphTwoShadow complete3Hyper4).adj u v =
        (hypergraphTwoShadow punctured3Hyper4).adj u v := by
    intro u v
    by_cases huv : u = v
    · subst huv; simp [hypergraphTwoShadow]
    · have hmem : ∀ x y : Fin 4, x ≠ y →
          ∃ f : Fin 3 → Fin 4, Function.Injective f ∧ (∃ i, f i = 0) ∧
            (∃ i, f i = x) ∧ (∃ j, f j = y) := by
        intro x y hxy
        fin_cases x <;> fin_cases y
        all_goals first
          | exact absurd rfl hxy
          | exact ⟨![0, 1, 2], by decide, ⟨0, rfl⟩, by decide, by decide⟩
          | exact ⟨![0, 1, 3], by decide, ⟨0, rfl⟩, by decide, by decide⟩
          | exact ⟨![0, 2, 3], by decide, ⟨0, rfl⟩, by decide, by decide⟩
      obtain ⟨f, hf, h0, hx, hy⟩ := hmem u v huv
      have hc : (hypergraphTwoShadow complete3Hyper4).adj u v = true := by
        dsimp only [hypergraphTwoShadow]
        simp only [huv, ne_eq, not_false_eq_true, decide_true, Bool.true_and, decide_eq_true_eq]
        exact ⟨f, decide_eq_true hf, hx, hy⟩
      have hp : (hypergraphTwoShadow punctured3Hyper4).adj u v = true := by
        dsimp only [hypergraphTwoShadow]
        simp only [huv, ne_eq, not_false_eq_true, decide_true, Bool.true_and, decide_eq_true_eq]
        exact ⟨f, by simp [punctured3Hyper4, hf, h0], hx, hy⟩
      rw [hc, hp]
  have h2 : ∀ u v : Fin 4, u ≠ v → (hypergraphTwoShadow punctured3Hyper4).adj u v = true := by
    intro u v huv
    rw [← h1 u v]
    have hex : ∃ f : Fin 3 → Fin 4, Function.Injective f ∧ (∃ i, f i = u) ∧ (∃ j, f j = v) := by
      fin_cases u <;> fin_cases v
      all_goals
        try exact absurd rfl huv
      · exact ⟨![0, 1, 2], by decide, by decide, by decide⟩
      · exact ⟨![0, 1, 2], by decide, by decide, by decide⟩
      · exact ⟨![0, 1, 3], by decide, by decide, by decide⟩
      · exact ⟨![0, 1, 2], by decide, by decide, by decide⟩
      · exact ⟨![0, 1, 2], by decide, by decide, by decide⟩
      · exact ⟨![0, 1, 3], by decide, by decide, by decide⟩
      · exact ⟨![0, 1, 2], by decide, by decide, by decide⟩
      · exact ⟨![0, 1, 2], by decide, by decide, by decide⟩
      · exact ⟨![0, 2, 3], by decide, by decide, by decide⟩
      · exact ⟨![0, 1, 3], by decide, by decide, by decide⟩
      · exact ⟨![0, 1, 3], by decide, by decide, by decide⟩
      · exact ⟨![0, 2, 3], by decide, by decide, by decide⟩
    dsimp only [hypergraphTwoShadow]
    simp only [huv, ne_eq, not_false_eq_true, decide_true, Bool.true_and, decide_eq_true_eq]
    obtain ⟨f, hf, hu, hv⟩ := hex
    exact ⟨f, decide_eq_true hf, hu, hv⟩
  have h3 : HasHyperclique complete3Hyper4 4 := by
    refine ⟨id, Function.injective_id, fun ι hι => ?_⟩
    simp [complete3Hyper4, hι]
  have h4 : ¬ HasHyperclique punctured3Hyper4 4 := by
    rintro ⟨g, hginj, hg⟩
    have hbij : Function.Bijective g := (Fintype.bijective_iff_injective_and_card g).mpr ⟨hginj, rfl⟩
    obtain ⟨i1, hi1⟩ := hbij.2 1
    obtain ⟨i2, hi2⟩ := hbij.2 2
    obtain ⟨i3, hi3⟩ := hbij.2 3
    let ι : Fin 3 → Fin 4 := ![i1, i2, i3]
    have hι : Function.Injective ι := by
      intro a b hab
      have hga : g (ι a) = g (ι b) := congrArg g hab
      fin_cases a <;> fin_cases b <;> dsimp [ι] at hga
      · rfl
      · rw [hi1, hi2] at hga; exact absurd hga (by decide)
      · rw [hi1, hi3] at hga; exact absurd hga (by decide)
      · rw [hi2, hi1] at hga; exact absurd hga (by decide)
      · rfl
      · rw [hi2, hi3] at hga; exact absurd hga (by decide)
      · rw [hi3, hi1] at hga; exact absurd hga (by decide)
      · rw [hi3, hi2] at hga; exact absurd hga (by decide)
      · rfl
    have hed := hg ι hι
    simp only [punctured3Hyper4, Bool.and_eq_true, decide_eq_true_eq, Function.comp_apply] at hed
    rcases hed.2 with ⟨j, hj⟩
    fin_cases j
    · change g i1 = 0 at hj; rw [hi1] at hj; exact absurd hj (by decide)
    · change g i2 = 0 at hj; rw [hi2] at hj; exact absurd hj (by decide)
    · change g i3 = 0 at hj; rw [hi3] at hj; exact absurd hj (by decide)
  exact ⟨h1, h2, h3, h4⟩

/-- Polynomial-degree time bound `HasPolyDegTime M A num den`: `A` is decided in `M` within time
`T x ^ den ≤ K * (A.param x + 1) ^ num` (`O(n^{num / den})`). -/
def HasPolyDegTime (M : TimeModel) (A : ParamProblem) (num den : ℕ) : Prop :=
  ∃ (T : A.Inst → ℕ) (K : ℕ),
    (∀ x, T x ^ den ≤ K * (A.param x + 1) ^ num) ∧ M.Decides A T

/-- Parameterized `(k, ℓ)`-Uniform Hyperclique problem (`3 ≤ k` guard enforced structurally). -/
def hypercliqueProblem (k ℓ : ℕ) (_hk : 3 ≤ k) : ParamProblem where
  Inst := Σ n : ℕ, UniformHypergraph n k
  param x := x.1
  size x := (x.1 + 1) ^ k
  Yes x := HasHyperclique x.2 ℓ

/-- **Lincoln–Vassilevska Williams–Williams (`SODA '18`) `(k, ℓ)`-Hyperclique Hypothesis
(`HypercliqueHypothesis`):**
Guarded strictly by **`3 ≤ k`** and **`k < ℓ`**: no algorithm decides `k`-uniform `ℓ`-Hyperclique
in `O(n^{ℓ - 1/b})` time (`HasPolyDegTime M (hypercliqueProblem k ℓ hk) (b * ℓ - 1) b`) for any
`b ≥ 1`. -/
def HypercliqueHypothesis (M : TimeModel) (k ℓ : ℕ) (hk : 3 ≤ k) (_hkl : k < ℓ) : Prop :=
  ∀ b : ℕ, 1 ≤ b → ¬ HasPolyDegTime M (hypercliqueProblem k ℓ hk) (b * ℓ - 1) b

private def removeVertexMap {n : ℕ} (v : Fin (n + 1)) (w : Fin n) : Fin (n + 1) :=
  if w.val < v.val then ⟨w.val, Nat.lt_succ_of_lt w.isLt⟩
  else ⟨w.val + 1, Nat.succ_lt_succ w.isLt⟩

private theorem removeVertexMap_injective {n : ℕ} (v : Fin (n + 1)) :
    Function.Injective (removeVertexMap v) := by
  intro a b hab
  apply Fin.ext
  dsimp only [removeVertexMap] at hab
  split_ifs at hab with ha hb <;> have := congrArg Fin.val hab <;> dsimp at this <;> omega

private theorem removeVertexMap_ne {n : ℕ} (v : Fin (n + 1)) (w : Fin n) :
    removeVertexMap v w ≠ v := by
  intro h
  dsimp only [removeVertexMap] at h
  split_ifs at h with hw <;> have := congrArg Fin.val h <;> dsimp at this <;> omega

private theorem removeVertexMap_surj {n : ℕ} (v : Fin (n + 1)) {u : Fin (n + 1)} (hu : u ≠ v) :
    ∃ w : Fin n, removeVertexMap v w = u := by
  have hne : u.val ≠ v.val := fun h => hu (Fin.ext h)
  by_cases hlt : u.val < v.val
  · refine ⟨⟨u.val, by omega⟩, ?_⟩
    apply Fin.ext; simp [removeVertexMap, hlt]
  · refine ⟨⟨u.val - 1, by omega⟩, ?_⟩
    apply Fin.ext
    have hgt : v.val < u.val := by omega
    have hnot : ¬ (u.val - 1 < v.val) := by omega
    simp only [removeVertexMap, hnot, ↓reduceIte]
    omega

/-- Link-restricted `k`-uniform hypergraph around vertex `v : Fin (n + 1)` on the remaining `n`
vertices: a `k`-tuple `f` is a link edge iff `f` is an edge of `H` AND replacing any single
coordinate of `f` by `v` also yields an edge of `H`. -/
def linkRestrictedHypergraph {n k : ℕ} (H : UniformHypergraph (n + 1) k)
    (v : Fin (n + 1)) : UniformHypergraph n k where
  edge f :=
    let f' := removeVertexMap v ∘ f
    H.edge f' && (List.finRange k).all fun j =>
      H.edge (fun i => if i = j then v else f' i)
  irrefl f := by
    rintro ⟨i, j, hij, heq⟩
    have h0 : H.edge (removeVertexMap v ∘ f) = false :=
      H.irrefl _ ⟨i, j, hij, congrArg (removeVertexMap v) heq⟩
    simp [h0]
  symm σ f := by
    have h1 : H.edge (removeVertexMap v ∘ (f ∘ σ)) = H.edge (removeVertexMap v ∘ f) :=
      H.symm σ (removeVertexMap v ∘ f)
    have h2 : ((List.finRange k).all fun j =>
        H.edge (fun i => if i = j then v else removeVertexMap v (f (σ i)))) =
        ((List.finRange k).all fun j =>
        H.edge (fun i => if i = j then v else removeVertexMap v (f i))) := by
      rw [Bool.eq_iff_iff]
      simp only [List.all_eq_true, List.mem_finRange, true_implies]
      constructor
      · intro h j
        have hs := H.symm σ.symm (fun i => if i = σ.symm j then v else removeVertexMap v (f (σ i)))
        have hfun : (fun i => if i = σ.symm j then v else removeVertexMap v (f (σ i))) ∘ σ.symm =
            (fun i => if i = j then v else removeVertexMap v (f i)) := by
          funext i
          simp only [Function.comp_apply, Equiv.apply_symm_apply]
          by_cases hij : i = j
          · simp [hij]
          · simp [hij]
        rw [hfun] at hs
        rw [hs]
        exact h (σ.symm j)
      · intro h j
        have hs := H.symm σ (fun i => if i = σ j then v else removeVertexMap v (f i))
        have hfun : (fun i => if i = σ j then v else removeVertexMap v (f i)) ∘ σ =
            (fun i => if i = j then v else removeVertexMap v (f (σ i))) := by
          funext i
          simp only [Function.comp_apply]
          by_cases hij : i = j
          · simp [hij]
          · have hsi : σ i ≠ σ j := fun heq => hij (σ.injective heq)
            simp [hij, hsi]
        rw [hfun] at hs
        rw [hs]
        exact h (σ j)
    dsimp only
    rw [h1]
    exact congrArg (H.edge (removeVertexMap v ∘ f) && ·) h2

/-- **LVW '18 Link-Intersection Self-Reduction (`hasHyperclique_succ_iff_exists_link`):**
For every `3 ≤ k ≤ ℓ` and `H : UniformHypergraph (n + 1) k`, `H` has an `(ℓ + 1)`-hyperclique
if and only if there exists a vertex `v` such that `linkRestrictedHypergraph H v` has an
`ℓ`-hyperclique. -/
theorem hasHyperclique_succ_iff_exists_link {n k ℓ : ℕ} (_hk : 3 ≤ k) (hkl : k ≤ ℓ)
    (H : UniformHypergraph (n + 1) k) :
    HasHyperclique H (ℓ + 1) ↔ ∃ v : Fin (n + 1), HasHyperclique (linkRestrictedHypergraph H v) ℓ := by
  constructor
  · rintro ⟨g, hginj, hg⟩
    let v := g ⟨ℓ, Nat.lt_succ_self ℓ⟩
    choose w hw using fun i : Fin ℓ => removeVertexMap_surj v (u := g i.castSucc) (fun h => by
      have := congrArg Fin.val (hginj h)
      simp only [Fin.val_castSucc] at this
      have := i.isLt
      omega)
    refine ⟨v, w, ?_, fun ι hι => ?_⟩
    · intro a b hab
      have hga : g a.castSucc = g b.castSucc := by
        rw [← hw a, ← hw b, hab]
      exact Fin.ext (by have := congrArg Fin.val (hginj hga); simpa using this)
    · have hcomp : removeVertexMap v ∘ (w ∘ ι) = g ∘ (Fin.castSucc ∘ ι) := by
        funext i; exact hw (ι i)
      dsimp only [linkRestrictedHypergraph]
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies]
      refine ⟨?_, fun j => ?_⟩
      · rw [hcomp]
        exact hg (Fin.castSucc ∘ ι) (fun a b hab => hι (Fin.ext (by
          have := congrArg Fin.val hab; simpa using this)))
      · let ι' : Fin k → Fin (ℓ + 1) := fun i =>
          if i = j then ⟨ℓ, Nat.lt_succ_self ℓ⟩ else (ι i).castSucc
        have hι' : Function.Injective ι' := by
          intro a b hab
          dsimp only [ι'] at hab
          split_ifs at hab with ha hb
          · exact ha.trans hb.symm
          · exact absurd (congrArg Fin.val hab) (by simp; omega)
          · exact absurd (congrArg Fin.val hab) (by simp; omega)
          · exact hι (Fin.ext (by have := congrArg Fin.val hab; simpa using this))
        have hfun : (fun i => if i = j then v else (removeVertexMap v ∘ (w ∘ ι)) i) = g ∘ ι' := by
          funext i
          dsimp only [ι', Function.comp_apply]
          split_ifs with hij
          · rfl
          · exact hw (ι i)
        rw [hfun]
        exact hg ι' hι'
  · rintro ⟨v, w, hwinj, hw⟩
    let g : Fin (ℓ + 1) → Fin (n + 1) :=
      Fin.lastCases v (fun i => removeVertexMap v (w i))
    have hginj : Function.Injective g := by
      intro a b hab
      revert hab
      refine Fin.lastCases ?_ (fun a' => ?_) a <;> refine Fin.lastCases ?_ (fun b' => ?_) b
      · intro _; rfl
      · intro hab'
        simp only [g, Fin.lastCases_last, Fin.lastCases_castSucc] at hab'
        exact absurd hab'.symm (removeVertexMap_ne v (w b'))
      · intro hab'
        simp only [g, Fin.lastCases_last, Fin.lastCases_castSucc] at hab'
        exact absurd hab' (removeVertexMap_ne v (w a'))
      · intro hab'
        simp only [g, Fin.lastCases_castSucc] at hab'
        exact congrArg Fin.castSucc (hwinj (removeVertexMap_injective v hab'))
    refine ⟨g, hginj, fun ι hι => ?_⟩
    by_cases hv : ∃ j : Fin k, ι j = Fin.last ℓ
    · obtain ⟨j, hj⟩ := hv
      have hcard_range : (Finset.univ.image (fun i : Fin k => ι i)).card = k := by
        rw [Finset.card_image_of_injective _ hι, Finset.card_univ, Fintype.card_fin]
      have hlt : k ≤ ℓ := hkl
      have hex_avail : ∃ t : Fin ℓ, t.castSucc ∉ Finset.univ.image (fun i : Fin k => ι i) := by
        by_contra hall
        push Not at hall
        have hsub : Finset.univ.map Fin.castSuccEmb ⊆ Finset.univ.image (fun i : Fin k => ι i) := by
          intro x hx
          rw [Finset.mem_map] at hx
          rcases hx with ⟨t, _, rfl⟩
          exact hall t
        have hc := Finset.card_le_card hsub
        rw [Finset.card_map, Finset.card_univ, Fintype.card_fin, hcard_range] at hc
        have hmem_last : Fin.last ℓ ∈ Finset.univ.image (fun i : Fin k => ι i) :=
          Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩
        have hnot_last : Fin.last ℓ ∉ Finset.univ.map Fin.castSuccEmb := by
          intro h
          rw [Finset.mem_map] at h
          rcases h with ⟨t, _, ht⟩
          exact absurd (congrArg Fin.val ht) (by simp; omega)
        have hssub : Finset.univ.map Fin.castSuccEmb ⊂ Finset.univ.image (fun i : Fin k => ι i) :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hnot_last (heq ▸ hmem_last)⟩
        have hlt_card := Finset.card_lt_card hssub
        rw [Finset.card_map, Finset.card_univ, Fintype.card_fin, hcard_range] at hlt_card
        omega
      obtain ⟨t, ht⟩ := hex_avail
      let ι₀ : Fin k → Fin ℓ := fun i =>
        if h : i = j then t else ⟨(ι i).val, by
          by_contra hge
          have hlast : ι i = Fin.last ℓ := Fin.ext (by have := (ι i).isLt; simp; omega)
          exact h (hι (hlast.trans hj.symm))⟩
      have hι₀ : Function.Injective ι₀ := by
        intro a b hab
        dsimp only [ι₀] at hab
        split_ifs at hab with ha hb
        · exact ha.trans hb.symm
        · exfalso; apply ht
          refine Finset.mem_image.mpr ⟨b, Finset.mem_univ _, Fin.ext ?_⟩
          have := congrArg Fin.val hab; dsimp at this; exact this.symm
        · exfalso; apply ht
          refine Finset.mem_image.mpr ⟨a, Finset.mem_univ _, Fin.ext ?_⟩
          have := congrArg Fin.val hab; dsimp at this; exact this
        · exact hι (Fin.ext (by have := congrArg Fin.val hab; dsimp at this; exact this))
      have hlink := hw ι₀ hι₀
      dsimp only [linkRestrictedHypergraph] at hlink
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies] at hlink
      have hlj := hlink.2 j
      have hfun : (fun i => if i = j then v else (removeVertexMap v ∘ (w ∘ ι₀)) i) = g ∘ ι := by
        funext i
        by_cases hij : i = j
        · subst hij; simp [g, hj]
        · dsimp only [Function.comp_apply, g]
          have hne_last : ι i ≠ Fin.last ℓ := fun h => hij (hι (h.trans hj.symm))
          have hlt_l : (ι i).val < ℓ := by
            by_contra hge
            exact hne_last (Fin.ext (by have := (ι i).isLt; simp; omega))
          have heq_cast : (⟨(ι i).val, hlt_l⟩ : Fin ℓ).castSucc = ι i := Fin.ext rfl
          conv_rhs => rw [← heq_cast, Fin.lastCases_castSucc]
          simp only [ι₀, hij, ↓reduceDIte]
          rfl
      rw [hfun] at hlj
      exact hlj
    · push Not at hv
      let ι₀ : Fin k → Fin ℓ := fun i => ⟨(ι i).val, by
        by_contra hge
        exact hv i (Fin.ext (by have := (ι i).isLt; simp; omega))⟩
      have hι₀ : Function.Injective ι₀ := fun a b hab =>
        hι (Fin.ext (by have := congrArg Fin.val hab; dsimp [ι₀] at this; exact this))
      have hlink := hw ι₀ hι₀
      dsimp only [linkRestrictedHypergraph] at hlink
      simp only [Bool.and_eq_true] at hlink
      have hfun : (removeVertexMap v ∘ (w ∘ ι₀)) = g ∘ ι := by
        funext i
        have hlt_l : (ι i).val < ℓ := (ι₀ i).isLt
        have heq_cast : (ι₀ i).castSucc = ι i := Fin.ext rfl
        dsimp only [Function.comp_apply, g]
        conv_rhs => rw [← heq_cast, Fin.lastCases_castSucc]
      rw [hfun] at hlink
      exact hlink.1

/-- An `ℓ`-partite `k`-uniform hypergraph with `n` vertices per part (`Fin ℓ × Fin n`). -/
structure PartiteUniformHypergraph (n k ℓ : ℕ) where
  edge : (Fin k → Fin ℓ × Fin n) → Bool
  irrefl_part : ∀ f : Fin k → Fin ℓ × Fin n,
    (∃ i j : Fin k, i ≠ j ∧ (f i).1 = (f j).1) → edge f = false
  symm : ∀ (σ : Equiv.Perm (Fin k)) (f : Fin k → Fin ℓ × Fin n), edge (f ∘ σ) = edge f

/-- Transversal `ℓ`-hyperclique in a `PartiteUniformHypergraph n k ℓ`: one vertex `x p : Fin n`
chosen per part `p : Fin ℓ` such that every injective `k`-tuple of parts forms a hyperedge. -/
def HasPartiteHyperclique {n k ℓ : ℕ} (H : PartiteUniformHypergraph n k ℓ) : Prop :=
  ∃ x : Fin ℓ → Fin n, ∀ ι : Fin k → Fin ℓ, Function.Injective ι →
    H.edge (fun i => (ι i, x (ι i))) = true

/-- **Color-Coding / `ℓ`-Partite Hyperclique Equivalence (`hasHyperclique_iff_partite`):**
Any `UniformHypergraph n k` reduces directly to an `ℓ`-partite `k`-uniform hypergraph
`toPartiteHypergraph H ℓ` on `ℓ * n` vertices (`ℓ` parts of size `n`) preserving existence of
an `ℓ`-hyperclique identically. -/
def toPartiteHypergraph {n k : ℕ} (H : UniformHypergraph n k) (ℓ : ℕ) :
    PartiteUniformHypergraph n k ℓ where
  edge f := decide (Function.Injective (fun i => (f i).1)) && H.edge (fun i => (f i).2)
  irrefl_part f := by
    rintro ⟨i, j, hij, heq⟩
    have hninj : ¬ Function.Injective (fun idx => (f idx).1) := fun h => hij (h heq)
    simp [hninj]
  symm σ f := by
    have hinj : Function.Injective (fun i => (f (σ i)).1) ↔
        Function.Injective (fun i => (f i).1) := by
      constructor
      · intro h a b hab
        exact σ.symm.injective (h (by simpa using hab))
      · intro h a b hab
        exact σ.injective (h hab)
    have he := H.symm σ (fun i => (f i).2)
    have h1 : decide (Function.Injective fun i => (f (σ i)).1) =
        decide (Function.Injective fun i => (f i).1) :=
      Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using hinj)
    change (decide (Function.Injective fun i => (f (σ i)).1) &&
        H.edge (fun i => (f (σ i)).2)) =
      (decide (Function.Injective fun i => (f i).1) && H.edge (fun i => (f i).2))
    exact congrArg₂ (· && ·) h1 he

/-- Exact equivalence between `HasHyperclique H ℓ` and `HasPartiteHyperclique (toPartiteHypergraph H ℓ)`
for any `2 ≤ k ≤ ℓ`. -/
theorem hasHyperclique_iff_partite {n k ℓ : ℕ} (hk2 : 2 ≤ k) (hkl : k ≤ ℓ)
    (H : UniformHypergraph n k) :
    HasHyperclique H ℓ ↔ HasPartiteHyperclique (toPartiteHypergraph H ℓ) := by
  constructor
  · rintro ⟨g, _, hg⟩
    refine ⟨g, fun ι hι => ?_⟩
    simp only [toPartiteHypergraph, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hι, hg ι hι⟩
  · rintro ⟨x, hx⟩
    have hxinj : Function.Injective x := by
      intro a b hab
      by_contra hne
      have hex_inj : ∃ ι : Fin k → Fin ℓ, Function.Injective ι ∧ ι ⟨0, by omega⟩ = a ∧
          ι ⟨1, by omega⟩ = b := by
        have hrem_card : (Finset.univ \ ({a, b} : Finset (Fin ℓ))).card = ℓ - 2 := by
          rw [Finset.card_sdiff]
          simp [Finset.card_pair hne]
        let S := Finset.univ \ ({a, b} : Finset (Fin ℓ))
        have hle : k - 2 ≤ S.card := by rw [hrem_card]; omega
        obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hle
        have e : Fin (k - 2) ≃ T := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hTcard])).symm
        let ι : Fin k → Fin ℓ := fun i =>
          if h0 : i.val = 0 then a
          else if h1 : i.val = 1 then b
          else (e ⟨i.val - 2, by omega⟩).1
        refine ⟨ι, ?_, by simp [ι], by simp [ι]⟩
        intro i j hij
        dsimp only [ι] at hij
        split_ifs at hij with hi0 hj0 hj0b hi1 hj1 hj1b hi1b hj1c
        · exact Fin.ext (by omega)
        · exact absurd hij hne
        · exfalso
          have hm := hTS (e ⟨j.val - 2, by omega⟩).2
          rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hm
          exact hm.2 (Or.inl hij.symm)
        · exact absurd hij.symm hne
        · exact Fin.ext (by omega)
        · exfalso
          have hm := hTS (e ⟨j.val - 2, by omega⟩).2
          rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hm
          exact hm.2 (Or.inr hij.symm)
        · exfalso
          have hm := hTS (e ⟨i.val - 2, by omega⟩).2
          rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hm
          exact hm.2 (Or.inl hij)
        · exfalso
          have hm := hTS (e ⟨i.val - 2, by omega⟩).2
          rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hm
          exact hm.2 (Or.inr hij)
        · have he := e.injective (Subtype.ext hij)
          have hval := congrArg Fin.val he
          dsimp at hval
          exact Fin.ext (by omega)
      obtain ⟨ι, hι, h0, h1⟩ := hex_inj
      have hed := hx ι hι
      dsimp only [toPartiteHypergraph] at hed
      simp only [Bool.and_eq_true] at hed
      have hfalse := H.irrefl (fun i => x (ι i)) ⟨⟨0, by omega⟩, ⟨1, by omega⟩,
        by simp [Fin.ext_iff], by rw [h0, h1, hab]⟩
      rw [hed.2] at hfalse
      cases hfalse
    refine ⟨x, hxinj, fun ι hι => ?_⟩
    have hed := hx ι hι
    dsimp only [toPartiteHypergraph] at hed
    simp only [Bool.and_eq_true] at hed
    exact hed.2

/-- **Downward Monotonicity of the Hyperclique Hypothesis (`hyperclique_hypothesis_downward`):**
For `3 ≤ k < ℓ`, if `linkRestrictedHypergraph` reductions are computable in `M` with `O(n^{ℓ + 1 - ε})`
overhead, then any `O(n^{ℓ - ε})` algorithm for `(k, ℓ)`-Hyperclique yields an
`O(n^{ℓ + 1 - ε})` algorithm for `(k, ℓ + 1)`-Hyperclique. Equivalently,
`HypercliqueHypothesis M k (ℓ + 1)` implies `HypercliqueHypothesis M k ℓ` (assuming `M` implements
the `(n + 1)`-branch link-restriction map). -/
theorem hyperclique_hypothesis_downward (M : TimeModel) (k ℓ : ℕ) (hk : 3 ≤ k) (hkl : k < ℓ)
    (hRed : ∀ b : ℕ, 1 ≤ b →
      ∃ U : (hypercliqueProblem k (ℓ + 1) hk).Inst → ℕ, ∃ Ku : ℕ,
        (∀ x, U x ^ b ≤ Ku * (x.1 + 1) ^ (b * (ℓ + 1) - 1)) ∧
        M.Computes (fun x : (hypercliqueProblem k (ℓ + 1) hk).Inst =>
          match x with
          | ⟨0, _⟩ => []
          | ⟨m + 1, H⟩ => (List.finRange (m + 1)).map fun v =>
              (⟨m, linkRestrictedHypergraph H v⟩ : (hypercliqueProblem k ℓ hk).Inst)) U) :
    HypercliqueHypothesis M k (ℓ + 1) hk (by omega) →
    HypercliqueHypothesis M k ℓ hk hkl := by
  intro hHyp b hb ⟨T, K, hT, hDec⟩
  apply hHyp b hb
  obtain ⟨U, Ku, hU, hComp⟩ := hRed b hb
  let f : (hypercliqueProblem k (ℓ + 1) hk).Inst → List (hypercliqueProblem k ℓ hk).Inst :=
    fun x => match x with
      | ⟨0, _⟩ => []
      | ⟨m + 1, H⟩ => (List.finRange (m + 1)).map fun v =>
          (⟨m, linkRestrictedHypergraph H v⟩ : (hypercliqueProblem k ℓ hk).Inst)
  have hcorr : ∀ x : (hypercliqueProblem k (ℓ + 1) hk).Inst,
      (hypercliqueProblem k (ℓ + 1) hk).Yes x ↔ ∃ y ∈ f x, (hypercliqueProblem k ℓ hk).Yes y := by
    rintro ⟨n, H⟩
    cases n with
    | zero =>
        dsimp only [hypercliqueProblem, f]
        constructor
        · rintro ⟨g, _, _⟩
          exact (g ⟨0, by omega⟩).elim0
        · rintro ⟨_, hy, _⟩
          cases hy
    | succ m =>
        dsimp only [hypercliqueProblem, f]
        rw [hasHyperclique_succ_iff_exists_link hk (Nat.le_of_lt hkl) H]
        constructor
        · rintro ⟨v, hv⟩
          exact ⟨(⟨m, linkRestrictedHypergraph H v⟩ : (hypercliqueProblem k ℓ hk).Inst),
            List.mem_map.mpr ⟨v, List.mem_finRange _, rfl⟩, hv⟩
        · rintro ⟨y, hy, hyes⟩
          rcases List.mem_map.mp hy with ⟨v, _, rfl⟩
          exact ⟨v, hyes⟩
  have hDec' := M.oracle hComp hcorr hDec
  refine ⟨fun x => U x + ((f x).map T).sum,
    2 ^ b * (Ku + K), fun x => ?_, hDec'⟩
  have hadd := PNP.IPZSERFReductionsAndETHSETH.add_pow_le_two_pow (U x) ((f x).map T).sum b
  have hlen : (f x).length ≤ x.1 + 1 := by
    rcases x with ⟨n, H⟩
    cases n with
    | zero => simp [f]
    | succ m =>
        have hmap : (List.map (fun v : Fin (m + 1) =>
            (⟨m, linkRestrictedHypergraph H v⟩ : (hypercliqueProblem k ℓ hk).Inst))
            (List.finRange (m + 1))).length = m + 1 := by
          rw [List.length_map, List.length_finRange]
        exact hmap.le.trans (Nat.le_succ _)
  have hmem : ∀ z ∈ (f x).map T, z ^ b ≤ K * (x.1 + 1) ^ (b * ℓ - 1) := by
    intro z hz
    rw [List.mem_map] at hz
    rcases hz with ⟨y, hy, rfl⟩
    rcases x with ⟨n, H⟩
    cases n with
    | zero => simp [f] at hy
    | succ m =>
        dsimp only [f] at hy
        rcases List.mem_map.mp hy with ⟨v, _, rfl⟩
        exact (hT ⟨m, linkRestrictedHypergraph H v⟩).trans
          (Nat.mul_le_mul_left K (Nat.pow_le_pow_left (by simp [hypercliqueProblem]) _))
  have hsum_pow := PNP.IPZSERFReductionsAndETHSETH.list_sum_pow_le hb hmem
  rw [List.length_map] at hsum_pow
  have hlen_pow : (f x).length ^ b ≤ (x.1 + 1) ^ b := Nat.pow_le_pow_left hlen b
  have hbl : 1 ≤ b * ℓ := Nat.mul_pos hb (by omega)
  have hexp_eq : b + (b * ℓ - 1) = b * (ℓ + 1) - 1 := by
    calc b + (b * ℓ - 1) = b + b * ℓ - 1 := by omega
      _ = b * (ℓ + 1) - 1 := by ring_nf
  have hsum2 : ((f x).map T).sum ^ b ≤ K * (x.1 + 1) ^ (b * (ℓ + 1) - 1) := by
    calc ((f x).map T).sum ^ b
        ≤ (f x).length ^ b * (K * (x.1 + 1) ^ (b * ℓ - 1)) := hsum_pow
      _ ≤ (x.1 + 1) ^ b * (K * (x.1 + 1) ^ (b * ℓ - 1)) := Nat.mul_le_mul_right _ hlen_pow
      _ = K * ((x.1 + 1) ^ b * (x.1 + 1) ^ (b * ℓ - 1)) := by ring
      _ = K * (x.1 + 1) ^ (b + (b * ℓ - 1)) := by rw [← pow_add]
      _ = K * (x.1 + 1) ^ (b * (ℓ + 1) - 1) := by rw [hexp_eq]
  calc (U x + ((f x).map T).sum) ^ b
      ≤ 2 ^ b * (U x ^ b + ((f x).map T).sum ^ b) := hadd
    _ ≤ 2 ^ b * (Ku * (x.1 + 1) ^ (b * (ℓ + 1) - 1) + K * (x.1 + 1) ^ (b * (ℓ + 1) - 1)) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add (hU x) hsum2)
    _ = 2 ^ b * (Ku + K) * (x.1 + 1) ^ (b * (ℓ + 1) - 1) := by ring

/-! ## Section 4: `k`-Uniform `(k + 1)`-Hyperclique to Directed `(k + 1)`-Cycle (`LVW '18`) -/

/-- A directed graph on `N` vertices with Boolean adjacency matrix `adj : Fin N → Fin N → Bool`. -/
structure DirectedGraph (N : ℕ) where
  adj : Fin N → Fin N → Bool

/-- Existence of a directed cycle of exact length `L` (`1 ≤ L`) in a directed graph `G`:
a cyclic walk `w : Fin L → Fin N` with `G.adj (w i) (w ⟨(i.val + 1) % L, ...⟩) = true`. -/
def HasDirectedCycle {N : ℕ} (G : DirectedGraph N) (L : ℕ) (hL : 1 ≤ L) : Prop :=
  ∃ w : Fin L → Fin N, ∀ i : Fin L,
    G.adj (w i) (w ⟨(i.val + 1) % L, Nat.mod_lt _ hL⟩) = true

/-- Total number of directed edges of `G : DirectedGraph N`. -/
def DirectedGraph.edgeCount {N : ℕ} (G : DirectedGraph N) : ℕ :=
  ((Finset.univ : Finset (Fin N × Fin N)).filter fun p => G.adj p.1 p.2 = true).card

/-- **`LVW '18` Cyclic `(k - 1)`-Tuple Directed Graph (`hypercliqueCycleGraph`):**
Given a `(k + 1)`-partite `k`-uniform hypergraph `H` (`k ≥ 3`) with `n` vertices per part
(`0 < n`), constructs a `(k + 1)`-layered directed graph on `(k + 1) * n ^ (k - 1)` vertices
where layer `p : Fin (k + 1)` encodes `(k - 1)`-tuples from cyclic parts
`p, p + 1, ..., p + k - 2 (mod k + 1)`. Edges advance strictly from layer `p` to `(p + 1) mod (k + 1)`,
matching the `k - 2` overlapping coordinates and verifying the `k`-hyperedge across parts
`p, p + 1, ..., p + k - 1 (mod k + 1)`. -/
def hypercliqueCycleGraph {n k : ℕ} (hn : 0 < n) (hk : 3 ≤ k)
    (H : PartiteUniformHypergraph n k (k + 1)) :
    DirectedGraph ((k + 1) * n ^ (k - 1)) where
  adj u v :=
    let lu : ℕ := u.val / n ^ (k - 1)
    let lv : ℕ := v.val / n ^ (k - 1)
    let tu := decodeTuple hn (k - 1) ⟨u.val % n ^ (k - 1), Nat.mod_lt _ (pow_pos hn _)⟩
    let tv := decodeTuple hn (k - 1) ⟨v.val % n ^ (k - 1), Nat.mod_lt _ (pow_pos hn _)⟩
    decide (lv = (lu + 1) % (k + 1)) &&
      ((List.finRange (k - 2)).all fun j =>
        tu ⟨j.val + 1, by omega⟩ == tv ⟨j.val, by omega⟩) &&
      H.edge fun i : Fin k =>
        let part : Fin (k + 1) := ⟨(lu + i.val) % (k + 1), Nat.mod_lt _ (by omega)⟩
        let vert : Fin n :=
          if hi : i.val < k - 1 then tu ⟨i.val, hi⟩ else tv ⟨k - 2, by omega⟩
        (part, vert)

private def packCycleNode (n k : ℕ) (l : Fin (k + 1)) (t : Fin (k - 1) → Fin n) :
    Fin ((k + 1) * n ^ (k - 1)) :=
  let idx := encodeTuple t
  ⟨l.val * n ^ (k - 1) + idx.val, by
    have := l.isLt; have := idx.isLt
    calc l.val * n ^ (k - 1) + idx.val < l.val * n ^ (k - 1) + n ^ (k - 1) :=
          Nat.add_lt_add_left idx.isLt _
      _ = (l.val + 1) * n ^ (k - 1) := (Nat.succ_mul _ _).symm
      _ ≤ (k + 1) * n ^ (k - 1) := Nat.mul_le_mul_right _ l.isLt⟩

private theorem packCycleNode_div {n k : ℕ} (hn : 0 < n) (l : Fin (k + 1))
    (t : Fin (k - 1) → Fin n) :
    (packCycleNode n k l t).val / n ^ (k - 1) = l.val := by
  dsimp only [packCycleNode]
  rw [Nat.mul_comm, Nat.mul_add_div (pow_pos hn _), Nat.div_eq_of_lt (encodeTuple t).isLt,
    Nat.add_zero]

private theorem packCycleNode_mod {n k : ℕ} (_hn : 0 < n) (l : Fin (k + 1))
    (t : Fin (k - 1) → Fin n) :
    (packCycleNode n k l t).val % n ^ (k - 1) = (encodeTuple t).val := by
  dsimp only [packCycleNode]
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (encodeTuple t).isLt]

private theorem encodeTuple_decodeTuple_local {b : ℕ} (hb : 0 < b) :
    ∀ {r : ℕ} (x : Fin (b ^ r)), encodeTuple (decodeTuple hb r x) = x
  | 0, x => Fin.ext (by have := x.isLt; simp at this ⊢; omega)
  | r + 1, x => by
      apply Fin.ext
      dsimp only [encodeTuple]
      rw [Fin.sum_univ_succ]
      have hdiv_lt : x.val / b < b ^ r :=
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq x.isLt (by rw [pow_succ']))
      have ih := congrArg Fin.val (encodeTuple_decodeTuple_local hb (r := r) ⟨x.val / b, hdiv_lt⟩)
      dsimp only [encodeTuple] at ih
      have hshift : ∀ j : Fin r,
          (decodeTuple hb (r + 1) x j.succ).val * b ^ j.succ.val =
            b * ((decodeTuple hb r ⟨x.val / b, hdiv_lt⟩ j).val * b ^ j.val) := by
        intro j
        dsimp only [decodeTuple]
        rw [Fin.val_succ, pow_succ' b j.val, ← Nat.div_div_eq_div_mul]; ring
      have hsum : ∑ j : Fin r, (decodeTuple hb (r + 1) x j.succ).val * b ^ j.succ.val =
          b * (x.val / b) := by
        rw [← ih, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => hshift j
      rw [hsum]
      simp only [decodeTuple, Fin.val_zero, pow_zero, Nat.div_one, mul_one]
      have := Nat.div_add_mod x.val b; omega

/-- **Sparse Edge-Count Bound (`hypercliqueCycleGraph_edgeCount_le`):**
`hypercliqueCycleGraph hn hk H` has at most `(k + 1) * n ^ k` directed edges (for `k = 3`,
at most `4 * n ^ 3` edges on `4 * n ^ 2` vertices). -/
theorem hypercliqueCycleGraph_edgeCount_le {n k : ℕ} (hn : 0 < n) (hk : 3 ≤ k)
    (H : PartiteUniformHypergraph n k (k + 1)) :
    (hypercliqueCycleGraph hn hk H).edgeCount ≤ (k + 1) * n ^ k := by
  unfold DirectedGraph.edgeCount
  let φ : Fin ((k + 1) * n ^ (k - 1)) × Fin n →
      Fin ((k + 1) * n ^ (k - 1)) × Fin ((k + 1) * n ^ (k - 1)) := fun ⟨u, last⟩ =>
    let lu : ℕ := u.val / n ^ (k - 1)
    let tu := decodeTuple hn (k - 1) ⟨u.val % n ^ (k - 1), Nat.mod_lt _ (pow_pos hn _)⟩
    let lnext : Fin (k + 1) := ⟨(lu + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩
    let tnext : Fin (k - 1) → Fin n := fun j =>
      if hj : j.val < k - 2 then tu ⟨j.val + 1, by omega⟩ else last
    (u, packCycleNode n k lnext tnext)
  have hsub : ((Finset.univ : Finset (Fin ((k + 1) * n ^ (k - 1)) × Fin ((k + 1) * n ^ (k - 1)))).filter
      fun p => (hypercliqueCycleGraph hn hk H).adj p.1 p.2 = true) ⊆
      Finset.univ.image φ := by
    intro ⟨u, v⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    dsimp only [hypercliqueCycleGraph] at hp
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
      true_implies, beq_iff_eq] at hp
    rcases hp with ⟨⟨hlv, hoverlap⟩, _⟩
    let tv := decodeTuple hn (k - 1) ⟨v.val % n ^ (k - 1), Nat.mod_lt _ (pow_pos hn _)⟩
    refine Finset.mem_image.mpr ⟨(u, tv ⟨k - 2, by omega⟩), Finset.mem_univ _, ?_⟩
    ext
    · rfl
    · dsimp only [φ]
      let lnext' : Fin (k + 1) := ⟨(u.val / n ^ (k - 1) + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩
      let tnext' : Fin (k - 1) → Fin n := fun j =>
        if hj : j.val < k - 2 then decodeTuple hn (k - 1) ⟨u.val % n ^ (k - 1),
          Nat.mod_lt _ (pow_pos hn _)⟩ ⟨j.val + 1, by omega⟩ else tv ⟨k - 2, by omega⟩
      have hfun : tnext' = tv := by
        funext j
        by_cases hj : j.val < k - 2
        · simp only [tnext', hj, ↓reduceDIte]
          exact hoverlap ⟨j.val, hj⟩
        · simp only [tnext', hj, ↓reduceDIte]
          exact congrArg tv (Fin.ext (by have := j.isLt; dsimp only; omega))
      have hnode_val : (packCycleNode n k lnext' tnext').val = v.val := by
        change lnext'.val * n ^ (k - 1) + (encodeTuple tnext').val = v.val
        rw [hfun, encodeTuple_decodeTuple_local hn]
        dsimp only [lnext', tv]
        rw [← hlv, Nat.mul_comm]
        exact Nat.div_add_mod v.val (n ^ (k - 1))
      exact hnode_val
  have hpow_k : n ^ (k - 1) * n = n ^ k := by
    have hk1 : k = k - 1 + 1 := by omega
    conv_rhs => rw [hk1, pow_succ]
  calc ((Finset.univ : Finset (Fin ((k + 1) * n ^ (k - 1)) × Fin ((k + 1) * n ^ (k - 1)))).filter
        fun p => (hypercliqueCycleGraph hn hk H).adj p.1 p.2 = true).card
      ≤ (Finset.univ.image φ).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin ((k + 1) * n ^ (k - 1)) × Fin n)).card := Finset.card_image_le
    _ = ((k + 1) * n ^ (k - 1)) * n := by simp [Fintype.card_prod]
    _ = (k + 1) * (n ^ (k - 1) * n) := by ring
    _ = (k + 1) * n ^ k := by rw [hpow_k]

/-- **Cyclic Layer-Advancement Invariant (`hypercliqueCycleGraph_no_short_cycle`):**
Because every directed edge in `hypercliqueCycleGraph hn hk H` advances layer index by `+1 mod (k + 1)`,
every directed cycle of length `L ≥ 1` satisfies `(k + 1) ∣ L` (so `k + 1` is the minimum possible
cycle length, and `HasDirectedCycle G (k + 1)` coincides with existence of a shortest directed cycle
of length `k + 1`). -/
theorem hypercliqueCycleGraph_no_short_cycle {n k : ℕ} (hn : 0 < n) (hk : 3 ≤ k)
    (H : PartiteUniformHypergraph n k (k + 1)) (L : ℕ) (hL : 1 ≤ L)
    (hCyc : HasDirectedCycle (hypercliqueCycleGraph hn hk H) L hL) :
    (k + 1) ∣ L := by
  obtain ⟨w, hw⟩ := hCyc
  let lay : ℕ → ℕ := fun t => (w ⟨t % L, Nat.mod_lt _ hL⟩).val / n ^ (k - 1)
  have hlt_layer : ∀ t, lay t < k + 1 := fun t =>
    Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (w _).isLt (Nat.mul_comm (k + 1) _))
  have hstep : ∀ t : ℕ, lay (t + 1) = (lay t + 1) % (k + 1) := by
    intro t
    have hadj := hw ⟨t % L, Nat.mod_lt _ hL⟩
    dsimp only [hypercliqueCycleGraph] at hadj
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hadj
    have heq_idx : (⟨(t % L + 1) % L, Nat.mod_lt _ hL⟩ : Fin L) =
        ⟨(t + 1) % L, Nat.mod_lt _ hL⟩ := by
      apply Fin.ext
      simp [Nat.add_mod]
    dsimp only [lay]
    rw [← heq_idx]
    exact hadj.1.1
  have hmod : ∀ t : ℕ, lay t = (lay 0 + t) % (k + 1) := by
    intro t
    induction t with
    | zero => exact (Nat.mod_eq_of_lt (hlt_layer 0)).symm
    | succ t ih =>
        rw [hstep t, ih]
        rw [Nat.add_mod ((lay 0 + t) % (k + 1)) 1 (k + 1), Nat.mod_mod, ← Nat.add_mod,
          Nat.add_assoc]
  have hL_eq : lay L = lay 0 := by
    dsimp only [lay]
    simp [Nat.mod_self, Nat.zero_mod]
  have hmodL := hmod L
  rw [hL_eq] at hmodL
  have hL_mod0 : L % (k + 1) = 0 := by
    have h2 : (lay 0 + L) % (k + 1) = (lay 0 + L % (k + 1)) % (k + 1) := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (hlt_layer 0)]
    rw [← hmodL] at h2
    by_contra hnz
    have hlt_r : 0 < L % (k + 1) := Nat.pos_of_ne_zero hnz
    have hlt_k : L % (k + 1) < k + 1 := Nat.mod_lt _ (by omega)
    have hlt0 : lay 0 < k + 1 := hlt_layer 0
    by_cases hsum : lay 0 + L % (k + 1) < k + 1
    · rw [Nat.mod_eq_of_lt hsum] at h2
      omega
    · have hsub_lt : lay 0 + L % (k + 1) - (k + 1) < k + 1 := by omega
      have hq : lay 0 + L % (k + 1) = (lay 0 + L % (k + 1) - (k + 1)) + (k + 1) := by omega
      have hmod_sub : (lay 0 + L % (k + 1)) % (k + 1) = lay 0 + L % (k + 1) - (k + 1) := by
        conv_lhs => rw [hq]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub_lt]
      rw [hmod_sub] at h2
      omega
  exact Nat.dvd_of_mod_eq_zero hL_mod0

private theorem cyclic_window_injective {k : ℕ} (s : ℕ) :
    Function.Injective (fun i : Fin k => (⟨(s + i.val) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1))) := by
  intro a b hab
  have hval := congrArg Fin.val hab
  dsimp at hval
  have ha := a.isLt
  have hb := b.isLt
  apply Fin.ext
  have hdiv : ∀ x < k, ((s + x) % (k + 1)) =
      if s % (k + 1) + x < k + 1 then s % (k + 1) + x else s % (k + 1) + x - (k + 1) := by
    intro x hx
    rw [Nat.add_mod]
    have hs : s % (k + 1) < k + 1 := Nat.mod_lt _ (by omega)
    rw [Nat.mod_eq_of_lt (by omega : x < k + 1)]
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · have hsub_lt : s % (k + 1) + x - (k + 1) < k + 1 := by omega
      have hq : s % (k + 1) + x = (s % (k + 1) + x - (k + 1)) + (k + 1) := by omega
      conv_lhs => rw [hq]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub_lt]
  rw [hdiv a.val ha, hdiv b.val hb] at hval
  split_ifs at hval <;> omega

private theorem subset_k_missing_part {k : ℕ} (ι : Fin k → Fin (k + 1))
    (_hι : Function.Injective ι) :
    ∃ s : Fin (k + 1), ∀ i : Fin k, ι i ≠ s := by
  by_contra hall
  push Not at hall
  have hsub : (Finset.univ : Finset (Fin (k + 1))) ⊆ Finset.univ.image ι := by
    intro s _
    obtain ⟨i, hi⟩ := hall s
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_univ, Fintype.card_fin] at hc
  have him : (Finset.univ.image ι).card ≤ k := by
    calc (Finset.univ.image ι).card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
      _ = k := by simp
  omega

/-- **`LVW '18` `(k, k + 1)`-Hyperclique ↔ Directed `(k + 1)`-Cycle Equivalence
(`hasPartiteHyperclique_iff_directedCycle`):**
For every `k ≥ 3` and `n ≥ 1`, a `(k + 1)`-partite `k`-uniform hypergraph `H` has a transversal
`(k + 1)`-hyperclique if and only if the sparse `((k + 1) * n ^ k)`-edge directed graph
`hypercliqueCycleGraph hn hk H` has a directed `(k + 1)`-cycle. -/
theorem hasPartiteHyperclique_iff_directedCycle {n k : ℕ} (hn : 0 < n) (hk : 3 ≤ k)
    (H : PartiteUniformHypergraph n k (k + 1)) :
    HasPartiteHyperclique H ↔
      HasDirectedCycle (hypercliqueCycleGraph hn hk H) (k + 1) (by omega) := by
  constructor
  · rintro ⟨x, hx⟩
    let w : Fin (k + 1) → Fin ((k + 1) * n ^ (k - 1)) := fun p =>
      packCycleNode n k p fun j : Fin (k - 1) =>
        x ⟨(p.val + j.val) % (k + 1), Nat.mod_lt _ (by omega)⟩
    refine ⟨w, fun p => ?_⟩
    dsimp only [hypercliqueCycleGraph, w]
    simp only [packCycleNode_div hn, packCycleNode_mod hn, decodeTuple_encodeTuple_local hn,
      Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange, true_implies,
      beq_iff_eq]
    refine ⟨⟨trivial, fun j => ?_⟩, ?_⟩
    · congr 1
      apply Fin.ext
      dsimp only
      rw [Nat.add_mod ((p.val + 1) % (k + 1)) j.val (k + 1), Nat.mod_mod, ← Nat.add_mod]
      congr 1; omega
    · let ι : Fin k → Fin (k + 1) := fun i =>
        ⟨(p.val + i.val) % (k + 1), Nat.mod_lt _ (by omega)⟩
      have hι : Function.Injective ι := cyclic_window_injective p.val
      have hed := hx ι hι
      have hfun : (fun i : Fin k =>
          ((⟨(p.val + i.val) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)),
            if hi : i.val < k - 1 then
              x ⟨(p.val + i.val) % (k + 1), Nat.mod_lt _ (by omega)⟩
            else
              x ⟨((p.val + 1) % (k + 1) + (k - 2)) % (k + 1), Nat.mod_lt _ (by omega)⟩)) =
          (fun i => (ι i, x (ι i))) := by
        funext i
        ext
        · rfl
        · by_cases hi : i.val < k - 1
          · simp [hi, ι]
          · have hik : i.val = k - 1 := by omega
            simp only [hi, ↓reduceDIte]
            have harg : (⟨((p.val + 1) % (k + 1) + (k - 2)) % (k + 1), Nat.mod_lt _ (by omega)⟩ :
                Fin (k + 1)) = ι i := by
              apply Fin.ext
              dsimp only [ι]
              rw [Nat.add_mod ((p.val + 1) % (k + 1)) (k - 2) (k + 1), Nat.mod_mod, ← Nat.add_mod,
                hik]
              congr 1; omega
            rw [harg]
      rw [hfun]
      exact hed
  · rintro ⟨w, hw⟩
    let lay0 : Fin (k + 1) → ℕ := fun i => (w i).val / n ^ (k - 1)
    have hlt_lay : ∀ i, lay0 i < k + 1 := fun i =>
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (w i).isLt (Nat.mul_comm (k + 1) _))
    have hstep : ∀ i : Fin (k + 1),
        lay0 ⟨(i.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ = (lay0 i + 1) % (k + 1) := by
      intro i
      have hadj := hw i
      dsimp only [hypercliqueCycleGraph] at hadj
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hadj
      exact hadj.1.1
    have hlay_formula : ∀ t : ℕ, ∀ ht : t < k + 1,
        lay0 ⟨t, ht⟩ = (lay0 0 + t) % (k + 1) := by
      intro t
      induction t with
      | zero => intro _; exact (Nat.mod_eq_of_lt (hlt_lay 0)).symm
      | succ t ih =>
          intro ht
          have ht0 : t < k + 1 := by omega
          have hst := hstep ⟨t, ht0⟩
          have heq_idx : (⟨(t + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) =
              ⟨t + 1, ht⟩ := Fin.ext (Nat.mod_eq_of_lt ht)
          rw [heq_idx] at hst
          rw [hst, ih ht0, Nat.add_mod ((lay0 0 + t) % (k + 1)) 1 (k + 1), Nat.mod_mod,
            ← Nat.add_mod, Nat.add_assoc]
    -- Find the unique cycle index `idxOf p` whose layer equals `p : Fin (k + 1)`
    let idxOf : Fin (k + 1) → Fin (k + 1) := fun p =>
      ⟨(p.val + (k + 1) - lay0 0 % (k + 1)) % (k + 1), Nat.mod_lt _ (by omega)⟩
    have hlay_idxOf : ∀ p : Fin (k + 1), lay0 (idxOf p) = p.val := by
      intro p
      rw [hlay_formula (idxOf p).val (idxOf p).isLt]
      dsimp only [idxOf]
      rw [Nat.add_mod (lay0 0) ((p.val + (k + 1) - lay0 0 % (k + 1)) % (k + 1)) (k + 1),
        Nat.mod_mod, ← Nat.add_mod, Nat.mod_eq_of_lt (hlt_lay 0)]
      have h0 : lay0 0 < k + 1 := hlt_lay 0
      have hp : p.val < k + 1 := p.isLt
      have heq : lay0 0 + (p.val + (k + 1) - lay0 0) = p.val + (k + 1) := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hp]
    have hnext_idxOf : ∀ p : Fin (k + 1),
        (⟨((idxOf p).val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) =
        idxOf ⟨(p.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ := by
      intro p
      apply Fin.ext
      dsimp only [idxOf]
      have h0 : lay0 0 < k + 1 := hlt_lay 0
      rw [Nat.mod_eq_of_lt h0]
      rw [Nat.add_mod ((p.val + (k + 1) - lay0 0) % (k + 1)) 1 (k + 1), Nat.mod_mod, ← Nat.add_mod]
      by_cases hp : p.val + 1 < k + 1
      · rw [Nat.mod_eq_of_lt hp]; congr 1; omega
      · have hpk : p.val = k := by have := p.isLt; omega
        have hzero : (p.val + 1) % (k + 1) = 0 := by rw [hpk, Nat.mod_self]
        rw [hzero]
        have hlhs : p.val + (k + 1) - lay0 0 + 1 = (k + 1 - lay0 0) + (k + 1) := by omega
        have hrhs : 0 + (k + 1) - lay0 0 = k + 1 - lay0 0 := by omega
        rw [hlhs, hrhs, Nat.add_mod_right]
    let x : Fin (k + 1) → Fin n := fun p =>
      (decodeTuple hn (k - 1) ⟨(w (idxOf p)).val % n ^ (k - 1), Nat.mod_lt _ (pow_pos hn _)⟩)
        ⟨0, by omega⟩
    have hshift_tup : ∀ (p : Fin (k + 1)) (j : Fin (k - 1)),
        (decodeTuple hn (k - 1) ⟨(w (idxOf p)).val % n ^ (k - 1), Nat.mod_lt _ (pow_pos hn _)⟩) j =
          x ⟨(p.val + j.val) % (k + 1), Nat.mod_lt _ (by omega)⟩ := by
      intro p j
      rcases j with ⟨jv, hjv⟩
      induction jv generalizing p with
      | zero =>
          dsimp only [x]
          have harg : (⟨(p.val + 0) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = p := by
            apply Fin.ext; simp [Nat.mod_eq_of_lt p.isLt]
          rw [harg]
      | succ jv ih =>
          have hadj := hw (idxOf p)
          dsimp only [hypercliqueCycleGraph] at hadj
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
            true_implies, beq_iff_eq] at hadj
          have hov := hadj.1.2 ⟨jv, by omega⟩
          have heq1 : (⟨jv + 1, hjv⟩ : Fin (k - 1)) = ⟨(⟨jv, by omega⟩ : Fin (k - 2)).val + 1, by omega⟩ := rfl
          rw [heq1, hov]
          have hnx := hnext_idxOf p
          rw [hnx]
          have ih_p := ih ⟨(p.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ (by omega)
          have hfin_eq : (⟨(⟨jv, by omega⟩ : Fin (k - 2)).val, by omega⟩ : Fin (k - 1)) =
              ⟨jv, by omega⟩ := rfl
          rw [hfin_eq, ih_p]
          have harg : (⟨((p.val + 1) % (k + 1) + jv) % (k + 1), Nat.mod_lt _ (by omega)⟩ :
              Fin (k + 1)) = ⟨(p.val + (jv + 1)) % (k + 1), Nat.mod_lt _ (by omega)⟩ := by
            apply Fin.ext
            dsimp only
            rw [Nat.add_mod ((p.val + 1) % (k + 1)) jv (k + 1), Nat.mod_mod, ← Nat.add_mod]
            congr 1; omega
          rw [harg]
    refine ⟨x, fun ι hι => ?_⟩
    obtain ⟨s, hs⟩ := subset_k_missing_part ι hι
    let p₀ : Fin (k + 1) := ⟨(s.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩
    have hadj := hw (idxOf p₀)
    dsimp only [hypercliqueCycleGraph] at hadj
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hadj
    have hed := hadj.2
    have hl0 : (w (idxOf p₀)).val / n ^ (k - 1) = p₀.val := hlay_idxOf p₀
    simp only [hl0] at hed
    let win : Fin k → Fin (k + 1) := fun i =>
      ⟨(p₀.val + i.val) % (k + 1), Nat.mod_lt _ (by omega)⟩
    have hwin_inj : Function.Injective win := cyclic_window_injective p₀.val
    have hwin_ne_s : ∀ i : Fin k, win i ≠ s := by
      intro i heq
      have hval := congrArg Fin.val heq
      dsimp only [win, p₀] at hval
      rw [Nat.mod_add_mod, Nat.add_assoc] at hval
      have hmod_s : (s.val + (1 + i.val)) % (k + 1) = s.val := hval
      have h1ik : 1 ≤ 1 + i.val ∧ 1 + i.val < k + 1 := ⟨by omega, by omega⟩
      have hlt_s : s.val < k + 1 := s.isLt
      by_cases hsum : s.val + (1 + i.val) < k + 1
      · rw [Nat.mod_eq_of_lt hsum] at hmod_s; omega
      · have hsub_lt : s.val + (1 + i.val) - (k + 1) < k + 1 := by omega
        have hq : s.val + (1 + i.val) = (s.val + (1 + i.val) - (k + 1)) + (k + 1) := by omega
        conv_lhs at hmod_s => rw [hq]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub_lt] at hmod_s
        omega
    -- Every element of Fin (k + 1) except s is hit by both `ι` and `win`, inducing a perm `σ`
    have hmem_win : ∀ q : Fin (k + 1), q ≠ s → ∃ i : Fin k, win i = q := by
      intro q hq
      let d : ℕ := (q.val + (k + 1) - p₀.val) % (k + 1)
      have hd_ne_k : d ≠ k := by
        intro hdk
        apply hq
        apply Fin.ext
        have hp₀ : p₀.val < k + 1 := p₀.isLt
        have hq' : q.val < k + 1 := q.isLt
        have hs' : s.val < k + 1 := s.isLt
        have hdp0 : (d + p₀.val) % (k + 1) = q.val := by
          dsimp only [d]
          rw [Nat.mod_add_mod]
          have : q.val + (k + 1) - p₀.val + p₀.val = q.val + (k + 1) := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hq']
        rw [hdk] at hdp0
        by_cases hsp : s.val + 1 < k + 1
        · have hp0v : p₀.val = s.val + 1 := Nat.mod_eq_of_lt hsp
          rw [hp0v] at hdp0
          have heq : k + (s.val + 1) = s.val + (k + 1) := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hs'] at hdp0
          exact hdp0.symm
        · have hsk : s.val = k := by omega
          have hp0v : p₀.val = 0 := by dsimp only [p₀]; rw [hsk, Nat.mod_self]
          rw [hp0v, Nat.add_zero, Nat.mod_eq_of_lt (by omega : k < k + 1)] at hdp0
          omega
      refine ⟨⟨d, by have := Nat.mod_lt (q.val + (k + 1) - p₀.val) (by omega : 0 < k + 1); omega⟩, ?_⟩
      apply Fin.ext
      dsimp only [win, d]
      rw [Nat.add_mod_mod]
      have hp₀ : p₀.val < k + 1 := p₀.isLt
      have hq' : q.val < k + 1 := q.isLt
      have heq : p₀.val + (q.val + (k + 1) - p₀.val) = q.val + (k + 1) := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hq']
    have hmem_ι : ∀ q : Fin (k + 1), q ≠ s → ∃ i : Fin k, ι i = q := by
      intro q hq
      by_contra hnone
      push Not at hnone
      have hsub : Finset.univ.image ι ⊆ Finset.univ.erase s ∩ Finset.univ.erase q := by
        intro r hr
        rw [Finset.mem_image] at hr
        rcases hr with ⟨i, _, rfl⟩
        exact Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hs i, Finset.mem_univ _⟩,
          Finset.mem_erase.mpr ⟨hnone i, Finset.mem_univ _⟩⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hι, Finset.card_univ, Fintype.card_fin] at hc
      have hsub2 : Finset.univ.erase s ∩ Finset.univ.erase q ⊆ (Finset.univ.erase s).erase q := by
        intro r hr
        rw [Finset.mem_inter, Finset.mem_erase, Finset.mem_erase] at hr
        exact Finset.mem_erase.mpr ⟨hr.2.1, Finset.mem_erase.mpr ⟨hr.1.1, Finset.mem_univ _⟩⟩
      have hc2 := (hc.trans (Finset.card_le_card hsub2))
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hq, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ, Fintype.card_fin] at hc2
      omega
    choose toWin htoWin using fun i : Fin k => hmem_win (ι i) (hs i)
    choose toIota htoIota using fun i : Fin k => hmem_ι (win i) (hwin_ne_s i)
    let σ : Equiv.Perm (Fin k) :=
      { toFun := toWin
        invFun := toIota
        left_inv := fun i => hι (by rw [htoIota, htoWin])
        right_inv := fun i => hwin_inj (by rw [htoWin, htoIota]) }
    have hed_tup : (fun i : Fin k =>
        ((⟨(p₀.val + i.val) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)),
          if hi : i.val < k - 1 then
            (decodeTuple hn (k - 1) ⟨(w (idxOf p₀)).val % n ^ (k - 1),
              Nat.mod_lt _ (pow_pos hn _)⟩) ⟨i.val, hi⟩
          else
            (decodeTuple hn (k - 1) ⟨(w ⟨((idxOf p₀).val + 1) % (k + 1),
              Nat.mod_lt _ (by omega)⟩).val % n ^ (k - 1),
              Nat.mod_lt _ (pow_pos hn _)⟩) ⟨k - 2, by omega⟩)) =
        (fun i => (win i, x (win i))) := by
      funext i
      ext
      · rfl
      · by_cases hi : i.val < k - 1
        · simp only [hi, ↓reduceDIte]
          have hst := hshift_tup p₀ ⟨i.val, hi⟩
          exact congrArg Fin.val hst
        · simp only [hi, ↓reduceDIte]
          have hik : i.val = k - 1 := by omega
          have hnx := hnext_idxOf p₀
          rw [hnx]
          have hsh := hshift_tup ⟨(p₀.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ ⟨k - 2, by omega⟩
          have harg : (⟨((p₀.val + 1) % (k + 1) + (k - 2)) % (k + 1),
              Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = win i := by
            apply Fin.ext
            dsimp only [win]
            rw [Nat.add_mod ((p₀.val + 1) % (k + 1)) (k - 2) (k + 1), Nat.mod_mod, ← Nat.add_mod,
              hik]
            congr 1; omega
          rw [harg] at hsh
          exact congrArg Fin.val hsh
    rw [hed_tup] at hed
    have hcomp : (fun i : Fin k => (ι i, x (ι i))) = (fun i => (win i, x (win i))) ∘ σ := by
      funext i
      dsimp only [Function.comp_apply, σ]
      show (ι i, x (ι i)) = (win (toWin i), x (win (toWin i)))
      rw [htoWin i]
    rw [hcomp, H.symm σ]
    exact hed

/-! ## Section 5: `(k + 1)`-Tuple Grouping & Concrete `(3, 4)`-Hyperclique `decide` Witness -/

/-- **`LVW '18` `(k + 1)`-Tuple Grouping (`groupPartiteHypergraph`):**
Groups an `((k + 1) * r)`-partite `k`-uniform hypergraph `H` (`r ≥ 1`, `n ≥ 1`) into a
`(k + 1)`-partite `k`-uniform hypergraph on `n ^ r` vertices per part:
`k` macro-vertices `(f i)` form a hyperedge iff their macro-parts `(f i).1` are pairwise distinct
and **every** injective selection `sel : Fin k → Fin k × Fin r` of `k` individual underlying
vertices among the `k * r` coordinates forms a hyperedge in `H`. -/
def groupPartiteHypergraph {n k r : ℕ} (hn : 0 < n) (_hr : 1 ≤ r)
    (H : PartiteUniformHypergraph n k ((k + 1) * r)) :
    PartiteUniformHypergraph (n ^ r) k (k + 1) where
  edge f :=
    decide (Function.Injective (fun i => (f i).1)) &&
      decide (∀ sel : Fin k → Fin k × Fin r, Function.Injective sel →
        H.edge (fun i =>
          (⟨(f (sel i).1).1.val * r + (sel i).2.val, by
              have h1 : (f (sel i).1).1.val < k + 1 := (f (sel i).1).1.isLt
              have h2 : (sel i).2.val < r := (sel i).2.isLt
              have hle : (f (sel i).1).1.val * r + (sel i).2.val <
                  (f (sel i).1).1.val * r + r := by omega
              have hle2 : ((f (sel i).1).1.val + 1) * r ≤ (k + 1) * r :=
                Nat.mul_le_mul_right r h1
              calc (f (sel i).1).1.val * r + (sel i).2.val <
                  (f (sel i).1).1.val * r + r := hle
                _ = ((f (sel i).1).1.val + 1) * r := by ring
                _ ≤ (k + 1) * r := hle2⟩,
            decodeTuple hn r (f (sel i).1).2 (sel i).2)) = true)
  irrefl_part f := by
    rintro ⟨i, j, hij, heq⟩
    have hninj : ¬ Function.Injective (fun idx => (f idx).1) := fun h => hij (h heq)
    simp [hninj]
  symm σ f := by
    have hinj : Function.Injective (fun i => (f (σ i)).1) ↔
        Function.Injective (fun i => (f i).1) := by
      constructor
      · intro h a b hab
        exact σ.symm.injective (h (by simpa using hab))
      · intro h a b hab
        exact σ.injective (h hab)
    have hsel : (∀ sel : Fin k → Fin k × Fin r, Function.Injective sel →
        H.edge (fun i =>
          (⟨(f (σ (sel i).1)).1.val * r + (sel i).2.val, by
              have h1 : (f (σ (sel i).1)).1.val < k + 1 := (f (σ (sel i).1)).1.isLt
              have h2 : (sel i).2.val < r := (sel i).2.isLt
              calc (f (σ (sel i).1)).1.val * r + (sel i).2.val <
                  (f (σ (sel i).1)).1.val * r + r := by omega
                _ = ((f (σ (sel i).1)).1.val + 1) * r := by ring
                _ ≤ (k + 1) * r := Nat.mul_le_mul_right r h1⟩,
            decodeTuple hn r (f (σ (sel i).1)).2 (sel i).2)) = true) ↔
        (∀ sel : Fin k → Fin k × Fin r, Function.Injective sel →
        H.edge (fun i =>
          (⟨(f (sel i).1).1.val * r + (sel i).2.val, by
              have h1 : (f (sel i).1).1.val < k + 1 := (f (sel i).1).1.isLt
              have h2 : (sel i).2.val < r := (sel i).2.isLt
              calc (f (sel i).1).1.val * r + (sel i).2.val <
                  (f (sel i).1).1.val * r + r := by omega
                _ = ((f (sel i).1).1.val + 1) * r := by ring
                _ ≤ (k + 1) * r := Nat.mul_le_mul_right r h1⟩,
            decodeTuple hn r (f (sel i).1).2 (sel i).2)) = true) := by
      constructor
      · intro h sel hsel_inj
        let sel' : Fin k → Fin k × Fin r := fun i => (σ.symm (sel i).1, (sel i).2)
        have hsel'_inj : Function.Injective sel' := by
          intro a b hab
          apply hsel_inj
          have h1 : (sel a).1 = (sel b).1 := σ.symm.injective (congrArg Prod.fst hab)
          have h2 : (sel' a).2 = (sel' b).2 := congrArg Prod.snd hab
          exact Prod.ext h1 h2
        have h' := h sel' hsel'_inj
        simpa [sel'] using h'
      · intro h sel hsel_inj
        let sel' : Fin k → Fin k × Fin r := fun i => (σ (sel i).1, (sel i).2)
        have hsel'_inj : Function.Injective sel' := by
          intro a b hab
          apply hsel_inj
          have h1 : (sel a).1 = (sel b).1 := σ.injective (congrArg Prod.fst hab)
          have h2 : (sel' a).2 = (sel' b).2 := congrArg Prod.snd hab
          exact Prod.ext h1 h2
        exact h sel' hsel'_inj
    have h1 : decide (Function.Injective fun i => (f (σ i)).1) =
        decide (Function.Injective fun i => (f i).1) :=
      Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using hinj)
    have h2 : decide (∀ sel : Fin k → Fin k × Fin r, Function.Injective sel →
        H.edge (fun i =>
          (⟨(f (σ (sel i).1)).1.val * r + (sel i).2.val, _⟩,
            decodeTuple hn r (f (σ (sel i).1)).2 (sel i).2)) = true) =
        decide (∀ sel : Fin k → Fin k × Fin r, Function.Injective sel →
        H.edge (fun i =>
          (⟨(f (sel i).1).1.val * r + (sel i).2.val, _⟩,
            decodeTuple hn r (f (sel i).1).2 (sel i).2)) = true) :=
      Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using hsel)
    change (decide (Function.Injective fun i => (f (σ i)).1) &&
        decide (∀ sel : Fin k → Fin k × Fin r, Function.Injective sel →
          H.edge (fun i =>
            (⟨(f (σ (sel i).1)).1.val * r + (sel i).2.val, _⟩,
              decodeTuple hn r (f (σ (sel i).1)).2 (sel i).2)) = true)) =
      (decide (Function.Injective fun i => (f i).1) &&
        decide (∀ sel : Fin k → Fin k × Fin r, Function.Injective sel →
          H.edge (fun i =>
            (⟨(f (sel i).1).1.val * r + (sel i).2.val, _⟩,
              decodeTuple hn r (f (sel i).1).2 (sel i).2)) = true))
    rw [h1, h2]

/-- **Correctness of `(k + 1)`-Tuple Grouping (`hasPartiteHyperclique_grouped_iff`):**
For every `0 < n`, `1 ≤ r`, and `((k + 1) * r)`-partite `k`-uniform hypergraph `H`, `H` has an
`((k + 1) * r)`-hyperclique if and only if the `(k + 1)`-partite grouped hypergraph
`groupPartiteHypergraph hn hr H` (on `n ^ r` vertices per part) has a `(k + 1)`-hyperclique. -/
theorem hasPartiteHyperclique_grouped_iff {n k r : ℕ} (hn : 0 < n) (hr : 1 ≤ r)
    (H : PartiteUniformHypergraph n k ((k + 1) * r)) :
    HasPartiteHyperclique H ↔ HasPartiteHyperclique (groupPartiteHypergraph hn hr H) := by
  constructor
  · rintro ⟨x, hx⟩
    let X : Fin (k + 1) → Fin (n ^ r) := fun p =>
      encodeTuple fun j : Fin r =>
        x ⟨p.val * r + j.val, by
          calc p.val * r + j.val < p.val * r + r := by omega
            _ = (p.val + 1) * r := by ring
            _ ≤ (k + 1) * r := Nat.mul_le_mul_right r p.isLt⟩
    refine ⟨X, fun ι hι => ?_⟩
    dsimp only [groupPartiteHypergraph]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hι, fun sel hsel => ?_⟩
    let ψ : Fin k → Fin ((k + 1) * r) := fun i =>
      ⟨(ι (sel i).1).val * r + (sel i).2.val, by
        calc (ι (sel i).1).val * r + (sel i).2.val < (ι (sel i).1).val * r + r := by omega
          _ = ((ι (sel i).1).val + 1) * r := by ring
          _ ≤ (k + 1) * r := Nat.mul_le_mul_right r (ι (sel i).1).isLt⟩
    have hψ : Function.Injective ψ := by
      intro a b hab
      have hv := congrArg Fin.val hab
      dsimp only [ψ] at hv
      have ha2 : (sel a).2.val < r := (sel a).2.isLt
      have hb2 : (sel b).2.val < r := (sel b).2.isLt
      have hdiv : ((ι (sel a).1).val * r + (sel a).2.val) / r = (ι (sel a).1).val := by
        rw [Nat.mul_comm _ r, Nat.mul_add_div hr, Nat.div_eq_of_lt ha2, Nat.add_zero]
      have hdiv' : ((ι (sel b).1).val * r + (sel b).2.val) / r = (ι (sel b).1).val := by
        rw [Nat.mul_comm _ r, Nat.mul_add_div hr, Nat.div_eq_of_lt hb2, Nat.add_zero]
      have hmod : ((ι (sel a).1).val * r + (sel a).2.val) % r = (sel a).2.val := by
        rw [Nat.mul_comm _ r, Nat.mul_add_mod, Nat.mod_eq_of_lt ha2]
      have hmod' : ((ι (sel b).1).val * r + (sel b).2.val) % r = (sel b).2.val := by
        rw [Nat.mul_comm _ r, Nat.mul_add_mod, Nat.mod_eq_of_lt hb2]
      have h1 : (sel a).1 = (sel b).1 := hι (Fin.ext (by rw [← hdiv, ← hdiv', hv]))
      have h2 : (sel a).2 = (sel b).2 := Fin.ext (by rw [← hmod, ← hmod', hv])
      exact hsel (Prod.ext h1 h2)
    have hed := hx ψ hψ
    have hfun : (fun i : Fin k =>
        (⟨(ι (sel i).1).val * r + (sel i).2.val, by
            calc (ι (sel i).1).val * r + (sel i).2.val < (ι (sel i).1).val * r + r := by omega
              _ = ((ι (sel i).1).val + 1) * r := by ring
              _ ≤ (k + 1) * r := Nat.mul_le_mul_right r (ι (sel i).1).isLt⟩,
          decodeTuple hn r (X (ι (sel i).1)) (sel i).2)) =
        (fun i => (ψ i, x (ψ i))) := by
      funext i
      ext
      · rfl
      · dsimp only [X]
        rw [decodeTuple_encodeTuple_local hn]
    rw [hfun]
    exact hed
  · rintro ⟨X, hX⟩
    let x : Fin ((k + 1) * r) → Fin n := fun q =>
      decodeTuple hn r
        (X ⟨q.val / r, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq q.isLt (Nat.mul_comm (k + 1) r))⟩)
        ⟨q.val % r, Nat.mod_lt _ hr⟩
    refine ⟨x, fun ψ hψ => ?_⟩
    let S : Finset (Fin (k + 1)) := Finset.univ.image fun i : Fin k =>
      ⟨(ψ i).val / r, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ψ i).isLt (Nat.mul_comm (k + 1) r))⟩
    have hScard : S.card ≤ k := by
      calc S.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
        _ = k := by simp
    have hcomp_card : (Finset.univ \ S).card = k + 1 - S.card := by
      rw [Finset.card_sdiff]
      simp
    have hneed : k - S.card ≤ (Finset.univ \ S).card := by omega
    obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq hneed
    let T := S ∪ U
    have hdisj : Disjoint S U := Finset.disjoint_sdiff.mono_right hUsub
    have hST : S ⊆ T := Finset.subset_union_left
    have hTcard : T.card = k := by
      rw [Finset.card_union_of_disjoint hdisj, hUcard]
      omega
    let e : Fin k ≃ T := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hTcard])).symm
    let ι : Fin k → Fin (k + 1) := fun a => (e a).1
    have hι : Function.Injective ι := fun a b hab => e.injective (Subtype.ext hab)
    have hmem : ∀ i : Fin k, ∃ a : Fin k,
        ι a = ⟨(ψ i).val / r,
          Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ψ i).isLt (Nat.mul_comm (k + 1) r))⟩ := by
      intro i
      let qpart : Fin (k + 1) := ⟨(ψ i).val / r,
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ψ i).isLt (Nat.mul_comm (k + 1) r))⟩
      have hqT : qpart ∈ T := hST (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      refine ⟨e.symm ⟨qpart, hqT⟩, ?_⟩
      simp only [ι, e.apply_symm_apply]
      rfl
    choose a ha using hmem
    let sel : Fin k → Fin k × Fin r := fun i => (a i, ⟨(ψ i).val % r, Nat.mod_lt _ hr⟩)
    have hsel : Function.Injective sel := by
      intro i j hij
      apply hψ
      apply Fin.ext
      have hpart_eq : (ψ i).val / r = (ψ j).val / r := by
        have hi := congrArg Fin.val (ha i)
        have hj := congrArg Fin.val (ha j)
        have hι_eq := congrArg (fun u => (ι u).val) (congrArg Prod.fst hij)
        dsimp only [sel] at hι_eq
        dsimp at hi hj
        omega
      have hmod_eq : (ψ i).val % r = (ψ j).val % r := congrArg Fin.val (congrArg Prod.snd hij)
      calc (ψ i).val = r * ((ψ i).val / r) + (ψ i).val % r := (Nat.div_add_mod _ _).symm
        _ = r * ((ψ j).val / r) + (ψ j).val % r := by rw [hpart_eq, hmod_eq]
        _ = (ψ j).val := Nat.div_add_mod _ _
    have hed := hX ι hι
    dsimp only [groupPartiteHypergraph] at hed
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hed
    have hed_sel := hed.2 sel hsel
    have hfun : (fun i : Fin k =>
        (⟨(ι (sel i).1).val * r + (sel i).2.val, by
            calc (ι (sel i).1).val * r + (sel i).2.val < (ι (sel i).1).val * r + r := by omega
              _ = ((ι (sel i).1).val + 1) * r := by ring
              _ ≤ (k + 1) * r := Nat.mul_le_mul_right r (ι (sel i).1).isLt⟩,
          decodeTuple hn r (X (ι (sel i).1)) (sel i).2)) =
        (fun i => (ψ i, x (ψ i))) := by
      funext i
      have hai : (ι (sel i).1).val = (ψ i).val / r := congrArg Fin.val (ha i)
      ext
      · dsimp only [sel]
        rw [hai, Nat.mul_comm, Nat.div_add_mod]
      · dsimp only [x, sel]
        have hfin : ι (a i) = ⟨(ψ i).val / r,
            Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ψ i).isLt (Nat.mul_comm (k + 1) r))⟩ := ha i
        rw [hfin]
    rw [hfun] at hed_sel
    exact hed_sel

/-- **Concrete Witness for `(3, 4)`-Hyperclique & `LVW '18` Cycle Graph:**
Verifies on `complete3Hyper4` (`K₄^{(3)}`) and `punctured3Hyper4` (`K₄^{(3)} \ {1, 2, 3}`):
1. `HasPartiteHyperclique (toPartiteHypergraph complete3Hyper4 4)` holds, hence
   `HasDirectedCycle (hypercliqueCycleGraph ... (toPartiteHypergraph complete3Hyper4 4)) 4` holds.
2. `¬ HasPartiteHyperclique (toPartiteHypergraph punctured3Hyper4 4)`, hence the sparse
   `4`-layered cycle graph on `4 * 4^2 = 64` vertices (`≤ 4 * 4^3 = 256` directed edges) has **no**
   directed `4`-cycle. -/
theorem lvw18_concrete_3_4_hyperclique_cycle_witness :
    HasPartiteHyperclique (toPartiteHypergraph complete3Hyper4 4) ∧
    HasDirectedCycle
      (hypercliqueCycleGraph (n := 4) (k := 3) (by omega) (by omega)
        (toPartiteHypergraph complete3Hyper4 4)) 4 (by omega) ∧
    ¬ HasPartiteHyperclique (toPartiteHypergraph punctured3Hyper4 4) ∧
    ¬ HasDirectedCycle
      (hypercliqueCycleGraph (n := 4) (k := 3) (by omega) (by omega)
        (toPartiteHypergraph punctured3Hyper4 4)) 4 (by omega) := by
  have h1 : HasPartiteHyperclique (toPartiteHypergraph complete3Hyper4 4) :=
    (hasHyperclique_iff_partite (by omega) (by omega) complete3Hyper4).mp
      three_uniform_shadow_separation_witness.2.2.1
  have h2 : HasDirectedCycle
      (hypercliqueCycleGraph (n := 4) (k := 3) (by omega) (by omega)
        (toPartiteHypergraph complete3Hyper4 4)) 4 (by omega) :=
    (hasPartiteHyperclique_iff_directedCycle (by omega) (by omega) _).mp h1
  have h3 : ¬ HasPartiteHyperclique (toPartiteHypergraph punctured3Hyper4 4) := by
    intro hp
    exact three_uniform_shadow_separation_witness.2.2.2
      ((hasHyperclique_iff_partite (by omega) (by omega) punctured3Hyper4).mpr hp)
  have h4 : ¬ HasDirectedCycle
      (hypercliqueCycleGraph (n := 4) (k := 3) (by omega) (by omega)
        (toPartiteHypergraph punctured3Hyper4 4)) 4 (by omega) := by
    intro hcyc
    exact h3 ((hasPartiteHyperclique_iff_directedCycle (by omega) (by omega) _).mpr hcyc)
  exact ⟨h1, h2, h3, h4⟩

/-- **`k = 2` FMM vs. `k ≥ 3` Hyperclique Dichotomy Summary:**
Combines Nešetřil–Poljak (`3r`-Clique via triangle detection), Eisenbrand–Grandoni (`k`-Clique
tripartition beating `n^k` for `2 ≤ ω < 3`), the `2`-uniform shadow equivalence/separation witness,
and Lincoln–Vassilevska Williams–Williams (`k`-uniform `(k + 1)`-Hyperclique ↔ directed `(k + 1)`-cycle
on `≤ (k + 1) * n^k` edges) behind the strict `k ≥ 3` guard. -/
theorem fmm_kclique_vs_hyperclique_synthesis :
    (∀ {r b : ℕ} (hr : 1 ≤ r) (G : SimpleGraphSpec b),
      HasClique G (3 * r) ↔ HasTriangle (cliqueTupleGraph r G)) ∧
    (∀ {n ℓ : ℕ} (H : UniformHypergraph n 2),
      HasHyperclique H ℓ ↔ HasClique (hypergraphToSimpleGraph H) ℓ) ∧
    (HasHyperclique complete3Hyper4 4 ∧ ¬ HasHyperclique punctured3Hyper4 4) ∧
    (∀ {n k : ℕ} (hn : 0 < n) (hk : 3 ≤ k) (H : PartiteUniformHypergraph n k (k + 1)),
      HasPartiteHyperclique H ↔
        HasDirectedCycle (hypercliqueCycleGraph hn hk H) (k + 1) (by omega)) :=
  ⟨fun {r _} hr G => hasClique_3r_iff_hasTriangle_tuple r hr G,
   fun H => two_uniform_hyperclique_iff_hasClique H,
   ⟨three_uniform_shadow_separation_witness.2.2.1,
    three_uniform_shadow_separation_witness.2.2.2⟩,
   fun hn hk H => hasPartiteHyperclique_iff_directedCycle hn hk H⟩

end PNP.HypercliqueAndKCliqueMatrixMultCore


