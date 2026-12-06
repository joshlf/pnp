/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.IPZSERFReductionsAndETHSETH

/-!
# Paley–Weil / Reed–Solomon Threshold Graphs, `k`-Biclique `W[1]`-Hardness, and `rETH` Bounds

This module formalizes the parameterized hardness and conditional lower-bound framework of
Bingkai Lin (*"The Parameterized Complexity of the k-Biclique Problem"*, *J. ACM* 65(4):24, 2018,
`doi:10.1145/3212622`; preliminary *STOC '15*):

1. **`k`-Biclique, Parameterized Reductions, and `K_{3,3}` Doubling Failure (`Section 1`):**
   - Defines `BipartiteGraphSpec L R`, `HasBiclique B a b`, `HasBalancedBiclique B k`,
     `kBicliqueProblem`, and `kCliqueParamProblem` (over `IPZSERFReductionsAndETHSETH.ParamProblem`).
   - Proves the unconditional padding equivalence `asymmetricToBalancedBiclique` reducing
     `(a, b)`-Biclique to balanced `max a b`-Biclique.
   - Exhibits the concrete `6`-vertex `K_{3,3}` negative control (`naiveBipartiteDouble_k33_fails`)
     showing via `decide` that naive bipartite doubling creates a `K_{3,3}` biclique even though
     `K_{3,3}` has no `3`-clique.
2. **Reed–Solomon Threshold Bipartite Graphs (`Section 2`):**
   - Defines `rsBipartiteGraph F d` (`F × F` against degree-`≤ d` polynomials `Fin (d + 1) → F`)
     over any finite field `F`.
   - Proves unconditionally for `d = 2` that any two distinct-`x` left vertices share exactly
     `|F|` common neighbors (`rs2_two_distinct_x_common_count`), any two same-`x` vertices share `0`
     (`rs2_same_x_common_zero`), and any three distinct left vertices share at most `1` common
     neighbor (`rs2_three_distinct_common_le_one`).
   - Verifies the concrete `RS(q = 5, d = 2)` witness by `decide` (`2` distinct-`x` points share
     `5` neighbors vs. `3` distinct points share `≤ 1`).
3. **Paley Bipartite Graphs & Weil Character-Sum Thresholds (`Section 3`):**
   - Formalizes `paleyBipartite q` over `ZMod q` via Mathlib's `quadraticChar` and proves
     **unconditionally** the degree-`2` Jacobsthal character-sum identity
     (`paley_jacobsthal_sum`: `∑ y, χ((y - a)(y - b)) = -1` for `a ≠ b`) and exact `2`-vertex
     common-neighbor counts (`paley_two_common_exact`).
   - Isolates the general higher-degree Weil character-sum hypothesis (`WeilCharacterBound q k`)
     and proves from it the unconditional `(k, k + 1)` common-neighbor separation
     (`paley_k_vs_k_succ_separation`).
   - Verifies concrete `Paley(q = 13, 17, 29)` common-neighbor gaps by `decide`.
4. **Endpoint-Edge Threshold Reduction, `W[1]`-Hardness, and `rETH` `f(k) n^{o(√k)}` (`Section 4`):**
   - Constructs `edgeThresholdGraph G T` from any `SimpleGraphSpec N` and bipartite graph `T` on
     `Fin N`, proving **unconditionally** (`edgeThresholdGraph_biclique_iff_clique`) that whenever
     `T` is `(k, t)`-threshold (`k ≥ 2`), `HasClique G k ↔ HasBiclique (edgeThresholdGraph G T)
     (Nat.choose k 2) t`.
   - Formalizes `RandomizedTimeModel` and randomized `ETH` (`rETH`), strictly distinct from
     deterministic `ETH`, proving that quadratic parameter blowup `k' ≤ C (k + 1)^2` yields no
     `f(k') N^{o(√k')}` algorithm for `k-Biclique` assuming `rETH` (not deterministic `ETH`).

## Prior Formalizations & Scope

- Complements `https://github.com/google-deepmind/formal-papers` (`MaximumEdgeBiclique.lean` for
  classical NP-completeness and `PromiseFPT.lean`) and
  `https://github.com/cslib-community/cslib-frontier` (`GapETH.lean`).
- Algebraic degree-`2` Reed–Solomon and Jacobsthal identities are proved unconditionally; higher-degree
  Weil character sums (`k ≥ 3`), randomized threshold graph construction, and uniform machine
  implementability of reductions are explicit hypotheses in their respective theorems.
-/

set_option autoImplicit false

namespace PNP.PaleyWeilThresholdAndKBicliqueCore

open scoped BigOperators
open PNP.GraphOrderingPrincipleCore (SimpleGraphSpec)
open PNP.GraphKColoringCNFCore (orderedEdges mem_orderedEdges_iff)
open PNP.IPZSERFReductionsAndETHSETH

/-! ## Section 1: `k`-Biclique, Parameterized Reductions, and `K_{3,3}` Negative Control -/

/-- Decidability of `HasClique G s` for finite `SimpleGraphSpec N`. -/
instance instDecidableHasClique {N : ℕ} (G : SimpleGraphSpec N) (s : ℕ) :
    Decidable (HasClique G s) := by
  unfold HasClique
  infer_instance

/-- Simple bipartite graph with `L` left vertices and `R` right vertices. -/
structure BipartiteGraphSpec (L R : ℕ) where
  -- Adjacency predicate between left vertex `u` and right vertex `v`.
  adj : Fin L → Fin R → Bool

/-- Existence of an `(a, b)`-biclique `(S, T)` (`|S| = a`, `|T| = b`, complete between `S` and `T`)
in a bipartite graph `B`. -/
def HasBiclique {L R : ℕ} (B : BipartiteGraphSpec L R) (a b : ℕ) : Prop :=
  ∃ (S : Finset (Fin L)) (T : Finset (Fin R)),
    S.card = a ∧ T.card = b ∧ ∀ u ∈ S, ∀ v ∈ T, B.adj u v = true

/-- Decidability of `HasBiclique B a b` for finite bipartite graphs. -/
instance instDecidableHasBiclique {L R : ℕ} (B : BipartiteGraphSpec L R) (a b : ℕ) :
    Decidable (HasBiclique B a b) := by
  unfold HasBiclique
  infer_instance

/-- Existence of a balanced `k`-biclique `K_{k, k}` in `B`. -/
def HasBalancedBiclique {L R : ℕ} (B : BipartiteGraphSpec L R) (k : ℕ) : Prop :=
  HasBiclique B k k

/-- Decidability of `HasBalancedBiclique B k`. -/
instance instDecidableHasBalancedBiclique {L R : ℕ} (B : BipartiteGraphSpec L R) (k : ℕ) :
    Decidable (HasBalancedBiclique B k) := by
  unfold HasBalancedBiclique
  infer_instance

/-- Common right neighborhood of a left subset `S` in `B`. -/
def commonRightNeighbors {L R : ℕ} (B : BipartiteGraphSpec L R) (S : Finset (Fin L)) :
    Finset (Fin R) :=
  Finset.univ.filter (fun v => ∀ u ∈ S, B.adj u v = true)

/-- Membership characterization for `commonRightNeighbors B S`. -/
@[simp] theorem mem_commonRightNeighbors {L R : ℕ} (B : BipartiteGraphSpec L R)
    (S : Finset (Fin L)) (v : Fin R) :
    v ∈ commonRightNeighbors B S ↔ ∀ u ∈ S, B.adj u v = true := by
  simp [commonRightNeighbors]

/-- Existence of an `(a, b)`-biclique is equivalent to existence of an `a`-subset on the left with
at least `b` common right neighbors. -/
theorem hasBiclique_iff_exists_commonRight {L R : ℕ} (B : BipartiteGraphSpec L R) (a b : ℕ) :
    HasBiclique B a b ↔
      ∃ S : Finset (Fin L), S.card = a ∧ b ≤ (commonRightNeighbors B S).card := by
  constructor
  · rintro ⟨S, T, hSa, hTb, hadj⟩
    refine ⟨S, hSa, ?_⟩
    have hsub : T ⊆ commonRightNeighbors B S := fun v hv =>
      (mem_commonRightNeighbors B S v).2 (fun u hu => hadj u hu v hv)
    simpa [hTb] using Finset.card_le_card hsub
  · rintro ⟨S, hSa, hcard⟩
    obtain ⟨T, hTsub, hTb⟩ := Finset.exists_subset_card_eq hcard
    exact ⟨S, T, hSa, hTb, fun u hu v hv => (mem_commonRightNeighbors B S v).1 (hTsub hv) u hu⟩

/-- Parameterized `k`-Clique problem (`param = k`, `size = N^2 + k`, `Yes = HasClique G k`). -/
abbrev kCliqueParamProblem : ParamProblem where
  Inst := Σ N : ℕ, SimpleGraphSpec N × ℕ
  param x := x.2.2
  size x := x.1 * x.1 + x.2.2
  Yes x := HasClique x.2.1 x.2.2

/-- Parameterized balanced `k`-Biclique problem (`param = k`, `size = L * R + k`). -/
abbrev kBicliqueProblem : ParamProblem where
  Inst := Σ L R : ℕ, BipartiteGraphSpec L R × ℕ
  param x := x.2.2.2
  size x := x.1 * x.2.1 + x.2.2.2
  Yes x := HasBalancedBiclique x.2.2.1 x.2.2.2

/-- Fixed-parameter tractability (`InFPTTime M A`): decidable in `M` in time
`f (A.param x) * (A.size x + 1) ^ c`. -/
def InFPTTime (M : TimeModel) (A : ParamProblem) : Prop :=
  ∃ (T : A.Inst → ℕ) (f : ℕ → ℕ) (c : ℕ),
    (∀ x, T x ≤ f (A.param x) * (A.size x + 1) ^ c) ∧ M.Decides A T

/-- Parameterized FPT reduction between `ParamProblem`s: preserves `Yes`, maps parameter
`A.param x` to at most `paramFn (A.param x)`, and increases size at most `sizeFn (param) * poly(size)`. -/
structure FPTReduction (A B : ParamProblem) where
  -- Reduction map.
  red : A.Inst → B.Inst
  -- Correctness of yes-instances.
  correct : ∀ x, A.Yes x ↔ B.Yes (red x)
  -- Parameter blowup function.
  paramFn : ℕ → ℕ
  -- Parameter bound.
  param_le : ∀ x, B.param (red x) ≤ paramFn (A.param x)
  -- Parameter-dependent size prefactor.
  sizeFn : ℕ → ℕ
  -- Polynomial size exponent.
  sizePow : ℕ
  -- Size bound.
  size_le : ∀ x, B.size (red x) + 1 ≤ sizeFn (A.param x) * (A.size x + 1) ^ sizePow

/-- FPT reductions transfer `InFPTTime` backwards when computable in FPT time in `M`. -/
theorem inFPTTime_of_fptReduction {M : TimeModel} {A B : ParamProblem}
    (R : FPTReduction A B)
    (hf : ∃ (U : A.Inst → ℕ) (fU : ℕ → ℕ) (cu : ℕ),
      (∀ x, U x ≤ fU (A.param x) * (A.size x + 1) ^ cu) ∧ M.Computes (fun x => [R.red x]) U) :
    InFPTTime M B → InFPTTime M A := by
  intro ⟨TB, fB, cB, hTB, hdecB⟩
  obtain ⟨U, fU, cu, hU, hcomp⟩ := hf
  have hdecA := M.oracle hcomp (fun x => by simp [R.correct x]) hdecB
  let F : ℕ → ℕ :=
    fun k => fU k + ((List.range (R.paramFn k + 1)).map fB).foldr max 0 * (R.sizeFn k) ^ cB
  refine ⟨fun x => U x + ([R.red x].map TB).sum, F, max cu (R.sizePow * cB), ?_, hdecA⟩
  intro x
  have hmem :
      fB (B.param (R.red x)) ∈ (List.range (R.paramFn (A.param x) + 1)).map fB :=
    List.mem_map.2
      ⟨B.param (R.red x), List.mem_range.2 (Nat.lt_succ_of_le (R.param_le x)), rfl⟩
  have hfB :
      fB (B.param (R.red x)) ≤
        ((List.range (R.paramFn (A.param x) + 1)).map fB).foldr max 0 :=
    le_foldr_max hmem
  have hs1 : 1 ≤ A.size x + 1 := Nat.succ_pos _
  have hU_pow : (A.size x + 1) ^ cu ≤ (A.size x + 1) ^ max cu (R.sizePow * cB) :=
    Nat.pow_le_pow_right hs1 (le_max_left _ _)
  have hB_pow :
      (A.size x + 1) ^ (R.sizePow * cB) ≤ (A.size x + 1) ^ max cu (R.sizePow * cB) :=
    Nat.pow_le_pow_right hs1 (le_max_right _ _)
  have hTB_bound : TB (R.red x) ≤
      ((List.range (R.paramFn (A.param x) + 1)).map fB).foldr max 0 * (R.sizeFn (A.param x)) ^ cB *
        (A.size x + 1) ^ max cu (R.sizePow * cB) := by
    calc TB (R.red x)
        ≤ fB (B.param (R.red x)) * (B.size (R.red x) + 1) ^ cB := hTB (R.red x)
      _ ≤ ((List.range (R.paramFn (A.param x) + 1)).map fB).foldr max 0 *
            (R.sizeFn (A.param x) * (A.size x + 1) ^ R.sizePow) ^ cB := by
          apply Nat.mul_le_mul hfB
          exact Nat.pow_le_pow_left (R.size_le x) cB
      _ = ((List.range (R.paramFn (A.param x) + 1)).map fB).foldr max 0 *
            (R.sizeFn (A.param x)) ^ cB * (A.size x + 1) ^ (R.sizePow * cB) := by
          rw [mul_pow, ← pow_mul]; ring
      _ ≤ ((List.range (R.paramFn (A.param x) + 1)).map fB).foldr max 0 *
            (R.sizeFn (A.param x)) ^ cB * (A.size x + 1) ^ max cu (R.sizePow * cB) :=
          Nat.mul_le_mul_left _ hB_pow
  have hUx : U x ≤ fU (A.param x) * (A.size x + 1) ^ max cu (R.sizePow * cB) :=
    (hU x).trans (Nat.mul_le_mul_left _ hU_pow)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  calc U x + TB (R.red x)
      ≤ fU (A.param x) * (A.size x + 1) ^ max cu (R.sizePow * cB) +
          ((List.range (R.paramFn (A.param x) + 1)).map fB).foldr max 0 *
            (R.sizeFn (A.param x)) ^ cB * (A.size x + 1) ^ max cu (R.sizePow * cB) :=
        Nat.add_le_add hUx hTB_bound
    _ = F (A.param x) * (A.size x + 1) ^ max cu (R.sizePow * cB) := by dsimp [F]; ring

/-- Pad the smaller side of an asymmetric `(a, b)`-biclique instance with `max a b - a` universal
left vertices and `max a b - b` universal right vertices. -/
def padBiclique {L R : ℕ} (B : BipartiteGraphSpec L R) (a b : ℕ) :
    BipartiteGraphSpec (L + (max a b - a)) (R + (max a b - b)) where
  adj u v :=
    if hu : u.val < L then
      if hv : v.val < R then B.adj ⟨u.val, hu⟩ ⟨v.val, hv⟩ else true
    else true

/-- **Unconditional Padding Equivalence (`asymmetricToBalancedBiclique`):**
`B` has an `(a, b)`-biclique iff `padBiclique B a b` has a balanced `max a b`-biclique. -/
theorem asymmetricToBalancedBiclique {L R : ℕ} (B : BipartiteGraphSpec L R) (a b : ℕ) :
    HasBiclique B a b ↔ HasBalancedBiclique (padBiclique B a b) (max a b) := by
  let m := max a b
  let dL := m - a
  let dR := m - b
  have hm_a : a ≤ m := le_max_left a b
  have hm_b : b ≤ m := le_max_right a b
  constructor
  · rintro ⟨S, T, hSa, hTb, hadj⟩
    let iL : Fin L → Fin (L + dL) := fun u => ⟨u.val, by omega⟩
    let jL : Fin dL → Fin (L + dL) := fun u => ⟨L + u.val, by omega⟩
    let iR : Fin R → Fin (R + dR) := fun v => ⟨v.val, by omega⟩
    let jR : Fin dR → Fin (R + dR) := fun v => ⟨R + v.val, by omega⟩
    have hiL_inj : Function.Injective iL := fun _ _ h =>
      Fin.ext (by have := congrArg (Fin.val : Fin (L + dL) → ℕ) h; simpa [iL] using this)
    have hjL_inj : Function.Injective jL := fun _ _ h =>
      Fin.ext (by have := congrArg (Fin.val : Fin (L + dL) → ℕ) h; dsimp [jL] at this; omega)
    have hiR_inj : Function.Injective iR := fun _ _ h =>
      Fin.ext (by have := congrArg (Fin.val : Fin (R + dR) → ℕ) h; simpa [iR] using this)
    have hjR_inj : Function.Injective jR := fun _ _ h =>
      Fin.ext (by have := congrArg (Fin.val : Fin (R + dR) → ℕ) h; dsimp [jR] at this; omega)
    have hdisjL : Disjoint (S.map ⟨iL, hiL_inj⟩) (Finset.univ.map ⟨jL, hjL_inj⟩) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_map.1 hx1 with ⟨u, _, rfl⟩
      rcases Finset.mem_map.1 hx2 with ⟨w, _, hw⟩
      have := congrArg Fin.val hw
      dsimp [iL, jL] at this
      omega
    have hdisjR : Disjoint (T.map ⟨iR, hiR_inj⟩) (Finset.univ.map ⟨jR, hjR_inj⟩) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_map.1 hx1 with ⟨v, _, rfl⟩
      rcases Finset.mem_map.1 hx2 with ⟨w, _, hw⟩
      have := congrArg Fin.val hw
      dsimp [iR, jR] at this
      omega
    refine ⟨S.map ⟨iL, hiL_inj⟩ ∪ Finset.univ.map ⟨jL, hjL_inj⟩,
      T.map ⟨iR, hiR_inj⟩ ∪ Finset.univ.map ⟨jR, hjR_inj⟩, ?_, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint hdisjL, Finset.card_map, Finset.card_map,
        Finset.card_univ, Fintype.card_fin, hSa]
      dsimp [dL, m]; omega
    · rw [Finset.card_union_of_disjoint hdisjR, Finset.card_map, Finset.card_map,
        Finset.card_univ, Fintype.card_fin, hTb]
      dsimp [dR, m]; omega
    · intro u hu v hv
      rcases Finset.mem_union.1 hu with hu1 | hu2
      · rcases Finset.mem_map.1 hu1 with ⟨u₀, hu₀, rfl⟩
        rcases Finset.mem_union.1 hv with hv1 | hv2
        · rcases Finset.mem_map.1 hv1 with ⟨v₀, hv₀, rfl⟩
          simp [padBiclique, iL, iR, u₀.isLt, v₀.isLt, hadj u₀ hu₀ v₀ hv₀]
        · rcases Finset.mem_map.1 hv2 with ⟨w₀, _, rfl⟩
          have hw_not : ¬ R + w₀.val < R := by omega
          simp [padBiclique, iL, jR, u₀.isLt, hw_not]
      · rcases Finset.mem_map.1 hu2 with ⟨w₀, _, rfl⟩
        have hw_not : ¬ L + w₀.val < L := by omega
        simp [padBiclique, jL, hw_not]
  · rintro ⟨S', T', hS', hT', hadj'⟩
    let S_orig : Finset (Fin L) :=
      Finset.univ.filter (fun u => (⟨u.val, by omega⟩ : Fin (L + dL)) ∈ S')
    let T_orig : Finset (Fin R) :=
      Finset.univ.filter (fun v => (⟨v.val, by omega⟩ : Fin (R + dR)) ∈ T')
    let S_pad : Finset (Fin dL) :=
      Finset.univ.filter (fun w => (⟨L + w.val, by omega⟩ : Fin (L + dL)) ∈ S')
    let T_pad : Finset (Fin dR) :=
      Finset.univ.filter (fun w => (⟨R + w.val, by omega⟩ : Fin (R + dR)) ∈ T')
    have hS_split : S'.card ≤ S_orig.card + S_pad.card := by
      have hsub : S' ⊆ (S_orig.image (fun u => ⟨u.val, by omega⟩)) ∪
          (S_pad.image (fun w => ⟨L + w.val, by omega⟩)) := by
        intro u hu
        have hu_lt := u.isLt
        by_cases hlt : u.val < L
        · apply Finset.mem_union_left
          refine Finset.mem_image.2
            ⟨⟨u.val, hlt⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, Fin.ext rfl⟩
          have heq : (⟨u.val, by omega⟩ : Fin (L + dL)) = u := Fin.ext rfl
          rwa [heq]
        · apply Finset.mem_union_right
          have hsub_lt : u.val - L < dL := by omega
          refine Finset.mem_image.2
            ⟨⟨u.val - L, hsub_lt⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, Fin.ext (by dsimp; omega)⟩
          have heq : (⟨L + (⟨u.val - L, hsub_lt⟩ : Fin dL).val, by omega⟩ : Fin (L + dL)) = u :=
            Fin.ext (by dsimp; omega)
          rw [heq]; exact hu
      calc S'.card ≤ _ := Finset.card_le_card hsub
        _ ≤ _ := Finset.card_union_le _ _
        _ ≤ S_orig.card + S_pad.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
    have hT_split : T'.card ≤ T_orig.card + T_pad.card := by
      have hsub : T' ⊆ (T_orig.image (fun v => ⟨v.val, by omega⟩)) ∪
          (T_pad.image (fun w => ⟨R + w.val, by omega⟩)) := by
        intro v hv
        have hv_lt := v.isLt
        by_cases hlt : v.val < R
        · apply Finset.mem_union_left
          refine Finset.mem_image.2
            ⟨⟨v.val, hlt⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, Fin.ext rfl⟩
          have heq : (⟨v.val, by omega⟩ : Fin (R + dR)) = v := Fin.ext rfl
          rwa [heq]
        · apply Finset.mem_union_right
          have hsub_lt : v.val - R < dR := by omega
          refine Finset.mem_image.2
            ⟨⟨v.val - R, hsub_lt⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, Fin.ext (by dsimp; omega)⟩
          have heq : (⟨R + (⟨v.val - R, hsub_lt⟩ : Fin dR).val, by omega⟩ : Fin (R + dR)) = v :=
            Fin.ext (by dsimp; omega)
          rw [heq]; exact hv
      calc T'.card ≤ _ := Finset.card_le_card hsub
        _ ≤ _ := Finset.card_union_le _ _
        _ ≤ T_orig.card + T_pad.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
    have hSpad_le : S_pad.card ≤ dL :=
      (Finset.card_le_univ S_pad).trans (by simp [Fintype.card_fin])
    have hTpad_le : T_pad.card ≤ dR :=
      (Finset.card_le_univ T_pad).trans (by simp [Fintype.card_fin])
    have ha_le : a ≤ S_orig.card := by omega
    have hb_le : b ≤ T_orig.card := by omega
    obtain ⟨S, hSsub, hSa⟩ := Finset.exists_subset_card_eq ha_le
    obtain ⟨T, hTsub, hTb⟩ := Finset.exists_subset_card_eq hb_le
    refine ⟨S, T, hSa, hTb, fun u hu v hv => ?_⟩
    have hu' := (Finset.mem_filter.1 (hSsub hu)).2
    have hv' := (Finset.mem_filter.1 (hTsub hv)).2
    have h := hadj' ⟨u.val, by omega⟩ hu' ⟨v.val, by omega⟩ hv'
    simpa [padBiclique, u.isLt, v.isLt] using h

/-- Naive bipartite doubling of a simple graph `G`: left copy `Fin N`, right copy `Fin N`,
connecting `(u, v)` iff `u = v` or `G.adj u v = true`. -/
def naiveBipartiteDouble {N : ℕ} (G : SimpleGraphSpec N) : BipartiteGraphSpec N N where
  adj u v := decide (u = v) || G.adj u v

/-- Concrete `K_{3,3}` graph on `6` vertices (`{0, 1, 2}` vs. `{3, 4, 5}`). -/
def k33Graph : SimpleGraphSpec 6 where
  adj u v := decide (u.val < 3) != decide (v.val < 3)
  symm u v := by cases h1 : decide (u.val < 3) <;> cases h2 : decide (v.val < 3) <;> rfl
  irrefl u := by cases decide (u.val < 3) <;> rfl

/-- **Concrete `K_{3,3}` Negative Control (`naiveBipartiteDouble_k33_fails`):**
`K_{3,3}` has no `3`-clique, yet `naiveBipartiteDouble k33Graph` contains a balanced `K_{3,3}`
biclique (`({0, 1, 2}, {3, 4, 5})`), demonstrating why naive bipartite doubling fails soundness. -/
theorem naiveBipartiteDouble_k33_fails :
    ¬ HasClique k33Graph 3 ∧ HasBalancedBiclique (naiveBipartiteDouble k33Graph) 3 := by
  decide

/-! ## Section 2: Reed–Solomon Threshold Bipartite Graphs (`RS(F, 2)` and `RS(5, 2)`) -/

/-- Evaluate polynomial coefficients `a : Fin (d + 1) → F` at `x : F`: `∑ j, a j * x ^ j.val`. -/
def evalRS {F : Type} [Semiring F] {d : ℕ} (a : Fin (d + 1) → F) (x : F) : F :=
  ∑ j : Fin (d + 1), a j * x ^ j.val

/-- Reed–Solomon threshold bipartite graph over finite field `F` of degree `d`:
left vertices are points `(x, y) : F × F`, right vertices are polynomials `a : Fin (d + 1) → F`,
and `(x, y) ~ a` iff `evalRS a x = y`. -/
noncomputable def rsBipartiteGraph (F : Type) [Field F] [Fintype F] [DecidableEq F] (d : ℕ) :
    BipartiteGraphSpec (Fintype.card (F × F)) (Fintype.card (Fin (d + 1) → F)) where
  adj u v :=
    let pt := (Fintype.equivFin (F × F)).symm u
    let poly := (Fintype.equivFin (Fin (d + 1) → F)).symm v
    decide (evalRS poly pt.1 = pt.2)

/-- Explicit polynomial coefficients `a₀ + a₁ X + a₂ X²` passing through `(x₁, y₁)` and `(x₂, y₂)`
with free quadratic coefficient `a₂ : F` (`x₁ ≠ x₂`). -/
noncomputable def rs2Interpolate {F : Type} [Field F] (x₁ y₁ x₂ y₂ a₂ : F) : Fin 3 → F :=
  let b₁ := ((y₁ - a₂ * x₁ ^ 2) - (y₂ - a₂ * x₂ ^ 2)) * (x₁ - x₂)⁻¹
  let b₀ := (y₁ - a₂ * x₁ ^ 2) - b₁ * x₁
  ![b₀, b₁, a₂]

private theorem evalRS_two {F : Type} [Semiring F] (a : Fin 3 → F) (x : F) :
    evalRS a x = a 0 + a 1 * x + a 2 * x ^ 2 := by
  dsimp [evalRS]
  simp [Fin.sum_univ_three]

/-- Evaluating `rs2Interpolate` at `x₁` and `x₂` recovers `y₁` and `y₂` when `x₁ ≠ x₂`. -/
theorem evalRS_rs2Interpolate {F : Type} [Field F] {x₁ x₂ : F} (hx : x₁ ≠ x₂)
    (y₁ y₂ a₂ : F) :
    evalRS (rs2Interpolate x₁ y₁ x₂ y₂ a₂) x₁ = y₁ ∧
    evalRS (rs2Interpolate x₁ y₁ x₂ y₂ a₂) x₂ = y₂ := by
  have hne : x₁ - x₂ ≠ 0 := sub_ne_zero.2 hx
  rw [evalRS_two, evalRS_two]
  dsimp [rs2Interpolate]
  constructor
  · field_simp [hne]; ring
  · field_simp [hne]; ring

/-- Uniqueness of quadratic interpolation at two points once the quadratic coefficient `a₂` is fixed. -/
theorem rs2_eq_rs2Interpolate {F : Type} [Field F] {x₁ x₂ : F} (hx : x₁ ≠ x₂)
    {y₁ y₂ : F} {a : Fin 3 → F} (h₁ : evalRS a x₁ = y₁) (h₂ : evalRS a x₂ = y₂) :
    a = rs2Interpolate x₁ y₁ x₂ y₂ (a 2) := by
  have hne : x₁ - x₂ ≠ 0 := sub_ne_zero.2 hx
  rw [evalRS_two] at h₁ h₂
  have hb₁ : a 1 = ((y₁ - a 2 * x₁ ^ 2) - (y₂ - a 2 * x₂ ^ 2)) * (x₁ - x₂)⁻¹ := by
    have hsub : a 1 * (x₁ - x₂) = (y₁ - a 2 * x₁ ^ 2) - (y₂ - a 2 * x₂ ^ 2) := by
      calc a 1 * (x₁ - x₂)
          = (a 0 + a 1 * x₁ + a 2 * x₁ ^ 2 - a 2 * x₁ ^ 2) -
              (a 0 + a 1 * x₂ + a 2 * x₂ ^ 2 - a 2 * x₂ ^ 2) := by ring
        _ = (y₁ - a 2 * x₁ ^ 2) - (y₂ - a 2 * x₂ ^ 2) := by rw [h₁, h₂]
    calc a 1 = (a 1 * (x₁ - x₂)) * (x₁ - x₂)⁻¹ := by field_simp [hne]
      _ = ((y₁ - a 2 * x₁ ^ 2) - (y₂ - a 2 * x₂ ^ 2)) * (x₁ - x₂)⁻¹ := by rw [hsub]
  have hb₀ : a 0 = (y₁ - a 2 * x₁ ^ 2) -
      (((y₁ - a 2 * x₁ ^ 2) - (y₂ - a 2 * x₂ ^ 2)) * (x₁ - x₂)⁻¹) * x₁ := by
    rw [← hb₁]
    calc a 0 = (a 0 + a 1 * x₁ + a 2 * x₁ ^ 2) - a 2 * x₁ ^ 2 - a 1 * x₁ := by ring
      _ = (y₁ - a 2 * x₁ ^ 2) - a 1 * x₁ := by rw [h₁]
  ext j
  fin_cases j <;> simp [rs2Interpolate, hb₀, hb₁]

/-- **Reed–Solomon Degree-`2` Pair Common-Neighbor Exact Count (`rs2_two_distinct_x_common_count`):**
Over any finite field `F`, any two left vertices `(x₁, y₁)` and `(x₂, y₂)` with `x₁ ≠ x₂` have
**exactly `|F|`** common right neighbors in `rsBipartiteGraph F 2`. -/
theorem rs2_two_distinct_x_common_count {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {u₁ u₂ : Fin (Fintype.card (F × F))}
    (hx : ((Fintype.equivFin (F × F)).symm u₁).1 ≠ ((Fintype.equivFin (F × F)).symm u₂).1) :
    (commonRightNeighbors (rsBipartiteGraph F 2) {u₁, u₂}).card = Fintype.card F := by
  let p₁ := (Fintype.equivFin (F × F)).symm u₁
  let p₂ := (Fintype.equivFin (F × F)).symm u₂
  let lift : F → Fin (Fintype.card (Fin 3 → F)) :=
    fun a₂ => Fintype.equivFin (Fin 3 → F) (rs2Interpolate p₁.1 p₁.2 p₂.1 p₂.2 a₂)
  have hlift_inj : Function.Injective lift := by
    intro a₂ b₂ hab
    have hpoly := (Fintype.equivFin (Fin 3 → F)).injective hab
    have h2 := congrFun hpoly 2
    simpa [rs2Interpolate] using h2
  have himg : commonRightNeighbors (rsBipartiteGraph F 2) {u₁, u₂} = Finset.univ.image lift := by
    ext v
    simp only [mem_commonRightNeighbors, Finset.mem_insert, Finset.mem_singleton,
      forall_eq_or_imp, forall_eq, rsBipartiteGraph, Finset.mem_image, Finset.mem_univ, true_and]
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨hv₁, hv₂⟩
      let a := (Fintype.equivFin (Fin 3 → F)).symm v
      refine ⟨a 2, ?_⟩
      dsimp [lift]
      rw [← rs2_eq_rs2Interpolate hx hv₁ hv₂]
      exact (Fintype.equivFin (Fin 3 → F)).apply_symm_apply v
    · rintro ⟨a₂, rfl⟩
      dsimp [lift]
      rw [(Fintype.equivFin (Fin 3 → F)).symm_apply_apply]
      exact evalRS_rs2Interpolate hx p₁.2 p₂.2 a₂
  rw [himg, Finset.card_image_of_injective _ hlift_inj, Finset.card_univ]

/-- **Reed–Solomon Degree-`2` Same-`x` Collision (`rs2_same_x_common_zero`):**
Two distinct left vertices with the same `x`-coordinate share `0` common right neighbors. -/
theorem rs2_same_x_common_zero {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {u₁ u₂ : Fin (Fintype.card (F × F))} (hne : u₁ ≠ u₂)
    (hx : ((Fintype.equivFin (F × F)).symm u₁).1 = ((Fintype.equivFin (F × F)).symm u₂).1) :
    (commonRightNeighbors (rsBipartiteGraph F 2) {u₁, u₂}).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro v hv
  simp only [mem_commonRightNeighbors, Finset.mem_insert, Finset.mem_singleton,
    forall_eq_or_imp, forall_eq, rsBipartiteGraph, decide_eq_true_eq] at hv
  have hy : ((Fintype.equivFin (F × F)).symm u₁).2 = ((Fintype.equivFin (F × F)).symm u₂).2 := by
    rw [← hv.1, ← hv.2, hx]
  have hp : (Fintype.equivFin (F × F)).symm u₁ = (Fintype.equivFin (F × F)).symm u₂ :=
    Prod.ext hx hy
  exact hne ((Fintype.equivFin (F × F)).symm.injective hp)

/-- **Reed–Solomon Degree-`2` Three-Point Uniqueness (`rs2_three_distinct_common_le_one`):**
Any three pairwise distinct left vertices in `rsBipartiteGraph F 2` share at most `1` neighbor. -/
theorem rs2_three_distinct_common_le_one {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {u₁ u₂ u₃ : Fin (Fintype.card (F × F))}
    (h₁₂ : u₁ ≠ u₂) (h₁₃ : u₁ ≠ u₃) (h₂₃ : u₂ ≠ u₃) :
    (commonRightNeighbors (rsBipartiteGraph F 2) {u₁, u₂, u₃}).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro v hv w hw
  simp only [mem_commonRightNeighbors, Finset.mem_insert, Finset.mem_singleton,
    forall_eq_or_imp, forall_eq, rsBipartiteGraph, decide_eq_true_eq] at hv hw
  let p₁ := (Fintype.equivFin (F × F)).symm u₁
  let p₂ := (Fintype.equivFin (F × F)).symm u₂
  let p₃ := (Fintype.equivFin (F × F)).symm u₃
  have hx₁₂ : p₁.1 ≠ p₂.1 := fun heq => by
    have hy : p₁.2 = p₂.2 := by rw [← hv.1, ← hv.2.1, heq]
    exact h₁₂ ((Fintype.equivFin (F × F)).symm.injective (Prod.ext heq hy))
  have hx₁₃ : p₁.1 ≠ p₃.1 := fun heq => by
    have hy : p₁.2 = p₃.2 := by rw [← hv.1, ← hv.2.2, heq]
    exact h₁₃ ((Fintype.equivFin (F × F)).symm.injective (Prod.ext heq hy))
  have hx₂₃ : p₂.1 ≠ p₃.1 := fun heq => by
    have hy : p₂.2 = p₃.2 := by rw [← hv.2.1, ← hv.2.2, heq]
    exact h₂₃ ((Fintype.equivFin (F × F)).symm.injective (Prod.ext heq hy))
  let a := (Fintype.equivFin (Fin 3 → F)).symm v
  let b := (Fintype.equivFin (Fin 3 → F)).symm w
  have ha₁ : evalRS a p₁.1 = p₁.2 := hv.1
  have ha₂ : evalRS a p₂.1 = p₂.2 := hv.2.1
  have ha₃ : evalRS a p₃.1 = p₃.2 := hv.2.2
  have hb₁ : evalRS b p₁.1 = p₁.2 := hw.1
  have hb₂ : evalRS b p₂.1 = p₂.2 := hw.2.1
  have hb₃ : evalRS b p₃.1 = p₃.2 := hw.2.2
  let c₀ := a 0 - b 0
  let c₁ := a 1 - b 1
  let c₂ := a 2 - b 2
  have hz₁ : c₀ + c₁ * p₁.1 + c₂ * p₁.1 ^ 2 = 0 := by
    rw [evalRS_two] at ha₁ hb₁
    have : (a 0 + a 1 * p₁.1 + a 2 * p₁.1 ^ 2) -
        (b 0 + b 1 * p₁.1 + b 2 * p₁.1 ^ 2) = 0 := by rw [ha₁, hb₁, sub_self]
    convert this using 1; dsimp [c₀, c₁, c₂]; ring
  have hz₂ : c₀ + c₁ * p₂.1 + c₂ * p₂.1 ^ 2 = 0 := by
    rw [evalRS_two] at ha₂ hb₂
    have : (a 0 + a 1 * p₂.1 + a 2 * p₂.1 ^ 2) -
        (b 0 + b 1 * p₂.1 + b 2 * p₂.1 ^ 2) = 0 := by rw [ha₂, hb₂, sub_self]
    convert this using 1; dsimp [c₀, c₁, c₂]; ring
  have hz₃ : c₀ + c₁ * p₃.1 + c₂ * p₃.1 ^ 2 = 0 := by
    rw [evalRS_two] at ha₃ hb₃
    have : (a 0 + a 1 * p₃.1 + a 2 * p₃.1 ^ 2) -
        (b 0 + b 1 * p₃.1 + b 2 * p₃.1 ^ 2) = 0 := by rw [ha₃, hb₃, sub_self]
    convert this using 1; dsimp [c₀, c₁, c₂]; ring
  have h12_fac : (p₂.1 - p₁.1) * (c₁ + c₂ * (p₂.1 + p₁.1)) = 0 := by
    calc (p₂.1 - p₁.1) * (c₁ + c₂ * (p₂.1 + p₁.1))
        = (c₀ + c₁ * p₂.1 + c₂ * p₂.1 ^ 2) - (c₀ + c₁ * p₁.1 + c₂ * p₁.1 ^ 2) := by ring
      _ = 0 := by rw [hz₂, hz₁, sub_self]
  have h13_fac : (p₃.1 - p₁.1) * (c₁ + c₂ * (p₃.1 + p₁.1)) = 0 := by
    calc (p₃.1 - p₁.1) * (c₁ + c₂ * (p₃.1 + p₁.1))
        = (c₀ + c₁ * p₃.1 + c₂ * p₃.1 ^ 2) - (c₀ + c₁ * p₁.1 + c₂ * p₁.1 ^ 2) := by ring
      _ = 0 := by rw [hz₃, hz₁, sub_self]
  have h21_nz : p₂.1 - p₁.1 ≠ 0 := sub_ne_zero.2 hx₁₂.symm
  have h31_nz : p₃.1 - p₁.1 ≠ 0 := sub_ne_zero.2 hx₁₃.symm
  have hlin₁₂ : c₁ + c₂ * (p₂.1 + p₁.1) = 0 := (mul_eq_zero.1 h12_fac).resolve_left h21_nz
  have hlin₁₃ : c₁ + c₂ * (p₃.1 + p₁.1) = 0 := (mul_eq_zero.1 h13_fac).resolve_left h31_nz
  have h23_fac : c₂ * (p₃.1 - p₂.1) = 0 := by
    calc c₂ * (p₃.1 - p₂.1)
        = (c₁ + c₂ * (p₃.1 + p₁.1)) - (c₁ + c₂ * (p₂.1 + p₁.1)) := by ring
      _ = 0 := by rw [hlin₁₃, hlin₁₂, sub_self]
  have hc₂ : c₂ = 0 := (mul_eq_zero.1 h23_fac).resolve_right (sub_ne_zero.2 hx₂₃.symm)
  have hc₁ : c₁ = 0 := by rw [hc₂, zero_mul, add_zero] at hlin₁₂; exact hlin₁₂
  have hc₀ : c₀ = 0 := by rw [hc₁, hc₂, zero_mul, zero_mul, add_zero, add_zero] at hz₁; exact hz₁
  have hab : a = b := by
    ext j
    fin_cases j
    · exact sub_eq_zero.1 hc₀
    · exact sub_eq_zero.1 hc₁
    · exact sub_eq_zero.1 hc₂
  exact (Fintype.equivFin (Fin 3 → F)).symm.injective hab

/-- Computable `RS(q = 5, d = 2)` bipartite graph (`Fin 25` against `Fin 125`):
left `u` encodes `(u / 5, u % 5)`, right `v` encodes `(a₀, a₁, a₂) ∈ Fin 5³`. -/
def rs52Graph : BipartiteGraphSpec 25 125 where
  adj u v :=
    let x := u.val / 5
    let y := u.val % 5
    let a₀ := v.val % 5
    let a₁ := (v.val / 5) % 5
    let a₂ := (v.val / 25) % 5
    decide ((a₀ + a₁ * x + a₂ * x * x) % 5 == y)

/-- Common neighbors of two left vertices in `rs52Graph` as an explicit filtered list. -/
def rs52Common2 (u₁ u₂ : Fin 25) : List (Fin 125) :=
  (List.finRange 125).filter (fun v => rs52Graph.adj u₁ v && rs52Graph.adj u₂ v)

/-- Common neighbors of three left vertices in `rs52Graph` filtered through `rs52Common2`. -/
def rs52Common3 (u₁ u₂ u₃ : Fin 25) : List (Fin 125) :=
  (rs52Common2 u₁ u₂).filter (fun v => rs52Graph.adj u₃ v)

/-- **Concrete `RS(q = 5, d = 2)` `decide` Witness (`rs52_threshold_witness`):**
Verified choice-free by kernel `decide`: every pair with distinct `x` shares `5` neighbors,
every triple of distinct left vertices shares `≤ 1` neighbor, and concrete representatives
demonstrate `5` vs `1` vs `0`. -/
theorem rs52_threshold_witness :
    (∀ u₁ u₂ : Fin 25, u₁.val / 5 ≠ u₂.val / 5 → (rs52Common2 u₁ u₂).length = 5) ∧
    (∀ u₁ u₂ u₃ : Fin 25, u₁ ≠ u₂ → u₁ ≠ u₃ → u₂ ≠ u₃ → (rs52Common3 u₁ u₂ u₃).length ≤ 1) ∧
    (rs52Common2 ⟨0, by decide⟩ ⟨6, by decide⟩).length = 5 ∧
    (rs52Common3 ⟨0, by decide⟩ ⟨6, by decide⟩ ⟨14, by decide⟩).length = 1 ∧
    (rs52Common2 ⟨0, by decide⟩ ⟨1, by decide⟩).length = 0 := by
  decide

/-! ## Section 3: Paley Bipartite Graphs & Weil Character-Sum Thresholds -/

/-- Paley bipartite graph over `ZMod q` (for prime `q`): `x ~ y` iff `y - x` is a nonzero
square in `ZMod q` (`quadraticChar (ZMod q) (y - x) = 1`). -/
noncomputable def paleyBipartite (q : ℕ) [Fact q.Prime] : BipartiteGraphSpec q q where
  adj x y := decide (quadraticChar (ZMod q) ((y : ZMod q) - (x : ZMod q)) = 1)

/-- Computable square-residue indicator in `Fin q` for fast `decide` witnesses. -/
def isNonzeroSquareMod (q : ℕ) (r : ℕ) : Bool :=
  r % q != 0 && (List.finRange q).any (fun z => (z.val * z.val) % q == r % q)

/-- Computable Paley bipartite adjacency over `Fin q` for concrete `decide` checks. -/
def paleyFinBipartite (q : ℕ) : BipartiteGraphSpec q q where
  adj x y := isNonzeroSquareMod q ((y.val + q - x.val) % q)

-- Auxiliary bijection mapping `y ≠ b` in a field `F` to `(y - a) * (y - b)⁻¹ ∈ F \ {1}` (`a ≠ b`).
private noncomputable def jacobsthalRatio {F : Type} [Field F] (a b y : F) : F :=
  (y - a) * (y - b)⁻¹

private theorem jacobsthalRatio_ne_one {F : Type} [Field F] {a b y : F}
    (hab : a ≠ b) (hy : y ≠ b) : jacobsthalRatio a b y ≠ 1 := by
  intro h
  have hyb : y - b ≠ 0 := sub_ne_zero.2 hy
  have h1 : y - a = y - b := by
    calc y - a = (y - a) * (y - b)⁻¹ * (y - b) := by field_simp [hyb]
      _ = 1 * (y - b) := by rw [show (y - a) * (y - b)⁻¹ = jacobsthalRatio a b y from rfl, h]
      _ = y - b := one_mul _
  exact hab (by linear_combination -h1)

private theorem jacobsthalRatio_inj {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {a b : F} (hab : a ≠ b) :
    ∀ y₁ ∈ (Finset.univ : Finset F).erase b,
      ∀ y₂ ∈ (Finset.univ : Finset F).erase b,
        jacobsthalRatio a b y₁ = jacobsthalRatio a b y₂ → y₁ = y₂ := by
  intro y₁ hy₁ y₂ hy₂ h
  have h1b : y₁ - b ≠ 0 := sub_ne_zero.2 (Finset.mem_erase.1 hy₁).1
  have h2b : y₂ - b ≠ 0 := sub_ne_zero.2 (Finset.mem_erase.1 hy₂).1
  have hcross : (y₁ - a) * (y₂ - b) = (y₂ - a) * (y₁ - b) := by
    have h0 : jacobsthalRatio a b y₁ * (y₁ - b) * (y₂ - b) =
        jacobsthalRatio a b y₂ * (y₁ - b) * (y₂ - b) := by rw [h]
    dsimp [jacobsthalRatio] at h0
    field_simp [h1b, h2b] at h0
    linear_combination h0
  have hfac : (y₁ - y₂) * (b - a) = 0 := by linear_combination -hcross
  have hba : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  exact sub_eq_zero.1 ((mul_eq_zero.1 hfac).resolve_right hba)

private theorem jacobsthalRatio_surj {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {a b : F} (hab : a ≠ b) :
    ∀ t ∈ (Finset.univ : Finset F).erase 1,
      ∃ y ∈ (Finset.univ : Finset F).erase b, jacobsthalRatio a b y = t := by
  intro t ht
  have ht1 : t ≠ 1 := (Finset.mem_erase.1 ht).1
  have htnz : t - 1 ≠ 0 := sub_ne_zero.2 ht1
  let y := (t * b - a) * (t - 1)⁻¹
  have hyb : y ≠ b := by
    intro h
    have h1 : t * b - a = b * (t - 1) := by
      calc t * b - a = y * (t - 1) := by dsimp [y]; field_simp [htnz]
        _ = b * (t - 1) := by rw [h]
    exact hab (by linear_combination -h1)
  refine ⟨y, Finset.mem_erase.2 ⟨hyb, Finset.mem_univ _⟩, ?_⟩
  have hba : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  have hyb_eq : y - b = (b - a) * (t - 1)⁻¹ := by dsimp [y]; field_simp [htnz]; ring
  have hya_eq : y - a = t * (b - a) * (t - 1)⁻¹ := by dsimp [y]; field_simp [htnz]; ring
  rw [jacobsthalRatio, hya_eq, hyb_eq]
  field_simp [htnz, hba]

/-- **Unconditional Degree-`2` Jacobsthal Character-Sum Identity (`paley_jacobsthal_sum`):**
For any finite field `F` with `ringChar F ≠ 2` and distinct `a ≠ b : F`,
`∑ y : F, quadraticChar F ((y - a) * (y - b)) = -1`. -/
theorem paley_jacobsthal_sum {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {a b : F} (hab : a ≠ b) :
    ∑ y : F, quadraticChar F ((y - a) * (y - b)) = -1 := by
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset F)
    (fun y => quadraticChar F ((y - a) * (y - b))) (Finset.mem_univ b)
  have hb0 : quadraticChar F ((b - a) * (b - b)) = 0 := by
    rw [sub_self, mul_zero, quadraticChar_zero]
  rw [hb0, zero_add] at hsplit
  rw [← hsplit]
  have hterm : ∀ y ∈ (Finset.univ : Finset F).erase b,
      quadraticChar F ((y - a) * (y - b)) = quadraticChar F (jacobsthalRatio a b y) := by
    intro y hy
    have hyb : y ≠ b := (Finset.mem_erase.1 hy).1
    have hynz : y - b ≠ 0 := sub_ne_zero.2 hyb
    have hid : (y - a) * (y - b) = jacobsthalRatio a b y * (y - b) ^ 2 := by
      dsimp [jacobsthalRatio]; field_simp [hynz]
    rw [hid, map_mul, quadraticChar_sq_one' hynz, mul_one]
  rw [Finset.sum_congr rfl hterm]
  have hbij :
      (∑ y ∈ (Finset.univ : Finset F).erase b, quadraticChar F (jacobsthalRatio a b y)) =
        ∑ t ∈ (Finset.univ : Finset F).erase 1, quadraticChar F t := by
    refine Finset.sum_bij (s := (Finset.univ : Finset F).erase b)
      (t := (Finset.univ : Finset F).erase 1)
      (fun y _ => jacobsthalRatio a b y)
      (fun y hy => Finset.mem_erase.2 ⟨jacobsthalRatio_ne_one hab (Finset.mem_erase.1 hy).1,
        Finset.mem_univ _⟩)
      (jacobsthalRatio_inj hab)
      (fun t ht => let ⟨y, hy, h⟩ := jacobsthalRatio_surj hab t ht; ⟨y, hy, h⟩)
      (fun _ _ => rfl)
  rw [hbij]
  have hsum1 := Finset.add_sum_erase (Finset.univ : Finset F) (fun t => quadraticChar F t)
    (Finset.mem_univ (1 : F))
  have htot := quadraticChar_sum_zero hF
  have h1 : quadraticChar F (1 : F) = 1 := map_one _
  omega

/-- Auxiliary indicator product `∏ x ∈ S, (1 + χ(y - x))` in `ZMod q`. -/
noncomputable def paleyProd {q : ℕ} [Fact q.Prime] (S : Finset (Fin q)) (y : Fin q) : ℤ :=
  ∏ x ∈ S, (1 + quadraticChar (ZMod q) ((y : ZMod q) - (x : ZMod q)))

private theorem paleyProd_eq_pow_of_mem {q : ℕ} [Fact q.Prime] {S : Finset (Fin q)} {y : Fin q}
    (_hyS : y ∉ S) (hmem : y ∈ commonRightNeighbors (paleyBipartite q) S) :
    paleyProd S y = (2 : ℤ) ^ S.card := by
  dsimp [paleyProd]
  have hterm : ∀ x ∈ S, (1 + quadraticChar (ZMod q) ((y : ZMod q) - (x : ZMod q))) = 2 := by
    intro x hx
    have h := (mem_commonRightNeighbors (paleyBipartite q) S y).1 hmem x hx
    simp only [paleyBipartite, decide_eq_true_eq] at h
    omega
  rw [Finset.prod_congr rfl hterm, Finset.prod_const]

private theorem paleyProd_eq_zero_of_not_mem {q : ℕ} [Fact q.Prime]
    {S : Finset (Fin q)} {y : Fin q}
    (hyS : y ∉ S) (hnmem : y ∉ commonRightNeighbors (paleyBipartite q) S) :
    paleyProd S y = 0 := by
  rw [mem_commonRightNeighbors] at hnmem
  push Not at hnmem
  obtain ⟨x, hxS, hxne⟩ := hnmem
  simp only [paleyBipartite] at hxne
  have hxne' : quadraticChar (ZMod q) ((y : ZMod q) - (x : ZMod q)) ≠ 1 :=
    fun h => hxne (decide_eq_true h)
  have hne0 : (y : ZMod q) - (x : ZMod q) ≠ 0 := by
    intro h0
    apply hyS
    have hyx : (y : ZMod q) = (x : ZMod q) := sub_eq_zero.1 h0
    have hfin : y = x := Fin.ext (by
      have hval := congrArg ZMod.val hyx
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt y.isLt, Nat.mod_eq_of_lt x.isLt] using hval)
    exact hfin ▸ hxS
  have hneg : quadraticChar (ZMod q) ((y : ZMod q) - (x : ZMod q)) = -1 := by
    rcases quadraticChar_dichotomy hne0 with h1 | hm1
    · exact absurd h1 hxne'
    · exact hm1
  have hzero : (1 + quadraticChar (ZMod q) ((y : ZMod q) - (x : ZMod q))) = 0 := by omega
  exact Finset.prod_eq_zero hxS hzero

private theorem paleyProd_bounds_of_mem {q : ℕ} [Fact q.Prime] {S : Finset (Fin q)} {y : Fin q} :
    0 ≤ paleyProd S y ∧ paleyProd S y ≤ (2 : ℤ) ^ S.card := by
  classical
  have hfactor : ∀ x : Fin q,
      0 ≤ 1 + quadraticChar (ZMod q) ((y : ZMod q) - (x : ZMod q)) ∧
      1 + quadraticChar (ZMod q) ((y : ZMod q) - (x : ZMod q)) ≤ 2 := by
    intro x
    by_cases h0 : (y : ZMod q) - (x : ZMod q) = 0
    · rw [h0, quadraticChar_zero]; omega
    · rcases quadraticChar_dichotomy h0 with h | h <;> omega
  dsimp [paleyProd]
  induction S using Finset.induction with
  | empty => simp
  | @insert x S hxS ih =>
      rw [Finset.prod_insert hxS, Finset.card_insert_of_notMem hxS, pow_succ']
      have hf := hfactor x
      constructor
      · exact mul_nonneg hf.1 ih.1
      · exact mul_le_mul hf.2 ih.2 ih.1 (by omega)

/-- **Unconditional Exact `2`-Vertex Paley Common-Neighbor Formula (`paley_two_common_exact`):**
For any odd prime `q` and distinct `a ≠ b : Fin q`,
`4 * |N(a) ∩ N(b)| = q - 3 - χ(a - b) - χ(b - a)`. -/
theorem paley_two_common_exact {q : ℕ} [Fact q.Prime] (hq : q ≠ 2)
    {a b : Fin q} (hab : a ≠ b) :
    4 * ((commonRightNeighbors (paleyBipartite q) {a, b}).card : ℤ) =
      (q : ℤ) - 3 - quadraticChar (ZMod q) ((a : ZMod q) - (b : ZMod q)) -
        quadraticChar (ZMod q) ((b : ZMod q) - (a : ZMod q)) := by
  have hchar : ringChar (ZMod q) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hq
  have hsum_prod : ∑ y : Fin q, paleyProd {a, b} y =
      4 * ((commonRightNeighbors (paleyBipartite q) {a, b}).card : ℤ) +
        (1 + quadraticChar (ZMod q) ((a : ZMod q) - (b : ZMod q))) +
        (1 + quadraticChar (ZMod q) ((b : ZMod q) - (a : ZMod q))) := by
    have hsplit : ∀ y : Fin q, paleyProd {a, b} y =
        (if y ∈ commonRightNeighbors (paleyBipartite q) {a, b} then (4 : ℤ) else 0) +
        (if y = a then 1 + quadraticChar (ZMod q) ((a : ZMod q) - (b : ZMod q)) else 0) +
        (if y = b then 1 + quadraticChar (ZMod q) ((b : ZMod q) - (a : ZMod q)) else 0) := by
      intro y
      by_cases hya : y = a
      · have hnot : a ∉ commonRightNeighbors (paleyBipartite q) {a, b} := by
          intro hm
          have h := (mem_commonRightNeighbors (paleyBipartite q) {a, b} a).1 hm a
            (Finset.mem_insert_self _ _)
          simp only [paleyBipartite, sub_self, quadraticChar_zero, decide_eq_true_eq] at h
          omega
        have hprod : paleyProd {a, b} a =
            1 + quadraticChar (ZMod q) ((a : ZMod q) - (b : ZMod q)) := by
          dsimp [paleyProd]
          rw [Finset.prod_pair hab, sub_self, quadraticChar_zero]
          ring
        rw [hya]
        simp [hnot, hab, hprod]
      · by_cases hyb : y = b
        · have hnot : b ∉ commonRightNeighbors (paleyBipartite q) {a, b} := by
            intro hm
            have h := (mem_commonRightNeighbors (paleyBipartite q) {a, b} b).1 hm b
              (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
            simp only [paleyBipartite, sub_self, quadraticChar_zero, decide_eq_true_eq] at h
            omega
          have hprod : paleyProd {a, b} b =
              1 + quadraticChar (ZMod q) ((b : ZMod q) - (a : ZMod q)) := by
            dsimp [paleyProd]
            rw [Finset.prod_pair hab, sub_self, quadraticChar_zero]
            ring
          rw [hyb]
          simp [hnot, hab.symm, hprod]
        · have hyS : y ∉ ({a, b} : Finset (Fin q)) := by simp [hya, hyb]
          by_cases hc : y ∈ commonRightNeighbors (paleyBipartite q) {a, b}
          · have hp := paleyProd_eq_pow_of_mem hyS hc
            rw [Finset.card_pair hab] at hp
            simp [hc, hya, hyb, hp]
          · have hp := paleyProd_eq_zero_of_not_mem hyS hc
            simp [hc, hya, hyb, hp]
    rw [Finset.sum_congr rfl (fun y _ => hsplit y)]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hexpand : ∑ y : Fin q, paleyProd {a, b} y = (q : ℤ) - 1 := by
    have hpt : ∀ y : Fin q, paleyProd {a, b} y =
        1 + quadraticChar (ZMod q) ((y : ZMod q) - (a : ZMod q)) +
          quadraticChar (ZMod q) ((y : ZMod q) - (b : ZMod q)) +
          quadraticChar (ZMod q) (((y : ZMod q) - (a : ZMod q)) *
            ((y : ZMod q) - (b : ZMod q))) := by
      intro y
      dsimp [paleyProd]
      rw [Finset.prod_pair hab, map_mul]
      ring
    rw [Finset.sum_congr rfl (fun y _ => hpt y)]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    have hq_pos : 0 < q := (Fact.out : Nat.Prime q).pos
    have : NeZero q := ⟨hq_pos.ne'⟩
    let finEquiv : Fin q ≃ ZMod q :=
      { toFun := fun y => (y : ZMod q)
        invFun := fun z => ⟨z.val, ZMod.val_lt z⟩
        left_inv := fun y => Fin.ext (by simp [ZMod.val_natCast, Nat.mod_eq_of_lt y.isLt])
        right_inv := fun z => ZMod.natCast_zmod_val z }
    have hsum_a : ∑ y : Fin q, quadraticChar (ZMod q) ((y : ZMod q) - (a : ZMod q)) = 0 := by
      change (∑ y : Fin q, quadraticChar (ZMod q) (finEquiv y - (a : ZMod q))) = 0
      rw [Fintype.sum_equiv finEquiv _ (fun z => quadraticChar (ZMod q) (z - (a : ZMod q)))
        (fun _ => rfl)]
      have hsr : ∑ z : ZMod q, quadraticChar (ZMod q) (z - (a : ZMod q)) =
          ∑ z : ZMod q, quadraticChar (ZMod q) z :=
        Fintype.sum_equiv (Equiv.subRight (a : ZMod q))
          (fun z => quadraticChar (ZMod q) (z - (a : ZMod q)))
          (fun z => quadraticChar (ZMod q) z) (fun _ => rfl)
      rw [hsr]
      exact quadraticChar_sum_zero hchar
    have hsum_b : ∑ y : Fin q, quadraticChar (ZMod q) ((y : ZMod q) - (b : ZMod q)) = 0 := by
      change (∑ y : Fin q, quadraticChar (ZMod q) (finEquiv y - (b : ZMod q))) = 0
      rw [Fintype.sum_equiv finEquiv _ (fun z => quadraticChar (ZMod q) (z - (b : ZMod q)))
        (fun _ => rfl)]
      have hsr : ∑ z : ZMod q, quadraticChar (ZMod q) (z - (b : ZMod q)) =
          ∑ z : ZMod q, quadraticChar (ZMod q) z :=
        Fintype.sum_equiv (Equiv.subRight (b : ZMod q))
          (fun z => quadraticChar (ZMod q) (z - (b : ZMod q)))
          (fun z => quadraticChar (ZMod q) z) (fun _ => rfl)
      rw [hsr]
      exact quadraticChar_sum_zero hchar
    have habZ : (a : ZMod q) ≠ (b : ZMod q) := fun h => hab (Fin.ext (by
      have hv := congrArg ZMod.val h
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] using hv))
    have hjac' : ∑ y : Fin q,
        quadraticChar (ZMod q) (((y : ZMod q) - (a : ZMod q)) * ((y : ZMod q) - (b : ZMod q))) =
        -1 := by
      change (∑ y : Fin q,
        quadraticChar (ZMod q) ((finEquiv y - (a : ZMod q)) * (finEquiv y - (b : ZMod q)))) = -1
      rw [Fintype.sum_equiv finEquiv _
        (fun z => quadraticChar (ZMod q) ((z - (a : ZMod q)) * (z - (b : ZMod q))))
        (fun _ => rfl)]
      exact paley_jacobsthal_sum hchar habZ
    rw [hsum_a, hsum_b, hjac']
    ring
  linarith

/-- **Weil Character-Sum Bound Interface (`WeilCharacterBound q k`):**
For every nonempty squarefree polynomial `∏_{x ∈ T} (Y - x)` with `1 ≤ |T| ≤ k`,
`|∑_{y ∈ ZMod q} χ(∏_{x ∈ T} (y - x))| ≤ (|T| - 1) √q`. -/
def WeilCharacterBound (q k : ℕ) [Fact q.Prime] : Prop :=
  ∀ T : Finset (Fin q), 1 ≤ T.card → T.card ≤ k →
    |(∑ y : Fin q, ∏ x ∈ T, (quadraticChar (ZMod q) ((y : ZMod q) - (x : ZMod q)) : ℝ))| ≤
      ((T.card : ℝ) - 1) * Real.sqrt (q : ℝ)

/-- Bounds on `commonRightNeighbors (paleyBipartite q) S` derived unconditionally from
`WeilCharacterBound q S.card`. -/
theorem paley_threshold_bounds {q : ℕ} [Fact q.Prime] {S : Finset (Fin q)}
    (hSpos : 1 ≤ S.card) (hweil : WeilCharacterBound q S.card) :
    (q : ℝ) / (2 : ℝ) ^ S.card - (S.card : ℝ) * Real.sqrt (q : ℝ) - (S.card : ℝ) ≤
      ((commonRightNeighbors (paleyBipartite q) S).card : ℝ) ∧
    ((commonRightNeighbors (paleyBipartite q) S).card : ℝ) ≤
      (q : ℝ) / (2 : ℝ) ^ S.card + (S.card : ℝ) * Real.sqrt (q : ℝ) := by
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ S.card := by positivity
  let sumProd : ℤ := ∑ y : Fin q, paleyProd S y
  have hsum_bounds :
      (2 : ℤ) ^ S.card * ((commonRightNeighbors (paleyBipartite q) S).card : ℤ) ≤ sumProd ∧
      sumProd ≤ (2 : ℤ) ^ S.card * ((commonRightNeighbors (paleyBipartite q) S).card : ℤ) +
        (S.card : ℤ) * (2 : ℤ) ^ S.card := by
    have hpt_lo : ∀ y : Fin q,
        (if y ∈ commonRightNeighbors (paleyBipartite q) S then (2 : ℤ) ^ S.card else 0) ≤
          paleyProd S y := by
      intro y
      by_cases hyS : y ∈ S
      · have hnot : y ∉ commonRightNeighbors (paleyBipartite q) S := by
          intro hm
          have h := (mem_commonRightNeighbors (paleyBipartite q) S y).1 hm y hyS
          simp only [paleyBipartite, sub_self, quadraticChar_zero, decide_eq_true_eq] at h
          omega
        simp [hnot, paleyProd_bounds_of_mem.1]
      · by_cases hc : y ∈ commonRightNeighbors (paleyBipartite q) S
        · simp [hc, paleyProd_eq_pow_of_mem hyS hc]
        · simp [hc, paleyProd_eq_zero_of_not_mem hyS hc]
    have hpt_hi : ∀ y : Fin q, paleyProd S y ≤
        (if y ∈ commonRightNeighbors (paleyBipartite q) S then (2 : ℤ) ^ S.card else 0) +
          (if y ∈ S then (2 : ℤ) ^ S.card else 0) := by
      intro y
      by_cases hyS : y ∈ S
      · have hnot : y ∉ commonRightNeighbors (paleyBipartite q) S := by
          intro hm
          have h := (mem_commonRightNeighbors (paleyBipartite q) S y).1 hm y hyS
          simp only [paleyBipartite, sub_self, quadraticChar_zero, decide_eq_true_eq] at h
          omega
        simp [hyS, hnot, paleyProd_bounds_of_mem.2]
      · by_cases hc : y ∈ commonRightNeighbors (paleyBipartite q) S
        · simp [hyS, hc, paleyProd_eq_pow_of_mem hyS hc]
        · simp [hyS, hc, paleyProd_eq_zero_of_not_mem hyS hc]
    constructor
    · have hle := Finset.sum_le_sum (fun y (_ : y ∈ Finset.univ) => hpt_lo y)
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_comm] at hle
      exact hle
    · have hle := Finset.sum_le_sum (fun y (_ : y ∈ Finset.univ) => hpt_hi y)
      rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.univ_inter,
        Finset.univ_inter, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
        mul_comm ((commonRightNeighbors (paleyBipartite q) S).card : ℤ)] at hle
      exact hle
  have hexpand :
      (sumProd : ℝ) = (q : ℝ) + ∑ T ∈ S.powerset.erase ∅,
        ∑ y : Fin q, ∏ x ∈ T, (quadraticChar (ZMod q) ((y : ZMod q) - (x : ZMod q)) : ℝ) := by
    have hpt : ∀ y : Fin q, (paleyProd S y : ℝ) =
        1 + ∑ T ∈ S.powerset.erase ∅,
          ∏ x ∈ T, (quadraticChar (ZMod q) ((y : ZMod q) - (x : ZMod q)) : ℝ) := by
      intro y
      dsimp [paleyProd]
      push_cast
      rw [Finset.prod_one_add]
      have hsep := Finset.add_sum_erase S.powerset
        (fun T => ∏ x ∈ T, (quadraticChar (ZMod q) ((y : ZMod q) - (x : ZMod q)) : ℝ))
        (Finset.mem_powerset.2 (Finset.empty_subset S))
      simp only [Finset.prod_empty] at hsep
      linarith
    calc (sumProd : ℝ) = ∑ y : Fin q, (paleyProd S y : ℝ) := by push_cast [sumProd]; rfl
      _ = ∑ y : Fin q, (1 + ∑ T ∈ S.powerset.erase ∅,
            ∏ x ∈ T, (quadraticChar (ZMod q) ((y : ZMod q) - (x : ZMod q)) : ℝ)) :=
          Finset.sum_congr rfl (fun y _ => hpt y)
      _ = (q : ℝ) + ∑ T ∈ S.powerset.erase ∅,
            ∑ y : Fin q, ∏ x ∈ T, (quadraticChar (ZMod q) ((y : ZMod q) - (x : ZMod q)) : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one, Finset.sum_comm]
  have herr : |(sumProd : ℝ) - (q : ℝ)| ≤ (S.card : ℝ) * (2 : ℝ) ^ S.card * Real.sqrt (q : ℝ) := by
    rw [hexpand, add_sub_cancel_left]
    have htri : |∑ T ∈ S.powerset.erase ∅,
        ∑ y : Fin q, ∏ x ∈ T, (quadraticChar (ZMod q) ((y : ZMod q) - (x : ZMod q)) : ℝ)| ≤
        ∑ T ∈ S.powerset.erase ∅,
          |∑ y : Fin q, ∏ x ∈ T, (quadraticChar (ZMod q) ((y : ZMod q) - (x : ZMod q)) : ℝ)| :=
      Finset.abs_sum_le_sum_abs _ _
    have hterm_le : ∀ T ∈ S.powerset.erase ∅,
        |∑ y : Fin q, ∏ x ∈ T, (quadraticChar (ZMod q) ((y : ZMod q) - (x : ZMod q)) : ℝ)| ≤
          (S.card : ℝ) * Real.sqrt (q : ℝ) := by
      intro T hT
      have hne : T ≠ ∅ := (Finset.mem_erase.1 hT).1
      have hsub : T ⊆ S := Finset.mem_powerset.1 (Finset.mem_erase.1 hT).2
      have hTpos : 1 ≤ T.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hne)
      have hTle : T.card ≤ S.card := Finset.card_le_card hsub
      have hw := hweil T hTpos hTle
      have hcardR : ((T.card : ℝ) - 1) ≤ (S.card : ℝ) := by
        have : (T.card : ℝ) ≤ (S.card : ℝ) := Nat.cast_le.2 hTle
        linarith
      have hsqrt_nn : 0 ≤ Real.sqrt (q : ℝ) := Real.sqrt_nonneg _
      exact hw.trans (mul_le_mul_of_nonneg_right hcardR hsqrt_nn)
    have hcard_erase : ((S.powerset.erase ∅).card : ℝ) ≤ (2 : ℝ) ^ S.card := by
      have hc : (S.powerset.erase ∅).card ≤ S.powerset.card := Finset.card_erase_le
      rw [Finset.card_powerset] at hc
      exact_mod_cast hc
    have hsum_le : ∑ T ∈ S.powerset.erase ∅,
        |∑ y : Fin q, ∏ x ∈ T, (quadraticChar (ZMod q) ((y : ZMod q) - (x : ZMod q)) : ℝ)| ≤
        ((S.powerset.erase ∅).card : ℝ) * ((S.card : ℝ) * Real.sqrt (q : ℝ)) := by
      calc ∑ T ∈ S.powerset.erase ∅, _
          ≤ ∑ _T ∈ S.powerset.erase ∅, ((S.card : ℝ) * Real.sqrt (q : ℝ)) :=
            Finset.sum_le_sum hterm_le
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hnonneg_sr : 0 ≤ (S.card : ℝ) * Real.sqrt (q : ℝ) := by positivity
    calc |∑ T ∈ S.powerset.erase ∅, _|
        ≤ _ := htri
      _ ≤ ((S.powerset.erase ∅).card : ℝ) * ((S.card : ℝ) * Real.sqrt (q : ℝ)) := hsum_le
      _ ≤ (2 : ℝ) ^ S.card * ((S.card : ℝ) * Real.sqrt (q : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard_erase hnonneg_sr
      _ = (S.card : ℝ) * (2 : ℝ) ^ S.card * Real.sqrt (q : ℝ) := by ring
  have hsum_lo : (2 : ℝ) ^ S.card * ((commonRightNeighbors (paleyBipartite q) S).card : ℝ) ≤
      (sumProd : ℝ) := by exact_mod_cast hsum_bounds.1
  have hsum_hi : (sumProd : ℝ) ≤
      (2 : ℝ) ^ S.card * ((commonRightNeighbors (paleyBipartite q) S).card : ℝ) +
        (S.card : ℝ) * (2 : ℝ) ^ S.card := by exact_mod_cast hsum_bounds.2
  have herr_lo := (abs_sub_le_iff.1 herr).2
  have herr_hi := (abs_sub_le_iff.1 herr).1
  constructor
  · have hmul : (q : ℝ) - (S.card : ℝ) * (2 : ℝ) ^ S.card * Real.sqrt (q : ℝ) -
        (S.card : ℝ) * (2 : ℝ) ^ S.card ≤
        (2 : ℝ) ^ S.card * ((commonRightNeighbors (paleyBipartite q) S).card : ℝ) := by linarith
    calc (q : ℝ) / (2 : ℝ) ^ S.card - (S.card : ℝ) * Real.sqrt (q : ℝ) - (S.card : ℝ)
        = ((q : ℝ) - (S.card : ℝ) * (2 : ℝ) ^ S.card * Real.sqrt (q : ℝ) -
            (S.card : ℝ) * (2 : ℝ) ^ S.card) / (2 : ℝ) ^ S.card := by field_simp [h2pow_pos.ne']
      _ ≤ ((2 : ℝ) ^ S.card * ((commonRightNeighbors (paleyBipartite q) S).card : ℝ)) /
            (2 : ℝ) ^ S.card := div_le_div_of_nonneg_right hmul h2pow_pos.le
      _ = _ := by field_simp [h2pow_pos.ne']
  · have hmul : (2 : ℝ) ^ S.card * ((commonRightNeighbors (paleyBipartite q) S).card : ℝ) ≤
        (q : ℝ) + (S.card : ℝ) * (2 : ℝ) ^ S.card * Real.sqrt (q : ℝ) := by linarith
    calc ((commonRightNeighbors (paleyBipartite q) S).card : ℝ)
        = ((2 : ℝ) ^ S.card * ((commonRightNeighbors (paleyBipartite q) S).card : ℝ)) /
            (2 : ℝ) ^ S.card := by field_simp [h2pow_pos.ne']
      _ ≤ ((q : ℝ) + (S.card : ℝ) * (2 : ℝ) ^ S.card * Real.sqrt (q : ℝ)) /
            (2 : ℝ) ^ S.card := div_le_div_of_nonneg_right hmul h2pow_pos.le
      _ = (q : ℝ) / (2 : ℝ) ^ S.card + (S.card : ℝ) * Real.sqrt (q : ℝ) := by
          field_simp [h2pow_pos.ne']

/-- Monotonicity of `WeilCharacterBound` in `k`. -/
theorem weilCharacterBound_mono {q k₁ k₂ : ℕ} [Fact q.Prime] (hk : k₁ ≤ k₂)
    (hw : WeilCharacterBound q k₂) : WeilCharacterBound q k₁ :=
  fun T hT1 hTle => hw T hT1 (hTle.trans hk)

/-- **Paley–Weil Threshold Separation (`paley_k_vs_k_succ_separation`):**
Whenever `WeilCharacterBound q (k + 1)` holds and `q > (4 * (k + 1) * 2 ^ (k + 1)) ^ 2`,
every `k`-subset (`k ≥ 1`) of `paleyBipartite q` has **strictly more** common neighbors than
every `(k + 1)`-subset. -/
theorem paley_k_vs_k_succ_separation {q k : ℕ} [Fact q.Prime] (hk : 1 ≤ k)
    (hweil : WeilCharacterBound q (k + 1))
    (hq : (4 * (k + 1) * 2 ^ (k + 1)) ^ 2 < q) :
    ∃ t : ℕ,
      (∀ S : Finset (Fin q), S.card = k →
        t ≤ (commonRightNeighbors (paleyBipartite q) S).card) ∧
      (∀ S' : Finset (Fin q), S'.card = k + 1 →
        (commonRightNeighbors (paleyBipartite q) S').card < t) := by
  have hsqrt_gt : ((4 * (k + 1) * 2 ^ (k + 1) : ℕ) : ℝ) < Real.sqrt (q : ℝ) := by
    rw [Real.lt_sqrt (by positivity)]
    exact_mod_cast hq
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
  have hq_gt : 4 * ((k : ℝ) + 1) * (2 : ℝ) ^ (k + 1) * Real.sqrt (q : ℝ) < (q : ℝ) := by
    have hsqrt_nn : 0 ≤ Real.sqrt (q : ℝ) := Real.sqrt_nonneg _
    have hmul : (4 * ((k : ℝ) + 1) * (2 : ℝ) ^ (k + 1)) * Real.sqrt (q : ℝ) <
        Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ) := by
      have hp : (0 : ℝ) < Real.sqrt (q : ℝ) := lt_of_le_of_lt (by positivity) hsqrt_gt
      have hcast : (4 * ((k : ℝ) + 1) * (2 : ℝ) ^ (k + 1)) =
          ((4 * (k + 1) * 2 ^ (k + 1) : ℕ) : ℝ) := by push_cast; ring
      rw [hcast]
      exact mul_lt_mul_of_pos_right hsqrt_gt hp
    rwa [Real.mul_self_sqrt (Nat.cast_nonneg q)] at hmul
  have hdiv_gt : 4 * ((k : ℝ) + 1) * Real.sqrt (q : ℝ) < (q : ℝ) / (2 : ℝ) ^ (k + 1) := by
    calc 4 * ((k : ℝ) + 1) * Real.sqrt (q : ℝ)
        = (4 * ((k : ℝ) + 1) * (2 : ℝ) ^ (k + 1) * Real.sqrt (q : ℝ)) / (2 : ℝ) ^ (k + 1) := by
          field_simp [h2pow_pos.ne']
      _ < (q : ℝ) / (2 : ℝ) ^ (k + 1) := div_lt_div_of_pos_right hq_gt h2pow_pos
  have hk_lt_sqrt : (k : ℝ) < Real.sqrt (q : ℝ) := by
    have h4 : (k : ℝ) ≤ ((4 * (k + 1) * 2 ^ (k + 1) : ℕ) : ℝ) := by
      have : k ≤ 4 * (k + 1) * 2 ^ (k + 1) := by
        have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
        nlinarith
      exact_mod_cast this
    exact lt_of_le_of_lt h4 hsqrt_gt
  let t := Nat.ceil ((q : ℝ) / (2 : ℝ) ^ (k + 1) + ((k : ℝ) + 1) * Real.sqrt (q : ℝ)) + 1
  refine ⟨t, ?_, ?_⟩
  · intro S hScard
    have hlo := (paley_threshold_bounds (hScard ▸ hk)
      (weilCharacterBound_mono (hScard ▸ Nat.le_succ k) hweil)).1
    rw [hScard] at hlo
    have h2k : (q : ℝ) / (2 : ℝ) ^ k = 2 * ((q : ℝ) / (2 : ℝ) ^ (k + 1)) := by
      rw [pow_succ]; field_simp
    rw [h2k] at hlo
    have ht_le : (t : ℝ) ≤ (q : ℝ) / (2 : ℝ) ^ (k + 1) + ((k : ℝ) + 1) * Real.sqrt (q : ℝ) + 2 := by
      dsimp [t]
      have hc := Nat.ceil_lt_add_one (by positivity :
        0 ≤ (q : ℝ) / (2 : ℝ) ^ (k + 1) + ((k : ℝ) + 1) * Real.sqrt (q : ℝ))
      push_cast
      linarith
    have hcmp : (t : ℝ) ≤ ((commonRightNeighbors (paleyBipartite q) S).card : ℝ) := by
      have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (q : ℝ) := by
        linarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk]
      have hk2_le : (k : ℝ) + 2 ≤ 3 * Real.sqrt (q : ℝ) := by nlinarith
      have hexp1 : 4 * ((k : ℝ) + 1) * Real.sqrt (q : ℝ) =
          4 * (k : ℝ) * Real.sqrt (q : ℝ) + 4 * Real.sqrt (q : ℝ) := by ring
      have hexp2 : ((k : ℝ) + 1) * Real.sqrt (q : ℝ) =
          (k : ℝ) * Real.sqrt (q : ℝ) + Real.sqrt (q : ℝ) := by ring
      rw [hexp1] at hdiv_gt
      rw [hexp2] at ht_le
      have hks_nn : 0 ≤ (k : ℝ) * Real.sqrt (q : ℝ) := by positivity
      linarith
    exact_mod_cast hcmp
  · intro S' hS'card
    have hhi := (paley_threshold_bounds (hS'card ▸ (by omega : 1 ≤ k + 1))
      (weilCharacterBound_mono (hS'card ▸ le_rfl) hweil)).2
    rw [hS'card] at hhi
    push_cast at hhi
    have hceil : (q : ℝ) / (2 : ℝ) ^ (k + 1) + ((k : ℝ) + 1) * Real.sqrt (q : ℝ) ≤
        (Nat.ceil ((q : ℝ) / (2 : ℝ) ^ (k + 1) + ((k : ℝ) + 1) * Real.sqrt (q : ℝ)) : ℝ) :=
      Nat.le_ceil _
    have hlt : ((commonRightNeighbors (paleyBipartite q) S').card : ℝ) < (t : ℝ) := by
      dsimp [t]
      push_cast
      linarith
    exact_mod_cast hlt

/-- Common neighbor count of `{a, b}` in `paleyFinBipartite q`. -/
def paleyPairCommonCount (q : ℕ) (a b : Fin q) : ℕ :=
  ((List.finRange q).filter (fun y =>
    (paleyFinBipartite q).adj a y && (paleyFinBipartite q).adj b y)).length

/-- Single-vertex degree in `paleyFinBipartite q`. -/
def paleyDegCount (q : ℕ) (a : Fin q) : ℕ :=
  ((List.finRange q).filter (fun y => (paleyFinBipartite q).adj a y)).length

/-- **Concrete `Paley(q = 13, 17, 29)` Common-Neighbor Gaps (`paley_concrete_gap_witnesses`):**
Verified by kernel `decide`: in `paleyFinBipartite q`, every vertex has degree `(q - 1) / 2`
while every distinct pair `{a, b}` has strictly fewer common neighbors (`≤ 3` for `q = 13`,
`≤ 4` for `q = 17`, `≤ 7` for `q = 29`). -/
theorem paley_concrete_gap_witnesses :
    ((∀ a : Fin 13, paleyDegCount 13 a = 6) ∧
      (∀ a b : Fin 13, a ≠ b → paleyPairCommonCount 13 a b ∈ ([2, 3] : List ℕ))) ∧
    ((∀ a : Fin 17, paleyDegCount 17 a = 8) ∧
      (∀ a b : Fin 17, a ≠ b → paleyPairCommonCount 17 a b ∈ ([3, 4] : List ℕ))) ∧
    ((∀ a : Fin 29, paleyDegCount 29 a = 14) ∧
      (∀ a b : Fin 29, a ≠ b → paleyPairCommonCount 29 a b ∈ ([6, 7] : List ℕ))) := by
  decide

/-! ## Section 4: Endpoint-Edge Reduction, `W[1]`-Hardness, and `rETH` `f(k) n^{o(√k)}` -/

/-- A bipartite graph `T` on `Fin N` is `(k, t)`-threshold for `G` if every `k`-clique of `G` has
at least `t` common right neighbors in `T`, and every `(k + 1)`-subset of `Fin N` has strictly
fewer than `t` common right neighbors in `T`. -/
def IsKThreshold {N R : ℕ} (G : SimpleGraphSpec N) (T : BipartiteGraphSpec N R)
    (k t : ℕ) : Prop :=
  (∀ K : Finset (Fin N), K.card = k → (∀ u ∈ K, ∀ v ∈ K, u ≠ v → G.adj u v = true) →
    t ≤ (commonRightNeighbors T K).card) ∧
  (∀ U : Finset (Fin N), k + 1 ≤ U.card → (commonRightNeighbors T U).card < t)

/-- Edge-to-endpoint-incidence bipartite graph `edgeThresholdGraph G T`:
left vertices index `orderedEdges G`, right vertices are `Fin R`, and edge `e = (u, v)` connects
to `w` iff both endpoints `u` and `v` connect to `w` in `T`. -/
def edgeThresholdGraph {N R : ℕ} (G : SimpleGraphSpec N) (T : BipartiteGraphSpec N R) :
    BipartiteGraphSpec (orderedEdges G).length R where
  adj eIdx w :=
    let e := (orderedEdges G).get eIdx
    T.adj e.1 w && T.adj e.2 w

private theorem two_mul_choose_two (m : ℕ) : 2 * Nat.choose m 2 = m * (m - 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
      calc 2 * (Nat.choose m 2 + m) = 2 * Nat.choose m 2 + 2 * m := by ring
        _ = m * (m - 1) + 2 * m := by rw [ih]
        _ = (m + 1) * (m + 1 - 1) := by
            cases m with
            | zero => simp
            | succ m => simp; ring

private theorem choose_two_le_mono {a b : ℕ} (hab : a ≤ b) : Nat.choose a 2 ≤ Nat.choose b 2 :=
  Nat.choose_le_choose 2 hab

private theorem choose_two_strict {a b : ℕ} (hb : 2 ≤ b) (hlt : a < b) :
    Nat.choose a 2 < Nat.choose b 2 := by
  have ha1 : 2 * Nat.choose a 2 = a * (a - 1) := two_mul_choose_two a
  have hb1 : 2 * Nat.choose b 2 = b * (b - 1) := two_mul_choose_two b
  have ha_le : a ≤ b - 1 := by omega
  have ha1_le : a - 1 ≤ b - 2 := by omega
  have hmul_le : a * (a - 1) ≤ (b - 1) * (b - 2) := Nat.mul_le_mul ha_le ha1_le
  have hstrict : (b - 1) * (b - 2) < b * (b - 1) := by
    have hdiff : (b - 1) * (b - 2) + 2 * (b - 1) = b * (b - 1) := by
      zify [show 2 ≤ b by omega, show 1 ≤ b by omega]
      ring
    have : 1 ≤ b - 1 := by omega
    omega
  omega

/-- **Unconditional Endpoint-Edge Threshold Reduction (`edgeThresholdGraph_biclique_iff_clique`):**
For `k ≥ 2`, if `T` is `(k, t)`-threshold for `G`, then `G` has a `k`-clique iff
`edgeThresholdGraph G T` has a `(Nat.choose k 2, t)`-biclique. -/
theorem edgeThresholdGraph_biclique_iff_clique {N R : ℕ} (G : SimpleGraphSpec N)
    (T : BipartiteGraphSpec N R) {k t : ℕ} (hk : 2 ≤ k) (hth : IsKThreshold G T k t) :
    HasClique G k ↔ HasBiclique (edgeThresholdGraph G T) (Nat.choose k 2) t := by
  rw [hasBiclique_iff_exists_commonRight]
  constructor
  · rintro ⟨K, hKcard, hKadj⟩
    let S : Finset (Fin (orderedEdges G).length) :=
      Finset.univ.filter (fun idx =>
        let e := (orderedEdges G).get idx
        e.1 ∈ K ∧ e.2 ∈ K)
    let pairFin : Finset (Fin N × Fin N) :=
      (K ×ˢ K).filter (fun p => p.1.val < p.2.val)
    have hcard_pair : pairFin.card = Nat.choose k 2 := by
      have hcard_lt : pairFin = (K.offDiag).filter (fun p => p.1.val < p.2.val) := by
        ext ⟨u, v⟩
        simp only [pairFin, Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag]
        constructor
        · rintro ⟨⟨hu, hv⟩, hlt⟩
          exact ⟨⟨hu, hv, fun h => by subst h; exact Nat.lt_irrefl _ hlt⟩, hlt⟩
        · rintro ⟨⟨hu, hv, _⟩, hlt⟩
          exact ⟨⟨hu, hv⟩, hlt⟩
      let mirror := (K.offDiag).filter (fun p => p.2.val < p.1.val)
      have hswap : pairFin.card = mirror.card := by
        refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
        · intro ⟨u, v⟩ hp
          simp only [hcard_lt, Finset.mem_filter, Finset.mem_offDiag] at hp
          exact Finset.mem_filter.2
            ⟨Finset.mem_offDiag.2 ⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩, hp.2⟩
        · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
          have h' := Prod.ext_iff.1 h
          exact Prod.ext h'.2 h'.1
        · intro ⟨u, v⟩ hm
          simp only [mirror, Finset.mem_filter, Finset.mem_offDiag] at hm
          exact ⟨(v, u), Finset.mem_filter.2
            ⟨Finset.mem_product.2 ⟨hm.1.2.1, hm.1.1⟩, hm.2⟩, rfl⟩
      have hunion : pairFin ∪ mirror = K.offDiag := by
        ext ⟨u, v⟩
        simp only [hcard_lt, mirror, Finset.mem_union, Finset.mem_filter, Finset.mem_offDiag]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h
          rcases lt_trichotomy u.val v.val with hlt | heq | hgt
          · exact Or.inl ⟨h, hlt⟩
          · exact False.elim (h.2.2 (Fin.ext heq))
          · exact Or.inr ⟨h, hgt⟩
      have hdisj : Disjoint pairFin mirror := by
        rw [Finset.disjoint_left]
        intro ⟨u, v⟩ hp hm
        simp only [pairFin, mirror, Finset.mem_filter] at hp hm
        omega
      have hoff : K.offDiag.card = k * (k - 1) := by
        rw [Finset.offDiag_card, hKcard, Nat.mul_sub_left_distrib, mul_one]
      have h2 := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hdisj, ← hswap, hoff] at h2
      have hch := two_mul_choose_two k
      omega
    have hbijS : S.card = pairFin.card := by
      refine Finset.card_bij (fun idx _ => (orderedEdges G).get idx) ?_ ?_ ?_
      · intro idx hidx
        have hf := (Finset.mem_filter.1 hidx).2
        have hmem : (orderedEdges G).get idx ∈ orderedEdges G := List.get_mem _ _
        have he := (mem_orderedEdges_iff G _ _).1 hmem
        exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hf.1, hf.2⟩, he.1⟩
      · intro i₁ _ i₂ _ h
        exact ((List.nodup_iff_injective_get).1 (PNP.GraphKColoringCNFCore.nodup_orderedEdges G)) h
      · intro ⟨u, v⟩ hp
        have hpf := Finset.mem_filter.1 hp
        have hmemP := Finset.mem_product.1 hpf.1
        have huv : u ≠ v := fun h => by subst h; exact Nat.lt_irrefl _ hpf.2
        have hadj : G.adj u v = true := hKadj u hmemP.1 v hmemP.2 huv
        have hmemE : (u, v) ∈ orderedEdges G := (mem_orderedEdges_iff G u v).2 ⟨hpf.2, hadj⟩
        obtain ⟨idx, hget⟩ := List.mem_iff_get.1 hmemE
        exact ⟨idx, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hget]; exact hmemP⟩, hget⟩
    refine ⟨S, by rw [hbijS, hcard_pair], ?_⟩
    have hsub : commonRightNeighbors T K ⊆ commonRightNeighbors (edgeThresholdGraph G T) S := by
      intro w hw
      rw [mem_commonRightNeighbors] at hw ⊢
      intro idx hidx
      have hf := (Finset.mem_filter.1 hidx).2
      simp only [edgeThresholdGraph, Bool.and_eq_true]
      exact ⟨hw _ hf.1, hw _ hf.2⟩
    exact (hth.1 K hKcard hKadj).trans (Finset.card_le_card hsub)
  · rintro ⟨S, hScard, hTcard⟩
    let U : Finset (Fin N) :=
      S.image (fun idx => ((orderedEdges G).get idx).1) ∪
      S.image (fun idx => ((orderedEdges G).get idx).2)
    have hcomm : commonRightNeighbors (edgeThresholdGraph G T) S ⊆ commonRightNeighbors T U := by
      intro w hw
      rw [mem_commonRightNeighbors] at hw ⊢
      intro x hx
      rcases Finset.mem_union.1 hx with hx1 | hx2
      · rcases Finset.mem_image.1 hx1 with ⟨idx, hidx, rfl⟩
        have h := hw idx hidx
        simp only [edgeThresholdGraph, Bool.and_eq_true] at h
        exact h.1
      · rcases Finset.mem_image.1 hx2 with ⟨idx, hidx, rfl⟩
        have h := hw idx hidx
        simp only [edgeThresholdGraph, Bool.and_eq_true] at h
        exact h.2
    have hUcomm : t ≤ (commonRightNeighbors T U).card :=
      hTcard.trans (Finset.card_le_card hcomm)
    have hUle : U.card ≤ k := by
      by_contra hgt
      have hge : k + 1 ≤ U.card := by omega
      exact absurd hUcomm (not_le.2 (hth.2 U hge))
    let pairOf : Fin (orderedEdges G).length → Fin N × Fin N := fun idx => (orderedEdges G).get idx
    have hinj : Function.Injective pairOf :=
      (List.nodup_iff_injective_get).1 (PNP.GraphKColoringCNFCore.nodup_orderedEdges G)
    let Uedges : Finset (Fin N × Fin N) :=
      (U ×ˢ U).filter (fun p => p.1.val < p.2.val)
    have hSsub : S.image pairOf ⊆ Uedges := by
      intro p hp
      rcases Finset.mem_image.1 hp with ⟨idx, hidx, rfl⟩
      have hmem : (orderedEdges G).get idx ∈ orderedEdges G := List.get_mem _ _
      have he := (mem_orderedEdges_iff G _ _).1 hmem
      have hp1 : ((orderedEdges G).get idx).1 ∈ U :=
        Finset.mem_union_left _ (Finset.mem_image.2 ⟨idx, hidx, rfl⟩)
      have hp2 : ((orderedEdges G).get idx).2 ∈ U :=
        Finset.mem_union_right _ (Finset.mem_image.2 ⟨idx, hidx, rfl⟩)
      exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hp1, hp2⟩, he.1⟩
    have hUedges_le : Uedges.card ≤ Nat.choose U.card 2 := by
      have hcard_lt : Uedges = (U.offDiag).filter (fun p => p.1.val < p.2.val) := by
        ext ⟨u, v⟩
        simp only [Uedges, Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag]
        constructor
        · rintro ⟨⟨hu, hv⟩, hlt⟩
          exact ⟨⟨hu, hv, fun h => by subst h; exact Nat.lt_irrefl _ hlt⟩, hlt⟩
        · rintro ⟨⟨hu, hv, _⟩, hlt⟩
          exact ⟨⟨hu, hv⟩, hlt⟩
      let mirror := (U.offDiag).filter (fun p => p.2.val < p.1.val)
      have hswap : Uedges.card = mirror.card := by
        refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
        · intro ⟨u, v⟩ hp
          simp only [hcard_lt, Finset.mem_filter, Finset.mem_offDiag] at hp
          exact Finset.mem_filter.2
            ⟨Finset.mem_offDiag.2 ⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩, hp.2⟩
        · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
          have h' := Prod.ext_iff.1 h
          exact Prod.ext h'.2 h'.1
        · intro ⟨u, v⟩ hm
          simp only [mirror, Finset.mem_filter, Finset.mem_offDiag] at hm
          exact ⟨(v, u), Finset.mem_filter.2
            ⟨Finset.mem_product.2 ⟨hm.1.2.1, hm.1.1⟩, hm.2⟩, rfl⟩
      have hunion : Uedges ∪ mirror = U.offDiag := by
        ext ⟨u, v⟩
        simp only [hcard_lt, mirror, Finset.mem_union, Finset.mem_filter, Finset.mem_offDiag]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h
          rcases lt_trichotomy u.val v.val with hlt | heq | hgt
          · exact Or.inl ⟨h, hlt⟩
          · exact False.elim (h.2.2 (Fin.ext heq))
          · exact Or.inr ⟨h, hgt⟩
      have hdisj : Disjoint Uedges mirror := by
        rw [Finset.disjoint_left]
        intro ⟨u, v⟩ hp hm
        simp only [Uedges, mirror, Finset.mem_filter] at hp hm
        omega
      have hoff : U.offDiag.card = U.card * (U.card - 1) := by
        rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
      have h2 := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hdisj, ← hswap, hoff] at h2
      have hch := two_mul_choose_two U.card
      omega
    have hchoose_le : Nat.choose k 2 ≤ Uedges.card := by
      rw [← hScard, ← Finset.card_image_of_injective S hinj]
      exact Finset.card_le_card hSsub
    have hUcard : U.card = k := by
      by_contra hne
      have hlt : U.card < k := lt_of_le_of_ne hUle hne
      have hch_lt := choose_two_strict hk hlt
      omega
    have hUedges_eq : S.image pairOf = Uedges := by
      apply Finset.eq_of_subset_of_card_le hSsub
      calc Uedges.card ≤ Nat.choose U.card 2 := hUedges_le
        _ = Nat.choose k 2 := by rw [hUcard]
        _ = S.card := hScard.symm
        _ = (S.image pairOf).card := (Finset.card_image_of_injective S hinj).symm
    refine ⟨U, hUcard, fun u hu v hv huv => ?_⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huv) with hlt | hgt
    · have hp : (u, v) ∈ Uedges := Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hu, hv⟩, hlt⟩
      rw [← hUedges_eq] at hp
      rcases Finset.mem_image.1 hp with ⟨idx, _, hget⟩
      have hmem : (u, v) ∈ orderedEdges G := by
        rw [← hget]; exact List.get_mem _ _
      exact ((mem_orderedEdges_iff G u v).1 hmem).2
    · have hp : (v, u) ∈ Uedges := Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hv, hu⟩, hgt⟩
      rw [← hUedges_eq] at hp
      rcases Finset.mem_image.1 hp with ⟨idx, _, hget⟩
      have hmem : (v, u) ∈ orderedEdges G := by
        rw [← hget]; exact List.get_mem _ _
      rw [G.symm u v]
      exact ((mem_orderedEdges_iff G v u).1 hmem).2

/-- Randomized time model extending a deterministic `TimeModel`: captures bounded-error randomized
deciders (`DecidesRand`) and randomized query-list reductions (`ComputesRand`) satisfying standard
monotonicity and oracle composition laws. -/
structure RandomizedTimeModel where
  -- Underlying deterministic time model.
  Det : TimeModel
  -- Randomized decision within time `T x`.
  DecidesRand : (A : ParamProblem) → (A.Inst → ℕ) → Prop
  -- Randomized computation of a list-valued reduction within time `U x`.
  ComputesRand : {α β : Type} → (α → List β) → (α → ℕ) → Prop
  -- Every deterministic decider is a randomized decider.
  det_implies_rand : ∀ {A : ParamProblem} {T : A.Inst → ℕ}, Det.Decides A T → DecidesRand A T
  -- Weakening of randomized decision time bounds.
  decides_mono : ∀ {A : ParamProblem} {T T' : A.Inst → ℕ},
    DecidesRand A T → (∀ x, T x ≤ T' x) → DecidesRand A T'
  -- Weakening of randomized computation time bounds.
  computes_mono : ∀ {α β : Type} {f : α → List β} {U U' : α → ℕ},
    ComputesRand f U → (∀ x, U x ≤ U' x) → ComputesRand f U'
  -- Randomized oracle composition.
  oracle : ∀ {A B : ParamProblem} {f : A.Inst → List B.Inst} {U : A.Inst → ℕ}
    {T : B.Inst → ℕ}, ComputesRand f U →
    (∀ x, A.Yes x ↔ ∃ y ∈ f x, B.Yes y) → DecidesRand B T →
    DecidesRand A (fun x => U x + ((f x).map T).sum)
  -- Composition of randomized list computations.
  computes_bind : ∀ {α β γ : Type} {f : α → List β} {g : β → List γ} {U : α → ℕ} {V : β → ℕ},
    ComputesRand f U → ComputesRand g V →
    ComputesRand (fun x => (f x).flatMap g) (fun x => U x + ((f x).map V).sum)

/-- Randomized sub-exponential/exponential bound (`RandExpBound A a b T`), matching `ExpBound`. -/
abbrev RandExpBound (A : ParamProblem) (a b : ℕ) (T : A.Inst → ℕ) : Prop :=
  ExpBound A a b T

/-- `InRandTime R A a b`: `A` is decided in randomized time `2 ^ (a * n / b) poly(size)` in `R`. -/
def InRandTime (R : RandomizedTimeModel) (A : ParamProblem) (a b : ℕ) : Prop :=
  ∃ T : A.Inst → ℕ, RandExpBound A a b T ∧ R.DecidesRand A T

/-- `RandSubExp R A`: `A` is decidable in randomized sub-exponential time `2 ^ (n / b) poly` for
all `b ≥ 1`. -/
def RandSubExp (R : RandomizedTimeModel) (A : ParamProblem) : Prop :=
  ∀ b : ℕ, 1 ≤ b → InRandTime R A 1 b

/-- **Randomized Exponential Time Hypothesis (`rETH`):** `3`-SAT has no randomized sub-exponential
algorithm in `R`. Strictly stronger as an assumption than deterministic `ETH` because
deterministic algorithms embed into randomized ones (`eth_of_rETH`). -/
def rETH (R : RandomizedTimeModel) : Prop :=
  ¬ RandSubExp R (kSAT 3)

/-- Deterministic `ETH` follows immediately from `rETH` in the underlying deterministic model. -/
theorem eth_of_rETH (R : RandomizedTimeModel) : rETH R → ETH R.Det := by
  intro hrETH hsub
  apply hrETH
  intro b hb
  obtain ⟨T, hbound, hdec⟩ := hsub b hb
  exact ⟨T, hbound, R.det_implies_rand hdec⟩

/-- Randomized fixed-parameter tractability (`RandInFPTTime R A`): decidable in randomized time
`f (A.param x) * (A.size x + 1) ^ c`. -/
def RandInFPTTime (R : RandomizedTimeModel) (A : ParamProblem) : Prop :=
  ∃ (T : A.Inst → ℕ) (f : ℕ → ℕ) (c : ℕ),
    (∀ x, T x ≤ f (A.param x) * (A.size x + 1) ^ c) ∧ R.DecidesRand A T

/-- Randomized FPT reductions transfer `RandInFPTTime` backwards. -/
theorem randInFPTTime_of_fptReduction {R : RandomizedTimeModel} {A B : ParamProblem}
    (red : FPTReduction A B)
    (hf : ∃ (U : A.Inst → ℕ) (fU : ℕ → ℕ) (cu : ℕ),
      (∀ x, U x ≤ fU (A.param x) * (A.size x + 1) ^ cu) ∧ R.ComputesRand (fun x => [red.red x]) U) :
    RandInFPTTime R B → RandInFPTTime R A := by
  intro ⟨TB, fB, cB, hTB, hdecB⟩
  obtain ⟨U, fU, cu, hU, hcomp⟩ := hf
  have hdecA := R.oracle hcomp (fun x => by simp [red.correct x]) hdecB
  let F : ℕ → ℕ :=
    fun k => fU k + ((List.range (red.paramFn k + 1)).map fB).foldr max 0 * (red.sizeFn k) ^ cB
  refine ⟨fun x => U x + ([red.red x].map TB).sum, F, max cu (red.sizePow * cB), ?_, hdecA⟩
  intro x
  have hmem :
      fB (B.param (red.red x)) ∈ (List.range (red.paramFn (A.param x) + 1)).map fB :=
    List.mem_map.2
      ⟨B.param (red.red x), List.mem_range.2 (Nat.lt_succ_of_le (red.param_le x)), rfl⟩
  have hfB :
      fB (B.param (red.red x)) ≤
        ((List.range (red.paramFn (A.param x) + 1)).map fB).foldr max 0 :=
    le_foldr_max hmem
  have hs1 : 1 ≤ A.size x + 1 := Nat.succ_pos _
  have hU_pow : (A.size x + 1) ^ cu ≤ (A.size x + 1) ^ max cu (red.sizePow * cB) :=
    Nat.pow_le_pow_right hs1 (le_max_left _ _)
  have hB_pow :
      (A.size x + 1) ^ (red.sizePow * cB) ≤ (A.size x + 1) ^ max cu (red.sizePow * cB) :=
    Nat.pow_le_pow_right hs1 (le_max_right _ _)
  have hTB_bound : TB (red.red x) ≤
      ((List.range (red.paramFn (A.param x) + 1)).map fB).foldr max 0 *
        (red.sizeFn (A.param x)) ^ cB * (A.size x + 1) ^ max cu (red.sizePow * cB) := by
    calc TB (red.red x)
        ≤ fB (B.param (red.red x)) * (B.size (red.red x) + 1) ^ cB := hTB (red.red x)
      _ ≤ ((List.range (red.paramFn (A.param x) + 1)).map fB).foldr max 0 *
            (red.sizeFn (A.param x) * (A.size x + 1) ^ red.sizePow) ^ cB := by
          apply Nat.mul_le_mul hfB
          exact Nat.pow_le_pow_left (red.size_le x) cB
      _ = ((List.range (red.paramFn (A.param x) + 1)).map fB).foldr max 0 *
            (red.sizeFn (A.param x)) ^ cB * (A.size x + 1) ^ (red.sizePow * cB) := by
          rw [mul_pow, ← pow_mul]; ring
      _ ≤ ((List.range (red.paramFn (A.param x) + 1)).map fB).foldr max 0 *
            (red.sizeFn (A.param x)) ^ cB * (A.size x + 1) ^ max cu (red.sizePow * cB) :=
          Nat.mul_le_mul_left _ hB_pow
  have hUx : U x ≤ fU (A.param x) * (A.size x + 1) ^ max cu (red.sizePow * cB) :=
    (hU x).trans (Nat.mul_le_mul_left _ hU_pow)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  calc U x + TB (red.red x)
      ≤ fU (A.param x) * (A.size x + 1) ^ max cu (red.sizePow * cB) +
          ((List.range (red.paramFn (A.param x) + 1)).map fB).foldr max 0 *
            (red.sizeFn (A.param x)) ^ cB * (A.size x + 1) ^ max cu (red.sizePow * cB) :=
        Nat.add_le_add hUx hTB_bound
    _ = F (A.param x) * (A.size x + 1) ^ max cu (red.sizePow * cB) := by dsimp [F]; ring

/-- Restriction of `paleyBipartite q` to `Fin N × Fin q` whenever `N ≤ q`. -/
noncomputable def paleyRestrict {N q : ℕ} [Fact q.Prime] (hNq : N ≤ q) : BipartiteGraphSpec N q where
  adj u v := (paleyBipartite q).adj ⟨u.val, lt_of_lt_of_le u.isLt hNq⟩ v

/-- Whenever `N ≤ q`, `WeilCharacterBound q (k + 1)` holds, and `q > (4 (k + 1) 2^{k + 1})^2`,
`paleyRestrict hNq` is `(k, t)`-threshold for every graph `G` on `Fin N`. -/
theorem paleyRestrict_isKThreshold {N q k : ℕ} [Fact q.Prime] (hNq : N ≤ q) (hk : 1 ≤ k)
    (G : SimpleGraphSpec N) (hweil : WeilCharacterBound q (k + 1))
    (hq : (4 * (k + 1) * 2 ^ (k + 1)) ^ 2 < q) :
    ∃ t : ℕ, IsKThreshold G (paleyRestrict hNq) k t := by
  obtain ⟨t, hlo, hhi⟩ := paley_k_vs_k_succ_separation hk hweil hq
  let emb : Fin N ↪ Fin q := ⟨fun u => ⟨u.val, lt_of_lt_of_le u.isLt hNq⟩,
    fun _ _ h => Fin.ext (by have := congrArg (Fin.val : Fin q → ℕ) h; exact this)⟩
  have hcomm_eq : ∀ S : Finset (Fin N),
      commonRightNeighbors (paleyRestrict hNq) S =
        commonRightNeighbors (paleyBipartite q) (S.map emb) := by
    intro S
    ext v
    simp only [mem_commonRightNeighbors, paleyRestrict, Finset.mem_map]
    constructor
    · intro h w hw
      rcases hw with ⟨u, hu, rfl⟩
      exact h u hu
    · intro h u hu
      exact h (emb u) ⟨u, hu, rfl⟩
  refine ⟨t, ?_, ?_⟩
  · intro K hK _
    rw [hcomm_eq K]
    exact hlo (K.map emb) (by simpa [Finset.card_map] using hK)
  · intro U hU
    obtain ⟨U₀, hU₀sub, hU₀card⟩ := Finset.exists_subset_card_eq hU
    have hsub : commonRightNeighbors (paleyRestrict hNq) U ⊆
        commonRightNeighbors (paleyRestrict hNq) U₀ := by
      intro v hv
      rw [mem_commonRightNeighbors] at hv ⊢
      exact fun u hu => hv u (hU₀sub hu)
    have hlt := hhi (U₀.map emb) (by simpa [Finset.card_map] using hU₀card)
    rw [← hcomm_eq U₀] at hlt
    exact lt_of_le_of_lt (Finset.card_le_card hsub) hlt

/-- Threshold gadget witness for a `k`-Clique instance `(N, G, k)`. -/
structure ThresholdWitness (N : ℕ) (G : SimpleGraphSpec N) (k : ℕ) where
  -- Number of right vertices in the threshold bipartite graph.
  R : ℕ
  -- Common-neighbor separation threshold.
  t : ℕ
  -- Bipartite threshold graph on `Fin N × Fin R`.
  graph : BipartiteGraphSpec N R
  -- Verification that `graph` is `(k, t)`-threshold when `2 ≤ k`.
  isThreshold : 2 ≤ k → IsKThreshold G graph k t

/-- Convert a `k`-Clique instance `(N, G, k)` together with a threshold witness into a
balanced `k`-Biclique instance: for `k = 0` uses trivial `K_{0,0}`, for `k = 1` tests `0 < N`,
and for `2 ≤ k` uses `padBiclique (edgeThresholdGraph G W.graph) (k.choose 2) W.t`. -/
def cliqueToBicliqueViaThreshold {N : ℕ} (G : SimpleGraphSpec N) (k : ℕ)
    (W : ThresholdWitness N G k) : kBicliqueProblem.Inst :=
  if k = 0 then
    ⟨0, 0, ⟨fun _ _ => true⟩, 0⟩
  else if k = 1 then
    ⟨N, N, ⟨fun _ _ => true⟩, 1⟩
  else
    let B := edgeThresholdGraph G W.graph
    let a := Nat.choose k 2
    let b := W.t
    ⟨(orderedEdges G).length + (max a b - a), W.R + (max a b - b), padBiclique B a b, max a b⟩

private theorem orderedEdges_length_le {N : ℕ} (G : SimpleGraphSpec N) :
    (orderedEdges G).length ≤ N * N := by
  have hnodup : (orderedEdges G).Nodup := PNP.GraphKColoringCNFCore.nodup_orderedEdges G
  let toFin : Fin N × Fin N → Fin (N * N) := fun p => ⟨p.1.val * N + p.2.val, by
    have hp1 : p.1.val < N := p.1.isLt
    have hp2 : p.2.val < N := p.2.isLt
    have hmul : (p.1.val + 1) * N ≤ N * N := Nat.mul_le_mul_right N hp1
    linarith⟩
  have hinj : Function.Injective toFin := by
    intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    have hv := congrArg Fin.val h
    dsimp [toFin] at hv
    have ha : a₁.val = a₂.val := by
      have hdiv := congrArg (· / N) hv
      have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) a₁.isLt
      rw [mul_comm a₁.val N, Nat.mul_add_div hN, Nat.div_eq_of_lt b₁.isLt,
        mul_comm a₂.val N, Nat.mul_add_div hN, Nat.div_eq_of_lt b₂.isLt] at hdiv
      omega
    have hb : b₁.val = b₂.val := by
      have hmod := congrArg (· % N) hv
      rw [mul_comm a₁.val N, Nat.mul_add_mod, Nat.mod_eq_of_lt b₁.isLt,
        mul_comm a₂.val N, Nat.mul_add_mod, Nat.mod_eq_of_lt b₂.isLt] at hmod
      exact hmod
    exact Prod.ext (Fin.ext ha) (Fin.ext hb)
  have hcard : (orderedEdges G).toFinset.card ≤ N * N := by
    have hc : ((orderedEdges G).toFinset.map ⟨toFin, hinj⟩).card ≤ (Finset.univ : Finset (Fin (N * N))).card :=
      Finset.card_le_card (Finset.subset_univ _)
    simpa [Finset.card_map, Fintype.card_fin] using hc
  rwa [List.toFinset_card_of_nodup hnodup] at hcard

private theorem cliqueToBicliqueViaThreshold_zero {N : ℕ} (G : SimpleGraphSpec N)
    (W : ThresholdWitness N G 0) :
    cliqueToBicliqueViaThreshold G 0 W = ⟨0, 0, ⟨fun _ _ => true⟩, 0⟩ := rfl

private theorem cliqueToBicliqueViaThreshold_one {N : ℕ} (G : SimpleGraphSpec N)
    (W : ThresholdWitness N G 1) :
    cliqueToBicliqueViaThreshold G 1 W = ⟨N, N, ⟨fun _ _ => true⟩, 1⟩ := rfl

private theorem cliqueToBicliqueViaThreshold_ge_two {N : ℕ} (G : SimpleGraphSpec N) {k : ℕ}
    (hk : 2 ≤ k) (W : ThresholdWitness N G k) :
    cliqueToBicliqueViaThreshold G k W =
      ⟨(orderedEdges G).length + (max (Nat.choose k 2) W.t - Nat.choose k 2),
        W.R + (max (Nat.choose k 2) W.t - W.t),
        padBiclique (edgeThresholdGraph G W.graph) (Nat.choose k 2) W.t,
        max (Nat.choose k 2) W.t⟩ := by
  dsimp [cliqueToBicliqueViaThreshold]
  simp [show k ≠ 0 by omega, show k ≠ 1 by omega]

/-- Exact correctness of `cliqueToBicliqueViaThreshold` for every `N, G, k`. -/
theorem cliqueToBicliqueViaThreshold_iff {N : ℕ} (G : SimpleGraphSpec N) (k : ℕ)
    (W : ThresholdWitness N G k) :
    HasClique G k ↔ kBicliqueProblem.Yes (cliqueToBicliqueViaThreshold G k W) := by
  by_cases hk0 : k = 0
  · subst hk0
    rw [cliqueToBicliqueViaThreshold_zero]
    dsimp [kBicliqueProblem, HasBalancedBiclique, HasBiclique]
    constructor
    · intro _
      refine ⟨∅, ∅, rfl, rfl, fun u hu => by simp at hu⟩
    · intro _
      exact ⟨∅, rfl, fun u hu => by simp at hu⟩
  · by_cases hk1 : k = 1
    · subst hk1
      rw [cliqueToBicliqueViaThreshold_one]
      dsimp [kBicliqueProblem, HasBalancedBiclique, HasBiclique]
      constructor
      · rintro ⟨S, hSc, _⟩
        obtain ⟨u, _⟩ := Finset.card_pos.1 (by omega : 0 < S.card)
        exact ⟨{u}, {u}, Finset.card_singleton u, Finset.card_singleton u, fun _ _ _ _ => rfl⟩
      · rintro ⟨S, _, hSc, _, _⟩
        obtain ⟨u, _⟩ := Finset.card_pos.1 (by omega : 0 < S.card)
        exact ⟨{u}, Finset.card_singleton u, fun a ha b hb hab => by
          rw [Finset.mem_singleton.1 ha, Finset.mem_singleton.1 hb] at hab
          exact absurd rfl hab⟩
    · have hk2 : 2 ≤ k := by omega
      rw [cliqueToBicliqueViaThreshold_ge_two G hk2]
      change HasClique G k ↔
        HasBalancedBiclique (padBiclique (edgeThresholdGraph G W.graph) (Nat.choose k 2) W.t)
          (max (Nat.choose k 2) W.t)
      rw [← asymmetricToBalancedBiclique]
      exact edgeThresholdGraph_biclique_iff_clique G W.graph hk2 (W.isThreshold hk2)

/-- Bounded threshold family on `kCliqueParamProblem` instances: yields an `FPTReduction`
to `kBicliqueProblem` whenever `W.R` is bounded by `sizeFn k * poly(size)` and `W.t` is bounded
by `tBound k`. -/
structure BoundedThresholdFamily where
  -- Threshold witness for each `k`-Clique instance.
  witness : ∀ x : kCliqueParamProblem.Inst, ThresholdWitness x.1 x.2.1 x.2.2
  -- Parameter bound on `t`.
  tBound : ℕ → ℕ
  -- Upper bound proof for `W.t`.
  t_le : ∀ x, (witness x).t ≤ tBound x.2.2
  -- FPT size prefactor for `W.R`.
  sizeFn : ℕ → ℕ
  -- Polynomial degree for `W.R`.
  sizePow : ℕ
  -- Upper bound proof for `W.R`.
  R_le : ∀ x, (witness x).R + 1 ≤ sizeFn x.2.2 * (kCliqueParamProblem.size x + 1) ^ sizePow

/-- **Lin '18 `k`-Clique `≤_FPT` `k`-Biclique Reduction (`lin18ThresholdReduction`):**
Constructs a full `FPTReduction kCliqueParamProblem kBicliqueProblem` from any
`BoundedThresholdFamily`. -/
def lin18ThresholdReduction (F : BoundedThresholdFamily) :
    FPTReduction kCliqueParamProblem kBicliqueProblem where
  red x := cliqueToBicliqueViaThreshold x.2.1 x.2.2 (F.witness x)
  correct x := cliqueToBicliqueViaThreshold_iff x.2.1 x.2.2 (F.witness x)
  paramFn k := max (max k 1) (max (Nat.choose k 2) (F.tBound k))
  param_le x := by
    rcases x with ⟨N, G, k⟩
    dsimp [kCliqueParamProblem, kBicliqueProblem]
    by_cases hk0 : k = 0
    · subst hk0; rw [cliqueToBicliqueViaThreshold_zero]; exact Nat.zero_le _
    · by_cases hk1 : k = 1
      · subst hk1; rw [cliqueToBicliqueViaThreshold_one]
        exact le_trans (le_max_right _ _) (le_max_left _ _)
      · have hk2 : 2 ≤ k := by omega
        rw [cliqueToBicliqueViaThreshold_ge_two G hk2]
        exact le_trans (max_le_max (le_refl _) (F.t_le ⟨N, G, k⟩)) (le_max_right _ _)
  sizeFn k := (F.sizeFn k + F.tBound k + k * k + 3) * (F.sizeFn k + k * k + 2) +
    (F.tBound k + k * k + 1) + 2
  sizePow := 2 * F.sizePow + 2
  size_le x := by
    dsimp [kCliqueParamProblem, kBicliqueProblem]
    rcases x with ⟨N, G, k⟩
    set s := N * N + k + 1
    have hs1 : 1 ≤ s := by omega
    have hR : (F.witness ⟨N, G, k⟩).R + 1 ≤ F.sizeFn k * s ^ F.sizePow := F.R_le ⟨N, G, k⟩
    have ht : (F.witness ⟨N, G, k⟩).t ≤ F.tBound k := F.t_le ⟨N, G, k⟩
    have hch : Nat.choose k 2 ≤ k * k := by
      have h2 := two_mul_choose_two k
      have hk1 : k * (k - 1) ≤ k * k := Nat.mul_le_mul_left k (Nat.sub_le k 1)
      omega
    have hed : (orderedEdges G).length ≤ s :=
      (orderedEdges_length_le G).trans (by dsimp [s]; omega)
    have hsp1 : s ≤ s ^ (F.sizePow + 1) := by
      have := Nat.le_self_pow (by omega : F.sizePow + 1 ≠ 0) s
      simpa using this
    have hsp2 : 1 ≤ s ^ (2 * F.sizePow + 2) := Nat.one_le_pow _ _ hs1
    by_cases hk0 : k = 0
    · subst hk0
      rw [cliqueToBicliqueViaThreshold_zero]
      dsimp only
      have hC1 : 1 ≤ (F.sizeFn 0 + F.tBound 0 + 0 * 0 + 3) * (F.sizeFn 0 + 0 * 0 + 2) +
          (F.tBound 0 + 0 * 0 + 1) + 2 := by omega
      nlinarith [hsp2]
    · by_cases hk1 : k = 1
      · subst hk1
        rw [cliqueToBicliqueViaThreshold_one]
        dsimp only
        have hP : N * N + 1 + 1 ≤ s ^ (2 * F.sizePow + 2) := by
          have hs_eq : N * N + 1 + 1 = s := rfl
          rw [hs_eq]
          exact Nat.le_self_pow (by omega : 2 * F.sizePow + 2 ≠ 0) s
        have hC2 : 1 ≤ (F.sizeFn 1 + F.tBound 1 + 1 * 1 + 3) * (F.sizeFn 1 + 1 * 1 + 2) +
            (F.tBound 1 + 1 * 1 + 1) + 2 := by omega
        nlinarith
      · have hk2 : 2 ≤ k := by omega
        rw [cliqueToBicliqueViaThreshold_ge_two G hk2]
        dsimp only
        set W := F.witness ⟨N, G, k⟩
        set a := Nat.choose k 2
        set b := W.t
        set L' := (orderedEdges G).length + (max a b - a)
        set R' := W.R + (max a b - b)
        have hpow_ge : 1 ≤ s ^ F.sizePow := Nat.one_le_pow _ _ hs1
        have hpow1_ge : 1 ≤ s ^ (F.sizePow + 1) := Nat.one_le_pow _ _ hs1
        have hW : W.R ≤ F.sizeFn k * s ^ (F.sizePow + 1) := by
          have : s ^ F.sizePow ≤ s ^ (F.sizePow + 1) := by
            rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hs1
          have := Nat.mul_le_mul_left (F.sizeFn k) this
          omega
        have hL' : L' ≤ (F.sizeFn k + F.tBound k + k * k + 2) * s ^ (F.sizePow + 1) := by
          have hm : max a b ≤ a + b := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
          have hl1 : L' ≤ s + a + b := by dsimp [L']; omega
          have hk2' : k * k ≤ (k * k) * s ^ (F.sizePow + 1) := Nat.le_mul_of_pos_right _ hpow1_ge
          have ht2 : F.tBound k ≤ F.tBound k * s ^ (F.sizePow + 1) :=
            Nat.le_mul_of_pos_right _ hpow1_ge
          nlinarith [hsp1]
        have hR' : R' ≤ (F.sizeFn k + k * k + 1) * s ^ (F.sizePow + 1) := by
          have hr1 : R' ≤ W.R + a := by dsimp [R']; omega
          have ha2 : a ≤ k * k * s ^ (F.sizePow + 1) := by
            have := Nat.le_mul_of_pos_right (k * k) hpow1_ge
            omega
          nlinarith
        have hk'_le : max a b + 1 ≤ (F.tBound k + k * k + 1) * s ^ (2 * F.sizePow + 2) := by
          have hm : max a b + 1 ≤ a + b + 1 := by omega
          have := Nat.le_mul_of_pos_right (k * k + F.tBound k + 1) hsp2
          nlinarith [hm, hch, ht]
        have hmul : L' * R' ≤
            (F.sizeFn k + F.tBound k + k * k + 3) * (F.sizeFn k + k * k + 2) *
              s ^ (2 * F.sizePow + 2) := by
          have hmul0 : L' * R' ≤
              (F.sizeFn k + F.tBound k + k * k + 2) * (F.sizeFn k + k * k + 1) *
                (s ^ (F.sizePow + 1) * s ^ (F.sizePow + 1)) := by
            calc L' * R' ≤
                ((F.sizeFn k + F.tBound k + k * k + 2) * s ^ (F.sizePow + 1)) *
                  ((F.sizeFn k + k * k + 1) * s ^ (F.sizePow + 1)) := Nat.mul_le_mul hL' hR'
              _ = _ := by ring
          have hexp : s ^ (F.sizePow + 1) * s ^ (F.sizePow + 1) = s ^ (2 * F.sizePow + 2) := by
            rw [← pow_add]; congr 1; omega
          rw [hexp] at hmul0
          have hc_le : (F.sizeFn k + F.tBound k + k * k + 2) * (F.sizeFn k + k * k + 1) ≤
              (F.sizeFn k + F.tBound k + k * k + 3) * (F.sizeFn k + k * k + 2) := by
            nlinarith
          exact hmul0.trans (Nat.mul_le_mul_right _ hc_le)
        nlinarith [hk'_le, hmul]

/-- **Lin '18 `W[1]`-Hardness of `k`-Biclique (`lin18_kClique_fpt_to_kBiclique`):**
Given an FPT-computable `BoundedThresholdFamily`, any deterministic FPT algorithm for
`kBicliqueProblem` yields a deterministic FPT algorithm for `kCliqueParamProblem`. -/
theorem lin18_kClique_fpt_to_kBiclique {M : TimeModel} (F : BoundedThresholdFamily)
    (hf : ∃ (U : kCliqueParamProblem.Inst → ℕ) (fU : ℕ → ℕ) (cu : ℕ),
      (∀ x, U x ≤ fU (kCliqueParamProblem.param x) * (kCliqueParamProblem.size x + 1) ^ cu) ∧
        M.Computes (fun x => [(lin18ThresholdReduction F).red x]) U) :
    InFPTTime M kBicliqueProblem → InFPTTime M kCliqueParamProblem :=
  inFPTTime_of_fptReduction (lin18ThresholdReduction F) hf

/-- Randomized variant of `lin18_kClique_fpt_to_kBiclique`: `k-Biclique ∈ RandFPT ⇒ k-Clique ∈ RandFPT`. -/
theorem lin18_kClique_randFpt_to_kBiclique {R : RandomizedTimeModel} (F : BoundedThresholdFamily)
    (hf : ∃ (U : kCliqueParamProblem.Inst → ℕ) (fU : ℕ → ℕ) (cu : ℕ),
      (∀ x, U x ≤ fU (kCliqueParamProblem.param x) * (kCliqueParamProblem.size x + 1) ^ cu) ∧
        R.ComputesRand (fun x => [(lin18ThresholdReduction F).red x]) U) :
    RandInFPTTime R kBicliqueProblem → RandInFPTTime R kCliqueParamProblem :=
  randInFPTTime_of_fptReduction (lin18ThresholdReduction F) hf

/-- Hypothesis capturing a sub-`√k` exponent FPT algorithm for `k-Biclique` in `R`:
`T y ≤ f (param y) * (size y + 1)^{g (param y)}` where `g k' = o(√k')`, formalized without square
roots as: for every gap parameter `m ≥ 1`, there exists `K₀` such that `K₀ ≤ k' → m * (g k')^2 ≤ k'`. -/
def IsSubRootBicliqueAlgo (R : RandomizedTimeModel) : Prop :=
  ∃ (T : kBicliqueProblem.Inst → ℕ) (f g : ℕ → ℕ),
    (∀ y, T y ≤ f (kBicliqueProblem.param y) *
      (kBicliqueProblem.size y + 1) ^ g (kBicliqueProblem.param y)) ∧
    (∀ m : ℕ, 1 ≤ m → ∃ K₀ : ℕ, ∀ k' : ℕ, K₀ ≤ k' → m * (g k') ^ 2 ≤ k') ∧
    R.DecidesRand kBicliqueProblem T

/-- Split-variables `3-SAT → k-Clique` reduction witness for a fixed constant `k ≥ 2`:
maps `3-SAT` instances on `n` variables to `k`-Clique instances on `N ≤ (k + 1) * 2^{n / k + 1}`
vertices (`size + 1 ≤ A_k * 2^{2 (n / k + 1)} * (|φ| + n + 1)^{c_s}`). -/
structure ThreeSATToFixedKClique (R : RandomizedTimeModel) (k : ℕ) where
  -- Reduction map from `3-SAT` to `k`-Clique with target clique size `k`.
  red : (kSAT 3).Inst → kCliqueParamProblem.Inst
  -- Exact correctness.
  correct : ∀ x, (kSAT 3).Yes x ↔ kCliqueParamProblem.Yes (red x)
  -- Fixed parameter preservation.
  param_eq : ∀ x, (red x).2.2 = k
  -- Size prefactor `A_k` depending only on `k`.
  sizeC : ℕ
  -- Polynomial factor exponent in the `3-SAT` size.
  sizePow : ℕ
  -- Size bound `size(red x) + 1 ≤ sizeC * (|φ| + n + 1)^{sizePow} * 2^{2 * (n / k + 1)}`.
  size_le : ∀ x, kCliqueParamProblem.size (red x) + 1 ≤
    sizeC * ((kSAT 3).size x + 1) ^ sizePow * 2 ^ (2 * ((kSAT 3).param x / k + 1))
  -- Randomized computation time for `red`.
  compTime : (kSAT 3).Inst → ℕ
  -- Constant runtime prefactor.
  compC : ℕ
  -- Polynomial runtime exponent.
  compPow : ℕ
  -- Exponential time factor matches `2^{n / k + 1}`.
  comp_le : ∀ x, compTime x ≤
    compC * ((kSAT 3).size x + 1) ^ compPow * 2 ^ (2 * ((kSAT 3).param x / k + 1))
  -- Randomized computability in `R`.
  computes : R.ComputesRand (fun x => [red x]) compTime

/-- Quadratic threshold family for Lin '18's `rETH` lower bound: produces `(k, t)`-threshold
witnesses with quadratic parameter blowup `t ≤ C_quad * (k + 1)^2` and size bounded by
`fR k * (size x + 1)^{cR}`. -/
structure QuadThresholdFamily (R : RandomizedTimeModel) where
  -- Underlying bounded threshold family.
  base : BoundedThresholdFamily
  -- Quadratic parameter constant (`≥ 1`).
  quadC : ℕ
  -- Positivity of `quadC`.
  quadC_pos : 1 ≤ quadC
  -- Quadratic bound on `tBound k`.
  tBound_quad : ∀ k, base.tBound k ≤ quadC * (k + 1) ^ 2
  -- Constant-in-`N` randomized reduction time on `k-Clique` instances.
  stepTime : kCliqueParamProblem.Inst → ℕ
  -- Step prefactor as a function of `k`.
  stepFn : ℕ → ℕ
  -- Step polynomial exponent in `kCliqueParamProblem.size`.
  stepPow : ℕ
  -- Step runtime bound.
  step_le : ∀ x, stepTime x ≤ stepFn x.2.2 * (kCliqueParamProblem.size x + 1) ^ stepPow
  -- Randomized computability of `lin18ThresholdReduction base`.
  step_computes : R.ComputesRand (fun x => [(lin18ThresholdReduction base).red x]) stepTime

/-- **Lin '18 `rETH` Sub-Root Lower Bound (`lin18_kBiclique_not_subroot_of_rETH`):**
Under **randomized `ETH` (`rETH R`)** (explicitly distinct from deterministic `ETH`), `k-Biclique`
has no randomized algorithm running in time `f(k') N^{o(√k')}`, assuming uniform `3-SAT → k-Clique`
variable splitting and quadratic-parameter randomized threshold witnesses (`QuadThresholdFamily R`). -/
theorem lin18_kBiclique_not_subroot_of_rETH {R : RandomizedTimeModel}
    (hrETH : rETH R)
    (hsat : ∀ k : ℕ, 2 ≤ k → ThreeSATToFixedKClique R k)
    (Q : QuadThresholdFamily R) :
    ¬ IsSubRootBicliqueAlgo R := by
  intro ⟨T, f, g, hT, hg, hdec⟩
  apply hrETH
  intro b hb
  let B := lin18ThresholdReduction Q.base
  let Bp : ℕ := 2 * Q.base.sizePow + 2
  let D : ℕ := Bp + Q.stepPow + 1
  let M_gap : ℕ := 16 * (Q.quadC + 1) * (2 * b * D + 2) ^ 2
  obtain ⟨K₀, hK₀⟩ := hg M_gap (Nat.succ_le_of_lt (by dsimp [M_gap]; positivity))
  let k : ℕ := max (2 * b * D + 2) (2 * K₀ + 4)
  have hk2 : 2 ≤ k := by omega
  have hchoose_ge : K₀ ≤ Nat.choose k 2 := by
    have hk4 : 2 * K₀ + 4 ≤ k := le_max_right _ _
    have h2 : 2 * Nat.choose k 2 = k * (k - 1) := two_mul_choose_two k
    have hk_ge : 2 ≤ k - 1 := by omega
    have hm : 2 * k ≤ k * (k - 1) := by nlinarith
    omega
  let S := hsat k hk2
  let compRed : (kSAT 3).Inst → List kBicliqueProblem.Inst :=
    fun x => ([S.red x]).flatMap (fun y => [B.red y])
  let Ucomp : (kSAT 3).Inst → ℕ :=
    fun x => S.compTime x + ([S.red x].map Q.stepTime).sum
  have hcomp : R.ComputesRand compRed Ucomp := R.computes_bind S.computes Q.step_computes
  have hcorr : ∀ x, (kSAT 3).Yes x ↔ ∃ y ∈ compRed x, kBicliqueProblem.Yes y := by
    intro x
    simp only [compRed, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_singleton, exists_eq_left]
    exact (S.correct x).trans (B.correct (S.red x))
  have hdecSAT := R.oracle hcomp hcorr hdec
  let k' : (kSAT 3).Inst → ℕ := fun x => kBicliqueProblem.param (B.red (S.red x))
  have hk'_lo : ∀ x, K₀ ≤ k' x := by
    intro x
    dsimp [k', B, lin18ThresholdReduction, kBicliqueProblem]
    have hpe : (S.red x).2.2 = k := S.param_eq x
    rw [cliqueToBicliqueViaThreshold_ge_two (S.red x).2.1 (by omega : 2 ≤ (S.red x).2.2)]
    dsimp only
    calc K₀ ≤ Nat.choose k 2 := hchoose_ge
      _ = Nat.choose (S.red x).2.2 2 := by rw [hpe]
      _ ≤ max (Nat.choose (S.red x).2.2 2) (Q.base.witness (S.red x)).t := le_max_left _ _
  have hk'_hi : ∀ x, k' x ≤ (Q.quadC + 1) * (k + 1) ^ 2 := by
    intro x
    have hpe : kCliqueParamProblem.param (S.red x) = k := S.param_eq x
    have hle := B.param_le (S.red x)
    rw [hpe] at hle
    dsimp [B, lin18ThresholdReduction] at hle
    have hch_le : Nat.choose k 2 ≤ (k + 1) ^ 2 := by
      have h2 := two_mul_choose_two k
      have hk_mul : k * (k - 1) ≤ (k + 1) * (k + 1) := Nat.mul_le_mul (by omega) (by omega)
      rw [sq]
      omega
    have ht_le : Q.base.tBound k ≤ Q.quadC * (k + 1) ^ 2 := Q.tBound_quad k
    have hk_le : max k 1 ≤ (k + 1) ^ 2 := by
      have hk1 : k ≤ (k + 1) * (k + 1) := by nlinarith
      have hk2_sq : 1 ≤ (k + 1) * (k + 1) := by nlinarith
      rw [sq]
      exact max_le hk1 hk2_sq
    have hmax1 : max (Nat.choose k 2) (Q.base.tBound k) ≤ (Q.quadC + 1) * (k + 1) ^ 2 :=
      max_le (hch_le.trans (by nlinarith [Q.quadC_pos]))
        (ht_le.trans (by nlinarith))
    have hmax2 : max (max k 1) (max (Nat.choose k 2) (Q.base.tBound k)) ≤
        (Q.quadC + 1) * (k + 1) ^ 2 :=
      max_le (hk_le.trans (by nlinarith [Q.quadC_pos])) hmax1
    exact hle.trans hmax2
  have hg_bound : ∀ x, 2 * b * D * g (k' x) ≤ k := by
    intro x
    have hmg := hK₀ (k' x) (hk'_lo x)
    have hup := hk'_hi x
    have hk1_le : k + 1 ≤ 2 * k := by omega
    have hsq : M_gap * (g (k' x)) ^ 2 ≤ 4 * (Q.quadC + 1) * k ^ 2 := by
      calc M_gap * (g (k' x)) ^ 2 ≤ k' x := hmg
        _ ≤ (Q.quadC + 1) * (k + 1) ^ 2 := hup
        _ ≤ (Q.quadC + 1) * (2 * k) ^ 2 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk1_le 2)
        _ = 4 * (Q.quadC + 1) * k ^ 2 := by ring
    have hquad_pos : 0 < 4 * (Q.quadC + 1) := by nlinarith [Q.quadC_pos]
    have hdiv : 4 * (2 * b * D + 2) ^ 2 * (g (k' x)) ^ 2 ≤ k ^ 2 := by
      have hm_eq : M_gap * (g (k' x)) ^ 2 =
          (4 * (Q.quadC + 1)) * (4 * (2 * b * D + 2) ^ 2 * (g (k' x)) ^ 2) := by
        dsimp [M_gap]; ring
      rw [hm_eq] at hsq
      exact Nat.le_of_mul_le_mul_left hsq hquad_pos
    have hsq2 : (2 * (2 * b * D + 2) * g (k' x)) ^ 2 ≤ k ^ 2 := by
      calc (2 * (2 * b * D + 2) * g (k' x)) ^ 2
          = 4 * (2 * b * D + 2) ^ 2 * (g (k' x)) ^ 2 := by ring
        _ ≤ k ^ 2 := hdiv
    have hlin : 2 * (2 * b * D + 2) * g (k' x) ≤ k := by
      by_contra hlt
      rw [not_le] at hlt
      have : k ^ 2 < (2 * (2 * b * D + 2) * g (k' x)) ^ 2 := Nat.pow_lt_pow_left hlt (by norm_num)
      omega
    nlinarith
  have hg_le_k : ∀ x, g (k' x) ≤ k := by
    intro x
    have hD1 : 1 ≤ D := by dsimp [D]; omega
    have hpos : 1 ≤ 2 * b * D := by
      have h2b1 : 1 ≤ 2 * b := by omega
      exact Nat.succ_le_of_lt (Nat.mul_pos h2b1 hD1)
    exact (Nat.le_mul_of_pos_left _ hpos).trans (hg_bound x)
  have h2b_le_k : 2 * b ≤ k := by
    have hD1 : 1 ≤ D := by dsimp [D]; omega
    have h1 : 2 * b * D + 2 ≤ k := le_max_left _ _
    have h2 : 2 * b ≤ 2 * b * D := Nat.le_mul_of_pos_right _ hD1
    omega
  have h2bq_le_k : 2 * b * Q.stepPow ≤ k := by
    have hqD : Q.stepPow ≤ D := by dsimp [D]; omega
    have h1 : 2 * b * D + 2 ≤ k := le_max_left _ _
    have h2 : 2 * b * Q.stepPow ≤ 2 * b * D := Nat.mul_le_mul_left _ hqD
    omega
  let fMax : ℕ := ((List.range ((Q.quadC + 1) * (k + 1) ^ 2 + 1)).map f).foldr max 0
  let Bsz : ℕ := B.sizeFn k + 1
  let Ssz : ℕ := S.sizeC + 1
  let C_T : ℕ := fMax * (Bsz * Ssz ^ Bp) ^ k
  let C_Q : ℕ := Q.stepFn k * Ssz ^ Q.stepPow
  let c_poly : ℕ := max S.compPow (max (S.sizePow * Q.stepPow) (k * S.sizePow * Bp))
  let K_tot : ℕ := 2 ^ (2 * b) * 3 * (S.compC + C_Q + C_T) ^ b * 2 ^ k
  refine ⟨fun x => Ucomp x + ((compRed x).map T).sum, ⟨K_tot, b * c_poly, ?_⟩,
    hdecSAT⟩
  intro x
  dsimp only
  set s := (kSAT 3).size x + 1
  set n := (kSAT 3).param x
  have hs1 : 1 ≤ s := Nat.succ_pos _
  have hc_pow : ∀ e, e ≤ c_poly → s ^ e ≤ s ^ c_poly :=
    fun e he => Nat.pow_le_pow_right hs1 he
  have hdivk : ∀ m : ℕ, 2 * b * m ≤ k → 2 ^ (2 * b * m * (n / k + 1)) ≤ 2 ^ k * 2 ^ n := by
    intro m hm
    have hmul_le : 2 * b * m * (n / k + 1) ≤ k + n := by
      have h1 : 2 * b * m * (n / k) ≤ k * (n / k) := Nat.mul_le_mul_right _ hm
      have h2 : k * (n / k) ≤ n := Nat.mul_div_le n k
      have h3 : 2 * b * m * (n / k + 1) = 2 * b * m * (n / k) + 2 * b * m := by ring
      omega
    calc 2 ^ (2 * b * m * (n / k + 1)) ≤ 2 ^ (k + n) := Nat.pow_le_pow_right (by norm_num) hmul_le
      _ = 2 ^ k * 2 ^ n := pow_add 2 k n
  have hSsize : kCliqueParamProblem.size (S.red x) + 1 ≤
      Ssz * s ^ S.sizePow * 2 ^ (2 * (n / k + 1)) := by
    have hle : kCliqueParamProblem.size (S.red x) + 1 ≤
        S.sizeC * s ^ S.sizePow * 2 ^ (2 * (n / k + 1)) := S.size_le x
    have hS : S.sizeC ≤ Ssz := Nat.le_succ _
    exact hle.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hS))
  have h1_bound : (S.compTime x) ^ b ≤ S.compC ^ b * (2 ^ k * 2 ^ n) * s ^ (b * c_poly) := by
    have hc1 : S.compTime x ≤ S.compC * s ^ c_poly * 2 ^ (2 * (n / k + 1)) := by
      have hcomp0 : S.compTime x ≤ S.compC * s ^ S.compPow * 2 ^ (2 * (n / k + 1)) := S.comp_le x
      have hp := hc_pow S.compPow (le_max_left _ _)
      exact hcomp0.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hp))
    have hp1 : (S.compTime x) ^ b ≤
        (S.compC * s ^ c_poly) ^ b * (2 ^ (2 * (n / k + 1))) ^ b := by
      calc (S.compTime x) ^ b ≤ (S.compC * s ^ c_poly * 2 ^ (2 * (n / k + 1))) ^ b :=
            Nat.pow_le_pow_left hc1 b
        _ = (S.compC * s ^ c_poly) ^ b * (2 ^ (2 * (n / k + 1))) ^ b := mul_pow _ _ b
    have hexp1 : (2 ^ (2 * (n / k + 1))) ^ b ≤ 2 ^ k * 2 ^ n := by
      rw [← pow_mul]
      have hpow_eq : 2 * (n / k + 1) * b = 2 * b * 1 * (n / k + 1) := by ring
      rw [hpow_eq]
      exact hdivk 1 (by simpa using h2b_le_k)
    calc (S.compTime x) ^ b
        ≤ S.compC ^ b * (s ^ c_poly) ^ b * (2 ^ k * 2 ^ n) := by
          rw [mul_pow] at hp1
          exact hp1.trans (Nat.mul_le_mul_left _ hexp1)
      _ = S.compC ^ b * (2 ^ k * 2 ^ n) * s ^ (b * c_poly) := by
          rw [← pow_mul, mul_comm c_poly b]; ring
  have h2_bound : (Q.stepTime (S.red x)) ^ b ≤ C_Q ^ b * (2 ^ k * 2 ^ n) * s ^ (b * c_poly) := by
    have hpe : (S.red x).2.2 = k := S.param_eq x
    have hstep0 := Q.step_le (S.red x)
    rw [hpe] at hstep0
    have hstep1 : Q.stepTime (S.red x) ≤
        C_Q * s ^ c_poly * 2 ^ (2 * Q.stepPow * (n / k + 1)) := by
      have hp1 : (kCliqueParamProblem.size (S.red x) + 1) ^ Q.stepPow ≤
          (Ssz * s ^ S.sizePow * 2 ^ (2 * (n / k + 1))) ^ Q.stepPow :=
        Nat.pow_le_pow_left hSsize Q.stepPow
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul] at hp1
      have hspow : s ^ (S.sizePow * Q.stepPow) ≤ s ^ c_poly :=
        hc_pow _ (le_trans (le_max_left _ _) (le_max_right _ _))
      have h2pow_eq : 2 ^ (2 * (n / k + 1) * Q.stepPow) = 2 ^ (2 * Q.stepPow * (n / k + 1)) := by
        congr 1; ring
      rw [h2pow_eq] at hp1
      have hstep2 : Q.stepTime (S.red x) ≤
          Q.stepFn k * (Ssz ^ Q.stepPow * s ^ c_poly * 2 ^ (2 * Q.stepPow * (n / k + 1))) := by
        refine hstep0.trans (Nat.mul_le_mul_left _ ?_)
        exact hp1.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hspow))
      exact hstep2.trans (le_of_eq (by dsimp [C_Q]; ring))
    have hp2 : (Q.stepTime (S.red x)) ^ b ≤
        (C_Q * s ^ c_poly) ^ b * (2 ^ (2 * Q.stepPow * (n / k + 1))) ^ b := by
      calc (Q.stepTime (S.red x)) ^ b ≤
          (C_Q * s ^ c_poly * 2 ^ (2 * Q.stepPow * (n / k + 1))) ^ b := Nat.pow_le_pow_left hstep1 b
        _ = _ := mul_pow _ _ b
    have hexp2 : (2 ^ (2 * Q.stepPow * (n / k + 1))) ^ b ≤ 2 ^ k * 2 ^ n := by
      rw [← pow_mul]
      have hpow_eq : 2 * Q.stepPow * (n / k + 1) * b = 2 * b * Q.stepPow * (n / k + 1) := by ring
      rw [hpow_eq]
      exact hdivk Q.stepPow h2bq_le_k
    calc (Q.stepTime (S.red x)) ^ b
        ≤ C_Q ^ b * (s ^ c_poly) ^ b * (2 ^ k * 2 ^ n) := by
          rw [mul_pow] at hp2
          exact hp2.trans (Nat.mul_le_mul_left _ hexp2)
      _ = C_Q ^ b * (2 ^ k * 2 ^ n) * s ^ (b * c_poly) := by
          rw [← pow_mul, mul_comm c_poly b]; ring
  have h3_bound : (T (B.red (S.red x))) ^ b ≤ C_T ^ b * (2 ^ k * 2 ^ n) * s ^ (b * c_poly) := by
    have hfk : f (k' x) ≤ fMax := by
      apply le_foldr_max
      exact List.mem_map.2 ⟨k' x, List.mem_range.2 (Nat.lt_succ_of_le (hk'_hi x)), rfl⟩
    have hBsz : kBicliqueProblem.size (B.red (S.red x)) + 1 ≤
        (Bsz * Ssz ^ Bp) * s ^ (S.sizePow * Bp) * 2 ^ (2 * Bp * (n / k + 1)) := by
      have h1 := B.size_le (S.red x)
      have hpe' : kCliqueParamProblem.param (S.red x) = k := S.param_eq x
      rw [hpe'] at h1
      have hBfn : B.sizeFn k ≤ Bsz := Nat.le_succ _
      have hBp_eq : B.sizePow = Bp := rfl
      rw [hBp_eq] at h1
      have hp1 : (kCliqueParamProblem.size (S.red x) + 1) ^ Bp ≤
          (Ssz * s ^ S.sizePow * 2 ^ (2 * (n / k + 1))) ^ Bp :=
        Nat.pow_le_pow_left hSsize Bp
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul] at hp1
      have h2eq : 2 ^ (2 * (n / k + 1) * Bp) = 2 ^ (2 * Bp * (n / k + 1)) := by congr 1; ring
      rw [h2eq] at hp1
      have h1' : kBicliqueProblem.size (B.red (S.red x)) + 1 ≤
          Bsz * (Ssz ^ Bp * s ^ (S.sizePow * Bp) * 2 ^ (2 * Bp * (n / k + 1))) :=
        h1.trans (Nat.mul_le_mul hBfn hp1)
      exact h1'.trans (le_of_eq (by ring))
    have hT0 : T (B.red (S.red x)) ≤
        fMax * (kBicliqueProblem.size (B.red (S.red x)) + 1) ^ g (k' x) := by
      have ht := hT (B.red (S.red x))
      change T (B.red (S.red x)) ≤
        f (k' x) * (kBicliqueProblem.size (B.red (S.red x)) + 1) ^ g (k' x) at ht
      exact ht.trans (Nat.mul_le_mul_right _ hfk)
    have hBpow_g : (kBicliqueProblem.size (B.red (S.red x)) + 1) ^ g (k' x) ≤
        (Bsz * Ssz ^ Bp) ^ k * s ^ c_poly * 2 ^ (2 * Bp * g (k' x) * (n / k + 1)) := by
      have hp := Nat.pow_le_pow_left hBsz (g (k' x))
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul] at hp
      have hbase : 1 ≤ Bsz * Ssz ^ Bp :=
        Nat.succ_le_of_lt (Nat.mul_pos (Nat.succ_pos _) (Nat.one_le_pow _ _ (Nat.succ_pos _)))
      have hC1 : (Bsz * Ssz ^ Bp) ^ g (k' x) ≤ (Bsz * Ssz ^ Bp) ^ k :=
        Nat.pow_le_pow_right hbase (hg_le_k x)
      have hspow : s ^ (S.sizePow * Bp * g (k' x)) ≤ s ^ c_poly := by
        apply hc_pow
        have hkpos : S.sizePow * Bp * g (k' x) ≤ S.sizePow * Bp * k :=
          Nat.mul_le_mul_left _ (hg_le_k x)
        have hperm : S.sizePow * Bp * k = k * S.sizePow * Bp := by ring
        omega
      have h2eq : 2 ^ (2 * Bp * (n / k + 1) * g (k' x)) =
          2 ^ (2 * Bp * g (k' x) * (n / k + 1)) := by congr 1; ring
      rw [h2eq] at hp
      calc (kBicliqueProblem.size (B.red (S.red x)) + 1) ^ g (k' x)
          ≤ (Bsz * Ssz ^ Bp) ^ g (k' x) * s ^ (S.sizePow * Bp * g (k' x)) *
              2 ^ (2 * Bp * g (k' x) * (n / k + 1)) := hp
        _ ≤ (Bsz * Ssz ^ Bp) ^ k * s ^ c_poly *
              2 ^ (2 * Bp * g (k' x) * (n / k + 1)) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul hC1 hspow)
    have hT1 : T (B.red (S.red x)) ≤ C_T * s ^ c_poly * 2 ^ (2 * Bp * g (k' x) * (n / k + 1)) := by
      calc T (B.red (S.red x)) ≤
          fMax * ((Bsz * Ssz ^ Bp) ^ k * s ^ c_poly * 2 ^ (2 * Bp * g (k' x) * (n / k + 1))) :=
            hT0.trans (Nat.mul_le_mul_left _ hBpow_g)
        _ = C_T * s ^ c_poly * 2 ^ (2 * Bp * g (k' x) * (n / k + 1)) := by dsimp [C_T]; ring
    have hp3 : (T (B.red (S.red x))) ^ b ≤
        (C_T * s ^ c_poly) ^ b * (2 ^ (2 * Bp * g (k' x) * (n / k + 1))) ^ b := by
      calc (T (B.red (S.red x))) ^ b ≤
          (C_T * s ^ c_poly * 2 ^ (2 * Bp * g (k' x) * (n / k + 1))) ^ b :=
            Nat.pow_le_pow_left hT1 b
        _ = _ := mul_pow _ _ b
    have hexp3 : (2 ^ (2 * Bp * g (k' x) * (n / k + 1))) ^ b ≤ 2 ^ k * 2 ^ n := by
      rw [← pow_mul]
      have hpow_eq : 2 * Bp * g (k' x) * (n / k + 1) * b =
          2 * b * (Bp * g (k' x)) * (n / k + 1) := by ring
      rw [hpow_eq]
      apply hdivk (Bp * g (k' x))
      have hBp_le : Bp ≤ D := by dsimp [D]; omega
      have h1 : 2 * b * (Bp * g (k' x)) ≤ 2 * b * D * g (k' x) := by
        calc 2 * b * (Bp * g (k' x)) = (2 * b * Bp) * g (k' x) := by ring
          _ ≤ (2 * b * D) * g (k' x) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hBp_le)
      exact h1.trans (hg_bound x)
    calc (T (B.red (S.red x))) ^ b
        ≤ C_T ^ b * (s ^ c_poly) ^ b * (2 ^ k * 2 ^ n) := by
          rw [mul_pow] at hp3
          exact hp3.trans (Nat.mul_le_mul_left _ hexp3)
      _ = C_T ^ b * (2 ^ k * 2 ^ n) * s ^ (b * c_poly) := by
          rw [← pow_mul, mul_comm c_poly b]; ring
  have hsum_eq :
      Ucomp x + ((compRed x).map T).sum =
        S.compTime x + Q.stepTime (S.red x) + T (B.red (S.red x)) := by
    simp only [Ucomp, compRed, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [hsum_eq]
  have hpow12 : (S.compTime x + Q.stepTime (S.red x) + T (B.red (S.red x))) ^ b ≤
      2 ^ b * ((S.compTime x + Q.stepTime (S.red x)) ^ b + (T (B.red (S.red x))) ^ b) :=
    add_pow_le_two_pow _ _ b
  have hpow1 : (S.compTime x + Q.stepTime (S.red x)) ^ b ≤
      2 ^ b * ((S.compTime x) ^ b + (Q.stepTime (S.red x)) ^ b) :=
    add_pow_le_two_pow _ _ b
  have h2b_pos : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  have hCsum : S.compC ^ b + C_Q ^ b + C_T ^ b ≤ 3 * (S.compC + C_Q + C_T) ^ b := by
    have hA : S.compC ^ b ≤ (S.compC + C_Q + C_T) ^ b := Nat.pow_le_pow_left (by omega) b
    have hB : C_Q ^ b ≤ (S.compC + C_Q + C_T) ^ b := Nat.pow_le_pow_left (by omega) b
    have hC : C_T ^ b ≤ (S.compC + C_Q + C_T) ^ b := Nat.pow_le_pow_left (by omega) b
    omega
  have hcomb : (S.compTime x + Q.stepTime (S.red x) + T (B.red (S.red x))) ^ b ≤
      2 ^ (2 * b) * ((S.compC ^ b + C_Q ^ b + C_T ^ b) * (2 ^ k * 2 ^ n) * s ^ (b * c_poly)) := by
    calc (S.compTime x + Q.stepTime (S.red x) + T (B.red (S.red x))) ^ b
        ≤ 2 ^ b * (2 ^ b * ((S.compTime x) ^ b + (Q.stepTime (S.red x)) ^ b) +
            (T (B.red (S.red x))) ^ b) :=
          hpow12.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hpow1 _))
      _ ≤ 2 ^ b * (2 ^ b * ((S.compTime x) ^ b + (Q.stepTime (S.red x)) ^ b) +
            2 ^ b * (T (B.red (S.red x))) ^ b) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ h2b_pos) _)
      _ = (2 ^ b * 2 ^ b) * ((S.compTime x) ^ b + (Q.stepTime (S.red x)) ^ b +
            (T (B.red (S.red x))) ^ b) := by ring
      _ = 2 ^ (2 * b) * ((S.compTime x) ^ b + (Q.stepTime (S.red x)) ^ b +
            (T (B.red (S.red x))) ^ b) := by rw [← pow_add]; congr 2; omega
      _ ≤ 2 ^ (2 * b) * ((S.compC ^ b + C_Q ^ b + C_T ^ b) * (2 ^ k * 2 ^ n) *
            s ^ (b * c_poly)) := by
          apply Nat.mul_le_mul_left
          calc (S.compTime x) ^ b + (Q.stepTime (S.red x)) ^ b + (T (B.red (S.red x))) ^ b
              ≤ S.compC ^ b * (2 ^ k * 2 ^ n) * s ^ (b * c_poly) +
                C_Q ^ b * (2 ^ k * 2 ^ n) * s ^ (b * c_poly) +
                C_T ^ b * (2 ^ k * 2 ^ n) * s ^ (b * c_poly) :=
                Nat.add_le_add (Nat.add_le_add h1_bound h2_bound) h3_bound
            _ = (S.compC ^ b + C_Q ^ b + C_T ^ b) * (2 ^ k * 2 ^ n) * s ^ (b * c_poly) := by
                ring
  calc (S.compTime x + Q.stepTime (S.red x) + T (B.red (S.red x))) ^ b
      ≤ 2 ^ (2 * b) * (3 * (S.compC + C_Q + C_T) ^ b * (2 ^ k * 2 ^ n) * s ^ (b * c_poly)) :=
        hcomb.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_right _ hCsum)))
    _ = K_tot * 2 ^ (1 * n) * s ^ (b * c_poly) := by dsimp [K_tot]; ring

end PNP.PaleyWeilThresholdAndKBicliqueCore
