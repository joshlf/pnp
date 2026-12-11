/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.LLSZ21LaminarUncrossingCutDimCore

/-!
# LLSZ '21 Module 1B: Simple vs. Weighted Near-Mincut Phase Transition & Repaired `RSW '18` Lemma 8

This module formalizes Section 8 of Troy Lee, Tongyang Li, Miklos Santha, and Shengyu Zhang,
*On the Cut Dimension of a Graph* (*36th CCC*, LIPIcs Vol. 200, Art. 15, pp. 15:1–15:35, 2021,
`https://doi.org/10.4230/LIPIcs.CCC.2021.15`; arXiv:2011.05085,
`https://doi.org/10.48550/arXiv.2011.05085`), inlining a self-contained repaired proof of
Rubinstein, Schramm, and Weinberg (ITCS 2018, Lemma 8,
`https://doi.org/10.4230/LIPIcs.ITCS.2018.39`):

1. **Inlined Repaired `RSW '18` Lemma 8 (`Section 1`, `Lemma 42`):**
   - Proves the exact excess-size partition potential `Φ_t(𝒦) = ∑_{U ∈ Π(𝒦)} max(0, |U| - t)`
     giving `k * (β d) ≤ n` without assuming big-component monotonicity.
   - Exhibits the 25-vertex hub-plus-cliques witness `hubCliquesGraph` (`deg(0) = 18 > 7 = d_min`)
     refuting the unguarded `|S| · d_min` bound, and proves the repaired internal-degree filter
     `S' = {v ∈ S : deg_U(v) ≤ (1 + ε + β) d}` achieving exact `d`-cancellation:
     `|E_C| ≤ rswConst ε * n` (`65 n` at `ε = 0`, `495 n` at `ε = 1/2`).
2. **Simple Near-Mincuts Linear Bound & `α = 2` Sharpness (`Section 2`, `Theorem 41`):**
   - Proves `nearMinCutDim G hn α ≤ (1 + rswConst (α - 1)) * n` for every simple graph `G` and
     every `1 ≤ α < 2`, together with `nearMinCutDim K_n hn 2 = C(n, 2)` at the sharp threshold
     `α = 2`.
3. **Repaired Cycle-Mincut Spanning & Weighted Quadratic Explosion (`Section 3`, `Lemma 43`, `Theorem 44`):**
   - Proves `Lemma 43` with explicit `n ≥ 3` and `1 ≤ j ≤ n - 2` guards (avoiding the invalid cut
     `X' = V` at `j = n - 1`) plus the adjacent-pair `{0, n - 1}` identity, and proves
     `Theorem 44`: for every `n ≥ 3` and `α > 1`, `C_n + ε` attains
     `nearMinCutDim G hn α = Nat.choose n 2`.

## References

- Troy Lee, Tongyang Li, Miklos Santha, and Shengyu Zhang (2021), *On the Cut Dimension of a
  Graph*, *36th CCC*, LIPIcs Vol. 200, Art. 15, pp. 15:1–15:35,
  `https://doi.org/10.4230/LIPIcs.CCC.2021.15`; arXiv:2011.05085,
  `https://doi.org/10.48550/arXiv.2011.05085`.
- Aviad Rubinstein, Tselil Schramm, and S. Matthew Weinberg (2018), *Computing Exact Minimum Cuts
  Without Knowing the Graph*, *9th ITCS*, LIPIcs Vol. 94, Art. 39, pp. 39:1–39:16,
  `https://doi.org/10.4230/LIPIcs.ITCS.2018.39`.
-/

set_option autoImplicit false

namespace PNP.LLSZ21NearMinCutPhaseTransitionCore

open scoped BigOperators
open PNP.LLSZ21LaminarUncrossingCutDimCore

/-! ## Section 1: Repaired `RSW '18` Lemma 8 (`Lemma 42`) & Hub-Degree Witness -/

/-- Degree of vertex `v` in a weighted graph measured as the number of incident support edges. -/
def simpleDeg {n : ℕ} {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (G : WeightedGraph n F) (v : Fin n) : ℕ :=
  ((supportEdges G).filter fun e => e.val.1 = v ∨ e.val.2 = v).card

/-- For a simple graph `G`, `cutWeight G X` equals the number of crossing support edges. -/
theorem cutWeight_simple_eq_card {n : ℕ} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {G : WeightedGraph n F} (hsim : IsSimpleGraph G)
    (X : Finset (Fin n)) :
    cutWeight G X = (((supportEdges G).filter (edgeCrosses X)).card : F) := by
  unfold cutWeight
  rw [Finset.card_filter, Nat.cast_sum]
  symm
  rw [← Finset.sum_subset (Finset.subset_univ (supportEdges G))]
  · refine Finset.sum_congr rfl fun e he => ?_
    rcases hsim e with h0 | h1
    · exfalso
      have hpos : 0 < G.w e := (mem_supportEdges G e).mp he
      rw [h0] at hpos
      exact lt_irrefl 0 hpos
    · split_ifs <;> simp [h1]
  · intro e _ hnot
    rcases hsim e with h0 | h1
    · split_ifs <;> simp [h0]
    · exact False.elim (hnot (by simp [h1]))

/-- For a simple graph `G`, the star-cut weight `cutWeight G {v}` equals `simpleDeg G v`. -/
theorem cutWeight_singleton_simple {n : ℕ} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {G : WeightedGraph n F} (hsim : IsSimpleGraph G) (v : Fin n) :
    cutWeight G {v} = (simpleDeg G v : F) := by
  rw [cutWeight_simple_eq_card hsim]
  congr 1
  unfold simpleDeg
  congr 1
  ext e
  simp only [Finset.mem_filter, edgeCrosses, Finset.mem_singleton]
  constructor
  · rintro ⟨hs, hne⟩
    refine ⟨hs, ?_⟩
    by_cases h1 : e.val.1 = v
    · exact Or.inl h1
    · by_cases h2 : e.val.2 = v
      · exact Or.inr h2
      · exact False.elim (hne (by simp [h1, h2]))
  · rintro ⟨hs, h1 | h2⟩
    · refine ⟨hs, ?_⟩
      have hne2 : e.val.2 ≠ v := fun h => ne_of_lt e.property (h1.trans h.symm)
      simp [h1, hne2]
    · refine ⟨hs, ?_⟩
      have hne1 : e.val.1 ≠ v := fun h => ne_of_lt e.property (h.trans h2.symm)
      simp [h2, hne1]

/-- Minimum degree `d_min` of a simple graph on `n ≥ 2` vertices. -/
def minSimpleDeg {n : ℕ} {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (G : WeightedGraph n F) (hn : 2 ≤ n) : ℕ :=
  ((Finset.univ : Finset (Fin n)).image (simpleDeg G)).min'
    (Finset.Nonempty.image ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ _)

/-- Every vertex has degree at least `minSimpleDeg G hn`. -/
theorem minSimpleDeg_le {n : ℕ} {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (G : WeightedGraph n F) (hn : 2 ≤ n) (v : Fin n) :
    minSimpleDeg G hn ≤ simpleDeg G v :=
  Finset.min'_le _ _ (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩)

/-- For a simple graph `G`, `minCutWeight G hn ≤ minSimpleDeg G hn`. -/
theorem minCutWeight_le_minSimpleDeg {n : ℕ} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {G : WeightedGraph n F} (hsim : IsSimpleGraph G) (hn : 2 ≤ n) :
    minCutWeight G hn ≤ (minSimpleDeg G hn : F) := by
  have hmem := Finset.min'_mem ((Finset.univ : Finset (Fin n)).image (simpleDeg G))
    (Finset.Nonempty.image ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ _)
  obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hmem
  calc minCutWeight G hn ≤ cutWeight G {v} := minCutWeight_le G hn (isNontrivialCut_singleton hn v)
    _ = (simpleDeg G v : F) := cutWeight_singleton_simple hsim v
    _ = (minSimpleDeg G hn : F) := by rw [hv]; rfl

/-- Handshaking identity for any subset `E ⊆ EdgeSlot n`: summing incident edge counts over all
vertices equals `2 * E.card`. -/
theorem sum_incident_eq_two_mul_card {n : ℕ} (E : Finset (EdgeSlot n)) :
    (∑ v : Fin n, (E.filter fun e => e.val.1 = v ∨ e.val.2 = v).card) = 2 * E.card := by
  have h1 : ∀ v : Fin n,
      (E.filter fun e => e.val.1 = v ∨ e.val.2 = v).card =
        ∑ e ∈ E, (if e.val.1 = v ∨ e.val.2 = v then 1 else 0) := fun v => by
    rw [Finset.card_filter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ e ∈ E,
      (∑ v : Fin n, if e.val.1 = v ∨ e.val.2 = v then (1 : ℕ) else 0) = 2 := by
    intro e _
    have hsplit : (Finset.univ.filter fun v : Fin n => e.val.1 = v ∨ e.val.2 = v) =
        {e.val.1, e.val.2} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      tauto
    rw [← Finset.card_filter, hsplit, Finset.card_pair (ne_of_lt e.property)]
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Vertex-move cut-weight change in a simple graph: moving `v` across a cut shore `X` to
`X' = if v ∈ X then X.erase v else insert v X` changes the cut weight by
`simpleDeg G v - 2 * inDeg(v)`, where `inDeg(v)` counts incident support edges not crossing `X`. -/
theorem simple_cut_move_vertex {n : ℕ} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {G : WeightedGraph n F} (hsim : IsSimpleGraph G)
    (X : Finset (Fin n)) (v : Fin n) :
    let X' := if v ∈ X then X.erase v else insert v X
    let inE := (supportEdges G).filter fun e => (e.val.1 = v ∨ e.val.2 = v) ∧ ¬edgeCrosses X e
    cutWeight G X - cutWeight G X' = (simpleDeg G v : F) - 2 * (inE.card : F) := by
  intro X' inE
  let outE := (supportEdges G).filter fun e => (e.val.1 = v ∨ e.val.2 = v) ∧ edgeCrosses X e
  let otherC := (supportEdges G).filter fun e => ¬(e.val.1 = v ∨ e.val.2 = v) ∧ edgeCrosses X e
  have hX'_mem : ∀ u : Fin n, u ∈ X' ↔ (if u = v then u ∉ X else u ∈ X) := by
    intro u
    dsimp only [X']
    by_cases hv : v ∈ X <;> by_cases huv : u = v <;> simp [hv, huv]
  have hcross_X' : ∀ e : EdgeSlot n,
      edgeCrosses X' e ↔ if e.val.1 = v ∨ e.val.2 = v then ¬edgeCrosses X e else edgeCrosses X e := by
    intro e
    simp only [edgeCrosses, hX'_mem]
    by_cases h1 : e.val.1 = v
    · have h2 : e.val.2 ≠ v := fun h => ne_of_lt e.property (h1.trans h.symm)
      simp only [h1, h2, true_or, ↓reduceIte, ne_eq]
      tauto
    · by_cases h2 : e.val.2 = v
      · simp only [h1, h2, or_true, ↓reduceIte, ne_eq]
        tauto
      · simp [h1, h2]
  have hdeg : outE.card + inE.card = simpleDeg G v := by
    unfold simpleDeg
    have hdisj : Disjoint outE inE := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext e
    simp only [outE, inE, Finset.mem_union, Finset.mem_filter]
    tauto
  have hX_split : ((supportEdges G).filter (edgeCrosses X)).card = otherC.card + outE.card := by
    have hdisj : Disjoint otherC outE := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      exact (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext e
    simp only [otherC, outE, Finset.mem_union, Finset.mem_filter]
    tauto
  have hX'_split : ((supportEdges G).filter (edgeCrosses X')).card = otherC.card + inE.card := by
    have hdisj : Disjoint otherC inE := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      exact (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext e
    simp only [otherC, inE, Finset.mem_union, Finset.mem_filter, hcross_X']
    by_cases hi : e.val.1 = v ∨ e.val.2 = v <;> simp [hi]
  rw [cutWeight_simple_eq_card hsim X, cutWeight_simple_eq_card hsim X', hX_split, hX'_split]
  have hdegF : (outE.card : F) + (inE.card : F) = (simpleDeg G v : F) := by exact_mod_cast hdeg
  push_cast
  linarith

/-- Moving a single vertex across a non-star cut shore `X` still yields a nontrivial cut shore. -/
theorem isNontrivialCut_move_of_nonStar {n : ℕ} {X : Finset (Fin n)} (hX : IsNonStarCut n X)
    (v : Fin n) :
    IsNontrivialCut n (if v ∈ X then X.erase v else insert v X) := by
  obtain ⟨hX2, hXc2⟩ := isNonStarCut_card_bounds hX
  split_ifs with hv
  · refine ⟨?_, fun heq => ?_⟩
    · rw [← Finset.card_pos, Finset.card_erase_of_mem hv]
      omega
    · have hmem : v ∈ X.erase v := by rw [heq]; exact Finset.mem_univ v
      exact (Finset.mem_erase.mp hmem).1 rfl
  · refine ⟨Finset.insert_nonempty v X, fun heq => ?_⟩
    have hc := congrArg Finset.card heq
    rw [Finset.card_insert_of_notMem hv, Finset.card_univ, Fintype.card_fin] at hc
    have hsum : (Finset.univ \ X).card + X.card = n := by
      rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ X), Finset.card_univ,
        Fintype.card_fin]
    omega

/-- Equivalence class (component) of vertex `v` in the partition induced by cut family `𝒦`. -/
def compOf {n : ℕ} (𝒦 : Finset (Finset (Fin n))) (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun u => ∀ C ∈ 𝒦, (u ∈ C) ↔ (v ∈ C)

/-- Partition `Π(𝒦)` of `Fin n` induced by a cut family `𝒦`. -/
def partsOf {n : ℕ} (𝒦 : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  Finset.univ.image (compOf 𝒦)

/-- Every vertex belongs to its own `compOf 𝒦` component. -/
theorem mem_compOf_self {n : ℕ} (𝒦 : Finset (Finset (Fin n))) (v : Fin n) :
    v ∈ compOf 𝒦 v := by
  simp [compOf]

/-- Two vertices in the same `compOf 𝒦` component generate the identical component. -/
theorem compOf_eq_of_mem {n : ℕ} {𝒦 : Finset (Finset (Fin n))} {u v : Fin n}
    (h : u ∈ compOf 𝒦 v) : compOf 𝒦 u = compOf 𝒦 v := by
  have huv := (Finset.mem_filter.mp h).2
  ext w
  simp only [compOf, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hwu C hC => (hwu C hC).trans (huv C hC),
    fun hwv C hC => (hwv C hC).trans (huv C hC).symm⟩

/-- Every `U ∈ partsOf 𝒦` is nonempty. -/
theorem partsOf_nonempty_mem {n : ℕ} {𝒦 : Finset (Finset (Fin n))} {U : Finset (Fin n)}
    (hU : U ∈ partsOf 𝒦) : U.Nonempty := by
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hU
  exact ⟨v, mem_compOf_self 𝒦 v⟩

/-- `partsOf 𝒦` is a pairwise disjoint family. -/
theorem partsOf_pairwiseDisjoint {n : ℕ} (𝒦 : Finset (Finset (Fin n))) :
    (partsOf 𝒦 : Set (Finset (Fin n))).PairwiseDisjoint id := by
  intro U₁ hU₁ U₂ hU₂ hne
  obtain ⟨v₁, _, rfl⟩ := Finset.mem_image.mp hU₁
  obtain ⟨v₂, _, rfl⟩ := Finset.mem_image.mp hU₂
  change Disjoint (compOf 𝒦 v₁) (compOf 𝒦 v₂)
  rw [Finset.disjoint_left]
  intro u hu1 hu2
  exact hne ((compOf_eq_of_mem hu1).symm.trans (compOf_eq_of_mem hu2))

/-- Monotone excess-size potential `Φ_t(𝒦) = ∑_{U ∈ Π(𝒦)} max(0, |U| - t)` used to bound the
number of cuts in the `RSW '18` partition refinement (`k * t ≤ n`). -/
def partPotential {n : ℕ} {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (thresh : F) (𝒦 : Finset (Finset (Fin n))) : F :=
  ∑ U ∈ partsOf 𝒦, max 0 ((U.card : F) - thresh)

/-- `partPotential` is always nonnegative. -/
theorem partPotential_nonneg {n : ℕ} {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (thresh : F) (𝒦 : Finset (Finset (Fin n))) :
    0 ≤ partPotential thresh 𝒦 :=
  Finset.sum_nonneg fun _ _ => le_max_left 0 _

/-- On the empty cut family `∅`, `partPotential thresh ∅ ≤ n` whenever `0 ≤ thresh`. -/
theorem partPotential_empty_le {n : ℕ} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {thresh : F} (ht : 0 ≤ thresh) :
    partPotential (n := n) thresh ∅ ≤ (n : F) := by
  by_cases hn0 : n = 0
  · subst hn0; simp [partPotential, partsOf]
  · have hparts : partsOf (n := n) ∅ = {Finset.univ} := by
      ext U
      simp only [partsOf, compOf, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨v, rfl⟩
        ext u; simp
      · rintro rfl
        refine ⟨⟨0, Nat.pos_of_ne_zero hn0⟩, ?_⟩
        ext u; simp
    unfold partPotential
    rw [hparts, Finset.sum_singleton, Finset.card_univ, Fintype.card_fin]
    exact max_le (Nat.cast_nonneg n) (by linarith)

/-- Exact partition-refinement potential drop: inserting a cut `C` that splits some component
`U₀ ∈ partsOf 𝒦` into two parts `U₀ ∩ C` and `U₀ \ C` each of size `≥ thresh` decreases
`partPotential thresh` by at least `thresh`. -/
theorem partPotential_insert_drop {n : ℕ} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {thresh : F} (ht : 0 ≤ thresh)
    (𝒦 : Finset (Finset (Fin n))) (C : Finset (Fin n))
    {U₀ : Finset (Fin n)} (hU₀ : U₀ ∈ partsOf 𝒦)
    (hL : thresh ≤ ((U₀ ∩ C).card : F)) (hR : thresh ≤ ((U₀ \ C).card : F)) :
    partPotential thresh (insert C 𝒦) + thresh ≤ partPotential thresh 𝒦 := by
  let refine : Finset (Fin n) → Finset (Finset (Fin n)) := fun U =>
    ({U ∩ C, U \ C} : Finset (Finset (Fin n))).filter Finset.Nonempty
  have hcomp_ins : ∀ v : Fin n,
      compOf (insert C 𝒦) v =
        if v ∈ C then compOf 𝒦 v ∩ C else compOf 𝒦 v \ C := by
    intro v
    ext u
    split_ifs with hv <;> simp [compOf, hv, and_comm]
  have hbi : partsOf (insert C 𝒦) = (partsOf 𝒦).biUnion refine := by
    ext W
    simp only [Finset.mem_biUnion, refine, Finset.mem_filter, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hW
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hW
      refine ⟨compOf 𝒦 v, Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩, ?_,
        ⟨v, mem_compOf_self _ v⟩⟩
      rw [hcomp_ins v]
      by_cases hv : v ∈ C <;> simp [hv]
    · rintro ⟨U, hU, hWU | hWU, hWne⟩
      · obtain ⟨v, hv⟩ := hWne
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hU
        rw [hWU] at hv ⊢
        have hvU : v ∈ compOf 𝒦 u := (Finset.mem_inter.mp hv).1
        have hvC : v ∈ C := (Finset.mem_inter.mp hv).2
        refine Finset.mem_image.mpr ⟨v, Finset.mem_univ v, ?_⟩
        rw [hcomp_ins v, ite_eq_left_iff.mpr (fun h => False.elim (h hvC)), compOf_eq_of_mem hvU]
      · obtain ⟨v, hv⟩ := hWne
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hU
        rw [hWU] at hv ⊢
        have hvU : v ∈ compOf 𝒦 u := (Finset.mem_sdiff.mp hv).1
        have hvC : v ∉ C := (Finset.mem_sdiff.mp hv).2
        refine Finset.mem_image.mpr ⟨v, Finset.mem_univ v, ?_⟩
        rw [hcomp_ins v, ite_eq_right_iff.mpr (fun h => False.elim (hvC h)), compOf_eq_of_mem hvU]
  have hdisj : (partsOf 𝒦 : Set (Finset (Fin n))).PairwiseDisjoint refine := by
    intro U₁ hU₁ U₂ hU₂ hne
    change Disjoint (refine U₁) (refine U₂)
    rw [Finset.disjoint_left]
    intro W hW1 hW2
    have h1 := Finset.mem_filter.mp hW1
    have h2 := Finset.mem_filter.mp hW2
    obtain ⟨v, hv⟩ := h1.2
    have hv1 : v ∈ U₁ := by
      rcases Finset.mem_insert.mp h1.1 with rfl | h
      · exact (Finset.mem_inter.mp hv).1
      · rw [Finset.mem_singleton.mp h] at hv; exact (Finset.mem_sdiff.mp hv).1
    have hv2 : v ∈ U₂ := by
      rcases Finset.mem_insert.mp h2.1 with rfl | h
      · exact (Finset.mem_inter.mp hv).1
      · rw [Finset.mem_singleton.mp h] at hv; exact (Finset.mem_sdiff.mp hv).1
    exact Finset.disjoint_left.mp (partsOf_pairwiseDisjoint 𝒦 hU₁ hU₂ hne) hv1 hv2
  have hsplit_le : ∀ U : Finset (Fin n),
      (∑ W ∈ refine U, max 0 ((W.card : F) - thresh)) ≤ max 0 ((U.card : F) - thresh) := by
    intro U
    have hcardU : ((U ∩ C).card : F) + ((U \ C).card : F) = (U.card : F) := by
      exact_mod_cast Finset.card_inter_add_card_sdiff U C
    by_cases h1 : (U ∩ C).Nonempty <;> by_cases h2 : (U \ C).Nonempty
    · have hne_parts : U ∩ C ≠ U \ C := by
        intro heq
        obtain ⟨a, ha⟩ := h1
        have ha' : a ∈ U \ C := heq ▸ ha
        exact (Finset.mem_sdiff.mp ha').2 (Finset.mem_inter.mp ha).2
      have href : refine U = {U ∩ C, U \ C} := by
        ext W
        simp only [refine, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · exact And.left
        · rintro (rfl | rfl) <;> simp [h1, h2]
      rw [href, Finset.sum_pair hne_parts]
      have ha_nn : (0 : F) ≤ ((U ∩ C).card : F) := Nat.cast_nonneg _
      have hb_nn : (0 : F) ≤ ((U \ C).card : F) := Nat.cast_nonneg _
      rcases le_total ((U ∩ C).card : F) thresh with ha | ha <;>
        rcases le_total ((U \ C).card : F) thresh with hb | hb
      · rw [max_eq_left (by linarith), max_eq_left (by linarith), add_zero]
        exact le_max_left 0 _
      · rw [max_eq_left (by linarith), max_eq_right (by linarith), zero_add]
        exact le_trans (by linarith) (le_max_right 0 _)
      · rw [max_eq_right (by linarith), max_eq_left (by linarith), add_zero]
        exact le_trans (by linarith) (le_max_right 0 _)
      · rw [max_eq_right (by linarith), max_eq_right (by linarith)]
        exact le_trans (by linarith) (le_max_right 0 _)
    · have href : refine U = {U ∩ C} := by
        ext W
        simp only [refine, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hWne⟩
          · rfl
          · exact False.elim (h2 hWne)
        · rintro rfl; exact ⟨Or.inl rfl, h1⟩
      rw [href, Finset.sum_singleton]
      have hcard0 : ((U \ C).card : F) = 0 := by
        rw [Finset.not_nonempty_iff_eq_empty] at h2; simp [h2]
      rw [show ((U ∩ C).card : F) = (U.card : F) by linarith]
    · have href : refine U = {U \ C} := by
        ext W
        simp only [refine, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hWne⟩
          · exact False.elim (h1 hWne)
          · rfl
        · rintro rfl; exact ⟨Or.inr rfl, h2⟩
      rw [href, Finset.sum_singleton]
      have hcard0 : ((U ∩ C).card : F) = 0 := by
        rw [Finset.not_nonempty_iff_eq_empty] at h1; simp [h1]
      rw [show ((U \ C).card : F) = (U.card : F) by linarith]
    · have href : refine U = ∅ := by
        ext W
        simp only [refine, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
          Finset.notMem_empty, iff_false]
        rintro ⟨rfl | rfl, hWne⟩
        · exact h1 hWne
        · exact h2 hWne
      rw [href, Finset.sum_empty]
      exact le_max_left 0 _
  have hU₀_drop :
      (∑ W ∈ refine U₀, max 0 ((W.card : F) - thresh)) + thresh ≤
        max 0 ((U₀.card : F) - thresh) := by
    have hcardU₀ : ((U₀ ∩ C).card : F) + ((U₀ \ C).card : F) = (U₀.card : F) := by
      exact_mod_cast Finset.card_inter_add_card_sdiff U₀ C
    by_cases h0 : thresh = 0
    · have hsp := hsplit_le U₀
      rw [h0] at hsp ⊢
      linarith
    · have htpos : 0 < thresh := lt_of_le_of_ne ht (Ne.symm h0)
      have h1 : (U₀ ∩ C).Nonempty := Finset.card_pos.mp (by
        by_contra hc; push Not at hc
        have hc0 : (U₀ ∩ C).card = 0 := Nat.eq_zero_of_le_zero hc
        rw [hc0, Nat.cast_zero] at hL; linarith)
      have h2 : (U₀ \ C).Nonempty := Finset.card_pos.mp (by
        by_contra hc; push Not at hc
        have hc0 : (U₀ \ C).card = 0 := Nat.eq_zero_of_le_zero hc
        rw [hc0, Nat.cast_zero] at hR; linarith)
      have hne_parts : U₀ ∩ C ≠ U₀ \ C := by
        intro heq
        obtain ⟨a, ha⟩ := h1
        have ha' : a ∈ U₀ \ C := heq ▸ ha
        exact (Finset.mem_sdiff.mp ha').2 (Finset.mem_inter.mp ha).2
      have href : refine U₀ = {U₀ ∩ C, U₀ \ C} := by
        ext W
        simp only [refine, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · exact And.left
        · rintro (rfl | rfl) <;> simp [h1, h2]
      rw [href, Finset.sum_pair hne_parts, max_eq_right (by linarith), max_eq_right (by linarith)]
      exact le_trans (by linarith) (le_max_right 0 _)
  unfold partPotential
  rw [hbi, Finset.sum_biUnion hdisj]
  have hsum_rest :
      (∑ U ∈ (partsOf 𝒦).erase U₀, ∑ W ∈ refine U, max 0 ((W.card : F) - thresh)) ≤
        ∑ U ∈ (partsOf 𝒦).erase U₀, max 0 ((U.card : F) - thresh) :=
    Finset.sum_le_sum fun U _ => hsplit_le U
  rw [← Finset.add_sum_erase _ _ hU₀, ← Finset.add_sum_erase _ _ hU₀]
  linarith

/-- Existence of a maximally balanced-splitting subfamily `𝒦 ⊆ 𝒞` with `(𝒦.card : F) * thresh ≤ n`
such that no remaining cut `C ∈ 𝒞` splits any `U ∈ partsOf 𝒦` into two parts of size `≥ thresh`. -/
theorem exists_balanced_cut_refinement {n : ℕ} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {thresh : F} (ht : 0 < thresh) (𝒞 : Finset (Finset (Fin n))) :
    ∃ 𝒦 : Finset (Finset (Fin n)),
      𝒦 ⊆ 𝒞 ∧
      (𝒦.card : F) * thresh ≤ (n : F) ∧
      ∀ C ∈ 𝒞, ∀ U ∈ partsOf 𝒦,
        ((U ∩ C).card : F) < thresh ∨ ((U \ C).card : F) < thresh := by
  have haux : ∀ (r : ℕ) (𝒦 : Finset (Finset (Fin n))),
      𝒦 ⊆ 𝒞 → (𝒞 \ 𝒦).card = r →
      partPotential thresh 𝒦 + (𝒦.card : F) * thresh ≤ (n : F) →
      ∃ 𝒦' : Finset (Finset (Fin n)),
        𝒦' ⊆ 𝒞 ∧
        (𝒦'.card : F) * thresh ≤ (n : F) ∧
        ∀ C ∈ 𝒞, ∀ U ∈ partsOf 𝒦',
          ((U ∩ C).card : F) < thresh ∨ ((U \ C).card : F) < thresh := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
        intro 𝒦 hsub hrcard hinv
        by_cases hex : ∃ C ∈ 𝒞, ∃ U ∈ partsOf 𝒦,
            thresh ≤ ((U ∩ C).card : F) ∧ thresh ≤ ((U \ C).card : F)
        · obtain ⟨C, hC, U₀, hU₀, hL, hR⟩ := hex
          have hCnot : C ∉ 𝒦 := by
            intro hCK
            obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hU₀
            by_cases hv : v ∈ C
            · have hempty : compOf 𝒦 v \ C = ∅ := by
                ext u
                simp only [Finset.mem_sdiff, compOf, Finset.mem_filter, Finset.mem_univ,
                  true_and, Finset.notMem_empty, iff_false, not_and, not_not]
                intro hu
                exact (hu C hCK).mpr hv
              rw [hempty, Finset.card_empty, Nat.cast_zero] at hR
              linarith
            · have hempty : compOf 𝒦 v ∩ C = ∅ := by
                ext u
                simp only [Finset.mem_inter, compOf, Finset.mem_filter, Finset.mem_univ,
                  true_and, Finset.notMem_empty, iff_false, not_and]
                intro hu huC
                exact hv ((hu C hCK).mp huC)
              rw [hempty, Finset.card_empty, Nat.cast_zero] at hL
              linarith
          have hdrop := partPotential_insert_drop (le_of_lt ht) 𝒦 C hU₀ hL hR
          have hcard_ins : ((insert C 𝒦).card : F) = (𝒦.card : F) + 1 := by
            rw [Finset.card_insert_of_notMem hCnot, Nat.cast_add, Nat.cast_one]
          have hinv' : partPotential thresh (insert C 𝒦) + ((insert C 𝒦).card : F) * thresh ≤
              (n : F) := by
            rw [hcard_ins]; linarith
          have hr' : (𝒞 \ insert C 𝒦).card < r := by
            rw [← hrcard]
            have hss : 𝒞 \ insert C 𝒦 ⊂ 𝒞 \ 𝒦 := by
              rw [Finset.ssubset_iff_of_subset]
              · refine ⟨C, Finset.mem_sdiff.mpr ⟨hC, hCnot⟩, by simp⟩
              · intro x hx
                have hx' := Finset.mem_sdiff.mp hx
                exact Finset.mem_sdiff.mpr ⟨hx'.1, fun h => hx'.2 (Finset.mem_insert_of_mem h)⟩
            exact Finset.card_lt_card hss
          exact ih _ hr' (insert C 𝒦) (Finset.insert_subset hC hsub) rfl hinv'
        · refine ⟨𝒦, hsub, ?_, ?_⟩
          · have hnn := partPotential_nonneg thresh 𝒦
            linarith
          · intro C hC U hU
            by_contra hboth
            push Not at hboth
            exact hex ⟨C, hC, U, hU, hboth.1, hboth.2⟩
  exact haux (𝒞 \ ∅).card ∅ (Finset.empty_subset 𝒞) rfl
    (by simp [partPotential_empty_le (le_of_lt ht)])

/-- Explicit rational edge-cover constant for repaired `RSW '18` Lemma 8 with `α = β = (1 - ε) / 5`:
`rswConst ε = (1 + ε) / β + 2 * (1 + ε) * (1 + ε + β) / (β * β)`. -/
def rswConst {F : Type} [Field F] (ε : F) : F :=
  let β := (1 - ε) / 5
  (1 + ε) / β + 2 * (1 + ε) * (1 + ε + β) / (β * β)

/-- Exact evaluations of `rswConst`: `65` at `ε = 0` and `495` at `ε = 1 / 2`. -/
theorem rswConst_evals :
    rswConst (0 : ℚ) = 65 ∧ rswConst (1 / 2 : ℚ) = 495 := by
  unfold rswConst
  norm_num

/-- **Lemma 42 (Inlined Repaired `RSW '18` Lemma 8, `lemma42_rsw18_repaired_edge_cover`):**
For any simple graph `G` on `n ≥ 2` vertices with minimum degree `d = minSimpleDeg G hn` and
minimum cut weight `λ = minCutWeight G hn`, and any `0 ≤ ε < 1`, the set `E_C` of all edges
participating in non-star cuts of weight at most `λ + ε * d` satisfies
`|E_C| ≤ rswConst ε * n`, proved via the internal-degree hub filter
`S' = {v ∈ S : deg_U(v) ≤ (1 + ε + β) * d}` with exact `d`-cancellation. -/
theorem lemma42_rsw18_repaired_edge_cover {n : ℕ} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {G : WeightedGraph n F} (hsim : IsSimpleGraph G) (hn : 2 ≤ n)
    {ε : F} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    let d := minSimpleDeg G hn
    let 𝒞 := Finset.univ.filter fun X : Finset (Fin n) =>
      IsNonStarCut n X ∧ cutWeight G X ≤ minCutWeight G hn + ε * (d : F)
    let E_C := (supportEdges G).filter fun e => ∃ C ∈ 𝒞, edgeCrosses C e
    (E_C.card : F) ≤ rswConst ε * (n : F) := by
  intro d 𝒞 E_C
  let β : F := (1 - ε) / 5
  have hβpos : 0 < β := by dsimp only [β]; linarith
  have hrsw_nn : 0 ≤ rswConst ε := by
    unfold rswConst
    have h1 : 0 < 1 + ε := by linarith
    have h2 : 0 < (1 - ε) / 5 := hβpos
    positivity
  by_cases hd0 : d = 0
  · have hmc0 : minCutWeight G hn = 0 := by
      have h1 := minCutWeight_nonneg G hn
      have h2 := minCutWeight_le_minSimpleDeg hsim hn
      rw [show minSimpleDeg G hn = 0 from hd0, Nat.cast_zero] at h2
      linarith
    have hEC_empty : E_C = ∅ := by
      ext e
      simp only [E_C, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_exists]
      intro he C hC hcr
      have hCw := (Finset.mem_filter.mp hC).2.2
      rw [hmc0, show d = 0 from hd0, Nat.cast_zero, mul_zero, add_zero,
        cutWeight_simple_eq_card hsim C] at hCw
      have hpos : 0 < (((supportEdges G).filter (edgeCrosses C)).card : F) := by
        exact_mod_cast Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hcr⟩⟩
      linarith
    rw [hEC_empty, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg hrsw_nn (Nat.cast_nonneg n)
  · have hdpos_nat : 0 < d := Nat.pos_of_ne_zero hd0
    have hdpos : (0 : F) < (d : F) := Nat.cast_pos.mpr hdpos_nat
    have hthresh : 0 < β * (d : F) := mul_pos hβpos hdpos
    obtain ⟨𝒦, h𝒦sub, h𝒦card, h𝒦max⟩ := exists_balanced_cut_refinement hthresh 𝒞
    let E_K := (supportEdges G).filter fun e => ∃ C ∈ 𝒦, edgeCrosses C e
    have hmc_le_d : minCutWeight G hn ≤ (d : F) := minCutWeight_le_minSimpleDeg hsim hn
    have hEK_le : (E_K.card : F) ≤ (𝒦.card : F) * ((1 + ε) * (d : F)) := by
      have hsub_u : E_K ⊆ 𝒦.biUnion fun C => (supportEdges G).filter (edgeCrosses C) := by
        intro e he
        obtain ⟨hes, C, hC, hcr⟩ := Finset.mem_filter.mp he
        exact Finset.mem_biUnion.mpr ⟨C, hC, Finset.mem_filter.mpr ⟨hes, hcr⟩⟩
      have h1 : (E_K.card : F) ≤
          ∑ C ∈ 𝒦, (((supportEdges G).filter (edgeCrosses C)).card : F) := by
        have hnat : E_K.card ≤ ∑ C ∈ 𝒦, ((supportEdges G).filter (edgeCrosses C)).card :=
          (Finset.card_le_card hsub_u).trans Finset.card_biUnion_le
        exact_mod_cast hnat
      have h2 : ∀ C ∈ 𝒦,
          (((supportEdges G).filter (edgeCrosses C)).card : F) ≤ (1 + ε) * (d : F) := by
        intro C hC
        rw [← cutWeight_simple_eq_card hsim C]
        have hCw := (Finset.mem_filter.mp (h𝒦sub hC)).2.2
        linarith
      calc (E_K.card : F) ≤ ∑ C ∈ 𝒦, (((supportEdges G).filter (edgeCrosses C)).card : F) := h1
        _ ≤ ∑ _C ∈ 𝒦, ((1 + ε) * (d : F)) := Finset.sum_le_sum h2
        _ = (𝒦.card : F) * ((1 + ε) * (d : F)) := by simp
    let degK : Fin n → ℕ := fun v => (E_K.filter fun e => e.val.1 = v ∨ e.val.2 = v).card
    let degU : Fin n → ℕ :=
      fun v => ((supportEdges G \ E_K).filter fun e => e.val.1 = v ∨ e.val.2 = v).card
    let S : Finset (Fin n) := Finset.univ.filter fun v => β * (d : F) ≤ (degK v : F)
    let S' : Finset (Fin n) := S.filter fun v => (degU v : F) ≤ (1 + ε + β) * (d : F)
    let E_S' : Finset (EdgeSlot n) :=
      (supportEdges G \ E_K).filter fun e => e.val.1 ∈ S' ∨ e.val.2 ∈ S'
    have hS_bound : (S.card : F) * (β * (d : F)) ≤ 2 * (E_K.card : F) := by
      have h1 : (S.card : F) * (β * (d : F)) ≤ ∑ v ∈ S, (degK v : F) := by
        calc (S.card : F) * (β * (d : F)) = ∑ _v ∈ S, (β * (d : F)) := by simp
          _ ≤ ∑ v ∈ S, (degK v : F) :=
            Finset.sum_le_sum fun v hv => (Finset.mem_filter.mp hv).2
      have h2 : (∑ v ∈ S, (degK v : F)) ≤ ∑ v : Fin n, (degK v : F) :=
        Finset.sum_le_univ_sum_of_nonneg fun v => Nat.cast_nonneg _
      have h3 : (∑ v : Fin n, (degK v : F)) = 2 * (E_K.card : F) := by
        exact_mod_cast sum_incident_eq_two_mul_card E_K
      linarith
    have hES'_le : (E_S'.card : F) ≤ (S'.card : F) * ((1 + ε + β) * (d : F)) := by
      have hsub_u : E_S' ⊆ S'.biUnion fun v =>
          (supportEdges G \ E_K).filter fun e => e.val.1 = v ∨ e.val.2 = v := by
        intro e he
        obtain ⟨heU, h1 | h2⟩ := Finset.mem_filter.mp he
        · exact Finset.mem_biUnion.mpr ⟨e.val.1, h1, Finset.mem_filter.mpr ⟨heU, Or.inl rfl⟩⟩
        · exact Finset.mem_biUnion.mpr ⟨e.val.2, h2, Finset.mem_filter.mpr ⟨heU, Or.inr rfl⟩⟩
      have h1 : (E_S'.card : F) ≤ ∑ v ∈ S', (degU v : F) := by
        have hnat : E_S'.card ≤ ∑ v ∈ S', degU v :=
          (Finset.card_le_card hsub_u).trans Finset.card_biUnion_le
        exact_mod_cast hnat
      calc (E_S'.card : F) ≤ ∑ v ∈ S', (degU v : F) := h1
        _ ≤ ∑ _v ∈ S', ((1 + ε + β) * (d : F)) :=
          Finset.sum_le_sum fun v hv => (Finset.mem_filter.mp hv).2
        _ = (S'.card : F) * ((1 + ε + β) * (d : F)) := by simp
    have hcover : E_C ⊆ E_K ∪ E_S' := by
      intro e heC
      obtain ⟨heSup, C, hC, hcr⟩ := Finset.mem_filter.mp heC
      by_cases heK : e ∈ E_K
      · exact Finset.mem_union_left _ heK
      · apply Finset.mem_union_right
        refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨heSup, heK⟩, ?_⟩
        have hsame : e.val.2 ∈ compOf 𝒦 e.val.1 := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun K hK => ?_⟩
          by_contra hiff
          exact heK (Finset.mem_filter.mpr ⟨heSup, K, hK, fun heq =>
            hiff (by rw [heq])⟩)
        let U := compOf 𝒦 e.val.1
        have hU_mem : U ∈ partsOf 𝒦 := Finset.mem_image.mpr ⟨e.val.1, Finset.mem_univ _, rfl⟩
        have h1U : e.val.1 ∈ U := mem_compOf_self 𝒦 e.val.1
        have h2U : e.val.2 ∈ U := hsame
        have hv_in_small : ∃ v : Fin n, (v = e.val.1 ∨ v = e.val.2) ∧
            ∃ B : Finset (Fin n), v ∈ B ∧ ((B.card : F) < β * (d : F)) ∧
              (∀ y ∈ U, ((y ∈ C) ↔ (v ∈ C)) → y ∈ B) := by
          rcases h𝒦max C hC U hU_mem with hsm | hsm
          · by_cases h1C : e.val.1 ∈ C
            · refine ⟨e.val.1, Or.inl rfl, U ∩ C, Finset.mem_inter.mpr ⟨h1U, h1C⟩, hsm, ?_⟩
              intro y hy hiff
              exact Finset.mem_inter.mpr ⟨hy, hiff.mpr h1C⟩
            · have h2C : e.val.2 ∈ C := by
                by_contra h2n; exact hcr (by simp [h1C, h2n])
              refine ⟨e.val.2, Or.inr rfl, U ∩ C, Finset.mem_inter.mpr ⟨h2U, h2C⟩, hsm, ?_⟩
              intro y hy hiff
              exact Finset.mem_inter.mpr ⟨hy, hiff.mpr h2C⟩
          · by_cases h1C : e.val.1 ∈ C
            · have h2C : e.val.2 ∉ C := fun h2C => hcr (by simp [h1C, h2C])
              refine ⟨e.val.2, Or.inr rfl, U \ C, Finset.mem_sdiff.mpr ⟨h2U, h2C⟩, hsm, ?_⟩
              intro y hy hiff
              exact Finset.mem_sdiff.mpr ⟨hy, fun hyC => h2C (hiff.mp hyC)⟩
            · refine ⟨e.val.1, Or.inl rfl, U \ C, Finset.mem_sdiff.mpr ⟨h1U, h1C⟩, hsm, ?_⟩
              intro y hy hiff
              exact Finset.mem_sdiff.mpr ⟨hy, fun hyC => h1C (hiff.mp hyC)⟩
        obtain ⟨v, hv_end, B, hvB, hBcard, hBsame⟩ := hv_in_small
        have hUv : compOf 𝒦 v = U := by
          rcases hv_end with rfl | rfl
          · rfl
          · exact compOf_eq_of_mem hsame
        have hvS' : v ∈ S' := by
          have hC_props := (Finset.mem_filter.mp hC).2
          have hdeg_ge : (d : F) ≤ (simpleDeg G v : F) := by exact_mod_cast minSimpleDeg_le G hn v
          have h_other_mem : ∀ e' ∈ supportEdges G \ E_K, (e'.val.1 = v ∨ e'.val.2 = v) →
              ∃ y : Fin n, y ≠ v ∧ y ∈ U ∧
                ((e'.val.1 = v ∧ e'.val.2 = y) ∨ (e'.val.2 = v ∧ e'.val.1 = y)) := by
            intro e' he' hinc
            have he'notK : e' ∉ E_K := (Finset.mem_sdiff.mp he').2
            have he'sup : e' ∈ supportEdges G := (Finset.mem_sdiff.mp he').1
            have hsame' : e'.val.2 ∈ compOf 𝒦 e'.val.1 := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun K hK => ?_⟩
              by_contra hiff
              exact he'notK (Finset.mem_filter.mpr ⟨he'sup, K, hK, fun heq => hiff (by rw [heq])⟩)
            rcases hinc with h1 | h2
            · refine ⟨e'.val.2, fun h => ne_of_lt e'.property (h1.trans h.symm), ?_, Or.inl ⟨h1, rfl⟩⟩
              rw [← hUv, ← h1]; exact hsame'
            · refine ⟨e'.val.1, fun h => ne_of_lt e'.property (h.trans h2.symm), ?_, Or.inr ⟨h2, rfl⟩⟩
              have hcomp_eq : compOf 𝒦 e'.val.1 = U := by
                rw [← hUv, ← h2]; exact (compOf_eq_of_mem hsame').symm
              rw [← hcomp_eq]; exact mem_compOf_self 𝒦 e'.val.1
          let inU := (supportEdges G \ E_K).filter fun e' =>
            (e'.val.1 = v ∨ e'.val.2 = v) ∧ ¬edgeCrosses C e'
          have hinU_le_B : inU.card ≤ B.card := by
            let other : EdgeSlot n → Fin n := fun e' =>
              if e'.val.1 = v then e'.val.2 else e'.val.1
            have hinj : Set.InjOn other (inU : Set (EdgeSlot n)) := by
              intro a ha b hb hab
              have ha' := Finset.mem_filter.mp ha
              have hb' := Finset.mem_filter.mp hb
              dsimp only [other] at hab
              rcases ha'.2.1 with ha1 | ha2 <;> rcases hb'.2.1 with hb1 | hb2
              · simp only [ha1, hb1, ↓reduceIte] at hab
                exact Subtype.ext (Prod.ext (ha1.trans hb1.symm) hab)
              · have hb1n : b.val.1 ≠ v := fun h => ne_of_lt b.property (h.trans hb2.symm)
                simp only [ha1, hb1n, ↓reduceIte] at hab
                have hlt1 : v < a.val.2 := ha1 ▸ a.property
                have hlt2 : b.val.1 < v := hb2 ▸ b.property
                rw [hab] at hlt1; exact False.elim (lt_asymm hlt1 hlt2)
              · have ha1n : a.val.1 ≠ v := fun h => ne_of_lt a.property (h.trans ha2.symm)
                simp only [ha1n, hb1, ↓reduceIte] at hab
                have hlt1 : a.val.1 < v := ha2 ▸ a.property
                have hlt2 : v < b.val.2 := hb1 ▸ b.property
                rw [hab] at hlt1; exact False.elim (lt_asymm hlt1 hlt2)
              · have ha1n : a.val.1 ≠ v := fun h => ne_of_lt a.property (h.trans ha2.symm)
                have hb1n : b.val.1 ≠ v := fun h => ne_of_lt b.property (h.trans hb2.symm)
                simp only [ha1n, hb1n, ↓reduceIte] at hab
                exact Subtype.ext (Prod.ext hab (ha2.trans hb2.symm))
            have himg : inU.image other ⊆ B := by
              intro y hy
              obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp hy
              have he'f := Finset.mem_filter.mp he'
              obtain ⟨z, _, hzU, hz⟩ := h_other_mem e' he'f.1 he'f.2.1
              have hoth : other e' = z := by
                rcases hz with ⟨h1, h2⟩ | ⟨h2, h1⟩
                · dsimp only [other]; rw [ite_eq_left_iff.mpr fun hc => False.elim (hc h1), h2]
                · have h1n : e'.val.1 ≠ v := fun h => ne_of_lt e'.property (h.trans h2.symm)
                  dsimp only [other]; rw [ite_eq_right_iff.mpr fun hc => False.elim (h1n hc), h1]
              rw [hoth]
              apply hBsame z hzU
              have hnc : ¬edgeCrosses C e' := he'f.2.2
              unfold edgeCrosses at hnc
              push Not at hnc
              rcases hz with ⟨h1, h2⟩ | ⟨h2, h1⟩
              · rw [h1, h2] at hnc; exact hnc.symm.to_iff
              · rw [h1, h2] at hnc; exact hnc.to_iff
            rw [← Finset.card_image_of_injOn hinj]
            exact Finset.card_le_card himg
          have hvS : v ∈ S := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩
            by_contra hlt
            push Not at hlt
            let inE := (supportEdges G).filter fun e' =>
              (e'.val.1 = v ∨ e'.val.2 = v) ∧ ¬edgeCrosses C e'
            have hinE_sub : inE ⊆ (E_K.filter fun e' => e'.val.1 = v ∨ e'.val.2 = v) ∪ inU := by
              intro e' he'
              have he'f := Finset.mem_filter.mp he'
              by_cases hk : e' ∈ E_K
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hk, he'f.2.1⟩)
              · exact Finset.mem_union_right _
                  (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨he'f.1, hk⟩, he'f.2⟩)
            have hinE_le : (inE.card : F) ≤ (degK v : F) + (B.card : F) := by
              have hnat : inE.card ≤ degK v + B.card :=
                (Finset.card_le_card hinE_sub).trans
                  ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hinU_le_B _))
              exact_mod_cast hnat
            have hmove := simple_cut_move_vertex hsim C v
            dsimp only at hmove
            have hnt' := isNontrivialCut_move_of_nonStar hC_props.1 v
            have hmin' := minCutWeight_le G hn hnt'
            have hβ_lt : 2 * (β + β) < 1 - ε := by dsimp only [β]; linarith
            have hmul_lt : (2 * (β + β)) * (d : F) < (1 - ε) * (d : F) :=
              mul_lt_mul_of_pos_right hβ_lt hdpos
            linarith
          refine Finset.mem_filter.mpr ⟨hvS, ?_⟩
          have hdegU_sub :
              ((supportEdges G \ E_K).filter fun e' => e'.val.1 = v ∨ e'.val.2 = v) ⊆
                inU ∪ (supportEdges G).filter (edgeCrosses C) := by
            intro e' he'
            have he'f := Finset.mem_filter.mp he'
            by_cases hcr' : edgeCrosses C e'
            · exact Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp he'f.1).1, hcr'⟩)
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he'f.1, he'f.2, hcr'⟩)
          have hdegU_le : (degU v : F) ≤ (B.card : F) + cutWeight G C := by
            rw [cutWeight_simple_eq_card hsim C]
            have hnat : degU v ≤ B.card + ((supportEdges G).filter (edgeCrosses C)).card :=
              (Finset.card_le_card hdegU_sub).trans
                ((Finset.card_union_le _ _).trans (Nat.add_le_add_right hinU_le_B _))
            exact_mod_cast hnat
          linarith [hC_props.2]
        rcases hv_end with rfl | rfl
        · exact Or.inl hvS'
        · exact Or.inr hvS'
    have hS'_le_S : (S'.card : F) ≤ (S.card : F) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ S)
    have hEK_n : (E_K.card : F) ≤ ((1 + ε) / β) * (n : F) := by
      have h1 : (E_K.card : F) * β ≤ (1 + ε) * ((𝒦.card : F) * (β * (d : F))) := by
        have hmul := mul_le_mul_of_nonneg_right hEK_le (le_of_lt hβpos)
        linarith
      have h2 : (1 + ε) * ((𝒦.card : F) * (β * (d : F))) ≤ (1 + ε) * (n : F) :=
        mul_le_mul_of_nonneg_left h𝒦card (by linarith)
      rw [div_mul_eq_mul_div, le_div_iff₀ hβpos]
      linarith
    have hSd_n : (S.card : F) * (d : F) ≤ (2 * (1 + ε) / (β * β)) * (n : F) := by
      have h1 : (S.card : F) * (d : F) * (β * β) ≤ 2 * (E_K.card : F) * β := by
        have hmul := mul_le_mul_of_nonneg_right hS_bound (le_of_lt hβpos)
        linarith
      have h2 : 2 * (E_K.card : F) * β ≤ 2 * (1 + ε) * (n : F) := by
        have hmul := mul_le_mul_of_nonneg_right hEK_n (le_of_lt hβpos)
        have hcancel : (1 + ε) / β * (n : F) * β = (1 + ε) * (n : F) := by
          field_simp [ne_of_gt hβpos]
        linarith
      rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hβpos hβpos)]
      linarith
    have hES'_n : (E_S'.card : F) ≤ (2 * (1 + ε) * (1 + ε + β) / (β * β)) * (n : F) := by
      have hfac_nn : 0 ≤ 1 + ε + β := by linarith
      have h1 : (E_S'.card : F) ≤ (S.card : F) * (d : F) * (1 + ε + β) := by
        have hmul := mul_le_mul_of_nonneg_right hS'_le_S (mul_nonneg hfac_nn (le_of_lt hdpos))
        have hrw : (S.card : F) * ((1 + ε + β) * (d : F)) =
            (S.card : F) * (d : F) * (1 + ε + β) := by ring
        linarith
      have h2 := mul_le_mul_of_nonneg_right hSd_n hfac_nn
      calc (E_S'.card : F) ≤ (S.card : F) * (d : F) * (1 + ε + β) := h1
        _ ≤ (2 * (1 + ε) / (β * β)) * (n : F) * (1 + ε + β) := h2
        _ = (2 * (1 + ε) * (1 + ε + β) / (β * β)) * (n : F) := by ring
    have hEC_le : (E_C.card : F) ≤ (E_K.card : F) + (E_S'.card : F) := by
      have hnat : E_C.card ≤ E_K.card + E_S'.card :=
        (Finset.card_le_card hcover).trans (Finset.card_union_le E_K E_S')
      exact_mod_cast hnat
    unfold rswConst
    dsimp only [β] at hEK_n hES'_n
    dsimp only
    linarith

/-- Concrete 25-vertex hub-plus-cliques simple graph witnessing why the naive `|S| · d_min` bound
fails without the internal-degree filter `S'`: vertex `0` is adjacent to 6 vertices in each of
three 8-vertex cliques (`1..8`, `9..16`, `17..24`), giving `deg(0) = 18 > 7 = d_min`. -/
def hubCliquesGraph : WeightedGraph 25 ℚ where
  w e :=
    let u := e.val.1.val
    let v := e.val.2.val
    if u = 0 then
      if (1 ≤ v ∧ v ≤ 6) ∨ (9 ≤ v ∧ v ≤ 14) ∨ (17 ≤ v ∧ v ≤ 22) then 1 else 0
    else if (1 ≤ u ∧ v ≤ 8) ∨ (9 ≤ u ∧ v ≤ 16) ∨ (17 ≤ u ∧ v ≤ 24) then 1 else 0
  w_nonneg e := by
    dsimp only
    split_ifs <;> norm_num

/-- **Hub-Degree Counterexample Witness (`rsw18_hub_degree_counterexample`):** `hubCliquesGraph` is
a simple 25-vertex graph with minimum degree `d_min = 7`, while hub vertex `0` has degree `18 > 7`,
refuting the unguarded `|S| · d_min` incident-edge bound. -/
theorem rsw18_hub_degree_counterexample :
    IsSimpleGraph hubCliquesGraph ∧
      simpleDeg hubCliquesGraph ⟨0, by omega⟩ = 18 ∧
      minSimpleDeg hubCliquesGraph (by omega) = 7 ∧
      minSimpleDeg hubCliquesGraph (by omega) < simpleDeg hubCliquesGraph ⟨0, by omega⟩ := by
  have hsim : IsSimpleGraph hubCliquesGraph := by
    intro e
    dsimp only [hubCliquesGraph]
    split_ifs <;> simp
  refine ⟨hsim, by decide, by decide, by decide⟩

/-! ## Section 2: Simple Near-Mincuts Linear Bound (`Theorem 41`) & `α = 2` Sharpness -/

/-- **Theorem 41 (`theorem41_simple_nearMinCutDim_linear`):** For every simple `n`-vertex graph `G`
(`n ≥ 2`) and every `1 ≤ α < 2`, the `α`-near-mincut dimension is linear in `n`:
`(nearMinCutDim G hn α : F) ≤ (1 + rswConst (α - 1)) * n`. -/
theorem theorem41_simple_nearMinCutDim_linear {n : ℕ} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {G : WeightedGraph n F} (hsim : IsSimpleGraph G) (hn : 2 ≤ n)
    {α : F} (hα1 : 1 ≤ α) (hα2 : α < 2) :
    (nearMinCutDim G hn α : F) ≤ (1 + rswConst (α - 1)) * (n : F) := by
  let d := minSimpleDeg G hn
  let ε : F := α - 1
  have hε0 : 0 ≤ ε := by dsimp only [ε]; linarith
  have hε1 : ε < 1 := by dsimp only [ε]; linarith
  let 𝒞 := Finset.univ.filter fun X : Finset (Fin n) =>
    IsNonStarCut n X ∧ cutWeight G X ≤ minCutWeight G hn + ε * (d : F)
  let E_C := (supportEdges G).filter fun e => ∃ C ∈ 𝒞, edgeCrosses C e
  have hEC_bound : (E_C.card : F) ≤ rswConst ε * (n : F) :=
    lemma42_rsw18_repaired_edge_cover hsim hn hε0 hε1
  let starVecs : Finset (EdgeSlot n → F) :=
    (Finset.univ : Finset (Fin n)).image fun v => cutEdgeVec G {v}
  let edgeVecs : Finset (EdgeSlot n → F) :=
    E_C.image fun e => Pi.single e (1 : F)
  have hspan_le : nearMinCutSpan G hn α ≤
      Submodule.span F ((starVecs ∪ edgeVecs : Finset (EdgeSlot n → F)) : Set (EdgeSlot n → F)) := by
    rw [nearMinCutSpan, Submodule.span_le]
    intro vec hvec
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hvec
    have hX' := (Finset.mem_filter.mp hX).2
    by_cases hstar : IsStarCut X
    · rcases hstar with hc1 | hcc1
      · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc1
        exact Submodule.subset_span
          (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩))
      · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcc1
        have hXeq : X = Finset.univ \ {v} := by
          rw [← hv, Finset.sdiff_sdiff_eq_self (Finset.subset_univ X)]
        rw [hXeq, cutEdgeVec_sdiff_univ]
        exact Submodule.subset_span
          (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩))
    · have hXC : X ∈ 𝒞 := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ X, ⟨hX'.1, hstar⟩, ?_⟩
        have hmcd := minCutWeight_le_minSimpleDeg hsim hn
        have hmul : ε * minCutWeight G hn ≤ ε * (d : F) :=
          mul_le_mul_of_nonneg_left hmcd hε0
        have heq : α * minCutWeight G hn = minCutWeight G hn + ε * minCutWeight G hn := by
          dsimp only [ε]; ring
        linarith [hX'.2]
      have hdecomp : cutEdgeVec G X =
          ∑ e ∈ E_C, (cutEdgeVec G X e) • Pi.single e (1 : F) := by
        funext e₀
        rw [Finset.sum_apply]
        by_cases he₀ : e₀ ∈ E_C
        · rw [Finset.sum_eq_single e₀]
          · simp
          · intro e _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
          · intro habs; exact False.elim (habs he₀)
        · rw [Finset.sum_eq_zero]
          · dsimp only [cutEdgeVec]
            split_ifs with h
            · exact False.elim (he₀ (Finset.mem_filter.mpr
                ⟨(mem_supportEdges G e₀).mpr h.1, X, hXC, h.2⟩))
            · rfl
          · intro e he
            have hne : e₀ ≠ e := fun heq => he₀ (heq ▸ he)
            simp [Pi.single_eq_of_ne hne]
      rw [hdecomp]
      refine Submodule.sum_mem _ fun e he => Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, he, rfl⟩))
  have hdim_nat : nearMinCutDim G hn α ≤ n + E_C.card := by
    calc nearMinCutDim G hn α
        ≤ Module.finrank F
            (Submodule.span F ((starVecs ∪ edgeVecs : Finset (EdgeSlot n → F)) :
              Set (EdgeSlot n → F))) := Submodule.finrank_mono hspan_le
      _ ≤ (starVecs ∪ edgeVecs).card := by
          simpa using finrank_span_le_card (R := F)
            ((starVecs ∪ edgeVecs : Finset (EdgeSlot n → F)) : Set (EdgeSlot n → F))
      _ ≤ starVecs.card + edgeVecs.card := Finset.card_union_le _ _
      _ ≤ n + E_C.card := by
          have h1 : starVecs.card ≤ n := by
            simpa using (Finset.card_image_le (s := (Finset.univ : Finset (Fin n)))
              (f := fun v => cutEdgeVec G {v}))
          have h2 : edgeVecs.card ≤ E_C.card := Finset.card_image_le
          omega
  have hdim_F : (nearMinCutDim G hn α : F) ≤ (n : F) + (E_C.card : F) := by exact_mod_cast hdim_nat
  linarith

/-- Complete unweighted (simple) graph `K_n` with all edge weights equal to `1`. -/
def completeSimpleGraph (n : ℕ) (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    WeightedGraph n F where
  w _ := 1
  w_nonneg _ := zero_le_one

/-- `completeSimpleGraph n F` is both simple and complete. -/
theorem completeSimpleGraph_props (n : ℕ) (F : Type) [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] :
    IsSimpleGraph (completeSimpleGraph n F) ∧ IsCompleteWeighted (completeSimpleGraph n F) :=
  ⟨fun _ => Or.inr rfl, fun _ => zero_lt_one⟩

/-- Exact cut weight in `K_n`: `cutWeight (completeSimpleGraph n F) X = |X| * (n - |X|)`. -/
theorem cutWeight_completeSimpleGraph {n : ℕ} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (X : Finset (Fin n)) :
    cutWeight (completeSimpleGraph n F) X = (X.card : F) * ((Finset.univ \ X).card : F) := by
  have hsim := (completeSimpleGraph_props n F).1
  rw [cutWeight_simple_eq_card hsim]
  have hsup : supportEdges (completeSimpleGraph n F) = Finset.univ := by
    ext e; simp [completeSimpleGraph]
  rw [hsup]
  have hcard : (Finset.univ.filter (edgeCrosses X)).card = (X ×ˢ (Finset.univ \ X)).card := by
    refine Finset.card_bij (fun (p : Fin n × Fin n) hp =>
      mkEdge p.1 p.2 (by
        intro heq
        have hmem := Finset.mem_product.mp hp
        exact (Finset.mem_sdiff.mp hmem.2).2 (heq ▸ hmem.1))) ?_ ?_ ?_ |>.symm
    · intro p hp
      have hmem := Finset.mem_product.mp hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [edgeCrosses_mkEdge]
      simp [hmem.1, (Finset.mem_sdiff.mp hmem.2).2]
    · intro p₁ hp₁ p₂ hp₂ heq
      have hm1 := Finset.mem_product.mp hp₁
      have hm2 := Finset.mem_product.mp hp₂
      rcases (mkEdge_eq_iff _ _).mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · exact False.elim ((Finset.mem_sdiff.mp hm2.2).2 (h1 ▸ hm1.1))
    · intro e he
      have hcr := (Finset.mem_filter.mp he).2
      by_cases h1 : e.val.1 ∈ X
      · have h2 : e.val.2 ∉ X := fun h2 => hcr (by simp [h1, h2])
        refine ⟨(e.val.1, e.val.2), Finset.mem_product.mpr ⟨h1, Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ _, h2⟩⟩, mkEdge_eta e⟩
      · have h2 : e.val.2 ∈ X := by
          by_contra h2n; exact hcr (by simp [h1, h2n])
        refine ⟨(e.val.2, e.val.1), Finset.mem_product.mpr ⟨h2, Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ _, h1⟩⟩, ?_⟩
        rw [mkEdge_symm]
        exact mkEdge_eta e
  rw [hcard, Finset.card_product, Nat.cast_mul]

/-- Exact minimum cut weight of `K_n` is `n - 1` (for `n ≥ 2`). -/
theorem minCutWeight_completeSimpleGraph {n : ℕ} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (hn : 2 ≤ n) :
    minCutWeight (completeSimpleGraph n F) hn = ((n - 1 : ℕ) : F) := by
  apply le_antisymm
  · have h := minCutWeight_le (completeSimpleGraph n F) hn
      (isNontrivialCut_singleton hn ⟨0, by omega⟩)
    rw [cutWeight_completeSimpleGraph] at h
    have hc : (Finset.univ \ ({⟨0, by omega⟩} : Finset (Fin n))).card = n - 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_singleton]
    simpa [hc] using h
  · obtain ⟨X, hX, hXw⟩ := exists_minCut (completeSimpleGraph n F) hn
    rw [← hXw, cutWeight_completeSimpleGraph]
    have h1 : 1 ≤ X.card := Finset.card_pos.mpr hX.1
    have h2 : 1 ≤ (Finset.univ \ X).card :=
      Finset.card_pos.mpr (isNontrivialCut_sdiff_univ hX).1
    have hsum : (Finset.univ \ X).card + X.card = n := by
      rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ X), Finset.card_univ,
        Fintype.card_fin]
    have hnat : n - 1 ≤ X.card * (Finset.univ \ X).card := by
      rcases Nat.exists_eq_add_of_le h1 with ⟨a, ha⟩
      rcases Nat.exists_eq_add_of_le h2 with ⟨b, hb⟩
      have hn_eq : n - 1 = a + b + 1 := by omega
      rw [hn_eq, ha, hb]
      nlinarith
    exact_mod_cast hnat

/-- Pair-cut basis identity: for any edge slot `e = (u, v)`,
`Pi.single e 1 = 2⁻¹ • (cutSlotVec {u} + cutSlotVec {v} - cutSlotVec {u, v})`. -/
theorem single_eq_half_pair_cut {n : ℕ} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (e : EdgeSlot n) :
    Pi.single e (1 : F) =
      (2 : F)⁻¹ • (cutSlotVec {e.val.1} + cutSlotVec {e.val.2} - cutSlotVec {e.val.1, e.val.2}) := by
  have h2ne : (2 : F) ≠ 0 := by norm_num
  have he_lt : e.val.1.val < e.val.2.val := e.property
  funext e'
  have he'_lt : e'.val.1.val < e'.val.2.val := e'.property
  simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.add_apply, cutSlotVec, edgeCrosses,
    Finset.mem_singleton, Finset.mem_insert]
  by_cases heq : e' = e
  · subst heq
    have hne : e'.val.1 ≠ e'.val.2 := ne_of_lt e'.property
    simp [Pi.single_eq_same, hne, hne.symm]
    field_simp [h2ne]; ring
  · rw [Pi.single_eq_of_ne heq]
    have hne_e : e.val.1 ≠ e.val.2 := ne_of_lt e.property
    by_cases h11 : e'.val.1 = e.val.1
    · have h22 : e'.val.2 ≠ e.val.2 := fun h => heq (Subtype.ext (Prod.ext h11 h))
      have h21 : e'.val.2 ≠ e.val.1 := fun h => ne_of_lt e'.property (h11.trans h.symm)
      simp [h11, h21, h22, hne_e]
    · by_cases h12 : e'.val.1 = e.val.2
      · have h21 : e'.val.2 ≠ e.val.1 := fun h => by
          have h1 := congrArg Fin.val h12
          have h2 := congrArg Fin.val h
          omega
        have h22 : e'.val.2 ≠ e.val.2 := fun h => ne_of_lt e'.property (h12.trans h.symm)
        simp [h12, h21, h22, hne_e.symm]
      · by_cases h21 : e'.val.2 = e.val.1
        · simp [h11, h12, h21, hne_e]
        · by_cases h22 : e'.val.2 = e.val.2 <;> simp [h11, h12, h21, h22, hne_e.symm]

/-- **Sharpness of `α = 2` in `Theorem 41` (`theorem41_sharpness_complete_alpha2`):**
At `α = 2`, the simple complete graph `K_n` (`n ≥ 2`) attains `nearMinCutDim K_n hn 2 = C(n, 2)`. -/
theorem theorem41_sharpness_complete_alpha2 {n : ℕ} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (hn : 2 ≤ n) :
    nearMinCutDim (completeSimpleGraph n F) hn 2 = Nat.choose n 2 := by
  have hcomp := (completeSimpleGraph_props n F).2
  apply le_antisymm (nearMinCutDim_le_choose _ hn 2)
  have htop : nearMinCutSpan (completeSimpleGraph n F) hn 2 = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv : v = ∑ e : EdgeSlot n, v e • Pi.single e (1 : F) := by
      funext e; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv]
    refine Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _ ?_
    have hmc := minCutWeight_completeSimpleGraph (F := F) hn
    have hstar : ∀ u : Fin n, cutSlotVec (F := F) {u} ∈
        nearMinCutSpan (completeSimpleGraph n F) hn 2 := by
      intro u
      rw [← cutEdgeVec_eq_cutSlotVec_of_complete hcomp]
      refine Submodule.subset_span (Finset.mem_image.mpr ⟨{u}, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, isNontrivialCut_singleton hn u, ?_⟩, rfl⟩)
      rw [cutWeight_completeSimpleGraph, hmc]
      have hc : (Finset.univ \ ({u} : Finset (Fin n))).card = n - 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          Finset.card_singleton]
      rw [Finset.card_singleton, hc, Nat.cast_one, one_mul]
      have hnn : (0 : F) ≤ ((n - 1 : ℕ) : F) := Nat.cast_nonneg _
      linarith
    by_cases hn2 : n = 2
    · have hcut_eq : Pi.single e (1 : F) = cutSlotVec {e.val.1} := by
        funext e'
        have huniq : e' = e := by
          apply Subtype.ext; apply Prod.ext <;> apply Fin.ext
          · have := e.property; have := e'.property; have := e.val.2.isLt; have := e'.val.2.isLt
            omega
          · have := e.property; have := e'.property; have := e.val.2.isLt; have := e'.val.2.isLt
            omega
        subst huniq
        simp [cutSlotVec, edgeCrosses, (ne_of_lt e'.property).symm]
      rw [hcut_eq]
      exact hstar e.val.1
    · have hn3 : 3 ≤ n := by omega
      have hpair_mem : cutSlotVec (F := F) {e.val.1, e.val.2} ∈
          nearMinCutSpan (completeSimpleGraph n F) hn 2 := by
        rw [← cutEdgeVec_eq_cutSlotVec_of_complete hcomp]
        have hcard2 : ({e.val.1, e.val.2} : Finset (Fin n)).card = 2 :=
          Finset.card_pair (ne_of_lt e.property)
        have hnt2 : IsNontrivialCut n {e.val.1, e.val.2} := by
          refine ⟨Finset.insert_nonempty _ _, fun heq => ?_⟩
          have hc := congrArg Finset.card heq
          rw [hcard2, Finset.card_univ, Fintype.card_fin] at hc
          omega
        refine Submodule.subset_span (Finset.mem_image.mpr ⟨{e.val.1, e.val.2},
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnt2, ?_⟩, rfl⟩)
        rw [cutWeight_completeSimpleGraph, hmc, hcard2]
        have hc : (Finset.univ \ ({e.val.1, e.val.2} : Finset (Fin n))).card = n - 2 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
            hcard2]
        rw [hc]
        have hle_nat : 2 * (n - 2) ≤ 2 * (n - 1) := by omega
        have hle_F : ((2 * (n - 2) : ℕ) : F) ≤ ((2 * (n - 1) : ℕ) : F) := by exact_mod_cast hle_nat
        push_cast at hle_F
        exact hle_F
      rw [single_eq_half_pair_cut e]
      exact Submodule.smul_mem _ _
        (Submodule.sub_mem _ (Submodule.add_mem _ (hstar e.val.1) (hstar e.val.2)) hpair_mem)
  unfold nearMinCutDim
  rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, card_edgeSlot]

/-! ## Section 3: Repaired `Lemma 43` & Weighted Near-Mincut Explosion (`Theorem 44`) -/

/-- Elementary modular shift cancellation on `ℕ`: if `a, b < n` and `(i + a) % n = (i + b) % n`,
then `a = b`. -/
theorem nat_mod_add_left_cancel {n i a b : ℕ} (ha : a < n) (hb : b < n)
    (h : (i + a) % n = (i + b) % n) : a = b := by
  have haux : ∀ {x y : ℕ}, x ≤ y → y < n → (i + x) % n = (i + y) % n → x = y := by
    intro x y hxy hy hmod
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hxy
    have hdlt : d < n := by omega
    have hstep : ((i + x) % n + d) % n = (i + x) % n := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, hmod.symm]
    have hlt : (i + x) % n < n := Nat.mod_lt _ (by omega)
    by_cases hsum : (i + x) % n + d < n
    · rw [Nat.mod_eq_of_lt hsum] at hstep; omega
    · rw [show (i + x) % n + d = ((i + x) % n + d - n) + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hstep
      omega
  rcases le_total a b with hle | hle
  · exact haux hle hb h
  · exact (haux hle ha h.symm).symm

/-- Predicate asserting that edge slot `e` is a cycle edge of `C_n` (vertices adjacent modulo `n`). -/
def isCycleEdge {n : ℕ} (e : EdgeSlot n) : Prop :=
  (e.val.1.val + 1) % n = e.val.2.val ∨ (e.val.2.val + 1) % n = e.val.1.val

/-- Decidability instance for `isCycleEdge`. -/
instance instDecidableIsCycleEdge {n : ℕ} (e : EdgeSlot n) : Decidable (isCycleEdge e) :=
  inferInstanceAs (Decidable
    ((e.val.1.val + 1) % n = e.val.2.val ∨ (e.val.2.val + 1) % n = e.val.1.val))

/-- Unit-weight cycle graph `C_n` on `Fin n`. -/
def cycleGraph (n : ℕ) (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    WeightedGraph n F where
  w e := if isCycleEdge e then 1 else 0
  w_nonneg e := by split_ifs <;> norm_num

/-- Contiguous circular arc `{i, i + 1, ..., i + k - 1} mod n` of length `k` on `Fin n`. -/
def cycleArc (n : ℕ) (hn : 0 < n) (i k : ℕ) : Finset (Fin n) :=
  (Finset.range k).image fun r => ⟨(i + r) % n, Nat.mod_lt _ hn⟩

/-- Cardinality of `cycleArc n hn i k` equals `k` whenever `k ≤ n`. -/
theorem card_cycleArc {n : ℕ} (hn : 0 < n) (i k : ℕ) (hk : k ≤ n) :
    (cycleArc n hn i k).card = k := by
  unfold cycleArc
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb hab
  exact nat_mod_add_left_cancel (lt_of_lt_of_le (Finset.mem_range.mp ha) hk)
    (lt_of_lt_of_le (Finset.mem_range.mp hb) hk) (congrArg Fin.val hab)

/-- Every circular arc of length `1 ≤ k ≤ n - 1` is a nontrivial cut shore. -/
theorem isNontrivialCut_cycleArc {n : ℕ} (hn : 0 < n) (i k : ℕ) (hk1 : 1 ≤ k) (hk2 : k < n) :
    IsNontrivialCut n (cycleArc n hn i k) := by
  have hc := card_cycleArc hn i k (le_of_lt hk2)
  refine ⟨Finset.card_pos.mp (by omega), fun heq => ?_⟩
  have := congrArg Finset.card heq
  rw [hc, Finset.card_univ, Fintype.card_fin] at this
  omega

/-- Every nontrivial cut of `C_n` (`n ≥ 3`) has weight at least `2`. -/
theorem cutWeight_cycleGraph_ge_two {n : ℕ} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (hn : 3 ≤ n) {X : Finset (Fin n)} (hX : IsNontrivialCut n X) :
    (2 : F) ≤ cutWeight (cycleGraph n F) X := by
  have hn0 : 0 < n := by omega
  let nxt : Fin n → Fin n := fun v => ⟨(v.val + 1) % n, Nat.mod_lt _ hn0⟩
  have hne_nxt : ∀ v : Fin n, v ≠ nxt v := by
    intro v heq
    have hv := congrArg Fin.val heq
    dsimp only [nxt] at hv
    by_cases hlast : v.val + 1 < n
    · rw [Nat.mod_eq_of_lt hlast] at hv; omega
    · have hveq : v.val = n - 1 := by have := v.isLt; omega
      rw [show v.val + 1 = n by omega, Nat.mod_self] at hv; omega
  have hex_out : ∃ u : Fin n, u ∈ X ∧ nxt u ∉ X := by
    by_contra hall
    push Not at hall
    obtain ⟨u₀, hu₀⟩ := hX.1
    have hstep : ∀ t : ℕ, (⟨(u₀.val + t) % n, Nat.mod_lt _ hn0⟩ : Fin n) ∈ X := by
      intro t
      induction t with
      | zero => simpa [Nat.mod_eq_of_lt u₀.isLt] using hu₀
      | succ t ih =>
          have h := hall _ ih
          have heq : nxt ⟨(u₀.val + t) % n, Nat.mod_lt _ hn0⟩ =
              ⟨(u₀.val + (t + 1)) % n, Nat.mod_lt _ hn0⟩ := by
            apply Fin.ext; dsimp only [nxt]
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
          rwa [heq] at h
    apply hX.2
    ext v
    simp only [Finset.mem_univ, iff_true]
    have ht := hstep ((v.val + n - u₀.val) % n)
    have hv : (u₀.val + (v.val + n - u₀.val) % n) % n = v.val := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show u₀.val + (v.val + n - u₀.val) = v.val + n by have := u₀.isLt; omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt v.isLt]
    simpa [hv] using ht
  have hex_in : ∃ w : Fin n, w ∉ X ∧ nxt w ∈ X := by
    by_contra hall
    push Not at hall
    obtain ⟨w₀, hw₀⟩ := (isNontrivialCut_sdiff_univ hX).1
    have hw₀' : w₀ ∉ X := (Finset.mem_sdiff.mp hw₀).2
    have hstep : ∀ t : ℕ, (⟨(w₀.val + t) % n, Nat.mod_lt _ hn0⟩ : Fin n) ∉ X := by
      intro t
      induction t with
      | zero => simpa [Nat.mod_eq_of_lt w₀.isLt] using hw₀'
      | succ t ih =>
          have h := hall _ ih
          have heq : nxt ⟨(w₀.val + t) % n, Nat.mod_lt _ hn0⟩ =
              ⟨(w₀.val + (t + 1)) % n, Nat.mod_lt _ hn0⟩ := by
            apply Fin.ext; dsimp only [nxt]
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
          rwa [heq] at h
    obtain ⟨u₀, hu₀⟩ := hX.1
    have ht := hstep ((u₀.val + n - w₀.val) % n)
    have hu : (w₀.val + (u₀.val + n - w₀.val) % n) % n = u₀.val := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show w₀.val + (u₀.val + n - w₀.val) = u₀.val + n by have := w₀.isLt; omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt u₀.isLt]
    exact ht (by simpa [hu] using hu₀)
  obtain ⟨u, huX, hunX⟩ := hex_out
  obtain ⟨w, hwnX, hwnX'⟩ := hex_in
  let e₁ := mkEdge u (nxt u) (hne_nxt u)
  let e₂ := mkEdge w (nxt w) (hne_nxt w)
  have he_ne : e₁ ≠ e₂ := by
    intro heq
    rcases (mkEdge_eq_iff _ _).mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact hwnX (h1 ▸ huX)
    · have h2step : (u.val + 2) % n = u.val := by
        have hA : (w.val + 1) % n = u.val := congrArg Fin.val h1.symm
        have hB : (u.val + 1) % n = w.val := congrArg Fin.val h2
        have haddL : ∀ a b : ℕ, (a % n + b) % n = (a + b) % n := fun a b => by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        calc (u.val + 2) % n = ((u.val + 1) + 1) % n := by rw [Nat.add_assoc]
          _ = ((u.val + 1) % n + 1) % n := (haddL _ _).symm
          _ = (w.val + 1) % n := by rw [hB]
          _ = u.val := hA
      by_cases hlt : u.val + 2 < n
      · rw [Nat.mod_eq_of_lt hlt] at h2step; omega
      · have hsub : u.val + 2 - n < n := by have := u.isLt; omega
        rw [show u.val + 2 = (u.val + 2 - n) + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hsub] at h2step
        omega
  have hcyc : ∀ v : Fin n, isCycleEdge (mkEdge v (nxt v) (hne_nxt v)) := by
    intro v
    unfold isCycleEdge mkEdge
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hcr1 : edgeCrosses X e₁ := by rw [edgeCrosses_mkEdge]; simp [huX, hunX]
  have hcr2 : edgeCrosses X e₂ := by rw [edgeCrosses_mkEdge]; simp [hwnX, hwnX']
  unfold cutWeight
  have hle : (∑ e ∈ ({e₁, e₂} : Finset (EdgeSlot n)),
      if edgeCrosses X e then (cycleGraph n F).w e else 0) ≤
      ∑ e : EdgeSlot n, if edgeCrosses X e then (cycleGraph n F).w e else 0 :=
    Finset.sum_le_univ_sum_of_nonneg fun e => by
      split_ifs
      · exact (cycleGraph n F).w_nonneg e
      · exact le_rfl
  rw [Finset.sum_pair he_ne] at hle
  have hw1 : (if edgeCrosses X e₁ then (cycleGraph n F).w e₁ else 0) = 1 := by
    simp [hcr1, cycleGraph, e₁, hcyc u]
  have hw2 : (if edgeCrosses X e₂ then (cycleGraph n F).w e₂ else 0) = 1 := by
    simp [hcr2, cycleGraph, e₂, hcyc w]
  rw [hw1, hw2] at hle
  linarith

/-- Every circular arc `cycleArc n hn i k` (`1 ≤ k ≤ n - 1`, `n ≥ 3`) has cut weight `2` in `C_n`. -/
theorem cutWeight_cycleGraph_arc {n : ℕ} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (hn : 3 ≤ n) (i k : ℕ) (hk1 : 1 ≤ k) (hk2 : k < n) :
    cutWeight (cycleGraph n F) (cycleArc n (by omega) i k) = 2 := by
  have hn0 : 0 < n := by omega
  let X := cycleArc n hn0 i k
  let nxt : Fin n → Fin n := fun v => ⟨(v.val + 1) % n, Nat.mod_lt _ hn0⟩
  have hne_nxt : ∀ v : Fin n, v ≠ nxt v := by
    intro v heq
    have hv := congrArg Fin.val heq
    dsimp only [nxt] at hv
    by_cases hlt : v.val + 1 < n
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have : v.val + 1 = n := by have := v.isLt; omega
      rw [this, Nat.mod_self] at hv; omega
  have haddR : ∀ a b : ℕ, (a + b % n) % n = (a + b) % n := fun a b => by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have haddL : ∀ a b : ℕ, (a % n + b) % n = (a + b) % n := fun a b => by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hpos_inv : ∀ (v : Fin n), (i + (v.val + n - i % n) % n) % n = v.val := by
    intro v
    have h1 : i % n < n := Nat.mod_lt i hn0
    rw [haddR, ← haddL,
      show i % n + (v.val + n - i % n) = v.val + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt v.isLt]
  have hmem_X : ∀ v : Fin n, v ∈ X ↔ (v.val + n - i % n) % n < k := by
    intro v
    simp only [X, cycleArc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨r, hr, hrv⟩
      have hv : (i + r) % n = v.val := congrArg Fin.val hrv
      have heq : (v.val + n - i % n) % n = r :=
        nat_mod_add_left_cancel (Nat.mod_lt _ hn0) (lt_trans hr hk2) ((hpos_inv v).trans hv.symm)
      rw [heq]; exact hr
    · intro hlt
      exact ⟨(v.val + n - i % n) % n, hlt, Fin.ext (hpos_inv v)⟩
  let vL : Fin n := ⟨(i + n - 1) % n, Nat.mod_lt _ hn0⟩
  let vR : Fin n := ⟨(i + k - 1) % n, Nat.mod_lt _ hn0⟩
  have hpos_L : (vL.val + n - i % n) % n = n - 1 := by
    apply nat_mod_add_left_cancel (Nat.mod_lt _ hn0) (by omega)
    rw [hpos_inv vL]
    dsimp only [vL]
    congr 1; omega
  have hpos_R : (vR.val + n - i % n) % n = k - 1 := by
    apply nat_mod_add_left_cancel (Nat.mod_lt _ hn0) (by omega)
    rw [hpos_inv vR]
    dsimp only [vR]
    congr 1; omega
  have hstep_pos : ∀ u : Fin n,
      ((nxt u).val + n - i % n) % n = (((u.val + n - i % n) % n) + 1) % n := by
    intro u
    apply nat_mod_add_left_cancel (Nat.mod_lt _ hn0) (Nat.mod_lt _ hn0)
    rw [hpos_inv (nxt u)]
    dsimp only [nxt]
    symm
    rw [haddR, ← Nat.add_assoc, ← haddL, hpos_inv u]
  have hcross_u : ∀ u : Fin n, edgeCrosses X (mkEdge u (nxt u) (hne_nxt u)) ↔
      u = vL ∨ u = vR := by
    intro u
    rw [edgeCrosses_mkEdge, hmem_X u, hmem_X (nxt u), hstep_pos u]
    set p := (u.val + n - i % n) % n
    have hp : p < n := Nat.mod_lt _ hn0
    have hu_eq : ∀ w : Fin n, (w.val + n - i % n) % n = p ↔ w = u := by
      intro w
      constructor
      · intro heq
        apply Fin.ext
        rw [← hpos_inv w, ← hpos_inv u, heq]
      · rintro rfl; rfl
    constructor
    · intro hcr
      by_cases hp1 : p = n - 1
      · left; exact ((hu_eq vL).mp (hpos_L.trans hp1.symm)).symm
      · have hmod : (p + 1) % n = p + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hmod] at hcr
        have hpk : p = k - 1 := by
          by_contra hne
          have hiff : p < k ↔ p + 1 < k := by omega
          exact hcr (propext hiff)
        right; exact ((hu_eq vR).mp (hpos_R.trans hpk.symm)).symm
    · rintro (rfl | rfl)
      · rw [show p = n - 1 from hpos_L, show n - 1 + 1 = n by omega, Nat.mod_self]
        intro heq
        have h0k : 0 < k := by omega
        have hnk : ¬(n - 1 < k) := by omega
        exact hnk (heq.mpr h0k)
      · rw [show p = k - 1 from hpos_R, show k - 1 + 1 = k by omega, Nat.mod_eq_of_lt hk2]
        intro heq
        have hkk : k - 1 < k := by omega
        exact lt_irrefl k (heq.mp hkk)
  have hcyc_cross : ∀ e : EdgeSlot n,
      isCycleEdge e ∧ edgeCrosses X e ↔
        e = mkEdge vL (nxt vL) (hne_nxt vL) ∨ e = mkEdge vR (nxt vR) (hne_nxt vR) := by
    intro e
    constructor
    · rintro ⟨hcyc, hcr⟩
      rcases hcyc with h1 | h2
      · have he : e = mkEdge e.val.1 (nxt e.val.1) (hne_nxt e.val.1) := by
          have h2eq : nxt e.val.1 = e.val.2 := Fin.ext h1
          calc e = mkEdge e.val.1 e.val.2 (ne_of_lt e.property) := (mkEdge_eta e).symm
            _ = mkEdge e.val.1 (nxt e.val.1) (hne_nxt e.val.1) := by
                apply (mkEdge_eq_iff _ _).mpr; exact Or.inl ⟨rfl, h2eq.symm⟩
        have hcr' : edgeCrosses X (mkEdge e.val.1 (nxt e.val.1) (hne_nxt e.val.1)) := he ▸ hcr
        rcases (hcross_u e.val.1).mp hcr' with hL | hR
        · left; rw [he, hL]
        · right; rw [he, hR]
      · have he : e = mkEdge e.val.2 (nxt e.val.2) (hne_nxt e.val.2) := by
          have h1eq : nxt e.val.2 = e.val.1 := Fin.ext h2
          calc e = mkEdge e.val.1 e.val.2 (ne_of_lt e.property) := (mkEdge_eta e).symm
            _ = mkEdge e.val.2 (nxt e.val.2) (hne_nxt e.val.2) := by
                apply (mkEdge_eq_iff _ _).mpr; exact Or.inr ⟨h1eq.symm, rfl⟩
        have hcr' : edgeCrosses X (mkEdge e.val.2 (nxt e.val.2) (hne_nxt e.val.2)) := he ▸ hcr
        rcases (hcross_u e.val.2).mp hcr' with hL | hR
        · left; rw [he, hL]
        · right; rw [he, hR]
    · rintro (rfl | rfl)
      · refine ⟨?_, (hcross_u vL).mpr (Or.inl rfl)⟩
        unfold isCycleEdge mkEdge; split_ifs <;> simp [nxt]
      · refine ⟨?_, (hcross_u vR).mpr (Or.inr rfl)⟩
        unfold isCycleEdge mkEdge; split_ifs <;> simp [nxt]
  have heLR_ne : mkEdge vL (nxt vL) (hne_nxt vL) ≠ mkEdge vR (nxt vR) (hne_nxt vR) := by
    intro heq
    rcases (mkEdge_eq_iff _ _).mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · rw [h1] at hpos_L; omega
    · have h2step : (vL.val + 2) % n = vL.val := by
        have hA : (vR.val + 1) % n = vL.val := congrArg Fin.val h1.symm
        have hB : (vL.val + 1) % n = vR.val := congrArg Fin.val h2
        calc (vL.val + 2) % n = ((vL.val + 1) + 1) % n := by rw [Nat.add_assoc]
          _ = ((vL.val + 1) % n + 1) % n := (haddL _ _).symm
          _ = (vR.val + 1) % n := by rw [hB]
          _ = vL.val := hA
      by_cases hlt : vL.val + 2 < n
      · rw [Nat.mod_eq_of_lt hlt] at h2step; omega
      · have hsub : vL.val + 2 - n < n := by have := vL.isLt; omega
        rw [show vL.val + 2 = (vL.val + 2 - n) + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hsub] at h2step
        omega
  have hsim : IsSimpleGraph (cycleGraph n F) := fun e => by
    dsimp only [cycleGraph]; split_ifs <;> simp
  rw [cutWeight_simple_eq_card hsim]
  have hfilt : (supportEdges (cycleGraph n F)).filter (edgeCrosses X) =
      {mkEdge vL (nxt vL) (hne_nxt vL), mkEdge vR (nxt vR) (hne_nxt vR)} := by
    ext e
    simp only [Finset.mem_filter, mem_supportEdges, cycleGraph, Finset.mem_insert,
      Finset.mem_singleton]
    have hpos : (0 < if isCycleEdge e then (1 : F) else 0) ↔ isCycleEdge e := by
      split_ifs with h <;> simp [h]
    rw [hpos]
    exact hcyc_cross e
  rw [hfilt, Finset.card_pair heLR_ne]
  norm_num

/-- Exact minimum cut weight of `C_n` (`n ≥ 3`) is `2`, and every circular arc of length
`1 ≤ k ≤ n - 1` is a minimum cut of `C_n`. -/
theorem minCutWeight_cycleGraph {n : ℕ} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (hn : 3 ≤ n) :
    minCutWeight (cycleGraph n F) (by omega) = 2 ∧
      ∀ (i k : ℕ), 1 ≤ k → k < n →
        IsMinCut (cycleGraph n F) (by omega) (cycleArc n (by omega) i k) := by
  have hm : minCutWeight (cycleGraph n F) (by omega) = 2 := by
    apply le_antisymm
    · calc minCutWeight (cycleGraph n F) (by omega)
          ≤ cutWeight (cycleGraph n F) (cycleArc n (by omega) 0 1) :=
            minCutWeight_le _ _ (isNontrivialCut_cycleArc (by omega) 0 1 le_rfl (by omega))
        _ = 2 := cutWeight_cycleGraph_arc hn 0 1 le_rfl (by omega)
    · obtain ⟨X, hX, hXw⟩ := exists_minCut (cycleGraph n F) (by omega)
      rw [← hXw]
      exact cutWeight_cycleGraph_ge_two hn hX
  refine ⟨hm, fun i k hk1 hk2 =>
    ⟨isNontrivialCut_cycleArc (by omega) i k hk1 hk2,
      by rw [hm, cutWeight_cycleGraph_arc hn i k hk1 hk2]⟩⟩

/-- **Lemma 43 (Repaired with `n ≥ 3`, `1 ≤ j ≤ n - 2`, & Adjacent-Pair `{u, u - 1}` Recovery,
`lemma43_cycle_mincuts_span_complete`):** For every `n ≥ 3`, the complete-graph characteristic
vectors `cutSlotVec X` of the minimum cuts `X` of `C_n` span the entire space `EdgeSlot n → F`
(hence have dimension `Nat.choose n 2`). -/
theorem lemma43_cycle_mincuts_span_complete {n : ℕ} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (hn : 3 ≤ n) :
    let 𝒯 := minCuts (cycleGraph n F) (by omega)
    Submodule.span F (𝒯.image (cutSlotVec (F := F)) : Set (EdgeSlot n → F)) = ⊤ ∧
      Module.finrank F (Submodule.span F (𝒯.image (cutSlotVec (F := F)) : Set (EdgeSlot n → F))) =
        Nat.choose n 2 := by
  intro 𝒯
  have hn0 : 0 < n := by omega
  have h2ne : (2 : F) ≠ 0 := by norm_num
  have harc_mem : ∀ (i k : ℕ), 1 ≤ k → k < n →
      cutSlotVec (F := F) (cycleArc n hn0 i k) ∈
        Submodule.span F (𝒯.image (cutSlotVec (F := F)) : Set (EdgeSlot n → F)) := by
    intro i k hk1 hk2
    have hmc := (minCutWeight_cycleGraph (F := F) hn).2 i k hk1 hk2
    exact Submodule.subset_span
      (Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmc⟩, rfl⟩)
  have hEj_mem : ∀ (u : Fin n) (j : ℕ), 1 ≤ j → j ≤ n - 2 →
      (fun e : EdgeSlot n =>
        if (e.val.1 = u ∧ e.val.2 ∈ cycleArc n hn0 (u.val + 1) j) ∨
           (e.val.2 = u ∧ e.val.1 ∈ cycleArc n hn0 (u.val + 1) j)
        then (1 : F) else 0) ∈
        Submodule.span F (𝒯.image (cutSlotVec (F := F)) : Set (EdgeSlot n → F)) := by
    intro u j hj1 hj2
    let A := cycleArc n hn0 (u.val + 1) j
    let A' := cycleArc n hn0 u.val (j + 1)
    have hu_not_A : u ∉ A := by
      simp only [A, cycleArc, Finset.mem_image, Finset.mem_range, not_exists, not_and]
      intro r hr heq
      have hv : (u.val + 1 + r) % n = u.val := congrArg Fin.val heq
      have h0 : (u.val + (1 + r)) % n = (u.val + 0) % n := by
        rw [Nat.add_zero, Nat.mod_eq_of_lt u.isLt, ← Nat.add_assoc]; exact hv
      have := nat_mod_add_left_cancel (by omega : 1 + r < n) hn0 h0
      omega
    have hA'_eq : A' = insert u A := by
      ext v
      simp only [A', A, cycleArc, Finset.mem_image, Finset.mem_range, Finset.mem_insert]
      constructor
      · rintro ⟨r, hr, rfl⟩
        cases r with
        | zero =>
            left; apply Fin.ext; simp [Nat.mod_eq_of_lt u.isLt]
        | succ r' =>
            right; refine ⟨r', by omega, ?_⟩
            apply Fin.ext; dsimp only; congr 1; omega
      · rintro (hvu | ⟨r', hr', rfl⟩)
        · refine ⟨0, by omega, ?_⟩
          rw [hvu]; apply Fin.ext; simp [Nat.mod_eq_of_lt u.isLt]
        · refine ⟨r' + 1, by omega, ?_⟩
          apply Fin.ext; dsimp only; congr 1; omega
    have hu_arc : ({u} : Finset (Fin n)) = cycleArc n hn0 u.val 1 := by
      ext v
      simp only [cycleArc, Finset.range_one, Finset.image_singleton, Finset.mem_singleton]
      constructor
      · intro hvu; rw [hvu]; apply Fin.ext; simp [Nat.mod_eq_of_lt u.isLt]
      · intro hvu; rw [hvu]; apply Fin.ext; simp [Nat.mod_eq_of_lt u.isLt]
    have hvec_eq :
        (fun e : EdgeSlot n =>
          if (e.val.1 = u ∧ e.val.2 ∈ A) ∨ (e.val.2 = u ∧ e.val.1 ∈ A) then (1 : F) else 0) =
        (2 : F)⁻¹ • (cutSlotVec {u} + cutSlotVec A - cutSlotVec A') := by
      funext e
      rw [hA'_eq]
      simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.add_apply, cutSlotVec, edgeCrosses,
        Finset.mem_singleton, Finset.mem_insert]
      by_cases h1u : e.val.1 = u
      · have h2u : e.val.2 ≠ u := fun h => ne_of_lt e.property (h1u.trans h.symm)
        by_cases h2A : e.val.2 ∈ A
        · simp [h1u, h2u, hu_not_A, h2A]; field_simp [h2ne]; ring
        · simp [h1u, h2u, hu_not_A, h2A]
      · by_cases h2u : e.val.2 = u
        · by_cases h1A : e.val.1 ∈ A
          · simp [h1u, h2u, hu_not_A, h1A]; field_simp [h2ne]; ring
          · simp [h1u, h2u, hu_not_A, h1A]
        · by_cases h1A : e.val.1 ∈ A <;> by_cases h2A : e.val.2 ∈ A <;>
            simp [h1u, h2u, h1A, h2A]
    rw [hvec_eq, hu_arc]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _
      (Submodule.add_mem _ (harc_mem u.val 1 le_rfl (by omega))
        (harc_mem (u.val + 1) j hj1 (by omega)))
      (harc_mem u.val (j + 1) (by omega) (by omega)))
  have htop : Submodule.span F (𝒯.image (cutSlotVec (F := F)) : Set (EdgeSlot n → F)) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv : v = ∑ e : EdgeSlot n, v e • Pi.single e (1 : F) := by
      funext e; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv]
    refine Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _ ?_
    let u := e.val.1
    let w := e.val.2
    let d := w.val - u.val
    have hd1 : 1 ≤ d := by have := e.property; omega
    have hd2 : d ≤ n - 1 := by have := w.isLt; omega
    by_cases hlast : d = n - 1
    · have hu0 : u.val = 0 := by have := w.isLt; omega
      have hwn : w.val = n - 1 := by have := w.isLt; omega
      have hsingle_eq : Pi.single e (1 : F) =
          (fun e' : EdgeSlot n =>
            if (e'.val.1 = w ∧ e'.val.2 ∈ cycleArc n hn0 (w.val + 1) 1) ∨
               (e'.val.2 = w ∧ e'.val.1 ∈ cycleArc n hn0 (w.val + 1) 1)
            then (1 : F) else 0) := by
        have harc1 : cycleArc n hn0 (w.val + 1) 1 = {u} := by
          ext x
          simp only [cycleArc, Finset.range_one, Finset.image_singleton, Finset.mem_singleton]
          have hmod0 : (w.val + 1) % n = u.val := by
            rw [hwn, show n - 1 + 1 = n by omega, Nat.mod_self, hu0]
          constructor
          · intro hx; rw [hx]; apply Fin.ext; simpa using hmod0
          · intro hx; rw [hx]; apply Fin.ext; simpa using hmod0.symm
        rw [harc1]
        funext e'
        by_cases heq : e' = e
        · subst heq
          simp [u, w, Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne heq]
          simp only [Finset.mem_singleton]
          split_ifs with h
          · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact False.elim (lt_asymm e'.property (by rw [h1, h2]; exact e.property))
            · exact False.elim (heq (Subtype.ext (Prod.ext h2 h1)))
          · rfl
      rw [hsingle_eq]
      exact hEj_mem w 1 le_rfl (by omega)
    · have hd_le : d ≤ n - 2 := by omega
      by_cases hd_eq1 : d = 1
      · have hsingle_eq : Pi.single e (1 : F) =
            (fun e' : EdgeSlot n =>
              if (e'.val.1 = u ∧ e'.val.2 ∈ cycleArc n hn0 (u.val + 1) 1) ∨
                 (e'.val.2 = u ∧ e'.val.1 ∈ cycleArc n hn0 (u.val + 1) 1)
              then (1 : F) else 0) := by
          have harc1 : cycleArc n hn0 (u.val + 1) 1 = {w} := by
            ext x
            simp only [cycleArc, Finset.range_one, Finset.image_singleton, Finset.mem_singleton]
            have hwval : (u.val + 1) % n = w.val := by
              rw [show u.val + 1 = w.val by omega, Nat.mod_eq_of_lt w.isLt]
            constructor
            · intro hx; rw [hx]; apply Fin.ext; simpa using hwval
            · intro hx; rw [hx]; apply Fin.ext; simpa using hwval.symm
          rw [harc1]
          funext e'
          by_cases heq : e' = e
          · subst heq; simp [u, w, Pi.single_eq_same]
          · rw [Pi.single_eq_of_ne heq]
            simp only [Finset.mem_singleton]
            split_ifs with h
            · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact False.elim (heq (Subtype.ext (Prod.ext h1 h2)))
              · exact False.elim (lt_asymm e'.property (by rw [h1, h2]; exact e.property))
            · rfl
        rw [hsingle_eq]
        exact hEj_mem u 1 le_rfl (by omega)
      · have hd2' : 2 ≤ d := by omega
        have hAd : cycleArc n hn0 (u.val + 1) d =
            insert w (cycleArc n hn0 (u.val + 1) (d - 1)) := by
          ext x
          simp only [cycleArc, Finset.mem_image, Finset.mem_range, Finset.mem_insert]
          constructor
          · rintro ⟨r, hr, rfl⟩
            by_cases hr_last : r = d - 1
            · left; apply Fin.ext; dsimp only
              rw [hr_last, show u.val + 1 + (d - 1) = w.val by omega, Nat.mod_eq_of_lt w.isLt]
            · right; exact ⟨r, by omega, rfl⟩
          · rintro (hxw | ⟨r, hr, rfl⟩)
            · refine ⟨d - 1, by omega, ?_⟩
              rw [hxw]; apply Fin.ext; dsimp only
              rw [show u.val + 1 + (d - 1) = w.val by omega, Nat.mod_eq_of_lt w.isLt]
            · exact ⟨r, by omega, rfl⟩
        have hw_not : w ∉ cycleArc n hn0 (u.val + 1) (d - 1) := by
          simp only [cycleArc, Finset.mem_image, Finset.mem_range, not_exists, not_and]
          intro r hr heq
          have hv : (u.val + 1 + r) % n = w.val := congrArg Fin.val heq
          have hlt : u.val + 1 + r < n := by have := w.isLt; omega
          rw [Nat.mod_eq_of_lt hlt] at hv
          omega
        have hdiff_eq : Pi.single e (1 : F) =
            (fun e' : EdgeSlot n =>
              if (e'.val.1 = u ∧ e'.val.2 ∈ cycleArc n hn0 (u.val + 1) d) ∨
                 (e'.val.2 = u ∧ e'.val.1 ∈ cycleArc n hn0 (u.val + 1) d)
              then (1 : F) else 0) -
            (fun e' : EdgeSlot n =>
              if (e'.val.1 = u ∧ e'.val.2 ∈ cycleArc n hn0 (u.val + 1) (d - 1)) ∨
                 (e'.val.2 = u ∧ e'.val.1 ∈ cycleArc n hn0 (u.val + 1) (d - 1))
              then (1 : F) else 0) := by
          funext e'
          simp only [Pi.sub_apply, hAd, Finset.mem_insert]
          by_cases heq : e' = e
          · subst heq
            have hne : e'.val.1 ≠ e'.val.2 := ne_of_lt e'.property
            simp [u, w, hw_not, hne, hne.symm, Pi.single_eq_same]
          · rw [Pi.single_eq_of_ne heq]
            by_cases h1u : e'.val.1 = u
            · have h2u : e'.val.2 ≠ u := fun h => ne_of_lt e'.property (h1u.trans h.symm)
              have h2w : e'.val.2 ≠ w := fun h => heq (Subtype.ext (Prod.ext h1u h))
              by_cases h2m : e'.val.2 ∈ cycleArc n hn0 (u.val + 1) (d - 1) <;>
                simp [h1u, h2u, h2w, h2m]
            · by_cases h2u : e'.val.2 = u
              · have h1w : e'.val.1 ≠ w := fun h =>
                  lt_asymm e'.property (by rw [h, h2u]; exact e.property)
                by_cases h1m : e'.val.1 ∈ cycleArc n hn0 (u.val + 1) (d - 1) <;>
                  simp [h1u, h2u, h1w, h1m]
              · simp [h1u, h2u]
        rw [hdiff_eq]
        exact Submodule.sub_mem _ (hEj_mem u d hd1 hd_le) (hEj_mem u (d - 1) (by omega) (by omega))
  refine ⟨htop, ?_⟩
  rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, card_edgeSlot]

/-- Perturbed weighted cycle `C_n + ε` (`ε = 2 * (α - 1) / C(n, 2)`): unit weight on cycle edges
and strictly positive weight `ε` on all non-cycle edge slots. -/
def perturbedCycleGraph (n : ℕ) {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (hn : 3 ≤ n) (α : F) (hα : 1 < α) : WeightedGraph n F where
  w e := if isCycleEdge e then 1 else 2 * (α - 1) / (Nat.choose n 2 : F)
  w_nonneg e := by
    split_ifs
    · exact zero_le_one
    · have hch : 0 < Nat.choose n 2 := Nat.choose_pos (by omega)
      have hchF : (0 : F) < (Nat.choose n 2 : F) := Nat.cast_pos.mpr hch
      have hnum : 0 ≤ 2 * (α - 1) := by linarith
      exact div_nonneg hnum (le_of_lt hchF)

/-- **Theorem 44 (`theorem44_weighted_nearMinCutDim_quadratic`):** For every `n ≥ 3` and every
`α > 1`, the complete weighted graph `G = perturbedCycleGraph n hn α hα` satisfies
`nearMinCutDim G (by omega) α = Nat.choose n 2`, establishing the sharp simple-vs.-weighted
near-mincut phase transition (`O_α(n)` vs `C(n, 2)`). -/
theorem theorem44_weighted_nearMinCutDim_quadratic {n : ℕ} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (hn : 3 ≤ n) {α : F} (hα : 1 < α) :
    nearMinCutDim (perturbedCycleGraph n hn α hα) (by omega) α = Nat.choose n 2 := by
  let G := perturbedCycleGraph n hn α hα
  have hch_pos : 0 < Nat.choose n 2 := Nat.choose_pos (by omega)
  have hchF_pos : (0 : F) < (Nat.choose n 2 : F) := Nat.cast_pos.mpr hch_pos
  have hε_pos : 0 < 2 * (α - 1) / (Nat.choose n 2 : F) :=
    div_pos (by linarith) hchF_pos
  have hcomp : IsCompleteWeighted G := by
    intro e
    dsimp only [G, perturbedCycleGraph]
    split_ifs
    · exact zero_lt_one
    · exact hε_pos
  have hge_cyc : ∀ X : Finset (Fin n), cutWeight (cycleGraph n F) X ≤ cutWeight G X := by
    intro X
    apply Finset.sum_le_sum
    intro e _
    split_ifs
    · dsimp only [cycleGraph, G, perturbedCycleGraph]
      split_ifs
      · exact le_rfl
      · exact le_of_lt hε_pos
    · exact le_rfl
  have hmc_ge2 : (2 : F) ≤ minCutWeight G (by omega) := by
    obtain ⟨X, hX, hXw⟩ := exists_minCut G (by omega)
    rw [← hXw]
    exact (cutWeight_cycleGraph_ge_two hn hX).trans (hge_cyc X)
  have hsub_span :
      Submodule.span F
        ((minCuts (cycleGraph n F) (by omega)).image (cutSlotVec (F := F)) : Set (EdgeSlot n → F)) ≤
      nearMinCutSpan G (by omega) α := by
    rw [Submodule.span_le]
    intro v hv
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hv
    have hXmc := (Finset.mem_filter.mp hX).2
    have hXcyc2 : cutWeight (cycleGraph n F) X = 2 := by
      rw [hXmc.2, (minCutWeight_cycleGraph (F := F) hn).1]
    have hXle : cutWeight G X ≤ α * minCutWeight G (by omega) := by
      have hdiff : cutWeight G X ≤
          cutWeight (cycleGraph n F) X +
            ∑ _e : EdgeSlot n, (2 * (α - 1) / (Nat.choose n 2 : F)) := by
        unfold cutWeight
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro e _
        dsimp only [G, perturbedCycleGraph, cycleGraph]
        by_cases hcr : edgeCrosses X e <;> by_cases hcy : isCycleEdge e <;>
          simp [hcr, hcy] <;> linarith
      have hsum_eps :
          (∑ _e : EdgeSlot n, (2 * (α - 1) / (Nat.choose n 2 : F))) = 2 * (α - 1) := by
        rw [Finset.sum_const, Finset.card_univ, card_edgeSlot, nsmul_eq_mul]
        field_simp [ne_of_gt hchF_pos]
      have h2α : 2 * α ≤ α * minCutWeight G (by omega) := by
        nlinarith
      linarith
    rw [← cutEdgeVec_eq_cutSlotVec_of_complete hcomp]
    exact Submodule.subset_span (Finset.mem_image.mpr
      ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_univ X, hXmc.1, hXle⟩, rfl⟩)
  apply le_antisymm (nearMinCutDim_le_choose G (by omega) α)
  have hlem := (lemma43_cycle_mincuts_span_complete (F := F) hn).2
  calc Nat.choose n 2
      = Module.finrank F
          (Submodule.span F
            ((minCuts (cycleGraph n F) (by omega)).image (cutSlotVec (F := F)) :
              Set (EdgeSlot n → F))) := hlem.symm
    _ ≤ nearMinCutDim G (by omega) α := Submodule.finrank_mono hsub_span

end PNP.LLSZ21NearMinCutPhaseTransitionCore
