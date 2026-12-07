/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MultiparameterInterleavingHardnessCore
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Finset.Sum

/-!
# Stability of interval-decomposable persistence modules: sharp constants and their failure

This module formalizes, over integer grids, the stability theory of interval-decomposable
multiparameter persistence modules of

* Håvard Bakke Bjerkevik, *On the stability of interval decomposable persistence modules*,
  Discrete Comput. Geom. 66 (2021), 92–121, `doi:10.1007/s00454-021-00298-0`;
* Magnus Botnan and Michael Lesnick, *Algebraic stability of zigzag persistence modules*,
  Algebr. Geom. Topol. 18 (2018), 3133–3204, `doi:10.2140/agt.2018.18.3133`.

It builds on the matrix calculus for interleavings of interval sums of
`PNP.MultiparameterInterleavingHardnessCore` (`isInterleaved_iff_matInterleaved`).

## Contents

1. **Matching core** (`IsMatching`, `exists_matching_of_hall`, `card_le_card_of_triangular`,
   `hall_side`, `bjerkevik_matching`, `exists_coord_interleaving_of_matching`,
   `matInterleaved_iff_coord`): a two-sided form of Hall's marriage theorem, the triangular rank
   argument of Bjerkevik's Lemma 4.8, and an abstract matching theorem whose two geometric inputs
   are the analogues of Bjerkevik's Lemmas 4.6 and 4.7.
2. **Rectangles in `ℤⁿ`** (`Box`, `boxSum`, `homOK_box_iff`, `boxSum_isInterleaved_iff`,
   `boxLinked_or_of_homBox`, `boxMeet_of_homBox`, `rectangle_stability`,
   `isInterleaved_of_boxMatching`, `boxLinked_iff_isInterleaved`,
   `bottleneck_le_mul_interleaving`, `interleaving_le_bottleneck`): Bjerkevik's Theorem 4.2,
   `d_B ≤ (2n - 1) d_I` for rectangle-decomposable `n`-parameter modules, together with the
   converse inequality `d_I ≤ d_B`.
3. **Sharpness for `n = 2`** (`ex52I`, `ex52J`, `bjerkevik_example_sharp`): Bjerkevik's
   Example 5.2 has `d_B = 3 d_I`, verified in the open, half-open, and closed endpoint conventions
   on the half-integer grid, with the finite checks done by kernel evaluation.
4. **Triangles / open blocks** (`Tri`, `triSum`, `triangle_stability`, `triangle_isometry`,
   `triangle_distance_eq`): Bjerkevik's Theorem 4.11, `d_B = d_I` for triangle-decomposable
   modules, improving the constant `5/2` of Botnan–Lesnick for block-decomposable modules.
5. **Unbounded ratio** (`blJ1`, `blN`, `bl_gridInterleaved_one`, `bl_no_matching`,
   `botnanLesnick_unbounded_ratio`): Example 9.1 of Botnan–Lesnick, a family of two-parameter
   interval-decomposable modules with a non-convex interval for which `d_I = 1` while `d_B`
   exceeds any prescribed bound.

## Scope of the formalization

* Rectangles are bounded half-open boxes `∏ [lo, hi)` of the integer grid `ℤⁿ`; shifts are
  integers.  This is the single-type, single-decoration case of Bjerkevik's argument, in which
  the weight `α` alone orders the rectangles.  The three endpoint conventions of Section 3 are
  encoded as half-open boxes of the doubled grid.
* Triangles are the bounded triangles `{x < a, y < b, 0 ≤ x + y}` of `ℤ × ℤ`, corresponding to
  open blocks; closed and half-open blocks are not treated.
* Barcode matchings are stated through coordinate predicates (`boxLinked`, `triLinked`);
  `boxLinked_iff_isInterleaved` shows that for rectangles this is exactly `δ`-interleaving of the
  two interval modules.  For general intervals (`IsIntervalMatching`) the module-level notion is
  used directly.
* Stability and isometry statements are module-level: their hypotheses and conclusions are
  genuine interleavings of persistence modules (`IsInterleaved`), not merely matrix identities.
* Numbered references (Theorem 4.2, Lemma 4.6, Example 5.2, Example 9.1, …) follow the numbering
  of the authors' manuscripts of the cited articles.

## Related Lean developments

The one-parameter algebraic stability and isometry theorems are available in
`https://github.com/google-deepmind/formal-papers` (`PersistentHomology/AlgebraicStability`,
`PersistentHomology/BarcodeIsometry`), and one-parameter converse stability in
`https://github.com/facebookresearch/atlas-lean` (`PersistenceConverseStability`).  The present
module is independent of these and concerns the multiparameter constants `2n - 1`, `1`, and `∞`.
-/

namespace PNP.BjerkevikRectangleStabilitySharpnessCore

open PNP.MultiparameterInterleavingHardnessCore
open scoped BigOperators Matrix

/-! ## Section 1. Matchings, a two-sided Hall theorem, and the triangular rank argument -/

section Matching

/-- A partial matching `m` between two index sets: `m` is injective where defined, matched pairs
are linked, and every unmatched index on either side is trivial.  With `link` = "`δ`-interleaved"
and `triv` = "`2δ`-trivial" this is a `δ`-matching of barcodes. -/
def IsMatching {ι κ : Type} (link : ι → κ → Prop) (trivL : ι → Prop) (trivR : κ → Prop)
    (m : ι → Option κ) : Prop :=
  (∀ i i' j, m i = some j → m i' = some j → i = i') ∧ (∀ i j, m i = some j → link i j) ∧
    (∀ i, m i = none → trivL i) ∧ ∀ j, (∀ i, m i ≠ some j) → trivR j

/-- **Two-sided Hall theorem.**  If every set of nontrivial left vertices has at least as many
neighbours, and likewise on the right, then there is a matching covering all nontrivial vertices
on both sides.  (This replaces the Cantor–Bernstein style gluing step in Bjerkevik's proof by a
single application of Hall's marriage theorem to a graph augmented with dummy vertices.) -/
theorem exists_matching_of_hall {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (r : α → β → Prop) (tL : α → Prop) (tR : β → Prop)
    (hL : ∀ A : Finset α, (∀ a ∈ A, ¬ tL a) →
      ∃ N : Finset β, (∀ b ∈ N, ∃ a ∈ A, r a b) ∧ A.card ≤ N.card)
    (hR : ∀ B : Finset β, (∀ b ∈ B, ¬ tR b) →
      ∃ N : Finset α, (∀ a ∈ N, ∃ b ∈ B, r a b) ∧ B.card ≤ N.card) :
    ∃ m : α → Option β, IsMatching r tL tR m := by
  classical
  let t : α ⊕ β → Finset (β ⊕ α) := fun x =>
    Sum.elim
      (fun a => (Finset.univ.filter fun b => r a b).disjSum
        (Finset.univ.filter fun a' => a' = a ∧ tL a))
      (fun b => (Finset.univ.filter fun b' => b' = b ∧ tR b).disjSum Finset.univ) x
  have ht_ll : ∀ a b, Sum.inl b ∈ t (Sum.inl a) ↔ r a b := by
    intro a b
    simp [t]
  have ht_lr : ∀ a a', Sum.inr a' ∈ t (Sum.inl a) ↔ a' = a ∧ tL a := by
    intro a a'
    simp [t]
  have ht_rl : ∀ b b', Sum.inl b' ∈ t (Sum.inr b) ↔ b' = b ∧ tR b := by
    intro b b'
    simp [t]
  have ht_rr : ∀ b a, Sum.inr a ∈ t (Sum.inr b) := by
    intro b a
    simp [t]
  have hall : ∀ s : Finset (α ⊕ β), s.card ≤ (s.biUnion t).card := by
    intro s
    have hcard : s.toLeft.card + s.toRight.card = s.card := Finset.card_toLeft_add_card_toRight
    by_cases hBe : s.toRight = ∅
    · obtain ⟨N, hN, hNcard⟩ := hL (s.toLeft.filter fun a => ¬ tL a)
        (fun a ha => (Finset.mem_filter.1 ha).2)
      have hsub : N.disjSum (s.toLeft.filter fun a => tL a) ⊆ s.biUnion t := by
        intro x hx
        rw [Finset.mem_biUnion]
        rcases x with b | a
        · obtain ⟨a, ha, hab⟩ := hN b (Finset.inl_mem_disjSum.1 hx)
          exact ⟨Sum.inl a, Finset.mem_toLeft.1 (Finset.mem_filter.1 ha).1, (ht_ll a b).2 hab⟩
        · have ha := Finset.mem_filter.1 (Finset.inr_mem_disjSum.1 hx)
          exact ⟨Sum.inl a, Finset.mem_toLeft.1 ha.1, (ht_lr a a).2 ⟨rfl, ha.2⟩⟩
      have hsplit := Finset.card_filter_add_card_filter_not (s := s.toLeft) (fun a => tL a)
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_disjSum] at h1
      rw [hBe, Finset.card_empty] at hcard
      omega
    · obtain ⟨b₀, hb₀⟩ := Finset.nonempty_iff_ne_empty.2 hBe
      let NA : Finset β := Finset.univ.filter fun b => ∃ a ∈ s.toLeft, r a b
      let Bt : Finset β := s.toRight.filter fun b => tR b
      let Bs : Finset β := s.toRight.filter fun b => ¬ tR b
      let B1 : Finset β := Bs.filter fun b => b ∈ NA
      let B2 : Finset β := Bs.filter fun b => ¬ b ∈ NA
      obtain ⟨N2, hN2, hN2card⟩ := hR B2
        (fun b hb => (Finset.mem_filter.1 (Finset.mem_filter.1 hb).1).2)
      have hN2A : N2 ⊆ Finset.univ \ s.toLeft := by
        intro a ha
        rw [Finset.mem_sdiff]
        refine ⟨Finset.mem_univ _, fun haA => ?_⟩
        obtain ⟨b, hb, hab⟩ := hN2 a ha
        exact (Finset.mem_filter.1 hb).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, a, haA, hab⟩)
      have h1 := Finset.card_le_card hN2A
      have h2 : (Finset.univ \ s.toLeft).card + s.toLeft.card = Fintype.card α := by
        rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ]
      have hBsplit : Bt.card + Bs.card = s.toRight.card :=
        Finset.card_filter_add_card_filter_not _
      have hBs : B1.card + B2.card = Bs.card := Finset.card_filter_add_card_filter_not _
      have hdisj : Disjoint B1 Bt := by
        rw [Finset.disjoint_left]
        intro b hb1 hbt
        exact (Finset.mem_filter.1 (Finset.mem_filter.1 hb1).1).2 (Finset.mem_filter.1 hbt).2
      have hun : (B1 ∪ Bt).card = B1.card + Bt.card := Finset.card_union_of_disjoint hdisj
      have hsubN : B1 ∪ Bt ⊆ NA ∪ Bt :=
        Finset.union_subset_union (fun b hb => (Finset.mem_filter.1 hb).2) (Finset.Subset.refl _)
      have h3 := Finset.card_le_card hsubN
      have hsub : (NA ∪ Bt).disjSum Finset.univ ⊆ s.biUnion t := by
        intro x hx
        rw [Finset.mem_biUnion]
        rcases x with b | a
        · rcases Finset.mem_union.1 (Finset.inl_mem_disjSum.1 hx) with hb | hb
          · obtain ⟨_, a, ha, hab⟩ := Finset.mem_filter.1 hb
            exact ⟨Sum.inl a, Finset.mem_toLeft.1 ha, (ht_ll a b).2 hab⟩
          · have hb' := Finset.mem_filter.1 hb
            exact ⟨Sum.inr b, Finset.mem_toRight.1 hb'.1, (ht_rl b b).2 ⟨rfl, hb'.2⟩⟩
        · exact ⟨Sum.inr b₀, Finset.mem_toRight.1 hb₀, ht_rr b₀ a⟩
      have h4 := Finset.card_le_card hsub
      rw [Finset.card_disjSum, Finset.card_univ] at h4
      omega
  obtain ⟨F, hFinj, hF⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hall
  have hFsurj : Function.Surjective F :=
    ((Fintype.bijective_iff_injective_and_card F).2
      ⟨hFinj, by simp [Fintype.card_sum, add_comm]⟩).2
  refine ⟨fun a => (F (Sum.inl a)).getLeft?, ?_, ?_, ?_, ?_⟩
  · intro a a' b h1 h2
    have e1 := Sum.getLeft?_eq_some_iff.1 h1
    have e2 := Sum.getLeft?_eq_some_iff.1 h2
    exact Sum.inl_injective (hFinj (e1.trans e2.symm))
  · intro a b h1
    have e1 := Sum.getLeft?_eq_some_iff.1 h1
    have hmem := hF (Sum.inl a)
    rw [e1] at hmem
    exact (ht_ll a b).1 hmem
  · intro a h1
    have h1' : (F (Sum.inl a)).getLeft? = none := h1
    rcases hFa : F (Sum.inl a) with b | a'
    · rw [hFa] at h1'
      simp at h1'
    · have hmem := hF (Sum.inl a)
      rw [hFa] at hmem
      exact ((ht_lr a a').1 hmem).2
  · intro b hb
    obtain ⟨x, hx⟩ := hFsurj (Sum.inl b)
    rcases x with a | b'
    · exact absurd (Sum.getLeft?_eq_some_iff.2 hx) (hb a)
    · have hmem := hF (Sum.inr b')
      rw [hx] at hmem
      obtain ⟨hbb, htr⟩ := (ht_rl b' b).1 hmem
      rw [hbb]
      exact htr

/-- **Triangular rank argument** (Bjerkevik, proof of Lemma 4.8).  If the product `F * G` of an
`α × β` and a `β × α` matrix is unitriangular with respect to a weight `w` on `α` (it agrees with
the identity at all positions `(a, a')` with `w a ≤ w a'`), then `|α| ≤ |β|`. -/
theorem card_le_card_of_triangular {K : Type} [Field K] {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] (F : Matrix α β K) (G : Matrix β α K) (w : α → ℤ)
    (h : ∀ a a', w a ≤ w a' → ∑ b, F a b * G b a' = if a = a' then 1 else 0) :
    Fintype.card α ≤ Fintype.card β := by
  classical
  have hinj : Function.Injective (Matrix.vecMulLinear F) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    by_contra hne
    have hS : (Finset.univ.filter fun a => x a ≠ 0).Nonempty := by
      by_contra hemp
      apply hne
      funext a
      by_contra ha
      exact hemp ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩⟩
    obtain ⟨a₀, ha₀, hmax⟩ := Finset.exists_max_image _ w hS
    have hx0 : x a₀ ≠ 0 := (Finset.mem_filter.1 ha₀).2
    have h1 : ∑ a, x a * ∑ b, F a b * G b a₀ = x a₀ := by
      have hterm : ∀ a ∈ Finset.univ,
          x a * ∑ b, F a b * G b a₀ = x a * (if a = a₀ then 1 else 0) := by
        intro a _
        by_cases hxa : x a = 0
        · simp [hxa]
        · rw [h a a₀ (hmax a (Finset.mem_filter.2 ⟨Finset.mem_univ _, hxa⟩))]
      rw [Finset.sum_congr rfl hterm]
      simp
    have h2 : ∑ a, x a * ∑ b, F a b * G b a₀ = ∑ b, (∑ a, x a * F a b) * G b a₀ := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
    have h3 : ∀ b, ∑ a, x a * F a b = 0 := by
      intro b
      have hb := congrFun hx b
      simpa [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct] using hb
    rw [h2] at h1
    simp only [h3, zero_mul, Finset.sum_const_zero] at h1
    exact hx0 h1.symm
  have hfin := LinearMap.finrank_le_finrank_of_injective hinj
  simpa [Module.finrank_pi] using hfin

/-- One side of the Hall condition in Bjerkevik's stability argument (Lemma 4.8): for an abstract
family of "intervals" with a hom relation, a composability relation `meet`, a closeness relation
`link`, and a weight `w`, any set `A` of significant intervals of the first barcode has at least
`|A|` linked intervals in the second barcode. -/
theorem hall_side {K : Type} [Field K] {𝓘 : Type} {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] (hom meet link : 𝓘 → 𝓘 → Prop) (sig : 𝓘 → Prop) (w : 𝓘 → ℤ)
    (h_sig : ∀ A, sig A → meet A A)
    (h_comp : ∀ A B C, sig A → sig C → w A ≤ w C → hom A B → hom B C → meet A C)
    (h_close : ∀ A B C, w A ≤ w C → hom A B → hom B C → link A B ∨ link C B)
    (R : ι → 𝓘) (S : κ → 𝓘) (c : Matrix κ ι K) (d : Matrix ι κ K)
    (hc : ∀ j i, c j i ≠ 0 → hom (R i) (S j)) (hd : ∀ i j, d i j ≠ 0 → hom (S j) (R i))
    (hgf : ∀ i i', meet (R i) (R i') → ∑ j, d i' j * c j i = if i = i' then 1 else 0)
    (A : Finset ι) (hA : ∀ i ∈ A, sig (R i)) :
    ∃ N : Finset κ, (∀ j ∈ N, ∃ i ∈ A, link (R i) (S j)) ∧ A.card ≤ N.card := by
  classical
  let N : Finset κ := Finset.univ.filter fun j => ∃ i ∈ A, link (R i) (S j)
  refine ⟨N, fun j hj => (Finset.mem_filter.1 hj).2, ?_⟩
  have key : ∀ a a' : A, w (R a) ≤ w (R a') →
      ∑ b : N, c b a * d a' b = if a = a' then 1 else 0 := by
    intro a a' hw
    have hfull : ∑ j, d a' j * c j a = if (a : ι) = a' then 1 else 0 := by
      by_cases hm : meet (R a) (R a')
      · exact hgf a a' hm
      · have hne : (a : ι) ≠ a' := by
          intro h
          apply hm
          rw [← h]
          exact h_sig _ (hA a a.2)
        simp only [hne, ↓reduceIte]
        refine Finset.sum_eq_zero fun j _ => ?_
        by_contra hprod
        exact hm (h_comp _ _ _ (hA a a.2) (hA a' a'.2) hw (hc j a (right_ne_zero_of_mul hprod))
          (hd a' j (left_ne_zero_of_mul hprod)))
    have hite : (if a = a' then (1 : K) else 0) = if (a : ι) = a' then 1 else 0 := by
      by_cases h : a = a'
      · simp [h]
      · have h' : (a : ι) ≠ a' := fun h' => h (Subtype.ext h')
        simp [h, h']
    rw [hite, ← hfull, Finset.sum_coe_sort N (fun j => c j a * d a' j),
      Finset.sum_subset (Finset.subset_univ N)]
    · exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    · intro j _ hj
      by_contra hprod
      rcases h_close _ _ _ hw (hc j a (left_ne_zero_of_mul hprod))
        (hd a' j (right_ne_zero_of_mul hprod)) with hl | hl
      · exact hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, a, a.2, hl⟩)
      · exact hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, a', a'.2, hl⟩)
  have hcard := card_le_card_of_triangular (K := K) (fun (a : A) (b : N) => c b a)
    (fun (b : N) (a : A) => d a b) (fun a => w (R a)) key
  simpa [Fintype.card_coe] using hcard

/-- **Abstract form of Bjerkevik's matching theorem** (Theorems 4.2 and 4.11 share this proof).
Given an interleaving in matrix form between two barcodes of abstract intervals, a weight `w`
such that composites of nonzero morphisms between significant intervals of non-decreasing weight
are nonzero (`h_comp`, Lemma 4.7 / 4.13) and such that the middle interval of such a composite is
linked to one of the outer ones (`h_close`, Lemma 4.6 / 4.12), there is a matching in which
matched intervals are linked and unmatched intervals are insignificant. -/
theorem bjerkevik_matching {K : Type} [Field K] {𝓘 : Type} {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (hom meet link : 𝓘 → 𝓘 → Prop) (sig : 𝓘 → Prop) (w : 𝓘 → ℤ)
    (h_sig : ∀ A, sig A → meet A A)
    (h_comp : ∀ A B C, sig A → sig C → w A ≤ w C → hom A B → hom B C → meet A C)
    (h_close : ∀ A B C, w A ≤ w C → hom A B → hom B C → link A B ∨ link C B)
    (h_symm : ∀ A B, link A B → link B A)
    (R : ι → 𝓘) (S : κ → 𝓘) (c : Matrix κ ι K) (d : Matrix ι κ K)
    (hc : ∀ j i, c j i ≠ 0 → hom (R i) (S j)) (hd : ∀ i j, d i j ≠ 0 → hom (S j) (R i))
    (hgf : ∀ i i', meet (R i) (R i') → ∑ j, d i' j * c j i = if i = i' then 1 else 0)
    (hfg : ∀ j j', meet (S j) (S j') → ∑ i, c j' i * d i j = if j = j' then 1 else 0) :
    ∃ m : ι → Option κ, IsMatching (fun i j => link (R i) (S j)) (fun i => ¬ sig (R i))
      (fun j => ¬ sig (S j)) m := by
  apply exists_matching_of_hall
  · intro A hA
    exact hall_side hom meet link sig w h_sig h_comp h_close R S c d hc hd hgf A
      (fun i hi => not_not.1 (hA i hi))
  · intro B hB
    obtain ⟨N, hN, hcard⟩ := hall_side hom meet link sig w h_sig h_comp h_close S R d c hd hc hfg
      B (fun j hj => not_not.1 (hB j hj))
    refine ⟨N, fun i hi => ?_, hcard⟩
    obtain ⟨j, hj, hl⟩ := hN i hi
    exact ⟨j, hj, h_symm _ _ hl⟩

/-- **Matchings induce interleavings** (the easy inequality `d_I ≤ d_B`), in coordinate form: from
a matching whose matched pairs are either connected by nonzero morphisms in both directions or
both insignificant, one obtains a pair of partial permutation matrices satisfying the
coordinate-level interleaving equations. -/
theorem exists_coord_interleaving_of_matching {K : Type} [Field K] {ι κ : Type} [Fintype ι]
    [Fintype κ] [DecidableEq ι] [DecidableEq κ] (homXY : ι → κ → Prop) (homYX : κ → ι → Prop)
    (meetX : ι → ι → Prop) (meetY : κ → κ → Prop) (sigX : ι → Prop) (sigY : κ → Prop)
    (hmX : ∀ i, meetX i i → sigX i) (hmY : ∀ j, meetY j j → sigY j) (m : ι → Option κ)
    (hm : IsMatching (fun i j => (homXY i j ∧ homYX j i) ∨ (¬ sigX i ∧ ¬ sigY j))
      (fun i => ¬ sigX i) (fun j => ¬ sigY j) m) :
    ∃ (c : Matrix κ ι K) (d : Matrix ι κ K), (∀ j i, c j i ≠ 0 → homXY i j) ∧
      (∀ i j, d i j ≠ 0 → homYX j i) ∧
      (∀ i i', meetX i i' → ∑ j, d i' j * c j i = if i = i' then 1 else 0) ∧
      (∀ j j', meetY j j' → ∑ i, c j' i * d i j = if j = j' then 1 else 0) := by
  classical
  obtain ⟨hinj, hlink, hL, hR⟩ := hm
  have hgood : ∀ i j, m i = some j → sigX i ∨ sigY j → homXY i j ∧ homYX j i := by
    intro i j hij hs
    rcases hlink i j hij with hl | hl
    · exact hl
    · rcases hs with hs | hs
      · exact absurd hs hl.1
      · exact absurd hs hl.2
  refine ⟨fun j i => if m i = some j ∧ homXY i j ∧ homYX j i then 1 else 0,
    fun i j => if m i = some j ∧ homXY i j ∧ homYX j i then 1 else 0, ?_, ?_, ?_, ?_⟩
  · intro j i h
    by_contra hh
    exact h (by simp [hh])
  · intro i j h
    by_contra hh
    exact h (by simp [hh])
  · intro i i' hmeet
    by_cases hii : i = i'
    · rw [← hii]
      rw [← hii] at hmeet
      have hrhs : (if i = i then (1 : K) else 0) = 1 := by simp
      rw [hrhs]
      have hsig : sigX i := hmX i hmeet
      cases hmi : m i with
      | none => exact absurd hsig (hL i hmi)
      | some j₀ =>
        have hg := hgood i j₀ hmi (Or.inl hsig)
        rw [Finset.sum_eq_single j₀]
        · simp [hmi, hg]
        · intro j _ hj
          have hj' : ¬ (j₀ = j) := fun h => hj h.symm
          simp [hmi, hj']
        · simp
    · simp only [hii, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases h1 : m i = some j
      · by_cases h2 : m i' = some j
        · exact absurd (hinj i i' j h1 h2) hii
        · simp [h2]
      · simp [h1]
  · intro j j' hmeet
    by_cases hjj : j = j'
    · rw [← hjj]
      rw [← hjj] at hmeet
      have hrhs : (if j = j then (1 : K) else 0) = 1 := by simp
      rw [hrhs]
      have hsig : sigY j := hmY j hmeet
      have hex : ∃ i₀, m i₀ = some j := by
        by_contra hne
        exact hR j (fun i hi => hne ⟨i, hi⟩) hsig
      obtain ⟨i₀, hi₀⟩ := hex
      have hg := hgood i₀ j hi₀ (Or.inr hsig)
      rw [Finset.sum_eq_single i₀]
      · simp [hi₀, hg]
      · intro i _ hi
        have hne : ¬ (m i = some j) := fun h => hi (hinj i i₀ j h hi₀)
        simp [hne]
      · simp
    · simp only [hjj, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases h1 : m i = some j
      · by_cases h2 : m i = some j'
        · exact absurd (Option.some.inj (h1.symm.trans h2)) hjj
        · simp [h2]
      · simp [h1]

/-- **Coordinate form of matrix interleavings.**  If the set-level `HomOK` relation and the
non-emptiness of the intersections `X i ∩ X i' (2ε)` are described by coordinate predicates, and
nonzero composites automatically pass through the middle interval (`hmidX`, `hmidY`), then the
pointwise equations of `MatInterleaved` reduce to one matrix equation per pair of intervals. -/
theorem matInterleaved_iff_coord {K : Type} [Field K] {P : Type} [Preorder P] {ι κ : Type}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (s : Shift P) (X : ι → Set P)
    (Y : κ → Set P) (homXY : ι → κ → Prop) (homYX : κ → ι → Prop) (meetX : ι → ι → Prop)
    (meetY : κ → κ → Prop) (hXY : ∀ i j, HomOK s (X i) (Y j) ↔ homXY i j)
    (hYX : ∀ j i, HomOK s (Y j) (X i) ↔ homYX j i)
    (hmX : ∀ i i', meetX i i' ↔ ∃ p, p ∈ X i ∧ s.toFun (s.toFun p) ∈ X i')
    (hmY : ∀ j j', meetY j j' ↔ ∃ p, p ∈ Y j ∧ s.toFun (s.toFun p) ∈ Y j')
    (hmidX : ∀ i j i' p, homXY i j → homYX j i' → p ∈ X i → s.toFun (s.toFun p) ∈ X i' →
      s.toFun p ∈ Y j)
    (hmidY : ∀ j i j' p, homYX j i → homXY i j' → p ∈ Y j → s.toFun (s.toFun p) ∈ Y j' →
      s.toFun p ∈ X i) :
    MatInterleaved K s X Y ↔
      ∃ (c : Matrix κ ι K) (d : Matrix ι κ K), (∀ j i, c j i ≠ 0 → homXY i j) ∧
        (∀ i j, d i j ≠ 0 → homYX j i) ∧
        (∀ i i', meetX i i' → ∑ j, d i' j * c j i = if i = i' then 1 else 0) ∧
        (∀ j j', meetY j j' → ∑ i, c j' i * d i j = if j = j' then 1 else 0) := by
  classical
  constructor
  · rintro ⟨c, d, hc, hd, hgf, hfg⟩
    have hc' : ∀ j i, c j i ≠ 0 → homXY i j := fun j i h => (hXY i j).1 (hc j i h)
    have hd' : ∀ i j, d i j ≠ 0 → homYX j i := fun i j h => (hYX j i).1 (hd i j h)
    refine ⟨c, d, hc', hd', ?_, ?_⟩
    · intro i i' hm
      obtain ⟨p, hp, hpp⟩ := (hmX i i').1 hm
      rw [← hgf p i i' hp hpp]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hprod : d i' j * c j i = 0
      · simp [hprod]
      · have hmid := hmidX i j i' p (hc' j i (right_ne_zero_of_mul hprod))
          (hd' i' j (left_ne_zero_of_mul hprod)) hp hpp
        simp only [hmid, ↓reduceIte]
    · intro j j' hm
      obtain ⟨p, hp, hpp⟩ := (hmY j j').1 hm
      rw [← hfg p j j' hp hpp]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hprod : c j' i * d i j = 0
      · simp [hprod]
      · have hmid := hmidY j i j' p (hd' i j (right_ne_zero_of_mul hprod))
          (hc' j' i (left_ne_zero_of_mul hprod)) hp hpp
        simp only [hmid, ↓reduceIte]
  · rintro ⟨c, d, hc, hd, hgf, hfg⟩
    refine ⟨c, d, fun j i h => (hXY i j).2 (hc j i h), fun i j h => (hYX j i).2 (hd i j h),
      ?_, ?_⟩
    · intro p i i' hp hpp
      rw [← hgf i i' ((hmX i i').2 ⟨p, hp, hpp⟩)]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hprod : d i' j * c j i = 0
      · simp [hprod]
      · have hmid := hmidX i j i' p (hc j i (right_ne_zero_of_mul hprod))
          (hd i' j (left_ne_zero_of_mul hprod)) hp hpp
        simp only [hmid, ↓reduceIte]
    · intro p j j' hp hpp
      rw [← hfg j j' ((hmY j j').2 ⟨p, hp, hpp⟩)]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hprod : c j' i * d i j = 0
      · simp [hprod]
      · have hmid := hmidY j i j' p (hd i j (right_ne_zero_of_mul hprod))
          (hc j' i (left_ne_zero_of_mul hprod)) hp hpp
        simp only [hmid, ↓reduceIte]

end Matching

/-! ## Section 2. Rectangles in the `n`-parameter integer grid -/

section Boxes

variable {n : ℕ}

/-- A bounded half-open rectangle `∏ [lo c, hi c)` in the integer grid `ℤⁿ`. -/
structure Box (n : ℕ) where
  -- Lower corner (included).
  lo : Fin n → ℤ
  -- Upper corner (excluded).
  hi : Fin n → ℤ
  -- Rectangles are nonempty.
  lo_lt_hi : ∀ c, lo c < hi c

/-- The set of grid points of a rectangle. -/
def Box.toSet (R : Box n) : Set (Fin n → ℤ) :=
  {p | ∀ c, R.lo c ≤ p c ∧ p c < R.hi c}

/-- Rectangles are order-convex. -/
theorem Box.ordConnected (R : Box n) : R.toSet.OrdConnected :=
  ⟨fun _ hp _ hr _ hq c => ⟨(hp c).1.trans (hq.1 c), lt_of_le_of_lt (hq.2 c) (hr c).2⟩⟩

/-- The diagonal shift `p ↦ p + (ε, …, ε)` of the grid `ℤⁿ`. -/
def cubeShift (n ε : ℕ) : Shift (Fin n → ℤ) where
  toFun p := fun c => p c + ε
  mono := by
    intro p q h c
    have hc : p c ≤ q c := h c
    show p c + (ε : ℤ) ≤ q c + ε
    omega
  le_apply := by
    intro p c
    show p c ≤ p c + (ε : ℤ)
    omega

/-- Coordinates of a shifted grade. -/
@[simp] theorem cubeShift_apply (n ε : ℕ) (p : Fin n → ℤ) (c : Fin n) :
    (cubeShift n ε).toFun p c = p c + ε :=
  rfl

/-- The coordinate condition for a nonzero morphism `k[R] → k[S](ε)` between rectangle modules
(Bjerkevik, Corollary 4.4): `S` starts and ends at most `ε` later than `R`, and `R ∩ S(ε) ≠ ∅`. -/
def homBox (ε : ℕ) (R S : Box n) : Prop :=
  ∀ c, S.lo c ≤ R.lo c + ε ∧ S.hi c ≤ R.hi c + ε ∧ R.lo c + ε < S.hi c

instance (ε : ℕ) (R S : Box n) : Decidable (homBox ε R S) := by
  unfold homBox
  infer_instance

/-- The coordinate condition for `R ∩ T(e) ≠ ∅`, i.e. for a composite `k[R] → k[T](e)` of nonzero
morphisms to be nonzero. -/
def boxMeet (e : ℕ) (R T : Box n) : Prop :=
  ∀ c, R.lo c + e < T.hi c ∧ T.lo c < R.hi c + e

instance (e : ℕ) (R T : Box n) : Decidable (boxMeet e R T) := by
  unfold boxMeet
  infer_instance

/-- A rectangle is `e`-significant: it contains a point `p` together with `p + e`. -/
def boxSig (e : ℕ) (R : Box n) : Prop :=
  ∀ c, R.lo c + e < R.hi c

instance (e : ℕ) (R : Box n) : Decidable (boxSig e R) := by
  unfold boxSig
  infer_instance

/-- Two rectangles are `δ`-linked: the rectangle modules `k[R]`, `k[S]` are `δ`-interleaved,
either through a pair of nonzero morphisms or because both are `2δ`-trivial (see
`boxLinked_iff_isInterleaved`). -/
def boxLinked (δ : ℕ) (R S : Box n) : Prop :=
  (homBox δ R S ∧ homBox δ S R) ∨ (¬ boxSig (2 * δ) R ∧ ¬ boxSig (2 * δ) S)

instance (δ : ℕ) (R S : Box n) : Decidable (boxLinked δ R S) := by
  unfold boxLinked
  infer_instance

/-- Linkedness is symmetric. -/
theorem boxLinked_symm {δ : ℕ} {R S : Box n} (h : boxLinked δ R S) : boxLinked δ S R := by
  rcases h with h | h
  · exact Or.inl ⟨h.2, h.1⟩
  · exact Or.inr ⟨h.2, h.1⟩

/-- Bjerkevik's weight `α(R) = ∑ (lo + hi)`, measuring how far up and to the right `R` lies. -/
def boxAlpha (R : Box n) : ℤ :=
  ∑ c, (R.lo c + R.hi c)

/-- All corner coordinates of the two rectangles are within `δ` of each other. -/
def boxClose (δ : ℕ) (R S : Box n) : Prop :=
  ∀ c, S.lo c ≤ R.lo c + δ ∧ R.lo c ≤ S.lo c + δ ∧ S.hi c ≤ R.hi c + δ ∧ R.hi c ≤ S.hi c + δ

/-- Closeness is symmetric. -/
theorem boxClose_symm {δ : ℕ} {R S : Box n} (h : boxClose δ R S) : boxClose δ S R :=
  fun c => ⟨(h c).2.1, (h c).1, (h c).2.2.2, (h c).2.2.1⟩

/-- Rectangles whose corners are within `δ` are `δ`-linked. -/
theorem boxLinked_of_boxClose {δ : ℕ} {R S : Box n} (h : boxClose δ R S) : boxLinked δ R S := by
  by_cases hne : ∀ c, R.lo c + δ < S.hi c ∧ S.lo c + δ < R.hi c
  · exact Or.inl ⟨fun c => ⟨(h c).1, (h c).2.2.1, (hne c).1⟩,
      fun c => ⟨(h c).2.1, (h c).2.2.2, (hne c).2⟩⟩
  · obtain ⟨c, hc⟩ := not_forall.1 hne
    have hcl := h c
    refine Or.inr ⟨fun hs => ?_, fun hs => ?_⟩
    · have h1 := hs c
      rcases not_and_or.1 hc with h2 | h2 <;> push_cast at h1 <;> omega
    · have h1 := hs c
      rcases not_and_or.1 hc with h2 | h2 <;> push_cast at h1 <;> omega

/-- **Set-level and coordinate-level hom conditions agree for rectangles.** -/
theorem homOK_box_iff (ε : ℕ) (R S : Box n) :
    HomOK (cubeShift n ε) R.toSet S.toSet ↔ homBox ε R S := by
  classical
  constructor
  · rintro ⟨⟨p₀, hp₀, hsp₀⟩, ha, hb⟩ c
    have hp₀c := hp₀ c
    have hsp₀c : S.lo c ≤ p₀ c + ε ∧ p₀ c + ε < S.hi c := hsp₀ c
    refine ⟨?_, ?_, by omega⟩
    · by_contra hlt
      have hple : (fun c' => if c' = c then R.lo c else p₀ c') ≤ p₀ := by
        intro c'
        by_cases h : c' = c
        · simp only [h, ↓reduceIte]
          exact hp₀c.1
        · simp only [h, ↓reduceIte]
          exact le_rfl
      have hpR : (fun c' => if c' = c then R.lo c else p₀ c') ∈ R.toSet := by
        intro c'
        by_cases h : c' = c
        · simp only [h, ↓reduceIte]
          exact ⟨le_rfl, R.lo_lt_hi c⟩
        · simp only [h, ↓reduceIte]
          exact hp₀ c'
      have hmem := hb hple hpR hp₀ hsp₀ c
      have h1 : S.lo c ≤ (if c = c then R.lo c else p₀ c) + ε := hmem.1
      simp only [↓reduceIte] at h1
      exact hlt h1
    · by_contra hlt
      have hple : p₀ ≤ (fun c' => if c' = c then S.hi c - 1 - ε else p₀ c') := by
        intro c'
        by_cases h : c' = c
        · simp only [h, ↓reduceIte]
          omega
        · simp only [h, ↓reduceIte]
          exact le_rfl
      have hsq : (cubeShift n ε).toFun (fun c' => if c' = c then S.hi c - 1 - ε else p₀ c') ∈
          S.toSet := by
        intro c'
        by_cases h : c' = c
        · simp only [cubeShift_apply, h, ↓reduceIte]
          exact ⟨by omega, by omega⟩
        · simp only [cubeShift_apply, h, ↓reduceIte]
          exact hsp₀ c'
      have hmem := ha hple hp₀ hsp₀ hsq c
      have h1 : (if c = c then S.hi c - 1 - (ε : ℤ) else p₀ c) < R.hi c := hmem.2
      simp only [↓reduceIte] at h1
      omega
  · intro h
    refine ⟨⟨R.lo, fun c => ⟨le_rfl, R.lo_lt_hi c⟩, fun c => ⟨(h c).1, (h c).2.2⟩⟩, ?_, ?_⟩
    · intro p q hpq hp _ hsq c
      have h1 := h c
      have h2 := hp c
      have h3 : S.lo c ≤ q c + ε ∧ q c + ε < S.hi c := hsq c
      have h4 : p c ≤ q c := hpq c
      show R.lo c ≤ q c ∧ q c < R.hi c
      exact ⟨by omega, by omega⟩
    · intro p q hpq hp _ hsq c
      have h1 := h c
      have h2 := hp c
      have h3 : S.lo c ≤ q c + ε ∧ q c + ε < S.hi c := hsq c
      have h4 : p c ≤ q c := hpq c
      show S.lo c ≤ p c + ε ∧ p c + ε < S.hi c
      exact ⟨by omega, by omega⟩

/-- Intersections `R ∩ S(ε)` of rectangles are upward directed (closed under coordinatewise
maxima). -/
theorem meetDirected_box (ε : ℕ) (R S : Box n) :
    MeetDirected (cubeShift n ε) R.toSet S.toSet := by
  intro p q hp hsp hq hsq
  refine ⟨fun c => max (p c) (q c), fun c => le_max_left _ _, fun c => le_max_right _ _,
    fun c => ?_, fun c => ?_⟩
  · have h1 := hp c
    have h2 := hq c
    show R.lo c ≤ max (p c) (q c) ∧ max (p c) (q c) < R.hi c
    exact ⟨by omega, by omega⟩
  · have h1 : S.lo c ≤ p c + ε ∧ p c + ε < S.hi c := hsp c
    have h2 : S.lo c ≤ q c + ε ∧ q c + ε < S.hi c := hsq c
    show S.lo c ≤ max (p c) (q c) + ε ∧ max (p c) (q c) + ε < S.hi c
    exact ⟨by omega, by omega⟩

/-- The rectangle-decomposable module `⊕ᵢ k[R i]` over the grid `ℤⁿ`. -/
noncomputable def boxSum (K : Type) [Field K] {ι : Type} (R : ι → Box n) :
    PersMod K (Fin n → ℤ) :=
  intervalSum K (fun i => (R i).toSet) fun i => (R i).ordConnected

/-- If `k[A] → k[B](ε) → k[C](2ε)` are nonzero and `p ∈ A`, `p + 2ε ∈ C`, then `p + ε ∈ B`. -/
theorem mem_mid_of_homBox {ε : ℕ} {A B C : Box n} (h1 : homBox ε A B) (h2 : homBox ε B C)
    {p : Fin n → ℤ} (hp : p ∈ A.toSet)
    (hpp : (cubeShift n ε).toFun ((cubeShift n ε).toFun p) ∈ C.toSet) :
    (cubeShift n ε).toFun p ∈ B.toSet := by
  intro c
  have a1 := h1 c
  have a2 := h2 c
  have a3 := hp c
  have a4 : C.lo c ≤ p c + ε + ε ∧ p c + ε + ε < C.hi c := hpp c
  show B.lo c ≤ p c + ε ∧ p c + ε < B.hi c
  exact ⟨by omega, by omega⟩

/-- The coordinate condition `boxMeet` produces a point of `A ∩ C(2ε)`. -/
theorem exists_mem_of_boxMeet {ε : ℕ} {A C : Box n} (h : boxMeet (2 * ε) A C) :
    ∃ p, p ∈ A.toSet ∧ (cubeShift n ε).toFun ((cubeShift n ε).toFun p) ∈ C.toSet := by
  refine ⟨fun c => max (A.lo c) (C.lo c - 2 * ε), fun c => ?_, fun c => ?_⟩
  · have h1 := h c
    have h2 := A.lo_lt_hi c
    push_cast at h1
    show A.lo c ≤ max (A.lo c) (C.lo c - 2 * ε) ∧ max (A.lo c) (C.lo c - 2 * ε) < A.hi c
    exact ⟨by omega, by omega⟩
  · have h1 := h c
    have h2 := C.lo_lt_hi c
    push_cast at h1
    show C.lo c ≤ max (A.lo c) (C.lo c - 2 * ε) + ε + ε ∧
      max (A.lo c) (C.lo c - 2 * ε) + ε + ε < C.hi c
    exact ⟨by omega, by omega⟩

/-- A point of `A ∩ C(2ε)` gives the coordinate condition `boxMeet`. -/
theorem boxMeet_of_mem {ε : ℕ} {A C : Box n} {p : Fin n → ℤ} (hp : p ∈ A.toSet)
    (hpp : (cubeShift n ε).toFun ((cubeShift n ε).toFun p) ∈ C.toSet) :
    boxMeet (2 * ε) A C := by
  intro c
  have a3 := hp c
  have a4 : C.lo c ≤ p c + ε + ε ∧ p c + ε + ε < C.hi c := hpp c
  push_cast
  exact ⟨by omega, by omega⟩

variable {K : Type} [Field K] {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
  [DecidableEq κ]

/-- Coordinate-level interleavings of two rectangle barcodes: a pair of matrices supported on
`homBox` whose composites agree with the identity wherever the corresponding composite morphism
`k[R i] → k[R i'](2ε)` can be nonzero (Bjerkevik, Section 4.1). -/
def BoxMatInterleaved (K : Type) [Field K] {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (ε : ℕ) (R : ι → Box n) (S : κ → Box n) : Prop :=
  ∃ (c : Matrix κ ι K) (d : Matrix ι κ K),
    (∀ j i, c j i ≠ 0 → homBox ε (R i) (S j)) ∧ (∀ i j, d i j ≠ 0 → homBox ε (S j) (R i)) ∧
    (∀ i i', boxMeet (2 * ε) (R i) (R i') → ∑ j, d i' j * c j i = if i = i' then 1 else 0) ∧
    (∀ j j', boxMeet (2 * ε) (S j) (S j') → ∑ i, c j' i * d i j = if j = j' then 1 else 0)

/-- **Interleavings of rectangle-decomposable modules are coordinate-level matrix
interleavings.** -/
theorem boxSum_isInterleaved_iff (ε : ℕ) (R : ι → Box n) (S : κ → Box n) :
    IsInterleaved (cubeShift n ε) (boxSum K R) (boxSum K S) ↔ BoxMatInterleaved K ε R S := by
  classical
  unfold boxSum
  rw [isInterleaved_iff_matInterleaved _ _ _ _ _ (fun i j => meetDirected_box ε (R i) (S j))
    (fun j i => meetDirected_box ε (S j) (R i))]
  constructor
  · rintro ⟨c, d, hc, hd, hgf, hfg⟩
    have hc' : ∀ j i, c j i ≠ 0 → homBox ε (R i) (S j) :=
      fun j i h => (homOK_box_iff ε _ _).1 (hc j i h)
    have hd' : ∀ i j, d i j ≠ 0 → homBox ε (S j) (R i) :=
      fun i j h => (homOK_box_iff ε _ _).1 (hd i j h)
    refine ⟨c, d, hc', hd', ?_, ?_⟩
    · intro i i' hm
      obtain ⟨p, hp, hpp⟩ := exists_mem_of_boxMeet hm
      rw [← hgf p i i' hp hpp]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hprod : d i' j * c j i = 0
      · simp [hprod]
      · have hmid := mem_mid_of_homBox (hc' j i (right_ne_zero_of_mul hprod))
          (hd' i' j (left_ne_zero_of_mul hprod)) hp hpp
        simp only [hmid, ↓reduceIte]
    · intro j j' hm
      obtain ⟨p, hp, hpp⟩ := exists_mem_of_boxMeet hm
      rw [← hfg p j j' hp hpp]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hprod : c j' i * d i j = 0
      · simp [hprod]
      · have hmid := mem_mid_of_homBox (hd' i j (right_ne_zero_of_mul hprod))
          (hc' j' i (left_ne_zero_of_mul hprod)) hp hpp
        simp only [hmid, ↓reduceIte]
  · rintro ⟨c, d, hc, hd, hgf, hfg⟩
    refine ⟨c, d, fun j i h => (homOK_box_iff ε _ _).2 (hc j i h),
      fun i j h => (homOK_box_iff ε _ _).2 (hd i j h), ?_, ?_⟩
    · intro p i i' hp hpp
      rw [← hgf i i' (boxMeet_of_mem hp hpp)]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hprod : d i' j * c j i = 0
      · simp [hprod]
      · have hmid := mem_mid_of_homBox (hc j i (right_ne_zero_of_mul hprod))
          (hd i' j (left_ne_zero_of_mul hprod)) hp hpp
        simp only [hmid, ↓reduceIte]
    · intro p j j' hp hpp
      rw [← hfg j j' (boxMeet_of_mem hp hpp)]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hprod : c j' i * d i j = 0
      · simp [hprod]
      · have hmid := mem_mid_of_homBox (hd i j (right_ne_zero_of_mul hprod))
          (hc j' i (left_ne_zero_of_mul hprod)) hp hpp
        simp only [hmid, ↓reduceIte]

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
/-- Summing a pointwise bound with one distinguished coordinate. -/
theorem sum_le_of_pointwise (f g : Fin n → ℤ) (c₀ : Fin n) (a b : ℤ)
    (h : ∀ c, f c ≤ g c + a - if c = c₀ then b else 0) : ∑ c, f c ≤ ∑ c, g c + n * a - b := by
  calc ∑ c, f c ≤ ∑ c, (g c + a - if c = c₀ then b else 0) := Finset.sum_le_sum fun c _ => h c
    _ = ∑ c, g c + n * a - b := by
      simp [Finset.sum_sub_distrib, Finset.sum_add_distrib]

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
/-- If `k[R] → k[S](ε)` is nonzero but the corners of `R` and `S` are not within
`δ = (2n - 1) ε`, then `S` has strictly smaller weight than `R` (the computation in the proof of
Bjerkevik's Lemma 4.6). -/
theorem boxAlpha_lt_of_homBox {ε δ : ℕ} (hδ : δ + ε = 2 * n * ε) {R S : Box n}
    (h : homBox ε R S) (hnc : ¬ boxClose δ R S) : boxAlpha S < boxAlpha R := by
  obtain ⟨c₀, hc₀⟩ := not_forall.1 hnc
  have hn : 1 ≤ n := c₀.pos
  have hεδ : ε ≤ δ := by
    have h1 : 2 * 1 * ε ≤ 2 * n * ε := Nat.mul_le_mul_right ε (Nat.mul_le_mul_left 2 hn)
    omega
  have hterm : ∀ c, S.lo c + S.hi c ≤
      R.lo c + R.hi c + 2 * (ε : ℤ) - if c = c₀ then (δ : ℤ) + ε + 1 else 0 := by
    intro c
    have h1 := h c
    split_ifs with hcc
    · rw [hcc]
      rw [hcc] at h1
      omega
    · omega
  have hsum := sum_le_of_pointwise (fun c => S.lo c + S.hi c) (fun c => R.lo c + R.hi c) c₀
    (2 * (ε : ℤ)) ((δ : ℤ) + ε + 1) hterm
  have hδ' : (δ : ℤ) + ε = 2 * n * ε := by exact_mod_cast hδ
  have hring : (n : ℤ) * (2 * (ε : ℤ)) = 2 * n * ε := by ring
  unfold boxAlpha
  linarith

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
/-- **Bjerkevik, Lemma 4.6.**  If `k[A] → k[B](ε) → k[C](ε)` are nonzero morphisms of rectangle
modules and `α(A) ≤ α(C)`, then `B` is `(2n - 1) ε`-linked to `A` or to `C`. -/
theorem boxLinked_or_of_homBox {ε δ : ℕ} (hδ : δ + ε = 2 * n * ε) {A B C : Box n}
    (hw : boxAlpha A ≤ boxAlpha C) (h1 : homBox ε A B) (h2 : homBox ε B C) :
    boxLinked δ A B ∨ boxLinked δ C B := by
  by_contra hcon
  obtain ⟨hcon1, hcon2⟩ := not_or.1 hcon
  have hAB : ¬ boxClose δ A B := fun h => hcon1 (boxLinked_of_boxClose h)
  have hBC : ¬ boxClose δ B C := fun h => hcon2 (boxLinked_of_boxClose (boxClose_symm h))
  have hlt1 := boxAlpha_lt_of_homBox hδ h1 hAB
  have hlt2 := boxAlpha_lt_of_homBox hδ h2 hBC
  omega

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
/-- **Bjerkevik, Lemma 4.7.**  If `A` and `C` are `(4n - 2) ε`-significant rectangles with
`α(A) ≤ α(C)` and `k[A] → k[B](ε) → k[C](ε)` are nonzero, then the composite is nonzero, i.e.
`A ∩ C(2ε) ≠ ∅`. -/
theorem boxMeet_of_homBox {ε δ : ℕ} (hδ : δ + ε = 2 * n * ε) {A B C : Box n}
    (hA : boxSig (2 * δ) A) (hC : boxSig (2 * δ) C) (hw : boxAlpha A ≤ boxAlpha C)
    (h1 : homBox ε A B) (h2 : homBox ε B C) : boxMeet (2 * ε) A C := by
  have hsecond : ∀ c, C.lo c < A.hi c + ((2 * ε : ℕ) : ℤ) := by
    intro c
    have a1 := h1 c
    have a2 := h2 c
    have a3 := A.lo_lt_hi c
    push_cast
    omega
  by_contra hcon
  obtain ⟨m, hm⟩ := not_forall.1 hcon
  have hm' : C.hi m ≤ A.lo m + 2 * (ε : ℤ) := by
    rcases not_and_or.1 hm with h | h
    · push_cast at h
      omega
    · exact absurd (hsecond m) h
  have hn : 1 ≤ n := m.pos
  have hterm : ∀ c, C.lo c + C.hi c ≤
      A.lo c + A.hi c + 4 * (ε : ℤ) - if c = m then 4 * (δ : ℤ) + 2 else 0 := by
    intro c
    have a1 := h1 c
    have a2 := h2 c
    split_ifs with hcm
    · have s1 := hA m
      have s2 := hC m
      push_cast at s1 s2
      rw [hcm]
      omega
    · omega
  have hsum := sum_le_of_pointwise (fun c => C.lo c + C.hi c) (fun c => A.lo c + A.hi c) m
    (4 * (ε : ℤ)) (4 * (δ : ℤ) + 2) hterm
  have hδ' : (δ : ℤ) + ε = 2 * n * ε := by exact_mod_cast hδ
  have hnε : (ε : ℤ) ≤ n * ε := by
    have h1n : (1 : ℤ) ≤ n := by exact_mod_cast hn
    nlinarith [Int.natCast_nonneg ε]
  have hring : (n : ℤ) * (4 * (ε : ℤ)) = 4 * (n * ε) := by ring
  unfold boxAlpha at hw
  linarith

/-- A `δ`-matching between two rectangle barcodes: matched rectangles are `δ`-linked and
unmatched rectangles are `2δ`-trivial. -/
def IsBoxMatching {ι κ : Type} (δ : ℕ) (R : ι → Box n) (S : κ → Box n) (m : ι → Option κ) :
    Prop :=
  IsMatching (fun i j => boxLinked δ (R i) (S j)) (fun i => ¬ boxSig (2 * δ) (R i))
    (fun j => ¬ boxSig (2 * δ) (S j)) m

/-- **Bjerkevik, Theorem 4.2 (matrix form).**  A coordinate-level `ε`-interleaving of two
rectangle barcodes in `ℤⁿ` induces a `(2n - 1) ε`-matching. -/
theorem exists_boxMatching_of_boxMatInterleaved (hn : 1 ≤ n) (ε : ℕ) (R : ι → Box n)
    (S : κ → Box n) (h : BoxMatInterleaved K ε R S) :
    ∃ m, IsBoxMatching ((2 * n - 1) * ε) R S m := by
  obtain ⟨c, d, hc, hd, hgf, hfg⟩ := h
  have hδ : (2 * n - 1) * ε + ε = 2 * n * ε := by
    have h1 : 2 * n - 1 + 1 = 2 * n := by omega
    calc (2 * n - 1) * ε + ε = (2 * n - 1 + 1) * ε := by ring
      _ = 2 * n * ε := by rw [h1]
  have hεδ : ε ≤ (2 * n - 1) * ε := by
    have h1 : 1 * ε ≤ (2 * n - 1) * ε := Nat.mul_le_mul_right ε (by omega)
    omega
  exact bjerkevik_matching (homBox ε) (boxMeet (2 * ε)) (boxLinked ((2 * n - 1) * ε))
    (boxSig (2 * ((2 * n - 1) * ε))) boxAlpha
    (fun A hA c => by
      have h1 := hA c
      have h2 := A.lo_lt_hi c
      push_cast at h1 ⊢
      have h3 : (ε : ℤ) ≤ ((2 * n - 1) * ε : ℕ) := by exact_mod_cast hεδ
      push_cast at h3
      exact ⟨by omega, by omega⟩)
    (fun A B C hA hC hw h1 h2 => boxMeet_of_homBox hδ hA hC hw h1 h2)
    (fun A B C hw h1 h2 => boxLinked_or_of_homBox hδ hw h1 h2)
    (fun A B h => boxLinked_symm h) R S c d hc hd hgf hfg

/-- **Bjerkevik, Theorem 4.2** (integer-grid form): if two rectangle-decomposable modules over
`ℤⁿ` (`n ≥ 1`) are `ε`-interleaved, then their barcodes have a `(2n - 1) ε`-matching.  Hence
`d_B ≤ (2n - 1) d_I`. -/
theorem rectangle_stability (hn : 1 ≤ n) (ε : ℕ) (R : ι → Box n) (S : κ → Box n)
    (h : IsInterleaved (cubeShift n ε) (boxSum K R) (boxSum K S)) :
    ∃ m, IsBoxMatching ((2 * n - 1) * ε) R S m :=
  exists_boxMatching_of_boxMatInterleaved hn ε R S ((boxSum_isInterleaved_iff ε R S).1 h)

/-- **Converse stability** (`d_I ≤ d_B`): a `δ`-matching of rectangle barcodes induces a
`δ`-interleaving of the rectangle-decomposable modules. -/
theorem isInterleaved_of_boxMatching (δ : ℕ) (R : ι → Box n) (S : κ → Box n)
    (m : ι → Option κ) (hm : IsBoxMatching δ R S m) :
    IsInterleaved (cubeShift n δ) (boxSum K R) (boxSum K S) :=
  (boxSum_isInterleaved_iff δ R S).2
    (exists_coord_interleaving_of_matching (fun i j => homBox δ (R i) (S j))
      (fun j i => homBox δ (S j) (R i)) (fun i i' => boxMeet (2 * δ) (R i) (R i'))
      (fun j j' => boxMeet (2 * δ) (S j) (S j')) (fun i => boxSig (2 * δ) (R i))
      (fun j => boxSig (2 * δ) (S j)) (fun _ h c => (h c).1) (fun _ h c => (h c).1) m hm)

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
/-- **Linkedness is interleaving of the two rectangle modules**: `R` and `S` are `δ`-linked exactly
when the interval modules `k[R]` and `k[S]` are `δ`-interleaved.  Thus `IsBoxMatching` is the
usual notion of a `δ`-matching of barcodes. -/
theorem boxLinked_iff_isInterleaved (K : Type) [Field K] (δ : ℕ) (R S : Box n) :
    boxLinked δ R S ↔
      IsInterleaved (cubeShift n δ) (boxSum K fun _ : Unit => R) (boxSum K fun _ : Unit => S) := by
  rw [boxSum_isInterleaved_iff]
  constructor
  · rintro (h | h)
    · exact ⟨fun _ _ => 1, fun _ _ => 1, fun _ _ _ => h.1, fun _ _ _ => h.2, fun _ _ _ => by simp,
        fun _ _ _ => by simp⟩
    · exact ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ h0 => absurd rfl h0, fun _ _ h0 => absurd rfl h0,
        fun _ _ hm => absurd (fun c => (hm c).1) h.1, fun _ _ hm => absurd (fun c => (hm c).1) h.2⟩
  · rintro ⟨c, d, hc, hd, hgf, hfg⟩
    by_cases hR : boxSig (2 * δ) R
    · have hm : boxMeet (2 * δ) R R := fun k => ⟨hR k, by have h1 := R.lo_lt_hi k; omega⟩
      have h1 := hgf () () hm
      simp only [Finset.univ_unique, Finset.sum_singleton, ↓reduceIte] at h1
      exact Or.inl ⟨hc _ _ (right_ne_zero_of_mul_eq_one h1), hd _ _ (left_ne_zero_of_mul_eq_one h1)⟩
    · by_cases hS : boxSig (2 * δ) S
      · have hm : boxMeet (2 * δ) S S := fun k => ⟨hS k, by have h1 := S.lo_lt_hi k; omega⟩
        have h1 := hfg () () hm
        simp only [Finset.univ_unique, Finset.sum_singleton, ↓reduceIte] at h1
        exact Or.inl ⟨hc _ _ (left_ne_zero_of_mul_eq_one h1),
          hd _ _ (right_ne_zero_of_mul_eq_one h1)⟩
      · exact Or.inr ⟨hR, hS⟩

/-- The (integer-grid) interleaving distance of two rectangle-decomposable modules equals `d`. -/
def IsBoxInterleavingDistance (K : Type) [Field K] {ι κ : Type} (R : ι → Box n) (S : κ → Box n)
    (d : ℕ) : Prop :=
  IsLeast {ε : ℕ | IsInterleaved (cubeShift n ε) (boxSum K R) (boxSum K S)} d

/-- The (integer-grid) bottleneck distance of two rectangle barcodes equals `d`. -/
def IsBoxBottleneckDistance {ι κ : Type} (R : ι → Box n) (S : κ → Box n) (d : ℕ) : Prop :=
  IsLeast {δ : ℕ | ∃ m, IsBoxMatching δ R S m} d

/-- **`d_B ≤ (2n - 1) d_I`** for rectangle-decomposable modules over `ℤⁿ` (Bjerkevik,
Theorem 4.2). -/
theorem bottleneck_le_mul_interleaving (hn : 1 ≤ n) (R : ι → Box n) (S : κ → Box n) {dI dB : ℕ}
    (hI : IsBoxInterleavingDistance K R S dI) (hB : IsBoxBottleneckDistance R S dB) :
    dB ≤ (2 * n - 1) * dI :=
  hB.2 (rectangle_stability hn dI R S hI.1)

/-- **`d_I ≤ d_B`** for rectangle-decomposable modules. -/
theorem interleaving_le_bottleneck (R : ι → Box n) (S : κ → Box n) {dI dB : ℕ}
    (hI : IsBoxInterleavingDistance K R S dI) (hB : IsBoxBottleneckDistance R S dB) : dI ≤ dB := by
  obtain ⟨m, hm⟩ := hB.1
  exact hI.2 (isInterleaved_of_boxMatching dB R S m hm)

/-- An integer-valued coordinate-level interleaving (as produced by kernel evaluation) yields a
coordinate-level interleaving over every field. -/
theorem boxMatInterleaved_of_int (K : Type) [Field K] (ε : ℕ) (R : ι → Box n) (S : κ → Box n)
    (F : ι → κ → ℤ) (G : κ → ι → ℤ) (hF : ∀ i j, F i j ≠ 0 → homBox ε (R i) (S j))
    (hG : ∀ j i, G j i ≠ 0 → homBox ε (S j) (R i))
    (hgf : ∀ i i', boxMeet (2 * ε) (R i) (R i') →
      ∑ j, G j i' * F i j = if i = i' then 1 else 0)
    (hfg : ∀ j j', boxMeet (2 * ε) (S j) (S j') →
      ∑ i, F i j' * G j i = if j = j' then 1 else 0) : BoxMatInterleaved K ε R S := by
  refine ⟨fun j i => (F i j : K), fun i j => (G j i : K), ?_, ?_, ?_, ?_⟩
  · intro j i h
    exact hF i j (fun h0 => h (by simp [h0]))
  · intro i j h
    exact hG j i (fun h0 => h (by simp [h0]))
  · intro i i' hm
    have h := congrArg (Int.cast : ℤ → K) (hgf i i' hm)
    push_cast at h
    exact h
  · intro j j' hm
    have h := congrArg (Int.cast : ℤ → K) (hfg j j' hm)
    push_cast at h
    exact h

end Boxes

/-! ## Section 3. Bjerkevik's Example 5.2: `d_B = 3 d_I` in two parameters -/

section Example52

/-- Endpoint conventions for a real rectangle `(a, b) × (c, d)` with integer corners, realized on
the half-integer grid (doubled coordinates). -/
inductive EndpointMode
  -- Open rectangles `(a, b) × (c, d)`.
  | oo
  -- Half-open rectangles `[a, b) × [c, d)`.
  | co
  -- Closed rectangles `[a, b] × [c, d]`.
  | cc
  deriving DecidableEq

/-- Doubled-grid lower endpoint of an interval with real lower endpoint `a`. -/
def modeLo : EndpointMode → ℤ → ℤ
  | .oo, a => 2 * a + 1
  | .co, a => 2 * a
  | .cc, a => 2 * a

/-- Doubled-grid (exclusive) upper endpoint of an interval with real upper endpoint `b`. -/
def modeHi : EndpointMode → ℤ → ℤ
  | .oo, b => 2 * b
  | .co, b => 2 * b
  | .cc, b => 2 * b + 1

/-- Nonempty real intervals stay nonempty on the doubled grid. -/
theorem modeLo_lt_modeHi (mode : EndpointMode) {a b : ℤ} (h : a < b) :
    modeLo mode a < modeHi mode b := by
  cases mode <;> simp only [modeLo, modeHi] <;> omega

/-- The rectangle with real corners `(a, c)` and `(b, d)` in the given endpoint convention, on the
half-integer grid. -/
def gridRect (mode : EndpointMode) (a b c d : ℤ) (hab : a < b) (hcd : c < d) : Box 2 where
  lo := ![modeLo mode a, modeLo mode c]
  hi := ![modeHi mode b, modeHi mode d]
  lo_lt_hi := Fin.forall_fin_two.2 ⟨modeLo_lt_modeHi mode hab, modeLo_lt_modeHi mode hcd⟩

/-- The barcode `I₁ = (0,10) × (1,11)`, `I₂ = (0,12) × (-1,11)`, `I₃ = (2,10) × (1,9)` of the
module `M` of Bjerkevik's Example 5.2. -/
def ex52I (mode : EndpointMode) : Fin 3 → Box 2 :=
  ![gridRect mode 0 10 1 11 (by decide) (by decide),
    gridRect mode 0 12 (-1) 11 (by decide) (by decide),
    gridRect mode 2 10 1 9 (by decide) (by decide)]

/-- The barcode `J₁ = (1,11) × (0,10)`, `J₂ = (1,9) × (0,12)`, `J₃ = (-1,11) × (2,10)` of the
module `N` of Bjerkevik's Example 5.2. -/
def ex52J (mode : EndpointMode) : Fin 3 → Box 2 :=
  ![gridRect mode 1 11 0 10 (by decide) (by decide),
    gridRect mode 1 9 0 12 (by decide) (by decide),
    gridRect mode (-1) 11 2 10 (by decide) (by decide)]

/-- The interleaving morphism `f : M → N(1)` of Example 5.2: entry `(i, j)` is the scalar of
`k[Iᵢ] → k[Jⱼ](1)`. -/
def ex52F : Fin 3 → Fin 3 → ℤ :=
  ![![1, 1, 1], ![1, 1, 0], ![1, 0, 1]]

/-- The interleaving morphism `g : N → M(1)` of Example 5.2: entry `(j, i)` is the scalar of
`k[Jⱼ] → k[Iᵢ](1)`. -/
def ex52G : Fin 3 → Fin 3 → ℤ :=
  ![![-1, 1, 1], ![1, 0, -1], ![1, -1, 0]]

/-- Kernel-checked: the matrices of Example 5.2 form a coordinate-level interleaving at real
shift `1` (grid shift `2`) in all three endpoint conventions. -/
theorem ex52_decide_interleaving (mode : EndpointMode) :
    (∀ i j, ex52F i j ≠ 0 → homBox 2 (ex52I mode i) (ex52J mode j)) ∧
      (∀ j i, ex52G j i ≠ 0 → homBox 2 (ex52J mode j) (ex52I mode i)) ∧
      (∀ i i', boxMeet (2 * 2) (ex52I mode i) (ex52I mode i') →
        ∑ j, ex52G j i' * ex52F i j = if i = i' then 1 else 0) ∧
      ∀ j j', boxMeet (2 * 2) (ex52J mode j) (ex52J mode j') →
        ∑ i, ex52F i j' * ex52G j i = if j = j' then 1 else 0 := by
  cases mode <;> decide

/-- The two modules of Example 5.2 are interleaved at real shift `1`, over every field and in all
three endpoint conventions. -/
theorem ex52_isInterleaved (K : Type) [Field K] (mode : EndpointMode) :
    IsInterleaved (cubeShift 2 2) (boxSum K (ex52I mode)) (boxSum K (ex52J mode)) := by
  obtain ⟨h1, h2, h3, h4⟩ := ex52_decide_interleaving mode
  exact (boxSum_isInterleaved_iff 2 _ _).2
    (boxMatInterleaved_of_int K 2 _ _ ex52F ex52G h1 h2 h3 h4)

/-- Kernel-checked: for every grid `δ ≤ 5` (real `δ < 3`), `I₂` and `I₃` are `2δ`-significant and
none of `I₂`, `I₃` is `δ`-linked to `J₂` or `J₃`. -/
theorem ex52_decide_obstruction (mode : EndpointMode) (δ : Fin 6) :
    (boxSig (2 * δ) (ex52I mode 1) ∧ boxSig (2 * δ) (ex52I mode 2)) ∧
      ∀ i j : Fin 3, (i = 1 ∨ i = 2) → (j = 1 ∨ j = 2) →
        ¬ boxLinked δ (ex52I mode i) (ex52J mode j) := by
  revert δ
  cases mode <;> decide

/-- **No matching below real distance `3`**: the barcodes of Example 5.2 have no `δ`-matching for
grid `δ ≤ 5`, because `I₂` and `I₃` would both have to be matched with `J₁`. -/
theorem ex52_no_matching (mode : EndpointMode) (δ : ℕ) (hδ : δ ≤ 5) :
    ¬ ∃ m, IsBoxMatching δ (ex52I mode) (ex52J mode) m := by
  rintro ⟨m, hinj, hlink, hL, _⟩
  obtain ⟨⟨hs1, hs2⟩, hnl⟩ := ex52_decide_obstruction mode ⟨δ, by omega⟩
  have hj : ∀ j : Fin 3, j ≠ 0 → j = 1 ∨ j = 2 := by decide
  have h1 : m 1 = some 0 := by
    cases hm1 : m 1 with
    | none => exact absurd hs1 (hL 1 hm1)
    | some j =>
      have hl := hlink 1 j hm1
      have hj0 : j = 0 := by
        by_contra hne
        exact hnl 1 j (Or.inl rfl) (hj j hne) hl
      rw [hj0]
  have h2 : m 2 = some 0 := by
    cases hm2 : m 2 with
    | none => exact absurd hs2 (hL 2 hm2)
    | some j =>
      have hl := hlink 2 j hm2
      have hj0 : j = 0 := by
        by_contra hne
        exact hnl 2 j (Or.inr rfl) (hj j hne) hl
      rw [hj0]
  exact absurd (hinj 1 2 0 h1 h2) (by decide)

/-- Kernel-checked: at grid `δ = 6` (real `δ = 3`) each `Iᵢ` is linked to `Jᵢ`. -/
theorem ex52_decide_matching (mode : EndpointMode) :
    ∀ i : Fin 3, boxLinked 6 (ex52I mode i) (ex52J mode i) := by
  cases mode <;> decide

/-- The identity is a matching of the barcodes of Example 5.2 at real distance `3`. -/
theorem ex52_matching (mode : EndpointMode) :
    IsBoxMatching 6 (ex52I mode) (ex52J mode) (fun i => some i) := by
  refine ⟨fun i i' j h1 h2 => (Option.some.inj h1).trans (Option.some.inj h2).symm,
    fun i j h => ?_, fun i h => by simp at h, fun j h => absurd rfl (h j)⟩
  rw [← Option.some.inj h]
  exact ex52_decide_matching mode i

/-- **Bjerkevik's Example 5.2 (sharpness of `2n - 1` for `n = 2`).**  In each endpoint convention
and over every field, the two rectangle-decomposable modules have interleaving distance exactly
`2` grid units (real distance `1`) and bottleneck distance exactly `6` grid units (real distance
`3`).  Thus `d_B = 3 d_I = (2 · 2 - 1) d_I`. -/
theorem bjerkevik_example_sharp (K : Type) [Field K] (mode : EndpointMode) :
    IsBoxInterleavingDistance K (ex52I mode) (ex52J mode) 2 ∧
      IsBoxBottleneckDistance (ex52I mode) (ex52J mode) 6 ∧ 6 = (2 * 2 - 1) * 2 := by
  refine ⟨⟨ex52_isInterleaved K mode, ?_⟩, ⟨⟨_, ex52_matching mode⟩, ?_⟩, rfl⟩
  · intro ε hε
    by_contra hlt
    obtain ⟨m, hm⟩ := rectangle_stability (K := K) (n := 2) (by omega) ε _ _ hε
    exact ex52_no_matching mode ((2 * 2 - 1) * ε) (by omega) ⟨m, hm⟩
  · intro δ hδ
    by_contra hlt
    exact ex52_no_matching mode δ (by omega) hδ

end Example52

/-! ## Section 4. Triangle (open block) decomposable modules: `d_B = d_I` -/

section Triangles

/-- A bounded triangle `{(x, y) | x < a, y < b, 0 ≤ x + y}` of the integer grid, the image of an
open block `(a, b)_BL` under the flip of the first axis (Bjerkevik, Definition 4.10). -/
structure Tri where
  -- Exclusive bound of the first coordinate.
  a : ℤ
  -- Exclusive bound of the second coordinate.
  b : ℤ
  -- Triangles are nonempty.
  two_le : 2 ≤ a + b

/-- The set of grid points of a triangle. -/
def Tri.toSet (T : Tri) : Set (ℤ × ℤ) :=
  {p | p.1 < T.a ∧ p.2 < T.b ∧ 0 ≤ p.1 + p.2}

/-- Triangles are order-convex. -/
theorem Tri.ordConnected (T : Tri) : T.toSet.OrdConnected := by
  refine ⟨fun p hp r hr q hq => ?_⟩
  have h1 : p.1 ≤ q.1 := hq.1.1
  have h2 : p.2 ≤ q.2 := hq.1.2
  have h3 : q.1 ≤ r.1 := hq.2.1
  have h4 : q.2 ≤ r.2 := hq.2.2
  have h5 : p.1 < T.a ∧ p.2 < T.b ∧ 0 ≤ p.1 + p.2 := hp
  have h6 : r.1 < T.a ∧ r.2 < T.b ∧ 0 ≤ r.1 + r.2 := hr
  show q.1 < T.a ∧ q.2 < T.b ∧ 0 ≤ q.1 + q.2
  exact ⟨by omega, by omega, by omega⟩

/-- Coordinate condition for a nonzero morphism `k[R] → k[S](ε)` of triangle modules. -/
def homTri (ε : ℕ) (R S : Tri) : Prop :=
  S.a ≤ R.a + ε ∧ S.b ≤ R.b + ε ∧ 2 * (ε : ℤ) + 2 ≤ S.a + S.b

instance (ε : ℕ) (R S : Tri) : Decidable (homTri ε R S) := by
  unfold homTri
  infer_instance

/-- Coordinate condition for `R ∩ T(e) ≠ ∅`. -/
def triMeet (e : ℕ) (R T : Tri) : Prop :=
  2 ≤ min R.a (T.a - e) + min R.b (T.b - e)

/-- A triangle is `e`-significant. -/
def triSig (e : ℕ) (T : Tri) : Prop :=
  2 * (e : ℤ) + 2 ≤ T.a + T.b

instance (e : ℕ) (T : Tri) : Decidable (triSig e T) := by
  unfold triSig
  infer_instance

/-- Two triangles are `δ`-linked: nonzero morphisms in both directions at shift `δ`, or both
`2δ`-trivial. -/
def triLinked (δ : ℕ) (R S : Tri) : Prop :=
  (homTri δ R S ∧ homTri δ S R) ∨ (¬ triSig (2 * δ) R ∧ ¬ triSig (2 * δ) S)

instance (δ : ℕ) (R S : Tri) : Decidable (triLinked δ R S) := by
  unfold triLinked
  infer_instance

/-- **Set-level and coordinate-level hom conditions agree for triangles.** -/
theorem homOK_tri_iff (ε : ℕ) (R S : Tri) :
    HomOK (diagShift ε) R.toSet S.toSet ↔ homTri ε R S := by
  constructor
  · rintro ⟨⟨p₀, hp₀, hsp₀⟩, ha, _⟩
    have h1 : p₀.1 < R.a ∧ p₀.2 < R.b ∧ 0 ≤ p₀.1 + p₀.2 := hp₀
    have h2 : p₀.1 + ε < S.a ∧ p₀.2 + ε < S.b ∧ 0 ≤ p₀.1 + ε + (p₀.2 + ε) := hsp₀
    refine ⟨?_, ?_, by omega⟩
    · by_contra hlt
      have hq : ((R.a, p₀.2) : ℤ × ℤ) ∈ R.toSet :=
        ha (p := p₀) (q := (R.a, p₀.2)) (Prod.mk_le_mk.2 ⟨by omega, le_rfl⟩) hp₀ hsp₀
          (show R.a + (ε : ℤ) < S.a ∧ p₀.2 + (ε : ℤ) < S.b ∧ 0 ≤ R.a + (ε : ℤ) + (p₀.2 + ε) from
            ⟨by omega, by omega, by omega⟩)
      have h3 : R.a < R.a := hq.1
      omega
    · by_contra hlt
      have hq : ((p₀.1, R.b) : ℤ × ℤ) ∈ R.toSet :=
        ha (p := p₀) (q := (p₀.1, R.b)) (Prod.mk_le_mk.2 ⟨le_rfl, by omega⟩) hp₀ hsp₀
          (show p₀.1 + (ε : ℤ) < S.a ∧ R.b + (ε : ℤ) < S.b ∧ 0 ≤ p₀.1 + (ε : ℤ) + (R.b + ε) from
            ⟨by omega, by omega, by omega⟩)
      have h3 : R.b < R.b := hq.2.1
      omega
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨(S.a - ε - 1, S.b - ε - 1), ?_, ?_⟩, ?_, ?_⟩
    · show S.a - ε - 1 < R.a ∧ S.b - ε - 1 < R.b ∧ 0 ≤ S.a - ε - 1 + (S.b - ε - 1)
      exact ⟨by omega, by omega, by omega⟩
    · show S.a - ε - 1 + ε < S.a ∧ S.b - ε - 1 + ε < S.b ∧
        0 ≤ S.a - ε - 1 + ε + (S.b - ε - 1 + ε)
      exact ⟨by omega, by omega, by omega⟩
    · intro p q hpq hp _ hsq
      have a1 : p.1 ≤ q.1 := hpq.1
      have a2 : p.2 ≤ q.2 := hpq.2
      have a3 : p.1 < R.a ∧ p.2 < R.b ∧ 0 ≤ p.1 + p.2 := hp
      have a4 : q.1 + ε < S.a ∧ q.2 + ε < S.b ∧ 0 ≤ q.1 + ε + (q.2 + ε) := hsq
      show q.1 < R.a ∧ q.2 < R.b ∧ 0 ≤ q.1 + q.2
      exact ⟨by omega, by omega, by omega⟩
    · intro p q hpq hp _ hsq
      have a1 : p.1 ≤ q.1 := hpq.1
      have a2 : p.2 ≤ q.2 := hpq.2
      have a3 : p.1 < R.a ∧ p.2 < R.b ∧ 0 ≤ p.1 + p.2 := hp
      have a4 : q.1 + ε < S.a ∧ q.2 + ε < S.b ∧ 0 ≤ q.1 + ε + (q.2 + ε) := hsq
      show p.1 + ε < S.a ∧ p.2 + ε < S.b ∧ 0 ≤ p.1 + ε + (p.2 + ε)
      exact ⟨by omega, by omega, by omega⟩

/-- Intersections `R ∩ S(ε)` of triangles are upward directed. -/
theorem meetDirected_tri (ε : ℕ) (R S : Tri) :
    MeetDirected (diagShift ε) R.toSet S.toSet := by
  intro p q hp hsp hq hsq
  have a1 : p.1 < R.a ∧ p.2 < R.b ∧ 0 ≤ p.1 + p.2 := hp
  have a2 : q.1 < R.a ∧ q.2 < R.b ∧ 0 ≤ q.1 + q.2 := hq
  have a3 : p.1 + ε < S.a ∧ p.2 + ε < S.b ∧ 0 ≤ p.1 + ε + (p.2 + ε) := hsp
  have a4 : q.1 + ε < S.a ∧ q.2 + ε < S.b ∧ 0 ≤ q.1 + ε + (q.2 + ε) := hsq
  refine ⟨(max p.1 q.1, max p.2 q.2), Prod.mk_le_mk.2 ⟨le_max_left _ _, le_max_left _ _⟩,
    Prod.mk_le_mk.2 ⟨le_max_right _ _, le_max_right _ _⟩, ?_, ?_⟩
  · show max p.1 q.1 < R.a ∧ max p.2 q.2 < R.b ∧ 0 ≤ max p.1 q.1 + max p.2 q.2
    exact ⟨by omega, by omega, by omega⟩
  · show max p.1 q.1 + ε < S.a ∧ max p.2 q.2 + ε < S.b ∧
      0 ≤ max p.1 q.1 + ε + (max p.2 q.2 + ε)
    exact ⟨by omega, by omega, by omega⟩

/-- The triangle-decomposable module `⊕ᵢ k[R i]` over the grid `ℤ × ℤ`. -/
noncomputable def triSum (K : Type) [Field K] {ι : Type} (R : ι → Tri) : PersMod K (ℤ × ℤ) :=
  intervalSum K (fun i => (R i).toSet) fun i => (R i).ordConnected

/-- `triMeet` is exactly non-emptiness of `A ∩ C(2ε)`. -/
theorem triMeet_iff (ε : ℕ) (A C : Tri) :
    triMeet (2 * ε) A C ↔
      ∃ p, p ∈ A.toSet ∧ (diagShift ε).toFun ((diagShift ε).toFun p) ∈ C.toSet := by
  constructor
  · intro h
    have h' : 2 ≤ min A.a (C.a - 2 * ε) + min A.b (C.b - 2 * ε) := by
      have h0 := h
      unfold triMeet at h0
      push_cast at h0
      exact h0
    refine ⟨(min A.a (C.a - 2 * ε) - 1, min A.b (C.b - 2 * ε) - 1), ?_, ?_⟩
    · show min A.a (C.a - 2 * ε) - 1 < A.a ∧ min A.b (C.b - 2 * ε) - 1 < A.b ∧
        0 ≤ min A.a (C.a - 2 * ε) - 1 + (min A.b (C.b - 2 * ε) - 1)
      exact ⟨by omega, by omega, by omega⟩
    · show min A.a (C.a - 2 * ε) - 1 + ε + ε < C.a ∧ min A.b (C.b - 2 * ε) - 1 + ε + ε < C.b ∧
        0 ≤ min A.a (C.a - 2 * ε) - 1 + ε + ε + (min A.b (C.b - 2 * ε) - 1 + ε + ε)
      exact ⟨by omega, by omega, by omega⟩
  · rintro ⟨p, hp, hpp⟩
    have a1 : p.1 < A.a ∧ p.2 < A.b ∧ 0 ≤ p.1 + p.2 := hp
    have a2 : p.1 + ε + ε < C.a ∧ p.2 + ε + ε < C.b ∧ 0 ≤ p.1 + ε + ε + (p.2 + ε + ε) := hpp
    unfold triMeet
    push_cast
    omega

/-- If `k[A] → k[B](ε) → k[C](2ε)` are nonzero and `p ∈ A`, `p + 2ε ∈ C`, then `p + ε ∈ B`. -/
theorem mem_mid_of_homTri {ε : ℕ} {A B C : Tri} (_ : homTri ε A B) (h2 : homTri ε B C)
    {p : ℤ × ℤ} (hp : p ∈ A.toSet)
    (hpp : (diagShift ε).toFun ((diagShift ε).toFun p) ∈ C.toSet) :
    (diagShift ε).toFun p ∈ B.toSet := by
  have a1 : p.1 < A.a ∧ p.2 < A.b ∧ 0 ≤ p.1 + p.2 := hp
  have a2 : p.1 + ε + ε < C.a ∧ p.2 + ε + ε < C.b ∧ 0 ≤ p.1 + ε + ε + (p.2 + ε + ε) := hpp
  obtain ⟨b1, b2, _⟩ := h2
  show p.1 + ε < B.a ∧ p.2 + ε < B.b ∧ 0 ≤ p.1 + ε + (p.2 + ε)
  exact ⟨by omega, by omega, by omega⟩

variable {K : Type} [Field K] {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
  [DecidableEq κ]

/-- Coordinate-level interleavings of two triangle barcodes. -/
def TriMatInterleaved (K : Type) [Field K] {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (ε : ℕ) (R : ι → Tri) (S : κ → Tri) : Prop :=
  ∃ (c : Matrix κ ι K) (d : Matrix ι κ K),
    (∀ j i, c j i ≠ 0 → homTri ε (R i) (S j)) ∧ (∀ i j, d i j ≠ 0 → homTri ε (S j) (R i)) ∧
    (∀ i i', triMeet (2 * ε) (R i) (R i') → ∑ j, d i' j * c j i = if i = i' then 1 else 0) ∧
    (∀ j j', triMeet (2 * ε) (S j) (S j') → ∑ i, c j' i * d i j = if j = j' then 1 else 0)

/-- **Interleavings of triangle-decomposable modules are coordinate-level matrix
interleavings.** -/
theorem triSum_isInterleaved_iff (ε : ℕ) (R : ι → Tri) (S : κ → Tri) :
    IsInterleaved (diagShift ε) (triSum K R) (triSum K S) ↔ TriMatInterleaved K ε R S := by
  unfold triSum
  rw [isInterleaved_iff_matInterleaved _ _ _ _ _ (fun i j => meetDirected_tri ε (R i) (S j))
    (fun j i => meetDirected_tri ε (S j) (R i))]
  exact matInterleaved_iff_coord (diagShift ε) _ _ (fun i j => homTri ε (R i) (S j))
    (fun j i => homTri ε (S j) (R i)) (fun i i' => triMeet (2 * ε) (R i) (R i'))
    (fun j j' => triMeet (2 * ε) (S j) (S j')) (fun i j => homOK_tri_iff ε _ _)
    (fun j i => homOK_tri_iff ε _ _) (fun i i' => triMeet_iff ε _ _)
    (fun j j' => triMeet_iff ε _ _) (fun _ _ _ _ h1 h2 hp hpp => mem_mid_of_homTri h1 h2 hp hpp)
    (fun _ _ _ _ h1 h2 hp hpp => mem_mid_of_homTri h1 h2 hp hpp)

/-- A `δ`-matching between two triangle barcodes. -/
def IsTriMatching {ι κ : Type} (δ : ℕ) (R : ι → Tri) (S : κ → Tri) (m : ι → Option κ) : Prop :=
  IsMatching (fun i j => triLinked δ (R i) (S j)) (fun i => ¬ triSig (2 * δ) (R i))
    (fun j => ¬ triSig (2 * δ) (S j)) m

/-- **Bjerkevik, Theorem 4.11** (integer-grid form): `ε`-interleaved triangle-decomposable modules
have an `ε`-matching of their barcodes, with no loss in the constant.  The two geometric inputs
are the triangle analogues of Lemmas 4.12 and 4.13 with weight `α(T) = a + b`. -/
theorem triangle_stability (ε : ℕ) (R : ι → Tri) (S : κ → Tri)
    (h : IsInterleaved (diagShift ε) (triSum K R) (triSum K S)) : ∃ m, IsTriMatching ε R S m := by
  obtain ⟨c, d, hc, hd, hgf, hfg⟩ := (triSum_isInterleaved_iff ε R S).1 h
  refine bjerkevik_matching (homTri ε) (triMeet (2 * ε)) (triLinked ε) (triSig (2 * ε))
    (fun T => T.a + T.b) ?_ ?_ ?_ ?_ R S c d hc hd hgf hfg
  · intro A hA
    unfold triSig at hA
    unfold triMeet
    push_cast at hA ⊢
    omega
  · intro A B C _ hC _ h1 h2
    unfold triSig at hC
    unfold homTri at h1 h2
    unfold triMeet
    push_cast at hC ⊢
    omega
  · intro A B C hw h1 h2
    unfold triLinked homTri triSig
    unfold homTri at h1 h2
    push_cast
    omega
  · intro A B hl
    rcases hl with hl | hl
    · exact Or.inl ⟨hl.2, hl.1⟩
    · exact Or.inr ⟨hl.2, hl.1⟩

/-- **Converse stability for triangles** (`d_I ≤ d_B`). -/
theorem isInterleaved_of_triMatching (δ : ℕ) (R : ι → Tri) (S : κ → Tri) (m : ι → Option κ)
    (hm : IsTriMatching δ R S m) : IsInterleaved (diagShift δ) (triSum K R) (triSum K S) :=
  (triSum_isInterleaved_iff δ R S).2
    (exists_coord_interleaving_of_matching (fun i j => homTri δ (R i) (S j))
      (fun j i => homTri δ (S j) (R i)) (fun i i' => triMeet (2 * δ) (R i) (R i'))
      (fun j j' => triMeet (2 * δ) (S j) (S j')) (fun i => triSig (2 * δ) (R i))
      (fun j => triSig (2 * δ) (S j))
      (fun i h => by
        unfold triMeet at h
        unfold triSig
        push_cast at h ⊢
        omega)
      (fun j h => by
        unfold triMeet at h
        unfold triSig
        push_cast at h ⊢
        omega) m hm)

/-- **Isometry theorem for triangle (open block) decomposable modules**: `ε`-interleavings and
`ε`-matchings exist simultaneously, so `d_I = d_B`.  This is the sharp form of the stability
theorem for block-decomposable modules, improving the constant `5/2` of Botnan–Lesnick to `1`. -/
theorem triangle_isometry (ε : ℕ) (R : ι → Tri) (S : κ → Tri) :
    IsInterleaved (diagShift ε) (triSum K R) (triSum K S) ↔ ∃ m, IsTriMatching ε R S m :=
  ⟨triangle_stability ε R S, fun ⟨m, hm⟩ => isInterleaved_of_triMatching ε R S m hm⟩

/-- For triangle-decomposable modules the interleaving distance and the bottleneck distance
coincide. -/
theorem triangle_distance_eq (R : ι → Tri) (S : κ → Tri) (d : ℕ) :
    IsLeast {ε : ℕ | IsInterleaved (diagShift ε) (triSum K R) (triSum K S)} d ↔
      IsLeast {δ : ℕ | ∃ m, IsTriMatching δ R S m} d := by
  have hset : {ε : ℕ | IsInterleaved (diagShift ε) (triSum K R) (triSum K S)} =
      {δ : ℕ | ∃ m, IsTriMatching δ R S m} := by
    ext ε
    exact triangle_isometry ε R S
  rw [hset]

end Triangles

/-! ## Section 5. Unbounded `d_B / d_I` for general interval-decomposable modules -/

section Unbounded

/-- The non-convex polygonal interval `J₁` of Botnan–Lesnick, Example 9.1 (closed, on the integer
grid): two arms `[5, 9 + a] × [-a, 4]` and `[-a, 4] × [5, 9 + a]` joined near `(5, 5)`. -/
def blJ1 (a : ℕ) : Set (ℤ × ℤ) :=
  {p | (5 ≤ p.1 ∧ p.1 ≤ 9 + a ∧ -(a : ℤ) ≤ p.2 ∧ p.2 ≤ 4) ∨
    (5 ≤ p.1 ∧ p.1 ≤ 6 ∧ 4 ≤ p.2 ∧ p.2 ≤ 6) ∨ (4 ≤ p.1 ∧ p.1 ≤ 6 ∧ 5 ≤ p.2 ∧ p.2 ≤ 6) ∨
    (-(a : ℤ) ≤ p.1 ∧ p.1 ≤ 4 ∧ 5 ≤ p.2 ∧ p.2 ≤ 9 + a)}

/-- The square `J₂ = [6, 10 + a] × [1 - a, 5]` of Botnan–Lesnick, Example 9.1. -/
def blJ2 (a : ℕ) : Set (ℤ × ℤ) :=
  {p | 6 ≤ p.1 ∧ p.1 ≤ 10 + a ∧ 1 - (a : ℤ) ≤ p.2 ∧ p.2 ≤ 5}

/-- The square `J₃ = [1 - a, 5] × [6, 10 + a]` of Botnan–Lesnick, Example 9.1. -/
def blJ3 (a : ℕ) : Set (ℤ × ℤ) :=
  {p | 1 - (a : ℤ) ≤ p.1 ∧ p.1 ≤ 5 ∧ 6 ≤ p.2 ∧ p.2 ≤ 10 + a}

/-- The barcode `{J₂, J₃}` of the module `N` of Example 9.1. -/
def blN (a : ℕ) : Fin 2 → Set (ℤ × ℤ) :=
  fun j => if j = 0 then blJ2 a else blJ3 a

/-- `J₁` is order-convex. -/
theorem blJ1_ordConnected (a : ℕ) : (blJ1 a).OrdConnected := by
  refine ⟨fun p hp r hr q hq => ?_⟩
  have h1 : p.1 ≤ q.1 := hq.1.1
  have h2 : p.2 ≤ q.2 := hq.1.2
  have h3 : q.1 ≤ r.1 := hq.2.1
  have h4 : q.2 ≤ r.2 := hq.2.2
  simp only [blJ1, Set.mem_ofPred_eq] at hp hr ⊢
  omega

/-- `J₂` is order-convex. -/
theorem blJ2_ordConnected (a : ℕ) : (blJ2 a).OrdConnected := by
  refine ⟨fun p hp r hr q hq => ?_⟩
  have h1 : p.1 ≤ q.1 := hq.1.1
  have h2 : p.2 ≤ q.2 := hq.1.2
  have h3 : q.1 ≤ r.1 := hq.2.1
  have h4 : q.2 ≤ r.2 := hq.2.2
  simp only [blJ2, Set.mem_ofPred_eq] at hp hr ⊢
  omega

/-- `J₃` is order-convex. -/
theorem blJ3_ordConnected (a : ℕ) : (blJ3 a).OrdConnected := by
  refine ⟨fun p hp r hr q hq => ?_⟩
  have h1 : p.1 ≤ q.1 := hq.1.1
  have h2 : p.2 ≤ q.2 := hq.1.2
  have h3 : q.1 ≤ r.1 := hq.2.1
  have h4 : q.2 ≤ r.2 := hq.2.2
  simp only [blJ3, Set.mem_ofPred_eq] at hp hr ⊢
  omega

/-- Both intervals of the barcode of `N` are order-convex. -/
theorem blN_ordConnected (a : ℕ) (j : Fin 2) : (blN a j).OrdConnected := by
  unfold blN
  split_ifs
  · exact blJ2_ordConnected a
  · exact blJ3_ordConnected a

/-- There is a nonzero morphism `k[J₁] → k[J₂](1)`. -/
theorem bl_homOK_12 (a : ℕ) : HomOK (diagShift 1) (blJ1 a) (blJ2 a) := by
  refine ⟨⟨(5, 0), ?_, ?_⟩, ?_, ?_⟩
  · simp only [blJ1, Set.mem_ofPred_eq]
    omega
  · simp only [blJ2, Set.mem_ofPred_eq, diagShift_fst, diagShift_snd]
    omega
  · intro p q hpq hp hsp hsq
    have h1 : p.1 ≤ q.1 := hpq.1
    have h2 : p.2 ≤ q.2 := hpq.2
    simp only [blJ1, blJ2, Set.mem_ofPred_eq, diagShift_fst, diagShift_snd] at hp hsp hsq ⊢
    omega
  · intro p q hpq hp hq hsq
    have h1 : p.1 ≤ q.1 := hpq.1
    have h2 : p.2 ≤ q.2 := hpq.2
    simp only [blJ1, blJ2, Set.mem_ofPred_eq, diagShift_fst, diagShift_snd] at hp hq hsq ⊢
    omega

/-- There is a nonzero morphism `k[J₁] → k[J₃](1)`. -/
theorem bl_homOK_13 (a : ℕ) : HomOK (diagShift 1) (blJ1 a) (blJ3 a) := by
  refine ⟨⟨(0, 5), ?_, ?_⟩, ?_, ?_⟩
  · simp only [blJ1, Set.mem_ofPred_eq]
    omega
  · simp only [blJ3, Set.mem_ofPred_eq, diagShift_fst, diagShift_snd]
    omega
  · intro p q hpq hp hsp hsq
    have h1 : p.1 ≤ q.1 := hpq.1
    have h2 : p.2 ≤ q.2 := hpq.2
    simp only [blJ1, blJ3, Set.mem_ofPred_eq, diagShift_fst, diagShift_snd] at hp hsp hsq ⊢
    omega
  · intro p q hpq hp hq hsq
    have h1 : p.1 ≤ q.1 := hpq.1
    have h2 : p.2 ≤ q.2 := hpq.2
    simp only [blJ1, blJ3, Set.mem_ofPred_eq, diagShift_fst, diagShift_snd] at hp hq hsq ⊢
    omega

/-- There is a nonzero morphism `k[J₂] → k[J₁](1)`. -/
theorem bl_homOK_21 (a : ℕ) : HomOK (diagShift 1) (blJ2 a) (blJ1 a) := by
  refine ⟨⟨(6, 1), ?_, ?_⟩, ?_, ?_⟩
  · simp only [blJ2, Set.mem_ofPred_eq]
    omega
  · simp only [blJ1, Set.mem_ofPred_eq, diagShift_fst, diagShift_snd]
    omega
  · intro p q hpq hp hsp hsq
    have h1 : p.1 ≤ q.1 := hpq.1
    have h2 : p.2 ≤ q.2 := hpq.2
    simp only [blJ1, blJ2, Set.mem_ofPred_eq, diagShift_fst, diagShift_snd] at hp hsp hsq ⊢
    omega
  · intro p q hpq hp hq hsq
    have h1 : p.1 ≤ q.1 := hpq.1
    have h2 : p.2 ≤ q.2 := hpq.2
    simp only [blJ1, blJ2, Set.mem_ofPred_eq, diagShift_fst, diagShift_snd] at hp hq hsq ⊢
    omega

/-- There is a nonzero morphism `k[J₃] → k[J₁](1)`. -/
theorem bl_homOK_31 (a : ℕ) : HomOK (diagShift 1) (blJ3 a) (blJ1 a) := by
  refine ⟨⟨(1, 6), ?_, ?_⟩, ?_, ?_⟩
  · simp only [blJ3, Set.mem_ofPred_eq]
    omega
  · simp only [blJ1, Set.mem_ofPred_eq, diagShift_fst, diagShift_snd]
    omega
  · intro p q hpq hp hsp hsq
    have h1 : p.1 ≤ q.1 := hpq.1
    have h2 : p.2 ≤ q.2 := hpq.2
    simp only [blJ1, blJ3, Set.mem_ofPred_eq, diagShift_fst, diagShift_snd] at hp hsp hsq ⊢
    omega
  · intro p q hpq hp hq hsq
    have h1 : p.1 ≤ q.1 := hpq.1
    have h2 : p.2 ≤ q.2 := hpq.2
    simp only [blJ1, blJ3, Set.mem_ofPred_eq, diagShift_fst, diagShift_snd] at hp hq hsq ⊢
    omega

/-- **Botnan–Lesnick, Example 9.1 (interleaving).**  The interval module `k[J₁]` and the sum
`k[J₂] ⊕ k[J₃]` are `1`-interleaved, for every value of the size parameter `a`. -/
theorem bl_gridInterleaved_one (K : Type) [Field K] (a : ℕ) :
    GridInterleaved 1 (intervalSum K (fun _ : Unit => blJ1 a) fun _ => blJ1_ordConnected a)
      (intervalSum K (blN a) (blN_ordConnected a)) := by
  classical
  refine isInterleaved_of_matInterleaved (diagShift 1) _ _ _ _
    ⟨fun _ _ => 1, fun _ _ => 1, ?_, ?_, ?_, ?_⟩
  · intro j _ _
    fin_cases j
    · exact bl_homOK_12 a
    · exact bl_homOK_13 a
  · intro _ j _
    fin_cases j
    · exact bl_homOK_21 a
    · exact bl_homOK_31 a
  · intro p _ _ hp hpp
    have key : ((diagShift 1).toFun p ∈ blJ2 a ∧ (diagShift 1).toFun p ∉ blJ3 a) ∨
        ((diagShift 1).toFun p ∉ blJ2 a ∧ (diagShift 1).toFun p ∈ blJ3 a) := by
      simp only [blJ1, blJ2, blJ3, Set.mem_ofPred_eq, diagShift_fst, diagShift_snd] at hp hpp ⊢
      omega
    have h0 : blN a 0 = blJ2 a := rfl
    have h1 : blN a 1 = blJ3 a := rfl
    rw [Fin.sum_univ_two, h0, h1]
    rcases key with ⟨k1, k2⟩ | ⟨k1, k2⟩
    · simp [k1, k2]
    · simp [k1, k2]
  · intro p j j' hp hpp
    fin_cases j <;> fin_cases j'
    · have hp' : p ∈ blJ2 a := hp
      have hpp' : (diagShift 1).toFun ((diagShift 1).toFun p) ∈ blJ2 a := hpp
      have key : (diagShift 1).toFun p ∈ blJ1 a := by
        simp only [blJ1, blJ2, Set.mem_ofPred_eq, diagShift_fst, diagShift_snd] at hp' hpp' ⊢
        omega
      simp [key]
    · exfalso
      have hp' : p ∈ blJ2 a := hp
      have hpp' : (diagShift 1).toFun ((diagShift 1).toFun p) ∈ blJ3 a := hpp
      simp only [blJ2, blJ3, Set.mem_ofPred_eq, diagShift_fst, diagShift_snd] at hp' hpp'
      omega
    · exfalso
      have hp' : p ∈ blJ3 a := hp
      have hpp' : (diagShift 1).toFun ((diagShift 1).toFun p) ∈ blJ2 a := hpp
      simp only [blJ2, blJ3, Set.mem_ofPred_eq, diagShift_fst, diagShift_snd] at hp' hpp'
      omega
    · have hp' : p ∈ blJ3 a := hp
      have hpp' : (diagShift 1).toFun ((diagShift 1).toFun p) ∈ blJ3 a := hpp
      have key : (diagShift 1).toFun p ∈ blJ1 a := by
        simp only [blJ1, blJ3, Set.mem_ofPred_eq, diagShift_fst, diagShift_snd] at hp' hpp' ⊢
        omega
      simp [key]

/-- An interval of the grid `ℤ × ℤ` is `e`-significant: it contains some `p` together with
`p + (e, e)`. -/
def SetSig (e : ℕ) (X : Set (ℤ × ℤ)) : Prop :=
  ∃ p, p ∈ X ∧ (diagShift e).toFun p ∈ X

/-- A `δ`-matching between two barcodes of arbitrary intervals of the grid `ℤ × ℤ`: matched
intervals have `δ`-interleaved interval modules, unmatched intervals are `2δ`-trivial. -/
def IsIntervalMatching (K : Type) [Field K] {ι κ : Type} (δ : ℕ) (X : ι → Set (ℤ × ℤ))
    (Y : κ → Set (ℤ × ℤ)) (hX : ∀ i, (X i).OrdConnected) (hY : ∀ j, (Y j).OrdConnected)
    (m : ι → Option κ) : Prop :=
  IsMatching
    (fun i j => GridInterleaved δ (intervalSum K (fun _ : Unit => X i) fun _ => hX i)
      (intervalSum K (fun _ : Unit => Y j) fun _ => hY j))
    (fun i => ¬ SetSig (2 * δ) (X i)) (fun j => ¬ SetSig (2 * δ) (Y j)) m

/-- **Botnan–Lesnick, Example 9.1 (bottleneck lower bound).**  For `2δ ≤ a + 4` there is no
`δ`-matching between the barcodes `{J₁}` and `{J₂, J₃}`: one of the two squares stays unmatched
although it is `2δ`-significant. -/
theorem bl_no_matching (K : Type) [Field K] (a δ : ℕ) (hδ : 2 * δ ≤ a + 4) :
    ¬ ∃ m : Unit → Option (Fin 2), IsIntervalMatching K δ (fun _ => blJ1 a) (blN a)
      (fun _ => blJ1_ordConnected a) (blN_ordConnected a) m := by
  rintro ⟨m, _, _, _, hR⟩
  have hsig : ∀ j, SetSig (2 * δ) (blN a j) := by
    intro j
    fin_cases j
    · refine ⟨(6, 1 - (a : ℤ)), ?_, ?_⟩
      · show ((6, 1 - (a : ℤ)) : ℤ × ℤ) ∈ blJ2 a
        simp only [blJ2, Set.mem_ofPred_eq]
        omega
      · show (diagShift (2 * δ)).toFun (6, 1 - (a : ℤ)) ∈ blJ2 a
        simp only [blJ2, Set.mem_ofPred_eq, diagShift_fst, diagShift_snd]
        omega
    · refine ⟨(1 - (a : ℤ), 6), ?_, ?_⟩
      · show ((1 - (a : ℤ), 6) : ℤ × ℤ) ∈ blJ3 a
        simp only [blJ3, Set.mem_ofPred_eq]
        omega
      · show (diagShift (2 * δ)).toFun (1 - (a : ℤ), 6) ∈ blJ3 a
        simp only [blJ3, Set.mem_ofPred_eq, diagShift_fst, diagShift_snd]
        omega
  have hun : ∃ j, ∀ i, m i ≠ some j := by
    cases hm : m () with
    | none =>
      refine ⟨0, fun i h => ?_⟩
      have h' : m () = some 0 := h
      rw [hm] at h'
      cases h'
    | some j₀ =>
      refine ⟨if j₀ = 0 then 1 else 0, fun i h => ?_⟩
      have h' : m () = some (if j₀ = 0 then 1 else 0) := h
      rw [hm] at h'
      have h'' := Option.some.inj h'
      revert h''
      fin_cases j₀ <;> decide
  obtain ⟨j, hj⟩ := hun
  exact hR j hj (hsig j)

/-- The two modules of Example 9.1 are not isomorphic (not `0`-interleaved), so their interleaving
distance is exactly `1`. -/
theorem bl_not_gridInterleaved_zero (K : Type) [Field K] (a : ℕ) :
    ¬ GridInterleaved 0 (intervalSum K (fun _ : Unit => blJ1 a) fun _ => blJ1_ordConnected a)
      (intervalSum K (blN a) (blN_ordConnected a)) := by
  classical
  rintro ⟨I⟩
  have hp2 : ((10 + (a : ℤ), 5) : ℤ × ℤ) ∈ blN a 0 := by
    show ((10 + (a : ℤ), 5) : ℤ × ℤ) ∈ blJ2 a
    simp only [blJ2, Set.mem_ofPred_eq]
    omega
  have hsp1 : (diagShift 0).toFun (10 + (a : ℤ), 5) ∉ blJ1 a := by
    simp only [blJ1, Set.mem_ofPred_eq, diagShift_fst, diagShift_snd]
    omega
  have hssp2 : (diagShift 0).toFun ((diagShift 0).toFun (10 + (a : ℤ), 5)) ∈ blN a 0 := by
    show (diagShift 0).toFun ((diagShift 0).toFun (10 + (a : ℤ), 5)) ∈ blJ2 a
    simp only [blJ2, Set.mem_ofPred_eq, diagShift_fst, diagShift_snd]
    omega
  have h := I.fg (10 + (a : ℤ), 5) (unitVec K (blN a) hp2)
  have hg0 : (I.g.app (10 + (a : ℤ), 5) (unitVec K (blN a) hp2) :
      fiber K (fun _ : Unit => blJ1 a) _) = 0 := by
    apply Subtype.ext
    funext i
    exact (I.g.app (10 + (a : ℤ), 5) (unitVec K (blN a) hp2) :
      fiber K (fun _ : Unit => blJ1 a) _).2 i hsp1
  rw [hg0, map_zero] at h
  have h2 := congrArg (fun w : fiber K (blN a)
    ((diagShift 0).toFun ((diagShift 0).toFun (10 + (a : ℤ), 5))) => (w : Fin 2 → K) 0) h
  have h3 : (0 : K) = ((trunc K (blN a) (10 + (a : ℤ), 5)
      ((diagShift 0).toFun ((diagShift 0).toFun (10 + (a : ℤ), 5))) (unitVec K (blN a) hp2) :
      fiber K (blN a) _) : Fin 2 → K) 0 := h2
  rw [trunc_apply, unitVec_apply] at h3
  simp only [hssp2, ↓reduceIte] at h3
  exact zero_ne_one h3

/-- **Unbounded `d_B / d_I` for general interval-decomposable modules** (Botnan–Lesnick,
Example 9.1).  For every bound `C` there are two-parameter interval-decomposable modules whose
interleaving distance is exactly `1` but which have no `δ`-matching for any `δ ≤ C`.  No
stability constant like the `2n - 1` of rectangle-decomposable modules can hold for arbitrary
(non-convex) intervals. -/
theorem botnanLesnick_unbounded_ratio (K : Type) [Field K] (C : ℕ) :
    ∃ a : ℕ,
      GridInterleaved 1 (intervalSum K (fun _ : Unit => blJ1 a) fun _ => blJ1_ordConnected a)
        (intervalSum K (blN a) (blN_ordConnected a)) ∧
      ¬ GridInterleaved 0 (intervalSum K (fun _ : Unit => blJ1 a) fun _ => blJ1_ordConnected a)
        (intervalSum K (blN a) (blN_ordConnected a)) ∧
      ∀ δ ≤ C, ¬ ∃ m : Unit → Option (Fin 2), IsIntervalMatching K δ (fun _ => blJ1 a) (blN a)
        (fun _ => blJ1_ordConnected a) (blN_ordConnected a) m :=
  ⟨2 * C, bl_gridInterleaved_one K (2 * C), bl_not_gridInterleaved_zero K (2 * C),
    fun δ hδ => bl_no_matching K (2 * C) δ (by omega)⟩

end Unbounded

end PNP.BjerkevikRectangleStabilitySharpnessCore
