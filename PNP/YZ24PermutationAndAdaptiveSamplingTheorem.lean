/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.YZ24DisjointSetSamplingCommLBCore
import PNP.GM07SuccinctCellProbeCore
import Mathlib.Data.Fintype.Perm
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Permutation Sampling Lower Bounds, Succinct Space, and Adaptive Cell-Probe Separation

This module formalizes the two main cell-probe applications from Huacheng Yu and Wei Zhan,
*Sampling, Flowers and Communication*, *15th Innovations in Theoretical Computer Science
Conference (ITCS 2024)*, LIPIcs Vol. 287, pp. 100:1–100:11,
`doi:10.4230/LIPIcs.ITCS.2024.100`:

1. **Uniform Permutation Distribution & Disjoint-Set Coordinate Marginals:**
   - Formalizes the uniform permutation distribution `unifPermDist n` over bijective maps in
     `Fin n → Fin n` (`|permSet n| = n!`), and proves via `S_n`-symmetry
     (`FinProb.eq_unifSet_of_const_on_supp`) that restricting a uniform random permutation to two
     disjoint size-`k₀` coordinate blocks and taking their value images yields `D_{n, k₀}`
     (`disjointKSetDist n k₀`).
2. **`Theorem 3` (`Ω(log n / log log n)` Non-Adaptive Permutation Sampling Lower Bound) &
   `Corollary 4` (Succinct Permutation Space Lower Bound):**
   - Combines `Theorem 1` and `Theorem 2` at `k₀ = ⌊n^{1 - η}⌋` (`η = min(δ / 2, 1 / 4)`) to prove
     both the explicit-parameter permutation sampling bound (`yz24_theorem3_quantitative`) and the
     universal `δ > 0` locality lower bound (`yz24_theorem3_nonadaptive_perm_sampling_lb`):
     every `s`-local map `f : [n]^ℓ → [n]^n` with `s ≤ c₁ * log₂ n / log₂ (log₂ n)` satisfies
     `Δ(f(U), unifPermDist n) ≥ 1 - 2^{-c₂ * n^{1 - δ}}`.
   - Proves Viola's succinct permutation data-structure space lower bound inline in 4 counting
     steps (`yz24_corollary4_succinct_perm_space_lb`, plus its `GM07SuccinctCellProbeCore.SuccinctDS`
     bridge `yz24_corollary4_gm07_nonadaptive_ds`): any `s`-non-adaptive cell-probe permutation
     structure over `ℓ` cells of `[n]` satisfies
     `ℓ * log₂ n ≥ log₂ (n!) + c₂ * n^{1 - δ}`.
3. **`Lemma 11`, `Lemma 12`, Repaired `Corollary 13`, and `Theorem 5` (Adaptive vs. Non-Adaptive
   Cell-Probe Sampling Separation):**
   - Proves `yz24_lemma11_equal_kset_sampling_lb` (`1 - Δ(E_{n,m}, X × Y) ≤ 3 * C(n,m)^{-1/3}` and
     `Samp_{1 - ε}(E_{n,m}) = Ω(m log₂ n)` via `n ^ m ≤ m ^ m * C(n, m)`).
   - Formalizes `atMostKDistinctDist n k` (`E` of Theorem 5) and `sampledPairDist n k` (`E'_{n,k}`
     of Eq. `(7)`), proving `yz24_lemma12_sampled_sets_inter_lb`
     (`Pr[|X ∩ Y| < k / 4] ≤ 2^{-k / 80}` for `80 ≤ k`, `6 * k ≤ n`).
   - Proves repaired `Corollary 13` (`yz24_corollary13_pointwise_min_transfer` and
     `yz24_corollary13_sampled_pair_comm_lb`) via the 6-step `S_n`-symmetric pointwise-minimum
     argument `1 - Δ(Φ(Q), E_{n,m}) ≥ (ε - η) / C(k, m)^2` (`m = k / 4`), together with the
     finite collision witness `corollary13_collision_square_witness` (`1 / 16 < 1 / 4` at `k = 4`).
   - Proves `Theorem 5` (`yz24_theorem5_adaptive_vs_nonadaptive_separation`), contrasting exact
     `2`-probe adaptive `GM07SuccinctCellProbeCore.CellProbeTree` sampling (`tvDist = 0`, both over
     `[k]^n × [n]^k` for all `1 ≤ k ≤ n` and over homogeneous `[n]^{n+k}` whenever `k ∣ n`) against
     the `Ω(log n / log log n)` non-adaptive `IsSLocalMap` lower bound `tvDist ≥ 1 - 2^{-k / 160}`.
-/

set_option autoImplicit false
set_option linter.style.haveILetI false

namespace PNP.YZ24PermutationAndAdaptiveSamplingTheorem

open scoped BigOperators
open PNP.YZ24FlowerSmallKernelCore
open PNP.YZ24DisjointSetSamplingCommLBCore
open PNP.GM07SuccinctCellProbeCore

private theorem ite_true_of {α : Sort*} {p : Prop} [Decidable p] (hp : p) {a b : α} :
    (if p then a else b) = a := by
  split_ifs
  rfl

private theorem ite_false_of {α : Sort*} {p : Prop} [Decidable p] (hp : ¬p) {a b : α} :
    (if p then a else b) = b := by
  split_ifs
  rfl

/-! ## Section 1: Symmetry Characterization of Uniform Laws & Uniform Permutations -/

/-- Any finite probability distribution `P` supported inside a nonempty subset `S` that assigns
equal probability mass to all elements of `S` equals `FinProb.unifSet S hS`. -/
theorem FinProb.eq_unifSet_of_const_on_supp {α : Type*} [Fintype α] [DecidableEq α]
    (P : FinProb α) (S : Finset α) (hS : S.Nonempty)
    (hsupp : ∀ x : α, x ∉ S → P.pmf x = 0)
    (hconst : ∀ x ∈ S, ∀ y ∈ S, P.pmf x = P.pmf y) :
    P = FinProb.unifSet S hS := by
  rcases hS with ⟨x₀, hx₀⟩
  have hsum_S : ∑ x ∈ S, P.pmf x = 1 := by
    rw [← P.sum_one]
    refine Finset.sum_subset (Finset.subset_univ S) fun x _ hxnot => hsupp x hxnot
  have hsum_const : ∑ x ∈ S, P.pmf x = (S.card : ℝ) * P.pmf x₀ := by
    have h1 : ∀ x ∈ S, P.pmf x = P.pmf x₀ := fun x hx => hconst x hx x₀ hx₀
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
  have hS_pos : (S.card : ℝ) ≠ 0 := by
    have hc : 0 < S.card := Finset.card_pos.mpr ⟨x₀, hx₀⟩
    positivity
  have hx₀_val : P.pmf x₀ = (S.card : ℝ)⁻¹ := by
    apply mul_left_cancel₀ hS_pos
    rw [← hsum_const, hsum_S, mul_inv_cancel₀ hS_pos]
  ext x
  dsimp only [FinProb.unifSet]
  by_cases hx : x ∈ S
  · simp only [hx, ↓reduceIte]
    rw [hconst x hx x₀ hx₀, hx₀_val]
  · simp only [hx, ↓reduceIte]
    exact hsupp x hx

/-- The finite set of all bijective maps `g : Fin n → Fin n` (permutations in `[n]^n`). -/
def permSet (n : ℕ) : Finset (Fin n → Fin n) :=
  Finset.univ.filter fun g : Fin n → Fin n => Function.Bijective g

/-- `permSet n` is always nonempty because `id : Fin n → Fin n` is bijective. -/
theorem permSet_nonempty (n : ℕ) : (permSet n).Nonempty :=
  ⟨id, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Function.bijective_id⟩⟩

/-- Equivalence between `Equiv.Perm (Fin n)` and `{g // g ∈ permSet n}`. -/
noncomputable def permEquivPermSet (n : ℕ) :
    Equiv.Perm (Fin n) ≃ {g : Fin n → Fin n // g ∈ permSet n} where
  toFun π := ⟨⇑π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, π.bijective⟩⟩
  invFun g := Equiv.ofBijective g.1 (Finset.mem_filter.mp g.2).2
  left_inv π := by
    ext i
    rfl
  right_inv g := by
    apply Subtype.ext
    funext i
    rfl

/-- Exact cardinality `|permSet n| = n!`. -/
theorem card_permSet (n : ℕ) : (permSet n).card = n.factorial := by
  rw [← Fintype.card_coe, ← Fintype.card_congr (permEquivPermSet n),
    Fintype.card_perm, Fintype.card_fin]

/-- **Uniform Permutation Distribution (`Yu & Zhan 2024`, Theorem 3):**
The uniform probability distribution over all `n!` permutations in `Fin n → Fin n`. -/
noncomputable def unifPermDist (n : ℕ) : FinProb (Fin n → Fin n) :=
  FinProb.unifSet (permSet n) (permSet_nonempty n)

/-- Left-composing `unifPermDist n` with any fixed permutation `σ : Equiv.Perm (Fin n)` leaves
`unifPermDist n` invariant. -/
theorem unifPermDist_map_comp_left {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (unifPermDist n).map (fun g : Fin n → Fin n => ⇑σ ∘ g) = unifPermDist n := by
  ext g
  dsimp only [FinProb.map, unifPermDist, FinProb.unifSet]
  have hfilt :
      (Finset.univ.filter fun h : Fin n → Fin n => ⇑σ ∘ h = g) = {⇑σ.symm ∘ g} := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro heq
      funext i
      have hi := congrFun heq i
      dsimp only [Function.comp] at hi ⊢
      rw [← hi, σ.symm_apply_apply]
    · intro heq
      subst heq
      funext i
      dsimp only [Function.comp]
      exact σ.apply_symm_apply (g i)
  rw [hfilt, Finset.sum_singleton]
  have hmem_iff : ⇑σ.symm ∘ g ∈ permSet n ↔ g ∈ permSet n := by
    simp only [permSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hb => by
             have h1 : Function.Bijective (⇑σ ∘ (⇑σ.symm ∘ g)) := σ.bijective.comp hb
             have heq : ⇑σ ∘ (⇑σ.symm ∘ g) = g := by
               funext i; exact σ.apply_symm_apply (g i)
             rwa [heq] at h1,
           fun hb => σ.symm.bijective.comp hb⟩
  by_cases hg : g ∈ permSet n
  · have hg' : ⇑σ.symm ∘ g ∈ permSet n := hmem_iff.mpr hg
    simp [hg, hg']
  · have hg' : ⇑σ.symm ∘ g ∉ permSet n := fun h => hg (hmem_iff.mp h)
    simp [hg, hg']

/-- Convert a local sub-vector `v : S → Fin n` into a `KSet n m` whenever its value image has
exact size `m` (falling back to `X₀` otherwise). -/
def vecToKSet {n m : ℕ} {S : Finset (Fin n)} (X₀ : KSet n m) (v : S → Fin n) : KSet n m :=
  if hcard : (Finset.univ.image v).card = m then ⟨Finset.univ.image v, hcard⟩ else X₀

/-- Construct a permutation `σ : Equiv.Perm (Fin n)` sending one disjoint `k₀`-set pair `(X₁, Y₁)`
to another disjoint `k₀`-set pair `(X₂, Y₂)`. -/
noncomputable def permSendingDisjointPair {n k₀ : ℕ}
    {X₁ Y₁ X₂ Y₂ : KSet n k₀}
    (hd₁ : Disjoint X₁.1 Y₁.1) (hd₂ : Disjoint X₂.1 Y₂.1) :
    Equiv.Perm (Fin n) := by
  classical
  have hX : Fintype.card X₁.1 = Fintype.card X₂.1 := by
    rw [Fintype.card_coe, Fintype.card_coe, X₁.2, X₂.2]
  have hY : Fintype.card Y₁.1 = Fintype.card Y₂.1 := by
    rw [Fintype.card_coe, Fintype.card_coe, Y₁.2, Y₂.2]
  let R₁ : Finset (Fin n) := (X₁.1 ∪ Y₁.1)ᶜ
  let R₂ : Finset (Fin n) := (X₂.1 ∪ Y₂.1)ᶜ
  have hR : Fintype.card R₁ = Fintype.card R₂ := by
    rw [Fintype.card_coe, Fintype.card_coe]
    dsimp only [R₁, R₂]
    rw [Finset.card_compl, Finset.card_compl,
      Finset.card_union_of_disjoint hd₁, Finset.card_union_of_disjoint hd₂,
      X₁.2, X₂.2, Y₁.2, Y₂.2]
  let eX : X₁.1 ≃ X₂.1 := Fintype.equivOfCardEq hX
  let eY : Y₁.1 ≃ Y₂.1 := Fintype.equivOfCardEq hY
  let eR : R₁ ≃ R₂ := Fintype.equivOfCardEq hR
  exact
    { toFun := fun x =>
        if hx : x ∈ X₁.1 then (eX ⟨x, hx⟩).1
        else if hy : x ∈ Y₁.1 then (eY ⟨x, hy⟩).1
        else (eR ⟨x, Finset.mem_compl.mpr (by simp [Finset.mem_union, hx, hy])⟩).1
      invFun := fun y =>
        if hx : y ∈ X₂.1 then (eX.symm ⟨y, hx⟩).1
        else if hy : y ∈ Y₂.1 then (eY.symm ⟨y, hy⟩).1
        else (eR.symm ⟨y, Finset.mem_compl.mpr (by simp [Finset.mem_union, hx, hy])⟩).1
      left_inv := fun x => by
        by_cases hx : x ∈ X₁.1
        · have hx2 : (eX ⟨x, hx⟩).1 ∈ X₂.1 := (eX ⟨x, hx⟩).2
          simp [hx, hx2]
        · by_cases hy : x ∈ Y₁.1
          · have hy2 : (eY ⟨x, hy⟩).1 ∈ Y₂.1 := (eY ⟨x, hy⟩).2
            have hnotx2 : (eY ⟨x, hy⟩).1 ∉ X₂.1 := Finset.disjoint_right.mp hd₂ hy2
            simp [hx, hy, hnotx2, hy2]
          · have hr1 : x ∈ R₁ := Finset.mem_compl.mpr (by simp [Finset.mem_union, hx, hy])
            have hr2 : (eR ⟨x, hr1⟩).1 ∈ R₂ := (eR ⟨x, hr1⟩).2
            have hnotu2 : (eR ⟨x, hr1⟩).1 ∉ X₂.1 ∪ Y₂.1 := Finset.mem_compl.mp hr2
            have hnotx2 : (eR ⟨x, hr1⟩).1 ∉ X₂.1 :=
              fun h => hnotu2 (Finset.mem_union_left _ h)
            have hnoty2 : (eR ⟨x, hr1⟩).1 ∉ Y₂.1 :=
              fun h => hnotu2 (Finset.mem_union_right _ h)
            simp [hx, hy, hnotx2, hnoty2]
      right_inv := fun y => by
        by_cases hx : y ∈ X₂.1
        · have hx1 : (eX.symm ⟨y, hx⟩).1 ∈ X₁.1 := (eX.symm ⟨y, hx⟩).2
          simp [hx, hx1]
        · by_cases hy : y ∈ Y₂.1
          · have hy1 : (eY.symm ⟨y, hy⟩).1 ∈ Y₁.1 := (eY.symm ⟨y, hy⟩).2
            have hnotx1 : (eY.symm ⟨y, hy⟩).1 ∉ X₁.1 := Finset.disjoint_right.mp hd₁ hy1
            simp [hx, hy, hnotx1, hy1]
          · have hr2 : y ∈ R₂ := Finset.mem_compl.mpr (by simp [Finset.mem_union, hx, hy])
            have hr1 : (eR.symm ⟨y, hr2⟩).1 ∈ R₁ := (eR.symm ⟨y, hr2⟩).2
            have hnotu1 : (eR.symm ⟨y, hr2⟩).1 ∉ X₁.1 ∪ Y₁.1 := Finset.mem_compl.mp hr1
            have hnotx1 : (eR.symm ⟨y, hr2⟩).1 ∉ X₁.1 :=
              fun h => hnotu1 (Finset.mem_union_left _ h)
            have hnoty1 : (eR.symm ⟨y, hr2⟩).1 ∉ Y₁.1 :=
              fun h => hnotu1 (Finset.mem_union_right _ h)
            simp [hx, hy, hnotx1, hnoty1] }

/-- Image equations `σ(X₁) = X₂` and `σ(Y₁) = Y₂` for `permSendingDisjointPair`. -/
theorem permSendingDisjointPair_images {n k₀ : ℕ}
    {X₁ Y₁ X₂ Y₂ : KSet n k₀}
    (hd₁ : Disjoint X₁.1 Y₁.1) (hd₂ : Disjoint X₂.1 Y₂.1) :
    let σ := permSendingDisjointPair hd₁ hd₂
    X₁.1.image ⇑σ = X₂.1 ∧ Y₁.1.image ⇑σ = Y₂.1 := by
  intro σ
  constructor
  · apply Finset.eq_of_subset_of_card_le
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      dsimp only [σ, permSendingDisjointPair]
      simp [hx]
    · rw [Finset.card_image_of_injOn σ.injective.injOn, X₁.2, X₂.2]
  · apply Finset.eq_of_subset_of_card_le
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      have hnotx : x ∉ X₁.1 := Finset.disjoint_right.mp hd₁ hx
      dsimp only [σ, permSendingDisjointPair]
      simp [hnotx, hx]
    · rw [Finset.card_image_of_injOn σ.injective.injOn, Y₁.2, Y₂.2]

/-- **Exact Coordinate-Block Marginal of `unifPermDist` (`Yu & Zhan 2024`, §1):**
Splitting any size-`2 k₀` coordinate set `I = I₁ ∪ I₂` into two disjoint size-`k₀` blocks and
taking their unordered value images maps `(unifPermDist n)_I` onto `D_{n, k₀}`. -/
theorem unifPermDist_disjoint_images_eq_disjointKSetDist {n k₀ : ℕ}
    (h2k₀ : 2 * k₀ ≤ n) {I I₁ I₂ : Finset (Fin n)}
    (hdisj : Disjoint I₁ I₂) (hun : I = I₁ ∪ I₂)
    (hI₁ : I₁.card = k₀) (hI₂ : I₂.card = k₀) (X₀ : KSet n k₀) :
    let hsub₁ : I₁ ⊆ I := hun ▸ Finset.subset_union_left
    let hsub₂ : I₂ ⊆ I := hun ▸ Finset.subset_union_right
    (((marginalOn (unifPermDist n) I).map
      (fun v => (fun i : I₁ => v ⟨i.1, hsub₁ i.2⟩, fun j : I₂ => v ⟨j.1, hsub₂ j.2⟩))).map
        (Prod.map (vecToKSet X₀) (vecToKSet X₀))) =
      disjointKSetDist n k₀ h2k₀ := by
  intro hsub₁ hsub₂
  let extract : (Fin n → Fin n) → KSet n k₀ × KSet n k₀ :=
    fun g => (vecToKSet X₀ (fun i : I₁ => g i.1), vecToKSet X₀ (fun j : I₂ => g j.1))
  have hcomp_eq :
      (((marginalOn (unifPermDist n) I).map
        (fun v => (fun i : I₁ => v ⟨i.1, hsub₁ i.2⟩, fun j : I₂ => v ⟨j.1, hsub₂ j.2⟩))).map
          (Prod.map (vecToKSet X₀) (vecToKSet X₀))) =
        (unifPermDist n).map extract := by
    unfold marginalOn
    rw [FinProb.map_map, FinProb.map_map]
    rfl
  rw [hcomp_eq]
  -- On every bijective `g ∈ permSet n`, `extract g` has exact images `I₁.image g` and `I₂.image g`.
  have hextract_perm : ∀ g ∈ permSet n,
      (extract g).1.1 = I₁.image g ∧ (extract g).2.1 = I₂.image g ∧
      extract g ∈ disjointPairs n k₀ := by
    intro g hg
    have hbij : Function.Bijective g := (Finset.mem_filter.mp hg).2
    have himg₁ : (Finset.univ.image fun i : I₁ => g i.1) = I₁.image g := by
      ext y
      simp
    have himg₂ : (Finset.univ.image fun j : I₂ => g j.1) = I₂.image g := by
      ext y
      simp
    have hc₁ : (Finset.univ.image fun i : I₁ => g i.1).card = k₀ := by
      rw [himg₁, Finset.card_image_of_injective I₁ hbij.1, hI₁]
    have hc₂ : (Finset.univ.image fun j : I₂ => g j.1).card = k₀ := by
      rw [himg₂, Finset.card_image_of_injective I₂ hbij.1, hI₂]
    have he1 : (extract g).1.1 = I₁.image g := by
      dsimp only [extract, vecToKSet]
      simp only [hc₁, ↓reduceDIte]
      exact himg₁
    have he2 : (extract g).2.1 = I₂.image g := by
      dsimp only [extract, vecToKSet]
      simp only [hc₂, ↓reduceDIte]
      exact himg₂
    refine ⟨he1, he2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [he1, he2]
    refine Finset.disjoint_left.mpr fun y hy₁ hy₂ => ?_
    rcases Finset.mem_image.mp hy₁ with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hy₂ with ⟨b, hb, hab⟩
    have heq : a = b := hbij.1 hab.symm
    exact Finset.disjoint_left.mp hdisj ha (heq ▸ hb)
  -- Apply `FinProb.eq_unifSet_of_const_on_supp` using `S_n`-transitivity on `disjointPairs n k₀`.
  refine FinProb.eq_unifSet_of_const_on_supp _ (disjointPairs n k₀)
    (disjointPairs_nonempty h2k₀) ?_ ?_
  · intro p hp
    dsimp only [FinProb.map]
    refine Finset.sum_eq_zero fun g hg => ?_
    have heq : extract g = p := (Finset.mem_filter.mp hg).2
    by_cases hgp : g ∈ permSet n
    · exact absurd (heq ▸ (hextract_perm g hgp).2.2) hp
    · simp [unifPermDist, FinProb.unifSet, hgp]
  · intro p₁ hp₁ p₂ hp₂
    have hd₁ : Disjoint p₁.1.1 p₁.2.1 := (Finset.mem_filter.mp hp₁).2
    have hd₂ : Disjoint p₂.1.1 p₂.2.1 := (Finset.mem_filter.mp hp₂).2
    let σ := permSendingDisjointPair hd₁ hd₂
    have hσ_img := permSendingDisjointPair_images hd₁ hd₂
    -- Push `(unifPermDist n).map extract` through `unifPermDist_map_comp_left σ`.
    have hinv : ((unifPermDist n).map (fun g => ⇑σ ∘ g)).map extract =
        (unifPermDist n).map extract := by
      rw [unifPermDist_map_comp_left σ]
    have hpmf_eq := congrArg (fun P => P.pmf p₂) hinv
    rw [← hpmf_eq, FinProb.map_map]
    dsimp only [FinProb.map]
    -- On `permSet n`, `extract (⇑σ ∘ g) = p₂ ↔ extract g = p₁`.
    have hsum_perm : ∀ f : (Fin n → Fin n) → KSet n k₀ × KSet n k₀, ∀ q,
        (∑ g ∈ Finset.univ.filter (fun g => f g = q), (unifPermDist n).pmf g) =
          ∑ g ∈ (permSet n).filter (fun g => f g = q), (unifPermDist n).pmf g := by
      intro f q
      symm
      refine Finset.sum_subset (fun g hg => ?_) (fun g hg hnot => ?_)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ g, (Finset.mem_filter.mp hg).2⟩
      · have hfeq : f g = q := (Finset.mem_filter.mp hg).2
        have hgnot : g ∉ permSet n := fun h => hnot (Finset.mem_filter.mpr ⟨h, hfeq⟩)
        simp [unifPermDist, FinProb.unifSet, hgnot]
    rw [hsum_perm (extract ∘ fun g => ⇑σ ∘ g) p₂, hsum_perm extract p₁]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext g
    simp only [Finset.mem_filter, Function.comp, and_congr_right_iff]
    intro hgp
    have hgpσ : ⇑σ ∘ g ∈ permSet n := by
      have hb : Function.Bijective g := (Finset.mem_filter.mp hgp).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.bijective.comp hb⟩
    have he_g := hextract_perm g hgp
    have he_σg := hextract_perm (⇑σ ∘ g) hgpσ
    have himg_comp₁ : I₁.image (⇑σ ∘ g) = (I₁.image g).image ⇑σ := (Finset.image_image).symm
    have himg_comp₂ : I₂.image (⇑σ ∘ g) = (I₂.image g).image ⇑σ := (Finset.image_image).symm
    constructor
    · intro h1
      apply Prod.ext <;> apply Subtype.ext
      · have hX : (extract g).1.1 = p₁.1.1 := congrArg (Subtype.val ∘ Prod.fst) h1
        rw [he_σg.1, himg_comp₁, ← he_g.1, hX, hσ_img.1]
      · have hY : (extract g).2.1 = p₁.2.1 := congrArg (Subtype.val ∘ Prod.snd) h1
        rw [he_σg.2.1, himg_comp₂, ← he_g.2.1, hY, hσ_img.2]
    · intro h2
      apply Prod.ext <;> apply Subtype.ext
      · have hX : (extract (⇑σ ∘ g)).1.1 = p₂.1.1 := congrArg (Subtype.val ∘ Prod.fst) h2
        rw [he_σg.1, himg_comp₁, ← hσ_img.1] at hX
        rw [he_g.1]
        exact Finset.image_injective σ.injective hX
      · have hY : (extract (⇑σ ∘ g)).2.1 = p₂.2.1 := congrArg (Subtype.val ∘ Prod.snd) h2
        rw [he_σg.2.1, himg_comp₂, ← hσ_img.2] at hY
        rw [he_g.2.1]
        exact Finset.image_injective σ.injective hY

/-! ## Section 2: `Theorem 3` (Permutation Locality LB) & Inline 4-Line `Corollary 4` -/

/-- Elementary logarithm-vs-power domination: for every `x ≥ 1` and `α > 0`,
`Real.log x ≤ (2 / α) * x ^ (α / 2)`. -/
private theorem log_le_two_div_mul_rpow {x α : ℝ} (hx : 1 ≤ x) (hα : 0 < α) :
    Real.log x ≤ (2 / α) * x ^ (α / 2) := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have hexp : 1 + (α / 2) * Real.log x ≤ Real.exp ((α / 2) * Real.log x) := by
    linarith [Real.add_one_le_exp ((α / 2) * Real.log x)]
  rw [Real.rpow_def_of_pos hx_pos, mul_comm (Real.log x) (α / 2)]
  have hmul : (α / 2) * Real.log x ≤ Real.exp ((α / 2) * Real.log x) := by linarith
  rw [le_div_iff₀' (by positivity : 0 < α / 2) |>.symm] at *
  have hrew : Real.exp ((α / 2) * Real.log x) / (α / 2) =
      (2 / α) * Real.exp ((α / 2) * Real.log x) := by ring
  linarith

/-- **Quantitative `Theorem 3` (`Yu & Zhan 2024`, §1):**
For every `n, k₀, h, s, ℓ : ℕ` satisfying `max (24 log₂ n) 200 ≤ k₀`, `4 * k₀ < n`,
`0 < h ≤ k₀ / (3 * Nat.clog 2 n)`, `2 * s ^ 2 ≤ h`, and `Theorem 1`'s locality bound at
`k = 2 * k₀`, every `s`-local map `f : (Fin ℓ → Fin n) → (Fin n → Fin n)` satisfies
`tvDist (U.map f) (unifPermDist n) > 1 - 2^{-k₀^2 / (40 n)}`. -/
theorem yz24_theorem3_quantitative {n k₀ h s ℓ : ℕ}
    (hk₀_lb : max (24 * Real.logb 2 (n : ℝ)) 200 ≤ (k₀ : ℝ))
    (h4k₀ : 4 * k₀ < n)
    (hh_pos : 0 < h) (hh_ub : h * (3 * Nat.clog 2 n) ≤ k₀)
    (hh_s2 : 2 * s ^ 2 ≤ h)
    (hs_log : (s : ℝ) ≤
      Real.logb 2 ((n : ℝ) / (2 * ((2 * k₀ : ℕ) : ℝ))) /
        (Real.logb 2 (8 * ((2 * k₀ : ℕ) : ℝ) / (h : ℝ)) +
          4 * Real.logb 2
            (Nat.ceil (Real.logb 2 ((n : ℝ) / (2 * ((2 * k₀ : ℕ) : ℝ)))) : ℝ)))
    (f : (Fin ℓ → Fin n) → (Fin n → Fin n)) (hloc : IsSLocalMap f s) :
    letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    let ε : ℝ := (2 : ℝ) ^ (-((k₀ : ℝ) ^ 2) / (40 * (n : ℝ)))
    1 - ε < tvDist ((FinProb.unifUniv (Fin ℓ → Fin n)).map f) (unifPermDist n) ∧
    1 - ε ≤ tvDist ((FinProb.unifUniv (Fin ℓ → Fin n)).map f) (unifPermDist n) := by
  intro ε
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hk₀_200 : 200 ≤ k₀ := by exact_mod_cast ((le_max_right _ _).trans hk₀_lb)
  have h2k₀ : 2 * k₀ ≤ n := by omega
  have hc_le : h * Nat.clog 2 n ≤ k₀ / 3 :=
    (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr
      (by rw [show h * Nat.clog 2 n * 3 = h * (3 * Nat.clog 2 n) by ring]; exact hh_ub)
  have hthm2 := yz24_theorem2_disjoint_kset_sampling_lb hk₀_lb h2k₀ hc_le
  rcases hthm2 with ⟨hε_pos, hε_lt1, hnot_samp⟩
  have hhk : h ≤ 2 * k₀ := by
    have hclog_pos : 1 ≤ Nat.clog 2 n :=
      Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < n)
    nlinarith
  have h2kn : 2 * (2 * k₀) < n := by omega
  -- Every size-`2 k₀` subset `I ⊆ Fin n` splits into disjoint `I₁ ∪ I₂` (`|I₁| = |I₂| = k₀`).
  have hcomm_lb : ∀ I : Finset (Fin n), I.card = 2 * k₀ →
      ¬HasMultiPartySampCost (marginalOn (unifPermDist n) I) (1 - ε) (h * Nat.clog 2 n) := by
    intro I hIcard hprot
    obtain ⟨I₁, hI₁_sub, hI₁_card⟩ := Finset.exists_subset_card_eq (s := I)
      (n := k₀) (by omega)
    let I₂ : Finset (Fin n) := I \ I₁
    have hdisj : Disjoint I₁ I₂ := Finset.disjoint_sdiff
    have hun : I = I₁ ∪ I₂ := (Finset.union_sdiff_of_subset hI₁_sub).symm
    have hI₂_card : I₂.card = k₀ := by
      dsimp only [I₂]
      rw [Finset.card_sdiff_of_subset hI₁_sub, hIcard, hI₁_card]
      omega
    have hX₀_exists : Nonempty (KSet n k₀) :=
      Fintype.card_pos_iff.mp (by rw [card_kSet]; exact Nat.choose_pos (by omega))
    let X₀ : KSet n k₀ := Classical.arbitrary (KSet n k₀)
    have htwo := hasMultiPartySampCost_merge_two_party hdisj hun hprot
    have htwo_img := HasTwoPartySampCost.map_prod htwo (vecToKSet X₀) (vecToKSet X₀)
    rw [unifPermDist_disjoint_images_eq_disjointKSetDist h2k₀ hdisj hun hI₁_card hI₂_card X₀]
      at htwo_img
    exact hnot_samp htwo_img
  exact yz24_theorem1_local_sampling_to_comm hh_pos hhk h2kn hε_pos (le_of_lt hε_lt1)
    (unifPermDist n) hcomm_lb hh_s2 hs_log f hloc

private theorem clog_two_le_two_mul_logb {n : ℕ} (hn : 4 ≤ n) :
    (Nat.clog 2 n : ℝ) ≤ 2 * Real.logb 2 (n : ℝ) := by
  have hpos_c : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by decide) (by omega)
  have hgt_pow : 2 ^ (Nat.clog 2 n - 1) < n :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp (Nat.sub_lt hpos_c zero_lt_one)
  have hgt_r : ((2 : ℝ) ^ (Nat.clog 2 n - 1)) ≤ (n : ℝ) := by
    exact_mod_cast (le_of_lt hgt_pow)
  have hlog_c := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hgt_r
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
    Nat.cast_sub hpos_c, Nat.cast_one] at hlog_c
  have hlog_ge2 : (2 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have h2 : (2 : ℝ) = Real.logb 2 (4 : ℝ) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
        Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
      norm_num
    exact h2.trans_le
      (Real.logb_le_logb_of_le (b := 2) (x := (4 : ℝ)) (y := (n : ℝ))
        (by norm_num) (by norm_num) (by exact_mod_cast hn))
  linarith

private theorem theorem3_locality_fraction_bound {n k₀ h s : ℕ} {η c₁ : ℝ}
    (hη_pos : 0 < η) (hc₁_le : c₁ ≤ η / 20)
    (hn_65536 : 65536 ≤ n)
    (h4_le_nη2 : 4 ≤ (n : ℝ) ^ (η / 2))
    (hk₀_le : (k₀ : ℝ) ≤ (n : ℝ) ^ (1 - η))
    (hk₀_ge1 : (1 : ℝ) ≤ (k₀ : ℝ))
    (h12L_le_k₀ : 12 * Real.logb 2 (n : ℝ) ≤ (k₀ : ℝ))
    (hh_eq : h = k₀ / (3 * Nat.clog 2 n))
    (hs_ub : (s : ℝ) ≤ c₁ * Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ))) :
    (s : ℝ) ≤
      Real.logb 2 ((n : ℝ) / (2 * ((2 * k₀ : ℕ) : ℝ))) /
        (Real.logb 2 (8 * ((2 * k₀ : ℕ) : ℝ) / (h : ℝ)) +
          4 * Real.logb 2
            (Nat.ceil (Real.logb 2 ((n : ℝ) / (2 * ((2 * k₀ : ℕ) : ℝ)))) : ℝ)) := by
  let L : ℝ := Real.logb 2 (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have h1 : 0 < n := by omega
    positivity
  have hL_ge16 : 16 ≤ L := by
    dsimp only [L]
    have h16 : (16 : ℝ) = Real.logb 2 ((65536 : ℕ) : ℝ) := by
      rw [show ((65536 : ℕ) : ℝ) = (2 : ℝ) ^ (16 : ℕ) by norm_num,
        Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
      norm_num
    rw [h16]
    exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast hn_65536)
  have hlogL_ge4 : 4 ≤ Real.logb 2 L := by
    have h4 : (4 : ℝ) = Real.logb 2 (16 : ℝ) := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num,
        Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
      norm_num
    rw [h4]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hL_ge16
  have hk₀_pos : (0 : ℝ) < (k₀ : ℝ) := lt_of_lt_of_le zero_lt_one hk₀_ge1
  have hratio_pos : (0 : ℝ) < (n : ℝ) / (2 * ((2 * k₀ : ℕ) : ℝ)) := by
    push_cast
    exact div_pos hn_pos (by linarith)
  have hnum_ratio_ge : (n : ℝ) ^ (η / 2) ≤ (n : ℝ) / (2 * ((2 * k₀ : ℕ) : ℝ)) := by
    push_cast
    rw [le_div_iff₀ (by linarith)]
    calc
      (n : ℝ) ^ (η / 2) * (2 * (2 * (k₀ : ℝ)))
          = (4 * (n : ℝ) ^ (η / 2)) * (k₀ : ℝ) := by ring
      _ ≤ ((n : ℝ) ^ (η / 2) * (n : ℝ) ^ (η / 2)) * (n : ℝ) ^ (1 - η) :=
            mul_le_mul (mul_le_mul_of_nonneg_right h4_le_nη2 (by positivity))
              hk₀_le (by positivity) (by positivity)
      _ = (n : ℝ) := by
            rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos,
              show η / 2 + η / 2 + (1 - η) = (1 : ℝ) by ring, Real.rpow_one]
  have hnum_ge : (η / 2) * L ≤ Real.logb 2 ((n : ℝ) / (2 * ((2 * k₀ : ℕ) : ℝ))) := by
    have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hnum_ratio_ge
    rwa [Real.logb_rpow_eq_mul_logb_of_pos hn_pos] at h1
  have hnum_le_L : Real.logb 2 ((n : ℝ) / (2 * ((2 * k₀ : ℕ) : ℝ))) ≤ L := by
    refine Real.logb_le_logb_of_le (by norm_num) hratio_pos ?_
    apply div_le_self (le_of_lt hn_pos)
    push_cast
    linarith
  have hL₀_le :
      (Nat.ceil (Real.logb 2 ((n : ℝ) / (2 * ((2 * k₀ : ℕ) : ℝ)))) : ℝ) ≤ 2 * L := by
    have hlt1 := Nat.ceil_lt_add_one (le_trans (by positivity) hnum_ge)
    linarith
  have hL₀_pos :
      (0 : ℝ) < (Nat.ceil (Real.logb 2 ((n : ℝ) / (2 * ((2 * k₀ : ℕ) : ℝ)))) : ℝ) := by
    have hp : 0 < Real.logb 2 ((n : ℝ) / (2 * ((2 * k₀ : ℕ) : ℝ))) :=
      lt_of_lt_of_le (by positivity) hnum_ge
    exact_mod_cast (Nat.ceil_pos.mpr hp)
  have hterm2_ub :
      4 * Real.logb 2
        (Nat.ceil (Real.logb 2 ((n : ℝ) / (2 * ((2 * k₀ : ℕ) : ℝ)))) : ℝ) ≤
          5 * Real.logb 2 L := by
    have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) hL₀_pos hL₀_le
    rw [Real.logb_mul (by norm_num) (by linarith),
      Real.logb_self_eq_one (by norm_num)] at h1
    linarith
  have hclog_le : (Nat.clog 2 n : ℝ) ≤ 2 * L :=
    clog_two_le_two_mul_logb (by omega)
  have hh_ge : (k₀ : ℝ) / (12 * L) ≤ (h : ℝ) := by
    have hdiv_gt : k₀ < (h + 1) * (3 * Nat.clog 2 n) := by
      rw [hh_eq, add_mul, one_mul, mul_comm (k₀ / _) _]
      have hm := Nat.div_add_mod k₀ (3 * Nat.clog 2 n)
      have hc_pos : 0 < 3 * Nat.clog 2 n := by
        have hc1 : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by decide) (by omega)
        omega
      have hr := Nat.mod_lt k₀ hc_pos
      omega
    have hgt_r : (k₀ : ℝ) < ((h : ℝ) + 1) * (3 * (Nat.clog 2 n : ℝ)) := by
      exact_mod_cast hdiv_gt
    have hgt_6L : (k₀ : ℝ) ≤ ((h : ℝ) + 1) * (6 * L) :=
      (le_of_lt hgt_r).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    have h12L : 12 * L ≤ (k₀ : ℝ) := h12L_le_k₀
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hh_pos_r : (0 : ℝ) < (h : ℝ) :=
    lt_of_lt_of_le (div_pos hk₀_pos (by linarith)) hh_ge
  have hterm1_ub : Real.logb 2 (8 * ((2 * k₀ : ℕ) : ℝ) / (h : ℝ)) ≤ 5 * Real.logb 2 L := by
    have hrat : 8 * ((2 * k₀ : ℕ) : ℝ) / (h : ℝ) ≤ (256 : ℝ) * L := by
      push_cast
      rw [div_le_iff₀ hh_pos_r]
      have hm := (div_le_iff₀ (by linarith : (0 : ℝ) < 12 * L)).mp hh_ge
      nlinarith
    have hnum8_pos : 0 < 8 * ((2 * k₀ : ℕ) : ℝ) / (h : ℝ) :=
      div_pos (by push_cast; linarith) hh_pos_r
    have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) hnum8_pos hrat
    rw [Real.logb_mul (by norm_num) (by linarith),
      show (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) by norm_num,
      Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h1
    linarith
  have hden_pos :
      0 < Real.logb 2 (8 * ((2 * k₀ : ℕ) : ℝ) / (h : ℝ)) +
        4 * Real.logb 2
          (Nat.ceil (Real.logb 2 ((n : ℝ) / (2 * ((2 * k₀ : ℕ) : ℝ)))) : ℝ) := by
    have h8_le : (8 : ℝ) ≤ 8 * ((2 * k₀ : ℕ) : ℝ) / (h : ℝ) := by
      push_cast
      rw [le_div_iff₀ hh_pos_r]
      have hle_k : (h : ℝ) ≤ (k₀ : ℝ) := by
        rw [hh_eq]
        exact_mod_cast (Nat.div_le_self k₀ (3 * Nat.clog 2 n))
      linarith
    have hlog8_pos : 0 < Real.logb 2 (8 * ((2 * k₀ : ℕ) : ℝ) / (h : ℝ)) :=
      Real.logb_pos (by norm_num) (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 8) h8_le)
    have hL₀_ge1 : (1 : ℝ) ≤
        (Nat.ceil (Real.logb 2 ((n : ℝ) / (2 * ((2 * k₀ : ℕ) : ℝ)))) : ℝ) := by
      have hc : 1 ≤ Nat.ceil (Real.logb 2 ((n : ℝ) / (2 * ((2 * k₀ : ℕ) : ℝ)))) :=
        Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (lt_of_lt_of_le (by positivity) hnum_ge)).ne'
      exact_mod_cast hc
    have hlogL₀_nn : 0 ≤ Real.logb 2
        (Nat.ceil (Real.logb 2 ((n : ℝ) / (2 * ((2 * k₀ : ℕ) : ℝ)))) : ℝ) :=
      Real.logb_nonneg (by norm_num) hL₀_ge1
    linarith
  calc
    (s : ℝ) ≤ c₁ * L / Real.logb 2 L := hs_ub
    _ ≤ ((η / 20) * L) / Real.logb 2 L :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hc₁_le (by linarith)) (by linarith)
    _ = ((η / 2) * L) / (10 * Real.logb 2 L) := by ring
    _ ≤ Real.logb 2 ((n : ℝ) / (2 * ((2 * k₀ : ℕ) : ℝ))) /
          (Real.logb 2 (8 * ((2 * k₀ : ℕ) : ℝ) / (h : ℝ)) +
            4 * Real.logb 2
              (Nat.ceil (Real.logb 2 ((n : ℝ) / (2 * ((2 * k₀ : ℕ) : ℝ)))) : ℝ)) :=
          div_le_div₀ (le_trans (by positivity) hnum_ge) hnum_ge hden_pos (by linarith)

/-- Analytical parameter verification for `Theorem 3`: for every `δ > 0`, there exist explicit
positive constants `c₁ = min (δ / 40) (1 / 80)`, `c₂ = 1 / 160`, and a threshold `N₀ : ℕ` (`N₀ ≥ 16`)
such that for all `n ≥ N₀`, choosing `k₀ = ⌊n^{1 - min(δ/2, 1/4)}⌋` and
`h = k₀ / (3 * Nat.clog 2 n)` discharges all hypotheses of `yz24_theorem3_quantitative` with
`2^{-k₀^2 / (40 n)} ≤ 2^{-c₂ * n^{1 - δ}}`. -/
private theorem theorem3_parameter_schedule {δ : ℝ} (hδ : 0 < δ) :
    let c₁ : ℝ := min (δ / 40) (1 / 80)
    let c₂ : ℝ := 1 / 160
    0 < c₁ ∧ 0 < c₂ ∧
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ n ≥ N₀, ∀ s : ℕ,
      (s : ℝ) ≤ c₁ * Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ)) →
      ∃ k₀ h : ℕ,
        max (24 * Real.logb 2 (n : ℝ)) 200 ≤ (k₀ : ℝ) ∧
        4 * k₀ < n ∧
        0 < h ∧ h * (3 * Nat.clog 2 n) ≤ k₀ ∧
        2 * s ^ 2 ≤ h ∧
        (s : ℝ) ≤
          Real.logb 2 ((n : ℝ) / (2 * ((2 * k₀ : ℕ) : ℝ))) /
            (Real.logb 2 (8 * ((2 * k₀ : ℕ) : ℝ) / (h : ℝ)) +
              4 * Real.logb 2
                (Nat.ceil (Real.logb 2 ((n : ℝ) / (2 * ((2 * k₀ : ℕ) : ℝ)))) : ℝ)) ∧
        (2 : ℝ) ^ (-((k₀ : ℝ) ^ 2) / (40 * (n : ℝ))) ≤
          (2 : ℝ) ^ (-c₂ * (n : ℝ) ^ (1 - δ)) := by
  intro c₁ c₂
  have hc₁_pos : 0 < c₁ := lt_min (by positivity) (by norm_num)
  have hc₂_pos : 0 < c₂ := by norm_num
  refine ⟨hc₁_pos, hc₂_pos, ?_⟩
  let η : ℝ := min (δ / 2) (1 / 4)
  have hη_pos : 0 < η := lt_min (by positivity) (by norm_num)
  have hη_le_quarter : η ≤ 1 / 4 := min_le_right _ _
  have h2η_le_δ : 2 * η ≤ δ := by
    have h1 : η ≤ δ / 2 := min_le_left _ _
    linarith
  let M : ℝ := max (16777216 : ℝ) ((576 / η) + 1)
  have hM_ge24 : (16777216 : ℝ) ≤ M := le_max_left _ _
  have hM_η : 576 / η ≤ M := by
    have h1 : 576 / η + 1 ≤ M := le_max_right _ _
    linarith
  let N₀ : ℕ := max 65536 (Nat.ceil (M ^ (2 / η)))
  refine ⟨N₀, le_trans (by decide : 16 ≤ 65536) (le_max_left _ _), ?_⟩
  intro n hn s hs_ub
  have hn_65536 : 65536 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have h1 : 0 < n := by omega
    positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by
    have h1 : 1 ≤ n := by omega
    exact_mod_cast h1
  have hn_M : M ^ (2 / η) ≤ (n : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast (le_trans (le_max_right _ _) hn))
  have hn_η2 : M ≤ (n : ℝ) ^ (η / 2) := by
    have hr := Real.rpow_le_rpow (by positivity) hn_M (by positivity : 0 ≤ η / 2)
    rw [← Real.rpow_mul (by positivity : 0 ≤ M),
      show (2 / η) * (η / 2) = (1 : ℝ) by field_simp, Real.rpow_one] at hr
    exact hr
  have hn_η : M ^ 2 ≤ (n : ℝ) ^ η := by
    calc
      M ^ 2 ≤ ((n : ℝ) ^ (η / 2)) ^ 2 := pow_le_pow_left₀ (by positivity) hn_η2 2
      _ = (n : ℝ) ^ η := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos)]
            congr 1
            ring
  let L : ℝ := Real.logb 2 (n : ℝ)
  have hL_ge16 : 16 ≤ L := by
    dsimp only [L]
    have h16 : (16 : ℝ) = Real.logb 2 ((65536 : ℕ) : ℝ) := by
      rw [show ((65536 : ℕ) : ℝ) = (2 : ℝ) ^ (16 : ℕ) by norm_num,
        Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
      norm_num
    rw [h16]
    exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast hn_65536)
  have hlogL_ge4 : 4 ≤ Real.logb 2 L := by
    have h4 : (4 : ℝ) = Real.logb 2 (16 : ℝ) := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num,
        Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
      norm_num
    rw [h4]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hL_ge16
  have hL_le_2log : L ≤ 2 * Real.log (n : ℝ) := by
    have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 :=
      lt_of_le_of_lt (by norm_num) Real.log_two_gt_d9
    dsimp only [L, Real.logb]
    rw [div_le_iff₀ (by linarith)]
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_ge1
    nlinarith
  have hclog_le : (Nat.clog 2 n : ℝ) ≤ 2 * L :=
    clog_two_le_two_mul_logb (by omega)
  let k₀ : ℕ := Nat.floor ((n : ℝ) ^ (1 - η))
  let h : ℕ := k₀ / (3 * Nat.clog 2 n)
  have hk₀_le : (k₀ : ℝ) ≤ (n : ℝ) ^ (1 - η) := Nat.floor_le (by positivity)
  have hn_1η_ge_η : (n : ℝ) ^ η ≤ (n : ℝ) ^ (1 - η) :=
    Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
  have hk₀_ge_half : (1 / 2 : ℝ) * (n : ℝ) ^ (1 - η) ≤ (k₀ : ℝ) := by
    have hgt := Nat.lt_floor_add_one ((n : ℝ) ^ (1 - η))
    have hM2 : M ≤ M ^ 2 := by nlinarith
    have hbig : (16777216 : ℝ) ≤ (n : ℝ) ^ (1 - η) :=
      hM_ge24.trans (hM2.trans (hn_η.trans hn_1η_ge_η))
    dsimp only [k₀] at hgt ⊢
    linarith
  have hk₀_big : (8388608 : ℝ) ≤ (k₀ : ℝ) := by
    have hM2 : M ≤ M ^ 2 := by nlinarith
    have hbig : (16777216 : ℝ) ≤ (n : ℝ) ^ (1 - η) :=
      hM_ge24.trans (hM2.trans (hn_η.trans hn_1η_ge_η))
    linarith
  have h24L_le_k₀ : 24 * L ≤ (k₀ : ℝ) := by
    have hlog_dom := log_le_two_div_mul_rpow hn_ge1 hη_pos
    have h48log : 48 * Real.log (n : ℝ) ≤ (96 / η) * (n : ℝ) ^ (η / 2) := by
      calc
        48 * Real.log (n : ℝ) ≤ 48 * ((2 / η) * (n : ℝ) ^ (η / 2)) :=
          mul_le_mul_of_nonneg_left hlog_dom (by norm_num)
        _ = (96 / η) * (n : ℝ) ^ (η / 2) := by ring
    have h96_le_M : 96 / η ≤ (1 / 2 : ℝ) * M := by
      have hrew : (96 : ℝ) / η = (1 / 6 : ℝ) * (576 / η) := by ring
      linarith
    calc
      24 * L ≤ 48 * Real.log (n : ℝ) := by linarith
      _ ≤ (96 / η) * (n : ℝ) ^ (η / 2) := h48log
      _ ≤ ((1 / 2 : ℝ) * M) * (n : ℝ) ^ (η / 2) :=
            mul_le_mul_of_nonneg_right h96_le_M (by positivity)
      _ ≤ ((1 / 2 : ℝ) * (n : ℝ) ^ (η / 2)) * (n : ℝ) ^ (η / 2) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hn_η2 (by norm_num)) (by positivity)
      _ = (1 / 2 : ℝ) * (n : ℝ) ^ η := by
            rw [mul_assoc, ← Real.rpow_add hn_pos]; congr 2; ring
      _ ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (1 - η) :=
            mul_le_mul_of_nonneg_left hn_1η_ge_η (by norm_num)
      _ ≤ (k₀ : ℝ) := hk₀_ge_half
  -- Bound `(2 * s^2 + 1) * (3 * clog 2 n) ≤ k₀`, yielding BOTH `0 < h` and `2 * s^2 ≤ h`!
  have hs2_clog_le_k₀ : (2 * s ^ 2 + 1) * (3 * Nat.clog 2 n) ≤ k₀ := by
    have hs_le_L : (s : ℝ) ≤ L := by
      have h1 : c₁ ≤ 1 := le_trans (min_le_right _ _) (by norm_num)
      have h2 : c₁ * L / Real.logb 2 L ≤ 1 * L / 4 :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right h1 (by linarith))
          (by norm_num) hlogL_ge4
      linarith
    have hL_ub : L ≤ 16 * (n : ℝ) ^ (1 / 8 : ℝ) := by
      have hdom := log_le_two_div_mul_rpow hn_ge1 (by norm_num : (0 : ℝ) < 1 / 4)
      rw [show (1 / 4 : ℝ) / 2 = 1 / 8 by norm_num,
          show (2 : ℝ) / (1 / 4 : ℝ) = 8 by norm_num] at hdom
      linarith
    have hn_18_big : (64 : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by
      have hη2_le : (n : ℝ) ^ (η / 2) ≤ (n : ℝ) ^ (1 / 8 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
      exact (le_trans (by norm_num : (64 : ℝ) ≤ 16777216) hM_ge24).trans (hn_η2.trans hη2_le)
    have hn_34_le : (n : ℝ) ^ (3 / 4 : ℝ) ≤ (n : ℝ) ^ (1 - η) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
    have hprod_r : ((2 * s ^ 2 + 1 : ℕ) : ℝ) * (3 * (Nat.clog 2 n : ℝ)) ≤ (k₀ : ℝ) := by
      push_cast
      have hs2_le : 2 * (s : ℝ) ^ 2 + 1 ≤ 3 * L ^ 2 := by
        have hsq : (s : ℝ) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg s) hs_le_L 2
        nlinarith
      set u : ℝ := (n : ℝ) ^ (1 / 8 : ℝ)
      have hu_pow6 : u ^ (6 : ℕ) = (n : ℝ) ^ (3 / 4 : ℝ) := by
        dsimp only [u]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos)]
        norm_num
      have hL3 : L ^ 3 ≤ (16 * u) ^ 3 := pow_le_pow_left₀ (by linarith) hL_ub 3
      have hu3 : 36 * (16 : ℝ) ^ 3 ≤ u ^ 3 := by
        calc
          36 * (16 : ℝ) ^ 3 ≤ (64 : ℝ) ^ 3 := by norm_num
          _ ≤ u ^ 3 := pow_le_pow_left₀ (by norm_num) hn_18_big 3
      calc
        (2 * (s : ℝ) ^ 2 + 1) * (3 * (Nat.clog 2 n : ℝ))
            ≤ (3 * L ^ 2) * (6 * L) :=
              mul_le_mul hs2_le (by linarith) (by positivity) (by positivity)
        _ = 18 * L ^ 3 := by ring
        _ ≤ 18 * (16 * u) ^ 3 := by linarith
        _ = (1 / 2 : ℝ) * ((36 * (16 : ℝ) ^ 3) * u ^ 3) := by ring
        _ ≤ (1 / 2 : ℝ) * (u ^ 3 * u ^ 3) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hu3 (by positivity)) (by norm_num)
        _ = (1 / 2 : ℝ) * u ^ (6 : ℕ) := by ring
        _ = (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) := by rw [hu_pow6]
        _ ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (1 - η) :=
              mul_le_mul_of_nonneg_left hn_34_le (by norm_num)
        _ ≤ (k₀ : ℝ) := hk₀_ge_half
    exact_mod_cast hprod_r
  have hd_pos : 0 < 3 * Nat.clog 2 n := by
    have hc1 : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by decide) (by omega)
    omega
  refine ⟨k₀, h, max_le h24L_le_k₀ (by linarith), ?_, ?_,
    Nat.div_mul_le_self k₀ (3 * Nat.clog 2 n), ?_, ?_, ?_⟩
  · have hprod : (n : ℝ) ^ (1 - η) * (n : ℝ) ^ η = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos, sub_add_cancel, Real.rpow_one]
    have h8_lt_nη : (8 : ℝ) < (n : ℝ) ^ η :=
      lt_of_lt_of_le (by nlinarith : (8 : ℝ) < M ^ 2) hn_η
    have h4k_lt_r : 4 * (k₀ : ℝ) < (n : ℝ) := by
      calc
        4 * (k₀ : ℝ) ≤ 4 * (n : ℝ) ^ (1 - η) := by linarith
        _ < (n : ℝ) ^ η * (n : ℝ) ^ (1 - η) :=
              mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = (n : ℝ) := by rw [mul_comm, hprod]
    exact_mod_cast h4k_lt_r
  · have h1le : 3 * Nat.clog 2 n ≤ k₀ := by
      calc
        3 * Nat.clog 2 n = 1 * (3 * Nat.clog 2 n) := (one_mul _).symm
        _ ≤ (2 * s ^ 2 + 1) * (3 * Nat.clog 2 n) := Nat.mul_le_mul_right _ (by omega)
        _ ≤ k₀ := hs2_clog_le_k₀
    exact Nat.div_pos h1le hd_pos
  · exact (Nat.le_div_iff_mul_le hd_pos).mpr
      (le_trans (Nat.mul_le_mul_right _ (Nat.le_succ (2 * s ^ 2))) hs2_clog_le_k₀)
  · have hc₁_le_η : c₁ ≤ η / 20 := by
      dsimp only [c₁, η]
      rcases le_total (δ / 2) (1 / 4) with hle | hle
      · rw [min_eq_left hle]
        exact le_trans (min_le_left _ _) (by linarith)
      · rw [min_eq_right hle]
        exact le_trans (min_le_right _ _) (by norm_num)
    exact theorem3_locality_fraction_bound hη_pos hc₁_le_η hn_65536
      ((le_trans (by norm_num : (4 : ℝ) ≤ 16777216) hM_ge24).trans hn_η2)
      hk₀_le (by linarith) (by linarith) rfl hs_ub
  · refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hsq : (1 / 4 : ℝ) * (n : ℝ) ^ (2 - 2 * η) ≤ (k₀ : ℝ) ^ 2 := by
      calc
        (1 / 4 : ℝ) * (n : ℝ) ^ (2 - 2 * η)
            = ((1 / 2 : ℝ) * (n : ℝ) ^ (1 - η)) ^ 2 := by
              rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 - η)) 2,
                ← Real.rpow_mul (le_of_lt hn_pos)]
              norm_num
              ring_nf
        _ ≤ (k₀ : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hk₀_ge_half 2
    have hdiv_n : (n : ℝ) ^ (2 - 2 * η) / (n : ℝ) = (n : ℝ) ^ (1 - 2 * η) := by
      nth_rw 2 [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_sub hn_pos]
      congr 1
      ring
    have hrpow_mono : (n : ℝ) ^ (1 - δ) ≤ (n : ℝ) ^ (1 - 2 * η) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
    have hquot : c₂ * (n : ℝ) ^ (1 - δ) ≤ ((k₀ : ℝ) ^ 2) / (40 * (n : ℝ)) := by
      dsimp only [c₂]
      calc
        (1 / 160 : ℝ) * (n : ℝ) ^ (1 - δ)
            ≤ (1 / 160 : ℝ) * (n : ℝ) ^ (1 - 2 * η) :=
              mul_le_mul_of_nonneg_left hrpow_mono (by norm_num)
        _ = ((1 / 4 : ℝ) * (n : ℝ) ^ (2 - 2 * η)) / (40 * (n : ℝ)) := by
              rw [← hdiv_n]
              ring
        _ ≤ ((k₀ : ℝ) ^ 2) / (40 * (n : ℝ)) :=
              div_le_div_of_nonneg_right hsq (by positivity)
    rw [neg_div]
    linarith

/-- **`Theorem 3` — `Ω(log n / log log n)` Non-Adaptive Permutation Sampling Lower Bound
(`Yu & Zhan 2024`, §1):**
For every constant `δ > 0`, there exist explicit positive constants `c₁, c₂ > 0` and an integer
threshold `N₀ ≥ 16` such that for all `n ≥ N₀`, every `ℓ : ℕ`, and every `s`-local map
`f : (Fin ℓ → Fin n) → (Fin n → Fin n)` with
`s ≤ c₁ * log₂ n / log₂ (log₂ n)`,
`Δ(f(U), unifPermDist n) ≥ 1 - 2^{-c₂ * n^{1 - δ}}`. -/
theorem yz24_theorem3_nonadaptive_perm_sampling_lb {δ : ℝ} (hδ : 0 < δ) :
    ∃ (c₁ c₂ : ℝ) (N₀ : ℕ) (_hN₀ : 16 ≤ N₀),
      0 < c₁ ∧ 0 < c₂ ∧
      ∀ (n : ℕ) (_hn : N₀ ≤ n) (s ℓ : ℕ),
        (s : ℝ) ≤ c₁ * Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ)) →
        ∀ f : (Fin ℓ → Fin n) → (Fin n → Fin n), IsSLocalMap f s →
          letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
          1 - (2 : ℝ) ^ (-c₂ * (n : ℝ) ^ (1 - δ)) ≤
            tvDist ((FinProb.unifUniv (Fin ℓ → Fin n)).map f) (unifPermDist n) := by
  obtain ⟨hc₁_pos, hc₂_pos, N₀, hN₀_16, hsched⟩ := theorem3_parameter_schedule hδ
  refine ⟨min (δ / 40) (1 / 80), 1 / 160, N₀, hN₀_16, hc₁_pos, hc₂_pos, ?_⟩
  intro n hn s ℓ hs_ub f hloc
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨k₀, h, hk₀_lb, h4k₀, hh_pos, hh_ub, hh_s2, hs_log, hε_ub⟩ := hsched n hn s hs_ub
  have hquant := (yz24_theorem3_quantitative hk₀_lb h4k₀ hh_pos hh_ub hh_s2 hs_log f hloc).2
  linarith

/-- **Inline 4-Step Overlap Lemma for `Corollary 4` (`Viola 2012/2020`, `Yu & Zhan 2024`):**
If `encode : Equiv.Perm (Fin n) → (Fin ℓ → Fin n)` and `decode : (Fin ℓ → Fin n) → (Fin n → Fin n)`
satisfy `∀ π, decode (encode π) = ⇑π` (`1 ≤ n`), then
`(n.factorial : ℝ) / ((n : ℝ) ^ ℓ) ≤ 1 - Δ(U.map decode, unifPermDist n)`. -/
theorem perm_decoder_overlap_ge_factorial_div_pow {n ℓ : ℕ} (hn : 1 ≤ n)
    (encode : Equiv.Perm (Fin n) → (Fin ℓ → Fin n))
    (decode : (Fin ℓ → Fin n) → (Fin n → Fin n))
    (hcorrect : ∀ π : Equiv.Perm (Fin n), decode (encode π) = ⇑π) :
    letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    (n.factorial : ℝ) / ((n : ℝ) ^ ℓ) ≤
      1 - tvDist ((FinProb.unifUniv (Fin ℓ → Fin n)).map decode) (unifPermDist n) := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  -- Step 1: `encode` is injective, so `n! ≤ n ^ ℓ`, hence `(n ^ ℓ)⁻¹ ≤ (n!)⁻¹`.
  have henc_inj : Function.Injective encode := fun π₁ π₂ heq => by
    apply Equiv.ext
    intro i
    exact congrFun ((hcorrect π₁).symm.trans (congrArg decode heq |>.trans (hcorrect π₂))) i
  have hcard_le : n.factorial ≤ n ^ ℓ := by
    have h1 := Fintype.card_le_of_injective encode henc_inj
    simp only [Fintype.card_perm, Fintype.card_fun, Fintype.card_fin] at h1
    exact h1
  -- Step 2: Every `g ∈ permSet n` has preimage `encode π`, so `(U.map decode).pmf g ≥ (n ^ ℓ)⁻¹`.
  have hpmf_ge : ∀ g ∈ permSet n,
      (((n : ℝ) ^ ℓ)⁻¹) ≤
        min (((FinProb.unifUniv (Fin ℓ → Fin n)).map decode).pmf g) ((unifPermDist n).pmf g) := by
    intro g hg
    let π : Equiv.Perm (Fin n) := (permEquivPermSet n).symm ⟨g, hg⟩
    have hπ : decode (encode π) = g := by
      rw [hcorrect π]
      rfl
    refine le_min ?_ ?_
    · dsimp only [FinProb.map]
      have hmem : encode π ∈ Finset.univ.filter (fun m => decode m = g) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ⟩
      calc
        (((n : ℝ) ^ ℓ)⁻¹) = (FinProb.unifUniv (Fin ℓ → Fin n)).pmf (encode π) := by
          simp only [FinProb.unifUniv_pmf, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
        _ ≤ ∑ m ∈ Finset.univ.filter (fun m => decode m = g),
              (FinProb.unifUniv (Fin ℓ → Fin n)).pmf m :=
          Finset.single_le_sum (fun m _ => (FinProb.unifUniv _).nonneg m) hmem
    · simp only [unifPermDist, FinProb.unifSet, hg, ↓reduceIte, card_permSet]
      exact inv_anti₀ (by positivity) (by exact_mod_cast hcard_le)
  -- Step 3 & 4: Sum `min` over `permSet n` (`|permSet n| = n!`) and apply `one_sub_tvDist_eq_sum_min`.
  rw [one_sub_tvDist_eq_sum_min]
  calc
    (n.factorial : ℝ) / ((n : ℝ) ^ ℓ)
        = ∑ _g ∈ permSet n, (((n : ℝ) ^ ℓ)⁻¹) := by
          rw [Finset.sum_const, card_permSet, nsmul_eq_mul, div_eq_mul_inv]
    _ ≤ ∑ g ∈ permSet n,
          min (((FinProb.unifUniv (Fin ℓ → Fin n)).map decode).pmf g) ((unifPermDist n).pmf g) :=
          Finset.sum_le_sum hpmf_ge
    _ ≤ ∑ g : Fin n → Fin n,
          min (((FinProb.unifUniv (Fin ℓ → Fin n)).map decode).pmf g) ((unifPermDist n).pmf g) :=
          Finset.sum_le_univ_sum_of_nonneg fun g =>
            le_min (((FinProb.unifUniv _).map decode).nonneg g) ((unifPermDist n).nonneg g)

/-- **`Corollary 4` — Succinct Permutation Data-Structure Space Lower Bound
(`Viola 2020`, `Yu & Zhan 2024`, §1):**
For every constant `δ > 0`, there exist `c₁, c₂ > 0` and `N₀ ≥ 16` such that for all `n ≥ N₀`,
any static cell-probe permutation data structure storing `Equiv.Perm (Fin n)` in `ℓ` cells of
`Fin n` (`log₂ n` bits per cell) and answering all `n` point queries via an `s`-local decoder with
`s ≤ c₁ * log₂ n / log₂ (log₂ n)` must use space
`ℓ * log₂ n ≥ log₂ (n!) + c₂ * n^{1 - δ}` bits. -/
theorem yz24_corollary4_succinct_perm_space_lb {δ : ℝ} (hδ : 0 < δ) :
    ∃ (c₁ c₂ : ℝ) (N₀ : ℕ),
      0 < c₁ ∧ 0 < c₂ ∧ 16 ≤ N₀ ∧
      ∀ (n : ℕ) (_hn : N₀ ≤ n) (s ℓ : ℕ),
        (s : ℝ) ≤ c₁ * Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ)) →
        ∀ (encode : Equiv.Perm (Fin n) → (Fin ℓ → Fin n))
          (decode : (Fin ℓ → Fin n) → (Fin n → Fin n)),
          IsSLocalMap decode s →
          (∀ π : Equiv.Perm (Fin n), decode (encode π) = ⇑π) →
          Real.logb 2 (n.factorial : ℝ) + c₂ * (n : ℝ) ^ (1 - δ) ≤
            (ℓ : ℝ) * Real.logb 2 (n : ℝ) := by
  obtain ⟨c₁, c₂, N₀, hN₀, hc₁, hc₂, hthm3⟩ := yz24_theorem3_nonadaptive_perm_sampling_lb hδ
  refine ⟨c₁, c₂, N₀, hc₁, hc₂, hN₀, ?_⟩
  intro n hn s ℓ hs_ub encode decode hloc hcorrect
  have hn1 : 1 ≤ n := by omega
  haveI : Nonempty (Fin n) := ⟨⟨0, hn1⟩⟩
  have hover := perm_decoder_overlap_ge_factorial_div_pow hn1 encode decode hcorrect
  have htv := hthm3 n hn s ℓ hs_ub decode hloc
  have hineq : (n.factorial : ℝ) / ((n : ℝ) ^ ℓ) ≤ (2 : ℝ) ^ (-c₂ * (n : ℝ) ^ (1 - δ)) := by
    linarith
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hineq
  rw [Real.logb_div (ne_of_gt hfac_pos) (by positivity),
    Real.logb_pow, Real.logb_rpow_eq_mul_logb_of_pos (by norm_num),
    Real.logb_self_eq_one (by norm_num), mul_one] at hlog
  linarith

/-- Bridge from a `GM07SuccinctCellProbeCore.SuccinctDS` permutation data structure with
non-adaptive probe sets `S : Fin n → Finset (Fin ℓ)` (`|S i| ≤ s`, `(ds.query i).probedCells mem ⊆ S i`)
to `IsSLocalMap` and `Corollary 4`'s space lower bound. -/
theorem yz24_corollary4_gm07_nonadaptive_ds {δ : ℝ} (hδ : 0 < δ) :
    ∃ (c₁ c₂ : ℝ) (N₀ : ℕ),
      0 < c₁ ∧ 0 < c₂ ∧ 16 ≤ N₀ ∧
      ∀ (n : ℕ) (_hn : N₀ ≤ n) (s ℓ : ℕ),
        (s : ℝ) ≤ c₁ * Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ)) →
        ∀ (ds : SuccinctDS (Equiv.Perm (Fin n)) (Fin n) (Fin n) ℓ (Fin n) s (fun π i => π i))
          (S : Fin n → Finset (Fin ℓ)),
          (∀ i : Fin n, (S i).card ≤ s) →
          (∀ (i : Fin n) (mem : Fin ℓ → Fin n), (ds.query i).probedCells mem ⊆ S i) →
          Real.logb 2 (n.factorial : ℝ) + c₂ * (n : ℝ) ^ (1 - δ) ≤
            (ℓ : ℝ) * Real.logb 2 (n : ℝ) := by
  obtain ⟨c₁, c₂, N₀, hc₁, hc₂, hN₀, hcor4⟩ := yz24_corollary4_succinct_perm_space_lb hδ
  refine ⟨c₁, c₂, N₀, hc₁, hc₂, hN₀, ?_⟩
  intro n hn s ℓ hs_ub ds S hScard hprobed
  let decode : (Fin ℓ → Fin n) → (Fin n → Fin n) := fun mem i => (ds.query i).eval mem
  have hloc : IsSLocalMap decode s := by
    refine ⟨S, fun i _ => hScard i, fun i mem₁ mem₂ hagree => ?_⟩
    exact ((ds.query i).eval_eq_of_agrees_on_probed mem₁ mem₂ (S i)
      (hprobed i mem₁) hagree).symm
  have hcorrect : ∀ π : Equiv.Perm (Fin n), decode (ds.encode π) = ⇑π := by
    intro π
    funext i
    exact ds.correct π i
  exact hcor4 n hn s ℓ hs_ub ds.encode decode hloc hcorrect

/-! ## Section 3: Equal `m`-Set Sampling Lower Bound (`Lemma 11`) -/

/-- Support finset `{(Z, Z) | Z ∈ [n]^{(m)}}` of `E_{n, m}`. -/
def equalPairs (n m : ℕ) : Finset (KSet n m × KSet n m) :=
  Finset.univ.image fun Z : KSet n m => (Z, Z)

/-- Exact cardinality `|equalPairs n m| = Nat.choose n m`. -/
theorem card_equalPairs (n m : ℕ) :
    (equalPairs n m).card = Nat.choose n m := by
  unfold equalPairs
  rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1),
    Finset.card_univ, card_kSet]

/-- When `m ≤ n`, `equalPairs n m` is nonempty. -/
theorem equalPairs_nonempty {n m : ℕ} (hmn : m ≤ n) :
    (equalPairs n m).Nonempty := by
  rw [← Finset.card_pos, card_equalPairs]
  exact Nat.choose_pos hmn

/-- **Uniform Equal `m`-Set Distribution `E_{n, m}` (`Yu & Zhan 2024`, Lemma 11):**
The uniform distribution over `{(Z, Z) | Z ∈ [n]^{(m)}}`. -/
noncomputable def equalKSetDist (n m : ℕ) (hmn : m ≤ n) :
    FinProb (KSet n m × KSet n m) :=
  FinProb.unifSet (equalPairs n m) (equalPairs_nonempty hmn)

/-- Pointwise PMF of `equalKSetDist n m hmn`: `(C(n, m))⁻¹` on `(Z, Z)` and `0` off the diagonal. -/
theorem equalKSetDist_pmf {n m : ℕ} (hmn : m ≤ n) (p : KSet n m × KSet n m) :
    (equalKSetDist n m hmn).pmf p =
      if p.1 = p.2 then (Nat.choose n m : ℝ)⁻¹ else 0 := by
  unfold equalKSetDist FinProb.unifSet
  dsimp only
  rw [card_equalPairs]
  have hmem : p ∈ equalPairs n m ↔ p.1 = p.2 := by
    unfold equalPairs
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨Z, hZ⟩ => by rw [← hZ], fun h => ⟨p.1, Prod.ext rfl h⟩⟩
  by_cases heq : p.1 = p.2
  · simp [hmem.mpr heq, heq]
  · have hnot : p ∉ equalPairs n m := fun h => heq (hmem.mp h)
    simp [hnot, heq]

/-- **Product-Distribution Overlap Bound in `Lemma 11` (`Yu & Zhan 2024`, §3.2):**
For every `m ≤ n` and every product distribution `DX × DY` on `KSet n m × KSet n m`,
`1 - Δ(E_{n, m}, DX × DY) ≤ 3 * C(n, m)^{-1/3}`. -/
theorem equalKSetDist_prod_overlap_le {n m : ℕ} (hmn : m ≤ n)
    (DX DY : FinProb (KSet n m)) :
    1 - tvDist (equalKSetDist n m hmn) (DX.prod DY) ≤
      3 * (Nat.choose n m : ℝ) ^ (-(1 / 3 : ℝ)) := by
  let N : ℝ := (Nat.choose n m : ℝ)
  have hN_pos : 0 < N := by
    dsimp only [N]
    exact_mod_cast Nat.choose_pos hmn
  let q : ℝ := N ^ (1 / 3 : ℝ)
  have hq_pos : 0 < q := by
    dsimp only [q]
    positivity
  have hq3 : q ^ 3 = N := by
    dsimp only [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hN_pos)]
    norm_num
  -- Collapse `1 - tvDist` to the diagonal sum over `Z : KSet n m`.
  have hdiag_sum :
      1 - tvDist (equalKSetDist n m hmn) (DX.prod DY) =
        ∑ Z : KSet n m, min (N⁻¹) (DX.pmf Z * DY.pmf Z) := by
    rw [one_sub_tvDist_eq_sum_min, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun X _ => ?_
    rw [Finset.sum_eq_single X]
    · simp [equalKSetDist_pmf, FinProb.prod, N]
    · intro Y _ hne
      have hne' : X ≠ Y := Ne.symm hne
      have hnn : 0 ≤ (DX.prod DY).pmf (X, Y) := (DX.prod DY).nonneg (X, Y)
      simp only [equalKSetDist_pmf, hne', ↓reduceIte]
      exact min_eq_left hnn
    · intro h
      exact absurd (Finset.mem_univ X) h
  rw [hdiag_sum]
  -- Split `Z` into `Heavy` (`DX.pmf Z ≥ q⁻²` or `DY.pmf Z ≥ q⁻²`) and `Heavyᶜ`.
  let HeavyX : Finset (KSet n m) := Finset.univ.filter fun Z => (q ^ 2)⁻¹ ≤ DX.pmf Z
  let HeavyY : Finset (KSet n m) := Finset.univ.filter fun Z => (q ^ 2)⁻¹ ≤ DY.pmf Z
  let Heavy : Finset (KSet n m) := HeavyX ∪ HeavyY
  have hHeavyX_card : (HeavyX.card : ℝ) ≤ q ^ 2 := by
    have hmarkov : (HeavyX.card : ℝ) * (q ^ 2)⁻¹ ≤ 1 := by
      calc
        (HeavyX.card : ℝ) * (q ^ 2)⁻¹
            = ∑ _Z ∈ HeavyX, (q ^ 2)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ Z ∈ HeavyX, DX.pmf Z :=
              Finset.sum_le_sum fun Z hZ => (Finset.mem_filter.mp hZ).2
        _ ≤ ∑ Z : KSet n m, DX.pmf Z :=
              Finset.sum_le_univ_sum_of_nonneg fun Z => DX.nonneg Z
        _ = 1 := DX.sum_one
    have hq2 : (0 : ℝ) < q ^ 2 := by positivity
    have hm := mul_le_mul_of_nonneg_right hmarkov (le_of_lt hq2)
    rwa [mul_assoc, inv_mul_cancel₀ (ne_of_gt hq2), mul_one, one_mul] at hm
  have hHeavyY_card : (HeavyY.card : ℝ) ≤ q ^ 2 := by
    have hmarkov : (HeavyY.card : ℝ) * (q ^ 2)⁻¹ ≤ 1 := by
      calc
        (HeavyY.card : ℝ) * (q ^ 2)⁻¹
            = ∑ _Z ∈ HeavyY, (q ^ 2)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ Z ∈ HeavyY, DY.pmf Z :=
              Finset.sum_le_sum fun Z hZ => (Finset.mem_filter.mp hZ).2
        _ ≤ ∑ Z : KSet n m, DY.pmf Z :=
              Finset.sum_le_univ_sum_of_nonneg fun Z => DY.nonneg Z
        _ = 1 := DY.sum_one
    have hq2 : (0 : ℝ) < q ^ 2 := by positivity
    have hm := mul_le_mul_of_nonneg_right hmarkov (le_of_lt hq2)
    rwa [mul_assoc, inv_mul_cancel₀ (ne_of_gt hq2), mul_one, one_mul] at hm
  have hHeavy_card : (Heavy.card : ℝ) ≤ 2 * q ^ 2 := by
    have hnat : (Heavy.card : ℝ) ≤ (HeavyX.card : ℝ) + (HeavyY.card : ℝ) := by
      exact_mod_cast Finset.card_union_le HeavyX HeavyY
    linarith
  have hCompl_card : (Heavyᶜ.card : ℝ) ≤ N := by
    have hnat : Heavyᶜ.card ≤ Fintype.card (KSet n m) := Finset.card_le_univ _
    rw [card_kSet] at hnat
    dsimp only [N]
    exact_mod_cast hnat
  rw [← Finset.sum_add_sum_compl Heavy]
  have hsum1 : ∑ Z ∈ Heavy, min (N⁻¹) (DX.pmf Z * DY.pmf Z) ≤ 2 * q⁻¹ := by
    calc
      ∑ Z ∈ Heavy, min (N⁻¹) (DX.pmf Z * DY.pmf Z)
          ≤ ∑ _Z ∈ Heavy, N⁻¹ := Finset.sum_le_sum fun _ _ => min_le_left _ _
      _ = (Heavy.card : ℝ) * (q ^ 3)⁻¹ := by
            rw [Finset.sum_const, nsmul_eq_mul, hq3]
      _ ≤ (2 * q ^ 2) * (q ^ 3)⁻¹ :=
            mul_le_mul_of_nonneg_right hHeavy_card (by positivity)
      _ = 2 * q⁻¹ := by
            have hq0 : q ≠ 0 := ne_of_gt hq_pos
            field_simp
  have hsum2 : ∑ Z ∈ Heavyᶜ, min (N⁻¹) (DX.pmf Z * DY.pmf Z) ≤ q⁻¹ := by
    have hlight : ∀ Z ∈ Heavyᶜ, min (N⁻¹) (DX.pmf Z * DY.pmf Z) ≤ (q ^ 4)⁻¹ := by
      intro Z hZ
      have hnot : Z ∉ Heavy := Finset.mem_compl.mp hZ
      have hx : DX.pmf Z ≤ (q ^ 2)⁻¹ :=
        le_of_lt (lt_of_not_ge fun h => hnot (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ Z, h⟩)))
      have hy : DY.pmf Z ≤ (q ^ 2)⁻¹ :=
        le_of_lt (lt_of_not_ge fun h => hnot (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ Z, h⟩)))
      refine (min_le_right _ _).trans ?_
      calc
        DX.pmf Z * DY.pmf Z ≤ (q ^ 2)⁻¹ * (q ^ 2)⁻¹ :=
          mul_le_mul hx hy (DY.nonneg Z) (by positivity)
        _ = (q ^ 4)⁻¹ := by
              have hq0 : q ≠ 0 := ne_of_gt hq_pos
              field_simp
    calc
      ∑ Z ∈ Heavyᶜ, min (N⁻¹) (DX.pmf Z * DY.pmf Z)
          ≤ ∑ _Z ∈ Heavyᶜ, (q ^ 4)⁻¹ := Finset.sum_le_sum hlight
      _ = (Heavyᶜ.card : ℝ) * (q ^ 4)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (q ^ 3) * (q ^ 4)⁻¹ := by
            rw [hq3]
            exact mul_le_mul_of_nonneg_right hCompl_card (by positivity)
      _ = q⁻¹ := by
            have hq0 : q ≠ 0 := ne_of_gt hq_pos
            field_simp
  have hq_inv : q⁻¹ = (Nat.choose n m : ℝ) ^ (-(1 / 3 : ℝ)) := by
    dsimp only [q, N]
    rw [Real.rpow_neg (Nat.cast_nonneg _)]
  linarith

/-- Elementary binomial lower bound `n ^ m ≤ m ^ m * Nat.choose n m` for all `m ≤ n`. -/
theorem pow_le_pow_mul_choose {n m : ℕ} (hmn : m ≤ n) :
    n ^ m ≤ m ^ m * Nat.choose n m := by
  have hdesc : ∀ j ≤ m, n ^ j * Nat.descFactorial m j ≤ m ^ j * Nat.descFactorial n j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
        intro hjm
        have hj_lt_m : j < m := Nat.lt_of_succ_le hjm
        have hstep : n * (m - j) ≤ m * (n - j) := by
          -- `m * (n - j) - n * (m - j) = j * (n - m) ≥ 0`.
          have h1 : n * (m - j) + j * n = n * m := by
            rw [mul_comm j n, ← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hj_lt_m)]
          have h2 : m * (n - j) + j * m = m * n := by
            rw [mul_comm j m, ← Nat.mul_add, Nat.sub_add_cancel (le_trans (le_of_lt hj_lt_m) hmn)]
          have hjm_le_jn : j * m ≤ j * n := Nat.mul_le_mul_left j hmn
          linarith
        rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ', pow_succ']
        calc
          n * n ^ j * ((m - j) * Nat.descFactorial m j)
              = (n * (m - j)) * (n ^ j * Nat.descFactorial m j) := by ring
          _ ≤ (m * (n - j)) * (m ^ j * Nat.descFactorial n j) :=
                Nat.mul_le_mul hstep (ih (le_of_lt hj_lt_m))
          _ = m * m ^ j * ((n - j) * Nat.descFactorial n j) := by ring
  have hd := hdesc m le_rfl
  rw [Nat.descFactorial_self, Nat.descFactorial_eq_factorial_mul_choose] at hd
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos m)
  linarith

/-- **`Lemma 11` — Equal `m`-Set Two-Party Sampling Lower Bound (`Yu & Zhan 2024`, §3.2):**
1. **Exact Binomial Form:** For every `m ≤ n`, `c : ℕ`, and `ε > 0`, if
   `3 * 2 ^ c * C(n, m)^{-1/3} < ε`, then `¬HasTwoPartySampCost (equalKSetDist n m hmn) (1 - ε) c`.
2. **Explicit `Ω(m log₂ n)` Form:** When `1 ≤ m`, `(m : ℝ) ≤ (n : ℝ) ^ (1 - δ)` (`0 < δ < 1`),
   `36 ≤ δ * Real.logb 2 (n : ℝ)`, and `(c : ℝ) ≤ (δ / 12) * (m : ℝ) * Real.logb 2 (n : ℝ)`,
   setting `ε = (n : ℝ) ^ (-(δ / 6) * (m : ℝ))` gives
   `¬HasTwoPartySampCost (equalKSetDist n m hmn) (1 - ε) c`. -/
theorem yz24_lemma11_equal_kset_sampling_lb {n m c : ℕ} (hmn : m ≤ n) :
    (∀ {ε : ℝ}, 3 * (2 : ℝ) ^ c * (Nat.choose n m : ℝ) ^ (-(1 / 3 : ℝ)) < ε →
      ¬HasTwoPartySampCost (equalKSetDist n m hmn) (1 - ε) c) ∧
    (∀ {δ : ℝ}, 0 < δ → δ < 1 → 1 ≤ m →
      (m : ℝ) ≤ (n : ℝ) ^ (1 - δ) →
      36 ≤ δ * Real.logb 2 (n : ℝ) →
      (c : ℝ) ≤ (δ / 12) * (m : ℝ) * Real.logb 2 (n : ℝ) →
      let ε : ℝ := (n : ℝ) ^ (-(δ / 6) * (m : ℝ))
      ¬HasTwoPartySampCost (equalKSetDist n m hmn) (1 - ε) c) := by
  have hexact : ∀ {ε : ℝ}, 3 * (2 : ℝ) ^ c * (Nat.choose n m : ℝ) ^ (-(1 / 3 : ℝ)) < ε →
      ¬HasTwoPartySampCost (equalKSetDist n m hmn) (1 - ε) c := by
    intro ε hlt ⟨RA, RB, hFA, hFB, coinA, coinB, T, hTdep, hTtv⟩
    letI := hFA
    letI := hFB
    obtain ⟨w, DX, DY, hout⟩ := twoPartySampTree_is_product_mixture T coinA coinB hTdep
    have hover : 1 - tvDist (T.outDist coinA coinB) (equalKSetDist n m hmn) ≤
        3 * (2 : ℝ) ^ c * (Nat.choose n m : ℝ) ^ (-(1 / 3 : ℝ)) := by
      rw [hout]
      calc
        1 - tvDist (FinProb.mix w (fun t => (DX t).prod (DY t))) (equalKSetDist n m hmn)
            ≤ ∑ t : Fin (2 ^ c), (1 - tvDist ((DX t).prod (DY t)) (equalKSetDist n m hmn)) :=
              one_sub_tvDist_mix_le w _ _
        _ ≤ ∑ _t : Fin (2 ^ c), 3 * (Nat.choose n m : ℝ) ^ (-(1 / 3 : ℝ)) := by
              refine Finset.sum_le_sum fun t _ => ?_
              rw [tvDist_comm]
              exact equalKSetDist_prod_overlap_le hmn (DX t) (DY t)
        _ = 3 * (2 : ℝ) ^ c * (Nat.choose n m : ℝ) ^ (-(1 / 3 : ℝ)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                Nat.cast_pow, Nat.cast_ofNat]
              ring
    linarith
  refine ⟨hexact, ?_⟩
  intro δ hδ0 _hδ1 hm1 hm_ub hlog_big hc_ub ε
  apply hexact
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have h1 : 0 < n := lt_of_lt_of_le (by omega : 0 < m) hmn
    positivity
  have hcnm_ge : (n : ℝ) ^ (δ * (m : ℝ)) ≤ (Nat.choose n m : ℝ) := by
    have hnat : (n : ℝ) ^ m ≤ (m : ℝ) ^ m * (Nat.choose n m : ℝ) := by
      exact_mod_cast pow_le_pow_mul_choose hmn
    have hm_pow : (m : ℝ) ^ m ≤ ((n : ℝ) ^ (1 - δ)) ^ m :=
      pow_le_pow_left₀ (Nat.cast_nonneg m) hm_ub m
    have hrpow_m : ((n : ℝ) ^ (1 - δ)) ^ m = (n : ℝ) ^ ((1 - δ) * (m : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos)]
    have hprod : (n : ℝ) ^ (δ * (m : ℝ)) * (n : ℝ) ^ ((1 - δ) * (m : ℝ)) = (n : ℝ) ^ m := by
      rw [← Real.rpow_add hn_pos, show δ * (m : ℝ) + (1 - δ) * (m : ℝ) = (m : ℝ) by ring,
        Real.rpow_natCast]
    have hpos_r : (0 : ℝ) < (n : ℝ) ^ ((1 - δ) * (m : ℝ)) := by positivity
    apply le_of_mul_le_mul_left _ hpos_r
    calc
      (n : ℝ) ^ ((1 - δ) * (m : ℝ)) * (n : ℝ) ^ (δ * (m : ℝ))
          = (n : ℝ) ^ m := by rw [mul_comm, hprod]
      _ ≤ (m : ℝ) ^ m * (Nat.choose n m : ℝ) := hnat
      _ ≤ (n : ℝ) ^ ((1 - δ) * (m : ℝ)) * (Nat.choose n m : ℝ) := by
            rw [← hrpow_m]
            exact mul_le_mul_of_nonneg_right hm_pow (Nat.cast_nonneg _)
  have hcnm_rpow :
      (Nat.choose n m : ℝ) ^ (-(1 / 3 : ℝ)) ≤ (n : ℝ) ^ (-(δ / 3) * (m : ℝ)) := by
    rw [Real.rpow_neg (Nat.cast_nonneg _)]
    have h1 : ((n : ℝ) ^ (δ * (m : ℝ))) ^ (1 / 3 : ℝ) ≤ (Nat.choose n m : ℝ) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hcnm_ge (by norm_num)
    rw [← Real.rpow_mul (le_of_lt hn_pos),
      show (δ * (m : ℝ)) * (1 / 3 : ℝ) = (δ / 3) * (m : ℝ) by ring] at h1
    have h2 := inv_anti₀ (by positivity) h1
    rw [← Real.rpow_neg (le_of_lt hn_pos)] at h2
    exact h2.trans_eq (by congr 1; ring)
  have h2c_le : (2 : ℝ) ^ c ≤ (n : ℝ) ^ ((δ / 12) * (m : ℝ)) := by
    rw [← Real.rpow_natCast]
    have h1 := Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) (by norm_num) hc_ub
    rwa [mul_comm ((δ / 12) * (m : ℝ)) (Real.logb 2 (n : ℝ)),
      Real.rpow_mul (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) hn_pos] at h1
  have h3_lt : (3 : ℝ) < (n : ℝ) ^ ((δ / 12) * (m : ℝ)) := by
    have hm_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hexp_ge3 : (3 : ℝ) ≤ (δ / 12) * (m : ℝ) * Real.logb 2 (n : ℝ) := by
      have h1 : 36 * (1 : ℝ) ≤ (δ * Real.logb 2 (n : ℝ)) * (m : ℝ) :=
        mul_le_mul (by linarith) hm_r (by norm_num) (by linarith)
      linarith
    have h2_pow3 : (3 : ℝ) < (2 : ℝ) ^ (3 : ℝ) := by norm_num
    have hr := Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) (by norm_num) hexp_ge3
    rw [mul_comm ((δ / 12) * (m : ℝ)) (Real.logb 2 (n : ℝ)),
      Real.rpow_mul (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) hn_pos] at hr
    exact lt_of_lt_of_le h2_pow3 hr
  calc
    3 * (2 : ℝ) ^ c * (Nat.choose n m : ℝ) ^ (-(1 / 3 : ℝ))
        ≤ 3 * (n : ℝ) ^ ((δ / 12) * (m : ℝ)) * (n : ℝ) ^ (-(δ / 3) * (m : ℝ)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left h2c_le (by norm_num)) hcnm_rpow
            (by positivity) (by positivity)
    _ < (n : ℝ) ^ ((δ / 12) * (m : ℝ)) * (n : ℝ) ^ ((δ / 12) * (m : ℝ)) *
          (n : ℝ) ^ (-(δ / 3) * (m : ℝ)) := by
          refine mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right h3_lt (by positivity))
            (by positivity)
    _ = ε := by
          dsimp only [ε]
          rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
          congr 1
          ring

/-! ## Section 4: `Lemma 12`, Repaired `Corollary 13`, and `Theorem 5` -/

/-- Generative evaluation map for `Theorem 5`'s distribution `E` on `[n]^n` (`atMostKDistinctDist`):
given `(r, idx) ∈ [n]^k × [k]^n`, output `x_i = r (idx i)`. -/
def evalAtMostKDistinct {n k : ℕ} (p : (Fin k → Fin n) × (Fin n → Fin k)) : Fin n → Fin n :=
  fun i => p.1 (p.2 i)

/-- **At-Most-`k`-Distinct Tuple Distribution `E` (`Yu & Zhan 2024`, Theorem 5):**
Draw `r ∈ [n]^k` and `idx ∈ [k]^n` independently and uniformly, and output `i ↦ r (idx i)`. -/
noncomputable def atMostKDistinctDist (n k : ℕ) (hn : 0 < n) (hk : 0 < k) :
    FinProb (Fin n → Fin n) :=
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  (FinProb.unifUniv ((Fin k → Fin n) × (Fin n → Fin k))).map evalAtMostKDistinct

/-- Generative evaluation map for `E'_{n, k}` (`sampledPairDist`) of Eq. `(7)`:
draw `(r, jX, jY) ∈ [n]^k × [k]^{3k} × [k]^{3k}` and output the symbol-image sets `(X, Y)`. -/
def evalSampledPair {n k : ℕ}
    (seed : (Fin k → Fin n) × (Fin (3 * k) → Fin k) × (Fin (3 * k) → Fin k)) :
    Finset (Fin n) × Finset (Fin n) :=
  (Finset.univ.image (fun a : Fin (3 * k) => seed.1 (seed.2.1 a)),
   Finset.univ.image (fun b : Fin (3 * k) => seed.1 (seed.2.2 b)))

/-- **Joint Sampled-Set Distribution `E'_{n, k}` (`Yu & Zhan 2024`, Eq. `(7)`, Lemma 12 & Cor. 13):**
Distribution of `(X, Y)` where `X = {r_{jX(a)} | a < 3k}` and `Y = {r_{jY(b)} | b < 3k}`. -/
noncomputable def sampledPairDist (n k : ℕ) (hn : 0 < n) (hk : 0 < k) :
    FinProb (Finset (Fin n) × Finset (Fin n)) :=
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  (FinProb.unifUniv ((Fin k → Fin n) × (Fin (3 * k) → Fin k) × (Fin (3 * k) → Fin k))).map
    evalSampledPair

/-- Restricting `atMostKDistinctDist n k` to any disjoint coordinate union `I = I₁ ∪ I₂` with
`|I₁| = |I₂| = 3 * k` and taking unordered value images produces `sampledPairDist n k`. -/
theorem atMostKDistinctDist_disjoint_images_eq_sampledPairDist {n k : ℕ}
    (hn : 0 < n) (hk : 0 < k) {I I₁ I₂ : Finset (Fin n)}
    (hdisj : Disjoint I₁ I₂) (hun : I = I₁ ∪ I₂)
    (hI₁ : I₁.card = 3 * k) (hI₂ : I₂.card = 3 * k) :
    let hsub₁ : I₁ ⊆ I := hun ▸ Finset.subset_union_left
    let hsub₂ : I₂ ⊆ I := hun ▸ Finset.subset_union_right
    (((marginalOn (atMostKDistinctDist n k hn hk) I).map
      (fun v => (fun i : I₁ => v ⟨i.1, hsub₁ i.2⟩, fun j : I₂ => v ⟨j.1, hsub₂ j.2⟩))).map
        (Prod.map (fun v₁ => Finset.univ.image v₁) (fun v₂ => Finset.univ.image v₂))) =
      sampledPairDist n k hn hk := by
  classical
  intro hsub₁ hsub₂
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let e₁ : Fin (3 * k) ≃ I₁ :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hI₁])
  let e₂ : Fin (3 * k) ≃ I₂ :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hI₂])
  let Rest : Finset (Fin n) := Iᶜ
  let Active := (Fin k → Fin n) × (Fin (3 * k) → Fin k) × (Fin (3 * k) → Fin k)
  let Dummy := ↥Rest → Fin k
  let seedEquiv : ((Fin k → Fin n) × (Fin n → Fin k)) ≃ Active × Dummy :=
    { toFun := fun p =>
        ((p.1, (fun a => p.2 (e₁ a).1, fun b => p.2 (e₂ b).1)), fun c => p.2 c.1)
      invFun := fun q =>
        (q.1.1, fun i =>
          if h1 : i ∈ I₁ then q.1.2.1 (e₁.symm ⟨i, h1⟩)
          else if h2 : i ∈ I₂ then q.1.2.2 (e₂.symm ⟨i, h2⟩)
          else
            have hR : i ∈ Rest := by
              simp only [Rest, hun, Finset.mem_compl, Finset.mem_union, not_or]
              exact ⟨h1, h2⟩
            q.2 ⟨i, hR⟩)
      left_inv := fun p => by
        apply Prod.ext
        · rfl
        · funext i
          dsimp only
          by_cases h1 : i ∈ I₁
          · simp [h1, Equiv.apply_symm_apply]
          · by_cases h2 : i ∈ I₂ <;> simp [h1, h2, Equiv.apply_symm_apply]
      right_inv := fun q => by
        apply Prod.ext
        · apply Prod.ext
          · rfl
          · apply Prod.ext
            · funext a
              have ha : (e₁ a).1 ∈ I₁ := (e₁ a).2
              dsimp only
              simp only [ha, ↓reduceDIte]
              have heq : (⟨(e₁ a).1, ha⟩ : I₁) = e₁ a := rfl
              rw [heq, Equiv.symm_apply_apply]
            · funext b
              have hb : (e₂ b).1 ∈ I₂ := (e₂ b).2
              have hnot1 : (e₂ b).1 ∉ I₁ := Finset.disjoint_right.mp hdisj hb
              dsimp only
              simp only [hnot1, ↓reduceDIte, hb]
              have heq : (⟨(e₂ b).1, hb⟩ : I₂) = e₂ b := rfl
              rw [heq, Equiv.symm_apply_apply]
        · funext c
          have hnotI : c.1 ∉ I := Finset.mem_compl.mp c.2
          have hnot1 : c.1 ∉ I₁ := fun h => hnotI (hsub₁ h)
          have hnot2 : c.1 ∉ I₂ := fun h => hnotI (hsub₂ h)
          dsimp only
          simp [hnot1, hnot2] }
  have hfst_unif : (FinProb.unifUniv (Active × Dummy)).map Prod.fst = FinProb.unifUniv Active := by
    ext a
    dsimp only [FinProb.map]
    simp_rw [FinProb.unifUniv_pmf]
    have hfilt : (Finset.univ.filter fun q : Active × Dummy => q.1 = a).card =
        Fintype.card Dummy := by
      refine Finset.card_bij (fun q _ => q.2) (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro q₁ h₁ q₂ h₂ heq
        exact Prod.ext ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm) heq
      · intro d _
        exact ⟨(a, d), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    rw [Finset.sum_const, hfilt, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul]
    have hD : (Fintype.card Dummy : ℝ) ≠ 0 := by positivity
    field_simp
  unfold marginalOn atMostKDistinctDist sampledPairDist
  rw [FinProb.map_map, FinProb.map_map, FinProb.map_map, ← hfst_unif,
    ← FinProb.map_unifUniv_equiv seedEquiv, FinProb.map_map, FinProb.map_map]
  congr 1
  funext p
  dsimp only [Function.comp, Prod.map, restrictVec, evalAtMostKDistinct, evalSampledPair, seedEquiv]
  apply Prod.ext
  · ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ => ⟨e₁.symm i, by simpa using hi⟩,
           fun ⟨a, ha⟩ => ⟨e₁ a, ha⟩⟩
  · ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, hj⟩ => ⟨e₂.symm j, by simpa using hj⟩,
           fun ⟨b, hb⟩ => ⟨e₂ b, hb⟩⟩

/-- Every pair `(X, Y)` in the support of `sampledPairDist n k` satisfies `|X| ≤ k` and `|Y| ≤ k`. -/
theorem sampledPairDist_supp_card_le {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    {p : Finset (Fin n) × Finset (Fin n)}
    (hpos : 0 < (sampledPairDist n k hn hk).pmf p) :
    p.1.card ≤ k ∧ p.2.card ≤ k := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  by_contra hnot
  have hzero : (sampledPairDist n k hn hk).pmf p = 0 := by
    dsimp only [sampledPairDist, FinProb.map]
    refine Finset.sum_eq_zero fun seed hseed => ?_
    have heq : evalSampledPair seed = p := (Finset.mem_filter.mp hseed).2
    have hsub1 : (evalSampledPair seed).1 ⊆ Finset.univ.image seed.1 := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨a, _, rfl⟩
      exact Finset.mem_image.mpr ⟨seed.2.1 a, Finset.mem_univ _, rfl⟩
    have hsub2 : (evalSampledPair seed).2 ⊆ Finset.univ.image seed.1 := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨b, _, rfl⟩
      exact Finset.mem_image.mpr ⟨seed.2.2 b, Finset.mem_univ _, rfl⟩
    have hcard_r : (Finset.univ.image seed.1).card ≤ k :=
      Finset.card_image_le.trans (by simp)
    have hc1 : p.1.card ≤ k := heq ▸ (Finset.card_le_card hsub1).trans hcard_r
    have hc2 : p.2.card ≤ k := heq ▸ (Finset.card_le_card hsub2).trans hcard_r
    exact absurd ⟨hc1, hc2⟩ hnot
  linarith

/-- `S_n`-invariance of `sampledPairDist n k`: permuting `[n]` simultaneously on both components
leaves `E'_{n, k}` invariant. -/
theorem sampledPairDist_perm_invariant {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (σ : Equiv.Perm (Fin n)) :
    (sampledPairDist n k hn hk).map (Prod.map (fun X => X.image ⇑σ) (fun Y => Y.image ⇑σ)) =
      sampledPairDist n k hn hk := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let Seed := (Fin k → Fin n) × (Fin (3 * k) → Fin k) × (Fin (3 * k) → Fin k)
  let eqv : Seed ≃ Seed :=
    { toFun := fun s => (⇑σ ∘ s.1, s.2)
      invFun := fun s => (⇑σ.symm ∘ s.1, s.2)
      left_inv := fun s => by
        apply Prod.ext
        · funext j; exact σ.symm_apply_apply (s.1 j)
        · rfl
      right_inv := fun s => by
        apply Prod.ext
        · funext j; exact σ.apply_symm_apply (s.1 j)
        · rfl }
  unfold sampledPairDist
  rw [FinProb.map_map]
  conv_rhs => rw [← FinProb.map_unifUniv_equiv eqv, FinProb.map_map]
  congr 1
  funext s
  dsimp only [Function.comp, Prod.map, evalSampledPair, eqv]
  apply Prod.ext <;>
    (ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and]; aesop)

/-- Upper bound `Pr_r[(univ.image r).card < q] ≤ (1 / 2) ^ (k / 2)` for `q = (k + 1) / 2`,
`1 ≤ k`, `6 * k ≤ n`. -/
private theorem prob_small_seed_image_le {n k : ℕ} (hk1 : 1 ≤ k) (h6k : 6 * k ≤ n) :
    letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    let q : ℕ := (k + 1) / 2
    (FinProb.unifUniv (Fin k → Fin n)).eventProb
      (Finset.univ.filter fun r : Fin k → Fin n => (Finset.univ.image r).card < q) ≤
        (1 / 2 : ℝ) ^ (k / 2) := by
  intro q
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let d : ℕ := q - 1
  by_cases hd0 : d = 0
  · -- When `d = 0` (`q = 1`), `(univ.image r).card ≥ 1` for every `r` since `1 ≤ k`, so event is `∅`!
    have hemp : (Finset.univ.filter fun r : Fin k → Fin n => (Finset.univ.image r).card < q) = ∅ := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
        Finset.univ_nonempty_iff.mpr ⟨⟨0, hk1⟩⟩
      have hpos : 1 ≤ (Finset.univ.image r).card := Finset.card_pos.mpr (hne.image r)
      dsimp only [d] at hd0
      omega
    rw [hemp]
    unfold FinProb.eventProb
    simp only [Finset.sum_empty]
    positivity
  · have hd_pos : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
    have hd_le_n : d ≤ n := by dsimp only [d, q]; omega
    let BadR := Finset.univ.filter fun r : Fin k → Fin n => (Finset.univ.image r).card < q
    have hBadR_card : BadR.card ≤ Nat.choose n d * d ^ k := by
      let WSets := (Finset.univ : Finset (Fin n)).powersetCard d
      let Slice (W : Finset (Fin n)) : Finset (Fin k → Fin n) :=
        Finset.univ.filter fun r : Fin k → Fin n => ∀ j : Fin k, r j ∈ W
      have hcov : BadR ⊆ WSets.biUnion Slice := by
        intro r hr
        have hle : (Finset.univ.image r).card ≤ d := by
          have hlt : (Finset.univ.image r).card < q := (Finset.mem_filter.mp hr).2
          dsimp only [d]
          omega
        obtain ⟨W, hsub, hWcard⟩ := Finset.exists_superset_card_eq hle
          (by rw [Fintype.card_fin]; exact hd_le_n)
        refine Finset.mem_biUnion.mpr
          ⟨W, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ W, hWcard⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ r, fun j =>
             hsub (Finset.mem_image_of_mem r (Finset.mem_univ j))⟩⟩
      have hSlice_card : ∀ W ∈ WSets, (Slice W).card = d ^ k := by
        intro W hW
        have hWcard : W.card = d := (Finset.mem_powersetCard.mp hW).2
        rw [← Fintype.card_coe]
        let eqv : {r : Fin k → Fin n // r ∈ Slice W} ≃ (Fin k → W) :=
          { toFun := fun r j => ⟨r.1 j, (Finset.mem_filter.mp r.2).2 j⟩
            invFun := fun g =>
              ⟨fun j => (g j).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => (g j).2⟩⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [Fintype.card_congr eqv, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, hWcard]
      calc
        BadR.card ≤ (WSets.biUnion Slice).card := Finset.card_le_card hcov
        _ ≤ ∑ W ∈ WSets, (Slice W).card := Finset.card_biUnion_le
        _ = ∑ _W ∈ WSets, d ^ k := Finset.sum_congr rfl hSlice_card
        _ = Nat.choose n d * d ^ k := by
              rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
                Fintype.card_fin, smul_eq_mul]
    -- Bound `(Nat.choose n d * d ^ k) / n ^ k ≤ (1 / 2) ^ (k / 2)` via `d^d / d! ≤ exp d ≤ 4^d`.
    have hexp1_le4 : Real.exp 1 ≤ 4 := by
      have h1 : (2 / 3 : ℝ) ≤ Real.exp (-(1 / 3 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 3 : ℝ))]
      have hprod : Real.exp (-(1 / 3 : ℝ)) * Real.exp (1 / 3 : ℝ) = 1 := by
        rw [← Real.exp_add]
        norm_num
      have hexp13 : Real.exp (1 / 3 : ℝ) ≤ 3 / 2 := by
        have hm : (2 / 3 : ℝ) * Real.exp (1 / 3 : ℝ) ≤ 1 := by
          nlinarith [Real.exp_pos (1 / 3 : ℝ)]
        linarith
      have hexp1 : Real.exp 1 = (Real.exp (1 / 3 : ℝ)) ^ 3 := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [hexp1]
      calc
        (Real.exp (1 / 3 : ℝ)) ^ 3 ≤ (3 / 2 : ℝ) ^ 3 :=
          pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hexp13 3
        _ ≤ 4 := by norm_num
    have hdd_fac : (d : ℝ) ^ d / (d.factorial : ℝ) ≤ (4 : ℝ) ^ d := by
      have hsingle : (d : ℝ) ^ d / (d.factorial : ℝ) ≤
          ∑ j ∈ Finset.range (d + 1), (d : ℝ) ^ j / (j.factorial : ℝ) :=
        Finset.single_le_sum (f := fun j : ℕ => (d : ℝ) ^ j / (j.factorial : ℝ))
          (fun j _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self d))
      have hsum_exp := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg d) (d + 1)
      have hexp_d : Real.exp (d : ℝ) = (Real.exp 1) ^ d := by
        rw [← Real.exp_nat_mul, mul_one]
      calc
        (d : ℝ) ^ d / (d.factorial : ℝ) ≤ Real.exp (d : ℝ) := hsingle.trans hsum_exp
        _ = (Real.exp 1) ^ d := hexp_d
        _ ≤ (4 : ℝ) ^ d := pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) hexp1_le4 d
    have hch_nd : (Nat.choose n d : ℝ) ≤ (n : ℝ) ^ d / (d.factorial : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast Nat.factorial_pos d), mul_comm]
      have hnat : d.factorial * Nat.choose n d ≤ n ^ d := by
        rw [← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.descFactorial_le_pow n d
      exact_mod_cast hnat
    have hd_lt_k : 2 * d < k := by dsimp only [d, q]; omega
    have hd_le_kd : d ≤ k - d := by omega
    have hk2_le_kd : k / 2 ≤ k - d := by omega
    have hn_pos_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hdn_le : (d : ℝ) / (n : ℝ) ≤ 1 / 12 := by
      rw [div_le_div_iff₀ hn_pos_r (by norm_num)]
      have hnat : (12 : ℝ) * (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 12 * d ≤ n)
      linarith
    unfold FinProb.eventProb
    simp_rw [FinProb.unifUniv_pmf, Fintype.card_fun, Fintype.card_fin]
    rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_pow, ← div_eq_mul_inv]
    calc
      (BadR.card : ℝ) / (n : ℝ) ^ k
          ≤ ((Nat.choose n d : ℝ) * (d : ℝ) ^ k) / (n : ℝ) ^ k := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            exact_mod_cast hBadR_card
      _ ≤ (((n : ℝ) ^ d / (d.factorial : ℝ)) * (d : ℝ) ^ k) / (n : ℝ) ^ k :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hch_nd (by positivity)) (by positivity)
      _ = ((d : ℝ) ^ d / (d.factorial : ℝ)) * ((d : ℝ) / (n : ℝ)) ^ (k - d) := by
            have hpow_d : (d : ℝ) ^ k = (d : ℝ) ^ d * (d : ℝ) ^ (k - d) := by
              rw [← pow_add, Nat.add_sub_of_le (by omega : d ≤ k)]
            have hpow_n : (n : ℝ) ^ k = (n : ℝ) ^ d * (n : ℝ) ^ (k - d) := by
              rw [← pow_add, Nat.add_sub_of_le (by omega : d ≤ k)]
            rw [hpow_d, hpow_n, div_pow]
            have hn0 : (n : ℝ) ^ d ≠ 0 := pow_ne_zero d (ne_of_gt hn_pos_r)
            have hn1 : (n : ℝ) ^ (k - d) ≠ 0 := pow_ne_zero (k - d) (ne_of_gt hn_pos_r)
            have hf0 : (d.factorial : ℝ) ≠ 0 := by
              exact_mod_cast (Nat.factorial_pos d).ne'
            field_simp
      _ ≤ (4 : ℝ) ^ d * (1 / 12 : ℝ) ^ (k - d) :=
            mul_le_mul hdd_fac (pow_le_pow_left₀ (by positivity) hdn_le (k - d))
              (by positivity) (by positivity)
      _ ≤ (4 : ℝ) ^ (k - d) * (1 / 12 : ℝ) ^ (k - d) :=
            mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hd_le_kd) (by positivity)
      _ = (1 / 3 : ℝ) ^ (k - d) := by
            rw [← mul_pow]
            norm_num
      _ ≤ (1 / 2 : ℝ) ^ (k - d) :=
            pow_le_pow_left₀ (by norm_num) (by norm_num) (k - d)
      _ ≤ (1 / 2 : ℝ) ^ (k / 2) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hk2_le_kd

/-- Conditioned on a fixed `r : Fin k → Fin n` and a subset `T ⊆ univ.image r` of size `q`, the
fraction of `jX : Fin (3 * k) → Fin k` missing at least `b` elements of `T` (`1 ≤ b ≤ q`,
`k < 8 * b`) is at most `2 ^ q * (7 / 8) ^ (3 * k)`. -/
private theorem prob_miss_b_of_target_le {n k q b : ℕ} (hn : 0 < n) (hk : 0 < k)
    (r : Fin k → Fin n) (T : Finset (Fin n)) (hT_sub : T ⊆ Finset.univ.image r)
    (hT_card : T.card = q) (hb_le_q : b ≤ q) (h8b : k < 8 * b) :
    letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    (FinProb.unifUniv (Fin (3 * k) → Fin k)).eventProb
      (Finset.univ.filter fun jX : Fin (3 * k) → Fin k =>
        b ≤ (T \ Finset.univ.image (fun a => r (jX a))).card) ≤
      (2 : ℝ) ^ q * (7 / 8 : ℝ) ^ (3 * k) := by
  haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let _ := hn
  let BSets := T.powersetCard b
  let MissB (B : Finset (Fin n)) : Finset (Fin (3 * k) → Fin k) :=
    Finset.univ.filter fun jX : Fin (3 * k) → Fin k => ∀ a : Fin (3 * k), r (jX a) ∉ B
  let BadJX := Finset.univ.filter fun jX : Fin (3 * k) → Fin k =>
    b ≤ (T \ Finset.univ.image (fun a => r (jX a))).card
  have hcov : BadJX ⊆ BSets.biUnion MissB := by
    intro jX hjX
    have hge_b : b ≤ (T \ Finset.univ.image (fun a => r (jX a))).card :=
      (Finset.mem_filter.mp hjX).2
    obtain ⟨B, hB_sub, hB_card⟩ := Finset.exists_subset_card_eq hge_b
    refine Finset.mem_biUnion.mpr
      ⟨B, Finset.mem_powersetCard.mpr ⟨hB_sub.trans Finset.sdiff_subset, hB_card⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a haB => ?_⟩⟩
    have hmem_sdiff := hB_sub haB
    exact (Finset.mem_sdiff.mp hmem_sdiff).2 (Finset.mem_image_of_mem _ (Finset.mem_univ a))
  have hMissB_card : ∀ B ∈ BSets,
      ((MissB B).card : ℝ) / ((k : ℝ) ^ (3 * k)) ≤ (7 / 8 : ℝ) ^ (3 * k) := by
    intro B hB
    rcases Finset.mem_powersetCard.mp hB with ⟨hB_T, hB_card⟩
    let GoodIdx : Finset (Fin k) := Finset.univ.filter fun j : Fin k => r j ∉ B
    let HitIdx : Finset (Fin k) := Finset.univ.filter fun j : Fin k => r j ∈ B
    -- Because `B ⊆ T ⊆ univ.image r`, `B ⊆ HitIdx.image r`, so `b ≤ HitIdx.card`.
    have hB_img : B ⊆ HitIdx.image r := by
      intro y hyB
      rcases Finset.mem_image.mp (hT_sub (hB_T hyB)) with ⟨j, _, rfl⟩
      exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hyB⟩, rfl⟩
    have hb_le_hit : b ≤ HitIdx.card := by
      rw [← hB_card]
      exact (Finset.card_le_card hB_img).trans Finset.card_image_le
    have hpart : GoodIdx.card + HitIdx.card = k := by
      have hcompl : HitIdxᶜ = GoodIdx := by
        ext j; simp [HitIdx, GoodIdx]
      rw [← hcompl, add_comm, Finset.card_add_card_compl, Fintype.card_fin]
    have hGood_le : GoodIdx.card ≤ k - b := by omega
    have hMiss_eq : (MissB B).card = GoodIdx.card ^ (3 * k) := by
      rw [← Fintype.card_coe]
      let eqv : {jX : Fin (3 * k) → Fin k // jX ∈ MissB B} ≃ (Fin (3 * k) → GoodIdx) :=
        { toFun := fun jX a =>
            ⟨jX.1 a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp jX.2).2 a⟩⟩
          invFun := fun g =>
            ⟨fun a => (g a).1,
             Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a => (Finset.mem_filter.mp (g a).2).2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr eqv, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
    have hrat : (GoodIdx.card : ℝ) / (k : ℝ) ≤ 7 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hnat : GoodIdx.card * 8 ≤ 7 * k := by omega
      exact_mod_cast hnat
    rw [hMiss_eq, Nat.cast_pow, ← div_pow]
    exact pow_le_pow_left₀ (by positivity) hrat (3 * k)
  unfold FinProb.eventProb
  simp_rw [FinProb.unifUniv_pmf, Fintype.card_fun, Fintype.card_fin]
  rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_pow, ← div_eq_mul_inv]
  have hBad_le : (BadJX.card : ℝ) ≤ ∑ B ∈ BSets, ((MissB B).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  have hBSets_le : (BSets.card : ℝ) ≤ (2 : ℝ) ^ q := by
    rw [Finset.card_powersetCard, hT_card]
    have hnat : Nat.choose q b ≤ 2 ^ q := by
      rw [← Nat.sum_range_choose q]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hb_le_q))
    exact_mod_cast hnat
  calc
    (BadJX.card : ℝ) / ((k : ℝ) ^ (3 * k))
        ≤ (∑ B ∈ BSets, ((MissB B).card : ℝ)) / ((k : ℝ) ^ (3 * k)) :=
          div_le_div_of_nonneg_right hBad_le (by positivity)
    _ = ∑ B ∈ BSets, (((MissB B).card : ℝ) / ((k : ℝ) ^ (3 * k))) := Finset.sum_div _ _ _
    _ ≤ ∑ _B ∈ BSets, (7 / 8 : ℝ) ^ (3 * k) := Finset.sum_le_sum hMissB_card
    _ = (BSets.card : ℝ) * (7 / 8 : ℝ) ^ (3 * k) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ q * (7 / 8 : ℝ) ^ (3 * k) :=
          mul_le_mul_of_nonneg_right hBSets_le (by positivity)

/-- **`Lemma 12` — Exponential Intersection Tail for `E'_{n, k}` (`Yu & Zhan 2024`, §3.2):**
For all `80 ≤ k` and `6 * k ≤ n`, under `(X, Y) ∼ sampledPairDist n k`,
`Pr[(X ∩ Y).card < k / 4] ≤ 2^{-k / 80}` (and `Pr[(X ∩ Y).card ≥ k / 4] ≥ 1 - 2^{-k / 80}`). -/
theorem yz24_lemma12_sampled_sets_inter_lb {n k : ℕ} (hk80 : 80 ≤ k) (h6k : 6 * k ≤ n) :
    let hn : 0 < n := by omega
    let hk : 0 < k := by omega
    (sampledPairDist n k hn hk).eventProb
      (Finset.univ.filter fun p => (p.1 ∩ p.2).card < k / 4) ≤
        (2 : ℝ) ^ (-(k : ℝ) / 80) ∧
    1 - (2 : ℝ) ^ (-(k : ℝ) / 80) ≤
      (sampledPairDist n k hn hk).eventProb
        (Finset.univ.filter fun p => k / 4 ≤ (p.1 ∩ p.2).card) := by
  intro hn hk
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let BadPair := Finset.univ.filter fun p : Finset (Fin n) × Finset (Fin n) =>
    (p.1 ∩ p.2).card < k / 4
  let GoodPair := Finset.univ.filter fun p : Finset (Fin n) × Finset (Fin n) =>
    k / 4 ≤ (p.1 ∩ p.2).card
  have hcompl_prob :
      (sampledPairDist n k hn hk).eventProb BadPair +
        (sampledPairDist n k hn hk).eventProb GoodPair = 1 := by
    have hc : BadPairᶜ = GoodPair := by
      ext p; simp [BadPair, GoodPair]
    unfold FinProb.eventProb
    rw [← hc, Finset.sum_add_sum_compl, (sampledPairDist n k hn hk).sum_one]
  suffices hbad_le : (sampledPairDist n k hn hk).eventProb BadPair ≤ (2 : ℝ) ^ (-(k : ℝ) / 80) by
    exact ⟨hbad_le, by linarith⟩
  -- Express `eventProb BadPair` over the uniform seed space `Seed = RSpace × JSpace × JSpace`.
  let RSpace := Fin k → Fin n
  let JSpace := Fin (3 * k) → Fin k
  let Seed := RSpace × JSpace × JSpace
  have hpull :
      (sampledPairDist n k hn hk).eventProb BadPair =
        (FinProb.unifUniv Seed).eventProb
          (Finset.univ.filter fun s : Seed => evalSampledPair s ∈ BadPair) := by
    unfold sampledPairDist FinProb.eventProb FinProb.map
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ.filter fun s : Seed => evalSampledPair s ∈ BadPair)
      (t := BadPair) (g := evalSampledPair)
      (fun s hs => (Finset.mem_filter.mp hs).2) (FinProb.unifUniv Seed).pmf
    rw [← hfib]
    refine Finset.sum_congr rfl fun p hp => ?_
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun heq => ⟨heq ▸ hp, heq⟩, fun ⟨_, heq⟩ => heq⟩
  rw [hpull]
  let q : ℕ := (k + 1) / 2
  let a : ℕ := (q - k / 4) / 2
  let b : ℕ := a + 1
  have hb_le_q : b ≤ q := by dsimp only [b, a, q]; omega
  have h8b : k < 8 * b := by dsimp only [b, a, q]; omega
  have hq2a : k / 4 ≤ q - 2 * a := by dsimp only [a, q]; omega
  -- Bound seed failure fiberwise over `r : RSpace`.
  have hper_r : ∀ r : RSpace,
      ((Finset.univ.filter fun jj : JSpace × JSpace =>
          evalSampledPair (r, jj) ∈ BadPair).card : ℝ) /
        (((k : ℝ) ^ (3 * k)) * ((k : ℝ) ^ (3 * k))) ≤
      (if (Finset.univ.image r).card < q then (1 : ℝ) else 0) +
        2 * (2 : ℝ) ^ q * (7 / 8 : ℝ) ^ (3 * k) := by
    intro r
    by_cases hsmall : (Finset.univ.image r).card < q
    · simp only [hsmall, ↓reduceIte]
      have hle1 :
          ((Finset.univ.filter fun jj : JSpace × JSpace =>
              evalSampledPair (r, jj) ∈ BadPair).card : ℝ) /
            (((k : ℝ) ^ (3 * k)) * ((k : ℝ) ^ (3 * k))) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have hnat : (Finset.univ.filter fun jj : JSpace × JSpace =>
            evalSampledPair (r, jj) ∈ BadPair).card ≤ Fintype.card (JSpace × JSpace) :=
          Finset.card_le_univ _
        rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hnat
        exact_mod_cast hnat
      have hpos_rhs : (0 : ℝ) ≤ 2 * (2 : ℝ) ^ q * (7 / 8 : ℝ) ^ (3 * k) := by positivity
      linarith
    · simp only [hsmall, ↓reduceIte, zero_add]
      have hge_q : q ≤ (Finset.univ.image r).card := Nat.le_of_not_lt hsmall
      obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hge_q
      let BadJ := Finset.univ.filter fun j : JSpace =>
        b ≤ (T \ Finset.univ.image (fun idx => r (j idx))).card
      -- If `jj.1 ∉ BadJ` and `jj.2 ∉ BadJ`, then `|(X ∩ Y) ∩ T| ≥ q - 2 * a ≥ k / 4`!
      have hsub_union :
          (Finset.univ.filter fun jj : JSpace × JSpace =>
            evalSampledPair (r, jj) ∈ BadPair) ⊆
          (BadJ ×ˢ Finset.univ) ∪ (Finset.univ ×ˢ BadJ) := by
        intro jj hjj
        by_contra hnot_u
        simp only [Finset.mem_union, Finset.mem_product, Finset.mem_univ, and_true, true_and,
          not_or] at hnot_u
        rcases hnot_u with ⟨h1, h2⟩
        let X := Finset.univ.image (fun idx : Fin (3 * k) => r (jj.1 idx))
        let Y := Finset.univ.image (fun idx : Fin (3 * k) => r (jj.2 idx))
        have hdX : (T \ X).card ≤ a := by
          have hn1 : ¬(b ≤ (T \ X).card) := fun h =>
            h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          dsimp only [b] at hn1
          omega
        have hdY : (T \ Y).card ≤ a := by
          have hn2 : ¬(b ≤ (T \ Y).card) := fun h =>
            h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          dsimp only [b] at hn2
          omega
        have hT_cov : T ⊆ ((X ∩ Y) ∩ T) ∪ ((T \ X) ∪ (T \ Y)) := by
          intro y hyT
          by_cases hyX : y ∈ X
          · by_cases hyY : y ∈ Y
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hyX, hyY⟩, hyT⟩)
            · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hyT, hyY⟩))
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hyT, hyX⟩))
        have hq_le_sum : q ≤ ((X ∩ Y) ∩ T).card + (T \ X).card + (T \ Y).card := by
          have hc1 : q ≤ (((X ∩ Y) ∩ T) ∪ ((T \ X) ∪ (T \ Y))).card :=
            hT_card ▸ Finset.card_le_card hT_cov
          have hc2 := Finset.card_union_le ((X ∩ Y) ∩ T) ((T \ X) ∪ (T \ Y))
          have hc3 := Finset.card_union_le (T \ X) (T \ Y)
          omega
        have hinter_ge : k / 4 ≤ (X ∩ Y).card := by
          have hsub_XY : (X ∩ Y) ∩ T ⊆ X ∩ Y := Finset.inter_subset_left
          have hc_XY : ((X ∩ Y) ∩ T).card ≤ (X ∩ Y).card := Finset.card_le_card hsub_XY
          omega
        have hbad : (X ∩ Y).card < k / 4 := (Finset.mem_filter.mp (Finset.mem_filter.mp hjj).2).2
        omega
      have hBadJ_prob := prob_miss_b_of_target_le hn hk r T hT_sub hT_card hb_le_q h8b
      unfold FinProb.eventProb at hBadJ_prob
      simp_rw [FinProb.unifUniv_pmf, Fintype.card_fun, Fintype.card_fin] at hBadJ_prob
      rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_pow, ← div_eq_mul_inv] at hBadJ_prob
      have hcard_u :
          ((Finset.univ.filter fun jj : JSpace × JSpace =>
            evalSampledPair (r, jj) ∈ BadPair).card : ℝ) ≤
          2 * (BadJ.card : ℝ) * ((k : ℝ) ^ (3 * k)) := by
        have hnat :
            (Finset.univ.filter fun jj : JSpace × JSpace =>
              evalSampledPair (r, jj) ∈ BadPair).card ≤
            2 * BadJ.card * k ^ (3 * k) := by
          calc
            (Finset.univ.filter fun jj : JSpace × JSpace =>
                evalSampledPair (r, jj) ∈ BadPair).card
                ≤ ((BadJ ×ˢ (Finset.univ : Finset JSpace)) ∪
                    ((Finset.univ : Finset JSpace) ×ˢ BadJ)).card :=
                  Finset.card_le_card hsub_union
            _ ≤ (BadJ ×ˢ (Finset.univ : Finset JSpace)).card +
                  ((Finset.univ : Finset JSpace) ×ˢ BadJ).card :=
                  Finset.card_union_le _ _
            _ = 2 * BadJ.card * k ^ (3 * k) := by
                  rw [Finset.card_product, Finset.card_product, Finset.card_univ,
                    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
                  ring
        exact_mod_cast hnat
      calc
        ((Finset.univ.filter fun jj : JSpace × JSpace =>
            evalSampledPair (r, jj) ∈ BadPair).card : ℝ) /
          (((k : ℝ) ^ (3 * k)) * ((k : ℝ) ^ (3 * k)))
            ≤ (2 * (BadJ.card : ℝ) * ((k : ℝ) ^ (3 * k))) /
                (((k : ℝ) ^ (3 * k)) * ((k : ℝ) ^ (3 * k))) :=
              div_le_div_of_nonneg_right hcard_u (by positivity)
        _ = 2 * ((BadJ.card : ℝ) / ((k : ℝ) ^ (3 * k))) := by
              have hk0 : (k : ℝ) ^ (3 * k) ≠ 0 := by positivity
              field_simp
        _ ≤ 2 * ((2 : ℝ) ^ q * (7 / 8 : ℝ) ^ (3 * k)) :=
              mul_le_mul_of_nonneg_left hBadJ_prob (by norm_num)
        _ = 2 * (2 : ℝ) ^ q * (7 / 8 : ℝ) ^ (3 * k) := by ring
  -- Average `hper_r` over `r ∈ RSpace` and close with `(9 / 10) ^ 40 < 1 / 64`.
  unfold FinProb.eventProb
  simp_rw [FinProb.unifUniv_pmf]
  have hcard_Seed : (Fintype.card Seed : ℝ) =
      ((n : ℝ) ^ k) * (((k : ℝ) ^ (3 * k)) * ((k : ℝ) ^ (3 * k))) := by
    dsimp only [Seed, RSpace, JSpace]
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    push_cast
    ring
  rw [Finset.sum_const, nsmul_eq_mul, hcard_Seed, ← div_eq_mul_inv]
  have hsum_r :
      ((Finset.univ.filter fun s : Seed => evalSampledPair s ∈ BadPair).card : ℝ) =
        ∑ r : RSpace,
          ((Finset.univ.filter fun jj : JSpace × JSpace =>
            evalSampledPair (r, jj) ∈ BadPair).card : ℝ) := by
    rw [← Nat.cast_sum]
    congr 1
    simp_rw [Finset.card_filter]
    rw [Fintype.sum_prod_type]
  have hprob_total :
      ((Finset.univ.filter fun s : Seed => evalSampledPair s ∈ BadPair).card : ℝ) /
        (((n : ℝ) ^ k) * (((k : ℝ) ^ (3 * k)) * ((k : ℝ) ^ (3 * k)))) ≤
      (1 / 2 : ℝ) ^ (k / 2) + 2 * (2 : ℝ) ^ q * (7 / 8 : ℝ) ^ (3 * k) := by
    rw [hsum_r, mul_comm ((n : ℝ) ^ k), div_mul_eq_div_div, div_eq_inv_mul, Finset.sum_div,
      Finset.mul_sum]
    have h1 :
        ∑ r : RSpace, ((n : ℝ) ^ k)⁻¹ *
          (((Finset.univ.filter fun jj : JSpace × JSpace =>
              evalSampledPair (r, jj) ∈ BadPair).card : ℝ) /
            (((k : ℝ) ^ (3 * k)) * ((k : ℝ) ^ (3 * k)))) ≤
        ∑ r : RSpace, ((n : ℝ) ^ k)⁻¹ *
          ((if (Finset.univ.image r).card < q then (1 : ℝ) else 0) +
            2 * (2 : ℝ) ^ q * (7 / 8 : ℝ) ^ (3 * k)) :=
      Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hper_r r) (by positivity)
    refine h1.trans ?_
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
    have hn0 : (n : ℝ) ^ k ≠ 0 := by positivity
    have hconst_r : ((n : ℝ) ^ k) * (((n : ℝ) ^ k)⁻¹ * (2 * (2 : ℝ) ^ q * (7 / 8 : ℝ) ^ (3 * k))) =
        2 * (2 : ℝ) ^ q * (7 / 8 : ℝ) ^ (3 * k) := by field_simp
    rw [hconst_r]
    have hsmall_r := prob_small_seed_image_le (by omega : 1 ≤ k) h6k
    dsimp only at hsmall_r
    unfold FinProb.eventProb at hsmall_r
    simp_rw [FinProb.unifUniv_pmf, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at hsmall_r
    have heq_small :
        (∑ r : RSpace, ((n : ℝ) ^ k)⁻¹ *
          (if (Finset.univ.image r).card < q then (1 : ℝ) else 0)) =
        ∑ r ∈ Finset.univ.filter (fun r : RSpace => (Finset.univ.image r).card < q),
          ((n : ℝ) ^ k)⁻¹ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs <;> ring
    rw [heq_small]
    exact add_le_add hsmall_r le_rfl
  refine hprob_total.trans ?_
  -- Bound `(1/2)^(k/2) + 2 * 2^q * (7/8)^(3k) ≤ 2^{-k / 80}` via `w = k / 80 ≥ 1`, `u = k / 2 ≥ 40 w`.
  let w : ℕ := k / 80
  let u : ℕ := k / 2
  have hw1 : 1 ≤ w := by dsimp only [w]; omega
  have hu_ge : 40 * w ≤ u := by dsimp only [u, w]; omega
  have hq_le_u1 : q ≤ u + 1 := by dsimp only [q, u]; omega
  have h6u_le_3k : 6 * u ≤ 3 * k := by dsimp only [u]; omega
  have hterm1 : (1 / 2 : ℝ) ^ u ≤ (1 / 2 : ℝ) ^ (w + 2) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hterm2 : 2 * (2 : ℝ) ^ q * (7 / 8 : ℝ) ^ (3 * k) ≤ (1 / 2 : ℝ) ^ (w + 2) := by
    have h2q : (2 : ℝ) ^ q ≤ 2 * (2 : ℝ) ^ u := by
      calc
        (2 : ℝ) ^ q ≤ (2 : ℝ) ^ (u + 1) :=
          pow_le_pow_right₀ (by norm_num) hq_le_u1
        _ = 2 * (2 : ℝ) ^ u := pow_succ' _ _
    have h78 : (7 / 8 : ℝ) ^ (3 * k) ≤ ((7 / 8 : ℝ) ^ 6) ^ u := by
      rw [← pow_mul]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h6u_le_3k
    have h2_78 : 2 * (7 / 8 : ℝ) ^ 6 ≤ 9 / 10 := by norm_num
    have h9_10_40 : (9 / 10 : ℝ) ^ 40 ≤ 1 / 64 := by
      have h10 : (9 / 10 : ℝ) ^ 10 ≤ 7 / 20 := by norm_num
      have h4 : (7 / 20 : ℝ) ^ 4 ≤ 1 / 64 := by norm_num
      calc
        (9 / 10 : ℝ) ^ 40 = ((9 / 10 : ℝ) ^ 10) ^ 4 := by ring
        _ ≤ (7 / 20 : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) h10 4
        _ ≤ 1 / 64 := h4
    calc
      2 * (2 : ℝ) ^ q * (7 / 8 : ℝ) ^ (3 * k)
          ≤ 2 * (2 * (2 : ℝ) ^ u) * ((7 / 8 : ℝ) ^ 6) ^ u := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left h2q (by norm_num)) h78
              (by positivity) (by positivity)
      _ = 4 * (2 * (7 / 8 : ℝ) ^ 6) ^ u := by
            rw [mul_pow]
            ring
      _ ≤ 4 * (9 / 10 : ℝ) ^ u :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2_78 u) (by norm_num)
      _ ≤ 4 * (9 / 10 : ℝ) ^ (40 * w) :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one (by norm_num) (by norm_num) hu_ge) (by norm_num)
      _ = 4 * ((9 / 10 : ℝ) ^ 40) ^ w := by rw [pow_mul]
      _ ≤ 4 * (1 / 64 : ℝ) ^ w :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h9_10_40 w) (by norm_num)
      _ = (1 / 2 : ℝ) ^ (6 * w - 2) := by
            obtain ⟨r, hr⟩ : ∃ r, w = r + 1 := Nat.exists_eq_add_of_le' hw1
            rw [hr, show 6 * (r + 1) - 2 = 4 + 6 * r by omega,
              pow_succ (1 / 64 : ℝ) r, pow_add (1 / 2 : ℝ) 4 (6 * r),
              pow_mul (1 / 2 : ℝ) 6 r]
            norm_num
            ring
      _ ≤ (1 / 2 : ℝ) ^ (w + 2) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hsum_w : (1 / 2 : ℝ) ^ (w + 2) + (1 / 2 : ℝ) ^ (w + 2) = (2 : ℝ) ^ (-((w + 1 : ℕ) : ℝ)) := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast,
      show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, inv_pow, pow_succ]
    field_simp
    ring
  have hexp_le : -((w + 1 : ℕ) : ℝ) ≤ -(k : ℝ) / 80 := by
    have hnat : k ≤ 80 * (w + 1) := by dsimp only [w]; omega
    have hr : (k : ℝ) ≤ 80 * ((w + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  calc
    (1 / 2 : ℝ) ^ u + 2 * (2 : ℝ) ^ q * (7 / 8 : ℝ) ^ (3 * k)
        ≤ (1 / 2 : ℝ) ^ (w + 2) + (1 / 2 : ℝ) ^ (w + 2) := add_le_add hterm1 hterm2
    _ = (2 : ℝ) ^ (-((w + 1 : ℕ) : ℝ)) := hsum_w
    _ ≤ (2 : ℝ) ^ (-(k : ℝ) / 80) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le

/-- Local conditional `m`-subset law `subKSetDist k Z₀ X`: if `m ≤ |X| ≤ k`, draws a uniformly
random size-`m` subset of `X`; otherwise returns `Z₀`. -/
noncomputable def subKSetDist {n m : ℕ} (k : ℕ) (Z₀ : KSet n m) (X : Finset (Fin n)) :
    FinProb (KSet n m) :=
  let SubX : Finset (KSet n m) := Finset.univ.filter fun Z : KSet n m => Z.1 ⊆ X
  if h : m ≤ X.card ∧ X.card ≤ k then
    FinProb.unifSet SubX (by
      obtain ⟨A, hAX, hAcard⟩ := Finset.exists_subset_card_eq h.1
      exact ⟨⟨A, hAcard⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAX⟩⟩)
  else
    FinProb.point Z₀

private theorem card_filter_sub_kSet {n m : ℕ} (X : Finset (Fin n)) :
    (Finset.univ.filter fun Z : KSet n m => Z.1 ⊆ X).card = Nat.choose X.card m := by
  rw [← Finset.card_powersetCard m X]
  refine Finset.card_bij (fun Z _ => Z.1) ?_ ?_ ?_
  · intro Z hZ
    exact Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp hZ).2, Z.2⟩
  · intro Z₁ _ Z₂ _ h
    exact Subtype.ext h
  · intro A hA
    rcases Finset.mem_powersetCard.mp hA with ⟨hAX, hAcard⟩
    exact ⟨⟨A, hAcard⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAX⟩, rfl⟩

/-- Zero-communication two-party subsampling operator `Φ_k(Q)`: given `(X, Y) ∼ Q`, Alice and Bob
independently apply `subKSetDist k Z₀` to `X` and `Y`. -/
noncomputable def subsamplePairChannel {n m : ℕ} (k : ℕ) (Z₀ : KSet n m)
    (Q : FinProb (Finset (Fin n) × Finset (Fin n))) :
    FinProb (KSet n m × KSet n m) :=
  Q.mix fun p => (subKSetDist k Z₀ p.1).prod (subKSetDist k Z₀ p.2)

private def liftTwoPartySampTree {RA RB UA UB α β α' β' : Type*}
    (gA : α → UA → α') (gB : β → UB → β') :
    TwoPartySampTree RA RB α β → TwoPartySampTree (RA × UA) (RB × UB) α' β'
  | .leaf outA outB => .leaf (fun pA => gA (outA pA.1) pA.2) (fun pB => gB (outB pB.1) pB.2)
  | .aliceBit bit next => .aliceBit (fun pA => bit pA.1) (fun b => liftTwoPartySampTree gA gB (next b))
  | .bobBit bit next => .bobBit (fun pB => bit pB.1) (fun b => liftTwoPartySampTree gA gB (next b))

private theorem liftTwoPartySampTree_depth {RA RB UA UB α β α' β' : Type*}
    (gA : α → UA → α') (gB : β → UB → β') (T : TwoPartySampTree RA RB α β) :
    (liftTwoPartySampTree gA gB T).depth = T.depth := by
  induction T with
  | leaf _ _ => rfl
  | aliceBit _ _ ih => simp [liftTwoPartySampTree, TwoPartySampTree.depth, ih]
  | bobBit _ _ ih => simp [liftTwoPartySampTree, TwoPartySampTree.depth, ih]

private theorem liftTwoPartySampTree_eval {RA RB UA UB α β α' β' : Type*}
    (gA : α → UA → α') (gB : β → UB → β') (T : TwoPartySampTree RA RB α β)
    (pA : RA × UA) (pB : RB × UB) :
    (liftTwoPartySampTree gA gB T).eval pA pB =
      (gA (T.eval pA.1 pB.1).1 pA.2, gB (T.eval pA.1 pB.1).2 pB.2) := by
  induction T with
  | leaf _ _ => rfl
  | aliceBit bit _ ih => exact ih (bit pA.1)
  | bobBit bit _ ih => exact ih (bit pB.1)

/-- Zero-communication compilation of `subsamplePairChannel` inside `HasTwoPartySampCost`:
if `T` samples `Q` within `ε` using `≤ c` bits, then augmenting each party's private randomness
by `Fin L_k` (`L_k = ∏_{r=m}^k C(r, m)`) samples `subsamplePairChannel k Z₀ Q` with **exact**
same bit-depth `≤ c` and distance `0` to `subsamplePairChannel k Z₀ Q`! -/
theorem hasTwoPartySampCost_subsamplePairChannel {n m k c : ℕ} {ε : ℝ}
    (Z₀ : KSet n m) {Q : FinProb (Finset (Fin n) × Finset (Fin n))}
    (h : HasTwoPartySampCost Q ε c) :
    HasTwoPartySampCost (subsamplePairChannel k Z₀ Q) ε c := by
  rcases h with ⟨RA, RB, hFA, hFB, coinA, coinB, T, hTdep, hTtv⟩
  letI := hFA
  letI := hFB
  let L_k : ℕ := ∏ r ∈ Finset.Icc m k, Nat.choose r m
  have hLk_pos : 0 < L_k := Finset.prod_pos fun r hr =>
    Nat.choose_pos (Finset.mem_Icc.mp hr).1
  haveI : Nonempty (Fin L_k) := ⟨⟨0, hLk_pos⟩⟩
  let detSub (X : Finset (Fin n)) (u : Fin L_k) : KSet n m :=
    let SubX : Finset (KSet n m) := Finset.univ.filter fun Z : KSet n m => Z.1 ⊆ X
    if hX : m ≤ X.card ∧ X.card ≤ k then
      let d := SubX.card
      have hd_pos : 0 < d := by
        dsimp only [d, SubX]
        rw [card_filter_sub_kSet]
        exact Nat.choose_pos hX.1
      let eSub : Fin d ≃ SubX := Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe])
      (eSub ⟨u.1 % d, Nat.mod_lt u.1 hd_pos⟩).1
    else Z₀
  have hdetSub_law : ∀ X : Finset (Fin n),
      (FinProb.unifUniv (Fin L_k)).map (detSub X) = subKSetDist k Z₀ X := by
    intro X
    ext Z
    by_cases hX : m ≤ X.card ∧ X.card ≤ k
    · let SubX : Finset (KSet n m) := Finset.univ.filter fun W : KSet n m => W.1 ⊆ X
      let d := SubX.card
      have hd_eq : d = Nat.choose X.card m := card_filter_sub_kSet X
      have hd_pos : 0 < d := hd_eq ▸ Nat.choose_pos hX.1
      have hd_dvd : d ∣ L_k := by
        rw [hd_eq]
        exact Finset.dvd_prod_of_mem (fun r => Nat.choose r m) (Finset.mem_Icc.mpr hX)
      obtain ⟨q, hLk_eq⟩ := hd_dvd
      have hq_pos : 0 < q := by
        by_contra hq0
        have h0 : q = 0 := by omega
        rw [h0, mul_zero] at hLk_eq
        omega
      let eSub : Fin d ≃ SubX := Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe])
      have hdet_eq : ∀ u : Fin L_k, detSub X u = (eSub ⟨u.1 % d, Nat.mod_lt u.1 hd_pos⟩).1 := by
        intro u
        dsimp only [detSub]
        simp [hX, SubX, d, eSub]
      have hsub_pmf : ∀ W : KSet n m,
          (subKSetDist k Z₀ X).pmf W = if W ∈ SubX then (d : ℝ)⁻¹ else 0 := fun W => by
        unfold subKSetDist
        simp [hX, FinProb.unifSet, SubX, d]
      rw [hsub_pmf Z]
      dsimp only [FinProb.map]
      simp_rw [FinProb.unifUniv_pmf, Fintype.card_fin, hdet_eq]
      by_cases hZ : Z ∈ SubX
      · rw [ite_true_of hZ]
        let idxZ : Fin d := eSub.symm ⟨Z, hZ⟩
        have hfilt_card :
            (Finset.univ.filter fun u : Fin L_k =>
              (eSub ⟨u.1 % d, Nat.mod_lt u.1 hd_pos⟩).1 = Z).card = q := by
          have hiff : ∀ u : Fin L_k,
              (eSub ⟨u.1 % d, Nat.mod_lt u.1 hd_pos⟩).1 = Z ↔ u.1 % d = idxZ.1 := by
            intro u
            constructor
            · intro heq
              have hsub_eq : eSub ⟨u.1 % d, Nat.mod_lt u.1 hd_pos⟩ = ⟨Z, hZ⟩ := Subtype.ext heq
              have hfin_eq : (⟨u.1 % d, Nat.mod_lt u.1 hd_pos⟩ : Fin d) = idxZ := by
                dsimp only [idxZ]
                rw [← hsub_eq, eSub.symm_apply_apply]
              exact congrArg Fin.val hfin_eq
            · intro hmod
              have hfin_eq : (⟨u.1 % d, Nat.mod_lt u.1 hd_pos⟩ : Fin d) = idxZ := Fin.ext hmod
              rw [hfin_eq]
              dsimp only [idxZ]
              rw [eSub.apply_symm_apply]
          simp_rw [hiff]
          rw [← Fintype.card_fin q, ← Finset.card_univ]
          refine Finset.card_bij
            (fun (u : Fin L_k) _ => (⟨u.1 / d, by
              have hlt : u.1 < d * q := hLk_eq ▸ u.2
              exact (Nat.div_lt_iff_lt_mul hd_pos).mpr (by linarith)⟩ : Fin q))
            (fun _ _ => Finset.mem_univ _) ?_ ?_
          · intro u₁ h₁ u₂ h₂ heq
            have hdiv : u₁.1 / d = u₂.1 / d := congrArg Fin.val heq
            have hm₁ : u₁.1 % d = idxZ.1 := (Finset.mem_filter.mp h₁).2
            have hm₂ : u₂.1 % d = idxZ.1 := (Finset.mem_filter.mp h₂).2
            apply Fin.ext
            rw [← Nat.div_add_mod u₁.1 d, ← Nat.div_add_mod u₂.1 d, hdiv, hm₁, hm₂]
          · intro j _
            have hlt : d * j.1 + idxZ.1 < L_k := by
              have hj_lt : j.1 + 1 ≤ q := j.2
              have hi_lt : idxZ.1 < d := idxZ.2
              nlinarith
            refine ⟨⟨d * j.1 + idxZ.1, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt idxZ.2]
            · apply Fin.ext
              dsimp only
              rw [add_comm, mul_comm d j.1, Nat.add_mul_div_right _ _ hd_pos,
                Nat.div_eq_zero_iff.mpr (Or.inr idxZ.2), zero_add]
        rw [Finset.sum_const, hfilt_card, nsmul_eq_mul, hLk_eq, Nat.cast_mul]
        have hd0 : (d : ℝ) ≠ 0 := by positivity
        have hq0 : (q : ℝ) ≠ 0 := by positivity
        change (q : ℝ) * ((d : ℝ) * (q : ℝ))⁻¹ = (d : ℝ)⁻¹
        field_simp
      · rw [ite_false_of hZ]
        refine Finset.sum_eq_zero fun u hu => ?_
        have heq : (eSub ⟨u.1 % d, Nat.mod_lt u.1 hd_pos⟩).1 = Z := (Finset.mem_filter.mp hu).2
        exact absurd (heq ▸ (eSub _).2) hZ
    · have hsub_neg : subKSetDist k Z₀ X = FinProb.point Z₀ := by
        unfold subKSetDist
        simp [hX]
      have hdet_neg : ∀ u : Fin L_k, detSub X u = Z₀ := fun u => by
        dsimp only [detSub]
        simp [hX]
      rw [hsub_neg]
      dsimp only [FinProb.map, FinProb.point]
      simp_rw [hdet_neg]
      by_cases hZ : Z₀ = Z
      · subst hZ
        rw [ite_true_of rfl]
        simpa using (FinProb.unifUniv (Fin L_k)).sum_one
      · have hZ' : Z ≠ Z₀ := Ne.symm hZ
        rw [ite_false_of hZ']
        refine Finset.sum_eq_zero fun u hu => ?_
        exact absurd (Finset.mem_filter.mp hu).2 hZ
  let coinA' := coinA.prod (FinProb.unifUniv (Fin L_k))
  let coinB' := coinB.prod (FinProb.unifUniv (Fin L_k))
  let T' := liftTwoPartySampTree detSub detSub T
  refine ⟨RA × Fin L_k, RB × Fin L_k, inferInstance, inferInstance, coinA', coinB', T',
    (liftTwoPartySampTree_depth detSub detSub T).symm ▸ hTdep, ?_⟩
  have hout_eq :
      T'.outDist coinA' coinB' =
        subsamplePairChannel k Z₀ (T.outDist coinA coinB) := by
    classical
    ext z
    unfold TwoPartySampTree.outDist subsamplePairChannel FinProb.mix
    have hprod_map : ∀ p : Finset (Fin n) × Finset (Fin n),
        ((subKSetDist k Z₀ p.1).prod (subKSetDist k Z₀ p.2)).pmf z =
          ∑ u : Fin L_k × Fin L_k,
            (if (detSub p.1 u.1, detSub p.2 u.2) = z then
              (FinProb.unifUniv (Fin L_k)).pmf u.1 * (FinProb.unifUniv (Fin L_k)).pmf u.2
            else 0) := by
      intro p
      rw [← hdetSub_law p.1, ← hdetSub_law p.2]
      dsimp only [FinProb.prod, FinProb.map]
      rw [Finset.sum_mul, Fintype.sum_prod_type]
      simp_rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun uA _ => ?_
      by_cases h1 : detSub p.1 uA = z.1
      · rw [ite_true_of h1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun uB _ => ?_
        by_cases h2 : detSub p.2 uB = z.2
        · have heq : (detSub p.1 uA, detSub p.2 uB) = z := Prod.ext h1 h2
          rw [ite_true_of h2, ite_true_of heq]
        · have hne : (detSub p.1 uA, detSub p.2 uB) ≠ z := fun h => h2 (congrArg Prod.snd h)
          rw [ite_false_of h2, ite_false_of hne, mul_zero]
      · rw [ite_false_of h1]
        symm
        refine Finset.sum_eq_zero fun uB _ => ?_
        have hne : (detSub p.1 uA, detSub p.2 uB) ≠ z := fun h => h1 (congrArg Prod.fst h)
        rw [ite_false_of hne]
    simp_rw [hprod_map]
    dsimp only [FinProb.map, FinProb.prod, coinA', coinB']
    have hrhs :
        (∑ x : Finset (Fin n) × Finset (Fin n),
          (∑ r ∈ Finset.univ.filter (fun r : RA × RB => T.eval r.1 r.2 = x),
            coinA.pmf r.1 * coinB.pmf r.2) *
          ∑ u : Fin L_k × Fin L_k,
            if (detSub x.1 u.1, detSub x.2 u.2) = z then
              (FinProb.unifUniv (Fin L_k)).pmf u.1 * (FinProb.unifUniv (Fin L_k)).pmf u.2
            else 0) =
        ∑ r : RA × RB, ∑ u : Fin L_k × Fin L_k,
          if (detSub (T.eval r.1 r.2).1 u.1, detSub (T.eval r.1 r.2).2 u.2) = z then
            (coinA.pmf r.1 * (FinProb.unifUniv (Fin L_k)).pmf u.1) *
              (coinB.pmf r.2 * (FinProb.unifUniv (Fin L_k)).pmf u.2)
          else 0 := by
      simp_rw [Finset.sum_mul]
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset (RA × RB)))
        (t := (Finset.univ : Finset (Finset (Fin n) × Finset (Fin n))))
        (g := fun r : RA × RB => T.eval r.1 r.2)
        (fun _ _ => Finset.mem_univ _)
        (fun r : RA × RB =>
          (coinA.pmf r.1 * coinB.pmf r.2) *
          ∑ u : Fin L_k × Fin L_k,
            if (detSub (T.eval r.1 r.2).1 u.1, detSub (T.eval r.1 r.2).2 u.2) = z then
              (FinProb.unifUniv (Fin L_k)).pmf u.1 * (FinProb.unifUniv (Fin L_k)).pmf u.2
            else 0)
      have hcongr_x :
          (∑ x : Finset (Fin n) × Finset (Fin n),
            ∑ r ∈ Finset.univ.filter (fun r : RA × RB => T.eval r.1 r.2 = x),
              coinA.pmf r.1 * coinB.pmf r.2 *
              ∑ u : Fin L_k × Fin L_k,
                if (detSub x.1 u.1, detSub x.2 u.2) = z then
                  (FinProb.unifUniv (Fin L_k)).pmf u.1 * (FinProb.unifUniv (Fin L_k)).pmf u.2
                else 0) =
          (∑ x : Finset (Fin n) × Finset (Fin n),
            ∑ r ∈ Finset.univ.filter (fun r : RA × RB => T.eval r.1 r.2 = x),
              (coinA.pmf r.1 * coinB.pmf r.2) *
              ∑ u : Fin L_k × Fin L_k,
                if (detSub (T.eval r.1 r.2).1 u.1, detSub (T.eval r.1 r.2).2 u.2) = z then
                  (FinProb.unifUniv (Fin L_k)).pmf u.1 * (FinProb.unifUniv (Fin L_k)).pmf u.2
                else 0) := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun r hr => ?_
        rw [(Finset.mem_filter.mp hr).2]
      rw [hcongr_x, hfib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      split_ifs <;> ring
    rw [hrhs, Finset.sum_filter]
    let eqv : ((RA × Fin L_k) × (RB × Fin L_k)) ≃ (RA × RB) × (Fin L_k × Fin L_k) :=
      { toFun := fun q => ((q.1.1, q.2.1), (q.1.2, q.2.2))
        invFun := fun q => ((q.1.1, q.2.1), (q.1.2, q.2.2))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.sum_equiv eqv _
      (fun q =>
        if (detSub (T.eval q.1.1 q.1.2).1 q.2.1, detSub (T.eval q.1.1 q.1.2).2 q.2.2) = z then
          (coinA.pmf q.1.1 * (FinProb.unifUniv (Fin L_k)).pmf q.2.1) *
            (coinB.pmf q.1.2 * (FinProb.unifUniv (Fin L_k)).pmf q.2.2)
        else 0)
      (fun q => by
        simp only [T', eqv, Equiv.coe_fn_mk, liftTwoPartySampTree_eval]),
      Fintype.sum_prod_type]
  rw [hout_eq]
  have hnonexp : ∀ P₁ P₂ : FinProb (Finset (Fin n) × Finset (Fin n)),
      tvDist (subsamplePairChannel k Z₀ P₁) (subsamplePairChannel k Z₀ P₂) ≤ tvDist P₁ P₂ := by
    intro P₁ P₂
    unfold tvDist subsamplePairChannel FinProb.mix
    let K : (Finset (Fin n) × Finset (Fin n)) → (KSet n m × KSet n m) → ℝ :=
      fun p z => ((subKSetDist k Z₀ p.1).prod (subKSetDist k Z₀ p.2)).pmf z
    have hpt : ∀ z : KSet n m × KSet n m,
        |(∑ p, P₁.pmf p * K p z) - (∑ p, P₂.pmf p * K p z)| ≤
          ∑ p, |P₁.pmf p - P₂.pmf p| * K p z := by
      intro z
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
      have hK_nn : 0 ≤ K p z := ((subKSetDist k Z₀ p.1).prod (subKSetDist k Z₀ p.2)).nonneg z
      rw [← sub_mul, abs_mul, abs_of_nonneg hK_nn]
    calc
      (1 / 2 : ℝ) * ∑ z, |(∑ p, P₁.pmf p * K p z) - (∑ p, P₂.pmf p * K p z)|
          ≤ (1 / 2 : ℝ) * ∑ z, ∑ p, |P₁.pmf p - P₂.pmf p| * K p z :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => hpt z) (by norm_num)
      _ = (1 / 2 : ℝ) * ∑ p, |P₁.pmf p - P₂.pmf p| * ∑ z, K p z := by
            rw [Finset.sum_comm]
            simp_rw [← Finset.mul_sum]
      _ = (1 / 2 : ℝ) * ∑ p, |P₁.pmf p - P₂.pmf p| := by
            congr 1
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [((subKSetDist k Z₀ p.1).prod (subKSetDist k Z₀ p.2)).sum_one, mul_one]
  exact (hnonexp _ _).trans hTtv

private theorem corollary13_u_perm_const {n k m : ℕ} (hn : 0 < n) (hk : 0 < k)
    (Z₁ Z₂ : KSet n m) :
    let E' := sampledPairDist n k hn hk
    let G : Finset (Finset (Fin n) × Finset (Fin n)) :=
      Finset.univ.filter fun p => m ≤ (p.1 ∩ p.2).card ∧ p.1.card ≤ k ∧ p.2.card ≤ k
    (∑ p ∈ G, E'.pmf p *
      (if Z₁.1 ⊆ p.1 ∩ p.2 then
        ((Nat.choose p.1.card m : ℝ)⁻¹) * ((Nat.choose p.2.card m : ℝ)⁻¹)
       else 0)) =
    (∑ p ∈ G, E'.pmf p *
      (if Z₂.1 ⊆ p.1 ∩ p.2 then
        ((Nat.choose p.1.card m : ℝ)⁻¹) * ((Nat.choose p.2.card m : ℝ)⁻¹)
       else 0)) := by
  classical
  intro E' G
  have hZ_eq : Fintype.card Z₁.1 = Fintype.card Z₂.1 := by
    rw [Fintype.card_coe, Fintype.card_coe, Z₁.2, Z₂.2]
  have hZc_eq : Fintype.card (Z₁.1ᶜ : Finset (Fin n)) =
      Fintype.card (Z₂.1ᶜ : Finset (Fin n)) := by
    rw [Fintype.card_coe, Fintype.card_coe, Finset.card_compl, Finset.card_compl, Z₁.2, Z₂.2]
  let eZ : Z₁.1 ≃ Z₂.1 := Fintype.equivOfCardEq hZ_eq
  let eZc : (Z₁.1ᶜ : Finset (Fin n)) ≃ (Z₂.1ᶜ : Finset (Fin n)) :=
    Fintype.equivOfCardEq hZc_eq
  let σ : Equiv.Perm (Fin n) :=
    { toFun := fun x =>
        if hx : x ∈ Z₁.1 then (eZ ⟨x, hx⟩).1 else (eZc ⟨x, Finset.mem_compl.mpr hx⟩).1
      invFun := fun y =>
        if hy : y ∈ Z₂.1 then (eZ.symm ⟨y, hy⟩).1 else (eZc.symm ⟨y, Finset.mem_compl.mpr hy⟩).1
      left_inv := fun x => by
        by_cases hx : x ∈ Z₁.1
        · have hx2 : (eZ ⟨x, hx⟩).1 ∈ Z₂.1 := (eZ ⟨x, hx⟩).2
          simp [hx, hx2]
        · have hx2 : (eZc ⟨x, Finset.mem_compl.mpr hx⟩).1 ∉ Z₂.1 :=
            Finset.mem_compl.mp (eZc ⟨x, Finset.mem_compl.mpr hx⟩).2
          simp [hx, hx2]
      right_inv := fun y => by
        by_cases hy : y ∈ Z₂.1
        · have hy1 : (eZ.symm ⟨y, hy⟩).1 ∈ Z₁.1 := (eZ.symm ⟨y, hy⟩).2
          simp [hy, hy1]
        · have hy1 : (eZc.symm ⟨y, Finset.mem_compl.mpr hy⟩).1 ∉ Z₁.1 :=
            Finset.mem_compl.mp (eZc.symm ⟨y, Finset.mem_compl.mpr hy⟩).2
          simp [hy, hy1] }
  have hσZ : Z₁.1.image ⇑σ = Z₂.1 := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      dsimp only [σ]
      simp [hx]
    · rw [Finset.card_image_of_injOn σ.injective.injOn, Z₁.2, Z₂.2]
  let actPair : Finset (Fin n) × Finset (Fin n) → Finset (Fin n) × Finset (Fin n) :=
    Prod.map (fun X => X.image ⇑σ) (fun Y => Y.image ⇑σ)
  let actPairInv : Finset (Fin n) × Finset (Fin n) → Finset (Fin n) × Finset (Fin n) :=
    Prod.map (fun X => X.image ⇑σ.symm) (fun Y => Y.image ⇑σ.symm)
  have hact_left : ∀ p, actPairInv (actPair p) = p := fun p => by
    apply Prod.ext <;>
      (dsimp only [actPair, actPairInv, Prod.map];
       rw [Finset.image_image];
       have hid : (⇑σ.symm ∘ ⇑σ) = id := funext σ.symm_apply_apply;
       rw [hid, Finset.image_id])
  have hact_right : ∀ p, actPair (actPairInv p) = p := fun p => by
    apply Prod.ext <;>
      (dsimp only [actPair, actPairInv, Prod.map];
       rw [Finset.image_image];
       have hid : (⇑σ ∘ ⇑σ.symm) = id := funext σ.apply_symm_apply;
       rw [hid, Finset.image_id])
  have hE'_act : ∀ p, E'.pmf (actPair p) = E'.pmf p := by
    intro p
    have hinv := sampledPairDist_perm_invariant hn hk σ
    have hpmf := congrArg (fun P => P.pmf (actPair p)) hinv
    dsimp only [FinProb.map] at hpmf
    have hfilt : (Finset.univ.filter fun q => actPair q = actPair p) = {p} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => by rw [← hact_left q, h, hact_left p], fun h => h ▸ rfl⟩
    rw [hfilt, Finset.sum_singleton] at hpmf
    exact hpmf.symm
  have hinter_img : ∀ A B : Finset (Fin n),
      (A.image ⇑σ) ∩ (B.image ⇑σ) = (A ∩ B).image ⇑σ := fun A B =>
    (Finset.image_inter A B σ.injective).symm
  have hG_mem : ∀ p ∈ G, actPair p ∈ G := by
    intro p hp
    rcases (Finset.mem_filter.mp hp).2 with ⟨hm_i, h1, h2⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
    · dsimp only [actPair, Prod.map]
      rw [hinter_img, Finset.card_image_of_injective _ σ.injective]
      exact hm_i
    · dsimp only [actPair, Prod.map]
      rwa [Finset.card_image_of_injective _ σ.injective]
    · dsimp only [actPair, Prod.map]
      rwa [Finset.card_image_of_injective _ σ.injective]
  refine Finset.sum_bij (fun p _ => actPair p) hG_mem ?_ ?_ ?_
  · intro p₁ _ p₂ _ heq
    rw [← hact_left p₁, heq, hact_left p₂]
  · intro q hq
    have hpre_G : actPairInv q ∈ G := by
      rcases (Finset.mem_filter.mp hq).2 with ⟨hm_i, h1, h2⟩
      have hinter_inv : (q.1.image ⇑σ.symm) ∩ (q.2.image ⇑σ.symm) =
          (q.1 ∩ q.2).image ⇑σ.symm := (Finset.image_inter q.1 q.2 σ.symm.injective).symm
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
      · dsimp only [actPairInv, Prod.map]
        rwa [hinter_inv, Finset.card_image_of_injective _ σ.symm.injective]
      · dsimp only [actPairInv, Prod.map]
        rwa [Finset.card_image_of_injective _ σ.symm.injective]
      · dsimp only [actPairInv, Prod.map]
        rwa [Finset.card_image_of_injective _ σ.symm.injective]
    exact ⟨actPairInv q, hpre_G, hact_right q⟩
  · intro p _
    rw [hE'_act p]
    dsimp only [actPair, Prod.map]
    simp only [Finset.card_image_of_injective _ σ.injective, hinter_img, ← hσZ]
    have hsub_iff : Z₁.1 ⊆ p.1 ∩ p.2 ↔ Z₁.1.image ⇑σ ⊆ (p.1 ∩ p.2).image ⇑σ := by
      constructor
      · exact Finset.image_subset_image
      · intro h x hx
        rcases Finset.mem_image.mp (h (Finset.mem_image_of_mem (⇑σ) hx)) with ⟨y, hy, heq⟩
        rwa [σ.injective heq] at hy
    by_cases hs : Z₁.1 ⊆ p.1 ∩ p.2
    · simp [hs, hsub_iff.mp hs]
    · have hs' : ¬(Z₁.1.image ⇑σ ⊆ (p.1 ∩ p.2).image ⇑σ) := fun h => hs (hsub_iff.mpr h)
      simp [hs, hs']

private theorem corollary13_kdiag_on_G {n k : ℕ} (Z₀ : KSet n (k / 4))
    (p : Finset (Fin n) × Finset (Fin n))
    (hm_inter : k / 4 ≤ (p.1 ∩ p.2).card) (hp1_k : p.1.card ≤ k) (hp2_k : p.2.card ≤ k)
    (Z : KSet n (k / 4)) :
    ((subKSetDist k Z₀ p.1).prod (subKSetDist k Z₀ p.2)).pmf (Z, Z) =
      if Z.1 ⊆ p.1 ∩ p.2 then
        ((Nat.choose p.1.card (k / 4) : ℝ)⁻¹) * ((Nat.choose p.2.card (k / 4) : ℝ)⁻¹)
      else 0 := by
  have hm1 : k / 4 ≤ p.1.card := hm_inter.trans (Finset.card_le_card Finset.inter_subset_left)
  have hm2 : k / 4 ≤ p.2.card := hm_inter.trans (Finset.card_le_card Finset.inter_subset_right)
  have hcond1 : k / 4 ≤ p.1.card ∧ p.1.card ≤ k := ⟨hm1, hp1_k⟩
  have hcond2 : k / 4 ≤ p.2.card ∧ p.2.card ≤ k := ⟨hm2, hp2_k⟩
  have hsub1 : (subKSetDist k Z₀ p.1).pmf Z =
      if Z.1 ⊆ p.1 then (Nat.choose p.1.card (k / 4) : ℝ)⁻¹ else 0 := by
    unfold subKSetDist
    simp [hcond1, FinProb.unifSet, card_filter_sub_kSet]
  have hsub2 : (subKSetDist k Z₀ p.2).pmf Z =
      if Z.1 ⊆ p.2 then (Nat.choose p.2.card (k / 4) : ℝ)⁻¹ else 0 := by
    unfold subKSetDist
    simp [hcond2, FinProb.unifSet, card_filter_sub_kSet]
  dsimp only [FinProb.prod]
  rw [hsub1, hsub2]
  by_cases hs1 : Z.1 ⊆ p.1
  · by_cases hs2 : Z.1 ⊆ p.2
    · have hsub : Z.1 ⊆ p.1 ∩ p.2 := Finset.subset_inter hs1 hs2
      rw [ite_true_of hs1, ite_true_of hs2, ite_true_of hsub]
    · have hsub : ¬(Z.1 ⊆ p.1 ∩ p.2) := fun h => hs2 (h.trans Finset.inter_subset_right)
      rw [ite_true_of hs1, ite_false_of hs2, ite_false_of hsub, mul_zero]
  · have hsub : ¬(Z.1 ⊆ p.1 ∩ p.2) := fun h => hs1 (h.trans Finset.inter_subset_left)
    rw [ite_false_of hs1, ite_false_of hsub, zero_mul]

private theorem corollary13_diag_u_le_inv {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (hkn : k ≤ n)
    (Z₀ : KSet n (k / 4)) (Z : KSet n (k / 4)) :
    (∑ p ∈ Finset.univ.filter
        (fun p : Finset (Fin n) × Finset (Fin n) =>
          k / 4 ≤ (p.1 ∩ p.2).card ∧ p.1.card ≤ k ∧ p.2.card ≤ k),
      (sampledPairDist n k hn hk).pmf p *
        ((subKSetDist k Z₀ p.1).prod (subKSetDist k Z₀ p.2)).pmf (Z, Z)) ≤
      (Nat.choose n (k / 4) : ℝ)⁻¹ := by
  let m : ℕ := k / 4
  have hmn : m ≤ n := le_trans (Nat.div_le_self k 4) hkn
  let E' := sampledPairDist n k hn hk
  let G : Finset (Finset (Fin n) × Finset (Fin n)) :=
    Finset.univ.filter fun p => m ≤ (p.1 ∩ p.2).card ∧ p.1.card ≤ k ∧ p.2.card ≤ k
  let Kdiag (p : Finset (Fin n) × Finset (Fin n)) (W : KSet n m) : ℝ :=
    ((subKSetDist k Z₀ p.1).prod (subKSetDist k Z₀ p.2)).pmf (W, W)
  let u (W : KSet n m) : ℝ := ∑ p ∈ G, E'.pmf p * Kdiag p W
  have hu_const : ∀ Z₁ Z₂ : KSet n m, u Z₁ = u Z₂ := by
    intro Z₁ Z₂
    dsimp only [u]
    have hrew : ∀ W : KSet n m,
        (∑ p ∈ G, E'.pmf p * Kdiag p W) =
          ∑ p ∈ G, E'.pmf p *
            (if W.1 ⊆ p.1 ∩ p.2 then
              ((Nat.choose p.1.card m : ℝ)⁻¹) * ((Nat.choose p.2.card m : ℝ)⁻¹)
             else 0) :=
      fun W => Finset.sum_congr rfl fun p hp => by
        rcases (Finset.mem_filter.mp hp).2 with ⟨hmi, h1, h2⟩
        dsimp only [Kdiag]
        rw [corollary13_kdiag_on_G Z₀ p hmi h1 h2 W]
    rw [hrew Z₁, hrew Z₂]
    exact corollary13_u_perm_const hn hk Z₁ Z₂
  have hu_sum_le1 : ∑ W : KSet n m, u W ≤ 1 := by
    dsimp only [u]
    rw [Finset.sum_comm]
    calc
      ∑ p ∈ G, ∑ W : KSet n m, E'.pmf p * Kdiag p W
          = ∑ p ∈ G, E'.pmf p * ∑ W : KSet n m, Kdiag p W :=
            Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ p ∈ G, E'.pmf p * 1 := by
            refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (E'.nonneg p)
            let P_p := (subKSetDist k Z₀ p.1).prod (subKSetDist k Z₀ p.2)
            have hinj : Function.Injective (fun W : KSet n m => (W, W)) :=
              fun a b h => (Prod.mk.inj h).1
            calc
              ∑ W : KSet n m, P_p.pmf (W, W)
                  = ∑ q ∈ equalPairs n m, P_p.pmf q :=
                    (Finset.sum_image (fun a _ b _ h => hinj h)).symm
              _ ≤ ∑ q, P_p.pmf q := Finset.sum_le_univ_sum_of_nonneg fun q => P_p.nonneg q
              _ = 1 := P_p.sum_one
      _ ≤ ∑ p, E'.pmf p := by
            simp only [mul_one]
            exact Finset.sum_le_univ_sum_of_nonneg fun p => E'.nonneg p
      _ = 1 := E'.sum_one
  have hconst_sum : ∑ W : KSet n m, u W = (Nat.choose n m : ℝ) * u Z := by
    have h1 : ∀ W ∈ (Finset.univ : Finset (KSet n m)), u W = u Z :=
      fun W _ => hu_const W Z
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_univ, card_kSet, nsmul_eq_mul]
  have hc_pos : (0 : ℝ) < (Nat.choose n m : ℝ) := by exact_mod_cast Nat.choose_pos hmn
  change u Z ≤ (Nat.choose n m : ℝ)⁻¹
  rw [← one_div, le_div_iff₀' hc_pos]
  linarith

private theorem corollary13_kdiag_sum_lb {n k : ℕ} (Z₀ : KSet n (k / 4))
    (p : Finset (Fin n) × Finset (Fin n))
    (hm_inter : k / 4 ≤ (p.1 ∩ p.2).card) (hp1_k : p.1.card ≤ k) (hp2_k : p.2.card ≤ k) :
    ((Nat.choose k (k / 4) : ℝ) ^ 2)⁻¹ ≤
      ∑ Z : KSet n (k / 4),
        ((subKSetDist k Z₀ p.1).prod (subKSetDist k Z₀ p.2)).pmf (Z, Z) := by
  let m : ℕ := k / 4
  obtain ⟨A, hA_sub, hA_card⟩ := Finset.exists_subset_card_eq hm_inter
  let Z_A : KSet n m := ⟨A, hA_card⟩
  have hc1_le : (Nat.choose p.1.card m : ℝ) ≤ (Nat.choose k m : ℝ) := by
    exact_mod_cast Nat.choose_le_choose m hp1_k
  have hc2_le : (Nat.choose p.2.card m : ℝ) ≤ (Nat.choose k m : ℝ) := by
    exact_mod_cast Nat.choose_le_choose m hp2_k
  have hm1 : m ≤ p.1.card := hm_inter.trans (Finset.card_le_card Finset.inter_subset_left)
  have hm2 : m ≤ p.2.card := hm_inter.trans (Finset.card_le_card Finset.inter_subset_right)
  have hc1_pos : (0 : ℝ) < (Nat.choose p.1.card m : ℝ) := by
    exact_mod_cast Nat.choose_pos hm1
  have hc2_pos : (0 : ℝ) < (Nat.choose p.2.card m : ℝ) := by
    exact_mod_cast Nat.choose_pos hm2
  calc
    ((Nat.choose k m : ℝ) ^ 2)⁻¹
        = (Nat.choose k m : ℝ)⁻¹ * (Nat.choose k m : ℝ)⁻¹ := by
          rw [sq, mul_inv_rev]
    _ ≤ (Nat.choose p.1.card m : ℝ)⁻¹ * (Nat.choose p.2.card m : ℝ)⁻¹ :=
          mul_le_mul (inv_anti₀ hc1_pos hc1_le) (inv_anti₀ hc2_pos hc2_le)
            (by positivity) (by positivity)
    _ = ((subKSetDist k Z₀ p.1).prod (subKSetDist k Z₀ p.2)).pmf (Z_A, Z_A) := by
          rw [corollary13_kdiag_on_G Z₀ p hm_inter hp1_k hp2_k Z_A, ite_true_of hA_sub]
    _ ≤ ∑ Z : KSet n m, ((subKSetDist k Z₀ p.1).prod (subKSetDist k Z₀ p.2)).pmf (Z, Z) :=
          Finset.single_le_sum (fun Z _ =>
            ((subKSetDist k Z₀ p.1).prod (subKSetDist k Z₀ p.2)).nonneg (Z, Z))
            (Finset.mem_univ Z_A)

private theorem corollary13_w_sum_on_G_lb {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    {Q : FinProb (Finset (Fin n) × Finset (Fin n))} {ε : ℝ}
    (hQ : tvDist Q (sampledPairDist n k hn hk) ≤ 1 - ε) :
    ε - (sampledPairDist n k hn hk).eventProb
        (Finset.univ.filter fun p => (p.1 ∩ p.2).card < k / 4) ≤
      ∑ p ∈ Finset.univ.filter
          (fun p : Finset (Fin n) × Finset (Fin n) =>
            k / 4 ≤ (p.1 ∩ p.2).card ∧ p.1.card ≤ k ∧ p.2.card ≤ k),
        min (Q.pmf p) ((sampledPairDist n k hn hk).pmf p) := by
  let m : ℕ := k / 4
  let E' := sampledPairDist n k hn hk
  let G : Finset (Finset (Fin n) × Finset (Fin n)) :=
    Finset.univ.filter fun p => m ≤ (p.1 ∩ p.2).card ∧ p.1.card ≤ k ∧ p.2.card ≤ k
  let B : Finset (Finset (Fin n) × Finset (Fin n)) :=
    Finset.univ.filter fun p => (p.1 ∩ p.2).card < m
  let w : Finset (Fin n) × Finset (Fin n) → ℝ := fun p => min (Q.pmf p) (E'.pmf p)
  have hw_all : ε ≤ ∑ p, w p :=
    (le_sub_comm.mp hQ).trans_eq (one_sub_tvDist_eq_sum_min Q E')
  have hpt : ∀ p : Finset (Fin n) × Finset (Fin n),
      w p ≤ (if p ∈ G then w p else 0) + (if p ∈ B then E'.pmf p else 0) := by
    intro p
    by_cases hpG : p ∈ G
    · rw [ite_true_of hpG]
      have hnn : 0 ≤ if p ∈ B then E'.pmf p else 0 := by
        by_cases hpB : p ∈ B
        · rw [ite_true_of hpB]; exact E'.nonneg p
        · rw [ite_false_of hpB]
      exact le_add_of_nonneg_right hnn
    · rw [ite_false_of hpG, zero_add]
      by_cases hpB : p ∈ B
      · rw [ite_true_of hpB]
        exact min_le_right _ _
      · rw [ite_false_of hpB]
        have hE0 : E'.pmf p = 0 := by
          by_contra hne0
          have hpos : 0 < E'.pmf p := lt_of_le_of_ne (E'.nonneg p) (Ne.symm hne0)
          have hcards := sampledPairDist_supp_card_le hn hk hpos
          have hge_m : m ≤ (p.1 ∩ p.2).card :=
            Nat.le_of_not_lt fun hlt => hpB (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hlt⟩)
          exact hpG (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hge_m, hcards.1, hcards.2⟩)
        dsimp only [w]
        rw [hE0]
        exact min_le_right _ _
  have hsum_ub : ∑ p, w p ≤ ∑ p ∈ G, w p + E'.eventProb B := by
    calc
      ∑ p, w p
          ≤ ∑ p, ((if p ∈ G then w p else 0) + (if p ∈ B then E'.pmf p else 0)) :=
            Finset.sum_le_sum fun p _ => hpt p
      _ = (∑ p, if p ∈ G then w p else 0) + (∑ p, if p ∈ B then E'.pmf p else 0) :=
            Finset.sum_add_distrib
      _ = ∑ p ∈ G, w p + E'.eventProb B := by
            unfold FinProb.eventProb
            rw [← Finset.sum_filter, ← Finset.sum_filter]
            have hG : Finset.univ.filter (· ∈ G) = G := by ext x; simp
            have hB : Finset.univ.filter (· ∈ B) = B := by ext x; simp
            rw [hG, hB]
  exact sub_le_iff_le_add.mpr (hw_all.trans hsum_ub)

/-- **Repaired `Corollary 13` Pointwise-Minimum Diagonal Transfer (`Yu & Zhan 2024`, §3.2):**
Let `m = k / 4` (`m ≤ k ≤ n`). For every `Q : FinProb (Finset (Fin n) × Finset (Fin n))` with
`tvDist Q (sampledPairDist n k hn hk) ≤ 1 - ε`, setting
`η = (sampledPairDist n k hn hk).eventProb (Finset.univ.filter fun p => (p.1 ∩ p.2).card < m)`
and `Z₀ : KSet n m` gives
`(ε - η) / ((Nat.choose k m : ℝ) ^ 2) ≤
  1 - tvDist (subsamplePairChannel k Z₀ Q) (equalKSetDist n m hmn)`. -/
theorem yz24_corollary13_pointwise_min_transfer {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hkn : k ≤ n) (Z₀ : KSet n (k / 4))
    {Q : FinProb (Finset (Fin n) × Finset (Fin n))} {ε : ℝ}
    (hQ : tvDist Q (sampledPairDist n k hn hk) ≤ 1 - ε) :
    let m : ℕ := k / 4
    let hmn : m ≤ n := le_trans (Nat.div_le_self k 4) hkn
    let η : ℝ := (sampledPairDist n k hn hk).eventProb
      (Finset.univ.filter fun p => (p.1 ∩ p.2).card < m)
    (ε - η) / ((Nat.choose k m : ℝ) ^ 2) ≤
      1 - tvDist (subsamplePairChannel k Z₀ Q) (equalKSetDist n m hmn) := by
  dsimp only
  have hmn : k / 4 ≤ n := le_trans (Nat.div_le_self k 4) hkn
  let E' := sampledPairDist n k hn hk
  let G : Finset (Finset (Fin n) × Finset (Fin n)) :=
    Finset.univ.filter fun p => k / 4 ≤ (p.1 ∩ p.2).card ∧ p.1.card ≤ k ∧ p.2.card ≤ k
  let w : Finset (Fin n) × Finset (Fin n) → ℝ := fun p => min (Q.pmf p) (E'.pmf p)
  let Kdiag (p : Finset (Fin n) × Finset (Fin n)) (Z : KSet n (k / 4)) : ℝ :=
    ((subKSetDist k Z₀ p.1).prod (subKSetDist k Z₀ p.2)).pmf (Z, Z)
  let v (Z : KSet n (k / 4)) : ℝ := ∑ p ∈ G, w p * Kdiag p Z
  have hv_le_PhiQ : ∀ Z : KSet n (k / 4), v Z ≤ (subsamplePairChannel k Z₀ Q).pmf (Z, Z) := by
    intro Z
    dsimp only [v, subsamplePairChannel, FinProb.mix]
    calc
      ∑ p ∈ G, w p * Kdiag p Z
          ≤ ∑ p ∈ G, Q.pmf p * Kdiag p Z :=
            Finset.sum_le_sum fun p _ =>
              mul_le_mul_of_nonneg_right (min_le_left _ _)
                (((subKSetDist k Z₀ p.1).prod (subKSetDist k Z₀ p.2)).nonneg (Z, Z))
      _ ≤ ∑ p, Q.pmf p * Kdiag p Z :=
            Finset.sum_le_univ_sum_of_nonneg fun p =>
              mul_nonneg (Q.nonneg p)
                (((subKSetDist k Z₀ p.1).prod (subKSetDist k Z₀ p.2)).nonneg (Z, Z))
  have hv_le_E : ∀ Z : KSet n (k / 4), v Z ≤ (equalKSetDist n (k / 4) hmn).pmf (Z, Z) := by
    intro Z
    rw [equalKSetDist_pmf hmn (Z, Z), ite_true_of rfl]
    refine (Finset.sum_le_sum fun p _ =>
      mul_le_mul_of_nonneg_right (min_le_right _ _)
        (((subKSetDist k Z₀ p.1).prod (subKSetDist k Z₀ p.2)).nonneg (Z, Z))).trans
          (corollary13_diag_u_le_inv hn hk hkn Z₀ Z)
  rw [one_sub_tvDist_eq_sum_min]
  have hinj_diag : Function.Injective (fun Z : KSet n (k / 4) => (Z, Z)) :=
    fun a b h => (Prod.mk.inj h).1
  calc
    (ε - E'.eventProb (Finset.univ.filter fun p => (p.1 ∩ p.2).card < k / 4)) /
        ((Nat.choose k (k / 4) : ℝ) ^ 2)
        = (ε - E'.eventProb (Finset.univ.filter fun p => (p.1 ∩ p.2).card < k / 4)) *
            ((Nat.choose k (k / 4) : ℝ) ^ 2)⁻¹ := div_eq_mul_inv _ _
    _ ≤ (∑ p ∈ G, w p) * ((Nat.choose k (k / 4) : ℝ) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right (corollary13_w_sum_on_G_lb hn hk hQ) (by positivity)
    _ = ∑ p ∈ G, w p * ((Nat.choose k (k / 4) : ℝ) ^ 2)⁻¹ := Finset.sum_mul _ _ _
    _ ≤ ∑ p ∈ G, w p * (∑ Z : KSet n (k / 4), Kdiag p Z) :=
          Finset.sum_le_sum fun p hp => by
            rcases (Finset.mem_filter.mp hp).2 with ⟨hmi, h1, h2⟩
            exact mul_le_mul_of_nonneg_left (corollary13_kdiag_sum_lb Z₀ p hmi h1 h2)
              (le_min (Q.nonneg p) (E'.nonneg p))
    _ = ∑ Z : KSet n (k / 4), v Z :=
          (Finset.sum_congr rfl fun p _ => Finset.mul_sum _ _ _).trans Finset.sum_comm
    _ ≤ ∑ Z : KSet n (k / 4),
          min ((subsamplePairChannel k Z₀ Q).pmf (Z, Z))
            ((equalKSetDist n (k / 4) hmn).pmf (Z, Z)) :=
          Finset.sum_le_sum fun Z _ => le_min (hv_le_PhiQ Z) (hv_le_E Z)
    _ = ∑ q ∈ equalPairs n (k / 4),
          min ((subsamplePairChannel k Z₀ Q).pmf q) ((equalKSetDist n (k / 4) hmn).pmf q) := by
          unfold equalPairs
          exact (Finset.sum_image
            (f := fun q : KSet n (k / 4) × KSet n (k / 4) =>
              min ((subsamplePairChannel k Z₀ Q).pmf q) ((equalKSetDist n (k / 4) hmn).pmf q))
            (fun a _ b _ h => hinj_diag h)).symm
    _ ≤ ∑ q,
          min ((subsamplePairChannel k Z₀ Q).pmf q) ((equalKSetDist n (k / 4) hmn).pmf q) :=
          Finset.sum_le_univ_sum_of_nonneg fun q =>
            le_min ((subsamplePairChannel k Z₀ Q).nonneg q)
              ((equalKSetDist n (k / 4) hmn).nonneg q)

/-- **Finite `k = 4, m = 1` Witness for the Squared Binomial Factor `C(k, m)^{-2}` in `Corollary 13`:**
When `X = {0, 1, 2, 3}` and `Y = {0, 4, 5, 6}` in `Fin 7` (`|X| = |Y| = 4`, `X ∩ Y = {0}`), two
independent uniform `1`-subsets `A ⊆ X`, `B ⊆ Y` satisfy `Pr[A = B] = 1 / 16 = C(4, 1)^{-2}`,
strictly smaller than `1 / 4 = C(4, 1)^{-1}`. -/
theorem corollary13_collision_square_witness :
    let X : Finset (Fin 7) := {0, 1, 2, 3}
    let Y : Finset (Fin 7) := {0, 4, 5, 6}
    X.card = 4 ∧ Y.card = 4 ∧ (X ∩ Y).card = 1 ∧
    (((X.powersetCard 1 ×ˢ Y.powersetCard 1).filter fun p => p.1 = p.2).card : ℚ) /
      ((X.powersetCard 1 ×ˢ Y.powersetCard 1).card : ℚ) =
      ((Nat.choose 4 1 : ℚ) ^ 2)⁻¹ ∧
    (((Nat.choose 4 1 : ℚ) ^ 2)⁻¹) < (Nat.choose 4 1 : ℚ)⁻¹ := by
  dsimp only
  have hc1 : ({0, 1, 2, 3} : Finset (Fin 7)).card = 4 := by decide
  have hc2 : ({0, 4, 5, 6} : Finset (Fin 7)).card = 4 := by decide
  have hc3 : (({0, 1, 2, 3} : Finset (Fin 7)) ∩ {0, 4, 5, 6}).card = 1 := by decide
  have hc4 : (((({0, 1, 2, 3} : Finset (Fin 7)).powersetCard 1 ×ˢ
      ({0, 4, 5, 6} : Finset (Fin 7)).powersetCard 1).filter fun p => p.1 = p.2).card) = 1 := by
    decide
  have hc5 : ((({0, 1, 2, 3} : Finset (Fin 7)).powersetCard 1 ×ˢ
      ({0, 4, 5, 6} : Finset (Fin 7)).powersetCard 1).card) = 16 := by decide
  have hc6 : Nat.choose 4 1 = 4 := by decide
  rw [hc4, hc5, hc6]
  exact ⟨hc1, hc2, hc3, by norm_num, by norm_num⟩

/-- **Repaired `Corollary 13` — `Ω(k log₂ n)` Sampling Lower Bound for `E'_{n, k}`
(`Yu & Zhan 2024`, §3.2):**
For all `0 < δ < 1`, `160 ≤ k`, `6 * k ≤ n`, `(k : ℝ) ≤ (n : ℝ) ^ (1 - δ)`,
`150 ≤ δ * Real.logb 2 (n : ℝ)`, and `(c : ℝ) ≤ (δ / 30) * (k : ℝ) * Real.logb 2 (n : ℝ)`,
setting `ε = 2^{-k / 160}` gives `0 < ε < 1` and
`¬HasTwoPartySampCost (sampledPairDist n k hn hk) (1 - ε) c`. -/
theorem yz24_corollary13_sampled_pair_comm_lb {n k c : ℕ} {δ : ℝ}
    (hδ0 : 0 < δ) (_hδ1 : δ < 1) (hk160 : 160 ≤ k) (h6k : 6 * k ≤ n)
    (hk_ub : (k : ℝ) ≤ (n : ℝ) ^ (1 - δ))
    (hlog_big : 150 ≤ δ * Real.logb 2 (n : ℝ))
    (hc_ub : (c : ℝ) ≤ (δ / 30) * (k : ℝ) * Real.logb 2 (n : ℝ)) :
    let hn : 0 < n := by omega
    let hk : 0 < k := by omega
    let ε : ℝ := (2 : ℝ) ^ (-(k : ℝ) / 160)
    0 < ε ∧ ε < 1 ∧
    ¬HasTwoPartySampCost (sampledPairDist n k hn hk) (1 - ε) c := by
  intro hn hk ε
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  have hε_lt1 : ε < 1 := by
    dsimp only [ε]
    rw [← Real.rpow_zero (2 : ℝ)]
    refine Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ?_
    have hk_r : (160 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk160
    linarith
  refine ⟨hε_pos, hε_lt1, ?_⟩
  intro hprot
  let m : ℕ := k / 4
  have hm40 : 40 ≤ m := by dsimp only [m]; omega
  have hmn : m ≤ n := by omega
  have hkn : k ≤ n := by omega
  have hZ₀_ne : Nonempty (KSet n m) :=
    Fintype.card_pos_iff.mp (by rw [card_kSet]; exact Nat.choose_pos hmn)
  let Z₀ : KSet n m := Classical.arbitrary (KSet n m)
  -- Compile `hprot` via `hasTwoPartySampCost_subsamplePairChannel`, and also unfold to extract `Q`!
  rcases hprot with ⟨RA, RB, hFA, hFB, coinA, coinB, T, hTdep, hTtv⟩
  letI := hFA
  letI := hFB
  let Q := T.outDist coinA coinB
  have hQ_prot : HasTwoPartySampCost Q 0 c :=
    ⟨RA, RB, hFA, hFB, coinA, coinB, T, hTdep, by dsimp only [Q]; rw [tvDist_self]⟩
  have hPhi_prot : HasTwoPartySampCost (subsamplePairChannel k Z₀ Q) 0 c :=
    hasTwoPartySampCost_subsamplePairChannel Z₀ hQ_prot
  have hdiag := yz24_corollary13_pointwise_min_transfer hn hk hkn Z₀ hTtv
  dsimp only at hdiag
  -- By `Lemma 12`, `η ≤ 2^{-k / 80} = ε ^ 2`, and `ε ≤ 1 / 2` for `k ≥ 160`, so `(ε - η) / C(k,m)^2 ≥ 2^{-3k}`.
  have hlem12 := (yz24_lemma12_sampled_sets_inter_lb (by omega : 80 ≤ k) h6k).1
  have hε_le_half : ε ≤ 1 / 2 := by
    dsimp only [ε]
    have hhalf : (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]; norm_num
    rw [hhalf]
    have hk_r : (160 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk160
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hε_sq : (2 : ℝ) ^ (-(k : ℝ) / 80) = ε ^ 2 := by
    dsimp only [ε]
    rw [sq, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  have hgap_ge : (2 : ℝ) ^ (-3 * (k : ℝ)) ≤
      1 - tvDist (subsamplePairChannel k Z₀ Q) (equalKSetDist n m hmn) := by
    have hnum_ge : (2 : ℝ) ^ (-(k : ℝ)) ≤
        ε - (sampledPairDist n k hn hk).eventProb
          (Finset.univ.filter fun p => (p.1 ∩ p.2).card < m) := by
      have h1 : (1 / 2 : ℝ) * ε ≤
          ε - (sampledPairDist n k hn hk).eventProb
            (Finset.univ.filter fun p => (p.1 ∩ p.2).card < m) := by
        rw [hε_sq] at hlem12
        nlinarith
      have h2 : (2 : ℝ) ^ (-(k : ℝ)) ≤ (1 / 2 : ℝ) * ε := by
        dsimp only [ε]
        rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by rw [Real.rpow_neg_one]; norm_num,
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        have hk_r : (160 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk160
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      exact h2.trans h1
    have hckm_sq : ((Nat.choose k m : ℝ) ^ 2) ≤ (2 : ℝ) ^ (2 * (k : ℝ)) := by
      have hnat : Nat.choose k m ≤ 2 ^ k := by
        rw [← Nat.sum_range_choose k]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_self k 4)))
      have hr : (Nat.choose k m : ℝ) ≤ (2 : ℝ) ^ (k : ℝ) := by
        rw [Real.rpow_natCast]
        exact_mod_cast hnat
      calc
        ((Nat.choose k m : ℝ) ^ 2) ≤ ((2 : ℝ) ^ (k : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hr 2
        _ = (2 : ℝ) ^ (2 * (k : ℝ)) := by
              rw [sq, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
              congr 1
              ring
    calc
      (2 : ℝ) ^ (-3 * (k : ℝ))
          = (2 : ℝ) ^ (-(k : ℝ)) / (2 : ℝ) ^ (2 * (k : ℝ)) := by
            rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
            congr 1
            ring
      _ ≤ (ε - (sampledPairDist n k hn hk).eventProb
            (Finset.univ.filter fun p => (p.1 ∩ p.2).card < m)) /
          ((Nat.choose k m : ℝ) ^ 2) := by
            have hckm_pos : (0 : ℝ) < (Nat.choose k m : ℝ) ^ 2 := by
              have hp : 0 < Nat.choose k m := Nat.choose_pos (Nat.div_le_self k 4)
              positivity
            exact div_le_div₀ (le_trans (by positivity) hnum_ge) hnum_ge hckm_pos hckm_sq
      _ ≤ 1 - tvDist (subsamplePairChannel k Z₀ Q) (equalKSetDist n m hmn) := hdiag
  -- Thus `HasTwoPartySampCost (equalKSetDist n m hmn) (1 - 2^{-3k}) c`; refute via `Lemma 11`!
  have hEq_prot : HasTwoPartySampCost (equalKSetDist n m hmn) (1 - (2 : ℝ) ^ (-3 * (k : ℝ))) c := by
    rcases hPhi_prot with ⟨RA', RB', hFA', hFB', cA', cB', T', hdep', htv'⟩
    refine ⟨RA', RB', hFA', hFB', cA', cB', T', hdep', ?_⟩
    have htri := tvDist_triangle (T'.outDist cA' cB') (subsamplePairChannel k Z₀ Q)
      (equalKSetDist n m hmn)
    linarith
  apply (yz24_lemma11_equal_kset_sampling_lb hmn).1 _ hEq_prot
  -- Show `3 * 2^c * C(n, m)^{-1/3} < 2^{-3k}`.
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hm_ge_k5 : (k : ℝ) / 5 ≤ (m : ℝ) := by
    have hnat : k ≤ 5 * m := by dsimp only [m]; omega
    have hr : (k : ℝ) ≤ 5 * (m : ℝ) := by exact_mod_cast hnat
    linarith
  have hm_ub_n : (m : ℝ) ≤ (n : ℝ) ^ (1 - δ) :=
    le_trans (by exact_mod_cast (Nat.div_le_self k 4)) hk_ub
  have hcnm_ge : (n : ℝ) ^ (δ * (m : ℝ)) ≤ (Nat.choose n m : ℝ) := by
    have hnat : (n : ℝ) ^ m ≤ (m : ℝ) ^ m * (Nat.choose n m : ℝ) := by
      exact_mod_cast pow_le_pow_mul_choose hmn
    have hm_pow : (m : ℝ) ^ m ≤ ((n : ℝ) ^ (1 - δ)) ^ m :=
      pow_le_pow_left₀ (Nat.cast_nonneg m) hm_ub_n m
    rw [← Real.rpow_natCast ((n : ℝ) ^ (1 - δ)) m, ← Real.rpow_mul (le_of_lt hn_pos)] at hm_pow
    have hprod : (n : ℝ) ^ (δ * (m : ℝ)) * (n : ℝ) ^ ((1 - δ) * (m : ℝ)) = (n : ℝ) ^ m := by
      rw [← Real.rpow_add hn_pos, show δ * (m : ℝ) + (1 - δ) * (m : ℝ) = (m : ℝ) by ring,
        Real.rpow_natCast]
    apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < (n : ℝ) ^ ((1 - δ) * (m : ℝ)))
    calc
      (n : ℝ) ^ ((1 - δ) * (m : ℝ)) * (n : ℝ) ^ (δ * (m : ℝ))
          = (n : ℝ) ^ m := by rw [mul_comm, hprod]
      _ ≤ (m : ℝ) ^ m * (Nat.choose n m : ℝ) := hnat
      _ ≤ (n : ℝ) ^ ((1 - δ) * (m : ℝ)) * (Nat.choose n m : ℝ) :=
            mul_le_mul_of_nonneg_right hm_pow (Nat.cast_nonneg _)
  have hcnm_rpow :
      (Nat.choose n m : ℝ) ^ (-(1 / 3 : ℝ)) ≤
        (2 : ℝ) ^ (-(δ / 15) * (k : ℝ) * Real.logb 2 (n : ℝ)) := by
    rw [Real.rpow_neg (Nat.cast_nonneg _)]
    have h1 : ((n : ℝ) ^ (δ * (m : ℝ))) ^ (1 / 3 : ℝ) ≤ (Nat.choose n m : ℝ) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hcnm_ge (by norm_num)
    rw [← Real.rpow_mul (le_of_lt hn_pos)] at h1
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have h2 : (n : ℝ) ^ ((δ / 15) * (k : ℝ)) ≤ (n : ℝ) ^ ((δ * (m : ℝ)) * (1 / 3 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by nlinarith)
    have hinv := inv_anti₀ (by positivity) (h2.trans h1)
    rw [← Real.rpow_neg (le_of_lt hn_pos)] at hinv
    refine hinv.trans_eq ?_
    conv_lhs => rw [← Real.rpow_logb (b := 2) (by norm_num) (by norm_num) hn_pos]
    rw [← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  have h2c_le : (2 : ℝ) ^ c ≤ (2 : ℝ) ^ ((δ / 30) * (k : ℝ) * Real.logb 2 (n : ℝ)) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hc_ub
  have hk_r : (160 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk160
  calc
    3 * (2 : ℝ) ^ c * (Nat.choose n m : ℝ) ^ (-(1 / 3 : ℝ))
        < (2 : ℝ) ^ (2 : ℝ) * (2 : ℝ) ^ ((δ / 30) * (k : ℝ) * Real.logb 2 (n : ℝ)) *
            (2 : ℝ) ^ (-(δ / 15) * (k : ℝ) * Real.logb 2 (n : ℝ)) := by
          have h34 : 3 * (2 : ℝ) ^ c < (2 : ℝ) ^ (2 : ℝ) *
              (2 : ℝ) ^ ((δ / 30) * (k : ℝ) * Real.logb 2 (n : ℝ)) := by
            have h3 : (3 : ℝ) < (2 : ℝ) ^ (2 : ℝ) := by norm_num
            exact mul_lt_mul h3 h2c_le (by positivity) (by positivity)
          have hcnm_pos : (0 : ℝ) < (Nat.choose n m : ℝ) ^ (-(1 / 3 : ℝ)) :=
            Real.rpow_pos_of_pos (by exact_mod_cast Nat.choose_pos hmn) _
          exact mul_lt_mul h34 hcnm_rpow hcnm_pos (by positivity)
    _ = (2 : ℝ) ^ (2 - (δ / 30) * (k : ℝ) * Real.logb 2 (n : ℝ)) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
              ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1
          ring
    _ ≤ (2 : ℝ) ^ (-3 * (k : ℝ)) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have h5k : 5 * (k : ℝ) ≤ (δ / 30) * (k : ℝ) * Real.logb 2 (n : ℝ) := by
            have h1 : 150 * (k : ℝ) ≤ (δ * Real.logb 2 (n : ℝ)) * (k : ℝ) :=
              mul_le_mul_of_nonneg_right hlog_big (by positivity)
            linarith
          linarith

/-! ### `Theorem 5`: `2`-Probe Adaptive `CellProbeTree` Upper Bound vs. Non-Adaptive Lower Bound -/

/-- Exact `2`-probe adaptive `CellProbeTree` query algorithm over `n + k` cells of alphabet
`Fin k × Fin n` (`[k]^n × [n]^k`): for coordinate `i < n`, probe cell `i` to read index `j : Fin k`,
then adaptively probe cell `n + j` to read symbol `r_j : Fin n`. -/
def adaptiveAtMostKTreePair (n k : ℕ) (i : Fin n) :
    CellProbeTree (n + k) (Fin k × Fin n) (Fin n) :=
  .branch ⟨i.1, by omega⟩ fun p₁ =>
    .branch ⟨n + p₁.1.1, by omega⟩ fun p₂ =>
      .leaf p₂.2

/-- Every coordinate tree `adaptiveAtMostKTreePair n k i` has adaptive cell-probe depth `≤ 2`. -/
theorem adaptiveAtMostKTreePair_depth_le_two (n k : ℕ) (i : Fin n) :
    (adaptiveAtMostKTreePair n k i).HasDepthLe 2 :=
  .branch _ _ 1 fun _ => .branch _ _ 0 fun _ => .leaf _ 0

/-- Exact zero-error (`tvDist = 0`) `2`-probe adaptive `CellProbeTree` sampling of
`atMostKDistinctDist n k` over `n + k` uniform memory cells of alphabet `Fin k × Fin n`. -/
theorem yz24_theorem5_adaptive_two_probe_pair_alphabet {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    (∀ i : Fin n, (adaptiveAtMostKTreePair n k i).HasDepthLe 2) ∧
    (FinProb.unifUniv (Fin (n + k) → Fin k × Fin n)).map
      (fun mem i => (adaptiveAtMostKTreePair n k i).eval mem) =
      atMostKDistinctDist n k hn hk := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  refine ⟨adaptiveAtMostKTreePair_depth_le_two n k, ?_⟩
  let Active := (Fin k → Fin n) × (Fin n → Fin k)
  let Dummy := (Fin n → Fin n) × (Fin k → Fin k)
  let memEquiv : (Fin (n + k) → Fin k × Fin n) ≃ Active × Dummy :=
    { toFun := fun mem =>
        (((fun j => (mem ⟨n + j.1, by omega⟩).2), (fun i => (mem ⟨i.1, by omega⟩).1)),
         ((fun i => (mem ⟨i.1, by omega⟩).2), (fun j => (mem ⟨n + j.1, by omega⟩).1)))
      invFun := fun q m =>
        if hm : m.1 < n then (q.1.2 ⟨m.1, hm⟩, q.2.1 ⟨m.1, hm⟩)
        else (q.2.2 ⟨m.1 - n, by omega⟩, q.1.1 ⟨m.1 - n, by omega⟩)
      left_inv := fun mem => by
        funext m
        dsimp only
        by_cases hm : m.1 < n
        · simp [hm]
        · have heq : (⟨n + (m.1 - n), by omega⟩ : Fin (n + k)) = m := Fin.ext (by dsimp; omega)
          simp [hm, heq]
      right_inv := fun q => by
        apply Prod.ext <;> apply Prod.ext <;> funext x <;> dsimp only
        · have hnot : ¬(n + x.1 < n) := by omega
          simp [hnot]
        · simp [x.2]
        · simp [x.2]
        · have hnot : ¬(n + x.1 < n) := by omega
          simp [hnot] }
  have hfst : (FinProb.unifUniv (Active × Dummy)).map Prod.fst = FinProb.unifUniv Active := by
    ext a
    dsimp only [FinProb.map]
    simp_rw [FinProb.unifUniv_pmf]
    have hfilt : (Finset.univ.filter fun q : Active × Dummy => q.1 = a).card =
        Fintype.card Dummy := by
      refine Finset.card_bij (fun q _ => q.2) (fun _ _ => Finset.mem_univ _)
        (fun q₁ h₁ q₂ h₂ heq =>
          Prod.ext ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm) heq)
        (fun d _ => ⟨(a, d), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
    rw [Finset.sum_const, hfilt, nsmul_eq_mul, Fintype.card_prod Active Dummy, Nat.cast_mul]
    have hD : (Fintype.card Dummy : ℝ) ≠ 0 := by positivity
    rw [mul_inv, mul_comm ((Fintype.card Active : ℝ)⁻¹), ← mul_assoc, mul_inv_cancel₀ hD, one_mul]
  unfold atMostKDistinctDist
  rw [← hfst, ← FinProb.map_unifUniv_equiv memEquiv, FinProb.map_map, FinProb.map_map]
  refine congrArg ((FinProb.unifUniv (Fin (n + k) → Fin k × Fin n)).map) ?_
  funext mem i
  rfl

/-- Exact `2`-probe adaptive `CellProbeTree` query algorithm over homogeneous `[n]`-alphabet cells
(`Fin (n + k) → Fin n`): probe cell `i < n` to read `v : Fin n`, reduce `j = v % k`, and probe
cell `n + j` to output `r_j : Fin n`. -/
def adaptiveAtMostKTreeHomog (n k : ℕ) (hk : 0 < k) (i : Fin n) :
    CellProbeTree (n + k) (Fin n) (Fin n) :=
  .branch ⟨i.1, by omega⟩ fun v =>
    .branch ⟨n + v.1 % k, by have hlt := Nat.mod_lt v.1 hk; omega⟩ fun w =>
      .leaf w

/-- Every homogeneous coordinate tree `adaptiveAtMostKTreeHomog n k hk i` has probe depth `≤ 2`. -/
theorem adaptiveAtMostKTreeHomog_depth_le_two (n k : ℕ) (hk : 0 < k) (i : Fin n) :
    (adaptiveAtMostKTreeHomog n k hk i).HasDepthLe 2 :=
  .branch _ _ 1 fun _ => .branch _ _ 0 fun _ => .leaf _ 0

/-- Whenever `k ∣ n` (`0 < k`, `0 < n`), the `2`-probe adaptive homogeneous `[n]`-cell trees
`adaptiveAtMostKTreeHomog` sample `atMostKDistinctDist n k` with **zero** statistical distance! -/
theorem yz24_theorem5_adaptive_two_probe_homog {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hdvd : k ∣ n) :
    letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    (∀ i : Fin n, (adaptiveAtMostKTreeHomog n k hk i).HasDepthLe 2) ∧
    (FinProb.unifUniv (Fin (n + k) → Fin n)).map
      (fun mem i => (adaptiveAtMostKTreeHomog n k hk i).eval mem) =
      atMostKDistinctDist n k hn hk := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  refine ⟨adaptiveAtMostKTreeHomog_depth_le_two n k hk, ?_⟩
  obtain ⟨q, hnq⟩ := hdvd
  have hq_pos : 0 < q := by
    by_contra hq0
    have h0 : q = 0 := by omega
    rw [h0, mul_zero] at hnq
    omega
  let finSplit : Fin n ≃ Fin k × Fin q :=
    { toFun := fun v =>
        (⟨v.1 % k, Nat.mod_lt v.1 hk⟩,
         ⟨v.1 / k, (Nat.div_lt_iff_lt_mul hk).mpr (by linarith [v.2])⟩)
      invFun := fun p =>
        ⟨k * p.2.1 + p.1.1, by
          have hp2 : p.2.1 + 1 ≤ q := p.2.2
          have hp1 : p.1.1 < k := p.1.2
          nlinarith⟩
      left_inv := fun v => Fin.ext (Nat.div_add_mod v.1 k)
      right_inv := fun p => by
        apply Prod.ext <;> apply Fin.ext <;> dsimp only
        · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt p.1.2]
        · rw [add_comm, mul_comm k p.2.1, Nat.add_mul_div_right _ _ hk,
            Nat.div_eq_zero_iff.mpr (Or.inr p.1.2), zero_add] }
  haveI : Nonempty (Fin q) := ⟨⟨0, hq_pos⟩⟩
  let Active := (Fin k → Fin n) × (Fin n → Fin k)
  let Dummy := Fin n → Fin q
  let memEquiv : (Fin (n + k) → Fin n) ≃ Active × Dummy :=
    { toFun := fun mem =>
        (((fun j => mem ⟨n + j.1, by omega⟩), (fun i => (finSplit (mem ⟨i.1, by omega⟩)).1)),
         fun i => (finSplit (mem ⟨i.1, by omega⟩)).2)
      invFun := fun p m =>
        if hm : m.1 < n then finSplit.symm (p.1.2 ⟨m.1, hm⟩, p.2 ⟨m.1, hm⟩)
        else p.1.1 ⟨m.1 - n, by omega⟩
      left_inv := fun mem => by
        funext m
        dsimp only
        by_cases hm : m.1 < n
        · simp [hm, Prod.mk.eta, Equiv.symm_apply_apply]
        · have heq : (⟨n + (m.1 - n), by omega⟩ : Fin (n + k)) = m := Fin.ext (by dsimp; omega)
          simp [hm, heq]
      right_inv := fun p => by
        apply Prod.ext
        · apply Prod.ext <;> funext x <;> dsimp only
          · have hnot : ¬(n + x.1 < n) := by omega
            simp [hnot]
          · simp [x.2, Equiv.apply_symm_apply]
        · funext x
          dsimp only
          simp [x.2, Equiv.apply_symm_apply] }
  have hfst : (FinProb.unifUniv (Active × Dummy)).map Prod.fst = FinProb.unifUniv Active := by
    ext a
    dsimp only [FinProb.map]
    simp_rw [FinProb.unifUniv_pmf]
    have hfilt : (Finset.univ.filter fun p : Active × Dummy => p.1 = a).card =
        Fintype.card Dummy := by
      refine Finset.card_bij (fun p _ => p.2) (fun _ _ => Finset.mem_univ _)
        (fun p₁ h₁ p₂ h₂ heq =>
          Prod.ext ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm) heq)
        (fun d _ => ⟨(a, d), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
    rw [Finset.sum_const, hfilt, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul]
    have hq_ne : (Fintype.card Dummy : ℝ) ≠ 0 := by positivity
    rw [mul_inv, mul_comm ((Fintype.card Active : ℝ)⁻¹), ← mul_assoc, mul_inv_cancel₀ hq_ne,
      one_mul]
  unfold atMostKDistinctDist
  rw [← hfst, ← FinProb.map_unifUniv_equiv memEquiv, FinProb.map_map, FinProb.map_map]
  refine congrArg ((FinProb.unifUniv (Fin (n + k) → Fin n)).map) ?_
  funext mem i
  rfl

/-- **`Theorem 5` Non-Adaptive Lower Bound (`Yu & Zhan 2024`, §1 & §3.2):**
For all `0 < δ < 1`, `n, k, h, s, ℓ : ℕ` satisfying `160 ≤ k`, `12 * k < n`,
`(k : ℝ) ≤ (n : ℝ) ^ (1 - δ)`, `150 ≤ δ * Real.logb 2 (n : ℝ)`, `0 < h ≤ 6 * k`,
`(h * Nat.clog 2 n : ℝ) ≤ (δ / 30) * (k : ℝ) * Real.logb 2 (n : ℝ)`, `2 * s ^ 2 ≤ h`, and
`Theorem 1`'s locality condition at subset size `6 * k`, every `s`-local map
`f : (Fin ℓ → Fin n) → (Fin n → Fin n)` satisfies
`tvDist (U.map f) (atMostKDistinctDist n k hn hk) > 1 - 2^{-k / 160}`. -/
theorem yz24_theorem5_nonadaptive_quantitative {n k h s ℓ : ℕ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hk160 : 160 ≤ k) (h12k : 12 * k < n)
    (hk_ub : (k : ℝ) ≤ (n : ℝ) ^ (1 - δ))
    (hlog_big : 150 ≤ δ * Real.logb 2 (n : ℝ))
    (hh_pos : 0 < h) (hh_6k : h ≤ 6 * k)
    (hh_comm : ((h * Nat.clog 2 n : ℕ) : ℝ) ≤ (δ / 30) * (k : ℝ) * Real.logb 2 (n : ℝ))
    (hh_s2 : 2 * s ^ 2 ≤ h)
    (hs_log : (s : ℝ) ≤
      Real.logb 2 ((n : ℝ) / (2 * ((6 * k : ℕ) : ℝ))) /
        (Real.logb 2 (8 * ((6 * k : ℕ) : ℝ) / (h : ℝ)) +
          4 * Real.logb 2
            (Nat.ceil (Real.logb 2 ((n : ℝ) / (2 * ((6 * k : ℕ) : ℝ)))) : ℝ)))
    (f : (Fin ℓ → Fin n) → (Fin n → Fin n)) (hloc : IsSLocalMap f s) :
    let hn : 0 < n := by omega
    let hk : 0 < k := by omega
    letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let ε : ℝ := (2 : ℝ) ^ (-(k : ℝ) / 160)
    1 - ε < tvDist ((FinProb.unifUniv (Fin ℓ → Fin n)).map f) (atMostKDistinctDist n k hn hk) ∧
    1 - ε ≤ tvDist ((FinProb.unifUniv (Fin ℓ → Fin n)).map f) (atMostKDistinctDist n k hn hk) := by
  intro hn hk ε
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hcor13 := yz24_corollary13_sampled_pair_comm_lb hδ0 hδ1 hk160 (by omega) hk_ub hlog_big hh_comm
  rcases hcor13 with ⟨hε_pos, hε_lt1, hnot_samp⟩
  have hcomm_lb : ∀ I : Finset (Fin n), I.card = 6 * k →
      ¬HasMultiPartySampCost (marginalOn (atMostKDistinctDist n k hn hk) I)
        (1 - ε) (h * Nat.clog 2 n) := by
    intro I hIcard hprot
    obtain ⟨I₁, hI₁_sub, hI₁_card⟩ := Finset.exists_subset_card_eq (s := I)
      (n := 3 * k) (by omega)
    let I₂ : Finset (Fin n) := I \ I₁
    have hdisj : Disjoint I₁ I₂ := Finset.disjoint_sdiff
    have hun : I = I₁ ∪ I₂ := (Finset.union_sdiff_of_subset hI₁_sub).symm
    have hI₂_card : I₂.card = 3 * k := by
      dsimp only [I₂]
      rw [Finset.card_sdiff_of_subset hI₁_sub, hIcard, hI₁_card]
      omega
    have htwo := hasMultiPartySampCost_merge_two_party hdisj hun hprot
    have htwo_img := HasTwoPartySampCost.map_prod htwo
      (fun v₁ => Finset.univ.image v₁) (fun v₂ => Finset.univ.image v₂)
    rw [atMostKDistinctDist_disjoint_images_eq_sampledPairDist hn hk hdisj hun hI₁_card hI₂_card]
      at htwo_img
    exact hnot_samp htwo_img
  exact yz24_theorem1_local_sampling_to_comm hh_pos hh_6k (by omega : 2 * (6 * k) < n)
    hε_pos (le_of_lt hε_lt1) (atMostKDistinctDist n k hn hk) hcomm_lb hh_s2 hs_log f hloc

/-- **`Theorem 5` — `2`-Probe Adaptive vs. `Ω(log n / log log n)` Non-Adaptive Cell-Probe
Sampling Separation (`Yu & Zhan 2024`, §1 & §3.2):**
For every `δ ∈ (0, 1)`, there exist positive constants `c₁ > 0` (`c₁ = min (δ / 40) (1 / 80)`)
and `N₀ ≥ 16` such that for all `n ≥ N₀` and every `k : ℕ` satisfying
`(n : ℝ) ^ (1 - (δ + 1) / 2) ≤ (k : ℝ) ≤ (n : ℝ) ^ (1 - δ)` (for instance `k = ⌊n^{1 - δ}⌋`):
1. **Adaptive Upper Bound (`2` Probes, `0` Error):** `atMostKDistinctDist n k` is sampled **exactly**
   (`tvDist = 0`) by `2`-probe adaptive `CellProbeTree`s (`HasDepthLe 2`) over `n + k` uniform cells
   (over `[k]^n × [n]^k` for all `k`, and over homogeneous `[n]^{n + k}` whenever `k ∣ n`).
2. **Non-Adaptive Lower Bound (`Ω(log n / log log n)` Probes, `1 - 2^{-Ω(k)}` Error):** Every
   `s`-local map `f : (Fin ℓ → Fin n) → (Fin n → Fin n)` with
   `s ≤ c₁ * log₂ n / log₂ (log₂ n)` has statistical distance
   `tvDist (U.map f) (atMostKDistinctDist n k) ≥ 1 - 2^{-k / 160}`. -/
theorem yz24_theorem5_adaptive_vs_nonadaptive_separation {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ (c₁ : ℝ) (N₀ : ℕ) (_hN₀ : 16 ≤ N₀),
      0 < c₁ ∧
      ∀ (n : ℕ) (_hn : N₀ ≤ n) (k : ℕ) (_hk160 : 160 ≤ k),
        (60 / δ) * (3 * (Real.logb 2 (n : ℝ)) ^ 2) ≤ (k : ℝ) →
        (k : ℝ) ≤ (n : ℝ) ^ (1 - δ) →
        let hn_pos : 0 < n := by omega
        let hk_pos : 0 < k := by omega
        letI : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
        letI : Nonempty (Fin k) := ⟨⟨0, hk_pos⟩⟩
        ((∀ i : Fin n, (adaptiveAtMostKTreePair n k i).HasDepthLe 2) ∧
          (FinProb.unifUniv (Fin (n + k) → Fin k × Fin n)).map
            (fun mem i => (adaptiveAtMostKTreePair n k i).eval mem) =
            atMostKDistinctDist n k hn_pos hk_pos) ∧
        (∀ s ℓ : ℕ,
          (s : ℝ) ≤ c₁ * Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ)) →
          ∀ f : (Fin ℓ → Fin n) → (Fin n → Fin n), IsSLocalMap f s →
            1 - (2 : ℝ) ^ (-(k : ℝ) / 160) ≤
              tvDist ((FinProb.unifUniv (Fin ℓ → Fin n)).map f)
                (atMostKDistinctDist n k hn_pos hk_pos)) := by
  let c₁ : ℝ := min (δ / 40) (1 / 80)
  have hc₁_pos : 0 < c₁ := lt_min (by positivity) (by norm_num)
  let L_req : ℝ := max (150 / δ) ((5760 / δ) + 16)
  let N₀ : ℕ := max 65536 (Nat.ceil ((2 : ℝ) ^ L_req))
  refine ⟨c₁, N₀, le_trans (by decide : 16 ≤ 65536) (le_max_left _ _), hc₁_pos, ?_⟩
  intro n hn k hk160 hk_lb_s hk_ub hn_pos hk_pos
  haveI : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  haveI : Nonempty (Fin k) := ⟨⟨0, hk_pos⟩⟩
  refine ⟨yz24_theorem5_adaptive_two_probe_pair_alphabet hn_pos hk_pos, ?_⟩
  intro s ℓ hs_ub f hloc
  let L : ℝ := Real.logb 2 (n : ℝ)
  have hn_65536 : 65536 ≤ n := le_trans (le_max_left _ _) hn
  have hn_Lreq : (2 : ℝ) ^ L_req ≤ (n : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast (le_trans (le_max_right _ _) hn))
  have hL_ge_req : L_req ≤ L := by
    have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hn_Lreq
    rwa [Real.logb_rpow_eq_mul_logb_of_pos (by norm_num),
      Real.logb_self_eq_one (by norm_num), mul_one] at h1
  have hL_ge16 : 16 ≤ L := by
    have hpos5 : (0 : ℝ) ≤ 5760 / δ := by positivity
    exact le_trans (le_trans (by linarith) (le_max_right _ _)) hL_ge_req
  have hlogL_ge4 : 4 ≤ Real.logb 2 L := by
    have h4 : (4 : ℝ) = Real.logb 2 (16 : ℝ) := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num,
        Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
      norm_num
    rw [h4]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hL_ge16
  have hδL_150 : 150 ≤ δ * L := by
    have h1 : 150 / δ ≤ L := le_trans (le_max_left _ _) hL_ge_req
    exact (div_le_iff₀' hδ0).mp h1
  have h16_le_nδ2 : (16 : ℝ) ≤ (n : ℝ) ^ (δ / 2) := by
    have h4_le : (4 : ℝ) ≤ (δ / 2) * L := by linarith
    have hr := Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) (by norm_num) h4_le
    rw [mul_comm (δ / 2) L, Real.rpow_mul (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) (by positivity)] at hr
    have h24 : (2 : ℝ) ^ (4 : ℝ) = 16 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    rwa [h24] at hr
  have h12k_lt_n : 12 * k < n := by
    have h12_lt : (12 : ℝ) < (n : ℝ) ^ δ := by
      have h2 : (n : ℝ) ^ (δ / 2) ≤ (n : ℝ) ^ δ :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)
      linarith
    have hr : 12 * (k : ℝ) < (n : ℝ) := by
      calc
        12 * (k : ℝ) ≤ 12 * (n : ℝ) ^ (1 - δ) :=
          mul_le_mul_of_nonneg_left hk_ub (by norm_num)
        _ < (n : ℝ) ^ δ * (n : ℝ) ^ (1 - δ) :=
              mul_lt_mul_of_pos_right h12_lt (by positivity)
        _ = (n : ℝ) := by
              rw [← Real.rpow_add (by positivity), add_sub_cancel, Real.rpow_one]
    exact_mod_cast hr
  let h : ℕ := Nat.floor ((δ / 60) * (k : ℝ))
  have hs_le_L : (s : ℝ) ≤ L := by
    have h1 : c₁ ≤ 1 := le_trans (min_le_right _ _) (by norm_num)
    have h2 : c₁ * L / Real.logb 2 L ≤ 1 * L / 4 :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right h1 (by linarith))
        (by norm_num) hlogL_ge4
    linarith
  have hk_div : 3 * L ^ 2 ≤ (δ / 60) * (k : ℝ) := by
    have hm := (div_le_iff₀ hδ0).mp
      (show 60 * (3 * L ^ 2) / δ ≤ (k : ℝ) by simpa [div_mul_eq_mul_div] using hk_lb_s)
    linarith
  have hδk_ge20 : (20 : ℝ) ≤ (δ / 60) * (k : ℝ) := by nlinarith [hL_ge16, hk_div]
  have hh_s2_r : 2 * (s : ℝ) ^ 2 + 1 ≤ (δ / 60) * (k : ℝ) := by
    have hsq : 2 * (s : ℝ) ^ 2 + 1 ≤ 3 * L ^ 2 := by
      have hp : (s : ℝ) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg s) hs_le_L 2
      nlinarith
    exact hsq.trans hk_div
  have hh_s2 : 2 * s ^ 2 ≤ h := by
    have hlt : (δ / 60) * (k : ℝ) < (h : ℝ) + 1 := Nat.lt_floor_add_one ((δ / 60) * (k : ℝ))
    have hr : (2 * (s : ℝ) ^ 2) < (h : ℝ) + 1 := by linarith
    have hnat_lt : 2 * s ^ 2 < h + 1 := by exact_mod_cast hr
    omega
  have hh_pos : 0 < h := by
    have hlt : (δ / 60) * (k : ℝ) < (h : ℝ) + 1 := Nat.lt_floor_add_one ((δ / 60) * (k : ℝ))
    have hr : (1 : ℝ) < (h : ℝ) := by linarith
    have hnat : 1 < h := by exact_mod_cast hr
    omega
  have hh_6k : h ≤ 6 * k := by
    have hfl : (h : ℝ) ≤ (δ / 60) * (k : ℝ) := Nat.floor_le (by positivity)
    have hr : (h : ℝ) ≤ 6 * (k : ℝ) := by nlinarith
    exact_mod_cast hr
  have hclog_le : (Nat.clog 2 n : ℝ) ≤ 2 * L := clog_two_le_two_mul_logb (by omega)
  have hh_comm : ((h * Nat.clog 2 n : ℕ) : ℝ) ≤ (δ / 30) * (k : ℝ) * L := by
    push_cast
    have hfl : (h : ℝ) ≤ (δ / 60) * (k : ℝ) := Nat.floor_le (by positivity)
    calc
      (h : ℝ) * (Nat.clog 2 n : ℝ)
          ≤ ((δ / 60) * (k : ℝ)) * (2 * L) :=
            mul_le_mul hfl hclog_le (Nat.cast_nonneg _) (by positivity)
      _ = (δ / 30) * (k : ℝ) * L := by ring
  have hs_log : (s : ℝ) ≤
      Real.logb 2 ((n : ℝ) / (2 * ((6 * k : ℕ) : ℝ))) /
        (Real.logb 2 (8 * ((6 * k : ℕ) : ℝ) / (h : ℝ)) +
          4 * Real.logb 2
            (Nat.ceil (Real.logb 2 ((n : ℝ) / (2 * ((6 * k : ℕ) : ℝ)))) : ℝ)) := by
    have hnum_ratio : (n : ℝ) ^ (δ / 2) ≤ (n : ℝ) / (2 * ((6 * k : ℕ) : ℝ)) := by
      push_cast
      rw [le_div_iff₀ (by positivity)]
      calc
        (n : ℝ) ^ (δ / 2) * (2 * (6 * (k : ℝ)))
            = ((n : ℝ) ^ (δ / 2) * 12) * (k : ℝ) := by ring
        _ ≤ ((n : ℝ) ^ (δ / 2) * (n : ℝ) ^ (δ / 2)) * (n : ℝ) ^ (1 - δ) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hk_ub
                (Nat.cast_nonneg k) (by positivity)
        _ = (n : ℝ) := by
              rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity),
                show δ / 2 + δ / 2 + (1 - δ) = (1 : ℝ) by ring, Real.rpow_one]
    have hnum_ge : (δ / 2) * L ≤ Real.logb 2 ((n : ℝ) / (2 * ((6 * k : ℕ) : ℝ))) := by
      have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hnum_ratio
      rwa [Real.logb_rpow_eq_mul_logb_of_pos (by positivity)] at h1
    have hnum_le_L : Real.logb 2 ((n : ℝ) / (2 * ((6 * k : ℕ) : ℝ))) ≤ L := by
      refine Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
      apply div_le_self (by positivity)
      push_cast
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      linarith
    have hL₀_le :
        (Nat.ceil (Real.logb 2 ((n : ℝ) / (2 * ((6 * k : ℕ) : ℝ)))) : ℝ) ≤ 2 * L := by
      have hlt1 := Nat.ceil_lt_add_one (le_trans (by positivity) hnum_ge)
      linarith
    have hL₀_pos :
        (0 : ℝ) < (Nat.ceil (Real.logb 2 ((n : ℝ) / (2 * ((6 * k : ℕ) : ℝ)))) : ℝ) := by
      have hp : 0 < Real.logb 2 ((n : ℝ) / (2 * ((6 * k : ℕ) : ℝ))) :=
        lt_of_lt_of_le (by positivity) hnum_ge
      exact_mod_cast (Nat.ceil_pos.mpr hp)
    have hterm2_ub :
        4 * Real.logb 2
          (Nat.ceil (Real.logb 2 ((n : ℝ) / (2 * ((6 * k : ℕ) : ℝ)))) : ℝ) ≤
            5 * Real.logb 2 L := by
      have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) hL₀_pos hL₀_le
      rw [Real.logb_mul (by norm_num) (by linarith),
        Real.logb_self_eq_one (by norm_num)] at h1
      linarith
    have hh_ge_half : (δ / 120) * (k : ℝ) ≤ (h : ℝ) := by
      have hlt : (δ / 60) * (k : ℝ) < (h : ℝ) + 1 := Nat.lt_floor_add_one ((δ / 60) * (k : ℝ))
      linarith
    have hterm1_ub : Real.logb 2 (8 * ((6 * k : ℕ) : ℝ) / (h : ℝ)) ≤ 5 * Real.logb 2 L := by
      have hrat : 8 * ((6 * k : ℕ) : ℝ) / (h : ℝ) ≤ L := by
        have h5760_L : 5760 / δ ≤ L :=
          le_trans (by linarith [le_max_right (150 / δ) ((5760 / δ) + 16)]) hL_ge_req
        push_cast
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (h : ℝ))]
        calc
          8 * (6 * (k : ℝ)) = (5760 / δ) * ((δ / 120) * (k : ℝ)) := by field_simp; ring
          _ ≤ L * (h : ℝ) :=
            mul_le_mul h5760_L hh_ge_half (by positivity) (le_trans (by positivity) h5760_L)
      have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hrat
      linarith
    have hden_pos :
        0 < Real.logb 2 (8 * ((6 * k : ℕ) : ℝ) / (h : ℝ)) +
          4 * Real.logb 2
            (Nat.ceil (Real.logb 2 ((n : ℝ) / (2 * ((6 * k : ℕ) : ℝ)))) : ℝ) := by
      have h8_le : (8 : ℝ) ≤ 8 * ((6 * k : ℕ) : ℝ) / (h : ℝ) := by
        push_cast
        rw [le_div_iff₀ (by positivity)]
        have hh_le : (h : ℝ) ≤ 6 * (k : ℝ) := by exact_mod_cast hh_6k
        linarith
      have hp1 : 0 < Real.logb 2 (8 * ((6 * k : ℕ) : ℝ) / (h : ℝ)) :=
        Real.logb_pos (by norm_num) (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 8) h8_le)
      have hL₀_ge1 : (1 : ℝ) ≤
          (Nat.ceil (Real.logb 2 ((n : ℝ) / (2 * ((6 * k : ℕ) : ℝ)))) : ℝ) := by
        have hc : 1 ≤ Nat.ceil (Real.logb 2 ((n : ℝ) / (2 * ((6 * k : ℕ) : ℝ)))) :=
          Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (lt_of_lt_of_le (by positivity) hnum_ge)).ne'
        exact_mod_cast hc
      have hp2 : 0 ≤ Real.logb 2
          (Nat.ceil (Real.logb 2 ((n : ℝ) / (2 * ((6 * k : ℕ) : ℝ)))) : ℝ) :=
        Real.logb_nonneg (by norm_num) hL₀_ge1
      linarith
    have hc₁_le : c₁ ≤ δ / 20 := le_trans (min_le_left _ _) (by linarith)
    calc
      (s : ℝ) ≤ c₁ * L / Real.logb 2 L := hs_ub
      _ ≤ ((δ / 20) * L) / Real.logb 2 L :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hc₁_le (by linarith)) (by linarith)
      _ = ((δ / 2) * L) / (10 * Real.logb 2 L) := by ring
      _ ≤ Real.logb 2 ((n : ℝ) / (2 * ((6 * k : ℕ) : ℝ))) /
            (Real.logb 2 (8 * ((6 * k : ℕ) : ℝ) / (h : ℝ)) +
              4 * Real.logb 2
                (Nat.ceil (Real.logb 2 ((n : ℝ) / (2 * ((6 * k : ℕ) : ℝ)))) : ℝ)) :=
            div_le_div₀ (le_trans (by positivity) hnum_ge) hnum_ge hden_pos (by linarith)
  exact (yz24_theorem5_nonadaptive_quantitative hδ0 hδ1 hk160 h12k_lt_n hk_ub hδL_150
    hh_pos hh_6k hh_comm hh_s2 hs_log f hloc).2

end PNP.YZ24PermutationAndAdaptiveSamplingTheorem
