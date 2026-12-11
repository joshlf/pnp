/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.LLSZ21LaminarUncrossingCutDimCore
import PNP.LLSZ21NearMinCutPhaseTransitionCore
import PNP.LLSZ21TreeFlowAndMergeTightnessCore
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Logic.Relation

/-!
# LLSZ '21 Module 2B: Direct Union (`⊕`), Separation (`sep`), Merge (`mer`), & `Lemmas 33–35`

This module formalizes Sections 2.2 and 6 of Troy Lee, Tongyang Li, Miklos Santha, and Shengyu
Zhang, *On the Cut Dimension of a Graph*, 36th Computational Complexity Conference (CCC 2021),
LIPIcs Vol. 200, Art. 15, pp. 15:1–15:35 (`https://doi.org/10.4230/LIPIcs.CCC.2021.15`;
arXiv:2011.05085, `https://doi.org/10.48550/arXiv.2011.05085`):

1. **Direct Union (`directUnion`) & Cut Dimension Additivity (`Section 1`, `Claim 7`):**
   - Defines the vertex-fused direct union `G₀ ⊕ G₁` on `Fin (n₀ + n₁ + 1)` (identifying vertex
     `0` of `G₀` and vertex `0` of `G₁`), proving `minCutWeight (G₀ ⊕ G₁) = min (λ₀, λ₁)` and
     `Claim 7`: `cdim(G₀ ⊕ G₁) = cdim(G₀) + cdim(G₁)` when `λ₀ = λ₁`, and `cdim(G_b)` when
     `λ_b < λ_{1-b}`.
2. **Separation (`sepLeft`, `sepRight`) & Merge (`merGraph`) Operations (`Section 2`, `Claim 8`):**
   - Formalizes contracting each side of a bipartition `Fin (n₀ + n₁)` into a fresh boundary vertex
     (`sepLeft`, `sepRight`) and the inverse merge operation `merGraph` (`w({x, y}) = w₀(x, v₁) * w₁(v₀, y)`),
     proving `Claim 8`: when both boundary star cuts have weight `1`, `sep(mer(G₀, G₁), Z) = (G₀, G₁)`
     and `w(Z) = 1`.
3. **Cycle Cut Dimension, Separation Decomposition, & Connected Equality (`Section 3`, `Lemmas 33–35`):**
   - Proves `Lemma 33` (`cdim(C₂) = 1` and `cdim(C_n) = n` for `n ≥ 3`).
   - Proves `Lemma 34` (`finrank(span M_b) = cdim(G_b)`) via explicit support-injective linear
     equivalences `sepLiftLeft` and `sepLiftRight`.
   - Proves `Lemma 35`: `cdim(G) ≤ cdim(G₀) + cdim(G₁) - 1`, with exact equality whenever the
     bipartite cut graph `G(Z)` is connected (`IsConnectedCut`), proved via `Relation.ReflTransGen`
     constancy of any vector in `span M₀ ⊓ span M₁`.

## References

- Troy Lee, Tongyang Li, Miklos Santha, and Shengyu Zhang (2021), *On the Cut Dimension of a
  Graph*, *36th CCC*, LIPIcs Vol. 200, Art. 15, pp. 15:1–15:35,
  `https://doi.org/10.4230/LIPIcs.CCC.2021.15`; arXiv:2011.05085,
  `https://doi.org/10.48550/arXiv.2011.05085`.
-/

set_option autoImplicit false

namespace PNP.LLSZ21DirectUnionAndSeparationCore

open scoped BigOperators
open PNP.LLSZ21LaminarUncrossingCutDimCore
open PNP.LLSZ21NearMinCutPhaseTransitionCore
open PNP.LLSZ21TreeFlowAndMergeTightnessCore

/-! ## Section 1: Direct Union (`directUnion`) & `Claim 7` -/

/-- Monotone embedding of `Fin (n₀ + 1)` into `Fin (n₀ + n₁ + 1)` fixing fused vertex `0`. -/
def duEmbed0 (n₀ n₁ : ℕ) (i : Fin (n₀ + 1)) : Fin (n₀ + n₁ + 1) :=
  ⟨i.val, by omega⟩

/-- Monotone embedding of `Fin (n₁ + 1)` into `Fin (n₀ + n₁ + 1)` fixing fused vertex `0` and
sending `j + 1` to `n₀ + j + 1`. -/
def duEmbed1 (n₀ n₁ : ℕ) (j : Fin (n₁ + 1)) : Fin (n₀ + n₁ + 1) :=
  if h : j.val = 0 then ⟨0, by omega⟩ else ⟨n₀ + j.val, by omega⟩

/-- `duEmbed0` is strictly monotone. -/
theorem duEmbed0_strictMono (n₀ n₁ : ℕ) : StrictMono (duEmbed0 n₀ n₁) := by
  intro a b hab; exact hab

/-- `duEmbed1` is strictly monotone. -/
theorem duEmbed1_strictMono (n₀ n₁ : ℕ) : StrictMono (duEmbed1 n₀ n₁) := by
  intro a b hab
  dsimp only [duEmbed1]
  split_ifs with ha hb hb
  · exfalso; have : a.val < b.val := hab; omega
  · show 0 < n₀ + b.val; have : a.val < b.val := hab; omega
  · exfalso; have : a.val < b.val := hab; omega
  · show n₀ + a.val < n₀ + b.val; have : a.val < b.val := hab; omega

/-- Edge-slot embedding from `EdgeSlot (n₀ + 1)` into `EdgeSlot (n₀ + n₁ + 1)`. -/
def duEdge0 (n₀ n₁ : ℕ) (e : EdgeSlot (n₀ + 1)) : EdgeSlot (n₀ + n₁ + 1) :=
  ⟨(duEmbed0 n₀ n₁ e.val.1, duEmbed0 n₀ n₁ e.val.2), duEmbed0_strictMono n₀ n₁ e.property⟩

/-- Edge-slot embedding from `EdgeSlot (n₁ + 1)` into `EdgeSlot (n₀ + n₁ + 1)`. -/
def duEdge1 (n₀ n₁ : ℕ) (e : EdgeSlot (n₁ + 1)) : EdgeSlot (n₀ + n₁ + 1) :=
  ⟨(duEmbed1 n₀ n₁ e.val.1, duEmbed1 n₀ n₁ e.val.2), duEmbed1_strictMono n₀ n₁ e.property⟩

/-- Direct union `G₀ ⊕ G₁` (`Definition 6`): fuses vertex `0` of `G₀ : WeightedGraph (n₀ + 1) F`
with vertex `0` of `G₁ : WeightedGraph (n₁ + 1) F`, assigning weight `0` to all cross edges. -/
def directUnion {n₀ n₁ : ℕ} {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (G₀ : WeightedGraph (n₀ + 1) F) (G₁ : WeightedGraph (n₁ + 1) F) :
    WeightedGraph (n₀ + n₁ + 1) F where
  w e :=
    if h0 : e.val.2.val ≤ n₀ then
      G₀.w ⟨(⟨e.val.1.val, by have := e.property; omega⟩, ⟨e.val.2.val, by omega⟩), e.property⟩
    else if h1 : e.val.1.val = 0 then
      G₁.w ⟨(⟨0, by omega⟩, ⟨e.val.2.val - n₀, by have := e.val.2.isLt; omega⟩), by
        show 0 < e.val.2.val - n₀; omega⟩
    else if h2 : n₀ < e.val.1.val then
      G₁.w ⟨(⟨e.val.1.val - n₀, by have := e.val.1.isLt; omega⟩,
        ⟨e.val.2.val - n₀, by have := e.val.2.isLt; omega⟩), by
        have := e.property; show e.val.1.val - n₀ < e.val.2.val - n₀; omega⟩
    else 0
  w_nonneg e := by
    split_ifs
    · exact G₀.w_nonneg _
    · exact G₁.w_nonneg _
    · exact G₁.w_nonneg _
    · exact le_rfl

/-- Pullback of a shore `X ⊆ Fin (n₀ + n₁ + 1)` to `Fin (n₀ + 1)`. -/
def duPull0 (n₀ n₁ : ℕ) (X : Finset (Fin (n₀ + n₁ + 1))) : Finset (Fin (n₀ + 1)) :=
  Finset.univ.filter fun i => duEmbed0 n₀ n₁ i ∈ X

/-- Pullback of a shore `X ⊆ Fin (n₀ + n₁ + 1)` to `Fin (n₁ + 1)`. -/
def duPull1 (n₀ n₁ : ℕ) (X : Finset (Fin (n₀ + n₁ + 1))) : Finset (Fin (n₁ + 1)) :=
  Finset.univ.filter fun j => duEmbed1 n₀ n₁ j ∈ X

/-- Exact additive decomposition of cut weight in a direct union:
`cutWeight (directUnion G₀ G₁) X = cutWeight G₀ (duPull0 X) + cutWeight G₁ (duPull1 X)`. -/
theorem cutWeight_directUnion {n₀ n₁ : ℕ} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (G₀ : WeightedGraph (n₀ + 1) F) (G₁ : WeightedGraph (n₁ + 1) F)
    (X : Finset (Fin (n₀ + n₁ + 1))) :
    cutWeight (directUnion G₀ G₁) X =
      cutWeight G₀ (duPull0 n₀ n₁ X) + cutWeight G₁ (duPull1 n₀ n₁ X) := by
  let S0 : Finset (EdgeSlot (n₀ + n₁ + 1)) := Finset.univ.image (duEdge0 n₀ n₁)
  let S1 : Finset (EdgeSlot (n₀ + n₁ + 1)) := Finset.univ.image (duEdge1 n₀ n₁)
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro e h0 h1
    obtain ⟨e₀, _, rfl⟩ := Finset.mem_image.mp h0
    obtain ⟨e₁, _, heq⟩ := Finset.mem_image.mp h1
    have h2 : (duEmbed1 n₀ n₁ e₁.val.2).val = (duEmbed0 n₀ n₁ e₀.val.2).val :=
      congrArg (fun x : EdgeSlot (n₀ + n₁ + 1) => x.val.2.val) heq
    have hlt0 : e₀.val.2.val ≤ n₀ := by have := e₀.val.2.isLt; omega
    have hpos1 : e₁.val.2.val ≠ 0 := by have := e₁.property; omega
    dsimp only [duEmbed1, duEmbed0] at h2
    simp only [hpos1, ↓reduceDIte] at h2
    omega
  have hout : ∀ e : EdgeSlot (n₀ + n₁ + 1), e ∉ S0 ∪ S1 → (directUnion G₀ G₁).w e = 0 := by
    intro e hnot
    simp only [Finset.mem_union, S0, S1, Finset.mem_image, Finset.mem_univ, true_and,
      not_or, not_exists] at hnot
    dsimp only [directUnion]
    split_ifs with h0 h1 h2
    · exfalso
      apply hnot.1 ⟨(⟨e.val.1.val, by have := e.property; omega⟩, ⟨e.val.2.val, by omega⟩),
        e.property⟩
      apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> rfl
    · exfalso
      apply hnot.2 ⟨(⟨0, by omega⟩, ⟨e.val.2.val - n₀, by have := e.val.2.isLt; omega⟩), by
        show 0 < e.val.2.val - n₀; omega⟩
      apply Subtype.ext; apply Prod.ext <;> apply Fin.ext
      · simp [duEdge1, duEmbed1, h1]
      · have hne : e.val.2.val - n₀ ≠ 0 := by omega
        simp [duEdge1, duEmbed1, hne]; omega
    · exfalso
      apply hnot.2 ⟨(⟨e.val.1.val - n₀, by have := e.val.1.isLt; omega⟩,
        ⟨e.val.2.val - n₀, by have := e.val.2.isLt; omega⟩), by
        have := e.property; show e.val.1.val - n₀ < e.val.2.val - n₀; omega⟩
      apply Subtype.ext; apply Prod.ext <;> apply Fin.ext
      · have hne : e.val.1.val - n₀ ≠ 0 := by omega
        simp [duEdge1, duEmbed1, hne]; omega
      · have hne : e.val.2.val - n₀ ≠ 0 := by omega
        simp [duEdge1, duEmbed1, hne]; omega
    · rfl
  have hinj0 : Function.Injective (duEdge0 n₀ n₁) := fun a b h => by
    apply Subtype.ext; apply Prod.ext
    · exact (duEmbed0_strictMono n₀ n₁).injective (congrArg (fun x => x.val.1) h)
    · exact (duEmbed0_strictMono n₀ n₁).injective (congrArg (fun x => x.val.2) h)
  have hinj1 : Function.Injective (duEdge1 n₀ n₁) := fun a b h => by
    apply Subtype.ext; apply Prod.ext
    · exact (duEmbed1_strictMono n₀ n₁).injective (congrArg (fun x => x.val.1) h)
    · exact (duEmbed1_strictMono n₀ n₁).injective (congrArg (fun x => x.val.2) h)
  have hw0 : ∀ e₀ : EdgeSlot (n₀ + 1), (directUnion G₀ G₁).w (duEdge0 n₀ n₁ e₀) = G₀.w e₀ := by
    intro e₀
    dsimp only [directUnion, duEdge0, duEmbed0]
    have hle : e₀.val.2.val ≤ n₀ := by have := e₀.val.2.isLt; omega
    simp only [hle, ↓reduceDIte]
  have hw1 : ∀ e₁ : EdgeSlot (n₁ + 1), (directUnion G₀ G₁).w (duEdge1 n₀ n₁ e₁) = G₁.w e₁ := by
    intro e₁
    dsimp only [directUnion, duEdge1, duEmbed1]
    have h2ne : e₁.val.2.val ≠ 0 := by have := e₁.property; omega
    simp only [h2ne, ↓reduceDIte]
    have hnot0 : ¬(n₀ + e₁.val.2.val ≤ n₀) := by omega
    simp only [hnot0, ↓reduceDIte]
    by_cases h10 : e₁.val.1.val = 0
    · simp only [h10, ↓reduceDIte]
      congr 1; apply Subtype.ext; apply Prod.ext <;> apply Fin.ext
      · exact h10.symm
      · dsimp; omega
    · simp only [h10, ↓reduceDIte]
      have hgt : n₀ < n₀ + e₁.val.1.val := by omega
      have hne0 : n₀ + e₁.val.1.val ≠ 0 := by omega
      simp only [hne0, hgt, ↓reduceDIte]
      congr 1; apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
  unfold cutWeight
  rw [← Finset.sum_subset (Finset.subset_univ (S0 ∪ S1))]
  · rw [Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h => hinj0 h),
      Finset.sum_image (fun a _ b _ h => hinj1 h)]
    congr 1
    · refine Finset.sum_congr rfl fun e₀ _ => ?_
      rw [hw0 e₀]
      have hcr : edgeCrosses X (duEdge0 n₀ n₁ e₀) ↔ edgeCrosses (duPull0 n₀ n₁ X) e₀ := by
        simp [edgeCrosses, duEdge0, duPull0]
      by_cases h : edgeCrosses (duPull0 n₀ n₁ X) e₀ <;> simp [h, hcr]
    · refine Finset.sum_congr rfl fun e₁ _ => ?_
      rw [hw1 e₁]
      have hcr : edgeCrosses X (duEdge1 n₀ n₁ e₁) ↔ edgeCrosses (duPull1 n₀ n₁ X) e₁ := by
        simp [edgeCrosses, duEdge1, duPull1]
      by_cases h : edgeCrosses (duPull1 n₀ n₁ X) e₁ <;> simp [h, hcr]
  · intro e _ hnot
    rw [hout e hnot]
    split_ifs <;> rfl

/-- Zero-extension linear embedding of `EdgeSlot (n₀ + 1) → F` into `EdgeSlot (n₀ + n₁ + 1) → F`
along `duEdge0`. -/
def duLift0 (n₀ n₁ : ℕ) (F : Type) [Field F] :
    (EdgeSlot (n₀ + 1) → F) →ₗ[F] (EdgeSlot (n₀ + n₁ + 1) → F) where
  toFun v e :=
    if h0 : e.val.2.val ≤ n₀ then
      v ⟨(⟨e.val.1.val, by have := e.property; omega⟩, ⟨e.val.2.val, by omega⟩), e.property⟩
    else 0
  map_add' u v := by funext e; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c v := by funext e; simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

/-- Zero-extension linear embedding of `EdgeSlot (n₁ + 1) → F` into `EdgeSlot (n₀ + n₁ + 1) → F`
along `duEdge1`. -/
def duLift1 (n₀ n₁ : ℕ) (F : Type) [Field F] :
    (EdgeSlot (n₁ + 1) → F) →ₗ[F] (EdgeSlot (n₀ + n₁ + 1) → F) where
  toFun v e :=
    if h0 : e.val.2.val ≤ n₀ then 0
    else if h1 : e.val.1.val = 0 then
      v ⟨(⟨0, by omega⟩, ⟨e.val.2.val - n₀, by have := e.val.2.isLt; omega⟩), by
        show 0 < e.val.2.val - n₀; omega⟩
    else if h2 : n₀ < e.val.1.val then
      v ⟨(⟨e.val.1.val - n₀, by have := e.val.1.isLt; omega⟩,
        ⟨e.val.2.val - n₀, by have := e.val.2.isLt; omega⟩), by
        have := e.property; show e.val.1.val - n₀ < e.val.2.val - n₀; omega⟩
    else 0
  map_add' u v := by funext e; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c v := by funext e; simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

/-- `duLift0` is injective. -/
theorem duLift0_injective (n₀ n₁ : ℕ) (F : Type) [Field F] :
    Function.Injective (duLift0 n₀ n₁ F) := by
  intro u v huv
  funext e₀
  have h := congrFun huv (duEdge0 n₀ n₁ e₀)
  dsimp only [duLift0, LinearMap.coe_mk, AddHom.coe_mk, duEdge0, duEmbed0] at h
  have hle : e₀.val.2.val ≤ n₀ := by have := e₀.val.2.isLt; omega
  simp only [hle, ↓reduceDIte] at h
  have heq : (⟨(⟨e₀.val.1.val, by have := e₀.property; omega⟩, ⟨e₀.val.2.val, by omega⟩),
      e₀.property⟩ : EdgeSlot (n₀ + 1)) = e₀ := by
    apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> rfl
  rwa [heq] at h

/-- `duLift1` is injective. -/
theorem duLift1_injective (n₀ n₁ : ℕ) (F : Type) [Field F] :
    Function.Injective (duLift1 n₀ n₁ F) := by
  intro u v huv
  funext e₁
  have h := congrFun huv (duEdge1 n₀ n₁ e₁)
  dsimp only [duLift1, LinearMap.coe_mk, AddHom.coe_mk, duEdge1, duEmbed1] at h
  have h2ne : e₁.val.2.val ≠ 0 := by have := e₁.property; omega
  simp only [h2ne, ↓reduceDIte] at h
  have hnot0 : ¬(n₀ + e₁.val.2.val ≤ n₀) := by omega
  simp only [hnot0, ↓reduceDIte] at h
  by_cases h10 : e₁.val.1.val = 0
  · simp only [h10, ↓reduceDIte] at h
    have heq : (⟨(⟨0, by omega⟩, ⟨n₀ + e₁.val.2.val - n₀, by have := e₁.val.2.isLt; omega⟩), by
        show 0 < n₀ + e₁.val.2.val - n₀; omega⟩ : EdgeSlot (n₁ + 1)) = e₁ := by
      apply Subtype.ext; apply Prod.ext <;> apply Fin.ext
      · exact h10.symm
      · dsimp; omega
    rwa [heq] at h
  · simp only [h10, ↓reduceDIte] at h
    have hgt : n₀ < n₀ + e₁.val.1.val := by omega
    have hne0 : n₀ + e₁.val.1.val ≠ 0 := by omega
    simp only [hne0, hgt, ↓reduceDIte] at h
    have heq : (⟨(⟨n₀ + e₁.val.1.val - n₀, by have := e₁.val.1.isLt; omega⟩,
        ⟨n₀ + e₁.val.2.val - n₀, by have := e₁.val.2.isLt; omega⟩), by
        have := e₁.property; show n₀ + e₁.val.1.val - n₀ < n₀ + e₁.val.2.val - n₀; omega⟩ :
        EdgeSlot (n₁ + 1)) = e₁ := by
      apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
    rwa [heq] at h

/-- `duLift0` and `duLift1` have disjoint ranges (`range duLift0 ⊓ range duLift1 = ⊥`). -/
theorem duLift0_disjoint_duLift1 (n₀ n₁ : ℕ) (F : Type) [Field F] :
    Disjoint (LinearMap.range (duLift0 n₀ n₁ F)) (LinearMap.range (duLift1 n₀ n₁ F)) := by
  rw [Submodule.disjoint_def]
  rintro w ⟨u, rfl⟩ ⟨v, hv⟩
  funext e
  have he := congrFun hv e
  dsimp only [duLift0, duLift1, LinearMap.coe_mk, AddHom.coe_mk] at he ⊢
  by_cases h0 : e.val.2.val ≤ n₀
  · simp only [h0, ↓reduceDIte] at he ⊢
    exact he.symm
  · simp only [h0, ↓reduceDIte]; rfl

/-- **Claim 7 (`claim7_directUnion_cutDim`):** Let `G = directUnion G₀ G₁` on `n₀ + n₁ + 1`
vertices (`n₀, n₁ ≥ 1`), with `c₀ = minCutWeight G₀`, `c₁ = minCutWeight G₁`. Then
`minCutWeight G = min c₀ c₁`, and:
- if `c₀ = c₁`, then `cutDim G = cutDim G₀ + cutDim G₁`;
- if `c₀ < c₁`, then `cutDim G = cutDim G₀`;
- if `c₁ < c₀`, then `cutDim G = cutDim G₁`. -/
theorem claim7_directUnion_cutDim {n₀ n₁ : ℕ} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (hn₀ : 1 ≤ n₀) (hn₁ : 1 ≤ n₁)
    (G₀ : WeightedGraph (n₀ + 1) F) (G₁ : WeightedGraph (n₁ + 1) F) :
    let G := directUnion G₀ G₁
    let c₀ := minCutWeight G₀ (by omega)
    let c₁ := minCutWeight G₁ (by omega)
    minCutWeight G (by omega) = min c₀ c₁ ∧
      (c₀ = c₁ → cutDim G (by omega) = cutDim G₀ (by omega) + cutDim G₁ (by omega)) ∧
      (c₀ < c₁ → cutDim G (by omega) = cutDim G₀ (by omega)) ∧
      (c₁ < c₀ → cutDim G (by omega) = cutDim G₁ (by omega)) := by
  intro G c₀ c₁
  have hn : 2 ≤ n₀ + n₁ + 1 := by omega
  -- Lifting a `0`-avoiding shore `A ⊆ Fin (n₀ + 1)` to `Fin (n₀ + n₁ + 1)` gives `duPull0 = A`, `duPull1 = ∅`.
  have hpush0 : ∀ A : Finset (Fin (n₀ + 1)), (⟨0, by omega⟩ : Fin (n₀ + 1)) ∉ A →
      let X := A.image (duEmbed0 n₀ n₁)
      duPull0 n₀ n₁ X = A ∧ duPull1 n₀ n₁ X = ∅ ∧
        cutEdgeVec G X = duLift0 n₀ n₁ F (cutEdgeVec G₀ A) := by
    intro A hA0 X
    have hp0 : duPull0 n₀ n₁ X = A := by
      ext i
      simp only [duPull0, X, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun ⟨a, ha, h⟩ => (duEmbed0_strictMono n₀ n₁).injective h ▸ ha, fun hi => ⟨i, hi, rfl⟩⟩
    have hp1 : duPull1 n₀ n₁ X = ∅ := by
      ext j
      simp only [duPull1, X, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.notMem_empty, iff_false, not_exists, not_and]
      intro a ha heq
      have hv := congrArg Fin.val heq
      dsimp only [duEmbed0, duEmbed1] at hv
      split_ifs at hv with hj0
      · have ha0 : a = ⟨0, by omega⟩ := Fin.ext hv
        exact hA0 (ha0 ▸ ha)
      · dsimp only at hv; have := a.isLt; omega
    have hvec : cutEdgeVec G X = duLift0 n₀ n₁ F (cutEdgeVec G₀ A) := by
      funext e
      dsimp only [cutEdgeVec, duLift0, LinearMap.coe_mk, AddHom.coe_mk, G, directUnion]
      by_cases h0 : e.val.2.val ≤ n₀
      · simp only [h0, ↓reduceDIte]
        have hcr : edgeCrosses X e ↔ edgeCrosses A
            ⟨(⟨e.val.1.val, by have := e.property; omega⟩, ⟨e.val.2.val, by omega⟩), e.property⟩ := by
          have hm : ∀ k : Fin (n₀ + 1), duEmbed0 n₀ n₁ k ∈ X ↔ k ∈ A := by
            intro k; rw [← hp0]; simp [duPull0]
          have h1 : e.val.1 ∈ X ↔ (⟨e.val.1.val, by have := e.property; omega⟩ : Fin (n₀ + 1)) ∈ A :=
            hm ⟨e.val.1.val, by have := e.property; omega⟩
          have h2 : e.val.2 ∈ X ↔ (⟨e.val.2.val, by omega⟩ : Fin (n₀ + 1)) ∈ A :=
            hm ⟨e.val.2.val, by omega⟩
          simp only [edgeCrosses, h1, h2]
        exact ite_congr (propext (and_congr Iff.rfl hcr)) (fun _ => rfl) (fun _ => rfl)
      · simp only [h0, ↓reduceDIte]
        have hnot2 : e.val.2 ∉ X := by
          simp only [X, Finset.mem_image, not_exists, not_and]
          intro a _ heq
          have hv := congrArg Fin.val heq
          dsimp only [duEmbed0] at hv
          have := a.isLt; omega
        by_cases h1 : e.val.1.val = 0
        · have hnot1 : e.val.1 ∉ X := by
            simp only [X, Finset.mem_image, not_exists, not_and]
            intro a ha heq
            have hv := congrArg Fin.val heq
            dsimp only [duEmbed0] at hv
            have ha0 : a = ⟨0, by omega⟩ := Fin.ext (hv.trans h1)
            exact hA0 (ha0 ▸ ha)
          simp [edgeCrosses, hnot1, hnot2]
        · by_cases h2 : n₀ < e.val.1.val
          · have hnot1 : e.val.1 ∉ X := by
              simp only [X, Finset.mem_image, not_exists, not_and]
              intro a _ heq
              have hv := congrArg Fin.val heq
              dsimp only [duEmbed0] at hv
              have := a.isLt; omega
            simp [edgeCrosses, hnot1, hnot2]
          · simp [h1, h2]
    exact ⟨hp0, hp1, hvec⟩
  have hpush1 : ∀ B : Finset (Fin (n₁ + 1)), (⟨0, by omega⟩ : Fin (n₁ + 1)) ∉ B →
      let X := B.image (duEmbed1 n₀ n₁)
      duPull0 n₀ n₁ X = ∅ ∧ duPull1 n₀ n₁ X = B ∧
        cutEdgeVec G X = duLift1 n₀ n₁ F (cutEdgeVec G₁ B) := by
    intro B hB0 X
    have hp1 : duPull1 n₀ n₁ X = B := by
      ext j
      simp only [duPull1, X, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun ⟨b, hb, h⟩ => (duEmbed1_strictMono n₀ n₁).injective h ▸ hb, fun hj => ⟨j, hj, rfl⟩⟩
    have hp0 : duPull0 n₀ n₁ X = ∅ := by
      ext i
      simp only [duPull0, X, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.notMem_empty, iff_false, not_exists, not_and]
      intro b hb heq
      have hv := congrArg Fin.val heq
      dsimp only [duEmbed0, duEmbed1] at hv
      split_ifs at hv with hb0
      · have hb' : b = ⟨0, by omega⟩ := Fin.ext hb0
        exact hB0 (hb' ▸ hb)
      · dsimp only at hv; have := i.isLt; omega
    have hvec : cutEdgeVec G X = duLift1 n₀ n₁ F (cutEdgeVec G₁ B) := by
      funext e
      dsimp only [cutEdgeVec, duLift1, LinearMap.coe_mk, AddHom.coe_mk, G, directUnion]
      have hm : ∀ k : Fin (n₁ + 1), duEmbed1 n₀ n₁ k ∈ X ↔ k ∈ B := by
        intro k; rw [← hp1]; simp [duPull1]
      by_cases h0 : e.val.2.val ≤ n₀
      · simp only [h0, ↓reduceDIte]
        have hnot1 : e.val.1 ∉ X := by
          have : e.val.1 = duEmbed0 n₀ n₁ ⟨e.val.1.val, by have := e.property; omega⟩ := rfl
          rw [this]; intro h; have : (⟨e.val.1.val, by have := e.property; omega⟩ : Fin (n₀ + 1)) ∈
            duPull0 n₀ n₁ X := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
          rw [hp0] at this; simp at this
        have hnot2 : e.val.2 ∉ X := by
          have : e.val.2 = duEmbed0 n₀ n₁ ⟨e.val.2.val, by omega⟩ := rfl
          rw [this]; intro h; have : (⟨e.val.2.val, by omega⟩ : Fin (n₀ + 1)) ∈
            duPull0 n₀ n₁ X := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
          rw [hp0] at this; simp at this
        simp [edgeCrosses, hnot1, hnot2]
      · simp only [h0, ↓reduceDIte]
        have h2ne : e.val.2.val - n₀ ≠ 0 := by omega
        have he2_eq : e.val.2 = duEmbed1 n₀ n₁ ⟨e.val.2.val - n₀, by have := e.val.2.isLt; omega⟩ := by
          apply Fin.ext; simp [duEmbed1, h2ne]; omega
        have h2m : e.val.2 ∈ X ↔ (⟨e.val.2.val - n₀, by have := e.val.2.isLt; omega⟩ : Fin (n₁ + 1)) ∈ B := by
          have := hm ⟨e.val.2.val - n₀, by have := e.val.2.isLt; omega⟩
          rwa [← he2_eq] at this
        by_cases h1 : e.val.1.val = 0
        · simp only [h1, ↓reduceDIte]
          have he1_eq : e.val.1 = duEmbed1 n₀ n₁ ⟨0, by omega⟩ := by
            apply Fin.ext; dsimp [duEmbed1]; exact h1
          have h1m : e.val.1 ∈ X ↔ (⟨0, by omega⟩ : Fin (n₁ + 1)) ∈ B := by
            have := hm ⟨0, by omega⟩; rwa [← he1_eq] at this
          have hcr : edgeCrosses X e ↔ edgeCrosses B
              ⟨(⟨0, by omega⟩, ⟨e.val.2.val - n₀, by have := e.val.2.isLt; omega⟩), by
                show 0 < e.val.2.val - n₀; omega⟩ := by
            simp only [edgeCrosses, h1m, h2m]
          exact ite_congr (propext (and_congr Iff.rfl hcr)) (fun _ => rfl) (fun _ => rfl)
        · simp only [h1, ↓reduceDIte]
          by_cases h2 : n₀ < e.val.1.val
          · simp only [h2, ↓reduceDIte]
            have h1ne : e.val.1.val - n₀ ≠ 0 := by omega
            have he1_eq : e.val.1 = duEmbed1 n₀ n₁
                ⟨e.val.1.val - n₀, by have := e.val.1.isLt; omega⟩ := by
              apply Fin.ext; simp [duEmbed1, h1ne]; omega
            have h1m : e.val.1 ∈ X ↔
                (⟨e.val.1.val - n₀, by have := e.val.1.isLt; omega⟩ : Fin (n₁ + 1)) ∈ B := by
              have := hm ⟨e.val.1.val - n₀, by have := e.val.1.isLt; omega⟩
              rwa [← he1_eq] at this
            have hcr : edgeCrosses X e ↔ edgeCrosses B
                ⟨(⟨e.val.1.val - n₀, by have := e.val.1.isLt; omega⟩,
                  ⟨e.val.2.val - n₀, by have := e.val.2.isLt; omega⟩), by
                  have := e.property; show e.val.1.val - n₀ < e.val.2.val - n₀; omega⟩ := by
              simp only [edgeCrosses, h1m, h2m]
            exact ite_congr (propext (and_congr Iff.rfl hcr)) (fun _ => rfl) (fun _ => rfl)
          · simp [h2]
    exact ⟨hp0, hp1, hvec⟩
  -- For any `0`-avoiding nontrivial shore `X`, at least one of `duPull0 X`, `duPull1 X` is nonempty,
  -- and any nonempty pullback is a nontrivial `0`-avoiding shore of `G_b`.
  have hmc_eq : minCutWeight G hn = min c₀ c₁ := by
    apply le_antisymm
    · rw [le_min_iff]
      constructor
      · obtain ⟨A, hA, hAw⟩ := exists_minCut G₀ (by omega)
        let A' := beachShore (by omega : 0 < n₀ + 1) A
        have hA'nt := isNontrivialCut_beachShore (by omega : 0 < n₀ + 1) hA
        have hA'0 := zero_not_mem_beachShore (by omega : 0 < n₀ + 1) A
        have hXnt : IsNontrivialCut (n₀ + n₁ + 1) (A'.image (duEmbed0 n₀ n₁)) := by
          refine ⟨hA'nt.1.image _, fun heq => ?_⟩
          have hm : (⟨0, by omega⟩ : Fin (n₀ + n₁ + 1)) ∈ A'.image (duEmbed0 n₀ n₁) := by
            rw [heq]; exact Finset.mem_univ _
          obtain ⟨a, ha, ha0⟩ := Finset.mem_image.mp hm
          have ha' : a = ⟨0, by omega⟩ := Fin.ext (show a.val = 0 from congrArg Fin.val ha0)
          exact hA'0 (ha' ▸ ha)
        have hle := minCutWeight_le G hn hXnt
        rw [cutWeight_directUnion, (hpush0 A' hA'0).1, (hpush0 A' hA'0).2.1] at hle
        have hempty1 : cutWeight G₁ ∅ = 0 := by simp [cutWeight, edgeCrosses]
        rw [hempty1, add_zero, cutWeight_beachShore, hAw] at hle
        exact hle
      · obtain ⟨B, hB, hBw⟩ := exists_minCut G₁ (by omega)
        let B' := beachShore (by omega : 0 < n₁ + 1) B
        have hB'nt := isNontrivialCut_beachShore (by omega : 0 < n₁ + 1) hB
        have hB'0 := zero_not_mem_beachShore (by omega : 0 < n₁ + 1) B
        have hXnt : IsNontrivialCut (n₀ + n₁ + 1) (B'.image (duEmbed1 n₀ n₁)) := by
          refine ⟨hB'nt.1.image _, fun heq => ?_⟩
          have hm : (⟨0, by omega⟩ : Fin (n₀ + n₁ + 1)) ∈ B'.image (duEmbed1 n₀ n₁) := by
            rw [heq]; exact Finset.mem_univ _
          obtain ⟨b, hb, hb0⟩ := Finset.mem_image.mp hm
          have hv := congrArg Fin.val hb0
          dsimp only [duEmbed1] at hv
          split_ifs at hv with hz
          · have hb' : b = ⟨0, by omega⟩ := Fin.ext hz
            exact hB'0 (hb' ▸ hb)
          · dsimp only at hv; omega
        have hle := minCutWeight_le G hn hXnt
        rw [cutWeight_directUnion, (hpush1 B' hB'0).1, (hpush1 B' hB'0).2.1] at hle
        have hempty0 : cutWeight G₀ ∅ = 0 := by simp [cutWeight, edgeCrosses]
        rw [hempty0, zero_add, cutWeight_beachShore, hBw] at hle
        exact hle
    · obtain ⟨X, hX, hXw⟩ := exists_minCut G hn
      let X' := beachShore (by omega : 0 < n₀ + n₁ + 1) X
      have hX'nt := isNontrivialCut_beachShore (by omega : 0 < n₀ + n₁ + 1) hX
      have hX'0 := zero_not_mem_beachShore (by omega : 0 < n₀ + n₁ + 1) X
      rw [← hXw, ← cutWeight_beachShore G (by omega : 0 < n₀ + n₁ + 1) X, cutWeight_directUnion]
      obtain ⟨v, hv⟩ := hX'nt.1
      have hv0 : v.val ≠ 0 := fun h => hX'0 ((Fin.ext h : v = ⟨0, by omega⟩) ▸ hv)
      by_cases hvle : v.val ≤ n₀
      · have hnt0 : IsNontrivialCut (n₀ + 1) (duPull0 n₀ n₁ X') := by
          refine ⟨⟨⟨v.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩, fun heq => ?_⟩
          have hm : (⟨0, by omega⟩ : Fin (n₀ + 1)) ∈ duPull0 n₀ n₁ X' := by
            rw [heq]; exact Finset.mem_univ _
          exact hX'0 (Finset.mem_filter.mp hm).2
        have h1 := minCutWeight_le G₀ (by omega) hnt0
        have h2 := cutWeight_nonneg G₁ (duPull1 n₀ n₁ X')
        have h3 : min c₀ c₁ ≤ c₀ := min_le_left c₀ c₁
        linarith
      · have hnt1 : IsNontrivialCut (n₁ + 1) (duPull1 n₀ n₁ X') := by
          refine ⟨⟨⟨v.val - n₀, by have := v.isLt; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, fun heq => ?_⟩
          · have hvne : v.val - n₀ ≠ 0 := by omega
            have heqv : duEmbed1 n₀ n₁ ⟨v.val - n₀, by have := v.isLt; omega⟩ = v := by
              apply Fin.ext; simp [duEmbed1, hvne]; omega
            rwa [heqv]
          · have hm : (⟨0, by omega⟩ : Fin (n₁ + 1)) ∈ duPull1 n₀ n₁ X' := by
              rw [heq]; exact Finset.mem_univ _
            exact hX'0 (Finset.mem_filter.mp hm).2
        have h1 := minCutWeight_le G₁ (by omega) hnt1
        have h2 := cutWeight_nonneg G₀ (duPull0 n₀ n₁ X')
        have h3 : min c₀ c₁ ≤ c₁ := min_le_right c₀ c₁
        linarith
  -- Any shore `X` splits `cutEdgeVec G X` into its `G₀` and `G₁` lifted components.
  have hvec_split : ∀ X : Finset (Fin (n₀ + n₁ + 1)),
      cutEdgeVec G X =
        duLift0 n₀ n₁ F (cutEdgeVec G₀ (duPull0 n₀ n₁ X)) +
        duLift1 n₀ n₁ F (cutEdgeVec G₁ (duPull1 n₀ n₁ X)) := by
    intro X
    funext e
    simp only [Pi.add_apply, cutEdgeVec, duLift0, duLift1, LinearMap.coe_mk, AddHom.coe_mk, G,
      directUnion]
    by_cases h0 : e.val.2.val ≤ n₀
    · simp only [h0, ↓reduceDIte, add_zero]
      have hcr : edgeCrosses X e ↔ edgeCrosses (duPull0 n₀ n₁ X)
          ⟨(⟨e.val.1.val, by have := e.property; omega⟩, ⟨e.val.2.val, by omega⟩), e.property⟩ := by
        simp only [edgeCrosses, duPull0, Finset.mem_filter, Finset.mem_univ, true_and]
        rfl
      exact ite_congr (propext (and_congr Iff.rfl hcr)) (fun _ => rfl) (fun _ => rfl)
    · simp only [h0, ↓reduceDIte, zero_add]
      have h2ne : e.val.2.val - n₀ ≠ 0 := by omega
      have he2_eq : e.val.2 = duEmbed1 n₀ n₁ ⟨e.val.2.val - n₀, by have := e.val.2.isLt; omega⟩ := by
        apply Fin.ext; simp [duEmbed1, h2ne]; omega
      by_cases h1 : e.val.1.val = 0
      · simp only [h1, ↓reduceDIte]
        have he1_eq : e.val.1 = duEmbed1 n₀ n₁ ⟨0, by omega⟩ := by
          apply Fin.ext; dsimp [duEmbed1]; exact h1
        have hcr : edgeCrosses X e ↔ edgeCrosses (duPull1 n₀ n₁ X)
            ⟨(⟨0, by omega⟩, ⟨e.val.2.val - n₀, by have := e.val.2.isLt; omega⟩), by
              show 0 < e.val.2.val - n₀; omega⟩ := by
          simp only [edgeCrosses, duPull1, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← he1_eq, ← he2_eq]
        exact ite_congr (propext (and_congr Iff.rfl hcr)) (fun _ => rfl) (fun _ => rfl)
      · simp only [h1, ↓reduceDIte]
        by_cases h2 : n₀ < e.val.1.val
        · simp only [h2, ↓reduceDIte]
          have h1ne : e.val.1.val - n₀ ≠ 0 := by omega
          have he1_eq : e.val.1 = duEmbed1 n₀ n₁
              ⟨e.val.1.val - n₀, by have := e.val.1.isLt; omega⟩ := by
            apply Fin.ext; simp [duEmbed1, h1ne]; omega
          have hcr : edgeCrosses X e ↔ edgeCrosses (duPull1 n₀ n₁ X)
              ⟨(⟨e.val.1.val - n₀, by have := e.val.1.isLt; omega⟩,
                ⟨e.val.2.val - n₀, by have := e.val.2.isLt; omega⟩), by
                have := e.property; show e.val.1.val - n₀ < e.val.2.val - n₀; omega⟩ := by
            simp only [edgeCrosses, duPull1, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [← he1_eq, ← he2_eq]
          exact ite_congr (propext (and_congr Iff.rfl hcr)) (fun _ => rfl) (fun _ => rfl)
        · simp [h2]
  -- Subspace `minCutSpan G₀` mapped by `duLift0` has `finrank = cutDim G₀` (similarly for `G₁`).
  have hfr0 : Module.finrank F ((minCutSpan G₀ (by omega)).map (duLift0 n₀ n₁ F)) =
      cutDim G₀ (by omega) :=
    LinearEquiv.finrank_eq (LinearEquiv.ofInjective
      ((duLift0 n₀ n₁ F).comp (minCutSpan G₀ (by omega)).subtype)
      ((duLift0_injective n₀ n₁ F).comp Subtype.val_injective) |>.trans
      (LinearEquiv.ofEq _ _ (by ext x; simp [Submodule.mem_map, LinearMap.mem_range]))) |>.symm
  have hfr1 : Module.finrank F ((minCutSpan G₁ (by omega)).map (duLift1 n₀ n₁ F)) =
      cutDim G₁ (by omega) :=
    LinearEquiv.finrank_eq (LinearEquiv.ofInjective
      ((duLift1 n₀ n₁ F).comp (minCutSpan G₁ (by omega)).subtype)
      ((duLift1_injective n₀ n₁ F).comp Subtype.val_injective) |>.trans
      (LinearEquiv.ofEq _ _ (by ext x; simp [Submodule.mem_map, LinearMap.mem_range]))) |>.symm
  -- Helper: if `c₀ ≤ c₁`, `(minCutSpan G₀).map duLift0 ≤ minCutSpan G` (and symmetric for `G₁`).
  have hle_map0 : c₀ ≤ c₁ → (minCutSpan G₀ (by omega)).map (duLift0 n₀ n₁ F) ≤ minCutSpan G hn := by
    intro hle
    rw [minCutSpan, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hv
    have hAmc := (Finset.mem_filter.mp hA).2
    let A' := beachShore (by omega : 0 < n₀ + 1) A
    have hA'nt := isNontrivialCut_beachShore (by omega : 0 < n₀ + 1) hAmc.1
    have hA'0 := zero_not_mem_beachShore (by omega : 0 < n₀ + 1) A
    rw [← cutEdgeVec_beachShore G₀ (by omega : 0 < n₀ + 1) A, ← (hpush0 A' hA'0).2.2]
    have hXmc : IsMinCut G hn (A'.image (duEmbed0 n₀ n₁)) := by
      refine ⟨⟨hA'nt.1.image _, fun heq => ?_⟩, ?_⟩
      · have hm : (⟨0, by omega⟩ : Fin (n₀ + n₁ + 1)) ∈ A'.image (duEmbed0 n₀ n₁) := by
          rw [heq]; exact Finset.mem_univ _
        obtain ⟨a, ha, ha0⟩ := Finset.mem_image.mp hm
        have ha' : a = ⟨0, by omega⟩ := Fin.ext (show a.val = 0 from congrArg Fin.val ha0)
        exact hA'0 (ha' ▸ ha)
      · rw [cutWeight_directUnion, (hpush0 A' hA'0).1, (hpush0 A' hA'0).2.1, hmc_eq,
          min_eq_left hle, cutWeight_beachShore, hAmc.2]
        have : cutWeight G₁ ∅ = 0 := by simp [cutWeight, edgeCrosses]
        linarith
    exact Submodule.subset_span
      (Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hXmc⟩, rfl⟩)
  have hle_map1 : c₁ ≤ c₀ → (minCutSpan G₁ (by omega)).map (duLift1 n₀ n₁ F) ≤ minCutSpan G hn := by
    intro hle
    rw [minCutSpan, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hv
    have hBmc := (Finset.mem_filter.mp hB).2
    let B' := beachShore (by omega : 0 < n₁ + 1) B
    have hB'nt := isNontrivialCut_beachShore (by omega : 0 < n₁ + 1) hBmc.1
    have hB'0 := zero_not_mem_beachShore (by omega : 0 < n₁ + 1) B
    rw [← cutEdgeVec_beachShore G₁ (by omega : 0 < n₁ + 1) B, ← (hpush1 B' hB'0).2.2]
    have hXmc : IsMinCut G hn (B'.image (duEmbed1 n₀ n₁)) := by
      refine ⟨⟨hB'nt.1.image _, fun heq => ?_⟩, ?_⟩
      · have hm : (⟨0, by omega⟩ : Fin (n₀ + n₁ + 1)) ∈ B'.image (duEmbed1 n₀ n₁) := by
          rw [heq]; exact Finset.mem_univ _
        obtain ⟨b, hb, hb0⟩ := Finset.mem_image.mp hm
        have hv := congrArg Fin.val hb0; dsimp only [duEmbed1] at hv
        split_ifs at hv with hz
        · have hb' : b = ⟨0, by omega⟩ := Fin.ext hz
          exact hB'0 (hb' ▸ hb)
        · dsimp only at hv; omega
      · rw [cutWeight_directUnion, (hpush1 B' hB'0).1, (hpush1 B' hB'0).2.1, hmc_eq,
          min_eq_right hle, cutWeight_beachShore, hBmc.2]
        have : cutWeight G₀ ∅ = 0 := by simp [cutWeight, edgeCrosses]
        linarith
    exact Submodule.subset_span
      (Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hXmc⟩, rfl⟩)
  -- Helper: classify `cutEdgeVec G X` for any mincut `X` of `G` via its `0`-avoiding shore `X'`.
  have hmc_classify : ∀ X : Finset (Fin (n₀ + n₁ + 1)), IsMinCut G hn X →
      let X' := beachShore (by omega : 0 < n₀ + n₁ + 1) X
      let A := duPull0 n₀ n₁ X'
      let B := duPull1 n₀ n₁ X'
      ((A = ∅ ∧ cutEdgeVec G₀ A = 0) ∨ (IsMinCut G₀ (by omega) A ∧ c₀ = min c₀ c₁)) ∧
      ((B = ∅ ∧ cutEdgeVec G₁ B = 0) ∨ (IsMinCut G₁ (by omega) B ∧ c₁ = min c₀ c₁)) := by
    intro X hXmc X' A B
    have hX'0 := zero_not_mem_beachShore (by omega : 0 < n₀ + n₁ + 1) X
    have hXw : cutWeight G₀ A + cutWeight G₁ B = min c₀ c₁ := by
      rw [← cutWeight_directUnion, cutWeight_beachShore, hXmc.2, hmc_eq]
    have hA_nt : A.Nonempty → IsNontrivialCut (n₀ + 1) A := fun hne =>
      ⟨hne, fun heq => by
        have hm : (⟨0, by omega⟩ : Fin (n₀ + 1)) ∈ duPull0 n₀ n₁ X' := by
          change _ ∈ A; rw [heq]; exact Finset.mem_univ _
        exact hX'0 (Finset.mem_filter.mp hm).2⟩
    have hB_nt : B.Nonempty → IsNontrivialCut (n₁ + 1) B := fun hne =>
      ⟨hne, fun heq => by
        have hm : (⟨0, by omega⟩ : Fin (n₁ + 1)) ∈ duPull1 n₀ n₁ X' := by
          change _ ∈ B; rw [heq]; exact Finset.mem_univ _
        exact hX'0 (Finset.mem_filter.mp hm).2⟩
    have hc0_nn : 0 ≤ c₀ := minCutWeight_nonneg G₀ (by omega)
    have hc1_nn : 0 ≤ c₁ := minCutWeight_nonneg G₁ (by omega)
    have hA_w0 : cutWeight G₀ A = 0 → cutEdgeVec G₀ A = 0 := by
      intro hw0
      funext e
      dsimp only [cutEdgeVec]
      split_ifs with h
      · exfalso
        have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun e' _ => by
          split_ifs; exact G₀.w_nonneg e'; exact le_rfl)).mp hw0 e (Finset.mem_univ e)
        simp only [h.2, ↓reduceIte] at hterm
        exact ne_of_gt h.1 hterm
      · rfl
    have hB_w0 : cutWeight G₁ B = 0 → cutEdgeVec G₁ B = 0 := by
      intro hw0
      funext e
      dsimp only [cutEdgeVec]
      split_ifs with h
      · exfalso
        have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun e' _ => by
          split_ifs; exact G₁.w_nonneg e'; exact le_rfl)).mp hw0 e (Finset.mem_univ e)
        simp only [h.2, ↓reduceIte] at hterm
        exact ne_of_gt h.1 hterm
      · rfl
    constructor
    · by_cases hAe : A = ∅
      · left; exact ⟨hAe, by rw [hAe]; funext e; simp [cutEdgeVec, edgeCrosses]⟩
      · have hAne := Finset.nonempty_iff_ne_empty.mpr hAe
        have hAge : c₀ ≤ cutWeight G₀ A := minCutWeight_le G₀ (by omega) (hA_nt hAne)
        have hBnn : 0 ≤ cutWeight G₁ B := cutWeight_nonneg G₁ B
        have hminle : min c₀ c₁ ≤ c₀ := min_le_left c₀ c₁
        right; exact ⟨⟨hA_nt hAne, by linarith⟩, by linarith⟩
    · by_cases hBe : B = ∅
      · left; exact ⟨hBe, by rw [hBe]; funext e; simp [cutEdgeVec, edgeCrosses]⟩
      · have hBne := Finset.nonempty_iff_ne_empty.mpr hBe
        have hBge : c₁ ≤ cutWeight G₁ B := minCutWeight_le G₁ (by omega) (hB_nt hBne)
        have hAnn : 0 ≤ cutWeight G₀ A := cutWeight_nonneg G₀ A
        have hminle : min c₀ c₁ ≤ c₁ := min_le_right c₀ c₁
        right; exact ⟨⟨hB_nt hBne, by linarith⟩, by linarith⟩
  refine ⟨hmc_eq, ?_, ?_, ?_⟩
  · intro heq
    have hspan_eq : minCutSpan G hn =
        (minCutSpan G₀ (by omega)).map (duLift0 n₀ n₁ F) ⊔
        (minCutSpan G₁ (by omega)).map (duLift1 n₀ n₁ F) := by
      apply le_antisymm
      · rw [minCutSpan, Submodule.span_le]
        intro v hv
        obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hv
        have hXmc := (Finset.mem_filter.mp hX).2
        rw [← cutEdgeVec_beachShore G (by omega : 0 < n₀ + n₁ + 1) X, hvec_split]
        obtain ⟨hA, hB⟩ := hmc_classify X hXmc
        apply Submodule.add_mem
        · apply Submodule.mem_sup_left
          rcases hA with ⟨_, h0⟩ | ⟨hAmc, _⟩
          · rw [h0, map_zero]; exact Submodule.zero_mem _
          · exact ⟨_, Submodule.subset_span (Finset.mem_image.mpr
              ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAmc⟩, rfl⟩), rfl⟩
        · apply Submodule.mem_sup_right
          rcases hB with ⟨_, h0⟩ | ⟨hBmc, _⟩
          · rw [h0, map_zero]; exact Submodule.zero_mem _
          · exact ⟨_, Submodule.subset_span (Finset.mem_image.mpr
              ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBmc⟩, rfl⟩), rfl⟩
      · exact sup_le (hle_map0 (le_of_eq heq)) (hle_map1 (le_of_eq heq.symm))
    have hdisj_sub : Disjoint ((minCutSpan G₀ (by omega)).map (duLift0 n₀ n₁ F))
        ((minCutSpan G₁ (by omega)).map (duLift1 n₀ n₁ F)) :=
      Disjoint.mono
        (by rintro x ⟨y, _, rfl⟩; exact ⟨y, rfl⟩)
        (by rintro x ⟨y, _, rfl⟩; exact ⟨y, rfl⟩)
        (duLift0_disjoint_duLift1 n₀ n₁ F)
    change Module.finrank F (minCutSpan G hn) = cutDim G₀ (by omega) + cutDim G₁ (by omega)
    rw [hspan_eq]
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq
      ((minCutSpan G₀ (by omega)).map (duLift0 n₀ n₁ F))
      ((minCutSpan G₁ (by omega)).map (duLift1 n₀ n₁ F))
    rw [disjoint_iff.mp hdisj_sub, finrank_bot, add_zero, hfr0, hfr1] at hadd
    exact hadd
  · intro hlt
    have hspan_eq : minCutSpan G hn = (minCutSpan G₀ (by omega)).map (duLift0 n₀ n₁ F) := by
      apply le_antisymm
      · rw [minCutSpan, Submodule.span_le]
        intro v hv
        obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hv
        have hXmc := (Finset.mem_filter.mp hX).2
        rw [← cutEdgeVec_beachShore G (by omega : 0 < n₀ + n₁ + 1) X, hvec_split]
        obtain ⟨hA, hB⟩ := hmc_classify X hXmc
        have hB0 : cutEdgeVec G₁ (duPull1 n₀ n₁ (beachShore (by omega) X)) = 0 := by
          rcases hB with ⟨_, h0⟩ | ⟨_, hce⟩
          · exact h0
          · exfalso; rw [min_eq_left (le_of_lt hlt)] at hce; linarith
        rw [hB0, map_zero, add_zero]
        rcases hA with ⟨_, h0⟩ | ⟨hAmc, _⟩
        · rw [h0, map_zero]; exact Submodule.zero_mem _
        · exact ⟨_, Submodule.subset_span (Finset.mem_image.mpr
            ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAmc⟩, rfl⟩), rfl⟩
      · exact hle_map0 (le_of_lt hlt)
    change Module.finrank F (minCutSpan G hn) = cutDim G₀ (by omega)
    rw [hspan_eq, hfr0]
  · intro hlt
    have hspan_eq : minCutSpan G hn = (minCutSpan G₁ (by omega)).map (duLift1 n₀ n₁ F) := by
      apply le_antisymm
      · rw [minCutSpan, Submodule.span_le]
        intro v hv
        obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hv
        have hXmc := (Finset.mem_filter.mp hX).2
        rw [← cutEdgeVec_beachShore G (by omega : 0 < n₀ + n₁ + 1) X, hvec_split]
        obtain ⟨hA, hB⟩ := hmc_classify X hXmc
        have hA0 : cutEdgeVec G₀ (duPull0 n₀ n₁ (beachShore (by omega) X)) = 0 := by
          rcases hA with ⟨_, h0⟩ | ⟨_, hce⟩
          · exact h0
          · exfalso; rw [min_eq_right (le_of_lt hlt)] at hce; linarith
        rw [hA0, map_zero, zero_add]
        rcases hB with ⟨_, h0⟩ | ⟨hBmc, _⟩
        · rw [h0, map_zero]; exact Submodule.zero_mem _
        · exact ⟨_, Submodule.subset_span (Finset.mem_image.mpr
            ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBmc⟩, rfl⟩), rfl⟩
      · exact hle_map1 (le_of_lt hlt)
    change Module.finrank F (minCutSpan G hn) = cutDim G₁ (by omega)
    rw [hspan_eq, hfr1]

/-! ## Section 2: Separation (`sepLeft`, `sepRight`), Merge (`merGraph`), & `Claim 8` -/

/-- Left shore `X₀ = {v : Fin (n₀ + n₁) | v.val < n₀}` of the canonical bipartition. -/
def leftShore (n₀ n₁ : ℕ) : Finset (Fin (n₀ + n₁)) :=
  Finset.univ.filter fun v => v.val < n₀

/-- Right shore `X₁ = {v : Fin (n₀ + n₁) | n₀ ≤ v.val}` of the canonical bipartition. -/
def rightShore (n₀ n₁ : ℕ) : Finset (Fin (n₀ + n₁)) :=
  Finset.univ.filter fun v => n₀ ≤ v.val

/-- `rightShore n₀ n₁` is the exact complement of `leftShore n₀ n₁`. -/
theorem rightShore_eq_sdiff_leftShore (n₀ n₁ : ℕ) :
    rightShore n₀ n₁ = Finset.univ \ leftShore n₀ n₁ := by
  ext v; simp [leftShore, rightShore]

/-- Left separation graph `G₀ = sepLeft G` on `Fin (n₀ + 1)`, contracting `rightShore n₀ n₁` into
the boundary vertex `Fin.last n₀`. -/
def sepLeft {n₀ n₁ : ℕ} {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (G : WeightedGraph (n₀ + n₁) F) : WeightedGraph (n₀ + 1) F where
  w e :=
    if h2 : e.val.2.val < n₀ then
      G.w ⟨(⟨e.val.1.val, by have := e.property; omega⟩, ⟨e.val.2.val, by omega⟩), e.property⟩
    else
      ∑ y : Fin n₁,
        G.w ⟨(⟨e.val.1.val, by have := e.property; have := e.val.2.isLt; omega⟩,
          ⟨n₀ + y.val, by omega⟩), by
          have := e.property; have := e.val.2.isLt
          show e.val.1.val < n₀ + y.val; omega⟩
  w_nonneg e := by
    split_ifs
    · exact G.w_nonneg _
    · exact Finset.sum_nonneg fun _ _ => G.w_nonneg _

/-- Right separation graph `G₁ = sepRight G` on `Fin (n₁ + 1)`, contracting `leftShore n₀ n₁` into
the boundary vertex `Fin.last n₁`. -/
def sepRight {n₀ n₁ : ℕ} {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (G : WeightedGraph (n₀ + n₁) F) : WeightedGraph (n₁ + 1) F where
  w e :=
    if h2 : e.val.2.val < n₁ then
      G.w ⟨(⟨n₀ + e.val.1.val, by have := e.property; omega⟩, ⟨n₀ + e.val.2.val, by omega⟩), by
        have := e.property; show n₀ + e.val.1.val < n₀ + e.val.2.val; omega⟩
    else
      ∑ x : Fin n₀,
        G.w ⟨(⟨x.val, by omega⟩,
          ⟨n₀ + e.val.1.val, by have := e.property; have := e.val.2.isLt; omega⟩), by
          show x.val < n₀ + e.val.1.val; omega⟩
  w_nonneg e := by
    split_ifs
    · exact G.w_nonneg _
    · exact Finset.sum_nonneg fun _ _ => G.w_nonneg _

/-- Merge graph `merGraph G₀ G₁` on `Fin (n₀ + n₁)` along distinguished boundary vertices
`Fin.last n₀` of `G₀` and `Fin.last n₁` of `G₁`. -/
def merGraph {n₀ n₁ : ℕ} {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (G₀ : WeightedGraph (n₀ + 1) F) (G₁ : WeightedGraph (n₁ + 1) F) :
    WeightedGraph (n₀ + n₁) F where
  w e :=
    if h2 : e.val.2.val < n₀ then
      G₀.w ⟨(⟨e.val.1.val, by have := e.property; omega⟩, ⟨e.val.2.val, by omega⟩), e.property⟩
    else if h1 : n₀ ≤ e.val.1.val then
      G₁.w ⟨(⟨e.val.1.val - n₀, by have := e.val.1.isLt; omega⟩,
        ⟨e.val.2.val - n₀, by have := e.val.2.isLt; omega⟩), by
        have := e.property; show e.val.1.val - n₀ < e.val.2.val - n₀; omega⟩
    else
      G₀.w ⟨(⟨e.val.1.val, by omega⟩, Fin.last n₀), by show e.val.1.val < n₀; omega⟩ *
      G₁.w ⟨(⟨e.val.2.val - n₀, by have := e.val.2.isLt; omega⟩, Fin.last n₁), by
        have := e.val.2.isLt; show e.val.2.val - n₀ < n₁; omega⟩
  w_nonneg e := by
    split_ifs
    · exact G₀.w_nonneg _
    · exact G₁.w_nonneg _
    · exact mul_nonneg (G₀.w_nonneg _) (G₁.w_nonneg _)

/-- Star-cut weight of `Fin.last m` in any `WeightedGraph (m + 1) F` equals the sum of edge
weights `w({i, Fin.last m})` over `i : Fin m`. -/
theorem cutWeight_last_singleton {m : ℕ} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (H : WeightedGraph (m + 1) F) :
    cutWeight H {Fin.last m} =
      ∑ i : Fin m, H.w ⟨(i.castSucc, Fin.last m), Fin.castSucc_lt_last i⟩ := by
  unfold cutWeight
  rw [← Finset.sum_filter]
  refine Finset.sum_bij
    (fun (i : Fin m) _ => (⟨(i.castSucc, Fin.last m), Fin.castSucc_lt_last i⟩ : EdgeSlot (m + 1)))
    ?_ ?_ ?_ ?_ |>.symm
  · intro i _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp [edgeCrosses, Fin.castSucc_ne_last i]
  · intro i₁ _ i₂ _ heq
    exact Fin.ext (congrArg (fun x : EdgeSlot (m + 1) => x.val.1.val) heq)
  · intro e he
    have hcr := (Finset.mem_filter.mp he).2
    have h2 : e.val.2 = Fin.last m := by
      have h1 : e.val.1 ≠ Fin.last m := by
        intro h; have h1lt := e.property; have h2lt := e.val.2.isLt
        have : e.val.1.val = m := by rw [h, Fin.val_last]
        omega
      by_contra h2n
      exact hcr (by simp [h1, h2n])
    refine ⟨⟨e.val.1.val, by have := e.property; rw [h2] at this; exact this⟩,
      Finset.mem_univ _, ?_⟩
    apply Subtype.ext; apply Prod.ext
    · apply Fin.ext; rfl
    · exact h2.symm
  · intro _ _; rfl

/-- Exact cut weight of `leftShore n₀ n₁` equals the double sum of cross-edge weights. -/
theorem cutWeight_leftShore_eq {n₀ n₁ : ℕ} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (G : WeightedGraph (n₀ + n₁) F) :
    cutWeight G (leftShore n₀ n₁) =
      ∑ x : Fin n₀, ∑ y : Fin n₁,
        G.w ⟨(⟨x.val, by omega⟩, ⟨n₀ + y.val, by omega⟩), by show x.val < n₀ + y.val; omega⟩ := by
  unfold cutWeight
  rw [← Finset.sum_filter, ← Finset.sum_product']
  refine Finset.sum_bij
    (fun (p : Fin n₀ × Fin n₁) _ =>
      (⟨(⟨p.1.val, by omega⟩, ⟨n₀ + p.2.val, by omega⟩), by show p.1.val < n₀ + p.2.val; omega⟩ :
        EdgeSlot (n₀ + n₁)))
    ?_ ?_ ?_ ?_ |>.symm
  · intro p _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [edgeCrosses, leftShore, Finset.mem_filter, Finset.mem_univ, true_and]
    have h1 : p.1.val < n₀ := p.1.isLt
    have h2 : ¬(n₀ + p.2.val < n₀) := by omega
    simp [h1, h2]
  · intro p₁ _ p₂ _ heq
    apply Prod.ext
    · exact Fin.ext (congrArg (fun e : EdgeSlot (n₀ + n₁) => e.val.1.val) heq)
    · have h2 := congrArg (fun e : EdgeSlot (n₀ + n₁) => e.val.2.val) heq
      exact Fin.ext (by dsimp at h2; omega)
  · intro e he
    have hcr := (Finset.mem_filter.mp he).2
    simp only [edgeCrosses, leftShore, Finset.mem_filter, Finset.mem_univ, true_and] at hcr
    have h1lt : e.val.1.val < n₀ := by
      by_contra h1ge
      have h2ge : ¬(e.val.2.val < n₀) := by have := e.property; omega
      exact hcr (by simp [h1ge, h2ge])
    have h2ge : n₀ ≤ e.val.2.val := by
      by_contra h2lt
      exact hcr (by simp [h1lt, show e.val.2.val < n₀ by omega])
    refine ⟨(⟨e.val.1.val, h1lt⟩, ⟨e.val.2.val - n₀, by have := e.val.2.isLt; omega⟩),
      Finset.mem_univ _, ?_⟩
    apply Subtype.ext; apply Prod.ext <;> apply Fin.ext
    · rfl
    · dsimp; omega
  · intro _ _; rfl

/-- **Claim 8 (`claim8_sep_mer_inverse`):** If `cutWeight G₀ {Fin.last n₀} = 1` and
`cutWeight G₁ {Fin.last n₁} = 1`, then `G = merGraph G₀ G₁` satisfies:
`cutWeight G (leftShore n₀ n₁) = 1`, `sepLeft G = G₀`, and `sepRight G = G₁`. -/
theorem claim8_sep_mer_inverse {n₀ n₁ : ℕ} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (G₀ : WeightedGraph (n₀ + 1) F) (G₁ : WeightedGraph (n₁ + 1) F)
    (h0 : cutWeight G₀ {Fin.last n₀} = 1) (h1 : cutWeight G₁ {Fin.last n₁} = 1) :
    let G := merGraph G₀ G₁
    cutWeight G (leftShore n₀ n₁) = 1 ∧ sepLeft G = G₀ ∧ sepRight G = G₁ := by
  intro G
  have hs0 : (∑ x : Fin n₀, G₀.w ⟨(x.castSucc, Fin.last n₀), Fin.castSucc_lt_last x⟩) = 1 :=
    (cutWeight_last_singleton G₀).symm.trans h0
  have hs1 : (∑ y : Fin n₁, G₁.w ⟨(y.castSucc, Fin.last n₁), Fin.castSucc_lt_last y⟩) = 1 :=
    (cutWeight_last_singleton G₁).symm.trans h1
  have hcross_w : ∀ (x : Fin n₀) (y : Fin n₁),
      G.w ⟨(⟨x.val, by omega⟩, ⟨n₀ + y.val, by omega⟩), by show x.val < n₀ + y.val; omega⟩ =
        G₀.w ⟨(x.castSucc, Fin.last n₀), Fin.castSucc_lt_last x⟩ *
        G₁.w ⟨(y.castSucc, Fin.last n₁), Fin.castSucc_lt_last y⟩ := by
    intro x y
    dsimp only [G, merGraph]
    have hnot1 : ¬(n₀ + y.val < n₀) := by omega
    have hnot2 : ¬(n₀ ≤ x.val) := by have := x.isLt; omega
    simp only [hnot1, hnot2, ↓reduceDIte]
    refine congrArg₂ (· * ·) ?_ ?_
    · rfl
    · congr 1; apply Subtype.ext; apply Prod.ext <;> apply Fin.ext
      · dsimp [Fin.castSucc]; omega
      · rfl
  have hcut1 : cutWeight G (leftShore n₀ n₁) = 1 := by
    rw [cutWeight_leftShore_eq]
    simp_rw [hcross_w, ← Finset.mul_sum, hs1, mul_one, hs0]
  have hsepL : sepLeft G = G₀ := by
    cases G₀ with
    | mk w0 wn0 =>
        dsimp only [sepLeft]
        congr 1
        funext e
        by_cases h2 : e.val.2.val < n₀
        · simp only [h2, ↓reduceDIte, G, merGraph]
        · simp only [h2, ↓reduceDIte]
          have he2_last : e.val.2 = Fin.last n₀ :=
            Fin.ext (by have := e.val.2.isLt; rw [Fin.val_last]; omega)
          have he1_lt : e.val.1.val < n₀ := by have := e.property; rw [he2_last] at this; exact this
          have hterm : ∀ y : Fin n₁,
              G.w ⟨(⟨e.val.1.val, by omega⟩, ⟨n₀ + y.val, by omega⟩),
                by show e.val.1.val < n₀ + y.val; omega⟩ =
                w0 e * G₁.w ⟨(y.castSucc, Fin.last n₁), Fin.castSucc_lt_last y⟩ := by
            intro y
            rw [hcross_w ⟨e.val.1.val, he1_lt⟩ y]
            congr 1
            change w0 _ = w0 e
            congr 1
            apply Subtype.ext; apply Prod.ext
            · apply Fin.ext; rfl
            · exact he2_last.symm
          simp_rw [hterm, ← Finset.mul_sum, hs1, mul_one]
  have hsepR : sepRight G = G₁ := by
    cases G₁ with
    | mk w1 wn1 =>
        dsimp only [sepRight]
        congr 1
        funext e
        by_cases h2 : e.val.2.val < n₁
        · simp only [h2, ↓reduceDIte, G, merGraph]
          have hnot1 : ¬(n₀ + e.val.2.val < n₀) := by omega
          have hge1 : n₀ ≤ n₀ + e.val.1.val := by omega
          simp only [hnot1, hge1, ↓reduceDIte]
          congr 1; apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
        · simp only [h2, ↓reduceDIte]
          have he2_last : e.val.2 = Fin.last n₁ :=
            Fin.ext (by have := e.val.2.isLt; rw [Fin.val_last]; omega)
          have he1_lt : e.val.1.val < n₁ := by have := e.property; rw [he2_last] at this; exact this
          have hterm : ∀ x : Fin n₀,
              G.w ⟨(⟨x.val, by omega⟩, ⟨n₀ + e.val.1.val, by omega⟩),
                by show x.val < n₀ + e.val.1.val; omega⟩ =
                G₀.w ⟨(x.castSucc, Fin.last n₀), Fin.castSucc_lt_last x⟩ * w1 e := by
            intro x
            rw [hcross_w x ⟨e.val.1.val, he1_lt⟩]
            congr 1
            change w1 _ = w1 e
            congr 1
            apply Subtype.ext; apply Prod.ext
            · apply Fin.ext; rfl
            · exact he2_last.symm
          simp_rw [hterm, ← Finset.sum_mul, hs0, one_mul]
  exact ⟨hcut1, hsepL, hsepR⟩

/-! ## Section 3: `Lemma 33`, `Lemma 34`, `Lemma 35`, & `Theorem 36` -/

/-- **Lemma 33 (`lemma33_cycle_cutDim`):** `cutDim (cycleGraph 2 F) = 1` and for every `n ≥ 3`,
`cutDim (cycleGraph n F) = n`. -/
theorem lemma33_cycle_cutDim {n : ℕ} {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (hn : 2 ≤ n) :
    (n = 2 → cutDim (cycleGraph n F) hn = 1) ∧ (3 ≤ n → cutDim (cycleGraph n F) hn = n) := by
  constructor
  · rintro rfl
    have hsup_card : (supportEdges (cycleGraph 2 F)).card = 1 := by
      have heq : supportEdges (cycleGraph 2 F) = {⟨(0, 1), by decide⟩} := by
        ext e
        simp only [mem_supportEdges, cycleGraph, Finset.mem_singleton]
        have huniq : e = ⟨(0, 1), by decide⟩ := by
          apply Subtype.ext; apply Prod.ext <;> apply Fin.ext
          · show e.val.1.val = 0; have := e.property; have := e.val.2.isLt; omega
          · show e.val.2.val = 1; have := e.property; have := e.val.2.isLt; omega
        rw [huniq]
        have hcyc : isCycleEdge (⟨(0, 1), by decide⟩ : EdgeSlot 2) := by left; rfl
        simp [hcyc]
      rw [heq, Finset.card_singleton]
    have hle : cutDim (cycleGraph 2 F) hn ≤ 1 := by
      have := cutDim_le_supportEdges_card (cycleGraph 2 F) hn
      omega
    have hge : 1 ≤ cutDim (cycleGraph 2 F) hn := by
      obtain ⟨X, hX, hXw⟩ := exists_minCut (cycleGraph 2 F) hn
      have hne : cutEdgeVec (cycleGraph 2 F) X ≠ 0 := by
        intro h0
        have hX1 : X = {0} ∨ X = {1} := by
          have h1c : X.card = 1 := by
            have ha := Finset.card_pos.mpr hX.1
            have hb : X.card < 2 := by
              have hss : X ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hX.2⟩
              simpa using Finset.card_lt_card hss
            omega
          obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1c
          fin_cases v <;> simp
        have hval := congrFun h0 ⟨(0, 1), by decide⟩
        rcases hX1 with rfl | rfl <;>
          simp [cutEdgeVec, cycleGraph, isCycleEdge, edgeCrosses] at hval
      have hmem : cutEdgeVec (cycleGraph 2 F) X ∈ minCutSpan (cycleGraph 2 F) hn :=
        Submodule.subset_span (Finset.mem_image.mpr
          ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_univ X, hX, hXw⟩, rfl⟩)
      have hpos : 0 < cutDim (cycleGraph 2 F) hn :=
        Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨_, hmem⟩, fun h => hne (congrArg Subtype.val h)⟩
      omega
    omega
  · intro hn3
    -- `supportEdges (cycleGraph n F)` has exact cardinality `n`, and the `n` edge basis vectors
    -- `Pi.single e 1` (for `isCycleEdge e`) all lie in `minCutSpan (cycleGraph n F) hn`!
    have hn0 : 0 < n := by omega
    let nxt : Fin n → Fin n := fun v => ⟨(v.val + 1) % n, Nat.mod_lt _ hn0⟩
    have hne_nxt : ∀ v : Fin n, v ≠ nxt v := by
      intro v heq; have hv := congrArg Fin.val heq; dsimp only [nxt] at hv
      by_cases hlt : v.val + 1 < n
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · rw [show v.val + 1 = n by have := v.isLt; omega, Nat.mod_self] at hv; omega
    let cycEdge : Fin n → EdgeSlot n := fun v => mkEdge v (nxt v) (hne_nxt v)
    have hcycEdge_inj : Function.Injective cycEdge := by
      intro u v heq
      rcases (mkEdge_eq_iff _ _).mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact h1
      · exfalso
        have hA : (v.val + 1) % n = u.val := congrArg Fin.val h1.symm
        have hB : (u.val + 1) % n = v.val := congrArg Fin.val h2
        have haddL : ∀ a b : ℕ, (a % n + b) % n = (a + b) % n := fun a b => by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have h2step : (u.val + 2) % n = u.val := by
          calc (u.val + 2) % n = (u.val + 1 + 1) % n := by rw [Nat.add_assoc]
            _ = ((u.val + 1) % n + 1) % n := (haddL _ _).symm
            _ = (v.val + 1) % n := by rw [hB]
            _ = u.val := hA
        by_cases hlt : u.val + 2 < n
        · rw [Nat.mod_eq_of_lt hlt] at h2step; omega
        · rw [show u.val + 2 = (u.val + 2 - n) + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by have := u.isLt; omega)] at h2step; omega
    have hsup_eq : supportEdges (cycleGraph n F) = Finset.univ.image cycEdge := by
      ext e
      simp only [mem_supportEdges, cycleGraph, Finset.mem_image, Finset.mem_univ, true_and]
      have hpos : (0 < if isCycleEdge e then (1 : F) else 0) ↔ isCycleEdge e := by
        split_ifs with h <;> simp [h]
      rw [hpos]
      constructor
      · rintro (h1 | h2)
        · refine ⟨e.val.1, ?_⟩
          have h2eq : nxt e.val.1 = e.val.2 := Fin.ext h1
          exact (mkEdge_eq_iff _ _).mpr (Or.inl ⟨rfl, h2eq⟩) |>.trans (mkEdge_eta e)
        · refine ⟨e.val.2, ?_⟩
          have h1eq : nxt e.val.2 = e.val.1 := Fin.ext h2
          exact (mkEdge_eq_iff _ _).mpr (Or.inr ⟨rfl, h1eq⟩) |>.trans (mkEdge_eta e)
      · rintro ⟨v, rfl⟩
        unfold isCycleEdge cycEdge mkEdge; split_ifs <;> simp [nxt]
    have hsup_card : (supportEdges (cycleGraph n F)).card = n := by
      rw [hsup_eq, Finset.card_image_of_injective _ hcycEdge_inj, Finset.card_univ, Fintype.card_fin]
    have hle : cutDim (cycleGraph n F) hn ≤ n :=
      (cutDim_le_supportEdges_card (cycleGraph n F) hn).trans (le_of_eq hsup_card)
    -- Every basis vector `Pi.single (cycEdge v) 1` equals `2⁻¹ • (χ({v}) + χ({nxt v}) - χ({v, nxt v}))`.
    have hge : n ≤ cutDim (cycleGraph n F) hn := by
      have h2ne : (2 : F) ≠ 0 := by norm_num
      have harc_in : ∀ (i k : ℕ), 1 ≤ k → k < n →
          cutEdgeVec (cycleGraph n F) (cycleArc n hn0 i k) ∈ minCutSpan (cycleGraph n F) hn := by
        intro i k hk1 hk2
        have hmc := (minCutWeight_cycleGraph (F := F) hn3).2 i k hk1 hk2
        exact Submodule.subset_span (Finset.mem_image.mpr
          ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmc⟩, rfl⟩)
      have hbasis_in : ∀ v : Fin n,
          Pi.single (cycEdge v) (1 : F) ∈ minCutSpan (cycleGraph n F) hn := by
        intro v
        have hsing_v : ({v} : Finset (Fin n)) = cycleArc n hn0 v.val 1 := by
          ext x; simp only [cycleArc, Finset.range_one, Finset.image_singleton, Finset.mem_singleton]
          constructor <;> (intro hx; rw [hx]; apply Fin.ext; simp [Nat.mod_eq_of_lt v.isLt])
        have hsing_nv : ({nxt v} : Finset (Fin n)) = cycleArc n hn0 (v.val + 1) 1 := by
          ext x; simp only [cycleArc, Finset.range_one, Finset.image_singleton, Finset.mem_singleton]
          constructor <;> (intro hx; rw [hx])
        have hpair : ({v, nxt v} : Finset (Fin n)) = cycleArc n hn0 v.val 2 := by
          ext x; simp only [cycleArc, Finset.mem_image, Finset.mem_range, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro (hx | hx)
            · subst hx; exact ⟨0, by omega, Fin.ext (by simp [Nat.mod_eq_of_lt x.isLt])⟩
            · subst hx; exact ⟨1, by omega, Fin.ext (by simp [nxt])⟩
          · rintro ⟨r, hr, rfl⟩
            interval_cases r
            · left; exact Fin.ext (by simp [Nat.mod_eq_of_lt v.isLt])
            · right; exact Fin.ext (by simp [nxt])
        have heq : Pi.single (cycEdge v) (1 : F) =
            (2 : F)⁻¹ • (cutEdgeVec (cycleGraph n F) {v} +
              cutEdgeVec (cycleGraph n F) {nxt v} -
              cutEdgeVec (cycleGraph n F) {v, nxt v}) := by
          have hpair_slot := single_eq_half_pair_cut (F := F) (cycEdge v)
          have hpair_set : ({(cycEdge v).val.1, (cycEdge v).val.2} : Finset (Fin n)) =
              {v, nxt v} := by
            unfold cycEdge mkEdge; split_ifs
            · rfl
            · exact Finset.pair_comm _ _
          have hadd_set : cutSlotVec (F := F) {(cycEdge v).val.1} +
              cutSlotVec {(cycEdge v).val.2} =
              cutSlotVec {v} + cutSlotVec {nxt v} := by
            unfold cycEdge mkEdge; split_ifs
            · rfl
            · exact add_comm _ _
          rw [hpair_set, hadd_set] at hpair_slot
          funext e
          have hslot := congrFun hpair_slot e
          simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.add_apply, cutEdgeVec,
            cutSlotVec] at hslot ⊢
          by_cases hcy : isCycleEdge e
          · have hwpos : 0 < (cycleGraph n F).w e := by simp [cycleGraph, hcy]
            simp only [hwpos, true_and]
            exact hslot
          · have hnotpos : ¬(0 < (cycleGraph n F).w e) := by simp [cycleGraph, hcy]
            have hne_e : e ≠ cycEdge v := by
              intro h; apply hcy; rw [h]; unfold isCycleEdge cycEdge mkEdge; split_ifs <;> simp [nxt]
            simp [hnotpos, Pi.single_eq_of_ne hne_e]
        rw [heq, hpair, hsing_v, hsing_nv]
        exact Submodule.smul_mem _ _ (Submodule.sub_mem _
          (Submodule.add_mem _ (harc_in v.val 1 le_rfl (by omega))
            (harc_in (v.val + 1) 1 le_rfl (by omega)))
          (harc_in v.val 2 (by omega) (by omega)))
      have hli : LinearIndependent F
          (fun v : Fin n => Pi.single (M := fun _ : EdgeSlot n => F) (cycEdge v) (1 : F)) := by
        rw [Fintype.linearIndependent_iff]
        intro α hsum v
        have hv := congrFun hsum (cycEdge v)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hv
        rw [Finset.sum_eq_single v] at hv
        · simpa using hv
        · intro u _ huv
          simp [Pi.single_eq_of_ne (fun h => huv (hcycEdge_inj h.symm))]
        · intro habs; exact False.elim (habs (Finset.mem_univ v))
      have hspan_le : Submodule.span F (Set.range fun v : Fin n => Pi.single (cycEdge v) (1 : F)) ≤
          minCutSpan (cycleGraph n F) hn := by
        rw [Submodule.span_le]; rintro _ ⟨v, rfl⟩; exact hbasis_in v
      have hfr := finrank_span_eq_card hli
      rw [Fintype.card_fin] at hfr
      exact hfr.symm.le.trans (Submodule.finrank_mono hspan_le)
    omega

/-- Embed a shore `A ⊆ Fin n₀` into `Fin (n₀ + n₁)` inside `leftShore n₀ n₁`. -/
def sepEmbedLeft (n₀ n₁ : ℕ) (A : Finset (Fin (n₀ + 1))) : Finset (Fin (n₀ + n₁)) :=
  Finset.univ.filter fun v => ∃ h : v.val < n₀, (⟨v.val, by omega⟩ : Fin (n₀ + 1)) ∈ A

/-- Embed a shore `B ⊆ Fin n₁` into `Fin (n₀ + n₁)` inside `rightShore n₀ n₁`. -/
def sepEmbedRight (n₀ n₁ : ℕ) (B : Finset (Fin (n₁ + 1))) : Finset (Fin (n₀ + n₁)) :=
  Finset.univ.filter fun v => ∃ h : n₀ ≤ v.val, (⟨v.val - n₀, by have := v.isLt; omega⟩ : Fin (n₁ + 1)) ∈ B

/-- Support-respecting linear lift from `sepLeft G` edge vectors to `G` edge vectors (`Lemma 34`). -/
def sepLiftLeft {n₀ n₁ : ℕ} {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (G : WeightedGraph (n₀ + n₁) F) :
    (EdgeSlot (n₀ + 1) → F) →ₗ[F] (EdgeSlot (n₀ + n₁) → F) where
  toFun v e :=
    if 0 < G.w e then
      if h2 : e.val.2.val < n₀ then
        v ⟨(⟨e.val.1.val, by have := e.property; omega⟩, ⟨e.val.2.val, by omega⟩), e.property⟩
      else if h1 : e.val.1.val < n₀ then
        v ⟨(⟨e.val.1.val, by omega⟩, Fin.last n₀), by show e.val.1.val < n₀; omega⟩
      else 0
    else 0
  map_add' u v := by funext e; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c v := by funext e; simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

/-- Support-respecting linear lift from `sepRight G` edge vectors to `G` edge vectors (`Lemma 34`). -/
def sepLiftRight {n₀ n₁ : ℕ} {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (G : WeightedGraph (n₀ + n₁) F) :
    (EdgeSlot (n₁ + 1) → F) →ₗ[F] (EdgeSlot (n₀ + n₁) → F) where
  toFun v e :=
    if 0 < G.w e then
      if h1 : n₀ ≤ e.val.1.val then
        v ⟨(⟨e.val.1.val - n₀, by have := e.val.1.isLt; omega⟩,
          ⟨e.val.2.val - n₀, by have := e.val.2.isLt; omega⟩), by
          have := e.property; show e.val.1.val - n₀ < e.val.2.val - n₀; omega⟩
      else if h2 : n₀ ≤ e.val.2.val then
        v ⟨(⟨e.val.2.val - n₀, by have := e.val.2.isLt; omega⟩, Fin.last n₁), by
          have := e.val.2.isLt; show e.val.2.val - n₀ < n₁; omega⟩
      else 0
    else 0
  map_add' u v := by funext e; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c v := by funext e; simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

/-- Left-half mincut family `M₀(G, Z)`: all mincuts of `G` with a shore contained in `leftShore n₀ n₁`. -/
def sepHalfLeftCuts {n₀ n₁ : ℕ} {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (G : WeightedGraph (n₀ + n₁) F) (hn : 2 ≤ n₀ + n₁) : Finset (Finset (Fin (n₀ + n₁))) :=
  (minCuts G hn).filter fun X => X ⊆ leftShore n₀ n₁

/-- Right-half mincut family `M₁(G, Z)`: all mincuts of `G` with a shore contained in `rightShore n₀ n₁`. -/
def sepHalfRightCuts {n₀ n₁ : ℕ} {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (G : WeightedGraph (n₀ + n₁) F) (hn : 2 ≤ n₀ + n₁) : Finset (Finset (Fin (n₀ + n₁))) :=
  (minCuts G hn).filter fun X => X ⊆ rightShore n₀ n₁

/-- A cut shore `Z` is crossless in `G` iff no minimum cut of `G` crosses `Z`. -/
def IsCrosslessMinCut {n : ℕ} {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (G : WeightedGraph n F) (hn : 2 ≤ n) (Z : Finset (Fin n)) : Prop :=
  IsMinCut G hn Z ∧ ∀ X ∈ minCuts G hn, ¬SetsCross X Z

/-- Exact cut-weight preservation between `G₀ = sepLeft G` (on `Fin.last n₀`-avoiding shores `A`)
and `G` (on `sepEmbedLeft n₀ n₁ A`). -/
theorem cutWeight_sepLeft_eq {n₀ n₁ : ℕ} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (G : WeightedGraph (n₀ + n₁) F)
    {A : Finset (Fin (n₀ + 1))} (hlast : Fin.last n₀ ∉ A) :
    cutWeight (sepLeft G) A = cutWeight G (sepEmbedLeft n₀ n₁ A) := by
  let X := sepEmbedLeft n₀ n₁ A
  have hX_mem : ∀ v : Fin (n₀ + n₁), v ∈ X ↔ ∃ h : v.val < n₀, (⟨v.val, by omega⟩ : Fin (n₀ + 1)) ∈ A := by
    intro v; simp [X, sepEmbedLeft]
  -- Partition crossing slots of `sepLeft G` into internal `e.2 < n₀` and boundary `e.2 = last n₀`.
  let E_int0 := (Finset.univ : Finset (EdgeSlot (n₀ + 1))).filter fun e => e.val.2.val < n₀
  let E_bnd0 := (Finset.univ : Finset (EdgeSlot (n₀ + 1))).filter fun e => ¬(e.val.2.val < n₀)
  let E_intG := (Finset.univ : Finset (EdgeSlot (n₀ + n₁))).filter fun e => e.val.2.val < n₀
  let E_bndG := (Finset.univ : Finset (EdgeSlot (n₀ + n₁))).filter fun e =>
    e.val.1.val < n₀ ∧ n₀ ≤ e.val.2.val
  let E_rG := (Finset.univ : Finset (EdgeSlot (n₀ + n₁))).filter fun e => n₀ ≤ e.val.1.val
  have hpart0 : (Finset.univ : Finset (EdgeSlot (n₀ + 1))) = E_int0 ∪ E_bnd0 := by
    ext e; simp only [Finset.mem_univ, Finset.mem_union, E_int0, E_bnd0, Finset.mem_filter,
      true_and, true_iff]; omega
  have hdisj0 : Disjoint E_int0 E_bnd0 := by
    rw [Finset.disjoint_left]; intro e h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hpartG : (Finset.univ : Finset (EdgeSlot (n₀ + n₁))) = E_intG ∪ (E_bndG ∪ E_rG) := by
    ext e
    simp only [Finset.mem_univ, Finset.mem_union, E_intG, E_bndG, E_rG, Finset.mem_filter,
      true_and, true_iff]
    have := e.property; omega
  have hdisjG1 : Disjoint E_intG (E_bndG ∪ E_rG) := by
    rw [Finset.disjoint_left]; intro e h1 h2
    have h1' := (Finset.mem_filter.mp h1).2
    rcases Finset.mem_union.mp h2 with h2a | h2b
    · have := (Finset.mem_filter.mp h2a).2.2; omega
    · have := (Finset.mem_filter.mp h2b).2; have := e.property; omega
  have hdisjG2 : Disjoint E_bndG E_rG := by
    rw [Finset.disjoint_left]; intro e h1 h2
    have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2; omega
  unfold cutWeight
  rw [show (∑ e : EdgeSlot (n₀ + 1), if edgeCrosses A e then (sepLeft G).w e else 0) =
      (∑ e ∈ E_int0, if edgeCrosses A e then (sepLeft G).w e else 0) +
      (∑ e ∈ E_bnd0, if edgeCrosses A e then (sepLeft G).w e else 0) by
      rw [← Finset.sum_union hdisj0, ← hpart0]]
  rw [show (∑ e : EdgeSlot (n₀ + n₁), if edgeCrosses X e then G.w e else 0) =
      (∑ e ∈ E_intG, if edgeCrosses X e then G.w e else 0) +
      ((∑ e ∈ E_bndG, if edgeCrosses X e then G.w e else 0) +
       (∑ e ∈ E_rG, if edgeCrosses X e then G.w e else 0)) by
      rw [← Finset.sum_union hdisjG2, ← Finset.sum_union hdisjG1, ← hpartG]]
  have hr_zero : (∑ e ∈ E_rG, if edgeCrosses X e then G.w e else 0) = 0 := by
    refine Finset.sum_eq_zero fun e he => ?_
    have h1 := (Finset.mem_filter.mp he).2
    have h2 : n₀ ≤ e.val.2.val := by have := e.property; omega
    have hn1 : e.val.1 ∉ X := fun h => by obtain ⟨hlt, _⟩ := (hX_mem _).mp h; omega
    have hn2 : e.val.2 ∉ X := fun h => by obtain ⟨hlt, _⟩ := (hX_mem _).mp h; omega
    simp [edgeCrosses, hn1, hn2]
  rw [hr_zero, add_zero]
  congr 1
  · refine Finset.sum_bij (fun e he =>
      (⟨(⟨e.val.1.val, by have := (Finset.mem_filter.mp he).2; have := e.property; omega⟩,
        ⟨e.val.2.val, by have := (Finset.mem_filter.mp he).2; omega⟩), e.property⟩ :
        EdgeSlot (n₀ + n₁))) ?_ ?_ ?_ ?_
    · intro e he; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩
    · intro a _ b _ heq
      apply Subtype.ext; apply Prod.ext <;> apply Fin.ext
      · exact congrArg (fun x : EdgeSlot (n₀ + n₁) => x.val.1.val) heq
      · exact congrArg (fun x : EdgeSlot (n₀ + n₁) => x.val.2.val) heq
    · intro e he
      have h2 := (Finset.mem_filter.mp he).2
      refine ⟨⟨(⟨e.val.1.val, by have := e.property; omega⟩, ⟨e.val.2.val, by omega⟩), e.property⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, ?_⟩
      apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> rfl
    · intro e he
      have h2 := (Finset.mem_filter.mp he).2
      have h1 : e.val.1.val < n₀ := lt_trans e.property h2
      dsimp only [sepLeft]; simp only [h2, ↓reduceDIte]
      have hcr : edgeCrosses A e ↔ edgeCrosses X
          ⟨(⟨e.val.1.val, by omega⟩, ⟨e.val.2.val, by omega⟩), e.property⟩ := by
        simp only [edgeCrosses, hX_mem]
        have hm1 : (∃ h : e.val.1.val < n₀, (⟨e.val.1.val, by omega⟩ : Fin (n₀ + 1)) ∈ A) ↔
            e.val.1 ∈ A := ⟨fun ⟨_, h⟩ => h, fun h => ⟨h1, h⟩⟩
        have hm2 : (∃ h : e.val.2.val < n₀, (⟨e.val.2.val, by omega⟩ : Fin (n₀ + 1)) ∈ A) ↔
            e.val.2 ∈ A := ⟨fun ⟨_, h⟩ => h, fun h => ⟨h2, h⟩⟩
        rw [hm1, hm2]
      exact ite_congr (propext hcr) (fun _ => rfl) (fun _ => rfl)
  · -- Boundary sum: `∑_{x : Fin n₀} (if x ∈ A then ∑_{y : Fin n₁} w(x, n₀ + y) else 0)`.
    have hL : (∑ e ∈ E_bnd0, if edgeCrosses A e then (sepLeft G).w e else 0) =
        ∑ x : Fin n₀, ∑ y : Fin n₁,
          if x.castSucc ∈ A then
            G.w ⟨(⟨x.val, by omega⟩, ⟨n₀ + y.val, by omega⟩), by show x.val < n₀ + y.val; omega⟩
          else 0 := by
      refine Finset.sum_bij (fun (x : Fin n₀) _ =>
        (⟨(x.castSucc, Fin.last n₀), Fin.castSucc_lt_last x⟩ : EdgeSlot (n₀ + 1)))
        ?_ ?_ ?_ ?_ |>.symm
      · intro x _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
      · intro a _ b _ heq; exact Fin.ext (congrArg (fun e : EdgeSlot (n₀ + 1) => e.val.1.val) heq)
      · intro e he
        have hnot2 := (Finset.mem_filter.mp he).2
        have he2 : e.val.2 = Fin.last n₀ :=
          Fin.ext (by have := e.val.2.isLt; simp [Fin.last]; omega)
        have he1 : e.val.1.val < n₀ := by have := e.property; rw [he2] at this; exact this
        refine ⟨⟨e.val.1.val, he1⟩, Finset.mem_univ _, ?_⟩
        apply Subtype.ext; apply Prod.ext
        · apply Fin.ext; rfl
        · exact he2.symm
      · intro x _
        have hnot : ¬((Fin.last n₀).val < n₀) := by simp
        dsimp only [sepLeft]; simp only [hnot, ↓reduceDIte]
        have hcr : edgeCrosses A ⟨(x.castSucc, Fin.last n₀), Fin.castSucc_lt_last x⟩ ↔
            x.castSucc ∈ A := by
          simp [edgeCrosses, hlast]
        by_cases hx : x.castSucc ∈ A
        · simp [hx, hcr.mpr hx]
        · have hnc : ¬edgeCrosses A ⟨(x.castSucc, Fin.last n₀), Fin.castSucc_lt_last x⟩ :=
            fun h => hx (hcr.mp h)
          simp [hx, hnc]
    have hR : (∑ e ∈ E_bndG, if edgeCrosses X e then G.w e else 0) =
        ∑ x : Fin n₀, ∑ y : Fin n₁,
          if x.castSucc ∈ A then
            G.w ⟨(⟨x.val, by omega⟩, ⟨n₀ + y.val, by omega⟩), by show x.val < n₀ + y.val; omega⟩
          else 0 := by
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun (p : Fin n₀ × Fin n₁) _ =>
        (⟨(⟨p.1.val, by omega⟩, ⟨n₀ + p.2.val, by omega⟩), by show p.1.val < n₀ + p.2.val; omega⟩ :
          EdgeSlot (n₀ + n₁))) ?_ ?_ ?_ ?_ |>.symm
      · intro p _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.1.isLt, by dsimp; omega⟩
      · intro p₁ _ p₂ _ heq
        apply Prod.ext
        · exact Fin.ext (congrArg (fun e : EdgeSlot (n₀ + n₁) => e.val.1.val) heq)
        · have h2 := congrArg (fun e : EdgeSlot (n₀ + n₁) => e.val.2.val) heq
          exact Fin.ext (by dsimp at h2; omega)
      · intro e he
        have hf := (Finset.mem_filter.mp he).2
        refine ⟨(⟨e.val.1.val, hf.1⟩, ⟨e.val.2.val - n₀, by have := e.val.2.isLt; omega⟩),
          Finset.mem_univ _, ?_⟩
        apply Subtype.ext; apply Prod.ext <;> apply Fin.ext
        · rfl
        · dsimp; omega
      · intro p _
        have hcr : edgeCrosses X
            ⟨(⟨p.1.val, by omega⟩, ⟨n₀ + p.2.val, by omega⟩), by show p.1.val < n₀ + p.2.val; omega⟩ ↔
            p.1.castSucc ∈ A := by
          simp only [edgeCrosses, hX_mem]
          simp [p.1.isLt, show ¬(n₀ + p.2.val < n₀) by omega]
          rfl
        exact ite_congr (propext hcr.symm) (fun _ => rfl) (fun _ => rfl)
    rw [hL, hR]

/-- Exact cut-weight preservation between `G₁ = sepRight G` (on `Fin.last n₁`-avoiding shores `B`)
and `G` (on `sepEmbedRight n₀ n₁ B`). -/
theorem cutWeight_sepRight_eq {n₀ n₁ : ℕ} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (G : WeightedGraph (n₀ + n₁) F)
    {B : Finset (Fin (n₁ + 1))} (hlast : Fin.last n₁ ∉ B) :
    cutWeight (sepRight G) B = cutWeight G (sepEmbedRight n₀ n₁ B) := by
  let X := sepEmbedRight n₀ n₁ B
  have hX_mem : ∀ v : Fin (n₀ + n₁), v ∈ X ↔
      ∃ h : n₀ ≤ v.val, (⟨v.val - n₀, by have := v.isLt; omega⟩ : Fin (n₁ + 1)) ∈ B := by
    intro v; simp [X, sepEmbedRight]
  let E_int1 := (Finset.univ : Finset (EdgeSlot (n₁ + 1))).filter fun e => e.val.2.val < n₁
  let E_bnd1 := (Finset.univ : Finset (EdgeSlot (n₁ + 1))).filter fun e => ¬(e.val.2.val < n₁)
  let E_rG := (Finset.univ : Finset (EdgeSlot (n₀ + n₁))).filter fun e => n₀ ≤ e.val.1.val
  let E_bndG := (Finset.univ : Finset (EdgeSlot (n₀ + n₁))).filter fun e =>
    e.val.1.val < n₀ ∧ n₀ ≤ e.val.2.val
  let E_lG := (Finset.univ : Finset (EdgeSlot (n₀ + n₁))).filter fun e => e.val.2.val < n₀
  have hpart1 : (Finset.univ : Finset (EdgeSlot (n₁ + 1))) = E_int1 ∪ E_bnd1 := by
    ext e; simp only [Finset.mem_univ, Finset.mem_union, E_int1, E_bnd1, Finset.mem_filter,
      true_and, true_iff]; omega
  have hdisj1 : Disjoint E_int1 E_bnd1 := by
    rw [Finset.disjoint_left]; intro e h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hpartG : (Finset.univ : Finset (EdgeSlot (n₀ + n₁))) = E_rG ∪ (E_bndG ∪ E_lG) := by
    ext e
    simp only [Finset.mem_univ, Finset.mem_union, E_rG, E_bndG, E_lG, Finset.mem_filter,
      true_and, true_iff]
    have := e.property; omega
  have hdisjG1 : Disjoint E_rG (E_bndG ∪ E_lG) := by
    rw [Finset.disjoint_left]; intro e h1 h2
    have h1' := (Finset.mem_filter.mp h1).2
    rcases Finset.mem_union.mp h2 with h2a | h2b
    · have := (Finset.mem_filter.mp h2a).2.1; omega
    · have := (Finset.mem_filter.mp h2b).2; have := e.property; omega
  have hdisjG2 : Disjoint E_bndG E_lG := by
    rw [Finset.disjoint_left]; intro e h1 h2
    have := (Finset.mem_filter.mp h1).2.2; have := (Finset.mem_filter.mp h2).2; omega
  unfold cutWeight
  rw [show (∑ e : EdgeSlot (n₁ + 1), if edgeCrosses B e then (sepRight G).w e else 0) =
      (∑ e ∈ E_int1, if edgeCrosses B e then (sepRight G).w e else 0) +
      (∑ e ∈ E_bnd1, if edgeCrosses B e then (sepRight G).w e else 0) by
      rw [← Finset.sum_union hdisj1, ← hpart1]]
  rw [show (∑ e : EdgeSlot (n₀ + n₁), if edgeCrosses X e then G.w e else 0) =
      (∑ e ∈ E_rG, if edgeCrosses X e then G.w e else 0) +
      ((∑ e ∈ E_bndG, if edgeCrosses X e then G.w e else 0) +
       (∑ e ∈ E_lG, if edgeCrosses X e then G.w e else 0)) by
      rw [← Finset.sum_union hdisjG2, ← Finset.sum_union hdisjG1, ← hpartG]]
  have hl_zero : (∑ e ∈ E_lG, if edgeCrosses X e then G.w e else 0) = 0 := by
    refine Finset.sum_eq_zero fun e he => ?_
    have h2 := (Finset.mem_filter.mp he).2
    have h1 : e.val.1.val < n₀ := lt_trans e.property h2
    have hn1 : e.val.1 ∉ X := fun h => by obtain ⟨hge, _⟩ := (hX_mem _).mp h; omega
    have hn2 : e.val.2 ∉ X := fun h => by obtain ⟨hge, _⟩ := (hX_mem _).mp h; omega
    simp [edgeCrosses, hn1, hn2]
  rw [hl_zero, add_zero]
  congr 1
  · refine Finset.sum_bij (fun e he =>
      (⟨(⟨n₀ + e.val.1.val, by have := (Finset.mem_filter.mp he).2; have := e.property; omega⟩,
        ⟨n₀ + e.val.2.val, by have := (Finset.mem_filter.mp he).2; omega⟩), by
        have := e.property; show n₀ + e.val.1.val < n₀ + e.val.2.val; omega⟩ :
        EdgeSlot (n₀ + n₁))) ?_ ?_ ?_ ?_
    · intro e _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
    · intro a _ b _ heq
      apply Subtype.ext; apply Prod.ext <;> apply Fin.ext
      · have h := congrArg (fun x : EdgeSlot (n₀ + n₁) => x.val.1.val) heq; dsimp at h; omega
      · have h := congrArg (fun x : EdgeSlot (n₀ + n₁) => x.val.2.val) heq; dsimp at h; omega
    · intro e he
      have h1 := (Finset.mem_filter.mp he).2
      have h2 : n₀ ≤ e.val.2.val := by have := e.property; omega
      refine ⟨⟨(⟨e.val.1.val - n₀, by have := e.val.1.isLt; omega⟩,
        ⟨e.val.2.val - n₀, by have := e.val.2.isLt; omega⟩), by
        have := e.property; show e.val.1.val - n₀ < e.val.2.val - n₀; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := e.val.2.isLt; dsimp; omega⟩, ?_⟩
      apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
    · intro e he
      have h2 := (Finset.mem_filter.mp he).2
      dsimp only [sepRight]; simp only [h2, ↓reduceDIte]
      have hcr : edgeCrosses B e ↔ edgeCrosses X
          ⟨(⟨n₀ + e.val.1.val, by have := e.property; omega⟩,
            ⟨n₀ + e.val.2.val, by omega⟩), by
            have := e.property; show n₀ + e.val.1.val < n₀ + e.val.2.val; omega⟩ := by
        simp only [edgeCrosses, hX_mem]
        have hm1 : (∃ h : n₀ ≤ n₀ + e.val.1.val,
            (⟨n₀ + e.val.1.val - n₀, by have := e.property; omega⟩ : Fin (n₁ + 1)) ∈ B) ↔
            e.val.1 ∈ B := by
          constructor
          · rintro ⟨_, h⟩
            exact (Fin.ext (by dsimp; omega) :
              (⟨n₀ + e.val.1.val - n₀, by have := e.property; omega⟩ : Fin (n₁ + 1)) = e.val.1) ▸ h
          · intro h
            exact ⟨by omega, (Fin.ext (by dsimp; omega) :
              e.val.1 = (⟨n₀ + e.val.1.val - n₀, by have := e.property; omega⟩ : Fin (n₁ + 1))) ▸ h⟩
        have hm2 : (∃ h : n₀ ≤ n₀ + e.val.2.val,
            (⟨n₀ + e.val.2.val - n₀, by omega⟩ : Fin (n₁ + 1)) ∈ B) ↔
            e.val.2 ∈ B := by
          constructor
          · rintro ⟨_, h⟩
            exact (Fin.ext (by dsimp; omega) :
              (⟨n₀ + e.val.2.val - n₀, by omega⟩ : Fin (n₁ + 1)) = e.val.2) ▸ h
          · intro h
            exact ⟨by omega, (Fin.ext (by dsimp; omega) :
              e.val.2 = (⟨n₀ + e.val.2.val - n₀, by omega⟩ : Fin (n₁ + 1))) ▸ h⟩
        rw [hm1, hm2]
      exact ite_congr (propext hcr) (fun _ => rfl) (fun _ => rfl)
  · have hL : (∑ e ∈ E_bnd1, if edgeCrosses B e then (sepRight G).w e else 0) =
        ∑ y : Fin n₁, ∑ x : Fin n₀,
          if y.castSucc ∈ B then
            G.w ⟨(⟨x.val, by omega⟩, ⟨n₀ + y.val, by omega⟩), by show x.val < n₀ + y.val; omega⟩
          else 0 := by
      refine Finset.sum_bij (fun (y : Fin n₁) _ =>
        (⟨(y.castSucc, Fin.last n₁), Fin.castSucc_lt_last y⟩ : EdgeSlot (n₁ + 1)))
        ?_ ?_ ?_ ?_ |>.symm
      · intro y _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
      · intro a _ b _ heq; exact Fin.ext (congrArg (fun e : EdgeSlot (n₁ + 1) => e.val.1.val) heq)
      · intro e he
        have hnot2 := (Finset.mem_filter.mp he).2
        have he2 : e.val.2 = Fin.last n₁ :=
          Fin.ext (by have := e.val.2.isLt; simp [Fin.last]; omega)
        have he1 : e.val.1.val < n₁ := by have := e.property; rw [he2] at this; exact this
        refine ⟨⟨e.val.1.val, he1⟩, Finset.mem_univ _, ?_⟩
        apply Subtype.ext; apply Prod.ext
        · apply Fin.ext; rfl
        · exact he2.symm
      · intro y _
        have hnot : ¬((Fin.last n₁).val < n₁) := by simp
        dsimp only [sepRight]; simp only [hnot, ↓reduceDIte]
        have hcr : edgeCrosses B ⟨(y.castSucc, Fin.last n₁), Fin.castSucc_lt_last y⟩ ↔
            y.castSucc ∈ B := by
          simp [edgeCrosses, hlast]
        by_cases hy : y.castSucc ∈ B
        · simp [hy, hcr.mpr hy]
        · have hnc : ¬edgeCrosses B ⟨(y.castSucc, Fin.last n₁), Fin.castSucc_lt_last y⟩ :=
            fun h => hy (hcr.mp h)
          simp [hy, hnc]
    have hR : (∑ e ∈ E_bndG, if edgeCrosses X e then G.w e else 0) =
        ∑ y : Fin n₁, ∑ x : Fin n₀,
          if y.castSucc ∈ B then
            G.w ⟨(⟨x.val, by omega⟩, ⟨n₀ + y.val, by omega⟩), by show x.val < n₀ + y.val; omega⟩
          else 0 := by
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun (p : Fin n₁ × Fin n₀) _ =>
        (⟨(⟨p.2.val, by omega⟩, ⟨n₀ + p.1.val, by omega⟩), by show p.2.val < n₀ + p.1.val; omega⟩ :
          EdgeSlot (n₀ + n₁))) ?_ ?_ ?_ ?_ |>.symm
      · intro p _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2.isLt, by dsimp; omega⟩
      · intro p₁ _ p₂ _ heq
        apply Prod.ext
        · have h2 := congrArg (fun e : EdgeSlot (n₀ + n₁) => e.val.2.val) heq
          exact Fin.ext (by dsimp at h2; omega)
        · exact Fin.ext (congrArg (fun e : EdgeSlot (n₀ + n₁) => e.val.1.val) heq)
      · intro e he
        have hf := (Finset.mem_filter.mp he).2
        refine ⟨(⟨e.val.2.val - n₀, by have := e.val.2.isLt; omega⟩, ⟨e.val.1.val, hf.1⟩),
          Finset.mem_univ _, ?_⟩
        apply Subtype.ext; apply Prod.ext <;> apply Fin.ext
        · rfl
        · dsimp; omega
      · intro p _
        have hcr : edgeCrosses X
            ⟨(⟨p.2.val, by omega⟩, ⟨n₀ + p.1.val, by omega⟩), by show p.2.val < n₀ + p.1.val; omega⟩ ↔
            p.1.castSucc ∈ B := by
          simp only [edgeCrosses, hX_mem]
          simp [show ¬(n₀ ≤ p.2.val) by have := p.2.isLt; omega, show n₀ ≤ n₀ + p.1.val by omega]
          rfl
        exact ite_congr (propext hcr.symm) (fun _ => rfl) (fun _ => rfl)
    rw [hL, hR]

/-- **Lemma 34 (`lemma34_sep_half_cutDim`):** If `Z = leftShore n₀ n₁` is a crossless non-star
minimum cut of `G : WeightedGraph (n₀ + n₁) F` (`n₀ ≥ 2`, `n₁ ≥ 2`), then:
1. `minCutWeight (sepLeft G) = minCutWeight G` and `minCutWeight (sepRight G) = minCutWeight G`;
2. `finrank (span (sepHalfLeftCuts G)) = cutDim (sepLeft G)` and
   `finrank (span (sepHalfRightCuts G)) = cutDim (sepRight G)`. -/
theorem lemma34_sep_half_cutDim {n₀ n₁ : ℕ} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (hn₀ : 2 ≤ n₀) (hn₁ : 2 ≤ n₁)
    (G : WeightedGraph (n₀ + n₁) F)
    (hZ : IsCrosslessMinCut G (by omega) (leftShore n₀ n₁)) :
    let G₀ := sepLeft G
    let G₁ := sepRight G
    minCutWeight G₀ (by omega) = minCutWeight G (by omega) ∧
    minCutWeight G₁ (by omega) = minCutWeight G (by omega) ∧
    Module.finrank F
      (Submodule.span F ((sepHalfLeftCuts G (by omega)).image (cutEdgeVec G) :
        Set (EdgeSlot (n₀ + n₁) → F))) = cutDim G₀ (by omega) ∧
    Module.finrank F
      (Submodule.span F ((sepHalfRightCuts G (by omega)).image (cutEdgeVec G) :
        Set (EdgeSlot (n₀ + n₁) → F))) = cutDim G₁ (by omega) := by
  intro G₀ G₁
  have hn : 2 ≤ n₀ + n₁ := by omega
  -- Helper: canonical `Fin.last`-avoiding shore representative.
  let avoidLast : ∀ {m : ℕ}, Finset (Fin (m + 1)) → Finset (Fin (m + 1)) :=
    fun A => if Fin.last _ ∈ A then Finset.univ \ A else A
  have havoid_not : ∀ {m : ℕ} (A : Finset (Fin (m + 1))), Fin.last m ∉ avoidLast A := by
    intro m A; dsimp only [avoidLast]; split_ifs with h <;> simp [h]
  have havoid_nt : ∀ {m : ℕ} {A : Finset (Fin (m + 1))},
      IsNontrivialCut (m + 1) A → IsNontrivialCut (m + 1) (avoidLast A) := by
    intro m A hA; dsimp only [avoidLast]; split_ifs; exact isNontrivialCut_sdiff_univ hA; exact hA
  have havoid_w : ∀ {m : ℕ} (H : WeightedGraph (m + 1) F) (A : Finset (Fin (m + 1))),
      cutWeight H (avoidLast A) = cutWeight H A := by
    intro m H A; dsimp only [avoidLast]; split_ifs; exact cutWeight_sdiff_univ H A; rfl
  have havoid_v : ∀ {m : ℕ} (H : WeightedGraph (m + 1) F) (A : Finset (Fin (m + 1))),
      cutEdgeVec H (avoidLast A) = cutEdgeVec H A := by
    intro m H A; dsimp only [avoidLast]; split_ifs; exact cutEdgeVec_sdiff_univ H A; rfl
  -- (1) Minimum cut weights match.
  have hmc0 : minCutWeight G₀ (by omega) = minCutWeight G hn := by
    apply le_antisymm
    · calc minCutWeight G₀ (by omega)
          ≤ cutWeight G₀ {Fin.last n₀} := minCutWeight_le G₀ (by omega)
              (isNontrivialCut_singleton (by omega) (Fin.last n₀))
        _ = cutWeight G₀ (Finset.univ \ {Fin.last n₀}) := (cutWeight_sdiff_univ G₀ _).symm
        _ = cutWeight G (sepEmbedLeft n₀ n₁ (Finset.univ \ {Fin.last n₀})) :=
            cutWeight_sepLeft_eq G (by simp)
        _ = cutWeight G (leftShore n₀ n₁) := by
            congr 1; ext v
            simp only [sepEmbedLeft, leftShore, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_sdiff, Finset.mem_singleton]
            constructor
            · rintro ⟨h, _⟩; exact h
            · intro h; exact ⟨h, fun heq => by have := congrArg Fin.val heq; dsimp at this; omega⟩
        _ = minCutWeight G hn := hZ.1.2
    · obtain ⟨A, hA, hAw⟩ := exists_minCut G₀ (by omega)
      let A' := avoidLast A
      have hA'nt := havoid_nt hA
      have hA'nl := havoid_not A
      have hXnt : IsNontrivialCut (n₀ + n₁) (sepEmbedLeft n₀ n₁ A') := by
        obtain ⟨a, ha⟩ := hA'nt.1
        have halt : a.val < n₀ := by
          have := a.isLt; have hne : a ≠ Fin.last n₀ := fun h => hA'nl (h ▸ ha)
          have : a.val ≠ n₀ := fun h => hne (Fin.ext h)
          omega
        refine ⟨⟨⟨a.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, halt, ha⟩⟩, fun heq => ?_⟩
        have hm : (⟨n₀, by omega⟩ : Fin (n₀ + n₁)) ∈ sepEmbedLeft n₀ n₁ A' := by
          rw [heq]; exact Finset.mem_univ _
        obtain ⟨hlt, _⟩ := (Finset.mem_filter.mp hm).2; dsimp at hlt; omega
      rw [← hAw, ← havoid_w G₀ A, cutWeight_sepLeft_eq G hA'nl]
      exact minCutWeight_le G hn hXnt
  have hmc1 : minCutWeight G₁ (by omega) = minCutWeight G hn := by
    apply le_antisymm
    · calc minCutWeight G₁ (by omega)
          ≤ cutWeight G₁ {Fin.last n₁} := minCutWeight_le G₁ (by omega)
              (isNontrivialCut_singleton (by omega) (Fin.last n₁))
        _ = cutWeight G₁ (Finset.univ \ {Fin.last n₁}) := (cutWeight_sdiff_univ G₁ _).symm
        _ = cutWeight G (sepEmbedRight n₀ n₁ (Finset.univ \ {Fin.last n₁})) :=
            cutWeight_sepRight_eq G (by simp)
        _ = cutWeight G (rightShore n₀ n₁) := by
            congr 1; ext v
            simp only [sepEmbedRight, rightShore, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_sdiff, Finset.mem_singleton]
            constructor
            · rintro ⟨h, _⟩; exact h
            · intro h; exact ⟨h, fun heq => by
                have hv := congrArg Fin.val heq; have := v.isLt; rw [Fin.val_last] at hv; dsimp at hv; omega⟩
        _ = cutWeight G (leftShore n₀ n₁) := by
            rw [rightShore_eq_sdiff_leftShore, cutWeight_sdiff_univ]
        _ = minCutWeight G hn := hZ.1.2
    · obtain ⟨B, hB, hBw⟩ := exists_minCut G₁ (by omega)
      let B' := avoidLast B
      have hB'nt := havoid_nt hB
      have hB'nl := havoid_not B
      have hXnt : IsNontrivialCut (n₀ + n₁) (sepEmbedRight n₀ n₁ B') := by
        obtain ⟨b, hb⟩ := hB'nt.1
        have hblt : b.val < n₁ := by
          have := b.isLt; have hne : b ≠ Fin.last n₁ := fun h => hB'nl (h ▸ hb)
          have : b.val ≠ n₁ := fun h => hne (Fin.ext h)
          omega
        refine ⟨⟨⟨n₀ + b.val, by omega⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by dsimp; omega, by
            have : (⟨n₀ + b.val - n₀, by omega⟩ : Fin (n₁ + 1)) = b := Fin.ext (by dsimp; omega)
            rwa [this]⟩⟩, fun heq => ?_⟩
        have hm : (⟨0, by omega⟩ : Fin (n₀ + n₁)) ∈ sepEmbedRight n₀ n₁ B' := by
          rw [heq]; exact Finset.mem_univ _
        obtain ⟨hge, _⟩ := (Finset.mem_filter.mp hm).2; dsimp at hge; omega
      rw [← hBw, ← havoid_w G₁ B, cutWeight_sepRight_eq G hB'nl]
      exact minCutWeight_le G hn hXnt
  -- (2) `sepLiftLeft` maps `cutEdgeVec G₀ A` to `cutEdgeVec G (sepEmbedLeft A)` and is injective
  -- on `minCutSpan G₀` (whose vectors vanish outside `supportEdges G₀`).
  have hliftL_vec : ∀ {A : Finset (Fin (n₀ + 1))}, Fin.last n₀ ∉ A →
      sepLiftLeft G (cutEdgeVec G₀ A) = cutEdgeVec G (sepEmbedLeft n₀ n₁ A) := by
    intro A hlast
    funext e
    dsimp only [sepLiftLeft, LinearMap.coe_mk, AddHom.coe_mk, cutEdgeVec, G₀, sepLeft]
    by_cases hw : 0 < G.w e
    · simp only [hw, true_and, ↓reduceIte]
      by_cases h2 : e.val.2.val < n₀
      · simp only [h2, ↓reduceDIte]
        have h1 : e.val.1.val < n₀ := lt_trans e.property h2
        have hw' : 0 < G.w ⟨(⟨e.val.1.val, by omega⟩, ⟨e.val.2.val, by omega⟩), e.property⟩ := by
          have : (⟨(⟨e.val.1.val, by omega⟩, ⟨e.val.2.val, by omega⟩), e.property⟩ :
              EdgeSlot (n₀ + n₁)) = e := by apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> rfl
          rwa [this]
        have hcr : edgeCrosses (sepEmbedLeft n₀ n₁ A) e ↔
            edgeCrosses A ⟨(⟨e.val.1.val, by omega⟩, ⟨e.val.2.val, by omega⟩), e.property⟩ := by
          simp only [edgeCrosses, sepEmbedLeft, Finset.mem_filter, Finset.mem_univ, true_and]
          have hm1 : (∃ h : e.val.1.val < n₀, (⟨e.val.1.val, by omega⟩ : Fin (n₀ + 1)) ∈ A) ↔
              (⟨e.val.1.val, by omega⟩ : Fin (n₀ + 1)) ∈ A := ⟨fun ⟨_, h⟩ => h, fun h => ⟨h1, h⟩⟩
          have hm2 : (∃ h : e.val.2.val < n₀, (⟨e.val.2.val, by omega⟩ : Fin (n₀ + 1)) ∈ A) ↔
              (⟨e.val.2.val, by omega⟩ : Fin (n₀ + 1)) ∈ A := ⟨fun ⟨_, h⟩ => h, fun h => ⟨h2, h⟩⟩
          rw [hm1, hm2]
        by_cases hc : edgeCrosses (sepEmbedLeft n₀ n₁ A) e
        · simp [hw', hc, hcr.mp hc]
        · have hnc : ¬edgeCrosses A ⟨(⟨e.val.1.val, by omega⟩, ⟨e.val.2.val, by omega⟩), e.property⟩ :=
            fun h => hc (hcr.mpr h)
          simp [hw', hc, hnc]
      · simp only [h2, ↓reduceDIte]
        by_cases h1 : e.val.1.val < n₀
        · simp only [h1, ↓reduceDIte]
          have hnot_last : ¬((Fin.last n₀).val < n₀) := by simp
          simp only [hnot_last, ↓reduceDIte]
          have hsum_pos : 0 < ∑ y : Fin n₁,
              G.w ⟨(⟨e.val.1.val, by omega⟩, ⟨n₀ + y.val, by omega⟩),
                by show e.val.1.val < n₀ + y.val; omega⟩ := by
            let y₀ : Fin n₁ := ⟨e.val.2.val - n₀, by have := e.val.2.isLt; omega⟩
            have hle : G.w e ≤ ∑ y : Fin n₁,
                G.w ⟨(⟨e.val.1.val, by omega⟩, ⟨n₀ + y.val, by omega⟩),
                  by show e.val.1.val < n₀ + y.val; omega⟩ := by
              have heq : (⟨(⟨e.val.1.val, by omega⟩, ⟨n₀ + y₀.val, by omega⟩),
                  by show e.val.1.val < n₀ + y₀.val; omega⟩ : EdgeSlot (n₀ + n₁)) = e := by
                apply Subtype.ext; apply Prod.ext <;> apply Fin.ext
                · rfl
                · dsimp [y₀]; omega
              calc G.w e = G.w ⟨(⟨e.val.1.val, by omega⟩, ⟨n₀ + y₀.val, by omega⟩),
                      by show e.val.1.val < n₀ + y₀.val; omega⟩ := congrArg G.w heq.symm
                _ ≤ ∑ y : Fin n₁, G.w ⟨(⟨e.val.1.val, by omega⟩, ⟨n₀ + y.val, by omega⟩),
                      by show e.val.1.val < n₀ + y.val; omega⟩ :=
                    Finset.single_le_sum
                      (f := fun y : Fin n₁ => G.w ⟨(⟨e.val.1.val, by omega⟩, ⟨n₀ + y.val, by omega⟩),
                        by show e.val.1.val < n₀ + y.val; omega⟩)
                      (fun _ _ => G.w_nonneg _) (Finset.mem_univ y₀)
            linarith
          have hcr : edgeCrosses (sepEmbedLeft n₀ n₁ A) e ↔
              edgeCrosses A ⟨(⟨e.val.1.val, by omega⟩, Fin.last n₀), by show e.val.1.val < n₀; omega⟩ := by
            simp only [edgeCrosses, sepEmbedLeft, Finset.mem_filter, Finset.mem_univ, true_and, hlast]
            have hm1 : (∃ h : e.val.1.val < n₀, (⟨e.val.1.val, by omega⟩ : Fin (n₀ + 1)) ∈ A) ↔
                (⟨e.val.1.val, by omega⟩ : Fin (n₀ + 1)) ∈ A := ⟨fun ⟨_, h⟩ => h, fun h => ⟨h1, h⟩⟩
            have hm2 : ¬∃ h : e.val.2.val < n₀, (⟨e.val.2.val, by omega⟩ : Fin (n₀ + 1)) ∈ A := by
              rintro ⟨hlt, _⟩; exact h2 hlt
            simp [hm1, hm2]
          by_cases hc : edgeCrosses (sepEmbedLeft n₀ n₁ A) e
          · simp [hsum_pos, hc, hcr.mp hc]
          · have hnc : ¬edgeCrosses A ⟨(⟨e.val.1.val, by omega⟩, Fin.last n₀),
                by show e.val.1.val < n₀; omega⟩ := fun h => hc (hcr.mpr h)
            simp [hsum_pos, hc, hnc]
        · simp only [h1, ↓reduceDIte]
          have hn1 : e.val.1 ∉ sepEmbedLeft n₀ n₁ A := by
            simp only [sepEmbedLeft, Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
            intro hlt; exact False.elim (h1 hlt)
          have hn2 : e.val.2 ∉ sepEmbedLeft n₀ n₁ A := by
            simp only [sepEmbedLeft, Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
            intro hlt; exact False.elim (h2 hlt)
          simp [edgeCrosses, hn1, hn2]
    · simp [hw]
  have hliftR_vec : ∀ {B : Finset (Fin (n₁ + 1))}, Fin.last n₁ ∉ B →
      sepLiftRight G (cutEdgeVec G₁ B) = cutEdgeVec G (sepEmbedRight n₀ n₁ B) := by
    intro B hlast
    funext e
    dsimp only [sepLiftRight, LinearMap.coe_mk, AddHom.coe_mk, cutEdgeVec, G₁, sepRight]
    by_cases hw : 0 < G.w e
    · simp only [hw, true_and, ↓reduceIte]
      by_cases h1 : n₀ ≤ e.val.1.val
      · simp only [h1, ↓reduceDIte]
        have h2 : n₀ ≤ e.val.2.val := by have := e.property; omega
        have hlt2 : e.val.2.val - n₀ < n₁ := by have := e.val.2.isLt; omega
        simp only [hlt2, ↓reduceDIte]
        have hw' : 0 < G.w ⟨(⟨n₀ + (e.val.1.val - n₀), by have := e.val.1.isLt; omega⟩,
            ⟨n₀ + (e.val.2.val - n₀), by have := e.val.2.isLt; omega⟩), by
            have := e.property; show n₀ + (e.val.1.val - n₀) < n₀ + (e.val.2.val - n₀); omega⟩ := by
          have : (⟨(⟨n₀ + (e.val.1.val - n₀), by have := e.val.1.isLt; omega⟩,
              ⟨n₀ + (e.val.2.val - n₀), by have := e.val.2.isLt; omega⟩), by
              have := e.property; show n₀ + (e.val.1.val - n₀) < n₀ + (e.val.2.val - n₀); omega⟩ :
              EdgeSlot (n₀ + n₁)) = e := by
            apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
          rwa [this]
        have hcr : edgeCrosses (sepEmbedRight n₀ n₁ B) e ↔
            edgeCrosses B ⟨(⟨e.val.1.val - n₀, by have := e.val.1.isLt; omega⟩,
              ⟨e.val.2.val - n₀, by have := e.val.2.isLt; omega⟩), by
              have := e.property; show e.val.1.val - n₀ < e.val.2.val - n₀; omega⟩ := by
          simp only [edgeCrosses, sepEmbedRight, Finset.mem_filter, Finset.mem_univ, true_and]
          have hm1 : (∃ h : n₀ ≤ e.val.1.val, (⟨e.val.1.val - n₀, by have := e.val.1.isLt; omega⟩ :
              Fin (n₁ + 1)) ∈ B) ↔ (⟨e.val.1.val - n₀, by have := e.val.1.isLt; omega⟩ :
              Fin (n₁ + 1)) ∈ B := ⟨fun ⟨_, h⟩ => h, fun h => ⟨h1, h⟩⟩
          have hm2 : (∃ h : n₀ ≤ e.val.2.val, (⟨e.val.2.val - n₀, by have := e.val.2.isLt; omega⟩ :
              Fin (n₁ + 1)) ∈ B) ↔ (⟨e.val.2.val - n₀, by have := e.val.2.isLt; omega⟩ :
              Fin (n₁ + 1)) ∈ B := ⟨fun ⟨_, h⟩ => h, fun h => ⟨h2, h⟩⟩
          rw [hm1, hm2]
        by_cases hc : edgeCrosses (sepEmbedRight n₀ n₁ B) e
        · simp [hw', hc, hcr.mp hc]
        · have hnc : ¬edgeCrosses B ⟨(⟨e.val.1.val - n₀, by have := e.val.1.isLt; omega⟩,
              ⟨e.val.2.val - n₀, by have := e.val.2.isLt; omega⟩), by
              have := e.property; show e.val.1.val - n₀ < e.val.2.val - n₀; omega⟩ :=
            fun h => hc (hcr.mpr h)
          simp [hw', hc, hnc]
      · simp only [h1, ↓reduceDIte]
        by_cases h2 : n₀ ≤ e.val.2.val
        · simp only [h2, ↓reduceDIte]
          have hnot_last : ¬((Fin.last n₁).val < n₁) := by simp
          simp only [hnot_last, ↓reduceDIte]
          have hsum_pos : 0 < ∑ x : Fin n₀,
              G.w ⟨(⟨x.val, by omega⟩, ⟨n₀ + (e.val.2.val - n₀), by have := e.val.2.isLt; omega⟩),
                by show x.val < n₀ + (e.val.2.val - n₀); omega⟩ := by
            let x₀ : Fin n₀ := ⟨e.val.1.val, by omega⟩
            have hle : G.w e ≤ ∑ x : Fin n₀,
                G.w ⟨(⟨x.val, by omega⟩, ⟨n₀ + (e.val.2.val - n₀), by have := e.val.2.isLt; omega⟩),
                  by show x.val < n₀ + (e.val.2.val - n₀); omega⟩ := by
              have heq : (⟨(⟨x₀.val, by omega⟩, ⟨n₀ + (e.val.2.val - n₀), by have := e.val.2.isLt; omega⟩),
                  by show x₀.val < n₀ + (e.val.2.val - n₀); omega⟩ : EdgeSlot (n₀ + n₁)) = e := by
                apply Subtype.ext; apply Prod.ext <;> apply Fin.ext
                · rfl
                · dsimp; omega
              calc G.w e = G.w ⟨(⟨x₀.val, by omega⟩, ⟨n₀ + (e.val.2.val - n₀),
                      by have := e.val.2.isLt; omega⟩),
                      by show x₀.val < n₀ + (e.val.2.val - n₀); omega⟩ := congrArg G.w heq.symm
                _ ≤ ∑ x : Fin n₀, G.w ⟨(⟨x.val, by omega⟩, ⟨n₀ + (e.val.2.val - n₀),
                      by have := e.val.2.isLt; omega⟩),
                      by show x.val < n₀ + (e.val.2.val - n₀); omega⟩ :=
                    Finset.single_le_sum
                      (f := fun x : Fin n₀ => G.w ⟨(⟨x.val, by omega⟩, ⟨n₀ + (e.val.2.val - n₀),
                        by have := e.val.2.isLt; omega⟩),
                        by show x.val < n₀ + (e.val.2.val - n₀); omega⟩)
                      (fun _ _ => G.w_nonneg _) (Finset.mem_univ x₀)
            linarith
          have hcr : edgeCrosses (sepEmbedRight n₀ n₁ B) e ↔
              edgeCrosses B ⟨(⟨e.val.2.val - n₀, by have := e.val.2.isLt; omega⟩, Fin.last n₁),
                by have := e.val.2.isLt; show e.val.2.val - n₀ < n₁; omega⟩ := by
            simp only [edgeCrosses, sepEmbedRight, Finset.mem_filter, Finset.mem_univ, true_and, hlast]
            have hm1 : ¬∃ h : n₀ ≤ e.val.1.val, (⟨e.val.1.val - n₀, by have := e.val.1.isLt; omega⟩ :
                Fin (n₁ + 1)) ∈ B := by rintro ⟨hge, _⟩; exact h1 hge
            have hm2 : (∃ h : n₀ ≤ e.val.2.val, (⟨e.val.2.val - n₀, by have := e.val.2.isLt; omega⟩ :
                Fin (n₁ + 1)) ∈ B) ↔ (⟨e.val.2.val - n₀, by have := e.val.2.isLt; omega⟩ :
                Fin (n₁ + 1)) ∈ B := ⟨fun ⟨_, h⟩ => h, fun h => ⟨h2, h⟩⟩
            simp [hm1, hm2]
          by_cases hc : edgeCrosses (sepEmbedRight n₀ n₁ B) e
          · simp [hsum_pos, hc, hcr.mp hc]
          · have hnc : ¬edgeCrosses B ⟨(⟨e.val.2.val - n₀, by have := e.val.2.isLt; omega⟩, Fin.last n₁),
                by have := e.val.2.isLt; show e.val.2.val - n₀ < n₁; omega⟩ :=
              fun h => hc (hcr.mpr h)
            simp [hsum_pos, hc, hnc]
        · simp only [h2, ↓reduceDIte]
          have hn1 : e.val.1 ∉ sepEmbedRight n₀ n₁ B := by
            simp only [sepEmbedRight, Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
            intro hge; exact False.elim (h1 hge)
          have hn2 : e.val.2 ∉ sepEmbedRight n₀ n₁ B := by
            simp only [sepEmbedRight, Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
            intro hge; exact False.elim (h2 hge)
          simp [edgeCrosses, hn1, hn2]
    · simp [hw]
  -- Support-injectivity of `sepLiftLeft` on `minCutSpan G₀` and `sepLiftRight` on `minCutSpan G₁`.
  have hsupp_zero : ∀ {m : ℕ} (H : WeightedGraph m F) (hm : 2 ≤ m) {v : EdgeSlot m → F},
      v ∈ minCutSpan H hm → ∀ e : EdgeSlot m, ¬(0 < H.w e) → v e = 0 := by
    intro m H hm v hv e hnot
    induction hv using Submodule.span_induction with
    | mem x hx =>
        obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hx
        simp [cutEdgeVec, hnot]
    | zero => rfl
    | add x y _ _ hx hy => simp [hx, hy]
    | smul c x _ hx => simp [hx]
  have hinjL : Set.InjOn (sepLiftLeft G) (minCutSpan G₀ (by omega) : Set (EdgeSlot (n₀ + 1) → F)) := by
    intro u hu v hv huv
    funext e₀
    by_cases hw0 : 0 < G₀.w e₀
    · dsimp only [G₀, sepLeft] at hw0
      by_cases h2 : e₀.val.2.val < n₀
      · simp only [h2, ↓reduceDIte] at hw0
        let eG : EdgeSlot (n₀ + n₁) :=
          ⟨(⟨e₀.val.1.val, by have := e₀.property; omega⟩, ⟨e₀.val.2.val, by omega⟩), e₀.property⟩
        have h := congrFun huv eG
        dsimp only [sepLiftLeft, LinearMap.coe_mk, AddHom.coe_mk, eG] at h
        simp only [hw0, h2, ↓reduceIte, ↓reduceDIte] at h
        have heq : (⟨(⟨e₀.val.1.val, by have := e₀.property; omega⟩, ⟨e₀.val.2.val, by omega⟩),
            e₀.property⟩ : EdgeSlot (n₀ + 1)) = e₀ := by
          apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> rfl
        rwa [heq] at h
      · simp only [h2, ↓reduceDIte] at hw0
        have he1lt : e₀.val.1.val < n₀ := by have := e₀.property; have := e₀.val.2.isLt; omega
        have hex : ∃ y : Fin n₁, 0 < G.w ⟨(⟨e₀.val.1.val, by omega⟩, ⟨n₀ + y.val, by omega⟩),
            by show e₀.val.1.val < n₀ + y.val; omega⟩ := by
          by_contra hall; push Not at hall
          have hle : (∑ y : Fin n₁, G.w ⟨(⟨e₀.val.1.val, by omega⟩, ⟨n₀ + y.val, by omega⟩),
              by show e₀.val.1.val < n₀ + y.val; omega⟩) ≤ 0 :=
            Finset.sum_nonpos fun y _ => hall y
          linarith
        obtain ⟨y, hy⟩ := hex
        let eG : EdgeSlot (n₀ + n₁) :=
          ⟨(⟨e₀.val.1.val, by omega⟩, ⟨n₀ + y.val, by omega⟩),
            by show e₀.val.1.val < n₀ + y.val; omega⟩
        have h := congrFun huv eG
        dsimp only [sepLiftLeft, LinearMap.coe_mk, AddHom.coe_mk, eG] at h
        have hnot2 : ¬(n₀ + y.val < n₀) := by omega
        have hlt1 : e₀.val.1.val < n₀ := by have := e₀.property; have := e₀.val.2.isLt; omega
        simp only [hy, hnot2, hlt1, ↓reduceIte, ↓reduceDIte] at h
        have heq : (⟨(⟨e₀.val.1.val, by omega⟩, Fin.last n₀), by show e₀.val.1.val < n₀; omega⟩ :
            EdgeSlot (n₀ + 1)) = e₀ := by
          apply Subtype.ext; apply Prod.ext <;> apply Fin.ext
          · rfl
          · have := e₀.val.2.isLt; dsimp; omega
        rwa [heq] at h
    · rw [hsupp_zero G₀ (by omega) hu e₀ hw0, hsupp_zero G₀ (by omega) hv e₀ hw0]
  have hinjR : Set.InjOn (sepLiftRight G) (minCutSpan G₁ (by omega) : Set (EdgeSlot (n₁ + 1) → F)) := by
    intro u hu v hv huv
    funext e₁
    by_cases hw1 : 0 < G₁.w e₁
    · dsimp only [G₁, sepRight] at hw1
      by_cases h2 : e₁.val.2.val < n₁
      · simp only [h2, ↓reduceDIte] at hw1
        let eG : EdgeSlot (n₀ + n₁) :=
          ⟨(⟨n₀ + e₁.val.1.val, by have := e₁.property; omega⟩, ⟨n₀ + e₁.val.2.val, by omega⟩),
            by have := e₁.property; show n₀ + e₁.val.1.val < n₀ + e₁.val.2.val; omega⟩
        have h := congrFun huv eG
        dsimp only [sepLiftRight, LinearMap.coe_mk, AddHom.coe_mk, eG] at h
        have hge1 : n₀ ≤ n₀ + e₁.val.1.val := by omega
        simp only [hw1, hge1, ↓reduceIte, ↓reduceDIte] at h
        have heq : (⟨(⟨n₀ + e₁.val.1.val - n₀, by have := e₁.property; omega⟩,
            ⟨n₀ + e₁.val.2.val - n₀, by omega⟩), by
            have := e₁.property; show n₀ + e₁.val.1.val - n₀ < n₀ + e₁.val.2.val - n₀; omega⟩ :
            EdgeSlot (n₁ + 1)) = e₁ := by
          apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
        rwa [heq] at h
      · simp only [h2, ↓reduceDIte] at hw1
        have hex : ∃ x : Fin n₀, 0 < G.w ⟨(⟨x.val, by omega⟩,
            ⟨n₀ + e₁.val.1.val, by have := e₁.property; have := e₁.val.2.isLt; omega⟩),
            by show x.val < n₀ + e₁.val.1.val; omega⟩ := by
          by_contra hall; push Not at hall
          have hle : (∑ x : Fin n₀, G.w ⟨(⟨x.val, by omega⟩,
              ⟨n₀ + e₁.val.1.val, by have := e₁.property; have := e₁.val.2.isLt; omega⟩),
              by show x.val < n₀ + e₁.val.1.val; omega⟩) ≤ 0 :=
            Finset.sum_nonpos fun x _ => hall x
          linarith
        obtain ⟨x, hx⟩ := hex
        let eG : EdgeSlot (n₀ + n₁) :=
          ⟨(⟨x.val, by omega⟩, ⟨n₀ + e₁.val.1.val, by have := e₁.property; have := e₁.val.2.isLt; omega⟩),
            by show x.val < n₀ + e₁.val.1.val; omega⟩
        have h := congrFun huv eG
        dsimp only [sepLiftRight, LinearMap.coe_mk, AddHom.coe_mk, eG] at h
        have hnot1 : ¬(n₀ ≤ x.val) := by have := x.isLt; omega
        have hge2 : n₀ ≤ n₀ + e₁.val.1.val := by omega
        simp only [hx, hnot1, hge2, ↓reduceIte, ↓reduceDIte] at h
        have heq : (⟨(⟨n₀ + e₁.val.1.val - n₀, by have := e₁.property; have := e₁.val.2.isLt; omega⟩,
            Fin.last n₁), by have := e₁.property; have := e₁.val.2.isLt; show n₀ + e₁.val.1.val - n₀ < n₁; omega⟩ :
            EdgeSlot (n₁ + 1)) = e₁ := by
          apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> dsimp
          · omega
          · have := e₁.val.2.isLt; omega
        rwa [heq] at h
    · rw [hsupp_zero G₁ (by omega) hu e₁ hw1, hsupp_zero G₁ (by omega) hv e₁ hw1]
  -- Exact image equality: `(minCutSpan G₀).map (sepLiftLeft G) = span (sepHalfLeftCuts G)`.
  have hmapL : (minCutSpan G₀ (by omega)).map (sepLiftLeft G) =
      Submodule.span F ((sepHalfLeftCuts G hn).image (cutEdgeVec G) : Set (EdgeSlot (n₀ + n₁) → F)) := by
    rw [minCutSpan, Submodule.map_span]
    congr 1; ext v
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_image]
    constructor
    · rintro ⟨w, ⟨A, hA, rfl⟩, rfl⟩
      have hAmc := (Finset.mem_filter.mp hA).2
      let A' := avoidLast A
      have hA'nt := havoid_nt hAmc.1
      have hA'nl := havoid_not A
      have hXsub : sepEmbedLeft n₀ n₁ A' ⊆ leftShore n₀ n₁ := by
        intro x hx; obtain ⟨hlt, _⟩ := (Finset.mem_filter.mp hx).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hlt⟩
      have hXnt : IsNontrivialCut (n₀ + n₁) (sepEmbedLeft n₀ n₁ A') := by
        obtain ⟨a, ha⟩ := hA'nt.1
        have halt : a.val < n₀ := by
          have := a.isLt; have hne : a ≠ Fin.last n₀ := fun h => hA'nl (h ▸ ha)
          have : a.val ≠ n₀ := fun h => hne (Fin.ext h); omega
        refine ⟨⟨⟨a.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, halt, ha⟩⟩, fun heq => ?_⟩
        have hm : (⟨n₀, by omega⟩ : Fin (n₀ + n₁)) ∈ sepEmbedLeft n₀ n₁ A' := by
          rw [heq]; exact Finset.mem_univ _
        obtain ⟨hlt, _⟩ := (Finset.mem_filter.mp hm).2; dsimp at hlt; omega
      have hXmc : IsMinCut G hn (sepEmbedLeft n₀ n₁ A') :=
        ⟨hXnt, by rw [← cutWeight_sepLeft_eq G hA'nl, havoid_w, hAmc.2, hmc0]⟩
      refine ⟨sepEmbedLeft n₀ n₁ A', Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hXmc⟩, hXsub⟩, ?_⟩
      rw [← havoid_v G₀ A, hliftL_vec hA'nl]
    · rintro ⟨X, hX, rfl⟩
      have hXf := Finset.mem_filter.mp hX
      have hXmc := (Finset.mem_filter.mp hXf.1).2
      have hXsub : X ⊆ leftShore n₀ n₁ := hXf.2
      let A : Finset (Fin (n₀ + 1)) := Finset.univ.filter fun a =>
        ∃ h : a.val < n₀, (⟨a.val, by omega⟩ : Fin (n₀ + n₁)) ∈ X
      have hAnl : Fin.last n₀ ∉ A := by
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
        intro hlt; dsimp at hlt; omega
      have hXeq : sepEmbedLeft n₀ n₁ A = X := by
        ext x
        simp only [sepEmbedLeft, A, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hlt, _, hx⟩; exact hx
        · intro hx
          have hlt := (Finset.mem_filter.mp (hXsub hx)).2
          exact ⟨hlt, hlt, hx⟩
      have hAnt : IsNontrivialCut (n₀ + 1) A := by
        obtain ⟨x, hx⟩ := hXmc.1.1
        have hlt := (Finset.mem_filter.mp (hXsub hx)).2
        refine ⟨⟨⟨x.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hx⟩⟩,
          fun heq => hAnl (heq ▸ Finset.mem_univ _)⟩
      have hAmc : IsMinCut G₀ (by omega) A :=
        ⟨hAnt, by rw [cutWeight_sepLeft_eq G hAnl, hXeq, hXmc.2, hmc0]⟩
      refine ⟨cutEdgeVec G₀ A, ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAmc⟩, rfl⟩, ?_⟩
      rw [hliftL_vec hAnl, hXeq]
  have hmapR : (minCutSpan G₁ (by omega)).map (sepLiftRight G) =
      Submodule.span F ((sepHalfRightCuts G hn).image (cutEdgeVec G) : Set (EdgeSlot (n₀ + n₁) → F)) := by
    rw [minCutSpan, Submodule.map_span]
    congr 1; ext v
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_image]
    constructor
    · rintro ⟨w, ⟨B, hB, rfl⟩, rfl⟩
      have hBmc := (Finset.mem_filter.mp hB).2
      let B' := avoidLast B
      have hB'nt := havoid_nt hBmc.1
      have hB'nl := havoid_not B
      have hXsub : sepEmbedRight n₀ n₁ B' ⊆ rightShore n₀ n₁ := by
        intro x hx; obtain ⟨hge, _⟩ := (Finset.mem_filter.mp hx).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hge⟩
      have hXnt : IsNontrivialCut (n₀ + n₁) (sepEmbedRight n₀ n₁ B') := by
        obtain ⟨b, hb⟩ := hB'nt.1
        have hblt : b.val < n₁ := by
          have := b.isLt; have hne : b ≠ Fin.last n₁ := fun h => hB'nl (h ▸ hb)
          have : b.val ≠ n₁ := fun h => hne (Fin.ext h); omega
        refine ⟨⟨⟨n₀ + b.val, by omega⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by dsimp; omega, by
            have : (⟨n₀ + b.val - n₀, by omega⟩ : Fin (n₁ + 1)) = b := Fin.ext (by dsimp; omega)
            rwa [this]⟩⟩, fun heq => ?_⟩
        have hm : (⟨0, by omega⟩ : Fin (n₀ + n₁)) ∈ sepEmbedRight n₀ n₁ B' := by
          rw [heq]; exact Finset.mem_univ _
        obtain ⟨hge, _⟩ := (Finset.mem_filter.mp hm).2; dsimp at hge; omega
      have hXmc : IsMinCut G hn (sepEmbedRight n₀ n₁ B') :=
        ⟨hXnt, by rw [← cutWeight_sepRight_eq G hB'nl, havoid_w, hBmc.2, hmc1]⟩
      refine ⟨sepEmbedRight n₀ n₁ B', Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hXmc⟩, hXsub⟩, ?_⟩
      rw [← havoid_v G₁ B, hliftR_vec hB'nl]
    · rintro ⟨X, hX, rfl⟩
      have hXf := Finset.mem_filter.mp hX
      have hXmc := (Finset.mem_filter.mp hXf.1).2
      have hXsub : X ⊆ rightShore n₀ n₁ := hXf.2
      let B : Finset (Fin (n₁ + 1)) := Finset.univ.filter fun b =>
        ∃ h : b.val < n₁, (⟨n₀ + b.val, by omega⟩ : Fin (n₀ + n₁)) ∈ X
      have hBnl : Fin.last n₁ ∉ B := by
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
        intro hlt; dsimp at hlt; omega
      have hXeq : sepEmbedRight n₀ n₁ B = X := by
        ext x
        simp only [sepEmbedRight, B, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hge, _, hx⟩
          have heq : (⟨n₀ + (x.val - n₀), by have := x.isLt; omega⟩ : Fin (n₀ + n₁)) = x :=
            Fin.ext (by dsimp; omega)
          rwa [heq] at hx
        · intro hx
          have hge := (Finset.mem_filter.mp (hXsub hx)).2
          have hlt : x.val - n₀ < n₁ := by have := x.isLt; omega
          refine ⟨hge, hlt, ?_⟩
          have heq : (⟨n₀ + (x.val - n₀), by have := x.isLt; omega⟩ : Fin (n₀ + n₁)) = x :=
            Fin.ext (by dsimp; omega)
          rwa [heq]
      have hBnt : IsNontrivialCut (n₁ + 1) B := by
        obtain ⟨x, hx⟩ := hXmc.1.1
        have hge := (Finset.mem_filter.mp (hXsub hx)).2
        have hlt : x.val - n₀ < n₁ := by have := x.isLt; omega
        refine ⟨⟨⟨x.val - n₀, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, by
          have heq : (⟨n₀ + (x.val - n₀), by have := x.isLt; omega⟩ : Fin (n₀ + n₁)) = x :=
            Fin.ext (by dsimp; omega)
          rwa [heq]⟩⟩, fun heq => hBnl (heq ▸ Finset.mem_univ _)⟩
      have hBmc : IsMinCut G₁ (by omega) B :=
        ⟨hBnt, by rw [cutWeight_sepRight_eq G hBnl, hXeq, hXmc.2, hmc1]⟩
      refine ⟨cutEdgeVec G₁ B, ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBmc⟩, rfl⟩, ?_⟩
      rw [hliftR_vec hBnl, hXeq]
  have hdimL : Module.finrank F
      (Submodule.span F ((sepHalfLeftCuts G hn).image (cutEdgeVec G) :
        Set (EdgeSlot (n₀ + n₁) → F))) = cutDim G₀ (by omega) := by
    rw [← hmapL]
    have hinj' : Function.Injective ((sepLiftLeft G).comp (minCutSpan G₀ (by omega)).subtype) :=
      fun a b h => Subtype.ext (hinjL a.property b.property h)
    exact (LinearEquiv.ofInjective _ hinj' |>.trans (LinearEquiv.ofEq _ _ (by
      ext x; simp [Submodule.mem_map, LinearMap.mem_range]))).finrank_eq.symm
  have hdimR : Module.finrank F
      (Submodule.span F ((sepHalfRightCuts G hn).image (cutEdgeVec G) :
        Set (EdgeSlot (n₀ + n₁) → F))) = cutDim G₁ (by omega) := by
    rw [← hmapR]
    have hinj' : Function.Injective ((sepLiftRight G).comp (minCutSpan G₁ (by omega)).subtype) :=
      fun a b h => Subtype.ext (hinjR a.property b.property h)
    exact (LinearEquiv.ofInjective _ hinj' |>.trans (LinearEquiv.ofEq _ _ (by
      ext x; simp [Submodule.mem_map, LinearMap.mem_range]))).finrank_eq.symm
  exact ⟨hmc0, hmc1, hdimL, hdimR⟩

/-- Adjacency relation in the bipartite cut graph `G(Z)` of a cut shore `Z`: two vertices `u, v`
are adjacent in `G(Z)` iff `u ≠ v`, `0 < G.w (mkEdge u v)`, and `mkEdge u v` crosses `Z`. -/
def cutGraphAdj {n : ℕ} {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (G : WeightedGraph n F) (Z : Finset (Fin n)) (u v : Fin n) : Prop :=
  ∃ h : u ≠ v, 0 < G.w (mkEdge u v h) ∧ edgeCrosses Z (mkEdge u v h)

/-- A vertex `u` is incident to the cut `Z` iff some positive-weight edge crossing `Z` touches `u`. -/
def cutIncident {n : ℕ} {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (G : WeightedGraph n F) (Z : Finset (Fin n)) (u : Fin n) : Prop :=
  ∃ v : Fin n, cutGraphAdj G Z u v

/-- A cut `Z` is connected (`G(Z)` is connected) iff it has at least one positive-weight crossing
edge and every two incident vertices are joined by a path in `cutGraphAdj G Z`. -/
def IsConnectedCut {n : ℕ} {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (G : WeightedGraph n F) (Z : Finset (Fin n)) : Prop :=
  (∃ u : Fin n, cutIncident G Z u) ∧
    ∀ u v : Fin n, cutIncident G Z u → cutIncident G Z v →
      Relation.ReflTransGen (cutGraphAdj G Z) u v

/-- **Lemma 35 (`lemma35_sep_cutDim_bound_and_connected_eq`):** Let `Z = leftShore n₀ n₁` be a
crossless non-star minimum cut of `G : WeightedGraph (n₀ + n₁) F` (`n₀ ≥ 2`, `n₁ ≥ 2`). Then:
1. `cutDim G ≤ cutDim (sepLeft G) + cutDim (sepRight G) - 1`;
2. If `Z` is connected (`IsConnectedCut G Z`), then
   `cutDim G = cutDim (sepLeft G) + cutDim (sepRight G) - 1`. -/
theorem lemma35_sep_cutDim_bound_and_connected_eq {n₀ n₁ : ℕ} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (hn₀ : 2 ≤ n₀) (hn₁ : 2 ≤ n₁)
    (G : WeightedGraph (n₀ + n₁) F)
    (hZ : IsCrosslessMinCut G (by omega) (leftShore n₀ n₁)) :
    cutDim G (by omega) ≤ cutDim (sepLeft G) (by omega) + cutDim (sepRight G) (by omega) - 1 ∧
      (IsConnectedCut G (leftShore n₀ n₁) →
        cutDim G (by omega) = cutDim (sepLeft G) (by omega) + cutDim (sepRight G) (by omega) - 1) := by
  have hn : 2 ≤ n₀ + n₁ := by omega
  let Z := leftShore n₀ n₁
  let S₀ : Submodule F (EdgeSlot (n₀ + n₁) → F) :=
    Submodule.span F ((sepHalfLeftCuts G hn).image (cutEdgeVec G) : Set (EdgeSlot (n₀ + n₁) → F))
  let S₁ : Submodule F (EdgeSlot (n₀ + n₁) → F) :=
    Submodule.span F ((sepHalfRightCuts G hn).image (cutEdgeVec G) : Set (EdgeSlot (n₀ + n₁) → F))
  have h34 := lemma34_sep_half_cutDim hn₀ hn₁ G hZ
  -- Since `Z` is crossless, every mincut shore `X` satisfies `X ⊆ Z`, `Z ⊆ X`, `X ⊆ Zᶜ`, or `Zᶜ ⊆ X`,
  -- so `minCutSpan G = S₀ ⊔ S₁`.
  have hsup : minCutSpan G hn = S₀ ⊔ S₁ := by
    apply le_antisymm
    · rw [minCutSpan, Submodule.span_le]
      intro v hv
      obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hv
      have hXmc := (Finset.mem_filter.mp hX).2
      have hncr : ¬SetsCross X Z := hZ.2 X hX
      have hcases : X ⊆ Z ∨ Z ⊆ X ∨ X ⊆ rightShore n₀ n₁ ∨ rightShore n₀ n₁ ⊆ X := by
        rw [rightShore_eq_sdiff_leftShore]
        by_contra hnone
        push Not at hnone
        obtain ⟨h1, h2, h3, h4⟩ := hnone
        have hX_sdiff_Z : (X \ Z).Nonempty := Finset.sdiff_nonempty.mpr h1
        have hZ_sdiff_X : (Z \ X).Nonempty := Finset.sdiff_nonempty.mpr h2
        have hX_inter_Z : (X ∩ Z).Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          apply h3; intro a ha
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ a,
            fun haZ => by have : a ∈ X ∩ Z := Finset.mem_inter.mpr ⟨ha, haZ⟩; rw [hempty] at this; simp at this⟩
        have hc_inter : ((Finset.univ \ X) ∩ (Finset.univ \ Z)).Nonempty := by
          obtain ⟨a, ha⟩ := Finset.sdiff_nonempty.mpr h4
          have haf := Finset.mem_sdiff.mp ha
          exact ⟨a, Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, haf.2⟩, haf.1⟩⟩
        exact hncr ⟨⟨hX_inter_Z, hX_sdiff_Z, hZ_sdiff_X⟩, hc_inter⟩
      rcases hcases with hsub | hsupZ | hsubR | hsupR
      · exact Submodule.mem_sup_left (Submodule.subset_span (Finset.mem_image.mpr
          ⟨X, Finset.mem_filter.mpr ⟨hX, hsub⟩, rfl⟩))
      · rw [← cutEdgeVec_sdiff_univ G X]
        have hsubR : Finset.univ \ X ⊆ rightShore n₀ n₁ := by
          rw [rightShore_eq_sdiff_leftShore]; intro a ha
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, fun haZ => (Finset.mem_sdiff.mp ha).2 (hsupZ haZ)⟩
        exact Submodule.mem_sup_right (Submodule.subset_span (Finset.mem_image.mpr
          ⟨Finset.univ \ X, Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, isMinCut_sdiff_univ G hn hXmc⟩, hsubR⟩, rfl⟩))
      · exact Submodule.mem_sup_right (Submodule.subset_span (Finset.mem_image.mpr
          ⟨X, Finset.mem_filter.mpr ⟨hX, hsubR⟩, rfl⟩))
      · rw [← cutEdgeVec_sdiff_univ G X]
        have hsubL : Finset.univ \ X ⊆ Z := by
          intro a ha
          by_contra hna
          have haR : a ∈ rightShore n₀ n₁ := by
            rw [rightShore_eq_sdiff_leftShore]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, hna⟩
          exact (Finset.mem_sdiff.mp ha).2 (hsupR haR)
        exact Submodule.mem_sup_left (Submodule.subset_span (Finset.mem_image.mpr
          ⟨Finset.univ \ X, Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, isMinCut_sdiff_univ G hn hXmc⟩, hsubL⟩, rfl⟩))
    · refine sup_le ?_ ?_
      · rw [Submodule.span_le]; intro v hv
        obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hv
        exact Submodule.subset_span (Finset.mem_image.mpr ⟨X, (Finset.mem_filter.mp hX).1, rfl⟩)
      · rw [Submodule.span_le]; intro v hv
        obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hv
        exact Submodule.subset_span (Finset.mem_image.mpr ⟨X, (Finset.mem_filter.mp hX).1, rfl⟩)
  have hZ_in_inf : cutEdgeVec G Z ∈ S₀ ⊓ S₁ := by
    refine ⟨Submodule.subset_span (Finset.mem_image.mpr
      ⟨Z, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ Z, hZ.1⟩, Finset.Subset.refl Z⟩, rfl⟩),
      ?_⟩
    have hZ_sdiff : cutEdgeVec G (rightShore n₀ n₁) = cutEdgeVec G Z := by
      rw [rightShore_eq_sdiff_leftShore, cutEdgeVec_sdiff_univ]
    rw [← hZ_sdiff]
    have hRmc : IsMinCut G hn (rightShore n₀ n₁) := by
      rw [rightShore_eq_sdiff_leftShore]; exact isMinCut_sdiff_univ G hn hZ.1
    exact Submodule.subset_span (Finset.mem_image.mpr
      ⟨rightShore n₀ n₁, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hRmc⟩, Finset.Subset.refl _⟩, rfl⟩)
  have hrank_eq : cutDim G hn + Module.finrank F (S₀ ⊓ S₁ : Submodule F (EdgeSlot (n₀ + n₁) → F)) =
      cutDim (sepLeft G) (by omega) + cutDim (sepRight G) (by omega) := by
    change Module.finrank F (minCutSpan G hn) +
      Module.finrank F (S₀ ⊓ S₁ : Submodule F (EdgeSlot (n₀ + n₁) → F)) =
      cutDim (sepLeft G) (by omega) + cutDim (sepRight G) (by omega)
    rw [hsup, Submodule.finrank_sup_add_finrank_inf_eq, h34.2.2.1, h34.2.2.2]
  constructor
  · by_cases hZ0 : cutEdgeVec G Z = 0
    · -- If `cutEdgeVec G Z = 0`, `minCutWeight G = 0`, so every mincut has `cutEdgeVec G X = 0` and `cutDim G = 0`.
      have hmc0 : minCutWeight G hn = 0 := by
        rw [← hZ.1.2]
        change cutWeight G Z = 0
        unfold cutWeight
        refine Finset.sum_eq_zero fun e _ => ?_
        have hve := congrFun hZ0 e
        dsimp only [cutEdgeVec, Pi.zero_apply] at hve
        by_cases hcr : edgeCrosses Z e
        · by_cases hw : 0 < G.w e
          · simp [hw, hcr] at hve
          · have h0 : G.w e = 0 := le_antisymm (not_lt.mp hw) (G.w_nonneg e)
            simp [hcr, h0]
        · simp [hcr]
      have hbot : minCutSpan G hn = ⊥ := by
        rw [eq_bot_iff, minCutSpan, Submodule.span_le]
        intro v hv
        obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hv
        have hXw : cutWeight G X = 0 := (Finset.mem_filter.mp hX).2.2.trans hmc0
        change cutEdgeVec G X = 0
        funext e
        dsimp only [cutEdgeVec]
        split_ifs with h
        · exfalso
          have ht := (Finset.sum_eq_zero_iff_of_nonneg (fun e' _ => by
            split_ifs; exact G.w_nonneg e'; exact le_rfl)).mp hXw e (Finset.mem_univ e)
          simp only [h.2, ↓reduceIte] at ht
          exact ne_of_gt h.1 ht
        · rfl
      have hdim0 : cutDim G hn = 0 := by unfold cutDim; rw [hbot, finrank_bot]
      omega
    · have hinf_ge1 : 1 ≤ Module.finrank F (S₀ ⊓ S₁ : Submodule F (EdgeSlot (n₀ + n₁) → F)) := by
        have hpos : 0 < Module.finrank F (S₀ ⊓ S₁ : Submodule F (EdgeSlot (n₀ + n₁) → F)) :=
          Module.finrank_pos_iff_exists_ne_zero.mpr
            ⟨⟨cutEdgeVec G Z, hZ_in_inf⟩, fun h => hZ0 (congrArg Subtype.val h)⟩
        omega
      omega
  · -- Connectedness case: show `S₀ ⊓ S₁ = F ∙ cutEdgeVec G Z`, so `finrank (S₀ ⊓ S₁) = 1`.
    intro hconn
    obtain ⟨⟨u₀, v₀, hne0, hw0, hcr0⟩, hpath_conn⟩ := hconn
    have hZ_ne0 : cutEdgeVec G Z ≠ 0 := by
      intro h0
      have hv := congrFun h0 (mkEdge u₀ v₀ hne0)
      simp [cutEdgeVec, hw0, Z, hcr0] at hv
    have hinf_eq : (S₀ ⊓ S₁ : Submodule F (EdgeSlot (n₀ + n₁) → F)) =
        Submodule.span F {cutEdgeVec G Z} := by
      apply le_antisymm
      · intro w ⟨hwS0, hwS1⟩
        -- For every `w ∈ S₀`, `w` vanishes on `E(X₁)` and depends on `Z`-edges only through the left endpoint.
        have hw0_props : ∃ f₀ : Fin (n₀ + n₁) → F,
            (∀ e : EdgeSlot (n₀ + n₁), ¬(0 < G.w e) → w e = 0) ∧
            (∀ e : EdgeSlot (n₀ + n₁), n₀ ≤ e.val.1.val → w e = 0) ∧
            (∀ e : EdgeSlot (n₀ + n₁), 0 < G.w e → e.val.1.val < n₀ → n₀ ≤ e.val.2.val →
              w e = f₀ e.val.1) := by
          clear hwS1
          induction hwS0 using Submodule.span_induction with
          | mem x hx =>
              obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hx
              have hAsub : A ⊆ Z := (Finset.mem_filter.mp hA).2
              refine ⟨fun u => if u ∈ A then 1 else 0, ?_, ?_, ?_⟩
              · intro e hnw; simp [cutEdgeVec, hnw]
              · intro e hge
                have h2ge : n₀ ≤ e.val.2.val := by have := e.property; omega
                have hn1 : e.val.1 ∉ A := fun h => by
                  have := (Finset.mem_filter.mp (hAsub h)).2; omega
                have hn2 : e.val.2 ∉ A := fun h => by
                  have := (Finset.mem_filter.mp (hAsub h)).2; omega
                simp [cutEdgeVec, edgeCrosses, hn1, hn2]
              · intro e hw _ h2ge
                have hn2 : e.val.2 ∉ A := fun h => by
                  have := (Finset.mem_filter.mp (hAsub h)).2; omega
                simp [cutEdgeVec, edgeCrosses, hw, hn2]
          | zero =>
              exact ⟨fun _ => 0, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩
          | add x y _ _ hx hy =>
              obtain ⟨fx, hx1, hx2, hx3⟩ := hx
              obtain ⟨fy, hy1, hy2, hy3⟩ := hy
              exact ⟨fx + fy, fun e h => by simp [hx1 e h, hy1 e h],
                fun e h => by simp [hx2 e h, hy2 e h],
                fun e h1 h2 h3 => by simp [hx3 e h1 h2 h3, hy3 e h1 h2 h3]⟩
          | smul c x _ hx =>
              obtain ⟨fx, hx1, hx2, hx3⟩ := hx
              exact ⟨c • fx, fun e h => by simp [hx1 e h],
                fun e h => by simp [hx2 e h],
                fun e h1 h2 h3 => by simp [hx3 e h1 h2 h3]⟩
        have hw1_props : ∃ f₁ : Fin (n₀ + n₁) → F,
            (∀ e : EdgeSlot (n₀ + n₁), e.val.2.val < n₀ → w e = 0) ∧
            (∀ e : EdgeSlot (n₀ + n₁), 0 < G.w e → e.val.1.val < n₀ → n₀ ≤ e.val.2.val →
              w e = f₁ e.val.2) := by
          clear hwS0 hw0_props
          induction hwS1 using Submodule.span_induction with
          | mem x hx =>
              obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hx
              have hBsub : B ⊆ rightShore n₀ n₁ := (Finset.mem_filter.mp hB).2
              refine ⟨fun u => if u ∈ B then 1 else 0, ?_, ?_⟩
              · intro e hlt2
                have hlt1 : e.val.1.val < n₀ := lt_trans e.property hlt2
                have hn1 : e.val.1 ∉ B := fun h => by
                  have := (Finset.mem_filter.mp (hBsub h)).2; omega
                have hn2 : e.val.2 ∉ B := fun h => by
                  have := (Finset.mem_filter.mp (hBsub h)).2; omega
                simp [cutEdgeVec, edgeCrosses, hn1, hn2]
              · intro e hw h1lt _
                have hn1 : e.val.1 ∉ B := fun h => by
                  have := (Finset.mem_filter.mp (hBsub h)).2; omega
                simp [cutEdgeVec, edgeCrosses, hw, hn1]
          | zero =>
              exact ⟨fun _ => 0, fun _ _ => rfl, fun _ _ _ _ => rfl⟩
          | add x y _ _ hx hy =>
              obtain ⟨fx, hx1, hx2⟩ := hx
              obtain ⟨fy, hy1, hy2⟩ := hy
              exact ⟨fx + fy, fun e h => by simp [hx1 e h, hy1 e h],
                fun e h1 h2 h3 => by simp [hx2 e h1 h2 h3, hy2 e h1 h2 h3]⟩
          | smul c x _ hx =>
              obtain ⟨fx, hx1, hx2⟩ := hx
              exact ⟨c • fx, fun e h => by simp [hx1 e h],
                fun e h1 h2 h3 => by simp [hx2 e h1 h2 h3]⟩
        obtain ⟨f₀, hwnot, hwR0, hwZ0⟩ := hw0_props
        obtain ⟨f₁, hwL0, hwZ1⟩ := hw1_props
        let g : Fin (n₀ + n₁) → F := fun u => if u.val < n₀ then f₀ u else f₁ u
        have hstep_g : ∀ u v : Fin (n₀ + n₁), cutGraphAdj G Z u v → g u = g v := by
          rintro u v ⟨huv, hwe, hcre⟩
          rw [edgeCrosses_mkEdge] at hcre
          simp only [Z, leftShore, Finset.mem_filter, Finset.mem_univ, true_and] at hcre
          by_cases hu : u.val < n₀
          · have hv : ¬(v.val < n₀) := fun h => hcre (by simp [hu, h])
            have hlt : u < v := by show u.val < v.val; omega
            have hmk : mkEdge u v huv = ⟨(u, v), hlt⟩ := by unfold mkEdge; simp [hlt]
            rw [hmk] at hwe
            have h1 := hwZ0 ⟨(u, v), hlt⟩ hwe hu (by dsimp; omega)
            have h2 := hwZ1 ⟨(u, v), hlt⟩ hwe hu (by dsimp; omega)
            simp [g, hu, hv, h1.symm.trans h2]
          · have hv : v.val < n₀ := by by_contra hvn; exact hcre (by simp [hu, hvn])
            have hlt : v < u := by show v.val < u.val; omega
            have hmk : mkEdge u v huv = ⟨(v, u), hlt⟩ := by
              rw [mkEdge_symm]; unfold mkEdge; simp [hlt]
            rw [hmk] at hwe
            have h1 := hwZ0 ⟨(v, u), hlt⟩ hwe hv (by dsimp; omega)
            have h2 := hwZ1 ⟨(v, u), hlt⟩ hwe hv (by dsimp; omega)
            simp [g, hu, hv, h2.symm.trans h1]
        have hpath_g : ∀ u v : Fin (n₀ + n₁),
            Relation.ReflTransGen (cutGraphAdj G Z) u v → g u = g v := by
          intro u v hr
          induction hr with
          | refl => rfl
          | tail _ hstep ih => exact ih.trans (hstep_g _ _ hstep)
        have hconst_g : ∀ u : Fin (n₀ + n₁), cutIncident G Z u → g u = g u₀ :=
          fun u hu => hpath_g u u₀ (hpath_conn u u₀ hu ⟨v₀, hne0, hw0, hcr0⟩)
        have hw_eq : w = (g u₀) • cutEdgeVec G Z := by
          funext e
          simp only [Pi.smul_apply, smul_eq_mul, cutEdgeVec]
          by_cases hwe : 0 < G.w e
          · simp only [hwe, true_and]
            by_cases h2 : e.val.2.val < n₀
            · have h1 : e.val.1.val < n₀ := lt_trans e.property h2
              have hncr : ¬edgeCrosses Z e := by simp [edgeCrosses, Z, leftShore, h1, h2]
              simp [hncr, hwL0 e h2]
            · by_cases h1 : e.val.1.val < n₀
              · have hcr : edgeCrosses Z e := by simp [edgeCrosses, Z, leftShore, h1, h2]
                have hinc : cutIncident G Z e.val.1 :=
                  ⟨e.val.2, ne_of_lt e.property, by rwa [mkEdge_eta], by rwa [mkEdge_eta]⟩
                have hg := hconst_g e.val.1 hinc
                simp only [g, h1, ↓reduceIte] at hg
                simp only [hcr, ↓reduceIte, mul_one]
                exact (hwZ0 e hwe h1 (by omega)).trans hg
              · have hncr : ¬edgeCrosses Z e := by simp [edgeCrosses, Z, leftShore, h1, h2]
                simp [hncr, hwR0 e (by omega)]
          · simp [hwe, hwnot e hwe]
        rw [hw_eq]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
      · rw [Submodule.span_le, Set.singleton_subset_iff]; exact hZ_in_inf
    have hinf_dim : Module.finrank F (S₀ ⊓ S₁ : Submodule F (EdgeSlot (n₀ + n₁) → F)) = 1 := by
      rw [hinf_eq, finrank_span_singleton hZ_ne0]
    omega

end PNP.LLSZ21DirectUnionAndSeparationCore
