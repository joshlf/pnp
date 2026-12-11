/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AKK19KruskalAndCliqueNetworksCore

/-!
# AKK '19 Module 2D-2: Kruskal Wired-Core Evaluation & Parametric `arXiv Lemma 5.10(i)/(ii)`

This module completes the Kruskal-operator tensor-network upper bounds from Section 5.6 of:

- **Per Austrin, Petteri Kaski, & Kaie Kubjas**, *"Tensor Network Complexity of Multilinear Maps"*,
  *10th Innovations in Theoretical Computer Science Conference (ITCS 2019)*, LIPIcs Vol. 124,
  Art. 7, pp. 7:1–7:21 (2019), `https://doi.org/10.4230/LIPIcs.ITCS.2019.7`; full version
  `arXiv:1712.09630v3` (2018), `https://doi.org/10.48550/arXiv.1712.09630`.

## Main Verified Results (Zero Black-Boxes, Zero `Spec`s)

1. Exact evaluation of `kruskalWiredCore` (`kruskalWiredCore_eval`).
2. Batched socket contraction (`contractKruskalSockets`) and rectangular-MatMul reduction
   (`bundledKruskalMap_cost_le_of_rectMatMul`).
3. Parametric `arXiv Lemma 5.10(i)` (`bundledKruskalMap_cost_le_tall`) and `arXiv Lemma 5.10(ii)`
   (`bundledKruskalMap_cost_le_wide`) for all `1 ≤ ℓ`, `1 ≤ k`, `1 ≤ m`, and any rank-`d` `q × q`
   matrix-multiplication decomposition.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.AKK19KruskalAndCliqueContractionCore

open scoped BigOperators
open PNP.GraphBranchWidthAndTreeWidthCore
open PNP.HK71BilinearTensorRankCore
open PNP.AKK19HypergraphTensorNetworkCore
open PNP.AKK19SocketedMultilinearNetworkCore
open PNP.AKK19ParametricMatMulYatesRyserCore
open PNP.AKK19ComposableTensorNetworkCore
open PNP.AKK19BranchwidthEvalHelpersCore
open PNP.AKK19BranchwidthHomomorphismContractionCore
open PNP.AKK19KruskalAndCliqueNetworksCore

/-- Wiring mode set `M_wire = D_mm.boundary \ embedModes A.outSocket` for `kruskalWiredCore`. -/
private def kruskalWireModes {R : Type} [CommRing R] {ℓ q k m p sL sI sR : Nat}
    (hℓ : 2 ≤ ℓ) (hq1 : 1 ≤ q)
    (hpL : p + sL = ((ℓ + 1) / 2) * k) (hpR : p + sR = ((ℓ + 1) / 2) * k)
    (R_mm : (batchBilinearMap ((matMulSocketMap R q q q hq1 hq1 hq1).kroneckerPow p) q hq1 sL sI sR).Realization) :
    Finset (BundledKruskalMode ℓ k m ⊕ Nat) :=
  let A := bundledKruskalMap R ℓ q hq1 k m
  let ι := kruskalRectEmbed (ℓ := ℓ) (k := k) (m := m) (p := p) (sL := sL) (sI := sI) (sR := sR) hℓ hpL hpR
  let hLen := kruskalRectEmbed_len (m := m) (sI := sI) hℓ hq1 hpL hpR R_mm.auxLen_pos
  (reindexModesNet R_mm.core ι hLen).boundary \ embedModes A.outSocket

/-- Internal mode set `M_mm_int = D_mm.modes \ D_mm.boundary` for `kruskalWiredCore`. -/
private def kruskalMmIntModes {R : Type} [CommRing R] {ℓ q k m p sL sI sR : Nat}
    (hℓ : 2 ≤ ℓ) (hq1 : 1 ≤ q)
    (hpL : p + sL = ((ℓ + 1) / 2) * k) (hpR : p + sR = ((ℓ + 1) / 2) * k)
    (R_mm : (batchBilinearMap ((matMulSocketMap R q q q hq1 hq1 hq1).kroneckerPow p) q hq1 sL sI sR).Realization) :
    Finset (BundledKruskalMode ℓ k m ⊕ Nat) :=
  let ι := kruskalRectEmbed (ℓ := ℓ) (k := k) (m := m) (p := p) (sL := sL) (sI := sI) (sR := sR) hℓ hpL hpR
  let hLen := kruskalRectEmbed_len (m := m) (sI := sI) hℓ hq1 hpL hpR R_mm.auxLen_pos
  let D_mm := reindexModesNet R_mm.core ι hLen
  D_mm.modes \ D_mm.boundary

/-- Mode-set classification for `kruskalWiredCore`: splits `core.modes \ core.boundary` into
disjoint `kruskalMmIntModes` and `kruskalWireModes`, and characterizes all `mod 6` tags and lengths. -/
private theorem kruskalWireModes_props {R : Type} [CommRing R] {ℓ q k m p sL sI sR : Nat}
    (hℓ : 2 ≤ ℓ) (hq1 : 1 ≤ q)
    (hpL : p + sL = ((ℓ + 1) / 2) * k) (hpI : p + sI = m) (hpR : p + sR = ((ℓ + 1) / 2) * k)
    (R_mm : (batchBilinearMap ((matMulSocketMap R q q q hq1 hq1 hq1).kroneckerPow p) q hq1 sL sI sR).Realization) :
    let J := constModeTyping (BundledKruskalMode ℓ k m) q hq1
    let J_ext := J.extendNat (kruskalRectAuxLen q R_mm.auxLen) (kruskalRectAuxLen_pos hq1 R_mm.auxLen_pos)
    let M_mm := kruskalMmIntModes hℓ hq1 hpL hpR R_mm
    let M_w := kruskalWireModes hℓ hq1 hpL hpR R_mm
    let core := kruskalWiredCore hℓ hq1 hpL hpI hpR R_mm
    (∀ e ∈ M_w, ∃ u : Nat, e = Sum.inr u) ∧
    (∀ e ∈ M_mm, ∃ n : Nat, e = kruskalAuxMode n) ∧
    Disjoint M_mm M_w ∧
    core.modes \ core.boundary = M_mm ∪ M_w ∧
    (∀ t < ((ℓ + 1) / 2) * k, kruskalBLMode (ℓ := ℓ) (k := k) (m := m) t ∈ M_w) ∧
    (∀ t < m, kruskalBIMode (ℓ := ℓ) (k := k) (m := m) t ∈ M_w) ∧
    (∀ t < m, kruskalCIMode (ℓ := ℓ) (k := k) (m := m) t ∈ M_w) ∧
    (∀ t < ((ℓ + 1) / 2) * k, kruskalCRMode (ℓ := ℓ) (k := k) (m := m) t ∈ M_w) ∧
    (∀ c, ℓ < 2 * ((ℓ + 1) / 2) → c < k → kruskalOutPadMode (ℓ := ℓ) (k := k) (m := m) c ∈ M_w) ∧
    (∀ u : Nat, (Sum.inr u : BundledKruskalMode ℓ k m ⊕ Nat) ∈ M_w →
      (u % 6 = 0 ∧ ℓ < 2 * ((ℓ + 1) / 2) ∧ u / 6 < k) ∨
      (u % 6 = 1 ∧ u / 6 < ((ℓ + 1) / 2) * k) ∨
      (u % 6 = 2 ∧ u / 6 < m) ∨
      (u % 6 = 3 ∧ u / 6 < m) ∨
      (u % 6 = 4 ∧ u / 6 < ((ℓ + 1) / 2) * k)) ∧
    (∀ e ∈ M_w, J_ext.len e = q) := by
  intro J J_ext M_mm M_w core
  let A := bundledKruskalMap R ℓ q hq1 k m
  let A_rect := batchBilinearMap ((matMulSocketMap R q q q hq1 hq1 hq1).kroneckerPow p) q hq1 sL sI sR
  let ι := kruskalRectEmbed (ℓ := ℓ) (k := k) (m := m) (p := p) (sL := sL) (sI := sI) (sR := sR) hℓ hpL hpR
  let hLen := kruskalRectEmbed_len (m := m) (sI := sI) hℓ hq1 hpL hpR R_mm.auxLen_pos
  let D_mm := reindexModesNet R_mm.core ι hLen
  have hDmmBnd : D_mm.boundary = (embedModes A_rect.allModes).map ι := by
    change R_mm.core.boundary.map ι = _; rw [R_mm.core_boundary]
  have hIn := kruskalRectEmbed_in (R := R) hℓ hq1 hpL hpI hpR
  have hOut := kruskalRectEmbed_out (R := R) (m := m) (sI := sI) hℓ hq1 hpL hpR
  have hWireInr : ∀ e ∈ M_w, ∃ u : Nat, e = Sum.inr u := by
    intro e he
    obtain ⟨heB, heNO⟩ := Finset.mem_sdiff.mp he
    change e ∈ D_mm.boundary at heB; rw [hDmmBnd] at heB
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp heB
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hx
    rcases Finset.mem_union.mp hb with hbIn | hbOut
    · obtain ⟨s, _, hs⟩ := Finset.mem_biUnion.mp hbIn
      fin_cases s
      · have h0 : ι (Sum.inl b) ∈ (embedModes (A_rect.inSockets 0)).map ι :=
          Finset.mem_map_of_mem ι ((mem_embedModes _ _).mpr hs)
        rw [hIn.1] at h0
        rcases Finset.mem_union.mp h0 with h1 | h2
        · obtain ⟨t, _, hEq⟩ := Finset.mem_image.mp h1; exact ⟨6 * t + 1, hEq.symm⟩
        · obtain ⟨t, _, hEq⟩ := Finset.mem_image.mp h2; exact ⟨6 * t + 2, hEq.symm⟩
      · have h1 : ι (Sum.inl b) ∈ (embedModes (A_rect.inSockets 1)).map ι :=
          Finset.mem_map_of_mem ι ((mem_embedModes _ _).mpr hs)
        rw [hIn.2] at h1
        rcases Finset.mem_union.mp h1 with h2 | h3
        · obtain ⟨t, _, hEq⟩ := Finset.mem_image.mp h2; exact ⟨6 * t + 4, hEq.symm⟩
        · obtain ⟨t, _, hEq⟩ := Finset.mem_image.mp h3; exact ⟨6 * t + 3, hEq.symm⟩
    · have h0 : ι (Sum.inl b) ∈ (embedModes A_rect.outSocket).map ι :=
        Finset.mem_map_of_mem ι ((mem_embedModes _ _).mpr hbOut)
      rw [hOut] at h0
      rcases Finset.mem_union.mp h0 with hO | hP
      · exact False.elim (heNO hO)
      · split_ifs at hP with hOdd
        · obtain ⟨c, _, hEq⟩ := Finset.mem_image.mp hP; exact ⟨6 * c, hEq.symm⟩
        · exact False.elim (Finset.notMem_empty _ hP)
  have hMmIntInr : ∀ e ∈ M_mm, ∃ n : Nat, e = kruskalAuxMode n := by
    intro e he
    obtain ⟨heM, heNB⟩ := Finset.mem_sdiff.mp he
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp heM
    cases x with
    | inl b =>
        exfalso; apply heNB; change ι (Sum.inl b) ∈ D_mm.boundary; rw [hDmmBnd]
        exact Finset.mem_map_of_mem ι ((mem_embedModes _ _).mpr (rectMatMul_mem_allModes hq1 b))
    | inr n => exact ⟨n, rfl⟩
  have hDisjM : Disjoint M_mm M_w :=
    Finset.disjoint_left.mpr fun e h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have hIntEq : core.modes \ core.boundary = M_mm ∪ M_w := by
    ext e
    change e ∈ (D_mm.modes ∪ embedModes A.allModes) \ embedModes A.allModes ↔ e ∈ M_mm ∪ M_w
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hD | hA, hNA⟩
      · by_cases hB : e ∈ D_mm.boundary
        · exact Or.inr (Finset.mem_sdiff.mpr
            ⟨hB, fun hO => hNA (Finset.map_subset_map.mpr Finset.subset_union_right hO)⟩)
        · exact Or.inl (Finset.mem_sdiff.mpr ⟨hD, hB⟩)
      · exact False.elim (hNA hA)
    · rintro (hM | hW)
      · obtain ⟨n, rfl⟩ := hMmIntInr e hM
        refine ⟨Or.inl (Finset.mem_sdiff.mp hM).1, fun hA => ?_⟩
        obtain ⟨_, _, hEq⟩ := Finset.mem_map.mp hA; cases hEq
      · obtain ⟨u, rfl⟩ := hWireInr e hW
        refine ⟨Or.inl (D_mm.boundary_sub (Finset.mem_sdiff.mp hW).1), fun hA => ?_⟩
        obtain ⟨_, _, hEq⟩ := Finset.mem_map.mp hA; cases hEq
  have hSub0 : (embedModes (A_rect.inSockets 0)).map ι ⊆ D_mm.boundary := hDmmBnd.symm ▸
    Finset.map_subset_map.mpr (Finset.map_subset_map.mpr fun e he =>
      Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, he⟩))
  have hSub1 : (embedModes (A_rect.inSockets 1)).map ι ⊆ D_mm.boundary := hDmmBnd.symm ▸
    Finset.map_subset_map.mpr (Finset.map_subset_map.mpr fun e he =>
      Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨1, Finset.mem_univ _, he⟩))
  have hSubO : (embedModes A_rect.outSocket).map ι ⊆ D_mm.boundary := hDmmBnd.symm ▸
    Finset.map_subset_map.mpr (Finset.map_subset_map.mpr Finset.subset_union_right)
  have hNO : ∀ u : Nat, (Sum.inr u : BundledKruskalMode ℓ k m ⊕ Nat) ∉ embedModes A.outSocket :=
    fun _ hO => by obtain ⟨_, _, hEq⟩ := Finset.mem_map.mp hO; cases hEq
  have hWireBounds : ∀ u : Nat, (Sum.inr u : BundledKruskalMode ℓ k m ⊕ Nat) ∈ M_w →
      (u % 6 = 0 ∧ ℓ < 2 * ((ℓ + 1) / 2) ∧ u / 6 < k) ∨
      (u % 6 = 1 ∧ u / 6 < ((ℓ + 1) / 2) * k) ∨
      (u % 6 = 2 ∧ u / 6 < m) ∨
      (u % 6 = 3 ∧ u / 6 < m) ∨
      (u % 6 = 4 ∧ u / 6 < ((ℓ + 1) / 2) * k) := by
    intro u hu
    have huB : (Sum.inr u : BundledKruskalMode ℓ k m ⊕ Nat) ∈ D_mm.boundary := (Finset.mem_sdiff.mp hu).1
    rw [hDmmBnd] at huB
    obtain ⟨x, hx, hEq⟩ := Finset.mem_map.mp huB
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hx
    rcases Finset.mem_union.mp hb with hbIn | hbOut
    · obtain ⟨s, _, hs⟩ := Finset.mem_biUnion.mp hbIn
      fin_cases s
      · have h0 : (Sum.inr u : BundledKruskalMode ℓ k m ⊕ Nat) ∈ (embedModes (A_rect.inSockets 0)).map ι :=
          hEq ▸ Finset.mem_map_of_mem ι ((mem_embedModes _ _).mpr hs)
        rw [hIn.1] at h0
        rcases Finset.mem_union.mp h0 with h1 | h2
        · obtain ⟨t, ht, htEq⟩ := Finset.mem_image.mp h1
          simp only [kruskalBLMode, Sum.inr.injEq] at htEq
          exact Or.inr (Or.inl ⟨by omega, by have := Finset.mem_range.mp ht; omega⟩)
        · obtain ⟨t, ht, htEq⟩ := Finset.mem_image.mp h2
          simp only [kruskalBIMode, Sum.inr.injEq] at htEq
          exact Or.inr (Or.inr (Or.inl ⟨by omega, by have := Finset.mem_range.mp ht; omega⟩))
      · have h1 : (Sum.inr u : BundledKruskalMode ℓ k m ⊕ Nat) ∈ (embedModes (A_rect.inSockets 1)).map ι :=
          hEq ▸ Finset.mem_map_of_mem ι ((mem_embedModes _ _).mpr hs)
        rw [hIn.2] at h1
        rcases Finset.mem_union.mp h1 with h2 | h3
        · obtain ⟨t, ht, htEq⟩ := Finset.mem_image.mp h2
          simp only [kruskalCRMode, Sum.inr.injEq] at htEq
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by have := Finset.mem_range.mp ht; omega⟩)))
        · obtain ⟨t, ht, htEq⟩ := Finset.mem_image.mp h3
          simp only [kruskalCIMode, Sum.inr.injEq] at htEq
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by have := Finset.mem_range.mp ht; omega⟩)))
    · have h0 : (Sum.inr u : BundledKruskalMode ℓ k m ⊕ Nat) ∈ (embedModes A_rect.outSocket).map ι :=
        hEq ▸ Finset.mem_map_of_mem ι ((mem_embedModes _ _).mpr hbOut)
      rw [hOut] at h0
      rcases Finset.mem_union.mp h0 with hO | hP
      · obtain ⟨_, _, hEqO⟩ := Finset.mem_map.mp hO; cases hEqO
      · split_ifs at hP with hOdd
        · obtain ⟨c, hc, hcEq⟩ := Finset.mem_image.mp hP
          simp only [kruskalOutPadMode, Sum.inr.injEq] at hcEq
          exact Or.inl ⟨by omega, hOdd, by have := Finset.mem_range.mp hc; omega⟩
        · exact False.elim (Finset.notMem_empty _ hP)
  refine ⟨hWireInr, hMmIntInr, hDisjM, hIntEq, ?_, ?_, ?_, ?_, ?_, hWireBounds, ?_⟩
  · intro t ht; exact Finset.mem_sdiff.mpr ⟨hSub0 (hIn.1.symm ▸ Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_range.mpr ht))), hNO _⟩
  · intro t ht; exact Finset.mem_sdiff.mpr ⟨hSub0 (hIn.1.symm ▸ Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_range.mpr ht))), hNO _⟩
  · intro t ht; exact Finset.mem_sdiff.mpr ⟨hSub1 (hIn.2.symm ▸ Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_range.mpr ht))), hNO _⟩
  · intro t ht; exact Finset.mem_sdiff.mpr ⟨hSub1 (hIn.2.symm ▸ Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_range.mpr ht))), hNO _⟩
  · intro c hOdd hc
    refine Finset.mem_sdiff.mpr ⟨hSubO ?_, hNO _⟩
    rw [hOut]; refine Finset.mem_union_right _ ?_
    simp only [hOdd, ↓reduceIte]; exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hc)
  · intro e he
    obtain ⟨u, rfl⟩ := hWireInr e he
    have hNe5 : u % 6 ≠ 5 := by
      rcases hWireBounds u he with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩ | ⟨h4, _⟩ <;> omega
    change kruskalRectAuxLen q R_mm.auxLen u = q
    unfold kruskalRectAuxLen; simp only [hNe5, ↓reduceIte]

/-- Boundary assignment on `D_mm.boundary` built from Kruskal boundary `p_b` and wiring assignment `j_w`. -/
private def kruskalDmmPos {R : Type} [CommRing R] {ℓ q k m p sL sI sR : Nat}
    (hℓ : 2 ≤ ℓ) (hq1 : 1 ≤ q)
    (hpL : p + sL = ((ℓ + 1) / 2) * k) (hpR : p + sR = ((ℓ + 1) / 2) * k)
    (R_mm : (batchBilinearMap ((matMulSocketMap R q q q hq1 hq1 hq1).kroneckerPow p) q hq1 sL sI sR).Realization)
    (p_b : ModePos ((constModeTyping (BundledKruskalMode ℓ k m) q hq1).extendNat
      (kruskalRectAuxLen q R_mm.auxLen) (kruskalRectAuxLen_pos hq1 R_mm.auxLen_pos))
      (embedModes (bundledKruskalMap R ℓ q hq1 k m).allModes))
    (j_w : ModePos ((constModeTyping (BundledKruskalMode ℓ k m) q hq1).extendNat
      (kruskalRectAuxLen q R_mm.auxLen) (kruskalRectAuxLen_pos hq1 R_mm.auxLen_pos))
      (kruskalWireModes hℓ hq1 hpL hpR R_mm)) :
    ModePos ((constModeTyping (BundledKruskalMode ℓ k m) q hq1).extendNat
      (kruskalRectAuxLen q R_mm.auxLen) (kruskalRectAuxLen_pos hq1 R_mm.auxLen_pos))
      (reindexModesNet R_mm.core (kruskalRectEmbed (m := m) hℓ hpL hpR)
        (kruskalRectEmbed_len (m := m) (sI := sI) hℓ hq1 hpL hpR R_mm.auxLen_pos)).boundary :=
  fun ⟨e, he⟩ =>
    if ho : e ∈ embedModes (bundledKruskalMap R ℓ q hq1 k m).outSocket then
      p_b ⟨e, Finset.map_subset_map.mpr Finset.subset_union_right ho⟩
    else
      j_w ⟨e, Finset.mem_sdiff.mpr ⟨he, ho⟩⟩

/-- Wiring-plus-rectangle satisfaction predicate on `j_w : ModePos J_ext (kruskalWireModes ...)`. -/
private def kruskalWireSat {R : Type} [CommRing R] {ℓ q k m p sL sI sR : Nat}
    (hℓ : 2 ≤ ℓ) (hq1 : 1 ≤ q)
    (hpL : p + sL = ((ℓ + 1) / 2) * k) (hpI : p + sI = m) (hpR : p + sR = ((ℓ + 1) / 2) * k)
    (R_mm : (batchBilinearMap ((matMulSocketMap R q q q hq1 hq1 hq1).kroneckerPow p) q hq1 sL sI sR).Realization)
    (j : ModePos (constModeTyping (BundledKruskalMode ℓ k m) q hq1)
      (bundledKruskalMap R ℓ q hq1 k m).allModes)
    (j_w : ModePos ((constModeTyping (BundledKruskalMode ℓ k m) q hq1).extendNat
      (kruskalRectAuxLen q R_mm.auxLen) (kruskalRectAuxLen_pos hq1 R_mm.auxLen_pos))
      (kruskalWireModes hℓ hq1 hpL hpR R_mm)) : Prop :=
  let A := bundledKruskalMap R ℓ q hq1 k m
  let A_rect := batchBilinearMap ((matMulSocketMap R q q q hq1 hq1 hq1).kroneckerPow p) q hq1 sL sI sR
  let ι := kruskalRectEmbed (ℓ := ℓ) (k := k) (m := m) (p := p) (sL := sL) (sI := sI) (sR := sR) hℓ hpL hpR
  let J := constModeTyping (BundledKruskalMode ℓ k m) q hq1
  let p_b := (embedModePos J (kruskalRectAuxLen q R_mm.auxLen)
    (kruskalRectAuxLen_pos hq1 R_mm.auxLen_pos)).symm j
  let p_mm := kruskalDmmPos hℓ hq1 hpL hpR R_mm p_b j_w
  let hProps := kruskalWireModes_props hℓ hq1 hpL hpI hpR R_mm
  let h := (ℓ + 1) / 2
  (∀ (s : Fin ℓ) (c : Fin k),
    (j ⟨.rowIn s c, Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _,
      Finset.mem_union_left _ (Finset.mem_image_of_mem (BundledKruskalMode.rowIn s) (Finset.mem_univ c))⟩)⟩).1 =
    if hs : s.1 < h then
      (j_w ⟨kruskalBLMode (s.1 * k + c.1), hProps.2.2.2.2.1 _ (by
        have : (s.1 + 1) * k ≤ h * k := Nat.mul_le_mul_right k hs
        calc s.1 * k + c.1 < s.1 * k + k := Nat.add_lt_add_left c.2 _
          _ = (s.1 + 1) * k := by ring
          _ ≤ h * k := this)⟩).1
    else
      (j_w ⟨kruskalCRMode ((s.1 - h) * k + c.1), hProps.2.2.2.2.2.2.2.1 _ (by
        have hSub : s.1 - h < h := by have := s.2; omega
        have : (s.1 - h + 1) * k ≤ h * k := Nat.mul_le_mul_right k hSub
        calc (s.1 - h) * k + c.1 < (s.1 - h) * k + k := Nat.add_lt_add_left c.2 _
          _ = (s.1 - h + 1) * k := by ring
          _ ≤ h * k := this)⟩).1) ∧
  (∀ (s : Fin ℓ) (i : Fin m),
    (j ⟨.colIn s i, Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _,
      Finset.mem_union_right _ (Finset.mem_image_of_mem (BundledKruskalMode.colIn s) (Finset.mem_univ i))⟩)⟩).1 =
    if s.1 < h then (j_w ⟨kruskalBIMode i.1, hProps.2.2.2.2.2.1 i.1 i.2⟩).1
    else (j_w ⟨kruskalCIMode i.1, hProps.2.2.2.2.2.2.1 i.1 i.2⟩).1) ∧
  (ℓ < 2 * h → ∀ c : Fin k,
    (j_w ⟨kruskalCRMode ((h - 1) * k + c.1), hProps.2.2.2.2.2.2.2.1 _ (by
      have h1h : (h - 1 + 1) * k = h * k := by congr 1; omega
      calc (h - 1) * k + c.1 < (h - 1) * k + k := Nat.add_lt_add_left c.2 _
        _ = (h - 1 + 1) * k := by ring
        _ = h * k := h1h)⟩).1 = 0) ∧
  (∀ (t : Nat) (ht : t < h * k),
    (j_w ⟨kruskalBLMode t, hProps.2.2.2.2.1 t ht⟩).1 =
    (p_mm ⟨kruskalLeftOutMap hℓ t ht, by
      have hOut := kruskalRectEmbed_out (R := R) (m := m) (sI := sI) hℓ hq1 hpL hpR
      change _ ∈ R_mm.core.boundary.map ι
      rw [R_mm.core_boundary]
      have hSub : (embedModes A_rect.outSocket).map ι ⊆ (embedModes A_rect.allModes).map ι :=
        Finset.map_subset_map.mpr (Finset.map_subset_map.mpr Finset.subset_union_right)
      exact hSub (hOut.symm ▸ Finset.mem_union_left _ ((mem_embedModes A.outSocket _).mpr
        (Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)))⟩).1) ∧
  (∀ (t : Nat) (ht : t < m),
    (j_w ⟨kruskalBIMode t, hProps.2.2.2.2.2.1 t ht⟩).1 =
    (j_w ⟨kruskalCIMode t, hProps.2.2.2.2.2.2.1 t ht⟩).1) ∧
  (∀ (t : Nat) (ht : t < h * k),
    (j_w ⟨kruskalCRMode t, hProps.2.2.2.2.2.2.2.1 t ht⟩).1 =
    (p_mm ⟨kruskalRightOutMap t ht, by
      have hOut := kruskalRectEmbed_out (R := R) (m := m) (sI := sI) hℓ hq1 hpL hpR
      change _ ∈ R_mm.core.boundary.map ι
      rw [R_mm.core_boundary]
      have hSub : (embedModes A_rect.outSocket).map ι ⊆ (embedModes A_rect.allModes).map ι :=
        Finset.map_subset_map.mpr (Finset.map_subset_map.mpr Finset.subset_union_right)
      apply hSub; rw [hOut]
      have hk : 0 < k := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at ht; omega
      have hDiv : t / k < (ℓ + 1) / 2 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      unfold kruskalRightOutMap; by_cases hr : (ℓ + 1) / 2 + t / k < ℓ
      · simp only [hr, ↓reduceDIte]
        exact Finset.mem_union_left _ ((mem_embedModes A.outSocket _).mpr
          (Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩))
      · simp only [hr, ↓reduceDIte]; refine Finset.mem_union_right _ ?_
        have hOdd : ℓ < 2 * ((ℓ + 1) / 2) := by omega
        simp only [hOdd, ↓reduceIte]; exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.mod_lt t hk))⟩).1)

/-- Mode assignment on a wiring vertex `u ∈ kruskalWireVerts ℓ k m off` induced by boundary `p_b`
and wiring assignment `j_w`. -/
private def kruskalWireArg {R : Type} [CommRing R] {ℓ q k m p sL sI sR : Nat}
    (hℓ : 2 ≤ ℓ) (hq1 : 1 ≤ q)
    (hpL : p + sL = ((ℓ + 1) / 2) * k) (hpI : p + sI = m) (hpR : p + sR = ((ℓ + 1) / 2) * k)
    (R_mm : (batchBilinearMap ((matMulSocketMap R q q q hq1 hq1 hq1).kroneckerPow p) q hq1 sL sI sR).Realization)
    (p_b : ModePos ((constModeTyping (BundledKruskalMode ℓ k m) q hq1).extendNat
      (kruskalRectAuxLen q R_mm.auxLen) (kruskalRectAuxLen_pos hq1 R_mm.auxLen_pos))
      (embedModes (bundledKruskalMap R ℓ q hq1 k m).allModes))
    (j_w : ModePos ((constModeTyping (BundledKruskalMode ℓ k m) q hq1).extendNat
      (kruskalRectAuxLen q R_mm.auxLen) (kruskalRectAuxLen_pos hq1 R_mm.auxLen_pos))
      (kruskalWireModes hℓ hq1 hpL hpR R_mm))
    (u : Nat) (huW : u ∈ kruskalWireVerts ℓ k m R_mm.core.freshVert) :
    ModePos ((constModeTyping (BundledKruskalMode ℓ k m) q hq1).extendNat
      (kruskalRectAuxLen q R_mm.auxLen) (kruskalRectAuxLen_pos hq1 R_mm.auxLen_pos))
      ((kruskalWiredCore hℓ hq1 hpL hpI hpR R_mm).inc u) :=
  let ι := kruskalRectEmbed (ℓ := ℓ) (k := k) (m := m) (p := p) (sL := sL) (sI := sI) (sR := sR) hℓ hpL hpR
  let hLen := kruskalRectEmbed_len (m := m) (sI := sI) hℓ hq1 hpL hpR R_mm.auxLen_pos
  let D_mm := reindexModesNet R_mm.core ι hLen
  fun ⟨e, he⟩ =>
    if hb : e ∈ embedModes (bundledKruskalMap R ℓ q hq1 k m).allModes then p_b ⟨e, hb⟩
    else j_w ⟨e, by
      have huND : u ∉ D_mm.verts := fun huD => by
        have h1 := R_mm.core.lt_freshVert huD; have h2 := (Finset.mem_Ico.mp huW).1; omega
      have hSub := kruskalWireInc_sub (R := R) (q := q) (p := p) (sL := sL) (sI := sI) (sR := sR)
        (off := R_mm.core.freshVert) hℓ hq1 hpL hpI hpR u
      change e ∈ if u ∈ D_mm.verts then D_mm.inc u else kruskalWireInc ℓ k m R_mm.core.freshVert u at he
      simp only [huND, ↓reduceIte] at he
      rcases Finset.mem_union.mp (hSub he) with hD | hA
      · let A_rect := batchBilinearMap ((matMulSocketMap R q q q hq1 hq1 hq1).kroneckerPow p) q hq1 sL sI sR
        have hDmmBnd : D_mm.boundary = (embedModes A_rect.allModes).map ι := by
          change R_mm.core.boundary.map ι = _; rw [R_mm.core_boundary]
        exact Finset.mem_sdiff.mpr ⟨hDmmBnd.symm ▸ hD,
          fun hO => hb (Finset.map_subset_map.mpr Finset.subset_union_right hO)⟩
      · exact False.elim (hb hA)⟩

/-- Step 1a of `kruskalWiredCore_eval`: factors `core.evalTensor` over `kruskalWireModes` and
evaluates the inner `R_mm.core` sum to `A_rect.coeff`. -/
private theorem kruskalWiredCore_eval_factor {R : Type} [CommRing R] {ℓ q k m p sL sI sR : Nat}
    (hℓ : 2 ≤ ℓ) (hq1 : 1 ≤ q)
    (hpL : p + sL = ((ℓ + 1) / 2) * k) (hpI : p + sI = m) (hpR : p + sR = ((ℓ + 1) / 2) * k)
    (R_mm : (batchBilinearMap ((matMulSocketMap R q q q hq1 hq1 hq1).kroneckerPow p) q hq1 sL sI sR).Realization)
    (j : ModePos (constModeTyping (BundledKruskalMode ℓ k m) q hq1)
      (bundledKruskalMap R ℓ q hq1 k m).allModes) :
    let A := bundledKruskalMap R ℓ q hq1 k m
    let A_rect := batchBilinearMap ((matMulSocketMap R q q q hq1 hq1 hq1).kroneckerPow p) q hq1 sL sI sR
    let J := constModeTyping (BundledKruskalMode ℓ k m) q hq1
    let core := kruskalWiredCore hℓ hq1 hpL hpI hpR R_mm
    let p_b := (embedModePos J (kruskalRectAuxLen q R_mm.auxLen)
      (kruskalRectAuxLen_pos hq1 R_mm.auxLen_pos)).symm j
    let ι := kruskalRectEmbed (ℓ := ℓ) (k := k) (m := m) (p := p) (sL := sL) (sI := sI) (sR := sR) hℓ hpL hpR
    let hLen := kruskalRectEmbed_len (m := m) (sI := sI) hℓ hq1 hpL hpR R_mm.auxLen_pos
    core.evalTensor ((equivPosOfEq (rfl : core.boundary = embedModes A.allModes)).symm p_b) =
    ∑ j_w : ModePos (J.extendNat (kruskalRectAuxLen q R_mm.auxLen)
        (kruskalRectAuxLen_pos hq1 R_mm.auxLen_pos)) (kruskalWireModes hℓ hq1 hpL hpR R_mm),
      (∏ u ∈ (kruskalWireVerts ℓ k m R_mm.core.freshVert).attach,
        core.tensor u.1 (kruskalWireArg hℓ hq1 hpL hpI hpR R_mm p_b j_w u.1 u.2)) *
      A_rect.coeff (fun ⟨e, he⟩ => Fin.cast (hLen (Sum.inl e))
        (kruskalDmmPos hℓ hq1 hpL hpR R_mm p_b j_w
          ⟨ι (Sum.inl e), by
            change _ ∈ R_mm.core.boundary.map ι; rw [R_mm.core_boundary]
            exact Finset.mem_map_of_mem ι ((mem_embedModes _ _).mpr he)⟩)) := by
  intro A A_rect J core p_b ι hLen
  let auxLen := kruskalRectAuxLen q R_mm.auxLen
  let hAux := kruskalRectAuxLen_pos hq1 R_mm.auxLen_pos
  let J_ext := J.extendNat auxLen hAux
  let D_mm := reindexModesNet R_mm.core ι hLen
  let off := R_mm.core.freshVert
  let M_mm := kruskalMmIntModes (m := m) hℓ hq1 hpL hpR R_mm
  let M_w := kruskalWireModes (m := m) hℓ hq1 hpL hpR R_mm
  have hProps := kruskalWireModes_props hℓ hq1 hpL hpI hpR R_mm
  have hWireInr := hProps.1
  have hMmIntInr := hProps.2.1
  have hDisjM := hProps.2.2.1
  have hIntEq := hProps.2.2.2.1
  have hDmmBnd : D_mm.boundary = (embedModes A_rect.allModes).map ι := by
    change R_mm.core.boundary.map ι = _; rw [R_mm.core_boundary]
  have hDisjV : Disjoint D_mm.verts (kruskalWireVerts ℓ k m off) := by
    refine Finset.disjoint_left.mpr fun u huD huW => ?_
    have h1 := R_mm.core.lt_freshVert huD
    have h2 := (Finset.mem_Ico.mp huW).1; omega
  let toPair : ModePos J_ext (core.modes \ core.boundary) → ModePos J_ext M_w × ModePos J_ext M_mm :=
    fun j_int => (resPos (hIntEq.symm ▸ Finset.subset_union_right) j_int,
                  resPos (hIntEq.symm ▸ Finset.subset_union_left) j_int)
  let fromPair : ModePos J_ext M_w × ModePos J_ext M_mm → ModePos J_ext (core.modes \ core.boundary) :=
    fun ⟨j_w, j_m⟩ => gluePos (by rw [hIntEq, Finset.union_comm]) j_w j_m
  let ePair : ModePos J_ext (core.modes \ core.boundary) ≃ ModePos J_ext M_w × ModePos J_ext M_mm :=
    { toFun := toPair, invFun := fromPair
      left_inv := fun j_int => by
        funext ⟨e, he⟩; dsimp only [toPair, fromPair, gluePos, resPos]
        by_cases hw : e ∈ M_w <;> simp only [hw, ↓reduceDIte]
      right_inv := fun ⟨j_w, j_m⟩ => by
        ext ⟨e, he⟩
        · dsimp only [toPair, fromPair, resPos, gluePos]; simp only [he, ↓reduceDIte]
        · dsimp only [toPair, fromPair, resPos, gluePos]
          have hnw : e ∉ M_w := Finset.disjoint_left.mp hDisjM he
          simp only [hnw, ↓reduceDIte] }
  have hInner : ∀ j_w : ModePos J_ext M_w,
      (∑ j_m : ModePos J_ext M_mm,
        ∏ u ∈ D_mm.verts, core.tensor u
          (gluePos (core.inc_sub_boundary_union_sdiff u) p_b (fromPair (j_w, j_m)))) =
      A_rect.coeff (fun ⟨e, he⟩ => Fin.cast (hLen (Sum.inl e))
        (kruskalDmmPos hℓ hq1 hpL hpR R_mm p_b j_w
          ⟨ι (Sum.inl e), hDmmBnd.symm ▸ Finset.mem_map_of_mem ι ((mem_embedModes _ _).mpr he)⟩)) := by
    intro j_w
    have hEqEval : (∑ j_m : ModePos J_ext M_mm,
        ∏ u ∈ D_mm.verts, core.tensor u
          (gluePos (core.inc_sub_boundary_union_sdiff u) p_b (fromPair (j_w, j_m)))) =
        D_mm.evalTensor (kruskalDmmPos hℓ hq1 hpL hpR R_mm p_b j_w) := by
      unfold HyperTensorNet.evalTensor
      refine Finset.sum_congr rfl fun j_m _ => Finset.prod_congr rfl fun u hu => ?_
      change (if huD : u ∈ D_mm.verts then D_mm.tensor u _ else _) = _
      simp only [hu, ↓reduceDIte]
      congr 1; funext ⟨e, he⟩; simp only [gluePos]
      by_cases hb : e ∈ D_mm.boundary
      · simp only [hb, ↓reduceDIte, kruskalDmmPos]
        by_cases ho : e ∈ embedModes (bundledKruskalMap R ℓ q hq1 k m).outSocket
        · have heA : e ∈ core.boundary := Finset.map_subset_map.mpr Finset.subset_union_right ho
          simp only [ho, heA, ↓reduceDIte]; rfl
        · have heW : e ∈ M_w := Finset.mem_sdiff.mpr ⟨hb, ho⟩
          have heNA : e ∉ core.boundary := by
            obtain ⟨u₀, rfl⟩ := hWireInr e heW
            intro hA; obtain ⟨_, _, hEq⟩ := Finset.mem_map.mp hA; cases hEq
          simp only [ho, heNA, ↓reduceDIte, fromPair, gluePos, heW]
      · have heM : e ∈ M_mm := Finset.mem_sdiff.mpr ⟨D_mm.inc_sub u hu he, hb⟩
        have heNA : e ∉ core.boundary := by
          obtain ⟨n, rfl⟩ := hMmIntInr e heM
          intro hA; obtain ⟨_, _, hEq⟩ := Finset.mem_map.mp hA; cases hEq
        have heNW : e ∉ M_w := Finset.disjoint_left.mp hDisjM heM
        simp only [hb, heNA, ↓reduceDIte, fromPair, gluePos, heNW]; rfl
    rw [hEqEval, reindexModesNet_evalTensor]
    have hEqRmm := R_mm.core_eval (fun ⟨e, he⟩ => Fin.cast (hLen (Sum.inl e))
      (kruskalDmmPos hℓ hq1 hpL hpR R_mm p_b j_w
        ⟨ι (Sum.inl e), hDmmBnd.symm ▸ Finset.mem_map_of_mem ι ((mem_embedModes _ _).mpr he)⟩))
    rw [← hEqRmm]; congr 1; funext ⟨x, hx⟩
    have hxB : x ∈ embedModes A_rect.allModes := R_mm.core_boundary ▸ hx
    obtain ⟨e, he, hEq⟩ := Finset.mem_map.mp hxB
    change Sum.inl e = x at hEq; subst hEq
    apply Fin.ext
    simp only [Fin.val_cast, equivPosOfEq, Equiv.coe_fn_symm_mk, resPos, embedModePos_symm_inl]
    exact (Fin.val_cast _ _).symm
  unfold HyperTensorNet.evalTensor
  change (∑ j_int : ModePos J_ext (core.modes \ core.boundary),
      ∏ u ∈ core.verts, core.tensor u
        (gluePos (core.inc_sub_boundary_union_sdiff u) p_b j_int)) = _
  rw [Fintype.sum_equiv ePair _ (fun p_wm =>
      ∏ u ∈ core.verts, core.tensor u
        (gluePos (core.inc_sub_boundary_union_sdiff u) p_b (fromPair p_wm)))
      (fun j_int => by have hInv : fromPair (ePair j_int) = j_int := ePair.left_inv j_int; rw [hInv])]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j_w _ => ?_
  rw [← hInner j_w, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j_m _ => ?_
  change (∏ u ∈ D_mm.verts ∪ kruskalWireVerts ℓ k m off, _) = _
  rw [Finset.prod_union hDisjV, mul_comm]; congr 1
  rw [← Finset.prod_attach (kruskalWireVerts ℓ k m off)]
  refine Finset.prod_congr rfl fun u _ => ?_
  congr 1; funext ⟨e, he⟩; simp only [gluePos, kruskalWireArg]
  by_cases hb : e ∈ embedModes (bundledKruskalMap R ℓ q hq1 k m).allModes
  · have hb' : e ∈ core.boundary := hb
    simp only [hb, hb', ↓reduceDIte]; rfl
  · have hb' : e ∉ core.boundary := hb
    have huND : u.1 ∉ D_mm.verts := Finset.disjoint_right.mp hDisjV u.2
    have hSub := kruskalWireInc_sub (R := R) (q := q) (p := p) (sL := sL) (sI := sI) (sR := sR)
      (off := off) hℓ hq1 hpL hpI hpR u.1
    have heW : e ∈ M_w := by
      change e ∈ if u.1 ∈ D_mm.verts then D_mm.inc u.1 else kruskalWireInc ℓ k m off u.1 at he
      simp only [huND, ↓reduceIte] at he
      rcases Finset.mem_union.mp (hSub he) with hD | hA
      · exact Finset.mem_sdiff.mpr ⟨hDmmBnd.symm ▸ hD,
          fun hO => hb (Finset.map_subset_map.mpr Finset.subset_union_right hO)⟩
      · exact False.elim (hb hA)
    simp only [hb, hb', ↓reduceDIte, fromPair, gluePos, heW]

/-- Step 1b of `kruskalWiredCore_eval`: collapses each `j_w` summand in `kruskalWiredCore_eval_factor`
to `if kruskalWireSat ... j_w then 1 else 0`. -/
private theorem kruskalWiredCore_eval_sum {R : Type} [CommRing R] {ℓ q k m p sL sI sR : Nat}
    (hℓ : 2 ≤ ℓ) (hq1 : 1 ≤ q)
    (hpL : p + sL = ((ℓ + 1) / 2) * k) (hpI : p + sI = m) (hpR : p + sR = ((ℓ + 1) / 2) * k)
    (R_mm : (batchBilinearMap ((matMulSocketMap R q q q hq1 hq1 hq1).kroneckerPow p) q hq1 sL sI sR).Realization)
    (j : ModePos (constModeTyping (BundledKruskalMode ℓ k m) q hq1)
      (bundledKruskalMap R ℓ q hq1 k m).allModes) :
    let A := bundledKruskalMap R ℓ q hq1 k m
    let J := constModeTyping (BundledKruskalMode ℓ k m) q hq1
    let core := kruskalWiredCore hℓ hq1 hpL hpI hpR R_mm
    letI : DecidablePred (kruskalWireSat hℓ hq1 hpL hpI hpR R_mm j) := fun _ => Classical.propDecidable _
    core.evalTensor ((equivPosOfEq (rfl : core.boundary = embedModes A.allModes)).symm
      ((embedModePos J (kruskalRectAuxLen q R_mm.auxLen)
        (kruskalRectAuxLen_pos hq1 R_mm.auxLen_pos)).symm j)) =
    ∑ j_w : ModePos (J.extendNat (kruskalRectAuxLen q R_mm.auxLen)
        (kruskalRectAuxLen_pos hq1 R_mm.auxLen_pos)) (kruskalWireModes hℓ hq1 hpL hpR R_mm),
      if kruskalWireSat hℓ hq1 hpL hpI hpR R_mm j j_w then 1 else 0 := by
  intro A J core
  rw [kruskalWiredCore_eval_factor hℓ hq1 hpL hpI hpR R_mm j]
  refine Finset.sum_congr rfl fun j_w _ => ?_
  let A_rect := batchBilinearMap ((matMulSocketMap R q q q hq1 hq1 hq1).kroneckerPow p) q hq1 sL sI sR
  let ι := kruskalRectEmbed (ℓ := ℓ) (k := k) (m := m) (p := p) (sL := sL) (sI := sI) (sR := sR) hℓ hpL hpR
  let auxLen := kruskalRectAuxLen q R_mm.auxLen
  let hAux := kruskalRectAuxLen_pos hq1 R_mm.auxLen_pos
  let J_ext := J.extendNat auxLen hAux
  let hLen := kruskalRectEmbed_len (m := m) (sI := sI) hℓ hq1 hpL hpR R_mm.auxLen_pos
  let D_mm := reindexModesNet R_mm.core ι hLen
  let off := R_mm.core.freshVert
  let h := (ℓ + 1) / 2
  let offPad := off + ℓ * (k + m)
  let M_w := kruskalWireModes (m := m) hℓ hq1 hpL hpR R_mm
  have hProps := kruskalWireModes_props hℓ hq1 hpL hpI hpR R_mm
  have hMemBL := hProps.2.2.2.2.1
  have hMemBI := hProps.2.2.2.2.2.1
  have hMemCI := hProps.2.2.2.2.2.2.1
  have hMemCR := hProps.2.2.2.2.2.2.2.1
  have hDmmBnd : D_mm.boundary = (embedModes A_rect.allModes).map ι := by
    change R_mm.core.boundary.map ι = _; rw [R_mm.core_boundary]
  let p_b : ModePos J_ext (embedModes A.allModes) := (embedModePos J auxLen hAux).symm j
  have hDisjV : Disjoint D_mm.verts (kruskalWireVerts ℓ k m off) := by
    refine Finset.disjoint_left.mpr fun u huD huW => ?_
    have h1 := R_mm.core.lt_freshVert huD
    have h2 := (Finset.mem_Ico.mp huW).1; omega
  -- Evaluate `A_rect.coeff` via `kruskalRect_coeff_eq`.
  let p_b2 : ModePos J_ext ((embedModes A_rect.allModes).map ι) :=
    fun ⟨e, he⟩ => kruskalDmmPos hℓ hq1 hpL hpR R_mm p_b j_w ⟨e, hDmmBnd.symm ▸ he⟩
  have hMemLO : ∀ (t : Nat) (ht : t < ((ℓ + 1) / 2) * k),
      kruskalLeftOutMap (ℓ := ℓ) (k := k) (m := m) hℓ t ht ∈ D_mm.boundary := fun t ht => by
    have hOut := kruskalRectEmbed_out (R := R) (m := m) (sI := sI) hℓ hq1 hpL hpR
    rw [hDmmBnd]
    have hSub : (embedModes A_rect.outSocket).map ι ⊆ (embedModes A_rect.allModes).map ι :=
      Finset.map_subset_map.mpr (Finset.map_subset_map.mpr Finset.subset_union_right)
    exact hSub (hOut.symm ▸ Finset.mem_union_left _ ((mem_embedModes A.outSocket _).mpr
      (Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)))
  have hMemRO : ∀ (t : Nat) (ht : t < ((ℓ + 1) / 2) * k),
      kruskalRightOutMap (ℓ := ℓ) (k := k) (m := m) t ht ∈ D_mm.boundary := fun t ht => by
    have hOut := kruskalRectEmbed_out (R := R) (m := m) (sI := sI) hℓ hq1 hpL hpR
    rw [hDmmBnd]
    have hSub : (embedModes A_rect.outSocket).map ι ⊆ (embedModes A_rect.allModes).map ι :=
      Finset.map_subset_map.mpr (Finset.map_subset_map.mpr Finset.subset_union_right)
    apply hSub; rw [hOut]
    have hk : 0 < k := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at ht; omega
    have hDiv : t / k < (ℓ + 1) / 2 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    unfold kruskalRightOutMap; by_cases hr : (ℓ + 1) / 2 + t / k < ℓ
    · simp only [hr, ↓reduceDIte]
      exact Finset.mem_union_left _ ((mem_embedModes A.outSocket _).mpr
        (Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩))
    · simp only [hr, ↓reduceDIte]; refine Finset.mem_union_right _ ?_
      have hOdd : ℓ < 2 * ((ℓ + 1) / 2) := by omega
      simp only [hOdd, ↓reduceIte]; exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.mod_lt t hk))
  have hRectEq : A_rect.coeff (fun ⟨e, he⟩ => Fin.cast (hLen (Sum.inl e))
      (kruskalDmmPos hℓ hq1 hpL hpR R_mm p_b j_w
        ⟨ι (Sum.inl e), hDmmBnd.symm ▸ Finset.mem_map_of_mem ι ((mem_embedModes _ _).mpr he)⟩)) =
      if (∀ (t : Nat) (ht : t < ((ℓ + 1) / 2) * k),
            (j_w ⟨kruskalBLMode t, hMemBL t ht⟩).1 =
            (kruskalDmmPos hℓ hq1 hpL hpR R_mm p_b j_w ⟨kruskalLeftOutMap hℓ t ht, hMemLO t ht⟩).1) ∧
         (∀ (t : Nat) (ht : t < m),
            (j_w ⟨kruskalBIMode t, hMemBI t ht⟩).1 = (j_w ⟨kruskalCIMode t, hMemCI t ht⟩).1) ∧
         (∀ (t : Nat) (ht : t < ((ℓ + 1) / 2) * k),
            (j_w ⟨kruskalCRMode t, hMemCR t ht⟩).1 =
            (kruskalDmmPos hℓ hq1 hpL hpR R_mm p_b j_w ⟨kruskalRightOutMap t ht, hMemRO t ht⟩).1)
      then 1 else 0 := by
    have hC := kruskalRect_coeff_eq (R := R) hℓ hq1 hpL hpI hpR R_mm.auxLen_pos p_b2
    have hNO : ∀ u : Nat, (Sum.inr u : BundledKruskalMode ℓ k m ⊕ Nat) ∉
        embedModes (bundledKruskalMap R ℓ q hq1 k m).outSocket :=
      fun _ hO => by obtain ⟨_, _, hEq⟩ := Finset.mem_map.mp hO; cases hEq
    change A_rect.coeff (fun ⟨e, he⟩ => Fin.cast (hLen (Sum.inl e))
      (p_b2 ⟨ι (Sum.inl e), Finset.mem_map_of_mem ι ((mem_embedModes _ _).mpr he)⟩)) = _
    rw [hC]
    refine if_congr ⟨fun hR => ⟨?_, ?_, ?_⟩, fun hR => ⟨?_, ?_, ?_⟩⟩ rfl rfl
    · intro t ht; have h0 := hR.1 t ht; dsimp only [p_b2, kruskalDmmPos] at h0
      simp only [kruskalBLMode, hNO, ↓reduceDIte] at h0; exact h0
    · intro t ht; have h0 := hR.2.1 t ht; dsimp only [p_b2, kruskalDmmPos] at h0
      simp only [kruskalBIMode, kruskalCIMode, hNO, ↓reduceDIte] at h0; exact h0
    · intro t ht; have h0 := hR.2.2 t ht; dsimp only [p_b2, kruskalDmmPos] at h0
      simp only [kruskalCRMode, hNO, ↓reduceDIte] at h0; exact h0
    · intro t ht; have h0 := hR.1 t ht; dsimp only [p_b2, kruskalDmmPos]
      simp only [kruskalBLMode, hNO, ↓reduceDIte]; exact h0
    · intro t ht; have h0 := hR.2.1 t ht; dsimp only [p_b2, kruskalDmmPos]
      simp only [kruskalBIMode, kruskalCIMode, hNO, ↓reduceDIte]; exact h0
    · intro t ht; have h0 := hR.2.2 t ht; dsimp only [p_b2, kruskalDmmPos]
      simp only [kruskalCRMode, hNO, ↓reduceDIte]; exact h0
  -- Evaluate `∏ u ∈ kruskalWireVerts.attach, core.tensor u.1 (wireArg u.1 u.2)` via `prod_ite_one_zero`.
  let Q_u : { u // u ∈ kruskalWireVerts ℓ k m off } → Prop := fun u =>
    if h1 : off ≤ u.1 ∧ u.1 < off + ℓ * (k + m) then
      have hkm : 0 < k + m := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at h1; omega
      let s := (u.1 - off) / (k + m)
      have hs : s < ℓ := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
      let i := (u.1 - off) % (k + m)
      have hi : i < k + m := Nat.mod_lt _ hkm
      if hik : i < k then
        (j ⟨.rowIn ⟨s, hs⟩ ⟨i, hik⟩, Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _,
          Finset.mem_union_left _ (Finset.mem_image_of_mem (BundledKruskalMode.rowIn _) (Finset.mem_univ _))⟩)⟩).1 =
        if hsh : s < h then
          (j_w ⟨kruskalBLMode (s * k + i), hMemBL _ (by
            have : (s + 1) * k ≤ h * k := Nat.mul_le_mul_right k hsh
            calc s * k + i < s * k + k := Nat.add_lt_add_left hik _
              _ = (s + 1) * k := by ring
              _ ≤ h * k := this)⟩).1
        else
          (j_w ⟨kruskalCRMode ((s - h) * k + i), hMemCR _ (by
            have hSub : s - h < h := by omega
            have : (s - h + 1) * k ≤ h * k := Nat.mul_le_mul_right k hSub
            calc (s - h) * k + i < (s - h) * k + k := Nat.add_lt_add_left hik _
              _ = (s - h + 1) * k := by ring
              _ ≤ h * k := this)⟩).1
      else
        (j ⟨.colIn ⟨s, hs⟩ ⟨i - k, by omega⟩, Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _,
          Finset.mem_union_right _ (Finset.mem_image_of_mem (BundledKruskalMode.colIn _) (Finset.mem_univ _))⟩)⟩).1 =
        if s < h then (j_w ⟨kruskalBIMode (i - k), hMemBI _ (by omega)⟩).1
        else (j_w ⟨kruskalCIMode (i - k), hMemCI _ (by omega)⟩).1
    else if h2 : ℓ < 2 * h ∧ offPad ≤ u.1 ∧ u.1 < offPad + k then
      (j_w ⟨kruskalCRMode ((h - 1) * k + (u.1 - offPad)), hMemCR _ (by
        have hc : u.1 - offPad < k := by omega
        have h1h : (h - 1 + 1) * k = h * k := by congr 1; omega
        calc (h - 1) * k + (u.1 - offPad) < (h - 1) * k + k := Nat.add_lt_add_left hc _
          _ = (h - 1 + 1) * k := by ring
          _ = h * k := h1h)⟩).1 = 0
    else True
  classical
  have hCastJw : ∀ {e₁ e₂ : BundledKruskalMode ℓ k m ⊕ Nat} (he₁ : e₁ ∈ M_w) (he₂ : e₂ ∈ M_w),
      e₁ = e₂ → (j_w ⟨e₁, he₁⟩).1 = (j_w ⟨e₂, he₂⟩).1 := by rintro _ _ _ _ rfl; rfl
  have hEachW : ∀ u ∈ (kruskalWireVerts ℓ k m off).attach,
      core.tensor u.1 (kruskalWireArg hℓ hq1 hpL hpI hpR R_mm p_b j_w u.1 u.2) = if Q_u u then 1 else 0 := by
    intro u _
    have huND : u.1 ∉ D_mm.verts := Finset.disjoint_right.mp hDisjV u.2
    have hNA : ∀ n : Nat, (Sum.inr n : BundledKruskalMode ℓ k m ⊕ Nat) ∉
        embedModes (bundledKruskalMap R ℓ q hq1 k m).allModes :=
      fun _ hA => by obtain ⟨_, _, hEq⟩ := Finset.mem_map.mp hA; cases hEq
    dsimp only [core, kruskalWiredCore, Q_u, kruskalWireArg, h, offPad, off]
    have huND' : u.1 ∉ (reindexModesNet R_mm.core (kruskalRectEmbed (m := m) hℓ hpL hpR)
        (kruskalRectEmbed_len (m := m) (sI := sI) hℓ hq1 hpL hpR R_mm.auxLen_pos)).verts := huND
    by_cases h1 : R_mm.core.freshVert ≤ u.1 ∧ u.1 < R_mm.core.freshVert + ℓ * (k + m)
    · simp only [huND', ↓reduceDIte, h1, and_true]
      by_cases hik : (u.1 - R_mm.core.freshVert) % (k + m) < k
      · simp only [hik, ↓reduceDIte]
        have hInR : ∀ (s : Fin ℓ) (c : Fin k),
            (Sum.inl (BundledKruskalMode.rowIn s c) : BundledKruskalMode ℓ k m ⊕ Nat) ∈
            embedModes (bundledKruskalMap R ℓ q hq1 k m).allModes := fun s c =>
          (mem_embedModes _ _).mpr (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _,
            Finset.mem_union_left _ (Finset.mem_image_of_mem (BundledKruskalMode.rowIn s) (Finset.mem_univ c))⟩))
        by_cases hsh : (u.1 - R_mm.core.freshVert) / (k + m) < (ℓ + 1) / 2
        · simp only [hsh, ↓reduceIte, ↓reduceDIte, hInR, kruskalBLMode, hNA, p_b]
          rw [embedModePos_symm_inl]; refine if_congr (Eq.to_iff ?_) rfl rfl; congr 1
          exact hCastJw _ _ (by simp only [hsh, ↓reduceIte, kruskalBLMode])
        · simp only [hsh, ↓reduceIte, ↓reduceDIte, hInR, kruskalCRMode, hNA, p_b]
          rw [embedModePos_symm_inl]; refine if_congr (Eq.to_iff ?_) rfl rfl; congr 1
          exact hCastJw _ _ (by simp only [hsh, ↓reduceIte, kruskalCRMode])
      · simp only [hik, ↓reduceDIte]
        have hInC : ∀ (s : Fin ℓ) (i : Fin m),
            (Sum.inl (BundledKruskalMode.colIn s i) : BundledKruskalMode ℓ k m ⊕ Nat) ∈
            embedModes (bundledKruskalMap R ℓ q hq1 k m).allModes := fun s i =>
          (mem_embedModes _ _).mpr (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _,
            Finset.mem_union_right _ (Finset.mem_image_of_mem (BundledKruskalMode.colIn s) (Finset.mem_univ i))⟩))
        by_cases hsh : (u.1 - R_mm.core.freshVert) / (k + m) < (ℓ + 1) / 2
        · simp only [hsh, ↓reduceIte, ↓reduceDIte, hInC, kruskalBIMode, hNA, p_b]
          rw [embedModePos_symm_inl]; refine if_congr (Eq.to_iff ?_) rfl rfl; congr 1
          exact hCastJw _ _ (by simp only [hsh, ↓reduceIte, kruskalBIMode])
        · simp only [hsh, ↓reduceIte, ↓reduceDIte, hInC, kruskalCIMode, hNA, p_b]
          rw [embedModePos_symm_inl]; refine if_congr (Eq.to_iff ?_) rfl rfl; congr 1
          exact hCastJw _ _ (by simp only [hsh, ↓reduceIte, kruskalCIMode])
    · by_cases h2 : ℓ < 2 * ((ℓ + 1) / 2) ∧ R_mm.core.freshVert + ℓ * (k + m) ≤ u.1 ∧
          u.1 < R_mm.core.freshVert + ℓ * (k + m) + k
      · simp only [huND', ↓reduceDIte, h1, h2, and_true, kruskalCRMode, hNA]
      · have h3 : ℓ < 2 * ((ℓ + 1) / 2) ∧ R_mm.core.freshVert + ℓ * (k + m) + k ≤ u.1 ∧
            u.1 < R_mm.core.freshVert + ℓ * (k + m) + 2 * k := by
          have huI := Finset.mem_Ico.mp u.2
          by_cases hOdd : ℓ < 2 * ((ℓ + 1) / 2)
          · simp only [hOdd, ↓reduceIte] at huI; dsimp only [off] at huI; omega
          · simp only [hOdd, ↓reduceIte, add_zero] at huI; dsimp only [off] at huI; exact False.elim (h1 huI)
        have h2' : ¬(R_mm.core.freshVert + ℓ * (k + m) ≤ u.1 ∧ u.1 < R_mm.core.freshVert + ℓ * (k + m) + k) :=
          fun h0 => h2 ⟨h3.1, h0⟩
        simp only [huND', ↓reduceDIte, h1, h2, h2', h3, and_false, and_true, ↓reduceIte]
  rw [Finset.prod_congr rfl hEachW, prod_ite_one_zero, hRectEq]
  have hMulIte : ∀ (P₁ P₂ : Prop) [Decidable P₁] [Decidable P₂],
      (if P₁ then (1 : R) else 0) * (if P₂ then 1 else 0) = if P₁ ∧ P₂ then 1 else 0 :=
    fun P₁ P₂ _ _ => by by_cases h1 : P₁ <;> by_cases h2 : P₂ <;> simp [h1, h2]
  rw [hMulIte]
  split_ifs with hLHS hRHS1 hRHS2
  · rfl
  · exfalso; apply hRHS1
    rcases hLHS with ⟨hWAll, hR⟩
    refine ⟨fun s c => ?_, fun s i => ?_, fun hOdd c => ?_, hR.1, hR.2.1, hR.2.2⟩
    · have hkm : 0 < k + m := by have := c.2; omega
      let u := off + s.1 * (k + m) + c.1
      have huLt : u < off + ℓ * (k + m) := by
        have h1 : (s.1 + 1) * (k + m) ≤ ℓ * (k + m) := Nat.mul_le_mul_right (k + m) s.2
        have h2 : s.1 * (k + m) + c.1 < (s.1 + 1) * (k + m) := by
          calc s.1 * (k + m) + c.1 < s.1 * (k + m) + (k + m) := Nat.add_lt_add_left (by have := c.2; omega) _
            _ = (s.1 + 1) * (k + m) := by ring
        omega
      have huW : u ∈ kruskalWireVerts ℓ k m off := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hq := hWAll ⟨u, huW⟩ (Finset.mem_attach _ _)
      dsimp only [Q_u] at hq
      have h1 : off ≤ u ∧ u < off + ℓ * (k + m) := ⟨by omega, huLt⟩
      have hSub : u - off = s.1 * (k + m) + c.1 := by omega
      have hDiv : (u - off) / (k + m) = s.1 := by
        rw [hSub, Nat.mul_comm s.1 (k + m), Nat.mul_add_div hkm, Nat.div_eq_of_lt (by have := c.2; omega), add_zero]
      have hMod : (u - off) % (k + m) = c.1 := by
        rw [hSub, Nat.mul_comm s.1 (k + m), Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := c.2; omega)]
      have hik : (u - off) % (k + m) < k := by rw [hMod]; exact c.2
      simp only [h1, and_true, hik, ↓reduceDIte] at hq
      have hCastJ : ∀ (s' : Fin ℓ) (c' : Fin k), s' = s → c' = c →
          (j ⟨.rowIn s' c', Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨s', Finset.mem_univ _,
            Finset.mem_union_left _ (Finset.mem_image_of_mem (BundledKruskalMode.rowIn s') (Finset.mem_univ c'))⟩)⟩).1 =
          (j ⟨.rowIn s c, Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _,
            Finset.mem_union_left _
              (Finset.mem_image_of_mem (BundledKruskalMode.rowIn s) (Finset.mem_univ c))⟩)⟩).1 := by
        rintro _ _ rfl rfl; rfl
      rw [hCastJ _ _ (Fin.ext hDiv) (Fin.ext hMod)] at hq
      by_cases hsh : s.1 < (ℓ + 1) / 2
      · have hsh' : (u - off) / (k + m) < h := by rw [hDiv]; exact hsh
        simp only [hsh', hsh, ↓reduceDIte] at hq ⊢
        refine hq.trans (hCastJw _ _ ?_); rw [hDiv, hMod]
      · have hsh' : ¬((u - off) / (k + m) < h) := by rw [hDiv]; exact hsh
        simp only [hsh', hsh, ↓reduceDIte] at hq ⊢
        refine hq.trans (hCastJw _ _ ?_); rw [hDiv, hMod]
    · have hkm : 0 < k + m := by have := i.2; omega
      let u := off + s.1 * (k + m) + (k + i.1)
      have huLt : u < off + ℓ * (k + m) := by
        have h1 : (s.1 + 1) * (k + m) ≤ ℓ * (k + m) := Nat.mul_le_mul_right (k + m) s.2
        have h2 : s.1 * (k + m) + (k + i.1) < (s.1 + 1) * (k + m) := by
          calc s.1 * (k + m) + (k + i.1) < s.1 * (k + m) + (k + m) := Nat.add_lt_add_left (by have := i.2; omega) _
            _ = (s.1 + 1) * (k + m) := by ring
        omega
      have huW : u ∈ kruskalWireVerts ℓ k m off := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hq := hWAll ⟨u, huW⟩ (Finset.mem_attach _ _)
      dsimp only [Q_u] at hq
      have h1 : off ≤ u ∧ u < off + ℓ * (k + m) := ⟨by omega, huLt⟩
      have hSub : u - off = s.1 * (k + m) + (k + i.1) := by omega
      have hDiv : (u - off) / (k + m) = s.1 := by
        rw [hSub, Nat.mul_comm s.1 (k + m), Nat.mul_add_div hkm, Nat.div_eq_of_lt (by have := i.2; omega), add_zero]
      have hMod : (u - off) % (k + m) = k + i.1 := by
        rw [hSub, Nat.mul_comm s.1 (k + m), Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := i.2; omega)]
      have hik : ¬((u - off) % (k + m) < k) := by rw [hMod]; omega
      simp only [h1, and_true, hik, ↓reduceDIte] at hq
      have hSubI : (u - off) % (k + m) - k = i.1 := by rw [hMod]; exact Nat.add_sub_cancel_left k i.1
      have hCastJ : ∀ (s' : Fin ℓ) (i' : Fin m), s' = s → i' = i →
          (j ⟨.colIn s' i', Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨s', Finset.mem_univ _,
            Finset.mem_union_right _
              (Finset.mem_image_of_mem (BundledKruskalMode.colIn s') (Finset.mem_univ i'))⟩)⟩).1 =
          (j ⟨.colIn s i, Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _,
            Finset.mem_union_right _
              (Finset.mem_image_of_mem (BundledKruskalMode.colIn s) (Finset.mem_univ i))⟩)⟩).1 := by
        rintro _ _ rfl rfl; rfl
      rw [hCastJ _ _ (Fin.ext hDiv) (Fin.ext hSubI)] at hq
      by_cases hsh : s.1 < (ℓ + 1) / 2
      · have hsh' : (u - off) / (k + m) < h := by rw [hDiv]; exact hsh
        simp only [hsh', hsh, ↓reduceIte] at hq ⊢
        refine hq.trans (hCastJw _ _ ?_); rw [hSubI]
      · have hsh' : ¬((u - off) / (k + m) < h) := by rw [hDiv]; exact hsh
        simp only [hsh', hsh, ↓reduceIte] at hq ⊢
        refine hq.trans (hCastJw _ _ ?_); rw [hSubI]
    · let u := offPad + c.1
      have huW : u ∈ kruskalWireVerts ℓ k m off := by
        refine Finset.mem_Ico.mpr ⟨by omega, ?_⟩
        simp only [hOdd, ↓reduceIte]; have := c.2; omega
      have hq := hWAll ⟨u, huW⟩ (Finset.mem_attach _ _)
      dsimp only [Q_u] at hq
      have h1 : ¬(off ≤ u ∧ u < off + ℓ * (k + m)) := by dsimp only [u, offPad]; omega
      have h2 : ℓ < 2 * h ∧ offPad ≤ u ∧ u < offPad + k := ⟨hOdd, by omega, by have := c.2; omega⟩
      simp only [h1, h2, and_true, ↓reduceDIte] at hq
      exact (hCastJw _ _ (by dsimp only [u]; rw [Nat.add_sub_cancel_left])).symm.trans hq
  · exfalso; apply hLHS
    rcases hRHS2 with ⟨hRow, hCol, hPad, hR1, hR2, hR3⟩
    refine ⟨fun u _ => ?_, hR1, hR2, hR3⟩
    dsimp only [Q_u]
    by_cases h1 : off ≤ u.1 ∧ u.1 < off + ℓ * (k + m)
    · simp only [h1, and_true, ↓reduceDIte]
      have hkm : 0 < k + m := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at h1; omega
      have hs : (u.1 - off) / (k + m) < ℓ :=
        Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
      have hi : (u.1 - off) % (k + m) < k + m := Nat.mod_lt _ hkm
      by_cases hik : (u.1 - off) % (k + m) < k
      · simp only [hik, ↓reduceDIte]; exact hRow ⟨(u.1 - off) / (k + m), hs⟩ ⟨(u.1 - off) % (k + m), hik⟩
      · simp only [hik, ↓reduceDIte]; exact hCol ⟨(u.1 - off) / (k + m), hs⟩ ⟨(u.1 - off) % (k + m) - k, by omega⟩
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : ℓ < 2 * h ∧ offPad ≤ u.1 ∧ u.1 < offPad + k
      · simp only [h2, and_true, ↓reduceDIte]; exact hPad h2.1 ⟨u.1 - offPad, by omega⟩
      · simp only [h2, ↓reduceDIte]
  · rfl

/-- Unique candidate wiring assignment `j_star` determined by a Kruskal boundary assignment `j`. -/
private def kruskalWireStar {R : Type} [CommRing R] {ℓ q k m p sL sI sR : Nat}
    (hℓ : 2 ≤ ℓ) (hq1 : 1 ≤ q)
    (hpL : p + sL = ((ℓ + 1) / 2) * k) (hpI : p + sI = m) (hpR : p + sR = ((ℓ + 1) / 2) * k)
    (R_mm : (batchBilinearMap ((matMulSocketMap R q q q hq1 hq1 hq1).kroneckerPow p) q hq1 sL sI sR).Realization)
    (j : ModePos (constModeTyping (BundledKruskalMode ℓ k m) q hq1)
      (bundledKruskalMap R ℓ q hq1 k m).allModes) :
    ModePos ((constModeTyping (BundledKruskalMode ℓ k m) q hq1).extendNat
      (kruskalRectAuxLen q R_mm.auxLen) (kruskalRectAuxLen_pos hq1 R_mm.auxLen_pos))
      (kruskalWireModes hℓ hq1 hpL hpR R_mm) :=
  let hProps := kruskalWireModes_props hℓ hq1 hpL hpI hpR R_mm
  let h := (ℓ + 1) / 2
  let s0 : Fin ℓ := ⟨0, by omega⟩
  fun ⟨e, he⟩ =>
    Fin.cast (hProps.2.2.2.2.2.2.2.2.2.2 e he).symm <|
      match e with
      | .inl _ => ⟨0, hq1⟩
      | .inr u =>
          let q₀ := u / 6
          match u % 6 with
          | 0 => ⟨0, hq1⟩
          | 1 =>
              if hlt : q₀ < h * k then
                have hk : 0 < k := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at hlt; omega
                have hDiv : q₀ / k < h := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
                j ⟨.rowIn ⟨q₀ / k, by omega⟩ ⟨q₀ % k, Nat.mod_lt q₀ hk⟩,
                  Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _,
                    Finset.mem_union_left _
                      (Finset.mem_image_of_mem (BundledKruskalMode.rowIn _) (Finset.mem_univ _))⟩)⟩
              else ⟨0, hq1⟩
          | 2 =>
              if hlt : q₀ < m then
                j ⟨.colIn s0 ⟨q₀, hlt⟩,
                  Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨s0, Finset.mem_univ _,
                    Finset.mem_union_right _
                      (Finset.mem_image_of_mem (BundledKruskalMode.colIn s0) (Finset.mem_univ _))⟩)⟩
              else ⟨0, hq1⟩
          | 3 =>
              if hlt : q₀ < m then
                j ⟨.colIn s0 ⟨q₀, hlt⟩,
                  Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨s0, Finset.mem_univ _,
                    Finset.mem_union_right _
                      (Finset.mem_image_of_mem (BundledKruskalMode.colIn s0) (Finset.mem_univ _))⟩)⟩
              else ⟨0, hq1⟩
          | 4 =>
              if hlt : q₀ < h * k then
                have hk : 0 < k := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at hlt; omega
                if hr : h + q₀ / k < ℓ then
                  j ⟨.rowIn ⟨h + q₀ / k, hr⟩ ⟨q₀ % k, Nat.mod_lt q₀ hk⟩,
                    Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _,
                      Finset.mem_union_left _
                        (Finset.mem_image_of_mem (BundledKruskalMode.rowIn _) (Finset.mem_univ _))⟩)⟩
                else ⟨0, hq1⟩
              else ⟨0, hq1⟩
          | _ => ⟨0, hq1⟩

/-- Step 2 of `kruskalWiredCore_eval`: any wiring assignment satisfying `kruskalWireSat` must equal
`kruskalWireStar`. -/
private theorem kruskalWireSat_unique {R : Type} [CommRing R] {ℓ q k m p sL sI sR : Nat}
    (hℓ : 2 ≤ ℓ) (hq1 : 1 ≤ q)
    (hpL : p + sL = ((ℓ + 1) / 2) * k) (hpI : p + sI = m) (hpR : p + sR = ((ℓ + 1) / 2) * k)
    (R_mm : (batchBilinearMap ((matMulSocketMap R q q q hq1 hq1 hq1).kroneckerPow p) q hq1 sL sI sR).Realization)
    (j : ModePos (constModeTyping (BundledKruskalMode ℓ k m) q hq1)
      (bundledKruskalMap R ℓ q hq1 k m).allModes)
    (j_w : ModePos ((constModeTyping (BundledKruskalMode ℓ k m) q hq1).extendNat
      (kruskalRectAuxLen q R_mm.auxLen) (kruskalRectAuxLen_pos hq1 R_mm.auxLen_pos))
      (kruskalWireModes hℓ hq1 hpL hpR R_mm))
    (hSat : kruskalWireSat hℓ hq1 hpL hpI hpR R_mm j j_w) :
    j_w = kruskalWireStar hℓ hq1 hpL hpI hpR R_mm j := by
  let A := bundledKruskalMap R ℓ q hq1 k m
  let h := (ℓ + 1) / 2
  let s0 : Fin ℓ := ⟨0, by omega⟩
  have hProps := kruskalWireModes_props hℓ hq1 hpL hpI hpR R_mm
  rcases hSat with ⟨hRow, hCol, hPad, _, hR2, hR3⟩
  funext ⟨e, he⟩
  obtain ⟨u, rfl⟩ := hProps.1 e he
  apply Fin.ext
  dsimp only [kruskalWireStar]; simp only [Fin.val_cast]
  have hNO : ∀ n : Nat, (Sum.inr n : BundledKruskalMode ℓ k m ⊕ Nat) ∉ embedModes A.outSocket :=
    fun _ hO => by obtain ⟨_, _, hEq⟩ := Finset.mem_map.mp hO; cases hEq
  have hCastJw : ∀ {e₁ e₂ : BundledKruskalMode ℓ k m ⊕ Nat}
      (he₁ : e₁ ∈ kruskalWireModes hℓ hq1 hpL hpR R_mm) (he₂ : e₂ ∈ kruskalWireModes hℓ hq1 hpL hpR R_mm),
      e₁ = e₂ → (j_w ⟨e₁, he₁⟩).1 = (j_w ⟨e₂, he₂⟩).1 := by rintro _ _ _ _ rfl; rfl
  rcases hProps.2.2.2.2.2.2.2.2.2.1 u he with ⟨h0, hOdd, hqLt⟩ | ⟨h1, hqLt⟩ | ⟨h2, hqLt⟩ | ⟨h3, hqLt⟩ | ⟨h4, hqLt⟩
  · rw [h0]
    have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) hqLt
    let t := (h - 1) * k + u / 6
    have ht : t < h * k := by
      have h1h : (h - 1 + 1) * k = h * k := by congr 1; omega
      calc (h - 1) * k + u / 6 < (h - 1) * k + k := Nat.add_lt_add_left hqLt _
        _ = (h - 1 + 1) * k := by ring
        _ = h * k := h1h
    have hDivT : t / k = h - 1 := by
      dsimp only [t]; rw [Nat.mul_comm (h - 1) k, Nat.mul_add_div hk, Nat.div_eq_of_lt hqLt, add_zero]
    have hModT : t % k = u / 6 := by
      dsimp only [t]; rw [Nat.mul_comm (h - 1) k, Nat.mul_add_mod, Nat.mod_eq_of_lt hqLt]
    have hPadEq := hPad hOdd ⟨u / 6, hqLt⟩
    have hR3t := hR3 t ht
    have hEqRO : kruskalRightOutMap (ℓ := ℓ) (k := k) (m := m) t ht = Sum.inr u := by
      unfold kruskalRightOutMap
      have hnr : ¬((ℓ + 1) / 2 + t / k < ℓ) := by rw [hDivT]; dsimp only [h]; omega
      simp only [hnr, ↓reduceDIte, hModT, kruskalOutPadMode]; congr 1; omega
    have hPmm : (kruskalDmmPos hℓ hq1 hpL hpR R_mm
        ((embedModePos (constModeTyping (BundledKruskalMode ℓ k m) q hq1)
          (kruskalRectAuxLen q R_mm.auxLen) (kruskalRectAuxLen_pos hq1 R_mm.auxLen_pos)).symm j)
        j_w ⟨kruskalRightOutMap t ht, hEqRO.symm ▸ (Finset.mem_sdiff.mp he).1⟩).1 =
        (j_w ⟨Sum.inr u, he⟩).1 := by
      dsimp only [kruskalDmmPos]
      have hNotO : kruskalRightOutMap (ℓ := ℓ) (k := k) (m := m) t ht ∉
          embedModes (bundledKruskalMap R ℓ q hq1 k m).outSocket := by
        rw [hEqRO]; exact hNO u
      simp only [hNotO, ↓reduceDIte]
      exact hCastJw _ _ hEqRO
    rw [hPmm] at hR3t; exact hR3t.symm.trans hPadEq
  · rw [h1]; simp only [hqLt, ↓reduceDIte]
    have hk : 0 < k := Nat.pos_of_ne_zero fun hz => by rw [hz, Nat.mul_zero] at hqLt; omega
    have hDiv : u / 6 / k < (ℓ + 1) / 2 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hRow0 := hRow ⟨u / 6 / k, by omega⟩ ⟨u / 6 % k, Nat.mod_lt _ hk⟩
    simp only [hDiv, ↓reduceDIte] at hRow0
    have hEqU : kruskalBLMode (u / 6 / k * k + u / 6 % k) = (Sum.inr u : BundledKruskalMode ℓ k m ⊕ Nat) := by
      unfold kruskalBLMode; congr 1
      have hRec : u / 6 / k * k + u / 6 % k = u / 6 := by rw [Nat.mul_comm]; exact Nat.div_add_mod (u / 6) k
      rw [hRec]; omega
    exact (hCastJw _ _ hEqU).symm.trans hRow0.symm
  · rw [h2]; simp only [hqLt, ↓reduceDIte]
    have hCol0 := hCol s0 ⟨u / 6, hqLt⟩
    have hs0h : s0.1 < (ℓ + 1) / 2 := by dsimp only [s0]; omega
    simp only [hs0h, ↓reduceIte] at hCol0
    exact (hCastJw _ _ (by unfold kruskalBIMode; congr 1; omega)).symm.trans hCol0.symm
  · rw [h3]; simp only [hqLt, ↓reduceDIte]
    have hCol0 := hCol s0 ⟨u / 6, hqLt⟩
    have hs0h : s0.1 < (ℓ + 1) / 2 := by dsimp only [s0]; omega
    simp only [hs0h, ↓reduceIte] at hCol0
    have hBI_CI := hR2 (u / 6) hqLt
    exact (hCastJw _ _ (by unfold kruskalCIMode; congr 1; omega)).symm.trans (hBI_CI.symm.trans hCol0.symm)
  · rw [h4]; simp only [hqLt, ↓reduceDIte]
    have hk : 0 < k := Nat.pos_of_ne_zero fun hz => by rw [hz, Nat.mul_zero] at hqLt; omega
    have hDiv : u / 6 / k < (ℓ + 1) / 2 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hRec : u / 6 / k * k + u / 6 % k = u / 6 := by rw [Nat.mul_comm]; exact Nat.div_add_mod (u / 6) k
    by_cases hr : (ℓ + 1) / 2 + u / 6 / k < ℓ
    · simp only [hr, ↓reduceDIte]
      have hRow0 := hRow ⟨(ℓ + 1) / 2 + u / 6 / k, hr⟩ ⟨u / 6 % k, Nat.mod_lt _ hk⟩
      have hGe : ¬((ℓ + 1) / 2 + u / 6 / k < (ℓ + 1) / 2) := Nat.not_lt.mpr (Nat.le_add_right _ _)
      simp only [hGe, ↓reduceDIte] at hRow0
      have hEqU : kruskalCRMode (((ℓ + 1) / 2 + u / 6 / k - (ℓ + 1) / 2) * k + u / 6 % k) =
          (Sum.inr u : BundledKruskalMode ℓ k m ⊕ Nat) := by
        unfold kruskalCRMode; congr 1; rw [Nat.add_sub_cancel_left, hRec]; omega
      exact (hCastJw _ _ hEqU).symm.trans hRow0.symm
    · simp only [hr, ↓reduceDIte]
      have hOdd : ℓ < 2 * ((ℓ + 1) / 2) := by omega
      have hEqDiv : u / 6 / k = (ℓ + 1) / 2 - 1 := by omega
      have hPad0 := hPad hOdd ⟨u / 6 % k, Nat.mod_lt _ hk⟩
      have hEqU : kruskalCRMode (((ℓ + 1) / 2 - 1) * k + u / 6 % k) = (Sum.inr u : BundledKruskalMode ℓ k m ⊕ Nat) := by
        unfold kruskalCRMode; congr 1; rw [← hEqDiv, hRec]; omega
      exact (hCastJw _ _ hEqU).symm.trans hPad0

/-- Exact evaluation of `kruskalWiredCore`: equals `(bundledKruskalMap R ℓ q hq1 k m).coeff` on
every boundary assignment. -/
private theorem kruskalWiredCore_eval {R : Type} [CommRing R] {ℓ q k m p sL sI sR : Nat}
    (hℓ : 2 ≤ ℓ) (hq1 : 1 ≤ q)
    (hpL : p + sL = ((ℓ + 1) / 2) * k) (hpI : p + sI = m) (hpR : p + sR = ((ℓ + 1) / 2) * k)
    (R_mm : (batchBilinearMap ((matMulSocketMap R q q q hq1 hq1 hq1).kroneckerPow p) q hq1 sL sI sR).Realization)
    (j : ModePos (constModeTyping (BundledKruskalMode ℓ k m) q hq1)
      (bundledKruskalMap R ℓ q hq1 k m).allModes) :
    let A := bundledKruskalMap R ℓ q hq1 k m
    let J := constModeTyping (BundledKruskalMode ℓ k m) q hq1
    let core := kruskalWiredCore hℓ hq1 hpL hpI hpR R_mm
    core.evalTensor ((equivPosOfEq (rfl : core.boundary = embedModes A.allModes)).symm
      ((embedModePos J (kruskalRectAuxLen q R_mm.auxLen)
        (kruskalRectAuxLen_pos hq1 R_mm.auxLen_pos)).symm j)) = A.coeff j := by
  intro A J core
  classical
  rw [kruskalWiredCore_eval_sum hℓ hq1 hpL hpI hpR R_mm j]
  let j_star := kruskalWireStar hℓ hq1 hpL hpI hpR R_mm j
  rw [Finset.sum_eq_single j_star
    (fun j_w _ hne => by
      have hNP : ¬kruskalWireSat hℓ hq1 hpL hpI hpR R_mm j j_w :=
        fun hp => hne (kruskalWireSat_unique hℓ hq1 hpL hpI hpR R_mm j j_w hp)
      simp only [hNP, ↓reduceIte])
    (fun h => absurd (Finset.mem_univ _) h)]
  let h := (ℓ + 1) / 2
  let s0 : Fin ℓ := ⟨0, by omega⟩
  let auxLen := kruskalRectAuxLen q R_mm.auxLen
  let hAux := kruskalRectAuxLen_pos hq1 R_mm.auxLen_pos
  let p_b := (embedModePos J auxLen hAux).symm j
  let ι := kruskalRectEmbed (ℓ := ℓ) (k := k) (m := m) (p := p) (sL := sL) (sI := sI) (sR := sR) hℓ hpL hpR
  let hLen := kruskalRectEmbed_len (m := m) (sI := sI) hℓ hq1 hpL hpR R_mm.auxLen_pos
  let D_mm := reindexModesNet R_mm.core ι hLen
  have hProps := kruskalWireModes_props hℓ hq1 hpL hpI hpR R_mm
  have hCastR : ∀ (s₁ s₂ : Fin ℓ) (c₁ c₂ : Fin k), s₁ = s₂ → c₁ = c₂ →
      (j ⟨.rowIn s₁ c₁, Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨s₁, Finset.mem_univ _,
        Finset.mem_union_left _ (Finset.mem_image_of_mem (BundledKruskalMode.rowIn s₁) (Finset.mem_univ c₁))⟩)⟩).1 =
      (j ⟨.rowIn s₂ c₂, Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨s₂, Finset.mem_univ _,
        Finset.mem_union_left _ (Finset.mem_image_of_mem (BundledKruskalMode.rowIn s₂) (Finset.mem_univ c₂))⟩)⟩).1 := by
    rintro _ _ _ _ rfl rfl; rfl
  have hCastC : ∀ (i₁ i₂ : Fin m), i₁ = i₂ →
      (j ⟨.colIn s0 i₁, Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨s0, Finset.mem_univ _,
        Finset.mem_union_right _ (Finset.mem_image_of_mem (BundledKruskalMode.colIn s0) (Finset.mem_univ i₁))⟩)⟩).1 =
      (j ⟨.colIn s0 i₂, Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨s0, Finset.mem_univ _,
        Finset.mem_union_right _
          (Finset.mem_image_of_mem (BundledKruskalMode.colIn s0) (Finset.mem_univ i₂))⟩)⟩).1 := by
    rintro _ _ rfl; rfl
  have hStarBL : ∀ (t : Nat) (ht : t < ((ℓ + 1) / 2) * k),
      (j_star ⟨kruskalBLMode t, hProps.2.2.2.2.1 t ht⟩).1 =
      (j ⟨.rowIn ⟨t / k, by
        have hk : 0 < k := Nat.pos_of_ne_zero fun hz => by rw [hz, Nat.mul_zero] at ht; omega
        have : t / k < (ℓ + 1) / 2 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]); omega⟩
        ⟨t % k, Nat.mod_lt t (Nat.pos_of_ne_zero fun hz => by rw [hz, Nat.mul_zero] at ht; omega)⟩,
        Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _,
          Finset.mem_union_left _ (Finset.mem_image_of_mem (BundledKruskalMode.rowIn _) (Finset.mem_univ _))⟩)⟩).1 := by
    intro t ht; dsimp only [j_star, kruskalWireStar, kruskalBLMode]; simp only [Fin.val_cast]
    have h1 : (6 * t + 1) % 6 = 1 := by omega
    have h2 : (6 * t + 1) / 6 = t := by omega
    have hlt : (6 * t + 1) / 6 < (ℓ + 1) / 2 * k := by rw [h2]; exact ht
    simp only [h1, hlt, ↓reduceDIte]
    exact hCastR _ _ _ _ (Fin.ext (by change (6 * t + 1) / 6 / k = t / k; rw [h2]))
      (Fin.ext (by change (6 * t + 1) / 6 % k = t % k; rw [h2]))
  have hStarBI : ∀ (t : Nat) (ht : t < m),
      (j_star ⟨kruskalBIMode t, hProps.2.2.2.2.2.1 t ht⟩).1 =
      (j ⟨.colIn s0 ⟨t, ht⟩, Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨s0, Finset.mem_univ _,
        Finset.mem_union_right _ (Finset.mem_image_of_mem (BundledKruskalMode.colIn s0) (Finset.mem_univ _))⟩)⟩).1 := by
    intro t ht; dsimp only [j_star, kruskalWireStar, kruskalBIMode]; simp only [Fin.val_cast]
    have h1 : (6 * t + 2) % 6 = 2 := by omega
    have h2 : (6 * t + 2) / 6 = t := by omega
    have hlt : (6 * t + 2) / 6 < m := by rw [h2]; exact ht
    simp only [h1, hlt, ↓reduceDIte]
    exact hCastC _ _ (Fin.ext h2)
  have hStarCI : ∀ (t : Nat) (ht : t < m),
      (j_star ⟨kruskalCIMode t, hProps.2.2.2.2.2.2.1 t ht⟩).1 =
      (j ⟨.colIn s0 ⟨t, ht⟩, Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨s0, Finset.mem_univ _,
        Finset.mem_union_right _ (Finset.mem_image_of_mem (BundledKruskalMode.colIn s0) (Finset.mem_univ _))⟩)⟩).1 := by
    intro t ht; dsimp only [j_star, kruskalWireStar, kruskalCIMode]; simp only [Fin.val_cast]
    have h1 : (6 * t + 3) % 6 = 3 := by omega
    have h2 : (6 * t + 3) / 6 = t := by omega
    have hlt : (6 * t + 3) / 6 < m := by rw [h2]; exact ht
    simp only [h1, hlt, ↓reduceDIte]
    exact hCastC _ _ (Fin.ext h2)
  have hStarCR : ∀ (t : Nat) (ht : t < ((ℓ + 1) / 2) * k),
      (j_star ⟨kruskalCRMode t, hProps.2.2.2.2.2.2.2.1 t ht⟩).1 =
      if hr : (ℓ + 1) / 2 + t / k < ℓ then
        (j ⟨.rowIn ⟨(ℓ + 1) / 2 + t / k, hr⟩
          ⟨t % k, Nat.mod_lt t (Nat.pos_of_ne_zero fun hz => by rw [hz, Nat.mul_zero] at ht; omega)⟩,
          Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _,
            Finset.mem_union_left _ (Finset.mem_image_of_mem (BundledKruskalMode.rowIn _) (Finset.mem_univ _))⟩)⟩).1
      else 0 := by
    intro t ht; dsimp only [j_star, kruskalWireStar, kruskalCRMode]; simp only [Fin.val_cast]
    have h1 : (6 * t + 4) % 6 = 4 := by omega
    have h2 : (6 * t + 4) / 6 = t := by omega
    have hlt : (6 * t + 4) / 6 < (ℓ + 1) / 2 * k := by rw [h2]; exact ht
    simp only [h1, hlt, ↓reduceDIte]
    by_cases hr : (ℓ + 1) / 2 + t / k < ℓ
    · have hr' : (ℓ + 1) / 2 + (6 * t + 4) / 6 / k < ℓ := by rw [h2]; exact hr
      simp only [hr, hr', ↓reduceDIte]
      exact hCastR _ _ _ _ (Fin.ext (by change (ℓ + 1) / 2 + (6 * t + 4) / 6 / k = _; rw [h2]))
        (Fin.ext (by change (6 * t + 4) / 6 % k = t % k; rw [h2]))
    · have hr' : ¬((ℓ + 1) / 2 + (6 * t + 4) / 6 / k < ℓ) := by rw [h2]; exact hr
      simp only [hr, hr', ↓reduceDIte]
  have hStarPad : ∀ (c : Nat) (hOdd : ℓ < 2 * ((ℓ + 1) / 2)) (hc : c < k),
      (j_star ⟨kruskalOutPadMode c, hProps.2.2.2.2.2.2.2.2.1 c hOdd hc⟩).1 = 0 := by
    intro c hOdd hc; dsimp only [j_star, kruskalWireStar, kruskalOutPadMode]; simp only [Fin.val_cast]
    have h1 : (6 * c) % 6 = 0 := by omega
    rw [h1]; rfl
  have hOutVal : ∀ (s : Fin ℓ) (c : Fin k) (he : (Sum.inl (.out s c) : BundledKruskalMode ℓ k m ⊕ Nat) ∈ D_mm.boundary),
      (kruskalDmmPos hℓ hq1 hpL hpR R_mm p_b j_star ⟨Sum.inl (.out s c), he⟩).1 =
      (j ⟨.out s c, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _,
        Finset.mem_image_of_mem (BundledKruskalMode.out s) (Finset.mem_univ c)⟩)⟩).1 := fun s c he => by
    have hO : (Sum.inl (.out s c) : BundledKruskalMode ℓ k m ⊕ Nat) ∈
        embedModes (bundledKruskalMap R ℓ q hq1 k m).outSocket :=
      (mem_embedModes _ _).mpr (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _,
        Finset.mem_image_of_mem (BundledKruskalMode.out s) (Finset.mem_univ c)⟩)
    dsimp only [kruskalDmmPos, p_b]; simp only [hO, ↓reduceDIte]
    exact congrArg Fin.val (embedModePos_symm_inl J auxLen hAux j _ _)
  have hCastJ : ∀ (s₁ s₂ : Fin ℓ) (c₁ c₂ : Fin k), s₁ = s₂ → c₁ = c₂ →
      (j ⟨.rowIn s₁ c₁, Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨s₁, Finset.mem_univ _,
        Finset.mem_union_left _ (Finset.mem_image_of_mem (BundledKruskalMode.rowIn s₁) (Finset.mem_univ c₁))⟩)⟩).1 =
      (j ⟨.rowIn s₂ c₂, Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨s₂, Finset.mem_univ _,
        Finset.mem_union_left _ (Finset.mem_image_of_mem (BundledKruskalMode.rowIn s₂) (Finset.mem_univ c₂))⟩)⟩).1 := by
    rintro _ _ _ _ rfl rfl; rfl
  have hCastP : ∀ {e₁ e₂ : BundledKruskalMode ℓ k m ⊕ Nat} (he₁ : e₁ ∈ D_mm.boundary) (he₂ : e₂ ∈ D_mm.boundary),
      e₁ = e₂ → (kruskalDmmPos hℓ hq1 hpL hpR R_mm p_b j_star ⟨e₁, he₁⟩).1 =
        (kruskalDmmPos hℓ hq1 hpL hpR R_mm p_b j_star ⟨e₂, he₂⟩).1 := by rintro _ _ _ _ rfl; rfl
  have hMemRO : ∀ (t : Nat) (ht : t < h * k),
      kruskalRightOutMap (ℓ := ℓ) (k := k) (m := m) t ht ∈ D_mm.boundary := fun t ht => by
    let A_rect := batchBilinearMap ((matMulSocketMap R q q q hq1 hq1 hq1).kroneckerPow p) q hq1 sL sI sR
    have hOut := kruskalRectEmbed_out (R := R) (m := m) (sI := sI) hℓ hq1 hpL hpR
    change _ ∈ R_mm.core.boundary.map ι; rw [R_mm.core_boundary]
    have hSub : (embedModes A_rect.outSocket).map ι ⊆ (embedModes A_rect.allModes).map ι :=
      Finset.map_subset_map.mpr (Finset.map_subset_map.mpr Finset.subset_union_right)
    apply hSub; rw [hOut]
    have hk : 0 < k := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at ht; omega
    have hDiv : t / k < (ℓ + 1) / 2 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    unfold kruskalRightOutMap; by_cases hr : (ℓ + 1) / 2 + t / k < ℓ
    · simp only [hr, ↓reduceDIte]
      exact Finset.mem_union_left _ ((mem_embedModes A.outSocket _).mpr
        (Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩))
    · simp only [hr, ↓reduceDIte]; refine Finset.mem_union_right _ ?_
      have hOdd : ℓ < 2 * ((ℓ + 1) / 2) := by omega
      simp only [hOdd, ↓reduceIte]; exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.mod_lt t hk))
  have hMemLO : ∀ (t : Nat) (ht : t < h * k),
      kruskalLeftOutMap (ℓ := ℓ) (k := k) (m := m) hℓ t ht ∈ D_mm.boundary := fun t ht => by
    let A_rect := batchBilinearMap ((matMulSocketMap R q q q hq1 hq1 hq1).kroneckerPow p) q hq1 sL sI sR
    have hOut := kruskalRectEmbed_out (R := R) (m := m) (sI := sI) hℓ hq1 hpL hpR
    change _ ∈ R_mm.core.boundary.map ι; rw [R_mm.core_boundary]
    have hSub : (embedModes A_rect.outSocket).map ι ⊆ (embedModes A_rect.allModes).map ι :=
      Finset.map_subset_map.mpr (Finset.map_subset_map.mpr Finset.subset_union_right)
    exact hSub (hOut.symm ▸ Finset.mem_union_left _ ((mem_embedModes A.outSocket _).mpr
      (Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)))
  dsimp only [A, bundledKruskalMap]
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · rintro ⟨_, hCol, _, hR1, _, hR3⟩
    refine ⟨fun s c => ?_, fun s₁ s₂ i => ?_⟩
    · have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) c.2
      by_cases hsh : s.1 < h
      · let t := s.1 * k + c.1
        have ht : t < h * k := by
          have : (s.1 + 1) * k ≤ h * k := Nat.mul_le_mul_right k hsh
          calc s.1 * k + c.1 < s.1 * k + k := Nat.add_lt_add_left c.2 _
            _ = (s.1 + 1) * k := by ring
            _ ≤ h * k := this
        have hDivT : t / k = s.1 := by
          dsimp only [t]; rw [Nat.mul_comm s.1 k, Nat.mul_add_div hk, Nat.div_eq_of_lt c.2, add_zero]
        have hModT : t % k = c.1 := by
          dsimp only [t]; rw [Nat.mul_comm s.1 k, Nat.mul_add_mod, Nat.mod_eq_of_lt c.2]
        have hEq := (hStarBL t ht).symm.trans (hR1 t ht)
        have hLO : kruskalLeftOutMap (m := m) hℓ t ht = Sum.inl (.out s c) := by
          unfold kruskalLeftOutMap; simp only [Sum.inl.injEq, BundledKruskalMode.out.injEq, Fin.ext_iff]
          exact ⟨hDivT, hModT⟩
        exact (hCastJ _ _ _ _ (Fin.ext hDivT) (Fin.ext hModT)).symm.trans
          (hEq.trans ((hCastP _ (hLO ▸ hMemLO t ht) hLO).trans (hOutVal s c _)))
      · let d := s.1 - h
        have hd : d < h := by have := s.2; omega
        let t := d * k + c.1
        have ht : t < h * k := by
          have : (d + 1) * k ≤ h * k := Nat.mul_le_mul_right k hd
          calc d * k + c.1 < d * k + k := Nat.add_lt_add_left c.2 _
            _ = (d + 1) * k := by ring
            _ ≤ h * k := this
        have hDivT : t / k = d := by
          dsimp only [t]; rw [Nat.mul_comm d k, Nat.mul_add_div hk, Nat.div_eq_of_lt c.2, add_zero]
        have hModT : t % k = c.1 := by
          dsimp only [t]; rw [Nat.mul_comm d k, Nat.mul_add_mod, Nat.mod_eq_of_lt c.2]
        have hr : (ℓ + 1) / 2 + t / k < ℓ := by rw [hDivT]; have := s.2; dsimp only [d, h]; omega
        have hCR := hStarCR t ht; simp only [hr, ↓reduceDIte] at hCR
        have hEq := hCR.symm.trans (hR3 t ht)
        have hRO : kruskalRightOutMap (ℓ := ℓ) (k := k) (m := m) t ht = Sum.inl (.out s c) := by
          unfold kruskalRightOutMap
          simp only [hr, ↓reduceDIte, Sum.inl.injEq, BundledKruskalMode.out.injEq, Fin.ext_iff]
          exact ⟨by rw [hDivT]; dsimp only [d, h]; omega, hModT⟩
        exact (hCastJ _ _ _ _
          (Fin.ext (by change (ℓ + 1) / 2 + t / k = s.1; rw [hDivT]; dsimp only [d, h]; omega))
          (Fin.ext hModT)).symm.trans
          (hEq.trans ((hCastP _ (hRO ▸ hMemRO t ht) hRO).trans (hOutVal s c _)))
    · have h1 := hCol s₁ i; have h2 := hCol s₂ i
      have hMemC : ∀ s : Fin ℓ, BundledKruskalMode.colIn s i ∈ (bundledKruskalMap R ℓ q hq1 k m).allModes :=
        fun s => Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _,
          Finset.mem_union_right _ (Finset.mem_image_of_mem (BundledKruskalMode.colIn s) (Finset.mem_univ i))⟩)
      have hEq1 : (j ⟨.colIn s₁ i, hMemC s₁⟩).1 = (j ⟨.colIn s0 i, hMemC s0⟩).1 := by
        by_cases hs1 : s₁.1 < (ℓ + 1) / 2
        · simp only [hs1, ↓reduceIte] at h1; exact h1.trans (hStarBI i.1 i.2)
        · simp only [hs1, ↓reduceIte] at h1; exact h1.trans (hStarCI i.1 i.2)
      have hEq2 : (j ⟨.colIn s₂ i, hMemC s₂⟩).1 = (j ⟨.colIn s0 i, hMemC s0⟩).1 := by
        by_cases hs2 : s₂.1 < (ℓ + 1) / 2
        · simp only [hs2, ↓reduceIte] at h2; exact h2.trans (hStarBI i.1 i.2)
        · simp only [hs2, ↓reduceIte] at h2; exact h2.trans (hStarCI i.1 i.2)
      exact hEq1.trans hEq2.symm
  · rintro ⟨hJRow, hJCol⟩
    refine ⟨fun s c => ?_, fun s i => ?_, fun hOdd c => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
    · have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) c.2
      by_cases hsh : s.1 < (ℓ + 1) / 2
      · simp only [hsh, ↓reduceDIte]
        have ht : s.1 * k + c.1 < h * k := by
          have : (s.1 + 1) * k ≤ h * k := Nat.mul_le_mul_right k hsh
          calc s.1 * k + c.1 < s.1 * k + k := Nat.add_lt_add_left c.2 _
            _ = (s.1 + 1) * k := by ring
            _ ≤ h * k := this
        rw [hStarBL _ ht]
        have hDiv : (s.1 * k + c.1) / k = s.1 := by
          rw [Nat.mul_comm s.1 k, Nat.mul_add_div hk, Nat.div_eq_of_lt c.2, add_zero]
        have hMod : (s.1 * k + c.1) % k = c.1 := by
          rw [Nat.mul_comm s.1 k, Nat.mul_add_mod, Nat.mod_eq_of_lt c.2]
        exact hCastJ _ _ _ _ (Fin.ext hDiv.symm) (Fin.ext hMod.symm)
      · simp only [hsh, ↓reduceDIte]
        have ht : (s.1 - (ℓ + 1) / 2) * k + c.1 < h * k := by
          have hSub : s.1 - (ℓ + 1) / 2 < h := by have := s.2; dsimp only [h]; omega
          have : (s.1 - (ℓ + 1) / 2 + 1) * k ≤ h * k := Nat.mul_le_mul_right k hSub
          calc (s.1 - (ℓ + 1) / 2) * k + c.1 < (s.1 - (ℓ + 1) / 2) * k + k := Nat.add_lt_add_left c.2 _
            _ = (s.1 - (ℓ + 1) / 2 + 1) * k := by ring
            _ ≤ h * k := this
        rw [hStarCR _ ht]
        have hDiv : ((s.1 - (ℓ + 1) / 2) * k + c.1) / k = s.1 - (ℓ + 1) / 2 := by
          rw [Nat.mul_comm (s.1 - (ℓ + 1) / 2) k, Nat.mul_add_div hk, Nat.div_eq_of_lt c.2, add_zero]
        have hMod : ((s.1 - (ℓ + 1) / 2) * k + c.1) % k = c.1 := by
          rw [Nat.mul_comm (s.1 - (ℓ + 1) / 2) k, Nat.mul_add_mod, Nat.mod_eq_of_lt c.2]
        have hr : (ℓ + 1) / 2 + ((s.1 - (ℓ + 1) / 2) * k + c.1) / k < ℓ := by rw [hDiv]; have := s.2; omega
        simp only [hr, ↓reduceDIte]
        exact hCastJ _ _ _ _ (Fin.ext (by change s.1 = (ℓ + 1) / 2 + _; rw [hDiv]; omega)) (Fin.ext hMod.symm)
    · by_cases hsh : s.1 < (ℓ + 1) / 2
      · simp only [hsh, ↓reduceIte]; rw [hStarBI]; exact hJCol s s0 i
      · simp only [hsh, ↓reduceIte]; rw [hStarCI]; exact hJCol s s0 i
    · have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) c.2
      rw [hStarCR _ (by
        have h1h : ((ℓ + 1) / 2 - 1 + 1) * k = ((ℓ + 1) / 2) * k := by congr 1; omega
        calc ((ℓ + 1) / 2 - 1) * k + c.1 < ((ℓ + 1) / 2 - 1) * k + k := Nat.add_lt_add_left c.2 _
          _ = ((ℓ + 1) / 2 - 1 + 1) * k := by ring
          _ = ((ℓ + 1) / 2) * k := h1h)]
      have hDiv : (((ℓ + 1) / 2 - 1) * k + c.1) / k = (ℓ + 1) / 2 - 1 := by
        rw [Nat.mul_comm ((ℓ + 1) / 2 - 1) k, Nat.mul_add_div hk, Nat.div_eq_of_lt c.2, add_zero]
      have hnr : ¬((ℓ + 1) / 2 + (((ℓ + 1) / 2 - 1) * k + c.1) / k < ℓ) := by rw [hDiv]; omega
      simp only [hnr, ↓reduceDIte]
    · rw [hStarBL t ht]
      have hk : 0 < k := Nat.pos_of_ne_zero fun hz => by rw [hz, Nat.mul_zero] at ht; omega
      have hDiv : t / k < h := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      exact (hJRow ⟨t / k, by omega⟩ ⟨t % k, Nat.mod_lt t hk⟩).trans (hOutVal _ _ _).symm
    · rw [hStarBI t ht, hStarCI t ht]
    · rw [hStarCR t ht]
      have hk : 0 < k := Nat.pos_of_ne_zero fun hz => by rw [hz, Nat.mul_zero] at ht; omega
      have hDiv : t / k < h := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      by_cases hr : (ℓ + 1) / 2 + t / k < ℓ
      · simp only [hr, ↓reduceDIte]
        have hRO : kruskalRightOutMap (ℓ := ℓ) (k := k) (m := m) t ht =
            Sum.inl (.out ⟨(ℓ + 1) / 2 + t / k, hr⟩ ⟨t % k, Nat.mod_lt t hk⟩) := by
          unfold kruskalRightOutMap; simp only [hr, ↓reduceDIte]
        exact (hJRow ⟨(ℓ + 1) / 2 + t / k, hr⟩ ⟨t % k, Nat.mod_lt t hk⟩).trans
          ((hOutVal _ _ (hRO ▸ hMemRO t ht)).symm.trans (hCastP _ _ hRO.symm))
      · simp only [hr, ↓reduceDIte]
        have hOdd : ℓ < 2 * h := by dsimp only [h]; omega
        have hRO : kruskalRightOutMap (ℓ := ℓ) (k := k) (m := m) t ht = kruskalOutPadMode (t % k) := by
          unfold kruskalRightOutMap; simp only [hr, ↓reduceDIte]
        have hPmm : (kruskalDmmPos hℓ hq1 hpL hpR R_mm p_b j_star ⟨kruskalRightOutMap t ht, hMemRO t ht⟩).1 =
            (j_star ⟨kruskalOutPadMode (t % k), hProps.2.2.2.2.2.2.2.2.1 (t % k) hOdd (Nat.mod_lt t hk)⟩).1 := by
          have hNotO : kruskalRightOutMap (ℓ := ℓ) (k := k) (m := m) t ht ∉
              embedModes (bundledKruskalMap R ℓ q hq1 k m).outSocket := by
            rw [hRO]; intro hO; obtain ⟨_, _, hEq⟩ := Finset.mem_map.mp hO; cases hEq
          dsimp only [kruskalDmmPos]; simp only [hNotO, ↓reduceDIte]
          have hCastJw : ∀ {e₁ e₂ : BundledKruskalMode ℓ k m ⊕ Nat}
              (he₁ : e₁ ∈ kruskalWireModes hℓ hq1 hpL hpR R_mm)
              (he₂ : e₂ ∈ kruskalWireModes hℓ hq1 hpL hpR R_mm),
              e₁ = e₂ → (j_star ⟨e₁, he₁⟩).1 = (j_star ⟨e₂, he₂⟩).1 := by rintro _ _ _ _ rfl; rfl
          exact hCastJw _ _ hRO
        rw [hPmm, hStarPad (t % k) hOdd (Nat.mod_lt t hk)]

/-! ## Section 2: Kruskal Contraction Schedule & `arXiv Lemma 5.10(i)/(ii)` -/

/-- Target mode incidence of the `s`-th Kruskal input socket after contracting its `k + m` wiring
vertices via `contractIdBatch`. -/
private def kruskalTargetSockInc (ℓ k m : Nat) (s : Fin ℓ) : Finset (BundledKruskalMode ℓ k m ⊕ Nat) :=
  let h := (ℓ + 1) / 2
  if s.1 < h then
    (Finset.range k).image (fun c => kruskalBLMode (s.1 * k + c)) ∪
      (Finset.range m).image kruskalBIMode
  else
    (Finset.range k).image (fun c => kruskalCRMode ((s.1 - h) * k + c)) ∪
      (Finset.range m).image kruskalCIMode

/-- No Kruskal input-socket mode (`rowIn` or `colIn`) ever appears in `D_mm.modes`. -/
private theorem kruskal_inSocket_notMem_dmmModes {R : Type} [CommRing R] {ℓ q k m p sL sI sR : Nat}
    (hℓ : 2 ≤ ℓ) (hq1 : 1 ≤ q)
    (hpL : p + sL = ((ℓ + 1) / 2) * k) (hpI : p + sI = m) (hpR : p + sR = ((ℓ + 1) / 2) * k)
    (R_mm : (batchBilinearMap ((matMulSocketMap R q q q hq1 hq1 hq1).kroneckerPow p)
      q hq1 sL sI sR).Realization)
    (s : Fin ℓ) {e : BundledKruskalMode ℓ k m ⊕ Nat}
    (he : e ∈ embedModes ((bundledKruskalMap R ℓ q hq1 k m).inSockets s)) :
    let ι := kruskalRectEmbed (ℓ := ℓ) (k := k) (m := m) (p := p) (sL := sL) (sI := sI) (sR := sR)
      hℓ hpL hpR
    let hLen := kruskalRectEmbed_len (m := m) (sI := sI) hℓ hq1 hpL hpR R_mm.auxLen_pos
    e ∉ (reindexModesNet R_mm.core ι hLen).modes := by
  intro ι hLen hMem
  have hProps := kruskalWireModes_props hℓ hq1 hpL hpI hpR R_mm
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp he
  by_cases hB : Sum.inl x ∈ (reindexModesNet R_mm.core ι hLen).boundary
  · by_cases hO : Sum.inl x ∈ embedModes (bundledKruskalMap R ℓ q hq1 k m).outSocket
    · obtain ⟨y, hy, hEq⟩ := Finset.mem_map.mp hO
      have hxy : x = y := Sum.inl.inj hEq.symm
      subst hxy
      obtain ⟨_, _, hy'⟩ := Finset.mem_biUnion.mp hy
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hy'
      rcases Finset.mem_union.mp hx with hR | hC
      · obtain ⟨_, _, hEq2⟩ := Finset.mem_image.mp hR; cases hEq2
      · obtain ⟨_, _, hEq2⟩ := Finset.mem_image.mp hC; cases hEq2
    · obtain ⟨_, hEq⟩ := hProps.1 _ (Finset.mem_sdiff.mpr ⟨hB, hO⟩); cases hEq
  · obtain ⟨_, hEq⟩ := hProps.2.1 _ (Finset.mem_sdiff.mpr ⟨hMem, hB⟩); cases hEq

/-- Single-socket contraction step for `contractKruskalSockets`: contracts socket `r < ℓ` together
with its `k + m` wiring vertices `off + r * (k + m) + i` via `contractIdBatch`, leaving all
remaining `r` sockets, `r * (k + m)` wires, and `V_other` intact. -/
private theorem contractKruskalSockets_step {R : Type} [CommRing R] {ℓ q k m p sL sI sR : Nat}
    (hℓ : 2 ≤ ℓ) (hq1 : 1 ≤ q)
    (hpL : p + sL = ((ℓ + 1) / 2) * k) (hpI : p + sI = m) (hpR : p + sR = ((ℓ + 1) / 2) * k)
    (R_mm : (batchBilinearMap ((matMulSocketMap R q q q hq1 hq1 hq1).kroneckerPow p)
      q hq1 sL sI sR).Realization)
    (sockV : Fin ℓ → Nat) (hSockInj : Function.Injective sockV)
    (r : Nat) (hr : r < ℓ)
    (D : HyperTensorNet R ((constModeTyping (BundledKruskalMode ℓ k m) q hq1).extendNat
      (kruskalRectAuxLen q R_mm.auxLen) (kruskalRectAuxLen_pos hq1 R_mm.auxLen_pos)))
    (V_other : Finset Nat) :
    let A := bundledKruskalMap R ℓ q hq1 k m
    let J := constModeTyping (BundledKruskalMode ℓ k m) q hq1
    let auxLen := kruskalRectAuxLen q R_mm.auxLen
    let hAux := kruskalRectAuxLen_pos hq1 R_mm.auxLen_pos
    let J_ext := J.extendNat auxLen hAux
    let ι := kruskalRectEmbed (ℓ := ℓ) (k := k) (m := m) (p := p) (sL := sL) (sI := sI) (sR := sR)
      hℓ hpL hpR
    let hLen := kruskalRectEmbed_len (m := m) (sI := sI) hℓ hq1 hpL hpR R_mm.auxLen_pos
    let D_mm := reindexModesNet R_mm.core ι hLen
    let off := R_mm.core.freshVert
    D_mm.verts ⊆ V_other →
    (∀ u ∈ D_mm.verts, D.inc u = D_mm.inc u) →
    (∀ u ∈ V_other, ∀ s : Fin (r + 1), ∀ e ∈ embedModes (A.inSockets ⟨s.1, by omega⟩), e ∉ D.inc u) →
    Disjoint V_other ((Finset.range (r + 1)).attach.image fun s => sockV ⟨s.1, by
      have := Finset.mem_range.mp s.2; omega⟩) →
    Disjoint V_other (Finset.Ico off (off + (r + 1) * (k + m))) →
    Disjoint ((Finset.range (r + 1)).attach.image fun s => sockV ⟨s.1, by
      have := Finset.mem_range.mp s.2; omega⟩) (Finset.Ico off (off + (r + 1) * (k + m))) →
    D.verts = V_other ∪ ((Finset.range (r + 1)).attach.image fun s => sockV ⟨s.1, by
      have := Finset.mem_range.mp s.2; omega⟩) ∪ Finset.Ico off (off + (r + 1) * (k + m)) →
    (∀ s : Fin (r + 1), D.inc (sockV ⟨s.1, by omega⟩) = embedModes (A.inSockets ⟨s.1, by omega⟩)) →
    (∀ u ∈ Finset.Ico off (off + (r + 1) * (k + m)), D.inc u = kruskalWireInc ℓ k m off u) →
    D.boundary = embedModes A.outSocket →
    D.modes = D_mm.modes ∪ ((Finset.range (r + 1)).attach.biUnion fun s =>
      embedModes (A.inSockets ⟨s.1, by have := Finset.mem_range.mp s.2; omega⟩)) →
    ∃ (D₁ : HyperTensorNet R J_ext) (v_r : Nat) (wrap₁ : NetExec D₁ → NetExec D),
      (∀ rest : NetExec D₁, (wrap₁ rest).cost ≤ max (q * q ^ (k + m)) rest.cost) ∧
      v_r ∉ V_other ∪ ((Finset.range r).attach.image fun s => sockV ⟨s.1, by
        have := Finset.mem_range.mp s.2; omega⟩) ∪ Finset.Ico off (off + r * (k + m)) ∧
      D₁.verts = (insert v_r V_other) ∪ ((Finset.range r).attach.image fun s => sockV ⟨s.1, by
        have := Finset.mem_range.mp s.2; omega⟩) ∪ Finset.Ico off (off + r * (k + m)) ∧
      (∀ u ∈ V_other ∪ ((Finset.range r).attach.image fun s => sockV ⟨s.1, by
        have := Finset.mem_range.mp s.2; omega⟩) ∪ Finset.Ico off (off + r * (k + m)),
        D₁.inc u = D.inc u) ∧
      D₁.inc v_r = kruskalTargetSockInc ℓ k m ⟨r, hr⟩ ∧
      D₁.modes = D_mm.modes ∪ ((Finset.range r).attach.biUnion fun s =>
        embedModes (A.inSockets ⟨s.1, by have := Finset.mem_range.mp s.2; omega⟩)) ∧
      D₁.boundary = embedModes A.outSocket := by
  intro A J auxLen hAux J_ext ι hLen D_mm off hDmmSub hDmmInc hOtherNoIn hDisjOS hDisjOW
    hDisjSW hV hSockInc hWireInc hB hM
  let sr : Fin ℓ := ⟨r, hr⟩
  let h := (ℓ + 1) / 2
  let v0 := sockV sr
  let idV : Fin (k + m) → Nat := fun i => off + r * (k + m) + i.1
  let eOld : Fin (k + m) → BundledKruskalMode ℓ k m ⊕ Nat := fun i =>
    if hik : i.1 < k then Sum.inl (.rowIn sr ⟨i.1, hik⟩)
    else Sum.inl (.colIn sr ⟨i.1 - k, by omega⟩)
  let eNew : Fin (k + m) → BundledKruskalMode ℓ k m ⊕ Nat := fun i =>
    if i.1 < k then
      if r < h then kruskalBLMode (r * k + i.1) else kruskalCRMode ((r - h) * k + i.1)
    else
      if r < h then kruskalBIMode (i.1 - k) else kruskalCIMode (i.1 - k)
  have hIn := kruskalRectEmbed_in (R := R) hℓ hq1 hpL hpI hpR
  have hDmmBnd : D_mm.boundary = (embedModes (batchBilinearMap
      ((matMulSocketMap R q q q hq1 hq1 hq1).kroneckerPow p) q hq1 sL sI sR).allModes).map ι := by
    change R_mm.core.boundary.map ι = _; rw [R_mm.core_boundary]
  have hSockMem : v0 ∈ (Finset.range (r + 1)).attach.image (fun s => sockV ⟨s.1, by
      have := Finset.mem_range.mp s.2; omega⟩) :=
    Finset.mem_image.mpr ⟨⟨r, Finset.mem_range.mpr (Nat.lt_succ_self r)⟩, Finset.mem_attach _ _, rfl⟩
  have hv0V : v0 ∈ D.verts := hV ▸ Finset.mem_union_left _ (Finset.mem_union_right _ hSockMem)
  have hIdMem : ∀ i : Fin (k + m), idV i ∈ Finset.Ico off (off + (r + 1) * (k + m)) := fun i => by
    refine Finset.mem_Ico.mpr ⟨by dsimp only [idV]; omega, ?_⟩
    have : r * (k + m) + i.1 < (r + 1) * (k + m) := by
      calc r * (k + m) + i.1 < r * (k + m) + (k + m) := Nat.add_lt_add_left i.2 _
        _ = (r + 1) * (k + m) := by ring
    dsimp only [idV]; omega
  have hIdV : ∀ i : Fin (k + m), idV i ∈ D.verts ∧ idV i ≠ v0 := fun i =>
    ⟨hV ▸ Finset.mem_union_right _ (hIdMem i),
      fun hEq => Finset.disjoint_left.mp hDisjSW hSockMem (hEq ▸ hIdMem i)⟩
  have hSockInc0 : D.inc v0 = embedModes (A.inSockets sr) := hSockInc ⟨r, Nat.lt_succ_self r⟩
  have hEOldImg : Finset.univ.image eOld = embedModes (A.inSockets sr) := by
    ext e; simp only [Finset.mem_image, Finset.mem_univ, true_and, embedModes, A, bundledKruskalMap,
      Finset.mem_map, Finset.mem_union, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨i, rfl⟩
      dsimp only [eOld]; split_ifs with hik
      · exact ⟨_, Or.inl ⟨⟨i.1, hik⟩, rfl⟩, rfl⟩
      · exact ⟨_, Or.inr ⟨⟨i.1 - k, by omega⟩, rfl⟩, rfl⟩
    · rintro ⟨_, (⟨c, rfl⟩ | ⟨j, rfl⟩), rfl⟩
      · refine ⟨⟨c.1, by omega⟩, ?_⟩; dsimp only [eOld]; simp [c.2]
      · refine ⟨⟨k + j.1, by omega⟩, ?_⟩
        dsimp only [eOld]; simp only [show ¬(k + j.1 < k) by omega, ↓reduceDIte]
        congr 1; congr 1; exact Fin.ext (Nat.add_sub_cancel_left k j.1)
  have hENewImg : Finset.univ.image eNew = kruskalTargetSockInc ℓ k m sr := by
    ext e; simp only [Finset.mem_image, Finset.mem_univ, true_and, kruskalTargetSockInc, sr]
    by_cases hrh : r < (ℓ + 1) / 2
    · simp only [hrh, ↓reduceIte, Finset.mem_union, Finset.mem_image, Finset.mem_range, eNew, h]
      constructor
      · rintro ⟨i, rfl⟩
        split_ifs with hik
        · exact Or.inl ⟨i.1, hik, rfl⟩
        · exact Or.inr ⟨i.1 - k, by omega, rfl⟩
      · rintro (⟨c, hc, rfl⟩ | ⟨j, hj, rfl⟩)
        · exact ⟨⟨c, by omega⟩, by simp [hc]⟩
        · exact ⟨⟨k + j, by omega⟩, by simp [show ¬(k + j < k) by omega]⟩
    · simp only [hrh, ↓reduceIte, Finset.mem_union, Finset.mem_image, Finset.mem_range, eNew, h]
      constructor
      · rintro ⟨i, rfl⟩
        split_ifs with hik
        · exact Or.inl ⟨i.1, hik, rfl⟩
        · exact Or.inr ⟨i.1 - k, by omega, rfl⟩
      · rintro (⟨c, hc, rfl⟩ | ⟨j, hj, rfl⟩)
        · exact ⟨⟨c, by omega⟩, by simp [hc]⟩
        · exact ⟨⟨k + j, by omega⟩, by simp [show ¬(k + j < k) by omega]⟩
  have hENewInDmm : ∀ i : Fin (k + m), eNew i ∈ D_mm.boundary := fun i => by
    rw [hDmmBnd]
    let A_rect := batchBilinearMap ((matMulSocketMap R q q q hq1 hq1 hq1).kroneckerPow p)
      q hq1 sL sI sR
    have hSub0 : (embedModes (A_rect.inSockets 0)).map ι ⊆ (embedModes A_rect.allModes).map ι :=
      Finset.map_subset_map.mpr (Finset.map_subset_map.mpr fun _ hx =>
        Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, hx⟩))
    have hSub1 : (embedModes (A_rect.inSockets 1)).map ι ⊆ (embedModes A_rect.allModes).map ι :=
      Finset.map_subset_map.mpr (Finset.map_subset_map.mpr fun _ hx =>
        Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨1, Finset.mem_univ _, hx⟩))
    dsimp only [eNew]; split_ifs with hik hrh hrh
    · have hLt : r * k + i.1 < ((ℓ + 1) / 2) * k := by
        have : (r + 1) * k ≤ ((ℓ + 1) / 2) * k := Nat.mul_le_mul_right k hrh
        calc r * k + i.1 < r * k + k := Nat.add_lt_add_left hik _
          _ = (r + 1) * k := by ring
          _ ≤ ((ℓ + 1) / 2) * k := this
      exact hSub0 (hIn.1.symm ▸ Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hLt)))
    · have hLt : (r - h) * k + i.1 < ((ℓ + 1) / 2) * k := by
        have hSub : r - h < (ℓ + 1) / 2 := by dsimp only [h] at *; omega
        have : (r - h + 1) * k ≤ ((ℓ + 1) / 2) * k := Nat.mul_le_mul_right k hSub
        calc (r - h) * k + i.1 < (r - h) * k + k := Nat.add_lt_add_left hik _
          _ = (r - h + 1) * k := by ring
          _ ≤ ((ℓ + 1) / 2) * k := this
      exact hSub1 (hIn.2.symm ▸ Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hLt)))
    · exact hSub0 (hIn.1.symm ▸ Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))))
    · exact hSub1 (hIn.2.symm ▸ Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))))
  have hIdInc : ∀ i : Fin (k + m), D.inc (idV i) = {eOld i, eNew i} := fun i => by
    rw [hWireInc (idV i) (hIdMem i)]
    unfold kruskalWireInc
    have hkm : 0 < k + m := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
    have hLtEll : idV i < off + ℓ * (k + m) := by
      have := (Finset.mem_Ico.mp (hIdMem i)).2
      have : (r + 1) * (k + m) ≤ ℓ * (k + m) := Nat.mul_le_mul_right (k + m) hr
      omega
    have h1 : off ≤ idV i ∧ idV i < off + ℓ * (k + m) := ⟨by dsimp only [idV]; omega, hLtEll⟩
    simp only [h1, and_true, ↓reduceDIte]
    have hSub : idV i - off = r * (k + m) + i.1 := by dsimp only [idV]; omega
    have hDiv : (idV i - off) / (k + m) = r := by
      rw [hSub, Nat.mul_comm r (k + m), Nat.mul_add_div hkm, Nat.div_eq_of_lt i.2, add_zero]
    have hMod : (idV i - off) % (k + m) = i.1 := by
      rw [hSub, Nat.mul_comm r (k + m), Nat.mul_add_mod, Nat.mod_eq_of_lt i.2]
    by_cases hik : i.1 < k
    · have hik' : (idV i - off) % (k + m) < k := by rw [hMod]; exact hik
      simp only [hik', hik, ↓reduceDIte, ↓reduceIte, eOld, eNew]
      have hE1 : (⟨(idV i - off) / (k + m), by rw [hDiv]; exact hr⟩ : Fin ℓ) = sr ∧
          (⟨(idV i - off) % (k + m), hik'⟩ : Fin k) = ⟨i.1, hik⟩ := ⟨Fin.ext hDiv, Fin.ext hMod⟩
      rw [hE1.1, hE1.2, hDiv, hMod]
    · have hik' : ¬((idV i - off) % (k + m) < k) := by rw [hMod]; exact hik
      simp only [hik', hik, ↓reduceDIte, ↓reduceIte, eOld, eNew]
      have hE1 : (⟨(idV i - off) / (k + m), by rw [hDiv]; exact hr⟩ : Fin ℓ) = sr ∧
          (⟨(idV i - off) % (k + m) - k, by rw [hMod]; omega⟩ : Fin m) = ⟨i.1 - k, by omega⟩ :=
        ⟨Fin.ext hDiv, Fin.ext (by change (idV i - off) % (k + m) - k = i.1 - k; rw [hMod])⟩
      rw [hE1.1, hE1.2, hDiv, hMod]
  have hEOldInj : Function.Injective eOld := fun i j hEq => by
    dsimp only [eOld] at hEq; split_ifs at hEq with hi hj hj
    · simp only [Sum.inl.injEq, BundledKruskalMode.rowIn.injEq, Fin.ext_iff] at hEq
      exact Fin.ext hEq.2
    · cases hEq
    · cases hEq
    · simp only [Sum.inl.injEq, BundledKruskalMode.colIn.injEq, Fin.ext_iff] at hEq
      exact Fin.ext (by omega)
  have hENewInj : Function.Injective eNew := fun i j hEq => by
    dsimp only [eNew] at hEq; split_ifs at hEq with hi hrh hj hrh2 hj hrh2
    · simp only [kruskalBLMode, Sum.inr.injEq] at hEq; exact Fin.ext (by omega)
    · simp only [kruskalBLMode, kruskalBIMode, Sum.inr.injEq] at hEq; omega
    · simp only [kruskalCRMode, Sum.inr.injEq] at hEq; exact Fin.ext (by omega)
    · simp only [kruskalCRMode, kruskalCIMode, Sum.inr.injEq] at hEq; omega
    · simp only [kruskalBIMode, kruskalBLMode, Sum.inr.injEq] at hEq; omega
    · simp only [kruskalBIMode, Sum.inr.injEq] at hEq; exact Fin.ext (by omega)
    · simp only [kruskalCIMode, kruskalCRMode, Sum.inr.injEq] at hEq; omega
    · simp only [kruskalCIMode, Sum.inr.injEq] at hEq; exact Fin.ext (by omega)
  have hENewLen : ∀ i, J_ext.len (eNew i) = q := fun i => by
    dsimp only [eNew, J_ext, ModeTyping.extendNat, auxLen, kruskalRectAuxLen]
    split_ifs <;> simp [kruskalBLMode, kruskalBIMode, kruskalCIMode, kruskalCRMode,
      show ∀ t, (6 * t + 1) % 6 ≠ 5 by omega, show ∀ t, (6 * t + 2) % 6 ≠ 5 by omega,
      show ∀ t, (6 * t + 3) % 6 ≠ 5 by omega, show ∀ t, (6 * t + 4) % 6 ≠ 5 by omega]
  have hENewInr : ∀ i, ∃ u : Nat, eNew i = Sum.inr u := fun i => by
    dsimp only [eNew]; split_ifs <;> exact ⟨_, rfl⟩
  have hEOldInl : ∀ i, ∃ x : BundledKruskalMode ℓ k m, eOld i = Sum.inl x := fun i => by
    dsimp only [eOld]; split_ifs <;> exact ⟨_, rfl⟩
  have hVolV0 : J_ext.modeVol (D.inc v0) = q ^ (k + m) := by
    rw [hSockInc0, ← hEOldImg]; unfold ModeTyping.modeVol
    rw [Finset.prod_image (fun _ _ _ _ h => hEOldInj h)]
    have hLen : ∀ i : Fin (k + m), J_ext.len (eOld i) = q := fun i => by
      dsimp only [eOld]; split_ifs <;> rfl
    simp [hLen]
  obtain ⟨D₁, v_r, wrap₁, hCost₁, _, hv_rV, hv_rN, hV₁, hIncO₁, hIncVr, hM₁, hB₁⟩ :=
    contractIdBatch q (k + m) D v0 idV eOld eNew hv0V
      (fun _ _ h => Fin.ext (by dsimp only [idV] at h; omega)) hIdV hEOldInj hENewInj
      (fun i => ⟨by dsimp only [eOld]; split_ifs <;> rfl, hENewLen i⟩)
      (fun i => hSockInc0.symm ▸ hEOldImg.symm ▸ Finset.mem_image_of_mem eOld (Finset.mem_univ i))
      (fun i h => by
        rw [hSockInc0] at h; obtain ⟨_, _, hEq⟩ := Finset.mem_map.mp h
        obtain ⟨_, hInr⟩ := hENewInr i; rw [hInr] at hEq; cases hEq)
      (fun i j hEq => by
        obtain ⟨_, h1⟩ := hEOldInl i; obtain ⟨_, h2⟩ := hENewInr j; rw [h1, h2] at hEq; cases hEq)
      (fun i h => by
        rw [hB] at h; obtain ⟨x, hx, hEq⟩ := Finset.mem_map.mp h
        obtain ⟨_, _, hx'⟩ := Finset.mem_biUnion.mp hx; obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx'
        dsimp only [eOld] at hEq; split_ifs at hEq <;> cases hEq)
      hIdInc
      (fun i z hz hzV0 hzId hzi => by
        rw [hV] at hz; rcases Finset.mem_union.mp hz with hzOS | hzW
        · rcases Finset.mem_union.mp hzOS with hzO | hzS
          · exact hOtherNoIn z hzO ⟨r, Nat.lt_succ_self r⟩ (eOld i)
              (hEOldImg.symm ▸ Finset.mem_image_of_mem eOld (Finset.mem_univ i)) hzi
          · obtain ⟨⟨s, hs⟩, _, rfl⟩ := Finset.mem_image.mp hzS
            have hsLt := Finset.mem_range.mp hs
            rw [hSockInc ⟨s, hsLt⟩] at hzi
            obtain ⟨x, hx, hEq⟩ := Finset.mem_map.mp hzi
            simp only [Function.Embedding.coeFn_mk] at hEq
            have hsr : s = r := by
              rcases Finset.mem_union.mp hx with hR | hC
              · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hR
                dsimp only [eOld] at hEq; split_ifs at hEq
                · simp only [Sum.inl.injEq, BundledKruskalMode.rowIn.injEq, Fin.ext_iff] at hEq
                  exact hEq.1
                · cases hEq
              · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hC
                dsimp only [eOld] at hEq; split_ifs at hEq
                · cases hEq
                · simp only [Sum.inl.injEq, BundledKruskalMode.colIn.injEq, Fin.ext_iff] at hEq
                  exact hEq.1
            exact hzV0 (congrArg sockV (Fin.ext hsr))
        · rw [hWireInc z hzW] at hzi; unfold kruskalWireInc at hzi
          have hkm : 0 < k + m := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
          have h1 : off ≤ z ∧ z < off + ℓ * (k + m) := by
            have := Finset.mem_Ico.mp hzW
            have : (r + 1) * (k + m) ≤ ℓ * (k + m) := Nat.mul_le_mul_right (k + m) hr
            omega
          simp only [h1, and_true, ↓reduceDIte] at hzi
          by_cases hzk : (z - off) % (k + m) < k
          · simp only [hzk, ↓reduceDIte] at hzi
            rcases Finset.mem_insert.mp hzi with hEq | hInr
            · dsimp only [eOld] at hEq; split_ifs at hEq with hik
              · simp only [Sum.inl.injEq, BundledKruskalMode.rowIn.injEq, Fin.ext_iff] at hEq
                apply hzId
                have hDiv : (z - off) / (k + m) = r := hEq.1.symm
                have hMod : (z - off) % (k + m) = i.1 := hEq.2.symm
                have hDM := Nat.div_add_mod (z - off) (k + m)
                rw [hDiv, Nat.mul_comm] at hDM
                dsimp only [idV]; omega
              · cases hEq
            · rw [Finset.mem_singleton] at hInr
              obtain ⟨_, hInl⟩ := hEOldInl i; rw [hInl] at hInr
              split_ifs at hInr <;> cases hInr
          · simp only [hzk, ↓reduceDIte] at hzi
            rcases Finset.mem_insert.mp hzi with hEq | hInr
            · dsimp only [eOld] at hEq; split_ifs at hEq with hik
              · cases hEq
              · simp only [Sum.inl.injEq, BundledKruskalMode.colIn.injEq, Fin.ext_iff] at hEq
                apply hzId
                have hDiv : (z - off) / (k + m) = r := hEq.1.symm
                have hMod : (z - off) % (k + m) - k = i.1 - k := hEq.2.symm
                have hDM := Nat.div_add_mod (z - off) (k + m)
                rw [hDiv, Nat.mul_comm] at hDM
                dsimp only [idV]; omega
            · rw [Finset.mem_singleton] at hInr
              obtain ⟨_, hInl⟩ := hEOldInl i; rw [hInl] at hInr
              split_ifs at hInr <;> cases hInr)
      (fun i => by
        refine Or.inr ?_
        obtain ⟨z, hzD, hzi⟩ := D_mm.nondegenerate (eNew i) (D_mm.boundary_sub (hENewInDmm i))
        have hzO : z ∈ V_other := hDmmSub hzD
        exact ⟨z, hV ▸ Finset.mem_union_left _ (Finset.mem_union_left _ hzO),
          fun hEq => Finset.disjoint_left.mp hDisjOS hzO (hEq ▸ hSockMem),
          fun j hEq => Finset.disjoint_left.mp hDisjOW hzO (hEq ▸ hIdMem j),
          (hDmmInc z hzD).symm ▸ hzi⟩)
      (fun e he hNe => by
        rw [hSockInc0, ← hEOldImg] at he
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
        exact False.elim (hNe i rfl))
  have hIncVr' : D₁.inc v_r = kruskalTargetSockInc ℓ k m sr := by
    rw [hIncVr, hSockInc0, hEOldImg, Finset.sdiff_self, Finset.empty_union, hENewImg]
  have hRestV : D.verts \ insert v0 (Finset.univ.image idV) =
      V_other ∪ ((Finset.range r).attach.image fun s => sockV ⟨s.1, by
        have := Finset.mem_range.mp s.2; omega⟩) ∪ Finset.Ico off (off + r * (k + m)) := by
    ext x; simp only [Finset.mem_sdiff, hV, Finset.mem_union, Finset.mem_insert, Finset.mem_image,
      Finset.mem_univ, true_and, Finset.mem_attach, Finset.mem_Ico]
    constructor
    · rintro ⟨((hxO | ⟨⟨s, hs⟩, rfl⟩) | ⟨hx1, hx2⟩), hN⟩
      · exact Or.inl (Or.inl hxO)
      · have hsLt := Finset.mem_range.mp hs
        by_cases hsr : s < r
        · exact Or.inl (Or.inr ⟨⟨s, Finset.mem_range.mpr hsr⟩, rfl⟩)
        · exfalso; apply hN; left; exact congrArg sockV (Fin.ext (by dsimp only [sr]; omega))
      · by_cases hxr : x < off + r * (k + m)
        · exact Or.inr ⟨hx1, hxr⟩
        · exfalso; apply hN; right
          have hLt : x - (off + r * (k + m)) < k + m := by
            have : (r + 1) * (k + m) = r * (k + m) + (k + m) := by ring
            omega
          exact ⟨⟨x - (off + r * (k + m)), hLt⟩, by dsimp only [idV]; omega⟩
    · rintro ((hxO | ⟨⟨s, hs⟩, rfl⟩) | ⟨hx1, hx2⟩)
      · refine ⟨Or.inl (Or.inl hxO), fun h => h.elim
          (fun hEq => Finset.disjoint_left.mp hDisjOS hxO (hEq ▸ hSockMem))
          (fun ⟨i, hEq⟩ => Finset.disjoint_left.mp hDisjOW hxO (hEq ▸ hIdMem i))⟩
      · have hsLt := Finset.mem_range.mp hs
        have hMem1 : sockV ⟨s, by omega⟩ ∈ (Finset.range (r + 1)).attach.image (fun s =>
            sockV ⟨s.1, by have := Finset.mem_range.mp s.2; omega⟩) :=
          Finset.mem_image.mpr ⟨⟨s, Finset.mem_range.mpr (by omega)⟩, Finset.mem_attach _ _, rfl⟩
        refine ⟨Or.inl (Or.inr ⟨⟨s, Finset.mem_range.mpr (by omega)⟩, rfl⟩), ?_⟩
        rintro (hEq | ⟨i, hEq⟩)
        · have := Fin.ext_iff.mp (hSockInj hEq); dsimp only [sr] at this; omega
        · exact Finset.disjoint_left.mp hDisjSW hMem1 (hEq ▸ hIdMem i)
      · have hLt1 : x < off + (r + 1) * (k + m) := by
          have : (r + 1) * (k + m) = r * (k + m) + (k + m) := by ring
          omega
        have hMemW : x ∈ Finset.Ico off (off + (r + 1) * (k + m)) := Finset.mem_Ico.mpr ⟨hx1, hLt1⟩
        refine ⟨Or.inr ⟨hx1, hLt1⟩, fun h => h.elim
          (fun hEq => Finset.disjoint_left.mp hDisjSW hSockMem (hEq ▸ hMemW))
          (fun ⟨i, hEq⟩ => by dsimp only [idV] at hEq; omega)⟩
  have hvrNotRest : v_r ∉ V_other ∪ ((Finset.range r).attach.image fun s => sockV ⟨s.1, by
        have := Finset.mem_range.mp s.2; omega⟩) ∪ Finset.Ico off (off + r * (k + m)) :=
    hRestV ▸ hv_rN
  have hIncUnch : ∀ u ∈ V_other ∪ ((Finset.range r).attach.image fun s => sockV ⟨s.1, by
        have := Finset.mem_range.mp s.2; omega⟩) ∪ Finset.Ico off (off + r * (k + m)),
      D₁.inc u = D.inc u := fun u hu => hIncO₁ u (hRestV.symm ▸ hu)
  have hModes1 : D₁.modes = D_mm.modes ∪ ((Finset.range r).attach.biUnion fun s =>
      embedModes (A.inSockets ⟨s.1, by have := Finset.mem_range.mp s.2; omega⟩)) := by
    rw [hM₁, hM, hEOldImg]
    ext e; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_biUnion, Finset.mem_attach,
      true_and]
    constructor
    · rintro ⟨hDmm | ⟨⟨s, hs⟩, hsE⟩, hNSr⟩
      · exact Or.inl hDmm
      · have hsLt := Finset.mem_range.mp hs
        by_cases hsr : s < r
        · exact Or.inr ⟨⟨s, Finset.mem_range.mpr hsr⟩, hsE⟩
        · exfalso; apply hNSr
          have hEq : (⟨s, by omega⟩ : Fin ℓ) = sr := Fin.ext (by dsimp only [sr]; omega)
          exact hEq ▸ hsE
    · rintro (hDmm | ⟨⟨s, hs⟩, hsE⟩)
      · exact ⟨Or.inl hDmm, fun hSr =>
          kruskal_inSocket_notMem_dmmModes hℓ hq1 hpL hpI hpR R_mm sr hSr hDmm⟩
      · have hsLt := Finset.mem_range.mp hs
        refine ⟨Or.inr ⟨⟨s, Finset.mem_range.mpr (by omega)⟩, hsE⟩, fun hSr => ?_⟩
        obtain ⟨x, hx, hEq⟩ := Finset.mem_map.mp hsE
        obtain ⟨y, hy, hEq2⟩ := Finset.mem_map.mp hSr
        have hxy : x = y := Sum.inl.inj (hEq.trans hEq2.symm)
        subst hxy
        rcases Finset.mem_union.mp hx with hR | hC <;> rcases Finset.mem_union.mp hy with hR2 | hC2
        · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hR
          obtain ⟨_, _, hEq3⟩ := Finset.mem_image.mp hR2
          simp only [BundledKruskalMode.rowIn.injEq, Fin.ext_iff] at hEq3
          dsimp only [sr] at hEq3; omega
        · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hR
          obtain ⟨_, _, hEq3⟩ := Finset.mem_image.mp hC2; cases hEq3
        · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hC
          obtain ⟨_, _, hEq3⟩ := Finset.mem_image.mp hR2; cases hEq3
        · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hC
          obtain ⟨_, _, hEq3⟩ := Finset.mem_image.mp hC2
          simp only [BundledKruskalMode.colIn.injEq, Fin.ext_iff] at hEq3
          dsimp only [sr] at hEq3; omega
  refine ⟨D₁, v_r, wrap₁, fun rest => ?_, hvrNotRest,
    by rw [hV₁, hRestV]; ext x; simp only [Finset.mem_insert, Finset.mem_union]; tauto,
    hIncUnch, hIncVr', hModes1, hB₁.trans hB⟩
  refine le_trans (hCost₁ rest) (max_le ?_ (le_max_right _ _))
  rw [hVolV0]; split_ifs
  · exact Nat.zero_le _
  · exact le_max_left _ _

/-- Stage 1 of the Kruskal contraction schedule: inductively contracts the first `r ≤ ℓ` sockets
`sockV ⟨0, _⟩, ..., sockV ⟨r-1, _⟩` with their `k + m` degree-2 `I_q` wiring vertices at
`off + s * (k + m) + i`, achieving step cost `≤ q * q ^ (k + m)`. -/
private theorem contractKruskalSockets {R : Type} [CommRing R] {ℓ q k m p sL sI sR : Nat}
    (hℓ : 2 ≤ ℓ) (hq1 : 1 ≤ q)
    (hpL : p + sL = ((ℓ + 1) / 2) * k) (hpI : p + sI = m) (hpR : p + sR = ((ℓ + 1) / 2) * k)
    (R_mm : (batchBilinearMap ((matMulSocketMap R q q q hq1 hq1 hq1).kroneckerPow p)
      q hq1 sL sI sR).Realization)
    (sockV : Fin ℓ → Nat) (hSockInj : Function.Injective sockV) :
    let A := bundledKruskalMap R ℓ q hq1 k m
    let J := constModeTyping (BundledKruskalMode ℓ k m) q hq1
    let auxLen := kruskalRectAuxLen q R_mm.auxLen
    let hAux := kruskalRectAuxLen_pos hq1 R_mm.auxLen_pos
    let J_ext := J.extendNat auxLen hAux
    let ι := kruskalRectEmbed (ℓ := ℓ) (k := k) (m := m) (p := p) (sL := sL) (sI := sI) (sR := sR)
      hℓ hpL hpR
    let hLen := kruskalRectEmbed_len (m := m) (sI := sI) hℓ hq1 hpL hpR R_mm.auxLen_pos
    let D_mm := reindexModesNet R_mm.core ι hLen
    let off := R_mm.core.freshVert
    ∀ (r : Nat) (hr : r ≤ ℓ) (D : HyperTensorNet R J_ext) (V_other : Finset Nat),
      D_mm.verts ⊆ V_other →
      (∀ u ∈ D_mm.verts, D.inc u = D_mm.inc u) →
      (∀ u ∈ V_other, ∀ s : Fin r, ∀ e ∈ embedModes (A.inSockets ⟨s.1, by omega⟩), e ∉ D.inc u) →
      Disjoint V_other ((Finset.range r).attach.image fun s => sockV ⟨s.1, by
        have := Finset.mem_range.mp s.2; omega⟩) →
      Disjoint V_other (Finset.Ico off (off + r * (k + m))) →
      Disjoint ((Finset.range r).attach.image fun s => sockV ⟨s.1, by
        have := Finset.mem_range.mp s.2; omega⟩) (Finset.Ico off (off + r * (k + m))) →
      D.verts = V_other ∪ ((Finset.range r).attach.image fun s => sockV ⟨s.1, by
        have := Finset.mem_range.mp s.2; omega⟩) ∪ Finset.Ico off (off + r * (k + m)) →
      (∀ s : Fin r, D.inc (sockV ⟨s.1, by omega⟩) = embedModes (A.inSockets ⟨s.1, by omega⟩)) →
      (∀ u ∈ Finset.Ico off (off + r * (k + m)), D.inc u = kruskalWireInc ℓ k m off u) →
      D.boundary = embedModes A.outSocket →
      D.modes = D_mm.modes ∪ ((Finset.range r).attach.biUnion fun s =>
        embedModes (A.inSockets ⟨s.1, by have := Finset.mem_range.mp s.2; omega⟩)) →
      ∃ (D' : HyperTensorNet R J_ext) (resV : Fin r → Nat) (wrap : NetExec D' → NetExec D),
        (∀ rest : NetExec D', (wrap rest).cost ≤ max (q * q ^ (k + m)) rest.cost) ∧
        Function.Injective resV ∧
        Disjoint V_other (Finset.univ.image resV) ∧
        D'.verts = V_other ∪ Finset.univ.image resV ∧
        (∀ u ∈ V_other, D'.inc u = D.inc u) ∧
        (∀ s : Fin r, D'.inc (resV s) = kruskalTargetSockInc ℓ k m ⟨s.1, by omega⟩) ∧
        D'.modes = D_mm.modes ∧
        D'.boundary = embedModes A.outSocket := by
  intro A J auxLen hAux J_ext ι hLen D_mm off r
  induction r with
  | zero =>
      intro _ D V_other _ _ _ _ _ _ hV _ _ hB hM
      have hV' : D.verts = V_other := by simpa using hV
      have hM' : D.modes = D_mm.modes := by simpa using hM
      refine ⟨D, Fin.elim0, id, fun _ => le_max_right _ _, fun a => Fin.elim0 a,
        by simp, by simpa using hV', fun _ _ => rfl, fun s => Fin.elim0 s, hM', hB⟩
  | succ r ih =>
      intro hr D V_other hDmmSub hDmmInc hOtherNoIn hDisjOS hDisjOW hDisjSW hV hSockInc hWireInc hB hM
      obtain ⟨D₁, v_r, wrap₁, hCost₁, hvrNotRest, hV₁, hIncUnch, hIncVr', hModes1, hB₁⟩ :=
        contractKruskalSockets_step hℓ hq1 hpL hpI hpR R_mm sockV hSockInj r hr D V_other
          hDmmSub hDmmInc hOtherNoIn hDisjOS hDisjOW hDisjSW hV hSockInc hWireInc hB hM
      obtain ⟨D', resPrev, wrap', hCost', hInjPrev, hDisjPrev, hV', hIncPrev, hResInc, hM', hB'⟩ :=
        ih (by omega) D₁ (insert v_r V_other)
          (hDmmSub.trans (Finset.subset_insert _ _))
          (fun u hu => (hIncUnch u (Finset.mem_union_left _ (Finset.mem_union_left _ (hDmmSub hu)))).trans
            (hDmmInc u hu))
          (fun u hu s e he hei => by
            rcases Finset.mem_insert.mp hu with rfl | huO
            · rw [hIncVr'] at hei; obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp he
              dsimp only [kruskalTargetSockInc] at hei; split_ifs at hei <;>
              · rcases Finset.mem_union.mp hei with h1 | h2 <;>
                · obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp (by assumption); cases hEq
            · rw [hIncUnch u (Finset.mem_union_left _ (Finset.mem_union_left _ huO))] at hei
              exact hOtherNoIn u huO ⟨s.1, by omega⟩ e he hei)
          (Finset.disjoint_insert_left.mpr ⟨fun h => hvrNotRest (Finset.mem_union_left _ (Finset.mem_union_right _ h)),
            Finset.disjoint_of_subset_right (fun x hx => by
              obtain ⟨⟨s, hs⟩, _, rfl⟩ := Finset.mem_image.mp hx
              exact Finset.mem_image.mpr ⟨⟨s, Finset.mem_range.mpr (by have := Finset.mem_range.mp hs; omega)⟩,
                Finset.mem_attach _ _, rfl⟩) hDisjOS⟩)
          (Finset.disjoint_insert_left.mpr ⟨fun h => hvrNotRest (Finset.mem_union_right _ h),
            Finset.disjoint_of_subset_right (Finset.Ico_subset_Ico_right (by
              have : r * (k + m) ≤ (r + 1) * (k + m) := Nat.mul_le_mul_right (k + m) (Nat.le_succ r)
              omega)) hDisjOW⟩)
          (hDisjSW.mono (fun x hx => by
              obtain ⟨⟨s, hs⟩, _, rfl⟩ := Finset.mem_image.mp hx
              exact Finset.mem_image.mpr ⟨⟨s, Finset.mem_range.mpr (by have := Finset.mem_range.mp hs; omega)⟩,
                Finset.mem_attach _ _, rfl⟩)
            (Finset.Ico_subset_Ico_right (by
              have : r * (k + m) ≤ (r + 1) * (k + m) := Nat.mul_le_mul_right (k + m) (Nat.le_succ r)
              omega)))
          hV₁
          (fun s => (hIncUnch _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨⟨s.1, Finset.mem_range.mpr s.2⟩, Finset.mem_attach _ _, rfl⟩)))).trans
            (hSockInc ⟨s.1, by omega⟩))
          (fun u hu => (hIncUnch u (Finset.mem_union_right _ hu)).trans
            (hWireInc u (Finset.Ico_subset_Ico_right (by
              have : r * (k + m) ≤ (r + 1) * (k + m) := Nat.mul_le_mul_right (k + m) (Nat.le_succ r)
              omega) hu)))
          hB₁
          hModes1
      let resV : Fin (r + 1) → Nat := fun s => if hs : s.1 < r then resPrev ⟨s.1, hs⟩ else v_r
      have hImgRes : Finset.univ.image resV = insert v_r (Finset.univ.image resPrev) := by
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, resV]
        constructor
        · rintro ⟨s, rfl⟩
          by_cases hs : s.1 < r
          · simp only [hs, ↓reduceDIte]; exact Or.inr ⟨⟨s.1, hs⟩, rfl⟩
          · simp only [hs, ↓reduceDIte]; exact Or.inl trivial
        · rintro (rfl | ⟨s, rfl⟩)
          · exact ⟨⟨r, Nat.lt_succ_self r⟩, by simp⟩
          · exact ⟨⟨s.1, by omega⟩, by simp [s.2]⟩
      refine ⟨D', resV, fun rest => wrap₁ (wrap' rest), fun rest => ?_, ?_, ?_, ?_,
        fun u hu => (hIncPrev u (Finset.mem_insert_of_mem hu)).trans
          (hIncUnch u (Finset.mem_union_left _ (Finset.mem_union_left _ hu))),
        fun s => ?_, hM', hB'⟩
      · exact le_trans (hCost₁ (wrap' rest)) (max_le (le_max_left _ _) (hCost' rest))
      · intro a b hEq
        dsimp only [resV] at hEq
        by_cases ha : a.1 < r <;> by_cases hb : b.1 < r
        · simp only [ha, hb, ↓reduceDIte] at hEq
          have := Fin.ext_iff.mp (hInjPrev hEq); exact Fin.ext this
        · simp only [ha, hb, ↓reduceDIte] at hEq
          exact False.elim (Finset.disjoint_left.mp hDisjPrev (Finset.mem_insert_self v_r V_other)
            (hEq ▸ Finset.mem_image_of_mem resPrev (Finset.mem_univ _)))
        · simp only [ha, hb, ↓reduceDIte] at hEq
          exact False.elim (Finset.disjoint_left.mp hDisjPrev (Finset.mem_insert_self v_r V_other)
            (hEq.symm ▸ Finset.mem_image_of_mem resPrev (Finset.mem_univ _)))
        · exact Fin.ext (by omega)
      · rw [hImgRes, Finset.disjoint_insert_right]
        exact ⟨fun h => hvrNotRest (Finset.mem_union_left _ (Finset.mem_union_left _ h)),
          Finset.disjoint_of_subset_left (Finset.subset_insert v_r V_other) hDisjPrev⟩
      · rw [hV', hImgRes]; ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
      · dsimp only [resV]; split_ifs with hs
        · exact hResInc ⟨s.1, hs⟩
        · have hsEq : (⟨s.1, by omega⟩ : Fin ℓ) = ⟨r, hr⟩ :=
            Fin.ext (by change s.1 = r; have := s.2; omega)
          rw [hsEq, hIncPrev v_r (Finset.mem_insert_self _ _), hIncVr']

/-- Stages 3–4 of `bundledKruskalMap_cost_le_of_rectMatMul`: replays `E_mm` on `D3` (whose vertices
are `insert v_R (insert v_L (D_mm.verts ∪ V_padOut))`) and finishes `V_padOut` in at most one final
contraction step of cost `≤ q ^ (2 * (((ℓ + 1) / 2) * k))`. -/
private theorem kruskal_replay_stage34 {R : Type} [CommRing R] {ℓ q k m p sL sI sR : Nat}
    (hℓ : 2 ≤ ℓ) (hq1 : 1 ≤ q)
    (hpL : p + sL = ((ℓ + 1) / 2) * k) (_hpI : p + sI = m) (hpR : p + sR = ((ℓ + 1) / 2) * k)
    (R_mm : (batchBilinearMap ((matMulSocketMap R q q q hq1 hq1 hq1).kroneckerPow p)
      q hq1 sL sI sR).Realization)
    (E_mm : NetExec R_mm.net)
    (D3 : HyperTensorNet R ((constModeTyping (BundledKruskalMode ℓ k m) q hq1).extendNat
      (kruskalRectAuxLen q R_mm.auxLen) (kruskalRectAuxLen_pos hq1 R_mm.auxLen_pos)))
    (v_L v_R : Nat) :
    let A := bundledKruskalMap R ℓ q hq1 k m
    let A_rect := batchBilinearMap ((matMulSocketMap R q q q hq1 hq1 hq1).kroneckerPow p)
      q hq1 sL sI sR
    let ι := kruskalRectEmbed (ℓ := ℓ) (k := k) (m := m) (p := p) (sL := sL) (sI := sI) (sR := sR)
      hℓ hpL hpR
    let hLen := kruskalRectEmbed_len (m := m) (sI := sI) hℓ hq1 hpL hpR R_mm.auxLen_pos
    let D_mm := reindexModesNet R_mm.core ι hLen
    let offPad := R_mm.core.freshVert + ℓ * (k + m)
    let V_padOut : Finset Nat := if ℓ < 2 * ((ℓ + 1) / 2) then
      Finset.Ico (offPad + k) (offPad + 2 * k) else ∅
    v_L ∉ D_mm.verts ∪ V_padOut →
    v_R ∉ insert v_L (D_mm.verts ∪ V_padOut) →
    D3.verts = insert v_R (insert v_L (D_mm.verts ∪ V_padOut)) →
    D3.modes = D_mm.modes →
    D3.boundary = embedModes A.outSocket →
    (∀ u ∈ D_mm.verts, D3.inc u = D_mm.inc u) →
    D3.inc v_L = (embedModes (A_rect.inSockets 0)).map ι →
    D3.inc v_R = (embedModes (A_rect.inSockets 1)).map ι →
    (∀ z ∈ V_padOut, D3.inc z = {kruskalOutPadMode (z - (offPad + k))}) →
    ∃ E3 : NetExec D3, E3.cost ≤ max (q ^ (2 * (((ℓ + 1) / 2) * k))) E_mm.cost := by
  intro A A_rect ι hLen D_mm offPad V_padOut hvL_not_DmmPO hvR_not_rest hD3Verts hM3 hB3
    hIncD3_Dmm hIncD3_vL hIncVR_eq hIncD3_PO
  let J := constModeTyping (BundledKruskalMode ℓ k m) q hq1
  let auxLen := kruskalRectAuxLen q R_mm.auxLen
  let hAux := kruskalRectAuxLen_pos hq1 R_mm.auxLen_pos
  let J_ext := J.extendNat auxLen hAux
  have hOut := kruskalRectEmbed_out (R := R) (m := m) (sI := sI) hℓ hq1 hpL hpR
  let φ : Nat → Nat := fun u =>
    if u ∈ R_mm.core.verts then u
    else if u = R_mm.sockVert 0 then v_L
    else v_R
  have hRmmNetV : R_mm.net.verts = R_mm.core.verts ∪ {R_mm.sockVert 0, R_mm.sockVert 1} := by
    change R_mm.core.verts ∪ R_mm.sockVertSet = _
    ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      SocketedMultilinearMap.Realization.sockVertSet, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (hC | ⟨s, rfl⟩)
      · exact Or.inl hC
      · fin_cases s <;> [exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]
    · rintro (hC | rfl | rfl)
      · exact Or.inl hC
      · exact Or.inr ⟨0, rfl⟩
      · exact Or.inr ⟨1, rfl⟩
  have hSock0NC : R_mm.sockVert 0 ∉ R_mm.core.verts :=
    Finset.disjoint_right.mp R_mm.disjoint_core_sockVertSet (Finset.mem_image_of_mem _ (Finset.mem_univ 0))
  have hSock1NC : R_mm.sockVert 1 ∉ R_mm.core.verts :=
    Finset.disjoint_right.mp R_mm.disjoint_core_sockVertSet (Finset.mem_image_of_mem _ (Finset.mem_univ 1))
  have hSock01Ne : R_mm.sockVert 0 ≠ R_mm.sockVert 1 := by
    intro hEq; dsimp only [SocketedMultilinearMap.Realization.sockVert] at hEq; omega
  have hφ0 : φ (R_mm.sockVert 0) = v_L := by dsimp only [φ]; simp [hSock0NC]
  have hφ1 : φ (R_mm.sockVert 1) = v_R := by dsimp only [φ]; simp [hSock1NC, hSock01Ne.symm]
  have hImφ : R_mm.net.verts.image φ = insert v_R (insert v_L D_mm.verts) := by
    rw [hRmmNetV]; ext x; simp only [Finset.mem_image, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨u, huC | rfl | rfl, rfl⟩
      · have hφu : φ u = u := by dsimp only [φ]; simp [huC]
        rw [hφu]; exact Or.inr (Or.inr huC)
      · rw [hφ0]; exact Or.inr (Or.inl rfl)
      · rw [hφ1]; exact Or.inl rfl
    · rintro (rfl | rfl | hxC)
      · exact ⟨R_mm.sockVert 1, Or.inr (Or.inr rfl), hφ1⟩
      · exact ⟨R_mm.sockVert 0, Or.inr (Or.inl rfl), hφ0⟩
      · have hxC' : x ∈ R_mm.core.verts := hxC
        exact ⟨x, Or.inl hxC', by dsimp only [φ]; simp [hxC']⟩
  have hDisjDmmPO : Disjoint D_mm.verts V_padOut :=
    Finset.disjoint_left.mpr fun u huD huO => by
      dsimp only [V_padOut] at huO; split_ifs at huO with ho
      · have := R_mm.core.lt_freshVert huD; have := (Finset.mem_Ico.mp huO).1; dsimp only [offPad] at *; omega
      · exact Finset.notMem_empty _ huO
  have hRmmSockInc : ∀ s : Fin 2, R_mm.net.inc (R_mm.sockVert s) = embedModes (A_rect.inSockets s) := fun s => by
    have hNC : R_mm.sockVert s ∉ R_mm.core.verts :=
      Finset.disjoint_right.mp R_mm.disjoint_core_sockVertSet (Finset.mem_image_of_mem _ (Finset.mem_univ s))
    have hs : R_mm.core.freshVert ≤ R_mm.sockVert s ∧ R_mm.sockVert s - R_mm.core.freshVert < 2 := by
      dsimp only [SocketedMultilinearMap.Realization.sockVert]; exact ⟨by omega, by omega⟩
    have hIdx : (⟨R_mm.sockVert s - R_mm.core.freshVert, hs.2⟩ : Fin 2) = s :=
      Fin.ext (by dsimp only [SocketedMultilinearMap.Realization.sockVert]; omega)
    dsimp only [SocketedMultilinearMap.Realization.net, SocketedMultilinearMap.Realization.netWith,
      SocketedMultilinearMap.attachInputs]
    simp only [hNC, hs, and_self, ↓reduceIte, ↓reduceDIte, hIdx]; rfl
  obtain ⟨D4, v_fin, wrap4, hCost4, hvFinN, hV4, hM4, hB4, _, _⟩ :=
    replayExec_with_extra_verts ι hLen E_mm D3 φ V_padOut
      (fun u hu v hv hEq => by
        rw [hRmmNetV] at hu hv
        rcases Finset.mem_union.mp hu with huC | huS <;> rcases Finset.mem_union.mp hv with hvC | hvS
        · simp only [φ, huC, hvC, ↓reduceIte] at hEq; exact hEq
        · rcases Finset.mem_insert.mp hvS with rfl | h1
          · simp only [φ, huC, hSock0NC, ↓reduceIte] at hEq
            exact False.elim (hvL_not_DmmPO (Finset.mem_union_left _ (hEq ▸ huC)))
          · rw [Finset.mem_singleton.mp h1, hφ1] at hEq
            simp only [φ, huC, ↓reduceIte] at hEq
            exact False.elim (hvR_not_rest (Finset.mem_insert_of_mem (Finset.mem_union_left _ (hEq ▸ huC))))
        · rcases Finset.mem_insert.mp huS with rfl | h1
          · simp only [φ, hvC, hSock0NC, ↓reduceIte] at hEq
            exact False.elim (hvL_not_DmmPO (Finset.mem_union_left _ (hEq.symm ▸ hvC)))
          · rw [Finset.mem_singleton.mp h1, hφ1] at hEq
            simp only [φ, hvC, ↓reduceIte] at hEq
            exact False.elim (hvR_not_rest (Finset.mem_insert_of_mem (Finset.mem_union_left _ (hEq.symm ▸ hvC))))
        · rcases Finset.mem_insert.mp huS with rfl | h1 <;> rcases Finset.mem_insert.mp hvS with rfl | h2
          · rfl
          · rw [Finset.mem_singleton.mp h2, hφ0, hφ1] at hEq
            exact False.elim (hvR_not_rest (hEq ▸ Finset.mem_insert_self _ _))
          · rw [Finset.mem_singleton.mp h1, hφ0, hφ1] at hEq
            exact False.elim (hvR_not_rest (hEq.symm ▸ Finset.mem_insert_self _ _))
          · rw [Finset.mem_singleton.mp h1, Finset.mem_singleton.mp h2])
      (by
        rw [hImφ, Finset.disjoint_insert_left, Finset.disjoint_insert_left]
        exact ⟨fun h => hvR_not_rest (Finset.mem_insert_of_mem (Finset.mem_union_right _ h)),
          fun h => hvL_not_DmmPO (Finset.mem_union_right _ h), hDisjDmmPO⟩)
      (by rw [hImφ, hD3Verts]; ext x; simp only [Finset.mem_insert, Finset.mem_union]; tauto)
      (by rw [hM3]; rfl)
      (fun e _ => by
        rw [hB3]; change ι e ∈ embedModes A.outSocket ∨ (∃ z ∈ V_padOut, ι e ∈ D3.inc z) ↔
          e ∈ embedModes A_rect.outSocket
        have hIff : ι e ∈ (embedModes A_rect.outSocket).map ι ↔ e ∈ embedModes A_rect.outSocket :=
          Finset.mem_map' ι
        rw [← hIff, hOut, Finset.mem_union]
        refine or_congr_right ?_
        constructor
        · rintro ⟨z, hz, hzi⟩
          rw [hIncD3_PO z hz, Finset.mem_singleton] at hzi; rw [hzi]
          have hOdd : ℓ < 2 * ((ℓ + 1) / 2) := by
            dsimp only [V_padOut] at hz; split_ifs at hz with ho; exact ho; simp at hz
          have hzI : offPad + k ≤ z ∧ z < offPad + 2 * k := by
            dsimp only [V_padOut] at hz; simp only [hOdd, ↓reduceIte, Finset.mem_Ico] at hz; exact hz
          simp only [hOdd, ↓reduceIte]
          exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
        · intro hP; split_ifs at hP with hOdd
          · obtain ⟨c, hc, hEq⟩ := Finset.mem_image.mp hP
            have hcLt := Finset.mem_range.mp hc
            have hz : offPad + k + c ∈ V_padOut := by
              dsimp only [V_padOut]; simp only [hOdd, ↓reduceIte, Finset.mem_Ico]; omega
            refine ⟨offPad + k + c, hz, ?_⟩
            rw [hIncD3_PO _ hz, Finset.mem_singleton, ← hEq]; congr 1; omega
          · exact False.elim (Finset.notMem_empty _ hP))
      (fun v hv => by
        rw [hRmmNetV] at hv; rcases Finset.mem_union.mp hv with hvC | hvS
        · have hφv : φ v = v := by dsimp only [φ]; simp [hvC]
          rw [hφv, hIncD3_Dmm v hvC]
          have hRmmC : R_mm.net.inc v = R_mm.core.inc v := by
            dsimp only [SocketedMultilinearMap.Realization.net, SocketedMultilinearMap.Realization.netWith,
              SocketedMultilinearMap.attachInputs]
            simp only [hvC, ↓reduceIte]
          rw [hRmmC]; rfl
        · rcases Finset.mem_insert.mp hvS with rfl | h1
          · rw [hφ0, hIncD3_vL, hRmmSockInc 0]
          · rw [Finset.mem_singleton.mp h1, hφ1, hIncVR_eq, hRmmSockInc 1])
      (fun z hz e he => by
        rw [hIncD3_PO z hz, Finset.mem_singleton] at he; rw [he]
        change _ ∈ (embedModes A_rect.outSocket).map ι
        rw [hOut]; refine Finset.mem_union_right _ ?_
        have hOdd : ℓ < 2 * ((ℓ + 1) / 2) := by
          dsimp only [V_padOut] at hz; split_ifs at hz with ho; exact ho; simp at hz
        have hzI : offPad + k ≤ z ∧ z < offPad + 2 * k := by
          dsimp only [V_padOut] at hz; simp only [hOdd, ↓reduceIte, Finset.mem_Ico] at hz; exact hz
        simp only [hOdd, ↓reduceIte]
        exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))
  have hE4 : ∃ E4 : NetExec D4, E4.cost ≤ q ^ (2 * (((ℓ + 1) / 2) * k)) := by
    by_cases hPOE : V_padOut = ∅
    · have hCard1 : D4.verts.card = 1 := by rw [hV4, hPOE]; simp
      have hLoop4 : D4.IsLoopless := by
        intro e ⟨heM, heNB, _⟩
        rw [hM4] at heM; change e ∈ (embedModes A_rect.outSocket).map ι at heM
        rw [hOut] at heM; rcases Finset.mem_union.mp heM with hO | hP
        · exact heNB (hB4.symm ▸ hB3.symm ▸ hO)
        · split_ifs at hP with hOdd
          · obtain ⟨c, hc, _⟩ := Finset.mem_image.mp hP
            have hcLt := Finset.mem_range.mp hc
            have hMem : offPad + k + c ∈ V_padOut := by
              dsimp only [V_padOut]; simp only [hOdd, ↓reduceIte, Finset.mem_Ico]; omega
            rw [hPOE] at hMem; exact Finset.notMem_empty _ hMem
          · exact Finset.notMem_empty _ hP
      exact ⟨.done hCard1 hLoop4, Nat.zero_le _⟩
    · have hCard2 : 2 ≤ D4.verts.card := by
        rw [hV4, Finset.card_insert_of_notMem hvFinN]
        have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hPOE); omega
      obtain ⟨hc1, hl1⟩ := D4.contractSubset_all_single_loopless
      refine ⟨.step D4.verts (Finset.Subset.refl _) (Or.inl hCard2) (.done hc1 hl1), ?_⟩
      simp only [NetExec.cost, max_eq_left (Nat.zero_le _)]
      have hSubLe : D4.stepCost D4.verts ≤ J_ext.modeVol D4.modes :=
        J_ext.modeVol_mono (fun e he => (D4.mem_subModes D4.verts e).mp he |>.1)
      refine le_trans hSubLe ?_
      rw [hM4]; change J_ext.modeVol ((embedModes A_rect.outSocket).map ι) ≤ _
      rw [hOut]; unfold ModeTyping.modeVol
      have hLenQ : ∀ e ∈ embedModes A.outSocket ∪ (if ℓ < 2 * ((ℓ + 1) / 2) then
          (Finset.range k).image (kruskalOutPadMode (ℓ := ℓ) (k := k) (m := m)) else ∅),
          J_ext.len e = q := fun e he => by
        rcases Finset.mem_union.mp he with h1 | h2
        · obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp h1; rfl
        · split_ifs at h2 with hOdd
          · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp h2
            change kruskalRectAuxLen q R_mm.auxLen (6 * c) = q
            unfold kruskalRectAuxLen; simp [show (6 * c) % 6 ≠ 5 by omega]
          · exact False.elim (Finset.notMem_empty _ h2)
      rw [Finset.prod_congr rfl hLenQ, Finset.prod_const]
      have hCardOut : (embedModes A.outSocket).card ≤ ℓ * k := by
        rw [embedModes, Finset.card_map]; dsimp only [A, bundledKruskalMap]
        refine le_trans Finset.card_biUnion_le ?_
        have hEach : ∀ s ∈ (Finset.univ : Finset (Fin ℓ)),
            (Finset.univ.image (BundledKruskalMode.out (m := m) s : Fin k → _)).card ≤ k :=
          fun _ _ => le_trans Finset.card_image_le (by simp)
        exact le_trans (Finset.sum_le_sum hEach) (by simp)
      have hCardTot : (embedModes A.outSocket ∪ (if ℓ < 2 * ((ℓ + 1) / 2) then
          (Finset.range k).image (kruskalOutPadMode (ℓ := ℓ) (k := k) (m := m)) else ∅)).card ≤
          2 * (((ℓ + 1) / 2) * k) := by
        refine le_trans (Finset.card_union_le _ _) ?_
        split_ifs with hOdd
        · have hPadC : ((Finset.range k).image (kruskalOutPadMode (ℓ := ℓ) (k := k) (m := m))).card ≤ k :=
            le_trans Finset.card_image_le (by simp)
          have hEll : ℓ + 1 = 2 * ((ℓ + 1) / 2) := by omega
          calc (embedModes A.outSocket).card + _ ≤ ℓ * k + k := Nat.add_le_add hCardOut hPadC
            _ = (ℓ + 1) * k := by ring
            _ = 2 * (((ℓ + 1) / 2) * k) := by rw [← Nat.mul_assoc, ← hEll]
        · simp only [Finset.card_empty, add_zero]
          have hEll : ℓ ≤ 2 * ((ℓ + 1) / 2) := by omega
          calc (embedModes A.outSocket).card ≤ ℓ * k := hCardOut
            _ ≤ (2 * ((ℓ + 1) / 2)) * k := Nat.mul_le_mul_right k hEll
            _ = 2 * (((ℓ + 1) / 2) * k) := by ring
      exact Nat.pow_le_pow_right hq1 hCardTot
  obtain ⟨E4, hCostE4⟩ := hE4
  exact ⟨wrap4 E4, le_trans (hCost4 E4) (max_le (le_max_right _ _) (le_trans hCostE4 (le_max_left _ _)))⟩

/-- **Rectangular-MatMul Reduction for the Bundled Kruskal Operator (`2 ≤ ℓ`):**
for `h = (ℓ + 1) / 2` and any batched rectangular matrix multiplication `A_rect` of shape
`⟨q^(h*k), q^m, q^(h*k)⟩` (`p + sL = h * k`, `p + sI = m`, `p + sR = h * k`), the `ℓ`-linear
bundled Kruskal operator satisfies
`mapCost ≤ max (max (q * q^(k + m)) (q^(h*k + m))) (max (q^(2*(h*k))) A_rect.mapCost)`. -/
theorem bundledKruskalMap_cost_le_of_rectMatMul {R : Type} [CommRing R] {ℓ q k m p sL sI sR : Nat}
    (hℓ : 2 ≤ ℓ) (hq1 : 1 ≤ q)
    (hpL : p + sL = ((ℓ + 1) / 2) * k) (hpI : p + sI = m) (hpR : p + sR = ((ℓ + 1) / 2) * k) :
    let A := bundledKruskalMap R ℓ q hq1 k m
    let A_rect := batchBilinearMap ((matMulSocketMap R q q q hq1 hq1 hq1).kroneckerPow p)
      q hq1 sL sI sR
    A.mapCost ≤
      max (max (q * q ^ (k + m)) (q ^ (((ℓ + 1) / 2) * k + m)))
        (max (q ^ (2 * (((ℓ + 1) / 2) * k))) A_rect.mapCost) := by
  intro A A_rect
  obtain ⟨R_mm, hR_mm⟩ := A_rect.exists_minCost_realization
  obtain ⟨E_mm, hE_mm⟩ := R_mm.net.exists_minCost_exec (R_mm.netWith_verts_nonempty _)
  let J := constModeTyping (BundledKruskalMode ℓ k m) q hq1
  let auxLen := kruskalRectAuxLen q R_mm.auxLen
  let hAux := kruskalRectAuxLen_pos hq1 R_mm.auxLen_pos
  let J_ext := J.extendNat auxLen hAux
  let ι := kruskalRectEmbed (ℓ := ℓ) (k := k) (m := m) (p := p) (sL := sL) (sI := sI) (sR := sR)
    hℓ hpL hpR
  let hLen := kruskalRectEmbed_len (m := m) (sI := sI) hℓ hq1 hpL hpR R_mm.auxLen_pos
  let D_mm := reindexModesNet R_mm.core ι hLen
  let off := R_mm.core.freshVert
  let h := (ℓ + 1) / 2
  let offPad := off + ℓ * (k + m)
  let V_padC : Finset Nat := if ℓ < 2 * h then Finset.Ico offPad (offPad + k) else ∅
  let V_padOut : Finset Nat := if ℓ < 2 * h then Finset.Ico (offPad + k) (offPad + 2 * k) else ∅
  let R_kr : A.Realization :=
    { auxLen := auxLen
      auxLen_pos := hAux
      core := kruskalWiredCore hℓ hq1 hpL hpI hpR R_mm
      core_nonempty := R_mm.core_nonempty.mono Finset.subset_union_left
      core_boundary := rfl
      core_eval := kruskalWiredCore_eval hℓ hq1 hpL hpI hpR R_mm }
  have hIn := kruskalRectEmbed_in (R := R) hℓ hq1 hpL hpI hpR
  have hOut := kruskalRectEmbed_out (R := R) (m := m) (sI := sI) hℓ hq1 hpL hpR
  have hDmmBnd : D_mm.boundary = (embedModes A_rect.allModes).map ι := by
    change R_mm.core.boundary.map ι = _; rw [R_mm.core_boundary]
  have hSockInj : Function.Injective R_kr.sockVert := fun a b hEq => by
    dsimp only [SocketedMultilinearMap.Realization.sockVert] at hEq; exact Fin.ext (by omega)
  have hCoreInc : ∀ u ∈ R_kr.core.verts, R_kr.net.inc u = R_kr.core.inc u := fun u hu => by
    dsimp only [SocketedMultilinearMap.Realization.net, SocketedMultilinearMap.Realization.netWith,
      SocketedMultilinearMap.attachInputs]
    simp only [hu, ↓reduceIte]
  have hSockInc0 : ∀ s : Fin ℓ, R_kr.net.inc (R_kr.sockVert s) = embedModes (A.inSockets s) := fun s => by
    have hNC : R_kr.sockVert s ∉ R_kr.core.verts :=
      Finset.disjoint_right.mp R_kr.disjoint_core_sockVertSet (Finset.mem_image_of_mem _ (Finset.mem_univ s))
    have hs : R_kr.core.freshVert ≤ R_kr.sockVert s ∧ R_kr.sockVert s - R_kr.core.freshVert < ℓ := by
      dsimp only [SocketedMultilinearMap.Realization.sockVert]; exact ⟨by omega, by omega⟩
    have hIdx : (⟨R_kr.sockVert s - R_kr.core.freshVert, hs.2⟩ : Fin ℓ) = s :=
      Fin.ext (by dsimp only [SocketedMultilinearMap.Realization.sockVert]; omega)
    dsimp only [SocketedMultilinearMap.Realization.net, SocketedMultilinearMap.Realization.netWith,
      SocketedMultilinearMap.attachInputs]
    simp only [hNC, hs, and_self, ↓reduceIte, ↓reduceDIte, hIdx]
  have hDisjDmmW : Disjoint D_mm.verts (kruskalWireVerts ℓ k m off) :=
    Finset.disjoint_left.mpr fun u huD huW => by
      have := R_mm.core.lt_freshVert huD; have := (Finset.mem_Ico.mp huW).1; omega
  have hWireSplit : kruskalWireVerts ℓ k m off =
      Finset.Ico off (off + ℓ * (k + m)) ∪ (V_padC ∪ V_padOut) := by
    ext x; dsimp only [kruskalWireVerts, V_padC, V_padOut, h, offPad]
    split_ifs with hOdd
    · simp only [Finset.mem_union, Finset.mem_Ico]; omega
    · simp only [Finset.mem_union, Finset.mem_Ico, Finset.notMem_empty, or_false, add_zero]
  have hV_other_eq : D_mm.verts ∪ (V_padC ∪ V_padOut) ⊆ R_kr.core.verts := by
    intro x hx; change x ∈ D_mm.verts ∪ kruskalWireVerts ℓ k m off
    rw [hWireSplit]; rcases Finset.mem_union.mp hx with h1 | h2
    · exact Finset.mem_union_left _ h1
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ h2)
  have hPadIncC : ∀ u ∈ V_padC, R_kr.net.inc u = {kruskalCRMode ((h - 1) * k + (u - offPad))} := fun u hu => by
    have hOdd : ℓ < 2 * h := by dsimp only [V_padC] at hu; split_ifs at hu with ho; exact ho; simp at hu
    have huI : offPad ≤ u ∧ u < offPad + k := by
      dsimp only [V_padC] at hu; simp only [hOdd, ↓reduceIte, Finset.mem_Ico] at hu; exact hu
    have huC : u ∈ R_kr.core.verts := hV_other_eq (Finset.mem_union_right _ (Finset.mem_union_left _ hu))
    rw [hCoreInc u huC]
    have huND : u ∉ D_mm.verts := fun hD => by
      have := R_mm.core.lt_freshVert hD; dsimp only [offPad] at huI; omega
    have h1 : ¬(off ≤ u ∧ u < off + ℓ * (k + m)) := by dsimp only [offPad] at huI; omega
    have h2 : ℓ < 2 * h ∧ offPad ≤ u ∧ u < offPad + k := ⟨hOdd, huI⟩
    dsimp only [h, offPad] at h2
    change (if u ∈ D_mm.verts then _ else kruskalWireInc ℓ k m off u) = _
    simp only [huND, ↓reduceIte]; unfold kruskalWireInc; simp only [h1, h2, and_true, ↓reduceDIte]; rfl
  have hPadIncOut : ∀ u ∈ V_padOut, R_kr.net.inc u = {kruskalOutPadMode (u - (offPad + k))} := fun u hu => by
    have hOdd : ℓ < 2 * h := by dsimp only [V_padOut] at hu; split_ifs at hu with ho; exact ho; simp at hu
    have huI : offPad + k ≤ u ∧ u < offPad + 2 * k := by
      dsimp only [V_padOut] at hu; simp only [hOdd, ↓reduceIte, Finset.mem_Ico] at hu; exact hu
    have huC : u ∈ R_kr.core.verts := hV_other_eq (Finset.mem_union_right _ (Finset.mem_union_right _ hu))
    rw [hCoreInc u huC]
    have huND : u ∉ D_mm.verts := fun hD => by
      have := R_mm.core.lt_freshVert hD; dsimp only [offPad] at huI; omega
    have h1 : ¬(off ≤ u ∧ u < off + ℓ * (k + m)) := by dsimp only [offPad] at huI; omega
    have h2 : ¬(ℓ < 2 * h ∧ offPad ≤ u ∧ u < offPad + k) := by omega
    have h3 : ℓ < 2 * h ∧ offPad + k ≤ u ∧ u < offPad + 2 * k := ⟨hOdd, huI⟩
    dsimp only [h, offPad] at h2 h3
    change (if u ∈ D_mm.verts then _ else kruskalWireInc ℓ k m off u) = _
    simp only [huND, ↓reduceIte]; unfold kruskalWireInc
    simp only [h1, ↓reduceDIte]; simp only [h2, ↓reduceDIte]; simp only [h3, and_true, ↓reduceDIte]; rfl
  -- Stage 1: contract all `ℓ` sockets with their `k + m` wiring vertices.
  let V_other0 := D_mm.verts ∪ (V_padC ∪ V_padOut)
  have hSockImgEq : ((Finset.range ℓ).attach.image fun s =>
      R_kr.sockVert ⟨s.1, Finset.mem_range.mp s.2⟩) = R_kr.sockVertSet := by
    ext x; simp only [Finset.mem_image, Finset.mem_attach, true_and,
      SocketedMultilinearMap.Realization.sockVertSet, Finset.mem_univ]
    exact ⟨fun ⟨⟨s, hs⟩, h⟩ => ⟨⟨s, Finset.mem_range.mp hs⟩, h⟩,
      fun ⟨s, h⟩ => ⟨⟨s.1, Finset.mem_range.mpr s.2⟩, h⟩⟩
  obtain ⟨D1, resV, wrap1, hCost1, hResInj, hDisjORes, hV1, hIncO1, hResInc, hM1, hB1⟩ :=
    contractKruskalSockets hℓ hq1 hpL hpI hpR R_mm R_kr.sockVert hSockInj ℓ le_rfl R_kr.net V_other0
      Finset.subset_union_left
      (fun u hu => by
        have hu' : u ∈ D_mm.verts := hu
        rw [hCoreInc u (Finset.mem_union_left _ hu')]
        change (if u ∈ D_mm.verts then D_mm.inc u else _) = D_mm.inc u
        simp only [hu', ↓reduceIte])
      (fun u hu s e he hei => by
        rcases Finset.mem_union.mp hu with huD | huP
        · rw [hCoreInc u (Finset.mem_union_left _ huD)] at hei
          change e ∈ if u ∈ D_mm.verts then D_mm.inc u else _ at hei
          simp only [huD, ↓reduceIte] at hei
          exact kruskal_inSocket_notMem_dmmModes hℓ hq1 hpL hpI hpR R_mm s he (D_mm.inc_sub u huD hei)
        · obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp he
          rcases Finset.mem_union.mp huP with huC | huO
          · rw [hPadIncC u huC, Finset.mem_singleton] at hei; cases hei
          · rw [hPadIncOut u huO, Finset.mem_singleton] at hei; cases hei)
      (by rw [hSockImgEq]; exact Finset.disjoint_of_subset_left hV_other_eq R_kr.disjoint_core_sockVertSet)
      (Finset.disjoint_left.mpr fun u huO huI => by
        rcases Finset.mem_union.mp huO with huD | huP
        · have := R_mm.core.lt_freshVert huD; have := (Finset.mem_Ico.mp huI).1; omega
        · rcases Finset.mem_union.mp huP with huC | huOut
          · dsimp only [V_padC] at huC; split_ifs at huC with ho
            · have := (Finset.mem_Ico.mp huC).1; have := (Finset.mem_Ico.mp huI).2; omega
            · exact Finset.notMem_empty _ huC
          · dsimp only [V_padOut] at huOut; split_ifs at huOut with ho
            · have := (Finset.mem_Ico.mp huOut).1; have := (Finset.mem_Ico.mp huI).2; omega
            · exact Finset.notMem_empty _ huOut)
      (by
        rw [hSockImgEq]
        refine Finset.disjoint_of_subset_right ?_ R_kr.disjoint_core_sockVertSet.symm
        intro x hx; change x ∈ D_mm.verts ∪ kruskalWireVerts ℓ k m off
        rw [hWireSplit]; exact Finset.mem_union_right _ (Finset.mem_union_left _ hx))
      (by
        change D_mm.verts ∪ kruskalWireVerts ℓ k m off ∪ R_kr.sockVertSet = _
        rw [hWireSplit, hSockImgEq]; ext x; simp only [V_other0, Finset.mem_union]; tauto)
      (fun s => hSockInc0 s)
      (fun u hu => by
        have huW : u ∈ kruskalWireVerts ℓ k m off := by rw [hWireSplit]; exact Finset.mem_union_left _ hu
        rw [hCoreInc u (Finset.mem_union_right _ huW)]
        have huND : u ∉ D_mm.verts := Finset.disjoint_right.mp hDisjDmmW huW
        change (if u ∈ D_mm.verts then _ else kruskalWireInc ℓ k m off u) = _
        simp only [huND, ↓reduceIte]; rfl)
      rfl
      (by
        change D_mm.modes ∪ embedModes A.allModes = _
        ext e; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_attach, Finset.mem_univ,
          true_and, SocketedMultilinearMap.allModes, SocketedMultilinearMap.inModes, embedModes,
          Finset.mem_map]
        constructor
        · rintro (hD | ⟨x, (⟨s, hs⟩ | hxO), rfl⟩)
          · exact Or.inl hD
          · exact Or.inr ⟨⟨s.1, Finset.mem_range.mpr s.2⟩, x, hs, rfl⟩
          · refine Or.inl (D_mm.boundary_sub ?_)
            rw [hDmmBnd]
            have hSubO : (embedModes A_rect.outSocket).map ι ⊆ (embedModes A_rect.allModes).map ι :=
              Finset.map_subset_map.mpr (Finset.map_subset_map.mpr Finset.subset_union_right)
            exact hSubO (hOut.symm ▸ Finset.mem_union_left _ (Finset.mem_map.mpr ⟨x, hxO, rfl⟩))
        · rintro (hD | ⟨⟨s, hs⟩, x, hx, rfl⟩)
          · exact Or.inl hD
          · exact Or.inr ⟨x, Or.inl ⟨⟨s, Finset.mem_range.mp hs⟩, hx⟩, rfl⟩)
  -- Common helpers for Stage 2 (`D_mm` mode liveness and `modeVol` upper bound `q^(h*k + m)`).
  have hDmmInc1 : ∀ u ∈ D_mm.verts, D1.inc u = D_mm.inc u := fun u hu => by
    rw [hIncO1 u (Finset.mem_union_left _ hu), hCoreInc u (Finset.mem_union_left _ hu)]
    change (if u ∈ D_mm.verts then D_mm.inc u else _) = D_mm.inc u
    simp only [hu, ↓reduceIte]
  have hSub0Dmm : (embedModes (A_rect.inSockets 0)).map ι ⊆ D_mm.boundary := by
    rw [hDmmBnd]; exact Finset.map_subset_map.mpr (Finset.map_subset_map.mpr fun _ hx =>
      Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, hx⟩))
  have hSub1Dmm : (embedModes (A_rect.inSockets 1)).map ι ⊆ D_mm.boundary := by
    rw [hDmmBnd]; exact Finset.map_subset_map.mpr (Finset.map_subset_map.mpr fun _ hx =>
      Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨1, Finset.mem_univ _, hx⟩))
  have hVolIn0 : J_ext.modeVol ((embedModes (A_rect.inSockets 0)).map ι) ≤ q ^ (h * k + m) := by
    rw [hIn.1]; unfold ModeTyping.modeVol
    have hLen : ∀ e ∈ (Finset.range (((ℓ + 1) / 2) * k)).image (kruskalBLMode (ℓ := ℓ) (k := k) (m := m)) ∪
        (Finset.range m).image (kruskalBIMode (ℓ := ℓ) (k := k) (m := m)), J_ext.len e = q := fun e he => by
      rcases Finset.mem_union.mp he with h1 | h2
      · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp h1
        change kruskalRectAuxLen q R_mm.auxLen (6 * t + 1) = q
        unfold kruskalRectAuxLen; simp [show (6 * t + 1) % 6 ≠ 5 by omega]
      · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp h2
        change kruskalRectAuxLen q R_mm.auxLen (6 * t + 2) = q
        unfold kruskalRectAuxLen; simp [show (6 * t + 2) % 6 ≠ 5 by omega]
    rw [Finset.prod_congr rfl hLen, Finset.prod_const]
    have hCard : ((Finset.range (((ℓ + 1) / 2) * k)).image (kruskalBLMode (ℓ := ℓ) (k := k) (m := m)) ∪
        (Finset.range m).image (kruskalBIMode (ℓ := ℓ) (k := k) (m := m))).card ≤ h * k + m :=
      le_trans (Finset.card_union_le _ _)
        (Nat.add_le_add (le_trans Finset.card_image_le (by simp [h]))
          (le_trans Finset.card_image_le (by simp)))
    exact Nat.pow_le_pow_right hq1 hCard
  have hVolIn1 : J_ext.modeVol ((embedModes (A_rect.inSockets 1)).map ι) ≤ q ^ (h * k + m) := by
    rw [hIn.2]; unfold ModeTyping.modeVol
    have hLen : ∀ e ∈ (Finset.range (((ℓ + 1) / 2) * k)).image (kruskalCRMode (ℓ := ℓ) (k := k) (m := m)) ∪
        (Finset.range m).image (kruskalCIMode (ℓ := ℓ) (k := k) (m := m)), J_ext.len e = q := fun e he => by
      rcases Finset.mem_union.mp he with h1 | h2
      · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp h1
        change kruskalRectAuxLen q R_mm.auxLen (6 * t + 4) = q
        unfold kruskalRectAuxLen; simp [show (6 * t + 4) % 6 ≠ 5 by omega]
      · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp h2
        change kruskalRectAuxLen q R_mm.auxLen (6 * t + 3) = q
        unfold kruskalRectAuxLen; simp [show (6 * t + 3) % 6 ≠ 5 by omega]
    rw [Finset.prod_congr rfl hLen, Finset.prod_const]
    have hCard : ((Finset.range (((ℓ + 1) / 2) * k)).image (kruskalCRMode (ℓ := ℓ) (k := k) (m := m)) ∪
        (Finset.range m).image (kruskalCIMode (ℓ := ℓ) (k := k) (m := m))).card ≤ h * k + m :=
      le_trans (Finset.card_union_le _ _)
        (Nat.add_le_add (le_trans Finset.card_image_le (by simp [h]))
          (le_trans Finset.card_image_le (by simp)))
    exact Nat.pow_le_pow_right hq1 hCard
  -- Stage 2a: fold left-half socket vertices `{resV 0, ..., resV (h-1)}` into `v_L`.
  have hh1 : 1 ≤ h := by dsimp only [h]; omega
  have hhLt : h < ℓ := by dsimp only [h]; omega
  let vL0 := resV ⟨0, by omega⟩
  let vsL : Fin (h - 1) → Nat := fun j => resV ⟨j.1 + 1, by omega⟩
  have hLeftSub : ∀ s : Fin ℓ, s.1 < h →
      kruskalTargetSockInc ℓ k m s ⊆ (embedModes (A_rect.inSockets 0)).map ι := fun s hs e he => by
    rw [hIn.1]; unfold kruskalTargetSockInc at he
    dsimp only [h] at hs; simp only [hs, ↓reduceIte] at he
    rcases Finset.mem_union.mp he with h1 | h2
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp h1
      have hcLt := Finset.mem_range.mp hc
      have hLt : s.1 * k + c < ((ℓ + 1) / 2) * k := by
        have : (s.1 + 1) * k ≤ ((ℓ + 1) / 2) * k := Nat.mul_le_mul_right k hs
        calc s.1 * k + c < s.1 * k + k := Nat.add_lt_add_left hcLt _
          _ = (s.1 + 1) * k := by ring
          _ ≤ ((ℓ + 1) / 2) * k := this
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hLt))
    · exact Finset.mem_union_right _ h2
  obtain ⟨D2, v_L, wrap2, hCost2, hvLV, hvLN, hV2, hIncO2, hIncVL, hM2, hB2⟩ :=
    foldVerts_batch (h - 1) D1 vL0 vsL (q ^ (h * k + m))
      (hV1 ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem resV (Finset.mem_univ _)))
      (fun a b hEq => Fin.ext (by
        have h1 := Fin.ext_iff.mp (hResInj hEq)
        change a.1 + 1 = b.1 + 1 at h1; omega))
      (fun j => ⟨hV1 ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem resV (Finset.mem_univ _)),
        fun hEq => by
          have h1 := Fin.ext_iff.mp (hResInj hEq)
          change j.1 + 1 = 0 at h1; omega⟩)
      (fun j e he => by
        rw [hResInc ⟨j.1 + 1, by omega⟩] at he
        obtain ⟨z, hzD, hzi⟩ := D_mm.nondegenerate e
          (D_mm.boundary_sub (hSub0Dmm (hLeftSub ⟨j.1 + 1, by omega⟩ (by dsimp; omega) he)))
        have hzO : z ∈ V_other0 := Finset.mem_union_left _ hzD
        exact Or.inr ⟨z, hV1 ▸ Finset.mem_union_left _ hzO,
          fun hEq => Finset.disjoint_left.mp hDisjORes hzO (hEq ▸ Finset.mem_image_of_mem resV (Finset.mem_univ _)),
          fun i hEq => Finset.disjoint_left.mp hDisjORes hzO (hEq ▸ Finset.mem_image_of_mem resV (Finset.mem_univ _)),
          (hDmmInc1 z hzD).symm ▸ hzi⟩)
      (fun e he => by
        rw [hResInc ⟨0, by omega⟩] at he
        obtain ⟨z, hzD, hzi⟩ := D_mm.nondegenerate e
          (D_mm.boundary_sub (hSub0Dmm (hLeftSub ⟨0, by omega⟩ (by dsimp; omega) he)))
        have hzO : z ∈ V_other0 := Finset.mem_union_left _ hzD
        exact Or.inr ⟨z, hV1 ▸ Finset.mem_union_left _ hzO,
          fun hEq => Finset.disjoint_left.mp hDisjORes hzO (hEq ▸ Finset.mem_image_of_mem resV (Finset.mem_univ _)),
          fun i hEq => Finset.disjoint_left.mp hDisjORes hzO (hEq ▸ Finset.mem_image_of_mem resV (Finset.mem_univ _)),
          (hDmmInc1 z hzD).symm ▸ hzi⟩)
      (fun j => by
        refine le_trans (J_ext.modeVol_mono ?_) hVolIn0
        intro e he; rcases Finset.mem_union.mp he with h0 | hU
        · rw [hResInc ⟨0, by omega⟩] at h0; exact hLeftSub ⟨0, by omega⟩ (by dsimp; omega) h0
        · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hU
          rw [hResInc ⟨i.1 + 1, by omega⟩] at hi; exact hLeftSub ⟨i.1 + 1, by omega⟩ (by dsimp; omega) hi)
  have hIncVL_eq : D2.inc v_L = (embedModes (A_rect.inSockets 0)).map ι := by
    rw [hIncVL]; apply Finset.Subset.antisymm
    · intro e he; rcases Finset.mem_union.mp he with h0 | hU
      · rw [hResInc ⟨0, by omega⟩] at h0; exact hLeftSub ⟨0, by omega⟩ (by dsimp; omega) h0
      · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hU
        rw [hResInc ⟨i.1 + 1, by omega⟩] at hi; exact hLeftSub ⟨i.1 + 1, by omega⟩ (by dsimp; omega) hi
    · rw [hIn.1]; intro e he; rcases Finset.mem_union.mp he with hBL | hBI
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hBL
        have htLt := Finset.mem_range.mp ht
        have hk : 0 < k := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at htLt; omega
        have hDiv : t / k < h := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact htLt)
        have hEqT : (t / k) * k + t % k = t := by
          have := Nat.div_add_mod t k; rw [Nat.mul_comm] at this; exact this
        by_cases h0 : t / k = 0
        · refine Finset.mem_union_left _ ?_; rw [hResInc ⟨0, by omega⟩]
          unfold kruskalTargetSockInc; simp only [show 0 < (ℓ + 1) / 2 by omega, ↓reduceIte]
          refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t % k, Finset.mem_range.mpr (Nat.mod_lt t hk), ?_⟩)
          congr 1; rw [zero_mul, zero_add]; rw [h0, zero_mul, zero_add] at hEqT; exact hEqT
        · have htk : 1 ≤ t / k := Nat.pos_of_ne_zero h0
          refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨⟨t / k - 1, by omega⟩, Finset.mem_univ _, ?_⟩)
          dsimp only [vsL]; rw [hResInc ⟨t / k - 1 + 1, by omega⟩]
          unfold kruskalTargetSockInc
          simp only [show t / k - 1 + 1 < (ℓ + 1) / 2 by dsimp only [h] at hDiv; omega, ↓reduceIte]
          refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t % k, Finset.mem_range.mpr (Nat.mod_lt t hk), ?_⟩)
          congr 1; have : t / k - 1 + 1 = t / k := by omega
          rw [this]; exact hEqT
      · refine Finset.mem_union_left _ ?_; rw [hResInc ⟨0, by omega⟩]
        unfold kruskalTargetSockInc; simp only [show 0 < (ℓ + 1) / 2 by omega, ↓reduceIte]
        exact Finset.mem_union_right _ hBI
  -- Stage 2b: fold right-half socket vertices `{resV h, ..., resV (ℓ-1)}` + `V_padC` into `v_R`.
  let tR := (ℓ - h - 1) + (if ℓ < 2 * h then k else 0)
  let vR0 := resV ⟨h, hhLt⟩
  let vsR : Fin tR → Nat := fun j =>
    if hj : j.1 < ℓ - h - 1 then resV ⟨h + 1 + j.1, by omega⟩
    else offPad + (j.1 - (ℓ - h - 1))
  have hNotLeftO : ∀ u ∈ V_other0, u ∈ D1.verts \ insert vL0 (Finset.univ.image vsL) := fun u hu => by
    refine Finset.mem_sdiff.mpr ⟨hV1 ▸ Finset.mem_union_left _ hu, fun hM => ?_⟩
    rcases Finset.mem_insert.mp hM with rfl | hIm
    · exact Finset.disjoint_left.mp hDisjORes hu (Finset.mem_image_of_mem resV (Finset.mem_univ _))
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hIm
      exact Finset.disjoint_left.mp hDisjORes hu (Finset.mem_image_of_mem resV (Finset.mem_univ _))
  have hNotLeftR : ∀ (s : Fin ℓ), h ≤ s.1 → resV s ∈ D1.verts \ insert vL0 (Finset.univ.image vsL) :=
    fun s hs => by
      refine Finset.mem_sdiff.mpr ⟨hV1 ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem resV (Finset.mem_univ s)),
        fun hM => ?_⟩
      rcases Finset.mem_insert.mp hM with hEq | hIm
      · have h1 := Fin.ext_iff.mp (hResInj hEq); change s.1 = 0 at h1; omega
      · obtain ⟨j, _, hEq⟩ := Finset.mem_image.mp hIm
        have h1 := Fin.ext_iff.mp (hResInj hEq); change j.1 + 1 = s.1 at h1; omega
  have hDmmInc2 : ∀ u ∈ D_mm.verts, D2.inc u = D_mm.inc u := fun u hu =>
    (hIncO2 u (hNotLeftO u (Finset.mem_union_left _ hu))).trans (hDmmInc1 u hu)
  have hRightSub : ∀ s : Fin ℓ, h ≤ s.1 →
      kruskalTargetSockInc ℓ k m s ⊆ (embedModes (A_rect.inSockets 1)).map ι := fun s hs e he => by
    rw [hIn.2]; unfold kruskalTargetSockInc at he
    simp only [show ¬(s.1 < (ℓ + 1) / 2) by dsimp only [h] at hs; omega, ↓reduceIte] at he
    rcases Finset.mem_union.mp he with h1 | h2
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp h1
      have hcLt := Finset.mem_range.mp hc
      have hLt : (s.1 - (ℓ + 1) / 2) * k + c < ((ℓ + 1) / 2) * k := by
        have hS : s.1 - (ℓ + 1) / 2 < (ℓ + 1) / 2 := by have := s.2; dsimp only [h] at *; omega
        have : (s.1 - (ℓ + 1) / 2 + 1) * k ≤ ((ℓ + 1) / 2) * k := Nat.mul_le_mul_right k hS
        calc (s.1 - (ℓ + 1) / 2) * k + c < (s.1 - (ℓ + 1) / 2) * k + k := Nat.add_lt_add_left hcLt _
          _ = (s.1 - (ℓ + 1) / 2 + 1) * k := by ring
          _ ≤ ((ℓ + 1) / 2) * k := this
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hLt))
    · exact Finset.mem_union_right _ h2
  have hPadCSub : ∀ u ∈ V_padC, D2.inc u ⊆ (embedModes (A_rect.inSockets 1)).map ι := fun u hu e he => by
    have hOdd : ℓ < 2 * h := by dsimp only [V_padC] at hu; split_ifs at hu with ho; exact ho; simp at hu
    have huI : offPad ≤ u ∧ u < offPad + k := by
      dsimp only [V_padC] at hu; simp only [hOdd, ↓reduceIte, Finset.mem_Ico] at hu; exact hu
    rw [hIncO2 u (hNotLeftO u (Finset.mem_union_right _ (Finset.mem_union_left _ hu))),
      hIncO1 u (Finset.mem_union_right _ (Finset.mem_union_left _ hu)), hPadIncC u hu,
      Finset.mem_singleton] at he
    rw [he, hIn.2]; refine Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr ?_))
    have hc : u - offPad < k := by omega
    have h1h : (h - 1 + 1) * k = ((ℓ + 1) / 2) * k := by congr 1; dsimp only [h]; omega
    calc (h - 1) * k + (u - offPad) < (h - 1) * k + k := Nat.add_lt_add_left hc _
      _ = (h - 1 + 1) * k := by ring
      _ = ((ℓ + 1) / 2) * k := h1h
  have hVsRPadMem : ∀ (j : Fin tR), ¬(j.1 < ℓ - h - 1) → vsR j ∈ V_padC := fun j hj => by
    have hOdd : ℓ < 2 * h := by
      by_contra hNo; have hjLt := j.2; dsimp only [tR] at hjLt; simp only [hNo, ↓reduceIte] at hjLt; omega
    have hSub : j.1 - (ℓ - h - 1) < k := by
      have hjLt := j.2; dsimp only [tR] at hjLt; simp only [hOdd, ↓reduceIte] at hjLt; omega
    dsimp only [vsR, V_padC]; simp only [hj, ↓reduceDIte, hOdd, ↓reduceIte, Finset.mem_Ico]; omega
  have hVsRIncSub : ∀ j : Fin tR, D2.inc (vsR j) ⊆ (embedModes (A_rect.inSockets 1)).map ι := fun j => by
    by_cases hj : j.1 < ℓ - h - 1
    · dsimp only [vsR]; simp only [hj, ↓reduceDIte]
      rw [hIncO2 _ (hNotLeftR ⟨h + 1 + j.1, by omega⟩ (by dsimp; omega)), hResInc ⟨h + 1 + j.1, by omega⟩]
      exact hRightSub ⟨h + 1 + j.1, by omega⟩ (by dsimp; omega)
    · exact hPadCSub _ (hVsRPadMem j hj)
  have hVR0Inc : D2.inc vR0 = kruskalTargetSockInc ℓ k m ⟨h, hhLt⟩ :=
    (hIncO2 vR0 (hNotLeftR ⟨h, hhLt⟩ le_rfl)).trans (hResInc ⟨h, hhLt⟩)
  obtain ⟨D3, v_R, wrap3, hCost3, hvRV, hvRN, hV3, hIncO3, hIncVR, hM3, hB3⟩ :=
    foldVerts_batch tR D2 vR0 vsR (q ^ (h * k + m))
      (hV2 ▸ Finset.mem_insert_of_mem (hNotLeftR ⟨h, hhLt⟩ le_rfl))
      (fun a b hEq => by
        dsimp only [vsR] at hEq
        by_cases ha : a.1 < ℓ - h - 1 <;> by_cases hb : b.1 < ℓ - h - 1
        · simp only [ha, hb, ↓reduceDIte] at hEq
          have h1 := Fin.ext_iff.mp (hResInj hEq); change h + 1 + a.1 = h + 1 + b.1 at h1
          exact Fin.ext (by omega)
        · simp only [ha, hb, ↓reduceDIte] at hEq
          have hP : offPad + (b.1 - (ℓ - h - 1)) ∈ V_padC := by
            have := hVsRPadMem b hb; dsimp only [vsR] at this; simp only [hb, ↓reduceDIte] at this; exact this
          exact False.elim (Finset.disjoint_left.mp hDisjORes
            (Finset.mem_union_right _ (Finset.mem_union_left _ hP))
            (hEq ▸ Finset.mem_image_of_mem resV (Finset.mem_univ _)))
        · simp only [ha, hb, ↓reduceDIte] at hEq
          have hP : offPad + (a.1 - (ℓ - h - 1)) ∈ V_padC := by
            have := hVsRPadMem a ha; dsimp only [vsR] at this; simp only [ha, ↓reduceDIte] at this; exact this
          exact False.elim (Finset.disjoint_left.mp hDisjORes
            (Finset.mem_union_right _ (Finset.mem_union_left _ hP))
            (hEq.symm ▸ Finset.mem_image_of_mem resV (Finset.mem_univ _)))
        · simp only [ha, hb, ↓reduceDIte] at hEq; exact Fin.ext (by omega))
      (fun j => by
        by_cases hj : j.1 < ℓ - h - 1
        · dsimp only [vsR]; simp only [hj, ↓reduceDIte]
          exact ⟨hV2 ▸ Finset.mem_insert_of_mem (hNotLeftR ⟨h + 1 + j.1, by omega⟩ (by dsimp; omega)),
            fun hEq => by
              have h1 := Fin.ext_iff.mp (hResInj hEq); change h + 1 + j.1 = h at h1; omega⟩
        · have hP := hVsRPadMem j hj
          exact ⟨hV2 ▸ Finset.mem_insert_of_mem (hNotLeftO _ (Finset.mem_union_right _ (Finset.mem_union_left _ hP))),
            fun hEq => Finset.disjoint_left.mp hDisjORes
              (Finset.mem_union_right _ (Finset.mem_union_left _ hP))
              (hEq ▸ Finset.mem_image_of_mem resV (Finset.mem_univ _))⟩)
      (fun j e he => by
        obtain ⟨z, hzD, hzi⟩ := D_mm.nondegenerate e (D_mm.boundary_sub (hSub1Dmm (hVsRIncSub j he)))
        refine Or.inr ⟨z, hV2 ▸ Finset.mem_insert_of_mem (hNotLeftO z (Finset.mem_union_left _ hzD)),
          fun hEq => Finset.disjoint_left.mp hDisjORes (Finset.mem_union_left _ hzD)
            (hEq ▸ Finset.mem_image_of_mem resV (Finset.mem_univ _)),
          fun i hEq => by
            by_cases hi : i.1 < ℓ - h - 1
            · dsimp only [vsR] at hEq; simp only [hi, ↓reduceDIte] at hEq
              exact Finset.disjoint_left.mp hDisjORes (Finset.mem_union_left _ hzD)
                (hEq ▸ Finset.mem_image_of_mem resV (Finset.mem_univ _))
            · have hP := hVsRPadMem i hi; rw [← hEq] at hP
              dsimp only [V_padC] at hP; split_ifs at hP with ho
              · have := R_mm.core.lt_freshVert hzD; have := (Finset.mem_Ico.mp hP).1; dsimp only [offPad] at *; omega
              · exact Finset.notMem_empty _ hP,
          (hDmmInc2 z hzD).symm ▸ hzi⟩)
      (fun e he => by
        rw [hVR0Inc] at he
        obtain ⟨z, hzD, hzi⟩ := D_mm.nondegenerate e (D_mm.boundary_sub (hSub1Dmm (hRightSub _ le_rfl he)))
        refine Or.inr ⟨z, hV2 ▸ Finset.mem_insert_of_mem (hNotLeftO z (Finset.mem_union_left _ hzD)),
          fun hEq => Finset.disjoint_left.mp hDisjORes (Finset.mem_union_left _ hzD)
            (hEq ▸ Finset.mem_image_of_mem resV (Finset.mem_univ _)),
          fun i hEq => by
            by_cases hi : i.1 < ℓ - h - 1
            · dsimp only [vsR] at hEq; simp only [hi, ↓reduceDIte] at hEq
              exact Finset.disjoint_left.mp hDisjORes (Finset.mem_union_left _ hzD)
                (hEq ▸ Finset.mem_image_of_mem resV (Finset.mem_univ _))
            · have hP := hVsRPadMem i hi; rw [← hEq] at hP
              dsimp only [V_padC] at hP; split_ifs at hP with ho
              · have := R_mm.core.lt_freshVert hzD; have := (Finset.mem_Ico.mp hP).1; dsimp only [offPad] at *; omega
              · exact Finset.notMem_empty _ hP,
          (hDmmInc2 z hzD).symm ▸ hzi⟩)
      (fun j => by
        refine le_trans (J_ext.modeVol_mono ?_) hVolIn1
        intro e he; rcases Finset.mem_union.mp he with h0 | hU
        · rw [hVR0Inc] at h0; exact hRightSub _ le_rfl h0
        · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hU; exact hVsRIncSub i hi)
  have hIncVR_eq : D3.inc v_R = (embedModes (A_rect.inSockets 1)).map ι := by
    rw [hIncVR]; apply Finset.Subset.antisymm
    · intro e he; rcases Finset.mem_union.mp he with h0 | hU
      · rw [hVR0Inc] at h0; exact hRightSub _ le_rfl h0
      · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hU; exact hVsRIncSub i hi
    · rw [hIn.2]; intro e he; rcases Finset.mem_union.mp he with hCR | hCI
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hCR
        have htLt := Finset.mem_range.mp ht
        have hk : 0 < k := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at htLt; omega
        have hDiv : t / k < h := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact htLt)
        have hEqT : (t / k) * k + t % k = t := by
          have := Nat.div_add_mod t k; rw [Nat.mul_comm] at this; exact this
        by_cases h0 : t / k = 0
        · refine Finset.mem_union_left _ ?_; rw [hVR0Inc]
          unfold kruskalTargetSockInc; simp only [show ¬(h < (ℓ + 1) / 2) by dsimp only [h]; omega, ↓reduceIte]
          refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t % k, Finset.mem_range.mpr (Nat.mod_lt t hk), ?_⟩)
          congr 1; rw [show h - (ℓ + 1) / 2 = 0 by dsimp only [h]; omega, zero_mul, zero_add]
          rw [h0, zero_mul, zero_add] at hEqT; exact hEqT
        · have htk : 1 ≤ t / k := Nat.pos_of_ne_zero h0
          by_cases hRem : h + t / k < ℓ
          · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨⟨t / k - 1, by
              dsimp only [tR]; omega⟩, Finset.mem_univ _, ?_⟩)
            have hj : t / k - 1 < ℓ - h - 1 := by omega
            dsimp only [vsR]; simp only [hj, ↓reduceDIte]
            rw [hIncO2 _ (hNotLeftR ⟨h + 1 + (t / k - 1), by omega⟩ (by dsimp; omega)),
              hResInc ⟨h + 1 + (t / k - 1), by omega⟩]
            unfold kruskalTargetSockInc
            simp only [show ¬(h + 1 + (t / k - 1) < (ℓ + 1) / 2) by dsimp only [h]; omega, ↓reduceIte]
            refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t % k, Finset.mem_range.mpr (Nat.mod_lt t hk), ?_⟩)
            congr 1; have : h + 1 + (t / k - 1) - (ℓ + 1) / 2 = t / k := by dsimp only [h]; omega
            rw [this]; exact hEqT
          · have hOdd : ℓ < 2 * h := by omega
            have hDivEq : t / k = h - 1 := by omega
            let jIdx : Fin tR := ⟨(ℓ - h - 1) + t % k, by
              dsimp only [tR]; simp only [hOdd, ↓reduceIte]; have := Nat.mod_lt t hk; omega⟩
            refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨jIdx, Finset.mem_univ _, ?_⟩)
            have hnj : ¬(jIdx.1 < ℓ - h - 1) := by dsimp only [jIdx]; omega
            have hP := hVsRPadMem jIdx hnj
            rw [hIncO2 _ (hNotLeftO _ (Finset.mem_union_right _ (Finset.mem_union_left _ hP))),
              hIncO1 _ (Finset.mem_union_right _ (Finset.mem_union_left _ hP)), hPadIncC _ hP,
              Finset.mem_singleton]
            congr 1; dsimp only [vsR, jIdx]
            simp only [show ¬(ℓ - h - 1 + t % k < ℓ - h - 1) by omega, ↓reduceDIte]
            have : offPad + (ℓ - h - 1 + t % k - (ℓ - h - 1)) - offPad = t % k := by omega
            rw [this, ← hDivEq]; exact hEqT.symm
      · refine Finset.mem_union_left _ ?_; rw [hVR0Inc]
        unfold kruskalTargetSockInc; simp only [show ¬(h < (ℓ + 1) / 2) by omega, ↓reduceIte]
        exact Finset.mem_union_right _ hCI
  -- Stage 3: replay `E_mm` on `D3` with `V_extra = V_padOut`.
  have hD3Verts : D3.verts = insert v_R (insert v_L (D_mm.verts ∪ V_padOut)) := by
    rw [hV3]; ext x; simp only [Finset.mem_insert, Finset.mem_sdiff, hV2, Finset.mem_union]
    constructor
    · rintro (rfl | ⟨rfl | ⟨hx1, hNL⟩, hNR⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rw [hV1] at hx1
        rcases Finset.mem_union.mp hx1 with hxO | hxRes
        · rcases Finset.mem_union.mp hxO with hxD | hxP
          · exact Or.inr (Or.inr (Or.inl hxD))
          · rcases Finset.mem_union.mp hxP with hxPC | hxPO
            · exfalso; apply hNR; right; refine Finset.mem_image.mpr ?_
              have hOdd : ℓ < 2 * h := by
                dsimp only [V_padC] at hxPC; split_ifs at hxPC with ho; exact ho; simp at hxPC
              have hxI : offPad ≤ x ∧ x < offPad + k := by
                dsimp only [V_padC] at hxPC; simp only [hOdd, ↓reduceIte, Finset.mem_Ico] at hxPC; exact hxPC
              refine ⟨⟨(ℓ - h - 1) + (x - offPad), by dsimp only [tR]; simp only [hOdd, ↓reduceIte]; omega⟩,
                Finset.mem_univ _, ?_⟩
              dsimp only [vsR]
              simp only [show ¬(ℓ - h - 1 + (x - offPad) < ℓ - h - 1) by omega, ↓reduceDIte]; omega
            · exact Or.inr (Or.inr (Or.inr hxPO))
        · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hxRes
          exfalso
          by_cases hs : s.1 < h
          · apply hNL
            by_cases hs0 : s.1 = 0
            · exact Or.inl (congrArg resV (Fin.ext hs0))
            · exact Or.inr (Finset.mem_image.mpr
                ⟨⟨s.1 - 1, by omega⟩, Finset.mem_univ _,
                  congrArg resV (Fin.ext (by change s.1 - 1 + 1 = s.1; omega))⟩)
          · apply hNR
            by_cases hsh : s.1 = h
            · exact Or.inl (congrArg resV (Fin.ext hsh))
            · right; refine Finset.mem_image.mpr
                ⟨⟨s.1 - h - 1, by dsimp only [tR]; omega⟩, Finset.mem_univ _, ?_⟩
              dsimp only [vsR]
              simp only [show s.1 - h - 1 < ℓ - h - 1 by have := s.2; omega, ↓reduceDIte]
              exact congrArg resV (Fin.ext (by change h + 1 + (s.1 - h - 1) = s.1; omega))
    · rintro (rfl | rfl | (hxD | hxPO))
      · exact Or.inl rfl
      · refine Or.inr ⟨Or.inl rfl, fun hM => ?_⟩
        rcases hM with rfl | hIm
        · exact hvLN (hNotLeftR ⟨h, hhLt⟩ le_rfl)
        · obtain ⟨j, _, hEq⟩ := Finset.mem_image.mp hIm
          by_cases hj : j.1 < ℓ - h - 1
          · dsimp only [vsR] at hEq; simp only [hj, ↓reduceDIte] at hEq
            exact hvLN (hEq ▸ hNotLeftR ⟨h + 1 + j.1, by omega⟩ (by dsimp; omega))
          · exact hvLN (hEq ▸ hNotLeftO _ (Finset.mem_union_right _ (Finset.mem_union_left _ (hVsRPadMem j hj))))
      · refine Or.inr ⟨Or.inr ?_, fun hM => ?_⟩
        · have hN := Finset.mem_sdiff.mp (hNotLeftO x (Finset.mem_union_left _ hxD))
          exact ⟨hN.1, fun hI => hN.2 (Finset.mem_insert.mpr hI)⟩
        · rcases hM with rfl | hIm
          · exact Finset.disjoint_left.mp hDisjORes (Finset.mem_union_left _ hxD)
              (Finset.mem_image_of_mem resV (Finset.mem_univ _))
          · obtain ⟨j, _, hEq⟩ := Finset.mem_image.mp hIm
            by_cases hj : j.1 < ℓ - h - 1
            · dsimp only [vsR] at hEq; simp only [hj, ↓reduceDIte] at hEq
              exact Finset.disjoint_left.mp hDisjORes (Finset.mem_union_left _ hxD)
                (hEq ▸ Finset.mem_image_of_mem resV (Finset.mem_univ _))
            · have hP := hVsRPadMem j hj; rw [hEq] at hP
              dsimp only [V_padC] at hP; split_ifs at hP with ho
              · have := R_mm.core.lt_freshVert hxD; have := (Finset.mem_Ico.mp hP).1; omega
              · exact Finset.notMem_empty _ hP
      · refine Or.inr ⟨Or.inr ?_, fun hM => ?_⟩
        · have hN := Finset.mem_sdiff.mp
            (hNotLeftO x (Finset.mem_union_right _ (Finset.mem_union_right _ hxPO)))
          exact ⟨hN.1, fun hI => hN.2 (Finset.mem_insert.mpr hI)⟩
        · rcases hM with rfl | hIm
          · exact Finset.disjoint_left.mp hDisjORes (Finset.mem_union_right _ (Finset.mem_union_right _ hxPO))
              (Finset.mem_image_of_mem resV (Finset.mem_univ _))
          · obtain ⟨j, _, hEq⟩ := Finset.mem_image.mp hIm
            by_cases hj : j.1 < ℓ - h - 1
            · dsimp only [vsR] at hEq; simp only [hj, ↓reduceDIte] at hEq
              exact Finset.disjoint_left.mp hDisjORes (Finset.mem_union_right _ (Finset.mem_union_right _ hxPO))
                (hEq ▸ Finset.mem_image_of_mem resV (Finset.mem_univ _))
            · have hP := hVsRPadMem j hj; rw [hEq] at hP
              dsimp only [V_padC] at hP; dsimp only [V_padOut] at hxPO
              split_ifs at hP hxPO with ho
              · have := (Finset.mem_Ico.mp hP).2; have := (Finset.mem_Ico.mp hxPO).1; omega
              · exact Finset.notMem_empty _ hxPO
  have hvL_not_DmmPO : v_L ∉ D_mm.verts ∪ V_padOut := fun hvMem =>
    hvLN (hNotLeftO v_L (by
      dsimp only [V_other0]
      rcases Finset.mem_union.mp hvMem with h1 | h2
      · exact Finset.mem_union_left _ h1
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ h2)))
  have hvR_not_rest : v_R ∉ insert v_L (D_mm.verts ∪ V_padOut) := fun hvMem => by
    apply hvRN
    rcases Finset.mem_insert.mp hvMem with rfl | hDP
    · refine Finset.mem_sdiff.mpr ⟨hvLV, fun hM => ?_⟩
      rcases Finset.mem_insert.mp hM with rfl | hIm
      · exact hvLN (hNotLeftR ⟨h, hhLt⟩ le_rfl)
      · obtain ⟨j, _, hEq⟩ := Finset.mem_image.mp hIm
        by_cases hj : j.1 < ℓ - h - 1
        · dsimp only [vsR] at hEq; simp only [hj, ↓reduceDIte] at hEq
          exact hvLN (hEq ▸ hNotLeftR ⟨h + 1 + j.1, by omega⟩ (by dsimp; omega))
        · exact hvLN (hEq ▸ hNotLeftO _ (Finset.mem_union_right _ (Finset.mem_union_left _ (hVsRPadMem j hj))))
    · have hO : v_R ∈ V_other0 := by
        dsimp only [V_other0]
        rcases Finset.mem_union.mp hDP with h1 | h2
        · exact Finset.mem_union_left _ h1
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ h2)
      refine Finset.mem_sdiff.mpr ⟨hV2 ▸ Finset.mem_insert_of_mem (hNotLeftO v_R hO), fun hM => ?_⟩
      rcases Finset.mem_insert.mp hM with rfl | hIm
      · exact Finset.disjoint_left.mp hDisjORes hO (Finset.mem_image_of_mem resV (Finset.mem_univ _))
      · obtain ⟨j, _, hEq⟩ := Finset.mem_image.mp hIm
        by_cases hj : j.1 < ℓ - h - 1
        · dsimp only [vsR] at hEq; simp only [hj, ↓reduceDIte] at hEq
          exact Finset.disjoint_left.mp hDisjORes hO (hEq ▸ Finset.mem_image_of_mem resV (Finset.mem_univ _))
        · have hP := hVsRPadMem j hj; rw [hEq] at hP
          rcases Finset.mem_union.mp hDP with h1 | h2
          · dsimp only [V_padC] at hP; split_ifs at hP with ho
            · have := R_mm.core.lt_freshVert h1; have := (Finset.mem_Ico.mp hP).1; omega
            · exact Finset.notMem_empty _ hP
          · dsimp only [V_padC] at hP; dsimp only [V_padOut] at h2
            split_ifs at hP h2 with ho
            · have := (Finset.mem_Ico.mp hP).2; have := (Finset.mem_Ico.mp h2).1; omega
            · exact Finset.notMem_empty _ h2
  have hNotRight : ∀ u ∈ insert v_L (D_mm.verts ∪ V_padOut), u ∈ D2.verts \ insert vR0 (Finset.univ.image vsR) :=
    fun u hu => by
      have hu3 : u ∈ D3.verts := hD3Verts ▸ Finset.mem_insert_of_mem hu
      rw [hV3] at hu3
      rcases Finset.mem_insert.mp hu3 with rfl | hDiff
      · exact False.elim (hvR_not_rest hu)
      · exact hDiff
  have hIncD3_PO : ∀ z ∈ V_padOut, D3.inc z = {kruskalOutPadMode (z - (offPad + k))} := fun z hz =>
    (hIncO3 z (hNotRight z (Finset.mem_insert_of_mem (Finset.mem_union_right _ hz)))).trans
      ((hIncO2 z (hNotLeftO z (Finset.mem_union_right _ (Finset.mem_union_right _ hz)))).trans
        ((hIncO1 z (Finset.mem_union_right _ (Finset.mem_union_right _ hz))).trans (hPadIncOut z hz)))
  have hIncD3_Dmm : ∀ u ∈ D_mm.verts, D3.inc u = D_mm.inc u := fun u hu =>
    (hIncO3 u (hNotRight u (Finset.mem_insert_of_mem (Finset.mem_union_left _ hu)))).trans (hDmmInc2 u hu)
  have hIncD3_vL : D3.inc v_L = (embedModes (A_rect.inSockets 0)).map ι :=
    (hIncO3 v_L (hNotRight v_L (Finset.mem_insert_self _ _))).trans hIncVL_eq
  obtain ⟨E3, hCostE3⟩ := kruskal_replay_stage34 hℓ hq1 hpL hpI hpR R_mm E_mm D3 v_L v_R
    hvL_not_DmmPO hvR_not_rest hD3Verts (hM3.trans (hM2.trans hM1)) (hB3.trans (hB2.trans hB1))
    hIncD3_Dmm hIncD3_vL hIncVR_eq hIncD3_PO
  let E_all : NetExec R_kr.net := wrap1 (wrap2 (wrap3 E3))
  have hAllCost : E_all.cost ≤ max (max (q * q ^ (k + m)) (q ^ (((ℓ + 1) / 2) * k + m)))
      (max (q ^ (2 * (((ℓ + 1) / 2) * k))) A_rect.mapCost) := by
    have h4 : E3.cost ≤ max (q ^ (2 * (((ℓ + 1) / 2) * k))) A_rect.mapCost := by
      refine le_trans hCostE3 (max_le (le_max_left _ _) ?_)
      rw [hE_mm]; change R_mm.cost ≤ _; rw [hR_mm]; exact le_max_right _ _
    have h3 : (wrap3 E3).cost ≤ max (q ^ (h * k + m))
        (max (q ^ (2 * (((ℓ + 1) / 2) * k))) A_rect.mapCost) :=
      le_trans (hCost3 _) (max_le (le_max_left _ _) (le_trans h4 (le_max_right _ _)))
    have h2 : (wrap2 (wrap3 E3)).cost ≤ max (q ^ (h * k + m))
        (max (q ^ (2 * (((ℓ + 1) / 2) * k))) A_rect.mapCost) :=
      le_trans (hCost2 _) (max_le (le_max_left _ _) h3)
    exact le_trans (hCost1 _) (max_le (le_trans (le_max_left _ _) (le_max_left _ _))
      (le_trans h2 (max_le (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _))))
  exact le_trans (A.mapCost_le_of_realization R_kr)
    (le_trans (R_kr.net.netCost_le_of_exec (R_kr.netWith_verts_nonempty _) E_all) hAllCost)

/-- **Parametric `arXiv Lemma 5.10(i)` (Tall Kruskal Operator, `n^⌈ℓ/2⌉ ≤ r`):**
for every `[CommRing R]`, every rank-`d` `q × q` matrix-multiplication decomposition
`B : BilinearDecomp R (matMulTensor R q q q) d` (`2 ≤ q`, `q * q ≤ d`), and all `1 ≤ ℓ`, `1 ≤ k`,
`((ℓ + 1) / 2) * k ≤ m` (setting `h = (ℓ + 1) / 2` and `s = m - h * k`), the `q`-bundled
`ℓ`-linear Kruskal operator (`n = q^k`, `r = q^m`) has
`mapCost ≤ q^s * (q * q * d^(h * k))` (matching `O(n^{(ω₀ - 1) ⌈ℓ/2⌉} r)`). -/
theorem bundledKruskalMap_cost_le_tall {R : Type} [CommRing R] {ℓ q d k m : Nat}
    (hℓ : 1 ≤ ℓ) (hq : 2 ≤ q) (hd : q * q ≤ d)
    (B : BilinearDecomp R (matMulTensor R q q q) d)
    (hk : 1 ≤ k) (hm : ((ℓ + 1) / 2) * k ≤ m) :
    let hq1 : 1 ≤ q := by omega
    let h := (ℓ + 1) / 2
    let s := m - h * k
    (bundledKruskalMap R ℓ q hq1 k m).mapCost ≤ q ^ s * (q * q * d ^ (h * k)) := by
  intro hq1 h s
  have hh1 : 1 ≤ h := by dsimp only [h]; omega
  have hhk1 : 1 ≤ h * k := Nat.mul_pos hh1 hk
  have hPowD : q ^ (2 * (h * k)) ≤ d ^ (h * k) := by
    rw [Nat.pow_mul]; exact Nat.pow_le_pow_left (by nlinarith) (h * k)
  have hqLe : q ≤ q * q := by nlinarith
  have h1Le : 1 ≤ q * q := by nlinarith
  have h1LeS : 1 ≤ q ^ s := Nat.one_le_pow s q hq1
  by_cases hℓ1 : ℓ = 1
  · subst hℓ1
    have hhEq : h = 1 := rfl
    have hCost := bundledKruskalMap_one_cost_le (R := R) (k := k) (m := m) hq1
    refine le_trans hCost (max_le ?_ ?_)
    · have hPow1 : q ^ k ≤ q ^ (2 * (1 * k)) := Nat.pow_le_pow_right hq1 (by omega)
      calc q * q ^ k = 1 * (q * q ^ k) := by ring
        _ ≤ q ^ s * (q * q * d ^ (h * k)) :=
            Nat.mul_le_mul h1LeS (Nat.mul_le_mul hqLe (le_trans hPow1 (by simpa [hhEq] using hPowD)))
    · have hExp : k + m = s + 2 * (h * k) := by dsimp only [s, h]; omega
      rw [hExp, Nat.pow_add]
      exact Nat.mul_le_mul_left (q ^ s) (by
        calc q ^ (2 * (h * k)) = 1 * q ^ (2 * (h * k)) := by ring
          _ ≤ q * q * d ^ (h * k) := Nat.mul_le_mul h1Le hPowD)
  · have hℓ2 : 2 ≤ ℓ := by omega
    have hRed := bundledKruskalMap_cost_le_of_rectMatMul (R := R) (ℓ := ℓ) (q := q) (k := k) (m := m)
      (p := h * k) (sL := 0) (sI := s) (sR := 0) hℓ2 hq1 (by simp [h]) (by dsimp only [s, h]; omega) (by simp [h])
    have hRect := (rectMatMul_lemma5_4_i hq hd B (h * k) s hhk1).1
    refine le_trans hRed (max_le (max_le ?_ ?_) (max_le ?_ hRect))
    · have hExp : k + m ≤ s + 2 * (h * k) := by
        have : k ≤ h * k := Nat.le_mul_of_pos_left k hh1
        dsimp only [s, h] at *; omega
      have hPow1 : q ^ (k + m) ≤ q ^ s * q ^ (2 * (h * k)) := by
        rw [← Nat.pow_add]; exact Nat.pow_le_pow_right hq1 hExp
      calc q * q ^ (k + m) ≤ q * (q ^ s * q ^ (2 * (h * k))) := Nat.mul_le_mul_left q hPow1
        _ = q ^ s * (q * q ^ (2 * (h * k))) := by ring
        _ ≤ q ^ s * (q * q * d ^ (h * k)) :=
            Nat.mul_le_mul_left (q ^ s) (Nat.mul_le_mul hqLe hPowD)
    · have hExp : ((ℓ + 1) / 2) * k + m = s + 2 * (h * k) := by dsimp only [s, h]; omega
      rw [hExp, Nat.pow_add]
      exact Nat.mul_le_mul_left (q ^ s) (by
        calc q ^ (2 * (h * k)) = 1 * q ^ (2 * (h * k)) := by ring
          _ ≤ q * q * d ^ (h * k) := Nat.mul_le_mul h1Le hPowD)
    · calc q ^ (2 * (((ℓ + 1) / 2) * k)) = 1 * (1 * q ^ (2 * (h * k))) := by ring
        _ ≤ q ^ s * (q * q * d ^ (h * k)) := Nat.mul_le_mul h1LeS (Nat.mul_le_mul h1Le hPowD)

/-- **Parametric `arXiv Lemma 5.10(ii)` (Wide Kruskal Operator, `r ≤ n^⌈ℓ/2⌉`):**
for every `[CommRing R]`, every rank-`d` `q × q` matrix-multiplication decomposition
`B : BilinearDecomp R (matMulTensor R q q q) d` (`2 ≤ q`, `q * q ≤ d`), and all `1 ≤ ℓ`, `1 ≤ m`,
`m ≤ ((ℓ + 1) / 2) * k` (setting `h = (ℓ + 1) / 2` and `s = h * k - m`), the `q`-bundled
`ℓ`-linear Kruskal operator (`n = q^k`, `r = q^m`) has
`mapCost ≤ q^(2 * s) * (q * q * d^m)` (matching `O(n^{2 ⌈ℓ/2⌉} r^{ω₀ - 2})`). -/
theorem bundledKruskalMap_cost_le_wide {R : Type} [CommRing R] {ℓ q d k m : Nat}
    (hℓ : 1 ≤ ℓ) (hq : 2 ≤ q) (hd : q * q ≤ d)
    (B : BilinearDecomp R (matMulTensor R q q q) d)
    (hm : 1 ≤ m) (hmk : m ≤ ((ℓ + 1) / 2) * k) :
    let hq1 : 1 ≤ q := by omega
    let h := (ℓ + 1) / 2
    let s := h * k - m
    (bundledKruskalMap R ℓ q hq1 k m).mapCost ≤ q ^ (2 * s) * (q * q * d ^ m) := by
  intro hq1 h s
  have hh1 : 1 ≤ h := by dsimp only [h]; omega
  have hPowD : q ^ (2 * m) ≤ d ^ m := by
    rw [Nat.pow_mul]; exact Nat.pow_le_pow_left (by nlinarith) m
  have hqLe : q ≤ q * q := by nlinarith
  have h1Le : 1 ≤ q * q := by nlinarith
  by_cases hℓ1 : ℓ = 1
  · subst hℓ1
    have hhEq : h = 1 := rfl
    have hCost := bundledKruskalMap_one_cost_le (R := R) (k := k) (m := m) hq1
    refine le_trans hCost (max_le ?_ ?_)
    · have hExp : k ≤ 2 * s + 2 * m := by dsimp only [s, h]; omega
      have hPow1 : q ^ k ≤ q ^ (2 * s) * q ^ (2 * m) := by
        rw [← Nat.pow_add]; exact Nat.pow_le_pow_right hq1 hExp
      calc q * q ^ k ≤ q * (q ^ (2 * s) * q ^ (2 * m)) := Nat.mul_le_mul_left q hPow1
        _ = q ^ (2 * s) * (q * q ^ (2 * m)) := by ring
        _ ≤ q ^ (2 * s) * (q * q * d ^ m) :=
            Nat.mul_le_mul_left (q ^ (2 * s)) (Nat.mul_le_mul hqLe hPowD)
    · have hExp : k + m ≤ 2 * s + 2 * m := by dsimp only [s, h]; omega
      have hPow1 : q ^ (k + m) ≤ q ^ (2 * s) * q ^ (2 * m) := by
        rw [← Nat.pow_add]; exact Nat.pow_le_pow_right hq1 hExp
      calc q ^ (k + m) ≤ q ^ (2 * s) * (1 * q ^ (2 * m)) := by simpa using hPow1
        _ ≤ q ^ (2 * s) * (q * q * d ^ m) :=
            Nat.mul_le_mul_left (q ^ (2 * s)) (Nat.mul_le_mul h1Le hPowD)
  · have hℓ2 : 2 ≤ ℓ := by omega
    have hRed := bundledKruskalMap_cost_le_of_rectMatMul (R := R) (ℓ := ℓ) (q := q) (k := k) (m := m)
      (p := m) (sL := s) (sI := 0) (sR := s) hℓ2 hq1
      (by dsimp only [s, h]; omega) (by simp) (by dsimp only [s, h]; omega)
    have hRect := rectMatMul_lemma5_4_ii hq hd B m s hm
    refine le_trans hRed (max_le (max_le ?_ ?_) (max_le ?_ hRect))
    · have hExp : k + m ≤ 2 * s + 2 * m := by
        have : k ≤ h * k := Nat.le_mul_of_pos_left k hh1
        dsimp only [s, h] at *; omega
      have hPow1 : q ^ (k + m) ≤ q ^ (2 * s) * q ^ (2 * m) := by
        rw [← Nat.pow_add]; exact Nat.pow_le_pow_right hq1 hExp
      calc q * q ^ (k + m) ≤ q * (q ^ (2 * s) * q ^ (2 * m)) := Nat.mul_le_mul_left q hPow1
        _ = q ^ (2 * s) * (q * q ^ (2 * m)) := by ring
        _ ≤ q ^ (2 * s) * (q * q * d ^ m) :=
            Nat.mul_le_mul_left (q ^ (2 * s)) (Nat.mul_le_mul hqLe hPowD)
    · have hExp : ((ℓ + 1) / 2) * k + m ≤ 2 * s + 2 * m := by dsimp only [s, h]; omega
      have hPow1 : q ^ (((ℓ + 1) / 2) * k + m) ≤ q ^ (2 * s) * q ^ (2 * m) := by
        rw [← Nat.pow_add]; exact Nat.pow_le_pow_right hq1 hExp
      calc q ^ (((ℓ + 1) / 2) * k + m) ≤ q ^ (2 * s) * (1 * q ^ (2 * m)) := by simpa using hPow1
        _ ≤ q ^ (2 * s) * (q * q * d ^ m) :=
            Nat.mul_le_mul_left (q ^ (2 * s)) (Nat.mul_le_mul h1Le hPowD)
    · have hExp : 2 * (((ℓ + 1) / 2) * k) = 2 * s + 2 * m := by dsimp only [s, h]; omega
      rw [hExp, Nat.pow_add]
      exact Nat.mul_le_mul_left (q ^ (2 * s)) (by
        calc q ^ (2 * m) = 1 * q ^ (2 * m) := by ring
          _ ≤ q * q * d ^ m := Nat.mul_le_mul h1Le hPowD)

end PNP.AKK19KruskalAndCliqueContractionCore
