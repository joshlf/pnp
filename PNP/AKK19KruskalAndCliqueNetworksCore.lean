/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AKK19BranchwidthHomomorphismContractionCore

/-!
# AKK '19 Module 2D-1: Kruskal Operators, Reindexing & Rectangular-MatMul Wiring Core

This module formalizes the unbundled and bundled Kruskal operators (`Eq. (14)`), mode-reindexing
and batch vertex-folding contraction primitives, the `ℓ = 1` base case, and the rectangular
matrix-multiplication wired core network `kruskalWiredCore` preparing `arXiv Lemma 5.10(i)/(ii)`
from Section 5.6 of:

- **Per Austrin, Petteri Kaski, & Kaie Kubjas**, *"Tensor Network Complexity of Multilinear Maps"*,
  *10th Innovations in Theoretical Computer Science Conference (ITCS 2019)*, LIPIcs Vol. 124,
  Art. 7, pp. 7:1–7:21 (2019), `https://doi.org/10.4230/LIPIcs.ITCS.2019.7`; full version
  `arXiv:1712.09630v3` (2018), `https://doi.org/10.48550/arXiv.1712.09630`.

## Main Verified Results (Zero Black-Boxes, Zero `Spec`s)

1. `kruskalMap` (`evalMap_kruskalMap_eq`) and `bundledKruskalMap` (`evalMap_bundledKruskalMap_eq`).
2. `reindexModesNet` (`reindexModesNet_evalTensor`), `replayExec_with_extra_verts`, and
   `foldVerts_batch`.
3. `bundledKruskalMap_one_cost_le`: base `ℓ = 1` contraction bound
   `mapCost ≤ max (q * q^k) (q^(k + m))`.
4. `kruskalRectEmbed`, `kruskalRect_coeff_eq`, and `kruskalWiredCore`: the `mod 6` mode embedding
   and wired core network feeding `AKK19KruskalAndCliqueContractionCore`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.AKK19KruskalAndCliqueNetworksCore

open scoped BigOperators
open PNP.GraphBranchWidthAndTreeWidthCore
open PNP.HK71BilinearTensorRankCore
open PNP.AKK19HypergraphTensorNetworkCore
open PNP.AKK19SocketedMultilinearNetworkCore
open PNP.AKK19ParametricMatMulYatesRyserCore
open PNP.AKK19ComposableTensorNetworkCore
open PNP.AKK19BranchwidthEvalHelpersCore
open PNP.AKK19BranchwidthHomomorphismContractionCore

/-! ## Section 1: Unbundled & Bundled Kruskal Operators (`Eq. (14)`) -/

/-- Mode index type for the unbundled `ℓ`-linear Kruskal operator (`Eq. (14)` of AKK '19):
each input matrix `A^{(s)}` (`s : Fin ℓ`) carries a row mode `.rowIn s` (length `n`) and a shared
rank/column mode `.colIn s` (length `r`), and the output tensor carries modes `.out s` (length `n`). -/
inductive KruskalMode (ℓ : Nat) : Type
  -- Row mode of the `s`-th input matrix `A^{(s)}`.
  | rowIn (s : Fin ℓ)
  -- Column (rank) mode of the `s`-th input matrix `A^{(s)}`.
  | colIn (s : Fin ℓ)
  -- `s`-th output mode of the Kruskal tensor `Y`.
  | out (s : Fin ℓ)
  deriving DecidableEq

/-- `Fintype` equivalence `KruskalMode ℓ ≃ Fin ℓ ⊕ Fin ℓ ⊕ Fin ℓ`. -/
def kruskalModeEquiv (ℓ : Nat) : KruskalMode ℓ ≃ Fin ℓ ⊕ Fin ℓ ⊕ Fin ℓ where
  toFun
    | .rowIn s => Sum.inl s
    | .colIn s => Sum.inr (Sum.inl s)
    | .out s => Sum.inr (Sum.inr s)
  invFun
    | Sum.inl s => .rowIn s
    | Sum.inr (Sum.inl s) => .colIn s
    | Sum.inr (Sum.inr s) => .out s
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | _ | _ <;> rfl

instance (ℓ : Nat) : Fintype (KruskalMode ℓ) :=
  Fintype.ofEquiv _ (kruskalModeEquiv ℓ).symm

/-- Mode typing for the `n`-uniform, rank-`r` `ℓ`-linear Kruskal operator. -/
def kruskalModeTyping (ℓ n r : Nat) (hn : 1 ≤ n) (hr : 1 ≤ r) : ModeTyping (KruskalMode ℓ) where
  len
    | .rowIn _ => n
    | .colIn _ => r
    | .out _ => n
  len_pos m := by cases m <;> assumption

/-- **Unbundled `ℓ`-Linear Kruskal Operator (`Eq. (14)` of AKK '19):**
maps `ℓ` input matrices `A^{(s)} ∈ R^{n × r}` (`s : Fin ℓ`) to the `n × ⋯ × n` tensor
`Y(i_0, ..., i_{ℓ-1}) = ∑_{u : Fin r} ∏_{s : Fin ℓ} A^{(s)}(i_s, u)`. -/
def kruskalMap (R : Type) [CommRing R] (ℓ n r : Nat) (hn : 1 ≤ n) (hr : 1 ≤ r) :
    SocketedMultilinearMap R (kruskalModeTyping ℓ n r hn hr) ℓ where
  inSockets s := {KruskalMode.rowIn s, KruskalMode.colIn s}
  outSocket := Finset.univ.image KruskalMode.out
  pairwise_disjoint_in s₁ s₂ hne := by
    refine Finset.disjoint_left.mpr fun m h1 h2 => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> cases h <;> exact hne rfl
  disjoint_in_out s := by
    refine Finset.disjoint_left.mpr fun m h1 h2 => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1
    obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp h2
    rcases h1 with rfl | rfl <;> cases hEq
  coeff j :=
    if (∀ s : Fin ℓ,
          (j ⟨KruskalMode.rowIn s, Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _, by simp⟩)⟩).1 =
          (j ⟨KruskalMode.out s, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩).1) ∧
       (∀ s₁ s₂ : Fin ℓ,
          (j ⟨KruskalMode.colIn s₁, Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨s₁, Finset.mem_univ _, by simp⟩)⟩).1 =
          (j ⟨KruskalMode.colIn s₂, Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨s₂, Finset.mem_univ _, by simp⟩)⟩).1)
    then 1 else 0

/-- Every input socket of `kruskalMap R ℓ n r` has mode volume `n * r`. -/
theorem kruskalMap_inSocket_vol (R : Type) [CommRing R] {ℓ n r : Nat}
    (hn : 1 ≤ n) (hr : 1 ≤ r) (s : Fin ℓ) :
    (kruskalModeTyping ℓ n r hn hr).modeVol ((kruskalMap R ℓ n r hn hr).inSockets s) = n * r := by
  change (kruskalModeTyping ℓ n r hn hr).modeVol ({KruskalMode.rowIn s, KruskalMode.colIn s} : Finset _) = n * r
  unfold ModeTyping.modeVol
  rw [Finset.prod_pair (by intro h; cases h)]
  rfl

/-- The output socket of `kruskalMap R ℓ n r` has mode volume `n ^ ℓ`. -/
theorem kruskalMap_outSocket_vol (R : Type) [CommRing R] {ℓ n r : Nat}
    (hn : 1 ≤ n) (hr : 1 ≤ r) :
    (kruskalModeTyping ℓ n r hn hr).modeVol (kruskalMap R ℓ n r hn hr).outSocket = n ^ ℓ := by
  change (kruskalModeTyping ℓ n r hn hr).modeVol (Finset.univ.image KruskalMode.out) = n ^ ℓ
  unfold ModeTyping.modeVol
  rw [Finset.prod_image (fun _ _ _ _ h => by cases h; rfl)]
  simp [kruskalModeTyping]

/-- Exact evaluation formula for `kruskalMap R ℓ n r` (`Eq. (14)` of AKK '19) for all `1 ≤ ℓ`. -/
theorem evalMap_kruskalMap_eq {R : Type} [CommRing R] {ℓ n r : Nat}
    (hℓ : 1 ≤ ℓ) (hn : 1 ≤ n) (hr : 1 ≤ r)
    (X : ∀ s : Fin ℓ, ModeTensor R (kruskalModeTyping ℓ n r hn hr) ((kruskalMap R ℓ n r hn hr).inSockets s))
    (jOut : ModePos (kruskalModeTyping ℓ n r hn hr) (kruskalMap R ℓ n r hn hr).outSocket) :
    (kruskalMap R ℓ n r hn hr).evalMap X jOut =
      ∑ u : Fin r, ∏ s : Fin ℓ, X s (fun m =>
        match h : m.1 with
        | .rowIn _ => jOut ⟨.out s, Finset.mem_image_of_mem _ (Finset.mem_univ s)⟩
        | .colIn _ => u
        | .out _ => False.elim (by have hm := m.2; rw [h] at hm; simp [kruskalMap] at hm)) := by
  let A := kruskalMap R ℓ n r hn hr
  let J := kruskalModeTyping ℓ n r hn hr
  let s0 : Fin ℓ := ⟨0, hℓ⟩
  let toIn : Fin r → ModePos J A.inModes := fun u m =>
    match h : m.1 with
    | .rowIn s => jOut ⟨.out s, Finset.mem_image_of_mem _ (Finset.mem_univ s)⟩
    | .colIn _ => u
    | .out _ => False.elim (by
        have hm := m.2; rw [h] at hm
        obtain ⟨s, _, hs⟩ := Finset.mem_biUnion.mp hm
        simp [A, kruskalMap] at hs)
  have hInj : Function.Injective toIn := by
    intro u₁ u₂ hEq
    have hMem : KruskalMode.colIn s0 ∈ A.inModes :=
      Finset.mem_biUnion.mpr ⟨s0, Finset.mem_univ _, by simp [A, kruskalMap]⟩
    have hAt := congrFun hEq ⟨KruskalMode.colIn s0, hMem⟩
    exact Fin.ext (by simpa [toIn] using congrArg Fin.val hAt)
  dsimp only [SocketedMultilinearMap.evalMap]
  change (∑ j : ModePos J A.inModes,
    A.coeff (gluePos (Finset.Subset.refl _) j jOut) *
      ∏ s : Fin ℓ, X s (resPos (A.inSocket_sub_inModes s) j)) = _
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : ModePos J A.inModes => ∃ u, toIn u = j)]
  have hZero : (∑ j ∈ Finset.univ.filter (fun j : ModePos J A.inModes => ¬∃ u, toIn u = j),
      A.coeff (gluePos (Finset.Subset.refl _) j jOut) *
        ∏ s : Fin ℓ, X s (resPos (A.inSocket_sub_inModes s) j)) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hNotEx : ¬∃ u, toIn u = j := (Finset.mem_filter.mp hj).2
    have hCoeff0 : A.coeff (gluePos (Finset.Subset.refl _) j jOut) = 0 := by
      dsimp only [A, kruskalMap]
      split_ifs with hc
      · exfalso
        have hCol0 : KruskalMode.colIn s0 ∈ A.inModes :=
          Finset.mem_biUnion.mpr ⟨s0, Finset.mem_univ _, by simp [A, kruskalMap]⟩
        refine hNotEx ⟨j ⟨.colIn s0, hCol0⟩, funext fun ⟨m, hm⟩ => ?_⟩
        cases m with
        | rowIn s =>
            have hInR : KruskalMode.rowIn s ∈ A.inModes :=
              Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _, by simp [A, kruskalMap]⟩
            have hNotOut : KruskalMode.out s ∉ A.inModes := by
              intro h; obtain ⟨s', _, hs'⟩ := Finset.mem_biUnion.mp h; simp [A, kruskalMap] at hs'
            have hEqR := hc.1 s
            dsimp only [SocketedMultilinearMap.inModes, A, kruskalMap] at hInR hNotOut
            simp only [gluePos, hInR, hNotOut, ↓reduceDIte] at hEqR
            exact Fin.ext hEqR.symm
        | colIn s =>
            have hInC : KruskalMode.colIn s ∈ A.inModes :=
              Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _, by simp [A, kruskalMap]⟩
            have hEqC := hc.2 s0 s
            dsimp only [SocketedMultilinearMap.inModes, A, kruskalMap] at hCol0 hInC
            simp only [gluePos, hCol0, hInC, ↓reduceDIte] at hEqC
            exact Fin.ext hEqC
        | out s =>
            obtain ⟨s', _, hs'⟩ := Finset.mem_biUnion.mp hm; simp [A, kruskalMap] at hs'
      · rfl
    rw [hCoeff0, zero_mul]
  rw [hZero, add_zero]
  refine (Finset.sum_bij (fun u _ => toIn u) ?_ ?_ ?_ ?_).symm
  · intro u _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u, rfl⟩⟩
  · intro u₁ _ u₂ _ h; exact hInj h
  · intro j hj; obtain ⟨u, rfl⟩ := (Finset.mem_filter.mp hj).2; exact ⟨u, Finset.mem_univ _, rfl⟩
  · intro u _
    have hCoeff1 : A.coeff (gluePos (Finset.Subset.refl _) (toIn u) jOut) = 1 := by
      dsimp only [A, kruskalMap]
      split_ifs with hc
      · rfl
      · exfalso; apply hc
        refine ⟨fun s => ?_, fun s₁ s₂ => ?_⟩
        · have hInR : KruskalMode.rowIn s ∈ A.inModes :=
            Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _, by simp [A, kruskalMap]⟩
          have hNotOut : KruskalMode.out s ∉ A.inModes := by
            intro h; obtain ⟨s', _, hs'⟩ := Finset.mem_biUnion.mp h; simp [A, kruskalMap] at hs'
          dsimp only [SocketedMultilinearMap.inModes, A, kruskalMap] at hInR hNotOut
          simp only [gluePos, hInR, hNotOut, ↓reduceDIte, toIn]
          rfl
        · have hIn1 : KruskalMode.colIn s₁ ∈ A.inModes :=
            Finset.mem_biUnion.mpr ⟨s₁, Finset.mem_univ _, by simp [A, kruskalMap]⟩
          have hIn2 : KruskalMode.colIn s₂ ∈ A.inModes :=
            Finset.mem_biUnion.mpr ⟨s₂, Finset.mem_univ _, by simp [A, kruskalMap]⟩
          dsimp only [SocketedMultilinearMap.inModes, A, kruskalMap] at hIn1 hIn2
          simp only [gluePos, hIn1, hIn2, ↓reduceDIte, toIn]
    rw [hCoeff1, one_mul]
    refine Finset.prod_congr rfl fun s _ => ?_
    congr 1; funext ⟨m, hm⟩
    rcases Finset.mem_insert.mp hm with rfl | hm'
    · rfl
    · rcases Finset.mem_singleton.mp hm' with rfl; rfl

/-- Bundled mode index type for the `q`-uniform `ℓ`-linear Kruskal operator (`n = q^k`, `r = q^m`,
`arXiv Lemma 5.10`). -/
inductive BundledKruskalMode (ℓ k m : Nat) : Type
  -- `j`-th length-`q` row mode of the `s`-th input matrix `A^{(s)}`.
  | rowIn (s : Fin ℓ) (j : Fin k)
  -- `j`-th length-`q` column mode of the `s`-th input matrix `A^{(s)}`.
  | colIn (s : Fin ℓ) (j : Fin m)
  -- `j`-th length-`q` output mode of coordinate `s`.
  | out (s : Fin ℓ) (j : Fin k)
  deriving DecidableEq

/-- **Bundled `ℓ`-Linear Kruskal Operator (`n = q^k`, `r = q^m`, `arXiv Lemma 5.10`):**
all modes have uniform length `q`, each input socket `s : Fin ℓ` has `k + m` modes (`vol = q^(k+m)`),
and the output socket has `ℓ * k` modes (`vol = q^(ℓ*k)`). -/
def bundledKruskalMap (R : Type) [CommRing R] (ℓ q : Nat) (hq1 : 1 ≤ q) (k m : Nat) :
    SocketedMultilinearMap R (constModeTyping (BundledKruskalMode ℓ k m) q hq1) ℓ where
  inSockets s :=
    (Finset.univ.image (BundledKruskalMode.rowIn s)) ∪
    (Finset.univ.image (BundledKruskalMode.colIn s))
  outSocket :=
    Finset.univ.biUnion fun s : Fin ℓ => Finset.univ.image (BundledKruskalMode.out s)
  pairwise_disjoint_in s₁ s₂ hne := by
    refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
    rcases Finset.mem_union.mp h1 with h1r | h1c <;> rcases Finset.mem_union.mp h2 with h2r | h2c
    · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1r; obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp h2r
      cases hEq; exact hne rfl
    · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1r; obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp h2c
      cases hEq
    · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1c; obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp h2r
      cases hEq
    · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1c; obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp h2c
      cases hEq; exact hne rfl
  disjoint_in_out s := by
    refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
    obtain ⟨_, _, hx⟩ := Finset.mem_biUnion.mp h2
    obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hx
    rcases Finset.mem_union.mp h1 with h1r | h1c
    · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1r; cases hEq
    · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1c; cases hEq
  coeff j :=
    if (∀ (s : Fin ℓ) (c : Fin k),
          (j ⟨BundledKruskalMode.rowIn s c, Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _,
              Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ c))⟩)⟩).1 =
          (j ⟨BundledKruskalMode.out s c, Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ c)⟩)⟩).1) ∧
       (∀ (s₁ s₂ : Fin ℓ) (c : Fin m),
          (j ⟨BundledKruskalMode.colIn s₁ c, Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨s₁, Finset.mem_univ _,
              Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ c))⟩)⟩).1 =
          (j ⟨BundledKruskalMode.colIn s₂ c, Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨s₂, Finset.mem_univ _,
              Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ c))⟩)⟩).1)
    then 1 else 0

/-- Exact evaluation formula for `bundledKruskalMap R ℓ q hq1 k m` (`1 ≤ ℓ`). -/
theorem evalMap_bundledKruskalMap_eq {R : Type} [CommRing R] {ℓ q k m : Nat}
    (hℓ : 1 ≤ ℓ) (hq1 : 1 ≤ q)
    (X : ∀ s : Fin ℓ, ModeTensor R (constModeTyping (BundledKruskalMode ℓ k m) q hq1)
      ((bundledKruskalMap R ℓ q hq1 k m).inSockets s))
    (jOut : ModePos (constModeTyping (BundledKruskalMode ℓ k m) q hq1)
      (bundledKruskalMap R ℓ q hq1 k m).outSocket) :
    (bundledKruskalMap R ℓ q hq1 k m).evalMap X jOut =
      ∑ u : Fin m → Fin q, ∏ s : Fin ℓ, X s (fun x =>
        match h : x.1 with
        | .rowIn _ c => jOut ⟨.out s c,
            Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ c)⟩⟩
        | .colIn _ c => u c
        | .out _ _ => False.elim (by
            have hx := x.2; rw [h] at hx
            rcases Finset.mem_union.mp hx with hr | hc
            · obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hr; cases hEq
            · obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hc; cases hEq)) := by
  let A := bundledKruskalMap R ℓ q hq1 k m
  let J := constModeTyping (BundledKruskalMode ℓ k m) q hq1
  let s0 : Fin ℓ := ⟨0, hℓ⟩
  let toIn : (Fin m → Fin q) → ModePos J A.inModes := fun u x =>
    match h : x.1 with
    | .rowIn s c => jOut ⟨.out s c,
        Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ c)⟩⟩
    | .colIn _ c => u c
    | .out _ _ => False.elim (by
        have hx := x.2; rw [h] at hx
        obtain ⟨s, _, hs⟩ := Finset.mem_biUnion.mp hx
        rcases Finset.mem_union.mp hs with hr | hc
        · obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hr; cases hEq
        · obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hc; cases hEq)
  have hInj : Function.Injective toIn := by
    intro u₁ u₂ hEq; funext c
    have hMem : BundledKruskalMode.colIn s0 c ∈ A.inModes :=
      Finset.mem_biUnion.mpr ⟨s0, Finset.mem_univ _,
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ c))⟩
    have hAt := congrFun hEq ⟨BundledKruskalMode.colIn s0 c, hMem⟩
    exact Fin.ext (by simpa [toIn] using congrArg Fin.val hAt)
  dsimp only [SocketedMultilinearMap.evalMap]
  change (∑ j : ModePos J A.inModes,
    A.coeff (gluePos (Finset.Subset.refl _) j jOut) *
      ∏ s : Fin ℓ, X s (resPos (A.inSocket_sub_inModes s) j)) = _
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : ModePos J A.inModes => ∃ u, toIn u = j)]
  have hZero : (∑ j ∈ Finset.univ.filter (fun j : ModePos J A.inModes => ¬∃ u, toIn u = j),
      A.coeff (gluePos (Finset.Subset.refl _) j jOut) *
        ∏ s : Fin ℓ, X s (resPos (A.inSocket_sub_inModes s) j)) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hNotEx : ¬∃ u, toIn u = j := (Finset.mem_filter.mp hj).2
    have hCoeff0 : A.coeff (gluePos (Finset.Subset.refl _) j jOut) = 0 := by
      dsimp only [A, bundledKruskalMap]
      split_ifs with hc
      · exfalso
        let u : Fin m → Fin q := fun c =>
          j ⟨.colIn s0 c, Finset.mem_biUnion.mpr ⟨s0, Finset.mem_univ _,
            Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ c))⟩⟩
        refine hNotEx ⟨u, funext fun ⟨x, hx⟩ => ?_⟩
        cases x with
        | rowIn s c =>
            have hInR : BundledKruskalMode.rowIn s c ∈ A.inModes :=
              Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _,
                Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ c))⟩
            have hNotOut : BundledKruskalMode.out s c ∉ A.inModes := by
              intro h; obtain ⟨s', _, hs'⟩ := Finset.mem_biUnion.mp h
              rcases Finset.mem_union.mp hs' with hr | hcm
              · obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hr; cases hEq
              · obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hcm; cases hEq
            have hEqR := hc.1 s c
            dsimp only [SocketedMultilinearMap.inModes, A, bundledKruskalMap] at hInR hNotOut
            simp only [gluePos, hInR, hNotOut, ↓reduceDIte] at hEqR
            exact Fin.ext hEqR.symm
        | colIn s c =>
            have hCol0 : BundledKruskalMode.colIn s0 c ∈ A.inModes :=
              Finset.mem_biUnion.mpr ⟨s0, Finset.mem_univ _,
                Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ c))⟩
            have hInC : BundledKruskalMode.colIn s c ∈ A.inModes :=
              Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _,
                Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ c))⟩
            have hEqC := hc.2 s0 s c
            dsimp only [SocketedMultilinearMap.inModes, A, bundledKruskalMap] at hCol0 hInC
            simp only [gluePos, hCol0, hInC, ↓reduceDIte] at hEqC
            exact Fin.ext hEqC
        | out s c =>
            obtain ⟨s', _, hs'⟩ := Finset.mem_biUnion.mp hx
            rcases Finset.mem_union.mp hs' with hr | hcm
            · obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hr; cases hEq
            · obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hcm; cases hEq
      · rfl
    rw [hCoeff0, zero_mul]
  rw [hZero, add_zero]
  refine (Finset.sum_bij (fun u _ => toIn u) ?_ ?_ ?_ ?_).symm
  · intro u _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u, rfl⟩⟩
  · intro u₁ _ u₂ _ h; exact hInj h
  · intro j hj; obtain ⟨u, rfl⟩ := (Finset.mem_filter.mp hj).2; exact ⟨u, Finset.mem_univ _, rfl⟩
  · intro u _
    have hCoeff1 : A.coeff (gluePos (Finset.Subset.refl _) (toIn u) jOut) = 1 := by
      dsimp only [A, bundledKruskalMap]
      split_ifs with hc
      · rfl
      · exfalso; apply hc
        refine ⟨fun s c => ?_, fun s₁ s₂ c => ?_⟩
        · have hInR : BundledKruskalMode.rowIn s c ∈ A.inModes :=
            Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _,
              Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ c))⟩
          have hNotOut : BundledKruskalMode.out s c ∉ A.inModes := by
            intro h; obtain ⟨s', _, hs'⟩ := Finset.mem_biUnion.mp h
            rcases Finset.mem_union.mp hs' with hr | hcm
            · obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hr; cases hEq
            · obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hcm; cases hEq
          dsimp only [SocketedMultilinearMap.inModes, A, bundledKruskalMap] at hInR hNotOut
          simp only [gluePos, hInR, hNotOut, ↓reduceDIte, toIn]
          rfl
        · have hIn1 : BundledKruskalMode.colIn s₁ c ∈ A.inModes :=
            Finset.mem_biUnion.mpr ⟨s₁, Finset.mem_univ _,
              Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ c))⟩
          have hIn2 : BundledKruskalMode.colIn s₂ c ∈ A.inModes :=
            Finset.mem_biUnion.mpr ⟨s₂, Finset.mem_univ _,
              Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ c))⟩
          dsimp only [SocketedMultilinearMap.inModes, A, bundledKruskalMap] at hIn1 hIn2
          simp only [gluePos, hIn1, hIn2, ↓reduceDIte, toIn]
    rw [hCoeff1, one_mul]
    refine Finset.prod_congr rfl fun s _ => ?_
    congr 1; funext ⟨x, hx⟩
    rcases Finset.mem_union.mp hx with hr | hc
    · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hr; rfl
    · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hc; rfl

/-! ## Section 2: Mode Reindexing, Subnetwork Execution Replay, & Parametric `arXiv Lemma 5.10` -/

/-- Transport a `HyperTensorNet` along a length-preserving injective mode embedding `ι : M₁ ↪ M₂`. -/
def reindexModesNet {R M₁ M₂ : Type} [CommRing R] [DecidableEq M₁] [DecidableEq M₂]
    {J₁ : ModeTyping M₁} {J₂ : ModeTyping M₂}
    (D : HyperTensorNet R J₁) (ι : M₁ ↪ M₂) (hLen : ∀ e : M₁, J₂.len (ι e) = J₁.len e) :
    HyperTensorNet R J₂ where
  verts := D.verts
  modes := D.modes.map ι
  boundary := D.boundary.map ι
  inc v := (D.inc v).map ι
  boundary_sub := Finset.map_subset_map.mpr D.boundary_sub
  inc_sub v hv := Finset.map_subset_map.mpr (D.inc_sub v hv)
  inc_outside v hv := by rw [D.inc_outside v hv, Finset.map_empty]
  nondegenerate m hm := by
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp hm
    obtain ⟨v, hv, hve⟩ := D.nondegenerate e he
    exact ⟨v, hv, Finset.mem_map_of_mem ι hve⟩
  tensor v p := D.tensor v fun ⟨e, he⟩ => Fin.cast (hLen e) (p ⟨ι e, Finset.mem_map_of_mem ι he⟩)

/-- Exact evaluation invariance under `reindexModesNet`. -/
theorem reindexModesNet_evalTensor {R M₁ M₂ : Type} [CommRing R]
    [DecidableEq M₁] [DecidableEq M₂] {J₁ : ModeTyping M₁} {J₂ : ModeTyping M₂}
    (D : HyperTensorNet R J₁) (ι : M₁ ↪ M₂) (hLen : ∀ e : M₁, J₂.len (ι e) = J₁.len e)
    (p : ModePos J₂ (reindexModesNet D ι hLen).boundary) :
    (reindexModesNet D ι hLen).evalTensor p =
      D.evalTensor fun ⟨e, he⟩ => Fin.cast (hLen e) (p ⟨ι e, Finset.mem_map_of_mem ι he⟩) := by
  let D' := reindexModesNet D ι hLen
  have hSdiff : D'.modes \ D'.boundary = (D.modes \ D.boundary).map ι := by
    ext x; simp only [D', reindexModesNet, Finset.mem_sdiff, Finset.mem_map]
    constructor
    · rintro ⟨⟨e, heM, rfl⟩, hnb⟩
      exact ⟨e, ⟨heM, fun hb => hnb ⟨e, hb, rfl⟩⟩, rfl⟩
    · rintro ⟨e, ⟨heM, heNB⟩, rfl⟩
      exact ⟨⟨e, heM, rfl⟩, fun ⟨e', hb', hEq⟩ => heNB (ι.injective hEq ▸ hb')⟩
  let toInt : ModePos J₁ (D.modes \ D.boundary) → ModePos J₂ (D'.modes \ D'.boundary) :=
    fun j ⟨x, hx⟩ =>
      have hEx : ∃ e ∈ D.modes \ D.boundary, ι e = x := Finset.mem_map.mp (hSdiff ▸ hx)
      Fin.cast ((hLen hEx.choose).symm.trans (congrArg J₂.len hEx.choose_spec.2)) (j ⟨hEx.choose, hEx.choose_spec.1⟩)
  let fromInt : ModePos J₂ (D'.modes \ D'.boundary) → ModePos J₁ (D.modes \ D.boundary) :=
    fun j ⟨e, he⟩ => Fin.cast (hLen e) (j ⟨ι e, hSdiff.symm ▸ Finset.mem_map_of_mem ι he⟩)
  unfold HyperTensorNet.evalTensor
  refine (Finset.sum_bij (fun j _ => toInt j) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_).symm
  · intro j₁ _ j₂ _ hEq; funext ⟨e, he⟩
    have hAt := congrFun hEq ⟨ι e, hSdiff.symm ▸ Finset.mem_map_of_mem ι he⟩
    dsimp only [toInt] at hAt
    have hEx : ∃ e' ∈ D.modes \ D.boundary, ι e' = ι e := ⟨e, he, rfl⟩
    have hCh : hEx.choose = e := ι.injective hEx.choose_spec.2
    apply Fin.ext
    have hVal := congrArg Fin.val hAt
    simp only [Fin.val_cast] at hVal
    have hCast : ∀ (e' : M₁) (he' : e' ∈ D.modes \ D.boundary), e' = e →
        (j₁ ⟨e', he'⟩).1 = (j₁ ⟨e, he⟩).1 ∧ (j₂ ⟨e', he'⟩).1 = (j₂ ⟨e, he⟩).1 := by
      rintro _ _ rfl; exact ⟨rfl, rfl⟩
    exact (hCast _ _ hCh).1.symm.trans (hVal.trans (hCast _ _ hCh).2)
  · intro j _
    refine ⟨fromInt j, Finset.mem_univ _, funext fun ⟨x, hx⟩ => ?_⟩
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp (hSdiff ▸ hx)
    dsimp only [toInt, fromInt]
    have hEx : ∃ e' ∈ D.modes \ D.boundary, ι e' = ι e := ⟨e, he, rfl⟩
    have hCh : hEx.choose = e := ι.injective hEx.choose_spec.2
    apply Fin.ext; simp only [Fin.val_cast]
    have hCast : ∀ (e' : M₁) (he' : e' ∈ D.modes \ D.boundary), e' = e →
        (j ⟨ι e', hSdiff.symm ▸ Finset.mem_map_of_mem ι he'⟩).1 =
        (j ⟨ι e, hx⟩).1 := by rintro _ _ rfl; rfl
    exact hCast _ hEx.choose_spec.1 hCh
  · intro j _
    refine Finset.prod_congr rfl fun v hv => ?_
    dsimp only [D', reindexModesNet]
    congr 1; funext ⟨e, he⟩
    apply Fin.ext; simp only [Fin.val_cast, gluePos]
    by_cases hb : e ∈ D.boundary
    · have hb' : ι e ∈ D.boundary.map ι := Finset.mem_map_of_mem ι hb
      simp only [hb, hb', ↓reduceDIte, Fin.val_cast]
    · have hb' : ι e ∉ D.boundary.map ι := fun h => by
        obtain ⟨e', he', hEq⟩ := Finset.mem_map.mp h; exact hb (ι.injective hEq ▸ he')
      simp only [hb, hb', ↓reduceDIte, toInt, Fin.val_cast]
      have hEx : ∃ e' ∈ D.modes \ D.boundary, ι e' = ι e := ⟨e, Finset.mem_sdiff.mpr ⟨D.inc_sub v hv he, hb⟩, rfl⟩
      have hCh : hEx.choose = e := ι.injective hEx.choose_spec.2
      have hCast : ∀ (e' : M₁) (he' : e' ∈ D.modes \ D.boundary), e' = e →
          (j ⟨e', he'⟩).1 = (j ⟨e, Finset.mem_sdiff.mpr ⟨D.inc_sub v hv he, hb⟩⟩).1 := by
        rintro _ _ rfl; rfl
      exact (hCast _ _ hCh).symm

/-- Replay an arbitrary execution `E : NetExec D₁` inside a larger network `D₂` containing an
isomorphic copy of `D₁` (via `φ` on vertices and `ι` on modes) plus disjoint extra vertices
`V_extra` whose incident modes all lie in `D₁.boundary.map ι`, leaving `V_extra` untouched and
paying cost at most `max E.cost rest.cost`. -/
theorem replayExec_with_extra_verts {R M₁ M₂ : Type} [CommRing R] [DecidableEq M₁] [DecidableEq M₂]
    {J₁ : ModeTyping M₁} {J₂ : ModeTyping M₂}
    (ι : M₁ ↪ M₂) (hLen : ∀ e : M₁, J₂.len (ι e) = J₁.len e) :
    ∀ {D₁ : HyperTensorNet R J₁} (E : NetExec D₁) (D₂ : HyperTensorNet R J₂)
      (φ : Nat → Nat) (V_extra : Finset Nat),
      (∀ u ∈ D₁.verts, ∀ v ∈ D₁.verts, φ u = φ v → u = v) →
      Disjoint (D₁.verts.image φ) V_extra →
      D₂.verts = D₁.verts.image φ ∪ V_extra →
      D₂.modes = D₁.modes.map ι →
      (∀ e ∈ D₁.modes, ι e ∈ D₂.boundary ∨ (∃ z ∈ V_extra, ι e ∈ D₂.inc z) ↔ e ∈ D₁.boundary) →
      (∀ v ∈ D₁.verts, D₂.inc (φ v) = (D₁.inc v).map ι) →
      (∀ z ∈ V_extra, D₂.inc z ⊆ D₁.boundary.map ι) →
      ∃ (D₂' : HyperTensorNet R J₂) (v_fin : Nat) (wrap : NetExec D₂' → NetExec D₂),
        (∀ rest : NetExec D₂', (wrap rest).cost ≤ max E.cost rest.cost) ∧
        v_fin ∉ V_extra ∧
        D₂'.verts = insert v_fin V_extra ∧
        D₂'.modes = D₁.boundary.map ι ∧
        D₂'.boundary = D₂.boundary ∧
        D₂'.inc v_fin = D₁.boundary.map ι ∧
        (∀ z ∈ V_extra, D₂'.inc z = D₂.inc z) := by
  intro D₁ E
  induction E with
  | @done D₁ hCard₁ hLoop₁ =>
      intro D₂ φ V_extra _ hDisj hVerts hModes hBndIff hIncφ hIncEx
      obtain ⟨u₀, hEqU₀⟩ := Finset.card_eq_one.mp hCard₁
      have hu₀ : u₀ ∈ D₁.verts := hEqU₀ ▸ Finset.mem_singleton_self u₀
      have hM_eq_B : D₁.modes = D₁.boundary := by
        apply Finset.Subset.antisymm _ D₁.boundary_sub
        intro e heM
        by_contra hnb
        apply hLoop₁ e
        refine ⟨heM, hnb, ?_⟩
        have hEqIV : D₁.incVerts e = {u₀} := by
          apply Finset.Subset.antisymm
          · intro v hv; exact hEqU₀ ▸ (D₁.mem_incVerts e v).mp hv |>.1
          · obtain ⟨v, hv, hve⟩ := D₁.nondegenerate e heM
            rw [hEqU₀, Finset.mem_singleton] at hv
            intro w hw; rw [Finset.mem_singleton.mp hw]
            exact (D₁.mem_incVerts e u₀).mpr ⟨hu₀, hv ▸ hve⟩
        rw [hEqIV, Finset.card_singleton]
      have hIncU₀ : D₁.inc u₀ = D₁.boundary := by
        apply Finset.Subset.antisymm (hM_eq_B ▸ D₁.inc_sub u₀ hu₀)
        intro e heB
        obtain ⟨v, hv, hve⟩ := D₁.nondegenerate e (D₁.boundary_sub heB)
        rw [hEqU₀, Finset.mem_singleton] at hv; exact hv ▸ hve
      refine ⟨D₂, φ u₀, id, fun rest => Nat.le_max_right _ _,
        Finset.disjoint_left.mp hDisj (Finset.mem_image_of_mem φ hu₀), ?_, ?_, rfl, ?_, fun _ _ => rfl⟩
      · rw [hVerts, hEqU₀, Finset.image_singleton, Finset.singleton_union]
      · rw [hModes, hM_eq_B]
      · rw [hIncφ u₀ hu₀, hIncU₀]
  | @step D₁ W₁ hSub₁ hValid₁ rest ih =>
      intro D₂ φ V_extra hInj hDisj hVerts hModes hBndIff hIncφ hIncEx
      let W₂ : Finset Nat := W₁.image φ
      have hSub₂ : W₂ ⊆ D₂.verts := by
        rw [hVerts]; exact (Finset.image_subset_image hSub₁).trans Finset.subset_union_left
      have hCardW : W₂.card = W₁.card :=
        Finset.card_image_of_injOn fun u hu v hv => hInj u (hSub₁ hu) v (hSub₁ hv)
      have hSubModesEq : D₂.subModes W₂ = (D₁.subModes W₁).map ι := by
        ext x; simp only [HyperTensorNet.mem_subModes, Finset.mem_map, hModes]
        constructor
        · rintro ⟨⟨e, heM, rfl⟩, w, hw, hwi⟩
          obtain ⟨hwW₂, _⟩ := Finset.mem_inter.mp hw
          obtain ⟨v, hvW₁, rfl⟩ := Finset.mem_image.mp hwW₂
          rw [hIncφ v (hSub₁ hvW₁)] at hwi
          exact ⟨e, ⟨heM, v, Finset.mem_inter.mpr ⟨hvW₁, hSub₁ hvW₁⟩, (Finset.mem_map' ι).mp hwi⟩, rfl⟩
        · rintro ⟨e, ⟨heM, v, hv, hvi⟩, rfl⟩
          obtain ⟨hvW₁, hvD₁⟩ := Finset.mem_inter.mp hv
          refine ⟨⟨e, heM, rfl⟩, φ v, Finset.mem_inter.mpr
            ⟨Finset.mem_image_of_mem φ hvW₁, hSub₂ (Finset.mem_image_of_mem φ hvW₁)⟩, ?_⟩
          rw [hIncφ v hvD₁]; exact Finset.mem_map_of_mem ι hvi
      have hSubBndEq : D₂.subBoundary W₂ = (D₁.subBoundary W₁).map ι := by
        ext x; simp only [HyperTensorNet.mem_subBoundary, Finset.mem_map, hSubModesEq]
        constructor
        · rintro ⟨⟨e, heSM, rfl⟩, hOut⟩
          have heM : e ∈ D₁.modes := ((D₁.mem_subModes W₁ e).mp heSM).1
          refine ⟨e, ⟨heSM, ?_⟩, rfl⟩
          rcases hOut with hDB | ⟨z, hzDiff, hzi⟩
          · exact Or.inl ((hBndIff e heM).mp (Or.inl hDB))
          · obtain ⟨hzV, hzNW⟩ := Finset.mem_sdiff.mp hzDiff
            rw [hVerts] at hzV
            rcases Finset.mem_union.mp hzV with hzIm | hzEx
            · obtain ⟨v, hvD₁, rfl⟩ := Finset.mem_image.mp hzIm
              have hnvW₁ : v ∉ W₁ := fun h => hzNW (Finset.mem_image_of_mem φ h)
              rw [hIncφ v hvD₁] at hzi
              exact Or.inr ⟨v, Finset.mem_sdiff.mpr ⟨hvD₁, hnvW₁⟩, (Finset.mem_map' ι).mp hzi⟩
            · exact Or.inl ((hBndIff e heM).mp (Or.inr ⟨z, hzEx, hzi⟩))
        · rintro ⟨e, ⟨heSM, hOut⟩, rfl⟩
          have heM : e ∈ D₁.modes := ((D₁.mem_subModes W₁ e).mp heSM).1
          refine ⟨⟨e, heSM, rfl⟩, ?_⟩
          rcases hOut with hB₁ | ⟨v, hvDiff, hvi⟩
          · rcases (hBndIff e heM).mpr hB₁ with hDB | ⟨z, hzEx, hzi⟩
            · exact Or.inl hDB
            · exact Or.inr ⟨z, Finset.mem_sdiff.mpr ⟨hVerts ▸ Finset.mem_union_right _ hzEx,
                fun h => Finset.disjoint_right.mp hDisj hzEx
                  (Finset.image_subset_image hSub₁ h)⟩, hzi⟩
          · obtain ⟨hvD₁, hnvW₁⟩ := Finset.mem_sdiff.mp hvDiff
            refine Or.inr ⟨φ v, Finset.mem_sdiff.mpr ⟨hVerts ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem φ hvD₁),
              fun h => by obtain ⟨u, huW₁, hEq⟩ := Finset.mem_image.mp h
                          exact hnvW₁ (hInj u (hSub₁ huW₁) v hvD₁ hEq ▸ huW₁)⟩, ?_⟩
            rw [hIncφ v hvD₁]; exact Finset.mem_map_of_mem ι hvi
      have hValid₂ : 2 ≤ W₂.card ∨ (W₂.card = 1 ∧ ∃ v ∈ W₂, ∃ e, D₂.isLoop e ∧ e ∈ D₂.inc v) := by
        rcases hValid₁ with h2 | ⟨h1, v, hvW₁, e, hLoopE, hve⟩
        · exact Or.inl (hCardW ▸ h2)
        · refine Or.inr ⟨hCardW ▸ h1, φ v, Finset.mem_image_of_mem φ hvW₁, ι e, ?_, ?_⟩
          · refine ⟨hModes ▸ Finset.mem_map_of_mem ι hLoopE.1,
              fun hDB => hLoopE.2.1 ((hBndIff e hLoopE.1).mp (Or.inl hDB)), ?_⟩
            have hIncV : D₂.incVerts (ι e) = (D₁.incVerts e).image φ := by
              ext w; simp only [HyperTensorNet.mem_incVerts, Finset.mem_image, hVerts, Finset.mem_union]
              constructor
              · rintro ⟨hwIm | hwEx, hwi⟩
                · obtain ⟨u, hu, rfl⟩ := hwIm
                  rw [hIncφ u hu] at hwi; exact ⟨u, ⟨hu, (Finset.mem_map' ι).mp hwi⟩, rfl⟩
                · exact False.elim (hLoopE.2.1 ((hBndIff e hLoopE.1).mp (Or.inr ⟨w, hwEx, hwi⟩)))
              · rintro ⟨u, ⟨hu, hui⟩, rfl⟩
                exact ⟨Or.inl ⟨u, hu, rfl⟩, hIncφ u hu ▸ Finset.mem_map_of_mem ι hui⟩
            rw [hIncV, Finset.card_image_of_injOn (fun u hu u' hu' =>
              hInj u ((D₁.mem_incVerts e u).mp hu).1 u' ((D₁.mem_incVerts e u').mp hu').1)]
            exact hLoopE.2.2
          · rw [hIncφ v (hSub₁ hvW₁)]; exact Finset.mem_map_of_mem ι hve
      have hStepEq : D₂.stepCost W₂ = D₁.stepCost W₁ := by
        dsimp only [HyperTensorNet.stepCost, ModeTyping.modeVol]
        rw [hSubModesEq, Finset.prod_map]
        exact Finset.prod_congr rfl fun e _ => hLen e
      let φ' : Nat → Nat := fun u => if u = D₁.freshVert then D₂.freshVert else φ u
      have hDisjIm : Disjoint ((D₁.contractSubset W₁).verts.image φ') V_extra := by
        refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx1
        rcases Finset.mem_insert.mp hu with rfl | huDiff
        · simp only [φ', ↓reduceIte] at hx2
          exact (lt_irrefl _) (D₂.lt_freshVert (hVerts ▸ Finset.mem_union_right _ hx2))
        · have hne : u ≠ D₁.freshVert := ne_of_lt (D₁.lt_freshVert (Finset.mem_sdiff.mp huDiff).1)
          simp only [φ', hne, ↓reduceIte] at hx2
          exact Finset.disjoint_left.mp hDisj (Finset.mem_image_of_mem φ (Finset.mem_sdiff.mp huDiff).1) hx2
      have hVerts' : (D₂.contractSubset W₂).verts = (D₁.contractSubset W₁).verts.image φ' ∪ V_extra := by
        ext x
        change x ∈ insert D₂.freshVert (D₂.verts \ W₂) ↔ _
        simp only [Finset.mem_insert, Finset.mem_sdiff, hVerts, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro (rfl | ⟨(⟨u, hu, rfl⟩ | hxEx), hxNW⟩)
          · exact Or.inl ⟨D₁.freshVert, Finset.mem_insert_self _ _, by simp [φ']⟩
          · have hnuW : u ∉ W₁ := fun h => hxNW (Finset.mem_image_of_mem φ h)
            have hne : u ≠ D₁.freshVert := ne_of_lt (D₁.lt_freshVert hu)
            exact Or.inl ⟨u, Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hu, hnuW⟩), by simp [φ', hne]⟩
          · exact Or.inr hxEx
        · rintro (⟨u, hu, rfl⟩ | hxEx)
          · rcases Finset.mem_insert.mp hu with rfl | huDiff
            · exact Or.inl (by simp [φ'])
            · obtain ⟨huD₁, hnuW₁⟩ := Finset.mem_sdiff.mp huDiff
              have hne : u ≠ D₁.freshVert := ne_of_lt (D₁.lt_freshVert huD₁)
              refine Or.inr ⟨Or.inl ⟨u, huD₁, by simp [φ', hne]⟩, fun h => ?_⟩
              simp only [φ', hne, ↓reduceIte] at h
              obtain ⟨v, hvW₁, hEq⟩ := Finset.mem_image.mp h
              exact hnuW₁ (hInj v (hSub₁ hvW₁) u huD₁ hEq ▸ hvW₁)
          · exact Or.inr ⟨Or.inr hxEx, fun h => Finset.disjoint_right.mp hDisj hxEx
              (Finset.image_subset_image hSub₁ h)⟩
      have hModes' : (D₂.contractSubset W₂).modes = (D₁.contractSubset W₁).modes.map ι := by
        change D₂.modes \ (D₂.subModes W₂ \ D₂.subBoundary W₂) = (D₁.modes \ (D₁.subModes W₁ \ D₁.subBoundary W₁)).map ι
        rw [hModes, hSubModesEq, hSubBndEq]
        ext x; simp only [Finset.mem_sdiff, Finset.mem_map]
        constructor
        · rintro ⟨⟨e, heM, rfl⟩, hNInt⟩
          exact ⟨e, ⟨heM, fun ⟨hSM, hNB⟩ =>
            hNInt ⟨⟨e, hSM, rfl⟩, fun ⟨e', hB', hEq⟩ => hNB (ι.injective hEq ▸ hB')⟩⟩, rfl⟩
        · rintro ⟨e, ⟨heM, hNInt⟩, rfl⟩
          exact ⟨⟨e, heM, rfl⟩, fun ⟨⟨e₁, hSM, hEq1⟩, hNB⟩ =>
            hNInt ⟨ι.injective hEq1 ▸ hSM, fun hB => hNB ⟨e, hB, rfl⟩⟩⟩
      have hInj' : ∀ u ∈ (D₁.contractSubset W₁).verts, ∀ v ∈ (D₁.contractSubset W₁).verts, φ' u = φ' v → u = v := by
        intro u hu v hv hEq
        rcases Finset.mem_insert.mp hu with rfl | huD <;> rcases Finset.mem_insert.mp hv with rfl | hvD
        · rfl
        · have hnv : v ≠ D₁.freshVert := ne_of_lt (D₁.lt_freshVert (Finset.mem_sdiff.mp hvD).1)
          simp only [φ', ↓reduceIte, hnv] at hEq
          exact False.elim ((lt_irrefl _) (hEq ▸ D₂.lt_freshVert
            (hVerts ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem φ (Finset.mem_sdiff.mp hvD).1))))
        · have hnu : u ≠ D₁.freshVert := ne_of_lt (D₁.lt_freshVert (Finset.mem_sdiff.mp huD).1)
          simp only [φ', ↓reduceIte, hnu] at hEq
          exact False.elim ((lt_irrefl _) (hEq.symm ▸ D₂.lt_freshVert
            (hVerts ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem φ (Finset.mem_sdiff.mp huD).1))))
        · have hnu : u ≠ D₁.freshVert := ne_of_lt (D₁.lt_freshVert (Finset.mem_sdiff.mp huD).1)
          have hnv : v ≠ D₁.freshVert := ne_of_lt (D₁.lt_freshVert (Finset.mem_sdiff.mp hvD).1)
          simp only [φ', hnu, hnv, ↓reduceIte] at hEq
          exact hInj u (Finset.mem_sdiff.mp huD).1 v (Finset.mem_sdiff.mp hvD).1 hEq
      have hIncEx' : ∀ z ∈ V_extra, (D₂.contractSubset W₂).inc z = D₂.inc z := fun z hz => by
        have hne : z ≠ D₂.freshVert := ne_of_lt (D₂.lt_freshVert (hVerts ▸ Finset.mem_union_right _ hz))
        have hnw : z ∉ W₂ := fun h => Finset.disjoint_right.mp hDisj hz (Finset.image_subset_image hSub₁ h)
        change (if z = D₂.freshVert then _ else if z ∈ D₂.verts \ W₂ then D₂.inc z else ∅) = D₂.inc z
        simp only [hne, ↓reduceIte, Finset.mem_sdiff, hVerts, Finset.mem_union_right _ hz,
          hnw, not_false_eq_true, and_self]
      obtain ⟨D₂', v_fin, wrap', hCost', hvNF, hV', hM', hB', hIncFin', hIncExFin⟩ :=
        ih (D₂.contractSubset W₂) φ' V_extra hInj' hDisjIm hVerts' hModes'
          (fun e he => by
            have heM : e ∈ D₁.modes := (Finset.mem_sdiff.mp he).1
            have hExIff : (∃ z ∈ V_extra, ι e ∈ (D₂.contractSubset W₂).inc z) ↔ (∃ z ∈ V_extra, ι e ∈ D₂.inc z) :=
              exists_congr fun z => and_congr_right fun hz => by rw [hIncEx' z hz]
            change ι e ∈ D₂.boundary ∨ (∃ z ∈ V_extra, ι e ∈ (D₂.contractSubset W₂).inc z) ↔ e ∈ D₁.boundary
            rw [hExIff]; exact hBndIff e heM)
          (fun v hv => by
            rcases Finset.mem_insert.mp hv with rfl | hvD
            · simp only [φ', ↓reduceIte, HyperTensorNet.contractSubset, hSubBndEq]
            · obtain ⟨hvD₁, hnvW₁⟩ := Finset.mem_sdiff.mp hvD
              have hnv : v ≠ D₁.freshVert := ne_of_lt (D₁.lt_freshVert hvD₁)
              have hnv₂ : φ v ≠ D₂.freshVert :=
                ne_of_lt (D₂.lt_freshVert (hVerts ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem φ hvD₁)))
              have hnvW₂ : φ v ∉ W₂ := fun h => by
                obtain ⟨u, huW₁, hEq⟩ := Finset.mem_image.mp h
                exact hnvW₁ (hInj u (hSub₁ huW₁) v hvD₁ hEq ▸ huW₁)
              simp only [φ', hnv, ↓reduceIte]
              change (if φ v = D₂.freshVert then _ else if φ v ∈ D₂.verts \ W₂ then D₂.inc (φ v) else ∅) =
                (if v = D₁.freshVert then _ else if v ∈ D₁.verts \ W₁ then D₁.inc v else ∅).map ι
              simp only [hnv, hnv₂, ↓reduceIte, Finset.mem_sdiff, hVerts,
                Finset.mem_union_left _ (Finset.mem_image_of_mem φ hvD₁),
                hnvW₂, hvD₁, hnvW₁, not_false_eq_true, and_self]
              exact hIncφ v hvD₁)
          (fun z hz => by rw [hIncEx' z hz]; exact hIncEx z hz)
      refine ⟨D₂', v_fin, fun r => .step W₂ hSub₂ hValid₂ (wrap' r), fun r => ?_,
        hvNF, hV', hM', hB', hIncFin', fun z hz => (hIncExFin z hz).trans (hIncEx' z hz)⟩
      dsimp only [NetExec.cost]; rw [hStepEq]
      exact max_le (le_trans (le_max_left _ _) (le_max_left _ _))
        (le_trans (hCost' r) (max_le (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)))

/-- Generic pairwise contraction of a nonempty batch of vertices `vs` into a single fresh vertex `v_acc`
when every step union `inc v_acc ∪ inc (vs i)` stays within a uniform mode bound `cap`. -/
theorem foldVerts_batch {R M : Type} [CommRing R] [DecidableEq M] {J : ModeTyping M} :
    ∀ (t : Nat) (D : HyperTensorNet R J) (v₀ : Nat) (vs : Fin t → Nat) (cap : Nat),
      v₀ ∈ D.verts →
      Function.Injective vs →
      (∀ i, vs i ∈ D.verts ∧ vs i ≠ v₀) →
      (∀ (i : Fin t) (e : M), e ∈ D.inc (vs i) →
        e ∈ D.boundary ∨ ∃ z ∈ D.verts, z ≠ v₀ ∧ (∀ j, z ≠ vs j) ∧ e ∈ D.inc z) →
      (∀ e ∈ D.inc v₀, e ∈ D.boundary ∨ ∃ z ∈ D.verts, z ≠ v₀ ∧ (∀ j, z ≠ vs j) ∧ e ∈ D.inc z) →
      (∀ i : Fin t, J.modeVol (D.inc v₀ ∪
        (Finset.univ.filter fun j : Fin t => j.1 ≤ i.1).biUnion (fun j => D.inc (vs j))) ≤ cap) →
      ∃ (D' : HyperTensorNet R J) (v' : Nat) (wrap : NetExec D' → NetExec D),
        (∀ rest : NetExec D', (wrap rest).cost ≤ max cap rest.cost) ∧
        v' ∈ D'.verts ∧
        v' ∉ D.verts \ (insert v₀ (Finset.univ.image vs)) ∧
        D'.verts = insert v' (D.verts \ (insert v₀ (Finset.univ.image vs))) ∧
        (∀ u ∈ D.verts \ (insert v₀ (Finset.univ.image vs)), D'.inc u = D.inc u) ∧
        D'.inc v' = D.inc v₀ ∪ Finset.univ.biUnion (fun i => D.inc (vs i)) ∧
        D'.modes = D.modes ∧
        D'.boundary = D.boundary := by
  intro t
  induction t with
  | zero =>
      intro D v₀ _ cap hv₀ _ _ _ _ _
      refine ⟨D, v₀, id, fun rest => le_max_right _ _, hv₀, by simp, ?_, fun _ _ => rfl, ?_, rfl, rfl⟩
      · ext x; simp only [Finset.univ_eq_empty, Finset.image_empty, Finset.mem_insert, Finset.mem_sdiff,
          Finset.notMem_empty, or_false]
        exact ⟨fun h => by by_cases hx : x = v₀; exact Or.inl hx; exact Or.inr ⟨h, hx⟩,
          fun h => h.elim (fun hx => hx ▸ hv₀) And.left⟩
      · simp
  | succ t ih =>
      intro D v₀ vs cap hv₀ hInj hVs hAliveVs hAlive0 hCap
      let i0 : Fin (t + 1) := ⟨0, Nat.zero_lt_succ t⟩
      let W : Finset Nat := {v₀, vs i0}
      have hSubW : W ⊆ D.verts := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hv₀
        · exact (Finset.mem_singleton.mp hx') ▸ (hVs i0).1
      have hCardW : W.card = 2 := Finset.card_pair (hVs i0).2.symm
      have hSM : D.subModes W = D.inc v₀ ∪ D.inc (vs i0) := by
        ext e; simp only [HyperTensorNet.mem_subModes, Finset.mem_union]
        constructor
        · rintro ⟨_, z, hz, hzi⟩
          rcases Finset.mem_insert.mp (Finset.mem_inter.mp hz).1 with rfl | hzs
          · exact Or.inl hzi
          · exact Or.inr (Finset.mem_singleton.mp hzs ▸ hzi)
        · rintro (h0 | h1)
          · exact ⟨D.inc_sub v₀ hv₀ h0, v₀, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hv₀⟩, h0⟩
          · exact ⟨D.inc_sub _ (hVs i0).1 h1, vs i0,
              Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), (hVs i0).1⟩, h1⟩
      have hSB : D.subBoundary W = D.subModes W := by
        apply Finset.Subset.antisymm (D.subBoundary_sub_subModes W)
        intro e he; refine (D.mem_subBoundary W e).mpr ⟨he, ?_⟩
        rw [hSM] at he
        have hExOut : e ∈ D.boundary ∨ ∃ z ∈ D.verts, z ≠ v₀ ∧ (∀ j, z ≠ vs j) ∧ e ∈ D.inc z :=
          (Finset.mem_union.mp he).elim (hAlive0 e) (hAliveVs i0 e)
        rcases hExOut with hDB | ⟨z, hzV, hz0, hzVs, hze⟩
        · exact Or.inl hDB
        · refine Or.inr ⟨z, Finset.mem_sdiff.mpr ⟨hzV, fun h => ?_⟩, hze⟩
          rcases Finset.mem_insert.mp h with rfl | h'
          · exact hz0 rfl
          · exact hzVs i0 (Finset.mem_singleton.mp h')
      have hStepLe : D.stepCost W ≤ cap := by
        dsimp only [HyperTensorNet.stepCost]; rw [hSM]
        have hFilt0 : (Finset.univ.filter fun j : Fin (t + 1) => j.1 ≤ i0.1) = {i0} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff, i0]; omega
        have hC0 := hCap i0
        rw [hFilt0, Finset.singleton_biUnion] at hC0; exact hC0
      let D₁ := D.contractSubset W
      have hM₁ : D₁.modes = D.modes := by
        change D.modes \ (D.subModes W \ D.subBoundary W) = D.modes; rw [hSB, Finset.sdiff_self, Finset.sdiff_empty]
      let vs' : Fin t → Nat := fun j => vs j.succ
      have hVs' : ∀ j : Fin t, vs' j ∈ D₁.verts ∧ vs' j ≠ D.freshVert := fun j => by
        have hne0 : vs' j ≠ v₀ := (hVs j.succ).2
        have hnei : vs' j ≠ vs i0 := fun h => by
          have := hInj h; have := congrArg Fin.val this; dsimp [i0] at this; omega
        have hInD₁ : vs' j ∈ D₁.verts := Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨(hVs j.succ).1, fun h => by
          rcases Finset.mem_insert.mp h with h1 | h2
          · exact hne0 h1
          · exact hnei (Finset.mem_singleton.mp h2)⟩)
        exact ⟨hInD₁, ne_of_lt (D.lt_freshVert (hVs j.succ).1)⟩
      have hIncUnch : ∀ z ∈ D.verts \ W, D₁.inc z = D.inc z := fun z hz => by
        have hne : z ≠ D.freshVert := ne_of_lt (D.lt_freshVert (Finset.mem_sdiff.mp hz).1)
        change (if z = D.freshVert then _ else if z ∈ D.verts \ W then D.inc z else ∅) = D.inc z
        simp only [hne, hz, ↓reduceIte]
      have hIncVs' : ∀ j : Fin t, D₁.inc (vs' j) = D.inc (vs' j) := fun j =>
        hIncUnch (vs' j) (Finset.mem_sdiff.mpr ⟨(hVs j.succ).1, fun h => by
          rcases Finset.mem_insert.mp h with h1 | h2
          · exact (hVs j.succ).2 h1
          · have := congrArg Fin.val (hInj (Finset.mem_singleton.mp h2)); dsimp [i0] at this; omega⟩)
      have hIncFresh : D₁.inc D.freshVert = D.inc v₀ ∪ D.inc (vs i0) := by
        change (if D.freshVert = D.freshVert then D.subBoundary W else _) = _; simp only [↓reduceIte, hSB, hSM]
      have hOutLift : ∀ e, (e ∈ D.boundary ∨ ∃ z ∈ D.verts, z ≠ v₀ ∧ (∀ j, z ≠ vs j) ∧ e ∈ D.inc z) →
          e ∈ D₁.boundary ∨ ∃ z ∈ D₁.verts, z ≠ D.freshVert ∧ (∀ j, z ≠ vs' j) ∧ e ∈ D₁.inc z := by
        intro e h; rcases h with hDB | ⟨z, hzV, hz0, hzVs, hze⟩
        · exact Or.inl hDB
        · have hzDW : z ∈ D.verts \ W := Finset.mem_sdiff.mpr ⟨hzV, fun hW => by
            rcases Finset.mem_insert.mp hW with rfl | hW'
            · exact hz0 rfl
            · exact hzVs i0 (Finset.mem_singleton.mp hW')⟩
          exact Or.inr ⟨z, Finset.mem_insert_of_mem hzDW, ne_of_lt (D.lt_freshVert hzV),
            fun j => hzVs j.succ, (hIncUnch z hzDW).symm ▸ hze⟩
      obtain ⟨D', v', wrap', hCost', hv'V, hv'N, hV', hIncO', hIncV', hM', hB'⟩ :=
        ih D₁ D.freshVert vs' cap (Finset.mem_insert_self _ _)
          (fun a b h => Fin.succ_injective _ (hInj h)) hVs'
          (fun j e he => hOutLift e (hAliveVs j.succ e (hIncVs' j ▸ he)))
          (fun e he => by
            rw [hIncFresh] at he
            exact hOutLift e ((Finset.mem_union.mp he).elim (hAlive0 e) (hAliveVs i0 e)))
          (fun j => by
            have hEqSet : D₁.inc D.freshVert ∪
                  (Finset.univ.filter fun r : Fin t => r.1 ≤ j.1).biUnion (fun r => D₁.inc (vs' r)) =
                D.inc v₀ ∪
                  (Finset.univ.filter fun r : Fin (t + 1) => r.1 ≤ j.succ.1).biUnion
                    (fun r => D.inc (vs r)) := by
              rw [hIncFresh]
              ext e; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
                Finset.mem_univ, true_and, hIncVs']
              constructor
              · rintro ((h0 | h1) | ⟨r, hr, hre⟩)
                · exact Or.inl h0
                · exact Or.inr ⟨i0, by dsimp [i0]; omega, h1⟩
                · exact Or.inr ⟨r.succ, by simp [Fin.val_succ]; omega, hre⟩
              · rintro (h0 | ⟨r, hr, hre⟩)
                · exact Or.inl (Or.inl h0)
                · refine Fin.cases ?_ (fun r' => ?_) r hr hre
                  · intro _ hre'; exact Or.inl (Or.inr hre')
                  · intro hr' hre'; exact Or.inr ⟨r', by simp [Fin.val_succ] at hr'; omega, hre'⟩
            rw [hEqSet]; exact hCap j.succ)
      have hRestEq : D₁.verts \ insert D.freshVert (Finset.univ.image vs') =
          D.verts \ insert v₀ (Finset.univ.image vs) := by
        ext x; simp only [D₁, HyperTensorNet.contractSubset, Finset.mem_sdiff, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and, W]
        constructor
        · rintro ⟨(rfl | ⟨hxV, hxNW⟩), hN⟩
          · exact False.elim (hN (Or.inl rfl))
          · refine ⟨hxV, ?_⟩
            rintro (rfl | ⟨j, rfl⟩)
            · exact hxNW (Or.inl rfl)
            · exact Fin.cases (fun h1 _ => h1 (Or.inr rfl)) (fun j' _ h2 => h2 (Or.inr ⟨j', rfl⟩)) j hxNW hN
        · rintro ⟨hxV, hN⟩
          have hneF : x ≠ D.freshVert := ne_of_lt (D.lt_freshVert hxV)
          refine ⟨Or.inr ⟨hxV, fun h => h.elim (fun h0 => hN (Or.inl h0)) (fun h1 => hN (Or.inr ⟨i0, h1.symm⟩))⟩, ?_⟩
          rintro (rfl | ⟨j, rfl⟩)
          · exact hneF rfl
          · exact hN (Or.inr ⟨j.succ, rfl⟩)
      refine ⟨D', v', fun r => .step W hSubW (Or.inl (le_of_eq hCardW.symm)) (wrap' r), fun r => ?_,
        hv'V, hRestEq ▸ hv'N, hRestEq ▸ hV',
        fun u hu => (hIncO' u (hRestEq.symm ▸ hu)).trans (hIncUnch u (by
          obtain ⟨huV, huN⟩ := Finset.mem_sdiff.mp hu
          exact Finset.mem_sdiff.mpr ⟨huV, fun h => by
            rcases Finset.mem_insert.mp h with rfl | h'
            · exact huN (Finset.mem_insert_self _ _)
            · exact huN (Finset.mem_insert_of_mem (Finset.mem_image.mpr
                ⟨i0, Finset.mem_univ _, (Finset.mem_singleton.mp h').symm⟩))⟩)),
        ?_, hM'.trans hM₁, hB'⟩
      · dsimp only [NetExec.cost]
        exact max_le (le_trans hStepLe (le_max_left _ _)) (hCost' r)
      · rw [hIncV', hIncFresh]
        ext e; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, hIncVs']
        constructor
        · rintro ((h0 | h1) | ⟨j, hj⟩)
          · exact Or.inl h0
          · exact Or.inr ⟨i0, h1⟩
          · exact Or.inr ⟨j.succ, hj⟩
        · rintro (h0 | ⟨j, hj⟩)
          · exact Or.inl (Or.inl h0)
          · refine Fin.cases ?_ (fun j' => ?_) j hj
            · intro hj'; exact Or.inl (Or.inr hj')
            · intro hj'; exact Or.inr ⟨j', hj'⟩

/-- Base `ℓ = 1` case of the bundled Kruskal operator:
`mapCost ≤ max (q * q ^ k) (q ^ (k + m))`. -/
theorem bundledKruskalMap_one_cost_le {R : Type} [CommRing R] {q k m : Nat}
    (hq1 : 1 ≤ q) :
    (bundledKruskalMap R 1 q hq1 k m).mapCost ≤ max (q * q ^ k) (q ^ (k + m)) := by
  let A := bundledKruskalMap R 1 q hq1 k m
  let J := constModeTyping (BundledKruskalMode 1 k m) q hq1
  let s0 : Fin 1 := ⟨0, by decide⟩
  let auxLen : Nat → Nat := fun _ => 1
  let hAux : ∀ n, 1 ≤ auxLen n := fun _ => le_rfl
  let J_ext := J.extendNat auxLen hAux
  let M_all := embedModes A.allModes
  -- Core: 1 vertex `0` when `k + m = 0`, else `k` degree-2 `I_q` vertices + `m` degree-1 ones.
  by_cases hkm : k + m = 0
  · have hk0 : k = 0 := by omega
    have hm0 : m = 0 := by omega
    subst hk0; subst hm0
    let R0 := A.canonicalRealization
    have hCard2 : 2 ≤ R0.net.verts.card := by
      change 2 ≤ (R0.netWith _).verts.card; rw [R0.netWith_verts_card]
      change 2 ≤ ({0} : Finset Nat).card + 1; simp
    obtain ⟨hc1, hl1⟩ := R0.net.contractSubset_all_single_loopless
    let E0 : NetExec R0.net := .step R0.net.verts (Finset.Subset.refl _) (Or.inl hCard2) (.done hc1 hl1)
    have hAllE : A.allModes = ∅ := by
      ext x; simp only [SocketedMultilinearMap.allModes, SocketedMultilinearMap.inModes, A, bundledKruskalMap,
        Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.notMem_empty, iff_false]
      cases x with
      | rowIn _ c => exact Fin.elim0 c
      | colIn _ c => exact Fin.elim0 c
      | out _ c => exact Fin.elim0 c
    have hMEmp : R0.net.modes = ∅ := by change embedModes A.allModes = ∅; rw [hAllE]; simp [embedModes]
    have hSubE : R0.net.subModes R0.net.verts = ∅ :=
      Finset.subset_empty.mp fun e he => hMEmp ▸ ((R0.net.mem_subModes _ _).mp he).1
    refine le_trans (A.mapCost_le_of_realization R0)
      (le_trans (R0.net.netCost_le_of_exec (R0.netWith_verts_nonempty _) E0) ?_)
    change max (R0.net.stepCost R0.net.verts) 0 ≤ _
    simp only [HyperTensorNet.stepCost, hSubE, ModeTyping.modeVol, Finset.prod_empty, max_eq_left (Nat.zero_le _)]
    exact le_trans (by simp : 1 ≤ q ^ (0 + 0)) (le_max_right _ _)
  · let coreInc : Nat → Finset (BundledKruskalMode 1 k m ⊕ Nat) := fun u =>
      if h1 : u < k then {Sum.inl (BundledKruskalMode.rowIn s0 ⟨u, h1⟩), Sum.inl (BundledKruskalMode.out s0 ⟨u, h1⟩)}
      else if h2 : u < k + m then {Sum.inl (BundledKruskalMode.colIn s0 ⟨u - k, by omega⟩)}
      else ∅
    let core : HyperTensorNet R J_ext :=
      { verts := Finset.range (k + m)
        modes := M_all
        boundary := M_all
        inc := coreInc
        boundary_sub := Finset.Subset.refl _
        inc_sub u hu := by
          have hu' := Finset.mem_range.mp hu
          by_cases h1 : u < k
          · dsimp only [coreInc]; simp only [h1, ↓reduceDIte]
            intro e he; rcases Finset.mem_insert.mp he with rfl | he'
            · exact (mem_embedModes A.allModes _).mpr (Finset.mem_union_left _
                (Finset.mem_biUnion.mpr ⟨s0, Finset.mem_univ _, Finset.mem_union_left _
                  (Finset.mem_image_of_mem (BundledKruskalMode.rowIn s0) (Finset.mem_univ _))⟩))
            · rw [Finset.mem_singleton.mp he']
              exact (mem_embedModes A.allModes _).mpr (Finset.mem_union_right _
                (Finset.mem_biUnion.mpr ⟨s0, Finset.mem_univ _,
                  Finset.mem_image_of_mem (BundledKruskalMode.out s0) (Finset.mem_univ _)⟩))
          · dsimp only [coreInc]; simp only [h1, hu', ↓reduceDIte]
            intro e he; rw [Finset.mem_singleton.mp he]
            exact (mem_embedModes A.allModes _).mpr (Finset.mem_union_left _
              (Finset.mem_biUnion.mpr ⟨s0, Finset.mem_univ _, Finset.mem_union_right _
                (Finset.mem_image_of_mem (BundledKruskalMode.colIn s0) (Finset.mem_univ _))⟩))
        inc_outside u hu := by
          have hge : ¬(u < k + m) := fun h => hu (Finset.mem_range.mpr h)
          have hge1 : ¬(u < k) := fun h => hge (by omega)
          dsimp only [coreInc]; simp only [hge1, hge, ↓reduceDIte]
        nondegenerate e he := by
          obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp he
          cases x with
          | rowIn s c =>
              have hs : s = s0 := Fin.ext (by omega); subst hs
              refine ⟨c.1, Finset.mem_range.mpr (by omega), ?_⟩; dsimp only [coreInc]; simp [c.2]
          | out s c =>
              have hs : s = s0 := Fin.ext (by omega); subst hs
              refine ⟨c.1, Finset.mem_range.mpr (by omega), ?_⟩; dsimp only [coreInc]; simp [c.2]
          | colIn s c =>
              have hs : s = s0 := Fin.ext (by omega); subst hs
              refine ⟨k + c.1, Finset.mem_range.mpr (by omega), ?_⟩
              have h1 : ¬(k + c.1 < k) := by omega
              have h2 : k + c.1 < k + m := by omega
              dsimp only [coreInc]; simp only [h1, h2, ↓reduceDIte, Finset.mem_singleton]
              have hFin : (⟨k + c.1 - k, by omega⟩ : Fin m) = c := Fin.ext (by simp)
              rw [hFin]; rfl
        tensor u p :=
          if h1 : u < k then
            if (p ⟨Sum.inl (BundledKruskalMode.rowIn s0 ⟨u, h1⟩), by dsimp only [coreInc]; simp [h1]⟩).1 =
               (p ⟨Sum.inl (BundledKruskalMode.out s0 ⟨u, h1⟩), by dsimp only [coreInc]; simp [h1]⟩).1 then 1 else 0
          else if h2 : u < k + m then 1 else 0 }
    let R1 : A.Realization :=
      { auxLen := auxLen, auxLen_pos := hAux, core := core
        core_nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
        core_boundary := rfl
        core_eval := fun j => by
          unfold HyperTensorNet.evalTensor
          have hEmp : core.modes \ core.boundary = ∅ := Finset.sdiff_self _
          let j₀ : ModePos J_ext (core.modes \ core.boundary) := (equivPosOfEq hEmp).symm (emptyModePos _)
          rw [Finset.sum_eq_single j₀]
          · change (∏ u ∈ Finset.range (k + m), _) = A.coeff j
            rw [Finset.prod_range_add]
            have hProdM : ∀ x ∈ Finset.range m, ∀ p, core.tensor (k + x) p = 1 :=
              fun x hx p => by
                have hx' := Finset.mem_range.mp hx
                dsimp only [core]; simp only [show ¬(k + x < k) by omega, show k + x < k + m by omega, ↓reduceDIte]
            rw [Finset.prod_eq_one (fun x hx => hProdM x hx _), mul_one]
            have hEach : ∀ u ∈ Finset.range k,
                core.tensor u (gluePos (core.inc_sub_boundary_union_sdiff u)
                  ((equivPosOfEq rfl).symm ((embedModePos J auxLen hAux).symm j)) j₀) =
                if (∀ hu : u < k, (j ⟨.rowIn s0 ⟨u, hu⟩, Finset.mem_union_left _
                    (Finset.mem_biUnion.mpr ⟨s0, Finset.mem_univ _, Finset.mem_union_left _
                      (Finset.mem_image_of_mem (BundledKruskalMode.rowIn s0) (Finset.mem_univ _))⟩)⟩).1 =
                   (j ⟨.out s0 ⟨u, hu⟩, Finset.mem_union_right _
                    (Finset.mem_biUnion.mpr ⟨s0, Finset.mem_univ _,
                      Finset.mem_image_of_mem (BundledKruskalMode.out s0) (Finset.mem_univ _)⟩)⟩).1)
                then 1 else 0 := fun u hu => by
              have hu' := Finset.mem_range.mp hu
              dsimp only [core]; simp only [hu', ↓reduceDIte, gluePos]
              have hr : (Sum.inl (BundledKruskalMode.rowIn s0 ⟨u, hu'⟩) : BundledKruskalMode 1 k m ⊕ Nat) ∈ M_all :=
                (mem_embedModes A.allModes _).mpr (Finset.mem_union_left _
                  (Finset.mem_biUnion.mpr ⟨s0, Finset.mem_univ _, Finset.mem_union_left _
                    (Finset.mem_image_of_mem (BundledKruskalMode.rowIn s0) (Finset.mem_univ _))⟩))
              have ho : (Sum.inl (BundledKruskalMode.out s0 ⟨u, hu'⟩) : BundledKruskalMode 1 k m ⊕ Nat) ∈ M_all :=
                (mem_embedModes A.allModes _).mpr (Finset.mem_union_right _
                  (Finset.mem_biUnion.mpr ⟨s0, Finset.mem_univ _,
                    Finset.mem_image_of_mem (BundledKruskalMode.out s0) (Finset.mem_univ _)⟩))
              simp only [hr, ho, ↓reduceDIte, equivPosOfEq, Equiv.coe_fn_symm_mk, resPos, embedModePos_symm_inl]
              exact if_congr ⟨fun h _ => h, fun h => h trivial⟩ rfl rfl
            rw [Finset.prod_congr rfl hEach]
            rw [prod_ite_one_zero]
            dsimp only [A, bundledKruskalMap]
            refine if_congr ⟨fun h => ⟨fun s c => ?_, fun s₁ s₂ c => ?_⟩,
              fun h u hu _ => h.1 s0 ⟨u, Finset.mem_range.mp hu⟩⟩ rfl rfl
            · have hs : s = s0 := Fin.ext (by omega); subst hs; exact h c.1 (Finset.mem_range.mpr c.2) c.2
            · have h1 : s₁ = s₂ := Fin.ext (by omega); subst h1; rfl
          · intro j' _ hne; exact absurd ((equivPosOfEq hEmp).injective (by
              rw [Equiv.apply_symm_apply]; exact modePos_empty_eq _ _)) hne
          · intro h; exact absurd (Finset.mem_univ _) h }
    -- Execute `R1.net`: first contract the `m` degree-1 `colIn` vertices (`k..k+m-1`) into `sockVert s0`
    -- (cost `≤ q^(k+m)`), then contract the `k` degree-2 `I_q` vertices (`0..k-1`) via `contractIdBatch`
    -- (cost `≤ q * q^k`)!
    have hSockV : R1.sockVert s0 ∈ R1.net.verts :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ s0))
    have hSockInc : R1.net.inc (R1.sockVert s0) = embedModes (A.inSockets s0) := by
      have hNC : R1.sockVert s0 ∉ R1.core.verts :=
        Finset.disjoint_right.mp R1.disjoint_core_sockVertSet (Finset.mem_image_of_mem _ (Finset.mem_univ s0))
      have hs : R1.core.freshVert ≤ R1.sockVert s0 ∧ R1.sockVert s0 - R1.core.freshVert < 1 := by
        dsimp only [SocketedMultilinearMap.Realization.sockVert]; exact ⟨by omega, by omega⟩
      have hIdx : (⟨R1.sockVert s0 - R1.core.freshVert, hs.2⟩ : Fin 1) = s0 := Fin.ext (by omega)
      dsimp only [SocketedMultilinearMap.Realization.net, SocketedMultilinearMap.Realization.netWith,
        SocketedMultilinearMap.attachInputs]
      simp only [hNC, hs, and_self, ↓reduceIte, ↓reduceDIte, hIdx]
    have hCoreInc : ∀ u ∈ Finset.range (k + m), R1.net.inc u = core.inc u := fun u hu => by
      dsimp only [R1, SocketedMultilinearMap.Realization.net, SocketedMultilinearMap.Realization.netWith,
        SocketedMultilinearMap.attachInputs]
      have huC : u ∈ core.verts := hu; simp only [huC, ↓reduceIte]
    -- Helper: inductively contract `m` degree-1 vertices `{k+0, ..., k+m-1}` into `v_cur`!
    have hDropCol : ∀ (r : Nat) (hr : r ≤ m) (D : HyperTensorNet R J_ext) (v_cur : Nat),
        v_cur ∈ D.verts →
        (∀ x : Fin r, k + x.1 ∈ D.verts ∧ k + x.1 ≠ v_cur ∧ D.inc (k + x.1) = {Sum.inl (.colIn s0 ⟨x.1, by omega⟩)}) →
        (∀ x : Fin k, x.1 ∈ D.verts ∧ x.1 ≠ v_cur ∧ D.inc x.1 = {Sum.inl (.rowIn s0 x), Sum.inl (.out s0 x)}) →
        D.verts = insert v_cur ((Finset.range k) ∪ (Finset.range r).image (fun x => k + x)) →
        D.inc v_cur = (Finset.univ.image fun c : Fin k => (Sum.inl (.rowIn s0 c) : BundledKruskalMode 1 k m ⊕ Nat)) ∪
          (Finset.range r).attach.image
            (fun x => Sum.inl (.colIn s0 ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩)) →
        D.boundary = embedModes A.outSocket →
        D.modes = D.boundary ∪ (Finset.univ.image fun c : Fin k => Sum.inl (.rowIn s0 c)) ∪
          (Finset.range r).attach.image
            (fun x => Sum.inl (.colIn s0 ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩)) →
        ∃ E : NetExec D, E.cost ≤ max (q * q ^ k) (q ^ (k + m)) := by
      intro r
      induction r with
      | zero =>
          intro _ D v_cur hvC _ hK hV hIncV hB hM
          -- Now `D` has ONLY `v_cur` (with `rowIn` modes) + `k` `I_q` vertices `0..k-1`!
          have hIncV' : D.inc v_cur =
              Finset.univ.image (fun c : Fin k =>
                (Sum.inl (.rowIn s0 c) : BundledKruskalMode 1 k m ⊕ Nat)) := by
            simpa using hIncV
          have hVolV : J_ext.modeVol (D.inc v_cur) = q ^ k := by
            rw [hIncV']; unfold ModeTyping.modeVol
            rw [Finset.prod_image (fun _ _ _ _ h => by cases h; rfl)]
            simp [J_ext, J, constModeTyping, ModeTyping.extendNat]
          obtain ⟨D', v', wrap, hCostW, _, _, _, hV', _, hIncV'', hM', hB'⟩ :=
            contractIdBatch q k D v_cur (fun c : Fin k => c.1)
              (fun c : Fin k => Sum.inl (.rowIn s0 c)) (fun c : Fin k => Sum.inl (.out s0 c))
              hvC (fun _ _ h => Fin.ext h) (fun c => ⟨(hK c).1, (hK c).2.1⟩)
              (fun _ _ h => by cases h; rfl) (fun _ _ h => by cases h; rfl)
              (fun _ => ⟨rfl, rfl⟩)
              (fun c => hIncV' ▸ Finset.mem_image_of_mem _ (Finset.mem_univ c))
              (fun c h => by rw [hIncV'] at h; obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp h; cases hEq)
              (fun _ _ h => by cases h)
              (fun c h => by
                rw [hB] at h; obtain ⟨x, hx, hEq⟩ := Finset.mem_map.mp h
                obtain ⟨_, _, hx'⟩ := Finset.mem_biUnion.mp hx; obtain ⟨_, _, hEq2⟩ := Finset.mem_image.mp hx'
                rw [← hEq2] at hEq; cases hEq)
              (fun c => (hK c).2.2)
              (fun c z hz hzV hzC hzi => by
                rw [hV] at hz; rcases Finset.mem_insert.mp hz with rfl | hz'
                · exact hzV rfl
                · simp only [Finset.range_zero, Finset.image_empty, Finset.union_empty, Finset.mem_range] at hz'
                  rw [(hK ⟨z, hz'⟩).2.2] at hzi; simp only [Finset.mem_insert, Finset.mem_singleton] at hzi
                  rcases hzi with h | h
                  · cases h; exact hzC rfl
                  · cases h)
              (fun c => Or.inl (hB.symm ▸ (mem_embedModes A.outSocket _).mpr
                (Finset.mem_biUnion.mpr ⟨s0, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ c)⟩)))
              (fun e he hNe => by
                rw [hIncV'] at he; obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp he; exact False.elim (hNe c rfl))
          have hDiffE : D.verts \ insert v_cur (Finset.univ.image fun c : Fin k => c.1) = ∅ := by
            ext z; simp only [hV, Finset.range_zero, Finset.image_empty, Finset.union_empty,
              Finset.mem_sdiff, Finset.mem_insert, Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and,
              Finset.notMem_empty, iff_false]
            rintro ⟨rfl | hz, hN⟩
            · exact hN (Or.inl rfl)
            · exact hN (Or.inr ⟨⟨z, hz⟩, rfl⟩)
          have hCard1 : D'.verts.card = 1 := by rw [hV', hDiffE]; simp
          have hLoop' : D'.IsLoopless := by
            intro e ⟨heM, heNB, _⟩
            rw [hM', hM] at heM
            obtain ⟨he1, he2⟩ := Finset.mem_sdiff.mp heM
            simp only [Finset.range_zero, Finset.attach_empty, Finset.image_empty, Finset.union_empty,
              Finset.mem_union] at he1
            rcases he1 with hB0 | hR0
            · exact heNB (hB'.symm ▸ hB0)
            · exact he2 hR0
          refine ⟨wrap (.done hCard1 hLoop'), le_trans (hCostW (.done hCard1 hLoop')) ?_⟩
          simp only [NetExec.cost, max_eq_left (Nat.zero_le _), hVolV]
          split_ifs
          · exact Nat.zero_le _
          · exact le_max_left _ _
      | succ r ih =>
          intro hr D v_cur hvC hR hK hV hIncV hB hM
          let xr : Fin (r + 1) := ⟨r, Nat.lt_succ_self r⟩
          let W : Finset Nat := {v_cur, k + r}
          have hSubW : W ⊆ D.verts := by
            intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact hvC
            · exact (Finset.mem_singleton.mp hz') ▸ (hR xr).1
          have hCardW : W.card = 2 := Finset.card_pair (hR xr).2.1.symm
          have hSM : D.subModes W = D.inc v_cur := by
            ext e; simp only [HyperTensorNet.mem_subModes]
            constructor
            · rintro ⟨_, z, hz, hzi⟩
              rcases Finset.mem_insert.mp (Finset.mem_inter.mp hz).1 with rfl | hzs
              · exact hzi
              · rw [Finset.mem_singleton.mp hzs, (hR xr).2.2] at hzi
                rw [Finset.mem_singleton.mp hzi, hIncV]
                exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨r, Finset.mem_range.mpr (Nat.lt_succ_self r)⟩,
                  Finset.mem_attach _ _, rfl⟩)
            · intro h; exact ⟨D.inc_sub v_cur hvC h, v_cur, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hvC⟩, h⟩
          have hSB : D.subBoundary W =
              (Finset.univ.image fun c : Fin k => (Sum.inl (.rowIn s0 c) : BundledKruskalMode 1 k m ⊕ Nat)) ∪
              (Finset.range r).attach.image
                (fun x => Sum.inl (.colIn s0 ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩)) := by
            ext e; simp only [HyperTensorNet.mem_subBoundary, hSM, hIncV, Finset.mem_union]
            constructor
            · rintro ⟨hR0 | hC0, hOut⟩
              · exact Or.inl hR0
              · obtain ⟨⟨x, hx⟩, _, rfl⟩ := Finset.mem_image.mp hC0
                have hxLt : x < r + 1 := Finset.mem_range.mp hx
                by_cases hxr : x < r
                · exact Or.inr (Finset.mem_image.mpr ⟨⟨x, Finset.mem_range.mpr hxr⟩, Finset.mem_attach _ _, rfl⟩)
                · exfalso; have hxEq : x = r := by omega
                  rcases hOut with hDB | ⟨z, hzDiff, hzi⟩
                  · rw [hB] at hDB; obtain ⟨y, hy, hEq⟩ := Finset.mem_map.mp hDB
                    obtain ⟨_, _, hy'⟩ := Finset.mem_biUnion.mp hy; obtain ⟨_, _, hEq2⟩ := Finset.mem_image.mp hy'
                    rw [← hEq2] at hEq; cases hEq
                  · obtain ⟨hzV, hzNW⟩ := Finset.mem_sdiff.mp hzDiff
                    rw [hV] at hzV; rcases Finset.mem_insert.mp hzV with rfl | hzRest
                    · exact hzNW (Finset.mem_insert_self _ _)
                    · rcases Finset.mem_union.mp hzRest with hzK | hzR
                      · rw [(hK ⟨z, Finset.mem_range.mp hzK⟩).2.2] at hzi
                        simp only [Finset.mem_insert, Finset.mem_singleton] at hzi
                        rcases hzi with h | h <;> cases h
                      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hzR
                        have hyLt := Finset.mem_range.mp hy
                        rw [(hR ⟨y, hyLt⟩).2.2, Finset.mem_singleton] at hzi
                        cases hzi; exact hzNW (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (by omega)))
            · rintro (hR0 | hC0)
              · refine ⟨Or.inl hR0, Or.inr ?_⟩
                obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hR0
                refine ⟨c.1, Finset.mem_sdiff.mpr ⟨(hK c).1, fun h => ?_⟩, by rw [(hK c).2.2]; simp⟩
                rcases Finset.mem_insert.mp h with h1 | h2
                · exact (hK c).2.1 h1
                · have := Finset.mem_singleton.mp h2; have := c.2; omega
              · obtain ⟨⟨x, hx⟩, _, rfl⟩ := Finset.mem_image.mp hC0
                have hxLt : x < r := Finset.mem_range.mp hx
                refine ⟨Or.inr (Finset.mem_image.mpr
                  ⟨⟨x, Finset.mem_range.mpr (by omega)⟩, Finset.mem_attach _ _, rfl⟩),
                  Or.inr ?_⟩
                refine ⟨k + x, Finset.mem_sdiff.mpr ⟨(hR ⟨x, by omega⟩).1, fun h => ?_⟩,
                  by rw [(hR ⟨x, by omega⟩).2.2]; simp⟩
                rcases Finset.mem_insert.mp h with h1 | h2
                · exact (hR ⟨x, by omega⟩).2.1 h1
                · have := Finset.mem_singleton.mp h2; omega
          have hStepLe : D.stepCost W ≤ q ^ (k + m) := by
            dsimp only [HyperTensorNet.stepCost]; rw [hSM]
            have hCard : (D.inc v_cur).card ≤ k + (r + 1) := by
              rw [hIncV]
              refine le_trans (Finset.card_union_le _ _) (Nat.add_le_add ?_ ?_)
              · exact le_trans Finset.card_image_le (by simp)
              · exact le_trans Finset.card_image_le (by simp)
            have hVol : J_ext.modeVol (D.inc v_cur) = q ^ (D.inc v_cur).card := by
              unfold ModeTyping.modeVol
              have hLenQ : ∀ e ∈ D.inc v_cur, J_ext.len e = q := fun e he => by
                rw [hIncV] at he; rcases Finset.mem_union.mp he with h1 | h2
                · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1; rfl
                · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h2; rfl
              rw [Finset.prod_congr rfl hLenQ, Finset.prod_const]
            rw [hVol]; exact Nat.pow_le_pow_right hq1 (by omega)
          let D₁ := D.contractSubset W
          have hIncU : ∀ z ∈ D.verts \ W, D₁.inc z = D.inc z := fun z hz => by
            have hne : z ≠ D.freshVert := ne_of_lt (D.lt_freshVert (Finset.mem_sdiff.mp hz).1)
            change (if z = D.freshVert then _ else if z ∈ D.verts \ W then D.inc z else ∅) = D.inc z
            simp only [hne, hz, ↓reduceIte]
          obtain ⟨E₁, hCost₁⟩ := ih (by omega) D₁ D.freshVert (Finset.mem_insert_self _ _)
            (fun x => by
              have hxDW : k + x.1 ∈ D.verts \ W := Finset.mem_sdiff.mpr ⟨(hR ⟨x.1, by omega⟩).1, fun h => by
                rcases Finset.mem_insert.mp h with h1 | h2
                · exact (hR ⟨x.1, by omega⟩).2.1 h1
                · have := Finset.mem_singleton.mp h2; have := x.2; omega⟩
              exact ⟨Finset.mem_insert_of_mem hxDW, ne_of_lt (D.lt_freshVert (Finset.mem_sdiff.mp hxDW).1),
                (hIncU _ hxDW).trans (hR ⟨x.1, by omega⟩).2.2⟩)
            (fun x => by
              have hxDW : x.1 ∈ D.verts \ W := Finset.mem_sdiff.mpr ⟨(hK x).1, fun h => by
                rcases Finset.mem_insert.mp h with h1 | h2
                · exact (hK x).2.1 h1
                · have := Finset.mem_singleton.mp h2; have := x.2; omega⟩
              exact ⟨Finset.mem_insert_of_mem hxDW, ne_of_lt (D.lt_freshVert (Finset.mem_sdiff.mp hxDW).1),
                (hIncU _ hxDW).trans (hK x).2.2⟩)
            (by
              ext z; change z ∈ insert D.freshVert (D.verts \ W) ↔ _
              simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_sdiff, hV, Finset.mem_union,
                Finset.mem_range, Finset.mem_image, W]
              constructor
              · rintro (rfl | ⟨(rfl | (hzK | ⟨y, hy, rfl⟩)), hzNW⟩)
                · exact Or.inl rfl
                · exact False.elim (hzNW (Or.inl rfl))
                · exact Or.inr (Or.inl hzK)
                · exact Or.inr (Or.inr ⟨y, by by_contra hge; exact hzNW (Or.inr (by omega)), rfl⟩)
              · rintro (rfl | (hzK | ⟨y, hy, rfl⟩))
                · exact Or.inl rfl
                · exact Or.inr ⟨Or.inr (Or.inl hzK),
                    fun h => h.elim (fun h1 => (hK ⟨z, hzK⟩).2.1 h1) (fun h2 => by omega)⟩
                · exact Or.inr ⟨Or.inr (Or.inr ⟨y, by omega, rfl⟩),
                    fun h => h.elim (fun h1 => (hR ⟨y, by omega⟩).2.1 h1) (fun h2 => by omega)⟩)
            (by change (if D.freshVert = D.freshVert then D.subBoundary W else _) = _; simp only [↓reduceIte, hSB])
            hB
            (by
              change D.modes \ (D.subModes W \ D.subBoundary W) = _
              rw [hM, hSM, hIncV, hSB]
              ext e; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
                Finset.mem_attach]
              constructor
              · rintro ⟨((hB0 | hR0) | ⟨⟨x, hx⟩, rfl⟩), hN⟩
                · exact Or.inl (Or.inl hB0)
                · exact Or.inl (Or.inr hR0)
                · have hxLt := Finset.mem_range.mp hx
                  by_cases hxr : x < r
                  · exact Or.inr ⟨⟨x, Finset.mem_range.mpr hxr⟩, rfl⟩
                  · exfalso; apply hN
                    refine ⟨Or.inr ⟨⟨x, hx⟩, rfl⟩, fun h => ?_⟩
                    rcases h with ⟨_, hEq⟩ | ⟨⟨y, hy⟩, hEq⟩
                    · cases hEq
                    · cases hEq; have := Finset.mem_range.mp hy; omega
              · rintro ((hB0 | hR0) | ⟨⟨x, hx⟩, rfl⟩)
                · refine ⟨Or.inl (Or.inl hB0), fun ⟨h1, _⟩ => ?_⟩
                  change e ∈ D.boundary at hB0
                  rw [hB] at hB0; obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hB0
                  obtain ⟨_, _, hy'⟩ := Finset.mem_biUnion.mp hy; obtain ⟨_, _, hEq2⟩ := Finset.mem_image.mp hy'
                  rcases h1 with ⟨_, hEq⟩ | ⟨_, hEq⟩ <;> (rw [← hEq2] at hEq; cases hEq)
                · exact ⟨Or.inl (Or.inr hR0), fun ⟨_, h2⟩ => h2 (Or.inl hR0)⟩
                · have hxLt := Finset.mem_range.mp hx
                  have hx1 : x ∈ Finset.range (r + 1) := Finset.mem_range.mpr (by omega)
                  refine ⟨Or.inr ⟨⟨x, hx1⟩, rfl⟩, ?_⟩
                  rintro ⟨_, h2⟩
                  exact h2 (Or.inr ⟨⟨x, hx⟩, rfl⟩))
          refine ⟨.step W hSubW (Or.inl (le_of_eq hCardW.symm)) E₁, ?_⟩
          dsimp only [NetExec.cost]; exact max_le (le_trans hStepLe (le_max_right _ _)) hCost₁
    obtain ⟨E, hCostE⟩ := hDropCol m le_rfl R1.net (R1.sockVert s0) hSockV
      (fun x => by
        have hxMem : k + x.1 ∈ Finset.range (k + m) := Finset.mem_range.mpr (by omega)
        refine ⟨Finset.mem_union_left _ hxMem,
          fun h => Finset.disjoint_left.mp R1.disjoint_core_sockVertSet hxMem
            (h ▸ Finset.mem_image_of_mem R1.sockVert (Finset.mem_univ s0)), ?_⟩
        rw [hCoreInc _ hxMem]; dsimp only [core, coreInc]
        simp only [show ¬(k + x.1 < k) by omega, show k + x.1 < k + m by omega, ↓reduceDIte]
        have hFin : (⟨k + x.1 - k, by omega⟩ : Fin m) = x := Fin.ext (by simp)
        rw [hFin])
      (fun x => by
        have hxMem : x.1 ∈ Finset.range (k + m) := Finset.mem_range.mpr (by omega)
        refine ⟨Finset.mem_union_left _ hxMem,
          fun h => Finset.disjoint_left.mp R1.disjoint_core_sockVertSet hxMem
            (h ▸ Finset.mem_image_of_mem R1.sockVert (Finset.mem_univ s0)), ?_⟩
        rw [hCoreInc _ hxMem]; dsimp only [core, coreInc]; simp [x.2])
      (by
        ext z
        change z ∈ Finset.range (k + m) ∪ R1.sockVertSet ↔ _
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_range, Finset.mem_image,
          SocketedMultilinearMap.Realization.sockVertSet, Finset.mem_univ, true_and]
        constructor
        · rintro (hz | ⟨s, rfl⟩)
          · by_cases hzk : z < k
            · exact Or.inr (Or.inl hzk)
            · exact Or.inr (Or.inr ⟨z - k, by omega, by omega⟩)
          · have hs : s = s0 := Fin.ext (by omega); exact Or.inl (hs ▸ rfl)
        · rintro (rfl | (hz | ⟨y, hy, rfl⟩))
          · exact Or.inr ⟨s0, rfl⟩
          · exact Or.inl (by omega)
          · exact Or.inl (by omega))
      (by
        rw [hSockInc]; ext e
        simp only [embedModes, A, bundledKruskalMap, Finset.mem_map, Finset.mem_union, Finset.mem_image,
          Finset.mem_univ, true_and, Finset.mem_attach, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨x, (⟨c, rfl⟩ | ⟨c, rfl⟩), rfl⟩
          · exact Or.inl ⟨c, rfl⟩
          · exact Or.inr ⟨⟨c.1, Finset.mem_range.mpr c.2⟩, rfl⟩
        · rintro (⟨c, rfl⟩ | ⟨⟨x, hx⟩, rfl⟩)
          · exact ⟨_, Or.inl ⟨c, rfl⟩, rfl⟩
          · exact ⟨_, Or.inr ⟨⟨x, Finset.mem_range.mp hx⟩, rfl⟩, rfl⟩)
      rfl
      (by
        ext e
        change e ∈ embedModes A.allModes ↔ e ∈ embedModes A.outSocket ∪ _ ∪ _
        simp only [embedModes, SocketedMultilinearMap.allModes, SocketedMultilinearMap.inModes,
          Finset.mem_map, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_image, Finset.mem_attach, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨x, (⟨s, hs⟩ | hxO), rfl⟩
          · dsimp only [A, bundledKruskalMap] at hs
            rcases Finset.mem_union.mp hs with hr | hc
            · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hr
              have hs0 : s = s0 := Fin.ext (by omega); subst hs0
              exact Or.inl (Or.inr ⟨c, rfl⟩)
            · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hc
              have hs0 : s = s0 := Fin.ext (by omega); subst hs0
              exact Or.inr ⟨⟨c.1, Finset.mem_range.mpr c.2⟩, rfl⟩
          · exact Or.inl (Or.inl ⟨x, hxO, rfl⟩)
        · rintro ((⟨x, hxO, rfl⟩ | ⟨c, rfl⟩) | ⟨⟨x, hx⟩, rfl⟩)
          · exact ⟨x, Or.inr hxO, rfl⟩
          · exact ⟨_, Or.inl ⟨s0, Finset.mem_union_left _
              (Finset.mem_image_of_mem (BundledKruskalMode.rowIn s0) (Finset.mem_univ c))⟩, rfl⟩
          · exact ⟨_, Or.inl ⟨s0, Finset.mem_union_right _
              (Finset.mem_image_of_mem (BundledKruskalMode.colIn s0)
                (Finset.mem_univ ⟨x, Finset.mem_range.mp hx⟩))⟩, rfl⟩)
    exact le_trans (A.mapCost_le_of_realization R1)
      (le_trans (R1.net.netCost_le_of_exec (R1.netWith_verts_nonempty _) E) hCostE)

/-! ## Section 3: Parametric Rectangular-MatMul Reduction & `arXiv Lemma 5.10(i)/(ii)` -/

/-- Auxiliary mode tag (`0 mod 6`) for padded output modes when `ℓ` is odd. -/
def kruskalOutPadMode {ℓ k m : Nat} (c : Nat) : BundledKruskalMode ℓ k m ⊕ Nat :=
  Sum.inr (6 * c)

/-- Auxiliary mode tag (`1 mod 6`) for left-outer (`B`-left) rectangular-MatMul input wires. -/
def kruskalBLMode {ℓ k m : Nat} (t : Nat) : BundledKruskalMode ℓ k m ⊕ Nat :=
  Sum.inr (6 * t + 1)

/-- Auxiliary mode tag (`2 mod 6`) for left-inner (`B`-inner) rectangular-MatMul input wires. -/
def kruskalBIMode {ℓ k m : Nat} (t : Nat) : BundledKruskalMode ℓ k m ⊕ Nat :=
  Sum.inr (6 * t + 2)

/-- Auxiliary mode tag (`3 mod 6`) for right-inner (`C`-inner) rectangular-MatMul input wires. -/
def kruskalCIMode {ℓ k m : Nat} (t : Nat) : BundledKruskalMode ℓ k m ⊕ Nat :=
  Sum.inr (6 * t + 3)

/-- Auxiliary mode tag (`4 mod 6`) for right-outer (`C`-right) rectangular-MatMul input wires. -/
def kruskalCRMode {ℓ k m : Nat} (t : Nat) : BundledKruskalMode ℓ k m ⊕ Nat :=
  Sum.inr (6 * t + 4)

/-- Auxiliary mode tag (`5 mod 6`) for internal auxiliary modes of `R_mm.core`. -/
def kruskalAuxMode {ℓ k m : Nat} (n : Nat) : BundledKruskalMode ℓ k m ⊕ Nat :=
  Sum.inr (6 * n + 5)

/-- Helper mapping a left-out linear index `t < h * k` (`h = (ℓ + 1) / 2`, `2 ≤ ℓ`) into
`Sum.inl (.out s c)` with `s < h`. -/
def kruskalLeftOutMap {ℓ k m : Nat} (hℓ : 2 ≤ ℓ) (t : Nat) (ht : t < ((ℓ + 1) / 2) * k) :
    BundledKruskalMode ℓ k m ⊕ Nat :=
  have hk : 0 < k := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at ht; omega
  have hDiv : t / k < (ℓ + 1) / 2 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  Sum.inl (.out ⟨t / k, by omega⟩ ⟨t % k, Nat.mod_lt t hk⟩)

/-- Helper mapping a right-out linear index `t < h * k` (`h = (ℓ + 1) / 2`, `2 ≤ ℓ`) into either
`Sum.inl (.out (h + t / k) (t % k))` (when `h + t / k < ℓ`) or `kruskalOutPadMode (t % k)` (when
`ℓ = 2 * h - 1` and `t / k = h - 1`). -/
def kruskalRightOutMap {ℓ k m : Nat} (t : Nat) (ht : t < ((ℓ + 1) / 2) * k) :
    BundledKruskalMode ℓ k m ⊕ Nat :=
  have hk : 0 < k := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at ht; omega
  if hr : (ℓ + 1) / 2 + t / k < ℓ then
    Sum.inl (.out ⟨(ℓ + 1) / 2 + t / k, hr⟩ ⟨t % k, Nat.mod_lt t hk⟩)
  else
    kruskalOutPadMode (t % k)

/-- Partial left inverse of `kruskalRectEmbed`, proving injectivity in `13` linear cases. -/
private def kruskalRectDecode {ℓ k m p sL sI sR : Nat}
    (z : BundledKruskalMode ℓ k m ⊕ Nat) : Option (BatchMode (Fin p × Fin 6) sL sI sR ⊕ Nat) :=
  let h := (ℓ + 1) / 2
  match z with
  | .inl (.out s c) =>
      if s.1 < h then
        let t := s.1 * k + c.1
        if h1 : t < p then some (.inl (.base (⟨t, h1⟩, 4)))
        else if h2 : t - p < sL then some (.inl (.leftOut ⟨t - p, h2⟩ 1))
        else none
      else
        let t := (s.1 - h) * k + c.1
        if h1 : t < p then some (.inl (.base (⟨t, h1⟩, 5)))
        else if h2 : t - p < sR then some (.inl (.rightOut ⟨t - p, h2⟩ 1))
        else none
  | .inl _ => none
  | .inr u =>
      let q₀ := u / 6
      match u % 6 with
      | 0 =>
          let t := (h - 1) * k + q₀
          if h1 : t < p then some (.inl (.base (⟨t, h1⟩, 5)))
          else if h2 : t - p < sR then some (.inl (.rightOut ⟨t - p, h2⟩ 1))
          else none
      | 1 =>
          if h1 : q₀ < p then some (.inl (.base (⟨q₀, h1⟩, 0)))
          else if h2 : q₀ - p < sL then some (.inl (.leftOut ⟨q₀ - p, h2⟩ 0))
          else none
      | 2 =>
          if h1 : q₀ < p then some (.inl (.base (⟨q₀, h1⟩, 1)))
          else if h2 : q₀ - p < sI then some (.inl (.inner ⟨q₀ - p, h2⟩ 0))
          else none
      | 3 =>
          if h1 : q₀ < p then some (.inl (.base (⟨q₀, h1⟩, 2)))
          else if h2 : q₀ - p < sI then some (.inl (.inner ⟨q₀ - p, h2⟩ 1))
          else none
      | 4 =>
          if h1 : q₀ < p then some (.inl (.base (⟨q₀, h1⟩, 3)))
          else if h2 : q₀ - p < sR then some (.inl (.rightOut ⟨q₀ - p, h2⟩ 0))
          else none
      | _ => some (.inr q₀)

/-- Forward map of `kruskalRectEmbed`. -/
private def kruskalRectEmbedFun {ℓ k m p sL sI sR : Nat} (hℓ : 2 ≤ ℓ)
    (hpL : p + sL = ((ℓ + 1) / 2) * k) (hpR : p + sR = ((ℓ + 1) / 2) * k) :
    (BatchMode (Fin p × Fin 6) sL sI sR ⊕ Nat) → (BundledKruskalMode ℓ k m ⊕ Nat)
  | .inl (.base (i, ⟨0, _⟩)) => kruskalBLMode i.1
  | .inl (.base (i, ⟨1, _⟩)) => kruskalBIMode i.1
  | .inl (.base (i, ⟨2, _⟩)) => kruskalCIMode i.1
  | .inl (.base (i, ⟨3, _⟩)) => kruskalCRMode i.1
  | .inl (.base (i, ⟨4, _⟩)) => kruskalLeftOutMap hℓ i.1 (by omega)
  | .inl (.base (i, ⟨5, _⟩)) => kruskalRightOutMap i.1 (by omega)
  | .inl (.leftOut a ⟨0, _⟩) => kruskalBLMode (p + a.1)
  | .inl (.leftOut a ⟨1, _⟩) => kruskalLeftOutMap hℓ (p + a.1) (by omega)
  | .inl (.inner b ⟨0, _⟩) => kruskalBIMode (p + b.1)
  | .inl (.inner b ⟨1, _⟩) => kruskalCIMode (p + b.1)
  | .inl (.rightOut c ⟨0, _⟩) => kruskalCRMode (p + c.1)
  | .inl (.rightOut c ⟨1, _⟩) => kruskalRightOutMap (p + c.1) (by omega)
  | .inr n => kruskalAuxMode n

/-- Left-inverse property `kruskalRectDecode (kruskalRectEmbedFun x) = some x`. -/
private theorem kruskalRectDecode_embedFun {ℓ k m p sL sI sR : Nat} (hℓ : 2 ≤ ℓ)
    (hpL : p + sL = ((ℓ + 1) / 2) * k) (hpR : p + sR = ((ℓ + 1) / 2) * k)
    (x : BatchMode (Fin p × Fin 6) sL sI sR ⊕ Nat) :
    kruskalRectDecode (sL := sL) (sI := sI) (sR := sR) (p := p)
      (kruskalRectEmbedFun (m := m) hℓ hpL hpR x) = some x := by
  have hMod : ∀ (t r : Nat), r < 6 → (6 * t + r) % 6 = r ∧ (6 * t + r) / 6 = t := fun t r hr =>
    ⟨by omega, by omega⟩
  have hLeftRec : ∀ (t : Nat) (ht : t < ((ℓ + 1) / 2) * k),
      (t / k) < (ℓ + 1) / 2 ∧ (t / k) * k + t % k = t := fun t ht => by
    have hk : 0 < k := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at ht; omega
    exact ⟨Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]), by rw [Nat.mul_comm]; exact Nat.div_add_mod t k⟩
  rcases x with (⟨⟨i, j⟩⟩ | ⟨a, s⟩ | ⟨b, s⟩ | ⟨c, s⟩) | n
  · fin_cases j
    · dsimp only [kruskalRectEmbedFun, kruskalBLMode, kruskalRectDecode]
      have hm := hMod i.1 1 (by decide); rw [hm.1, hm.2]; simp [i.2]
    · dsimp only [kruskalRectEmbedFun, kruskalBIMode, kruskalRectDecode]
      have hm := hMod i.1 2 (by decide); rw [hm.1, hm.2]; simp [i.2]
    · dsimp only [kruskalRectEmbedFun, kruskalCIMode, kruskalRectDecode]
      have hm := hMod i.1 3 (by decide); rw [hm.1, hm.2]; simp [i.2]
    · dsimp only [kruskalRectEmbedFun, kruskalCRMode, kruskalRectDecode]
      have hm := hMod i.1 4 (by decide); rw [hm.1, hm.2]; simp [i.2]
    · dsimp only [kruskalRectEmbedFun, kruskalLeftOutMap, kruskalRectDecode]
      obtain ⟨hDiv, hRec⟩ := hLeftRec i.1 (by omega)
      simp only [hDiv, ↓reduceIte, hRec, i.2, ↓reduceDIte]; rfl
    · dsimp only [kruskalRectEmbedFun, kruskalRightOutMap]
      obtain ⟨hDiv, hRec⟩ := hLeftRec i.1 (by omega)
      split_ifs with hr
      · dsimp only [kruskalRectDecode]
        have hGe : ¬((ℓ + 1) / 2 + i.1 / k < (ℓ + 1) / 2) := Nat.not_lt.mpr (Nat.le_add_right _ _)
        have hSub : (ℓ + 1) / 2 + i.1 / k - (ℓ + 1) / 2 = i.1 / k := Nat.add_sub_cancel_left _ _
        simp only [hGe, ↓reduceIte, hSub, hRec, i.2, ↓reduceDIte]; rfl
      · dsimp only [kruskalOutPadMode, kruskalRectDecode]
        have hm : (6 * (i.1 % k)) % 6 = 0 ∧ (6 * (i.1 % k)) / 6 = i.1 % k := ⟨by omega, by omega⟩
        rw [hm.1, hm.2]
        have hEqDiv : (ℓ + 1) / 2 - 1 = i.1 / k := by omega
        simp only [hEqDiv, hRec, i.2, ↓reduceDIte]; rfl
  · fin_cases s
    · dsimp only [kruskalRectEmbedFun, kruskalBLMode, kruskalRectDecode]
      have hm := hMod (p + a.1) 1 (by decide); rw [hm.1, hm.2]
      have h1 : ¬(p + a.1 < p) := by omega
      have h2 : p + a.1 - p < sL := by have := a.2; omega
      simp only [h1, h2, ↓reduceDIte, Option.some.injEq, Sum.inl.injEq, BatchMode.leftOut.injEq,
        Fin.ext_iff]; exact ⟨Nat.add_sub_cancel_left p a.1, rfl⟩
    · dsimp only [kruskalRectEmbedFun, kruskalLeftOutMap, kruskalRectDecode]
      obtain ⟨hDiv, hRec⟩ := hLeftRec (p + a.1) (by omega)
      have h1 : ¬(p + a.1 < p) := by omega
      have h2 : p + a.1 - p < sL := by have := a.2; omega
      simp only [hDiv, ↓reduceIte, hRec, h1, h2, ↓reduceDIte, Option.some.injEq, Sum.inl.injEq,
        BatchMode.leftOut.injEq, Fin.ext_iff]; exact ⟨Nat.add_sub_cancel_left p a.1, rfl⟩
  · fin_cases s
    · dsimp only [kruskalRectEmbedFun, kruskalBIMode, kruskalRectDecode]
      have hm := hMod (p + b.1) 2 (by decide); rw [hm.1, hm.2]
      have h1 : ¬(p + b.1 < p) := by omega
      have h2 : p + b.1 - p < sI := by have := b.2; omega
      simp only [h1, h2, ↓reduceDIte, Option.some.injEq, Sum.inl.injEq, BatchMode.inner.injEq,
        Fin.ext_iff]; exact ⟨Nat.add_sub_cancel_left p b.1, rfl⟩
    · dsimp only [kruskalRectEmbedFun, kruskalCIMode, kruskalRectDecode]
      have hm := hMod (p + b.1) 3 (by decide); rw [hm.1, hm.2]
      have h1 : ¬(p + b.1 < p) := by omega
      have h2 : p + b.1 - p < sI := by have := b.2; omega
      simp only [h1, h2, ↓reduceDIte, Option.some.injEq, Sum.inl.injEq, BatchMode.inner.injEq,
        Fin.ext_iff]; exact ⟨Nat.add_sub_cancel_left p b.1, rfl⟩
  · fin_cases s
    · dsimp only [kruskalRectEmbedFun, kruskalCRMode, kruskalRectDecode]
      have hm := hMod (p + c.1) 4 (by decide); rw [hm.1, hm.2]
      have h1 : ¬(p + c.1 < p) := by omega
      have h2 : p + c.1 - p < sR := by have := c.2; omega
      simp only [h1, h2, ↓reduceDIte, Option.some.injEq, Sum.inl.injEq, BatchMode.rightOut.injEq,
        Fin.ext_iff]; exact ⟨Nat.add_sub_cancel_left p c.1, rfl⟩
    · dsimp only [kruskalRectEmbedFun, kruskalRightOutMap]
      obtain ⟨hDiv, hRec⟩ := hLeftRec (p + c.1) (by omega)
      have h1 : ¬(p + c.1 < p) := by omega
      have h2 : p + c.1 - p < sR := by have := c.2; omega
      split_ifs with hr
      · dsimp only [kruskalRectDecode]
        have hGe : ¬((ℓ + 1) / 2 + (p + c.1) / k < (ℓ + 1) / 2) := Nat.not_lt.mpr (Nat.le_add_right _ _)
        have hSub : (ℓ + 1) / 2 + (p + c.1) / k - (ℓ + 1) / 2 = (p + c.1) / k := Nat.add_sub_cancel_left _ _
        simp only [hGe, ↓reduceIte, hSub, hRec, h1, h2, ↓reduceDIte, Option.some.injEq, Sum.inl.injEq,
          BatchMode.rightOut.injEq, Fin.ext_iff]; exact ⟨Nat.add_sub_cancel_left p c.1, rfl⟩
      · dsimp only [kruskalOutPadMode, kruskalRectDecode]
        have hm : (6 * ((p + c.1) % k)) % 6 = 0 ∧ (6 * ((p + c.1) % k)) / 6 = (p + c.1) % k :=
          ⟨by omega, by omega⟩
        rw [hm.1, hm.2]
        have hEqDiv : (ℓ + 1) / 2 - 1 = (p + c.1) / k := by omega
        simp only [hEqDiv, hRec, h1, h2, ↓reduceDIte, Option.some.injEq, Sum.inl.injEq,
          BatchMode.rightOut.injEq, Fin.ext_iff]; exact ⟨Nat.add_sub_cancel_left p c.1, rfl⟩
  · dsimp only [kruskalRectEmbedFun, kruskalAuxMode, kruskalRectDecode]
    have hm := hMod n 5 (by decide); rw [hm.1, hm.2]; rfl

/-- Injective mode embedding `(BatchMode (Fin p × Fin 6) sL sI sR ⊕ Nat) ↪ (BundledKruskalMode ℓ k m ⊕ Nat)`
wiring a rectangular matrix multiplication of shape `(q^(h*k), q^m, q^(h*k))` (`h = (ℓ + 1) / 2`)
into the `q`-uniform `ℓ`-linear Kruskal operator. -/
def kruskalRectEmbed {ℓ k m p sL sI sR : Nat} (hℓ : 2 ≤ ℓ)
    (hpL : p + sL = ((ℓ + 1) / 2) * k) (hpR : p + sR = ((ℓ + 1) / 2) * k) :
    (BatchMode (Fin p × Fin 6) sL sI sR ⊕ Nat) ↪ (BundledKruskalMode ℓ k m ⊕ Nat) where
  toFun := kruskalRectEmbedFun hℓ hpL hpR
  inj' x y hEq := by
    have hD := congrArg (kruskalRectDecode (ℓ := ℓ) (k := k) (m := m) (p := p) (sL := sL) (sI := sI) (sR := sR)) hEq
    rw [kruskalRectDecode_embedFun hℓ hpL hpR x, kruskalRectDecode_embedFun hℓ hpL hpR y] at hD
    exact Option.some.inj hD

/-- Every mode of `BatchMode (Fin p × Fin 6) sL sI sR` lies in the `allModes` finset of the
batched rectangular matrix multiplication map `A_rect`. -/
theorem rectMatMul_mem_allModes {R : Type} [CommRing R] {q p sL sI sR : Nat} (hq1 : 1 ≤ q)
    (e : BatchMode (Fin p × Fin 6) sL sI sR) :
    e ∈ (batchBilinearMap ((matMulSocketMap R q q q hq1 hq1 hq1).kroneckerPow p) q hq1 sL sI sR).allModes := by
  rcases e with ⟨⟨i, j⟩⟩ | ⟨a, s⟩ | ⟨b, s⟩ | ⟨c, s⟩
  · fin_cases j
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _,
        Finset.mem_union_left _ (Finset.mem_map_of_mem _
          (Finset.mk_mem_product (Finset.mem_univ i) (Finset.mem_insert_self _ _)))⟩)
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _,
        Finset.mem_union_left _ (Finset.mem_map_of_mem _
          (Finset.mk_mem_product (Finset.mem_univ i) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))⟩)
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨1, Finset.mem_univ _,
        Finset.mem_union_left _ (Finset.mem_map_of_mem _
          (Finset.mk_mem_product (Finset.mem_univ i) (Finset.mem_insert_self _ _)))⟩)
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨1, Finset.mem_univ _,
        Finset.mem_union_left _ (Finset.mem_map_of_mem _
          (Finset.mk_mem_product (Finset.mem_univ i) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))⟩)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_map_of_mem _
          (Finset.mk_mem_product (Finset.mem_univ i) (Finset.mem_insert_self _ _))))
    · exact Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_map_of_mem _
          (Finset.mk_mem_product (Finset.mem_univ i) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
  · fin_cases s
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _,
        Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))⟩)
    · exact Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))))
  · fin_cases s
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _,
        Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ b)))⟩)
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨1, Finset.mem_univ _,
        Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ b)))⟩)
  · fin_cases s
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨1, Finset.mem_univ _,
        Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ c)))⟩)
    · exact Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ c))))

/-- Exact images of `embedModes (A_rect.inSockets 0)` and `embedModes (A_rect.inSockets 1)` under
`kruskalRectEmbed`. -/
theorem kruskalRectEmbed_in {R : Type} [CommRing R] {ℓ q k m p sL sI sR : Nat}
    (hℓ : 2 ≤ ℓ) (hq1 : 1 ≤ q)
    (hpL : p + sL = ((ℓ + 1) / 2) * k) (hpI : p + sI = m) (hpR : p + sR = ((ℓ + 1) / 2) * k) :
    let A_rect := batchBilinearMap ((matMulSocketMap R q q q hq1 hq1 hq1).kroneckerPow p) q hq1 sL sI sR
    let ι := kruskalRectEmbed (ℓ := ℓ) (k := k) (m := m) (p := p) (sL := sL) (sI := sI) (sR := sR) hℓ hpL hpR
    (embedModes (A_rect.inSockets 0)).map ι =
      ((Finset.range (((ℓ + 1) / 2) * k)).image (kruskalBLMode (ℓ := ℓ) (k := k) (m := m))) ∪
      ((Finset.range m).image (kruskalBIMode (ℓ := ℓ) (k := k) (m := m))) ∧
    (embedModes (A_rect.inSockets 1)).map ι =
      ((Finset.range (((ℓ + 1) / 2) * k)).image (kruskalCRMode (ℓ := ℓ) (k := k) (m := m))) ∪
      ((Finset.range m).image (kruskalCIMode (ℓ := ℓ) (k := k) (m := m))) := by
  intro A_rect ι
  constructor
  · ext x
    simp only [embedModes, Finset.mem_map, Finset.mem_union, Finset.mem_image, Finset.mem_range,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩
      dsimp only [A_rect, batchBilinearMap, SocketedMultilinearMap.kroneckerPow, matMulSocketMap,
        batchLeftModes] at he
      simp only [Fin.isValue, Fin.val_zero, ↓reduceIte, Finset.mem_union, Finset.mem_map, Finset.mem_product,
        Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
        batchBaseEmbed, Function.Embedding.coeFn_mk] at he
      rcases he with ⟨⟨i, j⟩, rfl | rfl, rfl⟩ | (⟨a, rfl⟩ | ⟨b, rfl⟩)
      · exact Or.inl ⟨i.1, by omega, rfl⟩
      · exact Or.inr ⟨i.1, by omega, rfl⟩
      · exact Or.inl ⟨p + a.1, by omega, rfl⟩
      · exact Or.inr ⟨p + b.1, by omega, rfl⟩
    · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · by_cases htp : t < p
        · refine ⟨Sum.inl (.base (⟨t, htp⟩, 0)), ⟨_, ?_, rfl⟩, rfl⟩
          exact Finset.mem_union_left _ (Finset.mem_map_of_mem _
            (Finset.mk_mem_product (Finset.mem_univ _) (Finset.mem_insert_self _ _)))
        · refine ⟨Sum.inl (.leftOut ⟨t - p, by omega⟩ 0), ⟨_, ?_, rfl⟩, ?_⟩
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
          · change kruskalBLMode (p + (t - p)) = kruskalBLMode t; rw [Nat.add_sub_of_le (Nat.le_of_not_lt htp)]
      · by_cases htp : t < p
        · refine ⟨Sum.inl (.base (⟨t, htp⟩, 1)), ⟨_, ?_, rfl⟩, rfl⟩
          exact Finset.mem_union_left _ (Finset.mem_map_of_mem _
            (Finset.mk_mem_product (Finset.mem_univ _) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
        · refine ⟨Sum.inl (.inner ⟨t - p, by omega⟩ 0), ⟨_, ?_, rfl⟩, ?_⟩
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
          · change kruskalBIMode (p + (t - p)) = kruskalBIMode t; rw [Nat.add_sub_of_le (Nat.le_of_not_lt htp)]
  · ext x
    simp only [embedModes, Finset.mem_map, Finset.mem_union, Finset.mem_image, Finset.mem_range,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩
      dsimp only [A_rect, batchBilinearMap, SocketedMultilinearMap.kroneckerPow, matMulSocketMap,
        batchRightModes] at he
      simp only [Fin.isValue, Fin.val_one, one_ne_zero, ↓reduceIte, Finset.mem_union, Finset.mem_map,
        Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_image, batchBaseEmbed, Function.Embedding.coeFn_mk] at he
      rcases he with ⟨⟨i, j⟩, rfl | rfl, rfl⟩ | (⟨b, rfl⟩ | ⟨c, rfl⟩)
      · exact Or.inr ⟨i.1, by omega, rfl⟩
      · exact Or.inl ⟨i.1, by omega, rfl⟩
      · exact Or.inr ⟨p + b.1, by omega, rfl⟩
      · exact Or.inl ⟨p + c.1, by omega, rfl⟩
    · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · by_cases htp : t < p
        · refine ⟨Sum.inl (.base (⟨t, htp⟩, 3)), ⟨_, ?_, rfl⟩, rfl⟩
          exact Finset.mem_union_left _ (Finset.mem_map_of_mem _
            (Finset.mk_mem_product (Finset.mem_univ _) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
        · refine ⟨Sum.inl (.rightOut ⟨t - p, by omega⟩ 0), ⟨_, ?_, rfl⟩, ?_⟩
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
          · change kruskalCRMode (p + (t - p)) = kruskalCRMode t; rw [Nat.add_sub_of_le (Nat.le_of_not_lt htp)]
      · by_cases htp : t < p
        · refine ⟨Sum.inl (.base (⟨t, htp⟩, 2)), ⟨_, ?_, rfl⟩, rfl⟩
          exact Finset.mem_union_left _ (Finset.mem_map_of_mem _
            (Finset.mk_mem_product (Finset.mem_univ _) (Finset.mem_insert_self _ _)))
        · refine ⟨Sum.inl (.inner ⟨t - p, by omega⟩ 1), ⟨_, ?_, rfl⟩, ?_⟩
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
          · change kruskalCIMode (p + (t - p)) = kruskalCIMode t; rw [Nat.add_sub_of_le (Nat.le_of_not_lt htp)]

/-- Exact image of `embedModes A_rect.outSocket` under `kruskalRectEmbed`: equals
`embedModes A.outSocket` when `ℓ` is even, and `embedModes A.outSocket ∪ {outPad c | c < k}`
when `ℓ < 2 * ((ℓ + 1) / 2)` (odd `ℓ`). -/
theorem kruskalRectEmbed_out {R : Type} [CommRing R] {ℓ q k m p sL sI sR : Nat}
    (hℓ : 2 ≤ ℓ) (hq1 : 1 ≤ q)
    (hpL : p + sL = ((ℓ + 1) / 2) * k) (hpR : p + sR = ((ℓ + 1) / 2) * k) :
    let A := bundledKruskalMap R ℓ q hq1 k m
    let A_rect := batchBilinearMap ((matMulSocketMap R q q q hq1 hq1 hq1).kroneckerPow p) q hq1 sL sI sR
    (embedModes A_rect.outSocket).map (kruskalRectEmbed (m := m) hℓ hpL hpR) =
      embedModes A.outSocket ∪
        if ℓ < 2 * ((ℓ + 1) / 2) then
          (Finset.range k).image (kruskalOutPadMode (ℓ := ℓ) (k := k) (m := m))
        else ∅ := by
  intro A A_rect; ext x
  simp only [embedModes, Finset.mem_map, Finset.mem_union, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩
    dsimp only [A_rect, batchBilinearMap, SocketedMultilinearMap.kroneckerPow, matMulSocketMap,
      batchOutModes] at he
    simp only [Finset.mem_union, Finset.mem_map, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, batchBaseEmbed,
      Function.Embedding.coeFn_mk] at he
    have hLeftOut : ∀ (t : Nat) (ht : t < ((ℓ + 1) / 2) * k),
        ∃ a ∈ A.outSocket, Sum.inl a = kruskalLeftOutMap (m := m) hℓ t ht := fun t ht =>
      ⟨_, Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩, rfl⟩
    have hRightOut : ∀ (t : Nat) (ht : t < ((ℓ + 1) / 2) * k),
        (∃ a ∈ A.outSocket, Sum.inl a = kruskalRightOutMap (ℓ := ℓ) (k := k) (m := m) t ht) ∨
        kruskalRightOutMap (ℓ := ℓ) (k := k) (m := m) t ht ∈
          if ℓ < 2 * ((ℓ + 1) / 2) then
            (Finset.range k).image (kruskalOutPadMode (ℓ := ℓ) (k := k) (m := m))
          else ∅ := fun t ht => by
      have hk : 0 < k := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at ht; omega
      have hDiv : t / k < (ℓ + 1) / 2 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      unfold kruskalRightOutMap
      by_cases hr : (ℓ + 1) / 2 + t / k < ℓ
      · simp only [hr, ↓reduceDIte]
        exact Or.inl ⟨_, Finset.mem_biUnion.mpr
          ⟨_, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩, rfl⟩
      · simp only [hr, ↓reduceDIte]
        refine Or.inr ?_
        have hOdd : ℓ < 2 * ((ℓ + 1) / 2) := by omega
        simp only [hOdd, ↓reduceIte, Finset.mem_image, Finset.mem_range]
        exact ⟨t % k, Nat.mod_lt t hk, rfl⟩
    rcases he with ⟨⟨i, j⟩, rfl | rfl, rfl⟩ | (⟨a, rfl⟩ | ⟨c, rfl⟩)
    · exact Or.inl (hLeftOut i.1 (by omega))
    · exact hRightOut i.1 (by omega)
    · exact Or.inl (hLeftOut (p + a.1) (by omega))
    · exact hRightOut (p + c.1) (by omega)
  · rintro (⟨a, ha, rfl⟩ | hPad)
    · obtain ⟨s, _, hs⟩ := Finset.mem_biUnion.mp ha
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hs
      have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) c.2
      by_cases hsh : s.1 < (ℓ + 1) / 2
      · let t := s.1 * k + c.1
        have ht : t < ((ℓ + 1) / 2) * k := by
          have : (s.1 + 1) * k ≤ ((ℓ + 1) / 2) * k := Nat.mul_le_mul_right k hsh
          calc s.1 * k + c.1 < s.1 * k + k := Nat.add_lt_add_left c.2 _
            _ = (s.1 + 1) * k := by ring
            _ ≤ ((ℓ + 1) / 2) * k := this
        have hDivT : t / k = s.1 := by
          dsimp only [t]; rw [Nat.mul_comm s.1 k, Nat.mul_add_div hk, Nat.div_eq_of_lt c.2, add_zero]
        have hModT : t % k = c.1 := by
          dsimp only [t]; rw [Nat.mul_comm s.1 k, Nat.mul_add_mod, Nat.mod_eq_of_lt c.2]
        have hEqL : ∀ (t' : Nat) (ht' : t' < ((ℓ + 1) / 2) * k), t' = t →
            kruskalLeftOutMap (m := m) hℓ t' ht' = Sum.inl (.out s c) := by
          rintro _ _ rfl
          unfold kruskalLeftOutMap
          simp only [Sum.inl.injEq, BundledKruskalMode.out.injEq, Fin.ext_iff]
          exact ⟨hDivT, hModT⟩
        by_cases htp : t < p
        · refine ⟨Sum.inl (.base (⟨t, htp⟩, 4)), ⟨_, ?_, rfl⟩, hEqL t ht rfl⟩
          exact Finset.mem_union_left _ (Finset.mem_map_of_mem _
            (Finset.mk_mem_product (Finset.mem_univ _) (Finset.mem_insert_self _ _)))
        · refine ⟨Sum.inl (.leftOut ⟨t - p, by omega⟩ 1), ⟨_, ?_, rfl⟩, hEqL (p + (t - p)) (by omega) (by omega)⟩
          exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      · let d := s.1 - (ℓ + 1) / 2
        have hd : d < (ℓ + 1) / 2 := by have := s.2; omega
        let t := d * k + c.1
        have ht : t < ((ℓ + 1) / 2) * k := by
          have : (d + 1) * k ≤ ((ℓ + 1) / 2) * k := Nat.mul_le_mul_right k hd
          calc d * k + c.1 < d * k + k := Nat.add_lt_add_left c.2 _
            _ = (d + 1) * k := by ring
            _ ≤ ((ℓ + 1) / 2) * k := this
        have hDivT : t / k = d := by
          dsimp only [t]; rw [Nat.mul_comm d k, Nat.mul_add_div hk, Nat.div_eq_of_lt c.2, add_zero]
        have hModT : t % k = c.1 := by
          dsimp only [t]; rw [Nat.mul_comm d k, Nat.mul_add_mod, Nat.mod_eq_of_lt c.2]
        have hEqR : ∀ (t' : Nat) (ht' : t' < ((ℓ + 1) / 2) * k), t' = t →
            kruskalRightOutMap (ℓ := ℓ) (k := k) (m := m) t' ht' = Sum.inl (.out s c) := by
          rintro _ _ rfl
          unfold kruskalRightOutMap
          have hr : (ℓ + 1) / 2 + t / k < ℓ := by rw [hDivT]; have := s.2; omega
          simp only [hr, ↓reduceDIte, Sum.inl.injEq, BundledKruskalMode.out.injEq, Fin.ext_iff]
          exact ⟨by rw [hDivT]; omega, hModT⟩
        by_cases htp : t < p
        · refine ⟨Sum.inl (.base (⟨t, htp⟩, 5)), ⟨_, ?_, rfl⟩, hEqR t ht rfl⟩
          exact Finset.mem_union_left _ (Finset.mem_map_of_mem _
            (Finset.mk_mem_product (Finset.mem_univ _) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
        · refine ⟨Sum.inl (.rightOut ⟨t - p, by omega⟩ 1), ⟨_, ?_, rfl⟩, hEqR (p + (t - p)) (by omega) (by omega)⟩
          exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    · split_ifs at hPad with hOdd
      · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hPad
        have hcLt : c < k := Finset.mem_range.mp hc
        have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) hcLt
        let d := (ℓ + 1) / 2 - 1
        let t := d * k + c
        have ht : t < ((ℓ + 1) / 2) * k := by
          have : (d + 1) * k = ((ℓ + 1) / 2) * k := by congr 1; omega
          calc d * k + c < d * k + k := Nat.add_lt_add_left hcLt _
            _ = (d + 1) * k := by ring
            _ = ((ℓ + 1) / 2) * k := this
        have hDivT : t / k = d := by
          dsimp only [t]; rw [Nat.mul_comm d k, Nat.mul_add_div hk, Nat.div_eq_of_lt hcLt, add_zero]
        have hModT : t % k = c := by
          dsimp only [t]; rw [Nat.mul_comm d k, Nat.mul_add_mod, Nat.mod_eq_of_lt hcLt]
        have hEqP : ∀ (t' : Nat) (ht' : t' < ((ℓ + 1) / 2) * k), t' = t →
            kruskalRightOutMap (ℓ := ℓ) (k := k) (m := m) t' ht' = kruskalOutPadMode c := by
          rintro _ _ rfl
          unfold kruskalRightOutMap
          have hnr : ¬((ℓ + 1) / 2 + t / k < ℓ) := by rw [hDivT]; omega
          simp only [hnr, ↓reduceDIte, hModT]
        by_cases htp : t < p
        · refine ⟨Sum.inl (.base (⟨t, htp⟩, 5)), ⟨_, ?_, rfl⟩, hEqP t ht rfl⟩
          exact Finset.mem_union_left _ (Finset.mem_map_of_mem _
            (Finset.mk_mem_product (Finset.mem_univ _) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
        · refine ⟨Sum.inl (.rightOut ⟨t - p, by omega⟩ 1), ⟨_, ?_, rfl⟩, hEqP (p + (t - p)) (by omega) (by omega)⟩
          exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      · exact False.elim (Finset.notMem_empty _ hPad)

/-- Auxiliary mode length function for `kruskalRectEmbed`: returns `R_mm.auxLen (u / 6)` on
residue `5 (mod 6)` and `q` on residues `0, 1, 2, 3, 4 (mod 6)`. -/
def kruskalRectAuxLen (q : Nat) (auxLenMM : Nat → Nat) (u : Nat) : Nat :=
  if u % 6 = 5 then auxLenMM (u / 6) else q

/-- Positivity of `kruskalRectAuxLen`. -/
theorem kruskalRectAuxLen_pos {q : Nat} (hq1 : 1 ≤ q) {auxLenMM : Nat → Nat}
    (hAuxMM : ∀ n, 1 ≤ auxLenMM n) (u : Nat) :
    1 ≤ kruskalRectAuxLen q auxLenMM u := by
  unfold kruskalRectAuxLen; split_ifs
  · exact hAuxMM _
  · exact hq1

/-- Length-preservation of `kruskalRectEmbed` from `A_rect`'s extended mode typing into
`BundledKruskalMode ℓ k m ⊕ Nat` with `kruskalRectAuxLen`. -/
theorem kruskalRectEmbed_len {ℓ q k m p sL sI sR : Nat} (hℓ : 2 ≤ ℓ) (hq1 : 1 ≤ q)
    (hpL : p + sL = ((ℓ + 1) / 2) * k) (hpR : p + sR = ((ℓ + 1) / 2) * k)
    {auxLenMM : Nat → Nat} (hAuxMM : ∀ n, 1 ≤ auxLenMM n)
    (e : BatchMode (Fin p × Fin 6) sL sI sR ⊕ Nat) :
    let J_k := (constModeTyping (BundledKruskalMode ℓ k m) q hq1).extendNat
      (kruskalRectAuxLen q auxLenMM) (kruskalRectAuxLen_pos hq1 hAuxMM)
    let J_mm := (batchModeTyping ((matMulModeTyping q q q hq1 hq1 hq1).replicate p) q hq1 sL sI sR).extendNat
      auxLenMM hAuxMM
    J_k.len (kruskalRectEmbed (m := m) hℓ hpL hpR e) = J_mm.len e := by
  intro J_k J_mm
  rcases e with (⟨⟨i, j⟩⟩ | ⟨a, s⟩ | ⟨b, s⟩ | ⟨c, s⟩) | n
  · fin_cases j
    · change kruskalRectAuxLen q auxLenMM (6 * i.1 + 1) = q
      unfold kruskalRectAuxLen; simp [show (6 * i.1 + 1) % 6 ≠ 5 by omega]
    · change kruskalRectAuxLen q auxLenMM (6 * i.1 + 2) = q
      unfold kruskalRectAuxLen; simp [show (6 * i.1 + 2) % 6 ≠ 5 by omega]
    · change kruskalRectAuxLen q auxLenMM (6 * i.1 + 3) = q
      unfold kruskalRectAuxLen; simp [show (6 * i.1 + 3) % 6 ≠ 5 by omega]
    · change kruskalRectAuxLen q auxLenMM (6 * i.1 + 4) = q
      unfold kruskalRectAuxLen; simp [show (6 * i.1 + 4) % 6 ≠ 5 by omega]
    · rfl
    · change J_k.len (kruskalRightOutMap i.1 (by omega)) = q
      unfold kruskalRightOutMap; split_ifs
      · rfl
      · change kruskalRectAuxLen q auxLenMM (6 * (i.1 % k)) = q
        unfold kruskalRectAuxLen; simp [show (6 * (i.1 % k)) % 6 ≠ 5 by omega]
  · fin_cases s
    · change kruskalRectAuxLen q auxLenMM (6 * (p + a.1) + 1) = q
      unfold kruskalRectAuxLen; simp [show (6 * (p + a.1) + 1) % 6 ≠ 5 by omega]
    · rfl
  · fin_cases s
    · change kruskalRectAuxLen q auxLenMM (6 * (p + b.1) + 2) = q
      unfold kruskalRectAuxLen; simp [show (6 * (p + b.1) + 2) % 6 ≠ 5 by omega]
    · change kruskalRectAuxLen q auxLenMM (6 * (p + b.1) + 3) = q
      unfold kruskalRectAuxLen; simp [show (6 * (p + b.1) + 3) % 6 ≠ 5 by omega]
  · fin_cases s
    · change kruskalRectAuxLen q auxLenMM (6 * (p + c.1) + 4) = q
      unfold kruskalRectAuxLen; simp [show (6 * (p + c.1) + 4) % 6 ≠ 5 by omega]
    · change J_k.len (kruskalRightOutMap (p + c.1) (by omega)) = q
      unfold kruskalRightOutMap; split_ifs
      · rfl
      · change kruskalRectAuxLen q auxLenMM (6 * ((p + c.1) % k)) = q
        unfold kruskalRectAuxLen; simp [show (6 * ((p + c.1) % k)) % 6 ≠ 5 by omega]
  · change kruskalRectAuxLen q auxLenMM (6 * n + 5) = auxLenMM n
    unfold kruskalRectAuxLen
    have h1 : (6 * n + 5) % 6 = 5 := by omega
    have h2 : (6 * n + 5) / 6 = n := by omega
    simp only [h1, ↓reduceIte, h2]

/-- Exact `{0, 1}`-predicate evaluation of `batchBilinearMap ((matMulSocketMap R q q q).kroneckerPow p)`
evaluated via `kruskalRectEmbed` on a boundary assignment `p_b` of `(embedModes A_rect.allModes).map ι`. -/
theorem kruskalRect_coeff_eq {R : Type} [CommRing R] {ℓ q k m p sL sI sR : Nat}
    (hℓ : 2 ≤ ℓ) (hq1 : 1 ≤ q)
    (hpL : p + sL = ((ℓ + 1) / 2) * k) (hpI : p + sI = m) (hpR : p + sR = ((ℓ + 1) / 2) * k)
    {auxLenMM : Nat → Nat} (hAuxMM : ∀ n, 1 ≤ auxLenMM n)
    (p_b : ModePos ((constModeTyping (BundledKruskalMode ℓ k m) q hq1).extendNat
      (kruskalRectAuxLen q auxLenMM) (kruskalRectAuxLen_pos hq1 hAuxMM))
      ((embedModes (batchBilinearMap ((matMulSocketMap R q q q hq1 hq1 hq1).kroneckerPow p)
        q hq1 sL sI sR).allModes).map (kruskalRectEmbed (m := m) hℓ hpL hpR))) :
    let A_rect := batchBilinearMap ((matMulSocketMap R q q q hq1 hq1 hq1).kroneckerPow p) q hq1 sL sI sR
    let ι := kruskalRectEmbed (ℓ := ℓ) (k := k) (m := m) (p := p) (sL := sL) (sI := sI) (sR := sR) hℓ hpL hpR
    let hLen := kruskalRectEmbed_len (m := m) hℓ hq1 hpL hpR hAuxMM
    let j_rect : ModePos (batchModeTyping ((matMulModeTyping q q q hq1 hq1 hq1).replicate p) q hq1 sL sI sR)
      A_rect.allModes := fun ⟨e, he⟩ =>
        Fin.cast (hLen (Sum.inl e))
          (p_b ⟨ι (Sum.inl e), Finset.mem_map_of_mem ι ((mem_embedModes _ _).mpr he)⟩)
    A_rect.coeff j_rect =
      if (∀ (t : Nat) (ht : t < ((ℓ + 1) / 2) * k),
            (p_b ⟨kruskalBLMode t, by
              have hIn := (kruskalRectEmbed_in (R := R) hℓ hq1 hpL hpI hpR).1
              have hSub : (embedModes (A_rect.inSockets 0)).map ι ⊆ (embedModes A_rect.allModes).map ι :=
                Finset.map_subset_map.mpr (Finset.map_subset_map.mpr
                  (fun e he => Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, he⟩)))
              exact hSub (hIn.symm ▸ Finset.mem_union_left _
                (Finset.mem_image_of_mem _ (Finset.mem_range.mpr ht)))⟩).1 =
            (p_b ⟨kruskalLeftOutMap hℓ t ht, by
              have hOut := kruskalRectEmbed_out (R := R) (m := m) (sI := sI) hℓ hq1 hpL hpR
              have hSub : (embedModes A_rect.outSocket).map ι ⊆ (embedModes A_rect.allModes).map ι :=
                Finset.map_subset_map.mpr (Finset.map_subset_map.mpr Finset.subset_union_right)
              exact hSub (hOut.symm ▸ Finset.mem_union_left _
                ((mem_embedModes _ _).mpr (Finset.mem_biUnion.mpr
                  ⟨_, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)))⟩).1) ∧
         (∀ (t : Nat) (ht : t < m),
            (p_b ⟨kruskalBIMode t, by
              have hIn := (kruskalRectEmbed_in (R := R) hℓ hq1 hpL hpI hpR).1
              have hSub : (embedModes (A_rect.inSockets 0)).map ι ⊆ (embedModes A_rect.allModes).map ι :=
                Finset.map_subset_map.mpr (Finset.map_subset_map.mpr
                  (fun e he => Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, he⟩)))
              exact hSub (hIn.symm ▸ Finset.mem_union_right _
                (Finset.mem_image_of_mem _ (Finset.mem_range.mpr ht)))⟩).1 =
            (p_b ⟨kruskalCIMode t, by
              have hIn := (kruskalRectEmbed_in (R := R) hℓ hq1 hpL hpI hpR).2
              have hSub : (embedModes (A_rect.inSockets 1)).map ι ⊆ (embedModes A_rect.allModes).map ι :=
                Finset.map_subset_map.mpr (Finset.map_subset_map.mpr
                  (fun e he => Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨1, Finset.mem_univ _, he⟩)))
              exact hSub (hIn.symm ▸ Finset.mem_union_right _
                (Finset.mem_image_of_mem _ (Finset.mem_range.mpr ht)))⟩).1) ∧
         (∀ (t : Nat) (ht : t < ((ℓ + 1) / 2) * k),
            (p_b ⟨kruskalCRMode t, by
              have hIn := (kruskalRectEmbed_in (R := R) hℓ hq1 hpL hpI hpR).2
              have hSub : (embedModes (A_rect.inSockets 1)).map ι ⊆ (embedModes A_rect.allModes).map ι :=
                Finset.map_subset_map.mpr (Finset.map_subset_map.mpr
                  (fun e he => Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨1, Finset.mem_univ _, he⟩)))
              exact hSub (hIn.symm ▸ Finset.mem_union_left _
                (Finset.mem_image_of_mem _ (Finset.mem_range.mpr ht)))⟩).1 =
            (p_b ⟨kruskalRightOutMap t ht, by
              have hOut := kruskalRectEmbed_out (R := R) (m := m) (sI := sI) hℓ hq1 hpL hpR
              have hSub : (embedModes A_rect.outSocket).map ι ⊆ (embedModes A_rect.allModes).map ι :=
                Finset.map_subset_map.mpr (Finset.map_subset_map.mpr Finset.subset_union_right)
              apply hSub; rw [hOut]
              have hk : 0 < k := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at ht; omega
              have hDiv : t / k < (ℓ + 1) / 2 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
              unfold kruskalRightOutMap; by_cases hr : (ℓ + 1) / 2 + t / k < ℓ
              · simp only [hr, ↓reduceDIte]
                exact Finset.mem_union_left _ ((mem_embedModes _ _).mpr
                  (Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩))
              · simp only [hr, ↓reduceDIte]
                refine Finset.mem_union_right _ ?_
                have hOdd : ℓ < 2 * ((ℓ + 1) / 2) := by omega
                simp only [hOdd, ↓reduceIte]
                exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.mod_lt t hk))⟩).1)
      then 1 else 0 := by
  intro A_rect ι hLen j_rect
  have hVal : ∀ (e : BatchMode (Fin p × Fin 6) sL sI sR) (he : e ∈ A_rect.allModes),
      (j_rect ⟨e, he⟩).1 =
      (p_b ⟨ι (Sum.inl e), Finset.mem_map_of_mem ι ((mem_embedModes _ _).mpr he)⟩).1 :=
    fun _ _ => Fin.val_cast _ _
  have hBaseEq :
      (∏ r : Fin p,
        (matMulSocketMap R q q q hq1 hq1 hq1).coeff fun ⟨e, he⟩ =>
          j_rect ⟨.base (r, e), rectMatMul_mem_allModes hq1 (.base (r, e))⟩) =
      if ∀ r : Fin p,
          (p_b ⟨kruskalBLMode r.1,
            Finset.mem_map_of_mem ι ((mem_embedModes _ _).mpr (rectMatMul_mem_allModes hq1 (.base (r, 0))))⟩).1 =
          (p_b ⟨kruskalLeftOutMap hℓ r.1 (by omega),
            Finset.mem_map_of_mem ι ((mem_embedModes _ _).mpr (rectMatMul_mem_allModes hq1 (.base (r, 4))))⟩).1 ∧
          (p_b ⟨kruskalBIMode r.1,
            Finset.mem_map_of_mem ι ((mem_embedModes _ _).mpr (rectMatMul_mem_allModes hq1 (.base (r, 1))))⟩).1 =
          (p_b ⟨kruskalCIMode r.1,
            Finset.mem_map_of_mem ι ((mem_embedModes _ _).mpr (rectMatMul_mem_allModes hq1 (.base (r, 2))))⟩).1 ∧
          (p_b ⟨kruskalCRMode r.1,
            Finset.mem_map_of_mem ι ((mem_embedModes _ _).mpr (rectMatMul_mem_allModes hq1 (.base (r, 3))))⟩).1 =
          (p_b ⟨kruskalRightOutMap r.1 (by omega),
            Finset.mem_map_of_mem ι ((mem_embedModes _ _).mpr (rectMatMul_mem_allModes hq1 (.base (r, 5))))⟩).1
      then 1 else 0 := by
    have hEach : ∀ r ∈ (Finset.univ : Finset (Fin p)),
        (matMulSocketMap R q q q hq1 hq1 hq1).coeff (fun ⟨e, _⟩ =>
          j_rect ⟨.base (r, e), rectMatMul_mem_allModes hq1 (.base (r, e))⟩) =
        if (p_b ⟨kruskalBLMode r.1,
              Finset.mem_map_of_mem ι ((mem_embedModes _ _).mpr (rectMatMul_mem_allModes hq1 (.base (r, 0))))⟩).1 =
            (p_b ⟨kruskalLeftOutMap hℓ r.1 (by omega),
              Finset.mem_map_of_mem ι ((mem_embedModes _ _).mpr (rectMatMul_mem_allModes hq1 (.base (r, 4))))⟩).1 ∧
            (p_b ⟨kruskalBIMode r.1,
              Finset.mem_map_of_mem ι ((mem_embedModes _ _).mpr (rectMatMul_mem_allModes hq1 (.base (r, 1))))⟩).1 =
            (p_b ⟨kruskalCIMode r.1,
              Finset.mem_map_of_mem ι ((mem_embedModes _ _).mpr (rectMatMul_mem_allModes hq1 (.base (r, 2))))⟩).1 ∧
            (p_b ⟨kruskalCRMode r.1,
              Finset.mem_map_of_mem ι ((mem_embedModes _ _).mpr (rectMatMul_mem_allModes hq1 (.base (r, 3))))⟩).1 =
            (p_b ⟨kruskalRightOutMap r.1 (by omega),
              Finset.mem_map_of_mem ι ((mem_embedModes _ _).mpr (rectMatMul_mem_allModes hq1 (.base (r, 5))))⟩).1
        then 1 else 0 := fun r _ => by
      dsimp only [matMulSocketMap]
      rw [hVal (.base (r, 0)), hVal (.base (r, 4)), hVal (.base (r, 1)), hVal (.base (r, 2)),
          hVal (.base (r, 3)), hVal (.base (r, 5))]
      rfl
    rw [Finset.prod_congr rfl hEach, prod_ite_one_zero]
    simp only [Finset.mem_univ, forall_const]
  have hEqPb : ∀ {x y} (hx : x ∈ (embedModes A_rect.allModes).map ι) (hy : y ∈ (embedModes A_rect.allModes).map ι),
      x = y → (p_b ⟨x, hx⟩).1 = (p_b ⟨y, hy⟩).1 := by
    rintro _ _ _ _ rfl; rfl
  have hIteAnd : ∀ (P Q : Prop) [Decidable P] [Decidable Q],
      (if P then (if Q then (1 : R) else 0) else 0) = if P ∧ Q then 1 else 0 := fun P Q _ _ => by
    by_cases h1 : P <;> simp [h1]
  dsimp only [A_rect, batchBilinearMap, SocketedMultilinearMap.kroneckerPow]
  rw [hBaseEq, hIteAnd]
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · rintro ⟨hBat, hBase⟩
    refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
    · by_cases htp : t < p
      · exact (hBase ⟨t, htp⟩).1
      · have h := hBat.1 ⟨t - p, by omega⟩
        rw [hVal (.leftOut ⟨t - p, by omega⟩ 0) (rectMatMul_mem_allModes hq1 _),
            hVal (.leftOut ⟨t - p, by omega⟩ 1) (rectMatMul_mem_allModes hq1 _)] at h
        have hSub : p + (t - p) = t := Nat.add_sub_of_le (Nat.le_of_not_lt htp)
        exact (hEqPb _ _ (show kruskalBLMode t = kruskalBLMode (p + (t - p)) by rw [hSub])).trans
          (h.trans (hEqPb _ _ (by
            change kruskalLeftOutMap hℓ (p + (t - p)) (by omega) = kruskalLeftOutMap hℓ t ht
            simp only [hSub])))
    · by_cases htp : t < p
      · exact (hBase ⟨t, htp⟩).2.1
      · have h := hBat.2.1 ⟨t - p, by omega⟩
        rw [hVal (.inner ⟨t - p, by omega⟩ 0) (rectMatMul_mem_allModes hq1 _),
            hVal (.inner ⟨t - p, by omega⟩ 1) (rectMatMul_mem_allModes hq1 _)] at h
        have hSub : p + (t - p) = t := Nat.add_sub_of_le (Nat.le_of_not_lt htp)
        exact (hEqPb _ _ (show kruskalBIMode t = kruskalBIMode (p + (t - p)) by rw [hSub])).trans
          (h.trans (hEqPb _ _ (show kruskalCIMode (p + (t - p)) = kruskalCIMode t by rw [hSub])))
    · by_cases htp : t < p
      · exact (hBase ⟨t, htp⟩).2.2
      · have h := hBat.2.2 ⟨t - p, by omega⟩
        rw [hVal (.rightOut ⟨t - p, by omega⟩ 0) (rectMatMul_mem_allModes hq1 _),
            hVal (.rightOut ⟨t - p, by omega⟩ 1) (rectMatMul_mem_allModes hq1 _)] at h
        have hSub : p + (t - p) = t := Nat.add_sub_of_le (Nat.le_of_not_lt htp)
        exact (hEqPb _ _ (show kruskalCRMode t = kruskalCRMode (p + (t - p)) by rw [hSub])).trans
          (h.trans (hEqPb _ _ (by
            change kruskalRightOutMap (p + (t - p)) (by omega) = kruskalRightOutMap t ht
            simp only [hSub])))
  · intro hCond
    refine ⟨⟨fun a => ?_, fun b => ?_, fun c => ?_⟩, fun r => ?_⟩
    · rw [hVal (.leftOut a 0) (rectMatMul_mem_allModes hq1 _),
          hVal (.leftOut a 1) (rectMatMul_mem_allModes hq1 _)]
      exact hCond.1 (p + a.1) (by omega)
    · rw [hVal (.inner b 0) (rectMatMul_mem_allModes hq1 _),
          hVal (.inner b 1) (rectMatMul_mem_allModes hq1 _)]
      exact hCond.2.1 (p + b.1) (by omega)
    · rw [hVal (.rightOut c 0) (rectMatMul_mem_allModes hq1 _),
          hVal (.rightOut c 1) (rectMatMul_mem_allModes hq1 _)]
      exact hCond.2.2 (p + c.1) (by omega)
    · exact ⟨hCond.1 r.1 (by omega), hCond.2.1 r.1 (by omega), hCond.2.2 r.1 (by omega)⟩

/-- Helper incidence function for the wiring and padding vertices `u ≥ off` of the Kruskal-to-
rectangular-MatMul core network (`2 ≤ ℓ`, `h = (ℓ + 1) / 2`). -/
def kruskalWireInc (ℓ k m off : Nat) (u : Nat) : Finset (BundledKruskalMode ℓ k m ⊕ Nat) :=
  let h := (ℓ + 1) / 2
  let offPad := off + ℓ * (k + m)
  if h1 : off ≤ u ∧ u < off + ℓ * (k + m) then
    have hkm : 0 < k + m := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at h1; omega
    let d := u - off
    have hd : d < ℓ * (k + m) := by omega
    let s := d / (k + m)
    have hs : s < ℓ := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    let i := d % (k + m)
    have hi : i < k + m := Nat.mod_lt d hkm
    if hik : i < k then
      {Sum.inl (.rowIn ⟨s, hs⟩ ⟨i, hik⟩),
        if s < h then kruskalBLMode (s * k + i) else kruskalCRMode ((s - h) * k + i)}
    else
      {Sum.inl (.colIn ⟨s, hs⟩ ⟨i - k, by omega⟩),
        if s < h then kruskalBIMode (i - k) else kruskalCIMode (i - k)}
  else if h2 : ℓ < 2 * h ∧ offPad ≤ u ∧ u < offPad + k then
    {kruskalCRMode ((h - 1) * k + (u - offPad))}
  else if h3 : ℓ < 2 * h ∧ offPad + k ≤ u ∧ u < offPad + 2 * k then
    {kruskalOutPadMode (u - (offPad + k))}
  else ∅

/-- Vertex set of the wiring and padding vertices (`V_id ∪ V_padC ∪ V_padOut`) placed starting at
`off = R_mm.core.freshVert`. -/
def kruskalWireVerts (ℓ k m off : Nat) : Finset Nat :=
  let h := (ℓ + 1) / 2
  Finset.Ico off (off + ℓ * (k + m) + if ℓ < 2 * h then 2 * k else 0)

/-- Exact membership characterization of `kruskalWireInc` inside `D_mm.boundary ∪ embedModes A.allModes`. -/
theorem kruskalWireInc_sub {R : Type} [CommRing R] {ℓ q k m p sL sI sR off : Nat}
    (hℓ : 2 ≤ ℓ) (hq1 : 1 ≤ q)
    (hpL : p + sL = ((ℓ + 1) / 2) * k) (hpI : p + sI = m) (hpR : p + sR = ((ℓ + 1) / 2) * k)
    (u : Nat) :
    let A := bundledKruskalMap R ℓ q hq1 k m
    let A_rect := batchBilinearMap ((matMulSocketMap R q q q hq1 hq1 hq1).kroneckerPow p) q hq1 sL sI sR
    let ι := kruskalRectEmbed (ℓ := ℓ) (k := k) (m := m) (p := p) (sL := sL) (sI := sI) (sR := sR) hℓ hpL hpR
    kruskalWireInc ℓ k m off u ⊆ (embedModes A_rect.allModes).map ι ∪ embedModes A.allModes := by
  intro A A_rect ι
  have hIn := kruskalRectEmbed_in (R := R) hℓ hq1 hpL hpI hpR
  have hOut := kruskalRectEmbed_out (R := R) (m := m) (sI := sI) hℓ hq1 hpL hpR
  have hIn0Sub : (embedModes (A_rect.inSockets 0)).map ι ⊆ (embedModes A_rect.allModes).map ι :=
    Finset.map_subset_map.mpr (Finset.map_subset_map.mpr fun e he =>
      Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, he⟩))
  have hIn1Sub : (embedModes (A_rect.inSockets 1)).map ι ⊆ (embedModes A_rect.allModes).map ι :=
    Finset.map_subset_map.mpr (Finset.map_subset_map.mpr fun e he =>
      Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨1, Finset.mem_univ _, he⟩))
  have hOutSub : (embedModes A_rect.outSocket).map ι ⊆ (embedModes A_rect.allModes).map ι :=
    Finset.map_subset_map.mpr (Finset.map_subset_map.mpr Finset.subset_union_right)
  unfold kruskalWireInc
  by_cases h1 : off ≤ u ∧ u < off + ℓ * (k + m)
  · simp only [h1, and_true, ↓reduceDIte]
    have hkm : 0 < k + m := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at h1; omega
    let d := u - off
    have hd : d < ℓ * (k + m) := by omega
    let s := d / (k + m)
    have hs : s < ℓ := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    let i := d % (k + m)
    have hi : i < k + m := Nat.mod_lt d hkm
    by_cases hik : i < k
    · simp only [hik, ↓reduceDIte, i, s, d]
      intro e he; rcases Finset.mem_insert.mp he with rfl | he'
      · exact Finset.mem_union_right _ ((mem_embedModes _ _).mpr (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨⟨s, hs⟩, Finset.mem_univ _, Finset.mem_union_left _
            (Finset.mem_image_of_mem (BundledKruskalMode.rowIn _) (Finset.mem_univ _))⟩)))
      · rw [Finset.mem_singleton.mp he']
        refine Finset.mem_union_left _ ?_
        by_cases hsh : s < (ℓ + 1) / 2
        · simp only [s, d] at hsh; simp only [hsh, ↓reduceIte]
          have hLt : s * k + i < ((ℓ + 1) / 2) * k := by
            have : (s + 1) * k ≤ ((ℓ + 1) / 2) * k := Nat.mul_le_mul_right k hsh
            calc s * k + i < s * k + k := Nat.add_lt_add_left hik _
              _ = (s + 1) * k := by ring
              _ ≤ ((ℓ + 1) / 2) * k := this
          exact hIn0Sub (hIn.1.symm ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hLt)))
        · simp only [s, d] at hsh; simp only [hsh, ↓reduceIte]
          have hLt : (s - (ℓ + 1) / 2) * k + i < ((ℓ + 1) / 2) * k := by
            have hSub : s - (ℓ + 1) / 2 < (ℓ + 1) / 2 := by omega
            have : (s - (ℓ + 1) / 2 + 1) * k ≤ ((ℓ + 1) / 2) * k := Nat.mul_le_mul_right k hSub
            calc (s - (ℓ + 1) / 2) * k + i < (s - (ℓ + 1) / 2) * k + k := Nat.add_lt_add_left hik _
              _ = (s - (ℓ + 1) / 2 + 1) * k := by ring
              _ ≤ ((ℓ + 1) / 2) * k := this
          exact hIn1Sub (hIn.2.symm ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hLt)))
    · simp only [hik, ↓reduceDIte, i, s, d]
      intro e he; rcases Finset.mem_insert.mp he with rfl | he'
      · exact Finset.mem_union_right _ ((mem_embedModes _ _).mpr (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨⟨s, hs⟩, Finset.mem_univ _, Finset.mem_union_right _
            (Finset.mem_image_of_mem (BundledKruskalMode.colIn _) (Finset.mem_univ _))⟩)))
      · rw [Finset.mem_singleton.mp he']
        refine Finset.mem_union_left _ ?_
        by_cases hsh : s < (ℓ + 1) / 2
        · simp only [s, d] at hsh; simp only [hsh, ↓reduceIte]
          have hi' : (u - off) % (k + m) < k + m := hi
          exact hIn0Sub (hIn.1.symm ▸ Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))))
        · simp only [s, d] at hsh; simp only [hsh, ↓reduceIte]
          have hi' : (u - off) % (k + m) < k + m := hi
          exact hIn1Sub (hIn.2.symm ▸ Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))))
  · simp only [h1, and_true, ↓reduceDIte]
    by_cases h2 : ℓ < 2 * ((ℓ + 1) / 2) ∧ off + ℓ * (k + m) ≤ u ∧ u < off + ℓ * (k + m) + k
    · simp only [h2, and_true, ↓reduceDIte]
      intro e he; rw [Finset.mem_singleton.mp he]
      refine Finset.mem_union_left _ (hIn1Sub (hIn.2.symm ▸ Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_range.mpr ?_))))
      have hc : u - (off + ℓ * (k + m)) < k := by omega
      have h1h : ((ℓ + 1) / 2 - 1 + 1) * k = ((ℓ + 1) / 2) * k := by congr 1; omega
      calc ((ℓ + 1) / 2 - 1) * k + (u - (off + ℓ * (k + m)))
          < ((ℓ + 1) / 2 - 1) * k + k := Nat.add_lt_add_left hc _
        _ = ((ℓ + 1) / 2 - 1 + 1) * k := by ring
        _ = ((ℓ + 1) / 2) * k := h1h
    · simp only [h2, and_true, ↓reduceDIte]
      by_cases h3 : ℓ < 2 * ((ℓ + 1) / 2) ∧ off + ℓ * (k + m) + k ≤ u ∧ u < off + ℓ * (k + m) + 2 * k
      · simp only [h3, and_true, ↓reduceDIte]
        intro e he; rw [Finset.mem_singleton.mp he]
        refine Finset.mem_union_left _ (hOutSub ?_)
        rw [hOut, Finset.mem_union]; refine Or.inr ?_
        simp only [h3.1, ↓reduceIte]
        exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
      · simp only [h3, and_true, ↓reduceDIte]; exact Finset.empty_subset _

/-- Construction of the wired core network for `bundledKruskalMap R ℓ q hq1 k m` (`2 ≤ ℓ`) from
any realization `R_mm` of the batched rectangular matrix multiplication `A_rect`. -/
def kruskalWiredCore {R : Type} [CommRing R] {ℓ q k m p sL sI sR : Nat}
    (hℓ : 2 ≤ ℓ) (hq1 : 1 ≤ q)
    (hpL : p + sL = ((ℓ + 1) / 2) * k) (hpI : p + sI = m) (hpR : p + sR = ((ℓ + 1) / 2) * k)
    (R_mm : (batchBilinearMap ((matMulSocketMap R q q q hq1 hq1 hq1).kroneckerPow p) q hq1 sL sI sR).Realization) :
    HyperTensorNet R ((constModeTyping (BundledKruskalMode ℓ k m) q hq1).extendNat
      (kruskalRectAuxLen q R_mm.auxLen) (kruskalRectAuxLen_pos hq1 R_mm.auxLen_pos)) :=
  let A := bundledKruskalMap R ℓ q hq1 k m
  let A_rect := batchBilinearMap ((matMulSocketMap R q q q hq1 hq1 hq1).kroneckerPow p) q hq1 sL sI sR
  let ι := kruskalRectEmbed (ℓ := ℓ) (k := k) (m := m) (p := p) (sL := sL) (sI := sI) (sR := sR) hℓ hpL hpR
  let hLen := kruskalRectEmbed_len (m := m) (sI := sI) hℓ hq1 hpL hpR R_mm.auxLen_pos
  let D_mm := reindexModesNet R_mm.core ι hLen
  let off := R_mm.core.freshVert
  let h := (ℓ + 1) / 2
  let offPad := off + ℓ * (k + m)
  let coreInc : Nat → Finset (BundledKruskalMode ℓ k m ⊕ Nat) := fun u =>
    if u ∈ D_mm.verts then D_mm.inc u else kruskalWireInc ℓ k m off u
  { verts := D_mm.verts ∪ kruskalWireVerts ℓ k m off
    modes := D_mm.modes ∪ embedModes A.allModes
    boundary := embedModes A.allModes
    inc := coreInc
    boundary_sub := Finset.subset_union_right
    inc_sub u hu := by
      by_cases huD : u ∈ D_mm.verts
      · dsimp only [coreInc]; simp only [huD, ↓reduceIte]
        exact (D_mm.inc_sub u huD).trans Finset.subset_union_left
      · dsimp only [coreInc]; simp only [huD, ↓reduceIte]
        have hSub := kruskalWireInc_sub (R := R) (q := q) (p := p) (sL := sL) (sI := sI) (sR := sR)
          (off := off) hℓ hq1 hpL hpI hpR u
        have hBndSub : (embedModes A_rect.allModes).map ι ⊆ D_mm.modes := by
          change (embedModes A_rect.allModes).map ι ⊆ R_mm.core.modes.map ι
          rw [← R_mm.core_boundary]; exact Finset.map_subset_map.mpr R_mm.core.boundary_sub
        exact hSub.trans (Finset.union_subset_union_left hBndSub)
    inc_outside u hu := by
      have huND : u ∉ D_mm.verts := fun hD => hu (Finset.mem_union_left _ hD)
      have huNW : u ∉ kruskalWireVerts ℓ k m off := fun hW => hu (Finset.mem_union_right _ hW)
      dsimp only [coreInc, kruskalWireInc]; simp only [huND, ↓reduceIte]
      have hNotIn : ¬(off ≤ u ∧ u < off + ℓ * (k + m) + if ℓ < 2 * h then 2 * k else 0) :=
        fun h0 => huNW (Finset.mem_Ico.mpr h0)
      have h1 : ¬(off ≤ u ∧ u < off + ℓ * (k + m)) := fun h0 => hNotIn ⟨h0.1, by omega⟩
      have h2 : ¬(ℓ < 2 * h ∧ offPad ≤ u ∧ u < offPad + k) := fun h0 => by
        apply hNotIn; refine ⟨by omega, ?_⟩; simp only [h0.1, ↓reduceIte]; dsimp only [offPad] at h0; omega
      have h3 : ¬(ℓ < 2 * h ∧ offPad + k ≤ u ∧ u < offPad + 2 * k) := fun h0 => by
        apply hNotIn; refine ⟨by omega, ?_⟩; simp only [h0.1, ↓reduceIte]; dsimp only [offPad] at h0; omega
      dsimp only [h, offPad] at h2 h3
      simp only [h1, h2, h3, ↓reduceDIte]
    nondegenerate e he := by
      rcases Finset.mem_union.mp he with heD | heA
      · obtain ⟨v, hv, hve⟩ := D_mm.nondegenerate e heD
        exact ⟨v, Finset.mem_union_left _ hv, by dsimp only [coreInc]; simp only [hv, ↓reduceIte]; exact hve⟩
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp heA
        cases x with
        | out s c =>
            have heOut : (Sum.inl (BundledKruskalMode.out s c) : BundledKruskalMode ℓ k m ⊕ Nat) ∈ D_mm.modes := by
              have hOut := kruskalRectEmbed_out (R := R) (m := m) (sI := sI) hℓ hq1 hpL hpR
              have hBndSub : (embedModes A_rect.allModes).map ι ⊆ D_mm.modes := by
                change (embedModes A_rect.allModes).map ι ⊆ R_mm.core.modes.map ι
                rw [← R_mm.core_boundary]; exact Finset.map_subset_map.mpr R_mm.core.boundary_sub
              have hOutSub : (embedModes A_rect.outSocket).map ι ⊆ (embedModes A_rect.allModes).map ι :=
                Finset.map_subset_map.mpr (Finset.map_subset_map.mpr Finset.subset_union_right)
              exact hBndSub (hOutSub (hOut.symm ▸ Finset.mem_union_left _
                ((mem_embedModes A.outSocket _).mpr (Finset.mem_biUnion.mpr
                  ⟨s, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ c)⟩))))
            obtain ⟨v, hv, hve⟩ := D_mm.nondegenerate _ heOut
            exact ⟨v, Finset.mem_union_left _ hv, by dsimp only [coreInc]; simp only [hv, ↓reduceIte]; exact hve⟩
        | rowIn s c =>
            have hkm : 0 < k + m := by have := c.2; omega
            let u := off + s.1 * (k + m) + c.1
            have huLt : u < off + ℓ * (k + m) := by
              have h1 : (s.1 + 1) * (k + m) ≤ ℓ * (k + m) := Nat.mul_le_mul_right (k + m) s.2
              have h2 : s.1 * (k + m) + c.1 < (s.1 + 1) * (k + m) := by
                calc s.1 * (k + m) + c.1 < s.1 * (k + m) + (k + m) := Nat.add_lt_add_left (by have := c.2; omega) _
                  _ = (s.1 + 1) * (k + m) := by ring
              omega
            have huND : u ∉ D_mm.verts := fun hD => by have := R_mm.core.lt_freshVert hD; omega
            refine ⟨u, Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), ?_⟩
            dsimp only [coreInc, kruskalWireInc]
            have h1 : off ≤ u ∧ u < off + ℓ * (k + m) := ⟨by omega, huLt⟩
            simp only [huND, ↓reduceIte, h1, and_true, ↓reduceDIte]
            have hSub : u - off = s.1 * (k + m) + c.1 := by omega
            have hDiv : (u - off) / (k + m) = s.1 := by
              rw [hSub, Nat.mul_comm s.1 (k + m), Nat.mul_add_div hkm,
                Nat.div_eq_of_lt (by have := c.2; omega), add_zero]
            have hMod : (u - off) % (k + m) = c.1 := by
              rw [hSub, Nat.mul_comm s.1 (k + m), Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := c.2; omega)]
            have hik : (u - off) % (k + m) < k := by rw [hMod]; exact c.2
            simp only [hik, ↓reduceDIte]
            have hEqM : (⟨(u - off) / (k + m), by rw [hDiv]; exact s.2⟩ : Fin ℓ) = s ∧
                (⟨(u - off) % (k + m), hik⟩ : Fin k) = c := ⟨Fin.ext hDiv, Fin.ext hMod⟩
            rw [hEqM.1, hEqM.2]; exact Finset.mem_insert_self _ _
        | colIn s j =>
            have hkm : 0 < k + m := by have := j.2; omega
            let u := off + s.1 * (k + m) + (k + j.1)
            have huLt : u < off + ℓ * (k + m) := by
              have h1 : (s.1 + 1) * (k + m) ≤ ℓ * (k + m) := Nat.mul_le_mul_right (k + m) s.2
              have h2 : s.1 * (k + m) + (k + j.1) < (s.1 + 1) * (k + m) := by
                calc s.1 * (k + m) + (k + j.1) < s.1 * (k + m) + (k + m) :=
                      Nat.add_lt_add_left (by have := j.2; omega) _
                  _ = (s.1 + 1) * (k + m) := by ring
              omega
            have huND : u ∉ D_mm.verts := fun hD => by have := R_mm.core.lt_freshVert hD; omega
            refine ⟨u, Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), ?_⟩
            dsimp only [coreInc, kruskalWireInc]
            have h1 : off ≤ u ∧ u < off + ℓ * (k + m) := ⟨by omega, huLt⟩
            simp only [huND, ↓reduceIte, h1, and_true, ↓reduceDIte]
            have hSub : u - off = s.1 * (k + m) + (k + j.1) := by omega
            have hDiv : (u - off) / (k + m) = s.1 := by
              rw [hSub, Nat.mul_comm s.1 (k + m), Nat.mul_add_div hkm,
                Nat.div_eq_of_lt (by have := j.2; omega), add_zero]
            have hMod : (u - off) % (k + m) = k + j.1 := by
              rw [hSub, Nat.mul_comm s.1 (k + m), Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := j.2; omega)]
            have hik : ¬((u - off) % (k + m) < k) := by rw [hMod]; omega
            simp only [hik, ↓reduceDIte]
            have hEqM : (⟨(u - off) / (k + m), by rw [hDiv]; exact s.2⟩ : Fin ℓ) = s ∧
                (⟨(u - off) % (k + m) - k, by rw [hMod]; omega⟩ : Fin m) = j :=
              ⟨Fin.ext hDiv, Fin.ext (by
                change (u - off) % (k + m) - k = j.1; rw [hMod]; exact Nat.add_sub_cancel_left k j.1)⟩
            rw [hEqM.1, hEqM.2]; exact Finset.mem_insert_self _ _
    tensor u p_u :=
      if huD : u ∈ D_mm.verts then
        D_mm.tensor u (fun ⟨e, he⟩ => p_u ⟨e, by dsimp only [coreInc]; simp only [huD, ↓reduceIte]; exact he⟩)
      else if h1 : off ≤ u ∧ u < off + ℓ * (k + m) then
        have hkm : 0 < k + m := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at h1; omega
        let d := u - off
        have hd : d < ℓ * (k + m) := by omega
        let s := d / (k + m)
        have hs : s < ℓ := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        let i := d % (k + m)
        have hi : i < k + m := Nat.mod_lt d hkm
        if hik : i < k then
          let e1 : BundledKruskalMode ℓ k m ⊕ Nat := Sum.inl (.rowIn ⟨s, hs⟩ ⟨i, hik⟩)
          let e2 : BundledKruskalMode ℓ k m ⊕ Nat :=
            if s < h then kruskalBLMode (s * k + i) else kruskalCRMode ((s - h) * k + i)
          if (p_u ⟨e1, by
              dsimp only [coreInc, kruskalWireInc]
              simp only [huD, ↓reduceIte, h1, and_true, hik, ↓reduceDIte, i, s, d]
              exact Finset.mem_insert_self _ _⟩).1 =
             (p_u ⟨e2, by
              dsimp only [coreInc, kruskalWireInc]
              simp only [huD, ↓reduceIte, h1, and_true, hik, ↓reduceDIte, i, s, d]
              exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩).1
          then 1 else 0
        else
          let e1 : BundledKruskalMode ℓ k m ⊕ Nat := Sum.inl (.colIn ⟨s, hs⟩ ⟨i - k, by omega⟩)
          let e2 : BundledKruskalMode ℓ k m ⊕ Nat :=
            if s < h then kruskalBIMode (i - k) else kruskalCIMode (i - k)
          if (p_u ⟨e1, by
              dsimp only [coreInc, kruskalWireInc]
              simp only [huD, ↓reduceIte, h1, and_true, hik, ↓reduceDIte, i, s, d]
              exact Finset.mem_insert_self _ _⟩).1 =
             (p_u ⟨e2, by
              dsimp only [coreInc, kruskalWireInc]
              simp only [huD, ↓reduceIte, h1, and_true, hik, ↓reduceDIte, i, s, d]
              exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩).1
          then 1 else 0
      else if h2 : ℓ < 2 * h ∧ offPad ≤ u ∧ u < offPad + k then
        let ePad : BundledKruskalMode ℓ k m ⊕ Nat := kruskalCRMode ((h - 1) * k + (u - offPad))
        if (p_u ⟨ePad, by
            dsimp only [coreInc, kruskalWireInc]; dsimp only [h, offPad] at h2
            simp only [huD, ↓reduceIte, h1, h2, and_true, ↓reduceDIte]
            exact Finset.mem_singleton_self _⟩).1 = 0
        then 1 else 0
      else if h3 : ℓ < 2 * h ∧ offPad + k ≤ u ∧ u < offPad + 2 * k then 1
      else 0 }

end PNP.AKK19KruskalAndCliqueNetworksCore
