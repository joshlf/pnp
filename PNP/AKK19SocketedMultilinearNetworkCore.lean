/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AKK19HypergraphTensorNetworkCore

/-!
# AKK '19 Module 1B: Socketed Multilinear Maps, Amortized Kronecker Cost, & Strassen `(2, 7)`

This module builds on `PNP.AKK19HypergraphTensorNetworkCore` to formalize socketed `ℓ`-linear maps,
network realizations, 3-case socket-aware amortized cost, Amortized Kronecker Submultiplicativity,
low-rank star executions, and the explicit Strassen `(2, 7)` witness over arbitrary `[CommRing R]`,
following Sections 4.5 and 5.1–5.2 of:

- **Per Austrin, Petteri Kaski, & Kaie Kubjas**, *"Tensor Network Complexity of Multilinear Maps"*,
  *10th Innovations in Theoretical Computer Science Conference (ITCS 2019)*, LIPIcs Vol. 124,
  Art. 7, pp. 7:1–7:21 (2019), `https://doi.org/10.4230/LIPIcs.ITCS.2019.7`; full version
  `arXiv:1712.09630v3` (2018), `https://doi.org/10.48550/arXiv.1712.09630`.

## Main Definitions & Verified Results

1. **Socketed `ℓ`-Linear Maps, Realizations, & `[AKK19-E1]` Form Volume (`Section 1`, `Section 4.5`):**
   `SocketedMultilinearMap R J ℓ`, `evalMap`, `[AKK19-E1]` `numSockets`, `Realization`,
   `evalTensor_netWith`, `mapCost`, `inSocket_vol_le_mapCost`, and `mapCost_linearForm_eq_vol`.
2. **3-Case Amortized Cost & Amortized Kronecker Submultiplicativity (`Section 2`, `Thm 1.3 / 5.1`):**
   `amortizedCost`, `kroneckerPow`, `mapCost_kroneckerPow_le` (`c(A^{⊗k}) ≤ a(T_D)^{k-1} c(T_D)`
   on at most `k * |V(D)|` vertices).
3. **Low-Rank Star Realizations & Explicit Strassen `(2, 7)` (`Section 3`, `Cor 5.2`):**
   `MultilinearRankDecomp`, `starRealization`, `mapCost_kroneckerPow_le_of_rank`
   (`c(A^{⊗k}) ≤ max(r, m)^k * min(r, m)`), `matMulSocketMap`, `strassenBilinearDecomp`, and
   `strassen_kroneckerPow_mapCost_le` (`c ≤ 28`, `a ≤ 7`, `c(⟨2, 2, 2⟩^{⊗k}) ≤ 4 * 7^k`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.AKK19SocketedMultilinearNetworkCore

open scoped BigOperators
open PNP.GraphBranchWidthAndTreeWidthCore (BTree)
open PNP.HK71BilinearTensorRankCore (Tensor3 BilinearDecomp HasBilinearDecomp matMulTensor)
open PNP.AKK19HypergraphTensorNetworkCore

/-- Canonical embedding `S ↦ S.map Sum.inl` of base mode sets into `Finset (M ⊕ Nat)`. -/
def embedModes {M : Type} (S : Finset M) : Finset (M ⊕ Nat) :=
  S.map ⟨Sum.inl, Sum.inl_injective⟩

/-- Membership in `embedModes S`. -/
@[simp] theorem mem_embedModes {M : Type} (S : Finset M) (e : M) :
    Sum.inl e ∈ embedModes S ↔ e ∈ S :=
  Finset.mem_map' _

/-- Auxiliary `.inr m` never belongs to `embedModes S`. -/
@[simp] theorem inr_notMem_embedModes {M : Type} (S : Finset M) (m : Nat) :
    Sum.inr m ∉ embedModes S := by
  simp [embedModes]

/-- `embedModes` distributes over union. -/
theorem embedModes_union {M : Type} [DecidableEq M] (S₁ S₂ : Finset M) :
    embedModes (S₁ ∪ S₂) = embedModes S₁ ∪ embedModes S₂ :=
  Finset.map_union _ _

/-- `embedModes` preserves set inclusion. -/
theorem embedModes_mono {M : Type} {S₁ S₂ : Finset M} (h : S₁ ⊆ S₂) :
    embedModes S₁ ⊆ embedModes S₂ :=
  Finset.map_subset_map.mpr h

/-- `embedModes` preserves disjointness. -/
theorem embedModes_disjoint {M : Type} {S₁ S₂ : Finset M} (h : Disjoint S₁ S₂) :
    Disjoint (embedModes S₁) (embedModes S₂) := by
  refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => ?_
  obtain ⟨a, ha₁, rfl⟩ := Finset.mem_map.mp hx₁
  exact Finset.disjoint_left.mp h ha₁ ((mem_embedModes S₂ a).mp hx₂)

/-- `embedModes ∅ = ∅`. -/
@[simp] theorem embedModes_empty {M : Type} : embedModes (∅ : Finset M) = ∅ :=
  Finset.map_empty _

/-- `modeVol` under `J.extendNat` agrees identically with `J.modeVol` on embedded base mode sets. -/
@[simp] theorem modeVol_embedModes {M : Type} (J : ModeTyping M) (auxLen : Nat → Nat)
    (hAux : ∀ m, 1 ≤ auxLen m) (S : Finset M) :
    (J.extendNat auxLen hAux).modeVol (embedModes S) = J.modeVol S := by
  unfold ModeTyping.modeVol embedModes
  rw [Finset.prod_map]
  rfl

/-- Canonical position equivalence `ModePos (J.extendNat auxLen hAux) (embedModes S) ≃ ModePos J S`. -/
def embedModePos {M : Type} (J : ModeTyping M) (auxLen : Nat → Nat)
    (hAux : ∀ m, 1 ≤ auxLen m) {S : Finset M} :
    ModePos (J.extendNat auxLen hAux) (embedModes S) ≃ ModePos J S where
  toFun p e := p ⟨.inl e.1, (mem_embedModes S e.1).mpr e.2⟩
  invFun p e :=
    match h : e.1 with
    | .inl a => p ⟨a, (mem_embedModes S a).mp (h ▸ e.2)⟩
    | .inr m => False.elim (inr_notMem_embedModes S m (h ▸ e.2))
  left_inv p := by
    funext ⟨x, hx⟩
    cases x with
    | inl a => rfl
    | inr m => exact False.elim (inr_notMem_embedModes S m hx)
  right_inv p := by
    funext ⟨a, ha⟩
    rfl

/-- Apply `embedModePos` to a base mode `e : S`. -/
@[simp] theorem embedModePos_apply {M : Type} (J : ModeTyping M) (auxLen : Nat → Nat)
    (hAux : ∀ m, 1 ≤ auxLen m) {S : Finset M}
    (p : ModePos (J.extendNat auxLen hAux) (embedModes S)) (e : S) :
    embedModePos J auxLen hAux p e = p ⟨.inl e.1, (mem_embedModes S e.1).mpr e.2⟩ :=
  rfl

/-- Apply `(embedModePos).symm` at an embedded base mode `.inl a`. -/
@[simp] theorem embedModePos_symm_inl {M : Type} (J : ModeTyping M) (auxLen : Nat → Nat)
    (hAux : ∀ m, 1 ≤ auxLen m) {S : Finset M}
    (p : ModePos J S) (a : M) (ha : Sum.inl a ∈ embedModes S) :
    (embedModePos J auxLen hAux).symm p ⟨.inl a, ha⟩ = p ⟨a, (mem_embedModes S a).mp ha⟩ :=
  rfl

/-- A **socketed `ℓ`-linear map** `A : R^{J(E₁)} × … × R^{J(E_ℓ)} → R^{J(E')}` (`Section 2.2, 4.5`):
consists of `ℓ` pairwise-disjoint input sockets `E₁, …, E_ℓ`, an output socket `E'` disjoint from
all input sockets (`E' = ∅` for `ℓ`-linear forms), and underlying tensor `coeff = T̂(A)`. -/
structure SocketedMultilinearMap (R : Type) {M : Type} [DecidableEq M]
    (J : ModeTyping M) (ℓ : Nat) where
  -- Input mode sockets `E₁, …, E_ℓ`.
  inSockets : Fin ℓ → Finset M
  -- Output mode socket `E'` (`∅` for `ℓ`-linear forms).
  outSocket : Finset M
  -- Distinct input sockets are mode-disjoint.
  pairwise_disjoint_in : ∀ s₁ s₂ : Fin ℓ, s₁ ≠ s₂ → Disjoint (inSockets s₁) (inSockets s₂)
  -- Every input socket is mode-disjoint from `outSocket`.
  disjoint_in_out : ∀ s : Fin ℓ, Disjoint (inSockets s) outSocket
  -- Underlying `(1 + ℓ)`-mode tensor `T̂(A) ∈ R^{J((⋃_s E_s) ∪ E')}`.
  coeff : ModeTensor R J (Finset.univ.biUnion inSockets ∪ outSocket)

/-- Union `E_in = ⋃_{s : Fin ℓ} E_s` of all input sockets of `A`. -/
abbrev SocketedMultilinearMap.inModes {R M : Type} [DecidableEq M] {J : ModeTyping M} {ℓ : Nat}
    (A : SocketedMultilinearMap R J ℓ) : Finset M :=
  Finset.univ.biUnion A.inSockets

/-- Total boundary mode set `E_all = E_in ∪ E'` of `A`. -/
abbrev SocketedMultilinearMap.allModes {R M : Type} [DecidableEq M] {J : ModeTyping M} {ℓ : Nat}
    (A : SocketedMultilinearMap R J ℓ) : Finset M :=
  A.inModes ∪ A.outSocket

/-- Every input socket `A.inSockets s` is contained in `A.inModes`. -/
theorem SocketedMultilinearMap.inSocket_sub_inModes {R M : Type} [DecidableEq M]
    {J : ModeTyping M} {ℓ : Nat} (A : SocketedMultilinearMap R J ℓ) (s : Fin ℓ) :
    A.inSockets s ⊆ A.inModes :=
  Finset.subset_biUnion_of_mem A.inSockets (Finset.mem_univ s)

/-- Every input socket `A.inSockets s` is contained in `A.allModes`. -/
theorem SocketedMultilinearMap.inSocket_sub_allModes {R M : Type} [DecidableEq M]
    {J : ModeTyping M} {ℓ : Nat} (A : SocketedMultilinearMap R J ℓ) (s : Fin ℓ) :
    A.inSockets s ⊆ A.allModes :=
  (A.inSocket_sub_inModes s).trans Finset.subset_union_left

/-- `A.inModes` and `A.outSocket` are disjoint. -/
theorem SocketedMultilinearMap.disjoint_inModes_outSocket {R M : Type} [DecidableEq M]
    {J : ModeTyping M} {ℓ : Nat} (A : SocketedMultilinearMap R J ℓ) :
    Disjoint A.inModes A.outSocket := by
  refine Finset.disjoint_left.mpr fun e heIn heOut => ?_
  obtain ⟨s, _, hes⟩ := Finset.mem_biUnion.mp heIn
  exact Finset.disjoint_left.mp (A.disjoint_in_out s) hes heOut

/-- Multilinear evaluation `A(X^{(1)}, …, X^{(ℓ)}) ∈ R^{J(E')}` of a socketed `ℓ`-linear map `A`. -/
def SocketedMultilinearMap.evalMap {R M : Type} [CommRing R] [DecidableEq M]
    {J : ModeTyping M} {ℓ : Nat} (A : SocketedMultilinearMap R J ℓ)
    (X : ∀ s : Fin ℓ, ModeTensor R J (A.inSockets s)) : ModeTensor R J A.outSocket :=
  fun jOut =>
    ∑ jIn : ModePos J A.inModes,
      A.coeff (gluePos (Finset.Subset.refl A.allModes) jIn jOut) *
        ∏ s : Fin ℓ, X s (resPos (A.inSocket_sub_inModes s) jIn)

/-- **`[AKK19-E1]` Non-Empty Socket Count (`numSockets`):**
counts the non-empty sockets among `E₁, …, E_ℓ` and `E'` (`ℓ` for `ℓ`-linear forms with `E' = ∅`
and non-empty input sockets; `ℓ + 1` when `E'` is also non-empty). -/
def SocketedMultilinearMap.numSockets {R M : Type} [DecidableEq M] {J : ModeTyping M} {ℓ : Nat}
    (A : SocketedMultilinearMap R J ℓ) : Nat :=
  ((Finset.univ : Finset (Fin ℓ)).filter fun s => (A.inSockets s).Nonempty).card +
    if A.outSocket.Nonempty then 1 else 0

/-- For an `ℓ`-linear form (`A.outSocket = ∅`) with non-empty input sockets, `A.numSockets = ℓ`. -/
theorem SocketedMultilinearMap.numSockets_eq_of_form {R M : Type} [DecidableEq M]
    {J : ModeTyping M} {ℓ : Nat} (A : SocketedMultilinearMap R J ℓ)
    (hOut : A.outSocket = ∅) (hIn : ∀ s : Fin ℓ, (A.inSockets s).Nonempty) :
    A.numSockets = ℓ := by
  unfold SocketedMultilinearMap.numSockets
  have hFilt : ((Finset.univ : Finset (Fin ℓ)).filter fun s => (A.inSockets s).Nonempty) =
      Finset.univ := Finset.filter_true_of_mem fun s _ => hIn s
  rw [hFilt, hOut]
  simp [Finset.not_nonempty_empty]

/-- For an `ℓ`-linear map with `A.outSocket.Nonempty` and non-empty input sockets,
`A.numSockets = ℓ + 1`. -/
theorem SocketedMultilinearMap.numSockets_eq_succ_of_outNonempty {R M : Type} [DecidableEq M]
    {J : ModeTyping M} {ℓ : Nat} (A : SocketedMultilinearMap R J ℓ)
    (hOut : A.outSocket.Nonempty) (hIn : ∀ s : Fin ℓ, (A.inSockets s).Nonempty) :
    A.numSockets = ℓ + 1 := by
  unfold SocketedMultilinearMap.numSockets
  have hFilt : ((Finset.univ : Finset (Fin ℓ)).filter fun s => (A.inSockets s).Nonempty) =
      Finset.univ := Finset.filter_true_of_mem fun s _ => hIn s
  rw [hFilt]
  simp [hOut]


/-- Attach `ℓ` fresh socket vertices `core.freshVert + s.1` (`s : Fin ℓ`) carrying input tensors
`X` to a core network `core` with `core.boundary = embedModes A.allModes` (`Section 4.5`). -/
def SocketedMultilinearMap.attachInputs {R M : Type} [CommRing R] [DecidableEq M]
    {J : ModeTyping M} {ℓ : Nat} (A : SocketedMultilinearMap R J ℓ)
    {auxLen : Nat → Nat} {hAux : ∀ m, 1 ≤ auxLen m}
    (core : HyperTensorNet R (J.extendNat auxLen hAux))
    (hB : core.boundary = embedModes A.allModes)
    (X : ∀ s : Fin ℓ, ModeTensor R J (A.inSockets s)) :
    HyperTensorNet R (J.extendNat auxLen hAux) :=
  let base := core.freshVert
  let sockSet : Finset Nat := (Finset.univ : Finset (Fin ℓ)).image fun s => base + s.1
  let verts' : Finset Nat := core.verts ∪ sockSet
  let inc' : Nat → Finset (M ⊕ Nat) := fun v =>
    if v ∈ core.verts then core.inc v
    else if hs : base ≤ v ∧ v - base < ℓ then embedModes (A.inSockets ⟨v - base, hs.2⟩)
    else ∅
  have hAllSub : embedModes A.allModes ⊆ core.modes := hB ▸ core.boundary_sub
  have hBndSub : embedModes A.outSocket ⊆ core.modes :=
    (embedModes_mono Finset.subset_union_right).trans hAllSub
  have hIncSub : ∀ v ∈ verts', inc' v ⊆ core.modes := by
    intro v hv
    dsimp only [inc']
    by_cases hvc : v ∈ core.verts
    · simp only [hvc, ↓reduceIte]; exact core.inc_sub v hvc
    · simp only [hvc, ↓reduceIte]
      split_ifs with hs
      · exact (embedModes_mono (A.inSocket_sub_allModes _)).trans hAllSub
      · exact Finset.empty_subset _
  have hIncOut : ∀ v ∉ verts', inc' v = ∅ := by
    intro v hv
    have hnc : v ∉ core.verts := fun h => hv (Finset.mem_union_left _ h)
    have hns : ¬(base ≤ v ∧ v - base < ℓ) := by
      rintro ⟨h1, h2⟩
      apply hv
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨v - base, h2⟩, Finset.mem_univ _, ?_⟩)
      dsimp only; omega
    dsimp only [inc']
    simp only [hnc, hns, ↓reduceIte, ↓reduceDIte]
  have hNondeg : ∀ e ∈ core.modes, ∃ v ∈ verts', e ∈ inc' v := by
    intro e he
    obtain ⟨u, hu, hi⟩ := core.nondegenerate e he
    refine ⟨u, Finset.mem_union_left _ hu, ?_⟩
    dsimp only [inc']; simp only [hu, ↓reduceIte]; exact hi
  { verts := verts'
    modes := core.modes
    boundary := embedModes A.outSocket
    inc := inc'
    boundary_sub := hBndSub
    inc_sub := hIncSub
    inc_outside := hIncOut
    nondegenerate := hNondeg
    tensor := fun v p =>
      if hv : v ∈ core.verts then
        core.tensor v (resPos (by dsimp only [inc']; simp only [hv, ↓reduceIte]; exact Finset.Subset.refl _) p)
      else if hs : base ≤ v ∧ v - base < ℓ then
        X ⟨v - base, hs.2⟩ (embedModePos J auxLen hAux
          (resPos (by dsimp only [inc']; simp only [hv, hs, ↓reduceIte, ↓reduceDIte]; exact Finset.Subset.refl _) p))
      else
        0 }

/-- A **tensor network realization** `R_A ∈ D(A)` of a socketed `ℓ`-linear map `A` (`Section 4.5`):
packages an auxiliary mode length assignment `auxLen` and a nonempty core network `core` with
`B(core) = E_all` and `T(core) = T̂(A)`. -/
structure SocketedMultilinearMap.Realization {R M : Type} [CommRing R] [DecidableEq M]
    {J : ModeTyping M} {ℓ : Nat} (A : SocketedMultilinearMap R J ℓ) where
  -- Auxiliary internal mode lengths `≥ 1`.
  auxLen : Nat → Nat
  -- Positivity of auxiliary mode lengths.
  auxLen_pos : ∀ m : Nat, 1 ≤ auxLen m
  -- Non-socket core network `D*`.
  core : HyperTensorNet R (J.extendNat auxLen auxLen_pos)
  -- `D*` has at least one vertex.
  core_nonempty : core.verts.Nonempty
  -- `B(D*) = embedModes A.allModes`.
  core_boundary : core.boundary = embedModes A.allModes
  -- `T(D*) = T̂(A)` across all boundary positions.
  core_eval : ∀ j : ModePos J A.allModes,
    core.evalTensor ((equivPosOfEq core_boundary).symm
      ((embedModePos J auxLen auxLen_pos).symm j)) = A.coeff j

/-- Input-loaded realization network `D(X)` obtained by attaching input tensors `X` to `R_A.core`. -/
def SocketedMultilinearMap.Realization.netWith {R M : Type} [CommRing R] [DecidableEq M]
    {J : ModeTyping M} {ℓ : Nat} {A : SocketedMultilinearMap R J ℓ}
    (R_A : A.Realization) (X : ∀ s : Fin ℓ, ModeTensor R J (A.inSockets s)) :
    HyperTensorNet R (J.extendNat R_A.auxLen R_A.auxLen_pos) :=
  A.attachInputs R_A.core R_A.core_boundary X

/-- Underlying cost-reference realization network `D = R_A.netWith 0`. -/
def SocketedMultilinearMap.Realization.net {R M : Type} [CommRing R] [DecidableEq M]
    {J : ModeTyping M} {ℓ : Nat} {A : SocketedMultilinearMap R J ℓ}
    (R_A : A.Realization) :
    HyperTensorNet R (J.extendNat R_A.auxLen R_A.auxLen_pos) :=
  R_A.netWith (fun _ _ => 0)

/-- Identifier `core.freshVert + s.1` of the `s`-th socket vertex in `R_A.net`. -/
abbrev SocketedMultilinearMap.Realization.sockVert {R M : Type} [CommRing R] [DecidableEq M]
    {J : ModeTyping M} {ℓ : Nat} {A : SocketedMultilinearMap R J ℓ}
    (R_A : A.Realization) (s : Fin ℓ) : Nat :=
  R_A.core.freshVert + s.1

/-- Set of all `ℓ` socket vertices in `R_A.net`. -/
def SocketedMultilinearMap.Realization.sockVertSet {R M : Type} [CommRing R] [DecidableEq M]
    {J : ModeTyping M} {ℓ : Nat} {A : SocketedMultilinearMap R J ℓ}
    (R_A : A.Realization) : Finset Nat :=
  (Finset.univ : Finset (Fin ℓ)).image R_A.sockVert

/-- `R_A.core.verts` and `R_A.sockVertSet` are disjoint. -/
theorem SocketedMultilinearMap.Realization.disjoint_core_sockVertSet {R M : Type} [CommRing R]
    [DecidableEq M] {J : ModeTyping M} {ℓ : Nat} {A : SocketedMultilinearMap R J ℓ}
    (R_A : A.Realization) : Disjoint R_A.core.verts R_A.sockVertSet := by
  refine Finset.disjoint_left.mpr fun u hu hsock => ?_
  obtain ⟨s, _, heq⟩ := Finset.mem_image.mp hsock
  have hlt := R_A.core.lt_freshVert hu
  dsimp only [SocketedMultilinearMap.Realization.sockVert] at heq
  omega

/-- `R_A.sockVert` is injective on `Fin ℓ`. -/
theorem SocketedMultilinearMap.Realization.sockVert_injective {R M : Type} [CommRing R]
    [DecidableEq M] {J : ModeTyping M} {ℓ : Nat} {A : SocketedMultilinearMap R J ℓ}
    (R_A : A.Realization) : Function.Injective R_A.sockVert := by
  intro s₁ s₂ heq
  dsimp only [SocketedMultilinearMap.Realization.sockVert] at heq
  exact Fin.ext (by omega)

/-- Exact vertex-count formula `|(R_A.netWith X).verts| = |R_A.core.verts| + ℓ`. -/
theorem SocketedMultilinearMap.Realization.netWith_verts_card {R M : Type} [CommRing R]
    [DecidableEq M] {J : ModeTyping M} {ℓ : Nat} {A : SocketedMultilinearMap R J ℓ}
    (R_A : A.Realization) (X : ∀ s : Fin ℓ, ModeTensor R J (A.inSockets s)) :
    (R_A.netWith X).verts.card = R_A.core.verts.card + ℓ := by
  change (R_A.core.verts ∪ R_A.sockVertSet).card = R_A.core.verts.card + ℓ
  rw [Finset.card_union_of_disjoint R_A.disjoint_core_sockVertSet,
    SocketedMultilinearMap.Realization.sockVertSet,
    Finset.card_image_of_injective _ R_A.sockVert_injective, Finset.card_univ, Fintype.card_fin]

/-- `(R_A.netWith X).verts` is always nonempty. -/
theorem SocketedMultilinearMap.Realization.netWith_verts_nonempty {R M : Type} [CommRing R]
    [DecidableEq M] {J : ModeTyping M} {ℓ : Nat} {A : SocketedMultilinearMap R J ℓ}
    (R_A : A.Realization) (X : ∀ s : Fin ℓ, ModeTensor R J (A.inSockets s)) :
    (R_A.netWith X).verts.Nonempty :=
  R_A.core_nonempty.mono Finset.subset_union_left

/-- Incident modes of socket vertex `R_A.sockVert s` in `R_A.netWith X`. -/
@[simp] theorem SocketedMultilinearMap.Realization.netWith_inc_sockVert {R M : Type}
    [CommRing R] [DecidableEq M] {J : ModeTyping M} {ℓ : Nat} {A : SocketedMultilinearMap R J ℓ}
    (R_A : A.Realization) (X : ∀ s : Fin ℓ, ModeTensor R J (A.inSockets s)) (s : Fin ℓ) :
    (R_A.netWith X).inc (R_A.sockVert s) = embedModes (A.inSockets s) := by
  have hsNot : R_A.core.freshVert + s.1 ∉ R_A.core.verts := fun h => by
    have := R_A.core.lt_freshVert h; omega
  have hcond : R_A.core.freshVert ≤ R_A.core.freshVert + s.1 ∧
      (R_A.core.freshVert + s.1) - R_A.core.freshVert < ℓ := ⟨by omega, by omega⟩
  have hIdx : (⟨(R_A.core.freshVert + s.1) - R_A.core.freshVert, hcond.2⟩ : Fin ℓ) = s :=
    Fin.ext (by dsimp; omega)
  dsimp only [SocketedMultilinearMap.Realization.netWith, SocketedMultilinearMap.attachInputs,
    SocketedMultilinearMap.Realization.sockVert]
  simp only [hsNot, hcond, and_self, ↓reduceIte, ↓reduceDIte, hIdx]

/-- Execution cost of `R_A.netWith X` is completely independent of the input tensors `X`. -/
theorem SocketedMultilinearMap.Realization.netWith_netCost_eq {R M : Type} [CommRing R]
    [DecidableEq M] {J : ModeTyping M} {ℓ : Nat} {A : SocketedMultilinearMap R J ℓ}
    (R_A : A.Realization) (X : ∀ s : Fin ℓ, ModeTensor R J (A.inSockets s)) :
    (R_A.netWith X).netCost = R_A.net.netCost := by
  have hIso1 : DiagramIso (R_A.netWith X) R_A.net id :=
    { inj := fun _ _ _ _ h => h
      verts_eq := by rw [Finset.image_id]; rfl
      modes_eq := rfl
      boundary_eq := rfl
      inc_eq := fun _ _ => rfl }
  have hIso2 : DiagramIso R_A.net (R_A.netWith X) id :=
    { inj := fun _ _ _ _ h => h
      verts_eq := by rw [Finset.image_id]; rfl
      modes_eq := rfl
      boundary_eq := rfl
      inc_eq := fun _ _ => rfl }
  apply le_antisymm
  · obtain ⟨E, hE⟩ := R_A.net.exists_minCost_exec (R_A.netWith_verts_nonempty _)
    obtain ⟨E', hE', _, _⟩ := hIso1.pullbackExec E
    exact le_trans ((R_A.netWith X).netCost_le_of_exec (R_A.netWith_verts_nonempty X) E')
      (hE'.trans hE).le
  · obtain ⟨E, hE⟩ := (R_A.netWith X).exists_minCost_exec (R_A.netWith_verts_nonempty X)
    obtain ⟨E', hE', _, _⟩ := hIso2.pullbackExec E
    exact le_trans (R_A.net.netCost_le_of_exec (R_A.netWith_verts_nonempty _) E')
      (hE'.trans hE).le

/-- If `R_A.core` is loopless, then `R_A.netWith X` (and `R_A.net`) is automatically loopless. -/
theorem SocketedMultilinearMap.Realization.isLoopless_netWith {R M : Type} [CommRing R]
    [DecidableEq M] {J : ModeTyping M} {ℓ : Nat} {A : SocketedMultilinearMap R J ℓ}
    (R_A : A.Realization) (hLoop : R_A.core.IsLoopless)
    (X : ∀ s : Fin ℓ, ModeTensor R J (A.inSockets s)) :
    (R_A.netWith X).IsLoopless := by
  intro e ⟨he_m, he_nb, hcard⟩
  by_cases heB : e ∈ R_A.core.boundary
  · rw [R_A.core_boundary, SocketedMultilinearMap.allModes, embedModes_union] at heB
    rcases Finset.mem_union.mp heB with heIn | heOut
    · obtain ⟨a, haIn, haEq⟩ := Finset.mem_map.mp heIn
      change Sum.inl a = e at haEq
      subst haEq
      obtain ⟨s, _, has⟩ := Finset.mem_biUnion.mp haIn
      obtain ⟨u, huCore, hui⟩ := R_A.core.nondegenerate (.inl a) he_m
      have huIn : u ∈ (R_A.netWith X).incVerts (.inl a) := by
        rw [HyperTensorNet.mem_incVerts]
        refine ⟨Finset.mem_union_left _ huCore, ?_⟩
        dsimp only [SocketedMultilinearMap.Realization.netWith, SocketedMultilinearMap.attachInputs]
        simp only [huCore, ↓reduceIte]; exact hui
      have hsNotCore : R_A.sockVert s ∉ R_A.core.verts :=
        Finset.disjoint_right.mp R_A.disjoint_core_sockVertSet
          (Finset.mem_image_of_mem _ (Finset.mem_univ s))
      have hsIn : R_A.sockVert s ∈ (R_A.netWith X).incVerts (.inl a) := by
        rw [HyperTensorNet.mem_incVerts, R_A.netWith_inc_sockVert X s, mem_embedModes]
        exact ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ s)), has⟩
      have hne_us : u ≠ R_A.sockVert s := fun h => hsNotCore (h ▸ huCore)
      have h2 : 2 ≤ ((R_A.netWith X).incVerts (.inl a)).card :=
        Finset.one_lt_card.mpr ⟨u, huIn, R_A.sockVert s, hsIn, hne_us⟩
      exact absurd hcard (by omega)
    · exact he_nb heOut
  · have hEqV : (R_A.netWith X).incVerts e = R_A.core.incVerts e := by
      ext v
      simp only [HyperTensorNet.mem_incVerts]
      constructor
      · rintro ⟨hv, hvi⟩
        by_cases hvc : v ∈ R_A.core.verts
        · dsimp only [SocketedMultilinearMap.Realization.netWith,
            SocketedMultilinearMap.attachInputs] at hvi
          simp only [hvc, ↓reduceIte] at hvi
          exact ⟨hvc, hvi⟩
        · dsimp only [SocketedMultilinearMap.Realization.netWith,
            SocketedMultilinearMap.attachInputs] at hvi
          simp only [hvc, ↓reduceIte] at hvi
          split_ifs at hvi with hs
          · have hsub : embedModes (A.inSockets ⟨v - R_A.core.freshVert, hs.2⟩) ⊆
                R_A.core.boundary := by
              rw [R_A.core_boundary]
              exact embedModes_mono (A.inSocket_sub_allModes _)
            exact False.elim (heB (hsub hvi))
          · exact False.elim (Finset.notMem_empty e hvi)
      · rintro ⟨hvc, hvi⟩
        refine ⟨Finset.mem_union_left _ hvc, ?_⟩
        dsimp only [SocketedMultilinearMap.Realization.netWith, SocketedMultilinearMap.attachInputs]
        simp only [hvc, ↓reduceIte]; exact hvi
    rw [hEqV] at hcard
    exact hLoop e ⟨he_m, heB, hcard⟩

/-- **Realization Semantics (`evalTensor_netWith`):**
evaluating the input-loaded network `R_A.netWith X` computes `A.evalMap X` across all output
positions (`Section 4.5`, `T(D) = A(X^{(1)}, …, X^{(ℓ)})`). -/
theorem SocketedMultilinearMap.Realization.evalTensor_netWith {R M : Type} [CommRing R]
    [DecidableEq M] {J : ModeTyping M} {ℓ : Nat} {A : SocketedMultilinearMap R J ℓ}
    (R_A : A.Realization) (X : ∀ s : Fin ℓ, ModeTensor R J (A.inSockets s))
    (jOut : ModePos (J.extendNat R_A.auxLen R_A.auxLen_pos) (embedModes A.outSocket)) :
    (R_A.netWith X).evalTensor jOut =
      A.evalMap X (embedModePos J R_A.auxLen R_A.auxLen_pos jOut) := by
  let J' := J.extendNat R_A.auxLen R_A.auxLen_pos
  let Ecore := R_A.core.modes \ R_A.core.boundary
  let Ein' := embedModes A.inModes
  let Eout' := embedModes A.outSocket
  have hInSubCore : Ein' ⊆ R_A.core.boundary := by
    rw [R_A.core_boundary, SocketedMultilinearMap.allModes, embedModes_union]
    exact Finset.subset_union_left
  have hDisjSplit : Disjoint Ecore Ein' :=
    Finset.disjoint_left.mpr fun e he heIn => (Finset.mem_sdiff.mp he).2 (hInSubCore heIn)
  have hDisjInOut' : Disjoint Ein' Eout' := embedModes_disjoint A.disjoint_inModes_outSocket
  have hUnionSplit : Ecore ∪ Ein' = R_A.core.modes \ Eout' := by
    ext e
    simp only [Ecore, Ein', Eout', Finset.mem_union, Finset.mem_sdiff, R_A.core_boundary,
      SocketedMultilinearMap.allModes, embedModes_union]
    constructor
    · rintro (⟨hm, hnb⟩ | heIn)
      · exact ⟨hm, fun h => hnb (Or.inr h)⟩
      · exact ⟨R_A.core.boundary_sub (R_A.core_boundary ▸
          (embedModes_union A.inModes A.outSocket ▸ Finset.mem_union_left _ heIn)),
          Finset.disjoint_left.mp hDisjInOut' heIn⟩
    · rintro ⟨hm, hnout⟩
      by_cases hin : e ∈ embedModes A.inModes
      · exact Or.inr hin
      · exact Or.inl ⟨hm, fun h => h.elim hin hnout⟩
  let eqSplit : ModePos J' Ecore × ModePos J' Ein' ≃ ModePos J' (R_A.core.modes \ Eout') :=
    (mergeDisjointPos hDisjSplit).trans (equivPosOfEq hUnionSplit)
  change (∑ j : ModePos J' (R_A.core.modes \ Eout'),
      ∏ v ∈ R_A.core.verts ∪ R_A.sockVertSet,
        (R_A.netWith X).tensor v (gluePos ((R_A.netWith X).inc_sub_boundary_union_sdiff v) jOut j)) = _
  rw [← Equiv.sum_comp eqSplit, Fintype.sum_prod_type, Finset.sum_comm]
  unfold SocketedMultilinearMap.evalMap
  rw [← Equiv.sum_comp (embedModePos J R_A.auxLen R_A.auxLen_pos (S := A.inModes))]
  refine Finset.sum_congr rfl fun jIn' _ => ?_
  let jIn : ModePos J A.inModes := embedModePos J R_A.auxLen R_A.auxLen_pos jIn'
  let jOut₀ : ModePos J A.outSocket := embedModePos J R_A.auxLen R_A.auxLen_pos jOut
  let jAll : ModePos J A.allModes := gluePos (Finset.Subset.refl A.allModes) jIn jOut₀
  let jBnd : ModePos J' R_A.core.boundary :=
    (equivPosOfEq R_A.core_boundary).symm ((embedModePos J R_A.auxLen R_A.auxLen_pos).symm jAll)
  have hEach : ∀ jCore : ModePos J' Ecore,
      (∏ v ∈ R_A.core.verts ∪ R_A.sockVertSet,
          (R_A.netWith X).tensor v
            (gluePos ((R_A.netWith X).inc_sub_boundary_union_sdiff v) jOut (eqSplit (jCore, jIn')))) =
        (∏ u ∈ R_A.core.verts,
            R_A.core.tensor u (gluePos (R_A.core.inc_sub_boundary_union_sdiff u) jBnd jCore)) *
          ∏ s : Fin ℓ, X s (resPos (A.inSocket_sub_inModes s) jIn) := by
    intro jCore
    rw [Finset.prod_union R_A.disjoint_core_sockVertSet]
    congr 1
    · rw [← Finset.prod_attach R_A.core.verts]
      conv_rhs => rw [← Finset.prod_attach R_A.core.verts]
      refine Finset.prod_congr rfl fun ⟨u, hu⟩ _ => ?_
      dsimp only [SocketedMultilinearMap.Realization.netWith, SocketedMultilinearMap.attachInputs]
      simp only [hu, ↓reduceDIte]
      congr 1
      funext ⟨e, he⟩
      by_cases heB : e ∈ R_A.core.boundary
      · have heAll : e ∈ embedModes A.allModes := R_A.core_boundary ▸ heB
        obtain ⟨a, haAll, haEq⟩ := Finset.mem_map.mp heAll
        change Sum.inl a = e at haEq
        subst haEq
        rcases Finset.mem_union.mp haAll with haIn | haOut
        · have hnout : Sum.inl a ∉ embedModes A.outSocket :=
            Finset.disjoint_left.mp hDisjInOut' ((mem_embedModes A.inModes a).mpr haIn)
          have hncore : Sum.inl a ∉ R_A.core.modes \ R_A.core.boundary :=
            fun h => (Finset.mem_sdiff.mp h).2 heB
          have haAll' : Sum.inl a ∈ embedModes A.allModes :=
            (mem_embedModes A.allModes a).mpr (Finset.mem_union_left _ haIn)
          dsimp only [eqSplit, Eout', Ecore, Ein', jBnd, jAll, jIn]
          simp only [resPos, gluePos, hnout, heB, hncore, ↓reduceDIte,
            Equiv.trans_apply, equivPosOfEq, mergeDisjointPos, Equiv.coe_fn_mk,
            Equiv.coe_fn_symm_mk, haAll', embedModePos_symm_inl, haIn, embedModePos_apply]
        · have hout' : Sum.inl a ∈ embedModes A.outSocket := (mem_embedModes A.outSocket a).mpr haOut
          have hnin : a ∉ A.inModes :=
            Finset.disjoint_right.mp A.disjoint_inModes_outSocket haOut
          have haAll' : Sum.inl a ∈ embedModes A.allModes :=
            (mem_embedModes A.allModes a).mpr (Finset.mem_union_right _ haOut)
          dsimp only [Eout', jBnd, jAll, jOut₀]
          simp only [resPos, gluePos, hout', heB, ↓reduceDIte, equivPosOfEq,
            Equiv.coe_fn_symm_mk, haAll', embedModePos_symm_inl, hnin, embedModePos_apply]
      · have heCore : e ∈ R_A.core.modes \ R_A.core.boundary :=
          Finset.mem_sdiff.mpr ⟨R_A.core.inc_sub u hu he, heB⟩
        have hnout : e ∉ embedModes A.outSocket := fun h =>
          heB (R_A.core_boundary ▸ (embedModes_mono Finset.subset_union_right h))
        dsimp only [eqSplit, Eout', Ecore, Ein']
        simp only [resPos, gluePos, hnout, heB, heCore, ↓reduceDIte,
          Equiv.trans_apply, equivPosOfEq, mergeDisjointPos, Equiv.coe_fn_mk]
    · rw [SocketedMultilinearMap.Realization.sockVertSet,
        Finset.prod_image (fun s₁ _ s₂ _ h => R_A.sockVert_injective h)]
      refine Finset.prod_congr rfl fun s _ => ?_
      have hsNot : R_A.sockVert s ∉ R_A.core.verts :=
        Finset.disjoint_right.mp R_A.disjoint_core_sockVertSet
          (Finset.mem_image_of_mem _ (Finset.mem_univ s))
      have hcond : R_A.core.freshVert ≤ R_A.sockVert s ∧
          R_A.sockVert s - R_A.core.freshVert < ℓ := by
        dsimp only [SocketedMultilinearMap.Realization.sockVert]; exact ⟨by omega, by omega⟩
      have hIdx : (⟨R_A.sockVert s - R_A.core.freshVert, hcond.2⟩ : Fin ℓ) = s := by
        dsimp only [SocketedMultilinearMap.Realization.sockVert]; exact Fin.ext (by dsimp; omega)
      dsimp only [SocketedMultilinearMap.Realization.netWith, SocketedMultilinearMap.attachInputs]
      simp only [hsNot, hcond, and_self, ↓reduceDIte]
      have hEqX : ∀ (s₁ s₂ : Fin ℓ) (_ : s₁ = s₂)
          (p₁ : ModePos J (A.inSockets s₁)) (p₂ : ModePos J (A.inSockets s₂)),
          (∀ (a : M) (ha₁ : a ∈ A.inSockets s₁) (ha₂ : a ∈ A.inSockets s₂),
            p₁ ⟨a, ha₁⟩ = p₂ ⟨a, ha₂⟩) → X s₁ p₁ = X s₂ p₂ := by
        rintro s₀ _ rfl p₁ p₂ hp; congr 1; funext ⟨a, ha⟩; exact hp a ha ha
      refine hEqX _ s hIdx _ _ fun a ha₁ ha₂ => ?_
      have haIn : Sum.inl a ∈ embedModes A.inModes :=
        (mem_embedModes A.inModes a).mpr (A.inSocket_sub_inModes s ha₂)
      have hnout : Sum.inl a ∉ embedModes A.outSocket := Finset.disjoint_left.mp hDisjInOut' haIn
      have hncore : Sum.inl a ∉ R_A.core.modes \ R_A.core.boundary :=
        Finset.disjoint_right.mp hDisjSplit haIn
      dsimp only [eqSplit, Eout', Ecore, Ein', jIn]
      simp only [embedModePos_apply, resPos, gluePos, hnout, hncore, ↓reduceDIte,
        Equiv.trans_apply, equivPosOfEq, mergeDisjointPos, Equiv.coe_fn_mk]
      rfl
  simp_rw [hEach]
  rw [← Finset.sum_mul, ← R_A.core_eval jAll]
  rfl

/-- Intrinsic execution cost `c(R_A) = c(R_A.net)` of a realization `R_A`. -/
noncomputable def SocketedMultilinearMap.Realization.cost {R M : Type} [CommRing R]
    [DecidableEq M] {J : ModeTyping M} {ℓ : Nat} {A : SocketedMultilinearMap R J ℓ}
    (R_A : A.Realization) : Nat :=
  R_A.net.netCost

/-- Canonical 1-core-vertex realization of any `SocketedMultilinearMap R J ℓ` (`Section 4.5`). -/
def SocketedMultilinearMap.canonicalRealization {R M : Type} [CommRing R] [DecidableEq M]
    {J : ModeTyping M} {ℓ : Nat} (A : SocketedMultilinearMap R J ℓ) : A.Realization :=
  let auxLen : Nat → Nat := fun _ => 1
  let hAux : ∀ m, 1 ≤ auxLen m := fun _ => le_rfl
  let E := embedModes A.allModes
  let core : HyperTensorNet R (J.extendNat auxLen hAux) :=
    { verts := {0}
      modes := E
      boundary := E
      inc := fun v => if v = 0 then E else ∅
      boundary_sub := Finset.Subset.refl E
      inc_sub := fun v hv => by
        rw [Finset.mem_singleton.mp hv]; simp
      inc_outside := fun v hv => by
        have hne : v ≠ 0 := Finset.notMem_singleton.mp hv
        simp [hne]
      nondegenerate := fun e he => ⟨0, Finset.mem_singleton_self 0, by simpa using he⟩
      tensor := fun v p =>
        if hv : v = 0 then
          A.coeff (embedModePos J auxLen hAux (resPos (by dsimp only [E]; simp [hv]) p))
        else
          0 }
  { auxLen := auxLen
    auxLen_pos := hAux
    core := core
    core_nonempty := ⟨0, Finset.mem_singleton_self 0⟩
    core_boundary := rfl
    core_eval := fun j => by
      unfold HyperTensorNet.evalTensor
      have hEmpty : core.modes \ core.boundary = ∅ := Finset.sdiff_self E
      let j₀ : ModePos (J.extendNat auxLen hAux) (core.modes \ core.boundary) :=
        (equivPosOfEq hEmpty).symm (emptyModePos _)
      rw [Finset.sum_eq_single j₀]
      · dsimp only [core]
        simp only [Finset.prod_singleton, ↓reduceDIte]
        congr 1
        funext ⟨a, ha⟩
        have haE : Sum.inl a ∈ E := (mem_embedModes A.allModes a).mpr ha
        simp only [embedModePos_apply, embedModePos_symm_inl, resPos, gluePos,
          equivPosOfEq, Equiv.coe_fn_symm_mk, haE, ↓reduceDIte]
      · intro j' _ hne
        refine absurd ?_ hne
        apply (equivPosOfEq hEmpty).injective
        rw [Equiv.apply_symm_apply]
        exact modePos_empty_eq _ _
      · intro h; exact absurd (Finset.mem_univ _) h }

/-- **Intrinsic Tensor-Network Map Cost `c(A)` (`mapCost`, `Section 4.5`):**
minimum execution cost `R_A.cost` over all realizations `R_A : A.Realization`. -/
noncomputable def SocketedMultilinearMap.mapCost {R M : Type} [CommRing R] [DecidableEq M]
    {J : ModeTyping M} {ℓ : Nat} (A : SocketedMultilinearMap R J ℓ) : Nat := by
  classical
  exact Nat.find (show ∃ c : Nat, ∃ R_A : A.Realization, R_A.cost ≤ c from
    ⟨A.canonicalRealization.cost, A.canonicalRealization, le_rfl⟩)

/-- `A.mapCost ≤ R_A.cost` for every realization `R_A` of `A`. -/
theorem SocketedMultilinearMap.mapCost_le_of_realization {R M : Type} [CommRing R]
    [DecidableEq M] {J : ModeTyping M} {ℓ : Nat} (A : SocketedMultilinearMap R J ℓ)
    (R_A : A.Realization) : A.mapCost ≤ R_A.cost := by
  classical
  exact Nat.find_min' _ ⟨R_A, le_rfl⟩

/-- Every `A` admits a minimum-cost realization `R_A` achieving `R_A.cost = A.mapCost`. -/
theorem SocketedMultilinearMap.exists_minCost_realization {R M : Type} [CommRing R]
    [DecidableEq M] {J : ModeTyping M} {ℓ : Nat} (A : SocketedMultilinearMap R J ℓ) :
    ∃ R_A : A.Realization, R_A.cost = A.mapCost := by
  classical
  obtain ⟨R_A, hle⟩ := Nat.find_spec (show ∃ c : Nat, ∃ R_A : A.Realization, R_A.cost ≤ c from
    ⟨A.canonicalRealization.cost, A.canonicalRealization, le_rfl⟩)
  exact ⟨R_A, le_antisymm hle (A.mapCost_le_of_realization R_A)⟩

/-- **Input-Socket Volume Lower Bound (`inSocket_vol_le_mapCost`):**
over **every** `[CommRing R]`, `J.modeVol (A.inSockets s) ≤ A.mapCost` for every input socket
`s : Fin ℓ` (via `inc_vol_le_exec_cost` applied to `R_A.sockVert s`). -/
theorem SocketedMultilinearMap.inSocket_vol_le_mapCost {R M : Type} [CommRing R]
    [DecidableEq M] {J : ModeTyping M} {ℓ : Nat} (A : SocketedMultilinearMap R J ℓ) (s : Fin ℓ) :
    J.modeVol (A.inSockets s) ≤ A.mapCost := by
  obtain ⟨R_A, hCost⟩ := A.exists_minCost_realization
  rw [← hCost]
  obtain ⟨E, hECost⟩ := R_A.net.exists_minCost_exec (R_A.netWith_verts_nonempty _)
  change _ ≤ R_A.net.netCost
  rw [← hECost]
  have hCard2 : 2 ≤ R_A.net.verts.card := by
    rw [SocketedMultilinearMap.Realization.net, R_A.netWith_verts_card]
    have h1 : 1 ≤ R_A.core.verts.card := Finset.card_pos.mpr R_A.core_nonempty
    have hs : s.1 < ℓ := s.2
    omega
  have hsMem : R_A.sockVert s ∈ R_A.net.verts :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ s))
  have hLe := R_A.net.inc_vol_le_exec_cost E hCard2 (R_A.sockVert s) hsMem
  have hInc : R_A.net.inc (R_A.sockVert s) = embedModes (A.inSockets s) :=
    R_A.netWith_inc_sockVert _ s
  rwa [hInc, modeVol_embedModes] at hLe

/-- **`[AKK19-E1]` Direct `ℓ = 1` Linear-Form Cost Identity (`mapCost_linearForm_eq_vol`):**
for every `1`-linear form `A : SocketedMultilinearMap R J 1` with `A.outSocket = ∅` over any
`[CommRing R]` (`numSockets A = 1`, outside the `numSockets A ≥ 2` scope of `Theorem 1.4`),
`A.mapCost = J.modeVol (A.inSockets 0)`. -/
theorem SocketedMultilinearMap.mapCost_linearForm_eq_vol {R M : Type} [CommRing R]
    [DecidableEq M] {J : ModeTyping M} (A : SocketedMultilinearMap R J 1)
    (hOut : A.outSocket = ∅) :
    A.mapCost = J.modeVol (A.inSockets 0) := by
  apply le_antisymm
  · refine le_trans (A.mapCost_le_of_realization A.canonicalRealization) ?_
    let D := A.canonicalRealization.net
    have hCard2 : 2 ≤ D.verts.card := by
      have hc := A.canonicalRealization.netWith_verts_card (fun _ _ => 0)
      change D.verts.card = 1 + 1 at hc
      omega
    obtain ⟨hc1, hl1⟩ := D.contractSubset_all_single_loopless
    let E : NetExec D := .step D.verts (Finset.Subset.refl _) (Or.inl hCard2) (.done hc1 hl1)
    refine le_trans (D.netCost_le_of_exec (A.canonicalRealization.netWith_verts_nonempty _) E) ?_
    dsimp only [E, NetExec.cost, HyperTensorNet.stepCost]
    rw [Nat.max_zero]
    have hSub : D.subModes D.verts ⊆ embedModes (A.inSockets 0) := by
      refine (D.subModes_sub_modes D.verts).trans ?_
      change embedModes A.allModes ⊆ embedModes (A.inSockets 0)
      refine embedModes_mono ?_
      intro e he
      rcases Finset.mem_union.mp he with heIn | heOut
      · obtain ⟨s, _, hes⟩ := Finset.mem_biUnion.mp heIn
        exact (Subsingleton.elim s 0) ▸ hes
      · rw [hOut] at heOut; exact False.elim (Finset.notMem_empty e heOut)
    calc
      (J.extendNat _ _).modeVol (D.subModes D.verts)
          ≤ (J.extendNat _ _).modeVol (embedModes (A.inSockets 0)) :=
            (J.extendNat _ _).modeVol_mono hSub
      _ = J.modeVol (A.inSockets 0) := modeVol_embedModes _ _ _ _
  · exact A.inSocket_vol_le_mapCost 0

end PNP.AKK19SocketedMultilinearNetworkCore

/-! ## Section 3: 3-Case Amortized Cost & Amortized Kronecker Submultiplicativity (`Thm 1.3 / 5.1`) -/

namespace PNP.AKK19HypergraphTensorNetworkCore

open scoped BigOperators
open PNP.GraphBranchWidthAndTreeWidthCore (BTree)

/-- Replicate a base `ModeTyping M` across `k` independent mode copies `Fin k × M` (`Section 5.1`). -/
def ModeTyping.replicate {M : Type} (J : ModeTyping M) (k : Nat) : ModeTyping (Fin k × M) where
  len p := J.len p.2
  len_pos p := J.len_pos p.2

/-- Volume of `Finset.univ ×ˢ S` under `J.replicate k` equals `(J.modeVol S) ^ k`. -/
@[simp] theorem ModeTyping.modeVol_replicate_univ_product {M : Type} [DecidableEq M]
    (J : ModeTyping M) (k : Nat) (S : Finset M) :
    (J.replicate k).modeVol ((Finset.univ : Finset (Fin k)) ×ˢ S) = (J.modeVol S) ^ k := by
  unfold ModeTyping.modeVol ModeTyping.replicate
  rw [Finset.prod_product]
  dsimp only
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- 3-case socket-aware amortized cost of an internal contraction `.node l r` (`Section 5.1`):
- Case (i): neither `l` nor `r` contains a vertex in `sockSet` -> `1`;
- Case (ii): exactly one child `y ∈ {l, r}` contains a vertex in `sockSet` ->
  `max |J(B(D[l ∪ r]))| |J(B(D[y]))|`;
- Case (iii): both `l` and `r` contain a vertex in `sockSet` -> contraction cost
  `|J(B(D[l]) ∪ B(D[r]))|`. -/
def HyperTensorNet.amortizedStepCost {R M : Type} [DecidableEq M] {J : ModeTyping M}
    (D : HyperTensorNet R J) (sockSet : Finset Nat) (l r : BTree Nat) : Nat :=
  if (leafSet l ∩ sockSet).Nonempty then
    if (leafSet r ∩ sockSet).Nonempty then
      J.modeVol (D.treeStepModes l r)
    else
      max (J.modeVol (D.subBoundary (leafSet (.node l r)))) (J.modeVol (D.subBoundary (leafSet l)))
  else if (leafSet r ∩ sockSet).Nonempty then
    max (J.modeVol (D.subBoundary (leafSet (.node l r)))) (J.modeVol (D.subBoundary (leafSet r)))
  else
    1

/-- Socket-aware amortized cost `a(T_D)` of an execution tree `T` (`Section 5.1`): maximum of
`amortizedStepCost` across all internal nodes (with leaf base `1`). -/
def HyperTensorNet.amortizedCost {R M : Type} [DecidableEq M] {J : ModeTyping M}
    (D : HyperTensorNet R J) (sockSet : Finset Nat) : BTree Nat → Nat
  | .leaf _ => 1
  | .node l r =>
      max (D.amortizedStepCost sockSet l r)
        (max (D.amortizedCost sockSet l) (D.amortizedCost sockSet r))

/-- `D.amortizedCost sockSet T` is always at least `1`. -/
theorem HyperTensorNet.one_le_amortizedCost {R M : Type} [DecidableEq M] {J : ModeTyping M}
    (D : HyperTensorNet R J) (sockSet : Finset Nat) (T : BTree Nat) :
    1 ≤ D.amortizedCost sockSet T := by
  cases T with
  | leaf _ => exact le_rfl
  | node l r =>
      dsimp only [HyperTensorNet.amortizedCost, HyperTensorNet.amortizedStepCost]
      refine le_trans ?_ (le_max_left _ _)
      split_ifs
      · exact J.one_le_modeVol _
      · exact le_trans (J.one_le_modeVol _) (le_max_left _ _)
      · exact le_trans (J.one_le_modeVol _) (le_max_left _ _)
      · exact le_rfl

/-- Every internal amortized step cost is at most its contraction step cost (`Section 5.1`). -/
theorem HyperTensorNet.amortizedStepCost_le_step {R M : Type} [DecidableEq M] {J : ModeTyping M}
    (D : HyperTensorNet R J) (sockSet : Finset Nat) (l r : BTree Nat) :
    D.amortizedStepCost sockSet l r ≤ J.modeVol (D.treeStepModes l r) := by
  dsimp only [HyperTensorNet.amortizedStepCost, HyperTensorNet.treeStepModes]
  split_ifs
  · exact le_rfl
  · exact max_le
      (J.modeVol_mono (leafSet_node l r ▸ D.subBoundary_union_sub (leafSet l) (leafSet r)))
      (J.modeVol_mono Finset.subset_union_left)
  · exact max_le
      (J.modeVol_mono (leafSet_node l r ▸ D.subBoundary_union_sub (leafSet l) (leafSet r)))
      (J.modeVol_mono Finset.subset_union_right)
  · exact J.one_le_modeVol _

/-- For every non-leaf execution tree `T`, `D.amortizedCost sockSet T ≤ D.treeCost T`. -/
theorem HyperTensorNet.amortizedCost_le_treeCost {R M : Type} [DecidableEq M] {J : ModeTyping M}
    (D : HyperTensorNet R J) (sockSet : Finset Nat) (T : BTree Nat)
    (hNonLeaf : ∀ v, T ≠ .leaf v) :
    D.amortizedCost sockSet T ≤ D.treeCost T := by
  have hAux : ∀ t : BTree Nat, D.amortizedCost sockSet t ≤ max 1 (D.treeCost t) := by
    intro t
    induction t with
    | leaf _ => simp [HyperTensorNet.amortizedCost, HyperTensorNet.treeCost]
    | node l r ihl ihr =>
        dsimp only [HyperTensorNet.amortizedCost, HyperTensorNet.treeCost]
        have hStep := D.amortizedStepCost_le_step sockSet l r
        have h1 : 1 ≤ J.modeVol (D.treeStepModes l r) := J.one_le_modeVol _
        refine max_le (le_trans hStep (le_trans (le_max_left _ _) (le_max_right 1 _))) ?_
        refine max_le (le_trans ihl (max_le (le_trans h1 (le_trans (le_max_left _ _) (le_max_right 1 _)))
          (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right 1 _))))
          (le_trans ihr (max_le (le_trans h1 (le_trans (le_max_left _ _) (le_max_right 1 _)))
            (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right 1 _))))
  cases T with
  | leaf v => exact False.elim (hNonLeaf v rfl)
  | node l r =>
      have h1 : 1 ≤ D.treeCost (.node l r) :=
        le_trans (J.one_le_modeVol _) (le_max_left _ _)
      exact le_trans (hAux (.node l r)) (max_le h1 le_rfl)

end PNP.AKK19HypergraphTensorNetworkCore

namespace PNP.AKK19SocketedMultilinearNetworkCore

open scoped BigOperators
open PNP.GraphBranchWidthAndTreeWidthCore (BTree)
open PNP.HK71BilinearTensorRankCore (Tensor3 BilinearDecomp HasBilinearDecomp matMulTensor)
open PNP.AKK19HypergraphTensorNetworkCore

/-- Exact union formula for `Finset.univ ×ˢ S` over `biUnion`. -/
private theorem biUnion_univ_product {α M : Type} [DecidableEq M] {k : Nat}
    (s : Finset α) (f : α → Finset M) :
    s.biUnion (fun a => (Finset.univ : Finset (Fin k)) ×ˢ f a) =
      (Finset.univ : Finset (Fin k)) ×ˢ (s.biUnion f) := by
  ext ⟨r, e⟩
  simp

/-- `k`-fold Kronecker power `A^{⊗k}` of a socketed `ℓ`-linear map `A` (`Section 5.1`):
its `s`-th input socket is `Fin k × A.inSockets s` (volume `|J(E_s)|^k`), its output socket is
`Fin k × A.outSocket` (volume `|J(E')|^k`), and its tensor `T̂(A^{⊗k})` is the `k`-fold outer
product `∏ r : Fin k, T̂(A)_r`. -/
def SocketedMultilinearMap.kroneckerPow {R M : Type} [CommRing R] [DecidableEq M]
    {J : ModeTyping M} {ℓ : Nat} (A : SocketedMultilinearMap R J ℓ) (k : Nat) :
    SocketedMultilinearMap R (J.replicate k) ℓ where
  inSockets s := (Finset.univ : Finset (Fin k)) ×ˢ A.inSockets s
  outSocket := (Finset.univ : Finset (Fin k)) ×ˢ A.outSocket
  pairwise_disjoint_in s₁ s₂ hne := by
    refine Finset.disjoint_left.mpr fun ⟨r, e⟩ h₁ h₂ => ?_
    exact Finset.disjoint_left.mp (A.pairwise_disjoint_in s₁ s₂ hne)
      (Finset.mem_product.mp h₁).2 (Finset.mem_product.mp h₂).2
  disjoint_in_out s := by
    refine Finset.disjoint_left.mpr fun ⟨r, e⟩ h₁ h₂ => ?_
    exact Finset.disjoint_left.mp (A.disjoint_in_out s)
      (Finset.mem_product.mp h₁).2 (Finset.mem_product.mp h₂).2
  coeff j :=
    ∏ r : Fin k, A.coeff fun ⟨e, he⟩ =>
      j ⟨(r, e), by
        rw [biUnion_univ_product, ← Finset.product_union]
        exact Finset.mk_mem_product (Finset.mem_univ r) he⟩

/-- Exact `allModes` formula `(A.kroneckerPow k).allModes = Finset.univ ×ˢ A.allModes`. -/
theorem SocketedMultilinearMap.kroneckerPow_allModes {R M : Type} [CommRing R] [DecidableEq M]
    {J : ModeTyping M} {ℓ : Nat} (A : SocketedMultilinearMap R J ℓ) (k : Nat) :
    (A.kroneckerPow k).allModes = (Finset.univ : Finset (Fin k)) ×ˢ A.allModes := by
  dsimp only [SocketedMultilinearMap.allModes, SocketedMultilinearMap.inModes,
    SocketedMultilinearMap.kroneckerPow]
  rw [biUnion_univ_product, ← Finset.product_union]

/-- Copy-`r` mode injection `M ⊕ Nat → (Fin k × M) ⊕ Nat` mapping base mode `.inl a` to
`.inl (r, a)` and auxiliary mode `.inr m` to `.inr (r.1 + k * m)`. -/
private def copyMode {M : Type} (k : Nat) (r : Fin k) : (M ⊕ Nat) → ((Fin k × M) ⊕ Nat)
  | .inl a => .inl (r, a)
  | .inr m => .inr (r.1 + k * m)

/-- `copyMode k` is jointly injective in `(r, e)`. -/
private theorem copyMode_inj {M : Type} {k : Nat} {r₁ r₂ : Fin k} {e₁ e₂ : M ⊕ Nat}
    (h : copyMode k r₁ e₁ = copyMode k r₂ e₂) : r₁ = r₂ ∧ e₁ = e₂ := by
  cases e₁ <;> cases e₂ <;> simp only [copyMode, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq,
    Prod.mk.injEq] at h
  · exact ⟨h.1, congrArg Sum.inl h.2⟩
  · have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) r₁.2
    have hMod := congrArg (· % k) h
    have hDiv := congrArg (· / k) h
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt r₁.2, Nat.mod_eq_of_lt r₂.2] at hMod
    rw [Nat.add_mul_div_left _ _ hk, Nat.add_mul_div_left _ _ hk,
      Nat.div_eq_of_lt r₁.2, Nat.div_eq_of_lt r₂.2, zero_add, zero_add] at hDiv
    exact ⟨Fin.ext hMod, congrArg Sum.inr hDiv⟩

/-- Disjoint union across `r : Fin k` of copy-`r` mode sets `f r`. -/
private def modeSlice {M : Type} [DecidableEq M] (k : Nat)
    (f : Fin k → Finset (M ⊕ Nat)) : Finset ((Fin k × M) ⊕ Nat) :=
  (Finset.univ : Finset (Fin k)).biUnion fun r => (f r).image (copyMode k r)

/-- Membership in `modeSlice k f`. -/
private theorem mem_modeSlice {M : Type} [DecidableEq M] (k : Nat)
    (f : Fin k → Finset (M ⊕ Nat)) (x : (Fin k × M) ⊕ Nat) :
    x ∈ modeSlice k f ↔ ∃ (r : Fin k) (e : M ⊕ Nat), e ∈ f r ∧ copyMode k r e = x := by
  simp only [modeSlice, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]

/-- `modeSlice` distributes over pairwise union. -/
private theorem modeSlice_union {M : Type} [DecidableEq M] (k : Nat)
    (f₁ f₂ : Fin k → Finset (M ⊕ Nat)) :
    modeSlice k f₁ ∪ modeSlice k f₂ = modeSlice k (fun r => f₁ r ∪ f₂ r) := by
  ext x
  simp only [Finset.mem_union, mem_modeSlice]
  constructor
  · rintro (⟨r, e, h1, rfl⟩ | ⟨r, e, h2, rfl⟩)
    · exact ⟨r, e, Or.inl h1, rfl⟩
    · exact ⟨r, e, Or.inr h2, rfl⟩
  · rintro ⟨r, e, h1 | h2, rfl⟩
    · exact Or.inl ⟨r, e, h1, rfl⟩
    · exact Or.inr ⟨r, e, h2, rfl⟩

/-- `modeSlice` of `embedModes S` equals `embedModes (Finset.univ ×ˢ S)`. -/
private theorem modeSlice_embedModes {M : Type} [DecidableEq M] (k : Nat) (S : Finset M) :
    modeSlice k (fun _ => embedModes S) = embedModes ((Finset.univ : Finset (Fin k)) ×ˢ S) := by
  ext x
  simp only [mem_modeSlice, embedModes, Finset.mem_map, Function.Embedding.coeFn_mk,
    Finset.mem_product, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨r, _, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨(r, a), ha, rfl⟩
  · rintro ⟨⟨r, a⟩, ha, rfl⟩
    exact ⟨r, .inl a, ⟨a, ha, rfl⟩, rfl⟩

/-- Product volume formula for `modeSlice k f` under `auxLenPow idx := auxLen (idx / k)`. -/
private theorem modeVol_modeSlice {M : Type} [DecidableEq M] (J : ModeTyping M)
    (auxLen : Nat → Nat) (hAux : ∀ m, 1 ≤ auxLen m) (k : Nat) (hk : 1 ≤ k)
    (f : Fin k → Finset (M ⊕ Nat)) :
    ((J.replicate k).extendNat (fun idx => auxLen (idx / k)) (fun idx => hAux (idx / k))).modeVol
        (modeSlice k f) =
      ∏ r : Fin k, (J.extendNat auxLen hAux).modeVol (f r) := by
  unfold ModeTyping.modeVol modeSlice
  rw [Finset.prod_biUnion]
  · refine Finset.prod_congr rfl fun r _ => ?_
    rw [Finset.prod_image (fun e₁ _ e₂ _ h => (copyMode_inj h).2)]
    refine Finset.prod_congr rfl fun e _ => ?_
    cases e with
    | inl a => rfl
    | inr m =>
        dsimp only [ModeTyping.extendNat, copyMode]
        rw [Nat.add_mul_div_left _ _ (by omega : 0 < k), Nat.div_eq_of_lt r.2, zero_add]
  · intro r₁ _ r₂ _ hne
    refine Finset.disjoint_left.mpr fun x h₁ h₂ => ?_
    obtain ⟨e₁, _, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨e₂, _, heq⟩ := Finset.mem_image.mp h₂
    exact hne (copyMode_inj heq).1.symm

/-- Position equivalence decomposing `ModePos` on `modeSlice k f` into `∀ r : Fin k, ModePos _ (f r)`. -/
private def modeSlicePosEquiv {M : Type} [DecidableEq M] (J : ModeTyping M)
    (auxLen : Nat → Nat) (hAux : ∀ m, 1 ≤ auxLen m) (k : Nat) (hk : 1 ≤ k)
    (f : Fin k → Finset (M ⊕ Nat)) :
    ModePos ((J.replicate k).extendNat (fun idx => auxLen (idx / k)) (fun idx => hAux (idx / k)))
        (modeSlice k f) ≃
      ∀ r : Fin k, ModePos (J.extendNat auxLen hAux) (f r) :=
  let Jp := (J.replicate k).extendNat (fun idx => auxLen (idx / k)) (fun idx => hAux (idx / k))
  let Jb := J.extendNat auxLen hAux
  have hLen : ∀ (r : Fin k) (e : M ⊕ Nat), Jp.len (copyMode k r e) = Jb.len e := by
    intro r e
    cases e with
    | inl a => rfl
    | inr m =>
        dsimp only [Jp, Jb, ModeTyping.extendNat, copyMode]
        rw [Nat.add_mul_div_left _ _ (by omega : 0 < k), Nat.div_eq_of_lt r.2, zero_add]
  { toFun := fun p r e =>
      Fin.cast (hLen r e.1) (p ⟨copyMode k r e.1, (mem_modeSlice k f _).mpr ⟨r, e.1, e.2, rfl⟩⟩)
    invFun := fun g x =>
      match h : x.1 with
      | .inl (r, a) =>
          g r ⟨.inl a, by
            obtain ⟨r', e', he', heq⟩ := (mem_modeSlice k f x.1).mp x.2
            rw [h] at heq
            have heq' : copyMode k r' e' = copyMode k r (.inl a) := heq
            obtain ⟨rfl, rfl⟩ := copyMode_inj heq'
            exact he'⟩
      | .inr idx =>
          have hr : idx % k < k := Nat.mod_lt idx (by omega)
          let r : Fin k := ⟨idx % k, hr⟩
          have hEq : copyMode k r (.inr (idx / k)) = .inr idx := by
            dsimp only [copyMode, r]
            exact congrArg Sum.inr (Nat.mod_add_div idx k)
          g r ⟨.inr (idx / k), by
            obtain ⟨r', e', he', heq⟩ := (mem_modeSlice k f x.1).mp x.2
            rw [h, ← hEq] at heq
            obtain ⟨rfl, rfl⟩ := copyMode_inj heq
            exact he'⟩
    left_inv := fun p => by
      funext ⟨x, hx⟩
      obtain ⟨r, e, he, rfl⟩ := (mem_modeSlice k f x).mp hx
      cases e with
      | inl a =>
          simp only [copyMode]
          exact Fin.ext rfl
      | inr m =>
          have hMod : (r.1 + k * m) % k = r.1 := by
            rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.2]
          have hDiv : (r.1 + k * m) / k = m := by
            rw [Nat.add_mul_div_left _ _ (by omega : 0 < k), Nat.div_eq_of_lt r.2, zero_add]
          apply Fin.ext
          dsimp only [copyMode]
          have hR : (⟨(r.1 + k * m) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = r := Fin.ext hMod
          have hP : ∀ (r' : Fin k) (m' : Nat) (hr' : r' = r) (hm' : m' = m)
              (hmem : Sum.inr (r'.1 + k * m') ∈ modeSlice k f),
              (Fin.cast (hLen r' (.inr m')) (p ⟨copyMode k r' (.inr m'), hmem⟩)).1 =
                (p ⟨.inr (r.1 + k * m), hx⟩).1 := by
            rintro _ _ rfl rfl _; rfl
          exact hP _ _ hR hDiv _
    right_inv := fun g => by
      funext r ⟨e, he⟩
      cases e with
      | inl a =>
          apply Fin.ext; rfl
      | inr m =>
          have hMod : (r.1 + k * m) % k = r.1 := by
            rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.2]
          have hDiv : (r.1 + k * m) / k = m := by
            rw [Nat.add_mul_div_left _ _ (by omega : 0 < k), Nat.div_eq_of_lt r.2, zero_add]
          apply Fin.ext
          dsimp only [copyMode, Fin.val_cast]
          have hR : (⟨(r.1 + k * m) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = r := Fin.ext hMod
          have hG : ∀ (r' : Fin k) (m' : Nat) (hr' : r' = r) (hm' : m' = m)
              (hmem : Sum.inr m' ∈ f r'),
              (g r' ⟨.inr m', hmem⟩).1 = (g r ⟨.inr m, he⟩).1 := by
            rintro _ _ rfl rfl _; rfl
          exact hG _ _ hR hDiv _ }

/-- `k`-fold replicated realization `R_A^{⊗k}` of `A^{⊗k}` (`Section 5.1`, `Theorem 5.1`):
replicates each non-socket core vertex `u ∈ R_A.core.verts` into `k` copies `r * stride + u`
(`stride = R_A.core.freshVert`) on disjoint mode slices `copyMode k r`, while keeping `ℓ` shared
socket vertices. -/
def SocketedMultilinearMap.Realization.kroneckerPow {R M : Type} [CommRing R] [DecidableEq M]
    {J : ModeTyping M} {ℓ : Nat} {A : SocketedMultilinearMap R J ℓ}
    (R_A : A.Realization) (k : Nat) (hk : 1 ≤ k) : (A.kroneckerPow k).Realization :=
  let auxLenPow : Nat → Nat := fun idx => R_A.auxLen (idx / k)
  let hAuxPow : ∀ idx, 1 ≤ auxLenPow idx := fun idx => R_A.auxLen_pos (idx / k)
  let Jp := (J.replicate k).extendNat auxLenPow hAuxPow
  let Jb := J.extendNat R_A.auxLen R_A.auxLen_pos
  let stride := R_A.core.freshVert
  have hStridePos : 0 < stride := by
    obtain ⟨u₀, hu₀⟩ := R_A.core_nonempty
    have := R_A.core.lt_freshVert hu₀
    omega
  let pairV : Fin k × Nat → Nat := fun p => stride * p.1.1 + p.2
  have hPairInj : ∀ r₁ r₂ : Fin k, ∀ u₁ ∈ R_A.core.verts, ∀ u₂ ∈ R_A.core.verts,
      pairV (r₁, u₁) = pairV (r₂, u₂) → r₁ = r₂ ∧ u₁ = u₂ := by
    intro r₁ r₂ u₁ hu₁ u₂ hu₂ heq
    have hlt₁ : u₁ < stride := R_A.core.lt_freshVert hu₁
    have hlt₂ : u₂ < stride := R_A.core.lt_freshVert hu₂
    have hMod := congrArg (· % stride) heq
    have hDiv := congrArg (· / stride) heq
    dsimp only [pairV] at hMod hDiv
    rw [Nat.mul_add_mod, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at hMod
    rw [Nat.mul_add_div hStridePos, Nat.mul_add_div hStridePos,
      Nat.div_eq_of_lt hlt₁, Nat.div_eq_of_lt hlt₂, add_zero, add_zero] at hDiv
    exact ⟨Fin.ext hDiv, hMod⟩
  let vertsPow : Finset Nat := ((Finset.univ : Finset (Fin k)) ×ˢ R_A.core.verts).image pairV
  let modesPow : Finset ((Fin k × M) ⊕ Nat) := modeSlice k (fun _ => R_A.core.modes)
  let bndPow : Finset ((Fin k × M) ⊕ Nat) := embedModes (A.kroneckerPow k).allModes
  have hBndEqSlice : bndPow = modeSlice k (fun _ => R_A.core.boundary) := by
    dsimp only [bndPow]
    rw [A.kroneckerPow_allModes, R_A.core_boundary, modeSlice_embedModes]
  let incPow : Nat → Finset ((Fin k × M) ⊕ Nat) := fun v =>
    if hv : v / stride < k ∧ v % stride ∈ R_A.core.verts then
      (R_A.core.inc (v % stride)).image (copyMode k ⟨v / stride, hv.1⟩)
    else
      ∅
  have hMemVerts : ∀ v : Nat, v ∈ vertsPow ↔ v / stride < k ∧ v % stride ∈ R_A.core.verts := by
    intro v
    simp only [vertsPow, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and, pairV]
    constructor
    · rintro ⟨⟨r, u⟩, hu, rfl⟩
      have hlt : u < stride := R_A.core.lt_freshVert hu
      rw [Nat.mul_add_div hStridePos, Nat.div_eq_of_lt hlt, add_zero,
        Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      exact ⟨r.2, hu⟩
    · rintro ⟨hr, hu⟩
      refine ⟨(⟨v / stride, hr⟩, v % stride), hu, ?_⟩
      dsimp only
      exact Nat.div_add_mod v stride
  have hLenC : ∀ (r : Fin k) (e : M ⊕ Nat), Jp.len (copyMode k r e) = Jb.len e := by
    intro r e
    cases e with
    | inl a => rfl
    | inr m =>
        dsimp only [Jp, Jb, auxLenPow, ModeTyping.extendNat, copyMode]
        rw [Nat.add_mul_div_left _ _ (by omega : 0 < k), Nat.div_eq_of_lt r.2, zero_add]
  let corePow : HyperTensorNet R Jp :=
    { verts := vertsPow
      modes := modesPow
      boundary := bndPow
      inc := incPow
      boundary_sub := by
        rw [hBndEqSlice]
        intro x hx
        obtain ⟨r, e, he, rfl⟩ := (mem_modeSlice k _ x).mp hx
        exact (mem_modeSlice k _ _).mpr ⟨r, e, R_A.core.boundary_sub he, rfl⟩
      inc_sub := fun v hv => by
        have hvc := (hMemVerts v).mp hv
        dsimp only [incPow]; simp only [hvc, and_self, ↓reduceDIte]
        intro x hx
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
        exact (mem_modeSlice k _ _).mpr ⟨⟨v / stride, hvc.1⟩, e, R_A.core.inc_sub _ hvc.2 he, rfl⟩
      inc_outside := fun v hv => by
        have hnc : ¬(v / stride < k ∧ v % stride ∈ R_A.core.verts) := fun h => hv ((hMemVerts v).mpr h)
        dsimp only [incPow]; simp only [hnc, ↓reduceDIte]
      nondegenerate := fun x hx => by
        obtain ⟨r, e, he, rfl⟩ := (mem_modeSlice k _ x).mp hx
        obtain ⟨u, hu, hui⟩ := R_A.core.nondegenerate e he
        have hv : pairV (r, u) ∈ vertsPow :=
          Finset.mem_image.mpr ⟨(r, u), Finset.mk_mem_product (Finset.mem_univ r) hu, rfl⟩
        have hvc := (hMemVerts (pairV (r, u))).mp hv
        have hlt : u < stride := R_A.core.lt_freshVert hu
        have hDiv : pairV (r, u) / stride = r.1 := by
          dsimp only [pairV]; rw [Nat.mul_add_div hStridePos, Nat.div_eq_of_lt hlt, add_zero]
        have hMod : pairV (r, u) % stride = u := by
          dsimp only [pairV]; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
        refine ⟨pairV (r, u), hv, ?_⟩
        dsimp only [incPow]; simp only [hvc, and_self, ↓reduceDIte]
        refine Finset.mem_image.mpr ⟨e, hMod.symm ▸ hui, ?_⟩
        exact congrArg (fun r' => copyMode k r' e) (Fin.ext hDiv)
      tensor := fun v p =>
        if hv : v / stride < k ∧ v % stride ∈ R_A.core.verts then
          R_A.core.tensor (v % stride) fun ⟨e, he⟩ =>
            Fin.cast (hLenC ⟨v / stride, hv.1⟩ e)
              (p ⟨copyMode k ⟨v / stride, hv.1⟩ e, by
                dsimp only [incPow]; simp only [hv, and_self, ↓reduceDIte]
                exact Finset.mem_image_of_mem _ he⟩)
        else
          0 }
  have hCoreNe : corePow.verts.Nonempty := by
    obtain ⟨u₀, hu₀⟩ := R_A.core_nonempty
    exact ⟨pairV (⟨0, hk⟩, u₀),
      Finset.mem_image.mpr ⟨(⟨0, hk⟩, u₀), Finset.mk_mem_product (Finset.mem_univ _) hu₀, rfl⟩⟩
  have hIntEq : corePow.modes \ corePow.boundary =
      modeSlice k (fun _ => R_A.core.modes \ R_A.core.boundary) := by
    change modesPow \ bndPow = _
    rw [hBndEqSlice]
    ext x
    simp only [modesPow, Finset.mem_sdiff, mem_modeSlice]
    constructor
    · rintro ⟨⟨r, e, he, rfl⟩, hnb⟩
      refine ⟨r, e, ⟨he, fun hb => hnb ⟨r, e, hb, rfl⟩⟩, rfl⟩
    · rintro ⟨r, e, ⟨he, hnb⟩, rfl⟩
      refine ⟨⟨r, e, he, rfl⟩, ?_⟩
      rintro ⟨r', e', hb', heq⟩
      obtain ⟨rfl, rfl⟩ := copyMode_inj heq
      exact hnb hb'
  let eqInt : ModePos Jp (corePow.modes \ corePow.boundary) ≃
      (Fin k → ModePos Jb (R_A.core.modes \ R_A.core.boundary)) :=
    (equivPosOfEq hIntEq).trans (modeSlicePosEquiv J R_A.auxLen R_A.auxLen_pos k hk _)
  { auxLen := auxLenPow
    auxLen_pos := hAuxPow
    core := corePow
    core_nonempty := hCoreNe
    core_boundary := rfl
    core_eval := fun j => by
      unfold HyperTensorNet.evalTensor
      rw [← Equiv.sum_comp eqInt.symm]
      let jSlice : Fin k → ModePos J A.allModes := fun r ⟨a, ha⟩ =>
        j ⟨(r, a), by
          rw [A.kroneckerPow_allModes]
          exact Finset.mk_mem_product (Finset.mem_univ r) ha⟩
      let F : Fin k → ModePos Jb (R_A.core.modes \ R_A.core.boundary) → R := fun r jr =>
        ∏ u ∈ R_A.core.verts,
          R_A.core.tensor u
            (gluePos (R_A.core.inc_sub_boundary_union_sdiff u)
              ((equivPosOfEq R_A.core_boundary).symm
                ((embedModePos J R_A.auxLen R_A.auxLen_pos).symm (jSlice r)))
              jr)
      have hTerm : ∀ g : Fin k → ModePos Jb (R_A.core.modes \ R_A.core.boundary),
          (∏ v ∈ corePow.verts, corePow.tensor v
              (gluePos (corePow.inc_sub_boundary_union_sdiff v)
                ((equivPosOfEq rfl).symm ((embedModePos (J.replicate k) auxLenPow hAuxPow).symm j))
                (eqInt.symm g))) =
            ∏ r : Fin k, F r (g r) := by
        intro g
        change (∏ v ∈ vertsPow, _) = _
        rw [Finset.prod_image (fun ⟨r₁, u₁⟩ h₁ ⟨r₂, u₂⟩ h₂ heq => by
          obtain ⟨rfl, rfl⟩ := hPairInj r₁ r₂ u₁ (Finset.mem_product.mp h₁).2 u₂
            (Finset.mem_product.mp h₂).2 heq
          rfl), Finset.prod_product]
        refine Finset.prod_congr rfl fun r _ => ?_
        dsimp only [F]
        rw [← Finset.prod_attach R_A.core.verts]
        conv_rhs => rw [← Finset.prod_attach R_A.core.verts]
        refine Finset.prod_congr rfl fun ⟨u, hu⟩ _ => ?_
        have hlt : u < stride := R_A.core.lt_freshVert hu
        have hDiv : pairV (r, u) / stride = r.1 := by
          dsimp only [pairV]; rw [Nat.mul_add_div hStridePos, Nat.div_eq_of_lt hlt, add_zero]
        have hMod : pairV (r, u) % stride = u := by
          dsimp only [pairV]; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
        have hvc : pairV (r, u) / stride < k ∧ pairV (r, u) % stride ∈ R_A.core.verts :=
          ⟨hDiv.symm ▸ r.2, hMod.symm ▸ hu⟩
        dsimp only [corePow]
        simp only [hvc, and_self, ↓reduceDIte]
        have hEqT : ∀ (u₁ u₂ : Nat) (_ : u₁ = u₂)
            (p₁ : ModePos Jb (R_A.core.inc u₁)) (p₂ : ModePos Jb (R_A.core.inc u₂)),
            (∀ (e : M ⊕ Nat) (he₁ : e ∈ R_A.core.inc u₁) (he₂ : e ∈ R_A.core.inc u₂),
              p₁ ⟨e, he₁⟩ = p₂ ⟨e, he₂⟩) → R_A.core.tensor u₁ p₁ = R_A.core.tensor u₂ p₂ := by
          rintro u₀ _ rfl p₁ p₂ hp; congr 1; funext ⟨e, he⟩; exact hp e he he
        refine hEqT _ u hMod _ _ fun e he₁ he₂ => ?_
        have hR : r = ⟨pairV (r, u) / stride, hvc.1⟩ := Fin.ext hDiv.symm
        have hCast : ∀ (r' : Fin k) (_ : r = r') (he' : copyMode k r' e ∈ incPow (pairV (r, u))),
            Fin.cast (hLenC r' e)
              (gluePos (corePow.inc_sub_boundary_union_sdiff (pairV (r, u)))
                ((equivPosOfEq rfl).symm ((embedModePos (J.replicate k) auxLenPow hAuxPow).symm j))
                (eqInt.symm g) ⟨copyMode k r' e, he'⟩) =
              gluePos (R_A.core.inc_sub_boundary_union_sdiff u)
                ((equivPosOfEq R_A.core_boundary).symm
                  ((embedModePos J R_A.auxLen R_A.auxLen_pos).symm (jSlice r)))
                (g r) ⟨e, he₂⟩ := by
          rintro _ rfl he'
          by_cases heB : e ∈ R_A.core.boundary
          · have hMemB : copyMode k r e ∈ corePow.boundary := by
              change copyMode k r e ∈ bndPow
              rw [hBndEqSlice]; exact (mem_modeSlice k _ _).mpr ⟨r, e, heB, rfl⟩
            have heAll : e ∈ embedModes A.allModes := R_A.core_boundary ▸ heB
            obtain ⟨a, haAll, haEq⟩ := Finset.mem_map.mp heAll
            change Sum.inl a = e at haEq
            subst haEq
            have hMemB' : Sum.inl (r, a) ∈ corePow.boundary := hMemB
            apply Fin.ext
            simp only [Fin.val_cast, gluePos, hMemB', heB, ↓reduceDIte, equivPosOfEq,
              Equiv.coe_fn_symm_mk, resPos, copyMode, embedModePos_symm_inl, jSlice]
            rfl
          · have hNotB : copyMode k r e ∉ corePow.boundary := by
              change copyMode k r e ∉ bndPow
              rw [hBndEqSlice]
              intro h
              obtain ⟨r', e', hb', heq⟩ := (mem_modeSlice k _ _).mp h
              obtain ⟨rfl, rfl⟩ := copyMode_inj heq
              exact heB hb'
            have hEqBack : Fin.cast (hLenC r e) (eqInt.symm g ⟨copyMode k r e,
                by rw [hIntEq]; exact (mem_modeSlice k _ _).mpr ⟨r, e, Finset.mem_sdiff.mpr
                  ⟨R_A.core.inc_sub u hu he₂, heB⟩, rfl⟩⟩) =
                g r ⟨e, Finset.mem_sdiff.mpr ⟨R_A.core.inc_sub u hu he₂, heB⟩⟩ :=
              congrFun (congrFun (eqInt.apply_symm_apply g) r)
                ⟨e, Finset.mem_sdiff.mpr ⟨R_A.core.inc_sub u hu he₂, heB⟩⟩
            simp only [gluePos, hNotB, heB, ↓reduceDIte]
            exact hEqBack
        exact hCast _ hR _
      simp_rw [hTerm]
      rw [← Fintype.prod_sum]
      refine Finset.prod_congr rfl fun r _ => ?_
      exact R_A.core_eval (jSlice r) }

/-- Vertex count of `(R_A.kroneckerPow k hk).net` equals `k * |V(R_A.core)| + ℓ ≤ k * |V(R_A.net)|`. -/
theorem SocketedMultilinearMap.Realization.kroneckerPow_verts_card {R M : Type} [CommRing R]
    [DecidableEq M] {J : ModeTyping M} {ℓ : Nat} {A : SocketedMultilinearMap R J ℓ}
    (R_A : A.Realization) (k : Nat) (hk : 1 ≤ k) :
    (R_A.kroneckerPow k hk).net.verts.card = k * R_A.core.verts.card + ℓ ∧
    (R_A.kroneckerPow k hk).net.verts.card ≤ k * R_A.net.verts.card := by
  have hCoreCard : (R_A.kroneckerPow k hk).core.verts.card = k * R_A.core.verts.card := by
    let stride := R_A.core.freshVert
    have hStridePos : 0 < stride := by
      obtain ⟨u₀, hu₀⟩ := R_A.core_nonempty
      have := R_A.core.lt_freshVert hu₀; omega
    change (((Finset.univ : Finset (Fin k)) ×ˢ R_A.core.verts).image
      fun p : Fin k × Nat => stride * p.1.1 + p.2).card = _
    rw [Finset.card_image_of_injOn]
    · rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    · intro ⟨r₁, u₁⟩ h₁ ⟨r₂, u₂⟩ h₂ heq
      have hlt₁ : u₁ < stride := R_A.core.lt_freshVert (Finset.mem_product.mp h₁).2
      have hlt₂ : u₂ < stride := R_A.core.lt_freshVert (Finset.mem_product.mp h₂).2
      have hMod := congrArg (· % stride) heq
      have hDiv := congrArg (· / stride) heq
      dsimp only at hMod hDiv
      rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at hMod
      rw [Nat.mul_add_div hStridePos, Nat.mul_add_div hStridePos,
        Nat.div_eq_of_lt hlt₁, Nat.div_eq_of_lt hlt₂, add_zero, add_zero] at hDiv
      exact Prod.ext (Fin.ext hDiv) hMod
  have hNetCard : (R_A.kroneckerPow k hk).net.verts.card = k * R_A.core.verts.card + ℓ := by
    rw [SocketedMultilinearMap.Realization.net,
      (R_A.kroneckerPow k hk).netWith_verts_card, hCoreCard]
  have hOrigCard : R_A.net.verts.card = R_A.core.verts.card + ℓ :=
    R_A.netWith_verts_card _
  refine ⟨hNetCard, ?_⟩
  rw [hNetCard, hOrigCard, Nat.mul_add]
  have hℓ : ℓ ≤ k * ℓ := Nat.le_mul_of_pos_left ℓ (by omega)
  omega

/-- Vertex-copy lift `liftVert R_A k hk r : Nat → Nat` mapping each core vertex `u ∈ R_A.core.verts`
to copy `r` (`stride * r + u`) and each socket vertex `R_A.sockVert s` to the shared socket vertex
`(R_A.kroneckerPow k hk).sockVert s`. -/
private def liftVert {R M : Type} [CommRing R] [DecidableEq M] {J : ModeTyping M} {ℓ : Nat}
    {A : SocketedMultilinearMap R J ℓ} (R_A : A.Realization) (k : Nat) (hk : 1 ≤ k)
    (r : Fin k) (v : Nat) : Nat :=
  if v ∈ R_A.core.verts then
    R_A.core.freshVert * r.1 + v
  else if hs : R_A.core.freshVert ≤ v ∧ v - R_A.core.freshVert < ℓ then
    (R_A.kroneckerPow k hk).sockVert ⟨v - R_A.core.freshVert, hs.2⟩
  else
    0

/-- `liftVert` maps `R_A.net.verts` into `(R_A.kroneckerPow k hk).net.verts`, sends core vertices to
core copies and socket vertices to shared sockets, and is injective across `(r, u)` for core
vertices and independent of `r` on socket vertices. -/
private theorem liftVert_props {R M : Type} [CommRing R] [DecidableEq M] {J : ModeTyping M}
    {ℓ : Nat} {A : SocketedMultilinearMap R J ℓ} (R_A : A.Realization) (k : Nat) (hk : 1 ≤ k) :
    (∀ (r : Fin k) {u : Nat}, u ∈ R_A.core.verts →
      liftVert R_A k hk r u = R_A.core.freshVert * r.1 + u ∧
      liftVert R_A k hk r u ∈ (R_A.kroneckerPow k hk).core.verts) ∧
    (∀ (r : Fin k) (s : Fin ℓ),
      liftVert R_A k hk r (R_A.sockVert s) = (R_A.kroneckerPow k hk).sockVert s) ∧
    (∀ (r : Fin k) {v : Nat}, v ∈ R_A.net.verts →
      liftVert R_A k hk r v ∈ (R_A.kroneckerPow k hk).net.verts) ∧
    (∀ (r : Fin k) {v₁ v₂ : Nat}, v₁ ∈ R_A.net.verts → v₂ ∈ R_A.net.verts →
      liftVert R_A k hk r v₁ = liftVert R_A k hk r v₂ → v₁ = v₂) ∧
    (∀ (r₁ r₂ : Fin k) {u₁ u₂ : Nat}, u₁ ∈ R_A.core.verts → u₂ ∈ R_A.core.verts →
      liftVert R_A k hk r₁ u₁ = liftVert R_A k hk r₂ u₂ → r₁ = r₂ ∧ u₁ = u₂) := by
  let stride := R_A.core.freshVert
  have hStridePos : 0 < stride := by
    obtain ⟨u₀, hu₀⟩ := R_A.core_nonempty
    have := R_A.core.lt_freshVert hu₀; omega
  have hCore : ∀ (r : Fin k) {u : Nat}, u ∈ R_A.core.verts →
      liftVert R_A k hk r u = stride * r.1 + u ∧
      liftVert R_A k hk r u ∈ (R_A.kroneckerPow k hk).core.verts := by
    intro r u hu
    have hEq : liftVert R_A k hk r u = stride * r.1 + u := by
      dsimp only [liftVert]; simp only [hu, ↓reduceIte]; rfl
    refine ⟨hEq, ?_⟩
    rw [hEq]
    exact Finset.mem_image.mpr ⟨(r, u), Finset.mk_mem_product (Finset.mem_univ r) hu, rfl⟩
  have hSock : ∀ (r : Fin k) (s : Fin ℓ),
      liftVert R_A k hk r (R_A.sockVert s) = (R_A.kroneckerPow k hk).sockVert s := by
    intro r s
    have hsNot : R_A.sockVert s ∉ R_A.core.verts :=
      Finset.disjoint_right.mp R_A.disjoint_core_sockVertSet
        (Finset.mem_image_of_mem _ (Finset.mem_univ s))
    have hcond : R_A.core.freshVert ≤ R_A.sockVert s ∧ R_A.sockVert s - R_A.core.freshVert < ℓ := by
      dsimp only [SocketedMultilinearMap.Realization.sockVert]; exact ⟨by omega, by omega⟩
    have hIdx : (⟨R_A.sockVert s - R_A.core.freshVert, hcond.2⟩ : Fin ℓ) = s := by
      dsimp only [SocketedMultilinearMap.Realization.sockVert]; exact Fin.ext (by dsimp; omega)
    dsimp only [liftVert]
    simp only [hsNot, hcond, and_self, ↓reduceIte, ↓reduceDIte, hIdx]
  have hMem : ∀ (r : Fin k) {v : Nat}, v ∈ R_A.net.verts →
      liftVert R_A k hk r v ∈ (R_A.kroneckerPow k hk).net.verts := by
    intro r v hv
    rcases Finset.mem_union.mp hv with hvc | hvs
    · exact Finset.mem_union_left _ (hCore r hvc).2
    · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hvs
      rw [hSock r s]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ s))
  have hCoreInj : ∀ (r₁ r₂ : Fin k) {u₁ u₂ : Nat}, u₁ ∈ R_A.core.verts → u₂ ∈ R_A.core.verts →
      liftVert R_A k hk r₁ u₁ = liftVert R_A k hk r₂ u₂ → r₁ = r₂ ∧ u₁ = u₂ := by
    intro r₁ r₂ u₁ u₂ hu₁ hu₂ heq
    rw [(hCore r₁ hu₁).1, (hCore r₂ hu₂).1] at heq
    have hlt₁ : u₁ < stride := R_A.core.lt_freshVert hu₁
    have hlt₂ : u₂ < stride := R_A.core.lt_freshVert hu₂
    have hMod := congrArg (· % stride) heq
    have hDiv := congrArg (· / stride) heq
    rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at hMod
    rw [Nat.mul_add_div hStridePos, Nat.mul_add_div hStridePos,
      Nat.div_eq_of_lt hlt₁, Nat.div_eq_of_lt hlt₂, add_zero, add_zero] at hDiv
    exact ⟨Fin.ext hDiv, hMod⟩
  have hInj : ∀ (r : Fin k) {v₁ v₂ : Nat}, v₁ ∈ R_A.net.verts → v₂ ∈ R_A.net.verts →
      liftVert R_A k hk r v₁ = liftVert R_A k hk r v₂ → v₁ = v₂ := by
    intro r v₁ v₂ hv₁ hv₂ heq
    rcases Finset.mem_union.mp hv₁ with hc₁ | hs₁ <;> rcases Finset.mem_union.mp hv₂ with hc₂ | hs₂
    · exact (hCoreInj r r hc₁ hc₂ heq).2
    · obtain ⟨s₂, _, rfl⟩ := Finset.mem_image.mp hs₂
      rw [hSock r s₂] at heq
      exact False.elim (Finset.disjoint_left.mp (R_A.kroneckerPow k hk).disjoint_core_sockVertSet
        (hCore r hc₁).2 (heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ s₂)))
    · obtain ⟨s₁, _, rfl⟩ := Finset.mem_image.mp hs₁
      rw [hSock r s₁] at heq
      exact False.elim (Finset.disjoint_left.mp (R_A.kroneckerPow k hk).disjoint_core_sockVertSet
        (hCore r hc₂).2 (heq.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ s₁)))
    · obtain ⟨s₁, _, rfl⟩ := Finset.mem_image.mp hs₁
      obtain ⟨s₂, _, rfl⟩ := Finset.mem_image.mp hs₂
      rw [hSock r s₁, hSock r s₂] at heq
      exact congrArg R_A.sockVert ((R_A.kroneckerPow k hk).sockVert_injective heq)
  exact ⟨hCore, hSock, hMem, hInj, hCoreInj⟩

/-- Copy-`r` incidence-vertex image identity:
`(R_A.kroneckerPow k hk).net.incVerts (copyMode k r e) = (R_A.net.incVerts e).image (liftVert R_A k hk r)`. -/
private theorem kroneckerPow_incVerts_eq {R M : Type} [CommRing R] [DecidableEq M]
    {J : ModeTyping M} {ℓ : Nat} {A : SocketedMultilinearMap R J ℓ}
    (R_A : A.Realization) (k : Nat) (hk : 1 ≤ k) (r : Fin k) (e : M ⊕ Nat) :
    (R_A.kroneckerPow k hk).net.incVerts (copyMode k r e) =
      (R_A.net.incVerts e).image (liftVert R_A k hk r) := by
  obtain ⟨hCore, hSock, hMem, _, _⟩ := liftVert_props R_A k hk
  let stride := R_A.core.freshVert
  have hStridePos : 0 < stride := by
    obtain ⟨u₀, hu₀⟩ := R_A.core_nonempty
    have := R_A.core.lt_freshVert hu₀; omega
  have hCoreInc : ∀ (r' : Fin k) {u : Nat} (hu : u ∈ R_A.core.verts),
      (R_A.kroneckerPow k hk).net.inc (liftVert R_A k hk r' u) =
        (R_A.core.inc u).image (copyMode k r') := by
    intro r' u hu
    have hEq := (hCore r' hu).1
    have hInCore := (hCore r' hu).2
    have hlt : u < stride := R_A.core.lt_freshVert hu
    have hDiv : (stride * r'.1 + u) / stride = r'.1 := by
      rw [Nat.mul_add_div hStridePos, Nat.div_eq_of_lt hlt, add_zero]
    have hMod : (stride * r'.1 + u) % stride = u := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    have hvc : (stride * r'.1 + u) / stride < k ∧ (stride * r'.1 + u) % stride ∈ R_A.core.verts :=
      ⟨hDiv.symm ▸ r'.2, hMod.symm ▸ hu⟩
    have hR : (⟨(stride * r'.1 + u) / stride, hvc.1⟩ : Fin k) = r' := Fin.ext hDiv
    change (if liftVert R_A k hk r' u ∈ (R_A.kroneckerPow k hk).core.verts then
      (R_A.kroneckerPow k hk).core.inc (liftVert R_A k hk r' u) else _) = _
    simp only [hInCore, ↓reduceIte]
    rw [hEq]
    dsimp only [stride] at hvc hMod hR hDiv
    change (if hv : (R_A.core.freshVert * r'.1 + u) / R_A.core.freshVert < k ∧
        (R_A.core.freshVert * r'.1 + u) % R_A.core.freshVert ∈ R_A.core.verts
      then _ else (∅ : Finset ((Fin k × M) ⊕ Nat))) = _
    simp only [hvc, hu, and_self, true_and, ↓reduceDIte, hMod, hR]
  ext w
  simp only [HyperTensorNet.mem_incVerts, Finset.mem_image]
  constructor
  · rintro ⟨hwV, hwi⟩
    rcases Finset.mem_union.mp hwV with hwc | hws
    · obtain ⟨⟨r', u⟩, hru, rfl⟩ := Finset.mem_image.mp hwc
      have hu : u ∈ R_A.core.verts := (Finset.mem_product.mp hru).2
      rw [← (hCore r' hu).1, hCoreInc r' hu] at hwi
      obtain ⟨e', he', heq⟩ := Finset.mem_image.mp hwi
      obtain ⟨rfl, rfl⟩ := copyMode_inj heq
      refine ⟨u, ⟨Finset.mem_union_left _ hu, ?_⟩, (hCore r' hu).1⟩
      dsimp only [SocketedMultilinearMap.Realization.net, SocketedMultilinearMap.Realization.netWith,
        SocketedMultilinearMap.attachInputs]
      simp only [hu, ↓reduceIte]; exact he'
    · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hws
      have hIncS : (R_A.kroneckerPow k hk).net.inc ((R_A.kroneckerPow k hk).sockVert s) =
          embedModes ((A.kroneckerPow k).inSockets s) :=
        (R_A.kroneckerPow k hk).netWith_inc_sockVert _ s
      rw [hIncS] at hwi
      cases e with
      | inr m =>
          dsimp only [copyMode] at hwi
          exact False.elim (inr_notMem_embedModes _ _ hwi)
      | inl a =>
          dsimp only [copyMode] at hwi
          have haIn : a ∈ A.inSockets s := (Finset.mem_product.mp ((mem_embedModes _ _).mp hwi)).2
          refine ⟨R_A.sockVert s, ⟨Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (Finset.mem_univ s)), ?_⟩, hSock r s⟩
          rw [SocketedMultilinearMap.Realization.net, R_A.netWith_inc_sockVert, mem_embedModes]
          exact haIn
  · rintro ⟨v, ⟨hvV, hvi⟩, rfl⟩
    refine ⟨hMem r hvV, ?_⟩
    rcases Finset.mem_union.mp hvV with hvc | hvs
    · rw [hCoreInc r hvc]
      refine Finset.mem_image_of_mem _ ?_
      dsimp only [SocketedMultilinearMap.Realization.net, SocketedMultilinearMap.Realization.netWith,
        SocketedMultilinearMap.attachInputs] at hvi
      simpa only [hvc, ↓reduceIte] using hvi
    · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hvs
      rw [SocketedMultilinearMap.Realization.net, R_A.netWith_inc_sockVert] at hvi
      obtain ⟨a, haS, haEq⟩ := Finset.mem_map.mp hvi
      change Sum.inl a = e at haEq
      subst haEq
      rw [hSock r s, SocketedMultilinearMap.Realization.net,
        (R_A.kroneckerPow k hk).netWith_inc_sockVert]
      exact (mem_embedModes _ _).mpr (Finset.mk_mem_product (Finset.mem_univ r) haS)

/-- `R_A.net.IsLoopless` implies `(R_A.kroneckerPow k hk).net.IsLoopless`. -/
theorem SocketedMultilinearMap.Realization.isLoopless_kroneckerPow {R M : Type} [CommRing R]
    [DecidableEq M] {J : ModeTyping M} {ℓ : Nat} {A : SocketedMultilinearMap R J ℓ}
    (R_A : A.Realization) (k : Nat) (hk : 1 ≤ k) (hLoop : R_A.net.IsLoopless) :
    (R_A.kroneckerPow k hk).net.IsLoopless := by
  obtain ⟨_, _, _, hInj, _⟩ := liftVert_props R_A k hk
  intro x ⟨hxM, hxNB, hxCard⟩
  obtain ⟨r, e, heM, rfl⟩ := (mem_modeSlice k _ x).mp hxM
  rw [kroneckerPow_incVerts_eq R_A k hk r e, Finset.card_image_of_injOn
    (fun u hu v hv => hInj r (R_A.net.mem_incVerts e u |>.mp hu).1
      (R_A.net.mem_incVerts e v |>.mp hv).1)] at hxCard
  have heNB : e ∉ R_A.net.boundary := fun hb => by
    apply hxNB
    change copyMode k r e ∈ embedModes ((Finset.univ : Finset (Fin k)) ×ˢ A.outSocket)
    rw [← modeSlice_embedModes]
    exact (mem_modeSlice k _ _).mpr ⟨r, e, hb, rfl⟩
  exact hLoop e ⟨heM, heNB, hxCard⟩

/-- Copy-`r` vertex projection of any subset `U ⊆ (R_A.kroneckerPow k hk).net.verts` back to `R_A.net`. -/
private def projVerts {R M : Type} [CommRing R] [DecidableEq M] {J : ModeTyping M} {ℓ : Nat}
    {A : SocketedMultilinearMap R J ℓ} (R_A : A.Realization) (k : Nat) (hk : 1 ≤ k)
    (r : Fin k) (U : Finset Nat) : Finset Nat :=
  R_A.net.verts.filter fun v => liftVert R_A k hk r v ∈ U

/-- **Universal Kronecker Boundary Projection (`subBoundary_kroneckerPow_eq`):**
for **every** vertex subset `U ⊆ (R_A.kroneckerPow k hk).net.verts`, the induced boundary of `U` in
`(R_A.kroneckerPow k hk).net` equals `modeSlice k (fun r => R_A.net.subBoundary (projVerts R_A k hk r U))`. -/
private theorem subBoundary_kroneckerPow_eq {R M : Type} [CommRing R] [DecidableEq M]
    {J : ModeTyping M} {ℓ : Nat} {A : SocketedMultilinearMap R J ℓ}
    (R_A : A.Realization) (k : Nat) (hk : 1 ≤ k) (U : Finset Nat) :
    (R_A.kroneckerPow k hk).net.subBoundary U =
      modeSlice k (fun r => R_A.net.subBoundary (projVerts R_A k hk r U)) := by
  let Dp := (R_A.kroneckerPow k hk).net
  have hIncIff : ∀ (r : Fin k) (e : M ⊕ Nat) (w : Nat),
      (w ∈ Dp.verts ∧ copyMode k r e ∈ Dp.inc w) ↔
        ∃ v ∈ R_A.net.verts, e ∈ R_A.net.inc v ∧ liftVert R_A k hk r v = w := by
    intro r e w
    rw [← HyperTensorNet.mem_incVerts, kroneckerPow_incVerts_eq R_A k hk r e, Finset.mem_image]
    simp only [HyperTensorNet.mem_incVerts]
    exact ⟨fun ⟨v, ⟨hv, hi⟩, h⟩ => ⟨v, hv, hi, h⟩, fun ⟨v, hv, hi, h⟩ => ⟨v, ⟨hv, hi⟩, h⟩⟩
  ext x
  simp only [HyperTensorNet.mem_subBoundary, HyperTensorNet.mem_subModes, mem_modeSlice]
  constructor
  · rintro ⟨⟨hxM, w, hw, hwi⟩, hout⟩
    obtain ⟨r, e, heM, rfl⟩ := (mem_modeSlice k _ x).mp hxM
    obtain ⟨hwU, hwV⟩ := Finset.mem_inter.mp hw
    obtain ⟨v, hvV, hvi, rfl⟩ := (hIncIff r e w).mp ⟨hwV, hwi⟩
    refine ⟨r, e, ⟨⟨heM, v, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hvV, hwU⟩, hvV⟩, hvi⟩,
      ?_⟩, rfl⟩
    rcases hout with hb | ⟨z, hz, hzi⟩
    · left
      change copyMode k r e ∈ embedModes ((Finset.univ : Finset (Fin k)) ×ˢ A.outSocket) at hb
      rw [← modeSlice_embedModes] at hb
      obtain ⟨r', e', hb', heq⟩ := (mem_modeSlice k _ _).mp hb
      obtain ⟨rfl, rfl⟩ := copyMode_inj heq
      exact hb'
    · right
      obtain ⟨hzV, hnzU⟩ := Finset.mem_sdiff.mp hz
      obtain ⟨u, huV, hui, rfl⟩ := (hIncIff r e z).mp ⟨hzV, hzi⟩
      exact ⟨u, Finset.mem_sdiff.mpr ⟨huV, fun huP => hnzU (Finset.mem_filter.mp huP).2⟩, hui⟩
  · rintro ⟨r, e, ⟨⟨heM, v, hv, hvi⟩, hout⟩, rfl⟩
    obtain ⟨hvP, hvV⟩ := Finset.mem_inter.mp hv
    have hvU : liftVert R_A k hk r v ∈ U := (Finset.mem_filter.mp hvP).2
    obtain ⟨hlV, hlI⟩ := (hIncIff r e (liftVert R_A k hk r v)).mpr ⟨v, hvV, hvi, rfl⟩
    refine ⟨⟨(mem_modeSlice k _ _).mpr ⟨r, e, heM, rfl⟩,
      liftVert R_A k hk r v, Finset.mem_inter.mpr ⟨hvU, hlV⟩, hlI⟩, ?_⟩
    rcases hout with hb | ⟨u, hu, hui⟩
    · left
      change copyMode k r e ∈ embedModes ((Finset.univ : Finset (Fin k)) ×ˢ A.outSocket)
      rw [← modeSlice_embedModes]
      exact (mem_modeSlice k _ _).mpr ⟨r, e, hb, rfl⟩
    · right
      obtain ⟨huV, hnuP⟩ := Finset.mem_sdiff.mp hu
      obtain ⟨huLV, huLI⟩ := (hIncIff r e (liftVert R_A k hk r u)).mpr ⟨u, huV, hui, rfl⟩
      exact ⟨liftVert R_A k hk r u,
        Finset.mem_sdiff.mpr ⟨huLV, fun huU => hnuP (Finset.mem_filter.mpr ⟨huV, huU⟩)⟩, huLI⟩

/-- Pure-`Nat` power monotonicity helper isolating `pow` bounds from `HyperTensorNet`. -/
private theorem pow_pred_mul_le {a₁ a₂ c₁ c₂ k : Nat} (ha : a₁ ≤ a₂) (hc : c₁ ≤ c₂) :
    a₁ ^ (k - 1) * c₁ ≤ a₂ ^ (k - 1) * c₂ :=
  Nat.mul_le_mul (Nat.pow_le_pow_left ha (k - 1)) hc

/-- Sequential fold of `k` disjoint non-socket copy subtrees `cs : Fin k → BTree Nat` onto a
socket-bearing base tree `base` (`Case (ii)` of `Theorem 5.1`). -/
private def foldCopiesAux {k : Nat} : ∀ (m : Nat) (_ : m ≤ k),
    BTree Nat → (Fin k → BTree Nat) → BTree Nat
  | 0, _, base, _ => base
  | m + 1, hm, base, cs =>
      .node (foldCopiesAux m (Nat.le_of_succ_le hm) base cs) (cs ⟨m, hm⟩)

/-- Structural, projection, and step-cost invariant of `foldCopiesAux` (`Case (ii)` of `Thm 5.1`). -/
private theorem foldCopiesAux_spec {R M : Type} [CommRing R] [DecidableEq M] {J : ModeTyping M}
    {ℓ : Nat} {A : SocketedMultilinearMap R J ℓ} (R_A : A.Realization) (k : Nat) (hk : 1 ≤ k)
    (base : BTree Nat) (cs : Fin k → BTree Nat) (Y Z : Finset Nat) (a c : Nat)
    (hBaseNd : base.leaves.Nodup) (hBaseSub : leafSet base ⊆ (R_A.kroneckerPow k hk).net.verts)
    (hBaseProj : ∀ r : Fin k, projVerts R_A k hk r (leafSet base) = Y)
    (hCsNd : ∀ i : Fin k, (cs i).leaves.Nodup)
    (hCsSub : ∀ i : Fin k, leafSet (cs i) ⊆ (R_A.kroneckerPow k hk).net.verts)
    (hCsDisjBase : ∀ i : Fin k, ∀ x ∈ (cs i).leaves, x ∉ base.leaves)
    (hCsDisj : ∀ i₁ i₂ : Fin k, i₁ ≠ i₂ → ∀ x ∈ (cs i₁).leaves, x ∉ (cs i₂).leaves)
    (hCsProj : ∀ i r : Fin k, projVerts R_A k hk r (leafSet (cs i)) = if r = i then Z else ∅)
    (hCsCost : ∀ i : Fin k, (R_A.kroneckerPow k hk).net.treeCost (cs i) ≤ c)
    (hBaseCost : (R_A.kroneckerPow k hk).net.treeCost base ≤ a ^ (k - 1) * c)
    (hVolY : (J.extendNat R_A.auxLen R_A.auxLen_pos).modeVol (R_A.net.subBoundary Y) ≤ a)
    (hVolYZ : (J.extendNat R_A.auxLen R_A.auxLen_pos).modeVol (R_A.net.subBoundary (Y ∪ Z)) ≤ a)
    (hStep : (J.extendNat R_A.auxLen R_A.auxLen_pos).modeVol
      (R_A.net.subBoundary Y ∪ R_A.net.subBoundary Z) ≤ c)
    (ha1 : 1 ≤ a) :
    ∀ (m : Nat) (hm : m ≤ k),
      let t := foldCopiesAux m hm base cs
      t.leaves.Nodup ∧
      leafSet t ⊆ (R_A.kroneckerPow k hk).net.verts ∧
      (∀ x ∈ t.leaves, x ∈ base.leaves ∨ ∃ i : Fin k, i.1 < m ∧ x ∈ (cs i).leaves) ∧
      (∀ r : Fin k, projVerts R_A k hk r (leafSet t) = if r.1 < m then Y ∪ Z else Y) ∧
      (R_A.kroneckerPow k hk).net.treeCost t ≤ a ^ (k - 1) * c := by
  let Dp := (R_A.kroneckerPow k hk).net
  let Jb := J.extendNat R_A.auxLen R_A.auxLen_pos
  have hProjUnion : ∀ r U₁ U₂,
      projVerts R_A k hk r (U₁ ∪ U₂) = projVerts R_A k hk r U₁ ∪ projVerts R_A k hk r U₂ := by
    intro r U₁ U₂; ext v; simp [projVerts, and_or_left]
  intro m
  induction m with
  | zero =>
      intro hm
      refine ⟨hBaseNd, hBaseSub, fun x hx => Or.inl hx, fun r => ?_, hBaseCost⟩
      simp only [foldCopiesAux, Nat.not_lt_zero, ↓reduceIte, hBaseProj r]
  | succ m ih =>
      intro hm
      obtain ⟨hNd, hSub, hMem, hProj, hCost⟩ := ih (Nat.le_of_succ_le hm)
      let prev := foldCopiesAux m (Nat.le_of_succ_le hm) base cs
      let idx : Fin k := ⟨m, hm⟩
      have hNd' : (BTree.node prev (cs idx)).leaves.Nodup := by
        rw [BTree.leaves, List.nodup_append]
        refine ⟨hNd, hCsNd idx, fun x hxP y hxC heq => ?_⟩
        subst heq
        rcases hMem x hxP with hB | ⟨i, hiLt, hiM⟩
        · exact hCsDisjBase idx x hxC hB
        · exact hCsDisj i idx (fun h => by have := congrArg Fin.val h; dsimp [idx] at this; omega)
            x hiM hxC
      have hSub' : leafSet (.node prev (cs idx)) ⊆ Dp.verts :=
        leafSet_node prev (cs idx) ▸ Finset.union_subset hSub (hCsSub idx)
      have hMem' : ∀ x ∈ (BTree.node prev (cs idx)).leaves,
          x ∈ base.leaves ∨ ∃ i : Fin k, i.1 < m + 1 ∧ x ∈ (cs i).leaves := by
        intro x hx
        rcases List.mem_append.mp hx with hP | hC
        · rcases hMem x hP with hB | ⟨i, hiLt, hiM⟩
          · exact Or.inl hB
          · exact Or.inr ⟨i, Nat.lt_succ_of_lt hiLt, hiM⟩
        · exact Or.inr ⟨idx, Nat.lt_succ_self m, hC⟩
      have hProj' : ∀ r : Fin k,
          projVerts R_A k hk r (leafSet (.node prev (cs idx))) =
            if r.1 < m + 1 then Y ∪ Z else Y := by
        intro r
        rw [leafSet_node, hProjUnion, hProj r, hCsProj idx r]
        by_cases hlt : r.1 < m
        · have hne : r ≠ idx := fun h => by have := congrArg Fin.val h; dsimp [idx] at this; omega
          have hlt' : r.1 < m + 1 := Nat.lt_succ_of_lt hlt
          simp only [hlt, hne, hlt', ↓reduceIte, Finset.union_empty]
        · by_cases heq : r = idx
          · subst heq
            simp only [lt_irrefl, ↓reduceIte, idx, Nat.lt_succ_self]
          · have hgt : ¬(r.1 < m + 1) := by
              intro h; apply heq; exact Fin.ext (by dsimp [idx]; omega)
            simp only [hlt, heq, hgt, ↓reduceIte, Finset.union_empty]
      have hStepLe : ((J.replicate k).extendNat (R_A.kroneckerPow k hk).auxLen
          (R_A.kroneckerPow k hk).auxLen_pos).modeVol (Dp.treeStepModes prev (cs idx)) ≤
          a ^ (k - 1) * c := by
        unfold HyperTensorNet.treeStepModes
        rw [subBoundary_kroneckerPow_eq R_A k hk, subBoundary_kroneckerPow_eq R_A k hk,
          modeSlice_union]
        change ((J.replicate k).extendNat (fun idx => R_A.auxLen (idx / k))
          (fun idx => R_A.auxLen_pos (idx / k))).modeVol (modeSlice k _) ≤ _
        rw [modeVol_modeSlice J R_A.auxLen R_A.auxLen_pos k hk]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ idx)]
        rw [Nat.mul_comm]
        have hIdxTerm : Jb.modeVol (R_A.net.subBoundary (projVerts R_A k hk idx (leafSet prev)) ∪
            R_A.net.subBoundary (projVerts R_A k hk idx (leafSet (cs idx)))) ≤ c := by
          rw [hProj idx, hCsProj idx idx]
          simp only [idx, lt_irrefl, ↓reduceIte]
          exact hStep
        have hOtherLe : (∏ r ∈ Finset.univ.erase idx,
            Jb.modeVol (R_A.net.subBoundary (projVerts R_A k hk r (leafSet prev)) ∪
              R_A.net.subBoundary (projVerts R_A k hk r (leafSet (cs idx))))) ≤ a ^ (k - 1) := by
          calc
            _ ≤ ∏ _r ∈ Finset.univ.erase idx, a := by
              refine Finset.prod_le_prod fun r hr => ?_
              have hne : r ≠ idx := (Finset.mem_erase.mp hr).1
              rw [hProj r, hCsProj idx r]
              simp only [hne, ↓reduceIte, R_A.net.subBoundary_eq_empty_of_disjoint
                (Finset.empty_inter _), Finset.union_empty]
              split_ifs
              · exact hVolYZ
              · exact hVolY
            _ = a ^ (k - 1) := by
              rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ idx),
                Finset.card_univ, Fintype.card_fin]
        exact Nat.mul_le_mul hOtherLe hIdxTerm
      have hCsLe : Dp.treeCost (cs idx) ≤ a ^ (k - 1) * c :=
        le_trans (hCsCost idx) (Nat.le_mul_of_pos_left c (Nat.one_le_pow _ _ ha1))
      refine ⟨hNd', hSub', hMem', hProj', ?_⟩
      dsimp only [foldCopiesAux, HyperTensorNet.treeCost]
      exact max_le hStepLe (max_le hCost hCsLe)

/-- Bottom-up `Theorem 5.1` execution-tree lifter mapping `T : BTree Nat` on `R_A.net` to either
`k` disjoint subtrees (`Sum.inl`, Case (i) no sockets) or a single combined subtree (`Sum.inr`,
Cases (ii)–(iii) `≥ 1` socket). -/
private def liftExecTree {R M : Type} [CommRing R] [DecidableEq M] {J : ModeTyping M} {ℓ : Nat}
    {A : SocketedMultilinearMap R J ℓ} (R_A : A.Realization) (k : Nat) (hk : 1 ≤ k) :
    BTree Nat → (Fin k → BTree Nat) ⊕ BTree Nat
  | .leaf v =>
      if v ∈ R_A.sockVertSet then
        Sum.inr (.leaf (liftVert R_A k hk ⟨0, hk⟩ v))
      else
        Sum.inl (fun r => .leaf (liftVert R_A k hk r v))
  | .node l r =>
      match liftExecTree R_A k hk l, liftExecTree R_A k hk r with
      | Sum.inl fl, Sum.inl fr => Sum.inl (fun i => .node (fl i) (fr i))
      | Sum.inr tl, Sum.inl fr => Sum.inr (foldCopiesAux k le_rfl tl fr)
      | Sum.inl fl, Sum.inr tr => Sum.inr (foldCopiesAux k le_rfl tr fl)
      | Sum.inr tl, Sum.inr tr => Sum.inr (.node tl tr)

/-- Master inductive invariant of `liftExecTree` (`Theorem 5.1`, Cases (i), (ii), & (iii)). -/
private theorem liftExecTree_spec {R M : Type} [CommRing R] [DecidableEq M] {J : ModeTyping M}
    {ℓ : Nat} {A : SocketedMultilinearMap R J ℓ} (R_A : A.Realization) (k : Nat) (hk : 1 ≤ k) :
    ∀ (T : BTree Nat),
      T.leaves.Nodup → leafSet T ⊆ R_A.net.verts →
      match liftExecTree R_A k hk T with
      | Sum.inl f =>
          ¬(leafSet T ∩ R_A.sockVertSet).Nonempty ∧
          (∀ i : Fin k, (f i).leaves.Nodup ∧ leafSet (f i) ⊆ (R_A.kroneckerPow k hk).net.verts ∧
            (R_A.kroneckerPow k hk).net.treeCost (f i) ≤ R_A.net.treeCost T) ∧
          (∀ i₁ i₂ : Fin k, i₁ ≠ i₂ → ∀ x ∈ (f i₁).leaves, x ∉ (f i₂).leaves) ∧
          (∀ i r : Fin k, projVerts R_A k hk r (leafSet (f i)) = if r = i then leafSet T else ∅) ∧
          (∀ i : Fin k, ∀ x ∈ (f i).leaves, ∃ u ∈ leafSet T, u ∈ R_A.core.verts ∧
            liftVert R_A k hk i u = x)
      | Sum.inr t =>
          (leafSet T ∩ R_A.sockVertSet).Nonempty ∧
          t.leaves.Nodup ∧
          leafSet t ⊆ (R_A.kroneckerPow k hk).net.verts ∧
          (∀ r : Fin k, projVerts R_A k hk r (leafSet t) = leafSet T) ∧
          (∀ x ∈ t.leaves, ∃ v ∈ leafSet T, ∃ r : Fin k, liftVert R_A k hk r v = x) ∧
          (R_A.kroneckerPow k hk).net.treeCost t ≤
            (R_A.net.amortizedCost R_A.sockVertSet T) ^ (k - 1) * R_A.net.treeCost T := by
  let Dp := (R_A.kroneckerPow k hk).net
  let Jb := J.extendNat R_A.auxLen R_A.auxLen_pos
  obtain ⟨hCore, hSock, hMem, hInj, hCoreInj⟩ := liftVert_props R_A k hk
  have hProjUnion : ∀ r U₁ U₂,
      projVerts R_A k hk r (U₁ ∪ U₂) = projVerts R_A k hk r U₁ ∪ projVerts R_A k hk r U₂ := by
    intro r U₁ U₂; ext v; simp [projVerts, and_or_left]
  intro T
  induction T with
  | leaf v =>
      intro _ hSub
      have hvNet : v ∈ R_A.net.verts := hSub (by simp)
      dsimp only [liftExecTree]
      by_cases hvs : v ∈ R_A.sockVertSet
      · simp only [hvs, ↓reduceIte]
        obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hvs
        refine ⟨⟨R_A.sockVert s, Finset.mem_inter.mpr ⟨by simp, hvs⟩⟩,
          List.nodup_singleton _,
          by rw [leafSet_leaf, Finset.singleton_subset_iff]; exact hMem ⟨0, hk⟩ hvNet,
          fun r => ?_, fun x hx => ?_, by simp [HyperTensorNet.treeCost]⟩
        · ext u
          simp only [projVerts, Finset.mem_filter, leafSet_leaf, Finset.mem_singleton]
          rw [hSock ⟨0, hk⟩ s, ← hSock r s]
          exact ⟨fun ⟨hu, heq⟩ => hInj r hu hvNet heq, fun hu => ⟨hu ▸ hvNet, hu ▸ rfl⟩⟩
        · rw [BTree.leaves, List.mem_singleton] at hx
          exact ⟨R_A.sockVert s, by simp, ⟨0, hk⟩, hx.symm⟩
      · simp only [hvs, ↓reduceIte]
        have hvc : v ∈ R_A.core.verts := by
          rcases Finset.mem_union.mp hvNet with h1 | h2
          · exact h1
          · exact absurd h2 hvs
        refine ⟨fun ⟨x, hx⟩ => hvs ((Finset.mem_singleton.mp (Finset.mem_inter.mp hx).1) ▸
            (Finset.mem_inter.mp hx).2),
          fun i => ⟨List.nodup_singleton _,
            by rw [leafSet_leaf, Finset.singleton_subset_iff]; exact hMem i hvNet, le_rfl⟩,
          fun i₁ i₂ hne x hx₁ hx₂ => ?_, fun i r => ?_, fun i x hx => ?_⟩
        · rw [BTree.leaves, List.mem_singleton] at hx₁ hx₂
          exact hne (hCoreInj i₁ i₂ hvc hvc (hx₁.symm.trans hx₂)).1
        · ext u
          simp only [projVerts, Finset.mem_filter, leafSet_leaf, Finset.mem_singleton]
          by_cases hri : r = i
          · subst hri
            simp only [↓reduceIte, Finset.mem_singleton]
            exact ⟨fun ⟨hu, heq⟩ => hInj r hu hvNet heq, fun hu => ⟨hu ▸ hvNet, hu ▸ rfl⟩⟩
          · simp only [hri, ↓reduceIte, Finset.notMem_empty, iff_false]
            rintro ⟨hu, heq⟩
            rcases Finset.mem_union.mp hu with huc | hus
            · exact hri (hCoreInj r i huc hvc heq).1
            · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hus
              rw [hSock r s] at heq
              exact Finset.disjoint_left.mp (R_A.kroneckerPow k hk).disjoint_core_sockVertSet
                (hCore i hvc).2 (heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ s))
        · rw [BTree.leaves, List.mem_singleton] at hx
          exact ⟨v, by simp, hvc, hx.symm⟩
  | node l r ihl ihr =>
      intro hNd hSub
      rw [BTree.leaves, List.nodup_append] at hNd
      have hSubL : leafSet l ⊆ R_A.net.verts :=
        Finset.subset_union_left.trans (leafSet_node l r ▸ hSub)
      have hSubR : leafSet r ⊆ R_A.net.verts :=
        Finset.subset_union_right.trans (leafSet_node l r ▸ hSub)
      have hDisjLR : ∀ a ∈ leafSet l, ∀ b ∈ leafSet r, a ≠ b :=
        fun a ha b hb => hNd.2.2 a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb)
      have hIHL := ihl hNd.1 hSubL
      have hIHR := ihr hNd.2.1 hSubR
      dsimp only [liftExecTree]
      cases hL : liftExecTree R_A k hk l with
      | inl fl =>
          rw [hL] at hIHL
          obtain ⟨hNoL, hFlProp, hFlDisj, hFlProj, hFlMem⟩ := hIHL
          cases hR : liftExecTree R_A k hk r with
          | inl fr =>
              -- Case (i): neither `l` nor `r` has sockets.
              rw [hR] at hIHR
              obtain ⟨hNoR, hFrProp, hFrDisj, hFrProj, hFrMem⟩ := hIHR
              have hNoLR : ¬(leafSet (.node l r) ∩ R_A.sockVertSet).Nonempty := by
                rintro ⟨x, hx⟩
                obtain ⟨hxLR, hxS⟩ := Finset.mem_inter.mp hx
                rcases Finset.mem_union.mp (leafSet_node l r ▸ hxLR) with hxL | hxR
                · exact hNoL ⟨x, Finset.mem_inter.mpr ⟨hxL, hxS⟩⟩
                · exact hNoR ⟨x, Finset.mem_inter.mpr ⟨hxR, hxS⟩⟩
              have hCrossDisj : ∀ i₁ i₂ : Fin k, ∀ x ∈ (fl i₁).leaves, x ∉ (fr i₂).leaves := by
                intro i₁ i₂ x hx₁ hx₂
                obtain ⟨u₁, hu₁L, hu₁C, hEq₁⟩ := hFlMem i₁ x hx₁
                obtain ⟨u₂, hu₂R, hu₂C, hEq₂⟩ := hFrMem i₂ x hx₂
                exact hDisjLR u₁ hu₁L u₂ hu₂R (hCoreInj i₁ i₂ hu₁C hu₂C (hEq₁.trans hEq₂.symm)).2
              refine ⟨hNoLR, fun i => ?_, fun i₁ i₂ hne x hx₁ hx₂ => ?_, fun i j => ?_,
                fun i x hx => ?_⟩
              · have hNdI : (BTree.node (fl i) (fr i)).leaves.Nodup := by
                  rw [BTree.leaves, List.nodup_append]
                  exact ⟨(hFlProp i).1, (hFrProp i).1, fun x hx1 y hx2 heq =>
                    hCrossDisj i i x hx1 (heq ▸ hx2)⟩
                have hSubI : leafSet (.node (fl i) (fr i)) ⊆ Dp.verts :=
                  leafSet_node _ _ ▸ Finset.union_subset (hFlProp i).2.1 (hFrProp i).2.1
                have hStepI : ((J.replicate k).extendNat (R_A.kroneckerPow k hk).auxLen
                    (R_A.kroneckerPow k hk).auxLen_pos).modeVol (Dp.treeStepModes (fl i) (fr i)) =
                    Jb.modeVol (R_A.net.treeStepModes l r) := by
                  unfold HyperTensorNet.treeStepModes
                  rw [subBoundary_kroneckerPow_eq R_A k hk, subBoundary_kroneckerPow_eq R_A k hk,
                    modeSlice_union]
                  change ((J.replicate k).extendNat (fun idx => R_A.auxLen (idx / k))
                    (fun idx => R_A.auxLen_pos (idx / k))).modeVol (modeSlice k _) = _
                  rw [modeVol_modeSlice J R_A.auxLen R_A.auxLen_pos k hk]
                  rw [Finset.prod_eq_single i]
                  · simp only [hFlProj i i, hFrProj i i, ↓reduceIte]; rfl
                  · intro j _ hji
                    simp only [hFlProj i j, hFrProj i j, hji, ↓reduceIte,
                      R_A.net.subBoundary_eq_empty_of_disjoint (Finset.empty_inter _),
                      Finset.union_empty, ModeTyping.modeVol_empty]
                  · intro hi; exact absurd (Finset.mem_univ i) hi
                have hCostI : Dp.treeCost (.node (fl i) (fr i)) ≤ R_A.net.treeCost (.node l r) := by
                  dsimp only [HyperTensorNet.treeCost]
                  rw [hStepI]
                  exact max_le_max_left _ (max_le_max (hFlProp i).2.2 (hFrProp i).2.2)
                exact ⟨hNdI, hSubI, hCostI⟩
              · rcases List.mem_append.mp hx₁ with h1 | h1 <;>
                  rcases List.mem_append.mp hx₂ with h2 | h2
                · exact hFlDisj i₁ i₂ hne x h1 h2
                · exact hCrossDisj i₁ i₂ x h1 h2
                · exact hCrossDisj i₂ i₁ x h2 h1
                · exact hFrDisj i₁ i₂ hne x h1 h2
              · rw [leafSet_node, hProjUnion, hFlProj i j, hFrProj i j]
                by_cases hji : j = i
                · simp only [hji, ↓reduceIte, leafSet_node]
                · simp only [hji, ↓reduceIte, Finset.union_empty]
              · rcases List.mem_append.mp hx with h1 | h2
                · obtain ⟨u, hu, huc, heq⟩ := hFlMem i x h1
                  exact ⟨u, (leafSet_node l r).symm ▸ Finset.mem_union_left _ hu, huc, heq⟩
                · obtain ⟨u, hu, huc, heq⟩ := hFrMem i x h2
                  exact ⟨u, (leafSet_node l r).symm ▸ Finset.mem_union_right _ hu, huc, heq⟩
          | inr tr =>
              -- Case (ii-R): `r` has sockets, `l` does not.
              rw [hR] at hIHR
              obtain ⟨hHasR, hTrNd, hTrSub, hTrProj, hTrMem, hTrCost⟩ := hIHR
              have hHasLR : (leafSet (.node l r) ∩ R_A.sockVertSet).Nonempty := by
                obtain ⟨x, hx⟩ := hHasR
                exact ⟨x, Finset.mem_inter.mpr ⟨(leafSet_node l r).symm ▸
                  Finset.mem_union_right _ (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩⟩
              have hDisjFlTr : ∀ i : Fin k, ∀ x ∈ (fl i).leaves, x ∉ tr.leaves := by
                intro i x hxL hxR
                obtain ⟨u, huL, huC, hEqL⟩ := hFlMem i x hxL
                obtain ⟨v, hvR, r', hEqR⟩ := hTrMem x hxR
                rcases Finset.mem_union.mp (hSubR hvR) with hvC | hvS
                · exact hDisjLR u huL v hvR (hCoreInj i r' huC hvC (hEqL.trans hEqR.symm)).2
                · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hvS
                  rw [hSock r' s] at hEqR
                  exact Finset.disjoint_left.mp (R_A.kroneckerPow k hk).disjoint_core_sockVertSet
                    (hCore i huC).2 ((hEqL.trans hEqR.symm) ▸ Finset.mem_image_of_mem _ (Finset.mem_univ s))
              let a := R_A.net.amortizedCost R_A.sockVertSet (.node l r)
              let c := R_A.net.treeCost (.node l r)
              have hStepAmort : R_A.net.amortizedStepCost R_A.sockVertSet l r =
                  max (Jb.modeVol (R_A.net.subBoundary (leafSet (.node l r))))
                    (Jb.modeVol (R_A.net.subBoundary (leafSet r))) := by
                dsimp only [HyperTensorNet.amortizedStepCost]
                simp only [hNoL, hHasR, ↓reduceIte]; rfl
              have hVolR : Jb.modeVol (R_A.net.subBoundary (leafSet r)) ≤ a :=
                le_trans (le_max_right _ _) (by rw [← hStepAmort]; exact le_max_left _ _)
              have hVolRL : Jb.modeVol (R_A.net.subBoundary (leafSet r ∪ leafSet l)) ≤ a := by
                rw [Finset.union_comm, ← leafSet_node]
                exact le_trans (le_max_left _ _) (by rw [← hStepAmort]; exact le_max_left _ _)
              have hStepC : Jb.modeVol (R_A.net.subBoundary (leafSet r) ∪ R_A.net.subBoundary (leafSet l)) ≤ c := by
                rw [Finset.union_comm]; exact le_max_left _ _
              have hTrCost' : Dp.treeCost tr ≤ a ^ (k - 1) * c :=
                le_trans hTrCost (pow_pred_mul_le (le_trans (le_max_right _ _) (le_max_right _ _))
                  (le_trans (le_max_right _ _) (le_max_right _ _)))
              have hFlCost' : ∀ i : Fin k, Dp.treeCost (fl i) ≤ c := fun i =>
                le_trans (hFlProp i).2.2 (le_trans (le_max_left _ _) (le_max_right _ _))
              obtain ⟨hNd', hSub', hMem', hProj', hCost'⟩ :=
                foldCopiesAux_spec R_A k hk tr fl (leafSet r) (leafSet l) a c
                  hTrNd hTrSub hTrProj (fun i => (hFlProp i).1) (fun i => (hFlProp i).2.1)
                  hDisjFlTr hFlDisj hFlProj hFlCost' hTrCost' hVolR hVolRL hStepC
                  (R_A.net.one_le_amortizedCost R_A.sockVertSet _) k le_rfl
              refine ⟨hHasLR, hNd', hSub', fun j => ?_, fun x hx => ?_, hCost'⟩
              · rw [hProj' j]; simp only [j.2, ↓reduceIte, Finset.union_comm, ← leafSet_node]
              · rcases hMem' x hx with h1 | ⟨i, _, h2⟩
                · obtain ⟨v, hvR, r', heq⟩ := hTrMem x h1
                  exact ⟨v, (leafSet_node l r).symm ▸ Finset.mem_union_right _ hvR, r', heq⟩
                · obtain ⟨u, huL, _, heq⟩ := hFlMem i x h2
                  exact ⟨u, (leafSet_node l r).symm ▸ Finset.mem_union_left _ huL, i, heq⟩
      | inr tl =>
          rw [hL] at hIHL
          obtain ⟨hHasL, hTlNd, hTlSub, hTlProj, hTlMem, hTlCost⟩ := hIHL
          cases hR : liftExecTree R_A k hk r with
          | inl fr =>
              -- Case (ii-L): `l` has sockets, `r` does not.
              rw [hR] at hIHR
              obtain ⟨hNoR, hFrProp, hFrDisj, hFrProj, hFrMem⟩ := hIHR
              have hHasLR : (leafSet (.node l r) ∩ R_A.sockVertSet).Nonempty := by
                obtain ⟨x, hx⟩ := hHasL
                exact ⟨x, Finset.mem_inter.mpr ⟨(leafSet_node l r).symm ▸
                  Finset.mem_union_left _ (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩⟩
              have hDisjFrTl : ∀ i : Fin k, ∀ x ∈ (fr i).leaves, x ∉ tl.leaves := by
                intro i x hxR hxL
                obtain ⟨u, huR, huC, hEqR⟩ := hFrMem i x hxR
                obtain ⟨v, hvL, r', hEqL⟩ := hTlMem x hxL
                rcases Finset.mem_union.mp (hSubL hvL) with hvC | hvS
                · exact hDisjLR v hvL u huR (hCoreInj r' i hvC huC (hEqL.trans hEqR.symm)).2
                · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hvS
                  rw [hSock r' s] at hEqL
                  exact Finset.disjoint_left.mp (R_A.kroneckerPow k hk).disjoint_core_sockVertSet
                    (hCore i huC).2 ((hEqR.trans hEqL.symm) ▸ Finset.mem_image_of_mem _ (Finset.mem_univ s))
              let a := R_A.net.amortizedCost R_A.sockVertSet (.node l r)
              let c := R_A.net.treeCost (.node l r)
              have hStepAmort : R_A.net.amortizedStepCost R_A.sockVertSet l r =
                  max (Jb.modeVol (R_A.net.subBoundary (leafSet (.node l r))))
                    (Jb.modeVol (R_A.net.subBoundary (leafSet l))) := by
                dsimp only [HyperTensorNet.amortizedStepCost]
                simp only [hHasL, hNoR, ↓reduceIte]; rfl
              have hVolL : Jb.modeVol (R_A.net.subBoundary (leafSet l)) ≤ a :=
                le_trans (le_max_right _ _) (by rw [← hStepAmort]; exact le_max_left _ _)
              have hVolLR : Jb.modeVol (R_A.net.subBoundary (leafSet l ∪ leafSet r)) ≤ a := by
                rw [← leafSet_node]
                exact le_trans (le_max_left _ _) (by rw [← hStepAmort]; exact le_max_left _ _)
              have hStepC : Jb.modeVol (R_A.net.subBoundary (leafSet l) ∪ R_A.net.subBoundary (leafSet r)) ≤ c :=
                le_max_left _ _
              have hTlCost' : Dp.treeCost tl ≤ a ^ (k - 1) * c :=
                le_trans hTlCost (pow_pred_mul_le (le_trans (le_max_left _ _) (le_max_right _ _))
                  (le_trans (le_max_left _ _) (le_max_right _ _)))
              have hFrCost' : ∀ i : Fin k, Dp.treeCost (fr i) ≤ c := fun i =>
                le_trans (hFrProp i).2.2 (le_trans (le_max_right _ _) (le_max_right _ _))
              obtain ⟨hNd', hSub', hMem', hProj', hCost'⟩ :=
                foldCopiesAux_spec R_A k hk tl fr (leafSet l) (leafSet r) a c
                  hTlNd hTlSub hTlProj (fun i => (hFrProp i).1) (fun i => (hFrProp i).2.1)
                  hDisjFrTl hFrDisj hFrProj hFrCost' hTlCost' hVolL hVolLR hStepC
                  (R_A.net.one_le_amortizedCost R_A.sockVertSet _) k le_rfl
              refine ⟨hHasLR, hNd', hSub', fun j => ?_, fun x hx => ?_, hCost'⟩
              · rw [hProj' j]; simp only [j.2, ↓reduceIte, ← leafSet_node]
              · rcases hMem' x hx with h1 | ⟨i, _, h2⟩
                · obtain ⟨v, hvL, r', heq⟩ := hTlMem x h1
                  exact ⟨v, (leafSet_node l r).symm ▸ Finset.mem_union_left _ hvL, r', heq⟩
                · obtain ⟨u, huR, _, heq⟩ := hFrMem i x h2
                  exact ⟨u, (leafSet_node l r).symm ▸ Finset.mem_union_right _ huR, i, heq⟩
          | inr tr =>
              -- Case (iii): both `l` and `r` have sockets.
              rw [hR] at hIHR
              obtain ⟨hHasR, hTrNd, hTrSub, hTrProj, hTrMem, hTrCost⟩ := hIHR
              have hHasLR : (leafSet (.node l r) ∩ R_A.sockVertSet).Nonempty := by
                obtain ⟨x, hx⟩ := hHasL
                exact ⟨x, Finset.mem_inter.mpr ⟨(leafSet_node l r).symm ▸
                  Finset.mem_union_left _ (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩⟩
              have hNd' : (BTree.node tl tr).leaves.Nodup := by
                rw [BTree.leaves, List.nodup_append]
                refine ⟨hTlNd, hTrNd, fun x hxL y hxR heq => ?_⟩
                subst heq
                obtain ⟨u, huL, r₁, hEqL⟩ := hTlMem x hxL
                obtain ⟨v, hvR, r₂, hEqR⟩ := hTrMem x hxR
                rcases Finset.mem_union.mp (hSubL huL) with huC | huS <;>
                  rcases Finset.mem_union.mp (hSubR hvR) with hvC | hvS
                · exact hDisjLR u huL v hvR (hCoreInj r₁ r₂ huC hvC (hEqL.trans hEqR.symm)).2
                · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hvS
                  rw [hSock r₂ s] at hEqR
                  exact Finset.disjoint_left.mp (R_A.kroneckerPow k hk).disjoint_core_sockVertSet
                    (hCore r₁ huC).2 ((hEqL.trans hEqR.symm) ▸ Finset.mem_image_of_mem _ (Finset.mem_univ s))
                · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp huS
                  rw [hSock r₁ s] at hEqL
                  exact Finset.disjoint_left.mp (R_A.kroneckerPow k hk).disjoint_core_sockVertSet
                    (hCore r₂ hvC).2 ((hEqR.trans hEqL.symm) ▸ Finset.mem_image_of_mem _ (Finset.mem_univ s))
                · obtain ⟨s₁, _, rfl⟩ := Finset.mem_image.mp huS
                  obtain ⟨s₂, _, rfl⟩ := Finset.mem_image.mp hvS
                  rw [hSock r₁ s₁] at hEqL; rw [hSock r₂ s₂] at hEqR
                  have hsEq := (R_A.kroneckerPow k hk).sockVert_injective (hEqL.trans hEqR.symm)
                  exact hDisjLR _ huL _ hvR (congrArg R_A.sockVert hsEq)
              have hSub' : leafSet (.node tl tr) ⊆ Dp.verts :=
                leafSet_node tl tr ▸ Finset.union_subset hTlSub hTrSub
              have hProj' : ∀ j : Fin k, projVerts R_A k hk j (leafSet (.node tl tr)) =
                  leafSet (.node l r) := fun j => by
                rw [leafSet_node, hProjUnion, hTlProj j, hTrProj j, leafSet_node]
              have hMem' : ∀ x ∈ (BTree.node tl tr).leaves,
                  ∃ v ∈ leafSet (.node l r), ∃ j : Fin k, liftVert R_A k hk j v = x := by
                intro x hx
                rcases List.mem_append.mp hx with h1 | h2
                · obtain ⟨v, hvL, j, heq⟩ := hTlMem x h1
                  exact ⟨v, (leafSet_node l r).symm ▸ Finset.mem_union_left _ hvL, j, heq⟩
                · obtain ⟨v, hvR, j, heq⟩ := hTrMem x h2
                  exact ⟨v, (leafSet_node l r).symm ▸ Finset.mem_union_right _ hvR, j, heq⟩
              let a := R_A.net.amortizedCost R_A.sockVertSet (.node l r)
              let c := R_A.net.treeCost (.node l r)
              have hStepAmort : R_A.net.amortizedStepCost R_A.sockVertSet l r =
                  Jb.modeVol (R_A.net.treeStepModes l r) := by
                dsimp only [HyperTensorNet.amortizedStepCost]
                simp only [hHasL, hHasR, ↓reduceIte]
                rfl
              have hStepLeA : Jb.modeVol (R_A.net.treeStepModes l r) ≤ a :=
                hStepAmort ▸ le_max_left _ _
              have hStepLeC : Jb.modeVol (R_A.net.treeStepModes l r) ≤ c := le_max_left _ _
              have hStepPow : ((J.replicate k).extendNat (R_A.kroneckerPow k hk).auxLen
                  (R_A.kroneckerPow k hk).auxLen_pos).modeVol (Dp.treeStepModes tl tr) ≤
                  a ^ (k - 1) * c := by
                unfold HyperTensorNet.treeStepModes
                rw [subBoundary_kroneckerPow_eq R_A k hk, subBoundary_kroneckerPow_eq R_A k hk,
                  modeSlice_union]
                change ((J.replicate k).extendNat (fun idx => R_A.auxLen (idx / k))
                  (fun idx => R_A.auxLen_pos (idx / k))).modeVol (modeSlice k _) ≤ _
                rw [modeVol_modeSlice J R_A.auxLen R_A.auxLen_pos k hk]
                simp only [hTlProj, hTrProj, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
                have hkEq : k = (k - 1) + 1 := by omega
                conv_lhs => rw [hkEq, pow_succ]
                exact Nat.mul_le_mul (Nat.pow_le_pow_left hStepLeA (k - 1)) hStepLeC
              have hCostL : Dp.treeCost tl ≤ a ^ (k - 1) * c :=
                le_trans hTlCost (pow_pred_mul_le (le_trans (le_max_left _ _) (le_max_right _ _))
                  (le_trans (le_max_left _ _) (le_max_right _ _)))
              have hCostR : Dp.treeCost tr ≤ a ^ (k - 1) * c :=
                le_trans hTrCost (pow_pred_mul_le (le_trans (le_max_right _ _) (le_max_right _ _))
                  (le_trans (le_max_right _ _) (le_max_right _ _)))
              refine ⟨hHasLR, hNd', hSub', hProj', hMem', ?_⟩
              dsimp only [HyperTensorNet.treeCost]
              exact max_le hStepPow (max_le hCostL hCostR)

/-- **Theorem 1.3 / Theorem 5.1 — Amortized Kronecker Submultiplicativity
(`mapCost_kroneckerPow_le`):**
for every socketed `ℓ`-linear map `A` (`1 ≤ ℓ`), every `k ≥ 1`, every loopless realization
`R_A : A.Realization`, and every binary execution tree `T` (`R_A.net.IsExecTree T`):
1. `(A.kroneckerPow k).mapCost ≤ (R_A.net.amortizedCost R_A.sockVertSet T) ^ (k - 1) * R_A.net.treeCost T`;
2. this bound is realized by `R_A.kroneckerPow k hk`, whose network has at most `k * |V(R_A.net)|`
   vertices (exact count `k * |V(R_A.core)| + ℓ`). -/
theorem SocketedMultilinearMap.mapCost_kroneckerPow_le {R M : Type} [CommRing R] [DecidableEq M]
    {J : ModeTyping M} {ℓ : Nat} (hℓ : 1 ≤ ℓ) (A : SocketedMultilinearMap R J ℓ)
    (R_A : A.Realization) (hLoop : R_A.net.IsLoopless) (T : BTree Nat) (hExec : R_A.net.IsExecTree T)
    (k : Nat) (hk : 1 ≤ k) :
    (A.kroneckerPow k).mapCost ≤
      (R_A.net.amortizedCost R_A.sockVertSet T) ^ (k - 1) * R_A.net.treeCost T ∧
    (R_A.kroneckerPow k hk).net.verts.card ≤ k * R_A.net.verts.card := by
  have hSpec := liftExecTree_spec R_A k hk T hExec.1 (hExec.2 ▸ Finset.Subset.refl _)
  have hHasSock : (leafSet T ∩ R_A.sockVertSet).Nonempty := by
    refine ⟨R_A.sockVert ⟨0, hℓ⟩, Finset.mem_inter.mpr ⟨?_,
      Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩⟩
    rw [hExec.2]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  cases hLift : liftExecTree R_A k hk T with
  | inl f =>
      rw [hLift] at hSpec
      exact False.elim (hSpec.1 hHasSock)
  | inr Tpow =>
      rw [hLift] at hSpec
      obtain ⟨_, hNd, hSub, hProj, _, hCostLe⟩ := hSpec
      obtain ⟨hCore, hSock, _, _, _⟩ := liftVert_props R_A k hk
      have hLeafEq : leafSet Tpow = (R_A.kroneckerPow k hk).net.verts := by
        apply Finset.Subset.antisymm hSub
        intro w hw
        rcases Finset.mem_union.mp hw with hwc | hws
        · obtain ⟨⟨r, u⟩, hru, rfl⟩ := Finset.mem_image.mp hwc
          have hu : u ∈ R_A.core.verts := (Finset.mem_product.mp hru).2
          have huP : u ∈ projVerts R_A k hk r (leafSet Tpow) := by
            rw [hProj r, hExec.2]; exact Finset.mem_union_left _ hu
          rw [← (hCore r hu).1]
          exact (Finset.mem_filter.mp huP).2
        · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hws
          have hsP : R_A.sockVert s ∈ projVerts R_A k hk ⟨0, hk⟩ (leafSet Tpow) := by
            rw [hProj ⟨0, hk⟩, hExec.2]
            exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ s))
          change (R_A.kroneckerPow k hk).sockVert s ∈ leafSet Tpow
          rw [← hSock ⟨0, hk⟩ s]
          exact (Finset.mem_filter.mp hsP).2
      have hMinLe := ((R_A.kroneckerPow k hk).net.exists_minCost_execTree
        ((R_A.kroneckerPow k hk).netWith_verts_nonempty _)
        (R_A.isLoopless_kroneckerPow k hk hLoop)).1 Tpow ⟨hNd, hLeafEq⟩
      refine ⟨le_trans ((A.kroneckerPow k).mapCost_le_of_realization (R_A.kroneckerPow k hk))
        (le_trans hMinLe hCostLe), (R_A.kroneckerPow_verts_card k hk).2⟩

/-! ## Section 4: Low-Rank Star Realizations (`Corollary 5.2`) & Explicit Strassen `(2, 7)` -/

/-- Explicit rank-`r` outer-product decomposition of a socketed `ℓ`-linear map `A` (`Corollary 5.2`). -/
structure MultilinearRankDecomp {R M : Type} [CommRing R] [DecidableEq M] {J : ModeTyping M}
    {ℓ : Nat} (A : SocketedMultilinearMap R J ℓ) (r : Nat) where
  -- Input socket factor tensors `F_in t s ∈ R^{J(E_s)}`.
  inFactor : Fin r → ∀ s : Fin ℓ, ModeTensor R J (A.inSockets s)
  -- Output socket factor tensor `F_out t ∈ R^{J(E')}`.
  outFactor : Fin r → ModeTensor R J A.outSocket
  -- Exact outer-product decomposition `T̂(A)_j = ∑ t, (∏ s, F_in t s) * F_out t`.
  decomp : ∀ j : ModePos J A.allModes,
    A.coeff j =
      ∑ t : Fin r,
        (∏ s : Fin ℓ, inFactor t s (resPos (A.inSocket_sub_allModes s) j)) *
          outFactor t (resPos Finset.subset_union_right j)

/-- Maximum socket volume `m = max(|J(E')|, max_{s : Fin ℓ} |J(E_s)|)` of `A` (`Corollary 5.2`). -/
def SocketedMultilinearMap.maxSocketVol {R M : Type} [DecidableEq M] {J : ModeTyping M} {ℓ : Nat}
    (A : SocketedMultilinearMap R J ℓ) : Nat :=
  max (J.modeVol A.outSocket) ((Finset.univ : Finset (Fin ℓ)).sup fun s => J.modeVol (A.inSockets s))

/-- Every input socket volume is at most `A.maxSocketVol`. -/
theorem SocketedMultilinearMap.inSocket_vol_le_maxSocketVol {R M : Type} [DecidableEq M]
    {J : ModeTyping M} {ℓ : Nat} (A : SocketedMultilinearMap R J ℓ) (s : Fin ℓ) :
    J.modeVol (A.inSockets s) ≤ A.maxSocketVol :=
  le_trans (Finset.le_sup (f := fun s => J.modeVol (A.inSockets s)) (Finset.mem_univ s))
    (le_max_right _ _)

/-- Output socket volume is at most `A.maxSocketVol`. -/
theorem SocketedMultilinearMap.outSocket_vol_le_maxSocketVol {R M : Type} [DecidableEq M]
    {J : ModeTyping M} {ℓ : Nat} (A : SocketedMultilinearMap R J ℓ) :
    J.modeVol A.outSocket ≤ A.maxSocketVol :=
  le_max_left _ _

/-- Star-topology realization of `A` from a rank-`r` outer-product decomposition (`Corollary 5.2`,
Fig. `(26)`): core vertices `0, …, ℓ - 1` carry the `ℓ` input factors and vertex `ℓ` carries the
output factor, joined by a single shared internal rank mode `.inr 0` of length `r`. -/
def MultilinearRankDecomp.starRealization {R M : Type} [CommRing R] [DecidableEq M]
    {J : ModeTyping M} {ℓ r : Nat} {A : SocketedMultilinearMap R J ℓ}
    (_hℓ : 1 ≤ ℓ) (hr : 1 ≤ r) (D : MultilinearRankDecomp A r) : A.Realization :=
  let auxLen : Nat → Nat := fun _ => r
  let hAux : ∀ m, 1 ≤ auxLen m := fun _ => hr
  let J' := J.extendNat auxLen hAux
  let rankM : M ⊕ Nat := .inr 0
  let vertsC : Finset Nat := Finset.range (ℓ + 1)
  let modesC : Finset (M ⊕ Nat) := insert rankM (embedModes A.allModes)
  let bndC : Finset (M ⊕ Nat) := embedModes A.allModes
  let incC : Nat → Finset (M ⊕ Nat) := fun v =>
    if hv : v < ℓ then insert rankM (embedModes (A.inSockets ⟨v, hv⟩))
    else if v = ℓ then insert rankM (embedModes A.outSocket)
    else ∅
  have hNondeg : ∀ e ∈ modesC, ∃ v ∈ vertsC, e ∈ incC v := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | heAll
    · refine ⟨ℓ, Finset.mem_range.mpr (Nat.lt_succ_self ℓ), ?_⟩
      dsimp only [incC]; simp only [lt_irrefl, ↓reduceDIte, ↓reduceIte, Finset.mem_insert_self]
    · obtain ⟨a, haAll, haEq⟩ := Finset.mem_map.mp heAll
      change Sum.inl a = e at haEq; subst haEq
      rcases Finset.mem_union.mp haAll with haIn | haOut
      · obtain ⟨s, _, has⟩ := Finset.mem_biUnion.mp haIn
        refine ⟨s.1, Finset.mem_range.mpr (Nat.lt_succ_of_lt s.2), ?_⟩
        dsimp only [incC]; simp only [s.2, ↓reduceDIte]
        exact Finset.mem_insert_of_mem ((mem_embedModes _ _).mpr has)
      · refine ⟨ℓ, Finset.mem_range.mpr (Nat.lt_succ_self ℓ), ?_⟩
        dsimp only [incC]; simp only [lt_irrefl, ↓reduceDIte, ↓reduceIte]
        exact Finset.mem_insert_of_mem ((mem_embedModes _ _).mpr haOut)
  let coreC : HyperTensorNet R J' :=
    { verts := vertsC
      modes := modesC
      boundary := bndC
      inc := incC
      boundary_sub := Finset.subset_insert rankM bndC
      inc_sub := fun v _ => by
        dsimp only [incC, modesC]
        split_ifs with hv hv'
        · exact Finset.insert_subset_insert rankM (embedModes_mono (A.inSocket_sub_allModes _))
        · exact Finset.insert_subset_insert rankM (embedModes_mono Finset.subset_union_right)
        · exact Finset.empty_subset _
      inc_outside := fun v hv => by
        have hge : ℓ + 1 ≤ v := by
          have := mt Finset.mem_range.mpr hv; omega
        dsimp only [incC]
        have h1 : ¬(v < ℓ) := by omega
        have h2 : v ≠ ℓ := by omega
        simp only [h1, h2, ↓reduceDIte, ↓reduceIte]
      nondegenerate := hNondeg
      tensor := fun v p =>
        if hv : v < ℓ then
          have hSubIn : embedModes (A.inSockets ⟨v, hv⟩) ⊆ incC v := by
            dsimp only [incC]; simp only [hv, ↓reduceDIte]; exact Finset.subset_insert _ _
          have hMemR : rankM ∈ incC v := by
            dsimp only [incC]; simp only [hv, ↓reduceDIte]; exact Finset.mem_insert_self _ _
          D.inFactor (p ⟨rankM, hMemR⟩) ⟨v, hv⟩ (embedModePos J auxLen hAux (resPos hSubIn p))
        else if hv' : v = ℓ then
          have hSubOut : embedModes A.outSocket ⊆ incC v := by
            dsimp only [incC]; simp only [hv, hv', lt_irrefl, ↓reduceDIte, ↓reduceIte]
            exact Finset.subset_insert rankM (embedModes A.outSocket)
          have hMemR : rankM ∈ incC v := by
            dsimp only [incC]; simp only [hv, hv', lt_irrefl, ↓reduceDIte, ↓reduceIte]
            exact Finset.mem_insert_self rankM (embedModes A.outSocket)
          D.outFactor (p ⟨rankM, hMemR⟩) (embedModePos J auxLen hAux (resPos hSubOut p))
        else
          0 }
  have hDiffEq : coreC.modes \ coreC.boundary = {rankM} := by
    change insert rankM bndC \ bndC = {rankM}
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | hx, hnx⟩
      · rfl
      · exact absurd hx hnx
    · rintro rfl
      exact ⟨Or.inl rfl, inr_notMem_embedModes A.allModes 0⟩
  let eqR : ModePos J' (coreC.modes \ coreC.boundary) ≃ Fin r :=
    { toFun := fun p => p ⟨rankM, hDiffEq ▸ Finset.mem_singleton_self rankM⟩
      invFun := fun t ⟨x, hx⟩ =>
        have hxr : x = rankM := Finset.mem_singleton.mp (hDiffEq ▸ hx)
        hxr ▸ t
      left_inv := fun p => by
        funext ⟨x, hx⟩
        have hxr : x = rankM := Finset.mem_singleton.mp (hDiffEq ▸ hx)
        subst hxr; rfl
      right_inv := fun t => rfl }
  { auxLen := auxLen
    auxLen_pos := hAux
    core := coreC
    core_nonempty := ⟨ℓ, Finset.mem_range.mpr (Nat.lt_succ_self ℓ)⟩
    core_boundary := rfl
    core_eval := fun j => by
      unfold HyperTensorNet.evalTensor
      rw [← Equiv.sum_comp eqR.symm, D.decomp j]
      refine Finset.sum_congr rfl fun t _ => ?_
      change (∏ v ∈ Finset.range (ℓ + 1), _) = _
      rw [Finset.prod_range_succ]
      have hRHS : (∏ s : Fin ℓ, D.inFactor t s (resPos (A.inSocket_sub_allModes s) j)) =
          ∏ i ∈ Finset.range ℓ,
            if hi : i < ℓ then D.inFactor t ⟨i, hi⟩ (resPos (A.inSocket_sub_allModes ⟨i, hi⟩) j)
            else 1 := by
        rw [← Fin.prod_univ_eq_prod_range]
        refine Finset.prod_congr rfl fun s _ => by simp [s.2]
      rw [hRHS]
      congr 1
      · rw [← Finset.prod_attach (Finset.range ℓ)]
        conv_rhs => rw [← Finset.prod_attach (Finset.range ℓ)]
        refine Finset.prod_congr rfl fun ⟨v, hv⟩ _ => ?_
        have hvLt : v < ℓ := Finset.mem_range.mp hv
        dsimp only [coreC]
        simp only [hvLt, ↓reduceDIte]
        have hRankNotB : rankM ∉ coreC.boundary := inr_notMem_embedModes A.allModes 0
        have hT : gluePos (coreC.inc_sub_boundary_union_sdiff v)
            ((equivPosOfEq rfl).symm ((embedModePos J auxLen hAux).symm j))
            (eqR.symm t) ⟨rankM, by
              change rankM ∈ incC v; dsimp only [incC]; simp [hvLt]⟩ = t := by
          simp only [gluePos, hRankNotB, ↓reduceDIte]; rfl
        rw [hT]
        congr 1
        funext ⟨a, ha⟩
        have haB : Sum.inl a ∈ bndC :=
          (mem_embedModes A.allModes a).mpr (A.inSocket_sub_allModes ⟨v, hvLt⟩ ha)
        simp only [embedModePos_apply, embedModePos_symm_inl, resPos, gluePos, haB, ↓reduceDIte,
          equivPosOfEq, Equiv.coe_fn_symm_mk]
      · dsimp only [coreC]
        simp only [lt_irrefl, ↓reduceDIte]
        have hRankNotB : rankM ∉ coreC.boundary := inr_notMem_embedModes A.allModes 0
        have hT : gluePos (coreC.inc_sub_boundary_union_sdiff ℓ)
            ((equivPosOfEq rfl).symm ((embedModePos J auxLen hAux).symm j))
            (eqR.symm t) ⟨rankM, by
              change rankM ∈ incC ℓ; dsimp only [incC]
              simp only [lt_irrefl, ↓reduceDIte, ↓reduceIte, Finset.mem_insert_self]⟩ = t := by
          simp only [gluePos, hRankNotB, ↓reduceDIte]; rfl
        rw [hT]
        congr 1
        funext ⟨a, ha⟩
        have haB : Sum.inl a ∈ bndC :=
          (mem_embedModes A.allModes a).mpr (Finset.mem_union_right _ ha)
        simp only [embedModePos_apply, embedModePos_symm_inl, resPos, gluePos, haB, ↓reduceDIte,
          equivPosOfEq, Equiv.coe_fn_symm_mk] }

/-- Core of `starRealization` is loopless (its sole internal mode `.inr 0` touches `0` and `ℓ`). -/
theorem MultilinearRankDecomp.starRealization_loopless {R M : Type} [CommRing R] [DecidableEq M]
    {J : ModeTyping M} {ℓ r : Nat} {A : SocketedMultilinearMap R J ℓ}
    (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r) (D : MultilinearRankDecomp A r) :
    (D.starRealization hℓ hr).net.IsLoopless := by
  refine (D.starRealization hℓ hr).isLoopless_netWith ?_ _
  intro e ⟨heM, heNB, hcard⟩
  rcases Finset.mem_insert.mp heM with rfl | heB
  · have h0 : 0 ∈ (D.starRealization hℓ hr).core.incVerts (.inr 0) := by
      rw [HyperTensorNet.mem_incVerts]
      refine ⟨Finset.mem_range.mpr (by omega), ?_⟩
      change Sum.inr 0 ∈ if hv : 0 < ℓ then _ else _
      simp only [show 0 < ℓ by omega, ↓reduceDIte, Finset.mem_insert_self]
    have hL : ℓ ∈ (D.starRealization hℓ hr).core.incVerts (.inr 0) := by
      rw [HyperTensorNet.mem_incVerts]
      refine ⟨Finset.mem_range.mpr (Nat.lt_succ_self ℓ), ?_⟩
      change Sum.inr 0 ∈ if hv : ℓ < ℓ then _ else _
      simp only [lt_irrefl, ↓reduceDIte, ↓reduceIte, Finset.mem_insert_self]
    have h2 : 2 ≤ ((D.starRealization hℓ hr).core.incVerts (.inr 0)).card :=
      Finset.one_lt_card.mpr ⟨0, h0, ℓ, hL, by omega⟩
    omega
  · exact heNB heB

/-- Star execution tree `T_star` pairing each socket vertex `(ℓ + 1 + s)` with its input factor `s`,
folding the `ℓ` pairs together, and finishing with output factor vertex `ℓ` (`Corollary 5.2`). -/
private def starPairFold (ℓ : Nat) : Nat → BTree Nat
  | 0 => .node (.leaf (ℓ + 1 + 0)) (.leaf 0)
  | m + 1 => .node (starPairFold ℓ m) (.node (.leaf (ℓ + 1 + (m + 1))) (.leaf (m + 1)))

/-- Rooted star execution tree for `starRealization` (`ℓ ≥ 1`). -/
def starExecTree (ℓ : Nat) : BTree Nat :=
  .node (starPairFold ℓ (ℓ - 1)) (.leaf ℓ)

/-- `starRealization.core.freshVert = ℓ + 1`. -/
private theorem starRealization_freshVert {R M : Type} [CommRing R] [DecidableEq M]
    {J : ModeTyping M} {ℓ r : Nat} {A : SocketedMultilinearMap R J ℓ}
    (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r) (D : MultilinearRankDecomp A r) :
    (D.starRealization hℓ hr).core.freshVert = ℓ + 1 := by
  have hV : (D.starRealization hℓ hr).core.verts = Finset.range (ℓ + 1) := rfl
  unfold HyperTensorNet.freshVert
  have hne : (D.starRealization hℓ hr).core.verts.Nonempty :=
    (D.starRealization hℓ hr).core_nonempty
  simp only [hne, ↓reduceDIte]
  have hMax : (D.starRealization hℓ hr).core.verts.max' hne = ℓ := by
    apply le_antisymm
    · exact Finset.max'_le _ _ _ fun x hx => Nat.le_of_lt_succ (Finset.mem_range.mp (hV ▸ hx))
    · exact Finset.le_max' _ _ (hV.symm ▸ Finset.mem_range.mpr (Nat.lt_succ_self ℓ))
  omega

/-- Exact tree cost and amortized cost bounds for `starExecTree ℓ` on `D.starRealization hℓ hr`:
`treeCost ≤ A.maxSocketVol * r` and `amortizedCost ≤ max r A.maxSocketVol`. -/
theorem MultilinearRankDecomp.starExecTree_spec {R M : Type} [CommRing R] [DecidableEq M]
    {J : ModeTyping M} {ℓ r : Nat} {A : SocketedMultilinearMap R J ℓ}
    (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r) (D : MultilinearRankDecomp A r) :
    let R_A := D.starRealization hℓ hr
    R_A.net.IsExecTree (starExecTree ℓ) ∧
    R_A.net.treeCost (starExecTree ℓ) ≤ A.maxSocketVol * r ∧
    R_A.net.amortizedCost R_A.sockVertSet (starExecTree ℓ) ≤ max r A.maxSocketVol := by
  intro R_A
  let J' := J.extendNat R_A.auxLen R_A.auxLen_pos
  have hFresh : R_A.core.freshVert = ℓ + 1 := starRealization_freshVert hℓ hr D
  have hCoreV : R_A.core.verts = Finset.range (ℓ + 1) := rfl
  have hSockV : ∀ s : Fin ℓ, R_A.sockVert s = ℓ + 1 + s.1 := fun s => by
    dsimp only [SocketedMultilinearMap.Realization.sockVert]; rw [hFresh]
  have hIncCoreIn : ∀ {v : Nat} (hv : v < ℓ),
      R_A.net.inc v = insert (.inr 0) (embedModes (A.inSockets ⟨v, hv⟩)) := by
    intro v hv
    have hvC : v ∈ R_A.core.verts := hCoreV ▸ Finset.mem_range.mpr (Nat.lt_succ_of_lt hv)
    change (if v ∈ R_A.core.verts then R_A.core.inc v else _) = _
    simp only [hvC, ↓reduceIte]
    change (if h : v < ℓ then _ else _) = _
    simp only [hv, ↓reduceDIte]
  have hIncCoreOut : R_A.net.inc ℓ = insert (.inr 0) (embedModes A.outSocket) := by
    have hvC : ℓ ∈ R_A.core.verts := hCoreV ▸ Finset.mem_range.mpr (Nat.lt_succ_self ℓ)
    change (if ℓ ∈ R_A.core.verts then R_A.core.inc ℓ else _) = _
    simp only [hvC, ↓reduceIte]
    change (if h : ℓ < ℓ then _ else _) = _
    simp only [lt_irrefl, ↓reduceDIte, ↓reduceIte]
  have hIncSock : ∀ (s : Fin ℓ), R_A.net.inc (ℓ + 1 + s.1) = embedModes (A.inSockets s) := by
    intro s; rw [← hSockV s]; exact R_A.netWith_inc_sockVert _ s
  have hMemNet : ∀ v : Nat, v ∈ R_A.net.verts ↔ v ≤ 2 * ℓ := by
    intro v
    change v ∈ R_A.core.verts ∪ R_A.sockVertSet ↔ v ≤ 2 * ℓ
    simp only [hCoreV, Finset.mem_union, Finset.mem_range,
      SocketedMultilinearMap.Realization.sockVertSet, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (h | ⟨s, rfl⟩)
      · omega
      · rw [hSockV s]; have := s.2; omega
    · intro h
      by_cases h1 : v < ℓ + 1
      · exact Or.inl h1
      · right; refine ⟨⟨v - (ℓ + 1), by omega⟩, ?_⟩
        rw [hSockV]; dsimp only; omega
  have hBndPair : ∀ (s : Fin ℓ), R_A.net.subBoundary {ℓ + 1 + s.1, s.1} = {.inr 0} := by
    intro s
    have hInElim : ∀ a ∈ A.inSockets s,
        ¬(Sum.inl a ∈ R_A.net.boundary ∨ ∃ z ∈ R_A.net.verts \ {ℓ + 1 + s.1, s.1},
          Sum.inl a ∈ R_A.net.inc z) := by
      rintro a haS (hb | ⟨z, hz, hzi⟩)
      · exact Finset.disjoint_left.mp (A.disjoint_in_out s) haS ((mem_embedModes A.outSocket a).mp hb)
      · obtain ⟨hzV, hnzP⟩ := Finset.mem_sdiff.mp hz
        have hzLe : z ≤ 2 * ℓ := (hMemNet z).mp hzV
        by_cases hz1 : z < ℓ
        · rw [hIncCoreIn hz1] at hzi
          rcases Finset.mem_insert.mp hzi with h0 | hInZ
          · cases h0
          · have haZ := (mem_embedModes _ _).mp hInZ
            have hEqS : (⟨z, hz1⟩ : Fin ℓ) = s := by
              by_contra hne
              exact Finset.disjoint_left.mp (A.pairwise_disjoint_in _ _ hne) haZ haS
            exact hnzP (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (congrArg Fin.val hEqS)))
        · by_cases hz2 : z = ℓ
          · subst hz2; rw [hIncCoreOut] at hzi
            rcases Finset.mem_insert.mp hzi with h0 | hOutZ
            · cases h0
            · exact Finset.disjoint_left.mp (A.disjoint_in_out s) haS
                ((mem_embedModes A.outSocket a).mp hOutZ)
          · let s' : Fin ℓ := ⟨z - (ℓ + 1), by omega⟩
            have hzEq : z = ℓ + 1 + s'.1 := by dsimp [s']; omega
            rw [hzEq, hIncSock s'] at hzi
            have haZ := (mem_embedModes _ _).mp hzi
            have hEqS : s' = s := by
              by_contra hne
              exact Finset.disjoint_left.mp (A.pairwise_disjoint_in _ _ hne) haZ haS
            exact hnzP (Finset.mem_insert.mpr
              (Or.inl (hzEq.trans (congrArg (fun t : Fin ℓ => ℓ + 1 + t.1) hEqS))))
    ext e
    simp only [HyperTensorNet.mem_subBoundary, HyperTensorNet.mem_subModes, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨_, w, hw, hwi⟩, hout⟩
      rcases Finset.mem_insert.mp (Finset.mem_inter.mp hw).1 with rfl | hws
      · rw [hIncSock s] at hwi
        obtain ⟨a, haS, haEq⟩ := Finset.mem_map.mp hwi
        change Sum.inl a = e at haEq; subst haEq
        exact False.elim (hInElim a haS hout)
      · rw [Finset.mem_singleton.mp hws, hIncCoreIn s.2] at hwi
        rcases Finset.mem_insert.mp hwi with rfl | hInS
        · rfl
        · obtain ⟨a, haS, haEq⟩ := Finset.mem_map.mp hInS
          change Sum.inl a = e at haEq; subst haEq
          exact False.elim (hInElim a haS hout)
    · rintro rfl
      have hℓNotP : ℓ ∉ ({ℓ + 1 + s.1, s.1} : Finset Nat) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; have := s.2; omega
      refine ⟨⟨Finset.mem_insert_self _ _, s.1,
        Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
          (hMemNet s.1).mpr (by have := s.2; omega)⟩,
        by rw [hIncCoreIn s.2]; exact Finset.mem_insert_self _ _⟩,
        Or.inr ⟨ℓ, Finset.mem_sdiff.mpr ⟨(hMemNet ℓ).mpr (by omega), hℓNotP⟩,
          by rw [hIncCoreOut]; exact Finset.mem_insert_self _ _⟩⟩
  have hVolRank : J'.modeVol ({.inr 0} : Finset (M ⊕ Nat)) = r := by
    simp [J', ModeTyping.modeVol_singleton, ModeTyping.extendNat]; rfl
  have hVolInsRank : ∀ S : Finset M, J'.modeVol (insert (.inr 0) (embedModes S)) = r * J.modeVol S := by
    intro S
    have hnot : (Sum.inr 0 : M ⊕ Nat) ∉ embedModes S := inr_notMem_embedModes S 0
    unfold ModeTyping.modeVol
    rw [Finset.prod_insert hnot]
    exact congrArg (r * ·) (modeVol_embedModes J R_A.auxLen R_A.auxLen_pos S)
  have hPairSpec : ∀ (s : Fin ℓ),
      let p := BTree.node (.leaf (ℓ + 1 + s.1)) (.leaf s.1)
      p.leaves.Nodup ∧
      (∀ x, x ∈ leafSet p ↔ x = s.1 ∨ x = ℓ + 1 + s.1) ∧
      (leafSet p ∩ R_A.sockVertSet).Nonempty ∧
      R_A.net.subBoundary (leafSet p) = {.inr 0} ∧
      R_A.net.treeCost p ≤ A.maxSocketVol * r ∧
      R_A.net.amortizedCost R_A.sockVertSet p ≤ max r A.maxSocketVol := by
    intro s
    have hne : ℓ + 1 + s.1 ≠ s.1 := by omega
    have hL : leafSet (.node (.leaf (ℓ + 1 + s.1)) (.leaf s.1)) = {ℓ + 1 + s.1, s.1} := by
      ext x; simp [leafSet_node, leafSet_leaf]
    have hLoop := D.starRealization_loopless hℓ hr
    have hBndS : R_A.net.subBoundary {ℓ + 1 + s.1} = embedModes (A.inSockets s) := by
      rw [R_A.net.subBoundary_singleton_of_loopless hLoop ((hMemNet _).mpr (by have := s.2; omega)),
        hIncSock s]
    have hBndC : R_A.net.subBoundary {s.1} = insert (.inr 0) (embedModes (A.inSockets s)) := by
      rw [R_A.net.subBoundary_singleton_of_loopless hLoop ((hMemNet _).mpr (by have := s.2; omega)),
        hIncCoreIn s.2]
    have hStepM : R_A.net.treeStepModes (.leaf (ℓ + 1 + s.1)) (.leaf s.1) =
        insert (.inr 0) (embedModes (A.inSockets s)) := by
      unfold HyperTensorNet.treeStepModes
      rw [leafSet_leaf, leafSet_leaf, hBndS, hBndC, Finset.union_eq_right.mpr (Finset.subset_insert _ _)]
    have hSockHas : (leafSet (.leaf (ℓ + 1 + s.1)) ∩ R_A.sockVertSet).Nonempty :=
      ⟨ℓ + 1 + s.1, Finset.mem_inter.mpr ⟨by simp,
        hSockV s ▸ Finset.mem_image_of_mem _ (Finset.mem_univ s)⟩⟩
    have hCoreNo : ¬(leafSet (.leaf s.1) ∩ R_A.sockVertSet).Nonempty := by
      rintro ⟨x, hx⟩
      have hxs : x = s.1 := Finset.mem_singleton.mp (Finset.mem_inter.mp hx).1
      obtain ⟨s', _, heq⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hx).2
      rw [hSockV s'] at heq; have := s.2; omega
    have hVolIn : J.modeVol (A.inSockets s) ≤ A.maxSocketVol := A.inSocket_vol_le_maxSocketVol s
    refine ⟨by simp [BTree.leaves, hne],
      fun x => by rw [hL]; simp [or_comm],
      ⟨ℓ + 1 + s.1, Finset.mem_inter.mpr ⟨by rw [hL]; simp,
        hSockV s ▸ Finset.mem_image_of_mem _ (Finset.mem_univ s)⟩⟩,
      by rw [hL, hBndPair s], ?_, ?_⟩
    · dsimp only [HyperTensorNet.treeCost]
      rw [hStepM, hVolInsRank, Nat.mul_comm, Nat.max_zero, Nat.max_zero]
      exact Nat.mul_le_mul_right r hVolIn
    · dsimp only [HyperTensorNet.amortizedCost, HyperTensorNet.amortizedStepCost]
      simp only [hSockHas, hCoreNo, ↓reduceIte]
      rw [hL, hBndPair s, leafSet_leaf, hBndS, hVolRank, modeVol_embedModes]
      exact max_le (max_le (le_max_left _ _) (le_trans hVolIn (le_max_right _ _)))
        (max_le (le_trans hr (le_max_left _ _)) (le_trans hr (le_max_left _ _)))
  have hFoldSpec : ∀ (m : Nat) (hm : m < ℓ),
      let t := starPairFold ℓ m
      t.leaves.Nodup ∧
      (∀ x, x ∈ leafSet t ↔ x ≤ m ∨ (ℓ + 1 ≤ x ∧ x ≤ ℓ + 1 + m)) ∧
      (leafSet t ∩ R_A.sockVertSet).Nonempty ∧
      R_A.net.subBoundary (leafSet t) = {.inr 0} ∧
      R_A.net.treeCost t ≤ A.maxSocketVol * r ∧
      R_A.net.amortizedCost R_A.sockVertSet t ≤ max r A.maxSocketVol := by
    intro m
    induction m with
    | zero =>
        intro hm
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hPairSpec ⟨0, hm⟩
        refine ⟨h1, fun x => ?_, h3, h4, h5, h6⟩
        dsimp only [starPairFold]; rw [h2 x]; dsimp only; omega
    | succ m ih =>
        intro hm
        obtain ⟨hNd1, hMem1, hSock1, hBnd1, hCost1, hAmort1⟩ := ih (Nat.lt_of_succ_lt hm)
        obtain ⟨hNd2, hMem2, hSock2, hBnd2, hCost2, hAmort2⟩ := hPairSpec ⟨m + 1, hm⟩
        let t₁ := starPairFold ℓ m
        let t₂ := BTree.node (.leaf (ℓ + 1 + (m + 1))) (.leaf (m + 1))
        have hNd : (BTree.node t₁ t₂).leaves.Nodup := by
          rw [BTree.leaves, List.nodup_append]
          refine ⟨hNd1, hNd2, fun x hx1 y hx2 heq => ?_⟩
          subst heq
          have h1 := (hMem1 x).mp (List.mem_toFinset.mpr hx1)
          have h2 := (hMem2 x).mp (List.mem_toFinset.mpr hx2)
          dsimp only at h2; omega
        have hMem : ∀ x, x ∈ leafSet (.node t₁ t₂) ↔ x ≤ m + 1 ∨ (ℓ + 1 ≤ x ∧ x ≤ ℓ + 1 + (m + 1)) := by
          intro x
          rw [leafSet_node, Finset.mem_union, hMem1 x, hMem2 x]
          dsimp only; omega
        have hHasS : (leafSet (.node t₁ t₂) ∩ R_A.sockVertSet).Nonempty := by
          obtain ⟨x, hx⟩ := hSock1
          exact ⟨x, Finset.mem_inter.mpr ⟨(leafSet_node t₁ t₂).symm ▸
            Finset.mem_union_left _ (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩⟩
        have hBnd : R_A.net.subBoundary (leafSet (.node t₁ t₂)) = {.inr 0} := by
          apply Finset.Subset.antisymm
          · refine (leafSet_node t₁ t₂ ▸ R_A.net.subBoundary_union_sub (leafSet t₁) (leafSet t₂)).trans ?_
            rw [hBnd1, hBnd2, Finset.union_idempotent]
          · rw [Finset.singleton_subset_iff, HyperTensorNet.mem_subBoundary, HyperTensorNet.mem_subModes]
            have h0In : 0 ∈ leafSet (.node t₁ t₂) := (hMem 0).mpr (Or.inl (Nat.zero_le _))
            have hℓNot : ℓ ∉ leafSet (.node t₁ t₂) := fun h => by
              have := (hMem ℓ).mp h; omega
            refine ⟨⟨Finset.mem_insert_self _ _, 0, Finset.mem_inter.mpr
              ⟨h0In, (hMemNet 0).mpr (Nat.zero_le _)⟩,
              by rw [hIncCoreIn hℓ]; exact Finset.mem_insert_self _ _⟩,
              Or.inr ⟨ℓ, Finset.mem_sdiff.mpr ⟨(hMemNet ℓ).mpr (by omega), hℓNot⟩,
                by rw [hIncCoreOut]; exact Finset.mem_insert_self _ _⟩⟩
        have hStepM : R_A.net.treeStepModes t₁ t₂ = {.inr 0} := by
          unfold HyperTensorNet.treeStepModes
          rw [hBnd1, hBnd2, Finset.union_idempotent]
        have h1m : 1 ≤ A.maxSocketVol :=
          le_trans (J.one_le_modeVol A.outSocket) A.outSocket_vol_le_maxSocketVol
        have hStepLeC : J'.modeVol (R_A.net.treeStepModes t₁ t₂) ≤ A.maxSocketVol * r := by
          rw [hStepM, hVolRank]; exact Nat.le_mul_of_pos_left r h1m
        have hStepLeA : J'.modeVol (R_A.net.treeStepModes t₁ t₂) ≤ max r A.maxSocketVol := by
          rw [hStepM, hVolRank]; exact le_max_left _ _
        refine ⟨hNd, hMem, hHasS, hBnd, ?_, ?_⟩
        · dsimp only [starPairFold, HyperTensorNet.treeCost]
          exact max_le hStepLeC (max_le hCost1 hCost2)
        · dsimp only [starPairFold, HyperTensorNet.amortizedCost, HyperTensorNet.amortizedStepCost]
          simp only [hSock1, hSock2, ↓reduceIte]
          exact max_le hStepLeA (max_le hAmort1 hAmort2)
  obtain ⟨hNdF, hMemF, hSockF, hBndF, hCostF, hAmortF⟩ := hFoldSpec (ℓ - 1) (by omega)
  have hℓNotF : ℓ ∉ leafSet (starPairFold ℓ (ℓ - 1)) := fun h => by
    have := (hMemF ℓ).mp h; omega
  have hNdRoot : (starExecTree ℓ).leaves.Nodup := by
    dsimp only [starExecTree]
    rw [BTree.leaves, List.nodup_append]
    refine ⟨hNdF, List.nodup_singleton ℓ, fun x hx y hy heq => ?_⟩
    subst heq; rw [BTree.leaves, List.mem_singleton] at hy; subst hy
    exact hℓNotF (List.mem_toFinset.mpr hx)
  have hLeafRoot : leafSet (starExecTree ℓ) = R_A.net.verts := by
    ext x
    rw [starExecTree, leafSet_node, Finset.mem_union, hMemF x, leafSet_leaf, Finset.mem_singleton,
      hMemNet x]
    omega
  have hLoop := D.starRealization_loopless hℓ hr
  have hBndOut : R_A.net.subBoundary {ℓ} = insert (.inr 0) (embedModes A.outSocket) := by
    rw [R_A.net.subBoundary_singleton_of_loopless hLoop ((hMemNet ℓ).mpr (by omega)), hIncCoreOut]
  have hBndAll : R_A.net.subBoundary R_A.net.verts = embedModes A.outSocket := by
    ext e
    simp only [HyperTensorNet.mem_subBoundary, HyperTensorNet.mem_subModes, Finset.sdiff_self,
      Finset.notMem_empty, false_and, exists_false, or_false]
    constructor
    · exact And.right
    · intro heOut
      have heM : e ∈ R_A.net.modes := R_A.net.boundary_sub heOut
      obtain ⟨u, hu, hui⟩ := R_A.net.nondegenerate e heM
      exact ⟨⟨heM, u, Finset.mem_inter.mpr ⟨hu, hu⟩, hui⟩, heOut⟩
  have hOutNoSock : ¬(leafSet (.leaf ℓ) ∩ R_A.sockVertSet).Nonempty := by
    rintro ⟨x, hx⟩
    have hxℓ : x = ℓ := Finset.mem_singleton.mp (Finset.mem_inter.mp hx).1
    obtain ⟨s', _, heq⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hx).2
    rw [hSockV s'] at heq; omega
  have hStepRoot : R_A.net.treeStepModes (starPairFold ℓ (ℓ - 1)) (.leaf ℓ) =
      insert (.inr 0) (embedModes A.outSocket) := by
    unfold HyperTensorNet.treeStepModes
    rw [hBndF, leafSet_leaf, hBndOut, Finset.union_eq_right.mpr (Finset.singleton_subset_iff.mpr
      (Finset.mem_insert_self _ _))]
  have hVolOut : J.modeVol A.outSocket ≤ A.maxSocketVol := A.outSocket_vol_le_maxSocketVol
  refine ⟨⟨hNdRoot, hLeafRoot⟩, ?_, ?_⟩
  · dsimp only [starExecTree, HyperTensorNet.treeCost]
    rw [hStepRoot, hVolInsRank, Nat.mul_comm, Nat.max_zero]
    exact max_le (Nat.mul_le_mul_right r hVolOut) hCostF
  · dsimp only [starExecTree, HyperTensorNet.amortizedCost, HyperTensorNet.amortizedStepCost]
    simp only [hSockF, hOutNoSock, ↓reduceIte]
    have hLeafR : leafSet (.node (starPairFold ℓ (ℓ - 1)) (.leaf ℓ)) = R_A.net.verts := hLeafRoot
    rw [hLeafR, hBndAll, modeVol_embedModes, hBndF, hVolRank]
    exact max_le (max_le (le_trans hVolOut (le_max_right _ _)) (le_max_left _ _))
      (max_le hAmortF (le_trans hr (le_max_left _ _)))

/-- **Corollary 5.2 — Submultiplicativity of Low-Rank Executions
(`mapCost_kroneckerPow_le_of_rank`):**
if an `ℓ`-linear map `A` (`1 ≤ ℓ`) admits a rank-`r` outer-product decomposition (`1 ≤ r`), then
for every `k ≥ 1`:
`c(A^{⊗k}) ≤ max(r, m)^k * min(r, m)`, where `m = A.maxSocketVol`. -/
theorem SocketedMultilinearMap.mapCost_kroneckerPow_le_of_rank {R M : Type} [CommRing R]
    [DecidableEq M] {J : ModeTyping M} {ℓ r : Nat} (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r)
    (A : SocketedMultilinearMap R J ℓ) (D : MultilinearRankDecomp A r) (k : Nat) (hk : 1 ≤ k) :
    (A.kroneckerPow k).mapCost ≤
      (max r A.maxSocketVol) ^ k * min r A.maxSocketVol := by
  let R_A := D.starRealization hℓ hr
  obtain ⟨hExec, hCost, hAmort⟩ := D.starExecTree_spec hℓ hr
  have hMain := (A.mapCost_kroneckerPow_le hℓ R_A (D.starRealization_loopless hℓ hr)
    (starExecTree ℓ) hExec k hk).1
  refine le_trans hMain ?_
  have hMul : max r A.maxSocketVol * min r A.maxSocketVol = A.maxSocketVol * r := by
    by_cases h : r ≤ A.maxSocketVol
    · simp only [max_eq_right h, min_eq_left h]
    · have h' : A.maxSocketVol ≤ r := Nat.le_of_not_ge h
      simp only [max_eq_left h', min_eq_right h', Nat.mul_comm]
  have hkEq : k = (k - 1) + 1 := by omega
  calc
    (R_A.net.amortizedCost R_A.sockVertSet (starExecTree ℓ)) ^ (k - 1) *
        R_A.net.treeCost (starExecTree ℓ)
        ≤ (max r A.maxSocketVol) ^ (k - 1) * (A.maxSocketVol * r) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hAmort (k - 1)) hCost
    _ = (max r A.maxSocketVol) ^ (k - 1) * (max r A.maxSocketVol * min r A.maxSocketVol) := by
          rw [hMul]
    _ = (max r A.maxSocketVol) ^ k * min r A.maxSocketVol := by
          rw [← Nat.mul_assoc, ← pow_succ, ← hkEq]

/-- 6-mode typing for matrix multiplication `⟨m, k, n⟩` (`Eq. (10)`):
`0 ↦ m`, `1 ↦ k` (left input `A`), `2 ↦ k`, `3 ↦ n` (right input `B`), `4 ↦ m`, `5 ↦ n` (output `C`). -/
def matMulModeTyping (m k n : Nat) (hm : 1 ≤ m) (hk : 1 ≤ k) (hn : 1 ≤ n) : ModeTyping (Fin 6) where
  len := ![m, k, k, n, m, n]
  len_pos i := by fin_cases i <;> assumption

/-- Socketed bilinear matrix-multiplication map `⟨m, k, n⟩` (`Eq. (10)`):
input socket `0 = {0, 1}` (`m × k`), input socket `1 = {2, 3}` (`k × n`), output socket `{4, 5}`
(`m × n`). -/
def matMulSocketMap (R : Type) [CommRing R] (m k n : Nat) (hm : 1 ≤ m) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    SocketedMultilinearMap R (matMulModeTyping m k n hm hk hn) 2 where
  inSockets := fun
    | ⟨0, _⟩ => {0, 1}
    | ⟨1, _⟩ => {2, 3}
  outSocket := {4, 5}
  pairwise_disjoint_in s₁ s₂ hne := by
    fin_cases s₁ <;> fin_cases s₂
    · exact absurd rfl hne
    · decide
    · decide
    · exact absurd rfl hne
  disjoint_in_out s := by fin_cases s <;> decide
  coeff j :=
    if (j ⟨0, by decide⟩).1 = (j ⟨4, by decide⟩).1 ∧
       (j ⟨1, by decide⟩).1 = (j ⟨2, by decide⟩).1 ∧
       (j ⟨3, by decide⟩).1 = (j ⟨5, by decide⟩).1 then 1 else 0

/-- Exact `maxSocketVol` of `matMulSocketMap R q q q` equals `q * q`. -/
theorem matMulSocketMap_square_maxSocketVol (R : Type) [CommRing R] (q : Nat) (hq : 1 ≤ q) :
    (matMulSocketMap R q q q hq hq hq).maxSocketVol = q * q := by
  have hOut : (matMulModeTyping q q q hq hq hq).modeVol ({4, 5} : Finset (Fin 6)) = q * q := by
    unfold ModeTyping.modeVol
    rw [Finset.prod_pair (by decide : (4 : Fin 6) ≠ 5)]
    rfl
  have hIn0 : (matMulModeTyping q q q hq hq hq).modeVol ({0, 1} : Finset (Fin 6)) = q * q := by
    unfold ModeTyping.modeVol
    rw [Finset.prod_pair (by decide : (0 : Fin 6) ≠ 1)]
    rfl
  have hIn1 : (matMulModeTyping q q q hq hq hq).modeVol ({2, 3} : Finset (Fin 6)) = q * q := by
    unfold ModeTyping.modeVol
    rw [Finset.prod_pair (by decide : (2 : Fin 6) ≠ 3)]
    rfl
  unfold SocketedMultilinearMap.maxSocketVol
  have hSup : ((Finset.univ : Finset (Fin 2)).sup
      fun s => (matMulModeTyping q q q hq hq hq).modeVol
        ((matMulSocketMap R q q q hq hq hq).inSockets s)) = q * q := by
    apply le_antisymm
    · refine Finset.sup_le fun s _ => ?_
      fin_cases s
      · exact hIn0.le
      · exact hIn1.le
    · exact hIn0 ▸ Finset.le_sup (f := fun s => (matMulModeTyping q q q hq hq hq).modeVol
        ((matMulSocketMap R q q q hq hq hq).inSockets s)) (Finset.mem_univ (0 : Fin 2))
  rw [hSup]
  change max ((matMulModeTyping q q q hq hq hq).modeVol {4, 5}) (q * q) = q * q
  rw [hOut, max_self]

/-- Every `i : Fin 6` belongs to `(matMulSocketMap R m k n hm hk hn).allModes`. -/
theorem matMulSocketMap_mem_allModes {R : Type} [CommRing R] {m k n : Nat}
    (hm : 1 ≤ m) (hk : 1 ≤ k) (hn : 1 ≤ n) (i : Fin 6) :
    i ∈ (matMulSocketMap R m k n hm hk hn).allModes := by
  fin_cases i <;>
    simp [SocketedMultilinearMap.allModes, SocketedMultilinearMap.inModes, matMulSocketMap,
      Fin.exists_fin_two]

/-- Convert any rank-`r` bilinear decomposition `BilinearDecomp R (matMulTensor R m k n) r` into a
`MultilinearRankDecomp (matMulSocketMap R m k n hm hk hn) r`. -/
def multilinearRankDecomp_of_matMulBilinear {R : Type} [CommRing R] {m k n r : Nat}
    (hm : 1 ≤ m) (hk : 1 ≤ k) (hn : 1 ≤ n)
    (B : BilinearDecomp R (matMulTensor R m k n) r) :
    MultilinearRankDecomp (matMulSocketMap R m k n hm hk hn) r where
  inFactor t s p :=
    match s with
    | ⟨0, _⟩ => B.left t (finProdFinEquiv
        (p ⟨0, by change (0 : Fin 6) ∈ ({0, 1} : Finset (Fin 6)); decide⟩,
         p ⟨1, by change (1 : Fin 6) ∈ ({0, 1} : Finset (Fin 6)); decide⟩))
    | ⟨1, _⟩ => B.mid t (finProdFinEquiv
        (p ⟨2, by change (2 : Fin 6) ∈ ({2, 3} : Finset (Fin 6)); decide⟩,
         p ⟨3, by change (3 : Fin 6) ∈ ({2, 3} : Finset (Fin 6)); decide⟩))
  outFactor t p := B.right t (finProdFinEquiv
    (p ⟨4, by change (4 : Fin 6) ∈ ({4, 5} : Finset (Fin 6)); decide⟩,
     p ⟨5, by change (5 : Fin 6) ∈ ({4, 5} : Finset (Fin 6)); decide⟩))
  decomp j := by
    have hM := matMulSocketMap_mem_allModes (R := R) hm hk hn
    let i0 : Fin m := j ⟨0, hM 0⟩
    let i1 : Fin k := j ⟨1, hM 1⟩
    let i2 : Fin k := j ⟨2, hM 2⟩
    let i3 : Fin n := j ⟨3, hM 3⟩
    let i4 : Fin m := j ⟨4, hM 4⟩
    let i5 : Fin n := j ⟨5, hM 5⟩
    have hD := B.decomp (finProdFinEquiv (i0, i1)) (finProdFinEquiv (i2, i3)) (finProdFinEquiv (i4, i5))
    unfold matMulTensor at hD
    dsimp only at hD
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hD
    have hCond : (i0.1 = i4.1 ∧ i1.1 = i2.1 ∧ i3.1 = i5.1) ↔ (i0 = i4 ∧ i1 = i2 ∧ i3 = i5) := by
      simp only [Fin.ext_iff]
    have hEq : (matMulSocketMap R m k n hm hk hn).coeff j =
        if i0 = i4 ∧ i1 = i2 ∧ i3 = i5 then 1 else 0 := by
      change (if i0.1 = i4.1 ∧ i1.1 = i2.1 ∧ i3.1 = i5.1 then (1 : R) else 0) = _
      by_cases hc : i0.1 = i4.1 ∧ i1.1 = i2.1 ∧ i3.1 = i5.1
      · simp only [hc, hCond.mp hc, ↓reduceIte]
      · simp only [hc, mt hCond.mpr hc, ↓reduceIte]
    rw [hEq, hD]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Fin.prod_univ_two]
    rfl

private def strassenLeftInt : Fin 7 → Fin 4 → Int :=
  ![![1, 0, 0, 1], ![0, 0, 1, 1], ![1, 0, 0, 0], ![0, 0, 0, 1],
    ![1, 1, 0, 0], ![-1, 0, 1, 0], ![0, 1, 0, -1]]

private def strassenMidInt : Fin 7 → Fin 4 → Int :=
  ![![1, 0, 0, 1], ![1, 0, 0, 0], ![0, 1, 0, -1], ![-1, 0, 1, 0],
    ![0, 0, 0, 1], ![1, 1, 0, 0], ![0, 0, 1, 1]]

private def strassenRightInt : Fin 7 → Fin 4 → Int :=
  ![![1, 0, 0, 1], ![0, 0, 1, -1], ![0, 1, 0, 1], ![1, 0, 1, 0],
    ![-1, 1, 0, 0], ![0, 0, 0, 1], ![1, 0, 0, 0]]

private theorem strassenInt_decomp :
    ∀ idxA idxB idxC : Fin 4,
      matMulTensor Int 2 2 2 idxA idxB idxC =
        ∑ t : Fin 7, strassenLeftInt t idxA * strassenMidInt t idxB * strassenRightInt t idxC := by
  decide

/-- **Explicit Strassen `(2, 7)` Bilinear Decomposition (`strassenBilinearDecomp`):**
exact 7-multiplication decomposition of `matMulTensor R 2 2 2` over **every** `[CommRing R]`
(AKK '19 `Eq. (31)`, Strassen 1969), lifted via `Int.castRingHom R` from kernel-decided `ℤ`. -/
def strassenBilinearDecomp (R : Type) [CommRing R] :
    BilinearDecomp R (matMulTensor R 2 2 2) 7 where
  left t i := (strassenLeftInt t i : R)
  mid t j := (strassenMidInt t j : R)
  right t k := (strassenRightInt t k : R)
  decomp idxA idxB idxC := by
    have hZ := congrArg (Int.castRingHom R) (strassenInt_decomp idxA idxB idxC)
    simp only [map_sum, map_mul, eq_intCast] at hZ
    rw [← hZ]
    unfold matMulTensor
    dsimp only
    split_ifs <;> simp

/-- **Explicit Strassen `(2, 7)` Tensor-Network Witness (`strassen_kroneckerPow_mapCost_le`):**
over **every** `[CommRing R]`, `strassenBilinearDecomp R` produces a loopless star realization
of `⟨2, 2, 2⟩` with `treeCost ≤ 28`, `amortizedCost ≤ 7`, and for every `k ≥ 1`:
`((matMulSocketMap R 2 2 2 _ _ _).kroneckerPow k).mapCost ≤ 4 * 7 ^ k` on at most `5 * k` vertices! -/
theorem strassen_kroneckerPow_mapCost_le (R : Type) [CommRing R] (k : Nat) (hk : 1 ≤ k) :
    let h2 : 1 ≤ 2 := by omega
    let A := matMulSocketMap R 2 2 2 h2 h2 h2
    let D := multilinearRankDecomp_of_matMulBilinear h2 h2 h2 (strassenBilinearDecomp R)
    let R_A := D.starRealization (by omega) (by omega)
    R_A.net.treeCost (starExecTree 2) ≤ 28 ∧
    R_A.net.amortizedCost R_A.sockVertSet (starExecTree 2) ≤ 7 ∧
    (A.kroneckerPow k).mapCost ≤ 4 * 7 ^ k ∧
    (R_A.kroneckerPow k hk).net.verts.card ≤ 5 * k := by
  intro h2 A D R_A
  have hM : A.maxSocketVol = 4 := matMulSocketMap_square_maxSocketVol R 2 h2
  obtain ⟨hExec, hC, hA⟩ := D.starExecTree_spec (by omega) (by omega)
  rw [hM] at hC hA
  have hCostPow := A.mapCost_kroneckerPow_le_of_rank (by omega) (by omega) D k hk
  rw [hM] at hCostPow
  have hVerts := (R_A.kroneckerPow_verts_card k hk).2
  have hRCard : R_A.net.verts.card = 5 := by
    rw [SocketedMultilinearMap.Realization.net, R_A.netWith_verts_card]
    change (Finset.range 3).card + 2 = 5
    simp
  rw [hRCard, Nat.mul_comm] at hVerts
  refine ⟨hC, hA, ?_, hVerts⟩
  simpa [Nat.mul_comm] using hCostPow

end PNP.AKK19SocketedMultilinearNetworkCore
