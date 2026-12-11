/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import PNP.GraphBranchWidthAndTreeWidthCore
import PNP.HK71BilinearTensorRankCore

/-!
# AKK '19 Module 1A: Nondegenerate Hypergraph Tensor Networks, Contraction Invariance, & Binary Trees

This module builds the algebraic and combinatorial core of nondegenerate hypergraph tensor networks,
contraction invariance, and binary execution trees over arbitrary commutative rings `[CommRing R]`,
following Sections 2, 4.1–4.4, and Appendix A.1–A.3 of:

- **Per Austrin, Petteri Kaski, & Kaie Kubjas**, *"Tensor Network Complexity of Multilinear Maps"*,
  *10th Innovations in Theoretical Computer Science Conference (ITCS 2019)*, LIPIcs Vol. 124,
  Art. 7, pp. 7:1–7:21 (2019), `https://doi.org/10.4230/LIPIcs.ITCS.2019.7`; full version
  `arXiv:1712.09630v3` (2018), `https://doi.org/10.48550/arXiv.1712.09630`.

## Main Definitions & Verified Results

1. **Indexed Modes, Positions, Volumes, & Tensor Arrays (`Section 1`):**
   `ModeTyping M`, `modeVol`, `ModePos`, `ModeTensor`, `resPos`, `gluePos`, and `mergeDisjointPos`.
2. **Nondegenerate Hypergraph Tensor Networks, `[AKK19-E1]` Empty-Subset Scalar-`1` Contraction,
   & Contraction Invariance (`Section 2`, `Lemma A.1`):**
   `HyperTensorNet R J`, `evalTensor` (`Eq. (24)`), `[AKK19-E1]` empty-subset scalar-`1`
   `inducedNet` (`Eq. (23)`) and `contractSubset` (`Eq. (25)`), `isLoopless_contractSubset`, and
   **Contraction Invariance (`evalTensor_contractSubset`, `Lemma A.1`)**.
3. **Executions, Diagram Isomorphisms, & Binary Execution Trees (`Section 3`, `Lemma 4.1`):**
   `NetExec D`, `netCost D`, `DiagramIso`, **Binary Execution Normal Form
   (`exists_binary_minCost_exec`, `Lemma 4.1`)**, rooted binary execution trees `IsExecTree D T`,
   `treeCost`, `exists_minCost_execTree`, and vertex-incidence volume lower bound
   `inc_vol_le_exec_cost`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.AKK19HypergraphTensorNetworkCore

open scoped BigOperators
open PNP.GraphBranchWidthAndTreeWidthCore (BTree)

/-! ## Section 1: Indexed Modes, Positions, Volumes, & Disjoint Position Gluing -/

/-- Positive index-set length assignment `J(e) = Fin (len e)` (`len e ≥ 1`) on mode type `M`. -/
structure ModeTyping (M : Type) where
  -- Length `|J(e)|` of mode `e`.
  len : M → Nat
  -- Every mode has a nonempty index set (`1 ≤ len e`).
  len_pos : ∀ e : M, 1 ≤ len e

/-- Volume `|J(S)| = ∏ e ∈ S, J.len e` of a finite mode set `S : Finset M`. -/
def ModeTyping.modeVol {M : Type} (J : ModeTyping M) (S : Finset M) : Nat :=
  ∏ e ∈ S, J.len e

/-- Mode volume of the empty mode set is `1`. -/
@[simp] theorem ModeTyping.modeVol_empty {M : Type} (J : ModeTyping M) :
    J.modeVol ∅ = 1 :=
  Finset.prod_empty

/-- Mode volume of a singleton `{e}` is `J.len e`. -/
@[simp] theorem ModeTyping.modeVol_singleton {M : Type} (J : ModeTyping M) (e : M) :
    J.modeVol {e} = J.len e :=
  Finset.prod_singleton _ _

/-- Every mode volume is strictly positive (`1 ≤ J.modeVol S`). -/
theorem ModeTyping.one_le_modeVol {M : Type} (J : ModeTyping M) (S : Finset M) :
    1 ≤ J.modeVol S := by
  unfold ModeTyping.modeVol
  exact Finset.one_le_prod fun e _ => J.len_pos e

/-- Mode volume is multiplicative across disjoint mode unions. -/
theorem ModeTyping.modeVol_union_disjoint {M : Type} [DecidableEq M] (J : ModeTyping M)
    {S₁ S₂ : Finset M} (h : Disjoint S₁ S₂) :
    J.modeVol (S₁ ∪ S₂) = J.modeVol S₁ * J.modeVol S₂ :=
  Finset.prod_union h

/-- Mode volume is monotone under subset inclusion `S₁ ⊆ S₂` (since every mode length is `≥ 1`). -/
theorem ModeTyping.modeVol_mono {M : Type} [DecidableEq M] (J : ModeTyping M)
    {S₁ S₂ : Finset M} (h : S₁ ⊆ S₂) :
    J.modeVol S₁ ≤ J.modeVol S₂ := by
  have hsplit : S₂ = S₁ ∪ (S₂ \ S₁) := (Finset.union_sdiff_of_subset h).symm
  rw [hsplit, J.modeVol_union_disjoint Finset.disjoint_sdiff]
  exact Nat.le_mul_of_pos_right _ (J.one_le_modeVol (S₂ \ S₁))

/-- Position tuple `j ∈ J(S) = ∏_{e ∈ S} Fin (J.len e)` over a finite mode set `S`. -/
abbrev ModePos {M : Type} (J : ModeTyping M) (S : Finset M) : Type :=
  ∀ e : S, Fin (J.len e.1)

/-- Exact cardinality of `ModePos J S` equals `J.modeVol S`. -/
theorem card_modePos {M : Type} [DecidableEq M] (J : ModeTyping M) (S : Finset M) :
    Fintype.card (ModePos J S) = J.modeVol S := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  exact Finset.prod_coe_sort S J.len

/-- Tensor with entries in `R` indexed by positions over mode set `S`. -/
abbrev ModeTensor (R : Type) {M : Type} (J : ModeTyping M) (S : Finset M) : Type :=
  ModePos J S → R

/-- Standard basis tensor `e(p₀) ∈ R^{J(S)}` equal to `1` at `p₀` and `0` elsewhere. -/
def stdBasisModeTensor (R : Type) [Zero R] [One R] {M : Type} [DecidableEq M]
    (J : ModeTyping M) {S : Finset M} (p₀ : ModePos J S) : ModeTensor R J S :=
  fun p => if p = p₀ then 1 else 0

/-- Unique empty position on `∅ : Finset M`. -/
def emptyModePos {M : Type} (J : ModeTyping M) : ModePos J ∅ :=
  fun e => False.elim (Finset.notMem_empty e.1 e.2)

/-- Every position on `∅` equals `emptyModePos J`. -/
theorem modePos_empty_eq {M : Type} (J : ModeTyping M) (p : ModePos J ∅) :
    p = emptyModePos J := by
  funext e
  exact False.elim (Finset.notMem_empty e.1 e.2)

/-- Cast-free restriction of a position on `S₂` to any subset `S₁ ⊆ S₂`. -/
def resPos {M : Type} {J : ModeTyping M} {S₁ S₂ : Finset M} (h : S₁ ⊆ S₂)
    (p : ModePos J S₂) : ModePos J S₁ :=
  fun e => p ⟨e.1, h e.2⟩

/-- `resPos` is functorial under subset composition. -/
@[simp] theorem resPos_resPos {M : Type} {J : ModeTyping M} {S₁ S₂ S₃ : Finset M}
    (h₁₂ : S₁ ⊆ S₂) (h₂₃ : S₂ ⊆ S₃) (p : ModePos J S₃) :
    resPos h₁₂ (resPos h₂₃ p) = resPos (h₁₂.trans h₂₃) p :=
  rfl

/-- `resPos` along reflexivity is the identity. -/
@[simp] theorem resPos_refl {M : Type} {J : ModeTyping M} {S : Finset M} (p : ModePos J S) :
    resPos (Finset.Subset.refl S) p = p := by
  funext e
  rfl

/-- Equivalence `ModePos J S₁ ≃ ModePos J S₂` induced by mode-set equality `S₁ = S₂`. -/
def equivPosOfEq {M : Type} {J : ModeTyping M} {S₁ S₂ : Finset M} (h : S₁ = S₂) :
    ModePos J S₁ ≃ ModePos J S₂ where
  toFun := resPos h.symm.subset
  invFun := resPos h.subset
  left_inv p := by funext e; rfl
  right_inv p := by funext e; rfl

/-- Glue two positions on `S₁` and `S₂` across a union `U ⊆ S₁ ∪ S₂` (taking coordinates from
`S₁` when `e ∈ S₁`, and from `S₂` otherwise). -/
def gluePos {M : Type} [DecidableEq M] {J : ModeTyping M} {S₁ S₂ U : Finset M}
    (hU : U ⊆ S₁ ∪ S₂) (p₁ : ModePos J S₁) (p₂ : ModePos J S₂) : ModePos J U :=
  fun e =>
    if hm : e.1 ∈ S₁ then
      p₁ ⟨e.1, hm⟩
    else
      p₂ ⟨e.1, by
        rcases Finset.mem_union.mp (hU e.2) with h1 | h2
        · exact absurd h1 hm
        · exact h2⟩

/-- On modes in `S₁`, `gluePos` agrees with `p₁`. -/
@[simp] theorem gluePos_apply_left {M : Type} [DecidableEq M] {J : ModeTyping M}
    {S₁ S₂ U : Finset M} (hU : U ⊆ S₁ ∪ S₂) (p₁ : ModePos J S₁) (p₂ : ModePos J S₂)
    (e : U) (hm : e.1 ∈ S₁) :
    gluePos hU p₁ p₂ e = p₁ ⟨e.1, hm⟩ := by
  simp only [gluePos, hm, ↓reduceDIte]

/-- On modes outside `S₁` (hence in `S₂`), `gluePos` agrees with `p₂`. -/
@[simp] theorem gluePos_apply_right {M : Type} [DecidableEq M] {J : ModeTyping M}
    {S₁ S₂ U : Finset M} (hU : U ⊆ S₁ ∪ S₂) (p₁ : ModePos J S₁) (p₂ : ModePos J S₂)
    (e : U) (hnm : e.1 ∉ S₁) (hm₂ : e.1 ∈ S₂) :
    gluePos hU p₁ p₂ e = p₂ ⟨e.1, hm₂⟩ := by
  simp only [gluePos, hnm, ↓reduceDIte]

/-- Canonical bijection `ModePos J S₁ × ModePos J S₂ ≃ ModePos J (S₁ ∪ S₂)` for disjoint `S₁, S₂`. -/
def mergeDisjointPos {M : Type} [DecidableEq M] {J : ModeTyping M} {S₁ S₂ : Finset M}
    (hDisj : Disjoint S₁ S₂) :
    ModePos J S₁ × ModePos J S₂ ≃ ModePos J (S₁ ∪ S₂) where
  toFun pair := gluePos (Finset.Subset.refl _) pair.1 pair.2
  invFun p := (resPos Finset.subset_union_left p, resPos Finset.subset_union_right p)
  left_inv := fun ⟨p₁, p₂⟩ => by
    ext e
    · simp only [resPos, gluePos, e.2, ↓reduceDIte]
    · have hnot : e.1 ∉ S₁ := Finset.disjoint_right.mp hDisj e.2
      simp only [resPos, gluePos, hnot, ↓reduceDIte]
  right_inv p := by
    funext e
    by_cases hm : e.1 ∈ S₁
    · simp only [gluePos, hm, ↓reduceDIte, resPos]
    · simp only [gluePos, hm, ↓reduceDIte, resPos]

/-! ## Section 2: Nondegenerate Hypergraph Tensor Networks, `[AKK19-E1]`, & `Lemma A.1` -/

/-- A **nondegenerate hypergraph tensor network** `D = (V, E, I, B, T)` over commutative ring `R`
and mode typing `J : ModeTyping M` (Section 4.1–4.2, Eq. (24)):
- `verts` is a finite set of vertex identifiers in `Nat`,
- `modes` is a finite set of active modes in `M`,
- `boundary ⊆ modes` is the set of uncontracted output boundary modes,
- `inc v ⊆ modes` is the set of modes incident to vertex `v` (`∅` for `v ∉ verts`),
- `nondegenerate` requires every `e ∈ modes` to be incident to at least one `v ∈ verts`,
- `tensor v : ModePos J (inc v) → R` assigns a vertex tensor to each vertex `v`. -/
structure HyperTensorNet (R : Type) {M : Type} [DecidableEq M] (J : ModeTyping M) where
  -- Finite set of vertex identifiers `V(D)`.
  verts : Finset Nat
  -- Finite set of modes (hyperedges) `E(D)`.
  modes : Finset M
  -- Boundary modes `B(D) ⊆ E(D)`.
  boundary : Finset M
  -- Incidence map `v ↦ I(v) ⊆ E(D)`.
  inc : Nat → Finset M
  -- Boundary modes belong to `E(D)`.
  boundary_sub : boundary ⊆ modes
  -- Incident modes of every active vertex belong to `E(D)`.
  inc_sub : ∀ v ∈ verts, inc v ⊆ modes
  -- Non-vertices carry empty incidence.
  inc_outside : ∀ v ∉ verts, inc v = ∅
  -- Nondegeneracy: every mode `e ∈ E(D)` is incident to at least one vertex `v ∈ V(D)`.
  nondegenerate : ∀ e ∈ modes, ∃ v ∈ verts, e ∈ inc v
  -- Vertex tensor family `T(v) ∈ R^{J(I(v))}`.
  tensor : ∀ v : Nat, ModePos J (inc v) → R

/-- Set of vertices `I(e) = {v ∈ V(D) | e ∈ I(v)}` incident to mode `e` in `D`. -/
def HyperTensorNet.incVerts {R M : Type} [DecidableEq M] {J : ModeTyping M}
    (D : HyperTensorNet R J) (e : M) : Finset Nat :=
  D.verts.filter fun v => e ∈ D.inc v

/-- Membership in `D.incVerts e`. -/
@[simp] theorem HyperTensorNet.mem_incVerts {R M : Type} [DecidableEq M] {J : ModeTyping M}
    (D : HyperTensorNet R J) (e : M) (v : Nat) :
    v ∈ D.incVerts e ↔ v ∈ D.verts ∧ e ∈ D.inc v :=
  Finset.mem_filter

/-- A mode `e` is a **loop** in `D` (Section 4.1) if `e ∈ E(D) \ B(D)` and `|I(e)| = 1`. -/
def HyperTensorNet.isLoop {R M : Type} [DecidableEq M] {J : ModeTyping M}
    (D : HyperTensorNet R J) (e : M) : Prop :=
  e ∈ D.modes ∧ e ∉ D.boundary ∧ (D.incVerts e).card = 1

/-- `D` is **loopless** if no mode of `D` is a loop. -/
def HyperTensorNet.IsLoopless {R M : Type} [DecidableEq M] {J : ModeTyping M}
    (D : HyperTensorNet R J) : Prop :=
  ∀ e : M, ¬D.isLoop e

/-- Every vertex's incident modes lie inside `D.boundary ∪ (D.modes \ D.boundary)`. -/
theorem HyperTensorNet.inc_sub_boundary_union_sdiff {R M : Type} [DecidableEq M] {J : ModeTyping M}
    (D : HyperTensorNet R J) (v : Nat) :
    D.inc v ⊆ D.boundary ∪ (D.modes \ D.boundary) := by
  rw [Finset.union_sdiff_of_subset D.boundary_sub]
  by_cases hv : v ∈ D.verts
  · exact D.inc_sub v hv
  · rw [D.inc_outside v hv]
    exact Finset.empty_subset _

/-- Value `T(D) ∈ R^{J(B(D))}` of a tensor network `D` (`Eq. (24)`):
`T(D)_i = ∑_{j ∈ J(E(D) \ B(D))} ∏_{v ∈ V(D)} T(v)_{(i, j)|_{I(v)}}`. -/
def HyperTensorNet.evalTensor {R M : Type} [CommRing R] [DecidableEq M] {J : ModeTyping M}
    (D : HyperTensorNet R J) : ModeTensor R J D.boundary :=
  fun i =>
    ∑ j : ModePos J (D.modes \ D.boundary),
      ∏ v ∈ D.verts, D.tensor v (gluePos (D.inc_sub_boundary_union_sdiff v) i j)

/-- Induced mode set `E(D[W]) = {e ∈ E(D) | ∃ w ∈ W ∩ V(D), e ∈ I(w)}` (`Eq. (23)`). -/
def HyperTensorNet.subModes {R M : Type} [DecidableEq M] {J : ModeTyping M}
    (D : HyperTensorNet R J) (W : Finset Nat) : Finset M :=
  D.modes.filter fun e => ((W ∩ D.verts).filter fun w => e ∈ D.inc w).Nonempty

/-- Membership characterization for `D.subModes W`. -/
@[simp] theorem HyperTensorNet.mem_subModes {R M : Type} [DecidableEq M] {J : ModeTyping M}
    (D : HyperTensorNet R J) (W : Finset Nat) (e : M) :
    e ∈ D.subModes W ↔ e ∈ D.modes ∧ ∃ w ∈ W ∩ D.verts, e ∈ D.inc w := by
  simp only [HyperTensorNet.subModes, Finset.mem_filter, Finset.Nonempty]

/-- Induced boundary `B(D[W]) = {e ∈ E(D[W]) | e ∈ B(D) ∨ ∃ v ∈ V(D) \ W, e ∈ I(v)}` (`Eq. (23)`). -/
def HyperTensorNet.subBoundary {R M : Type} [DecidableEq M] {J : ModeTyping M}
    (D : HyperTensorNet R J) (W : Finset Nat) : Finset M :=
  (D.subModes W).filter fun e =>
    e ∈ D.boundary ∨ ((D.verts \ W).filter fun v => e ∈ D.inc v).Nonempty

/-- Membership characterization for `D.subBoundary W`. -/
@[simp] theorem HyperTensorNet.mem_subBoundary {R M : Type} [DecidableEq M] {J : ModeTyping M}
    (D : HyperTensorNet R J) (W : Finset Nat) (e : M) :
    e ∈ D.subBoundary W ↔
      e ∈ D.subModes W ∧ (e ∈ D.boundary ∨ ∃ v ∈ D.verts \ W, e ∈ D.inc v) := by
  simp only [HyperTensorNet.subBoundary, Finset.mem_filter, Finset.Nonempty]

/-- `D.subBoundary W` is always a subset of `D.subModes W`. -/
theorem HyperTensorNet.subBoundary_sub_subModes {R M : Type} [DecidableEq M] {J : ModeTyping M}
    (D : HyperTensorNet R J) (W : Finset Nat) :
    D.subBoundary W ⊆ D.subModes W :=
  Finset.filter_subset _ _

/-- `D.subModes W` is always a subset of `D.modes`. -/
theorem HyperTensorNet.subModes_sub_modes {R M : Type} [DecidableEq M] {J : ModeTyping M}
    (D : HyperTensorNet R J) (W : Finset Nat) :
    D.subModes W ⊆ D.modes :=
  Finset.filter_subset _ _

/-- When `W ∩ D.verts = ∅`, `D.subModes W = ∅`. -/
theorem HyperTensorNet.subModes_eq_empty_of_disjoint {R M : Type} [DecidableEq M]
    {J : ModeTyping M} (D : HyperTensorNet R J) {W : Finset Nat} (h : W ∩ D.verts = ∅) :
    D.subModes W = ∅ := by
  ext e
  simp [h]

/-- When `W ∩ D.verts = ∅`, `D.subBoundary W = ∅`. -/
theorem HyperTensorNet.subBoundary_eq_empty_of_disjoint {R M : Type} [DecidableEq M]
    {J : ModeTyping M} (D : HyperTensorNet R J) {W : Finset Nat} (h : W ∩ D.verts = ∅) :
    D.subBoundary W = ∅ := by
  ext e
  simp [D.subModes_eq_empty_of_disjoint h]

/-- `[AKK19-E1]` empty-subset induced network `D[W]` (`Eq. (23)`):
when `W ∩ D.verts` is nonempty, restricts `D` to `W ∩ D.verts` with modes `D.subModes W` and
boundary `D.subBoundary W`; when `W ∩ D.verts = ∅` (`W = ∅`), adjoins a single order-`0`
scalar-`1` vertex `0` with `I(0) = ∅` and `T(0) = 1`. In **both** cases,
`(D.inducedNet W).boundary = D.subBoundary W` definitionally! -/
def HyperTensorNet.inducedNet {R M : Type} [CommRing R] [DecidableEq M] {J : ModeTyping M}
    (D : HyperTensorNet R J) (W : Finset Nat) : HyperTensorNet R J :=
  let Wv := W ∩ D.verts
  let verts' : Finset Nat := if Wv.Nonempty then Wv else {0}
  let inc' : Nat → Finset M := fun v => if v ∈ Wv then D.inc v else ∅
  have hIncSub : ∀ v ∈ verts', inc' v ⊆ D.subModes W := by
    intro v hv
    dsimp only [verts', inc'] at hv ⊢
    by_cases hne : Wv.Nonempty
    · simp only [hne, ↓reduceIte] at hv
      simp only [hv, ↓reduceIte]
      intro e he
      exact (D.mem_subModes W e).mpr ⟨D.inc_sub v (Finset.mem_inter.mp hv).2 he, v, hv, he⟩
    · have hnot : v ∉ Wv := fun h => hne ⟨v, h⟩
      simp only [hnot, ↓reduceIte]
      exact Finset.empty_subset _
  have hIncOut : ∀ v ∉ verts', inc' v = ∅ := by
    intro v hv
    dsimp only [verts', inc'] at hv ⊢
    by_cases hne : Wv.Nonempty
    · simp only [hne, ↓reduceIte] at hv
      simp only [hv, ↓reduceIte]
    · have hnot : v ∉ Wv := fun h => hne ⟨v, h⟩
      simp only [hnot, ↓reduceIte]
  have hNondeg : ∀ e ∈ D.subModes W, ∃ v ∈ verts', e ∈ inc' v := by
    intro e he
    obtain ⟨_, w, hw, hi⟩ := (D.mem_subModes W e).mp he
    have hne : Wv.Nonempty := ⟨w, hw⟩
    refine ⟨w, ?_, ?_⟩
    · dsimp only [verts', Wv] at *; simp only [hne, ↓reduceIte]; exact hw
    · dsimp only [inc', Wv] at *; simp only [hw, ↓reduceIte]; exact hi
  { verts := verts'
    modes := D.subModes W
    boundary := D.subBoundary W
    inc := inc'
    boundary_sub := D.subBoundary_sub_subModes W
    inc_sub := hIncSub
    inc_outside := hIncOut
    nondegenerate := hNondeg
    tensor := fun v p =>
      if hv : v ∈ Wv then
        D.tensor v (resPos (by dsimp only [inc']; simp only [hv, ↓reduceIte]; exact Finset.Subset.refl _) p)
      else
        1 }

/-- Boundary of `D.inducedNet W` is definitionally `D.subBoundary W`. -/
@[simp] theorem HyperTensorNet.inducedNet_boundary {R M : Type} [CommRing R] [DecidableEq M]
    {J : ModeTyping M} (D : HyperTensorNet R J) (W : Finset Nat) :
    (D.inducedNet W).boundary = D.subBoundary W :=
  rfl

/-- Modes of `D.inducedNet W` are definitionally `D.subModes W`. -/
@[simp] theorem HyperTensorNet.inducedNet_modes {R M : Type} [CommRing R] [DecidableEq M]
    {J : ModeTyping M} (D : HyperTensorNet R J) (W : Finset Nat) :
    (D.inducedNet W).modes = D.subModes W :=
  rfl

/-- Incident modes of `u ∈ W ∩ D.verts` in `D.inducedNet W` equal `D.inc u`. -/
theorem HyperTensorNet.inducedNet_inc_mem {R M : Type} [CommRing R] [DecidableEq M]
    {J : ModeTyping M} (D : HyperTensorNet R J) (W : Finset Nat) {u : Nat}
    (hu : u ∈ W ∩ D.verts) :
    (D.inducedNet W).inc u = D.inc u := by
  dsimp only [HyperTensorNet.inducedNet]
  simp only [hu, ↓reduceIte]

/-- Evaluation of `(D.inducedNet W).tensor` at `u ∈ W ∩ D.verts`. -/
theorem HyperTensorNet.inducedNet_tensor_mem {R M : Type} [CommRing R] [DecidableEq M]
    {J : ModeTyping M} (D : HyperTensorNet R J) (W : Finset Nat) {u : Nat}
    (hu : u ∈ W ∩ D.verts) (p : ModePos J ((D.inducedNet W).inc u)) :
    (D.inducedNet W).tensor u p =
      D.tensor u (resPos (D.inducedNet_inc_mem W hu).symm.subset p) := by
  unfold HyperTensorNet.inducedNet
  dsimp only
  simp only [hu, ↓reduceDIte]

/-- Evaluation of `(D.inducedNet W).tensor` at `u ∉ W ∩ D.verts` equals `1`. -/
theorem HyperTensorNet.inducedNet_tensor_notMem {R M : Type} [CommRing R] [DecidableEq M]
    {J : ModeTyping M} (D : HyperTensorNet R J) (W : Finset Nat) {u : Nat}
    (hu : u ∉ W ∩ D.verts) (p : ModePos J ((D.inducedNet W).inc u)) :
    (D.inducedNet W).tensor u p = 1 := by
  unfold HyperTensorNet.inducedNet
  dsimp only
  simp only [hu, ↓reduceDIte]

/-- `[AKK19-E1]` empty-subset scalar-`1` evaluation: `(D.inducedNet ∅).evalTensor` evaluates
identically to `1 : R` at every position of its empty boundary `D.subBoundary ∅ = ∅`. -/
theorem HyperTensorNet.evalTensor_inducedNet_empty {R M : Type} [CommRing R] [DecidableEq M]
    {J : ModeTyping M} (D : HyperTensorNet R J) (i : ModePos J (D.inducedNet ∅).boundary) :
    (D.inducedNet ∅).evalTensor i = 1 := by
  have hEmpty : (∅ ∩ D.verts : Finset Nat) = ∅ := Finset.empty_inter D.verts
  have hModes : (D.inducedNet ∅).modes \ (D.inducedNet ∅).boundary = ∅ := by
    dsimp only [HyperTensorNet.inducedNet]
    rw [D.subModes_eq_empty_of_disjoint hEmpty, Finset.empty_sdiff]
  unfold HyperTensorNet.evalTensor
  let j₀ : ModePos J ((D.inducedNet ∅).modes \ (D.inducedNet ∅).boundary) :=
    (equivPosOfEq hModes).symm (emptyModePos J)
  have hSub : ∀ j : ModePos J ((D.inducedNet ∅).modes \ (D.inducedNet ∅).boundary), j = j₀ := by
    intro j
    apply (equivPosOfEq hModes).injective
    rw [Equiv.apply_symm_apply]
    exact modePos_empty_eq J ((equivPosOfEq hModes) j)
  rw [Finset.sum_eq_single j₀]
  · dsimp only [HyperTensorNet.inducedNet]
    simp [Finset.not_nonempty_empty]
  · intro j _ hne
    exact absurd (hSub j) hne
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Step cost `c(D, W) = |J(E(D[W]))|` of contracting `W` in `D` (`Eq. (25)`). -/
def HyperTensorNet.stepCost {R M : Type} [DecidableEq M] {J : ModeTyping M}
    (D : HyperTensorNet R J) (W : Finset Nat) : Nat :=
  J.modeVol (D.subModes W)

/-- Fresh vertex identifier `freshVert D ∉ D.verts`. -/
def HyperTensorNet.freshVert {R M : Type} [DecidableEq M] {J : ModeTyping M}
    (D : HyperTensorNet R J) : Nat :=
  if h : D.verts.Nonempty then D.verts.max' h + 1 else 0

/-- `D.freshVert` never belongs to `D.verts`. -/
theorem HyperTensorNet.freshVert_notMem {R M : Type} [DecidableEq M] {J : ModeTyping M}
    (D : HyperTensorNet R J) : D.freshVert ∉ D.verts := by
  unfold HyperTensorNet.freshVert
  split_ifs with h
  · intro hmem
    have hle := Finset.le_max' D.verts _ hmem
    omega
  · intro hmem
    exact h ⟨0, hmem⟩

/-- Boundary of `D` is disjoint from the internal contracted modes `D.subModes W \ D.subBoundary W`. -/
theorem HyperTensorNet.boundary_sub_contractModes {R M : Type} [DecidableEq M] {J : ModeTyping M}
    (D : HyperTensorNet R J) (W : Finset Nat) :
    D.boundary ⊆ D.modes \ (D.subModes W \ D.subBoundary W) := by
  intro e he
  rw [Finset.mem_sdiff]
  refine ⟨D.boundary_sub he, ?_⟩
  intro hint
  rw [Finset.mem_sdiff] at hint
  exact hint.2 ((D.mem_subBoundary W e).mpr ⟨hint.1, Or.inl he⟩)

/-- Contraction `D / W` (`contractSubset D W`, `Eq. (25)` + `[AKK19-E1]`):
replaces `W ∩ D.verts` by fresh vertex `w = D.freshVert` carrying `(D.inducedNet W).evalTensor` on
`D.subBoundary W`, deletes internal modes `D.subModes W \ D.subBoundary W`, and keeps
`(D.contractSubset W).boundary = D.boundary` definitionally. When `W = ∅`, adjoins `w` as an
order-`0` scalar-`1` vertex (`[AKK19-E1]`). -/
def HyperTensorNet.contractSubset {R M : Type} [CommRing R] [DecidableEq M] {J : ModeTyping M}
    (D : HyperTensorNet R J) (W : Finset Nat) : HyperTensorNet R J :=
  let w := D.freshVert
  let rem := D.verts \ W
  let verts' := insert w rem
  let modes' := D.modes \ (D.subModes W \ D.subBoundary W)
  let inc' : Nat → Finset M := fun v =>
    if v = w then D.subBoundary W else if v ∈ rem then D.inc v else ∅
  have hw_not_rem : w ∉ rem := fun h => D.freshVert_notMem (Finset.mem_sdiff.mp h).1
  have hIncSub : ∀ v ∈ verts', inc' v ⊆ modes' := by
    intro v hv
    dsimp only [verts', inc'] at hv ⊢
    rcases Finset.mem_insert.mp hv with rfl | hv_rem
    · simp only [↓reduceIte]
      intro e he
      rw [Finset.mem_sdiff]
      refine ⟨D.subModes_sub_modes W (D.subBoundary_sub_subModes W he), ?_⟩
      intro hbad
      exact (Finset.mem_sdiff.mp hbad).2 he
    · have hne : v ≠ w := fun h => hw_not_rem (h ▸ hv_rem)
      simp only [hne, hv_rem, ↓reduceIte]
      intro e he
      rw [Finset.mem_sdiff]
      refine ⟨D.inc_sub v (Finset.mem_sdiff.mp hv_rem).1 he, ?_⟩
      intro hbad
      obtain ⟨hsub, hnotb⟩ := Finset.mem_sdiff.mp hbad
      exact hnotb ((D.mem_subBoundary W e).mpr ⟨hsub, Or.inr ⟨v, hv_rem, he⟩⟩)
  have hIncOut : ∀ v ∉ verts', inc' v = ∅ := by
    intro v hv
    dsimp only [verts'] at hv
    rw [Finset.mem_insert, not_or] at hv
    dsimp only [inc']
    simp only [hv.1, hv.2, ↓reduceIte]
  have hNondeg : ∀ e ∈ modes', ∃ v ∈ verts', e ∈ inc' v := by
    intro e he
    obtain ⟨he_m, he_not_int⟩ := Finset.mem_sdiff.mp he
    by_cases hsub : e ∈ D.subModes W
    · have hb : e ∈ D.subBoundary W := by
        by_contra hnb
        exact he_not_int (Finset.mem_sdiff.mpr ⟨hsub, hnb⟩)
      refine ⟨w, Finset.mem_insert_self w rem, ?_⟩
      dsimp only [inc']; simp only [↓reduceIte]; exact hb
    · obtain ⟨v, hv, hi⟩ := D.nondegenerate e he_m
      have hv_not_W : v ∉ W := fun hvW =>
        hsub ((D.mem_subModes W e).mpr ⟨he_m, v, Finset.mem_inter.mpr ⟨hvW, hv⟩, hi⟩)
      have hv_rem : v ∈ rem := Finset.mem_sdiff.mpr ⟨hv, hv_not_W⟩
      have hne : v ≠ w := fun h => hw_not_rem (h ▸ hv_rem)
      refine ⟨v, Finset.mem_insert_of_mem hv_rem, ?_⟩
      dsimp only [inc']; simp only [hne, hv_rem, ↓reduceIte]; exact hi
  { verts := verts'
    modes := modes'
    boundary := D.boundary
    inc := inc'
    boundary_sub := D.boundary_sub_contractModes W
    inc_sub := hIncSub
    inc_outside := hIncOut
    nondegenerate := hNondeg
    tensor := fun v p =>
      if hv : v = w then
        (D.inducedNet W).evalTensor
          (resPos (by
            change D.subBoundary W ⊆ inc' v
            dsimp only [inc']; simp only [hv, ↓reduceIte]; exact Finset.Subset.refl _) p)
      else if hrem : v ∈ rem then
        D.tensor v
          (resPos (by
            dsimp only [inc']; simp only [hv, hrem, ↓reduceIte]; exact Finset.Subset.refl _) p)
      else
        1 }

/-- Incident modes of `D.freshVert` in `D.contractSubset W` equal `D.subBoundary W`. -/
theorem HyperTensorNet.contractSubset_inc_fresh {R M : Type} [CommRing R] [DecidableEq M]
    {J : ModeTyping M} (D : HyperTensorNet R J) (W : Finset Nat) :
    (D.contractSubset W).inc D.freshVert = D.subBoundary W := by
  dsimp only [HyperTensorNet.contractSubset]
  simp only [↓reduceIte]

/-- Incident modes of `v ∈ D.verts \ W` in `D.contractSubset W` equal `D.inc v`. -/
theorem HyperTensorNet.contractSubset_inc_rem {R M : Type} [CommRing R] [DecidableEq M]
    {J : ModeTyping M} (D : HyperTensorNet R J) (W : Finset Nat) {v : Nat}
    (hv : v ∈ D.verts \ W) :
    (D.contractSubset W).inc v = D.inc v := by
  have hne : v ≠ D.freshVert := fun h => D.freshVert_notMem (h ▸ (Finset.mem_sdiff.mp hv).1)
  dsimp only [HyperTensorNet.contractSubset]
  simp only [hne, hv, ↓reduceIte]

/-- Evaluation of `(D.contractSubset W).tensor` at `D.freshVert`. -/
theorem HyperTensorNet.contractSubset_tensor_fresh {R M : Type} [CommRing R] [DecidableEq M]
    {J : ModeTyping M} (D : HyperTensorNet R J) (W : Finset Nat)
    (p : ModePos J ((D.contractSubset W).inc D.freshVert)) :
    (D.contractSubset W).tensor D.freshVert p =
      (D.inducedNet W).evalTensor (resPos (D.contractSubset_inc_fresh W).symm.subset p) := by
  unfold HyperTensorNet.contractSubset
  dsimp only
  simp only [↓reduceDIte]

/-- Evaluation of `(D.contractSubset W).tensor` at any surviving vertex `v ∈ D.verts \ W`. -/
theorem HyperTensorNet.contractSubset_tensor_rem {R M : Type} [CommRing R] [DecidableEq M]
    {J : ModeTyping M} (D : HyperTensorNet R J) (W : Finset Nat) {v : Nat}
    (hv : v ∈ D.verts \ W) (p : ModePos J ((D.contractSubset W).inc v)) :
    (D.contractSubset W).tensor v p =
      D.tensor v (resPos (D.contractSubset_inc_rem W hv).symm.subset p) := by
  have hne : v ≠ D.freshVert := fun h => D.freshVert_notMem (h ▸ (Finset.mem_sdiff.mp hv).1)
  unfold HyperTensorNet.contractSubset
  dsimp only
  simp only [hne, hv, ↓reduceDIte]

/-- **Contraction Preserves Looplessness (`isLoopless_contractSubset`):**
if `D` is loopless, then `D.contractSubset W` is loopless for every `W : Finset Nat`. -/
theorem HyperTensorNet.isLoopless_contractSubset {R M : Type} [CommRing R] [DecidableEq M]
    {J : ModeTyping M} (D : HyperTensorNet R J) (hLoop : D.IsLoopless) (W : Finset Nat) :
    (D.contractSubset W).IsLoopless := by
  intro e ⟨he_m, he_nb, hcard⟩
  have hw_not_rem : D.freshVert ∉ D.verts \ W :=
    fun h => D.freshVert_notMem (Finset.mem_sdiff.mp h).1
  obtain ⟨he_D, he_not_int⟩ := Finset.mem_sdiff.mp he_m
  by_cases hsub : e ∈ D.subModes W
  · have hbW : e ∈ D.subBoundary W := by
      by_contra hnb
      exact he_not_int (Finset.mem_sdiff.mpr ⟨hsub, hnb⟩)
    rcases ((D.mem_subBoundary W e).mp hbW).2 with hbD | ⟨z, hz_rem, hzi⟩
    · exact he_nb hbD
    · have hw_in : D.freshVert ∈ (D.contractSubset W).incVerts e := by
        rw [HyperTensorNet.mem_incVerts, D.contractSubset_inc_fresh W]
        exact ⟨Finset.mem_insert_self _ _, hbW⟩
      have hz_ne_w : z ≠ D.freshVert := fun h => hw_not_rem (h ▸ hz_rem)
      have hz_in : z ∈ (D.contractSubset W).incVerts e := by
        rw [HyperTensorNet.mem_incVerts, D.contractSubset_inc_rem W hz_rem]
        exact ⟨Finset.mem_insert_of_mem hz_rem, hzi⟩
      have htwo : 2 ≤ ((D.contractSubset W).incVerts e).card :=
        Finset.one_lt_card.mpr ⟨D.freshVert, hw_in, z, hz_in, hz_ne_w.symm⟩
      omega
  · have hEqVerts : (D.contractSubset W).incVerts e = D.incVerts e := by
      ext v
      simp only [HyperTensorNet.mem_incVerts]
      constructor
      · rintro ⟨hv_ins, hvi⟩
        rcases Finset.mem_insert.mp hv_ins with rfl | hv_rem
        · rw [D.contractSubset_inc_fresh W] at hvi
          exact absurd (D.subBoundary_sub_subModes W hvi) hsub
        · rw [D.contractSubset_inc_rem W hv_rem] at hvi
          exact ⟨(Finset.mem_sdiff.mp hv_rem).1, hvi⟩
      · rintro ⟨hvD, hvi⟩
        have hv_not_W : v ∉ W := fun hvW =>
          hsub ((D.mem_subModes W e).mpr ⟨he_D, v, Finset.mem_inter.mpr ⟨hvW, hvD⟩, hvi⟩)
        have hv_rem : v ∈ D.verts \ W := Finset.mem_sdiff.mpr ⟨hvD, hv_not_W⟩
        rw [D.contractSubset_inc_rem W hv_rem]
        exact ⟨Finset.mem_insert_of_mem hv_rem, hvi⟩
    rw [hEqVerts] at hcard
    exact hLoop e ⟨he_D, he_nb, hcard⟩

/-- Every mode in `D.subBoundary W` lies in `D.boundary ∪ ((D.contractSubset W).modes \ D.boundary)`. -/
theorem HyperTensorNet.subBoundary_sub_ext {R M : Type} [CommRing R] [DecidableEq M]
    {J : ModeTyping M} (D : HyperTensorNet R J) (W : Finset Nat) :
    D.subBoundary W ⊆ D.boundary ∪ ((D.contractSubset W).modes \ D.boundary) := by
  intro e he
  by_cases hb : e ∈ D.boundary
  · exact Finset.mem_union_left _ hb
  · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨?_, ?_⟩, hb⟩)
    · exact D.subModes_sub_modes W (D.subBoundary_sub_subModes W he)
    · intro hbad
      exact (Finset.mem_sdiff.mp hbad).2 he

/-- Every mode incident to `v ∈ D.verts \ W` lies in
`D.boundary ∪ ((D.contractSubset W).modes \ D.boundary)`. -/
theorem HyperTensorNet.inc_rem_sub_ext {R M : Type} [CommRing R] [DecidableEq M]
    {J : ModeTyping M} (D : HyperTensorNet R J) (W : Finset Nat) {v : Nat}
    (hv : v ∈ D.verts \ W) :
    D.inc v ⊆ D.boundary ∪ ((D.contractSubset W).modes \ D.boundary) := by
  intro e he
  by_cases hb : e ∈ D.boundary
  · exact Finset.mem_union_left _ hb
  · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨?_, ?_⟩, hb⟩)
    · exact D.inc_sub v (Finset.mem_sdiff.mp hv).1 he
    · intro hbad
      obtain ⟨hsub, hnb⟩ := Finset.mem_sdiff.mp hbad
      exact hnb ((D.mem_subBoundary W e).mpr ⟨hsub, Or.inr ⟨v, hv, he⟩⟩)

/-- **Lemma A.1 — Contraction Invariance (`evalTensor_contractSubset`):**
for every nondegenerate hypergraph tensor network `D` over `[CommRing R]` and **every** subset
`W : Finset Nat` (both nonempty `W` and `W = ∅` via `[AKK19-E1]`),
`(D.contractSubset W).evalTensor = D.evalTensor`. -/
theorem HyperTensorNet.evalTensor_contractSubset {R M : Type} [CommRing R] [DecidableEq M]
    {J : ModeTyping M} (D : HyperTensorNet R J) (W : Finset Nat) :
    (D.contractSubset W).evalTensor = D.evalTensor := by
  funext (i : ModePos J D.boundary)
  let rem := D.verts \ W
  let Wv := W ∩ D.verts
  let Eint := D.subModes W \ D.subBoundary W
  let Eext := (D.contractSubset W).modes \ D.boundary
  have hw_not_rem : D.freshVert ∉ rem := fun h => D.freshVert_notMem (Finset.mem_sdiff.mp h).1
  have hEint_sub : Eint ⊆ D.modes \ D.boundary := by
    intro e he
    obtain ⟨hsub, hnb⟩ := Finset.mem_sdiff.mp he
    refine Finset.mem_sdiff.mpr ⟨D.subModes_sub_modes W hsub, fun hb => ?_⟩
    exact hnb ((D.mem_subBoundary W e).mpr ⟨hsub, Or.inl hb⟩)
  have hDisjE : Disjoint Eext Eint := by
    refine Finset.disjoint_left.mpr fun e he_ext he_int => ?_
    have he_m := (Finset.mem_sdiff.mp he_ext).1
    exact (Finset.mem_sdiff.mp he_m).2 he_int
  have hUnionE : Eext ∪ Eint = D.modes \ D.boundary := by
    ext e
    simp only [Eext, Eint, HyperTensorNet.contractSubset, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (⟨⟨hm, _⟩, hnb⟩ | he_int)
      · exact ⟨hm, hnb⟩
      · exact Finset.mem_sdiff.mp (hEint_sub (Finset.mem_sdiff.mpr he_int))
    · rintro ⟨hm, hnb⟩
      by_cases hint : e ∈ D.subModes W ∧ e ∉ D.subBoundary W
      · exact Or.inr hint
      · exact Or.inl ⟨⟨hm, hint⟩, hnb⟩
  let eqE : ModePos J Eext × ModePos J Eint ≃ ModePos J (D.modes \ D.boundary) :=
    (mergeDisjointPos hDisjE).trans (equivPosOfEq hUnionE)
  change (∑ j_ext : ModePos J Eext,
      ∏ v ∈ (D.contractSubset W).verts,
        (D.contractSubset W).tensor v
          (gluePos ((D.contractSubset W).inc_sub_boundary_union_sdiff v) i j_ext)) =
    ∑ j : ModePos J (D.modes \ D.boundary),
      ∏ v ∈ D.verts, D.tensor v (gluePos (D.inc_sub_boundary_union_sdiff v) i j)
  have hVertsEq : (D.contractSubset W).verts = insert D.freshVert rem := rfl
  have hProdSplit : ∀ j_ext : ModePos J Eext,
      (∏ v ∈ (D.contractSubset W).verts,
          (D.contractSubset W).tensor v
            (gluePos ((D.contractSubset W).inc_sub_boundary_union_sdiff v) i j_ext)) =
        (D.inducedNet W).evalTensor (gluePos (D.subBoundary_sub_ext W) i j_ext) *
          ∏ v ∈ rem.attach,
            D.tensor v.1 (gluePos (D.inc_rem_sub_ext W v.2) i j_ext) := by
    intro j_ext
    rw [hVertsEq, Finset.prod_insert hw_not_rem]
    congr 1
    · rw [D.contractSubset_tensor_fresh W]; congr 1
    · rw [← Finset.prod_attach rem]
      refine Finset.prod_congr rfl fun ⟨v, hv⟩ _ => ?_
      rw [D.contractSubset_tensor_rem W hv]; congr 1
  simp_rw [hProdSplit]
  by_cases hne : Wv.Nonempty
  · have hIndEval : ∀ j_ext : ModePos J Eext,
        (D.inducedNet W).evalTensor (gluePos (D.subBoundary_sub_ext W) i j_ext) =
          ∑ j_int : ModePos J Eint,
            ∏ u ∈ Wv,
              D.tensor u (gluePos (D.inc_sub_boundary_union_sdiff u) i (eqE (j_ext, j_int))) := by
      intro j_ext
      change (∑ j_int : ModePos J Eint,
          ∏ u ∈ (D.inducedNet W).verts,
            (D.inducedNet W).tensor u
              (gluePos ((D.inducedNet W).inc_sub_boundary_union_sdiff u)
                (gluePos (D.subBoundary_sub_ext W) i j_ext) j_int)) = _
      have hV : (D.inducedNet W).verts = Wv := by
        dsimp only [HyperTensorNet.inducedNet]; simp only [Wv, hne, ↓reduceIte]
      rw [hV]
      refine Finset.sum_congr rfl fun j_int _ => ?_
      rw [← Finset.prod_attach Wv]
      conv_rhs => rw [← Finset.prod_attach Wv]
      refine Finset.prod_congr rfl fun ⟨u, hu⟩ _ => ?_
      rw [D.inducedNet_tensor_mem W hu]
      congr 1
      funext e
      have he_sub : e.1 ∈ D.subModes W :=
        (D.mem_subModes W e.1).mpr ⟨D.inc_sub u (Finset.mem_inter.mp hu).2 e.2, u, hu, e.2⟩
      by_cases hbW : e.1 ∈ D.subBoundary W
      · by_cases hbD : e.1 ∈ D.boundary
        · simp only [HyperTensorNet.inducedNet_boundary, resPos, gluePos, hbW, hbD, ↓reduceDIte]
        · have he_ext : e.1 ∈ Eext := by
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨?_, ?_⟩, hbD⟩
            · exact D.subModes_sub_modes W he_sub
            · intro hbad; exact (Finset.mem_sdiff.mp hbad).2 hbW
          simp only [HyperTensorNet.inducedNet_boundary, resPos, gluePos, hbW, hbD, he_ext,
            ↓reduceDIte, eqE, Equiv.trans_apply, equivPosOfEq, mergeDisjointPos, Equiv.coe_fn_mk]
      · have he_int : e.1 ∈ Eint := Finset.mem_sdiff.mpr ⟨he_sub, hbW⟩
        have hnbD : e.1 ∉ D.boundary := fun hbD =>
          hbW ((D.mem_subBoundary W e.1).mpr ⟨he_sub, Or.inl hbD⟩)
        have hne_ext : e.1 ∉ Eext := Finset.disjoint_right.mp hDisjE he_int
        simp only [HyperTensorNet.inducedNet_boundary, resPos, gluePos, hbW, hnbD, hne_ext,
          ↓reduceDIte, eqE, Equiv.trans_apply, equivPosOfEq, mergeDisjointPos, Equiv.coe_fn_mk]
        rfl
    simp_rw [hIndEval, Finset.sum_mul]
    rw [← Equiv.sum_comp eqE, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j_ext _ => Finset.sum_congr rfl fun j_int _ => ?_
    have hRemEq :
        (∏ v ∈ rem.attach, D.tensor v.1 (gluePos (D.inc_rem_sub_ext W v.2) i j_ext)) =
          ∏ v ∈ rem, D.tensor v (gluePos (D.inc_sub_boundary_union_sdiff v) i (eqE (j_ext, j_int))) := by
      conv_rhs => rw [← Finset.prod_attach rem]
      refine Finset.prod_congr rfl fun ⟨v, hv⟩ _ => ?_
      congr 1
      funext e
      by_cases hbD : e.1 ∈ D.boundary
      · simp only [gluePos, hbD, ↓reduceDIte]
      · have he_ext : e.1 ∈ Eext := by
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨?_, ?_⟩, hbD⟩
          · exact D.inc_sub v (Finset.mem_sdiff.mp hv).1 e.2
          · intro hbad
            obtain ⟨hsub, hnb⟩ := Finset.mem_sdiff.mp hbad
            exact hnb ((D.mem_subBoundary W e.1).mpr ⟨hsub, Or.inr ⟨v, hv, e.2⟩⟩)
        simp only [gluePos, hbD, he_ext, ↓reduceDIte, eqE, Equiv.trans_apply, equivPosOfEq,
          mergeDisjointPos, Equiv.coe_fn_mk, resPos]
    rw [hRemEq]
    have hDisjV : Disjoint Wv rem :=
      Finset.disjoint_left.mpr fun v hv1 hv2 => (Finset.mem_sdiff.mp hv2).2 (Finset.mem_inter.mp hv1).1
    have hUnionV : Wv ∪ rem = D.verts := by
      ext v
      simp only [Wv, rem, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    rw [← Finset.prod_union hDisjV, hUnionV]
  · have hWvEmpty : Wv = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hSubEmpty : D.subModes W = ∅ := D.subModes_eq_empty_of_disjoint hWvEmpty
    have hBndEmpty : D.subBoundary W = ∅ := D.subBoundary_eq_empty_of_disjoint hWvEmpty
    have hIndOne : ∀ j_ext : ModePos J Eext,
        (D.inducedNet W).evalTensor (gluePos (D.subBoundary_sub_ext W) i j_ext) = 1 := by
      intro j_ext
      change (∑ j_int : ModePos J Eint,
          ∏ u ∈ (D.inducedNet W).verts,
            (D.inducedNet W).tensor u
              (gluePos ((D.inducedNet W).inc_sub_boundary_union_sdiff u)
                (gluePos (D.subBoundary_sub_ext W) i j_ext) j_int)) = 1
      have hV : (D.inducedNet W).verts = {0} := by
        dsimp only [HyperTensorNet.inducedNet]; simp only [Wv, hne, ↓reduceIte]
      rw [hV]
      have hEintEmpty : Eint = ∅ := by simp [Eint, hSubEmpty]
      let j₀ : ModePos J Eint := (equivPosOfEq hEintEmpty).symm (emptyModePos J)
      have hUniq : ∀ j_int : ModePos J Eint, j_int = j₀ := by
        intro j_int
        apply (equivPosOfEq hEintEmpty).injective
        rw [Equiv.apply_symm_apply]
        exact modePos_empty_eq J ((equivPosOfEq hEintEmpty) j_int)
      rw [Finset.sum_eq_single j₀]
      · rw [Finset.prod_singleton]
        have h0 : (0 : Nat) ∉ W ∩ D.verts := by simp [Wv, hWvEmpty] at *
        exact D.inducedNet_tensor_notMem W h0 _
      · intro j_int _ hne_j; exact absurd (hUniq j_int) hne_j
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hIndOne, one_mul]
    have hEextEq : Eext = D.modes \ D.boundary := by
      simp [Eext, HyperTensorNet.contractSubset, hSubEmpty, hBndEmpty]
    have hRemVerts : rem = D.verts := by
      ext v
      simp only [rem, Finset.mem_sdiff]
      refine ⟨fun h => h.1, fun hv => ⟨hv, fun hvW => ?_⟩⟩
      have : v ∈ Wv := Finset.mem_inter.mpr ⟨hvW, hv⟩
      simp [hWvEmpty] at this
    rw [← Equiv.sum_comp (equivPosOfEq hEextEq)]
    refine Finset.sum_congr rfl fun j_ext _ => ?_
    conv_rhs => rw [← hRemVerts, ← Finset.prod_attach rem]
    refine Finset.prod_congr rfl fun ⟨v, hv⟩ _ => rfl

/-! ## Section 3: Executions, Binary & Connected-Adjacent Normal Forms (`Lemmas 4.1, A.2, A.3`) -/

/-- Valid multi-step contraction execution of a hypergraph tensor network `D` (`Section 4.4`):
each step contracts a subset `W ⊆ D.verts` having either `|W| ≥ 2` or `|W| = 1` containing a
vertex incident to a loop, terminating at a single loopless vertex. -/
inductive NetExec {R M : Type} [CommRing R] [DecidableEq M] {J : ModeTyping M} :
    HyperTensorNet R J → Type
  | done {D : HyperTensorNet R J} (hCard : D.verts.card = 1) (hLoop : D.IsLoopless) : NetExec D
  | step {D : HyperTensorNet R J} (W : Finset Nat) (hSub : W ⊆ D.verts)
      (hValid : 2 ≤ W.card ∨ (W.card = 1 ∧ ∃ v ∈ W, ∃ e, D.isLoop e ∧ e ∈ D.inc v))
      (rest : NetExec (D.contractSubset W)) : NetExec D

/-- Maximum single-step contraction cost `max_k c(D_{k-1}, W_{k-1})` of an execution (`0` for `done`). -/
def NetExec.cost {R M : Type} [CommRing R] [DecidableEq M] {J : ModeTyping M}
    {D : HyperTensorNet R J} : NetExec D → Nat
  | .done _ _ => 0
  | .step (D := D) W _ _ rest => max (D.stepCost W) rest.cost

/-- Maximum contracted vertex-set size `max_k |W_{k-1}|` across all steps of an execution. -/
def NetExec.maxSetCard {R M : Type} [CommRing R] [DecidableEq M] {J : ModeTyping M}
    {D : HyperTensorNet R J} : NetExec D → Nat
  | .done _ _ => 0
  | .step W _ _ rest => max W.card rest.maxSetCard

/-- Predicate asserting that every contracted set in an execution has size **exact two** (`|W| = 2`). -/
def NetExec.AllExactTwo {R M : Type} [CommRing R] [DecidableEq M] {J : ModeTyping M}
    {D : HyperTensorNet R J} : NetExec D → Prop
  | .done _ _ => True
  | .step W _ _ rest => W.card = 2 ∧ rest.AllExactTwo

/-- Contracting the entire vertex set `D.verts` yields a single-vertex loopless network. -/
theorem HyperTensorNet.contractSubset_all_single_loopless {R M : Type} [CommRing R] [DecidableEq M]
    {J : ModeTyping M} (D : HyperTensorNet R J) :
    (D.contractSubset D.verts).verts.card = 1 ∧ (D.contractSubset D.verts).IsLoopless := by
  have hVerts : (D.contractSubset D.verts).verts = {D.freshVert} := by
    change insert D.freshVert (D.verts \ D.verts) = {D.freshVert}
    simp
  refine ⟨by rw [hVerts, Finset.card_singleton], ?_⟩
  intro e ⟨he_m, he_nb, _⟩
  obtain ⟨he_D, he_not_int⟩ := Finset.mem_sdiff.mp he_m
  obtain ⟨v, hv, hi⟩ := D.nondegenerate e he_D
  have hsub : e ∈ D.subModes D.verts :=
    (D.mem_subModes D.verts e).mpr ⟨he_D, v, Finset.mem_inter.mpr ⟨hv, hv⟩, hi⟩
  have hbW : e ∈ D.subBoundary D.verts := by
    by_contra hnb
    exact he_not_int (Finset.mem_sdiff.mpr ⟨hsub, hnb⟩)
  rcases ((D.mem_subBoundary D.verts e).mp hbW).2 with hbD | ⟨z, hz, _⟩
  · exact he_nb hbD
  · rw [Finset.sdiff_self] at hz
    exact Finset.notMem_empty z hz

/-- Every nonempty hypergraph tensor network admits at least one valid execution. -/
theorem HyperTensorNet.exists_netExec {R M : Type} [CommRing R] [DecidableEq M] {J : ModeTyping M}
    (D : HyperTensorNet R J) (hne : D.verts.Nonempty) : Nonempty (NetExec D) := by
  classical
  have h1 : 1 ≤ D.verts.card := Finset.card_pos.mpr hne
  by_cases h2 : 2 ≤ D.verts.card
  · obtain ⟨hc, hl⟩ := D.contractSubset_all_single_loopless
    exact ⟨.step D.verts (Finset.Subset.refl _) (Or.inl h2) (.done hc hl)⟩
  · have hCard1 : D.verts.card = 1 := by omega
    by_cases hLoop : D.IsLoopless
    · exact ⟨.done hCard1 hLoop⟩
    · unfold HyperTensorNet.IsLoopless at hLoop
      push Not at hLoop
      obtain ⟨e, he_m, he_nb, hinc1⟩ := hLoop
      obtain ⟨v, hv, hi⟩ := D.nondegenerate e he_m
      obtain ⟨hc, hl⟩ := D.contractSubset_all_single_loopless
      exact ⟨.step D.verts (Finset.Subset.refl _)
        (Or.inr ⟨hCard1, v, hv, e, ⟨he_m, he_nb, hinc1⟩, hi⟩) (.done hc hl)⟩

/-- Intrinsic execution cost `c(D)` of a hypergraph tensor network `D` (`Section 4.4`):
minimum of `E.cost` over all `E : NetExec D` when `D.verts.Nonempty` (`0` if `D.verts = ∅`). -/
noncomputable def HyperTensorNet.netCost {R M : Type} [CommRing R] [DecidableEq M]
    {J : ModeTyping M} (D : HyperTensorNet R J) : Nat := by
  classical
  exact if h : D.verts.Nonempty then
    Nat.find (show ∃ c : Nat, ∃ E : NetExec D, E.cost ≤ c from
      let ⟨E⟩ := D.exists_netExec h; ⟨E.cost, E, le_rfl⟩)
  else
    0

/-- `D.netCost` is at most `E.cost` for every valid execution `E : NetExec D`. -/
theorem HyperTensorNet.netCost_le_of_exec {R M : Type} [CommRing R] [DecidableEq M]
    {J : ModeTyping M} (D : HyperTensorNet R J) (hne : D.verts.Nonempty) (E : NetExec D) :
    D.netCost ≤ E.cost := by
  classical
  unfold HyperTensorNet.netCost
  simp only [hne, ↓reduceDIte]
  exact Nat.find_min' _ ⟨E, le_rfl⟩

/-- Every nonempty `D` admits a minimum-cost execution `E : NetExec D` with `E.cost = D.netCost`. -/
theorem HyperTensorNet.exists_minCost_exec {R M : Type} [CommRing R] [DecidableEq M]
    {J : ModeTyping M} (D : HyperTensorNet R J) (hne : D.verts.Nonempty) :
    ∃ E : NetExec D, E.cost = D.netCost := by
  classical
  have hspec : ∃ E : NetExec D, E.cost ≤ D.netCost := by
    unfold HyperTensorNet.netCost
    simp only [hne, ↓reduceDIte]
    exact Nat.find_spec (show ∃ c : Nat, ∃ E : NetExec D, E.cost ≤ c from
      let ⟨E⟩ := D.exists_netExec hne; ⟨E.cost, E, le_rfl⟩)
  obtain ⟨E, hle⟩ := hspec
  exact ⟨E, le_antisymm hle (D.netCost_le_of_exec hne E)⟩

/-- Diagram-level vertex isomorphism `φ : Nat → Nat` between two tensor networks `D₁, D₂` sharing
identical modes, boundary, and vertex incidences (abstracting away concrete fresh-vertex IDs). -/
structure DiagramIso {R M : Type} [CommRing R] [DecidableEq M] {J : ModeTyping M}
    (D₁ D₂ : HyperTensorNet R J) (φ : Nat → Nat) : Prop where
  -- `φ` is injective on `D₁.verts`.
  inj : ∀ u ∈ D₁.verts, ∀ v ∈ D₁.verts, φ u = φ v → u = v
  -- `φ` maps `D₁.verts` onto `D₂.verts`.
  verts_eq : D₂.verts = D₁.verts.image φ
  -- `D₁` and `D₂` have the same active modes.
  modes_eq : D₂.modes = D₁.modes
  -- `D₁` and `D₂` have the same boundary modes.
  boundary_eq : D₂.boundary = D₁.boundary
  -- `φ` preserves vertex-mode incidence on `D₁.verts`.
  inc_eq : ∀ v ∈ D₁.verts, D₂.inc (φ v) = D₁.inc v

/-- Under `DiagramIso D₁ D₂ φ`, incident-vertex cardinalities `|(incVerts e)|` match on all modes. -/
private theorem DiagramIso.incVerts_card_eq {R M : Type} [CommRing R] [DecidableEq M]
    {J : ModeTyping M} {D₁ D₂ : HyperTensorNet R J} {φ : Nat → Nat}
    (hIso : DiagramIso D₁ D₂ φ) (e : M) :
    (D₂.incVerts e).card = (D₁.incVerts e).card := by
  have hImg : D₂.incVerts e = (D₁.incVerts e).image φ := by
    ext w
    simp only [HyperTensorNet.mem_incVerts, Finset.mem_image, hIso.verts_eq]
    constructor
    · rintro ⟨⟨v, hv, rfl⟩, hi⟩
      rw [hIso.inc_eq v hv] at hi
      exact ⟨v, ⟨hv, hi⟩, rfl⟩
    · rintro ⟨v, ⟨hv, hi⟩, rfl⟩
      rw [hIso.inc_eq v hv]
      exact ⟨⟨v, hv, rfl⟩, hi⟩
  rw [hImg, Finset.card_image_of_injOn]
  intro u hu v hv heq
  exact hIso.inj u (D₁.mem_incVerts e u |>.mp hu).1 v (D₁.mem_incVerts e v |>.mp hv).1 heq

/-- Under `DiagramIso D₁ D₂ φ`, `isLoop` is preserved identically. -/
private theorem DiagramIso.isLoop_iff {R M : Type} [CommRing R] [DecidableEq M]
    {J : ModeTyping M} {D₁ D₂ : HyperTensorNet R J} {φ : Nat → Nat}
    (hIso : DiagramIso D₁ D₂ φ) (e : M) :
    D₂.isLoop e ↔ D₁.isLoop e := by
  simp only [HyperTensorNet.isLoop, hIso.modes_eq, hIso.boundary_eq, hIso.incVerts_card_eq e]

/-- Pull back any execution `E₂ : NetExec D₂` along `DiagramIso D₁ D₂ φ` with identical cost and
contracted set sizes. -/
theorem DiagramIso.pullbackExec {R M : Type} [CommRing R] [DecidableEq M]
    {J : ModeTyping M} {D₂ : HyperTensorNet R J} (E₂ : NetExec D₂) :
    ∀ {D₁ : HyperTensorNet R J} {φ : Nat → Nat}, DiagramIso D₁ D₂ φ →
      ∃ E₁ : NetExec D₁,
        E₁.cost = E₂.cost ∧ E₁.maxSetCard = E₂.maxSetCard ∧ (E₂.AllExactTwo → E₁.AllExactTwo) := by
  induction E₂ with
  | @done D₂ hCard₂ hLoop₂ =>
      intro D₁ φ hIso
      have hCard₁ : D₁.verts.card = 1 := by
        have hEq : D₂.verts.card = D₁.verts.card := by
          rw [hIso.verts_eq, Finset.card_image_of_injOn]
          exact fun u hu v hv => hIso.inj u hu v hv
        omega
      have hLoop₁ : D₁.IsLoopless := fun e he => hLoop₂ e ((hIso.isLoop_iff e).mpr he)
      exact ⟨.done hCard₁ hLoop₁, rfl, rfl, fun _ => trivial⟩
  | @step D₂ W₂ hSub₂ hValid₂ rest₂ ih =>
      intro D₁ φ hIso
      let W₁ : Finset Nat := D₁.verts.filter fun v => φ v ∈ W₂
      have hSub₁ : W₁ ⊆ D₁.verts := Finset.filter_subset _ _
      have hImgW : W₁.image φ = W₂ := by
        ext w
        simp only [W₁, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨v, ⟨_, hφ⟩, rfl⟩; exact hφ
        · intro hw
          have hwV : w ∈ D₁.verts.image φ := hIso.verts_eq ▸ hSub₂ hw
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hwV
          exact ⟨v, ⟨hv, hw⟩, rfl⟩
      have hCardW : W₁.card = W₂.card := by
        rw [← hImgW, Finset.card_image_of_injOn]
        exact fun u hu v hv => hIso.inj u (hSub₁ hu) v (hSub₁ hv)
      have hSubModes : D₁.subModes W₁ = D₂.subModes W₂ := by
        ext e
        simp only [HyperTensorNet.mem_subModes, hIso.modes_eq]
        constructor
        · rintro ⟨he, v, hv, hi⟩
          have hvW₁ : v ∈ W₁ := (Finset.mem_inter.mp hv).1
          have hvD₁ : v ∈ D₁.verts := (Finset.mem_inter.mp hv).2
          refine ⟨he, φ v, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hvW₁).2, ?_⟩, ?_⟩
          · rw [hIso.verts_eq]; exact Finset.mem_image_of_mem φ hvD₁
          · rw [hIso.inc_eq v hvD₁]; exact hi
        · rintro ⟨he, w, hw, hi⟩
          obtain ⟨hwW₂, hwD₂⟩ := Finset.mem_inter.mp hw
          rw [hIso.verts_eq] at hwD₂
          obtain ⟨v, hvD₁, rfl⟩ := Finset.mem_image.mp hwD₂
          rw [hIso.inc_eq v hvD₁] at hi
          exact ⟨he, v, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hvD₁, hwW₂⟩, hvD₁⟩, hi⟩
      have hSubBnd : D₁.subBoundary W₁ = D₂.subBoundary W₂ := by
        ext e
        simp only [HyperTensorNet.mem_subBoundary, hSubModes, hIso.boundary_eq]
        refine and_congr_right fun _ => or_congr_right ?_
        constructor
        · rintro ⟨v, hv, hi⟩
          obtain ⟨hvD₁, hnvW₁⟩ := Finset.mem_sdiff.mp hv
          have hnvW₂ : φ v ∉ W₂ := fun h => hnvW₁ (Finset.mem_filter.mpr ⟨hvD₁, h⟩)
          refine ⟨φ v, Finset.mem_sdiff.mpr ⟨?_, hnvW₂⟩, ?_⟩
          · rw [hIso.verts_eq]; exact Finset.mem_image_of_mem φ hvD₁
          · rw [hIso.inc_eq v hvD₁]; exact hi
        · rintro ⟨w, hw, hi⟩
          obtain ⟨hwD₂, hnwW₂⟩ := Finset.mem_sdiff.mp hw
          rw [hIso.verts_eq] at hwD₂
          obtain ⟨v, hvD₁, rfl⟩ := Finset.mem_image.mp hwD₂
          rw [hIso.inc_eq v hvD₁] at hi
          have hnvW₁ : v ∉ W₁ := fun h => hnwW₂ (Finset.mem_filter.mp h).2
          exact ⟨v, Finset.mem_sdiff.mpr ⟨hvD₁, hnvW₁⟩, hi⟩
      have hValid₁ : 2 ≤ W₁.card ∨ (W₁.card = 1 ∧ ∃ v ∈ W₁, ∃ e, D₁.isLoop e ∧ e ∈ D₁.inc v) := by
        rcases hValid₂ with h2 | ⟨h1, w, hwW₂, e, hle₂, hi₂⟩
        · exact Or.inl (by omega)
        · right
          refine ⟨by omega, ?_⟩
          rw [← hImgW] at hwW₂
          obtain ⟨v, hvW₁, rfl⟩ := Finset.mem_image.mp hwW₂
          have hvD₁ : v ∈ D₁.verts := hSub₁ hvW₁
          rw [hIso.inc_eq v hvD₁] at hi₂
          exact ⟨v, hvW₁, e, (hIso.isLoop_iff e).mp hle₂, hi₂⟩
      let φ' : Nat → Nat := fun u => if u = D₁.freshVert then D₂.freshVert else φ u
      have hIso' : DiagramIso (D₁.contractSubset W₁) (D₂.contractSubset W₂) φ' := by
        have hw₁ : D₁.freshVert ∉ D₁.verts \ W₁ :=
          fun h => D₁.freshVert_notMem (Finset.mem_sdiff.mp h).1
        have hw₂ : D₂.freshVert ∉ D₂.verts \ W₂ :=
          fun h => D₂.freshVert_notMem (Finset.mem_sdiff.mp h).1
        refine
          { inj := ?_
            verts_eq := ?_
            modes_eq := ?_
            boundary_eq := hIso.boundary_eq
            inc_eq := ?_ }
        · intro u hu v hv heq
          rcases Finset.mem_insert.mp hu with rfl | hu_rem <;>
            rcases Finset.mem_insert.mp hv with rfl | hv_rem
          · rfl
          · have hne : v ≠ D₁.freshVert := fun h => hw₁ (h ▸ hv_rem)
            simp only [φ', hne, ↓reduceIte] at heq
            have hφv : φ v ∈ D₂.verts \ W₂ := by
              obtain ⟨hvD₁, hnvW₁⟩ := Finset.mem_sdiff.mp hv_rem
              refine Finset.mem_sdiff.mpr ⟨?_, fun h => hnvW₁ (Finset.mem_filter.mpr ⟨hvD₁, h⟩)⟩
              rw [hIso.verts_eq]; exact Finset.mem_image_of_mem φ hvD₁
            exact absurd (heq ▸ hφv) hw₂
          · have hne : u ≠ D₁.freshVert := fun h => hw₁ (h ▸ hu_rem)
            simp only [φ', hne, ↓reduceIte] at heq
            have hφu : φ u ∈ D₂.verts \ W₂ := by
              obtain ⟨huD₁, hnuW₁⟩ := Finset.mem_sdiff.mp hu_rem
              refine Finset.mem_sdiff.mpr ⟨?_, fun h => hnuW₁ (Finset.mem_filter.mpr ⟨huD₁, h⟩)⟩
              rw [hIso.verts_eq]; exact Finset.mem_image_of_mem φ huD₁
            exact absurd (heq.symm ▸ hφu) hw₂
          · have hneu : u ≠ D₁.freshVert := fun h => hw₁ (h ▸ hu_rem)
            have hnev : v ≠ D₁.freshVert := fun h => hw₁ (h ▸ hv_rem)
            simp only [φ', hneu, hnev, ↓reduceIte] at heq
            exact hIso.inj u (Finset.mem_sdiff.mp hu_rem).1 v (Finset.mem_sdiff.mp hv_rem).1 heq
        · ext z
          change z ∈ insert D₂.freshVert (D₂.verts \ W₂) ↔
            z ∈ (insert D₁.freshVert (D₁.verts \ W₁)).image φ'
          simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_sdiff]
          constructor
          · rintro (rfl | ⟨hzD₂, hnzW₂⟩)
            · exact ⟨D₁.freshVert, Or.inl rfl, by simp [φ']⟩
            · rw [hIso.verts_eq] at hzD₂
              obtain ⟨v, hvD₁, rfl⟩ := Finset.mem_image.mp hzD₂
              have hnvW₁ : v ∉ W₁ := fun h => hnzW₂ (Finset.mem_filter.mp h).2
              have hne : v ≠ D₁.freshVert := fun h => D₁.freshVert_notMem (h ▸ hvD₁)
              exact ⟨v, Or.inr ⟨hvD₁, hnvW₁⟩, by simp [φ', hne]⟩
          · rintro ⟨u, rfl | ⟨huD₁, hnuW₁⟩, rfl⟩
            · exact Or.inl (by simp [φ'])
            · have hne : u ≠ D₁.freshVert := fun h => D₁.freshVert_notMem (h ▸ huD₁)
              simp only [φ', hne, ↓reduceIte]
              refine Or.inr ⟨?_, fun h => hnuW₁ (Finset.mem_filter.mpr ⟨huD₁, h⟩)⟩
              rw [hIso.verts_eq]; exact Finset.mem_image_of_mem φ huD₁
        · change D₂.modes \ (D₂.subModes W₂ \ D₂.subBoundary W₂) =
            D₁.modes \ (D₁.subModes W₁ \ D₁.subBoundary W₁)
          rw [hIso.modes_eq, hSubModes, hSubBnd]
        · intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hu_rem
          · simp only [φ', ↓reduceIte, D₁.contractSubset_inc_fresh W₁,
              D₂.contractSubset_inc_fresh W₂, hSubBnd]
          · have hne : u ≠ D₁.freshVert := fun h => hw₁ (h ▸ hu_rem)
            obtain ⟨huD₁, hnuW₁⟩ := Finset.mem_sdiff.mp hu_rem
            have hφ_rem : φ u ∈ D₂.verts \ W₂ := by
              refine Finset.mem_sdiff.mpr ⟨?_, fun h => hnuW₁ (Finset.mem_filter.mpr ⟨huD₁, h⟩)⟩
              rw [hIso.verts_eq]; exact Finset.mem_image_of_mem φ huD₁
            simp only [φ', hne, ↓reduceIte, D₁.contractSubset_inc_rem W₁ hu_rem,
              D₂.contractSubset_inc_rem W₂ hφ_rem, hIso.inc_eq u huD₁]
      obtain ⟨rest₁, hCost, hMax, hTwo⟩ := ih hIso'
      refine ⟨.step W₁ hSub₁ hValid₁ rest₁, ?_, ?_, ?_⟩
      · simp only [NetExec.cost, HyperTensorNet.stepCost, hSubModes, hCost]
      · simp only [NetExec.maxSetCard, hCardW, hMax]
      · rintro ⟨hW2, hRest2⟩
        exact ⟨by omega, hTwo hRest2⟩

/-- Splitting a single large contraction `W` (`|W| ≥ 3`) into `W' = W.erase u` followed by
`{D.freshVert, u}` yields a `DiagramIso` to `D.contractSubset W` without increasing step cost. -/
private theorem splitLargeContractionStep {R M : Type} [CommRing R] [DecidableEq M]
    {J : ModeTyping M} :
    ∀ (k : Nat) (D : HyperTensorNet R J) (W : Finset Nat),
      W.card = k → W ⊆ D.verts →
      (2 ≤ W.card ∨ (W.card = 1 ∧ ∃ v ∈ W, ∃ e, D.isLoop e ∧ e ∈ D.inc v)) →
      ∀ (rest : NetExec (D.contractSubset W)), rest.maxSetCard ≤ 2 →
        ∃ E : NetExec D, E.cost ≤ max (D.stepCost W) rest.cost ∧ E.maxSetCard ≤ 2 := by
  intro k
  induction k with
  | zero =>
      intro D W hCard _ hValid _ _
      rcases hValid with h2 | ⟨h1, _⟩ <;> omega
  | succ k ih =>
      intro D W hCard hSub hValid rest hRest2
      by_cases hle2 : W.card ≤ 2
      · refine ⟨.step W hSub hValid rest, le_rfl, ?_⟩
        simp only [NetExec.maxSetCard, Nat.max_le]
        exact ⟨hle2, hRest2⟩
      · have hge3 : 3 ≤ W.card := by omega
        obtain ⟨u, huW⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
        let W' : Finset Nat := W.erase u
        have hCardW' : W'.card = k := by
          dsimp only [W']
          have := Finset.card_erase_of_mem huW
          omega
        have hSubW' : W' ⊆ D.verts := (Finset.erase_subset u W).trans hSub
        have hValidW' : 2 ≤ W'.card ∨ (W'.card = 1 ∧ ∃ v ∈ W', ∃ e, D.isLoop e ∧ e ∈ D.inc v) :=
          Or.inl (by omega)
        have huD : u ∈ D.verts := hSub huW
        have hu_rem : u ∈ D.verts \ W' :=
          Finset.mem_sdiff.mpr ⟨huD, Finset.notMem_erase u W⟩
        let D₁ := D.contractSubset W'
        let P : Finset Nat := {D.freshVert, u}
        have hu_ne_fresh : u ≠ D.freshVert := fun h => D.freshVert_notMem (h ▸ huD)
        have hCardP : P.card = 2 := Finset.card_pair hu_ne_fresh.symm
        have hSubP : P ⊆ D₁.verts := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Finset.mem_insert_self _ _
          · rw [Finset.mem_singleton.mp hx']
            exact Finset.mem_insert_of_mem hu_rem
        have hSubModesW' : D.subModes W' ⊆ D.subModes W := by
          intro e he
          obtain ⟨he_m, w, hw, hi⟩ := (D.mem_subModes W' e).mp he
          exact (D.mem_subModes W e).mpr
            ⟨he_m, w, Finset.mem_inter.mpr ⟨Finset.erase_subset u W (Finset.mem_inter.mp hw).1,
              (Finset.mem_inter.mp hw).2⟩, hi⟩
        have hSubModesP_eq : D₁.subModes P = D.subBoundary W' ∪ D.inc u := by
          ext e
          simp only [HyperTensorNet.mem_subModes, Finset.mem_union]
          constructor
          · rintro ⟨_, x, hx, hi⟩
            have hxP : x ∈ P := (Finset.mem_inter.mp hx).1
            rcases Finset.mem_insert.mp hxP with rfl | hxu
            · rw [D.contractSubset_inc_fresh W'] at hi
              exact Or.inl hi
            · rw [Finset.mem_singleton.mp hxu, D.contractSubset_inc_rem W' hu_rem] at hi
              exact Or.inr hi
          · rintro (hbW' | hiu)
            · have he_D₁ : e ∈ D₁.modes := by
                refine Finset.mem_sdiff.mpr ⟨D.subModes_sub_modes W' (D.subBoundary_sub_subModes W' hbW'), ?_⟩
                intro hbad; exact (Finset.mem_sdiff.mp hbad).2 hbW'
              refine ⟨he_D₁, D.freshVert, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _,
                hSubP (Finset.mem_insert_self _ _)⟩, ?_⟩
              rw [D.contractSubset_inc_fresh W']; exact hbW'
            · have he_D₁ : e ∈ D₁.modes := by
                refine Finset.mem_sdiff.mpr ⟨D.inc_sub u huD hiu, ?_⟩
                intro hbad
                obtain ⟨hsub, hnb⟩ := Finset.mem_sdiff.mp hbad
                exact hnb ((D.mem_subBoundary W' e).mpr ⟨hsub, Or.inr ⟨u, hu_rem, hiu⟩⟩)
              have huP : u ∈ P := Finset.mem_insert_of_mem (Finset.mem_singleton_self u)
              refine ⟨he_D₁, u, Finset.mem_inter.mpr ⟨huP, hSubP huP⟩, ?_⟩
              rw [D.contractSubset_inc_rem W' hu_rem]; exact hiu
        have hSubModesP_sub : D₁.subModes P ⊆ D.subModes W := by
          rw [hSubModesP_eq]
          intro e he
          rcases Finset.mem_union.mp he with hbW' | hiu
          · exact hSubModesW' (D.subBoundary_sub_subModes W' hbW')
          · exact (D.mem_subModes W e).mpr
              ⟨D.inc_sub u huD hiu, u, Finset.mem_inter.mpr ⟨huW, huD⟩, hiu⟩
        have hRemP_eq : D₁.verts \ P = D.verts \ W := by
          ext z
          change z ∈ insert D.freshVert (D.verts \ W') \ {D.freshVert, u} ↔ z ∈ D.verts \ W
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, W', Finset.mem_erase]
          constructor
          · rintro ⟨rfl | ⟨hzD, hnzW'⟩, hnot⟩
            · exact False.elim (hnot (Or.inl rfl))
            · refine ⟨hzD, fun hzW => ?_⟩
              have hne_u : z ≠ u := fun h => hnot (Or.inr h)
              exact hnzW' ⟨hne_u, hzW⟩
          · rintro ⟨hzD, hnzW⟩
            have hne_f : z ≠ D.freshVert := fun h => D.freshVert_notMem (h ▸ hzD)
            have hne_u : z ≠ u := fun h => hnzW (h ▸ huW)
            exact ⟨Or.inr ⟨hzD, fun h => hnzW h.2⟩, fun h => h.elim hne_f hne_u⟩
        have hSubBndP_eq : D₁.subBoundary P = D.subBoundary W := by
          ext e
          simp only [HyperTensorNet.mem_subBoundary, hRemP_eq]
          constructor
          · rintro ⟨heP, hb | ⟨z, hz, hzi⟩⟩
            · exact ⟨hSubModesP_sub heP, Or.inl hb⟩
            · have hzW' : z ∈ D.verts \ W' :=
                Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hz).1,
                  fun h => (Finset.mem_sdiff.mp hz).2 (Finset.erase_subset u W h)⟩
              rw [D.contractSubset_inc_rem W' hzW'] at hzi
              exact ⟨hSubModesP_sub heP, Or.inr ⟨z, hz, hzi⟩⟩
          · rintro ⟨heW, hb | ⟨z, hz, hzi⟩⟩
            · obtain ⟨he_m, x, hx, hxi⟩ := (D.mem_subModes W e).mp heW
              have heP : e ∈ D₁.subModes P := by
                rw [hSubModesP_eq, Finset.mem_union]
                by_cases hxu : x = u
                · exact Or.inr (hxu ▸ hxi)
                · left
                  refine (D.mem_subBoundary W' e).mpr ⟨?_, Or.inl hb⟩
                  exact (D.mem_subModes W' e).mpr ⟨he_m, x,
                    Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hxu, (Finset.mem_inter.mp hx).1⟩,
                      (Finset.mem_inter.mp hx).2⟩, hxi⟩
              exact ⟨heP, Or.inl hb⟩
            · obtain ⟨he_m, x, hx, hxi⟩ := (D.mem_subModes W e).mp heW
              have hzW' : z ∈ D.verts \ W' :=
                Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hz).1,
                  fun h => (Finset.mem_sdiff.mp hz).2 (Finset.erase_subset u W h)⟩
              have heP : e ∈ D₁.subModes P := by
                rw [hSubModesP_eq, Finset.mem_union]
                by_cases hxu : x = u
                · exact Or.inr (hxu ▸ hxi)
                · left
                  refine (D.mem_subBoundary W' e).mpr ⟨?_, Or.inr ⟨z, hzW', hzi⟩⟩
                  exact (D.mem_subModes W' e).mpr ⟨he_m, x,
                    Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hxu, (Finset.mem_inter.mp hx).1⟩,
                      (Finset.mem_inter.mp hx).2⟩, hxi⟩
              refine ⟨heP, Or.inr ⟨z, hz, ?_⟩⟩
              rw [D.contractSubset_inc_rem W' hzW']; exact hzi
        let D₂ := D₁.contractSubset P
        let φ : Nat → Nat := fun x => if x = D₁.freshVert then D.freshVert else x
        have hIso : DiagramIso D₂ (D.contractSubset W) φ := by
          have hw₂ : D₁.freshVert ∉ D.verts \ W := by
            rw [← hRemP_eq]
            exact fun h => D₁.freshVert_notMem (Finset.mem_sdiff.mp h).1
          have hwW : D.freshVert ∉ D.verts \ W :=
            fun h => D.freshVert_notMem (Finset.mem_sdiff.mp h).1
          refine
            { inj := ?_
              verts_eq := ?_
              modes_eq := ?_
              boundary_eq := rfl
              inc_eq := ?_ }
          · intro a ha b hb heq
            change a ∈ insert D₁.freshVert (D₁.verts \ P) at ha
            change b ∈ insert D₁.freshVert (D₁.verts \ P) at hb
            rw [hRemP_eq] at ha hb
            rcases Finset.mem_insert.mp ha with rfl | ha' <;>
              rcases Finset.mem_insert.mp hb with rfl | hb'
            · rfl
            · have hne : b ≠ D₁.freshVert := fun h => hw₂ (h ▸ hb')
              simp only [φ, hne, ↓reduceIte] at heq
              exact absurd (heq ▸ hb') hwW
            · have hne : a ≠ D₁.freshVert := fun h => hw₂ (h ▸ ha')
              simp only [φ, hne, ↓reduceIte] at heq
              exact absurd (heq.symm ▸ ha') hwW
            · have hnea : a ≠ D₁.freshVert := fun h => hw₂ (h ▸ ha')
              have hneb : b ≠ D₁.freshVert := fun h => hw₂ (h ▸ hb')
              simp only [φ, hnea, hneb, ↓reduceIte] at heq
              exact heq
          · ext z
            change z ∈ insert D.freshVert (D.verts \ W) ↔
              z ∈ (insert D₁.freshVert (D₁.verts \ P)).image φ
            rw [hRemP_eq]
            simp only [Finset.mem_insert, Finset.mem_image]
            constructor
            · rintro (rfl | hz)
              · exact ⟨D₁.freshVert, Or.inl rfl, by simp [φ]⟩
              · have hne : z ≠ D₁.freshVert := fun h => hw₂ (h ▸ hz)
                exact ⟨z, Or.inr hz, by simp [φ, hne]⟩
            · rintro ⟨a, rfl | ha, rfl⟩
              · exact Or.inl (by simp [φ])
              · have hne : a ≠ D₁.freshVert := fun h => hw₂ (h ▸ ha)
                simp only [φ, hne, ↓reduceIte]
                exact Or.inr ha
          · ext e
            change e ∈ D.modes \ (D.subModes W \ D.subBoundary W) ↔
              e ∈ (D.modes \ (D.subModes W' \ D.subBoundary W')) \
                (D₁.subModes P \ D₁.subBoundary P)
            rw [hSubBndP_eq, hSubModesP_eq]
            simp only [Finset.mem_sdiff, Finset.mem_union]
            constructor
            · rintro ⟨he_m, hnotW⟩
              refine ⟨⟨he_m, fun ⟨hsubW', hnbW'⟩ => hnotW ⟨hSubModesW' hsubW', fun hbW => hnbW' ?_⟩⟩,
                fun ⟨hP, hnbW⟩ => hnotW ⟨?_, hnbW⟩⟩
              · rcases ((D.mem_subBoundary W e).mp hbW).2 with hbD | ⟨z, hz, hzi⟩
                · exact (D.mem_subBoundary W' e).mpr ⟨hsubW', Or.inl hbD⟩
                · have hzW' : z ∈ D.verts \ W' :=
                    Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hz).1,
                      fun h => (Finset.mem_sdiff.mp hz).2 (Finset.erase_subset u W h)⟩
                  exact (D.mem_subBoundary W' e).mpr ⟨hsubW', Or.inr ⟨z, hzW', hzi⟩⟩
              · rcases hP with hbW' | hiu
                · exact hSubModesW' (D.subBoundary_sub_subModes W' hbW')
                · exact (D.mem_subModes W e).mpr
                    ⟨he_m, u, Finset.mem_inter.mpr ⟨huW, huD⟩, hiu⟩
            · rintro ⟨⟨he_m, hnotW'⟩, hnotP⟩
              refine ⟨he_m, fun ⟨hsubW, hnbW⟩ => ?_⟩
              obtain ⟨_, x, hx, hxi⟩ := (D.mem_subModes W e).mp hsubW
              by_cases hxu : x = u
              · exact hnotP ⟨Or.inr (hxu ▸ hxi), hnbW⟩
              · have hsubW' : e ∈ D.subModes W' :=
                  (D.mem_subModes W' e).mpr ⟨he_m, x,
                    Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hxu, (Finset.mem_inter.mp hx).1⟩,
                      (Finset.mem_inter.mp hx).2⟩, hxi⟩
                by_cases hbW' : e ∈ D.subBoundary W'
                · exact hnotP ⟨Or.inl hbW', hnbW⟩
                · exact hnotW' ⟨hsubW', hbW'⟩
          · intro a ha
            change a ∈ insert D₁.freshVert (D₁.verts \ P) at ha
            rcases Finset.mem_insert.mp ha with rfl | ha_rem
            · dsimp only [D₂]
              simp only [φ, ↓reduceIte, D₁.contractSubset_inc_fresh P,
                D.contractSubset_inc_fresh W, hSubBndP_eq]
            · have haW : a ∈ D.verts \ W := hRemP_eq ▸ ha_rem
              have hne : a ≠ D₁.freshVert :=
                fun h => D₁.freshVert_notMem (h ▸ (Finset.mem_sdiff.mp ha_rem).1)
              have haW' : a ∈ D.verts \ W' :=
                Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp haW).1,
                  fun h => (Finset.mem_sdiff.mp haW).2 (Finset.erase_subset u W h)⟩
              dsimp only [φ, D₁, D₂] at *
              simp only [hne, ↓reduceIte,
                (D.contractSubset W').contractSubset_inc_rem P ha_rem,
                D.contractSubset_inc_rem W' haW', D.contractSubset_inc_rem W haW]
        obtain ⟨rest₂, hCost₂, hMax₂, _⟩ := hIso.pullbackExec rest
        let exec₁ : NetExec D₁ := .step P hSubP (Or.inl (by omega)) rest₂
        have hMax₁ : exec₁.maxSetCard ≤ 2 := by
          simp only [exec₁, NetExec.maxSetCard, hCardP, hMax₂, Nat.max_le]
          exact ⟨le_rfl, hRest2⟩
        have hCostP : D₁.stepCost P ≤ D.stepCost W := J.modeVol_mono hSubModesP_sub
        have hCostW' : D.stepCost W' ≤ D.stepCost W := J.modeVol_mono hSubModesW'
        obtain ⟨exec₀, hCost₀, hMax₀⟩ := ih D W' hCardW' hSubW' hValidW' exec₁ hMax₁
        refine ⟨exec₀, le_trans hCost₀ ?_, hMax₀⟩
        simp only [exec₁, NetExec.cost, hCost₂, Nat.max_le]
        exact ⟨le_max_of_le_left hCostW', le_max_of_le_left hCostP, le_max_right _ _⟩

/-- Normalize any `NetExec D` into one with `maxSetCard ≤ 2` without increasing cost. -/
private theorem normalizeBinaryExec {R M : Type} [CommRing R] [DecidableEq M] {J : ModeTyping M}
    {D : HyperTensorNet R J} (E : NetExec D) :
    ∃ E' : NetExec D, E'.cost ≤ E.cost ∧ E'.maxSetCard ≤ 2 := by
  induction E with
  | done hCard hLoop =>
      exact ⟨.done hCard hLoop, le_rfl, Nat.zero_le 2⟩
  | @step D W hSub hValid rest ih =>
      obtain ⟨rest', hRestCost, hRestMax⟩ := ih
      obtain ⟨E', hECost, hEMax⟩ := splitLargeContractionStep W.card D W rfl hSub hValid rest' hRestMax
      refine ⟨E', le_trans hECost ?_, hEMax⟩
      exact max_le_max_left (D.stepCost W) hRestCost

/-- On a loopless network `D`, every execution `E` with `E.maxSetCard ≤ 2` satisfies `E.AllExactTwo`. -/
private theorem allExactTwo_of_loopless_maxSetCard_le_two {R M : Type} [CommRing R] [DecidableEq M]
    {J : ModeTyping M} {D : HyperTensorNet R J} (E : NetExec D) :
    D.IsLoopless → E.maxSetCard ≤ 2 → E.AllExactTwo := by
  induction E with
  | done _ _ => intro _ _; trivial
  | @step D W hSub hValid rest ih =>
      intro hLoop hMax
      simp only [NetExec.maxSetCard, Nat.max_le] at hMax
      rcases hValid with h2 | ⟨_, v, _, e, hle, _⟩
      · exact ⟨by omega, ih (D.isLoopless_contractSubset hLoop W) hMax.2⟩
      · exact False.elim (hLoop e hle)

/-- **Lemma 4.1 (`exists_binary_minCost_exec`):**
every nonempty hypergraph tensor network `D` admits a minimum-cost execution (`E.cost = D.netCost`)
in which every contracted set has size at most `2` (`E.maxSetCard ≤ 2`); furthermore, if `D` is
loopless, every contracted set has size **exact two** (`E.AllExactTwo`). -/
theorem HyperTensorNet.exists_binary_minCost_exec {R M : Type} [CommRing R] [DecidableEq M]
    {J : ModeTyping M} (D : HyperTensorNet R J) (hne : D.verts.Nonempty) :
    ∃ E : NetExec D,
      E.cost = D.netCost ∧ E.maxSetCard ≤ 2 ∧ (D.IsLoopless → E.AllExactTwo) := by
  obtain ⟨E₀, hCost₀⟩ := D.exists_minCost_exec hne
  obtain ⟨E', hLe, hMax⟩ := normalizeBinaryExec E₀
  have hEq : E'.cost = D.netCost :=
    le_antisymm (hCost₀ ▸ hLe) (D.netCost_le_of_exec hne E')
  exact ⟨E', hEq, hMax, fun hLoop => allExactTwo_of_loopless_maxSetCard_le_two E' hLoop hMax⟩

/-- Finite set of leaf labels of a `BTree Nat`. -/
def leafSet (t : BTree Nat) : Finset Nat :=
  t.leaves.toFinset

/-- `leafSet (.leaf v) = {v}`. -/
@[simp] theorem leafSet_leaf (v : Nat) : leafSet (.leaf v) = {v} :=
  rfl

/-- `leafSet (.node l r) = leafSet l ∪ leafSet r`. -/
@[simp] theorem leafSet_node (l r : BTree Nat) :
    leafSet (.node l r) = leafSet l ∪ leafSet r := by
  simp [leafSet, BTree.leaves]

/-- `leafSet t` is always nonempty. -/
theorem leafSet_nonempty (t : BTree Nat) : (leafSet t).Nonempty := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil t.leaves t.leaves_ne_nil
  exact ⟨x, List.mem_toFinset.mpr hx⟩

/-- A `BTree Nat` `T` is a **rooted binary execution tree** for `D` if its leaves form a
duplicate-free enumeration of `D.verts`. -/
def HyperTensorNet.IsExecTree {R M : Type} [DecidableEq M] {J : ModeTyping M}
    (D : HyperTensorNet R J) (T : BTree Nat) : Prop :=
  T.leaves.Nodup ∧ leafSet T = D.verts

/-- Contraction modes `B(D[leafSet l]) ∪ B(D[leafSet r])` at internal node `.node l r`. -/
def HyperTensorNet.treeStepModes {R M : Type} [DecidableEq M] {J : ModeTyping M}
    (D : HyperTensorNet R J) (l r : BTree Nat) : Finset M :=
  D.subBoundary (leafSet l) ∪ D.subBoundary (leafSet r)

/-- Maximum binary contraction step cost `c(T_D)` of a rooted binary execution tree `T`. -/
def HyperTensorNet.treeCost {R M : Type} [DecidableEq M] {J : ModeTyping M}
    (D : HyperTensorNet R J) : BTree Nat → Nat
  | .leaf _ => 0
  | .node l r => max (J.modeVol (D.treeStepModes l r)) (max (D.treeCost l) (D.treeCost r))

/-- In a loopless network `D`, `D.subBoundary {u} = D.inc u` for every `u ∈ D.verts`. -/
theorem HyperTensorNet.subBoundary_singleton_of_loopless {R M : Type} [DecidableEq M]
    {J : ModeTyping M} (D : HyperTensorNet R J) (hLoop : D.IsLoopless) {u : Nat}
    (hu : u ∈ D.verts) :
    D.subBoundary {u} = D.inc u := by
  ext e
  simp only [HyperTensorNet.mem_subBoundary, HyperTensorNet.mem_subModes]
  constructor
  · rintro ⟨⟨_, w, hw, hwi⟩, _⟩
    have hwu : w = u := Finset.mem_singleton.mp (Finset.mem_inter.mp hw).1
    exact hwu ▸ hwi
  · intro hei
    have he_m : e ∈ D.modes := D.inc_sub u hu hei
    refine ⟨⟨he_m, u, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self u, hu⟩, hei⟩, ?_⟩
    by_cases hb : e ∈ D.boundary
    · exact Or.inl hb
    · right
      have hu_in : u ∈ D.incVerts e := (D.mem_incVerts e u).mpr ⟨hu, hei⟩
      have hne1 : (D.incVerts e).card ≠ 1 := fun hc => hLoop e ⟨he_m, hb, hc⟩
      have hpos : 1 ≤ (D.incVerts e).card := Finset.card_pos.mpr ⟨u, hu_in⟩
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (D.incVerts e).card)
      by_cases hxu : x = u
      · subst hxu
        exact ⟨y, Finset.mem_sdiff.mpr ⟨(D.mem_incVerts e y).mp hy |>.1,
          Finset.notMem_singleton.mpr (Ne.symm hxy)⟩, (D.mem_incVerts e y).mp hy |>.2⟩
      · exact ⟨x, Finset.mem_sdiff.mpr ⟨(D.mem_incVerts e x).mp hx |>.1,
          Finset.notMem_singleton.mpr hxu⟩, (D.mem_incVerts e x).mp hx |>.2⟩

/-- Replace a single target leaf `w` in `T` by subtree `sub`. -/
private def expandLeaf (w : Nat) (sub : BTree Nat) : BTree Nat → BTree Nat
  | .leaf a => if a = w then sub else .leaf a
  | .node l r => .node (expandLeaf w sub l) (expandLeaf w sub r)

/-- Boundary invariance when expanding contracted pair `{u, v}` (`w = D.freshVert`) in `T'`:
for any subset `S' ⊆ (D.contractSubset {u, v}).verts`, pulling back `w ↦ {u, v}` yields the
identical `subBoundary` in `D`. -/
private theorem subBoundary_pullback_pair {R M : Type} [CommRing R] [DecidableEq M]
    {J : ModeTyping M} (D : HyperTensorNet R J) {u v : Nat}
    (hu : u ∈ D.verts) (hv : v ∈ D.verts) {S' : Finset Nat}
    (hS' : S' ⊆ (D.contractSubset {u, v}).verts) :
    let S : Finset Nat :=
      if D.freshVert ∈ S' then (S'.erase D.freshVert) ∪ {u, v} else S'
    (D.contractSubset {u, v}).subBoundary S' = D.subBoundary S := by
  intro S
  let D' := D.contractSubset {u, v}
  have hw_not_rem : D.freshVert ∉ D.verts \ {u, v} :=
    fun h => D.freshVert_notMem (Finset.mem_sdiff.mp h).1
  have hS_sub : S ⊆ D.verts := by
    intro x hx
    dsimp only [S] at hx
    by_cases hw : D.freshVert ∈ S'
    · simp only [hw, ↓reduceIte, Finset.mem_union, Finset.mem_erase, Finset.mem_insert,
        Finset.mem_singleton] at hx
      rcases hx with ⟨hne, hx'⟩ | rfl | rfl
      · have hxV := hS' hx'
        rcases Finset.mem_insert.mp hxV with hxf | hx_rem
        · exact absurd hxf hne
        · exact (Finset.mem_sdiff.mp hx_rem).1
      · exact hu
      · exact hv
    · simp only [hw, ↓reduceIte] at hx
      rcases Finset.mem_insert.mp (hS' hx) with rfl | hx_rem
      · exact absurd hx hw
      · exact (Finset.mem_sdiff.mp hx_rem).1
  ext e
  by_cases hw : D.freshVert ∈ S'
  · have hS_eq : S = (S'.erase D.freshVert) ∪ {u, v} := by simp [S, hw]
    have hRemEq : (D.contractSubset {u, v}).verts \ S' = D.verts \ S := by
      ext z
      change z ∈ insert D.freshVert (D.verts \ {u, v}) \ S' ↔ z ∈ D.verts \ S
      rw [hS_eq]
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union, Finset.mem_erase,
        Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | ⟨hzD, hnzUV⟩, hnzS'⟩
        · exact absurd hw hnzS'
        · exact ⟨hzD, fun h => h.elim (fun h1 => hnzS' h1.2) hnzUV⟩
      · rintro ⟨hzD, hnot⟩
        have hzf : z ≠ D.freshVert := fun h => D.freshVert_notMem (h ▸ hzD)
        exact ⟨Or.inr ⟨hzD, fun huv => hnot (Or.inr huv)⟩,
          fun hzS' => hnot (Or.inl ⟨hzf, hzS'⟩)⟩
    simp only [HyperTensorNet.mem_subBoundary, hRemEq]
    constructor
    · rintro ⟨heSub', hb | ⟨z, hz, hzi⟩⟩
      · obtain ⟨he_m', x, hx, hxi⟩ := ((D.contractSubset {u, v}).mem_subModes S' e).mp heSub'
        have he_m : e ∈ D.modes := (Finset.mem_sdiff.mp he_m').1
        have heSub : e ∈ D.subModes S := by
          by_cases hxf : x = D.freshVert
          · subst hxf
            rw [D.contractSubset_inc_fresh {u, v}] at hxi
            obtain ⟨_, y, hy, hyi⟩ := (D.mem_subModes {u, v} e).mp
              (D.subBoundary_sub_subModes {u, v} hxi)
            have hyS : y ∈ S := by
              rw [hS_eq]; exact Finset.mem_union_right _ (Finset.mem_inter.mp hy).1
            exact (D.mem_subModes S e).mpr
              ⟨he_m, y, Finset.mem_inter.mpr ⟨hyS, (Finset.mem_inter.mp hy).2⟩, hyi⟩
          · have hx_rem : x ∈ D.verts \ {u, v} := by
              rcases Finset.mem_insert.mp (hS' (Finset.mem_inter.mp hx).1) with rfl | hrem
              · exact absurd rfl hxf
              · exact hrem
            rw [D.contractSubset_inc_rem {u, v} hx_rem] at hxi
            have hxS : x ∈ S := by
              rw [hS_eq]
              exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hxf, (Finset.mem_inter.mp hx).1⟩)
            exact (D.mem_subModes S e).mpr
              ⟨he_m, x, Finset.mem_inter.mpr ⟨hxS, (Finset.mem_sdiff.mp hx_rem).1⟩, hxi⟩
        exact ⟨heSub, Or.inl hb⟩
      · obtain ⟨he_m', x, hx, hxi⟩ := ((D.contractSubset {u, v}).mem_subModes S' e).mp heSub'
        have he_m : e ∈ D.modes := (Finset.mem_sdiff.mp he_m').1
        have hz_rem : z ∈ D.verts \ {u, v} := by
          refine Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hz).1, fun huv => ?_⟩
          apply (Finset.mem_sdiff.mp hz).2
          rw [hS_eq]; exact Finset.mem_union_right _ huv
        rw [D.contractSubset_inc_rem {u, v} hz_rem] at hzi
        have heSub : e ∈ D.subModes S := by
          by_cases hxf : x = D.freshVert
          · subst hxf
            rw [D.contractSubset_inc_fresh {u, v}] at hxi
            obtain ⟨_, y, hy, hyi⟩ := (D.mem_subModes {u, v} e).mp
              (D.subBoundary_sub_subModes {u, v} hxi)
            have hyS : y ∈ S := by
              rw [hS_eq]; exact Finset.mem_union_right _ (Finset.mem_inter.mp hy).1
            exact (D.mem_subModes S e).mpr
              ⟨he_m, y, Finset.mem_inter.mpr ⟨hyS, (Finset.mem_inter.mp hy).2⟩, hyi⟩
          · have hx_rem : x ∈ D.verts \ {u, v} := by
              rcases Finset.mem_insert.mp (hS' (Finset.mem_inter.mp hx).1) with rfl | hrem
              · exact absurd rfl hxf
              · exact hrem
            rw [D.contractSubset_inc_rem {u, v} hx_rem] at hxi
            have hxS : x ∈ S := by
              rw [hS_eq]
              exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hxf, (Finset.mem_inter.mp hx).1⟩)
            exact (D.mem_subModes S e).mpr
              ⟨he_m, x, Finset.mem_inter.mpr ⟨hxS, (Finset.mem_sdiff.mp hx_rem).1⟩, hxi⟩
        exact ⟨heSub, Or.inr ⟨z, hz, hzi⟩⟩
    · rintro ⟨heSub, hout⟩
      obtain ⟨he_m, y, hy, hyi⟩ := (D.mem_subModes S e).mp heSub
      have houtUV : e ∈ D.boundary ∨ ∃ z ∈ D.verts \ {u, v}, e ∈ D.inc z := by
        rcases hout with hb | ⟨z, hz, hzi⟩
        · exact Or.inl hb
        · refine Or.inr ⟨z, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hz).1, fun huv => ?_⟩, hzi⟩
          apply (Finset.mem_sdiff.mp hz).2
          rw [hS_eq]; exact Finset.mem_union_right _ huv
      have he_m' : e ∈ (D.contractSubset {u, v}).modes := by
        refine Finset.mem_sdiff.mpr ⟨he_m, fun hbad => ?_⟩
        exact (Finset.mem_sdiff.mp hbad).2
          ((D.mem_subBoundary {u, v} e).mpr ⟨(Finset.mem_sdiff.mp hbad).1, houtUV⟩)
      have heSub' : e ∈ (D.contractSubset {u, v}).subModes S' := by
        by_cases hyUV : y ∈ ({u, v} : Finset Nat)
        · have hbUV : e ∈ D.subBoundary {u, v} :=
            (D.mem_subBoundary {u, v} e).mpr
              ⟨(D.mem_subModes {u, v} e).mpr
                ⟨he_m, y, Finset.mem_inter.mpr ⟨hyUV, (Finset.mem_inter.mp hy).2⟩, hyi⟩, houtUV⟩
          refine ((D.contractSubset {u, v}).mem_subModes S' e).mpr
            ⟨he_m', D.freshVert, Finset.mem_inter.mpr ⟨hw, hS' hw⟩, ?_⟩
          rw [D.contractSubset_inc_fresh {u, v}]; exact hbUV
        · have hyS_er : y ∈ S'.erase D.freshVert := by
            have hyS := (Finset.mem_inter.mp hy).1
            rw [hS_eq] at hyS
            rcases Finset.mem_union.mp hyS with h1 | h2
            · exact h1
            · exact absurd h2 hyUV
          have hyS' : y ∈ S' := Finset.erase_subset _ _ hyS_er
          have hy_rem : y ∈ D.verts \ {u, v} :=
            Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hy).2, hyUV⟩
          refine ((D.contractSubset {u, v}).mem_subModes S' e).mpr
            ⟨he_m', y, Finset.mem_inter.mpr ⟨hyS', hS' hyS'⟩, ?_⟩
          rw [D.contractSubset_inc_rem {u, v} hy_rem]; exact hyi
      rcases hout with hb | ⟨z, hz, hzi⟩
      · exact ⟨heSub', Or.inl hb⟩
      · have hz_rem : z ∈ D.verts \ {u, v} := by
          refine Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hz).1, fun huv => ?_⟩
          apply (Finset.mem_sdiff.mp hz).2
          rw [hS_eq]; exact Finset.mem_union_right _ huv
        refine ⟨heSub', Or.inr ⟨z, hz, ?_⟩⟩
        rw [D.contractSubset_inc_rem {u, v} hz_rem]; exact hzi
  · have hS_eq : S = S' := by simp [S, hw]
    rw [hS_eq]
    have hS'_rem : S' ⊆ D.verts \ {u, v} := by
      intro x hx
      rcases Finset.mem_insert.mp (hS' hx) with rfl | hrem
      · exact absurd hx hw
      · exact hrem
    simp only [HyperTensorNet.mem_subBoundary]
    constructor
    · rintro ⟨heSub', hb | ⟨z, hz, hzi⟩⟩
      · obtain ⟨he_m', x, hx, hxi⟩ := ((D.contractSubset {u, v}).mem_subModes S' e).mp heSub'
        have hx_rem : x ∈ D.verts \ {u, v} := hS'_rem (Finset.mem_inter.mp hx).1
        rw [D.contractSubset_inc_rem {u, v} hx_rem] at hxi
        refine ⟨(D.mem_subModes S' e).mpr ⟨(Finset.mem_sdiff.mp he_m').1, x,
          Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, (Finset.mem_sdiff.mp hx_rem).1⟩, hxi⟩,
          Or.inl hb⟩
      · obtain ⟨he_m', x, hx, hxi⟩ := ((D.contractSubset {u, v}).mem_subModes S' e).mp heSub'
        have hx_rem : x ∈ D.verts \ {u, v} := hS'_rem (Finset.mem_inter.mp hx).1
        rw [D.contractSubset_inc_rem {u, v} hx_rem] at hxi
        have heSub : e ∈ D.subModes S' :=
          (D.mem_subModes S' e).mpr ⟨(Finset.mem_sdiff.mp he_m').1, x,
            Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, (Finset.mem_sdiff.mp hx_rem).1⟩, hxi⟩
        obtain ⟨hzV', hnzS'⟩ := Finset.mem_sdiff.mp hz
        rcases Finset.mem_insert.mp hzV' with rfl | hz_rem
        · rw [D.contractSubset_inc_fresh {u, v}] at hzi
          obtain ⟨_, y, hy, hyi⟩ := (D.mem_subModes {u, v} e).mp
            (D.subBoundary_sub_subModes {u, v} hzi)
          have hnyS' : y ∉ S' := fun hyS' =>
            (Finset.mem_sdiff.mp (hS'_rem hyS')).2 (Finset.mem_inter.mp hy).1
          exact ⟨heSub, Or.inr ⟨y, Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hy).2, hnyS'⟩, hyi⟩⟩
        · rw [D.contractSubset_inc_rem {u, v} hz_rem] at hzi
          exact ⟨heSub, Or.inr ⟨z, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hz_rem).1, hnzS'⟩, hzi⟩⟩
    · rintro ⟨heSub, hout⟩
      obtain ⟨he_m, x, hx, hxi⟩ := (D.mem_subModes S' e).mp heSub
      have hxS' : x ∈ S' := (Finset.mem_inter.mp hx).1
      have hx_rem : x ∈ D.verts \ {u, v} := hS'_rem hxS'
      have he_m' : e ∈ (D.contractSubset {u, v}).modes := by
        refine Finset.mem_sdiff.mpr ⟨he_m, fun hbad => ?_⟩
        exact (Finset.mem_sdiff.mp hbad).2
          ((D.mem_subBoundary {u, v} e).mpr ⟨(Finset.mem_sdiff.mp hbad).1, Or.inr ⟨x, hx_rem, hxi⟩⟩)
      have heSub' : e ∈ (D.contractSubset {u, v}).subModes S' := by
        refine ((D.contractSubset {u, v}).mem_subModes S' e).mpr
          ⟨he_m', x, Finset.mem_inter.mpr ⟨hxS', Finset.mem_insert_of_mem hx_rem⟩, ?_⟩
        rw [D.contractSubset_inc_rem {u, v} hx_rem]; exact hxi
      rcases hout with hb | ⟨z, hz, hzi⟩
      · exact ⟨heSub', Or.inl hb⟩
      · by_cases hzUV : z ∈ ({u, v} : Finset Nat)
        · have hbUV : e ∈ D.subBoundary {u, v} :=
            (D.mem_subBoundary {u, v} e).mpr
              ⟨(D.mem_subModes {u, v} e).mpr
                ⟨he_m, z, Finset.mem_inter.mpr ⟨hzUV, (Finset.mem_sdiff.mp hz).1⟩, hzi⟩,
                Or.inr ⟨x, hx_rem, hxi⟩⟩
          refine ⟨heSub', Or.inr ⟨D.freshVert,
            Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _, hw⟩, ?_⟩⟩
          rw [D.contractSubset_inc_fresh {u, v}]; exact hbUV
        · have hz_rem : z ∈ D.verts \ {u, v} :=
            Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hz).1, hzUV⟩
          refine ⟨heSub', Or.inr ⟨z,
            Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem hz_rem, (Finset.mem_sdiff.mp hz).2⟩, ?_⟩⟩
          rw [D.contractSubset_inc_rem {u, v} hz_rem]; exact hzi

/-- Membership in `(expandLeaf w sub t).leaves`. -/
private theorem mem_expandLeaf_leaves_iff (w : Nat) (sub t : BTree Nat) (z : Nat) :
    z ∈ (expandLeaf w sub t).leaves ↔
      (z ∈ t.leaves ∧ z ≠ w) ∨ (w ∈ t.leaves ∧ z ∈ sub.leaves) := by
  induction t with
  | leaf a =>
      dsimp only [expandLeaf]
      by_cases haw : a = w
      · subst haw
        simp only [↓reduceIte, BTree.leaves, List.mem_singleton]
        exact ⟨fun h => Or.inr ⟨trivial, h⟩, fun h => h.elim (fun h1 => absurd h1.1 h1.2) And.right⟩
      · simp only [haw, ↓reduceIte, BTree.leaves, List.mem_singleton]
        exact ⟨fun h => Or.inl ⟨h, h ▸ haw⟩,
          fun h => h.elim And.left (fun h1 => absurd h1.1.symm haw)⟩
  | node l r ihl ihr =>
      dsimp only [expandLeaf, BTree.leaves]
      simp only [List.mem_append, ihl, ihr]
      constructor
      · rintro ((⟨h1, hne⟩ | ⟨hw1, hs⟩) | (⟨h2, hne⟩ | ⟨hw2, hs⟩))
        · exact Or.inl ⟨Or.inl h1, hne⟩
        · exact Or.inr ⟨Or.inl hw1, hs⟩
        · exact Or.inl ⟨Or.inr h2, hne⟩
        · exact Or.inr ⟨Or.inr hw2, hs⟩
      · rintro (⟨h1 | h2, hne⟩ | ⟨hw1 | hw2, hs⟩)
        · exact Or.inl (Or.inl ⟨h1, hne⟩)
        · exact Or.inr (Or.inl ⟨h2, hne⟩)
        · exact Or.inl (Or.inr ⟨hw1, hs⟩)
        · exact Or.inr (Or.inr ⟨hw2, hs⟩)

private theorem leafSet_expandLeaf_pair {w u v : Nat} (huv : u ≠ v) (t : BTree Nat)
    (hDisj : ∀ x ∈ leafSet t, x ≠ w → x ∉ ({u, v} : Finset Nat)) :
    (expandLeaf w (.node (.leaf u) (.leaf v)) t).leaves.Nodup ↔ t.leaves.Nodup := by
  induction t with
  | leaf a =>
      dsimp only [expandLeaf]
      by_cases haw : a = w
      · simp [haw, BTree.leaves, huv]
      · simp [haw, BTree.leaves]
  | node l r ihl ihr =>
      dsimp only [expandLeaf, BTree.leaves]
      have hDisjL : ∀ x ∈ leafSet l, x ≠ w → x ∉ ({u, v} : Finset Nat) :=
        fun x hx => hDisj x (leafSet_node l r ▸ Finset.mem_union_left _ hx)
      have hDisjR : ∀ x ∈ leafSet r, x ≠ w → x ∉ ({u, v} : Finset Nat) :=
        fun x hx => hDisj x (leafSet_node l r ▸ Finset.mem_union_right _ hx)
      rw [List.nodup_append, List.nodup_append, ihl hDisjL, ihr hDisjR]
      refine and_congr_right fun _ => and_congr_right fun _ => ?_
      constructor
      · intro hCross x hxL y hxR heq
        subst heq
        by_cases hxw : x = w
        · subst hxw
          exact hCross u ((mem_expandLeaf_leaves_iff _ _ l u).mpr (Or.inr ⟨hxL, by simp [BTree.leaves]⟩))
            u ((mem_expandLeaf_leaves_iff _ _ r u).mpr (Or.inr ⟨hxR, by simp [BTree.leaves]⟩)) rfl
        · exact hCross x ((mem_expandLeaf_leaves_iff _ _ l x).mpr (Or.inl ⟨hxL, hxw⟩))
            x ((mem_expandLeaf_leaves_iff _ _ r x).mpr (Or.inl ⟨hxR, hxw⟩)) rfl
      · intro hCross x hxL y hxR heq
        subst heq
        rw [mem_expandLeaf_leaves_iff] at hxL hxR
        simp only [BTree.leaves, List.mem_append, List.mem_singleton] at hxL hxR
        rcases hxL with ⟨hx1, hne1⟩ | ⟨hwL, hxu1⟩ <;>
          rcases hxR with ⟨hx2, hne2⟩ | ⟨hwR, hxu2⟩
        · exact hCross x hx1 x hx2 rfl
        · have hx_not := hDisjL x (List.mem_toFinset.mpr hx1) hne1
          rcases hxu2 with rfl | rfl <;> simp at hx_not
        · have hx_not := hDisjR x (List.mem_toFinset.mpr hx2) hne2
          rcases hxu1 with rfl | rfl <;> simp at hx_not
        · exact hCross w hwL w hwR rfl

/-- Exact `leafSet` formula for `expandLeaf w (.node (.leaf u) (.leaf v)) t`. -/
private theorem leafSet_expandLeaf_eq {w u v : Nat} (t : BTree Nat) :
    leafSet (expandLeaf w (.node (.leaf u) (.leaf v)) t) =
      if w ∈ leafSet t then (leafSet t).erase w ∪ {u, v} else leafSet t := by
  ext z
  simp only [leafSet, List.mem_toFinset, mem_expandLeaf_leaves_iff, BTree.leaves,
    List.mem_append, List.mem_singleton]
  by_cases hw : w ∈ t.leaves
  · simp only [hw, ↓reduceIte, Finset.mem_union, Finset.mem_erase, List.mem_toFinset,
      Finset.mem_insert, Finset.mem_singleton, true_and]
    exact ⟨fun h => h.elim (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩) Or.inr,
      fun h => h.elim (fun ⟨h2, h1⟩ => Or.inl ⟨h1, h2⟩) Or.inr⟩
  · simp only [hw, ↓reduceIte, List.mem_toFinset, false_and, or_false]
    exact ⟨And.left, fun hz => ⟨hz, fun hzw => hw (hzw ▸ hz)⟩⟩

/-- **Cherry Expansion Cost Identity (`treeCost_expandLeaf`):**
for a loopless network `D` and distinct `u, v ∈ D.verts`, if `T'` has duplicate-free leaves
contained in `(D.contractSubset {u, v}).verts`, then expanding `D.freshVert ↦ .node (.leaf u) (.leaf v)`
has `D.treeCost` equal to `(D.contractSubset {u, v}).treeCost T'` when `D.freshVert ∉ leafSet T'`,
and `max (D.stepCost {u, v}) ((D.contractSubset {u, v}).treeCost T')` when `D.freshVert ∈ leafSet T'`. -/
private theorem treeCost_expandLeaf {R M : Type} [CommRing R] [DecidableEq M]
    {J : ModeTyping M} (D : HyperTensorNet R J) (hLoop : D.IsLoopless)
    {u v : Nat} (hu : u ∈ D.verts) (hv : v ∈ D.verts) :
    ∀ (t : BTree Nat),
      t.leaves.Nodup →
      leafSet t ⊆ (D.contractSubset {u, v}).verts →
      D.treeCost (expandLeaf D.freshVert (.node (.leaf u) (.leaf v)) t) =
        if D.freshVert ∈ leafSet t then
          max (D.stepCost {u, v}) ((D.contractSubset {u, v}).treeCost t)
        else
          (D.contractSubset {u, v}).treeCost t := by
  have hStepUV : J.modeVol (D.treeStepModes (.leaf u) (.leaf v)) = D.stepCost {u, v} := by
    unfold HyperTensorNet.treeStepModes HyperTensorNet.stepCost
    rw [leafSet_leaf, leafSet_leaf,
      D.subBoundary_singleton_of_loopless hLoop hu,
      D.subBoundary_singleton_of_loopless hLoop hv]
    congr 1
    ext e
    simp only [Finset.mem_union, HyperTensorNet.mem_subModes, Finset.mem_inter,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (hiu | hiv)
      · exact ⟨D.inc_sub u hu hiu, u, ⟨Or.inl rfl, hu⟩, hiu⟩
      · exact ⟨D.inc_sub v hv hiv, v, ⟨Or.inr rfl, hv⟩, hiv⟩
    · rintro ⟨_, w, ⟨rfl | rfl, _⟩, hi⟩
      · exact Or.inl hi
      · exact Or.inr hi
  intro t hnd hSub
  induction t with
  | leaf a =>
      dsimp only [expandLeaf]
      by_cases haw : a = D.freshVert
      · subst haw
        simp [HyperTensorNet.treeCost, hStepUV]
      · have hwa : D.freshVert ≠ a := Ne.symm haw
        simp [haw, hwa, HyperTensorNet.treeCost]
  | node l r ihl ihr =>
      rw [BTree.leaves, List.nodup_append] at hnd
      have hSubL : leafSet l ⊆ (D.contractSubset {u, v}).verts :=
        Finset.subset_union_left.trans (leafSet_node l r ▸ hSub)
      have hSubR : leafSet r ⊆ (D.contractSubset {u, v}).verts :=
        Finset.subset_union_right.trans (leafSet_node l r ▸ hSub)
      have hStepEq :
          D.treeStepModes (expandLeaf D.freshVert (.node (.leaf u) (.leaf v)) l)
              (expandLeaf D.freshVert (.node (.leaf u) (.leaf v)) r) =
            (D.contractSubset {u, v}).treeStepModes l r := by
        unfold HyperTensorNet.treeStepModes
        rw [leafSet_expandLeaf_eq, leafSet_expandLeaf_eq,
          ← subBoundary_pullback_pair D hu hv hSubL,
          ← subBoundary_pullback_pair D hu hv hSubR]
      dsimp only [expandLeaf, HyperTensorNet.treeCost]
      rw [hStepEq, ihl hnd.1 hSubL, ihr hnd.2.1 hSubR, leafSet_node]
      by_cases hwL : D.freshVert ∈ leafSet l <;> by_cases hwR : D.freshVert ∈ leafSet r
      · exact False.elim (hnd.2.2 D.freshVert (List.mem_toFinset.mp hwL)
          D.freshVert (List.mem_toFinset.mp hwR) rfl)
      · simp only [Finset.mem_union, hwL, hwR, or_false, ↓reduceIte]
        omega
      · simp only [Finset.mem_union, hwL, hwR, false_or, ↓reduceIte]
        omega
      · simp only [Finset.mem_union, hwL, hwR, or_self, ↓reduceIte]

/-- Locate and contract one cherry `.node (.leaf u) (.leaf v) ↦ .leaf w` inside a `.node` tree. -/
private def contractOneCherry (w : Nat) : BTree Nat → Option (Nat × Nat × BTree Nat)
  | .leaf _ => none
  | .node (.leaf u) (.leaf v) => some (u, v, .leaf w)
  | .node l r =>
      match contractOneCherry w l with
      | some (u, v, l') => some (u, v, .node l' r)
      | none =>
          match contractOneCherry w r with
          | some (u, v, r') => some (u, v, .node l r')
          | none => none

/-- `contractOneCherry w` always succeeds on a duplicate-free `.node` tree, contracts a distinct
cherry `{u, v}` into `.leaf w`, decreases `BTree.size`, and is inverted by `expandLeaf`. -/
private theorem contractOneCherry_spec (w : Nat) :
    ∀ (T : BTree Nat),
      T.leaves.Nodup →
      (∀ a, T ≠ .leaf a) →
      w ∉ leafSet T →
      ∃ u v T',
        contractOneCherry w T = some (u, v, T') ∧
        T'.size < T.size ∧
        u ≠ v ∧ u ∈ leafSet T ∧ v ∈ leafSet T ∧
        T'.leaves.Nodup ∧
        leafSet T' = insert w (leafSet T \ {u, v}) ∧
        expandLeaf w (.node (.leaf u) (.leaf v)) T' = T := by
  intro T
  induction T with
  | leaf a => intro _ h; exact False.elim (h a rfl)
  | node l r ihl ihr =>
      intro hnd _ hwNot
      rw [leafSet_node, Finset.mem_union, not_or] at hwNot
      rw [BTree.leaves, List.nodup_append] at hnd
      cases hl : l with
      | leaf u =>
          subst hl
          cases hr : r with
          | leaf v =>
              subst hr
              have huv : u ≠ v := fun h => hnd.2.2 u (by simp [BTree.leaves]) v
                (by simp [BTree.leaves, h]) h
              refine ⟨u, v, .leaf w, rfl, by simp [BTree.size], huv,
                by simp, by simp, List.nodup_singleton w, ?_, by simp [expandLeaf]⟩
              ext z
              simp only [leafSet_node, leafSet_leaf, Finset.mem_singleton, Finset.mem_insert,
                Finset.mem_sdiff, Finset.mem_union]
              constructor
              · rintro rfl; exact Or.inl rfl
              · rintro (rfl | ⟨h1, h2⟩)
                · rfl
                · exact False.elim (h2 h1)
          | node r₁ r₂ =>
              subst hr
              obtain ⟨u', v', r', hEq, hSz, huv', hu', hv', hndR', hLeafR', hExp⟩ :=
                ihr hnd.2.1 (fun a h => by cases h) hwNot.2
              have hCall : contractOneCherry w (.node (.leaf u) (.node r₁ r₂)) =
                  some (u', v', .node (.leaf u) r') := by
                simp [contractOneCherry, hEq]
              have hu_ne_w : u ≠ w := fun h => hwNot.1 (by simp [h])
              have hu_not_R : u ∉ leafSet (.node r₁ r₂) := fun h =>
                hnd.2.2 u (by simp [BTree.leaves]) u (List.mem_toFinset.mp h) rfl
              have hnd' : (BTree.node (.leaf u) r').leaves.Nodup := by
                rw [BTree.leaves, List.nodup_append]
                refine ⟨List.nodup_singleton u, hndR', fun x hx1 y hx2 heq => ?_⟩
                subst heq
                rcases List.mem_singleton.mp hx1 with rfl
                have huR' : x ∈ leafSet r' := List.mem_toFinset.mpr hx2
                rw [hLeafR'] at huR'
                rcases Finset.mem_insert.mp huR' with h1 | h2
                · exact hu_ne_w h1
                · exact hu_not_R (Finset.mem_sdiff.mp h2).1
              have hLeaf' : leafSet (.node (.leaf u) r') =
                  insert w (leafSet (.node (.leaf u) (.node r₁ r₂)) \ {u', v'}) := by
                rw [leafSet_node, leafSet_node, leafSet_leaf, hLeafR']
                ext z
                simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert,
                  Finset.mem_sdiff]
                constructor
                · rintro (rfl | rfl | ⟨hzR, hnzUV⟩)
                  · refine Or.inr ⟨Or.inl rfl, fun h => ?_⟩
                    rcases h with rfl | rfl
                    · exact hu_not_R hu'
                    · exact hu_not_R hv'
                  · exact Or.inl rfl
                  · exact Or.inr ⟨Or.inr hzR, hnzUV⟩
                · rintro (rfl | ⟨rfl | hzR, hnzUV⟩)
                  · exact Or.inr (Or.inl rfl)
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inr ⟨hzR, hnzUV⟩)
              refine ⟨u', v', .node (.leaf u) r', hCall,
                by simp only [BTree.size] at hSz ⊢; omega, huv',
                (leafSet_node _ _).symm ▸ Finset.mem_union_right _ hu',
                (leafSet_node _ _).symm ▸ Finset.mem_union_right _ hv',
                hnd', hLeaf', by simp [expandLeaf, hu_ne_w, hExp]⟩
      | node l₁ l₂ =>
          subst hl
          obtain ⟨u', v', l', hEq, hSz, huv', hu', hv', hndL', hLeafL', hExp⟩ :=
            ihl hnd.1 (fun a h => by cases h) hwNot.1
          have hCall : contractOneCherry w (.node (.node l₁ l₂) r) =
              some (u', v', .node l' r) := by
            simp [contractOneCherry, hEq]
          have hDisjLR : ∀ z ∈ leafSet (.node l₁ l₂), z ∉ leafSet r := fun z hzL hzR =>
            hnd.2.2 z (List.mem_toFinset.mp hzL) z (List.mem_toFinset.mp hzR) rfl
          have hnd' : (BTree.node l' r).leaves.Nodup := by
            rw [BTree.leaves, List.nodup_append]
            refine ⟨hndL', hnd.2.1, fun x hx1 y hx2 heq => ?_⟩
            subst heq
            have hxL' : x ∈ leafSet l' := List.mem_toFinset.mpr hx1
            have hxR : x ∈ leafSet r := List.mem_toFinset.mpr hx2
            rw [hLeafL'] at hxL'
            rcases Finset.mem_insert.mp hxL' with rfl | hrem
            · exact hwNot.2 hxR
            · exact hDisjLR x (Finset.mem_sdiff.mp hrem).1 hxR
          have hLeaf' : leafSet (.node l' r) =
              insert w (leafSet (.node (.node l₁ l₂) r) \ {u', v'}) := by
            rw [leafSet_node, leafSet_node, hLeafL']
            ext z
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
            constructor
            · rintro ((rfl | ⟨hzL, hnzUV⟩) | hzR)
              · exact Or.inl rfl
              · exact Or.inr ⟨Or.inl hzL, hnzUV⟩
              · refine Or.inr ⟨Or.inr hzR, fun h => ?_⟩
                rcases h with rfl | rfl
                · exact hDisjLR z hu' hzR
                · exact hDisjLR z hv' hzR
            · rintro (rfl | ⟨hzL | hzR, hnzUV⟩)
              · exact Or.inl (Or.inl rfl)
              · exact Or.inl (Or.inr ⟨hzL, hnzUV⟩)
              · exact Or.inr hzR
          have hExpR : expandLeaf w (.node (.leaf u') (.leaf v')) r = r := by
            have hNoW : ∀ (s : BTree Nat), w ∉ leafSet s →
                expandLeaf w (.node (.leaf u') (.leaf v')) s = s := by
              intro s
              induction s with
              | leaf a =>
                  intro hna
                  have haw : a ≠ w := fun h => hna (by simp [h])
                  simp [expandLeaf, haw]
              | node s₁ s₂ ih₁ ih₂ =>
                  intro hns
                  rw [leafSet_node, Finset.mem_union, not_or] at hns
                  simp [expandLeaf, ih₁ hns.1, ih₂ hns.2]
            exact hNoW r hwNot.2
          refine ⟨u', v', .node l' r, hCall,
            by simp only [BTree.size] at hSz ⊢; omega, huv',
            (leafSet_node _ _).symm ▸ Finset.mem_union_left _ hu',
            (leafSet_node _ _).symm ▸ Finset.mem_union_left _ hv',
            hnd', hLeaf', by simp [expandLeaf, hExp, hExpR]⟩

/-- Every exact-size-2 execution `E : NetExec D` of a loopless network constructs a binary
execution tree `T` (`D.IsExecTree T`) of identical cost `D.treeCost T = E.cost`. -/
theorem HyperTensorNet.exists_execTree_of_exactTwo {R M : Type} [CommRing R] [DecidableEq M]
    {J : ModeTyping M} {D : HyperTensorNet R J} (E : NetExec D) :
    D.IsLoopless → E.AllExactTwo →
      ∃ T : BTree Nat, D.IsExecTree T ∧ D.treeCost T = E.cost := by
  induction E with
  | @done D hCard hLoop =>
      intro _ _
      obtain ⟨v, hvEq⟩ := Finset.card_eq_one.mp hCard
      refine ⟨.leaf v, ⟨List.nodup_singleton v, ?_⟩, rfl⟩
      rw [leafSet_leaf, hvEq]
  | @step D W hSub _ rest ih =>
      intro hLoop ⟨hCard2, hRest2⟩
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hCard2
      have hu : u ∈ D.verts := hSub (Finset.mem_insert_self u {v})
      have hv : v ∈ D.verts := hSub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
      obtain ⟨T', ⟨hnd', hLeaf'⟩, hCost'⟩ :=
        ih (D.isLoopless_contractSubset hLoop {u, v}) hRest2
      let T := expandLeaf D.freshVert (.node (.leaf u) (.leaf v)) T'
      have hw_in : D.freshVert ∈ leafSet T' := by
        rw [hLeaf']; exact Finset.mem_insert_self _ _
      have hDisj : ∀ x ∈ leafSet T', x ≠ D.freshVert → x ∉ ({u, v} : Finset Nat) := by
        intro x hx hne
        rw [hLeaf'] at hx
        rcases Finset.mem_insert.mp hx with rfl | hrem
        · exact absurd rfl hne
        · exact (Finset.mem_sdiff.mp hrem).2
      have hndT : T.leaves.Nodup := (leafSet_expandLeaf_pair huv T' hDisj).mpr hnd'
      have hLeafT : leafSet T = D.verts := by
        dsimp only [T]
        rw [leafSet_expandLeaf_eq]
        simp only [hw_in, ↓reduceIte]
        rw [hLeaf']
        have hw_not : D.freshVert ∉ D.verts \ {u, v} :=
          fun h => D.freshVert_notMem (Finset.mem_sdiff.mp h).1
        change (insert D.freshVert (D.verts \ {u, v})).erase D.freshVert ∪ {u, v} = D.verts
        rw [Finset.erase_insert hw_not, Finset.sdiff_union_of_subset hSub]
      have hCostT : D.treeCost T = max (D.stepCost {u, v}) rest.cost := by
        dsimp only [T]
        rw [treeCost_expandLeaf D hLoop hu hv T' hnd' (hLeaf' ▸ Finset.Subset.refl _)]
        simp only [hw_in, ↓reduceIte, hCost']
      exact ⟨T, ⟨hndT, hLeafT⟩, hCostT⟩

/-- Every binary execution tree `T` (`D.IsExecTree T`) of a loopless network `D` induces a valid
exact-size-2 execution `E : NetExec D` of identical cost `E.cost = D.treeCost T`. -/
theorem HyperTensorNet.exists_exactTwo_of_execTree {R M : Type} [CommRing R] [DecidableEq M]
    {J : ModeTyping M} :
    ∀ (sz : Nat) (D : HyperTensorNet R J) (T : BTree Nat),
      T.size ≤ sz → D.IsLoopless → D.IsExecTree T →
      ∃ E : NetExec D, E.AllExactTwo ∧ E.cost = D.treeCost T := by
  intro sz
  induction sz with
  | zero =>
      intro D T hSz _ _
      cases T <;> simp [BTree.size] at hSz
  | succ sz ih =>
      intro D T hSz hLoop ⟨hnd, hLeaf⟩
      cases hT : T with
      | leaf v =>
          subst hT
          have hCard : D.verts.card = 1 := by
            rw [← hLeaf, leafSet_leaf, Finset.card_singleton]
          exact ⟨.done hCard hLoop, trivial, rfl⟩
      | node l r =>
          subst hT
          have hwNot : D.freshVert ∉ leafSet (.node l r) := by
            rw [hLeaf]; exact D.freshVert_notMem
          obtain ⟨u, v, T', _, hLt, huv, huL, hvL, hnd', hLeaf', hExp⟩ :=
            contractOneCherry_spec D.freshVert (.node l r) hnd (fun a h => by cases h) hwNot
          have hu : u ∈ D.verts := hLeaf ▸ huL
          have hv : v ∈ D.verts := hLeaf ▸ hvL
          have hSubUV : ({u, v} : Finset Nat) ⊆ D.verts := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hxv
            · exact hu
            · exact (Finset.mem_singleton.mp hxv) ▸ hv
          have hCardUV : ({u, v} : Finset Nat).card = 2 := Finset.card_pair huv
          have hExecT' : (D.contractSubset {u, v}).IsExecTree T' := by
            refine ⟨hnd', ?_⟩
            rw [hLeaf', hLeaf]; rfl
          obtain ⟨rest, hRest2, hRestCost⟩ :=
            ih (D.contractSubset {u, v}) T' (by omega)
              (D.isLoopless_contractSubset hLoop {u, v}) hExecT'
          have hw_in : D.freshVert ∈ leafSet T' := by
            rw [hLeaf']; exact Finset.mem_insert_self _ _
          have hCostEq : max (D.stepCost {u, v}) rest.cost = D.treeCost (.node l r) := by
            rw [← hExp, treeCost_expandLeaf D hLoop hu hv T' hnd'
              (hExecT'.2 ▸ Finset.Subset.refl _)]
            simp only [hw_in, ↓reduceIte, hRestCost]
          refine ⟨.step {u, v} hSubUV (Or.inl (by omega)) rest, ?_, ?_⟩
          · exact ⟨hCardUV, hRest2⟩
          · exact hCostEq

/-- For any loopless nonempty network `D`, `D.netCost ≤ D.treeCost T` for every `D.IsExecTree T`,
and there exists an optimal `T` with `D.IsExecTree T` and `D.treeCost T = D.netCost`. -/
theorem HyperTensorNet.exists_minCost_execTree {R M : Type} [CommRing R] [DecidableEq M]
    {J : ModeTyping M} (D : HyperTensorNet R J) (hne : D.verts.Nonempty) (hLoop : D.IsLoopless) :
    (∀ T : BTree Nat, D.IsExecTree T → D.netCost ≤ D.treeCost T) ∧
      ∃ T : BTree Nat, D.IsExecTree T ∧ D.treeCost T = D.netCost := by
  refine ⟨fun T hT => ?_, ?_⟩
  · obtain ⟨E, _, hECost⟩ := HyperTensorNet.exists_exactTwo_of_execTree T.size D T le_rfl hLoop hT
    rw [← hECost]
    exact D.netCost_le_of_exec hne E
  · obtain ⟨E, hCost, _, hImp⟩ := D.exists_binary_minCost_exec hne
    obtain ⟨T, hT, hTCost⟩ := HyperTensorNet.exists_execTree_of_exactTwo E hLoop (hImp hLoop)
    exact ⟨T, hT, hTCost.trans hCost⟩


/-- Every vertex `v ∈ D.verts` satisfies `v < D.freshVert`. -/
theorem HyperTensorNet.lt_freshVert {R M : Type} [DecidableEq M] {J : ModeTyping M}
    (D : HyperTensorNet R J) {v : Nat} (hv : v ∈ D.verts) : v < D.freshVert := by
  unfold HyperTensorNet.freshVert
  have hne : D.verts.Nonempty := ⟨v, hv⟩
  simp only [hne, ↓reduceDIte]
  have hle := Finset.le_max' D.verts v hv
  omega

/-- Lower bound on any execution's cost by the incident-mode volume of any vertex (`|D.verts| ≥ 2`):
in every execution `E : NetExec D` starting from at least `2` vertices, every vertex `v ∈ D.verts`
must participate in some contraction step while all its incident modes `D.inc v` remain intact. -/
theorem HyperTensorNet.inc_vol_le_exec_cost {R M : Type} [CommRing R] [DecidableEq M]
    {J : ModeTyping M} {D : HyperTensorNet R J} (E : NetExec D) :
    2 ≤ D.verts.card → ∀ v ∈ D.verts, J.modeVol (D.inc v) ≤ E.cost := by
  induction E with
  | done hCard _ =>
      intro h2; omega
  | @step D W hSub _ rest ih =>
      intro h2 v hv
      dsimp only [NetExec.cost]
      by_cases hvW : v ∈ W
      · refine le_trans ?_ (le_max_left _ _)
        refine J.modeVol_mono fun e he => ?_
        exact (D.mem_subModes W e).mpr ⟨D.inc_sub v hv he, v, Finset.mem_inter.mpr ⟨hvW, hv⟩, he⟩
      · have hv_rem : v ∈ D.verts \ W := Finset.mem_sdiff.mpr ⟨hv, hvW⟩
        have hne_vf : v ≠ D.freshVert := fun h => D.freshVert_notMem (h ▸ hv)
        have hCard2 : 2 ≤ (D.contractSubset W).verts.card :=
          Finset.one_lt_card.mpr ⟨D.freshVert, Finset.mem_insert_self _ _,
            v, Finset.mem_insert_of_mem hv_rem, hne_vf.symm⟩
        have hLe := ih hCard2 v (Finset.mem_insert_of_mem hv_rem)
        rw [D.contractSubset_inc_rem W hv_rem] at hLe
        exact le_trans hLe (le_max_right _ _)


/-! ## Section 4: Connected Mode-Adjacent Normal Form & DP Recurrence (`Lemmas A.2, A.3`) -/

/-- Mode-adjacency between two vertex sets `U, V`: some mode `e ∈ E(D)` is incident to both `U` and `V`. -/
def HyperTensorNet.ModeAdj {R M : Type} [DecidableEq M] {J : ModeTyping M}
    (D : HyperTensorNet R J) (U V : Finset Nat) : Prop :=
  ∃ e ∈ D.modes, (∃ u ∈ U, e ∈ D.inc u) ∧ (∃ v ∈ V, e ∈ D.inc v)

/-- Hypergraph connectivity of a nonempty subset `W ⊆ D.verts` (cut characterization): every
proper nonempty subset `U ⊂ W` shares a mode with `W \ U`. -/
def HyperTensorNet.IsConnectedSub {R M : Type} [DecidableEq M] {J : ModeTyping M}
    (D : HyperTensorNet R J) (W : Finset Nat) : Prop :=
  W.Nonempty ∧ W ⊆ D.verts ∧ ∀ U : Finset Nat, U ⊆ W → U.Nonempty → (W \ U).Nonempty →
    D.ModeAdj U (W \ U)

/-- Every internal contraction in `T` contracts two mode-adjacent subtrees (`Lemma A.2`). -/
def HyperTensorNet.IsAdjacentTree {R M : Type} [DecidableEq M] {J : ModeTyping M}
    (D : HyperTensorNet R J) : BTree Nat → Prop
  | .leaf _ => True
  | .node l r => D.ModeAdj (leafSet l) (leafSet r) ∧ D.IsAdjacentTree l ∧ D.IsAdjacentTree r

open Classical in
/-- Count of non-adjacent internal nodes in a binary execution tree `T`. -/
noncomputable def HyperTensorNet.badAdjCount {R M : Type} [DecidableEq M] {J : ModeTyping M}
    (D : HyperTensorNet R J) : BTree Nat → Nat
  | .leaf _ => 0
  | .node l r =>
      (if D.ModeAdj (leafSet l) (leafSet r) then 0 else 1) +
        D.badAdjCount l + D.badAdjCount r

/-- `D.badAdjCount T = 0` iff `D.IsAdjacentTree T`. -/
private theorem badAdjCount_eq_zero_iff {R M : Type} [DecidableEq M] {J : ModeTyping M}
    (D : HyperTensorNet R J) (T : BTree Nat) :
    D.badAdjCount T = 0 ↔ D.IsAdjacentTree T := by
  classical
  induction T with
  | leaf _ => simp [HyperTensorNet.badAdjCount, HyperTensorNet.IsAdjacentTree]
  | node l r ihl ihr =>
      dsimp only [HyperTensorNet.badAdjCount, HyperTensorNet.IsAdjacentTree]
      by_cases hAdj : D.ModeAdj (leafSet l) (leafSet r)
      · simp only [hAdj, ↓reduceIte, zero_add, Nat.add_eq_zero_iff, ihl, ihr, true_and]
      · simp only [hAdj, ↓reduceIte, false_and, iff_false]
        omega

/-- Union bound on `subBoundary`: `B(D[A ∪ B]) ⊆ B(D[A]) ∪ B(D[B])`. -/
theorem HyperTensorNet.subBoundary_union_sub {R M : Type} [DecidableEq M] {J : ModeTyping M}
    (D : HyperTensorNet R J) (A B : Finset Nat) :
    D.subBoundary (A ∪ B) ⊆ D.subBoundary A ∪ D.subBoundary B := by
  intro e he
  obtain ⟨heSubAB, hout⟩ := (D.mem_subBoundary (A ∪ B) e).mp he
  obtain ⟨he_m, w, hw, hwi⟩ := (D.mem_subModes (A ∪ B) e).mp heSubAB
  obtain ⟨hwAB, hwD⟩ := Finset.mem_inter.mp hw
  rcases Finset.mem_union.mp hwAB with hwA | hwB
  · apply Finset.mem_union_left
    refine (D.mem_subBoundary A e).mpr
      ⟨(D.mem_subModes A e).mpr ⟨he_m, w, Finset.mem_inter.mpr ⟨hwA, hwD⟩, hwi⟩, ?_⟩
    rcases hout with hb | ⟨z, hz, hzi⟩
    · exact Or.inl hb
    · exact Or.inr ⟨z, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hz).1,
        fun hzA => (Finset.mem_sdiff.mp hz).2 (Finset.mem_union_left B hzA)⟩, hzi⟩
  · apply Finset.mem_union_right
    refine (D.mem_subBoundary B e).mpr
      ⟨(D.mem_subModes B e).mpr ⟨he_m, w, Finset.mem_inter.mpr ⟨hwB, hwD⟩, hwi⟩, ?_⟩
    rcases hout with hb | ⟨z, hz, hzi⟩
    · exact Or.inl hb
    · exact Or.inr ⟨z, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hz).1,
        fun hzB => (Finset.mem_sdiff.mp hz).2 (Finset.mem_union_right A hzB)⟩, hzi⟩

/-- When `U, V ⊆ D.verts` are not mode-adjacent (`¬D.ModeAdj U V`), `B(D[U]) ⊆ B(D[U ∪ V])`. -/
private theorem subBoundary_sub_union_of_not_modeAdj {R M : Type} [DecidableEq M] {J : ModeTyping M}
    (D : HyperTensorNet R J) {U V : Finset Nat} (_hV : V ⊆ D.verts) (hNotAdj : ¬D.ModeAdj U V) :
    D.subBoundary U ⊆ D.subBoundary (U ∪ V) := by
  intro e he
  obtain ⟨heSubU, hout⟩ := (D.mem_subBoundary U e).mp he
  obtain ⟨he_m, u, hu, hui⟩ := (D.mem_subModes U e).mp heSubU
  have heSub : e ∈ D.subModes (U ∪ V) :=
    (D.mem_subModes (U ∪ V) e).mpr
      ⟨he_m, u, Finset.mem_inter.mpr ⟨Finset.mem_union_left V (Finset.mem_inter.mp hu).1,
        (Finset.mem_inter.mp hu).2⟩, hui⟩
  rcases hout with hb | ⟨z, hz, hzi⟩
  · exact (D.mem_subBoundary (U ∪ V) e).mpr ⟨heSub, Or.inl hb⟩
  · have hnzV : z ∉ V := fun hzV =>
      hNotAdj ⟨e, he_m, ⟨u, (Finset.mem_inter.mp hu).1, hui⟩, ⟨z, hzV, hzi⟩⟩
    exact (D.mem_subBoundary (U ∪ V) e).mpr
      ⟨heSub, Or.inr ⟨z, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hz).1,
        fun h => (Finset.mem_union.mp h).elim (Finset.mem_sdiff.mp hz).2 hnzV⟩, hzi⟩⟩

/-- Inside-out context plugging a subtree up a spine of `(isLeftSib, sib)` pairs. -/
private def plugSpine : List (Bool × BTree Nat) → BTree Nat → BTree Nat
  | [], t => t
  | (false, sib) :: rest, t => plugSpine rest (.node t sib)
  | (true, sib) :: rest, t => plugSpine rest (.node sib t)

/-- `plugSpine` distributes over list append. -/
private theorem plugSpine_append (c₁ c₂ : List (Bool × BTree Nat)) (t : BTree Nat) :
    plugSpine (c₁ ++ c₂) t = plugSpine c₂ (plugSpine c₁ t) := by
  induction c₁ generalizing t with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨_ | _, sib⟩ <;> exact ih _

/-- If two trees `t₁, t₂` have identical `leafSet` and `Nodup`, `plugSpine ctx` preserves
`leaves.Nodup`, preserves `leafSet`, and shifts `treeCost` and `badAdjCount` purely by `t₁` vs `t₂`. -/
private theorem plugSpine_congr {R M : Type} [DecidableEq M] {J : ModeTyping M}
    (D : HyperTensorNet R J) (ctx : List (Bool × BTree Nat)) (t₁ t₂ : BTree Nat)
    (hLeaf : leafSet t₁ = leafSet t₂) (hNd : t₁.leaves.Nodup ↔ t₂.leaves.Nodup) :
    leafSet (plugSpine ctx t₁) = leafSet (plugSpine ctx t₂) ∧
    ((plugSpine ctx t₁).leaves.Nodup ↔ (plugSpine ctx t₂).leaves.Nodup) ∧
    (D.treeCost t₁ ≤ D.treeCost t₂ → D.treeCost (plugSpine ctx t₁) ≤ D.treeCost (plugSpine ctx t₂)) ∧
    (D.badAdjCount t₁ + 1 = D.badAdjCount t₂ →
      D.badAdjCount (plugSpine ctx t₁) + 1 = D.badAdjCount (plugSpine ctx t₂)) ∧
    (D.badAdjCount t₁ = D.badAdjCount t₂ →
      D.badAdjCount (plugSpine ctx t₁) = D.badAdjCount (plugSpine ctx t₂)) := by
  classical
  induction ctx generalizing t₁ t₂ with
  | nil =>
      exact ⟨hLeaf, hNd, id, id, id⟩
  | cons hd rest ih =>
      rcases hd with ⟨b, sib⟩
      cases b
      · have hL' : leafSet (.node t₁ sib) = leafSet (.node t₂ sib) := by
          simp [hLeaf]
        have hNd' : (BTree.node t₁ sib).leaves.Nodup ↔ (BTree.node t₂ sib).leaves.Nodup := by
          simp only [BTree.leaves, List.nodup_append, hNd]
          refine and_congr_right fun _ => and_congr_right fun _ => ?_
          constructor <;> intro h x hx1 y hx2 heq <;> subst heq
          · have hx : x ∈ leafSet t₁ := hLeaf ▸ List.mem_toFinset.mpr hx1
            exact h x (List.mem_toFinset.mp hx) x hx2 rfl
          · have hx : x ∈ leafSet t₂ := hLeaf ▸ List.mem_toFinset.mpr hx1
            exact h x (List.mem_toFinset.mp hx) x hx2 rfl
        obtain ⟨i1, i2, i3, i4, i5⟩ := ih (.node t₁ sib) (.node t₂ sib) hL' hNd'
        refine ⟨i1, i2, fun hC => i3 ?_, fun hB => i4 ?_, fun hB => i5 ?_⟩
        · simp only [HyperTensorNet.treeCost, HyperTensorNet.treeStepModes, hLeaf]
          exact max_le_max_left _ (max_le_max_right _ hC)
        · simp only [HyperTensorNet.badAdjCount, hLeaf]; omega
        · simp only [HyperTensorNet.badAdjCount, hLeaf]; omega
      · have hL' : leafSet (.node sib t₁) = leafSet (.node sib t₂) := by
          simp [hLeaf]
        have hNd' : (BTree.node sib t₁).leaves.Nodup ↔ (BTree.node sib t₂).leaves.Nodup := by
          simp only [BTree.leaves, List.nodup_append, hNd]
          refine and_congr_right fun _ => and_congr_right fun _ => ?_
          constructor <;> intro h x hx1 y hx2 heq <;> subst heq
          · have hx : x ∈ leafSet t₁ := hLeaf ▸ List.mem_toFinset.mpr hx2
            exact h x hx1 x (List.mem_toFinset.mp hx) rfl
          · have hx : x ∈ leafSet t₂ := hLeaf ▸ List.mem_toFinset.mpr hx2
            exact h x hx1 x (List.mem_toFinset.mp hx) rfl
        obtain ⟨i1, i2, i3, i4, i5⟩ := ih (.node sib t₁) (.node sib t₂) hL' hNd'
        refine ⟨i1, i2, fun hC => i3 ?_, fun hB => i4 ?_, fun hB => i5 ?_⟩
        · simp only [HyperTensorNet.treeCost, HyperTensorNet.treeStepModes, hLeaf]
          exact max_le_max_left _ (max_le_max_left _ hC)
        · simp only [HyperTensorNet.badAdjCount, hLeaf]; omega
        · simp only [HyperTensorNet.badAdjCount, hLeaf]; omega

/-- Decompose any tree `T` with `¬D.IsAdjacentTree T` into a spine context `ctx` around a
non-adjacent pair `.node tu tv`. -/
private theorem exists_nonAdj_spine {R M : Type} [DecidableEq M] {J : ModeTyping M}
    (D : HyperTensorNet R J) :
    ∀ (T : BTree Nat), ¬D.IsAdjacentTree T →
      ∃ ctx tu tv, T = plugSpine ctx (.node tu tv) ∧ ¬D.ModeAdj (leafSet tu) (leafSet tv) := by
  intro T
  induction T with
  | leaf _ => intro h; exact False.elim (h trivial)
  | node l r ihl ihr =>
      intro hNot
      by_cases hAdjL : D.IsAdjacentTree l
      · by_cases hAdjR : D.IsAdjacentTree r
        · have hNotRoot : ¬D.ModeAdj (leafSet l) (leafSet r) :=
            fun h => hNot ⟨h, hAdjL, hAdjR⟩
          exact ⟨[], l, r, rfl, hNotRoot⟩
        · obtain ⟨ctx, tu, tv, rfl, hN⟩ := ihr hAdjR
          refine ⟨ctx ++ [(true, l)], tu, tv, ?_, hN⟩
          rw [plugSpine_append]; rfl
      · obtain ⟨ctx, tu, tv, rfl, hN⟩ := ihl hAdjL
        refine ⟨ctx ++ [(false, r)], tu, tv, ?_, hN⟩
        rw [plugSpine_append]; rfl

open Classical in
-- Recursive `Lemma A.2` spine surgery pushing a non-adjacent pair `(tu, tv)` up `ctx` until
-- their first common adjacent sibling merges them.
private noncomputable def repairNonAdjSpine {R M : Type} [DecidableEq M] {J : ModeTyping M}
    (D : HyperTensorNet R J) : List (Bool × BTree Nat) → BTree Nat → BTree Nat → BTree Nat
  | [], tu, tv => .node tu tv
  | (_, sib) :: rest, tu, tv =>
      if D.ModeAdj (leafSet tu) (leafSet sib) then
        if D.ModeAdj (leafSet tv) (leafSet sib) then
          plugSpine rest (.node (.node tu sib) tv)
        else
          repairNonAdjSpine D rest (.node tu sib) tv
      else
        repairNonAdjSpine D rest tu (.node tv sib)

/-- Pure arithmetic bound for `Lemma A.2` step-cost comparison (isolated from `HyperTensorNet`
so `omega` never unfolds `modeVol` or `subBoundary`). -/
private theorem max_repair_cost_le {m s₁ s₂ uv cu cv cs : Nat} (h₁ : s₁ ≤ m) (h₂ : s₂ ≤ m) :
    max s₂ (max (max s₁ (max cu cs)) cv) ≤ max m (max uv (max cu (max cv cs))) ∧
    max s₂ (max cu (max s₁ (max cv cs))) ≤ max m (max uv (max cu (max cv cs))) := by
  constructor <;> omega

/-- Single-pass `Lemma A.2` surgery strictly decreases `badAdjCount` by `1` without increasing
`treeCost` on any connected network `D`. -/
private theorem repairNonAdjSpine_spec {R M : Type} [DecidableEq M] {J : ModeTyping M}
    (D : HyperTensorNet R J) (hConn : D.IsConnectedSub D.verts) :
    ∀ (ctx : List (Bool × BTree Nat)) (tu tv : BTree Nat),
      D.IsExecTree (plugSpine ctx (.node tu tv)) →
      ¬D.ModeAdj (leafSet tu) (leafSet tv) →
      let T' := repairNonAdjSpine D ctx tu tv
      D.IsExecTree T' ∧
      D.treeCost T' ≤ D.treeCost (plugSpine ctx (.node tu tv)) ∧
      D.badAdjCount T' + 1 = D.badAdjCount (plugSpine ctx (.node tu tv)) := by
  classical
  intro ctx
  induction ctx with
  | nil =>
      intro tu tv ⟨hnd, hLeaf⟩ hNotAdj
      dsimp only [plugSpine] at hnd hLeaf
      rw [BTree.leaves, List.nodup_append] at hnd
      have hSubU : leafSet tu ⊆ D.verts := by
        rw [← hLeaf, leafSet_node]; exact Finset.subset_union_left
      have hCompl : D.verts \ leafSet tu = leafSet tv := by
        rw [← hLeaf, leafSet_node]
        ext z
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hzU | hzV, hnzU⟩
          · exact absurd hzU hnzU
          · exact hzV
        · intro hzV
          refine ⟨Or.inr hzV, fun hzU => ?_⟩
          exact hnd.2.2 z (List.mem_toFinset.mp hzU) z (List.mem_toFinset.mp hzV) rfl
      have hAdj := hConn.2.2 (leafSet tu) hSubU (leafSet_nonempty tu)
        (hCompl ▸ leafSet_nonempty tv)
      rw [hCompl] at hAdj
      exact False.elim (hNotAdj hAdj)
  | cons hd rest ih =>
      rcases hd with ⟨b, sib⟩
      intro tu tv hExec hNotUV
      have hSubSpine : ∀ (c : List (Bool × BTree Nat)) (s : BTree Nat),
          leafSet s ⊆ leafSet (plugSpine c s) ∧
          ((plugSpine c s).leaves.Nodup → s.leaves.Nodup) := by
        intro c
        induction c with
        | nil => intro s; exact ⟨Finset.Subset.refl _, id⟩
        | cons h tl ihc =>
            intro s
            rcases h with ⟨_ | _, sb⟩
            · obtain ⟨h1, h2⟩ := ihc (.node s sb)
              refine ⟨(by rw [leafSet_node] at h1; exact Finset.subset_union_left.trans h1),
                fun hnd => ((List.nodup_append.mp (by simpa [BTree.leaves] using h2 hnd)).1)⟩
            · obtain ⟨h1, h2⟩ := ihc (.node sb s)
              refine ⟨(by rw [leafSet_node] at h1; exact Finset.subset_union_right.trans h1),
                fun hnd => ((List.nodup_append.mp (by simpa [BTree.leaves] using h2 hnd)).2.1)⟩
      let stepOrig : BTree Nat := if b then .node sib (.node tu tv) else .node (.node tu tv) sib
      have hPlugEq : plugSpine ((b, sib) :: rest) (.node tu tv) = plugSpine rest stepOrig := by
        cases b <;> rfl
      obtain ⟨hStepSubV, hStepNdImp⟩ := hSubSpine rest stepOrig
      have hStepNd : stepOrig.leaves.Nodup := hStepNdImp (hPlugEq ▸ hExec.1)
      have hStepSubD : leafSet stepOrig ⊆ D.verts := hExec.2 ▸ (hPlugEq ▸ hStepSubV)
      have hSubU : leafSet tu ⊆ D.verts := by
        refine Finset.Subset.trans ?_ hStepSubD
        cases b
        · simp only [stepOrig, Bool.false_eq_true, ↓reduceIte, leafSet_node]
          exact Finset.subset_union_left.trans Finset.subset_union_left
        · simp only [stepOrig, ↓reduceIte, leafSet_node]
          exact Finset.subset_union_left.trans Finset.subset_union_right
      have hSubV : leafSet tv ⊆ D.verts := by
        refine Finset.Subset.trans ?_ hStepSubD
        cases b
        · simp only [stepOrig, Bool.false_eq_true, ↓reduceIte, leafSet_node]
          exact Finset.subset_union_right.trans Finset.subset_union_left
        · simp only [stepOrig, ↓reduceIte, leafSet_node]
          exact Finset.subset_union_right.trans Finset.subset_union_right
      have hNotVU : ¬D.ModeAdj (leafSet tv) (leafSet tu) := by
        rintro ⟨e, he, h1, h2⟩; exact hNotUV ⟨e, he, h2, h1⟩
      have hModesUS : D.treeStepModes tu sib ⊆
          D.subBoundary (leafSet tu ∪ leafSet tv) ∪ D.subBoundary (leafSet sib) :=
        Finset.union_subset_union_left (subBoundary_sub_union_of_not_modeAdj D hSubV hNotUV)
      have hModesVS : D.treeStepModes tv sib ⊆
          D.subBoundary (leafSet tu ∪ leafSet tv) ∪ D.subBoundary (leafSet sib) := by
        have h1 := subBoundary_sub_union_of_not_modeAdj D hSubU hNotVU
        rw [Finset.union_comm (leafSet tv) (leafSet tu)] at h1
        exact Finset.union_subset_union_left h1
      have hAdjSplit : ∀ A B C : Finset Nat,
          D.ModeAdj (A ∪ B) C ↔ D.ModeAdj A C ∨ D.ModeAdj B C := by
        intro A B C
        simp only [HyperTensorNet.ModeAdj, Finset.mem_union]
        exact ⟨fun ⟨e, he, ⟨w, hw, hwi⟩, hC⟩ =>
            hw.elim (fun hA => Or.inl ⟨e, he, ⟨w, hA, hwi⟩, hC⟩)
              (fun hB => Or.inr ⟨e, he, ⟨w, hB, hwi⟩, hC⟩),
          fun h => h.elim (fun ⟨e, he, ⟨w, hA, hwi⟩, hC⟩ => ⟨e, he, ⟨w, Or.inl hA, hwi⟩, hC⟩)
            (fun ⟨e, he, ⟨w, hB, hwi⟩, hC⟩ => ⟨e, he, ⟨w, Or.inr hB, hwi⟩, hC⟩)⟩
      have hAdjSymm : ∀ A B : Finset Nat, D.ModeAdj A B ↔ D.ModeAdj B A :=
        fun _ _ => ⟨fun ⟨e, he, h1, h2⟩ => ⟨e, he, h2, h1⟩, fun ⟨e, he, h1, h2⟩ => ⟨e, he, h2, h1⟩⟩
      have hStepNdUnpack :
          tu.leaves.Nodup ∧ tv.leaves.Nodup ∧ sib.leaves.Nodup ∧
          (∀ a ∈ tu.leaves, ∀ b ∈ tv.leaves, a ≠ b) ∧
          (∀ a ∈ tu.leaves, ∀ b ∈ sib.leaves, a ≠ b) ∧
          (∀ a ∈ tv.leaves, ∀ b ∈ sib.leaves, a ≠ b) := by
        cases b
        · simp only [stepOrig, Bool.false_eq_true, ↓reduceIte, BTree.leaves,
            List.nodup_append] at hStepNd
          exact ⟨hStepNd.1.1, hStepNd.1.2.1, hStepNd.2.1, hStepNd.1.2.2,
            fun x hx y hy => hStepNd.2.2 x (List.mem_append_left _ hx) y hy,
            fun x hx y hy => hStepNd.2.2 x (List.mem_append_right _ hx) y hy⟩
        · simp only [stepOrig, ↓reduceIte, BTree.leaves, List.nodup_append] at hStepNd
          exact ⟨hStepNd.2.1.1, hStepNd.2.1.2.1, hStepNd.1, hStepNd.2.1.2.2,
            fun x hx y hy heq => hStepNd.2.2 y hy x (List.mem_append_left _ hx) heq.symm,
            fun x hx y hy heq => hStepNd.2.2 y hy x (List.mem_append_right _ hx) heq.symm⟩
      rcases hStepNdUnpack with ⟨hNdU, hNdV, hNdS, hDisjUV, hDisjUS, hDisjVS⟩
      have hNodupPerm1 : (BTree.node (BTree.node tu sib) tv).leaves.Nodup := by
        simp only [BTree.leaves, List.nodup_append]
        refine ⟨⟨hNdU, hNdS, hDisjUS⟩, hNdV, fun x hx y hy heq => ?_⟩
        rcases List.mem_append.mp hx with hU | hS
        · exact hDisjUV x hU y hy heq
        · exact hDisjVS y hy x hS heq.symm
      have hNodupPerm2 : (BTree.node tu (BTree.node tv sib)).leaves.Nodup := by
        simp only [BTree.leaves, List.nodup_append]
        refine ⟨hNdU, ⟨hNdV, hNdS, hDisjVS⟩, fun x hx y hy heq => ?_⟩
        rcases List.mem_append.mp hy with hV | hS
        · exact hDisjUV x hx y hV heq
        · exact hDisjUS x hx y hS heq
      have hModesMerge2 : D.treeStepModes (.node tu sib) tv ⊆
          D.subBoundary (leafSet tu ∪ leafSet tv) ∪ D.subBoundary (leafSet sib) := by
        unfold HyperTensorNet.treeStepModes
        rw [leafSet_node]
        intro e he
        rcases Finset.mem_union.mp he with h1 | h2
        · rcases Finset.mem_union.mp (D.subBoundary_union_sub _ _ h1) with hU | hS
          · exact Finset.mem_union_left _ (subBoundary_sub_union_of_not_modeAdj D hSubV hNotUV hU)
          · exact Finset.mem_union_right _ hS
        · have hV := subBoundary_sub_union_of_not_modeAdj D hSubU hNotVU h2
          rw [Finset.union_comm (leafSet tv) (leafSet tu)] at hV
          exact Finset.mem_union_left _ hV
      have hOrigCostEq : D.treeCost stepOrig =
          max (J.modeVol (D.subBoundary (leafSet tu ∪ leafSet tv) ∪ D.subBoundary (leafSet sib)))
            (max (J.modeVol (D.treeStepModes tu tv))
              (max (D.treeCost tu) (max (D.treeCost tv) (D.treeCost sib)))) := by
        cases b
        · simp only [stepOrig, Bool.false_eq_true, ↓reduceIte, HyperTensorNet.treeCost]
          have hEqM : D.treeStepModes (.node tu tv) sib =
              D.subBoundary (leafSet tu ∪ leafSet tv) ∪ D.subBoundary (leafSet sib) := by
            simp [HyperTensorNet.treeStepModes]
          rw [hEqM]
          ac_rfl
        · simp only [stepOrig, ↓reduceIte, HyperTensorNet.treeCost]
          have hEqM : D.treeStepModes sib (.node tu tv) =
              D.subBoundary (leafSet tu ∪ leafSet tv) ∪ D.subBoundary (leafSet sib) := by
            simp [HyperTensorNet.treeStepModes, Finset.union_comm]
          rw [hEqM]
          ac_rfl
      dsimp only [repairNonAdjSpine]
      by_cases hUS : D.ModeAdj (leafSet tu) (leafSet sib)
      · simp only [hUS, ↓reduceIte]
        have hOrigAdj : D.ModeAdj (leafSet (.node tu tv)) (leafSet sib) := by
          rw [leafSet_node, hAdjSplit]; exact Or.inl hUS
        have hOrigAdj' : D.ModeAdj (leafSet sib) (leafSet (.node tu tv)) :=
          (hAdjSymm _ _).mp hOrigAdj
        by_cases hVS : D.ModeAdj (leafSet tv) (leafSet sib)
        · simp only [hVS, ↓reduceIte]
          let merged := BTree.node (.node tu sib) tv
          have hLeafM : leafSet merged = leafSet stepOrig := by
            cases b <;>
              simp only [merged, stepOrig, leafSet_node, ↓reduceIte, Bool.false_eq_true,
                Finset.union_assoc, Finset.union_left_comm, Finset.union_comm]
          obtain ⟨c1, c2, c3, c4, _⟩ := plugSpine_congr D rest merged stepOrig hLeafM
            ⟨fun _ => hStepNd, fun _ => hNodupPerm1⟩
          have hCostM : D.treeCost merged ≤ D.treeCost stepOrig := by
            rw [hOrigCostEq]
            exact (max_repair_cost_le (J.modeVol_mono hModesUS) (J.modeVol_mono hModesMerge2)).1
          have hAdjMerge2 : D.ModeAdj (leafSet (.node tu sib)) (leafSet tv) := by
            rw [leafSet_node, hAdjSplit]; exact Or.inr ((hAdjSymm _ _).mp hVS)
          have hBadM : D.badAdjCount merged + 1 = D.badAdjCount stepOrig := by
            cases b <;>
            · simp only [merged, stepOrig, ↓reduceIte, Bool.false_eq_true,
                HyperTensorNet.badAdjCount, hUS, hAdjMerge2, hNotUV, hOrigAdj, hOrigAdj', zero_add]
              ac_rfl
          rw [hPlugEq] at hExec ⊢
          exact ⟨⟨c2.mpr hExec.1, c1.trans hExec.2⟩, c3 hCostM, c4 hBadM⟩
        · simp only [hVS, ↓reduceIte]
          let grown := BTree.node (.node tu sib) tv
          have hLeafG : leafSet grown = leafSet stepOrig := by
            cases b <;>
              simp only [grown, stepOrig, leafSet_node, ↓reduceIte, Bool.false_eq_true,
                Finset.union_assoc, Finset.union_left_comm, Finset.union_comm]
          obtain ⟨c1, c2, c3, _, c5⟩ := plugSpine_congr D rest grown stepOrig hLeafG
            ⟨fun _ => hStepNd, fun _ => hNodupPerm1⟩
          have hNotNew : ¬D.ModeAdj (leafSet (.node tu sib)) (leafSet tv) := by
            rw [leafSet_node, hAdjSplit, not_or]
            exact ⟨hNotUV, fun h => hVS ((hAdjSymm _ _).mp h)⟩
          have hExecG : D.IsExecTree (plugSpine rest grown) := by
            rw [hPlugEq] at hExec; exact ⟨c2.mpr hExec.1, c1.trans hExec.2⟩
          obtain ⟨hEx', hCost', hBad'⟩ := ih (.node tu sib) tv hExecG hNotNew
          have hCostG : D.treeCost grown ≤ D.treeCost stepOrig := by
            rw [hOrigCostEq]
            exact (max_repair_cost_le (J.modeVol_mono hModesUS) (J.modeVol_mono hModesMerge2)).1
          have hBadG : D.badAdjCount grown = D.badAdjCount stepOrig := by
            cases b <;>
            · simp only [grown, stepOrig, ↓reduceIte, Bool.false_eq_true,
                HyperTensorNet.badAdjCount, hUS, hNotNew, hNotUV, hOrigAdj, hOrigAdj', zero_add]
              ac_rfl
          rw [hPlugEq]
          exact ⟨hEx', le_trans hCost' (c3 hCostG), hBad'.trans (c5 hBadG)⟩
      · simp only [hUS, ↓reduceIte]
        let grown := BTree.node tu (.node tv sib)
        have hLeafG : leafSet grown = leafSet stepOrig := by
          cases b <;>
            simp only [grown, stepOrig, leafSet_node, ↓reduceIte, Bool.false_eq_true,
              Finset.union_assoc, Finset.union_left_comm, Finset.union_comm]
        obtain ⟨c1, c2, c3, _, c5⟩ := plugSpine_congr D rest grown stepOrig hLeafG
          ⟨fun _ => hStepNd, fun _ => hNodupPerm2⟩
        have hNotNew : ¬D.ModeAdj (leafSet tu) (leafSet (.node tv sib)) := by
          rw [leafSet_node, hAdjSymm, hAdjSplit, not_or]
          exact ⟨fun h => hNotUV ((hAdjSymm _ _).mp h), fun h => hUS ((hAdjSymm _ _).mp h)⟩
        have hExecG : D.IsExecTree (plugSpine rest grown) := by
          rw [hPlugEq] at hExec; exact ⟨c2.mpr hExec.1, c1.trans hExec.2⟩
        obtain ⟨hEx', hCost', hBad'⟩ := ih tu (.node tv sib) hExecG hNotNew
        have hModesG2 : D.treeStepModes tu (.node tv sib) ⊆
            D.subBoundary (leafSet tu ∪ leafSet tv) ∪ D.subBoundary (leafSet sib) := by
          unfold HyperTensorNet.treeStepModes
          rw [leafSet_node]
          intro e he
          rcases Finset.mem_union.mp he with h1' | h2'
          · exact Finset.mem_union_left _ (subBoundary_sub_union_of_not_modeAdj D hSubV hNotUV h1')
          · rcases Finset.mem_union.mp (D.subBoundary_union_sub _ _ h2') with hV | hS
            · have hV' := subBoundary_sub_union_of_not_modeAdj D hSubU hNotVU hV
              rw [Finset.union_comm (leafSet tv) (leafSet tu)] at hV'
              exact Finset.mem_union_left _ hV'
            · exact Finset.mem_union_right _ hS
        have hCostG : D.treeCost grown ≤ D.treeCost stepOrig := by
          rw [hOrigCostEq]
          exact (max_repair_cost_le (J.modeVol_mono hModesVS) (J.modeVol_mono hModesG2)).2
        have hBadG : D.badAdjCount grown = D.badAdjCount stepOrig := by
          have hOrigIff : D.ModeAdj (leafSet (.node tu tv)) (leafSet sib) ↔
              D.ModeAdj (leafSet tv) (leafSet sib) := by
            rw [leafSet_node, hAdjSplit]
            exact ⟨fun h => h.elim (fun h1 => absurd h1 hUS) id, Or.inr⟩
          by_cases hVS : D.ModeAdj (leafSet tv) (leafSet sib)
          · have h1 : D.ModeAdj (leafSet (.node tu tv)) (leafSet sib) := hOrigIff.mpr hVS
            have h2 : D.ModeAdj (leafSet sib) (leafSet (.node tu tv)) := (hAdjSymm _ _).mp h1
            cases b <;>
            · simp only [grown, stepOrig, ↓reduceIte, Bool.false_eq_true,
                HyperTensorNet.badAdjCount, hVS, hNotNew, hNotUV, h1, h2, zero_add]
              ac_rfl
          · have h1 : ¬D.ModeAdj (leafSet (.node tu tv)) (leafSet sib) :=
              fun h => hVS (hOrigIff.mp h)
            have h2 : ¬D.ModeAdj (leafSet sib) (leafSet (.node tu tv)) :=
              fun h => h1 ((hAdjSymm _ _).mp h)
            cases b <;>
            · simp only [grown, stepOrig, ↓reduceIte, Bool.false_eq_true,
                HyperTensorNet.badAdjCount, hVS, hNotNew, hNotUV, h1, h2, zero_add]
              ac_rfl
        rw [hPlugEq]
        exact ⟨hEx', le_trans hCost' (c3 hCostG), hBad'.trans (c5 hBadG)⟩

/-- **Lemma A.2 — Mode-Adjacent Binary Execution Normal Form (`exists_adjacent_execTree`):**
for every connected hypergraph tensor network `D` (`D.IsConnectedSub D.verts`) and any binary
execution tree `T` (`D.IsExecTree T`), there exists an execution tree `T'` (`D.IsExecTree T'`)
contracting **only mode-adjacent subtrees** (`D.IsAdjacentTree T'`) with `D.treeCost T' ≤ D.treeCost T`
(and if `D` is loopless, choosing optimal `T` achieves `D.treeCost T' = D.netCost`). -/
theorem HyperTensorNet.exists_adjacent_execTree {R M : Type} [CommRing R] [DecidableEq M]
    {J : ModeTyping M} (D : HyperTensorNet R J) (hConn : D.IsConnectedSub D.verts)
    (T : BTree Nat) (hExec : D.IsExecTree T) :
    ∃ T' : BTree Nat,
      D.IsExecTree T' ∧ D.IsAdjacentTree T' ∧ D.treeCost T' ≤ D.treeCost T := by
  classical
  have hInd : ∀ (b : Nat) (S : BTree Nat), D.badAdjCount S = b → D.IsExecTree S →
      ∃ T' : BTree Nat,
        D.IsExecTree T' ∧ D.IsAdjacentTree T' ∧ D.treeCost T' ≤ D.treeCost S := by
    intro b
    induction b with
    | zero =>
        intro S hB hEx
        exact ⟨S, hEx, (badAdjCount_eq_zero_iff D S).mp hB, le_rfl⟩
    | succ b ih =>
        intro S hB hEx
        have hNot : ¬D.IsAdjacentTree S := fun h => by
          have h0 := (badAdjCount_eq_zero_iff D S).mpr h
          omega
        obtain ⟨ctx, tu, tv, rfl, hN⟩ := exists_nonAdj_spine D S hNot
        obtain ⟨hEx1, hC1, hB1⟩ := repairNonAdjSpine_spec D hConn ctx tu tv hEx hN
        obtain ⟨T', hEx2, hAdj2, hC2⟩ := ih (repairNonAdjSpine D ctx tu tv) (by omega) hEx1
        exact ⟨T', hEx2, hAdj2, le_trans hC2 hC1⟩
  exact hInd (D.badAdjCount T) T rfl hExec

/-- Every subtree of an `IsAdjacentTree` on `D.verts` induces a connected vertex subset. -/
private theorem isConnectedSub_of_isAdjacentTree {R M : Type} [DecidableEq M] {J : ModeTyping M}
    (D : HyperTensorNet R J) :
    ∀ (t : BTree Nat), leafSet t ⊆ D.verts → D.IsAdjacentTree t → D.IsConnectedSub (leafSet t) := by
  intro t
  induction t with
  | leaf v =>
      intro hSub _
      refine ⟨⟨v, by simp⟩, hSub, fun U hU ⟨x, hx⟩ ⟨y, hy⟩ => ?_⟩
      have hxv : x = v := Finset.mem_singleton.mp (hU hx)
      have hyv : y = v := Finset.mem_singleton.mp (Finset.mem_sdiff.mp hy).1
      exact False.elim ((Finset.mem_sdiff.mp hy).2 (hyv.trans hxv.symm ▸ hx))
  | node l r ihl ihr =>
      intro hSub ⟨hAdjLR, hAdjL, hAdjR⟩
      have hConnL := ihl (Finset.subset_union_left.trans (leafSet_node l r ▸ hSub)) hAdjL
      have hConnR := ihr (Finset.subset_union_right.trans (leafSet_node l r ▸ hSub)) hAdjR
      refine ⟨leafSet_nonempty _, hSub, fun U hU hUne hCne => ?_⟩
      let UL := U ∩ leafSet l
      let UR := U ∩ leafSet r
      have hLift : ∀ {A B A' B' : Finset Nat}, A ⊆ A' → B ⊆ B' → D.ModeAdj A B → D.ModeAdj A' B' :=
        fun hA hB ⟨e, he, ⟨u, hu, hui⟩, ⟨v, hv, hvi⟩⟩ => ⟨e, he, ⟨u, hA hu, hui⟩, ⟨v, hB hv, hvi⟩⟩
      by_cases hUL_ne : UL.Nonempty
      · by_cases hUL_compl : (leafSet l \ UL).Nonempty
        · refine hLift Finset.inter_subset_left ?_ (hConnL.2.2 UL Finset.inter_subset_right hUL_ne hUL_compl)
          intro x hx
          obtain ⟨hxL, hnxUL⟩ := Finset.mem_sdiff.mp hx
          exact Finset.mem_sdiff.mpr ⟨(leafSet_node l r).symm ▸ Finset.mem_union_left _ hxL,
            fun hxU => hnxUL (Finset.mem_inter.mpr ⟨hxU, hxL⟩)⟩
        · have hL_sub_U : leafSet l ⊆ U := fun x hxL => by
            by_contra hnxU
            exact hUL_compl ⟨x, Finset.mem_sdiff.mpr ⟨hxL, fun h => hnxU (Finset.mem_inter.mp h).1⟩⟩
          by_cases hUR_ne : UR.Nonempty
          · have hUR_compl : (leafSet r \ UR).Nonempty := by
              obtain ⟨z, hz⟩ := hCne
              obtain ⟨hzLR, hnzU⟩ := Finset.mem_sdiff.mp hz
              rcases Finset.mem_union.mp (leafSet_node l r ▸ hzLR) with hzL | hzR
              · exact False.elim (hnzU (hL_sub_U hzL))
              · exact ⟨z, Finset.mem_sdiff.mpr ⟨hzR, fun h => hnzU (Finset.mem_inter.mp h).1⟩⟩
            refine hLift Finset.inter_subset_left ?_ (hConnR.2.2 UR Finset.inter_subset_right hUR_ne hUR_compl)
            intro x hx
            obtain ⟨hxR, hnxUR⟩ := Finset.mem_sdiff.mp hx
            exact Finset.mem_sdiff.mpr ⟨(leafSet_node l r).symm ▸ Finset.mem_union_right _ hxR,
              fun hxU => hnxUR (Finset.mem_inter.mpr ⟨hxU, hxR⟩)⟩
          · have hR_sub_C : leafSet r ⊆ leafSet (.node l r) \ U := fun x hxR =>
              Finset.mem_sdiff.mpr ⟨(leafSet_node l r).symm ▸ Finset.mem_union_right _ hxR,
                fun hxU => hUR_ne ⟨x, Finset.mem_inter.mpr ⟨hxU, hxR⟩⟩⟩
            exact hLift hL_sub_U hR_sub_C hAdjLR
      · have hUR_ne : UR.Nonempty := by
          obtain ⟨z, hzU⟩ := hUne
          rcases Finset.mem_union.mp (leafSet_node l r ▸ hU hzU) with hzL | hzR
          · exact False.elim (hUL_ne ⟨z, Finset.mem_inter.mpr ⟨hzU, hzL⟩⟩)
          · exact ⟨z, Finset.mem_inter.mpr ⟨hzU, hzR⟩⟩
        by_cases hUR_compl : (leafSet r \ UR).Nonempty
        · refine hLift Finset.inter_subset_left ?_ (hConnR.2.2 UR Finset.inter_subset_right hUR_ne hUR_compl)
          intro x hx
          obtain ⟨hxR, hnxUR⟩ := Finset.mem_sdiff.mp hx
          exact Finset.mem_sdiff.mpr ⟨(leafSet_node l r).symm ▸ Finset.mem_union_right _ hxR,
            fun hxU => hnxUR (Finset.mem_inter.mpr ⟨hxU, hxR⟩)⟩
        · have hR_sub_U : leafSet r ⊆ U := fun x hxR => by
            by_contra hnxU
            exact hUR_compl ⟨x, Finset.mem_sdiff.mpr ⟨hxR, fun h => hnxU (Finset.mem_inter.mp h).1⟩⟩
          have hL_sub_C : leafSet l ⊆ leafSet (.node l r) \ U := fun x hxL =>
            Finset.mem_sdiff.mpr ⟨(leafSet_node l r).symm ▸ Finset.mem_union_left _ hxL,
              fun hxU => hUL_ne ⟨x, Finset.mem_inter.mpr ⟨hxU, hxL⟩⟩⟩
          obtain ⟨e, he, h1, h2⟩ := hAdjLR
          exact hLift hR_sub_U hL_sub_C ⟨e, he, h2, h1⟩

/-- Induced subnetwork of a loopless network `D` on any subset `W` is loopless. -/
theorem HyperTensorNet.isLoopless_inducedNet {R M : Type} [CommRing R] [DecidableEq M]
    {J : ModeTyping M} (D : HyperTensorNet R J) (hLoop : D.IsLoopless) (W : Finset Nat) :
    (D.inducedNet W).IsLoopless := by
  intro e ⟨he_m, he_nb, hcard⟩
  by_cases hne : (W ∩ D.verts).Nonempty
  · have hEqV : (D.inducedNet W).incVerts e = D.incVerts e := by
      ext v
      simp only [HyperTensorNet.mem_incVerts]
      constructor
      · rintro ⟨hv, hvi⟩
        have hvW : v ∈ W ∩ D.verts := by
          dsimp only [HyperTensorNet.inducedNet] at hv
          simpa [hne] using hv
        rw [D.inducedNet_inc_mem W hvW] at hvi
        exact ⟨(Finset.mem_inter.mp hvW).2, hvi⟩
      · rintro ⟨hvD, hvi⟩
        have hvW : v ∈ W := by
          by_contra hnvW
          exact he_nb ((D.mem_subBoundary W e).mpr
            ⟨he_m, Or.inr ⟨v, Finset.mem_sdiff.mpr ⟨hvD, hnvW⟩, hvi⟩⟩)
        have hvWV : v ∈ W ∩ D.verts := Finset.mem_inter.mpr ⟨hvW, hvD⟩
        refine ⟨?_, ?_⟩
        · dsimp only [HyperTensorNet.inducedNet]; simp [hne, hvWV]
        · rw [D.inducedNet_inc_mem W hvWV]; exact hvi
    have hnbD : e ∉ D.boundary := fun hbD =>
      he_nb ((D.mem_subBoundary W e).mpr ⟨he_m, Or.inl hbD⟩)
    rw [hEqV] at hcard
    exact hLoop e ⟨D.subModes_sub_modes W he_m, hnbD, hcard⟩
  · have hEmpty : (W ∩ D.verts : Finset Nat) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [HyperTensorNet.inducedNet_modes, D.subModes_eq_empty_of_disjoint hEmpty] at he_m
    exact Finset.notMem_empty e he_m

/-- Vertex set of `D.inducedNet W` equals `W` whenever `W ⊆ D.verts` is nonempty. -/
theorem HyperTensorNet.inducedNet_verts_of_sub {R M : Type} [CommRing R] [DecidableEq M]
    {J : ModeTyping M} (D : HyperTensorNet R J) {W : Finset Nat}
    (hW : W ⊆ D.verts) (hne : W.Nonempty) :
    (D.inducedNet W).verts = W := by
  dsimp only [HyperTensorNet.inducedNet]
  rw [Finset.inter_eq_left.mpr hW]
  simp only [hne, ↓reduceIte]

/-- `(D.inducedNet W).verts` is nonempty whenever `W ⊆ D.verts` is nonempty. -/
private theorem inducedNet_verts_nonempty_of_sub {R M : Type} [CommRing R] [DecidableEq M]
    {J : ModeTyping M} (D : HyperTensorNet R J) {W : Finset Nat}
    (hW : W ⊆ D.verts) (hne : W.Nonempty) :
    (D.inducedNet W).verts.Nonempty := by
  rw [D.inducedNet_verts_of_sub hW hne]
  exact hne

/-- For `U ⊆ W ⊆ D.verts` with `W.Nonempty`, `(D.inducedNet W).subBoundary U = D.subBoundary U`. -/
private theorem subBoundary_inducedNet_eq {R M : Type} [CommRing R] [DecidableEq M]
    {J : ModeTyping M} (D : HyperTensorNet R J) {W U : Finset Nat}
    (hW : W ⊆ D.verts) (hne : W.Nonempty) (hU : U ⊆ W) :
    (D.inducedNet W).subBoundary U = D.subBoundary U := by
  have hVertsW : (D.inducedNet W).verts = W := D.inducedNet_verts_of_sub hW hne
  have hSubM : (D.inducedNet W).subModes U = D.subModes U := by
    ext e
    rw [HyperTensorNet.mem_subModes, HyperTensorNet.mem_subModes,
      HyperTensorNet.inducedNet_modes, hVertsW]
    constructor
    · rintro ⟨_, u, hu, hui⟩
      have huW : u ∈ W ∩ D.verts :=
        Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hu).2, hW (Finset.mem_inter.mp hu).2⟩
      rw [D.inducedNet_inc_mem W huW] at hui
      exact ⟨D.inc_sub u (hW (Finset.mem_inter.mp hu).2) hui, u,
        Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hu).1, hW (Finset.mem_inter.mp hu).2⟩, hui⟩
    · rintro ⟨he_m, u, hu, hui⟩
      have huU : u ∈ U := (Finset.mem_inter.mp hu).1
      have huW : u ∈ W := hU huU
      have huWV : u ∈ W ∩ D.verts := Finset.mem_inter.mpr ⟨huW, hW huW⟩
      refine ⟨(D.mem_subModes W e).mpr ⟨he_m, u, huWV, hui⟩, u,
        Finset.mem_inter.mpr ⟨huU, huW⟩, ?_⟩
      rw [D.inducedNet_inc_mem W huWV]; exact hui
  ext e
  rw [HyperTensorNet.mem_subBoundary, HyperTensorNet.mem_subBoundary, hSubM,
    HyperTensorNet.inducedNet_boundary, hVertsW]
  refine and_congr_right fun heU => ?_
  constructor
  · rintro (hbW | ⟨z, hz, hzi⟩)
    · rcases ((D.mem_subBoundary W e).mp hbW).2 with hbD | ⟨z, hz, hzi⟩
      · exact Or.inl hbD
      · exact Or.inr ⟨z, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hz).1,
          fun hzU => (Finset.mem_sdiff.mp hz).2 (hU hzU)⟩, hzi⟩
    · have hzWV : z ∈ W ∩ D.verts :=
        Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hz).1, hW (Finset.mem_sdiff.mp hz).1⟩
      rw [D.inducedNet_inc_mem W hzWV] at hzi
      exact Or.inr ⟨z, Finset.mem_sdiff.mpr ⟨hW (Finset.mem_sdiff.mp hz).1,
        (Finset.mem_sdiff.mp hz).2⟩, hzi⟩
  · rintro (hbD | ⟨z, hz, hzi⟩)
    · obtain ⟨he_m, u, hu, hui⟩ := (D.mem_subModes U e).mp heU
      have huW : u ∈ W := hU (Finset.mem_inter.mp hu).1
      exact Or.inl ((D.mem_subBoundary W e).mpr
        ⟨(D.mem_subModes W e).mpr ⟨he_m, u, Finset.mem_inter.mpr ⟨huW, hW huW⟩, hui⟩, Or.inl hbD⟩)
    · by_cases hzW : z ∈ W
      · have hzWV : z ∈ W ∩ D.verts := Finset.mem_inter.mpr ⟨hzW, hW hzW⟩
        refine Or.inr ⟨z, Finset.mem_sdiff.mpr ⟨hzW, (Finset.mem_sdiff.mp hz).2⟩, ?_⟩
        rw [D.inducedNet_inc_mem W hzWV]; exact hzi
      · obtain ⟨he_m, u, hu, hui⟩ := (D.mem_subModes U e).mp heU
        have huW : u ∈ W := hU (Finset.mem_inter.mp hu).1
        exact Or.inl ((D.mem_subBoundary W e).mpr
          ⟨(D.mem_subModes W e).mpr ⟨he_m, u, Finset.mem_inter.mpr ⟨huW, hW huW⟩, hui⟩,
            Or.inr ⟨z, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hz).1, hzW⟩, hzi⟩⟩)

/-- For `W ⊆ D.verts` (`W.Nonempty`) and any `t` with `leafSet t ⊆ W`,
`(D.inducedNet W).treeCost t = D.treeCost t`. -/
private theorem treeCost_inducedNet_eq {R M : Type} [CommRing R] [DecidableEq M]
    {J : ModeTyping M} (D : HyperTensorNet R J) {W : Finset Nat}
    (hW : W ⊆ D.verts) (hne : W.Nonempty) :
    ∀ (t : BTree Nat), leafSet t ⊆ W → (D.inducedNet W).treeCost t = D.treeCost t := by
  intro t
  induction t with
  | leaf _ => intro _; rfl
  | node l r ihl ihr =>
      intro hSub
      have hSubL : leafSet l ⊆ W := Finset.subset_union_left.trans (leafSet_node l r ▸ hSub)
      have hSubR : leafSet r ⊆ W := Finset.subset_union_right.trans (leafSet_node l r ▸ hSub)
      simp only [HyperTensorNet.treeCost, HyperTensorNet.treeStepModes,
        subBoundary_inducedNet_eq D hW hne hSubL,
        subBoundary_inducedNet_eq D hW hne hSubR,
        ihl hSubL, ihr hSubR]

/-- **Lemma A.3 — Connected-Bipartition Dynamic-Programming Recurrence
(`netCost_eq_min_connected_bipartition`):**
for every loopless connected hypergraph tensor network `D` with `2 ≤ D.verts.card`:
1. for **every** connected bipartition `(W, D.verts \ W)` (`D.IsConnectedSub W` and
   `D.IsConnectedSub (D.verts \ W)`),
   `D.netCost ≤ max (J.modeVol (D.subBoundary W ∪ D.subBoundary (D.verts \ W)))
     (max (D.inducedNet W).netCost (D.inducedNet (D.verts \ W)).netCost)`; and
2. there **exists** a connected bipartition `(W, D.verts \ W)` achieving exact equality with
   `D.netCost`. -/
theorem HyperTensorNet.netCost_eq_min_connected_bipartition {R M : Type} [CommRing R]
    [DecidableEq M] {J : ModeTyping M} (D : HyperTensorNet R J)
    (hLoop : D.IsLoopless) (hConn : D.IsConnectedSub D.verts) (hCard2 : 2 ≤ D.verts.card) :
    (∀ W : Finset Nat, D.IsConnectedSub W → D.IsConnectedSub (D.verts \ W) →
      D.netCost ≤
        max (J.modeVol (D.subBoundary W ∪ D.subBoundary (D.verts \ W)))
          (max (D.inducedNet W).netCost (D.inducedNet (D.verts \ W)).netCost)) ∧
    ∃ W : Finset Nat,
      D.IsConnectedSub W ∧ D.IsConnectedSub (D.verts \ W) ∧
      D.netCost =
        max (J.modeVol (D.subBoundary W ∪ D.subBoundary (D.verts \ W)))
          (max (D.inducedNet W).netCost (D.inducedNet (D.verts \ W)).netCost) := by
  have hne : D.verts.Nonempty := hConn.1
  obtain ⟨hMinLe, T₀, hExec₀, hCost₀⟩ := D.exists_minCost_execTree hne hLoop
  have hUpper : ∀ W : Finset Nat, W ⊆ D.verts → W.Nonempty → (D.verts \ W).Nonempty →
      D.netCost ≤
        max (J.modeVol (D.subBoundary W ∪ D.subBoundary (D.verts \ W)))
          (max (D.inducedNet W).netCost (D.inducedNet (D.verts \ W)).netCost) := by
    intro W hW hWne hCne
    obtain ⟨_, tW, ⟨hndW, hLW⟩, hCW⟩ :=
      (D.inducedNet W).exists_minCost_execTree
        (inducedNet_verts_nonempty_of_sub D hW hWne) (D.isLoopless_inducedNet hLoop W)
    obtain ⟨_, tC, ⟨hndC, hLC⟩, hCC⟩ :=
      (D.inducedNet (D.verts \ W)).exists_minCost_execTree
        (inducedNet_verts_nonempty_of_sub D Finset.sdiff_subset hCne)
        (D.isLoopless_inducedNet hLoop (D.verts \ W))
    rw [D.inducedNet_verts_of_sub hW hWne] at hLW
    rw [D.inducedNet_verts_of_sub Finset.sdiff_subset hCne] at hLC
    have hExecNode : D.IsExecTree (.node tW tC) := by
      refine ⟨?_, ?_⟩
      · rw [BTree.leaves, List.nodup_append]
        refine ⟨hndW, hndC, fun x hx1 y hx2 heq => ?_⟩
        subst heq
        have hxW : x ∈ W := hLW ▸ List.mem_toFinset.mpr hx1
        have hxC : x ∈ D.verts \ W := hLC ▸ List.mem_toFinset.mpr hx2
        exact (Finset.mem_sdiff.mp hxC).2 hxW
      · rw [leafSet_node, hLW, hLC, Finset.union_sdiff_of_subset hW]
    have hLe := hMinLe (.node tW tC) hExecNode
    dsimp only [HyperTensorNet.treeCost, HyperTensorNet.treeStepModes] at hLe
    have hSubW : leafSet tW ⊆ W := by rw [hLW]
    have hSubC : leafSet tC ⊆ D.verts \ W := by rw [hLC]
    rw [← treeCost_inducedNet_eq D hW hWne tW hSubW,
      ← treeCost_inducedNet_eq D Finset.sdiff_subset hCne tC hSubC,
      hLW, hLC, hCW, hCC] at hLe
    exact hLe
  refine ⟨fun W hCW hCC => hUpper W hCW.2.1 hCW.1 hCC.1, ?_⟩
  obtain ⟨T, hExec, hAdj, hCostLe⟩ := D.exists_adjacent_execTree hConn T₀ hExec₀
  have hCostEq : D.treeCost T = D.netCost :=
    le_antisymm (hCost₀ ▸ hCostLe) (hMinLe T hExec)
  cases hT : T with
  | leaf v =>
      subst hT
      have : D.verts.card = 1 := by rw [← hExec.2, leafSet_leaf, Finset.card_singleton]
      omega
  | node l r =>
      subst hT
      let W := leafSet l
      have hnd := hExec.1
      rw [BTree.leaves, List.nodup_append] at hnd
      have hW_sub : W ⊆ D.verts := by
        rw [← hExec.2, leafSet_node]; exact Finset.subset_union_left
      have hCompl : D.verts \ W = leafSet r := by
        rw [← hExec.2, leafSet_node]
        ext z
        simp only [W, Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hzL | hzR, hnzL⟩
          · exact absurd hzL hnzL
          · exact hzR
        · intro hzR
          exact ⟨Or.inr hzR, fun hzL =>
            hnd.2.2 z (List.mem_toFinset.mp hzL) z (List.mem_toFinset.mp hzR) rfl⟩
      have hConnW : D.IsConnectedSub W :=
        isConnectedSub_of_isAdjacentTree D l hW_sub hAdj.2.1
      have hConnC : D.IsConnectedSub (D.verts \ W) := by
        rw [hCompl]
        exact isConnectedSub_of_isAdjacentTree D r
          (by rw [← hExec.2, leafSet_node]; exact Finset.subset_union_right) hAdj.2.2
      have hSubTreeLe : ∀ (S : Finset Nat) (t : BTree Nat),
          S ⊆ D.verts → S.Nonempty → t.leaves.Nodup → leafSet t = S →
            (D.inducedNet S).netCost ≤ D.treeCost t := by
        intro S t hS hSne hNdS hLS
        have hExS : (D.inducedNet S).IsExecTree t := by
          refine ⟨hNdS, ?_⟩
          rw [D.inducedNet_verts_of_sub hS hSne, hLS]
        have h1 := ((D.inducedNet S).exists_minCost_execTree
          (inducedNet_verts_nonempty_of_sub D hS hSne)
          (D.isLoopless_inducedNet hLoop S)).1 t hExS
        rwa [treeCost_inducedNet_eq D hS hSne t (hLS ▸ Finset.Subset.refl _)] at h1
      have hLeW : (D.inducedNet W).netCost ≤ D.treeCost l :=
        hSubTreeLe W l hW_sub hConnW.1 hnd.1 rfl
      have hLeC : (D.inducedNet (D.verts \ W)).netCost ≤ D.treeCost r :=
        hSubTreeLe (D.verts \ W) r Finset.sdiff_subset hConnC.1 hnd.2.1 hCompl.symm
      refine ⟨W, hConnW, hConnC, le_antisymm (hUpper W hW_sub hConnW.1 hConnC.1) ?_⟩
      have hTreeRoot : D.treeCost (.node l r) =
          max (J.modeVol (D.subBoundary W ∪ D.subBoundary (D.verts \ W)))
            (max (D.treeCost l) (D.treeCost r)) := by
        dsimp only [HyperTensorNet.treeCost, HyperTensorNet.treeStepModes]
        rw [← hCompl]
      rw [← hCostEq, hTreeRoot]
      exact max_le_max_left (J.modeVol (D.subBoundary W ∪ D.subBoundary (D.verts \ W)))
        (max_le_max hLeW hLeC)

/-! ## Section 5: Auxiliary Mode-Universe Extension (`ModeTyping.extendNat`) -/

/-- Extend a base `ModeTyping M` with `Nat`-indexed internal auxiliary modes of lengths `auxLen`. -/
def ModeTyping.extendNat {M : Type} (J : ModeTyping M) (auxLen : Nat → Nat)
    (hAux : ∀ m : Nat, 1 ≤ auxLen m) : ModeTyping (M ⊕ Nat) where
  len := fun
    | .inl e => J.len e
    | .inr m => auxLen m
  len_pos := fun
    | .inl e => J.len_pos e
    | .inr m => hAux m


end PNP.AKK19HypergraphTensorNetworkCore
