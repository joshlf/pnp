/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AKK19BranchwidthEvalHelpersCore

/-!
# AKK '19 Module 2C-2: Parametric Branchwidth Homomorphism Contraction (`arXiv Lemma 5.6`, `[P2-AKK19-E5]`)

This module completes the inductive branch-decomposition tensor-network contraction algorithm for
hypergraph homomorphism-counting forms over arbitrary commutative rings `[CommRing R]`, following
Section 5.3 of:

- **Per Austrin, Petteri Kaski, & Kaie Kubjas**, *"Tensor Network Complexity of Multilinear Maps"*,
  *10th Innovations in Theoretical Computer Science Conference (ITCS 2019)*, LIPIcs Vol. 124,
  Art. 7, pp. 7:1–7:21 (2019), `https://doi.org/10.4230/LIPIcs.ITCS.2019.7`; full version
  `arXiv:1712.09630v3` (2018), `https://doi.org/10.48550/arXiv.1712.09630`.

## Main Verified Results (Zero Black-Boxes, Zero `Spec`s)

1. **Parametric Branchwidth Homomorphism Contraction (`arXiv Lemma 5.6`, `[P2-AKK19-E5]`):**
   - `homCount_kroneckerPow_cost_le_of_branchDecomp`: for every finite hypergraph `P`
     (`1 ≤ P.numE`) with branch decomposition `bd : BranchDecomp P` of width `≤ w`, every
     `[CommRing R]`, every rank-`d` matrix-multiplication bilinear decomposition
     `B : BilinearDecomp R (matMulTensor R q q q) d` (`2 ≤ q`, `q^2 ≤ d`), and every `k ≥ 1`,
     there exists `C_int` with `C_int^2 ≤ d^(w * k)` such that
     `((homCountMap R P q _).kroneckerPow k).mapCost ≤ max (d * max_{e ∈ E(P)} (q^k)^{|e|}) (d * C_int)`.
   - `homCount_kroneckerPow_cost_le_strassen`: explicit Strassen `(2, 7)` instantiation over every
     `[CommRing R]` (`0` Coppersmith–Winograd black-box).
2. **`[P2-AKK19-E5]` Leaf Hyperedge Arity Guard Indispensability Witness:**
   - `leafDominanceHypergraph` & `leafDominanceHypergraph_witness`: 7-vertex, 2-hyperedge 4-uniform
     hypergraph `P_leaf` with `bw(P_leaf) ≤ 1` and `max |e| = 4`, proving
     `16 ≤ (homCountMap R leafDominanceHypergraph 2 _).mapCost` while `7 < 16` and `2^3 < 16`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.AKK19BranchwidthHomomorphismContractionCore

open scoped BigOperators
open PNP.GraphBranchWidthAndTreeWidthCore
open PNP.HK71BilinearTensorRankCore
open PNP.AKK19HypergraphTensorNetworkCore
open PNP.AKK19SocketedMultilinearNetworkCore
open PNP.AKK19ParametricMatMulYatesRyserCore
open PNP.AKK19ComposableTensorNetworkCore
open PNP.AKK19BranchwidthEvalHelpersCore

/-! ## Section 1: Internal-Node Context & Staged Cost Bounds (`Stages A–D`) -/

/-- Bundled internal-node geometry for the staged cost verification (`Stages A–D`). -/
private structure HomNodeCtx {R : Type} [CommRing R] (P : FiniteHypergraph) {q d : Nat}
    (hq1 : 1 ≤ q) (hd : q * q ≤ d) (hd1 : 1 ≤ d) (w : Nat) where
  l : BTree (Fin P.numE)
  r : BTree (Fin P.numE)
  hDisjLR : ∀ e : Fin P.numE, e ∈ l.leaves → e ∈ r.leaves → False
  v0 : Nat
  m0 : Nat
  v1 : Nat
  m1 : Nat
  cutMode : Fin P.numV → Nat
  cutMode_l : Fin P.numV → Nat
  cutMode_r : Fin P.numV → Nat
  m : Nat
  vx : Fin m → Fin P.numV
  vy : Fin m → Fin P.numV
  vz : Fin m → Fin P.numV
  rM : Fin m → Nat
  xLM : Fin m → Nat
  yLM : Fin m → Nat
  yRM : Fin m → Nat
  zRM : Fin m → Nat
  shYZ : Fin P.numV → Nat
  L : HomSubNet (R := R) P hq1 hd1 w l v1 m1 cutMode_l
  Rnet : HomSubNet (R := R) P hq1 hd1 w r L.v1 L.m1 cutMode_r
  core_mm : HyperTensorNet R ((homModeTyping P q hq1).extendNat (homAuxLen q d) (homAuxLen_pos hq1 hd1))
  core : HyperTensorNet R ((homModeTyping P q hq1).extendNat (homAuxLen q d) (homAuxLen_pos hq1 hd1))
  hv1Eq : v1 = v0 + 3 * m
  hm0' : m0 ≤ m1
  hCutEven : ∀ v ∈ (cutBoundary P (l.leaves ++ r.leaves)).toFinset, cutMode v % 2 = 0
  hCutLt : ∀ v ∈ (cutBoundary P (l.leaves ++ r.leaves)).toFinset, cutMode v < m0
  hCutLLt : ∀ v ∈ (cutBoundary P l.leaves).toFinset, cutMode_l v < m1
  hCutRLt : ∀ v ∈ (cutBoundary P r.leaves).toFinset, cutMode_r v < m1
  hCutLEven : ∀ v ∈ (cutBoundary P l.leaves).toFinset, cutMode_l v % 2 = 0
  hCutREven : ∀ v ∈ (cutBoundary P r.leaves).toFinset, cutMode_r v % 2 = 0
  hvxMem : ∀ i : Fin m, vx i ∈ ((cutBoundary P (l.leaves ++ r.leaves)).toFinset ∩
    (cutBoundary P l.leaves).toFinset) \ (cutBoundary P r.leaves).toFinset
  hvyMem : ∀ i : Fin m, vy i ∈ ((cutBoundary P l.leaves).toFinset ∩
    (cutBoundary P r.leaves).toFinset) \ (cutBoundary P (l.leaves ++ r.leaves)).toFinset
  hvzMem : ∀ i : Fin m, vz i ∈ ((cutBoundary P (l.leaves ++ r.leaves)).toFinset ∩
    (cutBoundary P r.leaves).toFinset) \ (cutBoundary P l.leaves).toFinset
  hvxInj : Function.Injective vx
  hvyInj : Function.Injective vy
  hvzInj : Function.Injective vz
  hCutL_vx : ∀ i, cutMode_l (vx i) = xLM i
  hCutL_vy : ∀ i, cutMode_l (vy i) = yLM i
  hCutL_rem : ∀ v ∈ ((cutBoundary P l.leaves).toFinset ∩ (cutBoundary P r.leaves).toFinset) \
    (cutBoundary P (l.leaves ++ r.leaves)).toFinset, (∀ i, vy i ≠ v) → cutMode_l v = shYZ v
  hCutL_keep : ∀ v ∈ (cutBoundary P l.leaves).toFinset,
    v ∉ ((cutBoundary P l.leaves).toFinset ∩ (cutBoundary P r.leaves).toFinset) \
      (cutBoundary P (l.leaves ++ r.leaves)).toFinset →
    (∀ i, vx i ≠ v) → cutMode_l v = cutMode v
  hCutR_vy : ∀ i, cutMode_r (vy i) = yRM i
  hCutR_vz : ∀ i, cutMode_r (vz i) = zRM i
  hCutR_rem : ∀ v ∈ ((cutBoundary P l.leaves).toFinset ∩ (cutBoundary P r.leaves).toFinset) \
    (cutBoundary P (l.leaves ++ r.leaves)).toFinset, (∀ i, vy i ≠ v) → cutMode_r v = shYZ v
  hCutR_keep : ∀ v ∈ (cutBoundary P r.leaves).toFinset,
    v ∉ ((cutBoundary P l.leaves).toFinset ∩ (cutBoundary P r.leaves).toFinset) \
      (cutBoundary P (l.leaves ++ r.leaves)).toFinset →
    (∀ i, vz i ≠ v) → cutMode_r v = cutMode v
  hRMOdd : ∀ i, rM i % 2 = 1 ∧ m0 ≤ rM i ∧ rM i < m1
  hRMInj : Function.Injective rM
  hSplitEven : ∀ i, xLM i % 2 = 0 ∧ yLM i % 2 = 0 ∧ yRM i % 2 = 0 ∧ zRM i % 2 = 0
  hSplitBnd : ∀ i, (m0 ≤ xLM i ∧ xLM i < m1) ∧ (m0 ≤ yLM i ∧ yLM i < m1) ∧
    (m0 ≤ yRM i ∧ yRM i < m1) ∧ (m0 ≤ zRM i ∧ zRM i < m1)
  hSplitInj : Function.Injective xLM ∧ Function.Injective yLM ∧
    Function.Injective yRM ∧ Function.Injective zRM
  hSplitDisj : ∀ i j : Fin m,
    xLM i ≠ yLM j ∧ xLM i ≠ yRM j ∧ xLM i ≠ zRM j ∧
    yLM i ≠ yRM j ∧ yLM i ≠ zRM j ∧ yRM i ≠ zRM j
  hShSpec : ∀ v : Fin P.numV, shYZ v % 2 = 0 ∧ m0 ≤ shYZ v ∧ shYZ v < m1 ∧
    ∀ i : Fin m, shYZ v ≠ xLM i ∧ shYZ v ≠ yLM i ∧ shYZ v ≠ yRM i ∧ shYZ v ≠ zRM i
  hVMM : core_mm.verts = Finset.Ico v0 (v0 + 3 * m)
  hIncMM : ∀ i : Fin m,
    core_mm.inc (v0 + 3 * i.1) = {Sum.inr (xLM i), Sum.inr (yLM i), Sum.inr (rM i)} ∧
    core_mm.inc (v0 + 3 * i.1 + 1) = {Sum.inr (yRM i), Sum.inr (zRM i), Sum.inr (rM i)} ∧
    core_mm.inc (v0 + 3 * i.1 + 2) = {Sum.inr (cutMode (vx i)), Sum.inr (cutMode (vz i)), Sum.inr (rM i)}
  hCoreV : core.verts = (L.core.verts ∪ Rnet.core.verts) ∪ core_mm.verts
  hCoreM : core.modes = (L.core.modes ∪ Rnet.core.modes) ∪ core_mm.modes
  hCoreB : core.boundary = (l.leaves ++ r.leaves).toFinset.biUnion (fun e => embedModes (homEdgeSocket P e)) ∪
    (cutBoundary P (l.leaves ++ r.leaves)).toFinset.image
      (fun v => (Sum.inr (cutMode v) : (Fin P.numE × Fin P.numV) ⊕ Nat))
  hCoreIncL : ∀ u ∈ L.core.verts, core.inc u = L.core.inc u
  hCoreIncR : ∀ u ∈ Rnet.core.verts, core.inc u = Rnet.core.inc u
  hCoreIncMM : ∀ u ∈ core_mm.verts, core.inc u = core_mm.inc u
  hCardY : (((cutBoundary P (l.leaves ++ r.leaves)).toFinset ∩ (cutBoundary P l.leaves).toFinset) \
    (cutBoundary P r.leaves).toFinset).card +
    (((cutBoundary P l.leaves).toFinset ∩ (cutBoundary P r.leaves).toFinset) \
      (cutBoundary P (l.leaves ++ r.leaves)).toFinset).card +
    ((cutBoundary P (l.leaves ++ r.leaves)).toFinset ∩ (cutBoundary P l.leaves).toFinset ∩
      (cutBoundary P r.leaves).toFinset).card ≤ w
  hCardZ : (((cutBoundary P l.leaves).toFinset ∩ (cutBoundary P r.leaves).toFinset) \
      (cutBoundary P (l.leaves ++ r.leaves)).toFinset).card +
    (((cutBoundary P (l.leaves ++ r.leaves)).toFinset ∩ (cutBoundary P r.leaves).toFinset) \
      (cutBoundary P l.leaves).toFinset).card +
    ((cutBoundary P (l.leaves ++ r.leaves)).toFinset ∩ (cutBoundary P l.leaves).toFinset ∩
      (cutBoundary P r.leaves).toFinset).card ≤ w
  hCardX : (((cutBoundary P (l.leaves ++ r.leaves)).toFinset ∩ (cutBoundary P l.leaves).toFinset) \
    (cutBoundary P r.leaves).toFinset).card +
    (((cutBoundary P (l.leaves ++ r.leaves)).toFinset ∩ (cutBoundary P r.leaves).toFinset) \
      (cutBoundary P l.leaves).toFinset).card +
    ((cutBoundary P (l.leaves ++ r.leaves)).toFinset ∩ (cutBoundary P l.leaves).toFinset ∩
      (cutBoundary P r.leaves).toFinset).card ≤ w
  hmEq : m = min (((cutBoundary P (l.leaves ++ r.leaves)).toFinset ∩ (cutBoundary P l.leaves).toFinset) \
    (cutBoundary P r.leaves).toFinset).card
    (min (((cutBoundary P l.leaves).toFinset ∩ (cutBoundary P r.leaves).toFinset) \
      (cutBoundary P (l.leaves ++ r.leaves)).toFinset).card
      (((cutBoundary P (l.leaves ++ r.leaves)).toFinset ∩ (cutBoundary P r.leaves).toFinset) \
        (cutBoundary P l.leaves).toFinset).card)

/-- Bundled ambient-network embedding hypotheses for `HomNodeCtx`. -/
private structure HomAmbientCtx {R : Type} [CommRing R] {P : FiniteHypergraph} {q d w : Nat}
    {hq1 : 1 ≤ q} {hd : q * q ≤ d} {hd1 : 1 ≤ d} (ctx : HomNodeCtx (R := R) P hq1 hd hd1 w) where
  D : HyperTensorNet R ((homModeTyping P q hq1).extendNat (homAuxLen q d) (homAuxLen_pos hq1 hd1))
  sockId : Fin P.numE → Nat
  sockSet : Finset Nat
  hS : ∀ e ∈ ctx.l.leaves ++ ctx.r.leaves, sockId e ∈ D.verts ∧ D.inc (sockId e) = embedModes (homEdgeSocket P e)
  hC : ∀ u ∈ ctx.core.verts, u ∈ D.verts ∧ D.inc u = ctx.core.inc u
  hSInj : ∀ e₁ ∈ ctx.l.leaves ++ ctx.r.leaves, ∀ e₂ ∈ ctx.l.leaves ++ ctx.r.leaves, sockId e₁ = sockId e₂ → e₁ = e₂
  hDisj : ∀ e ∈ ctx.l.leaves ++ ctx.r.leaves, ∀ u ∈ ctx.core.verts, sockId e ≠ u
  hCNS : ∀ u ∈ ctx.core.verts, u ∉ sockSet
  hSS : ∀ e ∈ ctx.l.leaves ++ ctx.r.leaves, sockId e ∈ sockSet
  hBA : ∀ v ∈ (cutBoundary P (ctx.l.leaves ++ ctx.r.leaves)).toFinset,
    Sum.inr (ctx.cutMode v) ∈ D.boundary ∨
    ∃ z ∈ D.verts \ (ctx.core.verts ∪ (ctx.l.leaves ++ ctx.r.leaves).toFinset.image sockId),
      Sum.inr (ctx.cutMode v) ∈ D.inc z
  hIC : ∀ m0m ∈ ctx.core.modes,
    m0m ∉ (cutBoundary P (ctx.l.leaves ++ ctx.r.leaves)).toFinset.image
      (fun v => (Sum.inr (ctx.cutMode v) : (Fin P.numE × Fin P.numV) ⊕ Nat)) →
    m0m ∉ D.boundary ∧
    ∀ z ∈ D.verts \ (ctx.core.verts ∪ (ctx.l.leaves ++ ctx.r.leaves).toFinset.image sockId), m0m ∉ D.inc z

/-- Vertex-partition, incidence, and mode-exclusion facts shared across `Stages A–D`. -/
private theorem homNode_ctx_basic {R : Type} [CommRing R] {P : FiniteHypergraph} {q d w : Nat}
    {hq1 : 1 ≤ q} {hd : q * q ≤ d} {hd1 : 1 ≤ d}
    (ctx : HomNodeCtx (R := R) P hq1 hd hd1 w) (amb : HomAmbientCtx ctx) :
    let V_L := ctx.L.core.verts ∪ ctx.l.leaves.toFinset.image amb.sockId
    let V_R := ctx.Rnet.core.verts ∪ ctx.r.leaves.toFinset.image amb.sockId
    let VAll := ctx.core.verts ∪ (ctx.l.leaves ++ ctx.r.leaves).toFinset.image amb.sockId
    VAll = (V_L ∪ V_R) ∪ ctx.core_mm.verts ∧
    Disjoint V_L V_R ∧ Disjoint V_L ctx.core_mm.verts ∧ Disjoint V_R ctx.core_mm.verts ∧
    (∀ z ∈ ctx.L.core.verts, amb.D.inc z = ctx.L.core.inc z) ∧
    (∀ z ∈ ctx.Rnet.core.verts, amb.D.inc z = ctx.Rnet.core.inc z) ∧
    (∀ z ∈ ctx.core_mm.verts, amb.D.inc z = ctx.core_mm.inc z) ∧
    (∀ i : Fin ctx.m,
      ctx.v0 + 3 * i.1 ∈ ctx.core_mm.verts ∧
      ctx.v0 + 3 * i.1 + 1 ∈ ctx.core_mm.verts ∧
      ctx.v0 + 3 * i.1 + 2 ∈ ctx.core_mm.verts) ∧
    (∀ z ∈ ctx.core_mm.verts, ∀ n : Nat, Sum.inr n ∈ ctx.core_mm.inc z →
      ∃ i : Fin ctx.m, n = ctx.xLM i ∨ n = ctx.yLM i ∨ n = ctx.yRM i ∨ n = ctx.zRM i ∨
        n = ctx.rM i ∨ n = ctx.cutMode (ctx.vx i) ∨ n = ctx.cutMode (ctx.vz i)) ∧
    (∀ (n : Nat) (e : Fin P.numE), e ∈ ctx.l.leaves ++ ctx.r.leaves →
      (Sum.inr n : (Fin P.numE × Fin P.numV) ⊕ Nat) ∉ amb.D.inc (amb.sockId e)) ∧
    (∀ n : Nat, ctx.m0 ≤ n →
      (Sum.inr n : (Fin P.numE × Fin P.numV) ⊕ Nat) ∉
        (cutBoundary P (ctx.l.leaves ++ ctx.r.leaves)).toFinset.image
          (fun v => (Sum.inr (ctx.cutMode v) : (Fin P.numE × Fin P.numV) ⊕ Nat))) ∧
    (∀ z ∈ ctx.core_mm.verts, ∀ n : Nat, ctx.m1 ≤ n →
      (Sum.inr n : (Fin P.numE × Fin P.numV) ⊕ Nat) ∉ ctx.core_mm.inc z) := by
  intro V_L V_R VAll
  have hVAllEq : VAll = (V_L ∪ V_R) ∪ ctx.core_mm.verts := by
    dsimp only [VAll, V_L, V_R]
    rw [ctx.hCoreV, List.toFinset_append, Finset.image_union]
    ext z; simp only [Finset.mem_union]; tauto
  have hDisjLR_V : Disjoint V_L V_R := by
    refine Finset.disjoint_left.mpr fun z h1 h2 => ?_
    rcases Finset.mem_union.mp h1 with hL | hSL <;> rcases Finset.mem_union.mp h2 with hR | hSR
    · have := Finset.mem_Ico.mp (ctx.L.hVSub hL)
      have := Finset.mem_Ico.mp (ctx.Rnet.hVSub hR); omega
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hSR
      exact amb.hDisj e (List.mem_append_right _ (List.mem_toFinset.mp he)) _
        (ctx.hCoreV ▸ Finset.mem_union_left _ (Finset.mem_union_left _ hL)) rfl
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hSL
      exact amb.hDisj e (List.mem_append_left _ (List.mem_toFinset.mp he)) _
        (ctx.hCoreV ▸ Finset.mem_union_left _ (Finset.mem_union_right _ hR)) rfl
    · obtain ⟨e₁, he1, rfl⟩ := Finset.mem_image.mp hSL
      obtain ⟨e₂, he2, hEq⟩ := Finset.mem_image.mp hSR
      have heEq := amb.hSInj e₂ (List.mem_append_right _ (List.mem_toFinset.mp he2))
        e₁ (List.mem_append_left _ (List.mem_toFinset.mp he1)) hEq
      exact ctx.hDisjLR e₁ (List.mem_toFinset.mp he1) (heEq ▸ List.mem_toFinset.mp he2)
  have hDisjLMM : Disjoint V_L ctx.core_mm.verts := by
    refine Finset.disjoint_left.mpr fun z h1 h2 => ?_
    rw [ctx.hVMM, Finset.mem_Ico] at h2
    rcases Finset.mem_union.mp h1 with hL | hSL
    · have := Finset.mem_Ico.mp (ctx.L.hVSub hL); have := ctx.hv1Eq; omega
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hSL
      exact amb.hDisj e (List.mem_append_left _ (List.mem_toFinset.mp he)) _
        (ctx.hCoreV ▸ Finset.mem_union_right _ (ctx.hVMM ▸ Finset.mem_Ico.mpr h2)) rfl
  have hDisjRMM : Disjoint V_R ctx.core_mm.verts := by
    refine Finset.disjoint_left.mpr fun z h1 h2 => ?_
    rw [ctx.hVMM, Finset.mem_Ico] at h2
    rcases Finset.mem_union.mp h1 with hR | hSR
    · have := Finset.mem_Ico.mp (ctx.Rnet.hVSub hR); have := ctx.L.hv01; have := ctx.hv1Eq; omega
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hSR
      exact amb.hDisj e (List.mem_append_right _ (List.mem_toFinset.mp he)) _
        (ctx.hCoreV ▸ Finset.mem_union_right _ (ctx.hVMM ▸ Finset.mem_Ico.mpr h2)) rfl
  have hMM_inV : ∀ i : Fin ctx.m,
      ctx.v0 + 3 * i.1 ∈ ctx.core_mm.verts ∧
      ctx.v0 + 3 * i.1 + 1 ∈ ctx.core_mm.verts ∧
      ctx.v0 + 3 * i.1 + 2 ∈ ctx.core_mm.verts := fun i => by
    have := i.2; rw [ctx.hVMM]
    exact ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
      Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩
  have hMM_notInr : ∀ z ∈ ctx.core_mm.verts, ∀ n : Nat, Sum.inr n ∈ ctx.core_mm.inc z →
      ∃ i : Fin ctx.m, n = ctx.xLM i ∨ n = ctx.yLM i ∨ n = ctx.yRM i ∨ n = ctx.zRM i ∨
        n = ctx.rM i ∨ n = ctx.cutMode (ctx.vx i) ∨ n = ctx.cutMode (ctx.vz i) := by
    intro z hz n hn
    rw [ctx.hVMM, Finset.mem_Ico] at hz
    let i : Fin ctx.m := ⟨(z - ctx.v0) / 3, by omega⟩
    have hMod : (z - ctx.v0) % 3 = 0 ∨ (z - ctx.v0) % 3 = 1 ∨ (z - ctx.v0) % 3 = 2 := by omega
    rcases hMod with h0 | h1 | h2
    · have hzEq : z = ctx.v0 + 3 * i.1 := by dsimp [i]; omega
      rw [hzEq, (ctx.hIncMM i).1] at hn; simp only [Finset.mem_insert, Finset.mem_singleton] at hn
      rcases hn with h | h | h
      · exact ⟨i, Or.inl (Sum.inr.inj h)⟩
      · exact ⟨i, Or.inr (Or.inl (Sum.inr.inj h))⟩
      · exact ⟨i, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Sum.inr.inj h)))))⟩
    · have hzEq : z = ctx.v0 + 3 * i.1 + 1 := by dsimp [i]; omega
      rw [hzEq, (ctx.hIncMM i).2.1] at hn; simp only [Finset.mem_insert, Finset.mem_singleton] at hn
      rcases hn with h | h | h
      · exact ⟨i, Or.inr (Or.inr (Or.inl (Sum.inr.inj h)))⟩
      · exact ⟨i, Or.inr (Or.inr (Or.inr (Or.inl (Sum.inr.inj h))))⟩
      · exact ⟨i, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Sum.inr.inj h)))))⟩
    · have hzEq : z = ctx.v0 + 3 * i.1 + 2 := by dsimp [i]; omega
      rw [hzEq, (ctx.hIncMM i).2.2] at hn; simp only [Finset.mem_insert, Finset.mem_singleton] at hn
      rcases hn with h | h | h
      · exact ⟨i, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Sum.inr.inj h))))))⟩
      · exact ⟨i, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Sum.inr.inj h))))))⟩
      · exact ⟨i, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Sum.inr.inj h)))))⟩
  refine ⟨hVAllEq, hDisjLR_V, hDisjLMM, hDisjRMM,
    fun z hz => (amb.hC z (ctx.hCoreV ▸ Finset.mem_union_left _ (Finset.mem_union_left _ hz))).2.trans
      (ctx.hCoreIncL z hz),
    fun z hz => (amb.hC z (ctx.hCoreV ▸ Finset.mem_union_left _ (Finset.mem_union_right _ hz))).2.trans
      (ctx.hCoreIncR z hz),
    fun z hz => (amb.hC z (ctx.hCoreV ▸ Finset.mem_union_right _ hz)).2.trans (ctx.hCoreIncMM z hz),
    hMM_inV, hMM_notInr, ?_, ?_, ?_⟩
  · intro n e he h
    rw [(amb.hS e he).2] at h; obtain ⟨_, _, hEq⟩ := Finset.mem_map.mp h; cases hEq
  · intro n hn h; obtain ⟨v, hvx, hEq⟩ := Finset.mem_image.mp h
    have := ctx.hCutLt v hvx; have := Sum.inr.inj hEq; omega
  · intro z hz n hn h
    obtain ⟨i, hi⟩ := hMM_notInr z hz n h
    have := ctx.hm0'
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have := (ctx.hSplitBnd i).1.2; omega
    · have := (ctx.hSplitBnd i).2.1.2; omega
    · have := (ctx.hSplitBnd i).2.2.1.2; omega
    · have := (ctx.hSplitBnd i).2.2.2.2; omega
    · have := (ctx.hRMOdd i).2.2; omega
    · have := ctx.hCutLt _ (Finset.mem_inter.mp (Finset.mem_sdiff.mp (ctx.hvxMem i)).1).1; omega
    · have := ctx.hCutLt _ (Finset.mem_inter.mp (Finset.mem_sdiff.mp (ctx.hvzMem i)).1).1; omega

/-- Helper discharging `ctx.L.hCost` inside ambient `amb.D`. -/
private theorem homNode_cost_applyL {R : Type} [CommRing R] {P : FiniteHypergraph} {q d w : Nat}
    {hq1 : 1 ≤ q} {hd : q * q ≤ d} {hd1 : 1 ≤ d}
    (ctx : HomNodeCtx (R := R) P hq1 hd hd1 w) (amb : HomAmbientCtx ctx) :
    let M_leaf := Finset.univ.sup (fun e' : Fin P.numE => q ^ (P.incVerts e').length)
    let TL := btreeMap (Sum.elim id amb.sockId) ctx.L.T_core
    amb.D.subBoundary (leafSet TL) =
      (cutBoundary P ctx.l.leaves).toFinset.image (fun v => Sum.inr (ctx.cutMode_l v)) ∧
    amb.D.amortizedCost amb.sockSet TL ≤ max M_leaf ctx.L.M_int ∧
    amb.D.treeCost TL ≤ d * max M_leaf ctx.L.M_int := by
  obtain ⟨hVAllEq, hDisjLR_V, hDisjLMM, _, hIncD_L, hIncD_R, hIncD_MM, hMM_inV, _,
    hNotInSock, hNotCutX, hNotInMM_of_ge⟩ := homNode_ctx_basic ctx amb
  obtain ⟨hPartX, hPartY, _, _, _, _, _, _, _⟩ := cut_three_way_partition P ctx.l.leaves ctx.r.leaves ctx.hDisjLR
  have hSubVL : ctx.L.core.verts ∪ ctx.l.leaves.toFinset.image amb.sockId ⊆
      ctx.core.verts ∪ (ctx.l.leaves ++ ctx.r.leaves).toFinset.image amb.sockId := by
    rw [hVAllEq]; exact Finset.subset_union_left.trans Finset.subset_union_left
  exact ctx.L.hCost amb.D amb.sockId amb.sockSet
    (fun e he => amb.hS e (List.mem_append_left _ he))
    (fun u hu => ⟨(amb.hC u (ctx.hCoreV ▸ Finset.mem_union_left _ (Finset.mem_union_left _ hu))).1, hIncD_L u hu⟩)
    (fun e₁ h1 e₂ h2 h => amb.hSInj e₁ (List.mem_append_left _ h1) e₂ (List.mem_append_left _ h2) h)
    (fun e he u hu => amb.hDisj e (List.mem_append_left _ he) u
      (ctx.hCoreV ▸ Finset.mem_union_left _ (Finset.mem_union_left _ hu)))
    (fun u hu => amb.hCNS u (ctx.hCoreV ▸ Finset.mem_union_left _ (Finset.mem_union_left _ hu)))
    (fun e he => amb.hSS e (List.mem_append_left _ he))
    (fun v hvy => by
      by_cases h1 : ∃ i : Fin ctx.m, ctx.vx i = v
      · obtain ⟨i, rfl⟩ := h1
        refine Or.inr ⟨ctx.v0 + 3 * i.1, Finset.mem_sdiff.mpr
          ⟨(amb.hC _ (ctx.hCoreV ▸ Finset.mem_union_right _ (hMM_inV i).1)).1,
           Finset.disjoint_right.mp hDisjLMM (hMM_inV i).1⟩, ?_⟩
        rw [hIncD_MM _ (hMM_inV i).1, (ctx.hIncMM i).1, ctx.hCutL_vx i]; simp
      · by_cases h2 : ∃ i : Fin ctx.m, ctx.vy i = v
        · obtain ⟨i, rfl⟩ := h2
          refine Or.inr ⟨ctx.v0 + 3 * i.1, Finset.mem_sdiff.mpr
            ⟨(amb.hC _ (ctx.hCoreV ▸ Finset.mem_union_right _ (hMM_inV i).1)).1,
             Finset.disjoint_right.mp hDisjLMM (hMM_inV i).1⟩, ?_⟩
          rw [hIncD_MM _ (hMM_inV i).1, (ctx.hIncMM i).1, ctx.hCutL_vy i]; simp
        · by_cases h3 : v ∈ ((cutBoundary P ctx.l.leaves).toFinset ∩ (cutBoundary P ctx.r.leaves).toFinset) \
              (cutBoundary P (ctx.l.leaves ++ ctx.r.leaves)).toFinset
          · have hvz : v ∈ (cutBoundary P ctx.r.leaves).toFinset :=
              (Finset.mem_inter.mp (Finset.mem_sdiff.mp h3).1).2
            have hEqR : ctx.cutMode_l v = ctx.cutMode_r v :=
              (ctx.hCutL_rem v h3 (fun i hi => h2 ⟨i, hi⟩)).trans (ctx.hCutR_rem v h3 (fun i hi => h2 ⟨i, hi⟩)).symm
            have hInRM : (Sum.inr (ctx.cutMode_l v) : (Fin P.numE × Fin P.numV) ⊕ Nat) ∈ ctx.Rnet.core.modes := by
              rw [hEqR]
              exact ctx.Rnet.core.boundary_sub
                (ctx.Rnet.hB.symm ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hvz))
            obtain ⟨z, hzR, hIncZ⟩ := ctx.Rnet.core.nondegenerate _ hInRM
            refine Or.inr ⟨z, Finset.mem_sdiff.mpr
              ⟨(amb.hC z (ctx.hCoreV ▸ Finset.mem_union_left _ (Finset.mem_union_right _ hzR))).1,
               Finset.disjoint_right.mp hDisjLR_V (Finset.mem_union_left _ hzR)⟩, ?_⟩
            rw [hIncD_R z hzR]; exact hIncZ
          · have hvx : v ∈ (cutBoundary P (ctx.l.leaves ++ ctx.r.leaves)).toFinset := by
              rw [hPartY] at hvy; rw [hPartX]
              rcases Finset.mem_union.mp hvy with h12 | h3'
              · rcases Finset.mem_union.mp h12 with h1' | h2'
                · exact Finset.mem_union_left _ (Finset.mem_union_left _ h1')
                · exact False.elim (h3 h2')
              · exact Finset.mem_union_right _ h3'
            rw [ctx.hCutL_keep v hvy h3 (fun i hi => h1 ⟨i, hi⟩)]
            rcases amb.hBA v hvx with hDB | ⟨z, hzDiff, hIncZ⟩
            · exact Or.inl hDB
            · exact Or.inr ⟨z, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hzDiff).1,
                fun h => (Finset.mem_sdiff.mp hzDiff).2 (hSubVL h)⟩, hIncZ⟩)
    (fun m0m hmL hmNC => by
      have hmC : m0m ∈ ctx.core.modes := ctx.hCoreM ▸ Finset.mem_union_left _ (Finset.mem_union_left _ hmL)
      cases m0m with
      | inl p =>
          obtain ⟨hpL, _⟩ := ctx.L.hInlM p hmL
          have hNCX : (Sum.inl p : (Fin P.numE × Fin P.numV) ⊕ Nat) ∉
              (cutBoundary P (ctx.l.leaves ++ ctx.r.leaves)).toFinset.image
                (fun v => (Sum.inr (ctx.cutMode v) : (Fin P.numE × Fin P.numV) ⊕ Nat)) := by
            intro h; obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp h; cases hEq
          have hOut := amb.hIC _ hmC hNCX
          refine ⟨hOut.1, fun z hzDiff => ?_⟩
          obtain ⟨hzV, hzNL⟩ := Finset.mem_sdiff.mp hzDiff
          by_cases hzAll : z ∈ ctx.core.verts ∪ (ctx.l.leaves ++ ctx.r.leaves).toFinset.image amb.sockId
          · rw [hVAllEq] at hzAll
            rcases Finset.mem_union.mp hzAll with hzLR | hzMM
            · rcases Finset.mem_union.mp hzLR with hzL | hzR
              · exact False.elim (hzNL hzL)
              · rcases Finset.mem_union.mp hzR with hzRC | hzRS
                · rw [hIncD_R z hzRC]; intro h
                  exact ctx.hDisjLR p.1 hpL (ctx.Rnet.hInlM p (ctx.Rnet.core.inc_sub z hzRC h)).1
                · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hzRS
                  rw [(amb.hS e (List.mem_append_right _ (List.mem_toFinset.mp he))).2]
                  intro h; obtain ⟨p', hp', hEq⟩ := Finset.mem_map.mp h
                  have hpEq : p' = p := Sum.inl.inj hEq
                  exact ctx.hDisjLR p.1 hpL (((mem_homEdgeSocket P e p).mp (hpEq ▸ hp')).1 ▸ List.mem_toFinset.mp he)
            · rw [hIncD_MM z hzMM]; intro h
              rw [ctx.hVMM, Finset.mem_Ico] at hzMM
              let i : Fin ctx.m := ⟨(z - ctx.v0) / 3, by omega⟩
              have hMod : (z - ctx.v0) % 3 = 0 ∨ (z - ctx.v0) % 3 = 1 ∨ (z - ctx.v0) % 3 = 2 := by omega
              rcases hMod with h0 | h1 | h2
              · have hzEq : z = ctx.v0 + 3 * i.1 := by dsimp [i]; omega
                rw [hzEq, (ctx.hIncMM i).1] at h; simp at h
              · have hzEq : z = ctx.v0 + 3 * i.1 + 1 := by dsimp [i]; omega
                rw [hzEq, (ctx.hIncMM i).2.1] at h; simp at h
              · have hzEq : z = ctx.v0 + 3 * i.1 + 2 := by dsimp [i]; omega
                rw [hzEq, (ctx.hIncMM i).2.2] at h; simp at h
          · exact hOut.2 z (Finset.mem_sdiff.mpr ⟨hzV, hzAll⟩)
      | inr n =>
          have hnIco : n ∈ Finset.Ico ctx.m1 ctx.L.m1 := by
            rcases ctx.L.hInrM n hmL with ⟨v, hvy, rfl⟩ | hI
            · exact False.elim (hmNC (Finset.mem_image_of_mem _ hvy))
            · exact hI
          have hnGe1 : ctx.m1 ≤ n := (Finset.mem_Ico.mp hnIco).1
          have hnLt2 : n < ctx.L.m1 := (Finset.mem_Ico.mp hnIco).2
          have hOut := amb.hIC _ hmC (hNotCutX n (le_trans ctx.hm0' hnGe1))
          refine ⟨hOut.1, fun z hzDiff => ?_⟩
          obtain ⟨hzV, hzNL⟩ := Finset.mem_sdiff.mp hzDiff
          by_cases hzAll : z ∈ ctx.core.verts ∪ (ctx.l.leaves ++ ctx.r.leaves).toFinset.image amb.sockId
          · rw [hVAllEq] at hzAll
            rcases Finset.mem_union.mp hzAll with hzLR | hzMM
            · rcases Finset.mem_union.mp hzLR with hzL | hzR
              · exact False.elim (hzNL hzL)
              · rcases Finset.mem_union.mp hzR with hzRC | hzRS
                · rw [hIncD_R z hzRC]; intro h
                  rcases ctx.Rnet.hInrM n (ctx.Rnet.core.inc_sub z hzRC h) with ⟨v, hvz, hEq⟩ | hIcoR
                  · have := ctx.hCutRLt v hvz; omega
                  · have := (Finset.mem_Ico.mp hIcoR).1; omega
                · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hzRS
                  exact hNotInSock n e (List.mem_append_right _ (List.mem_toFinset.mp he))
            · rw [hIncD_MM z hzMM]; exact hNotInMM_of_ge z hzMM n hnGe1
          · exact hOut.2 z (Finset.mem_sdiff.mpr ⟨hzV, hzAll⟩))

/-- Helper discharging `ctx.Rnet.hCost` inside ambient `amb.D`. -/
private theorem homNode_cost_applyR {R : Type} [CommRing R] {P : FiniteHypergraph} {q d w : Nat}
    {hq1 : 1 ≤ q} {hd : q * q ≤ d} {hd1 : 1 ≤ d}
    (ctx : HomNodeCtx (R := R) P hq1 hd hd1 w) (amb : HomAmbientCtx ctx) :
    let M_leaf := Finset.univ.sup (fun e' : Fin P.numE => q ^ (P.incVerts e').length)
    let TR := btreeMap (Sum.elim id amb.sockId) ctx.Rnet.T_core
    amb.D.subBoundary (leafSet TR) =
      (cutBoundary P ctx.r.leaves).toFinset.image (fun v => Sum.inr (ctx.cutMode_r v)) ∧
    amb.D.amortizedCost amb.sockSet TR ≤ max M_leaf ctx.Rnet.M_int ∧
    amb.D.treeCost TR ≤ d * max M_leaf ctx.Rnet.M_int := by
  obtain ⟨hVAllEq, hDisjLR_V, _, hDisjRMM, hIncD_L, hIncD_R, hIncD_MM, hMM_inV, _,
    hNotInSock, hNotCutX, hNotInMM_of_ge⟩ := homNode_ctx_basic ctx amb
  obtain ⟨hPartX, _, hPartZ, _, _, _, _, _, _⟩ := cut_three_way_partition P ctx.l.leaves ctx.r.leaves ctx.hDisjLR
  have hSubVR : ctx.Rnet.core.verts ∪ ctx.r.leaves.toFinset.image amb.sockId ⊆
      ctx.core.verts ∪ (ctx.l.leaves ++ ctx.r.leaves).toFinset.image amb.sockId := by
    rw [hVAllEq]; exact Finset.subset_union_right.trans Finset.subset_union_left
  exact ctx.Rnet.hCost amb.D amb.sockId amb.sockSet
    (fun e he => amb.hS e (List.mem_append_right _ he))
    (fun u hu => ⟨(amb.hC u (ctx.hCoreV ▸ Finset.mem_union_left _ (Finset.mem_union_right _ hu))).1, hIncD_R u hu⟩)
    (fun e₁ h1 e₂ h2 h => amb.hSInj e₁ (List.mem_append_right _ h1) e₂ (List.mem_append_right _ h2) h)
    (fun e he u hu => amb.hDisj e (List.mem_append_right _ he) u
      (ctx.hCoreV ▸ Finset.mem_union_left _ (Finset.mem_union_right _ hu)))
    (fun u hu => amb.hCNS u (ctx.hCoreV ▸ Finset.mem_union_left _ (Finset.mem_union_right _ hu)))
    (fun e he => amb.hSS e (List.mem_append_right _ he))
    (fun v hvz => by
      by_cases h1 : ∃ i : Fin ctx.m, ctx.vy i = v
      · obtain ⟨i, rfl⟩ := h1
        refine Or.inr ⟨ctx.v0 + 3 * i.1 + 1, Finset.mem_sdiff.mpr
          ⟨(amb.hC _ (ctx.hCoreV ▸ Finset.mem_union_right _ (hMM_inV i).2.1)).1,
           Finset.disjoint_right.mp hDisjRMM (hMM_inV i).2.1⟩, ?_⟩
        rw [hIncD_MM _ (hMM_inV i).2.1, (ctx.hIncMM i).2.1, ctx.hCutR_vy i]; simp
      · by_cases h2 : ∃ i : Fin ctx.m, ctx.vz i = v
        · obtain ⟨i, rfl⟩ := h2
          refine Or.inr ⟨ctx.v0 + 3 * i.1 + 1, Finset.mem_sdiff.mpr
            ⟨(amb.hC _ (ctx.hCoreV ▸ Finset.mem_union_right _ (hMM_inV i).2.1)).1,
             Finset.disjoint_right.mp hDisjRMM (hMM_inV i).2.1⟩, ?_⟩
          rw [hIncD_MM _ (hMM_inV i).2.1, (ctx.hIncMM i).2.1, ctx.hCutR_vz i]; simp
        · by_cases h3 : v ∈ ((cutBoundary P ctx.l.leaves).toFinset ∩ (cutBoundary P ctx.r.leaves).toFinset) \
              (cutBoundary P (ctx.l.leaves ++ ctx.r.leaves)).toFinset
          · have hvy : v ∈ (cutBoundary P ctx.l.leaves).toFinset :=
              (Finset.mem_inter.mp (Finset.mem_sdiff.mp h3).1).1
            have hEqL : ctx.cutMode_r v = ctx.cutMode_l v :=
              (ctx.hCutR_rem v h3 (fun i hi => h1 ⟨i, hi⟩)).trans (ctx.hCutL_rem v h3 (fun i hi => h1 ⟨i, hi⟩)).symm
            have hInLM : (Sum.inr (ctx.cutMode_r v) : (Fin P.numE × Fin P.numV) ⊕ Nat) ∈ ctx.L.core.modes := by
              rw [hEqL]
              exact ctx.L.core.boundary_sub
                (ctx.L.hB.symm ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hvy))
            obtain ⟨z, hzL, hIncZ⟩ := ctx.L.core.nondegenerate _ hInLM
            refine Or.inr ⟨z, Finset.mem_sdiff.mpr
              ⟨(amb.hC z (ctx.hCoreV ▸ Finset.mem_union_left _ (Finset.mem_union_left _ hzL))).1,
               Finset.disjoint_left.mp hDisjLR_V (Finset.mem_union_left _ hzL)⟩, ?_⟩
            rw [hIncD_L z hzL]; exact hIncZ
          · have hvx : v ∈ (cutBoundary P (ctx.l.leaves ++ ctx.r.leaves)).toFinset := by
              rw [hPartZ] at hvz; rw [hPartX]
              rcases Finset.mem_union.mp hvz with h12 | h3'
              · rcases Finset.mem_union.mp h12 with h1' | h2'
                · exact Finset.mem_union_left _ (Finset.mem_union_right _ h1')
                · exact False.elim (h3 h2')
              · exact Finset.mem_union_right _ h3'
            rw [ctx.hCutR_keep v hvz h3 (fun i hi => h2 ⟨i, hi⟩)]
            rcases amb.hBA v hvx with hDB | ⟨z, hzDiff, hIncZ⟩
            · exact Or.inl hDB
            · exact Or.inr ⟨z, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hzDiff).1,
                fun h => (Finset.mem_sdiff.mp hzDiff).2 (hSubVR h)⟩, hIncZ⟩)
    (fun m0m hmR hmNC => by
      have hmC : m0m ∈ ctx.core.modes := ctx.hCoreM ▸ Finset.mem_union_left _ (Finset.mem_union_right _ hmR)
      cases m0m with
      | inl p =>
          obtain ⟨hpR, _⟩ := ctx.Rnet.hInlM p hmR
          have hNCX : (Sum.inl p : (Fin P.numE × Fin P.numV) ⊕ Nat) ∉
              (cutBoundary P (ctx.l.leaves ++ ctx.r.leaves)).toFinset.image
                (fun v => (Sum.inr (ctx.cutMode v) : (Fin P.numE × Fin P.numV) ⊕ Nat)) := by
            intro h; obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp h; cases hEq
          have hOut := amb.hIC _ hmC hNCX
          refine ⟨hOut.1, fun z hzDiff => ?_⟩
          obtain ⟨hzV, hzNR⟩ := Finset.mem_sdiff.mp hzDiff
          by_cases hzAll : z ∈ ctx.core.verts ∪ (ctx.l.leaves ++ ctx.r.leaves).toFinset.image amb.sockId
          · rw [hVAllEq] at hzAll
            rcases Finset.mem_union.mp hzAll with hzLR | hzMM
            · rcases Finset.mem_union.mp hzLR with hzL | hzR
              · rcases Finset.mem_union.mp hzL with hzLC | hzLS
                · rw [hIncD_L z hzLC]; intro h
                  exact ctx.hDisjLR p.1 (ctx.L.hInlM p (ctx.L.core.inc_sub z hzLC h)).1 hpR
                · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hzLS
                  rw [(amb.hS e (List.mem_append_left _ (List.mem_toFinset.mp he))).2]
                  intro h; obtain ⟨p', hp', hEq⟩ := Finset.mem_map.mp h
                  have hpEq : p' = p := Sum.inl.inj hEq
                  exact ctx.hDisjLR p.1 (((mem_homEdgeSocket P e p).mp (hpEq ▸ hp')).1 ▸ List.mem_toFinset.mp he) hpR
              · exact False.elim (hzNR hzR)
            · rw [hIncD_MM z hzMM]; intro h
              rw [ctx.hVMM, Finset.mem_Ico] at hzMM
              let i : Fin ctx.m := ⟨(z - ctx.v0) / 3, by omega⟩
              have hMod : (z - ctx.v0) % 3 = 0 ∨ (z - ctx.v0) % 3 = 1 ∨ (z - ctx.v0) % 3 = 2 := by omega
              rcases hMod with h0 | h1 | h2
              · have hzEq : z = ctx.v0 + 3 * i.1 := by dsimp [i]; omega
                rw [hzEq, (ctx.hIncMM i).1] at h; simp at h
              · have hzEq : z = ctx.v0 + 3 * i.1 + 1 := by dsimp [i]; omega
                rw [hzEq, (ctx.hIncMM i).2.1] at h; simp at h
              · have hzEq : z = ctx.v0 + 3 * i.1 + 2 := by dsimp [i]; omega
                rw [hzEq, (ctx.hIncMM i).2.2] at h; simp at h
          · exact hOut.2 z (Finset.mem_sdiff.mpr ⟨hzV, hzAll⟩)
      | inr n =>
          have hnIco : n ∈ Finset.Ico ctx.L.m1 ctx.Rnet.m1 := by
            rcases ctx.Rnet.hInrM n hmR with ⟨v, hvz, rfl⟩ | hI
            · exact False.elim (hmNC (Finset.mem_image_of_mem _ hvz))
            · exact hI
          have hnGe2 : ctx.L.m1 ≤ n := (Finset.mem_Ico.mp hnIco).1
          have hOut := amb.hIC _ hmC (hNotCutX n (le_trans ctx.hm0' (le_trans ctx.L.hm01 hnGe2)))
          refine ⟨hOut.1, fun z hzDiff => ?_⟩
          obtain ⟨hzV, hzNR⟩ := Finset.mem_sdiff.mp hzDiff
          by_cases hzAll : z ∈ ctx.core.verts ∪ (ctx.l.leaves ++ ctx.r.leaves).toFinset.image amb.sockId
          · rw [hVAllEq] at hzAll
            rcases Finset.mem_union.mp hzAll with hzLR | hzMM
            · rcases Finset.mem_union.mp hzLR with hzL | hzR
              · rcases Finset.mem_union.mp hzL with hzLC | hzLS
                · rw [hIncD_L z hzLC]; intro h
                  rcases ctx.L.hInrM n (ctx.L.core.inc_sub z hzLC h) with ⟨v, hvy, hEq⟩ | hIcoL
                  · have := ctx.hCutLLt v hvy; have := ctx.L.hm01; omega
                  · have := (Finset.mem_Ico.mp hIcoL).2; omega
                · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hzLS
                  exact hNotInSock n e (List.mem_append_left _ (List.mem_toFinset.mp he))
              · exact False.elim (hzNR hzR)
            · rw [hIncD_MM z hzMM]; exact hNotInMM_of_ge z hzMM n (le_trans ctx.L.hm01 hnGe2)
          · exact hOut.2 z (Finset.mem_sdiff.mpr ⟨hzV, hzAll⟩))

/-- Helper for cardinality of filtered unmatched remainder sets `S \ range f`. -/
private theorem card_filter_not_range {α : Type} [DecidableEq α] {m : Nat}
    (S : Finset α) (f : Fin m → α) (hfM : ∀ i, f i ∈ S) (hfI : Function.Injective f) :
    (S.filter fun v => ∀ i : Fin m, f i ≠ v).card = S.card - m := by
  have hEq : S.filter (fun v => ∀ i : Fin m, f i ≠ v) = S \ Finset.univ.image f := by
    ext v; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and]; tauto
  rw [hEq, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.image_subset_iff.mpr fun i _ => hfM i),
    Finset.card_image_of_injective _ hfI, Finset.card_univ, Fintype.card_fin]

/-- Every binary tree `BTree α` has at least one leaf. -/
private theorem btree_leaves_nonempty {α : Type} : ∀ t : BTree α, ∃ a, a ∈ t.leaves
  | .leaf a => ⟨a, List.mem_singleton_self a⟩
  | .node l _ => let ⟨a, ha⟩ := btree_leaves_nonempty l; ⟨a, List.mem_append_left _ ha⟩

/-- Stage A cost & boundary bound: folding `vα i = v0 + 3*i` into `TL_nat`. -/
private theorem homNode_cost_stageA {R : Type} [CommRing R] {P : FiniteHypergraph} {q d w : Nat}
    {hq1 : 1 ≤ q} {hd : q * q ≤ d} {hd1 : 1 ≤ d}
    (ctx : HomNodeCtx (R := R) P hq1 hd hd1 w) (amb : HomAmbientCtx ctx)
    (hBndL : amb.D.subBoundary (leafSet (btreeMap (Sum.elim id amb.sockId) ctx.L.T_core)) =
      (cutBoundary P ctx.l.leaves).toFinset.image (fun v => Sum.inr (ctx.cutMode_l v))) :
    let C_x := (cutBoundary P (ctx.l.leaves ++ ctx.r.leaves)).toFinset
    let C_y := (cutBoundary P ctx.l.leaves).toFinset
    let C_z := (cutBoundary P ctx.r.leaves).toFinset
    let C_xy := (C_x ∩ C_y) \ C_z
    let C_yz := (C_y ∩ C_z) \ C_x
    let C_xz := (C_x ∩ C_z) \ C_y
    let C_xyz := C_x ∩ C_y ∩ C_z
    let F := d ^ ctx.m * q ^ ((C_xy.card - ctx.m) + (C_yz.card - ctx.m) + (C_xz.card - ctx.m) + C_xyz.card)
    let remCxy := C_xy.filter fun v => ∀ i : Fin ctx.m, ctx.vx i ≠ v
    let remCyz := C_yz.filter fun v => ∀ i : Fin ctx.m, ctx.vy i ≠ v
    let Q_remL : Finset ((Fin P.numE × Fin P.numV) ⊕ Nat) :=
      remCxy.image (fun v => Sum.inr (ctx.cutMode v)) ∪
      remCyz.image (fun v => Sum.inr (ctx.shYZ v)) ∪
      C_xyz.image (fun v => Sum.inr (ctx.cutMode v))
    let TL_nat := btreeMap (Sum.elim id amb.sockId) ctx.L.T_core
    let TL'_nat := foldLeftBTree.foldLeftBTreeAux TL_nat
      ((List.finRange ctx.m).map fun i => ctx.v0 + 3 * i.1)
    amb.D.subBoundary (leafSet TL'_nat) ⊆
      Q_remL ∪ Finset.univ.image (fun i : Fin ctx.m => Sum.inr (ctx.rM i)) ∧
    amb.D.amortizedCost amb.sockSet TL'_nat ≤ max (amb.D.amortizedCost amb.sockSet TL_nat) F ∧
    amb.D.treeCost TL'_nat ≤ max (amb.D.treeCost TL_nat) (d * F) := by
  intro C_x C_y C_z C_xy C_yz C_xz C_xyz F remCxy remCyz Q_remL TL_nat TL'_nat
  obtain ⟨hVAllEq, _, _, _, _, hIncD_R, hIncD_MM, hMM_inV, _, hNotInSock, hNotCutX, _⟩ :=
    homNode_ctx_basic ctx amb
  obtain ⟨hPartX, hPartY, hPartZ, _, hD_xy_yz, _, _, _, hD_yz_xyz⟩ :=
    cut_three_way_partition P ctx.l.leaves ctx.r.leaves ctx.hDisjLR
  obtain ⟨_, hArithA, _⟩ := homNode_arith (a := C_xy.card) (b := C_yz.card) (c := C_xz.card)
    (u := C_xyz.card) hd hd1 ctx.hCardY ctx.hCardZ ctx.hCardX
  have hArithA' : ∀ j rem, j ≤ ctx.m → d ^ j * q ^ (2 * (ctx.m - j) + rem) ≤ d ^ ctx.m * q ^ rem :=
    ctx.hmEq ▸ hArithA
  have hLeafL : leafSet TL_nat = ctx.L.core.verts ∪ ctx.l.leaves.toFinset.image amb.sockId := by
    dsimp only [TL_nat]
    rw [leafSet_btreeMap, ctx.L.hTL, Finset.image_union, Finset.image_image, Finset.image_image]
    ext z; simp [Function.comp_def]
  have hSockL : (leafSet TL_nat ∩ amb.sockSet).Nonempty := by
    obtain ⟨e, he⟩ := btree_leaves_nonempty ctx.l
    exact ⟨amb.sockId e, Finset.mem_inter.mpr ⟨hLeafL ▸ Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr he)), amb.hSS e (List.mem_append_left _ he)⟩⟩
  have hCardQL : Q_remL.card ≤ (C_xy.card - ctx.m) + (C_yz.card - ctx.m) + C_xyz.card := by
    have h1 := Finset.card_union_le
      (remCxy.image (fun v => (Sum.inr (ctx.cutMode v) : (Fin P.numE × Fin P.numV) ⊕ Nat)) ∪
       remCyz.image (fun v => Sum.inr (ctx.shYZ v)))
      (C_xyz.image (fun v => Sum.inr (ctx.cutMode v)))
    have h2 := Finset.card_union_le
      (remCxy.image (fun v => (Sum.inr (ctx.cutMode v) : (Fin P.numE × Fin P.numV) ⊕ Nat)))
      (remCyz.image (fun v => Sum.inr (ctx.shYZ v)))
    have h3 : (remCxy.image (fun v => (Sum.inr (ctx.cutMode v) : (Fin P.numE × Fin P.numV) ⊕ Nat))).card ≤
        C_xy.card - ctx.m := card_filter_not_range C_xy ctx.vx ctx.hvxMem ctx.hvxInj ▸ Finset.card_image_le
    have h4 : (remCyz.image (fun v => (Sum.inr (ctx.shYZ v) : (Fin P.numE × Fin P.numV) ⊕ Nat))).card ≤
        C_yz.card - ctx.m := card_filter_not_range C_yz ctx.vy ctx.hvyMem ctx.hvyInj ▸ Finset.card_image_le
    have h5 : (C_xyz.image (fun v => (Sum.inr (ctx.cutMode v) : (Fin P.numE × Fin P.numV) ⊕ Nat))).card ≤
        C_xyz.card := Finset.card_image_le
    have hQ : Q_remL.card ≤ _ := h1; omega
  have hCutR_ne : ∀ (i : Fin ctx.m) (v : Fin P.numV), v ∈ C_z →
      ctx.cutMode_r v ≠ ctx.xLM i ∧ ctx.cutMode_r v ≠ ctx.yLM i := fun i v hvz => by
    by_cases h1 : ∃ j : Fin ctx.m, ctx.vy j = v
    · obtain ⟨j, rfl⟩ := h1; rw [ctx.hCutR_vy j]
      exact ⟨(ctx.hSplitDisj i j).2.1.symm, (ctx.hSplitDisj i j).2.2.2.1.symm⟩
    · by_cases h2 : ∃ j : Fin ctx.m, ctx.vz j = v
      · obtain ⟨j, rfl⟩ := h2; rw [ctx.hCutR_vz j]
        exact ⟨(ctx.hSplitDisj i j).2.2.1.symm, (ctx.hSplitDisj i j).2.2.2.2.1.symm⟩
      · by_cases h3 : v ∈ C_yz
        · rw [ctx.hCutR_rem v h3 (fun j hj => h1 ⟨j, hj⟩)]
          exact ⟨((ctx.hShSpec v).2.2.2 i).1, ((ctx.hShSpec v).2.2.2 i).2.1⟩
        · have hvx : v ∈ C_x := by
            dsimp only [C_z] at hvz; dsimp only [C_x]
            rw [hPartZ] at hvz; rw [hPartX]; rcases Finset.mem_union.mp hvz with h12 | h3'
            · rcases Finset.mem_union.mp h12 with h1' | h2'
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ h1')
              · exact False.elim (h3 h2')
            · exact Finset.mem_union_right _ h3'
          rw [ctx.hCutR_keep v hvz h3 (fun j hj => h2 ⟨j, hj⟩)]
          have := ctx.hCutLt v hvx; have := (ctx.hSplitBnd i).1.1; have := (ctx.hSplitBnd i).2.1.1; omega
  have hNotInR : ∀ (n : Nat), ctx.m0 ≤ n → n < ctx.m1 → (∀ v ∈ C_z, ctx.cutMode_r v ≠ n) →
      ∀ z ∈ ctx.Rnet.core.verts ∪ ctx.r.leaves.toFinset.image amb.sockId,
      (Sum.inr n : (Fin P.numE × Fin P.numV) ⊕ Nat) ∉ amb.D.inc z := by
    intro n _ _ hNR z hz hInc
    rcases Finset.mem_union.mp hz with hzC | hzS
    · rw [hIncD_R z hzC] at hInc
      rcases ctx.Rnet.hInrM n (ctx.Rnet.core.inc_sub z hzC hInc) with ⟨v, hvz, hEq⟩ | hIco
      · exact hNR v hvz hEq
      · have := (Finset.mem_Ico.mp hIco).1; have := ctx.L.hm01; omega
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hzS
      exact hNotInSock n e (List.mem_append_right _ (List.mem_toFinset.mp he)) hInc
  have hLenQL : ∀ e ∈ Q_remL,
      ((homModeTyping P q hq1).extendNat (homAuxLen q d) (homAuxLen_pos hq1 hd1)).len e = q := by
    intro e he; rcases Finset.mem_union.mp he with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h1
        have hvx := (Finset.mem_inter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).1).1
        change homAuxLen q d _ = q; simp [homAuxLen, ctx.hCutEven v hvx]
      · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp h2
        change homAuxLen q d _ = q; simp [homAuxLen, (ctx.hShSpec v).1]
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h3
      have hvx := (Finset.mem_inter.mp (Finset.mem_inter.mp hv).1).1
      change homAuxLen q d _ = q; simp [homAuxLen, ctx.hCutEven v hvx]
  exact homNode_stageAB_fold hq1 hd1
    (fun j hj => le_trans (hArithA' j ((C_xy.card - ctx.m) + (C_yz.card - ctx.m) + C_xyz.card) hj)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq1 (by omega))))
    amb.D amb.sockSet TL_nat hSockL (fun i => ctx.v0 + 3 * i.1)
    (fun i => Sum.inr (ctx.xLM i)) (fun i => Sum.inr (ctx.yLM i)) (fun i => Sum.inr (ctx.rM i)) Q_remL
    (fun i => amb.hCNS _ (ctx.hCoreV ▸ Finset.mem_union_right _ (hMM_inV i).1))
    (fun i => (hIncD_MM _ (hMM_inV i).1).trans (ctx.hIncMM i).1)
    ⟨fun i => ⟨by change homAuxLen q d _ = q; simp [homAuxLen, (ctx.hSplitEven i).1],
      by change homAuxLen q d _ = q; simp [homAuxLen, (ctx.hSplitEven i).2.1]⟩, hLenQL⟩
    (fun i => by change homAuxLen q d _ = d; have := (ctx.hRMOdd i).1; simp [homAuxLen, this])
    hCardQL
    (by
      rw [hBndL]; intro e he; obtain ⟨v, hvy, rfl⟩ := Finset.mem_image.mp he
      by_cases h1 : ∃ i : Fin ctx.m, ctx.vx i = v
      · obtain ⟨i, rfl⟩ := h1; rw [ctx.hCutL_vx i]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      · by_cases h2 : ∃ i : Fin ctx.m, ctx.vy i = v
        · obtain ⟨i, rfl⟩ := h2; rw [ctx.hCutL_vy i]
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
        · rw [hPartY] at hvy; rcases Finset.mem_union.mp hvy with h12 | h3
          · rcases Finset.mem_union.mp h12 with hxy | hyz
            · rw [ctx.hCutL_keep v (hPartY.symm ▸ Finset.mem_union_left _ (Finset.mem_union_left _ hxy))
                (Finset.disjoint_left.mp hD_xy_yz hxy) (fun i hi => h1 ⟨i, hi⟩)]
              exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hxy, fun i hi => h1 ⟨i, hi⟩⟩))))
            · rw [ctx.hCutL_rem v hyz (fun i hi => h2 ⟨i, hi⟩)]
              exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hyz, fun i hi => h2 ⟨i, hi⟩⟩))))
          · rw [ctx.hCutL_keep v (hPartY.symm ▸ Finset.mem_union_right _ h3)
              (Finset.disjoint_right.mp hD_yz_xyz h3) (fun i hi => h1 ⟨i, hi⟩)]
            exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h3)))
    (fun i => homNode_splitMode_excl P hq1 hd1 amb.D
      (ctx.core.verts ∪ (ctx.l.leaves ++ ctx.r.leaves).toFinset.image amb.sockId)
      (leafSet TL_nat) (ctx.v0 + 3 * i.1) (Sum.inr (ctx.xLM i))
      (amb.hIC _ (ctx.hCoreM ▸ Finset.mem_union_right _
        (ctx.core_mm.inc_sub _ (hMM_inV i).1 (by rw [(ctx.hIncMM i).1]; simp)))
        (hNotCutX _ (ctx.hSplitBnd i).1.1))
      (fun z hzAll hzNL hzNe => by
        rw [hVAllEq] at hzAll; rcases Finset.mem_union.mp hzAll with hzLR | hzMM
        · rcases Finset.mem_union.mp hzLR with hzL | hzR
          · exact False.elim (hzNL (hLeafL.symm ▸ hzL))
          · exact hNotInR (ctx.xLM i) (ctx.hSplitBnd i).1.1 (ctx.hSplitBnd i).1.2
              (fun v hv => (hCutR_ne i v hv).1) z hzR
        · rw [hIncD_MM z hzMM]; intro hInc; rw [ctx.hVMM, Finset.mem_Ico] at hzMM
          let j : Fin ctx.m := ⟨(z - ctx.v0) / 3, by omega⟩
          have hMod : (z - ctx.v0) % 3 = 0 ∨ (z - ctx.v0) % 3 = 1 ∨ (z - ctx.v0) % 3 = 2 := by omega
          rcases hMod with h0 | h1 | h2
          · have hzEq : z = ctx.v0 + 3 * j.1 := by dsimp [j]; omega
            rw [hzEq, (ctx.hIncMM j).1] at hInc; simp only [Finset.mem_insert, Finset.mem_singleton] at hInc
            rcases hInc with h | h | h
            · exact hzNe (hzEq.trans (congrArg (fun t => ctx.v0 + 3 * t.1) (ctx.hSplitInj.1 (Sum.inr.inj h)).symm))
            · exact (ctx.hSplitDisj i j).1 (Sum.inr.inj h)
            · have := (ctx.hSplitEven i).1; have := (ctx.hRMOdd j).1; have := Sum.inr.inj h; omega
          · have hzEq : z = ctx.v0 + 3 * j.1 + 1 := by dsimp [j]; omega
            rw [hzEq, (ctx.hIncMM j).2.1] at hInc; simp only [Finset.mem_insert, Finset.mem_singleton] at hInc
            rcases hInc with h | h | h
            · exact (ctx.hSplitDisj i j).2.1 (Sum.inr.inj h)
            · exact (ctx.hSplitDisj i j).2.2.1 (Sum.inr.inj h)
            · have := (ctx.hSplitEven i).1; have := (ctx.hRMOdd j).1; have := Sum.inr.inj h; omega
          · have hzEq : z = ctx.v0 + 3 * j.1 + 2 := by dsimp [j]; omega
            rw [hzEq, (ctx.hIncMM j).2.2] at hInc; simp only [Finset.mem_insert, Finset.mem_singleton] at hInc
            rcases hInc with h | h | h
            · have := ctx.hCutLt _ (Finset.mem_inter.mp (Finset.mem_sdiff.mp (ctx.hvxMem j)).1).1
              have := (ctx.hSplitBnd i).1.1; have := Sum.inr.inj h; omega
            · have := ctx.hCutLt _ (Finset.mem_inter.mp (Finset.mem_sdiff.mp (ctx.hvzMem j)).1).1
              have := (ctx.hSplitBnd i).1.1; have := Sum.inr.inj h; omega
            · have := (ctx.hSplitEven i).1; have := (ctx.hRMOdd j).1; have := Sum.inr.inj h; omega))
    (fun i => homNode_splitMode_excl P hq1 hd1 amb.D
      (ctx.core.verts ∪ (ctx.l.leaves ++ ctx.r.leaves).toFinset.image amb.sockId)
      (leafSet TL_nat) (ctx.v0 + 3 * i.1) (Sum.inr (ctx.yLM i))
      (amb.hIC _ (ctx.hCoreM ▸ Finset.mem_union_right _
        (ctx.core_mm.inc_sub _ (hMM_inV i).1 (by rw [(ctx.hIncMM i).1]; simp)))
        (hNotCutX _ (ctx.hSplitBnd i).2.1.1))
      (fun z hzAll hzNL hzNe => by
        rw [hVAllEq] at hzAll; rcases Finset.mem_union.mp hzAll with hzLR | hzMM
        · rcases Finset.mem_union.mp hzLR with hzL | hzR
          · exact False.elim (hzNL (hLeafL.symm ▸ hzL))
          · exact hNotInR (ctx.yLM i) (ctx.hSplitBnd i).2.1.1 (ctx.hSplitBnd i).2.1.2
              (fun v hv => (hCutR_ne i v hv).2) z hzR
        · rw [hIncD_MM z hzMM]; intro hInc; rw [ctx.hVMM, Finset.mem_Ico] at hzMM
          let j : Fin ctx.m := ⟨(z - ctx.v0) / 3, by omega⟩
          have hMod : (z - ctx.v0) % 3 = 0 ∨ (z - ctx.v0) % 3 = 1 ∨ (z - ctx.v0) % 3 = 2 := by omega
          rcases hMod with h0 | h1 | h2
          · have hzEq : z = ctx.v0 + 3 * j.1 := by dsimp [j]; omega
            rw [hzEq, (ctx.hIncMM j).1] at hInc; simp only [Finset.mem_insert, Finset.mem_singleton] at hInc
            rcases hInc with h | h | h
            · exact (ctx.hSplitDisj j i).1 (Sum.inr.inj h).symm
            · exact hzNe (hzEq.trans (congrArg (fun t => ctx.v0 + 3 * t.1) (ctx.hSplitInj.2.1 (Sum.inr.inj h)).symm))
            · have := (ctx.hSplitEven i).2.1; have := (ctx.hRMOdd j).1; have := Sum.inr.inj h; omega
          · have hzEq : z = ctx.v0 + 3 * j.1 + 1 := by dsimp [j]; omega
            rw [hzEq, (ctx.hIncMM j).2.1] at hInc; simp only [Finset.mem_insert, Finset.mem_singleton] at hInc
            rcases hInc with h | h | h
            · exact (ctx.hSplitDisj i j).2.2.2.1 (Sum.inr.inj h)
            · exact (ctx.hSplitDisj i j).2.2.2.2.1 (Sum.inr.inj h)
            · have := (ctx.hSplitEven i).2.1; have := (ctx.hRMOdd j).1; have := Sum.inr.inj h; omega
          · have hzEq : z = ctx.v0 + 3 * j.1 + 2 := by dsimp [j]; omega
            rw [hzEq, (ctx.hIncMM j).2.2] at hInc; simp only [Finset.mem_insert, Finset.mem_singleton] at hInc
            rcases hInc with h | h | h
            · have := ctx.hCutLt _ (Finset.mem_inter.mp (Finset.mem_sdiff.mp (ctx.hvxMem j)).1).1
              have := (ctx.hSplitBnd i).2.1.1; have := Sum.inr.inj h; omega
            · have := ctx.hCutLt _ (Finset.mem_inter.mp (Finset.mem_sdiff.mp (ctx.hvzMem j)).1).1
              have := (ctx.hSplitBnd i).2.1.1; have := Sum.inr.inj h; omega
            · have := (ctx.hSplitEven i).2.1; have := (ctx.hRMOdd j).1; have := Sum.inr.inj h; omega))

/-- Stage B cost & boundary bound: folding `vβ i = v0 + 3*i + 1` into `TR_nat`. -/
private theorem homNode_cost_stageB {R : Type} [CommRing R] {P : FiniteHypergraph} {q d w : Nat}
    {hq1 : 1 ≤ q} {hd : q * q ≤ d} {hd1 : 1 ≤ d}
    (ctx : HomNodeCtx (R := R) P hq1 hd hd1 w) (amb : HomAmbientCtx ctx)
    (hBndR : amb.D.subBoundary (leafSet (btreeMap (Sum.elim id amb.sockId) ctx.Rnet.T_core)) =
      (cutBoundary P ctx.r.leaves).toFinset.image (fun v => Sum.inr (ctx.cutMode_r v))) :
    let C_x := (cutBoundary P (ctx.l.leaves ++ ctx.r.leaves)).toFinset
    let C_y := (cutBoundary P ctx.l.leaves).toFinset
    let C_z := (cutBoundary P ctx.r.leaves).toFinset
    let C_xy := (C_x ∩ C_y) \ C_z
    let C_yz := (C_y ∩ C_z) \ C_x
    let C_xz := (C_x ∩ C_z) \ C_y
    let C_xyz := C_x ∩ C_y ∩ C_z
    let F := d ^ ctx.m * q ^ ((C_xy.card - ctx.m) + (C_yz.card - ctx.m) + (C_xz.card - ctx.m) + C_xyz.card)
    let remCyz := C_yz.filter fun v => ∀ i : Fin ctx.m, ctx.vy i ≠ v
    let remCxz := C_xz.filter fun v => ∀ i : Fin ctx.m, ctx.vz i ≠ v
    let Q_remR : Finset ((Fin P.numE × Fin P.numV) ⊕ Nat) :=
      remCyz.image (fun v => Sum.inr (ctx.shYZ v)) ∪
      remCxz.image (fun v => Sum.inr (ctx.cutMode v)) ∪
      C_xyz.image (fun v => Sum.inr (ctx.cutMode v))
    let TR_nat := btreeMap (Sum.elim id amb.sockId) ctx.Rnet.T_core
    let TR'_nat := foldLeftBTree.foldLeftBTreeAux TR_nat
      ((List.finRange ctx.m).map fun i => ctx.v0 + 3 * i.1 + 1)
    amb.D.subBoundary (leafSet TR'_nat) ⊆
      Q_remR ∪ Finset.univ.image (fun i : Fin ctx.m => Sum.inr (ctx.rM i)) ∧
    amb.D.amortizedCost amb.sockSet TR'_nat ≤ max (amb.D.amortizedCost amb.sockSet TR_nat) F ∧
    amb.D.treeCost TR'_nat ≤ max (amb.D.treeCost TR_nat) (d * F) := by
  intro C_x C_y C_z C_xy C_yz C_xz C_xyz F remCyz remCxz Q_remR TR_nat TR'_nat
  obtain ⟨hVAllEq, _, _, _, hIncD_L, _, hIncD_MM, hMM_inV, _, hNotInSock, hNotCutX, _⟩ :=
    homNode_ctx_basic ctx amb
  obtain ⟨hPartX, hPartY, hPartZ, _, _, _, hD_xz_yz, _, hD_yz_xyz⟩ :=
    cut_three_way_partition P ctx.l.leaves ctx.r.leaves ctx.hDisjLR
  obtain ⟨_, hArithA, _⟩ := homNode_arith (a := C_xy.card) (b := C_yz.card) (c := C_xz.card)
    (u := C_xyz.card) hd hd1 ctx.hCardY ctx.hCardZ ctx.hCardX
  have hArithA' : ∀ j rem, j ≤ ctx.m → d ^ j * q ^ (2 * (ctx.m - j) + rem) ≤ d ^ ctx.m * q ^ rem :=
    ctx.hmEq ▸ hArithA
  have hLeafR : leafSet TR_nat = ctx.Rnet.core.verts ∪ ctx.r.leaves.toFinset.image amb.sockId := by
    dsimp only [TR_nat]
    rw [leafSet_btreeMap, ctx.Rnet.hTL, Finset.image_union, Finset.image_image, Finset.image_image]
    ext z; simp [Function.comp_def]
  have hSockR : (leafSet TR_nat ∩ amb.sockSet).Nonempty := by
    obtain ⟨e, he⟩ := btree_leaves_nonempty ctx.r
    exact ⟨amb.sockId e, Finset.mem_inter.mpr ⟨hLeafR ▸ Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr he)), amb.hSS e (List.mem_append_right _ he)⟩⟩
  have hCardQR : Q_remR.card ≤ (C_yz.card - ctx.m) + (C_xz.card - ctx.m) + C_xyz.card := by
    have h1 := Finset.card_union_le
      (remCyz.image (fun v => (Sum.inr (ctx.shYZ v) : (Fin P.numE × Fin P.numV) ⊕ Nat)) ∪
       remCxz.image (fun v => Sum.inr (ctx.cutMode v)))
      (C_xyz.image (fun v => Sum.inr (ctx.cutMode v)))
    have h2 := Finset.card_union_le
      (remCyz.image (fun v => (Sum.inr (ctx.shYZ v) : (Fin P.numE × Fin P.numV) ⊕ Nat)))
      (remCxz.image (fun v => Sum.inr (ctx.cutMode v)))
    have h3 : (remCyz.image (fun v => (Sum.inr (ctx.shYZ v) : (Fin P.numE × Fin P.numV) ⊕ Nat))).card ≤
        C_yz.card - ctx.m := card_filter_not_range C_yz ctx.vy ctx.hvyMem ctx.hvyInj ▸ Finset.card_image_le
    have h4 : (remCxz.image (fun v => (Sum.inr (ctx.cutMode v) : (Fin P.numE × Fin P.numV) ⊕ Nat))).card ≤
        C_xz.card - ctx.m := card_filter_not_range C_xz ctx.vz ctx.hvzMem ctx.hvzInj ▸ Finset.card_image_le
    have h5 : (C_xyz.image (fun v => (Sum.inr (ctx.cutMode v) : (Fin P.numE × Fin P.numV) ⊕ Nat))).card ≤
        C_xyz.card := Finset.card_image_le
    have hQ : Q_remR.card ≤ _ := h1; omega
  have hCutL_ne : ∀ (i : Fin ctx.m) (v : Fin P.numV), v ∈ C_y →
      ctx.cutMode_l v ≠ ctx.yRM i ∧ ctx.cutMode_l v ≠ ctx.zRM i := fun i v hvy => by
    by_cases h1 : ∃ j : Fin ctx.m, ctx.vx j = v
    · obtain ⟨j, rfl⟩ := h1; rw [ctx.hCutL_vx j]
      exact ⟨(ctx.hSplitDisj j i).2.1, (ctx.hSplitDisj j i).2.2.1⟩
    · by_cases h2 : ∃ j : Fin ctx.m, ctx.vy j = v
      · obtain ⟨j, rfl⟩ := h2; rw [ctx.hCutL_vy j]
        exact ⟨(ctx.hSplitDisj j i).2.2.2.1, (ctx.hSplitDisj j i).2.2.2.2.1⟩
      · by_cases h3 : v ∈ C_yz
        · rw [ctx.hCutL_rem v h3 (fun j hj => h2 ⟨j, hj⟩)]
          exact ⟨((ctx.hShSpec v).2.2.2 i).2.2.1, ((ctx.hShSpec v).2.2.2 i).2.2.2⟩
        · have hvx : v ∈ C_x := by
            dsimp only [C_y] at hvy; dsimp only [C_x]
            rw [hPartY] at hvy; rw [hPartX]; rcases Finset.mem_union.mp hvy with h12 | h3'
            · rcases Finset.mem_union.mp h12 with h1' | h2'
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ h1')
              · exact False.elim (h3 h2')
            · exact Finset.mem_union_right _ h3'
          rw [ctx.hCutL_keep v hvy h3 (fun j hj => h1 ⟨j, hj⟩)]
          have := ctx.hCutLt v hvx; have := (ctx.hSplitBnd i).2.2.1.1; have := (ctx.hSplitBnd i).2.2.2.1; omega
  have hNotInL : ∀ (n : Nat), ctx.m0 ≤ n → n < ctx.m1 → (∀ v ∈ C_y, ctx.cutMode_l v ≠ n) →
      ∀ z ∈ ctx.L.core.verts ∪ ctx.l.leaves.toFinset.image amb.sockId,
      (Sum.inr n : (Fin P.numE × Fin P.numV) ⊕ Nat) ∉ amb.D.inc z := by
    intro n _ _ hNL z hz hInc
    rcases Finset.mem_union.mp hz with hzC | hzS
    · rw [hIncD_L z hzC] at hInc
      rcases ctx.L.hInrM n (ctx.L.core.inc_sub z hzC hInc) with ⟨v, hvy, hEq⟩ | hIco
      · exact hNL v hvy hEq
      · have := (Finset.mem_Ico.mp hIco).1; omega
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hzS
      exact hNotInSock n e (List.mem_append_left _ (List.mem_toFinset.mp he)) hInc
  have hLenQR : ∀ e ∈ Q_remR,
      ((homModeTyping P q hq1).extendNat (homAuxLen q d) (homAuxLen_pos hq1 hd1)).len e = q := by
    intro e he; rcases Finset.mem_union.mp he with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp h1
        change homAuxLen q d _ = q; simp [homAuxLen, (ctx.hShSpec v).1]
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h2
        have hvx := (Finset.mem_inter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).1).1
        change homAuxLen q d _ = q; simp [homAuxLen, ctx.hCutEven v hvx]
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h3
      have hvx := (Finset.mem_inter.mp (Finset.mem_inter.mp hv).1).1
      change homAuxLen q d _ = q; simp [homAuxLen, ctx.hCutEven v hvx]
  exact homNode_stageAB_fold hq1 hd1
    (fun j hj => le_trans (hArithA' j ((C_yz.card - ctx.m) + (C_xz.card - ctx.m) + C_xyz.card) hj)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq1 (by omega))))
    amb.D amb.sockSet TR_nat hSockR (fun i => ctx.v0 + 3 * i.1 + 1)
    (fun i => Sum.inr (ctx.yRM i)) (fun i => Sum.inr (ctx.zRM i)) (fun i => Sum.inr (ctx.rM i)) Q_remR
    (fun i => amb.hCNS _ (ctx.hCoreV ▸ Finset.mem_union_right _ (hMM_inV i).2.1))
    (fun i => (hIncD_MM _ (hMM_inV i).2.1).trans (ctx.hIncMM i).2.1)
    ⟨fun i => ⟨by change homAuxLen q d _ = q; simp [homAuxLen, (ctx.hSplitEven i).2.2.1],
      by change homAuxLen q d _ = q; simp [homAuxLen, (ctx.hSplitEven i).2.2.2]⟩, hLenQR⟩
    (fun i => by change homAuxLen q d _ = d; have := (ctx.hRMOdd i).1; simp [homAuxLen, this])
    hCardQR
    (by
      rw [hBndR]; intro e he; obtain ⟨v, hvz, rfl⟩ := Finset.mem_image.mp he
      by_cases h1 : ∃ i : Fin ctx.m, ctx.vy i = v
      · obtain ⟨i, rfl⟩ := h1; rw [ctx.hCutR_vy i]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      · by_cases h2 : ∃ i : Fin ctx.m, ctx.vz i = v
        · obtain ⟨i, rfl⟩ := h2; rw [ctx.hCutR_vz i]
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
        · rw [hPartZ] at hvz; rcases Finset.mem_union.mp hvz with h12 | h3
          · rcases Finset.mem_union.mp h12 with hxz | hyz
            · rw [ctx.hCutR_keep v (hPartZ.symm ▸ Finset.mem_union_left _ (Finset.mem_union_left _ hxz))
                (Finset.disjoint_left.mp hD_xz_yz hxz) (fun i hi => h2 ⟨i, hi⟩)]
              exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hxz, fun i hi => h2 ⟨i, hi⟩⟩))))
            · rw [ctx.hCutR_rem v hyz (fun i hi => h1 ⟨i, hi⟩)]
              exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hyz, fun i hi => h1 ⟨i, hi⟩⟩))))
          · rw [ctx.hCutR_keep v (hPartZ.symm ▸ Finset.mem_union_right _ h3)
              (Finset.disjoint_right.mp hD_yz_xyz h3) (fun i hi => h2 ⟨i, hi⟩)]
            exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h3)))
    (fun i => homNode_splitMode_excl P hq1 hd1 amb.D
      (ctx.core.verts ∪ (ctx.l.leaves ++ ctx.r.leaves).toFinset.image amb.sockId)
      (leafSet TR_nat) (ctx.v0 + 3 * i.1 + 1) (Sum.inr (ctx.yRM i))
      (amb.hIC _ (ctx.hCoreM ▸ Finset.mem_union_right _
        (ctx.core_mm.inc_sub _ (hMM_inV i).2.1 (by rw [(ctx.hIncMM i).2.1]; simp)))
        (hNotCutX _ (ctx.hSplitBnd i).2.2.1.1))
      (fun z hzAll hzNR hzNe => by
        rw [hVAllEq] at hzAll; rcases Finset.mem_union.mp hzAll with hzLR | hzMM
        · rcases Finset.mem_union.mp hzLR with hzL | hzR
          · exact hNotInL (ctx.yRM i) (ctx.hSplitBnd i).2.2.1.1 (ctx.hSplitBnd i).2.2.1.2
              (fun v hv => (hCutL_ne i v hv).1) z hzL
          · exact False.elim (hzNR (hLeafR.symm ▸ hzR))
        · rw [hIncD_MM z hzMM]; intro hInc; rw [ctx.hVMM, Finset.mem_Ico] at hzMM
          let j : Fin ctx.m := ⟨(z - ctx.v0) / 3, by omega⟩
          have hMod : (z - ctx.v0) % 3 = 0 ∨ (z - ctx.v0) % 3 = 1 ∨ (z - ctx.v0) % 3 = 2 := by omega
          rcases hMod with h0 | h1 | h2
          · have hzEq : z = ctx.v0 + 3 * j.1 := by dsimp [j]; omega
            rw [hzEq, (ctx.hIncMM j).1] at hInc; simp only [Finset.mem_insert, Finset.mem_singleton] at hInc
            rcases hInc with h | h | h
            · exact (ctx.hSplitDisj j i).2.1 (Sum.inr.inj h).symm
            · exact (ctx.hSplitDisj j i).2.2.2.1 (Sum.inr.inj h).symm
            · have := (ctx.hSplitEven i).2.2.1; have := (ctx.hRMOdd j).1; have := Sum.inr.inj h; omega
          · have hzEq : z = ctx.v0 + 3 * j.1 + 1 := by dsimp [j]; omega
            rw [hzEq, (ctx.hIncMM j).2.1] at hInc; simp only [Finset.mem_insert, Finset.mem_singleton] at hInc
            rcases hInc with h | h | h
            · exact hzNe (hzEq.trans (congrArg (fun t => ctx.v0 + 3 * t.1 + 1)
                (ctx.hSplitInj.2.2.1 (Sum.inr.inj h)).symm))
            · exact (ctx.hSplitDisj i j).2.2.2.2.2 (Sum.inr.inj h)
            · have := (ctx.hSplitEven i).2.2.1; have := (ctx.hRMOdd j).1; have := Sum.inr.inj h; omega
          · have hzEq : z = ctx.v0 + 3 * j.1 + 2 := by dsimp [j]; omega
            rw [hzEq, (ctx.hIncMM j).2.2] at hInc; simp only [Finset.mem_insert, Finset.mem_singleton] at hInc
            rcases hInc with h | h | h
            · have := ctx.hCutLt _ (Finset.mem_inter.mp (Finset.mem_sdiff.mp (ctx.hvxMem j)).1).1
              have := (ctx.hSplitBnd i).2.2.1.1; have := Sum.inr.inj h; omega
            · have := ctx.hCutLt _ (Finset.mem_inter.mp (Finset.mem_sdiff.mp (ctx.hvzMem j)).1).1
              have := (ctx.hSplitBnd i).2.2.1.1; have := Sum.inr.inj h; omega
            · have := (ctx.hSplitEven i).2.2.1; have := (ctx.hRMOdd j).1; have := Sum.inr.inj h; omega))
    (fun i => homNode_splitMode_excl P hq1 hd1 amb.D
      (ctx.core.verts ∪ (ctx.l.leaves ++ ctx.r.leaves).toFinset.image amb.sockId)
      (leafSet TR_nat) (ctx.v0 + 3 * i.1 + 1) (Sum.inr (ctx.zRM i))
      (amb.hIC _ (ctx.hCoreM ▸ Finset.mem_union_right _
        (ctx.core_mm.inc_sub _ (hMM_inV i).2.1 (by rw [(ctx.hIncMM i).2.1]; simp)))
        (hNotCutX _ (ctx.hSplitBnd i).2.2.2.1))
      (fun z hzAll hzNR hzNe => by
        rw [hVAllEq] at hzAll; rcases Finset.mem_union.mp hzAll with hzLR | hzMM
        · rcases Finset.mem_union.mp hzLR with hzL | hzR
          · exact hNotInL (ctx.zRM i) (ctx.hSplitBnd i).2.2.2.1 (ctx.hSplitBnd i).2.2.2.2
              (fun v hv => (hCutL_ne i v hv).2) z hzL
          · exact False.elim (hzNR (hLeafR.symm ▸ hzR))
        · rw [hIncD_MM z hzMM]; intro hInc; rw [ctx.hVMM, Finset.mem_Ico] at hzMM
          let j : Fin ctx.m := ⟨(z - ctx.v0) / 3, by omega⟩
          have hMod : (z - ctx.v0) % 3 = 0 ∨ (z - ctx.v0) % 3 = 1 ∨ (z - ctx.v0) % 3 = 2 := by omega
          rcases hMod with h0 | h1 | h2
          · have hzEq : z = ctx.v0 + 3 * j.1 := by dsimp [j]; omega
            rw [hzEq, (ctx.hIncMM j).1] at hInc; simp only [Finset.mem_insert, Finset.mem_singleton] at hInc
            rcases hInc with h | h | h
            · exact (ctx.hSplitDisj j i).2.2.1 (Sum.inr.inj h).symm
            · exact (ctx.hSplitDisj j i).2.2.2.2.1 (Sum.inr.inj h).symm
            · have := (ctx.hSplitEven i).2.2.2; have := (ctx.hRMOdd j).1; have := Sum.inr.inj h; omega
          · have hzEq : z = ctx.v0 + 3 * j.1 + 1 := by dsimp [j]; omega
            rw [hzEq, (ctx.hIncMM j).2.1] at hInc; simp only [Finset.mem_insert, Finset.mem_singleton] at hInc
            rcases hInc with h | h | h
            · exact (ctx.hSplitDisj j i).2.2.2.2.2 (Sum.inr.inj h).symm
            · exact hzNe (hzEq.trans (congrArg (fun t => ctx.v0 + 3 * t.1 + 1)
                (ctx.hSplitInj.2.2.2 (Sum.inr.inj h)).symm))
            · have := (ctx.hSplitEven i).2.2.2; have := (ctx.hRMOdd j).1; have := Sum.inr.inj h; omega
          · have hzEq : z = ctx.v0 + 3 * j.1 + 2 := by dsimp [j]; omega
            rw [hzEq, (ctx.hIncMM j).2.2] at hInc; simp only [Finset.mem_insert, Finset.mem_singleton] at hInc
            rcases hInc with h | h | h
            · have := ctx.hCutLt _ (Finset.mem_inter.mp (Finset.mem_sdiff.mp (ctx.hvxMem j)).1).1
              have := (ctx.hSplitBnd i).2.2.2.1; have := Sum.inr.inj h; omega
            · have := ctx.hCutLt _ (Finset.mem_inter.mp (Finset.mem_sdiff.mp (ctx.hvzMem j)).1).1
              have := (ctx.hSplitBnd i).2.2.2.1; have := Sum.inr.inj h; omega
            · have := (ctx.hSplitEven i).2.2.2; have := (ctx.hRMOdd j).1; have := Sum.inr.inj h; omega))

/-- Execution-tree cost and boundary verification (`Stages A–D`) for an internal node of the
branch-decomposition contraction network. -/
private theorem homNode_cost {R : Type} [CommRing R] {P : FiniteHypergraph} {q d w : Nat}
    {hq1 : 1 ≤ q} {hd : q * q ≤ d} {hd1 : 1 ≤ d}
    (ctx : HomNodeCtx (R := R) P hq1 hd hd1 w) (amb : HomAmbientCtx ctx) :
    let C_x := (cutBoundary P (ctx.l.leaves ++ ctx.r.leaves)).toFinset
    let C_y := (cutBoundary P ctx.l.leaves).toFinset
    let C_z := (cutBoundary P ctx.r.leaves).toFinset
    let a := ((C_x ∩ C_y) \ C_z).card
    let b := ((C_y ∩ C_z) \ C_x).card
    let c := ((C_x ∩ C_z) \ C_y).card
    let u := (C_x ∩ C_y ∩ C_z).card
    let F := d ^ ctx.m * q ^ ((a - ctx.m) + (b - ctx.m) + (c - ctx.m) + u)
    let M_int := max F (max ctx.L.M_int ctx.Rnet.M_int)
    let M_leaf := Finset.univ.sup (fun e' : Fin P.numE => q ^ (P.incVerts e').length)
    let TL' := foldLeftBTree.foldLeftBTreeAux ctx.L.T_core
      ((List.finRange ctx.m).map fun i => Sum.inl (ctx.v0 + 3 * i.1))
    let TR' := foldLeftBTree.foldLeftBTreeAux ctx.Rnet.T_core
      ((List.finRange ctx.m).map fun i => Sum.inl (ctx.v0 + 3 * i.1 + 1))
    let T_core := foldLeftBTree.foldLeftBTreeAux (.node TL' TR')
      ((List.finRange ctx.m).map fun i => Sum.inl (ctx.v0 + 3 * i.1 + 2))
    let T := btreeMap (Sum.elim id amb.sockId) T_core
    amb.D.subBoundary (leafSet T) = C_x.image (fun v => Sum.inr (ctx.cutMode v)) ∧
    amb.D.amortizedCost amb.sockSet T ≤ max M_leaf M_int ∧
    amb.D.treeCost T ≤ d * max M_leaf M_int := by
  intro C_x C_y C_z a b c u F M_int M_leaf TL' TR' T_core T
  let C_xy := (C_x ∩ C_y) \ C_z
  let C_yz := (C_y ∩ C_z) \ C_x
  let C_xz := (C_x ∩ C_z) \ C_y
  let C_xyz := C_x ∩ C_y ∩ C_z
  obtain ⟨hVAllEq, _, _, _, _, _, hIncD_MM, hMM_inV, hMM_notInr, _, hNotCutX, _⟩ :=
    homNode_ctx_basic ctx amb
  obtain ⟨_, _, hArithD⟩ := homNode_arith (a := a) (b := b) (c := c) (u := u)
    hd hd1 ctx.hCardY ctx.hCardZ ctx.hCardX
  have hArithD' : ∀ j rem, j ≤ ctx.m → d ^ (ctx.m - j) * q ^ (2 * j + rem) ≤ d ^ ctx.m * q ^ rem :=
    ctx.hmEq ▸ hArithD
  have hCostL_D := homNode_cost_applyL ctx amb
  have hCostR_D := homNode_cost_applyR ctx amb
  have hFoldA := homNode_cost_stageA ctx amb hCostL_D.1
  have hFoldB := homNode_cost_stageB ctx amb hCostR_D.1
  let TL_nat := btreeMap (Sum.elim id amb.sockId) ctx.L.T_core
  let TR_nat := btreeMap (Sum.elim id amb.sockId) ctx.Rnet.T_core
  let vα : Fin ctx.m → Nat := fun i => ctx.v0 + 3 * i.1
  let vβ : Fin ctx.m → Nat := fun i => ctx.v0 + 3 * i.1 + 1
  let vγ : Fin ctx.m → Nat := fun i => ctx.v0 + 3 * i.1 + 2
  have hMapFold : ∀ (t0 : BTree (Nat ⊕ Fin P.numE)) (vs : List Nat),
      btreeMap (Sum.elim id amb.sockId) (foldLeftBTree.foldLeftBTreeAux t0 (vs.map Sum.inl)) =
      foldLeftBTree.foldLeftBTreeAux (btreeMap (Sum.elim id amb.sockId) t0) vs := by
    intro t0 vs; induction vs generalizing t0 with
    | nil => rfl
    | cons x xs ih =>
        simp only [List.map_cons, foldLeftBTree.foldLeftBTreeAux, btreeMap, Sum.elim_inl, id_eq]
        exact ih _
  let TL'_nat := foldLeftBTree.foldLeftBTreeAux TL_nat ((List.finRange ctx.m).map vα)
  let TR'_nat := foldLeftBTree.foldLeftBTreeAux TR_nat ((List.finRange ctx.m).map vβ)
  let TMid_nat := BTree.node TL'_nat TR'_nat
  have hTL'Eq : btreeMap (Sum.elim id amb.sockId) TL' = TL'_nat := by
    have hM : ((List.finRange ctx.m).map fun i => (Sum.inl (ctx.v0 + 3 * i.1) : Nat ⊕ Fin P.numE)) =
        ((List.finRange ctx.m).map vα).map Sum.inl := by simp [List.map_map, vα, Function.comp_def]
    dsimp only [TL', TL'_nat]; rw [hM]; exact hMapFold ctx.L.T_core _
  have hTR'Eq : btreeMap (Sum.elim id amb.sockId) TR' = TR'_nat := by
    have hM : ((List.finRange ctx.m).map fun i => (Sum.inl (ctx.v0 + 3 * i.1 + 1) : Nat ⊕ Fin P.numE)) =
        ((List.finRange ctx.m).map vβ).map Sum.inl := by simp [List.map_map, vβ, Function.comp_def]
    dsimp only [TR', TR'_nat]; rw [hM]; exact hMapFold ctx.Rnet.T_core _
  have hTEq : T = foldLeftBTree.foldLeftBTreeAux TMid_nat ((List.finRange ctx.m).map vγ) := by
    have hM : ((List.finRange ctx.m).map fun i => (Sum.inl (ctx.v0 + 3 * i.1 + 2) : Nat ⊕ Fin P.numE)) =
        ((List.finRange ctx.m).map vγ).map Sum.inl := by simp [List.map_map, vγ, Function.comp_def]
    dsimp only [T, T_core]; rw [hM, hMapFold]
    simp only [btreeMap, hTL'Eq, hTR'Eq, TMid_nat]
  have hLeafL : leafSet TL_nat = ctx.L.core.verts ∪ ctx.l.leaves.toFinset.image amb.sockId := by
    dsimp only [TL_nat]
    rw [leafSet_btreeMap, ctx.L.hTL, Finset.image_union, Finset.image_image, Finset.image_image]
    ext z; simp [Function.comp_def]
  have hLeafR : leafSet TR_nat = ctx.Rnet.core.verts ∪ ctx.r.leaves.toFinset.image amb.sockId := by
    dsimp only [TR_nat]
    rw [leafSet_btreeMap, ctx.Rnet.hTL, Finset.image_union, Finset.image_image, Finset.image_image]
    ext z; simp [Function.comp_def]
  let remCxy := C_xy.filter fun v => ∀ i : Fin ctx.m, ctx.vx i ≠ v
  let remCyz := C_yz.filter fun v => ∀ i : Fin ctx.m, ctx.vy i ≠ v
  let remCxz := C_xz.filter fun v => ∀ i : Fin ctx.m, ctx.vz i ≠ v
  let Q_remL : Finset ((Fin P.numE × Fin P.numV) ⊕ Nat) :=
    remCxy.image (fun v => Sum.inr (ctx.cutMode v)) ∪ remCyz.image (fun v => Sum.inr (ctx.shYZ v)) ∪
      C_xyz.image (fun v => Sum.inr (ctx.cutMode v))
  let Q_remR : Finset ((Fin P.numE × Fin P.numV) ⊕ Nat) :=
    remCyz.image (fun v => Sum.inr (ctx.shYZ v)) ∪ remCxz.image (fun v => Sum.inr (ctx.cutMode v)) ∪
      C_xyz.image (fun v => Sum.inr (ctx.cutMode v))
  let Q_remO : Finset ((Fin P.numE × Fin P.numV) ⊕ Nat) :=
    remCxy.image (fun v => Sum.inr (ctx.cutMode v)) ∪ remCxz.image (fun v => Sum.inr (ctx.cutMode v)) ∪
      C_xyz.image (fun v => Sum.inr (ctx.cutMode v))
  let rMSet : Finset ((Fin P.numE × Fin P.numV) ⊕ Nat) :=
    Finset.univ.image fun i : Fin ctx.m => Sum.inr (ctx.rM i)
  have hLenCut : ∀ v ∈ C_x, ((homModeTyping P q hq1).extendNat (homAuxLen q d) (homAuxLen_pos hq1 hd1)).len
      (Sum.inr (ctx.cutMode v)) = q := fun v hv => by
    change homAuxLen q d _ = q; simp [homAuxLen, ctx.hCutEven v hv]
  have hLenQO : ∀ e ∈ Q_remO,
      ((homModeTyping P q hq1).extendNat (homAuxLen q d) (homAuxLen_pos hq1 hd1)).len e = q := by
    intro e he; rcases Finset.mem_union.mp he with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h1
        exact hLenCut v (Finset.mem_inter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).1).1
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h2
        exact hLenCut v (Finset.mem_inter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).1).1
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h3
      exact hLenCut v (Finset.mem_inter.mp (Finset.mem_inter.mp hv).1).1
  have hCardQO : Q_remO.card ≤ (a - ctx.m) + (c - ctx.m) + u := by
    have h1 := Finset.card_union_le
      (remCxy.image (fun v => (Sum.inr (ctx.cutMode v) : (Fin P.numE × Fin P.numV) ⊕ Nat)) ∪
       remCxz.image (fun v => Sum.inr (ctx.cutMode v)))
      (C_xyz.image (fun v => Sum.inr (ctx.cutMode v)))
    have h2 := Finset.card_union_le
      (remCxy.image (fun v => (Sum.inr (ctx.cutMode v) : (Fin P.numE × Fin P.numV) ⊕ Nat)))
      (remCxz.image (fun v => Sum.inr (ctx.cutMode v)))
    have h3 : (remCxy.image (fun v => (Sum.inr (ctx.cutMode v) : (Fin P.numE × Fin P.numV) ⊕ Nat))).card ≤
        a - ctx.m := card_filter_not_range C_xy ctx.vx ctx.hvxMem ctx.hvxInj ▸ Finset.card_image_le
    have h4 : (remCxz.image (fun v => (Sum.inr (ctx.cutMode v) : (Fin P.numE × Fin P.numV) ⊕ Nat))).card ≤
        c - ctx.m := card_filter_not_range C_xz ctx.vz ctx.hvzMem ctx.hvzInj ▸ Finset.card_image_le
    have h5 : (C_xyz.image (fun v => (Sum.inr (ctx.cutMode v) : (Fin P.numE × Fin P.numV) ⊕ Nat))).card ≤ u :=
      Finset.card_image_le
    have hQ : Q_remO.card ≤ _ := h1; omega
  -- Stage C: single merge `TMid_nat = .node TL'_nat TR'_nat`.
  have hStepC : ((homModeTyping P q hq1).extendNat (homAuxLen q d) (homAuxLen_pos hq1 hd1)).modeVol
      (amb.D.treeStepModes TL'_nat TR'_nat) ≤ F := by
    have hSubC : amb.D.treeStepModes TL'_nat TR'_nat ⊆
        (Q_remO ∪ remCyz.image (fun v => Sum.inr (ctx.shYZ v))) ∪ rMSet := by
      intro e he; rcases Finset.mem_union.mp he with hA | hB
      · rcases Finset.mem_union.mp (hFoldA.1 hA) with hQ | hR
        · rcases Finset.mem_union.mp hQ with h12 | h3
          · rcases Finset.mem_union.mp h12 with h1 | h2
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_left _ h1)))
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ h2)
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h3))
        · exact Finset.mem_union_right _ hR
      · rcases Finset.mem_union.mp (hFoldB.1 hB) with hQ | hR
        · rcases Finset.mem_union.mp hQ with h12 | h3
          · rcases Finset.mem_union.mp h12 with h1 | h2
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ h1)
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_right _ h2)))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h3))
        · exact Finset.mem_union_right _ hR
    have hVol := modeVol_le_of_q_d_partition q d (amb.D.treeStepModes TL'_nat TR'_nat)
      (Q_remO ∪ remCyz.image (fun v => Sum.inr (ctx.shYZ v))) rMSet hSubC
      (fun e he => by
        rcases Finset.mem_union.mp he with h1 | h2
        · exact hLenQO e h1
        · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp h2
          change homAuxLen q d _ = q; simp [homAuxLen, (ctx.hShSpec v).1])
      (fun e he => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
        change homAuxLen q d _ = d; have := (ctx.hRMOdd i).1; simp [homAuxLen, this])
    have hCardLR : (Q_remO ∪ remCyz.image (fun v => (Sum.inr (ctx.shYZ v) : (Fin P.numE × Fin P.numV) ⊕ Nat))).card ≤
        (a - ctx.m) + (b - ctx.m) + (c - ctx.m) + u := by
      have hC2 := Finset.card_union_le Q_remO
        (remCyz.image (fun v => (Sum.inr (ctx.shYZ v) : (Fin P.numE × Fin P.numV) ⊕ Nat)))
      have hC3 : (remCyz.image (fun v => (Sum.inr (ctx.shYZ v) : (Fin P.numE × Fin P.numV) ⊕ Nat))).card ≤
          b - ctx.m := card_filter_not_range C_yz ctx.vy ctx.hvyMem ctx.hvyInj ▸ Finset.card_image_le
      omega
    have hCardR : rMSet.card ≤ ctx.m := le_trans Finset.card_image_le (by simp)
    exact le_trans hVol (Nat.mul_le_mul (Nat.pow_le_pow_right hd1 hCardR) (Nat.pow_le_pow_right hq1 hCardLR))
  have hLeafMid : leafSet TMid_nat =
      ((ctx.L.core.verts ∪ ctx.l.leaves.toFinset.image amb.sockId) ∪ ((List.finRange ctx.m).map vα).toFinset) ∪
      ((ctx.Rnet.core.verts ∪ ctx.r.leaves.toFinset.image amb.sockId) ∪ ((List.finRange ctx.m).map vβ).toFinset) := by
    dsimp only [TMid_nat, TL'_nat, TR'_nat]
    rw [leafSet_node, leafSet, foldLeftBTreeAux_leaves, List.toFinset_append, ← leafSet, hLeafL,
      leafSet, foldLeftBTreeAux_leaves, List.toFinset_append, ← leafSet, hLeafR]
  have hBndMid : amb.D.subBoundary (leafSet TMid_nat) ⊆ Q_remO ∪ rMSet := by
    intro e he
    have hU := amb.D.subBoundary_union_sub (leafSet TL'_nat) (leafSet TR'_nat) (by simpa [TMid_nat] using he)
    have hInQR : e ∈ (Q_remL ∪ Q_remR) ∪ rMSet := by
      rcases Finset.mem_union.mp hU with hA | hB
      · rcases Finset.mem_union.mp (hFoldA.1 hA) with hQ | hR
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hQ)
        · exact Finset.mem_union_right _ hR
      · rcases Finset.mem_union.mp (hFoldB.1 hB) with hQ | hR
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hQ)
        · exact Finset.mem_union_right _ hR
    rcases Finset.mem_union.mp hInQR with hQ | hR
    · by_cases hInO : e ∈ Q_remO
      · exact Finset.mem_union_left _ hInO
      · exfalso
        have hSh : ∃ v ∈ remCyz, e = Sum.inr (ctx.shYZ v) := by
          rcases Finset.mem_union.mp hQ with hL | hR'
          · rcases Finset.mem_union.mp hL with h12 | h3
            · rcases Finset.mem_union.mp h12 with h1 | h2
              · exact False.elim (hInO (Finset.mem_union_left _ (Finset.mem_union_left _ h1)))
              · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h2; exact ⟨v, hv, rfl⟩
            · exact False.elim (hInO (Finset.mem_union_right _ h3))
          · rcases Finset.mem_union.mp hR' with h12 | h3
            · rcases Finset.mem_union.mp h12 with h1 | h2
              · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h1; exact ⟨v, hv, rfl⟩
              · exact False.elim (hInO (Finset.mem_union_left _ (Finset.mem_union_right _ h2)))
            · exact False.elim (hInO (Finset.mem_union_right _ h3))
        obtain ⟨v, hvRem, rfl⟩ := hSh
        obtain ⟨hvyz, hny⟩ := Finset.mem_filter.mp hvRem
        have hvy : v ∈ C_y := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hvyz).1).1
        have hInC : (Sum.inr (ctx.shYZ v) : (Fin P.numE × Fin P.numV) ⊕ Nat) ∈ ctx.core.modes :=
          ctx.hCoreM ▸ Finset.mem_union_left _ (Finset.mem_union_left _
            (ctx.L.core.boundary_sub (ctx.L.hB.symm ▸ Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨v, hvy, by rw [ctx.hCutL_rem v hvyz hny]⟩))))
        have hOut := amb.hIC _ hInC (hNotCutX _ (ctx.hShSpec v).2.1)
        rcases ((amb.D.mem_subBoundary _ _).mp he).2 with hDB | ⟨z, hzDiff, hIncZ⟩
        · exact hOut.1 hDB
        · obtain ⟨hzV, hzNMid⟩ := Finset.mem_sdiff.mp hzDiff
          by_cases hzAll : z ∈ ctx.core.verts ∪ (ctx.l.leaves ++ ctx.r.leaves).toFinset.image amb.sockId
          · rw [hVAllEq] at hzAll; rcases Finset.mem_union.mp hzAll with hzLR | hzMM
            · rcases Finset.mem_union.mp hzLR with hzL | hzR
              · exact hzNMid (hLeafMid ▸ Finset.mem_union_left _ (Finset.mem_union_left _ hzL))
              · exact hzNMid (hLeafMid ▸ Finset.mem_union_right _ (Finset.mem_union_left _ hzR))
            · rw [hIncD_MM z hzMM] at hIncZ
              obtain ⟨i, hi⟩ := hMM_notInr z hzMM (ctx.shYZ v) hIncZ
              rcases hi with h | h | h | h | h | h | h
              · exact ((ctx.hShSpec v).2.2.2 i).1 h
              · exact ((ctx.hShSpec v).2.2.2 i).2.1 h
              · exact ((ctx.hShSpec v).2.2.2 i).2.2.1 h
              · exact ((ctx.hShSpec v).2.2.2 i).2.2.2 h
              · have := (ctx.hShSpec v).1; have := (ctx.hRMOdd i).1; omega
              · have := ctx.hCutLt _ (Finset.mem_inter.mp (Finset.mem_sdiff.mp (ctx.hvxMem i)).1).1
                have := (ctx.hShSpec v).2.1; omega
              · have := ctx.hCutLt _ (Finset.mem_inter.mp (Finset.mem_sdiff.mp (ctx.hvzMem i)).1).1
                have := (ctx.hShSpec v).2.1; omega
          · exact hOut.2 z (Finset.mem_sdiff.mpr ⟨hzV, hzAll⟩) hIncZ
    · exact Finset.mem_union_right _ hR
  -- Stage D: folding `vγ` into `TMid_nat`.
  have hSockMid : (leafSet TMid_nat ∩ amb.sockSet).Nonempty := by
    obtain ⟨e, he⟩ := btree_leaves_nonempty ctx.l
    exact ⟨amb.sockId e, Finset.mem_inter.mpr ⟨hLeafMid ▸ Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr he)))),
      amb.hSS e (List.mem_append_left _ he)⟩⟩
  have hFoldD := homNode_stageD_fold hq1 hd hd1
    (fun j hj => le_trans (hArithD' j ((a - ctx.m) + (c - ctx.m) + u) hj)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq1
        (Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_add_right (a - ctx.m) (b - ctx.m)) (c - ctx.m)) u))))
    amb.D amb.sockSet TMid_nat hSockMid vγ
    (fun i => Sum.inr (ctx.cutMode (ctx.vx i))) (fun i => Sum.inr (ctx.cutMode (ctx.vz i)))
    (fun i => Sum.inr (ctx.rM i)) Q_remO
    (fun i => amb.hCNS _ (ctx.hCoreV ▸ Finset.mem_union_right _ (hMM_inV i).2.2))
    (fun i => (hIncD_MM _ (hMM_inV i).2.2).trans (ctx.hIncMM i).2.2)
    ⟨fun i => ⟨hLenCut _ (Finset.mem_inter.mp (Finset.mem_sdiff.mp (ctx.hvxMem i)).1).1,
      hLenCut _ (Finset.mem_inter.mp (Finset.mem_sdiff.mp (ctx.hvzMem i)).1).1⟩, hLenQO⟩
    (fun i => by change homAuxLen q d _ = d; have := (ctx.hRMOdd i).1; simp [homAuxLen, this])
    hCardQO hBndMid
    (fun i => homNode_splitMode_excl P hq1 hd1 amb.D
      (ctx.core.verts ∪ (ctx.l.leaves ++ ctx.r.leaves).toFinset.image amb.sockId)
      (leafSet TMid_nat) (vγ i) (Sum.inr (ctx.rM i))
      (amb.hIC _ (ctx.hCoreM ▸ Finset.mem_union_right _
        (ctx.core_mm.inc_sub _ (hMM_inV i).2.2 (by rw [(ctx.hIncMM i).2.2]; simp)))
        (hNotCutX _ (ctx.hRMOdd i).2.1))
      (fun z hzAll hzNMid hzNe => by
        rw [hVAllEq] at hzAll; rcases Finset.mem_union.mp hzAll with hzLR | hzMM
        · rcases Finset.mem_union.mp hzLR with hzL | hzR
          · exact False.elim (hzNMid (hLeafMid ▸ Finset.mem_union_left _ (Finset.mem_union_left _ hzL)))
          · exact False.elim (hzNMid (hLeafMid ▸ Finset.mem_union_right _ (Finset.mem_union_left _ hzR)))
        · rw [hIncD_MM z hzMM]; intro hInc; rw [ctx.hVMM, Finset.mem_Ico] at hzMM
          let j : Fin ctx.m := ⟨(z - ctx.v0) / 3, by omega⟩
          have hMod : (z - ctx.v0) % 3 = 0 ∨ (z - ctx.v0) % 3 = 1 ∨ (z - ctx.v0) % 3 = 2 := by omega
          rcases hMod with h0 | h1 | h2
          · have hzEq : z = ctx.v0 + 3 * j.1 := by dsimp [j]; omega
            exact hzNMid (hLeafMid ▸ Finset.mem_union_left _ (Finset.mem_union_right _
              (List.mem_toFinset.mpr (List.mem_map.mpr ⟨j, List.mem_finRange j, hzEq.symm⟩))))
          · have hzEq : z = ctx.v0 + 3 * j.1 + 1 := by dsimp [j]; omega
            exact hzNMid (hLeafMid ▸ Finset.mem_union_right _ (Finset.mem_union_right _
              (List.mem_toFinset.mpr (List.mem_map.mpr ⟨j, List.mem_finRange j, hzEq.symm⟩))))
          · have hzEq : z = ctx.v0 + 3 * j.1 + 2 := by dsimp [j]; omega
            rw [hzEq, (ctx.hIncMM j).2.2] at hInc; simp only [Finset.mem_insert, Finset.mem_singleton] at hInc
            rcases hInc with h | h | h
            · have := (ctx.hRMOdd i).1
              have := ctx.hCutEven _ (Finset.mem_inter.mp (Finset.mem_sdiff.mp (ctx.hvxMem j)).1).1
              have := Sum.inr.inj h; omega
            · have := (ctx.hRMOdd i).1
              have := ctx.hCutEven _ (Finset.mem_inter.mp (Finset.mem_sdiff.mp (ctx.hvzMem j)).1).1
              have := Sum.inr.inj h; omega
            · exact hzNe (hzEq.trans (congrArg (fun t => ctx.v0 + 3 * t.1 + 2)
                (ctx.hRMInj (Sum.inr.inj h)).symm))))
  -- Assemble final `leafSet T`, `subBoundary`, and cost bounds.
  have hLeafTEq : leafSet T = ctx.core.verts ∪ (ctx.l.leaves ++ ctx.r.leaves).toFinset.image amb.sockId := by
    rw [hTEq, leafSet, foldLeftBTreeAux_leaves, List.toFinset_append, ← leafSet, hLeafMid, hVAllEq]
    ext z
    simp only [Finset.mem_union, ctx.hVMM, Finset.mem_Ico, vα, vβ, vγ,
      List.mem_toFinset, List.mem_map, List.mem_finRange, true_and]
    constructor
    · rintro (((hL | ⟨i, rfl⟩) | (hR | ⟨i, rfl⟩)) | ⟨i, rfl⟩)
      · exact Or.inl (Or.inl hL)
      · exact Or.inr ⟨by omega, by have := i.2; omega⟩
      · exact Or.inl (Or.inr hR)
      · exact Or.inr ⟨by omega, by have := i.2; omega⟩
      · exact Or.inr ⟨by omega, by have := i.2; omega⟩
    · rintro ((hL | hR) | ⟨hGe, hLt⟩)
      · exact Or.inl (Or.inl (Or.inl hL))
      · exact Or.inl (Or.inr (Or.inl hR))
      · let qIdx := (z - ctx.v0) / 3
        have hqLt : qIdx < ctx.m := by omega
        have hMod : (z - ctx.v0) % 3 = 0 ∨ (z - ctx.v0) % 3 = 1 ∨ (z - ctx.v0) % 3 = 2 := by omega
        rcases hMod with h0 | h1 | h2
        · exact Or.inl (Or.inl (Or.inr ⟨⟨qIdx, hqLt⟩, by dsimp only [qIdx]; omega⟩))
        · exact Or.inl (Or.inr (Or.inr ⟨⟨qIdx, hqLt⟩, by dsimp only [qIdx]; omega⟩))
        · exact Or.inr ⟨⟨qIdx, hqLt⟩, by dsimp only [qIdx]; omega⟩
  have hFullBnd : amb.D.subBoundary (leafSet T) = C_x.image (fun v => Sum.inr (ctx.cutMode v)) := by
    apply Finset.Subset.antisymm
    · rw [hTEq]; refine Finset.Subset.trans hFoldD.1 ?_
      intro e he; rcases Finset.mem_union.mp he with h12 | hO
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
          exact Finset.mem_image_of_mem _ (Finset.mem_inter.mp (Finset.mem_sdiff.mp (ctx.hvxMem i)).1).1
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h2
          exact Finset.mem_image_of_mem _ (Finset.mem_inter.mp (Finset.mem_sdiff.mp (ctx.hvzMem i)).1).1
      · rcases Finset.mem_union.mp hO with h12 | h3
        · rcases Finset.mem_union.mp h12 with h1 | h2
          · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h1
            exact Finset.mem_image_of_mem _ (Finset.mem_inter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).1).1
          · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h2
            exact Finset.mem_image_of_mem _ (Finset.mem_inter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).1).1
        · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h3
          exact Finset.mem_image_of_mem _ (Finset.mem_inter.mp (Finset.mem_inter.mp hv).1).1
    · intro e he; obtain ⟨v, hvx, rfl⟩ := Finset.mem_image.mp he
      have hInM : (Sum.inr (ctx.cutMode v) : (Fin P.numE × Fin P.numV) ⊕ Nat) ∈ ctx.core.modes :=
        ctx.core.boundary_sub (ctx.hCoreB.symm ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hvx))
      obtain ⟨z, hzC, hIncZ⟩ := ctx.core.nondegenerate _ hInM
      have hzD := amb.hC z hzC
      refine (amb.D.mem_subBoundary _ _).mpr ⟨(amb.D.mem_subModes _ _).mpr
        ⟨amb.D.inc_sub z hzD.1 (hzD.2.symm ▸ hIncZ), z,
          Finset.mem_inter.mpr ⟨hLeafTEq ▸ Finset.mem_union_left _ hzC, hzD.1⟩, hzD.2.symm ▸ hIncZ⟩, ?_⟩
      rw [hLeafTEq]; exact amb.hBA v hvx
  have hAmortMid : amb.D.amortizedCost amb.sockSet TMid_nat ≤ max M_leaf M_int := by
    dsimp only [TMid_nat, HyperTensorNet.amortizedCost]
    have hStepA : amb.D.amortizedStepCost amb.sockSet TL'_nat TR'_nat ≤ max M_leaf M_int :=
      le_trans (amb.D.amortizedStepCost_le_step amb.sockSet TL'_nat TR'_nat)
        (le_trans hStepC (le_trans (le_max_left F (max ctx.L.M_int ctx.Rnet.M_int)) (le_max_right M_leaf M_int)))
    have hAL' : amb.D.amortizedCost amb.sockSet TL'_nat ≤ max M_leaf M_int :=
      le_trans hFoldA.2.1 (max_le
        (le_trans hCostL_D.2.1 (max_le (le_max_left _ _)
          (le_trans (le_trans (le_max_left ctx.L.M_int ctx.Rnet.M_int) (le_max_right F _)) (le_max_right _ _))))
        (le_trans (le_max_left F _) (le_max_right _ _)))
    have hAR' : amb.D.amortizedCost amb.sockSet TR'_nat ≤ max M_leaf M_int :=
      le_trans hFoldB.2.1 (max_le
        (le_trans hCostR_D.2.1 (max_le (le_max_left _ _)
          (le_trans (le_trans (le_max_right ctx.L.M_int ctx.Rnet.M_int) (le_max_right F _)) (le_max_right _ _))))
        (le_trans (le_max_left F _) (le_max_right _ _)))
    exact max_le hStepA (max_le hAL' hAR')
  have hTreeMid : amb.D.treeCost TMid_nat ≤ d * max M_leaf M_int := by
    dsimp only [TMid_nat, HyperTensorNet.treeCost]
    have hStepT : ((homModeTyping P q hq1).extendNat (homAuxLen q d) (homAuxLen_pos hq1 hd1)).modeVol
        (amb.D.treeStepModes TL'_nat TR'_nat) ≤ d * max M_leaf M_int :=
      le_trans hStepC (le_trans (le_trans (le_max_left F _) (le_max_right M_leaf M_int))
        (Nat.le_mul_of_pos_left _ hd1))
    have hTL' : amb.D.treeCost TL'_nat ≤ d * max M_leaf M_int :=
      le_trans hFoldA.2.2 (max_le
        (le_trans hCostL_D.2.2 (Nat.mul_le_mul_left d (max_le (le_max_left _ _)
          (le_trans (le_trans (le_max_left ctx.L.M_int ctx.Rnet.M_int) (le_max_right F _)) (le_max_right _ _)))))
        (Nat.mul_le_mul_left d (le_trans (le_max_left F _) (le_max_right _ _))))
    have hTR' : amb.D.treeCost TR'_nat ≤ d * max M_leaf M_int :=
      le_trans hFoldB.2.2 (max_le
        (le_trans hCostR_D.2.2 (Nat.mul_le_mul_left d (max_le (le_max_left _ _)
          (le_trans (le_trans (le_max_right ctx.L.M_int ctx.Rnet.M_int) (le_max_right F _)) (le_max_right _ _)))))
        (Nat.mul_le_mul_left d (le_trans (le_max_left F _) (le_max_right _ _))))
    exact max_le hStepT (max_le hTL' hTR')
  refine ⟨hFullBnd, ?_, ?_⟩
  · rw [hTEq]; exact le_trans hFoldD.2.1 (max_le hAmortMid (le_trans (le_max_left F _) (le_max_right _ _)))
  · rw [hTEq]
    exact le_trans hFoldD.2.2 (max_le hTreeMid (Nat.mul_le_mul_left d (le_trans (le_max_left F _) (le_max_right _ _))))

/-! ## Section 2: Inductive Subnetwork Construction (`homSubNet_of_node` & `homSubNet_exists`) -/

/-- Generic evenness, upper bound, and injectivity proof for the child cut-mode relabeling
(`cutMode_l` or `cutMode_r`) at an internal branch-decomposition node. -/
private theorem homNode_childCutMode_props (P : FiniteHypergraph) (m m0 c₁ c₂ : Nat)
    (hc₁Even : c₁ % 2 = 0) (hc₂Even : c₂ % 2 = 0)
    (hc₁₂ : c₁ + 2 * m ≤ c₂) (hc₂Top : c₂ + 2 * m ≤ 10 * m)
    (C_x C_child C_yz : Finset (Fin P.numV))
    (hMemX : ∀ v ∈ C_child, v ∉ C_yz → v ∈ C_x)
    (cutMode : Fin P.numV → Nat)
    (hCutEven : ∀ v ∈ C_x, cutMode v % 2 = 0)
    (hCutLt : ∀ v ∈ C_x, cutMode v < m0)
    (hCutInj : ∀ v₁ ∈ C_x, ∀ v₂ ∈ C_x, cutMode v₁ = cutMode v₂ → v₁ = v₂)
    (f₁ f₂ : Fin m → Fin P.numV) :
    let m0' := 2 * m0
    let m1 := m0' + 10 * m + 2 * P.numV
    let g₁ : Fin m → Nat := fun i => m0' + c₁ + 2 * i.1
    let g₂ : Fin m → Nat := fun i => m0' + c₂ + 2 * i.1
    let shYZ : Fin P.numV → Nat := fun v => m0' + 10 * m + 2 * v.1
    let cutChild : Fin P.numV → Nat := fun v =>
      if h1 : ∃ i : Fin m, f₁ i = v then g₁ h1.choose
      else if h2 : ∃ i : Fin m, f₂ i = v then g₂ h2.choose
      else if v ∈ C_yz then shYZ v
      else cutMode v
    (∀ v ∈ C_child, cutChild v % 2 = 0) ∧
    (∀ v ∈ C_child, cutChild v < m1) ∧
    (∀ v₁ ∈ C_child, ∀ v₂ ∈ C_child, cutChild v₁ = cutChild v₂ → v₁ = v₂) := by
  classical
  intro m0' m1 g₁ g₂ shYZ cutChild
  refine ⟨fun v hv => by
    dsimp only [cutChild]; split_ifs with h1 h2 h3
    · dsimp only [g₁, m0']; omega
    · dsimp only [g₂, m0']; omega
    · dsimp only [shYZ, m0']; omega
    · exact hCutEven v (hMemX v hv h3),
    fun v hv => by
      dsimp only [cutChild]; split_ifs with h1 h2 h3
      · have := h1.choose.2; dsimp only [g₁, m1, m0']; omega
      · have := h2.choose.2; dsimp only [g₂, m1, m0']; omega
      · have := v.2; dsimp only [shYZ, m1, m0']; omega
      · have := hCutLt v (hMemX v hv h3); dsimp only [m1, m0']; omega,
    fun u₁ hu1 u₂ hu2 hEq => by
      dsimp only [cutChild] at hEq
      split_ifs at hEq with a1 a2 a3 b1 b2 b3 c1 c2 c3 d1 d2 d3 e1 e2 e3
      · have hi := a1.choose.2; have hj := a2.choose.2
        have hIdx : a1.choose = a2.choose := Fin.ext (by dsimp only [g₁] at hEq; omega)
        rw [← a1.choose_spec, ← a2.choose_spec, hIdx]
      · have hi := a1.choose.2; have hj := a3.choose.2; dsimp only [g₁, g₂] at hEq; omega
      · have hi := a1.choose.2; dsimp only [g₁, shYZ] at hEq; omega
      · have := hCutLt u₂ (hMemX u₂ hu2 b1); dsimp only [g₁, m0'] at hEq; omega
      · have hi := b2.choose.2; have hj := b3.choose.2; dsimp only [g₂, g₁] at hEq; omega
      · have hi := b2.choose.2; have hj := c1.choose.2
        have hIdx : b2.choose = c1.choose := Fin.ext (by dsimp only [g₂] at hEq; omega)
        rw [← b2.choose_spec, ← c1.choose_spec, hIdx]
      · have hi := b2.choose.2; dsimp only [g₂, shYZ] at hEq; omega
      · have := hCutLt u₂ (hMemX u₂ hu2 c2); dsimp only [g₂, m0'] at hEq; omega
      · have hj := d1.choose.2; dsimp only [shYZ, g₁] at hEq; omega
      · have hj := d2.choose.2; dsimp only [shYZ, g₂] at hEq; omega
      · exact Fin.ext (by dsimp only [shYZ] at hEq; omega)
      · have := hCutLt u₂ (hMemX u₂ hu2 d3); dsimp only [shYZ, m0'] at hEq; omega
      · have := hCutLt u₁ (hMemX u₁ hu1 c3); dsimp only [g₁, m0'] at hEq; omega
      · have := hCutLt u₁ (hMemX u₁ hu1 c3); dsimp only [g₂, m0'] at hEq; omega
      · have := hCutLt u₁ (hMemX u₁ hu1 c3); dsimp only [shYZ, m0'] at hEq; omega
      · exact hCutInj u₁ (hMemX u₁ hu1 c3) u₂ (hMemX u₂ hu2 e3) hEq⟩

/-- Leaf-nodup and leaf-set characterization for the composed node execution tree `T_core`. -/
private theorem homNode_T_core_props (P : FiniteHypergraph) (v0 m v1 v2 v3 : Nat)
    (hv1Eq : v1 = v0 + 3 * m) (hv12 : v1 ≤ v2)
    (l r : BTree (Fin P.numE))
    (hDisjLR : ∀ e : Fin P.numE, e ∈ l.leaves → e ∈ r.leaves → False)
    (VL VR : Finset Nat) (hVL : VL ⊆ Finset.Ico v1 v2) (hVR : VR ⊆ Finset.Ico v2 v3)
    (TL TR : BTree (Nat ⊕ Fin P.numE)) (hNdL : TL.leaves.Nodup) (hNdR : TR.leaves.Nodup)
    (hTLL : TL.leaves.toFinset = VL.image Sum.inl ∪ l.leaves.toFinset.image Sum.inr)
    (hTLR : TR.leaves.toFinset = VR.image Sum.inl ∪ r.leaves.toFinset.image Sum.inr) :
    let αList : List (Nat ⊕ Fin P.numE) := (List.finRange m).map fun i => Sum.inl (v0 + 3 * i.1)
    let βList : List (Nat ⊕ Fin P.numE) := (List.finRange m).map fun i => Sum.inl (v0 + 3 * i.1 + 1)
    let γList : List (Nat ⊕ Fin P.numE) := (List.finRange m).map fun i => Sum.inl (v0 + 3 * i.1 + 2)
    let TL' := foldLeftBTree.foldLeftBTreeAux TL αList
    let TR' := foldLeftBTree.foldLeftBTreeAux TR βList
    let T_core := foldLeftBTree.foldLeftBTreeAux (.node TL' TR') γList
    T_core.leaves.Nodup ∧
    T_core.leaves.toFinset =
      ((VL ∪ VR) ∪ Finset.Ico v0 (v0 + 3 * m)).image Sum.inl ∪
      (l.leaves ++ r.leaves).toFinset.image Sum.inr := by
  intro αList βList γList TL' TR' T_core
  have hLvs : T_core.leaves = TL.leaves ++ αList ++ (TR.leaves ++ βList) ++ γList := by
    dsimp only [T_core, TL', TR']
    rw [foldLeftBTreeAux_leaves, BTree.leaves, foldLeftBTreeAux_leaves, foldLeftBTreeAux_leaves]
  constructor
  · rw [hLvs]
    have hNdα : αList.Nodup := (List.nodup_finRange m).map (fun _ _ h => Fin.ext (by have := Sum.inl.inj h; omega))
    have hNdβ : βList.Nodup := (List.nodup_finRange m).map (fun _ _ h => Fin.ext (by have := Sum.inl.inj h; omega))
    have hNdγ : γList.Nodup := (List.nodup_finRange m).map (fun _ _ h => Fin.ext (by have := Sum.inl.inj h; omega))
    have hInTL : ∀ x ∈ TL.leaves, (∃ u ∈ Finset.Ico v1 v2, x = Sum.inl u) ∨
        (∃ e ∈ l.leaves, x = Sum.inr e) := fun x hx => by
      rcases Finset.mem_union.mp (hTLL ▸ List.mem_toFinset.mpr hx) with h1 | h2
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h1; exact Or.inl ⟨u, hVL hu, rfl⟩
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h2; exact Or.inr ⟨e, List.mem_toFinset.mp he, rfl⟩
    have hInTR : ∀ x ∈ TR.leaves, (∃ u ∈ Finset.Ico v2 v3, x = Sum.inl u) ∨
        (∃ e ∈ r.leaves, x = Sum.inr e) := fun x hx => by
      rcases Finset.mem_union.mp (hTLR ▸ List.mem_toFinset.mpr hx) with h1 | h2
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h1; exact Or.inl ⟨u, hVR hu, rfl⟩
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h2; exact Or.inr ⟨e, List.mem_toFinset.mp he, rfl⟩
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hNdL, hNdα, ?_⟩,
      List.nodup_append.mpr ⟨hNdR, hNdβ, ?_⟩, ?_⟩, hNdγ, ?_⟩
    · intro x hx1 y hy1 hEq; subst hEq; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy1
      rcases hInTL _ hx1 with ⟨u, hu, hU⟩ | ⟨_, _, hU⟩
      · have := Finset.mem_Ico.mp hu; have := Sum.inl.inj hU; have := i.2; omega
      · cases hU
    · intro x hx1 y hy1 hEq; subst hEq; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy1
      rcases hInTR _ hx1 with ⟨u, hu, hU⟩ | ⟨_, _, hU⟩
      · have := Finset.mem_Ico.mp hu; have := Sum.inl.inj hU; have := i.2; omega
      · cases hU
    · intro x hx1 y hy1 hEq; subst hEq
      rcases List.mem_append.mp hx1 with hL1 | hα1 <;> rcases List.mem_append.mp hy1 with hR1 | hβ1
      · rcases hInTL _ hL1 with ⟨u₁, hu1, rfl⟩ | ⟨e₁, he1, rfl⟩
        · rcases hInTR _ hR1 with ⟨u₂, hu2, hU⟩ | ⟨_, _, hU⟩
          · have := Finset.mem_Ico.mp hu1; have := Finset.mem_Ico.mp hu2; have := Sum.inl.inj hU; omega
          · cases hU
        · rcases hInTR _ hR1 with ⟨_, _, hU⟩ | ⟨e₂, he2, hU⟩
          · cases hU
          · exact hDisjLR e₁ he1 ((Sum.inr.inj hU) ▸ he2)
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hβ1
        rcases hInTL _ hL1 with ⟨u, hu, hU⟩ | ⟨_, _, hU⟩
        · have := Finset.mem_Ico.mp hu; have := Sum.inl.inj hU; have := i.2; omega
        · cases hU
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hα1
        rcases hInTR _ hR1 with ⟨u, hu, hU⟩ | ⟨_, _, hU⟩
        · have := Finset.mem_Ico.mp hu; have := Sum.inl.inj hU; have := i.2; omega
        · cases hU
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hα1; obtain ⟨j, _, hEq⟩ := List.mem_map.mp hβ1
        have := Sum.inl.inj hEq; omega
    · intro x hx1 y hy1 hEq; subst hEq; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy1
      rcases List.mem_append.mp hx1 with hLα | hRβ
      · rcases List.mem_append.mp hLα with hL1 | hα1
        · rcases hInTL _ hL1 with ⟨u, hu, hU⟩ | ⟨_, _, hU⟩
          · have := Finset.mem_Ico.mp hu; have := Sum.inl.inj hU; have := j.2; omega
          · cases hU
        · obtain ⟨i, _, hEq⟩ := List.mem_map.mp hα1; have := Sum.inl.inj hEq; omega
      · rcases List.mem_append.mp hRβ with hR1 | hβ1
        · rcases hInTR _ hR1 with ⟨u, hu, hU⟩ | ⟨_, _, hU⟩
          · have := Finset.mem_Ico.mp hu; have := Sum.inl.inj hU; have := j.2; omega
          · cases hU
        · obtain ⟨i, _, hEq⟩ := List.mem_map.mp hβ1; have := Sum.inl.inj hEq; omega
  · rw [hLvs]; ext x
    simp only [List.toFinset_append, Finset.mem_union, hTLL, hTLR, Finset.mem_image,
      Finset.mem_Ico, αList, βList, γList, List.mem_toFinset, List.mem_map, List.mem_finRange,
      true_and, List.mem_append]
    constructor
    · rintro (((((⟨u, hu, rfl⟩ | ⟨e, he, rfl⟩) | ⟨i, rfl⟩) |
        ((⟨u, hu, rfl⟩ | ⟨e, he, rfl⟩) | ⟨i, rfl⟩)) | ⟨i, rfl⟩))
      · exact Or.inl ⟨u, Or.inl (Or.inl hu), rfl⟩
      · exact Or.inr ⟨e, Or.inl he, rfl⟩
      · exact Or.inl ⟨v0 + 3 * i.1, Or.inr ⟨by omega, by have := i.2; omega⟩, rfl⟩
      · exact Or.inl ⟨u, Or.inl (Or.inr hu), rfl⟩
      · exact Or.inr ⟨e, Or.inr he, rfl⟩
      · exact Or.inl ⟨v0 + 3 * i.1 + 1, Or.inr ⟨by omega, by have := i.2; omega⟩, rfl⟩
      · exact Or.inl ⟨v0 + 3 * i.1 + 2, Or.inr ⟨by omega, by have := i.2; omega⟩, rfl⟩
    · rintro (⟨u, (huL | huR) | ⟨hGe, hLt⟩, rfl⟩ | ⟨e, heL | heR, rfl⟩)
      · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨u, huL, rfl⟩)))
      · exact Or.inl (Or.inr (Or.inl (Or.inl ⟨u, huR, rfl⟩)))
      · let qIdx := (u - v0) / 3
        have hqLt : qIdx < m := by omega
        have hMod : (u - v0) % 3 = 0 ∨ (u - v0) % 3 = 1 ∨ (u - v0) % 3 = 2 := by omega
        rcases hMod with h0 | h1 | h2
        · exact Or.inl (Or.inl (Or.inr ⟨⟨qIdx, hqLt⟩, congrArg Sum.inl (by dsimp only [qIdx]; omega)⟩))
        · exact Or.inl (Or.inr (Or.inr ⟨⟨qIdx, hqLt⟩, congrArg Sum.inl (by dsimp only [qIdx]; omega)⟩))
        · exact Or.inr ⟨⟨qIdx, hqLt⟩, congrArg Sum.inl (by dsimp only [qIdx]; omega)⟩
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨e, heL, rfl⟩)))
      · exact Or.inl (Or.inr (Or.inl (Or.inr ⟨e, heR, rfl⟩)))

/-- Boundary inclusion, `K_MM` containment, and internal-mode disjointness for the two merges
`core_lr0 = L.core ∪ Rnet.core` and `core = core_lr0 ∪ core_mm`. -/
private theorem homNode_disj_and_KMM {R : Type} [CommRing R] (P : FiniteHypergraph) {q d w : Nat}
    (hq1 : 1 ≤ q) (hd1 : 1 ≤ d) (l r : BTree (Fin P.numE))
    (hDisjLR : ∀ e : Fin P.numE, e ∈ l.leaves → e ∈ r.leaves → False)
    (v1 m0 m1 : Nat) (_hm0Le : m0 ≤ m1)
    (cutMode cutMode_l cutMode_r : Fin P.numV → Nat)
    {m : Nat} (vx vy vz : Fin m → Fin P.numV)
    (rM xLM yLM yRM zRM : Fin m → Nat) (shYZ : Fin P.numV → Nat)
    (L : HomSubNet (R := R) P hq1 hd1 w l v1 m1 cutMode_l)
    (Rnet : HomSubNet (R := R) P hq1 hd1 w r L.v1 L.m1 cutMode_r)
    (core_mm : HyperTensorNet R ((homModeTyping P q hq1).extendNat (homAuxLen q d) (homAuxLen_pos hq1 hd1)))
    (hDisjV_lr : Disjoint L.core.verts Rnet.core.verts)
    (hBMM : core_mm.boundary = Finset.univ.biUnion fun i : Fin m =>
      ({Sum.inr (xLM i), Sum.inr (yLM i), Sum.inr (yRM i), Sum.inr (zRM i),
        Sum.inr (cutMode (vx i)), Sum.inr (cutMode (vz i))} : Finset ((Fin P.numE × Fin P.numV) ⊕ Nat)))
    (hMMM : core_mm.modes = core_mm.boundary ∪ Finset.univ.image fun i : Fin m => Sum.inr (rM i))
    (hCutLt : ∀ v ∈ (cutBoundary P (l.leaves ++ r.leaves)).toFinset, cutMode v < m0)
    (hCutLEven : ∀ v ∈ (cutBoundary P l.leaves).toFinset, cutMode_l v % 2 = 0)
    (hCutREven : ∀ v ∈ (cutBoundary P r.leaves).toFinset, cutMode_r v % 2 = 0)
    (hCutLLt : ∀ v ∈ (cutBoundary P l.leaves).toFinset, cutMode_l v < m1)
    (hCutRLt : ∀ v ∈ (cutBoundary P r.leaves).toFinset, cutMode_r v < m1)
    (hvxMem : ∀ i : Fin m, vx i ∈ ((cutBoundary P (l.leaves ++ r.leaves)).toFinset ∩
      (cutBoundary P l.leaves).toFinset) \ (cutBoundary P r.leaves).toFinset)
    (hvyMem : ∀ i : Fin m, vy i ∈ ((cutBoundary P l.leaves).toFinset ∩
      (cutBoundary P r.leaves).toFinset) \ (cutBoundary P (l.leaves ++ r.leaves)).toFinset)
    (hvzMem : ∀ i : Fin m, vz i ∈ ((cutBoundary P (l.leaves ++ r.leaves)).toFinset ∩
      (cutBoundary P r.leaves).toFinset) \ (cutBoundary P l.leaves).toFinset)
    (hCutL_vx : ∀ i, cutMode_l (vx i) = xLM i) (hCutL_vy : ∀ i, cutMode_l (vy i) = yLM i)
    (hCutL_rem : ∀ v ∈ ((cutBoundary P l.leaves).toFinset ∩ (cutBoundary P r.leaves).toFinset) \
      (cutBoundary P (l.leaves ++ r.leaves)).toFinset, (∀ i, vy i ≠ v) → cutMode_l v = shYZ v)
    (hCutL_keep : ∀ v ∈ (cutBoundary P l.leaves).toFinset,
      v ∉ ((cutBoundary P l.leaves).toFinset ∩ (cutBoundary P r.leaves).toFinset) \
        (cutBoundary P (l.leaves ++ r.leaves)).toFinset →
      (∀ i, vx i ≠ v) → cutMode_l v = cutMode v)
    (hCutR_vy : ∀ i, cutMode_r (vy i) = yRM i) (hCutR_vz : ∀ i, cutMode_r (vz i) = zRM i)
    (hCutR_rem : ∀ v ∈ ((cutBoundary P l.leaves).toFinset ∩ (cutBoundary P r.leaves).toFinset) \
      (cutBoundary P (l.leaves ++ r.leaves)).toFinset, (∀ i, vy i ≠ v) → cutMode_r v = shYZ v)
    (hCutR_keep : ∀ v ∈ (cutBoundary P r.leaves).toFinset,
      v ∉ ((cutBoundary P l.leaves).toFinset ∩ (cutBoundary P r.leaves).toFinset) \
        (cutBoundary P (l.leaves ++ r.leaves)).toFinset →
      (∀ i, vz i ≠ v) → cutMode_r v = cutMode v)
    (shLo : Nat) (hShLo : m0 ≤ shLo ∧ shLo ≤ m1)
    (hRMOdd : ∀ i, rM i % 2 = 1 ∧ m0 ≤ rM i ∧ rM i < shLo)
    (hSplitLt : ∀ i, xLM i < shLo ∧ yLM i < shLo ∧ yRM i < shLo ∧ zRM i < shLo)
    (hShGe : ∀ v : Fin P.numV, shLo ≤ shYZ v ∧ shYZ v < m1) :
    let C_x := (cutBoundary P (l.leaves ++ r.leaves)).toFinset
    let C_y := (cutBoundary P l.leaves).toFinset
    let C_z := (cutBoundary P r.leaves).toFinset
    let remCyz := ((C_y ∩ C_z) \ C_x).filter fun v => ∀ i : Fin m, vy i ≠ v
    let shYZSet : Finset ((Fin P.numE × Fin P.numV) ⊕ Nat) := remCyz.image fun v => Sum.inr (shYZ v)
    let B_mid := (L.core.boundary ∪ Rnet.core.boundary) \ shYZSet
    let core_lr0 := disjointUnionCore L.core Rnet.core hDisjV_lr B_mid Finset.sdiff_subset
    let B_out : Finset ((Fin P.numE × Fin P.numV) ⊕ Nat) :=
      (l.leaves ++ r.leaves).toFinset.biUnion (fun e => embedModes (homEdgeSocket P e)) ∪
      C_x.image (fun v => Sum.inr (cutMode v))
    shYZSet ⊆ L.core.boundary ∩ Rnet.core.boundary ∧
    B_out ⊆ core_lr0.boundary ∪ core_mm.boundary ∧
    (core_lr0.boundary ∪ core_mm.boundary) \ B_out ⊆ core_lr0.boundary ∩ core_mm.boundary ∧
    Disjoint (L.core.modes \ L.core.boundary) Rnet.core.modes ∧
    Disjoint (Rnet.core.modes \ Rnet.core.boundary) L.core.modes ∧
    Disjoint (core_lr0.modes \ core_lr0.boundary) core_mm.modes ∧
    Disjoint (core_mm.modes \ core_mm.boundary) core_lr0.modes := by
  classical
  intro C_x C_y C_z remCyz shYZSet B_mid core_lr0 B_out
  let C_xy := (C_x ∩ C_y) \ C_z
  let C_xz := (C_x ∩ C_z) \ C_y
  let C_yz := (C_y ∩ C_z) \ C_x
  let C_xyz := C_x ∩ C_y ∩ C_z
  obtain ⟨hPartX, hPartY, hPartZ, _, hD_xy_yz, _, hD_xz_yz, _, hD_yz_xyz⟩ :=
    cut_three_way_partition P l.leaves r.leaves hDisjLR
  have hPartX' : C_x = (C_xy ∪ C_xz) ∪ C_xyz := hPartX
  have hPartY' : C_y = (C_xy ∪ C_yz) ∪ C_xyz := hPartY
  have hPartZ' : C_z = (C_xz ∪ C_yz) ∪ C_xyz := hPartZ
  have hMemX_L : ∀ v ∈ C_y, v ∉ C_yz → v ∈ C_x := fun v hv hnyz => by
    rw [hPartY'] at hv; rw [hPartX']; simp only [Finset.mem_union] at hv ⊢; tauto
  have hMemX_R : ∀ v ∈ C_z, v ∉ C_yz → v ∈ C_x := fun v hv hnyz => by
    rw [hPartZ'] at hv; rw [hPartX']; simp only [Finset.mem_union] at hv ⊢; tauto
  have hShYZSubLR : shYZSet ⊆ L.core.boundary ∩ Rnet.core.boundary := by
    intro e he; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hvyz, hny⟩ := Finset.mem_filter.mp hv
    have hvy : v ∈ C_y := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hvyz).1).1
    have hvz : v ∈ C_z := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hvyz).1).2
    exact Finset.mem_inter.mpr
      ⟨L.hB.symm ▸ Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, hvy, by rw [hCutL_rem v hvyz hny]⟩),
       Rnet.hB.symm ▸ Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, hvz, by rw [hCutR_rem v hvyz hny]⟩)⟩
  have hBxSub : B_out ⊆ core_lr0.boundary ∪ core_mm.boundary := by
    intro e he; rcases Finset.mem_union.mp he with hS | hC
    · obtain ⟨e0, he0, hme⟩ := Finset.mem_biUnion.mp hS
      have hNotSh : e ∉ shYZSet := by
        intro h; obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp h
        obtain ⟨_, _, hEq2⟩ := Finset.mem_map.mp hme; rw [← hEq] at hEq2; cases hEq2
      rcases List.mem_append.mp (List.mem_toFinset.mp he0) with hL | hR
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _
          (L.hB.symm ▸ Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e0, List.mem_toFinset.mpr hL, hme⟩)),
          hNotSh⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _
          (Rnet.hB.symm ▸ Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e0, List.mem_toFinset.mpr hR, hme⟩)),
          hNotSh⟩)
    · obtain ⟨v, hvx, rfl⟩ := Finset.mem_image.mp hC
      have hNotSh : (Sum.inr (cutMode v) : (Fin P.numE × Fin P.numV) ⊕ Nat) ∉ shYZSet := by
        intro h; obtain ⟨w, _, hEq⟩ := Finset.mem_image.mp h
        have hN := Sum.inr.inj hEq; have := hCutLt v hvx; have := (hShGe w).1; omega
      by_cases h1 : ∃ i : Fin m, vx i = v
      · obtain ⟨i, rfl⟩ := h1
        exact Finset.mem_union_right _ (hBMM.symm ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp⟩)
      · by_cases h2 : ∃ i : Fin m, vz i = v
        · obtain ⟨i, rfl⟩ := h2
          exact Finset.mem_union_right _ (hBMM.symm ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp⟩)
        · have hvxP := hvx; rw [hPartX'] at hvxP
          rcases Finset.mem_union.mp hvxP with hxy_xz | hxyz
          · rcases Finset.mem_union.mp hxy_xz with hxy | hxz
            · have hvy : v ∈ C_y := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hxy).1).2
              have hEqL := hCutL_keep v hvy (Finset.disjoint_left.mp hD_xy_yz hxy) fun i hi => h1 ⟨i, hi⟩
              exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _
                (L.hB.symm ▸ Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, hvy, by rw [hEqL]⟩)), hNotSh⟩)
            · have hvz : v ∈ C_z := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hxz).1).2
              have hEqR := hCutR_keep v hvz (Finset.disjoint_left.mp hD_xz_yz hxz) fun i hi => h2 ⟨i, hi⟩
              exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _
                (Rnet.hB.symm ▸ Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, hvz, by rw [hEqR]⟩)), hNotSh⟩)
          · have hvy : v ∈ C_y := (Finset.mem_inter.mp (Finset.mem_inter.mp hxyz).1).2
            have hEqL := hCutL_keep v hvy (Finset.disjoint_right.mp hD_yz_xyz hxyz) fun i hi => h1 ⟨i, hi⟩
            exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _
              (L.hB.symm ▸ Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, hvy, by rw [hEqL]⟩)), hNotSh⟩)
  have hKMM_sub : (core_lr0.boundary ∪ core_mm.boundary) \ B_out ⊆ core_lr0.boundary ∩ core_mm.boundary := by
    intro e he; obtain ⟨hInU, hNotB⟩ := Finset.mem_sdiff.mp he
    have hInMM : e ∈ core_mm.boundary := by
      rcases Finset.mem_union.mp hInU with hMid | hMM
      · obtain ⟨hLR, hNSh⟩ := Finset.mem_sdiff.mp hMid
        rcases Finset.mem_union.mp hLR with hL | hR
        · rw [L.hB] at hL; rcases Finset.mem_union.mp hL with hSL | hCL
          · exfalso; apply hNotB; refine Finset.mem_union_left _ ?_
            obtain ⟨e0, he0, hme⟩ := Finset.mem_biUnion.mp hSL
            exact Finset.mem_biUnion.mpr ⟨e0, List.mem_toFinset.mpr
              (List.mem_append_left _ (List.mem_toFinset.mp he0)), hme⟩
          · obtain ⟨v, hvy, rfl⟩ := Finset.mem_image.mp hCL
            by_cases h1 : ∃ i : Fin m, vx i = v
            · obtain ⟨i, rfl⟩ := h1; rw [hCutL_vx i, hBMM]
              exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp⟩
            · by_cases h2 : ∃ i : Fin m, vy i = v
              · obtain ⟨i, rfl⟩ := h2; rw [hCutL_vy i, hBMM]
                exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp⟩
              · by_cases h3 : v ∈ C_yz
                · exfalso; apply hNSh
                  exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨h3, fun i hi => h2 ⟨i, hi⟩⟩,
                    by rw [hCutL_rem v h3 fun i hi => h2 ⟨i, hi⟩]⟩
                · exfalso; apply hNotB; rw [hCutL_keep v hvy h3 fun i hi => h1 ⟨i, hi⟩]
                  exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hMemX_L v hvy h3))
        · rw [Rnet.hB] at hR; rcases Finset.mem_union.mp hR with hSR | hCR
          · exfalso; apply hNotB; refine Finset.mem_union_left _ ?_
            obtain ⟨e0, he0, hme⟩ := Finset.mem_biUnion.mp hSR
            exact Finset.mem_biUnion.mpr ⟨e0, List.mem_toFinset.mpr
              (List.mem_append_right _ (List.mem_toFinset.mp he0)), hme⟩
          · obtain ⟨v, hvz, rfl⟩ := Finset.mem_image.mp hCR
            by_cases h1 : ∃ i : Fin m, vy i = v
            · obtain ⟨i, rfl⟩ := h1; rw [hCutR_vy i, hBMM]
              exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp⟩
            · by_cases h2 : ∃ i : Fin m, vz i = v
              · obtain ⟨i, rfl⟩ := h2; rw [hCutR_vz i, hBMM]
                exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp⟩
              · by_cases h3 : v ∈ C_yz
                · exfalso; apply hNSh
                  exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨h3, fun i hi => h1 ⟨i, hi⟩⟩,
                    by rw [hCutR_rem v h3 fun i hi => h1 ⟨i, hi⟩]⟩
                · exfalso; apply hNotB; rw [hCutR_keep v hvz h3 fun i hi => h2 ⟨i, hi⟩]
                  exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hMemX_R v hvz h3))
      · exact hMM
    have hInMid : e ∈ core_lr0.boundary := by
      rw [hBMM] at hInMM; obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hInMM
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
      · have hvy := (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hvxMem i)).1).2
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _
          (L.hB.symm ▸ Finset.mem_union_right _ (Finset.mem_image.mpr ⟨vx i, hvy, by rw [hCutL_vx i]⟩)),
          fun h => by obtain ⟨w, _, hEq⟩ := Finset.mem_image.mp h
                      have := Sum.inr.inj hEq; have := (hSplitLt i).1; have := (hShGe w).1; omega⟩
      · have hvy := (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hvyMem i)).1).1
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _
          (L.hB.symm ▸ Finset.mem_union_right _ (Finset.mem_image.mpr ⟨vy i, hvy, by rw [hCutL_vy i]⟩)),
          fun h => by obtain ⟨w, _, hEq⟩ := Finset.mem_image.mp h
                      have := Sum.inr.inj hEq; have := (hSplitLt i).2.1; have := (hShGe w).1; omega⟩
      · have hvz := (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hvyMem i)).1).2
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _
          (Rnet.hB.symm ▸ Finset.mem_union_right _ (Finset.mem_image.mpr ⟨vy i, hvz, by rw [hCutR_vy i]⟩)),
          fun h => by obtain ⟨w, _, hEq⟩ := Finset.mem_image.mp h
                      have := Sum.inr.inj hEq; have := (hSplitLt i).2.2.1; have := (hShGe w).1; omega⟩
      · have hvz := (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hvzMem i)).1).2
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _
          (Rnet.hB.symm ▸ Finset.mem_union_right _ (Finset.mem_image.mpr ⟨vz i, hvz, by rw [hCutR_vz i]⟩)),
          fun h => by obtain ⟨w, _, hEq⟩ := Finset.mem_image.mp h
                      have := Sum.inr.inj hEq; have := (hSplitLt i).2.2.2; have := (hShGe w).1; omega⟩
      · exfalso; exact hNotB (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hvxMem i)).1).1))
      · exfalso; exact hNotB (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hvzMem i)).1).1))
    exact Finset.mem_inter.mpr ⟨hInMid, hInMM⟩
  have hIntL_inIco : ∀ e ∈ L.core.modes \ L.core.boundary, ∃ n ∈ Finset.Ico m1 L.m1, e = Sum.inr n := by
    intro e he; obtain ⟨heM, heNB⟩ := Finset.mem_sdiff.mp he
    cases e with
    | inl p =>
        exfalso; apply heNB; obtain ⟨hpL, hpInc⟩ := L.hInlM p heM
        exact L.hB.symm ▸ Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p.1, List.mem_toFinset.mpr hpL,
          Finset.mem_map.mpr ⟨p, (mem_homEdgeSocket P p.1 p).mpr ⟨rfl, hpInc⟩, rfl⟩⟩)
    | inr n =>
        rcases L.hInrM n heM with ⟨v, hvy, rfl⟩ | hIco
        · exact False.elim (heNB (L.hB.symm ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hvy)))
        · exact ⟨n, hIco, rfl⟩
  have hIntR_inIco : ∀ e ∈ Rnet.core.modes \ Rnet.core.boundary, ∃ n ∈ Finset.Ico L.m1 Rnet.m1, e = Sum.inr n := by
    intro e he; obtain ⟨heM, heNB⟩ := Finset.mem_sdiff.mp he
    cases e with
    | inl p =>
        exfalso; apply heNB; obtain ⟨hpR, hpInc⟩ := Rnet.hInlM p heM
        exact Rnet.hB.symm ▸ Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p.1, List.mem_toFinset.mpr hpR,
          Finset.mem_map.mpr ⟨p, (mem_homEdgeSocket P p.1 p).mpr ⟨rfl, hpInc⟩, rfl⟩⟩)
    | inr n =>
        rcases Rnet.hInrM n heM with ⟨v, hvz, rfl⟩ | hIco
        · exact False.elim (heNB (Rnet.hB.symm ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hvz)))
        · exact ⟨n, hIco, rfl⟩
  have hIntL_disj_R : Disjoint (L.core.modes \ L.core.boundary) Rnet.core.modes := by
    refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
    obtain ⟨n, hIco, rfl⟩ := hIntL_inIco e h1; have := Finset.mem_Ico.mp hIco
    rcases Rnet.hInrM n h2 with ⟨v, hvz, rfl⟩ | hIcoR
    · have := hCutRLt v hvz; omega
    · have := Finset.mem_Ico.mp hIcoR; omega
  have hIntR_disj_L : Disjoint (Rnet.core.modes \ Rnet.core.boundary) L.core.modes := by
    refine Finset.disjoint_left.mpr fun e h2 h1 => ?_
    obtain ⟨n, hIco, rfl⟩ := hIntR_inIco e h2; have := Finset.mem_Ico.mp hIco
    rcases L.hInrM n h1 with ⟨v, hvy, rfl⟩ | hIcoL
    · have := hCutLLt v hvy; have := L.hm01; omega
    · have := Finset.mem_Ico.mp hIcoL; omega
  have hMM_inr_lt : ∀ n : Nat, Sum.inr n ∈ core_mm.modes → n < shLo := by
    intro n hn; rw [hMMM, hBMM] at hn
    rcases Finset.mem_union.mp hn with hB | hR
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hB
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with h | h | h | h | h | h
      · have := Sum.inr.inj h; have := (hSplitLt i).1; omega
      · have := Sum.inr.inj h; have := (hSplitLt i).2.1; omega
      · have := Sum.inr.inj h; have := (hSplitLt i).2.2.1; omega
      · have := Sum.inr.inj h; have := (hSplitLt i).2.2.2; omega
      · have := Sum.inr.inj h
        have := hCutLt _ (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hvxMem i)).1).1; omega
      · have := Sum.inr.inj h
        have := hCutLt _ (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hvzMem i)).1).1; omega
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hR; have := Sum.inr.inj hi; have := (hRMOdd i).2.2; omega
  have hIntLR0_disj_MM : Disjoint (core_lr0.modes \ core_lr0.boundary) core_mm.modes := by
    refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
    obtain ⟨hM1, hNB1⟩ := Finset.mem_sdiff.mp h1
    have hInr : ∃ n, e = Sum.inr n ∧ shLo ≤ n := by
      by_cases hInB : e ∈ L.core.boundary ∪ Rnet.core.boundary
      · have hSh : e ∈ shYZSet := by by_contra hns; exact hNB1 (Finset.mem_sdiff.mpr ⟨hInB, hns⟩)
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hSh; exact ⟨shYZ v, rfl, (hShGe v).1⟩
      · rcases Finset.mem_union.mp hM1 with hlM | hrM
        · obtain ⟨n, hIco, rfl⟩ := hIntL_inIco e (Finset.mem_sdiff.mpr ⟨hlM, fun h => hInB (Finset.mem_union_left _ h)⟩)
          exact ⟨n, rfl, le_trans hShLo.2 (Finset.mem_Ico.mp hIco).1⟩
        · obtain ⟨n, hIco, rfl⟩ := hIntR_inIco e
            (Finset.mem_sdiff.mpr ⟨hrM, fun h => hInB (Finset.mem_union_right _ h)⟩)
          exact ⟨n, rfl, le_trans hShLo.2 (le_trans L.hm01 (Finset.mem_Ico.mp hIco).1)⟩
    obtain ⟨n, rfl, hGe⟩ := hInr; exact absurd (hMM_inr_lt n h2) (not_lt_of_ge hGe)
  have hIntMM_disj_LR0 : Disjoint (core_mm.modes \ core_mm.boundary) core_lr0.modes := by
    refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
    obtain ⟨hM1, hNB1⟩ := Finset.mem_sdiff.mp h1; rw [hMMM] at hM1
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ((Finset.mem_union.mp hM1).resolve_left hNB1)
    have hOdd : rM i % 2 = 1 := (hRMOdd i).1
    have hLt1 : rM i < m1 := lt_of_lt_of_le (hRMOdd i).2.2 hShLo.2
    rcases Finset.mem_union.mp h2 with hlM | hrM
    · rcases L.hInrM (rM i) hlM with ⟨v, hvy, hEq⟩ | hIco
      · have := hCutLEven v hvy; rw [hEq] at this; omega
      · exact absurd (Finset.mem_Ico.mp hIco).1 (not_le_of_gt hLt1)
    · rcases Rnet.hInrM (rM i) hrM with ⟨v, hvz, hEq⟩ | hIco
      · have := hCutREven v hvz; rw [hEq] at this; omega
      · exact absurd (le_trans L.hm01 (Finset.mem_Ico.mp hIco).1) (not_le_of_gt hLt1)
  exact ⟨hShYZSubLR, hBxSub, hKMM_sub, hIntL_disj_R, hIntR_disj_L, hIntLR0_disj_MM, hIntMM_disj_LR0⟩

/-- Mode range characterization (`hInrM` & `hInlM`) for the composed internal-node core network. -/
private theorem homNode_mode_bounds {R : Type} [CommRing R] (P : FiniteHypergraph) {q d w : Nat}
    (hq1 : 1 ≤ q) (hd1 : 1 ≤ d) (l r : BTree (Fin P.numE))
    (hDisjLR : ∀ e : Fin P.numE, e ∈ l.leaves → e ∈ r.leaves → False)
    (v1 m0 m1 : Nat) (hm0Le : m0 ≤ m1)
    (cutMode cutMode_l cutMode_r : Fin P.numV → Nat)
    {m : Nat} (vx vy vz : Fin m → Fin P.numV)
    (rM xLM yLM yRM zRM : Fin m → Nat) (shYZ : Fin P.numV → Nat)
    (L : HomSubNet (R := R) P hq1 hd1 w l v1 m1 cutMode_l)
    (Rnet : HomSubNet (R := R) P hq1 hd1 w r L.v1 L.m1 cutMode_r)
    (core_mm : HyperTensorNet R ((homModeTyping P q hq1).extendNat (homAuxLen q d) (homAuxLen_pos hq1 hd1)))
    (hBMM : core_mm.boundary = Finset.univ.biUnion fun i : Fin m =>
      ({Sum.inr (xLM i), Sum.inr (yLM i), Sum.inr (yRM i), Sum.inr (zRM i),
        Sum.inr (cutMode (vx i)), Sum.inr (cutMode (vz i))} : Finset ((Fin P.numE × Fin P.numV) ⊕ Nat)))
    (hMMM : core_mm.modes = core_mm.boundary ∪ Finset.univ.image fun i : Fin m => Sum.inr (rM i))
    (hvxMem : ∀ i : Fin m, vx i ∈ ((cutBoundary P (l.leaves ++ r.leaves)).toFinset ∩
      (cutBoundary P l.leaves).toFinset) \ (cutBoundary P r.leaves).toFinset)
    (hvzMem : ∀ i : Fin m, vz i ∈ ((cutBoundary P (l.leaves ++ r.leaves)).toFinset ∩
      (cutBoundary P r.leaves).toFinset) \ (cutBoundary P l.leaves).toFinset)
    (hCutL_vx : ∀ i, cutMode_l (vx i) = xLM i) (hCutL_vy : ∀ i, cutMode_l (vy i) = yLM i)
    (hCutL_rem : ∀ v ∈ ((cutBoundary P l.leaves).toFinset ∩ (cutBoundary P r.leaves).toFinset) \
      (cutBoundary P (l.leaves ++ r.leaves)).toFinset, (∀ i, vy i ≠ v) → cutMode_l v = shYZ v)
    (hCutL_keep : ∀ v ∈ (cutBoundary P l.leaves).toFinset,
      v ∉ ((cutBoundary P l.leaves).toFinset ∩ (cutBoundary P r.leaves).toFinset) \
        (cutBoundary P (l.leaves ++ r.leaves)).toFinset →
      (∀ i, vx i ≠ v) → cutMode_l v = cutMode v)
    (hCutR_vy : ∀ i, cutMode_r (vy i) = yRM i) (hCutR_vz : ∀ i, cutMode_r (vz i) = zRM i)
    (hCutR_rem : ∀ v ∈ ((cutBoundary P l.leaves).toFinset ∩ (cutBoundary P r.leaves).toFinset) \
      (cutBoundary P (l.leaves ++ r.leaves)).toFinset, (∀ i, vy i ≠ v) → cutMode_r v = shYZ v)
    (hCutR_keep : ∀ v ∈ (cutBoundary P r.leaves).toFinset,
      v ∉ ((cutBoundary P l.leaves).toFinset ∩ (cutBoundary P r.leaves).toFinset) \
        (cutBoundary P (l.leaves ++ r.leaves)).toFinset →
      (∀ i, vz i ≠ v) → cutMode_r v = cutMode v)
    (hRMOdd : ∀ i, m0 ≤ rM i ∧ rM i < m1)
    (hSplitBnd : ∀ i, (m0 ≤ xLM i ∧ xLM i < m1) ∧ (m0 ≤ yLM i ∧ yLM i < m1) ∧
      (m0 ≤ yRM i ∧ yRM i < m1) ∧ (m0 ≤ zRM i ∧ zRM i < m1))
    (hShBnd : ∀ v : Fin P.numV, m0 ≤ shYZ v ∧ shYZ v < m1) :
    (∀ n : Nat, Sum.inr n ∈ (L.core.modes ∪ Rnet.core.modes) ∪ core_mm.modes →
      (∃ v ∈ (cutBoundary P (l.leaves ++ r.leaves)).toFinset, cutMode v = n) ∨
      n ∈ Finset.Ico m0 Rnet.m1) ∧
    (∀ p : Fin P.numE × Fin P.numV, Sum.inl p ∈ (L.core.modes ∪ Rnet.core.modes) ∪ core_mm.modes →
      p.1 ∈ l.leaves ++ r.leaves ∧ P.inc p.1 p.2 = true) := by
  classical
  let C_x := (cutBoundary P (l.leaves ++ r.leaves)).toFinset
  let C_y := (cutBoundary P l.leaves).toFinset
  let C_z := (cutBoundary P r.leaves).toFinset
  let C_yz := (C_y ∩ C_z) \ C_x
  obtain ⟨hPartX, hPartY, hPartZ, _, _, _, _, _, _⟩ := cut_three_way_partition P l.leaves r.leaves hDisjLR
  have hMemX_L : ∀ v ∈ C_y, v ∉ C_yz → v ∈ C_x := fun v hv hnyz => by
    dsimp only [C_y] at hv; dsimp only [C_x]; rw [hPartY] at hv; rw [hPartX]
    simp only [Finset.mem_union] at hv ⊢; tauto
  have hMemX_R : ∀ v ∈ C_z, v ∉ C_yz → v ∈ C_x := fun v hv hnyz => by
    dsimp only [C_z] at hv; dsimp only [C_x]; rw [hPartZ] at hv; rw [hPartX]
    simp only [Finset.mem_union] at hv ⊢; tauto
  have hM1R : m1 ≤ Rnet.m1 := le_trans L.hm01 Rnet.hm01
  constructor
  · intro n hn
    rcases Finset.mem_union.mp hn with hLR | hMM
    · rcases Finset.mem_union.mp hLR with hL | hR
      · rcases L.hInrM n hL with ⟨v, hvy, rfl⟩ | hIco
        · by_cases h1 : ∃ i : Fin m, vx i = v
          · obtain ⟨i, rfl⟩ := h1; rw [hCutL_vx i]
            exact Or.inr (Finset.mem_Ico.mpr ⟨(hSplitBnd i).1.1, lt_of_lt_of_le (hSplitBnd i).1.2 hM1R⟩)
          · by_cases h2 : ∃ i : Fin m, vy i = v
            · obtain ⟨i, rfl⟩ := h2; rw [hCutL_vy i]
              exact Or.inr (Finset.mem_Ico.mpr ⟨(hSplitBnd i).2.1.1, lt_of_lt_of_le (hSplitBnd i).2.1.2 hM1R⟩)
            · by_cases h3 : v ∈ C_yz
              · rw [hCutL_rem v h3 fun i hi => h2 ⟨i, hi⟩]
                exact Or.inr (Finset.mem_Ico.mpr ⟨(hShBnd v).1, lt_of_lt_of_le (hShBnd v).2 hM1R⟩)
              · rw [hCutL_keep v hvy h3 fun i hi => h1 ⟨i, hi⟩]
                exact Or.inl ⟨v, hMemX_L v hvy h3, rfl⟩
        · have hI := Finset.mem_Ico.mp hIco
          exact Or.inr (Finset.mem_Ico.mpr ⟨le_trans hm0Le hI.1, lt_of_lt_of_le hI.2 Rnet.hm01⟩)
      · rcases Rnet.hInrM n hR with ⟨v, hvz, rfl⟩ | hIco
        · by_cases h1 : ∃ i : Fin m, vy i = v
          · obtain ⟨i, rfl⟩ := h1; rw [hCutR_vy i]
            exact Or.inr (Finset.mem_Ico.mpr ⟨(hSplitBnd i).2.2.1.1, lt_of_lt_of_le (hSplitBnd i).2.2.1.2 hM1R⟩)
          · by_cases h2 : ∃ i : Fin m, vz i = v
            · obtain ⟨i, rfl⟩ := h2; rw [hCutR_vz i]
              exact Or.inr (Finset.mem_Ico.mpr ⟨(hSplitBnd i).2.2.2.1, lt_of_lt_of_le (hSplitBnd i).2.2.2.2 hM1R⟩)
            · by_cases h3 : v ∈ C_yz
              · rw [hCutR_rem v h3 fun i hi => h1 ⟨i, hi⟩]
                exact Or.inr (Finset.mem_Ico.mpr ⟨(hShBnd v).1, lt_of_lt_of_le (hShBnd v).2 hM1R⟩)
              · rw [hCutR_keep v hvz h3 fun i hi => h2 ⟨i, hi⟩]
                exact Or.inl ⟨v, hMemX_R v hvz h3, rfl⟩
        · have hI := Finset.mem_Ico.mp hIco
          exact Or.inr (Finset.mem_Ico.mpr ⟨le_trans hm0Le (le_trans L.hm01 hI.1), hI.2⟩)
    · rw [hMMM, hBMM] at hMM
      rcases Finset.mem_union.mp hMM with hB | hR
      · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hB
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with h | h | h | h | h | h
        · rw [Sum.inr.inj h]
          exact Or.inr (Finset.mem_Ico.mpr ⟨(hSplitBnd i).1.1, lt_of_lt_of_le (hSplitBnd i).1.2 hM1R⟩)
        · rw [Sum.inr.inj h]
          exact Or.inr (Finset.mem_Ico.mpr ⟨(hSplitBnd i).2.1.1, lt_of_lt_of_le (hSplitBnd i).2.1.2 hM1R⟩)
        · rw [Sum.inr.inj h]
          exact Or.inr (Finset.mem_Ico.mpr ⟨(hSplitBnd i).2.2.1.1, lt_of_lt_of_le (hSplitBnd i).2.2.1.2 hM1R⟩)
        · rw [Sum.inr.inj h]
          exact Or.inr (Finset.mem_Ico.mpr ⟨(hSplitBnd i).2.2.2.1, lt_of_lt_of_le (hSplitBnd i).2.2.2.2 hM1R⟩)
        · exact Or.inl ⟨vx i, (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hvxMem i)).1).1, (Sum.inr.inj h).symm⟩
        · exact Or.inl ⟨vz i, (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hvzMem i)).1).1, (Sum.inr.inj h).symm⟩
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hR; rw [← Sum.inr.inj hi]
        exact Or.inr (Finset.mem_Ico.mpr ⟨(hRMOdd i).1, lt_of_lt_of_le (hRMOdd i).2 hM1R⟩)
  · intro p hp
    rcases Finset.mem_union.mp hp with hLR | hMM
    · rcases Finset.mem_union.mp hLR with hL | hR
      · obtain ⟨h1, h2⟩ := L.hInlM p hL; exact ⟨List.mem_append_left _ h1, h2⟩
      · obtain ⟨h1, h2⟩ := Rnet.hInlM p hR; exact ⟨List.mem_append_right _ h1, h2⟩
    · exfalso; rw [hMMM, hBMM] at hMM
      rcases Finset.mem_union.mp hMM with hB | hR
      · obtain ⟨_, _, hi⟩ := Finset.mem_biUnion.mp hB
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with h | h | h | h | h | h <;> cases h
      · obtain ⟨_, _, hi⟩ := Finset.mem_image.mp hR; cases hi

/-- Helper constructing the `HomSubNet` package for an internal node `.node l r`. -/
private theorem homSubNet_of_node {R : Type} [CommRing R] (P : FiniteHypergraph) {q d : Nat}
    (hq : 2 ≤ q) (hd : q * q ≤ d) (B : BilinearDecomp R (matMulTensor R q q q) d) (w : Nat)
    (l r : BTree (Fin P.numE))
    (ihl : ∀ (v0 m0 : Nat) (cutMode : Fin P.numV → Nat),
      l.leaves.Nodup → l.internalOrder P ≤ w → cutOrder P l.leaves ≤ w →
      (∀ v ∈ (cutBoundary P l.leaves).toFinset, cutMode v % 2 = 0) →
      (∀ v ∈ (cutBoundary P l.leaves).toFinset, cutMode v < m0) →
      (∀ v₁ ∈ (cutBoundary P l.leaves).toFinset, ∀ v₂ ∈ (cutBoundary P l.leaves).toFinset,
        cutMode v₁ = cutMode v₂ → v₁ = v₂) →
      Nonempty (HomSubNet (R := R) P (q := q) (d := d) (by omega) (by nlinarith) w l v0 m0 cutMode))
    (ihr : ∀ (v0 m0 : Nat) (cutMode : Fin P.numV → Nat),
      r.leaves.Nodup → r.internalOrder P ≤ w → cutOrder P r.leaves ≤ w →
      (∀ v ∈ (cutBoundary P r.leaves).toFinset, cutMode v % 2 = 0) →
      (∀ v ∈ (cutBoundary P r.leaves).toFinset, cutMode v < m0) →
      (∀ v₁ ∈ (cutBoundary P r.leaves).toFinset, ∀ v₂ ∈ (cutBoundary P r.leaves).toFinset,
        cutMode v₁ = cutMode v₂ → v₁ = v₂) →
      Nonempty (HomSubNet (R := R) P (q := q) (d := d) (by omega) (by nlinarith) w r v0 m0 cutMode))
    (v0 m0 : Nat) (cutMode : Fin P.numV → Nat)
    (hNd : (BTree.node l r).leaves.Nodup) (hOrd : (BTree.node l r).internalOrder P ≤ w)
    (hCut : cutOrder P (BTree.node l r).leaves ≤ w)
    (hCutEven : ∀ v ∈ (cutBoundary P (BTree.node l r).leaves).toFinset, cutMode v % 2 = 0)
    (hCutLt : ∀ v ∈ (cutBoundary P (BTree.node l r).leaves).toFinset, cutMode v < m0)
    (hCutInj : ∀ v₁ ∈ (cutBoundary P (BTree.node l r).leaves).toFinset,
      ∀ v₂ ∈ (cutBoundary P (BTree.node l r).leaves).toFinset, cutMode v₁ = cutMode v₂ → v₁ = v₂) :
    Nonempty (HomSubNet (R := R) P (q := q) (d := d) (by omega) (by nlinarith) w (.node l r) v0 m0 cutMode) := by
  classical
  have hq1 : 1 ≤ q := by omega
  have hd1 : 1 ≤ d := by nlinarith
  let J_ext := (homModeTyping P q hq1).extendNat (homAuxLen q d) (homAuxLen_pos hq1 hd1)
  rw [BTree.leaves] at hNd hCut hCutEven hCutLt hCutInj
  obtain ⟨hNdL, hNdR, hDisjLR_list⟩ := List.nodup_append.mp hNd
  have hDisjLR : ∀ e : Fin P.numE, e ∈ l.leaves → e ∈ r.leaves → False :=
    fun e h1 h2 => hDisjLR_list e h1 e h2 rfl
  rw [BTree.internalOrder_le_iff] at hOrd
  obtain ⟨hCutL, hCutR, hOrdL, hOrdR⟩ := hOrd
  let C_x := (cutBoundary P (l.leaves ++ r.leaves)).toFinset
  let C_y := (cutBoundary P l.leaves).toFinset
  let C_z := (cutBoundary P r.leaves).toFinset
  let C_xyz := C_x ∩ C_y ∩ C_z
  let C_xy := (C_x ∩ C_y) \ C_z
  let C_xz := (C_x ∩ C_z) \ C_y
  let C_yz := (C_y ∩ C_z) \ C_x
  obtain ⟨hPartX, hPartY, hPartZ, hD_xy_xz, hD_xy_yz, hD_xy_xyz, hD_xz_yz, hD_xz_xyz, hD_yz_xyz⟩ :=
    cut_three_way_partition P l.leaves r.leaves hDisjLR
  let a := C_xy.card
  let b := C_yz.card
  let c := C_xz.card
  let u := C_xyz.card
  let m := min a (min b c)
  have hPartX' : C_x = (C_xy ∪ C_xz) ∪ C_xyz := hPartX
  have hPartY' : C_y = (C_xy ∪ C_yz) ∪ C_xyz := hPartY
  have hPartZ' : C_z = (C_xz ∪ C_yz) ∪ C_xyz := hPartZ
  have hCardX : a + c + u ≤ w := by
    have h1 : C_x.card = a + c + u := by
      rw [hPartX', Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hD_xy_xyz, hD_xz_xyz⟩),
        Finset.card_union_of_disjoint hD_xy_xz]
    have h2 : C_x.card ≤ cutOrder P (l.leaves ++ r.leaves) := List.toFinset_card_le _
    omega
  have hCardY : a + b + u ≤ w := by
    have h1 : C_y.card = a + b + u := by
      rw [hPartY', Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hD_xy_xyz, hD_yz_xyz⟩),
        Finset.card_union_of_disjoint hD_xy_yz]
    have h2 : C_y.card ≤ cutOrder P l.leaves := List.toFinset_card_le _
    omega
  have hCardZ : b + c + u ≤ w := by
    have h1 : C_z.card = c + b + u := by
      rw [hPartZ', Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hD_xz_xyz, hD_yz_xyz⟩),
        Finset.card_union_of_disjoint hD_xz_yz]
    have h2 : C_z.card ≤ cutOrder P r.leaves := List.toFinset_card_le _
    omega
  let F := d ^ m * q ^ ((a - m) + (b - m) + (c - m) + u)
  obtain ⟨hF2, _, _⟩ := homNode_arith hd hd1 hCardY hCardZ hCardX
  have hFPos : 1 ≤ F := Nat.mul_pos (Nat.one_le_pow _ _ hd1) (Nat.one_le_pow _ _ hq1)
  let e_xy : Fin a ≃ C_xy := (Finset.equivFin C_xy).symm
  let e_yz : Fin b ≃ C_yz := (Finset.equivFin C_yz).symm
  let e_xz : Fin c ≃ C_xz := (Finset.equivFin C_xz).symm
  let vx : Fin m → Fin P.numV := fun i => (e_xy ⟨i.1, by omega⟩).1
  let vy : Fin m → Fin P.numV := fun i => (e_yz ⟨i.1, by omega⟩).1
  let vz : Fin m → Fin P.numV := fun i => (e_xz ⟨i.1, by omega⟩).1
  have hvxMem : ∀ i : Fin m, vx i ∈ C_xy := fun i => (e_xy ⟨i.1, by omega⟩).2
  have hvyMem : ∀ i : Fin m, vy i ∈ C_yz := fun i => (e_yz ⟨i.1, by omega⟩).2
  have hvzMem : ∀ i : Fin m, vz i ∈ C_xz := fun i => (e_xz ⟨i.1, by omega⟩).2
  have hvxInj : Function.Injective vx := fun i j h => by
    have hSub : e_xy ⟨i.1, by omega⟩ = e_xy ⟨j.1, by omega⟩ := Subtype.ext h
    exact Fin.ext (congrArg (Fin.val (n := a)) (e_xy.injective hSub))
  have hvyInj : Function.Injective vy := fun i j h => by
    have hSub : e_yz ⟨i.1, by omega⟩ = e_yz ⟨j.1, by omega⟩ := Subtype.ext h
    exact Fin.ext (congrArg (Fin.val (n := b)) (e_yz.injective hSub))
  have hvzInj : Function.Injective vz := fun i j h => by
    have hSub : e_xz ⟨i.1, by omega⟩ = e_xz ⟨j.1, by omega⟩ := Subtype.ext h
    exact Fin.ext (congrArg (Fin.val (n := c)) (e_xz.injective hSub))
  let m0' := 2 * m0
  let rM : Fin m → Nat := fun i => m0' + 2 * i.1 + 1
  let xLM : Fin m → Nat := fun i => m0' + 2 * m + 2 * i.1
  let yLM : Fin m → Nat := fun i => m0' + 4 * m + 2 * i.1
  let yRM : Fin m → Nat := fun i => m0' + 6 * m + 2 * i.1
  let zRM : Fin m → Nat := fun i => m0' + 8 * m + 2 * i.1
  let shYZ : Fin P.numV → Nat := fun v => m0' + 10 * m + 2 * v.1
  let m1 := m0' + 10 * m + 2 * P.numV
  let v1 := v0 + 3 * m
  let cutMode_l : Fin P.numV → Nat := fun v =>
    if h1 : ∃ i : Fin m, vx i = v then xLM h1.choose
    else if h2 : ∃ i : Fin m, vy i = v then yLM h2.choose
    else if v ∈ C_yz then shYZ v
    else cutMode v
  let cutMode_r : Fin P.numV → Nat := fun v =>
    if h1 : ∃ i : Fin m, vy i = v then yRM h1.choose
    else if h2 : ∃ i : Fin m, vz i = v then zRM h2.choose
    else if v ∈ C_yz then shYZ v
    else cutMode v
  have hCutL_vx : ∀ i : Fin m, cutMode_l (vx i) = xLM i := fun i => by
    have hEx : ∃ j : Fin m, vx j = vx i := ⟨i, rfl⟩
    dsimp only [cutMode_l]; simp only [hEx, ↓reduceDIte]; rw [hvxInj hEx.choose_spec]
  have hCutL_vy : ∀ i : Fin m, cutMode_l (vy i) = yLM i := fun i => by
    have hN1 : ¬∃ j : Fin m, vx j = vy i := fun ⟨j, hj⟩ =>
      Finset.disjoint_left.mp hD_xy_yz (hvxMem j) (hj ▸ hvyMem i)
    have hEx : ∃ j : Fin m, vy j = vy i := ⟨i, rfl⟩
    dsimp only [cutMode_l]; simp only [hN1, hEx, ↓reduceDIte]; rw [hvyInj hEx.choose_spec]
  have hCutL_rem : ∀ v ∈ C_yz, (∀ i : Fin m, vy i ≠ v) → cutMode_l v = shYZ v := fun v hv hny => by
    have hN1 : ¬∃ j : Fin m, vx j = v := fun ⟨j, hj⟩ => Finset.disjoint_left.mp hD_xy_yz (hvxMem j) (hj ▸ hv)
    have hN2 : ¬∃ j : Fin m, vy j = v := fun ⟨j, hj⟩ => hny j hj
    dsimp only [cutMode_l]; simp only [hN1, hN2, hv, ↓reduceDIte, ↓reduceIte]
  have hCutL_keep : ∀ v ∈ C_y, v ∉ C_yz → (∀ i : Fin m, vx i ≠ v) → cutMode_l v = cutMode v :=
    fun v _ hnyz hnx => by
      have hN1 : ¬∃ j : Fin m, vx j = v := fun ⟨j, hj⟩ => hnx j hj
      have hN2 : ¬∃ j : Fin m, vy j = v := fun ⟨j, hj⟩ => hnyz (hj ▸ hvyMem j)
      dsimp only [cutMode_l]; simp only [hN1, hN2, hnyz, ↓reduceDIte, ↓reduceIte]
  have hCutR_vy : ∀ i : Fin m, cutMode_r (vy i) = yRM i := fun i => by
    have hEx : ∃ j : Fin m, vy j = vy i := ⟨i, rfl⟩
    dsimp only [cutMode_r]; simp only [hEx, ↓reduceDIte]; rw [hvyInj hEx.choose_spec]
  have hCutR_vz : ∀ i : Fin m, cutMode_r (vz i) = zRM i := fun i => by
    have hN1 : ¬∃ j : Fin m, vy j = vz i := fun ⟨j, hj⟩ =>
      Finset.disjoint_right.mp hD_xz_yz (hvyMem j) (hj ▸ hvzMem i)
    have hEx : ∃ j : Fin m, vz j = vz i := ⟨i, rfl⟩
    dsimp only [cutMode_r]; simp only [hN1, hEx, ↓reduceDIte]; rw [hvzInj hEx.choose_spec]
  have hCutR_rem : ∀ v ∈ C_yz, (∀ i : Fin m, vy i ≠ v) → cutMode_r v = shYZ v := fun v hv hny => by
    have hN1 : ¬∃ j : Fin m, vy j = v := fun ⟨j, hj⟩ => hny j hj
    have hN2 : ¬∃ j : Fin m, vz j = v := fun ⟨j, hj⟩ => Finset.disjoint_left.mp hD_xz_yz (hvzMem j) (hj ▸ hv)
    dsimp only [cutMode_r]; simp only [hN1, hN2, hv, ↓reduceDIte, ↓reduceIte]
  have hCutR_keep : ∀ v ∈ C_z, v ∉ C_yz → (∀ i : Fin m, vz i ≠ v) → cutMode_r v = cutMode v :=
    fun v _ hnyz hnz => by
      have hN1 : ¬∃ j : Fin m, vy j = v := fun ⟨j, hj⟩ => hnyz (hj ▸ hvyMem j)
      have hN2 : ¬∃ j : Fin m, vz j = v := fun ⟨j, hj⟩ => hnz j hj
      dsimp only [cutMode_r]; simp only [hN1, hN2, hnyz, ↓reduceDIte, ↓reduceIte]
  have hMemX_L : ∀ v ∈ C_y, v ∉ C_yz → v ∈ C_x := fun v hv hnyz => by
    rw [hPartY'] at hv; rw [hPartX']; simp only [Finset.mem_union] at hv ⊢; tauto
  have hMemX_R : ∀ v ∈ C_z, v ∉ C_yz → v ∈ C_x := fun v hv hnyz => by
    rw [hPartZ'] at hv; rw [hPartX']; simp only [Finset.mem_union] at hv ⊢; tauto
  obtain ⟨hCutLEven, hCutLLt, hCutLInj⟩ :=
    homNode_childCutMode_props P m m0 (2 * m) (4 * m) (by omega) (by omega) (by omega) (by omega)
      C_x C_y C_yz hMemX_L cutMode hCutEven hCutLt hCutInj vx vy
  obtain ⟨hCutREven, hCutRLt, hCutRInj⟩ :=
    homNode_childCutMode_props P m m0 (6 * m) (8 * m) (by omega) (by omega) (by omega) (by omega)
      C_x C_z C_yz hMemX_R cutMode hCutEven hCutLt hCutInj vy vz
  obtain ⟨L⟩ := ihl v1 m1 cutMode_l hNdL hOrdL hCutL hCutLEven hCutLLt hCutLInj
  obtain ⟨Rnet⟩ := ihr L.v1 L.m1 cutMode_r hNdR hOrdR hCutR hCutREven
    (fun v hv => lt_of_lt_of_le (hCutRLt v hv) L.hm01) hCutRInj
  obtain ⟨core_mm, hBMM, hVMM, hMMM, hIncMM, hLoopMM, hEvalMM⟩ :=
    exists_mmBatchCore (J := J_ext) B v0 m
      (fun i => Sum.inr (xLM i)) (fun i => Sum.inr (yLM i))
      (fun i => Sum.inr (yRM i)) (fun i => Sum.inr (zRM i))
      (fun i => Sum.inr (cutMode (vx i))) (fun i => Sum.inr (cutMode (vz i)))
      (fun i => Sum.inr (rM i))
      (fun i => by
        have hvxX : vx i ∈ C_x := (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hvxMem i)).1).1
        have hvzX : vz i ∈ C_x := (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hvzMem i)).1).1
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (change homAuxLen q d _ = _; simp only [homAuxLen])
        · have : (m0' + 2 * m + 2 * i.1) % 2 = 0 := by dsimp only [m0']; omega
          simp [xLM, this]
        · have : (m0' + 4 * m + 2 * i.1) % 2 = 0 := by dsimp only [m0']; omega
          simp [yLM, this]
        · have : (m0' + 6 * m + 2 * i.1) % 2 = 0 := by dsimp only [m0']; omega
          simp [yRM, this]
        · have : (m0' + 8 * m + 2 * i.1) % 2 = 0 := by dsimp only [m0']; omega
          simp [zRM, this]
        · simp [hCutEven _ hvxX]
        · simp [hCutEven _ hvzX]
        · have : (m0' + 2 * i.1 + 1) % 2 ≠ 0 := by dsimp only [m0']; omega
          simp [rM, this])
      (fun i j => by
        have hvxX : vx j ∈ C_x := (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hvxMem j)).1).1
        have hvzX : vz j ∈ C_x := (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hvzMem j)).1).1
        have h1 := hCutLt _ hvxX; have h2 := hCutLt _ hvzX; have hi := i.2; have hj := j.2
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          (intro h; have hN := Sum.inr.inj h; dsimp only [rM, xLM, yLM, yRM, zRM, m0'] at hN; omega))
      (fun i j hne h => hne (Fin.ext (by have hN := Sum.inr.inj h; dsimp only [rM] at hN; omega)))
  have hDisjV_lr : Disjoint L.core.verts Rnet.core.verts := by
    refine Finset.disjoint_left.mpr fun z hz1 hz2 => ?_
    have := Finset.mem_Ico.mp (L.hVSub hz1); have := Finset.mem_Ico.mp (Rnet.hVSub hz2); omega
  let remCyz : Finset (Fin P.numV) := C_yz.filter fun v => ∀ i : Fin m, vy i ≠ v
  let shYZSet : Finset ((Fin P.numE × Fin P.numV) ⊕ Nat) := remCyz.image fun v => Sum.inr (shYZ v)
  let B_mid := (L.core.boundary ∪ Rnet.core.boundary) \ shYZSet
  let core_lr0 := disjointUnionCore L.core Rnet.core hDisjV_lr B_mid Finset.sdiff_subset
  let B_out : Finset ((Fin P.numE × Fin P.numV) ⊕ Nat) :=
    (l.leaves ++ r.leaves).toFinset.biUnion (fun e => embedModes (homEdgeSocket P e)) ∪
    C_x.image (fun v => Sum.inr (cutMode v))
  have hDisjV_mm : Disjoint core_lr0.verts core_mm.verts := by
    refine Finset.disjoint_left.mpr fun z hz1 hz2 => ?_
    rw [hVMM, Finset.mem_Ico] at hz2
    rcases Finset.mem_union.mp hz1 with hzl | hzr
    · have := Finset.mem_Ico.mp (L.hVSub hzl); dsimp only [v1] at *; omega
    · have := Finset.mem_Ico.mp (Rnet.hVSub hzr); have := L.hv01; dsimp only [v1] at *; omega
  obtain ⟨hShYZSubLR, hBxSub, hKMM_sub, hIntL_disj_R, hIntR_disj_L, hIntLR0_disj_MM, hIntMM_disj_LR0⟩ :=
    homNode_disj_and_KMM P hq1 hd1 l r hDisjLR v1 m0 m1 (by dsimp only [m1, m0']; omega)
      cutMode cutMode_l cutMode_r vx vy vz rM xLM yLM yRM zRM shYZ L Rnet core_mm hDisjV_lr
      hBMM hMMM hCutLt hCutLEven hCutREven hCutLLt hCutRLt hvxMem hvyMem hvzMem
      hCutL_vx hCutL_vy hCutL_rem hCutL_keep hCutR_vy hCutR_vz hCutR_rem hCutR_keep
      (m0' + 10 * m) ⟨by dsimp only [m0']; omega, by dsimp only [m1]; omega⟩
      (fun i => ⟨by dsimp only [rM, m0']; omega, by dsimp only [rM, m0']; omega,
        by have := i.2; dsimp only [rM]; omega⟩)
      (fun i => by have := i.2; dsimp only [xLM, yLM, yRM, zRM]; omega)
      (fun v => ⟨by dsimp only [shYZ]; omega, by have := v.2; dsimp only [shYZ, m1]; omega⟩)
  let core := disjointUnionCore core_lr0 core_mm hDisjV_mm B_out hBxSub
  have hLoopLR0 : core_lr0.IsLoopless :=
    disjointUnionCore_isLoopless L.core Rnet.core hDisjV_lr B_mid Finset.sdiff_subset L.hLoop Rnet.hLoop (by
      rw [Finset.sdiff_sdiff_eq_self (Finset.Subset.trans hShYZSubLR
        (Finset.Subset.trans Finset.inter_subset_left Finset.subset_union_left))]
      exact hShYZSubLR)
  have hLoop : core.IsLoopless :=
    disjointUnionCore_isLoopless core_lr0 core_mm hDisjV_mm B_out hBxSub hLoopLR0 hLoopMM hKMM_sub
  obtain ⟨hInrM_core, hInlM_core⟩ :=
    homNode_mode_bounds P hq1 hd1 l r hDisjLR v1 m0 m1 (by dsimp only [m1, m0']; omega)
      cutMode cutMode_l cutMode_r vx vy vz rM xLM yLM yRM zRM shYZ L Rnet core_mm
      hBMM hMMM hvxMem hvzMem hCutL_vx hCutL_vy hCutL_rem hCutL_keep
      hCutR_vy hCutR_vz hCutR_rem hCutR_keep
      (fun i => ⟨by dsimp only [rM, m0']; omega, by have := i.2; dsimp only [rM, m1, m0']; omega⟩)
      (fun i => by have := i.2; dsimp only [xLM, yLM, yRM, zRM, m1, m0']; omega)
      (fun v => ⟨by dsimp only [shYZ, m0']; omega, by have := v.2; dsimp only [shYZ, m1, m0']; omega⟩)
  -- Exact evaluation via `homNode_evalLR0` and `homNode_evalCore`.
  have hEvalLR0 := (homNode_evalLR0 (R := R) P hq1 hd1 l r hDisjLR v1 m1 L.v1 L.m1
    cutMode cutMode_l cutMode_r L Rnet hDisjV_lr hIntL_disj_R hIntR_disj_L vy shYZ
    (fun v => by dsimp only [shYZ, m0']; omega)
    (fun v₁ v₂ h => Fin.ext (by dsimp only [shYZ] at h; omega))
    hCutLInj hCutRInj
    (fun v hv hny => ⟨hCutL_rem v hv hny, hCutR_rem v hv hny⟩)
    (fun v hxyz => ⟨hCutL_keep v (Finset.mem_inter.mp (Finset.mem_inter.mp hxyz).1).2
        (Finset.disjoint_right.mp hD_yz_xyz hxyz)
        (fun i hi => Finset.disjoint_left.mp hD_xy_xyz (hvxMem i) (hi ▸ hxyz)),
      hCutR_keep v (Finset.mem_inter.mp hxyz).2
        (Finset.disjoint_right.mp hD_yz_xyz hxyz)
        (fun i hi => Finset.disjoint_left.mp hD_xz_xyz (hvzMem i) (hi ▸ hxyz))⟩)).2
  -- Construct `HomNodeCtx` and build the execution tree `T_core`.
  let αList : List (Nat ⊕ Fin P.numE) := (List.finRange m).map fun i => Sum.inl (v0 + 3 * i.1)
  let βList : List (Nat ⊕ Fin P.numE) := (List.finRange m).map fun i => Sum.inl (v0 + 3 * i.1 + 1)
  let γList : List (Nat ⊕ Fin P.numE) := (List.finRange m).map fun i => Sum.inl (v0 + 3 * i.1 + 2)
  let TL' := foldLeftBTree.foldLeftBTreeAux L.T_core αList
  let TR' := foldLeftBTree.foldLeftBTreeAux Rnet.T_core βList
  let T_core := foldLeftBTree.foldLeftBTreeAux (.node TL' TR') γList
  let ctx : HomNodeCtx (R := R) P hq1 hd hd1 w :=
    { l := l, r := r, hDisjLR := hDisjLR, v0 := v0, m0 := m0, v1 := v1, m1 := m1
      cutMode := cutMode, cutMode_l := cutMode_l, cutMode_r := cutMode_r
      m := m, vx := vx, vy := vy, vz := vz
      rM := rM, xLM := xLM, yLM := yLM, yRM := yRM, zRM := zRM, shYZ := shYZ
      L := L, Rnet := Rnet, core_mm := core_mm, core := core
      hv1Eq := rfl, hm0' := by dsimp only [m1, m0']; omega
      hCutEven := hCutEven, hCutLt := hCutLt, hCutLLt := hCutLLt, hCutRLt := hCutRLt
      hCutLEven := hCutLEven, hCutREven := hCutREven
      hvxMem := hvxMem, hvyMem := hvyMem, hvzMem := hvzMem
      hvxInj := hvxInj, hvyInj := hvyInj, hvzInj := hvzInj
      hCutL_vx := hCutL_vx, hCutL_vy := hCutL_vy, hCutL_rem := hCutL_rem, hCutL_keep := hCutL_keep
      hCutR_vy := hCutR_vy, hCutR_vz := hCutR_vz, hCutR_rem := hCutR_rem, hCutR_keep := hCutR_keep
      hRMOdd := fun i => ⟨by dsimp only [rM, m0']; omega, by dsimp only [rM, m0']; omega,
        by have := i.2; dsimp only [rM, m1, m0']; omega⟩
      hRMInj := fun i j h => Fin.ext (by dsimp only [rM] at h; omega)
      hSplitEven := fun i => ⟨by dsimp only [xLM, m0']; omega, by dsimp only [yLM, m0']; omega,
        by dsimp only [yRM, m0']; omega, by dsimp only [zRM, m0']; omega⟩
      hSplitBnd := fun i => by have := i.2; dsimp only [xLM, yLM, yRM, zRM, m1, m0']; omega
      hSplitInj := ⟨fun i j h => Fin.ext (by dsimp only [xLM] at h; omega),
        fun i j h => Fin.ext (by dsimp only [yLM] at h; omega),
        fun i j h => Fin.ext (by dsimp only [yRM] at h; omega),
        fun i j h => Fin.ext (by dsimp only [zRM] at h; omega)⟩
      hSplitDisj := fun i j => by have := i.2; have := j.2; dsimp only [xLM, yLM, yRM, zRM]; omega
      hShSpec := fun v => ⟨by dsimp only [shYZ, m0']; omega, by dsimp only [shYZ, m0']; omega,
        by have := v.2; dsimp only [shYZ, m1, m0']; omega,
        fun i => by have := i.2; dsimp only [shYZ, xLM, yLM, yRM, zRM]; omega⟩
      hVMM := hVMM, hIncMM := hIncMM, hCoreV := rfl, hCoreM := rfl, hCoreB := rfl
      hCoreIncL := fun u hu => (disjointUnionCore_inc_left core_lr0 core_mm hDisjV_mm _ _
        (Finset.mem_union_left _ hu)).trans (disjointUnionCore_inc_left L.core Rnet.core hDisjV_lr _ _ hu)
      hCoreIncR := fun u hu => (disjointUnionCore_inc_left core_lr0 core_mm hDisjV_mm _ _
        (Finset.mem_union_right _ hu)).trans (disjointUnionCore_inc_right L.core Rnet.core hDisjV_lr _ _ hu)
      hCoreIncMM := fun u hu => disjointUnionCore_inc_right core_lr0 core_mm hDisjV_mm _ _ hu
      hCardY := hCardY, hCardZ := hCardZ, hCardX := hCardX, hmEq := rfl }
  -- Verify `homNode_evalCore` cleanly using exact disjointness hypotheses.
  have hEvalFinal := homNode_evalCore (R := R) P hq1 hd1 l r hDisjLR
    m0 cutMode cutMode_l cutMode_r vx vy vz xLM yLM yRM zRM
    hCutEven hCutLt hvxMem hvyMem hvzMem
    hCutL_vx hCutL_vy hCutR_vy hCutR_vz hCutL_keep hCutR_keep
    ctx.hSplitEven
    (fun i => ⟨(ctx.hSplitBnd i).1.1, (ctx.hSplitBnd i).2.1.1,
      (ctx.hSplitBnd i).2.2.1.1, (ctx.hSplitBnd i).2.2.2.1⟩)
    ctx.hSplitInj ctx.hSplitDisj
    core_lr0 core_mm hDisjV_mm hIntLR0_disj_MM hIntMM_disj_LR0 hBMM
    B_out rfl hBxSub hKMM_sub
    (fun e he v hv => Finset.mem_sdiff.mpr ⟨by
      rcases List.mem_append.mp he with h | h
      · exact Finset.mem_union_left _ (L.hB.symm ▸ Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨e, List.mem_toFinset.mpr h,
            Finset.mem_map.mpr ⟨(e, v), (mem_homEdgeSocket P e _).mpr ⟨rfl, hv⟩, rfl⟩⟩))
      · exact Finset.mem_union_right _ (Rnet.hB.symm ▸ Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨e, List.mem_toFinset.mpr h,
            Finset.mem_map.mpr ⟨(e, v), (mem_homEdgeSocket P e _).mpr ⟨rfl, hv⟩, rfl⟩⟩)),
      fun h => by obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp h; cases hEq⟩)
    (fun v hvy hNotRem => Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _
      (L.hB.symm ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hvy)),
      fun h => by
        obtain ⟨w, hw, hEq⟩ := Finset.mem_image.mp h
        obtain ⟨hwyz, hny⟩ := Finset.mem_filter.mp hw
        have hwy : w ∈ C_y := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hwyz).1).1
        exact hNotRem ((hCutLInj w hwy v hvy ((hCutL_rem w hwyz hny).trans (Sum.inr.inj hEq))) ▸ hw)⟩)
    (fun v hvz hNotRem => Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _
      (Rnet.hB.symm ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hvz)),
      fun h => by
        obtain ⟨w, hw, hEq⟩ := Finset.mem_image.mp h
        obtain ⟨hwyz, hny⟩ := Finset.mem_filter.mp hw
        have hwz : w ∈ C_z := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hwyz).1).2
        exact hNotRem ((hCutRInj w hwz v hvz ((hCutR_rem w hwyz hny).trans (Sum.inr.inj hEq))) ▸ hw)⟩)
    hEvalLR0 hEvalMM
  refine ⟨{
    core := core
    hB := rfl
    v1 := Rnet.v1
    m1 := Rnet.m1
    T_core := T_core
    M_int := max F (max L.M_int Rnet.M_int)
    hv01 := le_trans (by dsimp only [v1]; omega) (le_trans L.hv01 Rnet.hv01)
    hm01 := le_trans (by dsimp only [m1, m0']; omega) (le_trans L.hm01 Rnet.hm01)
    hMIntPos := le_trans hFPos (le_max_left _ _)
    hMIntSq := by
      rcases le_total F (max L.M_int Rnet.M_int) with h1 | h2
      · rw [max_eq_right h1]
        rcases le_total L.M_int Rnet.M_int with h3 | h4
        · rw [max_eq_right h3]; exact Rnet.hMIntSq
        · rw [max_eq_left h4]; exact L.hMIntSq
      · rw [max_eq_left h2]; exact hF2
    hVSub := fun z hz => by
      rcases Finset.mem_union.mp hz with hzLR | hzMM
      · rcases Finset.mem_union.mp hzLR with hzL | hzR
        · have := Finset.mem_Ico.mp (L.hVSub hzL); have := Rnet.hv01
          exact Finset.mem_Ico.mpr ⟨by dsimp only [v1] at *; omega, by omega⟩
        · have := Finset.mem_Ico.mp (Rnet.hVSub hzR); have := L.hv01
          exact Finset.mem_Ico.mpr ⟨by dsimp only [v1] at *; omega, by omega⟩
      · rw [hVMM, Finset.mem_Ico] at hzMM; have := L.hv01; have := Rnet.hv01
        exact Finset.mem_Ico.mpr ⟨hzMM.1, by dsimp only [v1] at *; omega⟩
    hInrM := hInrM_core
    hInlM := hInlM_core
    hLoop := hLoop
    hEval := hEvalFinal
    hTNd := (homNode_T_core_props P v0 m v1 L.v1 Rnet.v1 rfl L.hv01 l r hDisjLR
      L.core.verts Rnet.core.verts L.hVSub Rnet.hVSub L.T_core Rnet.T_core
      L.hTNd Rnet.hTNd L.hTL Rnet.hTL).1
    hTL := by
      have hT := (homNode_T_core_props P v0 m v1 L.v1 Rnet.v1 rfl L.hv01 l r hDisjLR
        L.core.verts Rnet.core.verts L.hVSub Rnet.hVSub L.T_core Rnet.T_core
        L.hTNd Rnet.hTNd L.hTL Rnet.hTL).2
      simpa [BTree.leaves, core, disjointUnionCore, core_lr0, hVMM] using hT
    hCost := fun D sockId sockSet hS hC hSInj hDisj hCNS hSS hBA hIC =>
      homNode_cost ctx ⟨D, sockId, sockSet, hS, hC, hSInj, hDisj, hCNS, hSS, hBA, hIC⟩
  }⟩

/-- Inductive existence of `HomSubNet` for any duplicate-free branch-decomposition subtree `t`. -/
private theorem homSubNet_exists {R : Type} [CommRing R] (P : FiniteHypergraph) {q d : Nat}
    (hq : 2 ≤ q) (hd : q * q ≤ d) (B : BilinearDecomp R (matMulTensor R q q q) d) (w : Nat) :
    ∀ (t : BTree (Fin P.numE)) (v0 m0 : Nat) (cutMode : Fin P.numV → Nat),
      t.leaves.Nodup → t.internalOrder P ≤ w → cutOrder P t.leaves ≤ w →
      (∀ v ∈ (cutBoundary P t.leaves).toFinset, cutMode v % 2 = 0) →
      (∀ v ∈ (cutBoundary P t.leaves).toFinset, cutMode v < m0) →
      (∀ v₁ ∈ (cutBoundary P t.leaves).toFinset, ∀ v₂ ∈ (cutBoundary P t.leaves).toFinset,
        cutMode v₁ = cutMode v₂ → v₁ = v₂) →
      Nonempty (HomSubNet (R := R) P (q := q) (d := d) (by omega) (by nlinarith) w t v0 m0 cutMode) := by
  intro t
  induction t with
  | leaf e =>
      intro v0 m0 cutMode _ _ _ hCutEven hCutLt _
      exact homSubNet_of_leaf P hq hd w e v0 m0 cutMode hCutEven hCutLt
  | node l r ihl ihr =>
      exact homSubNet_of_node P hq hd B w l r ihl ihr

/-! ## Section 3: Main Public Theorems (`arXiv Lemma 5.6`, Strassen `(2, 7)`, & `[P2-AKK19-E5]`) -/

/-- **Parametric Branchwidth Homomorphism Contraction (`arXiv Lemma 5.6`, `[P2-AKK19-E5]`):**
for every finite hypergraph `P` (`1 ≤ P.numE`) with a branch decomposition `bd : BranchDecomp P`
of width `bd.width ≤ w`, every `[CommRing R]`, every rank-`d` matrix-multiplication decomposition
`B : BilinearDecomp R (matMulTensor R q q q) d` (`2 ≤ q`, `q^2 ≤ d`), and every `k ≥ 1`
(scaling host size `n = q^k`), the `k`-th Kronecker power `(homCountMap R P q _).kroneckerPow k`
has tensor-network complexity at most
`max (d * max_{e ∈ E(P)} (q^k)^{|e|}) (d * C_int)` where `C_int ^ 2 ≤ d ^ (w * k)`
(matching `O(max_{e ∈ E(P)} n^{|e|} + n^{w * ω₀ / 2})` with explicit `[P2-AKK19-E5]` leaf
hyperedge arity guard). -/
theorem homCount_kroneckerPow_cost_le_of_branchDecomp {R : Type} [CommRing R]
    (P : FiniteHypergraph) (hE : 1 ≤ P.numE) {w : Nat} (bd : BranchDecomp P) (hW : bd.width ≤ w)
    {q d : Nat} (hq : 2 ≤ q) (hd : q * q ≤ d)
    (B : BilinearDecomp R (matMulTensor R q q q) d) (k : Nat) (hk : 1 ≤ k) :
    let hq1 : 1 ≤ q := by omega
    ∃ C_int : Nat,
      ((homCountMap R P q hq1).kroneckerPow k).mapCost ≤
        max (d * Finset.univ.sup (fun e : Fin P.numE => (q ^ k) ^ (P.incVerts e).length))
            (d * C_int) ∧
      C_int * C_int ≤ d ^ (w * k) := by
  intro hq1
  have hd1 : 1 ≤ d := by nlinarith
  let A := homCountMap R P q hq1
  by_cases hAllNE : A.allModes.Nonempty
  · rcases bd with ⟨tree, hEmpBd, hNdBd, hCovBd⟩
    cases tree with
    | none =>
        have h0 : P.numE = 0 := hEmpBd.mp rfl; omega
    | some rootTree =>
        have hNd : rootTree.leaves.Nodup := hNdBd
        have hCov : ∀ e : Fin P.numE, e ∈ rootTree.leaves := hCovBd
        have hOrd : rootTree.internalOrder P ≤ w := by simpa [BranchDecomp.width] using hW
        have hCutEmpty : (cutBoundary P rootTree.leaves).toFinset = ∅ := by
          ext v; simp only [List.mem_toFinset, Finset.notMem_empty, iff_false]
          intro hv; obtain ⟨_, ⟨e₂, he2, _⟩⟩ := (mem_cutBoundary_iff P rootTree.leaves v).mp hv
          exact he2 (hCov e₂)
        have hCutOrd0 : cutOrder P rootTree.leaves = 0 := by
          have hEmp : cutBoundary P rootTree.leaves = [] := by
            by_contra hne; obtain ⟨v, vs, hEq⟩ := List.exists_cons_of_ne_nil hne
            have hv : v ∈ (cutBoundary P rootTree.leaves).toFinset := List.mem_toFinset.mpr (hEq ▸ List.mem_cons_self)
            rw [hCutEmpty] at hv; exact Finset.notMem_empty _ hv
          simp [cutOrder, hEmp]
        let M_leaf := Finset.univ.sup (fun e' : Fin P.numE => q ^ (P.incVerts e').length)
        obtain ⟨S⟩ := homSubNet_exists (R := R) P hq hd B w rootTree 0 0 (fun _ => 0) hNd hOrd
          (hCutOrd0.symm ▸ Nat.zero_le w)
          (fun _ _ => rfl)
          (fun v hv => by rw [hCutEmpty] at hv; exact False.elim (Finset.notMem_empty _ hv))
          (fun v₁ hv1 => by rw [hCutEmpty] at hv1; exact False.elim (Finset.notMem_empty _ hv1))
        have hLeavesUniv : rootTree.leaves.toFinset = Finset.univ := by ext e; simp [hCov e]
        have hCoreBnd : S.core.boundary = embedModes A.allModes := by
          rw [S.hB, hCutEmpty, Finset.image_empty, Finset.union_empty, hLeavesUniv]
          ext m; simp [embedModes, SocketedMultilinearMap.allModes, SocketedMultilinearMap.inModes, A, homCountMap]
        have hCoreNE : S.core.verts.Nonempty := by
          obtain ⟨p, hp⟩ := hAllNE
          have hm : (Sum.inl p : (Fin P.numE × Fin P.numV) ⊕ Nat) ∈ S.core.modes :=
            S.core.boundary_sub (hCoreBnd.symm ▸ (mem_embedModes A.allModes p).mpr hp)
          obtain ⟨u, hu, _⟩ := S.core.nondegenerate _ hm
          exact ⟨u, hu⟩
        let R_base : A.Realization :=
          { auxLen := homAuxLen q d
            auxLen_pos := homAuxLen_pos hq1 hd1
            core := S.core
            core_nonempty := hCoreNE
            core_boundary := hCoreBnd
            core_eval := fun j => by
              let i' : ModePos ((homModeTyping P q hq1).extendNat (homAuxLen q d) (homAuxLen_pos hq1 hd1))
                  S.core.boundary :=
                (equivPosOfEq hCoreBnd).symm ((embedModePos _ (homAuxLen q d) (homAuxLen_pos hq1 hd1)).symm j)
              have hE := S.hEval i'
              change S.core.evalTensor i' = A.coeff j
              rw [hE]
              dsimp only [A, homCountMap]
              have hValI' : ∀ (p : Fin P.numE × Fin P.numV) (hpA : p ∈ A.allModes) (hpB : Sum.inl p ∈ S.core.boundary),
                  (i' ⟨Sum.inl p, hpB⟩).1 = (j ⟨p, hpA⟩).1 := fun p hpA hpB => by
                dsimp only [i', equivPosOfEq, Equiv.coe_fn_symm_mk, resPos]
                have hEqS : (⟨Sum.inl p, hCoreBnd ▸ hpB⟩ : {m // m ∈ embedModes A.allModes}) =
                    ⟨Sum.inl p, (mem_embedModes A.allModes p).mpr hpA⟩ := rfl
                change ((embedModePos _ (homAuxLen q d) (homAuxLen_pos hq1 hd1)).symm j
                  ⟨Sum.inl p, hCoreBnd ▸ hpB⟩).1 = (j ⟨p, hpA⟩).1
                rw [hEqS, embedModePos_symm_inl]
              split_ifs with h1 h2 h3
              · rfl
              · exfalso; apply h2; intro p₁ p₂ hv
                have hp1 : P.inc p₁.1.1 p₁.1.2 = true := (mem_homCountMap_allModes (R := R) P q hq1 p₁.1).mp p₁.2
                have hp2 : P.inc p₂.1.1 p₂.1.2 = true := (mem_homCountMap_allModes (R := R) P q hq1 p₂.1).mp p₂.2
                have hEqV := h1.1 p₁.1.1 (hCov p₁.1.1) p₂.1.1 (hCov p₂.1.1) p₁.1.2 hp1 (hv ▸ hp2)
                have h1' := hValI' p₁.1 p₁.2 (S.hB.symm ▸ Finset.mem_union_left _
                  (Finset.mem_biUnion.mpr ⟨p₁.1.1, List.mem_toFinset.mpr (hCov p₁.1.1),
                    Finset.mem_map.mpr ⟨p₁.1, (mem_homEdgeSocket P p₁.1.1 _).mpr ⟨rfl, hp1⟩, rfl⟩⟩))
                have hP2Eq : (p₂.1.1, p₁.1.2) = p₂.1 := Prod.ext rfl hv
                have h2' := hValI' p₂.1 p₂.2 (S.hB.symm ▸ Finset.mem_union_left _
                  (Finset.mem_biUnion.mpr ⟨p₂.1.1, List.mem_toFinset.mpr (hCov p₂.1.1),
                    Finset.mem_map.mpr ⟨p₂.1, (mem_homEdgeSocket P p₂.1.1 _).mpr ⟨rfl, hp2⟩, rfl⟩⟩))
                have hEqAt : ∀ (q₁ q₂ : Fin P.numE × Fin P.numV)
                    (hq₁ : Sum.inl q₁ ∈ S.core.boundary) (hq₂ : Sum.inl q₂ ∈ S.core.boundary),
                    q₁ = q₂ → (i' ⟨Sum.inl q₁, hq₁⟩).1 = (i' ⟨Sum.inl q₂, hq₂⟩).1 := by
                  rintro q₁ _ hq₁ hq₂ rfl; rfl
                exact h1'.symm.trans (hEqV.trans ((hEqAt _ _ _ _ hP2Eq).trans h2'))
              · exfalso; apply h1
                refine ⟨fun e₁ _ e₂ _ v hv1 hv2 => ?_, fun _ _ _ _ hvc => by
                  rw [hCutEmpty] at hvc; exact False.elim (Finset.notMem_empty _ hvc)⟩
                have hm1 : (e₁, v) ∈ A.allModes := (mem_homCountMap_allModes (R := R) P q hq1 (e₁, v)).mpr hv1
                have hm2 : (e₂, v) ∈ A.allModes := (mem_homCountMap_allModes (R := R) P q hq1 (e₂, v)).mpr hv2
                exact (hValI' (e₁, v) hm1 _).trans ((h3 ⟨(e₁, v), hm1⟩ ⟨(e₂, v), hm2⟩ rfl).trans
                  (hValI' (e₂, v) hm2 _).symm)
              · rfl }
        have hLoopNet : R_base.net.IsLoopless := R_base.isLoopless_netWith S.hLoop (fun _ _ => 0)
        let T_base : BTree Nat := btreeMap (Sum.elim id R_base.sockVert) S.T_core
        have hCostBase := S.hCost R_base.net R_base.sockVert R_base.sockVertSet
          (fun e _ => by
            refine ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ e)), ?_⟩
            have hNC : R_base.sockVert e ∉ R_base.core.verts :=
              Finset.disjoint_right.mp R_base.disjoint_core_sockVertSet
                (Finset.mem_image_of_mem _ (Finset.mem_univ e))
            have hs : R_base.core.freshVert ≤ R_base.sockVert e ∧
                R_base.sockVert e - R_base.core.freshVert < P.numE := by
              dsimp only [SocketedMultilinearMap.Realization.sockVert]; exact ⟨by omega, by omega⟩
            have hIdx : (⟨R_base.sockVert e - R_base.core.freshVert, hs.2⟩ : Fin P.numE) = e :=
              Fin.ext (by dsimp only [SocketedMultilinearMap.Realization.sockVert]; omega)
            dsimp only [SocketedMultilinearMap.Realization.net, SocketedMultilinearMap.Realization.netWith,
              SocketedMultilinearMap.attachInputs]
            simp only [hNC, hs, and_self, ↓reduceIte, ↓reduceDIte, hIdx]; rfl)
          (fun u hu => ⟨Finset.mem_union_left _ hu, by
            dsimp only [R_base, SocketedMultilinearMap.Realization.net, SocketedMultilinearMap.Realization.netWith,
              SocketedMultilinearMap.attachInputs]
            simp only [hu, ↓reduceIte]⟩)
          (fun _ _ _ _ h => R_base.sockVert_injective h)
          (fun e _ u hu hEq => Finset.disjoint_left.mp R_base.disjoint_core_sockVertSet hu
            (hEq ▸ Finset.mem_image_of_mem R_base.sockVert (Finset.mem_univ e)))
          (fun u hu => Finset.disjoint_left.mp R_base.disjoint_core_sockVertSet hu)
          (fun e _ => Finset.mem_image_of_mem _ (Finset.mem_univ e))
          (fun v hv => by rw [hCutEmpty] at hv; exact False.elim (Finset.notMem_empty _ hv))
          (fun m _ _ => by
            have hNetVerts : R_base.net.verts = S.core.verts ∪ rootTree.leaves.toFinset.image R_base.sockVert := by
              rw [hLeavesUniv]; rfl
            have hNetBnd : R_base.net.boundary = ∅ := by
              change embedModes A.outSocket = ∅; simp [embedModes, A, homCountMap]
            refine ⟨by rw [hNetBnd]; exact Finset.notMem_empty _, fun z hz => ?_⟩
            rw [hNetVerts, Finset.sdiff_self] at hz; exact False.elim (Finset.notMem_empty _ hz))
        have hExec : R_base.net.IsExecTree T_base := by
          refine ⟨?_, ?_⟩
          · rw [btreeMap_leaves]
            refine S.hTNd.map_on fun x hx y hy hEq => ?_
            have hxF := S.hTL ▸ List.mem_toFinset.mpr hx
            have hyF := S.hTL ▸ List.mem_toFinset.mpr hy
            rcases Finset.mem_union.mp hxF with hx1 | hx2 <;> rcases Finset.mem_union.mp hyF with hy1 | hy2
            · obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp hx1; obtain ⟨u₂, _, rfl⟩ := Finset.mem_image.mp hy1
              exact congrArg Sum.inl hEq
            · obtain ⟨u₁, hu1, rfl⟩ := Finset.mem_image.mp hx1; obtain ⟨e₂, _, rfl⟩ := Finset.mem_image.mp hy2
              dsimp only [Sum.elim, id] at hEq
              exact False.elim (Finset.disjoint_left.mp R_base.disjoint_core_sockVertSet hu1
                (hEq.symm ▸ Finset.mem_image_of_mem R_base.sockVert (Finset.mem_univ e₂)))
            · obtain ⟨e₁, _, rfl⟩ := Finset.mem_image.mp hx2; obtain ⟨u₂, hu2, rfl⟩ := Finset.mem_image.mp hy1
              dsimp only [Sum.elim, id] at hEq
              exact False.elim (Finset.disjoint_left.mp R_base.disjoint_core_sockVertSet hu2
                (hEq ▸ Finset.mem_image_of_mem R_base.sockVert (Finset.mem_univ e₁)))
            · obtain ⟨e₁, _, rfl⟩ := Finset.mem_image.mp hx2; obtain ⟨e₂, _, rfl⟩ := Finset.mem_image.mp hy2
              exact congrArg Sum.inr (R_base.sockVert_injective hEq)
          · rw [leafSet_btreeMap, S.hTL, Finset.image_union, Finset.image_image, Finset.image_image, hLeavesUniv]
            ext z; simp [Function.comp_def, R_base, SocketedMultilinearMap.Realization.net,
              SocketedMultilinearMap.Realization.netWith, SocketedMultilinearMap.attachInputs,
              SocketedMultilinearMap.Realization.sockVertSet]
        have hKron := (A.mapCost_kroneckerPow_le hE R_base hLoopNet T_base hExec k hk).1
        have hPowLe : (R_base.net.amortizedCost R_base.sockVertSet T_base) ^ (k - 1) * R_base.net.treeCost T_base ≤
            d * (max M_leaf S.M_int) ^ k := by
          calc (R_base.net.amortizedCost R_base.sockVertSet T_base) ^ (k - 1) * R_base.net.treeCost T_base
              ≤ (max M_leaf S.M_int) ^ (k - 1) * (d * max M_leaf S.M_int) :=
                Nat.mul_le_mul (Nat.pow_le_pow_left hCostBase.2.1 _) hCostBase.2.2
            _ = d * ((max M_leaf S.M_int) ^ (k - 1) * max M_leaf S.M_int) := by ring
            _ = d * (max M_leaf S.M_int) ^ k := by
                rw [← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hk]
        have hSupPow : M_leaf ^ k = Finset.univ.sup (fun e : Fin P.numE => (q ^ k) ^ (P.incVerts e).length) := by
          apply le_antisymm
          · have hNE : (Finset.univ : Finset (Fin P.numE)).Nonempty := ⟨⟨0, hE⟩, Finset.mem_univ _⟩
            obtain ⟨e₀, _, hMax⟩ := Finset.exists_mem_eq_sup Finset.univ hNE
              (fun e : Fin P.numE => q ^ (P.incVerts e).length)
            rw [show M_leaf = q ^ (P.incVerts e₀).length from hMax, ← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
            exact Finset.le_sup (f := fun e : Fin P.numE => (q ^ k) ^ (P.incVerts e).length) (Finset.mem_univ e₀)
          · refine Finset.sup_le fun e _ => ?_
            rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
            exact Nat.pow_le_pow_left
              (Finset.le_sup (f := fun e' : Fin P.numE => q ^ (P.incVerts e').length) (Finset.mem_univ e)) k
        refine ⟨S.M_int ^ k, ?_, ?_⟩
        · refine le_trans hKron (le_trans hPowLe ?_)
          rcases le_total M_leaf S.M_int with hLM | hML
          · rw [max_eq_right hLM]; exact le_max_right _ _
          · rw [max_eq_left hML, hSupPow]; exact le_max_left _ _
        · calc S.M_int ^ k * S.M_int ^ k
              = (S.M_int * S.M_int) ^ k := (Nat.mul_pow S.M_int S.M_int k).symm
            _ ≤ (d ^ w) ^ k := Nat.pow_le_pow_left S.hMIntSq k
            _ = d ^ (w * k) := (Nat.pow_mul d w k).symm
  · -- Degenerate empty-mode case (`A.allModes = ∅`): canonical realization contracts in 1 step at cost `1`.
    have hAllEmp : A.allModes = ∅ := Finset.not_nonempty_iff_eq_empty.mp hAllNE
    let R0 := (A.kroneckerPow k).canonicalRealization
    have hCard2 : 2 ≤ R0.net.verts.card := by
      change 2 ≤ (R0.netWith _).verts.card
      rw [R0.netWith_verts_card]
      change 2 ≤ ({0} : Finset Nat).card + P.numE; simp; omega
    obtain ⟨hc1, hl1⟩ := R0.net.contractSubset_all_single_loopless
    let E0 : NetExec R0.net := .step R0.net.verts (Finset.Subset.refl _) (Or.inl hCard2) (.done hc1 hl1)
    have hModesEmp : R0.net.modes = ∅ := by
      change embedModes (A.kroneckerPow k).allModes = ∅
      rw [A.kroneckerPow_allModes k, hAllEmp]
      simp [embedModes]
    have hSubEmp : R0.net.subModes R0.net.verts = ∅ :=
      Finset.subset_empty.mp fun e he => hModesEmp ▸ ((R0.net.mem_subModes _ _).mp he).1
    have hCost1 : (A.kroneckerPow k).mapCost ≤ 1 := by
      refine le_trans ((A.kroneckerPow k).mapCost_le_of_realization R0) ?_
      refine le_trans (R0.net.netCost_le_of_exec (R0.netWith_verts_nonempty _) E0) ?_
      change max (R0.net.stepCost R0.net.verts) 0 ≤ 1
      simp [HyperTensorNet.stepCost, hSubEmp, ModeTyping.modeVol]
    refine ⟨1, le_trans hCost1 (le_trans (by omega : 1 ≤ d * 1) (le_max_right _ _)), ?_⟩
    simpa using Nat.one_le_pow (w * k) d hd1

/-- **Strassen `(2, 7)` Specialization of `homCount_kroneckerPow_cost_le_of_branchDecomp`:**
for every finite hypergraph `P` (`1 ≤ P.numE`) of branchwidth `≤ w` and every `k ≥ 1` (`n = 2^k`),
`(homCountMap R P 2 _).kroneckerPow k` has complexity at most
`max (7 * max_{e ∈ E(P)} (2^k)^{|e|}) (7 * C_int)` with `C_int ^ 2 ≤ 7 ^ (w * k)`. -/
theorem homCount_kroneckerPow_cost_le_strassen {R : Type} [CommRing R]
    (P : FiniteHypergraph) (hE : 1 ≤ P.numE) {w : Nat} (bd : BranchDecomp P) (hW : bd.width ≤ w)
    (k : Nat) (hk : 1 ≤ k) :
    ∃ C_int : Nat,
      ((homCountMap R P 2 (by decide)).kroneckerPow k).mapCost ≤
        max (7 * Finset.univ.sup (fun e : Fin P.numE => (2 ^ k) ^ (P.incVerts e).length))
            (7 * C_int) ∧
      C_int * C_int ≤ 7 ^ (w * k) :=
  homCount_kroneckerPow_cost_le_of_branchDecomp P hE bd hW (by decide) (by decide)
    (strassenBilinearDecomp R) k hk

/-- **`[P2-AKK19-E5]` Leaf-Dominance Witness Hypergraph:**
a 7-vertex, 2-hyperedge 4-uniform hypergraph `P_leaf` whose two hyperedges `{0, 1, 2, 3}` and
`{3, 4, 5, 6}` share only vertex `3` — giving exact branchwidth `bw(P_leaf) = 1` while each leaf
hyperedge has arity `4` (`max |e| = 4`), so at `n = 2` the leaf socket volume `2^4 = 16` strictly
exceeds the Strassen internal branchwidth term `7^{1/2}` and even `2^3 = 8` (demonstrating why the
`[P2-AKK19-E5]` leaf hyperedge arity guard `max_{e ∈ E(P)} n^{|e|}` is indispensable for general
non-graph `FiniteHypergraph`s). -/
def leafDominanceHypergraph : FiniteHypergraph where
  numV := 7
  numE := 2
  inc e v := if e.1 = 0 then decide (v.1 ≤ 3) else decide (3 ≤ v.1)

/-- **`[P2-AKK19-E5]` Verified Leaf-Dominance Separation:**
`leafDominanceHypergraph` has `branchWidth ≤ 1`, maximum hyperedge arity `4`, and at `n = 2` its
`homCountMap` complexity satisfies `16 ≤ (homCountMap R leafDominanceHypergraph 2 _).mapCost`,
strictly dominating `2^3 = 8` and `7`. -/
theorem leafDominanceHypergraph_witness (R : Type) [CommRing R] :
    branchWidth leafDominanceHypergraph ≤ 1 ∧
    (leafDominanceHypergraph.incVerts ⟨0, by decide⟩).length = 4 ∧
    (leafDominanceHypergraph.incVerts ⟨1, by decide⟩).length = 4 ∧
    16 ≤ (homCountMap R leafDominanceHypergraph 2 (by decide)).mapCost ∧
    (7 < 16 ∧ 2 ^ 3 < 16) := by
  have hTree : ∃ bd : BranchDecomp leafDominanceHypergraph, bd.width ≤ 1 := by
    let t : BTree (Fin 2) := .node (.leaf ⟨0, by decide⟩) (.leaf ⟨1, by decide⟩)
    refine ⟨{
      tree := some t
      empty_iff := by simp [leafDominanceHypergraph]
      leaves_nodup := by decide
      leaves_cover := by intro e; fin_cases e <;> decide
    }, ?_⟩
    change t.internalOrder leafDominanceHypergraph ≤ 1
    decide
  have hLen0 : (leafDominanceHypergraph.incVerts ⟨0, by decide⟩).length = 4 := by decide
  have hLen1 : (leafDominanceHypergraph.incVerts ⟨1, by decide⟩).length = 4 := by decide
  have hLB : 16 ≤ (homCountMap R leafDominanceHypergraph 2 (by decide)).mapCost := by
    have hVol := (homCountMap R leafDominanceHypergraph 2 (by decide)).inSocket_vol_le_mapCost ⟨0, by decide⟩
    have hEq : (homModeTyping leafDominanceHypergraph 2 (by decide)).modeVol
        ((homCountMap R leafDominanceHypergraph 2 (by decide)).inSockets ⟨0, by decide⟩) = 16 := by
      change (homModeTyping leafDominanceHypergraph 2 (by decide)).modeVol
        (homEdgeSocket leafDominanceHypergraph ⟨0, by decide⟩) = 16
      rw [homEdgeSocket_modeVol, hLen0]; decide
    exact hEq ▸ hVol
  exact ⟨branchWidth_le_of_hasBranchWidth hTree, hLen0, hLen1, hLB, by decide, by decide⟩

end PNP.AKK19BranchwidthHomomorphismContractionCore
