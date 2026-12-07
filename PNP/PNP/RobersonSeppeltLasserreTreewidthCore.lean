/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.TreewidthLasserreSharpnessCore
import PNP.AtseriasManevaCFISheraliAdamsLowerBound

/-!
# Roberson–Seppelt `SA_{3k} ⪰ Lasserre_k` & Linear CFI Expander Lasserre Lower Bound

This module completes the mechanization of **David E. Roberson and Tim Seppelt**,
*"Lasserre Hierarchy for Graph Isomorphism and Homomorphism Indistinguishability"*,
*TheoretiCS* 2024 (`doi:10.46298/theoretics.24.20`, `arXiv:2302.10538v3`), importing
Sections 1–3 (`BagTree`, Dvořák's bounded-treewidth homomorphism theorem, `LasserreLevelSolution`,
`lasserre_k_implies_bijPebble`, `lasserre_k_preserves_3k_clique_hom`, and the `SA_{3k-1}`
sharpness family and `(C_6, 2 C_3)` witness) from `PNP.TreewidthLasserreSharpnessCore`:

1. **`(k, k)`-Labelled Treewidth-`≤ 3k - 1` Homomorphism Algebra (`TwDiagram k`):**
   - Quotient-gluing composition (`comp`), Schur product (`schur`), transpose (`trans`),
     `S_{2k}` wire permutations (`reindex2k`), and elementary generators (`id`, all-ones,
     single-wire forget, wire-equality, and wire-adjacency).
   - Frobenius inner product equals `homCount` of a treewidth-`≤ 3k - 1` graph, yielding a
     canonical algebra isometry `Ψ` from Dvořák's theorem.
2. **Roberson–Seppelt `SA_{3k} ⪰ Lasserre_k` (`roberson_seppelt_sa3k_implies_lasserre_k`):**
   - Applies `choiKernel_posSemidef` (`PNP.QuantumPermGroupPlanarIntertwinerCore`) to `Ψ`,
     derives exact Schur intertwining, `S_{2k}` invariance, and single-wire forget marginalization
     on `slotVal`, and constructs a verified `LasserreLevelSolution G H k`.
3. **Unconditional Linear `Ω(N)` Lasserre SDP Lower Bound (`cfi_expander_linear_lasserre_lower_bound`):**
   - Combines `roberson_seppelt_sa3k_implies_lasserre_k` with
     `atserias_maneva_cfi_linear_sa_lower_bound` on explicit non-isomorphic CFI expander graphs.

## Prior Art & References

- David E. Roberson and Tim Seppelt (2024), *Lasserre Hierarchy for Graph Isomorphism and
  Homomorphism Indistinguishability*, *TheoretiCS* 3:20 (`doi:10.46298/theoretics.24.20`).
- Albert Atserias and Elitza Maneva (2013), *Sherali–Adams relaxations and indistinguishability
  in counting logics*, *SIAM J. Comput.* 42(1):112–137 (`doi:10.1137/120867834`).
- Prior Lean 4 work credited: https://github.com/cslib-community/cslib-frontier
  (`MagicSquare.lean`, `FiniteVariable/{CFI,WeisfeilerLeman}.lean`, `TwoProverGame/*`).
-/

namespace PNP.RobersonSeppeltLasserreTreewidthCore

open Classical
open scoped BigOperators InnerProductSpace Matrix
open PNP.GraphOrderingPrincipleCore
open PNP.BijectivePebbleGameAndCountingLogicCore
open PNP.QuantumPermGroupPlanarIntertwinerCore
open PNP.AtseriasManevaSAToCountingLogicSandwich
open PNP.AtseriasManevaCFISheraliAdamsLowerBound

/-! ## Section 4: Roberson–Seppelt `SA_{3k} ⪰ Lasserre_k` & Linear CFI Expander Lasserre Lower Bound -/


/-- Map every bag of a `BagTree m` along `f : Fin m → Fin m'`. -/
private def BagTree.map {m m' : Nat} (f : Fin m → Fin m') : BagTree m → BagTree m'
  | .leaf b => .leaf (b.image f)
  | .step b c => .step (b.image f) (c.map f)
  | .join b l r => .join (b.image f) (l.map f) (r.map f)

private theorem BagTree.map_rootBag {m m' : Nat} (f : Fin m → Fin m') (t : BagTree m) :
    (t.map f).rootBag = t.rootBag.image f := by
  cases t <;> rfl

private theorem BagTree.map_vertSet {m m' : Nat} (f : Fin m → Fin m') (t : BagTree m) :
    (t.map f).vertSet = t.vertSet.image f := by
  induction t with
  | leaf b => rfl
  | step b c ih => simp [BagTree.map, BagTree.vertSet, ih, Finset.image_union]
  | join b l r ihl ihr => simp [BagTree.map, BagTree.vertSet, ihl, ihr, Finset.image_union]

private theorem BagTree.map_maxBagSize_le {m m' : Nat} (f : Fin m → Fin m') (t : BagTree m) :
    (t.map f).maxBagSize ≤ t.maxBagSize := by
  induction t with
  | leaf b => exact Finset.card_image_le
  | step b c ih => exact max_le_max Finset.card_image_le ih
  | join b l r ihl ihr => exact max_le_max Finset.card_image_le (max_le_max ihl ihr)

private theorem BagTree.map_coversEdge {m m' : Nat} (f : Fin m → Fin m') {t : BagTree m}
    {u v : Fin m} (h : t.CoversEdge u v) : (t.map f).CoversEdge (f u) (f v) := by
  induction t with
  | leaf b => exact ⟨Finset.mem_image_of_mem f h.1, Finset.mem_image_of_mem f h.2⟩
  | step b c ih =>
      rcases h with ⟨hu, hv⟩ | hc
      · exact Or.inl ⟨Finset.mem_image_of_mem f hu, Finset.mem_image_of_mem f hv⟩
      · exact Or.inr (ih hc)
  | join b l r ihl ihr =>
      rcases h with ⟨hu, hv⟩ | hl | hr
      · exact Or.inl ⟨Finset.mem_image_of_mem f hu, Finset.mem_image_of_mem f hv⟩
      · exact Or.inr (Or.inl (ihl hl))
      · exact Or.inr (Or.inr (ihr hr))

/-- Running intersection is preserved by `BagTree.map f` whenever `f` is injective outside
`t.rootBag`. -/
private theorem BagTree.map_hasRunningIntersection {m m' : Nat} (f : Fin m → Fin m')
    (t : BagTree m) (hri : t.HasRunningIntersection)
    (hinj : ∀ x ∈ t.vertSet, ∀ y ∈ t.vertSet, f x = f y → x = y ∨ (x ∈ t.rootBag ∧ y ∈ t.rootBag)) :
    (t.map f).HasRunningIntersection := by
  induction t with
  | leaf _ => trivial
  | step b c ih =>
      obtain ⟨hric, hsub⟩ := hri
      have hinj_c : ∀ x ∈ c.vertSet, ∀ y ∈ c.vertSet, f x = f y →
          x = y ∨ (x ∈ c.rootBag ∧ y ∈ c.rootBag) := by
        intro x hx y hy hxy
        rcases hinj x (Finset.mem_union_right _ hx) y (Finset.mem_union_right _ hy) hxy with rfl | ⟨hxb, hyb⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hsub (Finset.mem_inter.mpr ⟨hx, hxb⟩),
            hsub (Finset.mem_inter.mpr ⟨hy, hyb⟩)⟩
      refine ⟨ih hric hinj_c, ?_⟩
      intro w hw
      rw [BagTree.map_vertSet] at hw; rw [BagTree.map_rootBag]
      obtain ⟨hwc, hwb⟩ := Finset.mem_inter.mp hw
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hwc
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hwb
      rcases hinj x (Finset.mem_union_right _ hx) y (Finset.mem_union_left _ hy) hyx.symm with
        rfl | ⟨hxb, _⟩
      · exact Finset.mem_image_of_mem f (hsub (Finset.mem_inter.mpr ⟨hx, hy⟩))
      · exact Finset.mem_image_of_mem f (hsub (Finset.mem_inter.mpr ⟨hx, hxb⟩))
  | join b l r ihl ihr =>
      obtain ⟨hril, hrir, hsubl, hsubr, hsublr⟩ := hri
      have hinj_l : ∀ x ∈ l.vertSet, ∀ y ∈ l.vertSet, f x = f y →
          x = y ∨ (x ∈ l.rootBag ∧ y ∈ l.rootBag) := by
        intro x hx y hy hxy
        rcases hinj x (Finset.mem_union_right _ (Finset.mem_union_left _ hx))
          y (Finset.mem_union_right _ (Finset.mem_union_left _ hy)) hxy with rfl | ⟨hxb, hyb⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hsubl (Finset.mem_inter.mpr ⟨hx, hxb⟩),
            hsubl (Finset.mem_inter.mpr ⟨hy, hyb⟩)⟩
      have hinj_r : ∀ x ∈ r.vertSet, ∀ y ∈ r.vertSet, f x = f y →
          x = y ∨ (x ∈ r.rootBag ∧ y ∈ r.rootBag) := by
        intro x hx y hy hxy
        rcases hinj x (Finset.mem_union_right _ (Finset.mem_union_right _ hx))
          y (Finset.mem_union_right _ (Finset.mem_union_right _ hy)) hxy with rfl | ⟨hxb, hyb⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hsubr (Finset.mem_inter.mpr ⟨hx, hxb⟩),
            hsubr (Finset.mem_inter.mpr ⟨hy, hyb⟩)⟩
      refine ⟨ihl hril hinj_l, ihr hrir hinj_r, ?_, ?_, ?_⟩
      · intro w hw
        rw [BagTree.map_vertSet] at hw; rw [BagTree.map_rootBag]
        obtain ⟨hwl, hwb⟩ := Finset.mem_inter.mp hw
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hwl
        obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hwb
        rcases hinj x (Finset.mem_union_right _ (Finset.mem_union_left _ hx))
          y (Finset.mem_union_left _ hy) hyx.symm with rfl | ⟨hxb, _⟩
        · exact Finset.mem_image_of_mem f (hsubl (Finset.mem_inter.mpr ⟨hx, hy⟩))
        · exact Finset.mem_image_of_mem f (hsubl (Finset.mem_inter.mpr ⟨hx, hxb⟩))
      · intro w hw
        rw [BagTree.map_vertSet] at hw; rw [BagTree.map_rootBag]
        obtain ⟨hwr, hwb⟩ := Finset.mem_inter.mp hw
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hwr
        obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hwb
        rcases hinj x (Finset.mem_union_right _ (Finset.mem_union_right _ hx))
          y (Finset.mem_union_left _ hy) hyx.symm with rfl | ⟨hxb, _⟩
        · exact Finset.mem_image_of_mem f (hsubr (Finset.mem_inter.mpr ⟨hx, hy⟩))
        · exact Finset.mem_image_of_mem f (hsubr (Finset.mem_inter.mpr ⟨hx, hxb⟩))
      · intro w hw
        rw [BagTree.map_vertSet, BagTree.map_vertSet] at hw
        obtain ⟨hwl, hwr⟩ := Finset.mem_inter.mp hw
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hwl
        obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hwr
        rcases hinj x (Finset.mem_union_right _ (Finset.mem_union_left _ hx))
          y (Finset.mem_union_right _ (Finset.mem_union_right _ hy)) hyx.symm with rfl | ⟨hxb, _⟩
        · exact Finset.mem_image_of_mem f (hsublr (Finset.mem_inter.mpr ⟨hx, hy⟩))
        · exact Finset.mem_image_of_mem f hxb

/-- A concrete `(k, k)`-labelled loopless graph equipped with a bag tree of width `≤ 3k - 1`
(bag size `≤ 3k`) whose root bag contains all `2k` boundary labels. -/
private structure TwDiagramData (k : Nat) where
  m : Nat
  F : SimpleGraphSpec m
  L : Fin k → Fin m
  R : Fin k → Fin m
  T : BagTree m
  width_le : T.maxBagSize ≤ 3 * k
  running_inter : T.HasRunningIntersection
  cover_vert : ∀ v : Fin m, v ∈ T.vertSet
  cover_edge : ∀ u v : Fin m, F.adj u v = true → T.CoversEdge u v
  L_in_root : ∀ i : Fin k, L i ∈ T.rootBag
  R_in_root : ∀ i : Fin k, R i ∈ T.rootBag

/-- `(k, k)`-labelled treewidth-`≤ 3k - 1` diagram (`none` represents a diagram with a self-loop,
whose homomorphism matrix is identically `0` on every simple graph). -/
private abbrev TwDiagram (k : Nat) : Type := Option (TwDiagramData k)

/- Homomorphism matrix `M(D, G) : Matrix (Fin k → Fin n) (Fin k → Fin n) ℝ` of a `(k, k)`-labelled
treewidth diagram `D`. -/
private noncomputable def twHomMat {k n : Nat} (D : TwDiagram k) (G : SimpleGraphSpec n) :
    Matrix (Fin k → Fin n) (Fin k → Fin n) ℝ :=
  match D with
  | none => 0
  | some d =>
      Matrix.of fun a b =>
        ((Finset.univ.filter fun φ : Fin d.m → Fin n =>
          isGraphHom d.F G φ = true ∧ (∀ i, φ (d.L i) = a i) ∧ (∀ i, φ (d.R i) = b i)).card : ℝ)

/-- Concatenate two `k`-tuples into a `2k`-tuple. -/
private def joinKV {α : Type*} {k : Nat} (a b : Fin k → α) : Fin (2 * k) → α :=
  fun i => if h : i.val < k then a ⟨i.val, h⟩ else b ⟨i.val - k, by omega⟩

/-- Left `k` coordinates of a `2k`-tuple. -/
private def splitL {α : Type*} {k : Nat} (x : Fin (2 * k) → α) : Fin k → α :=
  fun i => x ⟨i.val, by omega⟩

/-- Right `k` coordinates of a `2k`-tuple. -/
private def splitR {α : Type*} {k : Nat} (x : Fin (2 * k) → α) : Fin k → α :=
  fun i => x ⟨k + i.val, by omega⟩

private theorem splitL_joinKV {α : Type*} {k : Nat} (a b : Fin k → α) :
    splitL (joinKV a b) = a :=
  funext fun i => by simp [splitL, joinKV, i.isLt]

private theorem splitR_joinKV {α : Type*} {k : Nat} (a b : Fin k → α) :
    splitR (joinKV a b) = b :=
  funext fun i => by
    have hn : ¬ (k + i.val < k) := by omega
    simp only [splitR, joinKV, hn, ↓reduceDIte]
    exact congrArg b (Fin.ext (by dsimp only; omega))

private theorem joinKV_split {α : Type*} {k : Nat} (x : Fin (2 * k) → α) :
    joinKV (splitL x) (splitR x) = x :=
  funext fun i => by
    dsimp only [joinKV, splitL, splitR]
    split_ifs with h
    · rfl
    · exact congrArg x (Fin.ext (by dsimp only; omega))

/-- Permute the `2k` wire indices of a matrix on `Fin k → Fin n`. -/
private def permMat {n k : Nat} (π : Equiv.Perm (Fin (2 * k)))
    (A : Matrix (Fin k → Fin n) (Fin k → Fin n) ℝ) :
    Matrix (Fin k → Fin n) (Fin k → Fin n) ℝ :=
  Matrix.of fun a b => A (splitL (fun i => joinKV a b (π i))) (splitR (fun i => joinKV a b (π i)))

/-- Equivalence on pairs of `k`-tuples induced by permuting the `2k` wire indices. -/
private def permPairEquiv {n k : Nat} (π : Equiv.Perm (Fin (2 * k))) :
    ((Fin k → Fin n) × (Fin k → Fin n)) ≃ ((Fin k → Fin n) × (Fin k → Fin n)) where
  toFun p := (splitL (fun i => joinKV p.1 p.2 (π i)), splitR (fun i => joinKV p.1 p.2 (π i)))
  invFun p := (splitL (fun i => joinKV p.1 p.2 (π.symm i)),
    splitR (fun i => joinKV p.1 p.2 (π.symm i)))
  left_inv p := by
    have h : joinKV (splitL (fun i => joinKV p.1 p.2 (π i)))
        (splitR (fun i => joinKV p.1 p.2 (π i))) = fun i => joinKV p.1 p.2 (π i) :=
      joinKV_split _
    apply Prod.ext
    · dsimp only; rw [h]; simp [splitL_joinKV]
    · dsimp only; rw [h]; simp [splitR_joinKV]
  right_inv p := by
    have h : joinKV (splitL (fun i => joinKV p.1 p.2 (π.symm i)))
        (splitR (fun i => joinKV p.1 p.2 (π.symm i))) = fun i => joinKV p.1 p.2 (π.symm i) :=
      joinKV_split _
    apply Prod.ext
    · dsimp only; rw [h]; simp [splitL_joinKV]
    · dsimp only; rw [h]; simp [splitR_joinKV]

/-- Wire permutation `permMat π` is a Frobenius isometry. -/
private theorem permMat_trace_mul {n k : Nat} (π : Equiv.Perm (Fin (2 * k)))
    (A B : Matrix (Fin k → Fin n) (Fin k → Fin n) ℝ) :
    ((permMat π A)ᵀ * permMat π B).trace = (Aᵀ * B).trace := by
  have htr : ∀ X Y : Matrix (Fin k → Fin n) (Fin k → Fin n) ℝ,
      (Xᵀ * Y).trace = ∑ p : (Fin k → Fin n) × (Fin k → Fin n), X p.1 p.2 * Y p.1 p.2 := by
    intro X Y
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [htr, htr]
  exact Fintype.sum_equiv (permPairEquiv π) _ _ fun _ => rfl

/-- Transpose of a `TwDiagram k` (swaps `L` and `R`). -/
private def TwDiagram.trans {k : Nat} : TwDiagram k → TwDiagram k
  | none => none
  | some d => some { d with L := d.R, R := d.L, L_in_root := d.R_in_root, R_in_root := d.L_in_root }

private theorem twHomMat_trans {k n : Nat} (D : TwDiagram k) (G : SimpleGraphSpec n) :
    twHomMat D.trans G = (twHomMat D G)ᵀ := by
  cases D with
  | none => ext a b; simp [TwDiagram.trans, twHomMat]
  | some d =>
      ext a b
      simp only [TwDiagram.trans, twHomMat, Matrix.transpose_apply, Matrix.of_apply]
      congr 2; ext φ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto

/-- `S_{2k}` wire-permutation of a `TwDiagram k`. -/
private def TwDiagram.reindex2k {k : Nat} (π : Equiv.Perm (Fin (2 * k))) : TwDiagram k → TwDiagram k
  | none => none
  | some d =>
      let LR := joinKV d.L d.R
      some { d with
        L := fun i => LR (π.symm ⟨i.val, by omega⟩)
        R := fun j => LR (π.symm ⟨k + j.val, by omega⟩)
        L_in_root := fun i => by
          dsimp only [LR, joinKV]; split_ifs
          · exact d.L_in_root _
          · exact d.R_in_root _
        R_in_root := fun j => by
          dsimp only [LR, joinKV]; split_ifs
          · exact d.L_in_root _
          · exact d.R_in_root _ }

private theorem twHomMat_reindex2k {k n : Nat} (π : Equiv.Perm (Fin (2 * k)))
    (D : TwDiagram k) (G : SimpleGraphSpec n) :
    twHomMat (D.reindex2k π) G = permMat π (twHomMat D G) := by
  cases D with
  | none => ext a b; simp [TwDiagram.reindex2k, twHomMat, permMat]
  | some d =>
      ext a b
      simp only [TwDiagram.reindex2k, twHomMat, permMat, Matrix.of_apply]
      congr 2
      ext φ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine and_congr Iff.rfl ?_
      constructor
      · rintro ⟨hL, hR⟩
        have hall : ∀ idx : Fin (2 * k), φ (joinKV d.L d.R (π.symm idx)) = joinKV a b idx := by
          intro idx
          by_cases h : idx.val < k
          · have h1 := hL ⟨idx.val, h⟩
            have hidx : (⟨idx.val, by omega⟩ : Fin (2 * k)) = idx := Fin.ext rfl
            rw [hidx] at h1
            simpa [joinKV, h] using h1
          · have h1 := hR ⟨idx.val - k, by omega⟩
            have hidx : (⟨k + (idx.val - k), by omega⟩ : Fin (2 * k)) = idx :=
              Fin.ext (by dsimp only; omega)
            rw [hidx] at h1
            simpa [joinKV, h] using h1
        constructor
        · intro i
          have h := hall (π ⟨i.val, by omega⟩)
          rw [Equiv.symm_apply_apply] at h
          have hL' : joinKV d.L d.R ⟨i.val, by omega⟩ = d.L i := by simp [joinKV, i.isLt]
          rw [hL'] at h
          exact h
        · intro j
          have h := hall (π ⟨k + j.val, by omega⟩)
          rw [Equiv.symm_apply_apply] at h
          have hR' : joinKV d.L d.R ⟨k + j.val, by omega⟩ = d.R j := by
            have hn : ¬ (k + j.val < k) := by omega
            simp only [joinKV, hn, ↓reduceDIte]
            exact congrArg d.R (Fin.ext (by dsimp only; omega))
          rw [hR'] at h
          exact h
      · rintro ⟨hL, hR⟩
        have hall : ∀ idx : Fin (2 * k), φ (joinKV d.L d.R idx) = joinKV a b (π idx) := by
          intro idx
          by_cases h : idx.val < k
          · have h1 := hL ⟨idx.val, h⟩
            dsimp only [splitL] at h1
            have hidx : (⟨idx.val, by omega⟩ : Fin (2 * k)) = idx := Fin.ext rfl
            rw [hidx] at h1
            simpa [joinKV, h] using h1
          · have h1 := hR ⟨idx.val - k, by omega⟩
            dsimp only [splitR] at h1
            have hidx : (⟨k + (idx.val - k), by omega⟩ : Fin (2 * k)) = idx :=
              Fin.ext (by dsimp only; omega)
            rw [hidx] at h1
            simpa [joinKV, h] using h1
        constructor
        · intro i
          have h := hall (π.symm ⟨i.val, by omega⟩)
          rw [Equiv.apply_symm_apply] at h
          simpa [joinKV, i.isLt] using h
        · intro j
          have h := hall (π.symm ⟨k + j.val, by omega⟩)
          rw [Equiv.apply_symm_apply] at h
          have hR' : joinKV a b ⟨k + j.val, by omega⟩ = b j := by
            have hn : ¬ (k + j.val < k) := by omega
            simp only [joinKV, hn, ↓reduceDIte]
            exact congrArg b (Fin.ext (by dsimp only; omega))
          rwa [hR'] at h

/- Quotient gluing of two graphs along a relation `rel` on `Fin m₁ ⊕ Fin m₂` supported on the
root bags, returning `none` if a self-loop is formed. -/
private noncomputable def glueGraphs {m₁ m₂ : Nat} (F₁ : SimpleGraphSpec m₁)
    (F₂ : SimpleGraphSpec m₂) (rel : (Fin m₁ ⊕ Fin m₂) → (Fin m₁ ⊕ Fin m₂) → Prop) :
    let r : Setoid (Fin m₁ ⊕ Fin m₂) :=
      ⟨Relation.EqvGen rel, Relation.EqvGen.is_equivalence rel⟩
    let m' := Fintype.card (Quotient r)
    let π : Fin m₁ ⊕ Fin m₂ → Fin m' := fun x => (Fintype.equivFin (Quotient r)) ⟦x⟧
    Option { F' : SimpleGraphSpec m' //
      ∀ u v : Fin m', F'.adj u v = true ↔
        (∃ a b : Fin m₁, F₁.adj a b = true ∧ π (.inl a) = u ∧ π (.inl b) = v) ∨
        (∃ a b : Fin m₂, F₂.adj a b = true ∧ π (.inr a) = u ∧ π (.inr b) = v) } := by
  classical
  let r : Setoid (Fin m₁ ⊕ Fin m₂) := ⟨Relation.EqvGen rel, Relation.EqvGen.is_equivalence rel⟩
  let m' := Fintype.card (Quotient r)
  let π : Fin m₁ ⊕ Fin m₂ → Fin m' := fun x => (Fintype.equivFin (Quotient r)) ⟦x⟧
  let rawAdj (u v : Fin m') : Prop :=
    (∃ a b : Fin m₁, F₁.adj a b = true ∧ π (.inl a) = u ∧ π (.inl b) = v) ∨
    (∃ a b : Fin m₂, F₂.adj a b = true ∧ π (.inr a) = u ∧ π (.inr b) = v)
  exact if hloop : ∃ u : Fin m', rawAdj u u then none
    else some ⟨{
      adj u v := decide (rawAdj u v)
      symm u v := decide_eq_decide.mpr ⟨by
        rintro (⟨a, b, hab, rfl, rfl⟩ | ⟨a, b, hab, rfl, rfl⟩)
        · exact Or.inl ⟨b, a, by rwa [F₁.symm], rfl, rfl⟩
        · exact Or.inr ⟨b, a, by rwa [F₂.symm], rfl, rfl⟩, by
        rintro (⟨a, b, hab, rfl, rfl⟩ | ⟨a, b, hab, rfl, rfl⟩)
        · exact Or.inl ⟨b, a, by rwa [F₁.symm], rfl, rfl⟩
        · exact Or.inr ⟨b, a, by rwa [F₂.symm], rfl, rfl⟩⟩
      irrefl u := by
        rw [decide_eq_false_iff_not]; exact fun h => hloop ⟨u, h⟩
    }, fun u v => decide_eq_true_iff⟩

/-- Two non-equal vertices identified by `Relation.EqvGen rel` both belong to the support of `rel`. -/
private theorem eqvGen_ne_mem_support {α : Type*} {rel : α → α → Prop} {S : Set α}
    (hsupp : ∀ x y, rel x y → x ∈ S ∧ y ∈ S) {x y : α} (h : Relation.EqvGen rel x y) :
    x = y ∨ (x ∈ S ∧ y ∈ S) := by
  induction h with
  | rel a b hab => exact Or.inr (hsupp a b hab)
  | refl a => exact Or.inl rfl
  | symm a b _ ih => rcases ih with rfl | ⟨ha, hb⟩; exact Or.inl rfl; exact Or.inr ⟨hb, ha⟩
  | trans a b c _ _ ih1 ih2 =>
      rcases ih1 with rfl | ⟨ha, hb⟩
      · exact ih2
      · rcases ih2 with rfl | ⟨_, hc⟩
        · exact Or.inr ⟨ha, hb⟩
        · exact Or.inr ⟨ha, hc⟩

/-- Gluing relation for diagram composition: `D₁.R i ~ D₂.L i`. -/
private def compRel {k : Nat} (d₁ d₂ : TwDiagramData k) :
    (Fin d₁.m ⊕ Fin d₂.m) → (Fin d₁.m ⊕ Fin d₂.m) → Prop :=
  fun x y => ∃ i : Fin k, x = .inl (d₁.R i) ∧ y = .inr (d₂.L i)

/- Composition `D₁.comp D₂` of two `(k, k)`-labelled treewidth-`≤ 3k - 1` diagrams, gluing
`D₁.R i ~ D₂.L i`. -/
private noncomputable def TwDiagram.comp {k : Nat} (D₁ D₂ : TwDiagram k) : TwDiagram k :=
  match D₁, D₂ with
  | none, _ => none
  | _, none => none
  | some d₁, some d₂ =>
      let rel := compRel d₁ d₂
      let r : Setoid (Fin d₁.m ⊕ Fin d₂.m) :=
        ⟨Relation.EqvGen rel, Relation.EqvGen.is_equivalence rel⟩
      let m' := Fintype.card (Quotient r)
      let π : Fin d₁.m ⊕ Fin d₂.m → Fin m' := fun x => (Fintype.equivFin (Quotient r)) ⟦x⟧
      let f₁ : Fin d₁.m → Fin m' := fun x => π (.inl x)
      let f₂ : Fin d₂.m → Fin m' := fun y => π (.inr y)
      match glueGraphs d₁.F d₂.F rel with
      | none => none
      | some ⟨F', hF'⟩ =>
          let L1' : Finset (Fin m') := Finset.univ.image (f₁ ∘ d₁.L)
          let R1' : Finset (Fin m') := Finset.univ.image (f₁ ∘ d₁.R)
          let R2' : Finset (Fin m') := Finset.univ.image (f₂ ∘ d₂.R)
          let B_L1R1 : Finset (Fin m') := L1' ∪ R1'
          let B_R1R2 : Finset (Fin m') := R1' ∪ R2'
          let B_mid : Finset (Fin m') := L1' ∪ R1' ∪ R2'
          let B_out : Finset (Fin m') := L1' ∪ R2'
          let T₁' := d₁.T.map f₁
          let T₂' := d₂.T.map f₂
          let T' : BagTree m' := .step B_out (.join B_mid (.step B_L1R1 T₁') (.step B_R1R2 T₂'))
          have hsupp : ∀ x y, rel x y →
              x ∈ { z | (∃ i, z = .inl (d₁.R i)) ∨ (∃ i, z = .inr (d₂.L i)) } ∧
              y ∈ { z | (∃ i, z = .inl (d₁.R i)) ∨ (∃ i, z = .inr (d₂.L i)) } := by
            rintro _ _ ⟨i, rfl, rfl⟩; exact ⟨Or.inl ⟨i, rfl⟩, Or.inr ⟨i, rfl⟩⟩
          have hπ_eq : ∀ x y, π x = π y → Relation.EqvGen rel x y := fun x y h =>
            Quotient.exact ((Fintype.equivFin (Quotient r)).injective h)
          have hπ_RL : ∀ i : Fin k, f₁ (d₁.R i) = f₂ (d₂.L i) := fun i =>
            congrArg (Fintype.equivFin (Quotient r)) (Quotient.sound (Relation.EqvGen.rel _ _ ⟨i, rfl, rfl⟩))
          have hinj₁ : ∀ x ∈ d₁.T.vertSet, ∀ y ∈ d₁.T.vertSet, f₁ x = f₁ y →
              x = y ∨ (x ∈ d₁.T.rootBag ∧ y ∈ d₁.T.rootBag) := by
            intro x _ y _ hxy
            rcases eqvGen_ne_mem_support hsupp (hπ_eq _ _ hxy) with h | ⟨hx, hy⟩
            · exact Or.inl (Sum.inl.inj h)
            · rcases hx with ⟨i, hi⟩ | ⟨i, hi⟩
              · rcases hy with ⟨j, hj⟩ | ⟨j, hj⟩
                · cases hi; cases hj; exact Or.inr ⟨d₁.R_in_root i, d₁.R_in_root j⟩
                · cases hj
              · cases hi
          have hinj₂ : ∀ x ∈ d₂.T.vertSet, ∀ y ∈ d₂.T.vertSet, f₂ x = f₂ y →
              x = y ∨ (x ∈ d₂.T.rootBag ∧ y ∈ d₂.T.rootBag) := by
            intro x _ y _ hxy
            rcases eqvGen_ne_mem_support hsupp (hπ_eq _ _ hxy) with h | ⟨hx, hy⟩
            · exact Or.inl (Sum.inr.inj h)
            · rcases hx with ⟨i, hi⟩ | ⟨i, hi⟩
              · cases hi
              · rcases hy with ⟨j, hj⟩ | ⟨j, hj⟩
                · cases hj
                · cases hi; cases hj; exact Or.inr ⟨d₂.L_in_root i, d₂.L_in_root j⟩
          have hcross : ∀ x y, f₁ x = f₂ y → f₁ x ∈ R1' := by
            intro x y hxy
            rcases eqvGen_ne_mem_support hsupp (hπ_eq _ _ hxy) with h | ⟨hx, _⟩
            · cases h
            · rcases hx with ⟨i, hi⟩ | ⟨i, hi⟩
              · cases hi; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
              · cases hi
          have hB1_sub : B_L1R1 ⊆ T₁'.rootBag := by
            intro w hw
            rw [BagTree.map_rootBag]
            rcases Finset.mem_union.mp hw with hL | hR
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hL
              exact Finset.mem_image_of_mem f₁ (d₁.L_in_root i)
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hR
              exact Finset.mem_image_of_mem f₁ (d₁.R_in_root i)
          have hB2_sub : B_R1R2 ⊆ T₂'.rootBag := by
            intro w hw
            rw [BagTree.map_rootBag]
            rcases Finset.mem_union.mp hw with hR1 | hR2
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hR1
              dsimp only [Function.comp]
              rw [hπ_RL i]
              exact Finset.mem_image_of_mem f₂ (d₂.L_in_root i)
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hR2
              exact Finset.mem_image_of_mem f₂ (d₂.R_in_root i)
          have hcard_L1 : L1'.card ≤ k := (Finset.card_image_le).trans (by simp)
          have hcard_R1 : R1'.card ≤ k := (Finset.card_image_le).trans (by simp)
          have hcard_R2 : R2'.card ≤ k := (Finset.card_image_le).trans (by simp)
          have hT1_w : T₁'.maxBagSize ≤ 3 * k := (d₁.T.map_maxBagSize_le f₁).trans d₁.width_le
          have hT2_w : T₂'.maxBagSize ≤ 3 * k := (d₂.T.map_maxBagSize_le f₂).trans d₂.width_le
          some {
            m := m'
            F := F'
            L := f₁ ∘ d₁.L
            R := f₂ ∘ d₂.R
            T := T'
            width_le := by
              dsimp only [T', BagTree.maxBagSize]
              have h1 : B_out.card ≤ 3 * k :=
                (Finset.card_union_le L1' R2').trans (by omega)
              have h2 : B_mid.card ≤ 3 * k :=
                (Finset.card_union_le (L1' ∪ R1') R2').trans
                  ((Nat.add_le_add_right (Finset.card_union_le L1' R1') _).trans (by omega))
              have h3 : B_L1R1.card ≤ 3 * k :=
                (Finset.card_union_le L1' R1').trans (by omega)
              have h4 : B_R1R2.card ≤ 3 * k :=
                (Finset.card_union_le R1' R2').trans (by omega)
              exact max_le h1 (max_le h2 (max_le (max_le h3 hT1_w) (max_le h4 hT2_w)))
            running_inter := by
              refine ⟨⟨⟨d₁.T.map_hasRunningIntersection f₁ d₁.running_inter hinj₁,
                fun w hw => hB1_sub (Finset.mem_inter.mp hw).2⟩,
                ⟨d₂.T.map_hasRunningIntersection f₂ d₂.running_inter hinj₂,
                fun w hw => hB2_sub (Finset.mem_inter.mp hw).2⟩, ?_, ?_, ?_⟩, ?_⟩
              · intro w hw
                obtain ⟨hw1, hwmid⟩ := Finset.mem_inter.mp hw
                rcases Finset.mem_union.mp hwmid with h12 | hR2
                · exact h12
                · rcases Finset.mem_union.mp hw1 with hB1 | hT1
                  · exact hB1
                  · rw [BagTree.map_vertSet] at hT1
                    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hT1
                    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hR2
                    exact Finset.mem_union_right _ (hcross x (d₂.R i) hi.symm)
              · intro w hw
                obtain ⟨hw2, hwmid⟩ := Finset.mem_inter.mp hw
                rcases Finset.mem_union.mp hwmid with h12 | hR2
                · rcases Finset.mem_union.mp h12 with hL1 | hR1
                  · rcases Finset.mem_union.mp hw2 with hB2 | hT2
                    · exact hB2
                    · rw [BagTree.map_vertSet] at hT2
                      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hT2
                      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hL1
                      dsimp only [Function.comp] at hi
                      have hc := hcross (d₁.L i) y hi
                      rw [hi] at hc
                      exact Finset.mem_union_left _ hc
                  · exact Finset.mem_union_left _ hR1
                · exact Finset.mem_union_right _ hR2
              · intro w hw
                obtain ⟨hw1, hw2⟩ := Finset.mem_inter.mp hw
                rcases Finset.mem_union.mp hw1 with hB1 | hT1
                · exact Finset.mem_union_left _ hB1
                · rcases Finset.mem_union.mp hw2 with hB2 | hT2
                  · rcases Finset.mem_union.mp hB2 with hR1 | hR2
                    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hR1)
                    · exact Finset.mem_union_right _ hR2
                  · rw [BagTree.map_vertSet] at hT1 hT2
                    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hT1
                    obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hT2
                    exact Finset.mem_union_left _ (Finset.mem_union_right _ (hcross x y hy.symm))
              · intro w hw
                rcases Finset.mem_union.mp (Finset.mem_inter.mp hw).2 with hL1 | hR2
                · exact Finset.mem_union_left _ (Finset.mem_union_left _ hL1)
                · exact Finset.mem_union_right _ hR2
            cover_vert := fun v => by
              let q := (Fintype.equivFin (Quotient r)).symm v
              obtain ⟨z, hz⟩ := Quotient.exists_rep q
              have hv : π z = v := by
                dsimp only [π]; rw [hz]; exact (Fintype.equivFin (Quotient r)).apply_symm_apply v
              cases z with
              | inl x =>
                  rw [← hv]
                  exact Finset.mem_union_right _ (Finset.mem_union_right _
                    (Finset.mem_union_left _ (Finset.mem_union_right _
                      (by rw [BagTree.map_vertSet]; exact Finset.mem_image_of_mem f₁ (d₁.cover_vert x)))))
              | inr y =>
                  rw [← hv]
                  exact Finset.mem_union_right _ (Finset.mem_union_right _
                    (Finset.mem_union_right _ (Finset.mem_union_right _
                      (by rw [BagTree.map_vertSet]; exact Finset.mem_image_of_mem f₂ (d₂.cover_vert y)))))
            cover_edge := fun u v huv => by
              rcases (hF' u v).mp huv with ⟨a, b, hab, rfl, rfl⟩ | ⟨a, b, hab, rfl, rfl⟩
              · exact Or.inr (Or.inr (Or.inl (Or.inr (d₁.T.map_coversEdge f₁ (d₁.cover_edge a b hab)))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (d₂.T.map_coversEdge f₂ (d₂.cover_edge a b hab)))))
            L_in_root := fun i => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
            R_in_root := fun i => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
          }

/-- Gluing relation for Schur product: `D₁.L i ~ D₂.L i` and `D₁.R i ~ D₂.R i`. -/
private def schurRel {k : Nat} (d₁ d₂ : TwDiagramData k) :
    (Fin d₁.m ⊕ Fin d₂.m) → (Fin d₁.m ⊕ Fin d₂.m) → Prop :=
  fun x y => (∃ i : Fin k, x = .inl (d₁.L i) ∧ y = .inr (d₂.L i)) ∨
             (∃ i : Fin k, x = .inl (d₁.R i) ∧ y = .inr (d₂.R i))

/- Schur (entrywise) product `D₁.schur D₂` of two `(k, k)`-labelled treewidth-`≤ 3k - 1` diagrams,
gluing `D₁.L i ~ D₂.L i` and `D₁.R i ~ D₂.R i`. -/
private noncomputable def TwDiagram.schur {k : Nat} (D₁ D₂ : TwDiagram k) : TwDiagram k :=
  match D₁, D₂ with
  | none, _ => none
  | _, none => none
  | some d₁, some d₂ =>
      let rel := schurRel d₁ d₂
      let r : Setoid (Fin d₁.m ⊕ Fin d₂.m) :=
        ⟨Relation.EqvGen rel, Relation.EqvGen.is_equivalence rel⟩
      let m' := Fintype.card (Quotient r)
      let π : Fin d₁.m ⊕ Fin d₂.m → Fin m' := fun x => (Fintype.equivFin (Quotient r)) ⟦x⟧
      let f₁ : Fin d₁.m → Fin m' := fun x => π (.inl x)
      let f₂ : Fin d₂.m → Fin m' := fun y => π (.inr y)
      match glueGraphs d₁.F d₂.F rel with
      | none => none
      | some ⟨F', hF'⟩ =>
          let B : Finset (Fin m') := Finset.univ.image (f₁ ∘ d₁.L) ∪ Finset.univ.image (f₁ ∘ d₁.R)
          let T₁' := d₁.T.map f₁
          let T₂' := d₂.T.map f₂
          let T' : BagTree m' := .join B (.step B T₁') (.step B T₂')
          have hsupp : ∀ x y, rel x y →
              x ∈ { z | (∃ i, z = .inl (d₁.L i)) ∨ (∃ i, z = .inl (d₁.R i)) ∨
                        (∃ i, z = .inr (d₂.L i)) ∨ (∃ i, z = .inr (d₂.R i)) } ∧
              y ∈ { z | (∃ i, z = .inl (d₁.L i)) ∨ (∃ i, z = .inl (d₁.R i)) ∨
                        (∃ i, z = .inr (d₂.L i)) ∨ (∃ i, z = .inr (d₂.R i)) } := by
            rintro _ _ (⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩)
            · exact ⟨Or.inl ⟨i, rfl⟩, Or.inr (Or.inr (Or.inl ⟨i, rfl⟩))⟩
            · exact ⟨Or.inr (Or.inl ⟨i, rfl⟩), Or.inr (Or.inr (Or.inr ⟨i, rfl⟩))⟩
          have hπ_eq : ∀ x y, π x = π y → Relation.EqvGen rel x y := fun x y h =>
            Quotient.exact ((Fintype.equivFin (Quotient r)).injective h)
          have hπ_L : ∀ i : Fin k, f₁ (d₁.L i) = f₂ (d₂.L i) := fun i =>
            congrArg (Fintype.equivFin (Quotient r))
              (Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl ⟨i, rfl, rfl⟩)))
          have hπ_R : ∀ i : Fin k, f₁ (d₁.R i) = f₂ (d₂.R i) := fun i =>
            congrArg (Fintype.equivFin (Quotient r))
              (Quotient.sound (Relation.EqvGen.rel _ _ (Or.inr ⟨i, rfl, rfl⟩)))
          have hinj₁ : ∀ x ∈ d₁.T.vertSet, ∀ y ∈ d₁.T.vertSet, f₁ x = f₁ y →
              x = y ∨ (x ∈ d₁.T.rootBag ∧ y ∈ d₁.T.rootBag) := by
            intro x _ y _ hxy
            rcases eqvGen_ne_mem_support hsupp (hπ_eq _ _ hxy) with h | ⟨hx, hy⟩
            · exact Or.inl (Sum.inl.inj h)
            · have hx' : x ∈ d₁.T.rootBag := by
                rcases hx with ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, hi⟩
                · cases hi; exact d₁.L_in_root i
                · cases hi; exact d₁.R_in_root i
                · cases hi
                · cases hi
              have hy' : y ∈ d₁.T.rootBag := by
                rcases hy with ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, hi⟩
                · cases hi; exact d₁.L_in_root i
                · cases hi; exact d₁.R_in_root i
                · cases hi
                · cases hi
              exact Or.inr ⟨hx', hy'⟩
          have hinj₂ : ∀ x ∈ d₂.T.vertSet, ∀ y ∈ d₂.T.vertSet, f₂ x = f₂ y →
              x = y ∨ (x ∈ d₂.T.rootBag ∧ y ∈ d₂.T.rootBag) := by
            intro x _ y _ hxy
            rcases eqvGen_ne_mem_support hsupp (hπ_eq _ _ hxy) with h | ⟨hx, hy⟩
            · exact Or.inl (Sum.inr.inj h)
            · have hx' : x ∈ d₂.T.rootBag := by
                rcases hx with ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, hi⟩
                · cases hi
                · cases hi
                · cases hi; exact d₂.L_in_root i
                · cases hi; exact d₂.R_in_root i
              have hy' : y ∈ d₂.T.rootBag := by
                rcases hy with ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, hi⟩
                · cases hi
                · cases hi
                · cases hi; exact d₂.L_in_root i
                · cases hi; exact d₂.R_in_root i
              exact Or.inr ⟨hx', hy'⟩
          have hcross : ∀ x y, f₁ x = f₂ y → f₁ x ∈ B := by
            intro x y hxy
            rcases eqvGen_ne_mem_support hsupp (hπ_eq _ _ hxy) with h | ⟨hx, _⟩
            · cases h
            · rcases hx with ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, hi⟩
              · cases hi; exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
              · cases hi; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
              · cases hi
              · cases hi
          have hB1 : B ⊆ T₁'.rootBag := by
            intro w hw; rw [BagTree.map_rootBag]
            rcases Finset.mem_union.mp hw with hL | hR
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hL
              exact Finset.mem_image_of_mem f₁ (d₁.L_in_root i)
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hR
              exact Finset.mem_image_of_mem f₁ (d₁.R_in_root i)
          have hB2 : B ⊆ T₂'.rootBag := by
            intro w hw; rw [BagTree.map_rootBag]
            rcases Finset.mem_union.mp hw with hL | hR
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hL
              dsimp only [Function.comp]; rw [hπ_L i]; exact Finset.mem_image_of_mem f₂ (d₂.L_in_root i)
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hR
              dsimp only [Function.comp]; rw [hπ_R i]; exact Finset.mem_image_of_mem f₂ (d₂.R_in_root i)
          have hB_card : B.card ≤ 3 * k := by
            have h1 : ((Finset.univ : Finset (Fin k)).image (f₁ ∘ d₁.L)).card ≤ k :=
              Finset.card_image_le.trans (by simp)
            have h2 : ((Finset.univ : Finset (Fin k)).image (f₁ ∘ d₁.R)).card ≤ k :=
              Finset.card_image_le.trans (by simp)
            exact (Finset.card_union_le _ _).trans (by omega)
          some {
            m := m'
            F := F'
            L := f₁ ∘ d₁.L
            R := f₁ ∘ d₁.R
            T := T'
            width_le := by
              dsimp only [T', BagTree.maxBagSize]
              exact max_le hB_card (max_le
                (max_le hB_card ((d₁.T.map_maxBagSize_le f₁).trans d₁.width_le))
                (max_le hB_card ((d₂.T.map_maxBagSize_le f₂).trans d₂.width_le)))
            running_inter := by
              refine ⟨⟨d₁.T.map_hasRunningIntersection f₁ d₁.running_inter hinj₁,
                  fun w hw => hB1 (Finset.mem_inter.mp hw).2⟩,
                ⟨d₂.T.map_hasRunningIntersection f₂ d₂.running_inter hinj₂,
                  fun w hw => hB2 (Finset.mem_inter.mp hw).2⟩,
                fun w hw => (Finset.mem_inter.mp hw).2,
                fun w hw => (Finset.mem_inter.mp hw).2, ?_⟩
              intro w hw
              obtain ⟨hw1, hw2⟩ := Finset.mem_inter.mp hw
              rcases Finset.mem_union.mp hw1 with hB | hT1
              · exact hB
              · rcases Finset.mem_union.mp hw2 with hB | hT2
                · exact hB
                · rw [BagTree.map_vertSet] at hT1 hT2
                  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hT1
                  obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hT2
                  exact hcross x y hy.symm
            cover_vert := fun v => by
              let q := (Fintype.equivFin (Quotient r)).symm v
              obtain ⟨z, hz⟩ := Quotient.exists_rep q
              have hv : π z = v := by
                dsimp only [π]; rw [hz]; exact (Fintype.equivFin (Quotient r)).apply_symm_apply v
              cases z with
              | inl x =>
                  rw [← hv]
                  exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _
                    (by rw [BagTree.map_vertSet]; exact Finset.mem_image_of_mem f₁ (d₁.cover_vert x))))
              | inr y =>
                  rw [← hv]
                  exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
                    (by rw [BagTree.map_vertSet]; exact Finset.mem_image_of_mem f₂ (d₂.cover_vert y))))
            cover_edge := fun u v huv => by
              rcases (hF' u v).mp huv with ⟨a, b, hab, rfl, rfl⟩ | ⟨a, b, hab, rfl, rfl⟩
              · exact Or.inr (Or.inl (Or.inr (d₁.T.map_coversEdge f₁ (d₁.cover_edge a b hab))))
              · exact Or.inr (Or.inr (Or.inr (d₂.T.map_coversEdge f₂ (d₂.cover_edge a b hab))))
            L_in_root := fun i => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
            R_in_root := fun i => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
          }

/-- Universal gluing bijection: homomorphisms out of `glueGraphs F₁ F₂ rel` correspond bijectively
to compatible pairs of homomorphisms `(φ₁, φ₂)` respecting `rel`. -/
private theorem glueGraphs_card_eq {m₁ m₂ n : Nat} (F₁ : SimpleGraphSpec m₁)
    (F₂ : SimpleGraphSpec m₂) (rel : (Fin m₁ ⊕ Fin m₂) → (Fin m₁ ⊕ Fin m₂) → Prop)
    (G : SimpleGraphSpec n)
    (P : (Fin m₁ → Fin n) → (Fin m₂ → Fin n) → Prop) :
    let r : Setoid (Fin m₁ ⊕ Fin m₂) :=
      ⟨Relation.EqvGen rel, Relation.EqvGen.is_equivalence rel⟩
    let π : Fin m₁ ⊕ Fin m₂ → Fin (Fintype.card (Quotient r)) :=
      fun x => (Fintype.equivFin (Quotient r)) ⟦x⟧
    (match glueGraphs F₁ F₂ rel with
      | none => (0 : Nat)
      | some ⟨F', _⟩ =>
          (Finset.univ.filter fun φ : Fin (Fintype.card (Quotient r)) → Fin n =>
            isGraphHom F' G φ = true ∧ P (fun x => φ (π (.inl x))) (fun y => φ (π (.inr y)))).card) =
    (Finset.univ.filter fun p : (Fin m₁ → Fin n) × (Fin m₂ → Fin n) =>
      isGraphHom F₁ G p.1 = true ∧ isGraphHom F₂ G p.2 = true ∧
      (∀ x y, rel x y → Sum.elim p.1 p.2 x = Sum.elim p.1 p.2 y) ∧ P p.1 p.2).card := by
  classical
  intro r π
  dsimp only [glueGraphs]
  split_ifs with hloop
  · symm
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro ⟨φ₁, φ₂⟩ _ ⟨h1, h2, hrel, _⟩
    have hresp : ∀ x y, r.r x y → Sum.elim φ₁ φ₂ x = Sum.elim φ₁ φ₂ y := fun x y hxy => by
      induction hxy with
      | rel a b hab => exact hrel a b hab
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    let ψ : Fin (Fintype.card (Quotient r)) → Fin n :=
      fun u => Quotient.lift (Sum.elim φ₁ φ₂) hresp ((Fintype.equivFin (Quotient r)).symm u)
    have hψ_inl : ∀ a, ψ (π (.inl a)) = φ₁ a := fun a => by
      dsimp only [ψ, π]; rw [Equiv.symm_apply_apply]; rfl
    have hψ_inr : ∀ b, ψ (π (.inr b)) = φ₂ b := fun b => by
      dsimp only [ψ, π]; rw [Equiv.symm_apply_apply]; rfl
    obtain ⟨u, ⟨a, b, hab, ha, hb⟩ | ⟨a, b, hab, ha, hb⟩⟩ := hloop
    · have hadj := isGraphHom_iff.mp h1 a b hab
      dsimp only at hadj
      rw [← hψ_inl a, ← hψ_inl b] at hadj
      dsimp only [π] at hadj
      rw [ha, hb, G.irrefl] at hadj; cases hadj
    · have hadj := isGraphHom_iff.mp h2 a b hab
      dsimp only at hadj
      rw [← hψ_inr a, ← hψ_inr b] at hadj
      dsimp only [π] at hadj
      rw [ha, hb, G.irrefl] at hadj; cases hadj
  · refine Finset.card_bij
      (fun φ _ => (fun x => φ (π (.inl x)), fun y => φ (π (.inr y)))) ?_ ?_ ?_
    · intro φ hφ
      obtain ⟨hF', hP⟩ := (Finset.mem_filter.mp hφ).2
      have hhom := isGraphHom_iff.mp hF'
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        isGraphHom_iff.mpr fun a b hab => hhom _ _ (by simp; exact Or.inl ⟨a, b, hab, rfl, rfl⟩),
        isGraphHom_iff.mpr fun a b hab => hhom _ _ (by simp; exact Or.inr ⟨a, b, hab, rfl, rfl⟩),
        fun x y hxy => ?_, hP⟩
      have hq : π x = π y :=
        congrArg (Fintype.equivFin (Quotient r)) (Quotient.sound (Relation.EqvGen.rel _ _ hxy))
      cases x <;> cases y <;> exact congrArg φ hq
    · intro φ₁ _ φ₂ _ heq
      funext u
      let q := (Fintype.equivFin (Quotient r)).symm u
      obtain ⟨z, hz⟩ := Quotient.exists_rep q
      have hu : π z = u := by
        dsimp only [π]; rw [hz]; exact (Fintype.equivFin (Quotient r)).apply_symm_apply u
      rw [← hu]
      cases z with
      | inl x => exact congrFun (congrArg Prod.fst heq) x
      | inr y => exact congrFun (congrArg Prod.snd heq) y
    · intro ⟨φ₁, φ₂⟩ hmem
      obtain ⟨h1, h2, hrel, hP⟩ := (Finset.mem_filter.mp hmem).2
      have hresp : ∀ x y, r.r x y → Sum.elim φ₁ φ₂ x = Sum.elim φ₁ φ₂ y := fun x y hxy => by
        induction hxy with
        | rel a b hab => exact hrel a b hab
        | refl _ => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      let ψ : Fin (Fintype.card (Quotient r)) → Fin n :=
        fun u => Quotient.lift (Sum.elim φ₁ φ₂) hresp ((Fintype.equivFin (Quotient r)).symm u)
      have hψ_inl : ∀ a, ψ (π (.inl a)) = φ₁ a := fun a => by
        dsimp only [ψ, π]; rw [Equiv.symm_apply_apply]; rfl
      have hψ_inr : ∀ b, ψ (π (.inr b)) = φ₂ b := fun b => by
        dsimp only [ψ, π]; rw [Equiv.symm_apply_apply]; rfl
      refine ⟨ψ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isGraphHom_iff.mpr fun u v huv => ?_, ?_⟩,
        Prod.ext (funext hψ_inl) (funext hψ_inr)⟩
      · rcases of_decide_eq_true huv with ⟨a, b, hab, rfl, rfl⟩ | ⟨a, b, hab, rfl, rfl⟩
        · rw [hψ_inl, hψ_inl]; exact isGraphHom_iff.mp h1 a b hab
        · rw [hψ_inr, hψ_inr]; exact isGraphHom_iff.mp h2 a b hab
      · simpa [hψ_inl, hψ_inr] using hP

/-- Matrix multiplication matches diagram composition: `twHomMat (D₁.comp D₂) G = twHomMat D₁ G * twHomMat D₂ G`. -/
private theorem twHomMat_comp {k n : Nat} (D₁ D₂ : TwDiagram k) (G : SimpleGraphSpec n) :
    twHomMat (D₁.comp D₂) G = twHomMat D₁ G * twHomMat D₂ G := by
  classical
  cases D₁ with
  | none => ext a b; simp [TwDiagram.comp, twHomMat]
  | some d₁ =>
      cases D₂ with
      | none => ext a b; simp [TwDiagram.comp, twHomMat]
      | some d₂ =>
          ext a b
          simp only [Matrix.mul_apply]
          have hcard := glueGraphs_card_eq d₁.F d₂.F (compRel d₁ d₂) G
            (fun φ₁ φ₂ => (∀ i, φ₁ (d₁.L i) = a i) ∧ (∀ i, φ₂ (d₂.R i) = b i))
          dsimp only at hcard
          have hLHS : twHomMat (TwDiagram.comp (some d₁) (some d₂)) G a b =
              ((Finset.univ.filter fun p : (Fin d₁.m → Fin n) × (Fin d₂.m → Fin n) =>
                isGraphHom d₁.F G p.1 = true ∧ isGraphHom d₂.F G p.2 = true ∧
                (∀ x y, compRel d₁ d₂ x y → Sum.elim p.1 p.2 x = Sum.elim p.1 p.2 y) ∧
                (∀ i, p.1 (d₁.L i) = a i) ∧ (∀ i, p.2 (d₂.R i) = b i)).card : ℝ) := by
            refine Eq.trans ?_ (Eq.trans (congrArg (Nat.cast (R := ℝ)) hcard)
              (congrArg (Nat.cast (R := ℝ)) (congrArg Finset.card (by ext; simp))))
            dsimp only [TwDiagram.comp]
            cases glueGraphs d₁.F d₂.F (compRel d₁ d₂) with
            | none => simp [twHomMat]
            | some x => simp only [twHomMat]; congr 1
          rw [hLHS]
          let rel := compRel d₁ d₂
          -- Partition RHS pairs by intermediate tuple `c : Fin k → Fin n`.
          have hpart : (Finset.univ.filter fun p : (Fin d₁.m → Fin n) × (Fin d₂.m → Fin n) =>
              isGraphHom d₁.F G p.1 = true ∧ isGraphHom d₂.F G p.2 = true ∧
              (∀ x y, rel x y → Sum.elim p.1 p.2 x = Sum.elim p.1 p.2 y) ∧
              (∀ i, p.1 (d₁.L i) = a i) ∧ (∀ i, p.2 (d₂.R i) = b i)).card =
              ∑ c : Fin k → Fin n,
                (Finset.univ.filter fun φ₁ : Fin d₁.m → Fin n =>
                  isGraphHom d₁.F G φ₁ = true ∧ (∀ i, φ₁ (d₁.L i) = a i) ∧ (∀ i, φ₁ (d₁.R i) = c i)).card *
                (Finset.univ.filter fun φ₂ : Fin d₂.m → Fin n =>
                  isGraphHom d₂.F G φ₂ = true ∧ (∀ i, φ₂ (d₂.L i) = c i) ∧ (∀ i, φ₂ (d₂.R i) = b i)).card := by
            simp_rw [← Finset.card_product]
            rw [← Finset.card_sigma]
            refine Finset.card_bij
              (fun p _ => ⟨fun i => p.1 (d₁.R i), p⟩) ?_ ?_ ?_
            · intro ⟨φ₁, φ₂⟩ hp
              obtain ⟨h1, h2, hrel, hL, hR⟩ := (Finset.mem_filter.mp hp).2
              refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, hL, fun _ => rfl⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2,
                  fun i => (hrel _ _ ⟨i, rfl, rfl⟩).symm, hR⟩⟩⟩
            · intro _ _ _ _ h; exact eq_of_heq (Sigma.ext_iff.mp h).2
            · intro ⟨c, φ₁, φ₂⟩ hmem
              obtain ⟨_, hprod⟩ := Finset.mem_sigma.mp hmem
              obtain ⟨h1, h2⟩ := Finset.mem_product.mp hprod
              obtain ⟨hh1, hL1, hR1⟩ := (Finset.mem_filter.mp h1).2
              obtain ⟨hh2, hL2, hR2⟩ := (Finset.mem_filter.mp h2).2
              refine ⟨(φ₁, φ₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh1, hh2, ?_, hL1, hR2⟩,
                Sigma.ext (funext hR1) HEq.rfl⟩
              rintro _ _ ⟨i, rfl, rfl⟩
              exact (hR1 i).trans (hL2 i).symm
          rw [hpart]
          push_cast
          rfl

/-- Entrywise (Schur) product matches `TwDiagram.schur`. -/
private theorem twHomMat_schur {k n : Nat} (D₁ D₂ : TwDiagram k) (G : SimpleGraphSpec n)
    (a b : Fin k → Fin n) :
    twHomMat (D₁.schur D₂) G a b = twHomMat D₁ G a b * twHomMat D₂ G a b := by
  classical
  cases D₁ with
  | none => simp [TwDiagram.schur, twHomMat]
  | some d₁ =>
      cases D₂ with
      | none => simp [TwDiagram.schur, twHomMat]
      | some d₂ =>
          have hcard := glueGraphs_card_eq d₁.F d₂.F (schurRel d₁ d₂) G
            (fun φ₁ _ => (∀ i, φ₁ (d₁.L i) = a i) ∧ (∀ i, φ₁ (d₁.R i) = b i))
          dsimp only at hcard
          have hLHS : twHomMat (TwDiagram.schur (some d₁) (some d₂)) G a b =
              ((Finset.univ.filter fun p : (Fin d₁.m → Fin n) × (Fin d₂.m → Fin n) =>
                isGraphHom d₁.F G p.1 = true ∧ isGraphHom d₂.F G p.2 = true ∧
                (∀ x y, schurRel d₁ d₂ x y → Sum.elim p.1 p.2 x = Sum.elim p.1 p.2 y) ∧
                (∀ i, p.1 (d₁.L i) = a i) ∧ (∀ i, p.1 (d₁.R i) = b i)).card : ℝ) := by
            refine Eq.trans ?_ (Eq.trans (congrArg (Nat.cast (R := ℝ)) hcard)
              (congrArg (Nat.cast (R := ℝ)) (congrArg Finset.card (by ext; simp))))
            dsimp only [TwDiagram.schur]
            cases glueGraphs d₁.F d₂.F (schurRel d₁ d₂) with
            | none => simp [twHomMat]
            | some x => simp only [twHomMat]; congr 1
          rw [hLHS]
          let rel := schurRel d₁ d₂
          have hprod : (Finset.univ.filter fun p : (Fin d₁.m → Fin n) × (Fin d₂.m → Fin n) =>
              isGraphHom d₁.F G p.1 = true ∧ isGraphHom d₂.F G p.2 = true ∧
              (∀ x y, rel x y → Sum.elim p.1 p.2 x = Sum.elim p.1 p.2 y) ∧
              (∀ i, p.1 (d₁.L i) = a i) ∧ (∀ i, p.1 (d₁.R i) = b i)) =
              (Finset.univ.filter fun φ₁ : Fin d₁.m → Fin n =>
                isGraphHom d₁.F G φ₁ = true ∧ (∀ i, φ₁ (d₁.L i) = a i) ∧ (∀ i, φ₁ (d₁.R i) = b i)) ×ˢ
              (Finset.univ.filter fun φ₂ : Fin d₂.m → Fin n =>
                isGraphHom d₂.F G φ₂ = true ∧ (∀ i, φ₂ (d₂.L i) = a i) ∧ (∀ i, φ₂ (d₂.R i) = b i)) := by
            ext ⟨φ₁, φ₂⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
            constructor
            · rintro ⟨h1, h2, hrel, hL, hR⟩
              refine ⟨⟨h1, hL, hR⟩, ⟨h2,
                fun i => (hrel _ _ (Or.inl ⟨i, rfl, rfl⟩)).symm.trans (hL i),
                fun i => (hrel _ _ (Or.inr ⟨i, rfl, rfl⟩)).symm.trans (hR i)⟩⟩
            · rintro ⟨⟨h1, hL1, hR1⟩, ⟨h2, hL2, hR2⟩⟩
              refine ⟨h1, h2, ?_, hL1, hR1⟩
              rintro _ _ (⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩)
              · exact (hL1 i).trans (hL2 i).symm
              · exact (hR1 i).trans (hR2 i).symm
          rw [hprod, Finset.card_product]
          push_cast; rfl

/-- Frobenius inner product of `twHomMat D₁ G` and `twHomMat D₂ G` equals `homCount` of
`D₁.schur D₂` (or `0` if `none`). -/
private theorem twHomMat_trace_eq_homCount {k n : Nat} (D₁ D₂ : TwDiagram k)
    (G : SimpleGraphSpec n) :
    ((twHomMat D₁ G)ᵀ * twHomMat D₂ G).trace =
      match D₁.schur D₂ with
      | none => 0
      | some d => (homCount d.F G : ℝ) := by
  classical
  have htr : ((twHomMat D₁ G)ᵀ * twHomMat D₂ G).trace =
      ∑ a : Fin k → Fin n, ∑ b : Fin k → Fin n, twHomMat (D₁.schur D₂) G a b := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      (twHomMat_schur D₁ D₂ G a b).symm
  rw [htr]
  cases hD : D₁.schur D₂ with
  | none => simp [twHomMat]
  | some d =>
      dsimp only
      rw [homCount_eq_sum]
      have hcard : (∑ φ : Fin d.m → Fin n, if isGraphHom d.F G φ = true then 1 else 0) =
          (Finset.univ.filter fun φ : Fin d.m → Fin n => isGraphHom d.F G φ = true).card := by
        rw [Finset.card_filter]
      rw [hcard]
      have hsum : (∑ a : Fin k → Fin n, ∑ b : Fin k → Fin n,
          (Finset.univ.filter fun φ : Fin d.m → Fin n =>
            isGraphHom d.F G φ = true ∧ (∀ i, φ (d.L i) = a i) ∧ (∀ i, φ (d.R i) = b i)).card) =
          (Finset.univ.filter fun φ : Fin d.m → Fin n => isGraphHom d.F G φ = true).card := by
        rw [← Fintype.sum_prod_type (f := fun p : (Fin k → Fin n) × (Fin k → Fin n) =>
            (Finset.univ.filter fun φ : Fin d.m → Fin n =>
              isGraphHom d.F G φ = true ∧ (∀ i, φ (d.L i) = p.1 i) ∧ (∀ i, φ (d.R i) = p.2 i)).card),
            ← Finset.card_sigma]
        refine Finset.card_bij (fun x _ => x.2) ?_ ?_ ?_
        · intro ⟨⟨a, b⟩, φ⟩ hx
          obtain ⟨_, hφ⟩ := Finset.mem_sigma.mp hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hφ).2.1⟩
        · intro ⟨⟨a₁, b₁⟩, φ₁⟩ hx₁ ⟨⟨a₂, b₂⟩, φ₂⟩ hx₂ heq
          dsimp only at heq; subst heq
          obtain ⟨_, hφ₁⟩ := Finset.mem_sigma.mp hx₁
          obtain ⟨_, hφ₂⟩ := Finset.mem_sigma.mp hx₂
          obtain ⟨_, hL1, hR1⟩ := (Finset.mem_filter.mp hφ₁).2
          obtain ⟨_, hL2, hR2⟩ := (Finset.mem_filter.mp hφ₂).2
          have ha : a₁ = a₂ := funext fun i => (hL1 i).symm.trans (hL2 i)
          have hb : b₁ = b₂ := funext fun i => (hR1 i).symm.trans (hR2 i)
          subst ha; subst hb; rfl
        · intro φ hφ
          exact ⟨⟨(fun i => φ (d.L i), fun i => φ (d.R i)), φ⟩,
            Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hφ).2,
                fun _ => rfl, fun _ => rfl⟩⟩, rfl⟩
      dsimp only [twHomMat, Matrix.of_apply]
      exact_mod_cast hsum

/-- Elementary generators in `TwDiagram k` (`k ≥ 1`): identity, all-ones, single-wire forget,
wire-equality indicator, and wire-adjacency indicator. -/
private def twIdDiag (k : Nat) : TwDiagram k :=
  some {
    m := k
    F := { adj _ _ := false, symm _ _ := rfl, irrefl _ := rfl }
    L := id, R := id
    T := .leaf Finset.univ
    width_le := by simp [BagTree.maxBagSize]; omega
    running_inter := trivial
    cover_vert := fun v => Finset.mem_univ v
    cover_edge := fun _ _ h => by simp at h
    L_in_root := fun i => Finset.mem_univ i
    R_in_root := fun i => Finset.mem_univ i
  }

private theorem twHomMat_idDiag {k n : Nat} (G : SimpleGraphSpec n) :
    twHomMat (twIdDiag k) G = 1 := by
  classical
  ext a b
  dsimp only [twIdDiag, twHomMat, Matrix.of_apply, id]
  rw [Matrix.one_apply]
  by_cases hab : a = b
  · subst hab
    have hsing : (Finset.univ.filter fun φ : Fin k → Fin n =>
        isGraphHom { adj := fun _ _ => false, symm := fun _ _ => rfl, irrefl := fun _ => rfl } G φ = true ∧
        (∀ i, φ i = a i) ∧ (∀ i, φ i = a i)) = {a} := by
      ext φ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨_, h1, _⟩; exact funext h1
      · rintro rfl; exact ⟨isGraphHom_iff.mpr fun _ _ h => by simp at h, fun _ => rfl, fun _ => rfl⟩
    rw [hsing, Finset.card_singleton]; simp
  · have hemp : (Finset.univ.filter fun φ : Fin k → Fin n =>
        isGraphHom { adj := fun _ _ => false, symm := fun _ _ => rfl, irrefl := fun _ => rfl } G φ = true ∧
        (∀ i, φ i = a i) ∧ (∀ i, φ i = b i)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro φ _ ⟨_, h1, h2⟩; exact hab (funext fun i => (h1 i).symm.trans (h2 i))
    rw [hemp, Finset.card_empty]; simp [hab]

private def twAllOnesDiag (k : Nat) : TwDiagram k :=
  some {
    m := 2 * k
    F := { adj _ _ := false, symm _ _ := rfl, irrefl _ := rfl }
    L := fun i => ⟨i.val, by omega⟩
    R := fun i => ⟨k + i.val, by omega⟩
    T := .leaf Finset.univ
    width_le := by simp [BagTree.maxBagSize]; omega
    running_inter := trivial
    cover_vert := fun v => Finset.mem_univ v
    cover_edge := fun _ _ h => by simp at h
    L_in_root := fun _ => Finset.mem_univ _
    R_in_root := fun _ => Finset.mem_univ _
  }

private theorem twHomMat_allOnesDiag {k n : Nat} (G : SimpleGraphSpec n) :
    twHomMat (twAllOnesDiag k) G = Matrix.of (fun _ _ => (1 : ℝ)) := by
  classical
  ext a b
  dsimp only [twAllOnesDiag, twHomMat, Matrix.of_apply]
  have hsing : (Finset.univ.filter fun φ : Fin (2 * k) → Fin n =>
      isGraphHom { adj := fun _ _ => false, symm := fun _ _ => rfl, irrefl := fun _ => rfl } G φ = true ∧
      (∀ i : Fin k, φ ⟨i.val, by omega⟩ = a i) ∧ (∀ i : Fin k, φ ⟨k + i.val, by omega⟩ = b i)) =
      {joinKV a b} := by
    ext φ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hL, hR⟩
      funext x
      dsimp only [joinKV]
      split_ifs with hx
      · exact hL ⟨x.val, hx⟩
      · have h := hR ⟨x.val - k, by omega⟩
        convert h using 2; ext; dsimp only; omega
    · rintro rfl
      refine ⟨isGraphHom_iff.mpr fun _ _ h => by simp at h,
        fun i => by simp [joinKV, i.isLt],
        fun i => by
          have hn : ¬ (k + i.val < k) := by omega
          simp only [joinKV, hn, ↓reduceDIte]
          exact congrArg b (Fin.ext (by dsimp only; omega))⟩
  rw [hsing, Finset.card_singleton]; simp

private def twForgetDiag (k : Nat) (hk : 1 ≤ k) (s : Fin k) : TwDiagram k :=
  some {
    m := k + 1
    F := { adj _ _ := false, symm _ _ := rfl, irrefl _ := rfl }
    L := fun i => if i = s then ⟨k, Nat.lt_succ_self k⟩ else ⟨i.val, by omega⟩
    R := fun i => ⟨i.val, by omega⟩
    T := .leaf Finset.univ
    width_le := by simp [BagTree.maxBagSize]; omega
    running_inter := trivial
    cover_vert := fun v => Finset.mem_univ v
    cover_edge := fun _ _ h => by simp at h
    L_in_root := fun _ => Finset.mem_univ _
    R_in_root := fun _ => Finset.mem_univ _
  }

private theorem twHomMat_forgetDiag {k n : Nat} (hk : 1 ≤ k) (s : Fin k) (G : SimpleGraphSpec n)
    (a b : Fin k → Fin n) :
    twHomMat (twForgetDiag k hk s) G a b = if ∀ i : Fin k, i ≠ s → a i = b i then (1 : ℝ) else 0 := by
  classical
  dsimp only [twForgetDiag, twHomMat, Matrix.of_apply]
  by_cases hok : ∀ i : Fin k, i ≠ s → a i = b i
  · let φ₀ : Fin (k + 1) → Fin n := fun x => if hx : x.val < k then b ⟨x.val, hx⟩ else a s
    have hsing : (Finset.univ.filter fun φ : Fin (k + 1) → Fin n =>
        isGraphHom { adj := fun _ _ => false, symm := fun _ _ => rfl, irrefl := fun _ => rfl } G φ = true ∧
        (∀ i : Fin k, φ (if i = s then ⟨k, Nat.lt_succ_self k⟩ else ⟨i.val, by omega⟩) = a i) ∧
        (∀ i : Fin k, φ ⟨i.val, by omega⟩ = b i)) = {φ₀} := by
      ext φ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hL, hR⟩
        funext x
        dsimp only [φ₀]
        split_ifs with hx
        · exact hR ⟨x.val, hx⟩
        · have hxlt : x.val < k + 1 := x.isLt
          have hx' : x = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp only; omega)
          subst hx'; simpa using hL s
      · rintro rfl
        refine ⟨isGraphHom_iff.mpr fun _ _ h => by simp at h, fun i => ?_,
          fun i => by simp [φ₀, i.isLt]⟩
        by_cases his : i = s
        · subst his; simp [φ₀]
        · simp only [his, ↓reduceIte, φ₀, i.isLt, ↓reduceDIte]
          exact (hok i his).symm
    rw [hsing, Finset.card_singleton, ite_eq_left_iff.mpr fun h => absurd hok h, Nat.cast_one]
  · have hemp : (Finset.univ.filter fun φ : Fin (k + 1) → Fin n =>
        isGraphHom { adj := fun _ _ => false, symm := fun _ _ => rfl, irrefl := fun _ => rfl } G φ = true ∧
        (∀ i : Fin k, φ (if i = s then ⟨k, Nat.lt_succ_self k⟩ else ⟨i.val, by omega⟩) = a i) ∧
        (∀ i : Fin k, φ ⟨i.val, by omega⟩ = b i)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro φ _ ⟨_, hL, hR⟩
      apply hok; intro i his
      have h1 := hL i; simp only [his, ↓reduceIte] at h1
      exact h1.symm.trans (hR i)
    rw [hemp, Finset.card_empty]; simp [hok]

private def twEqDiag (k : Nat) (p q : Fin (2 * k)) : TwDiagram k :=
  some {
    m := 2 * k
    F := { adj _ _ := false, symm _ _ := rfl, irrefl _ := rfl }
    L := fun i => let x : Fin (2 * k) := ⟨i.val, by omega⟩; if x = q then p else x
    R := fun i => let x : Fin (2 * k) := ⟨k + i.val, by omega⟩; if x = q then p else x
    T := .leaf Finset.univ
    width_le := by simp [BagTree.maxBagSize]; omega
    running_inter := trivial
    cover_vert := fun v => Finset.mem_univ v
    cover_edge := fun _ _ h => by simp at h
    L_in_root := fun _ => Finset.mem_univ _
    R_in_root := fun _ => Finset.mem_univ _
  }

/-- Note: when `p ≠ q`, `twEqDiag` leaves vertex `q` unconstrained (`n` choices), so dividing by `n`
or using it in Schur intertwining (`(n * δ_{x p = x q}) * C = (n * δ_{y p = y q}) * C`) immediately
forces `x p = x q ↔ y p = y q` on the support of `C`! -/
private theorem twHomMat_eqDiag {k n : Nat} (p q : Fin (2 * k)) (hpq : p ≠ q)
    (G : SimpleGraphSpec n) (a b : Fin k → Fin n) :
    twHomMat (twEqDiag k p q) G a b =
      if joinKV a b p = joinKV a b q then (n : ℝ) else 0 := by
  classical
  dsimp only [twEqDiag, twHomMat, Matrix.of_apply]
  by_cases heq : joinKV a b p = joinKV a b q
  · have hbij : (Finset.univ.filter fun φ : Fin (2 * k) → Fin n =>
        isGraphHom { adj := fun _ _ => false, symm := fun _ _ => rfl, irrefl := fun _ => rfl } G φ = true ∧
        (∀ i : Fin k, φ (if (⟨i.val, by omega⟩ : Fin (2 * k)) = q then p
          else ⟨i.val, by omega⟩) = a i) ∧
        (∀ i : Fin k, φ (if (⟨k + i.val, by omega⟩ : Fin (2 * k)) = q then p
          else ⟨k + i.val, by omega⟩) = b i)).card = n := by
      have hcard_n : (Finset.univ : Finset (Fin n)).card = n := by simp
      conv_rhs => rw [← hcard_n]
      refine Finset.card_bij (fun φ _ => φ q) (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro φ₁ hφ₁ φ₂ hφ₂ hqeq
        obtain ⟨_, hL1, hR1⟩ := (Finset.mem_filter.mp hφ₁).2
        obtain ⟨_, hL2, hR2⟩ := (Finset.mem_filter.mp hφ₂).2
        funext x
        by_cases hxq : x = q
        · subst hxq; exact hqeq
        · by_cases hxk : x.val < k
          · have h1 := hL1 ⟨x.val, hxk⟩; have h2 := hL2 ⟨x.val, hxk⟩
            have hne : (⟨x.val, by omega⟩ : Fin (2 * k)) ≠ q := fun h => hxq (Fin.ext (congrArg Fin.val h))
            simp only [hne, ↓reduceIte] at h1 h2
            exact h1.trans h2.symm
          · have h1 := hR1 ⟨x.val - k, by omega⟩; have h2 := hR2 ⟨x.val - k, by omega⟩
            have hx_eq : (⟨k + (x.val - k), by omega⟩ : Fin (2 * k)) = x := Fin.ext (by dsimp only; omega)
            rw [hx_eq] at h1 h2
            simp only [hxq, ↓reduceIte] at h1 h2
            exact h1.trans h2.symm
      · intro c _
        let φ : Fin (2 * k) → Fin n := fun x => if x = q then c else joinKV a b x
        refine ⟨φ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          isGraphHom_iff.mpr fun _ _ h => by simp at h, fun i => ?_, fun i => ?_⟩, by simp [φ]⟩
        · by_cases hi : (⟨i.val, by omega⟩ : Fin (2 * k)) = q
          · simp only [hi, ↓reduceIte, φ, hpq]; rw [heq, ← hi]; simp [joinKV, i.isLt]
          · simp only [hi, ↓reduceIte, φ, joinKV, i.isLt, ↓reduceDIte]
        · by_cases hi : (⟨k + i.val, by omega⟩ : Fin (2 * k)) = q
          · simp only [hi, ↓reduceIte, φ, hpq]; rw [heq, ← hi]
            have hn : ¬ (k + i.val < k) := by omega
            simp only [joinKV, hn, ↓reduceDIte]
            exact congrArg b (Fin.ext (by dsimp only; omega))
          · simp only [hi, ↓reduceIte, φ]
            have hn : ¬ (k + i.val < k) := by omega
            simp only [joinKV, hn, ↓reduceDIte]
            exact congrArg b (Fin.ext (by dsimp only; omega))
    rw [hbij]; simp [heq]
  · have hemp : (Finset.univ.filter fun φ : Fin (2 * k) → Fin n =>
        isGraphHom { adj := fun _ _ => false, symm := fun _ _ => rfl, irrefl := fun _ => rfl } G φ = true ∧
        (∀ i : Fin k, φ (if (⟨i.val, by omega⟩ : Fin (2 * k)) = q then p
          else ⟨i.val, by omega⟩) = a i) ∧
        (∀ i : Fin k, φ (if (⟨k + i.val, by omega⟩ : Fin (2 * k)) = q then p
          else ⟨k + i.val, by omega⟩) = b i)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro φ _ ⟨_, hL, hR⟩
      have heval : ∀ x : Fin (2 * k), φ (if x = q then p else x) = joinKV a b x := fun x => by
        by_cases hx : x.val < k
        · have h := hL ⟨x.val, hx⟩
          have hx_eq : (⟨x.val, by omega⟩ : Fin (2 * k)) = x := Fin.ext rfl
          rw [hx_eq] at h
          simpa [joinKV, hx] using h
        · have h := hR ⟨x.val - k, by omega⟩
          have hx_eq : (⟨k + (x.val - k), by omega⟩ : Fin (2 * k)) = x := Fin.ext (by dsimp only; omega)
          rw [hx_eq] at h
          simpa [joinKV, hx] using h
      have hp' := heval p; simp only [hpq, ↓reduceIte] at hp'
      have hq' := heval q; simp only [↓reduceIte] at hq'
      exact heq (hp'.symm.trans hq')
    rw [hemp, Finset.card_empty]; simp [heq]

private def twAdjDiag (k : Nat) (p q : Fin (2 * k)) (hpq : p ≠ q) : TwDiagram k :=
  some {
    m := 2 * k
    F := {
      adj u v := decide ((u = p ∧ v = q) ∨ (u = q ∧ v = p))
      symm u v := decide_eq_decide.mpr (by tauto)
      irrefl u := by
        rw [decide_eq_false_iff_not]
        rintro (⟨rfl, h⟩ | ⟨rfl, h⟩) <;> exact hpq (by first | exact h | exact h.symm)
    }
    L := fun i => ⟨i.val, by omega⟩
    R := fun i => ⟨k + i.val, by omega⟩
    T := .leaf Finset.univ
    width_le := by simp [BagTree.maxBagSize]; omega
    running_inter := trivial
    cover_vert := fun v => Finset.mem_univ v
    cover_edge := fun u v _ => ⟨Finset.mem_univ u, Finset.mem_univ v⟩
    L_in_root := fun _ => Finset.mem_univ _
    R_in_root := fun _ => Finset.mem_univ _
  }

private def twAdjGraph (k : Nat) (p q : Fin (2 * k)) (hpq : p ≠ q) : SimpleGraphSpec (2 * k) where
  adj u v := decide ((u = p ∧ v = q) ∨ (u = q ∧ v = p))
  symm u v := decide_eq_decide.mpr (by tauto)
  irrefl u := by
    rw [decide_eq_false_iff_not]
    rintro (⟨rfl, h⟩ | ⟨rfl, h⟩) <;> exact hpq (by first | exact h | exact h.symm)

private theorem twHomMat_adjDiag {k n : Nat} (p q : Fin (2 * k)) (hpq : p ≠ q)
    (G : SimpleGraphSpec n) (a b : Fin k → Fin n) :
    twHomMat (twAdjDiag k p q hpq) G a b =
      if G.adj (joinKV a b p) (joinKV a b q) = true then (1 : ℝ) else 0 := by
  classical
  dsimp only [twAdjDiag, twHomMat, Matrix.of_apply]
  change ((Finset.univ.filter fun φ : Fin (2 * k) → Fin n =>
      isGraphHom (twAdjGraph k p q hpq) G φ = true ∧
      (∀ i : Fin k, φ ⟨i.val, by omega⟩ = a i) ∧ (∀ i : Fin k, φ ⟨k + i.val, by omega⟩ = b i)).card : ℝ) = _
  by_cases hadj : G.adj (joinKV a b p) (joinKV a b q) = true
  · have hsing : (Finset.univ.filter fun φ : Fin (2 * k) → Fin n =>
        isGraphHom (twAdjGraph k p q hpq) G φ = true ∧
        (∀ i : Fin k, φ ⟨i.val, by omega⟩ = a i) ∧ (∀ i : Fin k, φ ⟨k + i.val, by omega⟩ = b i)) =
        {joinKV a b} := by
      ext φ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hL, hR⟩
        funext x; dsimp only [joinKV]; split_ifs with hx
        · exact hL ⟨x.val, hx⟩
        · have h := hR ⟨x.val - k, by omega⟩
          convert h using 2; ext; dsimp only; omega
      · rintro rfl
        refine ⟨isGraphHom_iff.mpr fun u v huv => ?_,
          fun i => by simp [joinKV, i.isLt],
          fun i => by
            have hn : ¬ (k + i.val < k) := by omega
            simp only [joinKV, hn, ↓reduceDIte]
            exact congrArg b (Fin.ext (by dsimp only; omega))⟩
        rcases of_decide_eq_true huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hadj
        · rw [G.symm]; exact hadj
    rw [hsing, Finset.card_singleton]; simp [hadj]
  · have hemp : (Finset.univ.filter fun φ : Fin (2 * k) → Fin n =>
        isGraphHom (twAdjGraph k p q hpq) G φ = true ∧
        (∀ i : Fin k, φ ⟨i.val, by omega⟩ = a i) ∧ (∀ i : Fin k, φ ⟨k + i.val, by omega⟩ = b i)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro φ _ ⟨hhom, hL, hR⟩
      have hφ : φ = joinKV a b := funext fun x => by
        dsimp only [joinKV]; split_ifs with hx
        · exact hL ⟨x.val, hx⟩
        · have h := hR ⟨x.val - k, by omega⟩
          convert h using 2; ext; dsimp only; omega
      subst hφ
      exact hadj (isGraphHom_iff.mp hhom p q (by simp [twAdjGraph]))
    rw [hemp, Finset.card_empty]; simp [hadj]

/- Slot-marginalized Choi expectation `slotVal C S assign` over `2k` slots. -/
private noncomputable def slotVal {n k : Nat}
    (C : Matrix ((Fin k → Fin n) × (Fin k → Fin n)) ((Fin k → Fin n) × (Fin k → Fin n)) ℝ)
    (S : Finset (Fin (2 * k))) (assign : Fin (2 * k) → Fin n × Fin n) : ℝ :=
  (1 / (n : ℝ) ^ (2 * k - S.card)) *
    ∑ g : Fin (2 * k) → Fin n, ∑ h : Fin (2 * k) → Fin n,
      if ∀ s ∈ S, g s = (assign s).1 ∧ h s = (assign s).2 then
        C (splitL g, splitL h) (splitR g, splitR h)
      else 0

/-- Permutation invariance of `slotVal` inherited from `S_{2k}`-invariance of `C`. -/
private theorem slotVal_perm {n k : Nat}
    {C : Matrix ((Fin k → Fin n) × (Fin k → Fin n)) ((Fin k → Fin n) × (Fin k → Fin n)) ℝ}
    (hC_perm : ∀ (π : Equiv.Perm (Fin (2 * k))) (g h : Fin (2 * k) → Fin n),
      C (splitL (g ∘ π), splitL (h ∘ π)) (splitR (g ∘ π), splitR (h ∘ π)) =
      C (splitL g, splitL h) (splitR g, splitR h))
    (π : Equiv.Perm (Fin (2 * k))) (S : Finset (Fin (2 * k)))
    (assign : Fin (2 * k) → Fin n × Fin n) :
    slotVal C (S.image π) (assign ∘ π.symm) = slotVal C S assign := by
  dsimp only [slotVal]
  rw [Finset.card_image_of_injective S π.injective]
  congr 1
  let eqv : (Fin (2 * k) → Fin n) ≃ (Fin (2 * k) → Fin n) :=
    { toFun f := f ∘ π, invFun f := f ∘ π.symm,
      left_inv f := funext fun i => by simp,
      right_inv f := funext fun i => by simp }
  refine Fintype.sum_equiv eqv _ _ fun g => Fintype.sum_equiv eqv _ _ fun h => ?_
  dsimp only [eqv, Equiv.coe_fn_mk]
  rw [hC_perm π g h]
  refine if_congr ⟨fun hall s hs => ?_, fun hall s hs => ?_⟩ rfl rfl
  · have := hall (π s) (Finset.mem_image_of_mem π hs); simpa using this
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs; simpa using hall t ht

/-- Congruence of `slotVal` with respect to agreement on `S`. -/
private theorem slotVal_congr {n k : Nat}
    {C : Matrix ((Fin k → Fin n) × (Fin k → Fin n)) ((Fin k → Fin n) × (Fin k → Fin n)) ℝ}
    (S : Finset (Fin (2 * k))) (a₁ a₂ : Fin (2 * k) → Fin n × Fin n)
    (h : ∀ s ∈ S, a₁ s = a₂ s) :
    slotVal C S a₁ = slotVal C S a₂ := by
  dsimp only [slotVal]
  congr 1
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun f _ =>
    if_congr (forall₂_congr fun s hs => by rw [h s hs]) rfl rfl

/-- Single-slot row and column marginalization for `slotVal`. -/
private theorem slotVal_marg {n k : Nat} (hk : 1 ≤ k) (hn_ne : (n : ℝ) ≠ 0)
    {C : Matrix ((Fin k → Fin n) × (Fin k → Fin n)) ((Fin k → Fin n) × (Fin k → Fin n)) ℝ}
    (hC_perm : ∀ (π : Equiv.Perm (Fin (2 * k))) (g h : Fin (2 * k) → Fin n),
      C (splitL (g ∘ π), splitL (h ∘ π)) (splitR (g ∘ π), splitR (h ∘ π)) =
      C (splitL g, splitL h) (splitR g, splitR h))
    (hC_forget0 : ∀ (g h : Fin (2 * k) → Fin n) (a b : Fin n),
      let s0 : Fin (2 * k) := ⟨0, by omega⟩
      (∑ y : Fin n, C (splitL (Function.update g s0 a), splitL (Function.update h s0 y))
                      (splitR (Function.update g s0 a), splitR (Function.update h s0 y))) =
      (1 / (n : ℝ)) * ∑ x : Fin n, ∑ y : Fin n,
        C (splitL (Function.update g s0 x), splitL (Function.update h s0 y))
          (splitR (Function.update g s0 x), splitR (Function.update h s0 y)) ∧
      (∑ x : Fin n, C (splitL (Function.update g s0 x), splitL (Function.update h s0 b))
                      (splitR (Function.update g s0 x), splitR (Function.update h s0 b))) =
      (1 / (n : ℝ)) * ∑ x : Fin n, ∑ y : Fin n,
        C (splitL (Function.update g s0 x), splitL (Function.update h s0 y))
          (splitR (Function.update g s0 x), splitR (Function.update h s0 y)))
    (S : Finset (Fin (2 * k))) (s : Fin (2 * k)) (hs : s ∉ S)
    (assign : Fin (2 * k) → Fin n × Fin n) (a b : Fin n) :
    (∑ y : Fin n, slotVal C (insert s S) (Function.update assign s (a, y))) = slotVal C S assign ∧
    (∑ x : Fin n, slotVal C (insert s S) (Function.update assign s (x, b))) = slotVal C S assign := by
  let s0 : Fin (2 * k) := ⟨0, by omega⟩
  let π := Equiv.swap s s0
  -- Reduce to `s = s0` via `slotVal_perm hC_perm π`.
  have hred_S : slotVal C S assign = slotVal C (S.image π) (assign ∘ π.symm) :=
    (slotVal_perm hC_perm π S assign).symm
  have hs0_not : s0 ∉ S.image π := by
    intro hmem; obtain ⟨t, ht, ht0⟩ := Finset.mem_image.mp hmem
    have : t = s := by
      have h' := congrArg π.symm ht0
      simp only [Equiv.symm_apply_apply] at h'
      simpa [π, Equiv.swap_apply_right] using h'
    exact hs (this ▸ ht)
  have himg_ins : (insert s S).image π = insert s0 (S.image π) := by
    rw [Finset.image_insert]; simp [π]
  have hred_row : ∀ y : Fin n,
      slotVal C (insert s S) (Function.update assign s (a, y)) =
      slotVal C (insert s0 (S.image π)) (Function.update (assign ∘ π.symm) s0 (a, y)) := fun y => by
    rw [← slotVal_perm hC_perm π (insert s S) (Function.update assign s (a, y)), himg_ins]
    refine slotVal_congr _ _ _ fun t _ => ?_
    dsimp only [Function.comp, Function.update]
    by_cases ht : t = s0
    · subst ht
      have hπs0 : π.symm s0 = s := by
        apply π.injective; rw [Equiv.apply_symm_apply]; exact (Equiv.swap_apply_left s s0).symm
      simp [hπs0]
    · have ht' : π.symm t ≠ s := fun h => ht (by simpa [π] using congrArg π h)
      simp [ht, ht']
  have hred_col : ∀ x : Fin n,
      slotVal C (insert s S) (Function.update assign s (x, b)) =
      slotVal C (insert s0 (S.image π)) (Function.update (assign ∘ π.symm) s0 (x, b)) := fun x => by
    rw [← slotVal_perm hC_perm π (insert s S) (Function.update assign s (x, b)), himg_ins]
    refine slotVal_congr _ _ _ fun t _ => ?_
    dsimp only [Function.comp, Function.update]
    by_cases ht : t = s0
    · subst ht
      have hπs0 : π.symm s0 = s := by
        apply π.injective; rw [Equiv.apply_symm_apply]; exact (Equiv.swap_apply_left s s0).symm
      simp [hπs0]
    · have ht' : π.symm t ≠ s := fun h => ht (by simpa [π] using congrArg π h)
      simp [ht, ht']
  simp_rw [hred_row, hred_col, hred_S]
  let S' := S.image π
  let ass' := assign ∘ π.symm
  have hs0_not' : s0 ∉ S' := hs0_not
  have hcard_lt : S'.card < 2 * k := by
    have hss : S' ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ S', fun h => hs0_not' (by rw [h]; exact Finset.mem_univ s0)⟩
    have h1 := Finset.card_lt_card hss
    simpa only [Finset.card_univ, Fintype.card_fin] using h1
  have hpow : (1 / (n : ℝ) ^ (2 * k - (insert s0 S').card)) * (1 / (n : ℝ)) =
      1 / (n : ℝ) ^ (2 * k - S'.card) := by
    rw [Finset.card_insert_of_notMem hs0_not']
    have hexp : 2 * k - S'.card = (2 * k - (S'.card + 1)) + 1 := by omega
    rw [hexp, pow_succ]; field_simp [hn_ne]
  -- Split sums over `(g, h)` into `(g_{-s0}, h_{-s0})` and `(g s0, h s0)`.
  let eqv0 : (Fin (2 * k) → Fin n) ≃ (Fin n × ({ t : Fin (2 * k) // t ≠ s0 } → Fin n)) :=
    { toFun f := (f s0, fun t => f t.1)
      invFun p t := if h : t = s0 then p.1 else p.2 ⟨t, h⟩
      left_inv f := funext fun t => by by_cases h : t = s0 <;> simp [h]
      right_inv p := Prod.ext (by simp) (funext fun ⟨t, ht⟩ => by simp [ht]) }
  have hupd_eqv0 : ∀ (p : { t : Fin (2 * k) // t ≠ s0 } → Fin n) (x z : Fin n),
      Function.update (eqv0.symm (x, p)) s0 z = eqv0.symm (z, p) := fun p x z => by
    funext t; dsimp only [Function.update, eqv0, Equiv.coe_fn_symm_mk]
    by_cases ht : t = s0 <;> simp [ht]
  have hR_all : (∑ g : Fin (2 * k) → Fin n, ∑ h : Fin (2 * k) → Fin n,
      if ∀ t ∈ S', g t = (ass' t).1 ∧ h t = (ass' t).2 then
        C (splitL g, splitL h) (splitR g, splitR h)
      else 0) =
      ∑ g' : { t : Fin (2 * k) // t ≠ s0 } → Fin n,
      ∑ h' : { t : Fin (2 * k) // t ≠ s0 } → Fin n,
        if ∀ t ∈ S', (eqv0.symm (a, g')) t = (ass' t).1 ∧ (eqv0.symm (a, h')) t = (ass' t).2 then
          ∑ x : Fin n, ∑ y : Fin n,
            C (splitL (eqv0.symm (x, g')), splitL (eqv0.symm (y, h')))
              (splitR (eqv0.symm (x, g')), splitR (eqv0.symm (y, h')))
        else 0 := by
    rw [Fintype.sum_equiv eqv0 _ (fun p => ∑ h : Fin (2 * k) → Fin n,
        if ∀ t ∈ S', (eqv0.symm p) t = (ass' t).1 ∧ h t = (ass' t).2 then
          C (splitL (eqv0.symm p), splitL h) (splitR (eqv0.symm p), splitR h)
        else 0) (fun g => by rw [eqv0.symm_apply_apply])]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun g' _ => ?_
    have hinner : ∀ x : Fin n, (∑ h : Fin (2 * k) → Fin n,
        if ∀ t ∈ S', (eqv0.symm (x, g')) t = (ass' t).1 ∧ h t = (ass' t).2 then
          C (splitL (eqv0.symm (x, g')), splitL h) (splitR (eqv0.symm (x, g')), splitR h)
        else 0) =
        ∑ y : Fin n, ∑ h' : { t : Fin (2 * k) // t ≠ s0 } → Fin n,
          if ∀ t ∈ S', (eqv0.symm (x, g')) t = (ass' t).1 ∧ (eqv0.symm (y, h')) t = (ass' t).2 then
            C (splitL (eqv0.symm (x, g')), splitL (eqv0.symm (y, h')))
              (splitR (eqv0.symm (x, g')), splitR (eqv0.symm (y, h')))
          else 0 := fun x => by
      rw [Fintype.sum_equiv eqv0 _ (fun q =>
          if ∀ t ∈ S', (eqv0.symm (x, g')) t = (ass' t).1 ∧ (eqv0.symm q) t = (ass' t).2 then
            C (splitL (eqv0.symm (x, g')), splitL (eqv0.symm q))
              (splitR (eqv0.symm (x, g')), splitR (eqv0.symm q))
          else 0) (fun h => by rw [eqv0.symm_apply_apply]), Fintype.sum_prod_type]
    simp_rw [hinner]
    have hsw : (∑ x : Fin n, ∑ y : Fin n, ∑ h' : { t : Fin (2 * k) // t ≠ s0 } → Fin n,
        if ∀ t ∈ S', (eqv0.symm (x, g')) t = (ass' t).1 ∧ (eqv0.symm (y, h')) t = (ass' t).2 then
          C (splitL (eqv0.symm (x, g')), splitL (eqv0.symm (y, h')))
            (splitR (eqv0.symm (x, g')), splitR (eqv0.symm (y, h')))
        else 0) =
        ∑ h' : { t : Fin (2 * k) // t ≠ s0 } → Fin n, ∑ x : Fin n, ∑ y : Fin n,
          if ∀ t ∈ S', (eqv0.symm (x, g')) t = (ass' t).1 ∧ (eqv0.symm (y, h')) t = (ass' t).2 then
            C (splitL (eqv0.symm (x, g')), splitL (eqv0.symm (y, h')))
              (splitR (eqv0.symm (x, g')), splitR (eqv0.symm (y, h')))
          else 0 := by
      have h1 : ∀ x : Fin n, (∑ y : Fin n, ∑ h' : { t : Fin (2 * k) // t ≠ s0 } → Fin n,
          if ∀ t ∈ S', (eqv0.symm (x, g')) t = (ass' t).1 ∧ (eqv0.symm (y, h')) t = (ass' t).2 then
            C (splitL (eqv0.symm (x, g')), splitL (eqv0.symm (y, h')))
              (splitR (eqv0.symm (x, g')), splitR (eqv0.symm (y, h')))
          else 0) =
          ∑ h' : { t : Fin (2 * k) // t ≠ s0 } → Fin n, ∑ y : Fin n,
            if ∀ t ∈ S', (eqv0.symm (x, g')) t = (ass' t).1 ∧ (eqv0.symm (y, h')) t = (ass' t).2 then
              C (splitL (eqv0.symm (x, g')), splitL (eqv0.symm (y, h')))
                (splitR (eqv0.symm (x, g')), splitR (eqv0.symm (y, h')))
            else 0 := fun x => Finset.sum_comm
      simp_rw [h1]; exact Finset.sum_comm
    rw [hsw]
    refine Finset.sum_congr rfl fun h' _ => ?_
    have hind : ∀ x y : Fin n, (∀ t ∈ S', (eqv0.symm (x, g')) t = (ass' t).1 ∧
        (eqv0.symm (y, h')) t = (ass' t).2) ↔
        (∀ t ∈ S', (eqv0.symm (a, g')) t = (ass' t).1 ∧ (eqv0.symm (a, h')) t = (ass' t).2) := by
      intro x y; refine forall₂_congr fun t ht => ?_
      have hne : t ≠ s0 := fun he => hs0_not (he ▸ ht)
      simp [eqv0, hne]
    by_cases hok : ∀ t ∈ S', (eqv0.symm (a, g')) t = (ass' t).1 ∧ (eqv0.symm (a, h')) t = (ass' t).2
    · rw [ite_eq_left_iff.mpr fun h => absurd hok h]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      exact ite_eq_left_iff.mpr fun h => absurd ((hind x y).mpr hok) h
    · rw [ite_eq_right_iff.mpr fun h => absurd h hok]
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
      exact ite_eq_right_iff.mpr fun h => absurd ((hind x y).mp h) hok
  have hL_pair : ∀ x y : Fin n, (∑ g : Fin (2 * k) → Fin n, ∑ h : Fin (2 * k) → Fin n,
      if ∀ t ∈ insert s0 S', g t = (Function.update ass' s0 (x, y) t).1 ∧
          h t = (Function.update ass' s0 (x, y) t).2 then
        C (splitL g, splitL h) (splitR g, splitR h)
      else 0) =
      ∑ g' : { t : Fin (2 * k) // t ≠ s0 } → Fin n,
      ∑ h' : { t : Fin (2 * k) // t ≠ s0 } → Fin n,
        if ∀ t ∈ S', (eqv0.symm (a, g')) t = (ass' t).1 ∧ (eqv0.symm (a, h')) t = (ass' t).2 then
          C (splitL (eqv0.symm (x, g')), splitL (eqv0.symm (y, h')))
            (splitR (eqv0.symm (x, g')), splitR (eqv0.symm (y, h')))
        else 0 := fun x y => by
    rw [Fintype.sum_equiv eqv0 _ (fun p => ∑ h : Fin (2 * k) → Fin n,
        if ∀ t ∈ insert s0 S', (eqv0.symm p) t = (Function.update ass' s0 (x, y) t).1 ∧
            h t = (Function.update ass' s0 (x, y) t).2 then
          C (splitL (eqv0.symm p), splitL h) (splitR (eqv0.symm p), splitR h)
        else 0) (fun g => by rw [eqv0.symm_apply_apply]), Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x]
    · refine Finset.sum_congr rfl fun g' _ => ?_
      rw [Fintype.sum_equiv eqv0 _ (fun q =>
          if ∀ t ∈ insert s0 S', (eqv0.symm (x, g')) t = (Function.update ass' s0 (x, y) t).1 ∧
              (eqv0.symm q) t = (Function.update ass' s0 (x, y) t).2 then
            C (splitL (eqv0.symm (x, g')), splitL (eqv0.symm q))
              (splitR (eqv0.symm (x, g')), splitR (eqv0.symm q))
          else 0) (fun h => by rw [eqv0.symm_apply_apply]), Fintype.sum_prod_type]
      rw [Finset.sum_eq_single y]
      · refine Finset.sum_congr rfl fun h' _ => if_congr ?_ rfl rfl
        constructor
        · intro hall t ht
          have hne : t ≠ s0 := fun he => hs0_not (he ▸ ht)
          simpa [eqv0, hne] using hall t (Finset.mem_insert_of_mem ht)
        · intro hall t ht
          rcases Finset.mem_insert.mp ht with rfl | ht'
          · simp [eqv0]
          · have hne : t ≠ s0 := fun he => hs0_not (he ▸ ht')
            simpa [eqv0, hne] using hall t ht'
      · intro y' _ hne
        refine Finset.sum_eq_zero fun h' _ => ite_eq_right_iff.mpr fun hall => ?_
        have h0 := (hall s0 (Finset.mem_insert_self _ _)).2
        simp [eqv0] at h0; exact absurd h0 hne
      · intro ha; exact absurd (Finset.mem_univ _) ha
    · intro x' _ hne
      refine Finset.sum_eq_zero fun g' _ => Finset.sum_eq_zero fun h _ =>
        ite_eq_right_iff.mpr fun hall => ?_
      have h0 := (hall s0 (Finset.mem_insert_self _ _)).1
      simp [eqv0] at h0; exact absurd h0 hne
    · intro ha; exact absurd (Finset.mem_univ _) ha
  constructor
  · dsimp only [slotVal]
    rw [← Finset.mul_sum]
    rw [Finset.sum_congr rfl fun y _ => hL_pair a y]
    rw [hR_all, ← hpow, mul_assoc]
    congr 1
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g' _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h' _ => ?_
    by_cases hok : ∀ t ∈ S', (eqv0.symm (a, g')) t = (ass' t).1 ∧ (eqv0.symm (a, h')) t = (ass' t).2
    · rw [ite_eq_left_iff.mpr fun h => absurd hok h]
      have h1 : ∀ y : Fin n, (if ∀ t ∈ S', (eqv0.symm (a, g')) t = (ass' t).1 ∧
          (eqv0.symm (a, h')) t = (ass' t).2 then
            C (splitL (eqv0.symm (a, g')), splitL (eqv0.symm (y, h')))
              (splitR (eqv0.symm (a, g')), splitR (eqv0.symm (y, h'))) else 0) =
          C (splitL (eqv0.symm (a, g')), splitL (eqv0.symm (y, h')))
            (splitR (eqv0.symm (a, g')), splitR (eqv0.symm (y, h'))) := fun y =>
        ite_eq_left_iff.mpr fun h => absurd hok h
      simp_rw [h1]
      have hf := (hC_forget0 (eqv0.symm (a, g')) (eqv0.symm (a, h')) a b).1
      have hL_eq : (∑ y : Fin n, C (splitL (eqv0.symm (a, g')), splitL (eqv0.symm (y, h')))
          (splitR (eqv0.symm (a, g')), splitR (eqv0.symm (y, h')))) =
          ∑ y : Fin n, C (splitL (Function.update (eqv0.symm (a, g')) s0 a),
            splitL (Function.update (eqv0.symm (a, h')) s0 y))
            (splitR (Function.update (eqv0.symm (a, g')) s0 a),
            splitR (Function.update (eqv0.symm (a, h')) s0 y)) :=
        Finset.sum_congr rfl fun y _ => by rw [hupd_eqv0 g' a a, hupd_eqv0 h' a y]
      have hR_eq : (∑ x : Fin n, ∑ y : Fin n,
          C (splitL (Function.update (eqv0.symm (a, g')) s0 x),
            splitL (Function.update (eqv0.symm (a, h')) s0 y))
            (splitR (Function.update (eqv0.symm (a, g')) s0 x),
            splitR (Function.update (eqv0.symm (a, h')) s0 y))) =
          ∑ x : Fin n, ∑ y : Fin n,
            C (splitL (eqv0.symm (x, g')), splitL (eqv0.symm (y, h')))
              (splitR (eqv0.symm (x, g')), splitR (eqv0.symm (y, h'))) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
          rw [hupd_eqv0 g' a x, hupd_eqv0 h' a y]
      rw [hL_eq, hf, hR_eq]
    · rw [ite_eq_right_iff.mpr fun h => absurd h hok, mul_zero]
      exact Finset.sum_eq_zero fun y _ => ite_eq_right_iff.mpr fun h => absurd h hok
  · dsimp only [slotVal]
    rw [← Finset.mul_sum]
    rw [Finset.sum_congr rfl fun x _ => hL_pair x b]
    rw [hR_all, ← hpow, mul_assoc]
    congr 1
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g' _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h' _ => ?_
    by_cases hok : ∀ t ∈ S', (eqv0.symm (a, g')) t = (ass' t).1 ∧ (eqv0.symm (a, h')) t = (ass' t).2
    · rw [ite_eq_left_iff.mpr fun h => absurd hok h]
      have h1 : ∀ x : Fin n, (if ∀ t ∈ S', (eqv0.symm (a, g')) t = (ass' t).1 ∧
          (eqv0.symm (a, h')) t = (ass' t).2 then
            C (splitL (eqv0.symm (x, g')), splitL (eqv0.symm (b, h')))
              (splitR (eqv0.symm (x, g')), splitR (eqv0.symm (b, h'))) else 0) =
          C (splitL (eqv0.symm (x, g')), splitL (eqv0.symm (b, h')))
            (splitR (eqv0.symm (x, g')), splitR (eqv0.symm (b, h'))) := fun x =>
        ite_eq_left_iff.mpr fun h => absurd hok h
      simp_rw [h1]
      have hf := (hC_forget0 (eqv0.symm (a, g')) (eqv0.symm (a, h')) a b).2
      have hL_eq : (∑ x : Fin n, C (splitL (eqv0.symm (x, g')), splitL (eqv0.symm (b, h')))
          (splitR (eqv0.symm (x, g')), splitR (eqv0.symm (b, h')))) =
          ∑ x : Fin n, C (splitL (Function.update (eqv0.symm (a, g')) s0 x),
            splitL (Function.update (eqv0.symm (a, h')) s0 b))
            (splitR (Function.update (eqv0.symm (a, g')) s0 x),
            splitR (Function.update (eqv0.symm (a, h')) s0 b)) :=
        Finset.sum_congr rfl fun x _ => by rw [hupd_eqv0 g' a x, hupd_eqv0 h' a b]
      have hR_eq : (∑ x : Fin n, ∑ y : Fin n,
          C (splitL (Function.update (eqv0.symm (a, g')) s0 x),
            splitL (Function.update (eqv0.symm (a, h')) s0 y))
            (splitR (Function.update (eqv0.symm (a, g')) s0 x),
            splitR (Function.update (eqv0.symm (a, h')) s0 y))) =
          ∑ x : Fin n, ∑ y : Fin n,
            C (splitL (eqv0.symm (x, g')), splitL (eqv0.symm (y, h')))
              (splitR (eqv0.symm (x, g')), splitR (eqv0.symm (y, h'))) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
          rw [hupd_eqv0 g' a x, hupd_eqv0 h' a y]
      rw [hL_eq, hf, hR_eq]
    · rw [ite_eq_right_iff.mpr fun h => absurd h hok, mul_zero]
      exact Finset.sum_eq_zero fun x _ => ite_eq_right_iff.mpr fun h => absurd h hok

/-- Duplicate slot elimination for `slotVal`. -/
private theorem slotVal_dedup {n k : Nat} (hk : 1 ≤ k) (hn_ne : (n : ℝ) ≠ 0)
    {G H : SimpleGraphSpec n}
    {C : Matrix ((Fin k → Fin n) × (Fin k → Fin n)) ((Fin k → Fin n) × (Fin k → Fin n)) ℝ}
    (hC_perm : ∀ (π : Equiv.Perm (Fin (2 * k))) (g h : Fin (2 * k) → Fin n),
      C (splitL (g ∘ π), splitL (h ∘ π)) (splitR (g ∘ π), splitR (h ∘ π)) =
      C (splitL g, splitL h) (splitR g, splitR h))
    (hC_forget0 : ∀ (g h : Fin (2 * k) → Fin n) (a b : Fin n),
      let s0 : Fin (2 * k) := ⟨0, by omega⟩
      (∑ y : Fin n, C (splitL (Function.update g s0 a), splitL (Function.update h s0 y))
                      (splitR (Function.update g s0 a), splitR (Function.update h s0 y))) =
      (1 / (n : ℝ)) * ∑ x : Fin n, ∑ y : Fin n,
        C (splitL (Function.update g s0 x), splitL (Function.update h s0 y))
          (splitR (Function.update g s0 x), splitR (Function.update h s0 y)) ∧
      (∑ x : Fin n, C (splitL (Function.update g s0 x), splitL (Function.update h s0 b))
                      (splitR (Function.update g s0 x), splitR (Function.update h s0 b))) =
      (1 / (n : ℝ)) * ∑ x : Fin n, ∑ y : Fin n,
        C (splitL (Function.update g s0 x), splitL (Function.update h s0 y))
          (splitR (Function.update g s0 x), splitR (Function.update h s0 y)))
    (hslot_piso : ∀ (S : Finset (Fin (2 * k))) (assign : Fin (2 * k) → Fin n × Fin n),
      ¬ IsFinsetPartialIso G H (S.image assign) → slotVal C S assign = 0)
    (S : Finset (Fin (2 * k))) (s : Fin (2 * k)) (hs : s ∉ S)
    (assign : Fin (2 * k) → Fin n × Fin n) (hmem : assign s ∈ S.image assign) :
    slotVal C (insert s S) assign = slotVal C S assign := by
  obtain ⟨t, ht, hts⟩ := Finset.mem_image.mp hmem
  have hmarg := (slotVal_marg hk hn_ne hC_perm hC_forget0 S s hs assign (assign s).1 (assign s).2).1
  rw [← hmarg]
  symm
  rw [Finset.sum_eq_single (assign s).2]
  · exact slotVal_congr _ _ _ fun u _ => by
      dsimp only [Function.update]; by_cases hus : u = s
      · subst hus; simp
      · simp [hus]
  · intro y _ hne
    apply hslot_piso
    intro hpiso
    have h1 : assign t ∈ (insert s S).image (Function.update assign s ((assign s).1, y)) := by
      refine Finset.mem_image.mpr ⟨t, Finset.mem_insert_of_mem ht, ?_⟩
      have hts_ne : t ≠ s := fun h => hs (h ▸ ht)
      simp [hts_ne]
    have h2 : ((assign s).1, y) ∈ (insert s S).image (Function.update assign s ((assign s).1, y)) :=
      Finset.mem_image.mpr ⟨s, Finset.mem_insert_self s S, by simp⟩
    have hfst : (assign t).1 = ((assign s).1, y).1 := (congrArg Prod.fst hts).trans rfl
    have heq : (assign t).2 = y := (hpiso _ h1 _ h2).1.mp hfst
    exact hne (heq.symm.trans (congrArg Prod.snd hts))
  · intro ha; exact absurd (Finset.mem_univ _) ha

/-- Image invariance: `slotVal C S assign` depends only on the finite set `S.image assign`. -/
private theorem slotVal_eq_of_image_eq {n k : Nat} (hk : 1 ≤ k) (hn_ne : (n : ℝ) ≠ 0)
    {G H : SimpleGraphSpec n}
    {C : Matrix ((Fin k → Fin n) × (Fin k → Fin n)) ((Fin k → Fin n) × (Fin k → Fin n)) ℝ}
    (hC_perm : ∀ (π : Equiv.Perm (Fin (2 * k))) (g h : Fin (2 * k) → Fin n),
      C (splitL (g ∘ π), splitL (h ∘ π)) (splitR (g ∘ π), splitR (h ∘ π)) =
      C (splitL g, splitL h) (splitR g, splitR h))
    (hC_forget0 : ∀ (g h : Fin (2 * k) → Fin n) (a b : Fin n),
      let s0 : Fin (2 * k) := ⟨0, by omega⟩
      (∑ y : Fin n, C (splitL (Function.update g s0 a), splitL (Function.update h s0 y))
                      (splitR (Function.update g s0 a), splitR (Function.update h s0 y))) =
      (1 / (n : ℝ)) * ∑ x : Fin n, ∑ y : Fin n,
        C (splitL (Function.update g s0 x), splitL (Function.update h s0 y))
          (splitR (Function.update g s0 x), splitR (Function.update h s0 y)) ∧
      (∑ x : Fin n, C (splitL (Function.update g s0 x), splitL (Function.update h s0 b))
                      (splitR (Function.update g s0 x), splitR (Function.update h s0 b))) =
      (1 / (n : ℝ)) * ∑ x : Fin n, ∑ y : Fin n,
        C (splitL (Function.update g s0 x), splitL (Function.update h s0 y))
          (splitR (Function.update g s0 x), splitR (Function.update h s0 y)))
    (hslot_piso : ∀ (S : Finset (Fin (2 * k))) (assign : Fin (2 * k) → Fin n × Fin n),
      ¬ IsFinsetPartialIso G H (S.image assign) → slotVal C S assign = 0)
    (S₁ S₂ : Finset (Fin (2 * k))) (a₁ a₂ : Fin (2 * k) → Fin n × Fin n)
    (himg : S₁.image a₁ = S₂.image a₂) :
    slotVal C S₁ a₁ = slotVal C S₂ a₂ := by
  -- First reduce any `(S, a)` to an injective subset `S' ⊆ S` with `S'.image a = S.image a`.
  have hred_inj : ∀ (S : Finset (Fin (2 * k))) (a : Fin (2 * k) → Fin n × Fin n),
      ∃ S' : Finset (Fin (2 * k)), S' ⊆ S ∧ S'.image a = S.image a ∧
        Set.InjOn a S' ∧ slotVal C S' a = slotVal C S a := by
    intro S a
    induction S using Finset.induction_on with
    | empty => exact ⟨∅, Finset.Subset.refl _, rfl, by simp [Set.InjOn], rfl⟩
    | @insert s S' hs ih =>
        obtain ⟨T, hTS, hTimg, hTinj, hTval⟩ := ih
        by_cases hmem : a s ∈ S'.image a
        · refine ⟨T, hTS.trans (Finset.subset_insert s S'), ?_, hTinj, ?_⟩
          · rw [Finset.image_insert, Finset.insert_eq_of_mem hmem, hTimg]
          · rw [slotVal_dedup hk hn_ne hC_perm hC_forget0 hslot_piso S' s hs a hmem]; exact hTval
        · have hsT : s ∉ T := fun h => hs (hTS h)
          have hmemT : a s ∉ T.image a := by rwa [hTimg]
          refine ⟨insert s T, Finset.insert_subset_insert s hTS,
            by rw [Finset.image_insert, Finset.image_insert, hTimg], ?_, ?_⟩
          · intro x hx y hy hxy
            rcases Finset.mem_insert.mp hx with rfl | hx' <;>
              rcases Finset.mem_insert.mp hy with rfl | hy'
            · rfl
            · exact absurd (hxy ▸ Finset.mem_image_of_mem a hy') hmemT
            · exact absurd (hxy.symm ▸ Finset.mem_image_of_mem a hx') hmemT
            · exact hTinj hx' hy' hxy
          · -- Direct induction on `D := S' \ T`: insert elements of `D` one by one
            -- using `slotVal_dedup`.
            have hadd_dup : ∀ (D : Finset (Fin (2 * k))),
                Disjoint D (insert s T) → (∀ d ∈ D, a d ∈ T.image a) →
                slotVal C (insert s T ∪ D) a = slotVal C (insert s T) a := by
              intro D
              induction D using Finset.induction_on with
              | empty => intro _ _; rw [Finset.union_empty]
              | @insert d D' hd ihD =>
                  intro hdisj hall
                  have hd_not : d ∉ insert s T ∪ D' := by
                    intro hmem'
                    rcases Finset.mem_union.mp hmem' with h1 | h2
                    · exact (Finset.disjoint_left.mp hdisj) (Finset.mem_insert_self d D') h1
                    · exact hd h2
                  have hunion : insert s T ∪ insert d D' = insert d (insert s T ∪ D') := by
                    ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
                  rw [hunion, slotVal_dedup hk hn_ne hC_perm hC_forget0 hslot_piso (insert s T ∪ D') d hd_not a (by
                    have hdt := hall d (Finset.mem_insert_self d D')
                    obtain ⟨t, ht, hta⟩ := Finset.mem_image.mp hdt
                    exact Finset.mem_image.mpr ⟨t, Finset.mem_union_left _ (Finset.mem_insert_of_mem ht), hta⟩)]
                  exact ihD (Finset.disjoint_of_subset_left (Finset.subset_insert d D') hdisj)
                    fun x hx => hall x (Finset.mem_insert_of_mem hx)
            have hdisj : Disjoint (S' \ T) (insert s T) := by
              rw [Finset.disjoint_left]
              intro x hx1 hx2
              obtain ⟨hxS, hxT⟩ := Finset.mem_sdiff.mp hx1
              rcases Finset.mem_insert.mp hx2 with rfl | hxT'
              · exact hs hxS
              · exact hxT hxT'
            have hunion : insert s T ∪ (S' \ T) = insert s S' := by
              ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff]
              constructor
              · rintro ((rfl | hxT) | ⟨hxS, _⟩)
                · exact Or.inl rfl
                · exact Or.inr (hTS hxT)
                · exact Or.inr hxS
              · rintro (rfl | hxS)
                · exact Or.inl (Or.inl rfl)
                · by_cases hxT : x ∈ T
                  · exact Or.inl (Or.inr hxT)
                  · exact Or.inr ⟨hxS, hxT⟩
            rw [← hunion, hadd_dup (S' \ T) hdisj fun d hd => by
              rw [hTimg]; exact Finset.mem_image_of_mem a (Finset.mem_sdiff.mp hd).1]
  obtain ⟨T₁, _, hT1img, hT1inj, hT1val⟩ := hred_inj S₁ a₁
  obtain ⟨T₂, _, hT2img, hT2inj, hT2val⟩ := hred_inj S₂ a₂
  rw [← hT1val, ← hT2val]
  have hTimg : T₁.image a₁ = T₂.image a₂ := hT1img.trans (himg.trans hT2img.symm)
  -- Construct a permutation `π : Equiv.Perm (Fin (2 * k))` mapping `T₁` onto `T₂` respecting `a₁, a₂`.
  have hcard_eq : T₁.card = T₂.card := by
    rw [← Finset.card_image_of_injOn hT1inj, hTimg, Finset.card_image_of_injOn hT2inj]
  have hcomp_card : (Finset.univ \ T₁).card = (Finset.univ \ T₂).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_sdiff, Finset.inter_univ, hcard_eq]
  have hmatch : ∀ t ∈ T₁, ∃ u ∈ T₂, a₂ u = a₁ t := fun t ht => by
    have hm : a₁ t ∈ T₂.image a₂ := hTimg ▸ Finset.mem_image_of_mem a₁ ht
    exact Finset.mem_image.mp hm
  let fT : { t : Fin (2 * k) // t ∈ T₁ } ≃ { u : Fin (2 * k) // u ∈ T₂ } :=
    Equiv.ofBijective (fun t => ⟨(hmatch t.1 t.2).choose, (hmatch t.1 t.2).choose_spec.1⟩) (by
      have hinj : Function.Injective
          (fun t : { t : Fin (2 * k) // t ∈ T₁ } =>
            (⟨(hmatch t.1 t.2).choose, (hmatch t.1 t.2).choose_spec.1⟩ : { u // u ∈ T₂ })) := by
        intro t₁ t₂ heq
        apply Subtype.ext
        have h1 := (hmatch t₁.1 t₁.2).choose_spec.2
        have h2 := (hmatch t₂.1 t₂.2).choose_spec.2
        have hch : (hmatch t₁.1 t₁.2).choose = (hmatch t₂.1 t₂.2).choose := congrArg Subtype.val heq
        exact hT1inj t₁.2 t₂.2 (h1.symm.trans ((congrArg a₂ hch).trans h2))
      refine ⟨hinj, ?_⟩
      intro ⟨u, hu⟩
      have hm : a₂ u ∈ T₁.image a₁ := hTimg.symm ▸ Finset.mem_image_of_mem a₂ hu
      obtain ⟨t, ht, hat⟩ := Finset.mem_image.mp hm
      refine ⟨⟨t, ht⟩, Subtype.ext ?_⟩
      exact hT2inj (hmatch t ht).choose_spec.1 hu ((hmatch t ht).choose_spec.2.trans hat))
  let fC : { t : Fin (2 * k) // t ∉ T₁ } ≃ { u : Fin (2 * k) // u ∉ T₂ } := by
    have hc1 : Fintype.card { t : Fin (2 * k) // t ∉ T₁ } = (Finset.univ \ T₁).card := by
      rw [Fintype.card_subtype]; congr 1; ext x; simp
    have hc2 : Fintype.card { u : Fin (2 * k) // u ∉ T₂ } = (Finset.univ \ T₂).card := by
      rw [Fintype.card_subtype]; congr 1; ext x; simp
    exact (Fintype.equivFinOfCardEq hc1).trans
      ((finCongr hcomp_card).trans (Fintype.equivFinOfCardEq hc2).symm)
  let π : Equiv.Perm (Fin (2 * k)) :=
    { toFun x := if hx : x ∈ T₁ then (fT ⟨x, hx⟩).1 else (fC ⟨x, hx⟩).1
      invFun y := if hy : y ∈ T₂ then (fT.symm ⟨y, hy⟩).1 else (fC.symm ⟨y, hy⟩).1
      left_inv x := by
        by_cases hx : x ∈ T₁
        · simp only [hx, ↓reduceDIte, (fT ⟨x, hx⟩).2]; exact congrArg Subtype.val (fT.symm_apply_apply _)
        · have hnot : (fC ⟨x, hx⟩).1 ∉ T₂ := (fC ⟨x, hx⟩).2
          simp only [hx, hnot, ↓reduceDIte]; exact congrArg Subtype.val (fC.symm_apply_apply _)
      right_inv y := by
        by_cases hy : y ∈ T₂
        · simp only [hy, ↓reduceDIte, (fT.symm ⟨y, hy⟩).2]; exact congrArg Subtype.val (fT.apply_symm_apply _)
        · have hnot : (fC.symm ⟨y, hy⟩).1 ∉ T₁ := (fC.symm ⟨y, hy⟩).2
          simp only [hy, hnot, ↓reduceDIte]; exact congrArg Subtype.val (fC.apply_symm_apply _) }
  have hT1_img : T₁.image π = T₂ := by
    ext y; simp only [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩; simp only [π, Equiv.coe_fn_mk, hx, ↓reduceDIte]; exact (fT ⟨x, hx⟩).2
    · intro hy
      refine ⟨(fT.symm ⟨y, hy⟩).1, (fT.symm ⟨y, hy⟩).2, ?_⟩
      simp only [π, Equiv.coe_fn_mk, (fT.symm ⟨y, hy⟩).2, ↓reduceDIte]
      exact congrArg Subtype.val (fT.apply_symm_apply _)
  rw [← slotVal_perm hC_perm π T₁ a₁, hT1_img]
  refine slotVal_congr T₂ (a₁ ∘ π.symm) a₂ fun y hy => ?_
  dsimp only [Function.comp, π, Equiv.coe_fn_symm_mk]
  simp only [hy, ↓reduceDIte]
  let t := fT.symm ⟨y, hy⟩
  have hft : (fT t).1 = y := congrArg Subtype.val (fT.apply_symm_apply ⟨y, hy⟩)
  have hspec := (hmatch t.1 t.2).choose_spec.2
  change a₂ (fT t).1 = a₁ t.1 at hspec
  rw [hft] at hspec; exact hspec.symm

/- Assemble a `LasserreLevelSolution G H k` from a PSD Choi kernel satisfying `S_{2k}` invariance,
single-wire forget marginalization, partial-isomorphism support, and total sum `n^(2k)`. -/
private noncomputable def lasserreOfChoiKernel {n k : Nat} (hk : 1 ≤ k) (hn_pos : 0 < n)
    (hn_ne : (n : ℝ) ≠ 0) {G H : SimpleGraphSpec n}
    (C : Matrix ((Fin k → Fin n) × (Fin k → Fin n)) ((Fin k → Fin n) × (Fin k → Fin n)) ℝ)
    (hC_psd : C.PosSemidef)
    (hC_perm : ∀ (π : Equiv.Perm (Fin (2 * k))) (g h : Fin (2 * k) → Fin n),
      C (splitL (g ∘ π), splitL (h ∘ π)) (splitR (g ∘ π), splitR (h ∘ π)) =
      C (splitL g, splitL h) (splitR g, splitR h))
    (hC_forget0 : ∀ (g h : Fin (2 * k) → Fin n) (a b : Fin n),
      let s0 : Fin (2 * k) := ⟨0, by omega⟩
      (∑ y : Fin n, C (splitL (Function.update g s0 a), splitL (Function.update h s0 y))
                      (splitR (Function.update g s0 a), splitR (Function.update h s0 y))) =
      (1 / (n : ℝ)) * ∑ x : Fin n, ∑ y : Fin n,
        C (splitL (Function.update g s0 x), splitL (Function.update h s0 y))
          (splitR (Function.update g s0 x), splitR (Function.update h s0 y)) ∧
      (∑ x : Fin n, C (splitL (Function.update g s0 x), splitL (Function.update h s0 b))
                      (splitR (Function.update g s0 x), splitR (Function.update h s0 b))) =
      (1 / (n : ℝ)) * ∑ x : Fin n, ∑ y : Fin n,
        C (splitL (Function.update g s0 x), splitL (Function.update h s0 y))
          (splitR (Function.update g s0 x), splitR (Function.update h s0 y)))
    (hslot_piso : ∀ (S : Finset (Fin (2 * k))) (assign : Fin (2 * k) → Fin n × Fin n),
      ¬ IsFinsetPartialIso G H (S.image assign) → slotVal C S assign = 0)
    (hC_sum_eq : (∑ g : Fin (2 * k) → Fin n, ∑ h : Fin (2 * k) → Fin n,
      C (splitL g, splitL h) (splitR g, splitR h)) = (n : ℝ) ^ (2 * k)) :
    LasserreLevelSolution G H k := by
  let α := Fin k → Fin n
  let vVec (I : LasserreIndex n k) : α × α → ℝ := fun p =>
    let l := I.1.toList
    if ∀ idx : Fin l.length,
        p.1 ⟨idx.val, by
          have h1 := idx.isLt; have h2 : l.length = I.1.card := Finset.length_toList I.1
          have h3 := I.2; omega⟩ = l[idx.val].1 ∧
        p.2 ⟨idx.val, by
          have h1 := idx.isLt; have h2 : l.length = I.1.card := Finset.length_toList I.1
          have h3 := I.2; omega⟩ = l[idx.val].2 then
      1 / (n : ℝ) ^ (k - I.1.card)
    else 0
  let Vmat : Matrix (LasserreIndex n k) (α × α) ℝ := Matrix.of fun I p => vVec I p
  let M : Matrix (LasserreIndex n k) (LasserreIndex n k) ℝ := Vmat * C * Vmatᵀ
  have hM_slot : ∀ I J : LasserreIndex n k,
      let lI := I.1.toList
      let lJ := J.1.toList
      let S : Finset (Fin (2 * k)) :=
        Finset.univ.filter fun s : Fin (2 * k) => s.val < I.1.card ∨ (k ≤ s.val ∧ s.val < k + J.1.card)
      let ass : Fin (2 * k) → Fin n × Fin n := fun s =>
        if h1 : s.val < lI.length then lI[s.val]'h1
        else if h2 : k ≤ s.val ∧ s.val - k < lJ.length then lJ[s.val - k]'h2.2
        else (⟨0, hn_pos⟩, ⟨0, hn_pos⟩)
      M I J = slotVal C S ass ∧ S.image ass = I.1 ∪ J.1 := by
    intro I J lI lJ S ass
    have hlI : lI.length = I.1.card := Finset.length_toList I.1
    have hlJ : lJ.length = J.1.card := Finset.length_toList J.1
    have hS_card : S.card = I.1.card + J.1.card := by
      let S1 := Finset.univ.filter fun s : Fin (2 * k) => s.val < I.1.card
      let S2 := Finset.univ.filter fun s : Fin (2 * k) => k ≤ s.val ∧ s.val < k + J.1.card
      have hU : S = S1 ∪ S2 := by ext s; simp [S, S1, S2]
      have hD : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]; intro s h1 h2
        simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        have := I.2; omega
      have hc1 : S1.card = I.1.card := by
        rw [← Fintype.card_fin I.1.card]
        refine Finset.card_bij (fun s hs => ⟨s.val, (Finset.mem_filter.mp hs).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun j _ => ⟨⟨j.val, by have := I.2; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
      have hc2 : S2.card = J.1.card := by
        rw [← Fintype.card_fin J.1.card]
        refine Finset.card_bij (fun s hs => ⟨s.val - k, by
            have := (Finset.mem_filter.mp hs).2; omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun s₁ hs₁ s₂ hs₂ h => Fin.ext (by
            have h1 := (Finset.mem_filter.mp hs₁).2; have h2 := (Finset.mem_filter.mp hs₂).2
            have hv := congrArg Fin.val h; dsimp only at hv; omega))
          (fun j _ => ⟨⟨k + j.val, by have := j.isLt; have := J.2; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by have := j.isLt; dsimp only; omega⟩,
            Fin.ext (by dsimp only; omega)⟩)
      rw [hU, Finset.card_union_of_disjoint hD, hc1, hc2]
    constructor
    · -- Express `M I J = (Vmat * C * Vmatᵀ) I J` as `slotVal C S ass`.
      have hM_exp : M I J = ∑ p : α × α, ∑ q : α × α, vVec I p * C p q * vVec J q := by
        simp only [M, Vmat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
          Finset.sum_mul]
        rw [Finset.sum_comm]
      rw [hM_exp]
      dsimp only [slotVal]
      have hpow : (1 / (n : ℝ) ^ (k - I.1.card)) * (1 / (n : ℝ) ^ (k - J.1.card)) =
          1 / (n : ℝ) ^ (2 * k - S.card) := by
        rw [hS_card, one_div_mul_one_div, ← pow_add]
        have hexp : (k - I.1.card) + (k - J.1.card) = 2 * k - (I.1.card + J.1.card) := by
          have := I.2; have := J.2; omega
        rw [hexp]
      let eqv2k : (Fin (2 * k) → Fin n) ≃ α × α :=
        { toFun x := (splitL x, splitR x), invFun p := joinKV p.1 p.2,
          left_inv := joinKV_split,
          right_inv p := Prod.ext (splitL_joinKV p.1 p.2) (splitR_joinKV p.1 p.2) }
      have heqv_outer : (∑ g : Fin (2 * k) → Fin n, ∑ h : Fin (2 * k) → Fin n,
          if ∀ s ∈ S, g s = (ass s).1 ∧ h s = (ass s).2 then
            C (splitL g, splitL h) (splitR g, splitR h) else 0) =
          ∑ p : α × α, ∑ q : α × α,
            if ∀ s ∈ S, (eqv2k.symm p) s = (ass s).1 ∧ (eqv2k.symm q) s = (ass s).2 then
              C (splitL (eqv2k.symm p), splitL (eqv2k.symm q))
                (splitR (eqv2k.symm p), splitR (eqv2k.symm q)) else 0 := by
        refine Fintype.sum_equiv eqv2k _ _ fun g => ?_
        refine Fintype.sum_equiv eqv2k _ _ fun h => ?_
        rw [eqv2k.symm_apply_apply, eqv2k.symm_apply_apply]
      have hreord : (∑ p : α × α, ∑ q : α × α, vVec I p * C p q * vVec J q) =
          ∑ g₁ : α, ∑ g₂ : α, ∑ h₁ : α, ∑ h₂ : α, vVec I (g₁, h₁) * C (g₁, h₁) (g₂, h₂) * vVec J (g₂, h₂) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun g₁ _ => ?_
        simp_rw [Fintype.sum_prod_type]
        rw [Finset.sum_comm]
      rw [hreord, heqv_outer]
      have hR_exp : (∑ p : α × α, ∑ q : α × α,
          if ∀ s ∈ S, (eqv2k.symm p) s = (ass s).1 ∧ (eqv2k.symm q) s = (ass s).2 then
            C (splitL (eqv2k.symm p), splitL (eqv2k.symm q))
              (splitR (eqv2k.symm p), splitR (eqv2k.symm q)) else 0) =
          ∑ g₁ : α, ∑ g₂ : α, ∑ h₁ : α, ∑ h₂ : α,
            if ∀ s ∈ S, (eqv2k.symm (g₁, g₂)) s = (ass s).1 ∧
                (eqv2k.symm (h₁, h₂)) s = (ass s).2 then
              C (splitL (eqv2k.symm (g₁, g₂)), splitL (eqv2k.symm (h₁, h₂)))
                (splitR (eqv2k.symm (g₁, g₂)), splitR (eqv2k.symm (h₁, h₂))) else 0 := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun g₁ _ => Finset.sum_congr rfl fun g₂ _ => ?_
        exact Fintype.sum_prod_type _
      rw [hR_exp]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g₂ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h₂ _ => ?_
      dsimp only [eqv2k, Equiv.coe_fn_symm_mk]
      rw [splitL_joinKV, splitR_joinKV, splitL_joinKV, splitR_joinKV]
      dsimp only [vVec]
      have hlI' : I.1.toList.length = I.1.card := Finset.length_toList I.1
      have hlJ' : J.1.toList.length = J.1.card := Finset.length_toList J.1
      have hcond : (∀ s ∈ S, joinKV g₁ g₂ s = (ass s).1 ∧ joinKV h₁ h₂ s = (ass s).2) ↔
          ((∀ idx : Fin I.1.toList.length,
              g₁ ⟨idx.val, by have := idx.isLt; have := I.2; omega⟩ = I.1.toList[idx.val].1 ∧
              h₁ ⟨idx.val, by have := idx.isLt; have := I.2; omega⟩ = I.1.toList[idx.val].2) ∧
           (∀ idx : Fin J.1.toList.length,
              g₂ ⟨idx.val, by have := idx.isLt; have := J.2; omega⟩ = J.1.toList[idx.val].1 ∧
              h₂ ⟨idx.val, by have := idx.isLt; have := J.2; omega⟩ = J.1.toList[idx.val].2)) := by
        constructor
        · intro hall
          refine ⟨fun idx => ?_, fun idx => ?_⟩
          · have hltI : idx.val < I.1.card := by have := idx.isLt; omega
            have hs : (⟨idx.val, by have := I.2; omega⟩ : Fin (2 * k)) ∈ S :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hltI⟩
            have h := hall _ hs
            have hlt : idx.val < k := by have := I.2; omega
            simpa [joinKV, ass, lI, hlt, hltI] using h
          · have hltJ : idx.val < J.1.card := by have := idx.isLt; omega
            have hs : (⟨k + idx.val, by have := J.2; omega⟩ : Fin (2 * k)) ∈ S :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                Or.inr ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
            have h := hall _ hs
            have h1 : ¬ (k + idx.val < k) := by omega
            have h2 : ¬ (k + idx.val < lI.length) := by have := I.2; omega
            have h3 : k ≤ k + idx.val ∧ (k + idx.val) - k < lJ.length := ⟨by omega, by
              have := idx.isLt; change (k + idx.val) - k < J.1.toList.length; omega⟩
            simp only [joinKV, ass, h1, h2, h3, ↓reduceDIte] at h
            have heq : (k + idx.val) - k = idx.val := by omega
            simpa [heq, lJ] using h
        · rintro ⟨h1, h2⟩ s hs
          rcases (Finset.mem_filter.mp hs).2 with hs1 | ⟨hs2a, hs2b⟩
          · have hlt : s.val < k := by have := I.2; omega
            have hltI : s.val < lI.length := by omega
            simpa [joinKV, ass, lI, hlt, hs1] using h1 ⟨s.val, hltI⟩
          · have hnk : ¬ (s.val < k) := by omega
            have hnI : ¬ (s.val < lI.length) := by have := I.2; omega
            have hltJ : s.val - k < lJ.length := by omega
            have h2' := h2 ⟨s.val - k, hltJ⟩
            simp only [joinKV, ass, hnk, hnI, hs2a, hltJ, and_self, ↓reduceDIte]
            exact h2'
      by_cases hc : (∀ idx : Fin I.1.toList.length,
          g₁ ⟨idx.val, by have := idx.isLt; have := I.2; omega⟩ = I.1.toList[idx.val].1 ∧
          h₁ ⟨idx.val, by have := idx.isLt; have := I.2; omega⟩ = I.1.toList[idx.val].2) ∧
          (∀ idx : Fin J.1.toList.length,
          g₂ ⟨idx.val, by have := idx.isLt; have := J.2; omega⟩ = J.1.toList[idx.val].1 ∧
          h₂ ⟨idx.val, by have := idx.isLt; have := J.2; omega⟩ = J.1.toList[idx.val].2)
      · have hcs := hcond.mpr hc
        rw [ite_eq_left_iff.mpr (fun h => absurd hc.1 h),
          ite_eq_left_iff.mpr (fun h => absurd hc.2 h),
          ite_eq_left_iff.mpr (fun h => absurd hcs h)]
        rw [← hpow]; ring
      · have hcs : ¬ (∀ s ∈ S, joinKV g₁ g₂ s = (ass s).1 ∧ joinKV h₁ h₂ s = (ass s).2) :=
          fun h => hc (hcond.mp h)
        rw [ite_eq_right_iff.mpr (fun h => absurd h hcs), mul_zero]
        by_cases hc1 : ∀ idx : Fin I.1.toList.length,
            g₁ ⟨idx.val, by have := idx.isLt; have := I.2; omega⟩ = I.1.toList[idx.val].1 ∧
            h₁ ⟨idx.val, by have := idx.isLt; have := I.2; omega⟩ = I.1.toList[idx.val].2
        · have hc2 : ¬ ∀ idx : Fin J.1.toList.length,
              g₂ ⟨idx.val, by have := idx.isLt; have := J.2; omega⟩ = J.1.toList[idx.val].1 ∧
              h₂ ⟨idx.val, by have := idx.isLt; have := J.2; omega⟩ = J.1.toList[idx.val].2 :=
            fun h => hc ⟨hc1, h⟩
          rw [ite_eq_left_iff.mpr (fun h => absurd hc1 h),
            ite_eq_right_iff.mpr (fun h => absurd h hc2)]; ring
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hc1)]; ring
    · ext p
      simp only [Finset.mem_image, Finset.mem_union]
      constructor
      · rintro ⟨s, hs, rfl⟩
        rcases (Finset.mem_filter.mp hs).2 with hs1 | ⟨hs2a, hs2b⟩
        · have hltI : s.val < lI.length := by omega
          simp only [ass, hltI, ↓reduceDIte]
          exact Or.inl (Finset.mem_toList.mp (List.getElem_mem hltI))
        · have hnI : ¬ (s.val < lI.length) := by have := I.2; omega
          have hltJ : s.val - k < lJ.length := by omega
          simp only [ass, hnI, hs2a, hltJ, and_self, ↓reduceDIte]
          exact Or.inr (Finset.mem_toList.mp (List.getElem_mem hltJ))
      · rintro (hpI | hpJ)
        · obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem (Finset.mem_toList.mpr hpI)
          have hidx' : idx < lI.length := hidx
          have hidx_lt : idx < I.1.card := by omega
          refine ⟨⟨idx, by have := I.2; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hidx_lt⟩, ?_⟩
          dsimp only [ass]; simp only [hidx', ↓reduceDIte]; exact hget
        · obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem (Finset.mem_toList.mpr hpJ)
          have hidx' : idx < lJ.length := hidx
          have hidx_lt : idx < J.1.card := by omega
          refine ⟨⟨k + idx, by have := J.2; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨by dsimp only; omega, by dsimp only; omega⟩⟩, ?_⟩
          have hnI : ¬ (k + idx < lI.length) := by have := I.2; omega
          have hsub : k ≤ k + idx ∧ (k + idx) - k < lJ.length := ⟨by omega, by omega⟩
          dsimp only [ass]; simp only [hnI, hsub, ↓reduceDIte]
          simpa using hget
  exact {
    M := M
    psd := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      have hCherm : Cᵀ = C := by
        simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hC_psd.isHermitian
      refine ⟨?_, fun x => ?_⟩
      · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
        dsimp only [M]
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hCherm, Matrix.mul_assoc]
      · have hquad : x ⬝ᵥ (M *ᵥ x) = (Vmatᵀ *ᵥ x) ⬝ᵥ (C *ᵥ (Vmatᵀ *ᵥ x)) := by
          dsimp only [M]
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
            ← Matrix.mulVec_transpose]
        simpa [hquad] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hC_psd).2 (Vmatᵀ *ᵥ x)
    norm_empty := by
      have ⟨hslot, himg⟩ := hM_slot ⟨∅, Nat.zero_le k⟩ ⟨∅, Nat.zero_le k⟩
      rw [hslot]
      have hSempty : (Finset.univ.filter fun s : Fin (2 * k) =>
          s.val < (∅ : Finset (Fin n × Fin n)).card ∨
          (k ≤ s.val ∧ s.val < k + (∅ : Finset (Fin n × Fin n)).card)) = ∅ := by
        ext s; simp
      rw [hSempty]
      dsimp only [slotVal]
      simp only [Finset.card_empty, Nat.sub_zero, Finset.notMem_empty, IsEmpty.forall_iff,
        implies_true, ↓reduceIte]
      rw [hC_sum_eq, one_div, inv_mul_cancel₀ (pow_ne_zero _ hn_ne)]
    union_consistent := fun I₁ J₁ I₂ J₂ hunion => by
      obtain ⟨h1, himg1⟩ := hM_slot I₁ J₁
      obtain ⟨h2, himg2⟩ := hM_slot I₂ J₂
      rw [h1, h2]
      exact slotVal_eq_of_image_eq hk hn_ne hC_perm hC_forget0 hslot_piso _ _ _ _
        (himg1.trans (hunion.trans himg2.symm))
    partial_iso_support := fun I J hnot => by
      obtain ⟨h1, himg1⟩ := hM_slot I J
      rw [h1]
      exact hslot_piso _ _ (by rwa [himg1])
    row_marginal := fun I J hI g => by
      let S₀ : Finset (Fin (2 * k)) :=
        Finset.univ.filter fun t : Fin (2 * k) => t.val < I.1.card ∨ (k ≤ t.val ∧ t.val < k + J.1.card)
      let ass₀ : Fin (2 * k) → Fin n × Fin n := fun t =>
        if h1 : t.val < I.1.toList.length then I.1.toList[t.val]'h1
        else if h2 : k ≤ t.val ∧ t.val - k < J.1.toList.length then J.1.toList[t.val - k]'h2.2
        else (⟨0, hn_pos⟩, ⟨0, hn_pos⟩)
      obtain ⟨h0, himg0⟩ := hM_slot I J
      let s : Fin (2 * k) := ⟨I.1.card, by omega⟩
      have hs_not : s ∉ S₀ := by
        simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, s]; omega
      rw [h0, ← (slotVal_marg hk hn_ne hC_perm hC_forget0 S₀ s hs_not ass₀ g g).1]
      refine Finset.sum_congr rfl fun h _ => ?_
      obtain ⟨h1, himg1⟩ := hM_slot ⟨insert (g, h) I.1, (Finset.card_insert_le _ _).trans hI⟩ J
      rw [h1]
      refine slotVal_eq_of_image_eq hk hn_ne hC_perm hC_forget0 hslot_piso _ _ _ _ ?_
      rw [himg1, Finset.image_insert, Function.update_self]
      have hEqImg : S₀.image (Function.update ass₀ s (g, h)) = I.1 ∪ J.1 := by
        have himg0' : S₀.image ass₀ = I.1 ∪ J.1 := himg0
        rw [← himg0']
        refine Finset.image_congr fun t ht => ?_
        have hts : t ≠ s := fun he => hs_not (he ▸ ht)
        simp [hts]
      rw [hEqImg, Finset.insert_union]
    col_marginal := fun I J hI h => by
      let S₀ : Finset (Fin (2 * k)) :=
        Finset.univ.filter fun t : Fin (2 * k) => t.val < I.1.card ∨ (k ≤ t.val ∧ t.val < k + J.1.card)
      let ass₀ : Fin (2 * k) → Fin n × Fin n := fun t =>
        if h1 : t.val < I.1.toList.length then I.1.toList[t.val]'h1
        else if h2 : k ≤ t.val ∧ t.val - k < J.1.toList.length then J.1.toList[t.val - k]'h2.2
        else (⟨0, hn_pos⟩, ⟨0, hn_pos⟩)
      obtain ⟨h0, himg0⟩ := hM_slot I J
      let s : Fin (2 * k) := ⟨I.1.card, by omega⟩
      have hs_not : s ∉ S₀ := by
        simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, s]; omega
      rw [h0, ← (slotVal_marg hk hn_ne hC_perm hC_forget0 S₀ s hs_not ass₀ h h).2]
      refine Finset.sum_congr rfl fun g _ => ?_
      obtain ⟨h1, himg1⟩ := hM_slot ⟨insert (g, h) I.1, (Finset.card_insert_le _ _).trans hI⟩ J
      rw [h1]
      refine slotVal_eq_of_image_eq hk hn_ne hC_perm hC_forget0 hslot_piso _ _ _ _ ?_
      rw [himg1, Finset.image_insert, Function.update_self]
      have hEqImg : S₀.image (Function.update ass₀ s (g, h)) = I.1 ∪ J.1 := by
        have himg0' : S₀.image ass₀ = I.1 ∪ J.1 := himg0
        rw [← himg0']
        refine Finset.image_congr fun t ht => ?_
        have hts : t ≠ s := fun he => hs_not (he ▸ ht)
        simp [hts]
      rw [hEqImg, Finset.insert_union]
  }


/-- **Roberson–Seppelt Theorem (`SA_{3k} ⪰ Lasserre_k`):**
for every `k ≥ 1`, whenever `G` and `H` are `(3k)-OWL` / `SA_{3k}`-indistinguishable
(`DuplicatorWinsBijPebble G H (3 * k)`), there exists a level-`k` Lasserre SDP solution
`LasserreLevelSolution G H k`. -/
theorem roberson_seppelt_sa3k_implies_lasserre_k {n k : Nat} (hk : 1 ≤ k)
    {G H : SimpleGraphSpec n} (hwin : DuplicatorWinsBijPebble G H (3 * k)) :
    Nonempty (LasserreLevelSolution G H k) := by
  classical
  -- Degenerate `n = 0`: `LasserreIndex 0 k` is a singleton `{∅}`.
  by_cases hn : n = 0
  · subst hn
    refine ⟨{
      M := Matrix.of fun _ _ => (1 : ℝ)
      psd := by
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨by ext I J; simp, fun x => ?_⟩
        have hsum : x ⬝ᵥ (Matrix.of (fun _ _ : LasserreIndex 0 k => (1 : ℝ)) *ᵥ x) =
            (∑ I : LasserreIndex 0 k, x I) * (∑ I : LasserreIndex 0 k, x I) := by
          simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, one_mul]
          rw [Finset.sum_mul]
        simpa [hsum] using mul_self_nonneg (∑ I : LasserreIndex 0 k, x I)
      norm_empty := rfl
      union_consistent := fun _ _ _ _ _ => rfl
      partial_iso_support := fun I J hnot => by
        exfalso; apply hnot; intro p hp; exact Fin.elim0 p.1
      row_marginal := fun _ _ _ g => Fin.elim0 g
      col_marginal := fun _ _ _ h => Fin.elim0 h
    }⟩
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  let α := Fin k → Fin n
  -- Step 1: Dvořák's theorem gives Frobenius Gram equality across all `TwDiagram k`.
  have hgram : ∀ D₁ D₂ : TwDiagram k,
      ((twHomMat D₁ G)ᵀ * twHomMat D₂ G).trace = ((twHomMat D₁ H)ᵀ * twHomMat D₂ H).trace := by
    intro D₁ D₂
    rw [twHomMat_trace_eq_homCount D₁ D₂ G, twHomMat_trace_eq_homCount D₁ D₂ H]
    cases hD : D₁.schur D₂ with
    | none => rfl
    | some d =>
        have htw : HasSimpleTreeWidth d.F (3 * k - 1) := ⟨{
          tree := d.T
          width_le := by have := d.width_le; omega
          running_inter := d.running_inter
          cover_vert := d.cover_vert
          cover_edge := d.cover_edge
        }⟩
        have hwin' : DuplicatorWinsBijPebble G H ((3 * k - 1) + 1) := by
          have : (3 * k - 1) + 1 = 3 * k := by omega
          rwa [this]
        dsimp only; exact_mod_cast bijPebble_implies_bounded_tw_hom_eq d.F hwin' htw
  -- Step 2: Span algebras `U = span {twHomMat D G}`, `V = span {twHomMat D H}` & isometry `Ψ`.
  let U : Submodule ℝ (Matrix α α ℝ) := Submodule.span ℝ (Set.range fun D : TwDiagram k => twHomMat D G)
  let V : Submodule ℝ (Matrix α α ℝ) := Submodule.span ℝ (Set.range fun D : TwDiagram k => twHomMat D H)
  let evalG : (TwDiagram k →₀ ℝ) →ₗ[ℝ] Matrix α α ℝ :=
    Finsupp.linearCombination ℝ (fun D : TwDiagram k => twHomMat D G)
  let evalH : (TwDiagram k →₀ ℝ) →ₗ[ℝ] Matrix α α ℝ :=
    Finsupp.linearCombination ℝ (fun D : TwDiagram k => twHomMat D H)
  have heval_inner : ∀ c₁ c₂ : TwDiagram k →₀ ℝ,
      ((evalG c₁)ᵀ * evalG c₂).trace = ((evalH c₁)ᵀ * evalH c₂).trace := by
    intro c₁ c₂
    have hexp : ∀ (K : SimpleGraphSpec n),
        (((Finsupp.linearCombination ℝ (fun D : TwDiagram k => twHomMat D K) c₁)ᵀ) *
          Finsupp.linearCombination ℝ (fun D : TwDiagram k => twHomMat D K) c₂).trace =
        c₁.sum fun D₁ a₁ => c₂.sum fun D₂ a₂ =>
          a₁ * a₂ * ((twHomMat D₁ K)ᵀ * twHomMat D₂ K).trace := fun K => by
      simp only [Finsupp.linearCombination_apply, Finsupp.sum]
      rw [Matrix.transpose_sum, Finset.sum_mul, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun D₁ _ => ?_
      rw [Matrix.transpose_smul, Finset.mul_sum, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun D₂ _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul]
      simp [smul_eq_mul, mul_assoc]
    rw [hexp G, hexp H]
    dsimp only [Finsupp.sum]
    refine Finset.sum_congr rfl fun D₁ _ => Finset.sum_congr rfl fun D₂ _ => by rw [hgram D₁ D₂]
  have hker : ∀ c : TwDiagram k →₀ ℝ, evalG c = 0 → evalH c = 0 := by
    intro c hc
    have htr : ((evalH c)ᵀ * evalH c).trace = 0 := by
      rw [← heval_inner c c, hc, Matrix.transpose_zero, Matrix.zero_mul, Matrix.trace_zero]
    have hnorm : ⟪vecMatEquiv α (evalH c), vecMatEquiv α (evalH c)⟫_ℝ = 0 := by
      rw [inner_vecMatEquiv, htr]
    have hv0 : vecMatEquiv α (evalH c) = 0 := inner_self_eq_zero.mp hnorm
    exact (vecMatEquiv α).injective (hv0.trans (map_zero _).symm)
  have hU_mem : ∀ X : U, ∃ c : TwDiagram k →₀ ℝ, evalG c = X.1 := fun X => by
    have hrange : LinearMap.range evalG = U := Finsupp.range_linearCombination ℝ
    have hx : X.1 ∈ LinearMap.range evalG := hrange.symm ▸ X.2
    exact LinearMap.mem_range.mp hx
  have hV_mem : ∀ c : TwDiagram k →₀ ℝ, evalH c ∈ V := fun c => by
    have hrange : LinearMap.range evalH = V := Finsupp.range_linearCombination ℝ
    exact hrange ▸ LinearMap.mem_range_self evalH c
  let Ψ : U →ₗ[ℝ] V :=
    { toFun X := ⟨evalH (hU_mem X).choose, hV_mem _⟩
      map_add' X Y := by
        apply Subtype.ext
        have hdiff : evalG ((hU_mem (X + Y)).choose - ((hU_mem X).choose + (hU_mem Y).choose)) = 0 := by
          rw [map_sub, map_add, (hU_mem (X + Y)).choose_spec, (hU_mem X).choose_spec,
            (hU_mem Y).choose_spec, Submodule.coe_add, sub_self]
        have hH := hker _ hdiff
        rw [map_sub, map_add, sub_eq_zero] at hH
        exact hH
      map_smul' r X := by
        apply Subtype.ext
        have hdiff : evalG ((hU_mem (r • X)).choose - r • (hU_mem X).choose) = 0 := by
          rw [map_sub, map_smul, (hU_mem (r • X)).choose_spec, (hU_mem X).choose_spec,
            Submodule.coe_smul, sub_self]
        have hH := hker _ hdiff
        rw [map_sub, map_smul, sub_eq_zero] at hH
        exact hH }
  have hΨ_eval : ∀ c : TwDiagram k →₀ ℝ, ∀ hmem : evalG c ∈ U, (Ψ ⟨evalG c, hmem⟩).1 = evalH c := by
    intro c hmem
    have hdiff : evalG ((hU_mem ⟨evalG c, hmem⟩).choose - c) = 0 := by
      rw [map_sub, (hU_mem ⟨evalG c, hmem⟩).choose_spec, sub_self]
    have hH := hker _ hdiff
    rw [map_sub, sub_eq_zero] at hH
    exact hH
  have hΨ_gen : ∀ D : TwDiagram k,
      (Ψ ⟨twHomMat D G, Submodule.subset_span ⟨D, rfl⟩⟩).1 = twHomMat D H := fun D => by
    have h1 : evalG (Finsupp.single D (1 : ℝ)) = twHomMat D G := by
      simp [evalG, Finsupp.linearCombination_single]
    have h2 : evalH (Finsupp.single D (1 : ℝ)) = twHomMat D H := by
      simp [evalH, Finsupp.linearCombination_single]
    have h := hΨ_eval (Finsupp.single D 1) (by rw [h1]; exact Submodule.subset_span ⟨D, rfl⟩)
    simpa [h1, h2] using h
  -- Step 3: Closure of `U` and homomorphism properties of `Ψ` (`1`, `*`, `ᵀ`, `trace`, Schur `∘`, `permMat`).
  have h1U : (1 : Matrix α α ℝ) ∈ U := by
    rw [← twHomMat_idDiag (k := k) G]; exact Submodule.subset_span ⟨twIdDiag k, rfl⟩
  have hmulU : ∀ A ∈ U, ∀ B ∈ U, A * B ∈ U := by
    intro A hA B hB
    obtain ⟨c₁, rfl⟩ := hU_mem ⟨A, hA⟩
    obtain ⟨c₂, rfl⟩ := hU_mem ⟨B, hB⟩
    simp only [evalG, Finsupp.linearCombination_apply, Finsupp.sum]
    rw [Finset.sum_mul]
    refine Submodule.sum_mem U fun D₁ _ => ?_
    rw [Finset.mul_sum]
    refine Submodule.sum_mem U fun D₂ _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, ← twHomMat_comp]
    exact Submodule.smul_mem U _ (Submodule.smul_mem U _ (Submodule.subset_span ⟨D₁.comp D₂, rfl⟩))
  have htU : ∀ A ∈ U, Aᵀ ∈ U := by
    intro A hA
    obtain ⟨c, rfl⟩ := hU_mem ⟨A, hA⟩
    simp only [evalG, Finsupp.linearCombination_apply, Finsupp.sum]
    rw [Matrix.transpose_sum]
    refine Submodule.sum_mem U fun D _ => ?_
    rw [Matrix.transpose_smul, ← twHomMat_trans]
    exact Submodule.smul_mem U _ (Submodule.subset_span ⟨D.trans, rfl⟩)
  have hschurU : ∀ A ∈ U, ∀ B ∈ U, (Matrix.of fun a b => A a b * B a b) ∈ U := by
    intro A hA B hB
    obtain ⟨c₁, rfl⟩ := hU_mem ⟨A, hA⟩
    obtain ⟨c₂, rfl⟩ := hU_mem ⟨B, hB⟩
    have heq : (Matrix.of fun a b => evalG c₁ a b * evalG c₂ a b) =
        c₁.sum fun D₁ a₁ => c₂.sum fun D₂ a₂ => (a₁ * a₂) • twHomMat (D₁.schur D₂) G := by
      ext a b
      simp only [evalG, Finsupp.linearCombination_apply, Finsupp.sum, Matrix.of_apply,
        Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun D₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun D₂ _ => ?_
      rw [twHomMat_schur]; ring
    rw [heq]
    refine Submodule.sum_mem U fun D₁ _ => Submodule.sum_mem U fun D₂ _ =>
      Submodule.smul_mem U _ (Submodule.subset_span ⟨D₁.schur D₂, rfl⟩)
  have hpermU : ∀ (π : Equiv.Perm (Fin (2 * k))), ∀ A ∈ U, permMat π A ∈ U := by
    intro π A hA
    obtain ⟨c, rfl⟩ := hU_mem ⟨A, hA⟩
    have heq : permMat π (evalG c) = c.sum fun D a => a • twHomMat (D.reindex2k π) G := by
      ext a b
      simp only [permMat, evalG, Finsupp.linearCombination_apply, Finsupp.sum, Matrix.of_apply,
        Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun D _ => by rw [twHomMat_reindex2k]; rfl
    rw [heq]
    exact Submodule.sum_mem U fun D _ => Submodule.smul_mem U _ (Submodule.subset_span ⟨D.reindex2k π, rfl⟩)
  have hmulΨ : ∀ a b : U, (Ψ ⟨a.1 * b.1, hmulU a.1 a.2 b.1 b.2⟩).1 = (Ψ a).1 * (Ψ b).1 := by
    intro a b
    obtain ⟨c₁, hc₁⟩ := hU_mem a; obtain ⟨c₂, hc₂⟩ := hU_mem b
    have hprod : a.1 * b.1 = evalG (c₁.sum fun D₁ r₁ => c₂.sum fun D₂ r₂ =>
        Finsupp.single (D₁.comp D₂) (r₁ * r₂)) := by
      rw [← hc₁, ← hc₂]
      simp only [Finsupp.sum, map_sum, evalG, Finsupp.linearCombination_single]
      simp only [Finsupp.linearCombination_apply, Finsupp.sum]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun D₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun D₂ _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, twHomMat_comp]
    have hprodH : (Ψ a).1 * (Ψ b).1 = evalH (c₁.sum fun D₁ r₁ => c₂.sum fun D₂ r₂ =>
        Finsupp.single (D₁.comp D₂) (r₁ * r₂)) := by
      have ha : (Ψ a).1 = evalH c₁ := by
        have := hΨ_eval c₁ (hc₁.symm ▸ a.2)
        have haeq : (⟨evalG c₁, hc₁.symm ▸ a.2⟩ : U) = a := Subtype.ext hc₁
        rwa [haeq] at this
      have hb : (Ψ b).1 = evalH c₂ := by
        have := hΨ_eval c₂ (hc₂.symm ▸ b.2)
        have hbeq : (⟨evalG c₂, hc₂.symm ▸ b.2⟩ : U) = b := Subtype.ext hc₂
        rwa [hbeq] at this
      rw [ha, hb]
      simp only [Finsupp.sum, map_sum, evalH, Finsupp.linearCombination_single]
      simp only [Finsupp.linearCombination_apply, Finsupp.sum]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun D₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun D₂ _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, twHomMat_comp]
    have h := hΨ_eval _ (hprod ▸ hmulU a.1 a.2 b.1 b.2)
    have hsub : (⟨evalG _, hprod ▸ hmulU a.1 a.2 b.1 b.2⟩ : U) = ⟨a.1 * b.1, hmulU a.1 a.2 b.1 b.2⟩ :=
      Subtype.ext hprod.symm
    rw [hsub] at h; exact h.trans hprodH.symm
  have htΨ : ∀ a : U, (Ψ ⟨a.1ᵀ, htU a.1 a.2⟩).1 = ((Ψ a).1)ᵀ := by
    intro a
    obtain ⟨c, hc⟩ := hU_mem a
    have htG : a.1ᵀ = evalG (c.sum fun D r => Finsupp.single D.trans r) := by
      rw [← hc]
      simp only [Finsupp.sum, map_sum, evalG, Finsupp.linearCombination_single]
      simp only [Finsupp.linearCombination_apply, Finsupp.sum]
      rw [Matrix.transpose_sum]
      refine Finset.sum_congr rfl fun D _ => by rw [Matrix.transpose_smul, twHomMat_trans]
    have htH : ((Ψ a).1)ᵀ = evalH (c.sum fun D r => Finsupp.single D.trans r) := by
      have ha : (Ψ a).1 = evalH c := by
        have := hΨ_eval c (hc.symm ▸ a.2)
        have haeq : (⟨evalG c, hc.symm ▸ a.2⟩ : U) = a := Subtype.ext hc
        rwa [haeq] at this
      rw [ha]
      simp only [Finsupp.sum, map_sum, evalH, Finsupp.linearCombination_single]
      simp only [Finsupp.linearCombination_apply, Finsupp.sum]
      rw [Matrix.transpose_sum]
      refine Finset.sum_congr rfl fun D _ => by rw [Matrix.transpose_smul, twHomMat_trans]
    have h := hΨ_eval _ (htG ▸ htU a.1 a.2)
    have hsub : (⟨evalG _, htG ▸ htU a.1 a.2⟩ : U) = ⟨a.1ᵀ, htU a.1 a.2⟩ := Subtype.ext htG.symm
    rw [hsub] at h; exact h.trans htH.symm
  have htrΨ : ∀ a : U, (Ψ a).1.trace = a.1.trace := by
    intro a
    obtain ⟨c, hc⟩ := hU_mem a
    have ha : (Ψ a).1 = evalH c := by
      have := hΨ_eval c (hc.symm ▸ a.2)
      have haeq : (⟨evalG c, hc.symm ▸ a.2⟩ : U) = a := Subtype.ext hc
      rwa [haeq] at this
    have h1G : evalG (Finsupp.single (twIdDiag k) 1) = 1 := by
      simp [evalG, Finsupp.linearCombination_single, twHomMat_idDiag]
    have h1H : evalH (Finsupp.single (twIdDiag k) 1) = 1 := by
      simp [evalH, Finsupp.linearCombination_single, twHomMat_idDiag]
    have h := heval_inner (Finsupp.single (twIdDiag k) 1) c
    rw [h1G, h1H, Matrix.transpose_one, Matrix.one_mul, Matrix.one_mul, hc, ← ha] at h
    exact h.symm
  have hschurΨ : ∀ a b : U,
      (Ψ ⟨Matrix.of fun i j => a.1 i j * b.1 i j, hschurU a.1 a.2 b.1 b.2⟩).1 =
        Matrix.of fun i j => (Ψ a).1 i j * (Ψ b).1 i j := by
    intro a b
    obtain ⟨c₁, hc₁⟩ := hU_mem a; obtain ⟨c₂, hc₂⟩ := hU_mem b
    have hsG : (Matrix.of fun i j => a.1 i j * b.1 i j) =
        evalG (c₁.sum fun D₁ r₁ => c₂.sum fun D₂ r₂ => Finsupp.single (D₁.schur D₂) (r₁ * r₂)) := by
      rw [← hc₁, ← hc₂]; ext i j
      simp only [Finsupp.sum, map_sum, evalG, Finsupp.linearCombination_single]
      simp only [Finsupp.linearCombination_apply, Finsupp.sum, Matrix.of_apply, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun D₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun D₂ _ => by rw [twHomMat_schur]; ring
    have hsH : (Matrix.of fun i j => (Ψ a).1 i j * (Ψ b).1 i j) =
        evalH (c₁.sum fun D₁ r₁ => c₂.sum fun D₂ r₂ => Finsupp.single (D₁.schur D₂) (r₁ * r₂)) := by
      have ha : (Ψ a).1 = evalH c₁ := by
        have := hΨ_eval c₁ (hc₁.symm ▸ a.2)
        have haeq : (⟨evalG c₁, hc₁.symm ▸ a.2⟩ : U) = a := Subtype.ext hc₁
        rwa [haeq] at this
      have hb : (Ψ b).1 = evalH c₂ := by
        have := hΨ_eval c₂ (hc₂.symm ▸ b.2)
        have hbeq : (⟨evalG c₂, hc₂.symm ▸ b.2⟩ : U) = b := Subtype.ext hc₂
        rwa [hbeq] at this
      rw [ha, hb]; ext i j
      simp only [Finsupp.sum, map_sum, evalH, Finsupp.linearCombination_single]
      simp only [Finsupp.linearCombination_apply, Finsupp.sum, Matrix.of_apply, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun D₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun D₂ _ => by rw [twHomMat_schur]; ring
    have h := hΨ_eval _ (hsG ▸ hschurU a.1 a.2 b.1 b.2)
    have hsub : (⟨evalG _, hsG ▸ hschurU a.1 a.2 b.1 b.2⟩ : U) =
        ⟨Matrix.of fun i j => a.1 i j * b.1 i j, hschurU a.1 a.2 b.1 b.2⟩ := Subtype.ext hsG.symm
    rw [hsub] at h; exact h.trans hsH.symm
  have hpermΨ : ∀ (π : Equiv.Perm (Fin (2 * k))) (a : U),
      (Ψ ⟨permMat π a.1, hpermU π a.1 a.2⟩).1 = permMat π (Ψ a).1 := by
    intro π a
    obtain ⟨c, hc⟩ := hU_mem a
    have hpG : permMat π a.1 = evalG (c.sum fun D r => Finsupp.single (D.reindex2k π) r) := by
      rw [← hc]; ext i j
      simp only [Finsupp.sum, map_sum, evalG, Finsupp.linearCombination_single]
      simp only [permMat, Finsupp.linearCombination_apply, Finsupp.sum, Matrix.of_apply,
        Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun D _ => by rw [twHomMat_reindex2k]; rfl
    have hpH : permMat π (Ψ a).1 = evalH (c.sum fun D r => Finsupp.single (D.reindex2k π) r) := by
      have ha : (Ψ a).1 = evalH c := by
        have := hΨ_eval c (hc.symm ▸ a.2)
        have haeq : (⟨evalG c, hc.symm ▸ a.2⟩ : U) = a := Subtype.ext hc
        rwa [haeq] at this
      rw [ha]; ext i j
      simp only [Finsupp.sum, map_sum, evalH, Finsupp.linearCombination_single]
      simp only [permMat, Finsupp.linearCombination_apply, Finsupp.sum, Matrix.of_apply,
        Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun D _ => by rw [twHomMat_reindex2k]; rfl
    have h := hΨ_eval _ (hpG ▸ hpermU π a.1 a.2)
    have hsub : (⟨evalG _, hpG ▸ hpermU π a.1 a.2⟩ : U) = ⟨permMat π a.1, hpermU π a.1 a.2⟩ :=
      Subtype.ext hpG.symm
    rw [hsub] at h; exact h.trans hpH.symm
  -- Step 4: Choi kernel `C := choiKernel Ψ` is PSD (`choiKernel_posSemidef` from Module 1).
  let C : Matrix (α × α) (α × α) ℝ := choiKernel Ψ
  have hC_psd : C.PosSemidef := choiKernel_posSemidef h1U hmulU htU Ψ hmulΨ htΨ htrΨ
  -- Step 5: Exact Schur intertwining `A g₁ g₂ * C (g₁, h₁) (g₂, h₂) = (Ψ A) h₁ h₂ * C (g₁, h₁) (g₂, h₂)`.
  have hC_schur : ∀ (A : U) (g₁ g₂ h₁ h₂ : α),
      A.1 g₁ g₂ * C (g₁, h₁) (g₂, h₂) = (Ψ A).1 h₁ h₂ * C (g₁, h₁) (g₂, h₂) := by
    intro A g₁ g₂ h₁ h₂
    let U' := U.map (vecMatEquiv α).toLinearMap
    let b := stdOrthonormalBasis ℝ U'
    let d := Module.finrank ℝ U'
    let toU (s : Fin d) : U := ⟨(vecMatEquiv α).symm (b s).1, by
      obtain ⟨M, hMU, hMeq⟩ := Submodule.mem_map.mp (b s).2
      have he : (vecMatEquiv α).symm (b s).1 = M := by
        rw [← hMeq]; exact (vecMatEquiv α).symm_apply_apply M
      rwa [he]⟩
    have hrepr : ∀ X : U,
        (∑ s : Fin d, (((toU s).1)ᵀ * X.1).trace • (toU s).1) = X.1 := fun X => by
      have hx : vecMatEquiv α X.1 ∈ U' := Submodule.mem_map.mpr ⟨X.1, X.2, rfl⟩
      have h1 := b.sum_repr ⟨vecMatEquiv α X.1, hx⟩
      have h2 := congrArg (fun z : U' => (vecMatEquiv α).symm z.1) h1
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, map_sum, map_smul,
        LinearEquiv.symm_apply_apply] at h2
      conv_rhs => rw [← h2]
      refine Finset.sum_congr rfl fun s _ => ?_
      congr 1
      rw [b.repr_apply_apply]
      change (((vecMatEquiv α).symm (b s).1)ᵀ * X.1).trace = ⟪(b s).1, vecMatEquiv α X.1⟫_ℝ
      rw [← inner_vecMatEquiv, LinearEquiv.apply_symm_apply]
    have hΨ_repr : ∀ X : U,
        (∑ s : Fin d, (((toU s).1)ᵀ * X.1).trace • (Ψ (toU s)).1) = (Ψ X).1 := fun X => by
      have hsub : (∑ s : Fin d, (((toU s).1)ᵀ * X.1).trace • toU s) = X :=
        Subtype.ext (by simpa [Submodule.coe_sum, Submodule.coe_smul] using hrepr X)
      have hmap := congrArg (fun Y : U => (Ψ Y).1) hsub
      rw [map_sum] at hmap
      simpa [Submodule.coe_sum, Submodule.coe_smul, LinearMap.map_smul] using hmap
    have hC_def : C (g₁, h₁) (g₂, h₂) = ∑ s : Fin d, (toU s).1 g₁ g₂ * (Ψ (toU s)).1 h₁ h₂ := rfl
    have hsym_tr : ∀ s t : Fin d,
        (((toU t).1)ᵀ * (Matrix.of fun i j => A.1 i j * (toU s).1 i j)).trace =
        (((toU s).1)ᵀ * (Matrix.of fun i j => A.1 i j * (toU t).1 i j)).trace := fun s t => by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    rw [hC_def, Finset.mul_sum, Finset.mul_sum]
    calc (∑ s : Fin d, A.1 g₁ g₂ * ((toU s).1 g₁ g₂ * (Ψ (toU s)).1 h₁ h₂))
        = ∑ s : Fin d, (∑ t : Fin d,
            (((toU t).1)ᵀ * (Matrix.of fun i j => A.1 i j * (toU s).1 i j)).trace *
              (toU t).1 g₁ g₂) * (Ψ (toU s)).1 h₁ h₂ := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← mul_assoc]
          congr 1
          have he := congrArg (fun M : Matrix α α ℝ => M g₁ g₂)
            (hrepr ⟨Matrix.of fun i j => A.1 i j * (toU s).1 i j, hschurU A.1 A.2 (toU s).1 (toU s).2⟩)
          simpa [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using he.symm
      _ = ∑ t : Fin d, (toU t).1 g₁ g₂ * ∑ s : Fin d,
            (((toU s).1)ᵀ * (Matrix.of fun i j => A.1 i j * (toU t).1 i j)).trace *
              (Ψ (toU s)).1 h₁ h₂ := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => by
            rw [hsym_tr s t]; ring
      _ = ∑ t : Fin d, (toU t).1 g₁ g₂ * ((Ψ A).1 h₁ h₂ * (Ψ (toU t)).1 h₁ h₂) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          congr 1
          have he := congrArg (fun M : Matrix α α ℝ => M h₁ h₂)
            (hΨ_repr ⟨Matrix.of fun i j => A.1 i j * (toU t).1 i j, hschurU A.1 A.2 (toU t).1 (toU t).2⟩)
          rw [hschurΨ A (toU t)] at he
          simpa [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using he
      _ = ∑ t : Fin d, (Ψ A).1 h₁ h₂ * ((toU t).1 g₁ g₂ * (Ψ (toU t)).1 h₁ h₂) :=
          Finset.sum_congr rfl fun t _ => by ring
  -- Step 6: `S_{2k}` wire-permutation invariance of `C`.
  have hC_perm : ∀ (π : Equiv.Perm (Fin (2 * k))) (g h : Fin (2 * k) → Fin n),
      C (splitL (g ∘ π), splitL (h ∘ π)) (splitR (g ∘ π), splitR (h ∘ π)) =
      C (splitL g, splitL h) (splitR g, splitR h) := by
    intro π g h
    let U' := U.map (vecMatEquiv α).toLinearMap
    let b := stdOrthonormalBasis ℝ U'
    let d := Module.finrank ℝ U'
    let toU (s : Fin d) : U := ⟨(vecMatEquiv α).symm (b s).1, by
      obtain ⟨M, hMU, hMeq⟩ := Submodule.mem_map.mp (b s).2
      have he : (vecMatEquiv α).symm (b s).1 = M := by
        rw [← hMeq]; exact (vecMatEquiv α).symm_apply_apply M
      rwa [he]⟩
    have hB_vec : ∀ s : Fin d, vecMatEquiv α (toU s).1 = (b s).1 := fun s =>
      (vecMatEquiv α).apply_symm_apply _
    have hrepr : ∀ X : U,
        (∑ s : Fin d, (((toU s).1)ᵀ * X.1).trace • (toU s).1) = X.1 := fun X => by
      have hx : vecMatEquiv α X.1 ∈ U' := Submodule.mem_map.mpr ⟨X.1, X.2, rfl⟩
      have h1 := b.sum_repr ⟨vecMatEquiv α X.1, hx⟩
      have h2 := congrArg (fun z : U' => (vecMatEquiv α).symm z.1) h1
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, map_sum, map_smul,
        LinearEquiv.symm_apply_apply] at h2
      conv_rhs => rw [← h2]
      refine Finset.sum_congr rfl fun s _ => ?_
      congr 1
      rw [b.repr_apply_apply]
      change (((toU s).1)ᵀ * X.1).trace = ⟪(b s).1, vecMatEquiv α X.1⟫_ℝ
      rw [← inner_vecMatEquiv, hB_vec]
    have hΨ_repr : ∀ X : U,
        (∑ s : Fin d, (((toU s).1)ᵀ * X.1).trace • (Ψ (toU s)).1) = (Ψ X).1 := fun X => by
      have hsub : (∑ s : Fin d, (((toU s).1)ᵀ * X.1).trace • toU s) = X :=
        Subtype.ext (by simpa [Submodule.coe_sum, Submodule.coe_smul] using hrepr X)
      have hmap := congrArg (fun Y : U => (Ψ Y).1) hsub
      rw [map_sum] at hmap
      simpa [Submodule.coe_sum, Submodule.coe_smul, LinearMap.map_smul] using hmap
    let pU (s : Fin d) : U' :=
      ⟨vecMatEquiv α (permMat π (toU s).1), Submodule.mem_map.mpr ⟨_, hpermU π _ (toU s).2, rfl⟩⟩
    have hp_orth : ∀ t u : Fin d,
        (∑ s : Fin d, ⟪b t, pU s⟫_ℝ * ⟪b u, pU s⟫_ℝ) = if t = u then (1 : ℝ) else 0 := by
      intro t u
      let qU (x : Fin d) : U' :=
        ⟨vecMatEquiv α (permMat π.symm (toU x).1),
          Submodule.mem_map.mpr ⟨_, hpermU π.symm _ (toU x).2, rfl⟩⟩
      have hadj : ∀ x s : Fin d, ⟪b x, pU s⟫_ℝ = ⟪qU x, b s⟫_ℝ := fun x s => by
        change ⟪(b x).1, vecMatEquiv α (permMat π (toU s).1)⟫_ℝ =
          ⟪vecMatEquiv α (permMat π.symm (toU x).1), (b s).1⟫_ℝ
        rw [← hB_vec x, ← hB_vec s, inner_vecMatEquiv, inner_vecMatEquiv]
        rw [← permMat_trace_mul π.symm (toU x).1 (permMat π (toU s).1)]
        congr 2
        ext a b; simp [permMat, joinKV_split, splitL_joinKV, splitR_joinKV]
      have hp := b.sum_inner_mul_inner (qU t) (qU u)
      have hterm : ∀ s : Fin d, ⟪b t, pU s⟫_ℝ * ⟪b u, pU s⟫_ℝ = ⟪qU t, b s⟫_ℝ * ⟪b s, qU u⟫_ℝ :=
        fun s => by rw [hadj t s, hadj u s, real_inner_comm (qU u) (b s)]
      simp_rw [hterm]
      rw [hp]
      change ⟪vecMatEquiv α (permMat π.symm (toU t).1), vecMatEquiv α (permMat π.symm (toU u).1)⟫_ℝ = _
      rw [inner_vecMatEquiv, permMat_trace_mul]
      have h2 := b.inner_eq_ite t u
      change ⟪(b t).1, (b u).1⟫_ℝ = if t = u then 1 else 0 at h2
      rw [← hB_vec t, ← hB_vec u, inner_vecMatEquiv] at h2
      exact h2
    have hP_expG : ∀ s : Fin d,
        (toU s).1 (splitL (g ∘ π)) (splitR (g ∘ π)) =
        ∑ t : Fin d, ⟪b t, pU s⟫_ℝ * (toU t).1 (splitL g) (splitR g) := fun s => by
      have he := congrArg (fun M : Matrix α α ℝ => M (splitL g) (splitR g))
        (hrepr ⟨permMat π (toU s).1, hpermU π _ (toU s).2⟩)
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at he
      have hL : permMat π (toU s).1 (splitL g) (splitR g) =
          (toU s).1 (splitL (g ∘ π)) (splitR (g ∘ π)) := by
        simp [permMat, joinKV_split]; rfl
      rw [← hL, ← he]
      refine Finset.sum_congr rfl fun t _ => ?_
      congr 1; exact (inner_vecMatEquiv (toU t).1 (permMat π (toU s).1)).symm.trans (by
        rw [hB_vec t]; rfl)
    have hP_expH : ∀ s : Fin d,
        (Ψ (toU s)).1 (splitL (h ∘ π)) (splitR (h ∘ π)) =
        ∑ u : Fin d, ⟪b u, pU s⟫_ℝ * (Ψ (toU u)).1 (splitL h) (splitR h) := fun s => by
      have he := congrArg (fun M : Matrix α α ℝ => M (splitL h) (splitR h))
        (hΨ_repr ⟨permMat π (toU s).1, hpermU π _ (toU s).2⟩)
      rw [hpermΨ π (toU s)] at he
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at he
      have hL : permMat π (Ψ (toU s)).1 (splitL h) (splitR h) =
          (Ψ (toU s)).1 (splitL (h ∘ π)) (splitR (h ∘ π)) := by
        simp [permMat, joinKV_split]; rfl
      rw [← hL, ← he]
      refine Finset.sum_congr rfl fun u _ => ?_
      congr 1; exact (inner_vecMatEquiv (toU u).1 (permMat π (toU s).1)).symm.trans (by
        rw [hB_vec u]; rfl)
    change (∑ s : Fin d, (toU s).1 (splitL (g ∘ π)) (splitR (g ∘ π)) *
        (Ψ (toU s)).1 (splitL (h ∘ π)) (splitR (h ∘ π))) =
      ∑ t : Fin d, (toU t).1 (splitL g) (splitR g) * (Ψ (toU t)).1 (splitL h) (splitR h)
    calc (∑ s, (toU s).1 (splitL (g ∘ π)) (splitR (g ∘ π)) *
            (Ψ (toU s)).1 (splitL (h ∘ π)) (splitR (h ∘ π)))
        = ∑ s, (∑ t, ⟪b t, pU s⟫_ℝ * (toU t).1 (splitL g) (splitR g)) *
            (∑ u, ⟪b u, pU s⟫_ℝ * (Ψ (toU u)).1 (splitL h) (splitR h)) :=
          Finset.sum_congr rfl fun s _ => by rw [hP_expG s, hP_expH s]
      _ = ∑ t, ∑ u, (∑ s, ⟪b t, pU s⟫_ℝ * ⟪b u, pU s⟫_ℝ) *
            ((toU t).1 (splitL g) (splitR g) * (Ψ (toU u)).1 (splitL h) (splitR h)) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun s _ => by ring
      _ = ∑ t, ∑ u, (if t = u then (1 : ℝ) else 0) *
            ((toU t).1 (splitL g) (splitR g) * (Ψ (toU u)).1 (splitL h) (splitR h)) :=
          Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun u _ => by rw [hp_orth t u]
      _ = _ := Finset.sum_congr rfl fun t _ => by simp
  -- Step 7: Single-wire forget marginalization identity for `C` at slot `0`.
  have hC_forget0 : ∀ (g h : Fin (2 * k) → Fin n) (a b : Fin n),
      let s0 : Fin (2 * k) := ⟨0, by omega⟩
      (∑ y : Fin n, C (splitL (Function.update g s0 a), splitL (Function.update h s0 y))
                      (splitR (Function.update g s0 a), splitR (Function.update h s0 y))) =
      (1 / (n : ℝ)) * ∑ x : Fin n, ∑ y : Fin n,
        C (splitL (Function.update g s0 x), splitL (Function.update h s0 y))
          (splitR (Function.update g s0 x), splitR (Function.update h s0 y)) ∧
      (∑ x : Fin n, C (splitL (Function.update g s0 x), splitL (Function.update h s0 b))
                      (splitR (Function.update g s0 x), splitR (Function.update h s0 b))) =
      (1 / (n : ℝ)) * ∑ x : Fin n, ∑ y : Fin n,
        C (splitL (Function.update g s0 x), splitL (Function.update h s0 y))
          (splitR (Function.update g s0 x), splitR (Function.update h s0 y)) := by
    intro g h a b s0
    -- Use `(kronLeft P_0) * C = (kronRight P_0) * C` from `Ψ (P_0) = P_0` and `choiKernel` intertwining.
    let i0 : Fin k := ⟨0, hk⟩
    let P0 : U := ⟨twHomMat (twForgetDiag k hk i0) G, Submodule.subset_span ⟨twForgetDiag k hk i0, rfl⟩⟩
    have hP0_eq : ∀ (K : SimpleGraphSpec n) (u v : α),
        twHomMat (twForgetDiag k hk i0) K u v = if ∀ i : Fin k, i ≠ i0 → u i = v i then (1 : ℝ) else 0 :=
      fun K u v => twHomMat_forgetDiag hk i0 K u v
    have hΨP0 : (Ψ P0).1 = P0.1 := by
      dsimp only [P0]
      rw [hΨ_gen (twForgetDiag k hk i0)]
      ext u v; rw [hP0_eq H u v, hP0_eq G u v]
    have hP0_symm : P0.1ᵀ = P0.1 := by
      ext u v; simp only [Matrix.transpose_apply, P0, hP0_eq G]
      exact if_congr (forall₂_congr fun i _ => eq_comm) rfl rfl
    -- Direct algebraic intertwining `∑ u, P0 g₁ u * C (u, h₁) (g₂, h₂) = ∑ v, P0 h₁ v * C (g₁, v) (g₂, h₂)`.
    have hinterP : ∀ (g₁ g₂ h₁ h₂ : α),
        (∑ x : Fin n, C (Function.update g₁ i0 x, h₁) (g₂, h₂)) =
        ∑ y : Fin n, C (g₁, Function.update h₁ i0 y) (g₂, h₂) := by
      intro g₁ g₂ h₁ h₂
      let U' := U.map (vecMatEquiv α).toLinearMap
      let bB := stdOrthonormalBasis ℝ U'
      let d := Module.finrank ℝ U'
      let toU (s : Fin d) : U := ⟨(vecMatEquiv α).symm (bB s).1, by
        obtain ⟨M, hMU, hMeq⟩ := Submodule.mem_map.mp (bB s).2
        have he : (vecMatEquiv α).symm (bB s).1 = M := by
          rw [← hMeq]; exact (vecMatEquiv α).symm_apply_apply M
        rwa [he]⟩
      have hB_vec : ∀ s : Fin d, vecMatEquiv α (toU s).1 = (bB s).1 := fun s =>
        (vecMatEquiv α).apply_symm_apply _
      have hrepr : ∀ X : U,
          (∑ s : Fin d, (((toU s).1)ᵀ * X.1).trace • (toU s).1) = X.1 := fun X => by
        have hx : vecMatEquiv α X.1 ∈ U' := Submodule.mem_map.mpr ⟨X.1, X.2, rfl⟩
        have h1 := bB.sum_repr ⟨vecMatEquiv α X.1, hx⟩
        have h2 := congrArg (fun z : U' => (vecMatEquiv α).symm z.1) h1
        simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, map_sum, map_smul,
          LinearEquiv.symm_apply_apply] at h2
        conv_rhs => rw [← h2]
        refine Finset.sum_congr rfl fun s _ => ?_
        congr 1
        rw [bB.repr_apply_apply]
        change (((toU s).1)ᵀ * X.1).trace = ⟪(bB s).1, vecMatEquiv α X.1⟫_ℝ
        rw [← inner_vecMatEquiv, hB_vec]
      have hΨ_repr : ∀ X : U,
          (∑ s : Fin d, (((toU s).1)ᵀ * X.1).trace • (Ψ (toU s)).1) = (Ψ X).1 := fun X => by
        have hsub : (∑ s : Fin d, (((toU s).1)ᵀ * X.1).trace • toU s) = X :=
          Subtype.ext (by simpa [Submodule.coe_sum, Submodule.coe_smul] using hrepr X)
        have hmap := congrArg (fun Y : U => (Ψ Y).1) hsub
        rw [map_sum] at hmap
        simpa [Submodule.coe_sum, Submodule.coe_smul, LinearMap.map_smul] using hmap
      have hsum_upd : ∀ (u : α) (F : α → ℝ),
          (∑ w : α, P0.1 u w * F w) = ∑ x : Fin n, F (Function.update u i0 x) := fun u F => by
        let S : Finset α := Finset.univ.image (fun x : Fin n => Function.update u i0 x)
        have hsub : (∑ w : α, P0.1 u w * F w) = ∑ w ∈ S, P0.1 u w * F w := by
          refine (Finset.sum_subset (Finset.subset_univ S) fun w _ hwS => ?_).symm
          have hnot : ¬ ∀ i : Fin k, i ≠ i0 → u i = w i := by
            intro hall; apply hwS
            refine Finset.mem_image.mpr ⟨w i0, Finset.mem_univ _, funext fun i => ?_⟩
            by_cases hi : i = i0
            · subst hi; simp
            · simp [hi, hall i hi]
          simp [P0, hP0_eq G, hnot]
        rw [hsub, Finset.sum_image (fun x₁ _ x₂ _ h => by
          have := congrFun h i0; simpa using this)]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hok : ∀ i : Fin k, i ≠ i0 → u i = Function.update u i0 x i :=
          fun i hi => by simp [hi]
        change twHomMat (twForgetDiag k hk i0) G u (Function.update u i0 x) * F (Function.update u i0 x) = _
        rw [hP0_eq G u (Function.update u i0 x), ite_eq_left_iff.mpr fun h => absurd hok h, one_mul]
      rw [← hsum_upd g₁ (fun u => C (u, h₁) (g₂, h₂)),
          ← hsum_upd h₁ (fun v => C (g₁, v) (g₂, h₂))]
      have hLHS : (∑ u : α, P0.1 g₁ u * C (u, h₁) (g₂, h₂)) =
          ∑ s : Fin d, (P0.1 * (toU s).1) g₁ g₂ * (Ψ (toU s)).1 h₁ h₂ := by
        change (∑ u : α, P0.1 g₁ u * ∑ s : Fin d, (toU s).1 u g₂ * (Ψ (toU s)).1 h₁ h₂) = _
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Matrix.mul_apply, Finset.sum_mul]
        exact Finset.sum_congr rfl fun u _ => by ring
      have hRHS : (∑ v : α, P0.1 h₁ v * C (g₁, v) (g₂, h₂)) =
          ∑ s : Fin d, (toU s).1 g₁ g₂ * (P0.1 * (Ψ (toU s)).1) h₁ h₂ := by
        change (∑ v : α, P0.1 h₁ v * ∑ s : Fin d, (toU s).1 g₁ g₂ * (Ψ (toU s)).1 v h₂) = _
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Matrix.mul_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by ring
      rw [hLHS, hRHS]
      have hsym_tr : ∀ s t : Fin d,
          (((toU t).1)ᵀ * (P0.1 * (toU s).1)).trace = (((toU s).1)ᵀ * (P0.1 * (toU t).1)).trace := by
        intro s t
        calc (((toU t).1)ᵀ * (P0.1 * (toU s).1)).trace
            = ((((toU t).1)ᵀ * (P0.1 * (toU s).1))ᵀ).trace := (Matrix.trace_transpose _).symm
          _ = (((toU s).1)ᵀ * P0.1ᵀ * (toU t).1).trace := by
              rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
          _ = (((toU s).1)ᵀ * (P0.1 * (toU t).1)).trace := by rw [hP0_symm, Matrix.mul_assoc]
      calc (∑ s : Fin d, (P0.1 * (toU s).1) g₁ g₂ * (Ψ (toU s)).1 h₁ h₂)
          = ∑ s : Fin d, (∑ t : Fin d,
              (((toU t).1)ᵀ * (P0.1 * (toU s).1)).trace * (toU t).1 g₁ g₂) * (Ψ (toU s)).1 h₁ h₂ := by
            refine Finset.sum_congr rfl fun s _ => ?_
            congr 1
            have he := congrArg (fun M : Matrix α α ℝ => M g₁ g₂)
              (hrepr ⟨P0.1 * (toU s).1, hmulU P0.1 P0.2 (toU s).1 (toU s).2⟩)
            simpa [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using he.symm
        _ = ∑ t : Fin d, (toU t).1 g₁ g₂ * ∑ s : Fin d,
              (((toU s).1)ᵀ * (P0.1 * (toU t).1)).trace * (Ψ (toU s)).1 h₁ h₂ := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => by
              rw [hsym_tr s t]; ring
        _ = ∑ t : Fin d, (toU t).1 g₁ g₂ * (P0.1 * (Ψ (toU t)).1) h₁ h₂ := by
            refine Finset.sum_congr rfl fun t _ => ?_
            congr 1
            have he := congrArg (fun M : Matrix α α ℝ => M h₁ h₂)
              (hΨ_repr ⟨P0.1 * (toU t).1, hmulU P0.1 P0.2 (toU t).1 (toU t).2⟩)
            rw [hmulΨ P0 (toU t), hΨP0] at he
            simpa [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using he
    -- Convert `splitL/splitR (update _ s0 z)` to `update (splitL _) i0 z` and unchanged `splitR _`.
    have hspL : ∀ (u : Fin (2 * k) → Fin n) (z : Fin n),
        splitL (Function.update u s0 z) = Function.update (splitL u) i0 z := fun u z => by
      funext i; dsimp only [splitL, Function.update, s0, i0]
      by_cases hi : i.val = 0
      · have h2 : i = ⟨0, hk⟩ := Fin.ext hi
        simp [h2]
      · have h1 : (⟨i.val, by omega⟩ : Fin (2 * k)) ≠ ⟨0, by omega⟩ := fun h => hi (congrArg Fin.val h)
        have h2 : i ≠ ⟨0, hk⟩ := fun h => hi (congrArg Fin.val h)
        simp [h1, h2]
    have hspR : ∀ (u : Fin (2 * k) → Fin n) (z : Fin n),
        splitR (Function.update u s0 z) = splitR u := fun u z => by
      funext i; dsimp only [splitR, Function.update, s0]
      have hne : (⟨k + i.val, by omega⟩ : Fin (2 * k)) ≠ ⟨0, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp only at this; omega
      simp [hne]
    simp_rw [hspL, hspR]
    have hconst_y : ∀ x₁ x₂ : Fin n,
        (∑ y : Fin n, C (Function.update (splitL g) i0 x₁, Function.update (splitL h) i0 y)
                        (splitR g, splitR h)) =
        ∑ y : Fin n, C (Function.update (splitL g) i0 x₂, Function.update (splitL h) i0 y)
                       (splitR g, splitR h) := fun x₁ x₂ => by
      have h1 := hinterP (Function.update (splitL g) i0 x₁) (splitR g) (splitL h) (splitR h)
      have h2 := hinterP (Function.update (splitL g) i0 x₂) (splitR g) (splitL h) (splitR h)
      simp only [Function.update_idem] at h1 h2
      exact h1.symm.trans h2
    have hconst_x : ∀ y₁ y₂ : Fin n,
        (∑ x : Fin n, C (Function.update (splitL g) i0 x, Function.update (splitL h) i0 y₁)
                        (splitR g, splitR h)) =
        ∑ x : Fin n, C (Function.update (splitL g) i0 x, Function.update (splitL h) i0 y₂)
                       (splitR g, splitR h) := fun y₁ y₂ => by
      have h1 := hinterP (splitL g) (splitR g) (Function.update (splitL h) i0 y₁) (splitR h)
      have h2 := hinterP (splitL g) (splitR g) (Function.update (splitL h) i0 y₂) (splitR h)
      simp only [Function.update_idem] at h1 h2
      exact h1.trans h2.symm
    constructor
    · have hsum : (∑ x : Fin n, ∑ y : Fin n,
          C (Function.update (splitL g) i0 x, Function.update (splitL h) i0 y) (splitR g, splitR h)) =
          (n : ℝ) * ∑ y : Fin n,
            C (Function.update (splitL g) i0 a, Function.update (splitL h) i0 y) (splitR g, splitR h) := by
        calc _ = ∑ _x : Fin n, ∑ y : Fin n,
                C (Function.update (splitL g) i0 a, Function.update (splitL h) i0 y) (splitR g, splitR h) :=
              Finset.sum_congr rfl fun x _ => hconst_y x a
          _ = _ := by simp
      rw [hsum, one_div, inv_mul_cancel_left₀ hn_ne]
    · have hsum : (∑ x : Fin n, ∑ y : Fin n,
          C (Function.update (splitL g) i0 x, Function.update (splitL h) i0 y) (splitR g, splitR h)) =
          (n : ℝ) * ∑ x : Fin n,
            C (Function.update (splitL g) i0 x, Function.update (splitL h) i0 b) (splitR g, splitR h) := by
        rw [Finset.sum_comm]
        calc _ = ∑ _y : Fin n, ∑ x : Fin n,
                C (Function.update (splitL g) i0 x, Function.update (splitL h) i0 b) (splitR g, splitR h) :=
              Finset.sum_congr rfl fun y _ => hconst_x y b
          _ = _ := by simp
      rw [hsum, one_div, inv_mul_cancel_left₀ hn_ne]
  -- Key Lemma C: partial-isomorphism support for `slotVal`.
  have hslot_piso : ∀ (S : Finset (Fin (2 * k))) (assign : Fin (2 * k) → Fin n × Fin n),
      ¬ IsFinsetPartialIso G H (S.image assign) → slotVal C S assign = 0 := by
    intro S assign hnot
    dsimp only [slotVal]
    suffices hsum0 : (∑ g : Fin (2 * k) → Fin n, ∑ h : Fin (2 * k) → Fin n,
        if ∀ s ∈ S, g s = (assign s).1 ∧ h s = (assign s).2 then
          C (splitL g, splitL h) (splitR g, splitR h)
        else 0) = 0 by rw [hsum0, mul_zero]
    refine Finset.sum_eq_zero fun g _ => Finset.sum_eq_zero fun h _ => ?_
    split_ifs with hall
    · by_contra hCne
      apply hnot
      intro p₁ hp₁ p₂ hp₂
      obtain ⟨s₁, hs₁, rfl⟩ := Finset.mem_image.mp hp₁
      obtain ⟨s₂, hs₂, rfl⟩ := Finset.mem_image.mp hp₂
      have hg1 := (hall s₁ hs₁).1; have hh1 := (hall s₁ hs₁).2
      have hg2 := (hall s₂ hs₂).1; have hh2 := (hall s₂ hs₂).2
      rw [← hg1, ← hh1, ← hg2, ← hh2]
      by_cases hs12 : s₁ = s₂
      · subst hs12; exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, by rw [G.irrefl, H.irrefl]⟩
      · have hEq := hC_schur ⟨twHomMat (twEqDiag k s₁ s₂) G,
            Submodule.subset_span ⟨twEqDiag k s₁ s₂, rfl⟩⟩ (splitL g) (splitR g) (splitL h) (splitR h)
        dsimp only at hEq
        rw [hΨ_gen (twEqDiag k s₁ s₂), twHomMat_eqDiag s₁ s₂ hs12 G, twHomMat_eqDiag s₁ s₂ hs12 H,
          joinKV_split g, joinKV_split h] at hEq
        have hEq_iff : g s₁ = g s₂ ↔ h s₁ = h s₂ := by
          by_cases h1 : g s₁ = g s₂ <;> by_cases h2 : h s₁ = h s₂
          · exact ⟨fun _ => h2, fun _ => h1⟩
          · simp only [h1, h2, ↓reduceIte, zero_mul] at hEq
            exact absurd (mul_eq_zero.mp hEq |>.resolve_left hn_ne) hCne
          · simp only [h1, h2, ↓reduceIte, zero_mul] at hEq
            exact absurd (mul_eq_zero.mp hEq.symm |>.resolve_left hn_ne) hCne
          · exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
        have hAdj := hC_schur ⟨twHomMat (twAdjDiag k s₁ s₂ hs12) G,
            Submodule.subset_span ⟨twAdjDiag k s₁ s₂ hs12, rfl⟩⟩
            (splitL g) (splitR g) (splitL h) (splitR h)
        dsimp only at hAdj
        rw [hΨ_gen (twAdjDiag k s₁ s₂ hs12), twHomMat_adjDiag s₁ s₂ hs12 G,
          twHomMat_adjDiag s₁ s₂ hs12 H, joinKV_split g, joinKV_split h] at hAdj
        have hAdj_eq : G.adj (g s₁) (g s₂) = H.adj (h s₁) (h s₂) := by
          cases hg : G.adj (g s₁) (g s₂) <;> cases hh : H.adj (h s₁) (h s₂)
          · rfl
          · simp [hg, hh] at hAdj; exact absurd hAdj.symm hCne
          · simp [hg, hh] at hAdj; exact absurd hAdj hCne
          · rfl
        exact ⟨hEq_iff, hAdj_eq⟩
    · rfl
  -- Step 8: Total Choi sum equals `n^(2k)` via `twAllOnesDiag` reproduction.
  have hC_sum_eq : (∑ g : Fin (2 * k) → Fin n, ∑ h : Fin (2 * k) → Fin n,
      C (splitL g, splitL h) (splitR g, splitR h)) = (n : ℝ) ^ (2 * k) := by
    let eqv2k : (Fin (2 * k) → Fin n) ≃ α × α :=
      { toFun x := (splitL x, splitR x), invFun p := joinKV p.1 p.2,
        left_inv := joinKV_split,
        right_inv p := Prod.ext (splitL_joinKV p.1 p.2) (splitR_joinKV p.1 p.2) }
    have heqv_all : (∑ g : Fin (2 * k) → Fin n, ∑ h : Fin (2 * k) → Fin n,
        C (splitL g, splitL h) (splitR g, splitR h)) =
        ∑ p : α × α, ∑ q : α × α,
          C (splitL (eqv2k.symm p), splitL (eqv2k.symm q))
            (splitR (eqv2k.symm p), splitR (eqv2k.symm q)) := by
      refine Fintype.sum_equiv eqv2k _ _ fun g => ?_
      refine Fintype.sum_equiv eqv2k _ _ fun h => ?_
      rw [eqv2k.symm_apply_apply, eqv2k.symm_apply_apply]
    rw [heqv_all, Finset.sum_comm, Fintype.sum_prod_type]
    have hre : (∑ h₁ : α, ∑ h₂ : α, ∑ p : α × α,
          C (splitL (eqv2k.symm p), splitL (eqv2k.symm (h₁, h₂)))
            (splitR (eqv2k.symm p), splitR (eqv2k.symm (h₁, h₂)))) =
        ∑ h₁ : α, ∑ h₂ : α, ∑ g₁ : α, ∑ g₂ : α,
          twHomMat (twAllOnesDiag k) G g₁ g₂ * C (g₁, h₁) (g₂, h₂) := by
      refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun g₁ _ => Finset.sum_congr rfl fun g₂ _ => ?_
      dsimp only [eqv2k, Equiv.coe_fn_symm_mk]
      rw [splitL_joinKV, splitR_joinKV, splitL_joinKV, splitR_joinKV, twHomMat_allOnesDiag,
        Matrix.of_apply, one_mul]
    rw [hre]
    have hrep : ∀ h₁ h₂ : α,
        (∑ g₁ : α, ∑ g₂ : α, twHomMat (twAllOnesDiag k) G g₁ g₂ * C (g₁, h₁) (g₂, h₂)) = 1 := by
      intro h₁ h₂
      have hr := choiKernel_reproduce Ψ
        ⟨twHomMat (twAllOnesDiag k) G, Submodule.subset_span ⟨twAllOnesDiag k, rfl⟩⟩ h₁ h₂
      rw [hΨ_gen (twAllOnesDiag k)] at hr
      have hr2 : twHomMat (twAllOnesDiag k) H h₁ h₂ = 1 := by
        rw [twHomMat_allOnesDiag, Matrix.of_apply]
      exact hr.trans hr2
    simp_rw [hrep]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Nat.cast_pow, α]
    rw [← pow_add, ← two_mul]
  exact ⟨lasserreOfChoiKernel hk hn_pos hn_ne C hC_psd hC_perm hC_forget0 hslot_piso hC_sum_eq⟩

/-- Monotonicity of `SALevelSolution` downward in the level parameter. -/
private def weakenSALevel {n k₁ k₂ : Nat} {G H : SimpleGraphSpec n}
    (hle : k₁ ≤ k₂) (S : SALevelSolution G H k₂) : SALevelSolution G H k₁ where
  y := S.y
  nonneg I hI := S.nonneg I (hI.trans hle)
  norm_empty := S.norm_empty
  row_marginal I hI := S.row_marginal I (Nat.lt_of_lt_of_le hI hle)
  col_marginal I hI := S.col_marginal I (Nat.lt_of_lt_of_le hI hle)
  partial_iso_support I hI := S.partial_iso_support I (hI.trans hle)

/-- **Unconditional Linear `Ω(N)` Lasserre SDP Lower Bound on Explicit CFI Expander Graphs:**
combining `roberson_seppelt_sa3k_implies_lasserre_k` with `atserias_maneva_cfi_linear_sa_lower_bound`,
for every `n ≥ 768` the explicit non-isomorphic CFI expander pair `(cfiExpanderGraph0 n,
cfiExpanderGraph1 n)` on `N ≤ 182 * n` vertices fools level-`k` Lasserre SDP for `k = n / 768 = Ω(N)`. -/
theorem cfi_expander_linear_lasserre_lower_bound (n : Nat) (hn : 768 ≤ n) :
    let G₀ := cfiExpanderGraph0 n (by omega)
    let G₁ := cfiExpanderGraph1 n (by omega)
    let k := n / 768
    1 ≤ k ∧
    0 < cfiNumV (explicitCubicExpander n) ∧
    cfiNumV (explicitCubicExpander n) ≤ 182 * n ∧
    IsEmpty (GraphIso G₀ G₁) ∧
    Nonempty (LasserreLevelSolution G₀ G₁ k) := by
  intro G₀ G₁ k
  have ham := atserias_maneva_cfi_linear_sa_lower_bound n (by omega)
  obtain ⟨hpos, hle, _, hne, _, _, _, ⟨hsa⟩, _, _⟩ := ham
  have hk_pos : 1 ≤ k := by dsimp only [k]; omega
  have h3k_le : 3 * k ≤ n / 256 := by dsimp only [k]; omega
  have hsa3k : Nonempty (SALevelSolution G₀ G₁ (3 * k)) := ⟨weakenSALevel h3k_le hsa⟩
  have hwin3k : DuplicatorWinsBijPebble G₀ G₁ (3 * k) :=
    (atserias_maneva_sandwich_theorem G₀ G₁ (3 * k)).1.mp hsa3k
  exact ⟨hk_pos, hpos, hle, hne, roberson_seppelt_sa3k_implies_lasserre_k hk_pos hwin3k⟩

end PNP.RobersonSeppeltLasserreTreewidthCore
