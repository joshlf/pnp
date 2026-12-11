/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AKK19SocketWidthCore
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.CharP.Defs

/-!
# AKK '19 Module 3B: Concrete Socket-Width & Complexity Lower Bounds (`det_n`, `per_n`, `P`-Linear, Kruskal)

This module instantiates `PNP.AKK19SocketWidthCore` (`Theorem 1.4 / Lemma 6.2`) to prove all concrete
socket-width and tensor-network complexity lower bounds over arbitrary fields `[Field F]` (including
characteristic `2`), following Section 7 of:

- **Per Austrin, Petteri Kaski, & Kaie Kubjas**, *"Tensor Network Complexity of Multilinear Maps"*,
  *10th Innovations in Theoretical Computer Science Conference (ITCS 2019)*, LIPIcs Vol. 124,
  Art. 7, pp. 7:1–7:21 (2019), `https://doi.org/10.4230/LIPIcs.ITCS.2019.7`; full version
  `arXiv:1712.09630v3` (2018), `https://doi.org/10.48550/arXiv.1712.09630`.

## Main Verified Results (Zero Black-Boxes, Zero `Spec`s)

1. **All-Field Determinant & Permanent Lower Bounds (`Claim 7.1` & `Lemma 7.2`):**
   `matrix_rank_ge_of_diag_submatrix`, `exists_balanced_subtree_card`, `detSocketMap F n hn`,
   `evalMap_detSocketMap_eq`, `detSocketMap_eq_permSocketMap_of_char_two`, and
   `Nat.choose n ((n + 2) / 3) ≤ socketWidth ≤ mapCost` over every `[Field F]` (incl. `char = 2`).
2. **Homomorphism Forms, `bw(K_v) = ⌈2v/3⌉`, & Complete Uniform Hypergraphs (`Claim 7.3`, `Lemmas 7.4–7.5`):**
   `[AKK19-E3]` `2 ≤ P.numE` guard (`n ^ branchWidth P ≤ socketWidth ≤ mapCost`), `P.numE = 1`
   direct discharge (`mapCost = n ^ |e_0|`), `branchWidth_completeGraphHypergraph`
   (`3 ≤ v ⟹ bw(K_v) = (2 * v + 2) / 3`), and `branchWidth_completeUniformHypergraph`
   (`3 ≤ k < v ⟹ bw(C([v], k)) = v`).
3. **Kruskal Operator Lower Bound & `[AKK19-E2]` `ℓ = 1` Refutation (`Lemma 7.6`):**
   `kruskalMap_ell1_socketWidth_refutation` (`ℓ = 1, n = 2, r = 5`: `socketWidth ≤ 2 < 10`),
   exact column mode count `ℓ + 2 * (ℓ - u)`, repaired `kruskalMap_socketWidth_ge` (`2 ≤ ℓ`), and
   all-`ℓ ≥ 1` `kruskalMap_mapCost_ge`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.AKK19SocketWidthFlatteningLowerBoundsTheorem

open scoped BigOperators
open PNP.GraphBranchWidthAndTreeWidthCore
open PNP.HK71BilinearTensorRankCore
open PNP.AKK19HypergraphTensorNetworkCore
open PNP.AKK19SocketedMultilinearNetworkCore
open PNP.AKK19ParametricMatMulYatesRyserCore
open PNP.AKK19ComposableTensorNetworkCore
open PNP.AKK19KruskalAndCliqueNetworksCore
open PNP.AKK19CliqueNetworksCore
open PNP.AKK19SocketWidthCore

/-! ## Section 2: Diagonal Rank Submatrix Helper, `Claim 7.1`, & All-Field `Lemma 7.2` (`det_n`, `per_n`) -/

/-- **Diagonal Submatrix Rank Lower Bound (`matrix_rank_ge_of_diag_submatrix`):**
if a matrix `M : Matrix α β F` over any field `[Field F]` contains a `|ι| × |ι|` diagonal submatrix
with all diagonal entries nonzero, then `Fintype.card ι ≤ M.rank`. -/
theorem matrix_rank_ge_of_diag_submatrix {F α β ι : Type} [Field F] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Fintype ι] [DecidableEq ι]
    (M : Matrix α β F) (f : ι → α) (g : ι → β) (c : ι → F)
    (hc : ∀ i : ι, c i ≠ 0)
    (hDiag : ∀ i j : ι, M (f i) (g j) = if i = j then c i else 0) :
    Fintype.card ι ≤ M.rank := by
  let L : Matrix ι α F := fun i a => if a = f i then 1 else 0
  let R_mat : Matrix β ι F := fun b j => if b = g j then 1 else 0
  have hSubEq : L * M * R_mat = Matrix.diagonal c := by
    ext i j
    simp only [Matrix.mul_apply]
    simp only [L, R_mat, ite_mul, mul_ite, one_mul, zero_mul, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hDiag, Matrix.diagonal_apply]
  have hMul : L * M * R_mat * Matrix.diagonal (fun i => (c i)⁻¹) = (1 : Matrix ι ι F) := by
    rw [hSubEq, Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · exact mul_inv_cancel₀ (hc i)
    · rfl
  have hOne : Fintype.card ι = (1 : Matrix ι ι F).rank := (Matrix.rank_one (n := ι) (R := F)).symm
  rw [hOne, ← hMul]
  exact le_trans (Matrix.rank_mul_le_left _ _)
    (le_trans (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_right L M))

/-- **`Claim 7.1` of AKK '19 (`exists_balanced_subtree_card`):**
every binary tree `t` with `n ≥ 2` leaves has a proper subtree `sub` with
`⌈n / 3⌉ ≤ sub.leaves.length ≤ n - ⌈n / 3⌉` (where `⌈n / 3⌉ = (n + 2) / 3`). -/
theorem exists_balanced_subtree_card {α : Type} (t : BTree α) (h2 : 2 ≤ t.leaves.length) :
    ∃ sub, ProperSubtree sub t ∧
      (t.leaves.length + 2) / 3 ≤ sub.leaves.length ∧
      sub.leaves.length ≤ t.leaves.length - (t.leaves.length + 2) / 3 := by
  let n := t.leaves.length
  let m := (n + 2) / 3
  have hm1 : 1 ≤ m := by dsimp only [m, n]; omega
  have h3m : 3 * m ≤ n + 2 := by dsimp only [m]; omega
  have hAux : ∀ s : BTree α, m ≤ s.leaves.length → s.leaves.length ≤ n →
      (s.leaves.length ≤ n - m) ∨
      ∃ sub, ProperSubtree sub s ∧ m ≤ sub.leaves.length ∧ sub.leaves.length ≤ n - m := by
    intro s
    induction s with
    | leaf a =>
        intro hm _
        have : m = 1 := by simp [BTree.leaves] at hm; omega
        exact Or.inl (by simp [BTree.leaves]; dsimp only [m, n] at *; omega)
    | node l r ihl ihr =>
        intro hm hLe
        by_cases hOk : (BTree.node l r).leaves.length ≤ n - m
        · exact Or.inl hOk
        · right
          have hSum : l.leaves.length + r.leaves.length = (BTree.node l r).leaves.length := by
            simp [BTree.leaves]
          have hGe : n - m + 1 ≤ l.leaves.length + r.leaves.length := by omega
          by_cases hl : m ≤ l.leaves.length
          · rcases ihl hl (by omega) with hOkL | ⟨sub, hs, h1, h2'⟩
            · exact ⟨l, .left_child l r, hl, hOkL⟩
            · exact ⟨sub, .in_left hs, h1, h2'⟩
          · have hr : m ≤ r.leaves.length := by omega
            rcases ihr hr (by omega) with hOkR | ⟨sub, hs, h1, h2'⟩
            · exact ⟨r, .right_child l r, hr, hOkR⟩
            · exact ⟨sub, .in_right hs, h1, h2'⟩
  cases t with
  | leaf _ => simp [BTree.leaves] at h2
  | node l r =>
      have hSum : l.leaves.length + r.leaves.length = n := by simp [n, BTree.leaves]
      by_cases hl : m ≤ l.leaves.length
      · rcases hAux l hl (by omega) with hOkL | ⟨sub, hs, h1, h2'⟩
        · exact ⟨l, .left_child l r, hl, hOkL⟩
        · exact ⟨sub, .in_left hs, h1, h2'⟩
      · have hr : m ≤ r.leaves.length := by dsimp only [m, n] at *; omega
        rcases hAux r hr (by omega) with hOkR | ⟨sub, hs, h1, h2'⟩
        · exact ⟨r, .right_child l r, hr, hOkR⟩
        · exact ⟨sub, .in_right hs, h1, h2'⟩

/-- Unimodality bound for binomial coefficients: if `a ≤ k ≤ n - a` then
`Nat.choose n a ≤ Nat.choose n k`. -/
theorem choose_le_of_balanced {n a k : Nat} (h1 : a ≤ k) (h2 : k ≤ n - a) :
    Nat.choose n a ≤ Nat.choose n k := by
  have hStep : ∀ j, j < n / 2 → Nat.choose n j ≤ Nat.choose n (j + 1) := by
    intro j hj
    have hEq := Nat.choose_succ_right_eq n j
    have hLe : j + 1 ≤ n - j := by omega
    have hMul : (j + 1) * Nat.choose n j ≤ (j + 1) * Nat.choose n (j + 1) := by
      rw [Nat.mul_comm (j + 1) (Nat.choose n (j + 1)), hEq, Nat.mul_comm (Nat.choose n j)]
      exact Nat.mul_le_mul_right _ hLe
    exact Nat.le_of_mul_le_mul_left hMul (Nat.succ_pos j)
  have hMono : ∀ x y, x ≤ y → y ≤ n / 2 → Nat.choose n x ≤ Nat.choose n y := by
    intro x y hxy hy
    induction y with
    | zero =>
        have : x = 0 := by omega
        subst this; exact le_rfl
    | succ y' ih =>
        by_cases hEq : x = y' + 1
        · subst hEq; exact le_rfl
        · exact le_trans (ih (by omega) (by omega)) (hStep y' (by omega))
  by_cases hk : k ≤ n / 2
  · exact hMono a k h1 hk
  · have hSym : Nat.choose n k = Nat.choose n (n - k) := (Nat.choose_symm (by omega)).symm
    rw [hSym]
    exact hMono a (n - k) (by omega) (by omega)

open Classical in
/-- Socketed `n`-linear **determinant** form `det_n : (R^n)^n → R` over any `[CommRing R]`:
identical socket layout to `permSocketMap R n hn`, weighted by `Equiv.Perm.sign`. -/
noncomputable def detSocketMap (R : Type) [CommRing R] (n : Nat) (hn : 1 ≤ n) :
    SocketedMultilinearMap R (constModeTyping (Fin n) n hn) n where
  inSockets i := {i}
  outSocket := ∅
  pairwise_disjoint_in _ _ hne := Finset.disjoint_singleton.mpr hne
  disjoint_in_out _ := Finset.disjoint_empty_right _
  coeff j :=
    let f : Fin n → Fin n := fun i =>
      let v := j ⟨i, Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_singleton_self i⟩)⟩
      ⟨v.1, v.2⟩
    if h : Function.Bijective f then ((Equiv.Perm.sign (Equiv.ofBijective f h) : Int) : R) else 0

/-- Semantic verification: `detSocketMap R n hn` evaluates on the rows of any `n × n` matrix `A`
to the exact determinant `Matrix.det A`. -/
theorem evalMap_detSocketMap_eq {R : Type} [CommRing R] {n : Nat} (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) R)
    (jOut : ModePos (constModeTyping (Fin n) n hn) (detSocketMap R n hn).outSocket) :
    let X : ∀ i : Fin n, ModeTensor R (constModeTyping (Fin n) n hn) ((detSocketMap R n hn).inSockets i) :=
      fun i p => A i ⟨(p ⟨i, Finset.mem_singleton_self i⟩).1, (p ⟨i, Finset.mem_singleton_self i⟩).2⟩
    (detSocketMap R n hn).evalMap X jOut = A.det := by
  classical
  intro X
  have hInEq : (detSocketMap R n hn).inModes = Finset.univ := by
    ext i; simp [SocketedMultilinearMap.inModes, detSocketMap]
  let eIn : (Fin n → Fin n) ≃ ModePos (constModeTyping (Fin n) n hn) (detSocketMap R n hn).inModes :=
    { toFun := fun f x => f x.1
      invFun := fun p i => ⟨(p ⟨i, hInEq ▸ Finset.mem_univ i⟩).1, (p ⟨i, hInEq ▸ Finset.mem_univ i⟩).2⟩
      left_inv := fun _ => rfl
      right_inv := fun p => by funext ⟨i, hi⟩; exact Fin.ext rfl }
  unfold SocketedMultilinearMap.evalMap
  rw [← Fintype.sum_equiv eIn _ _ (fun _ => rfl)]
  have hTerm : ∀ f : Fin n → Fin n,
      (detSocketMap R n hn).coeff (gluePos (Finset.Subset.refl _) (eIn f) jOut) *
        ∏ s : Fin n, X s (resPos ((detSocketMap R n hn).inSocket_sub_inModes s) (eIn f)) =
      if Function.Bijective f then
        (if h : Function.Bijective f then
          ((Equiv.Perm.sign (Equiv.ofBijective f h) : Int) : R) * ∏ i : Fin n, A i (f i)
        else 0)
      else 0 := fun f => by
    have hMemI : ∀ i : Fin n, i ∈ (detSocketMap R n hn).allModes := fun i =>
      Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_singleton_self i⟩)
    have hG : (fun i : Fin n =>
        (⟨(gluePos (Finset.Subset.refl (detSocketMap R n hn).allModes) (eIn f) jOut
          ⟨i, hMemI i⟩).1,
          (gluePos (Finset.Subset.refl (detSocketMap R n hn).allModes) (eIn f) jOut
          ⟨i, hMemI i⟩).2⟩ : Fin n)) = f := by
      funext i
      have hi : i ∈ (detSocketMap R n hn).inModes := hInEq ▸ Finset.mem_univ i
      simp only [gluePos, hi, ↓reduceDIte, eIn, Equiv.coe_fn_mk]
      exact Fin.ext rfl
    have hP : (∏ s : Fin n, X s (resPos ((detSocketMap R n hn).inSocket_sub_inModes s) (eIn f))) =
        ∏ i : Fin n, A i (f i) :=
      Finset.prod_congr rfl fun i _ => congrArg (A i) (Fin.ext rfl)
    change (if h : Function.Bijective (fun i : Fin n =>
        (⟨(gluePos (Finset.Subset.refl (detSocketMap R n hn).allModes) (eIn f) jOut
          ⟨i, hMemI i⟩).1,
          (gluePos (Finset.Subset.refl (detSocketMap R n hn).allModes) (eIn f) jOut
          ⟨i, hMemI i⟩).2⟩ : Fin n))
        then ((Equiv.Perm.sign (Equiv.ofBijective _ h) : Int) : R) else 0) * _ = _
    rw [hG, hP]
    by_cases h : Function.Bijective f
    · simp only [h, ↓reduceIte, ↓reduceDIte]
    · simp only [h, ↓reduceIte, ↓reduceDIte, zero_mul]
  simp_rw [hTerm]
  rw [← Finset.sum_filter, ← Matrix.det_transpose A, Matrix.det_apply]
  symm
  refine Finset.sum_nbij (fun σ : Equiv.Perm (Fin n) => (σ : Fin n → Fin n))
    (fun σ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.bijective⟩)
    (fun σ₁ _ σ₂ _ h => Equiv.ext (congrFun h))
    (fun f hf => by
      have hBij : Function.Bijective f := (Finset.mem_filter.mp hf).2
      exact ⟨Equiv.ofBijective f hBij, Finset.mem_univ _, rfl⟩)
    (fun σ _ => by
      have hOf : Equiv.ofBijective (σ : Fin n → Fin n) σ.bijective = σ := by
        ext i; rfl
      simp only [Matrix.transpose_apply, σ.bijective, ↓reduceDIte, hOf, Units.smul_def, zsmul_eq_mul])

/-- Over characteristic `2`, `detSocketMap` and `permSocketMap` are literally identical! -/
theorem detSocketMap_eq_permSocketMap_of_char_two (F : Type) [Field F] [CharP F 2]
    (n : Nat) (hn : 1 ≤ n) :
    detSocketMap F n hn = permSocketMap F n hn := by
  have hNegOne : (-1 : F) = 1 := by
    have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
    have h11 : (1 : F) + 1 = 0 := by
      have : ((2 : Nat) : F) = (1 : F) + 1 := by norm_num
      rw [← this]; exact h2
    exact (eq_neg_of_add_eq_zero_left h11).symm
  have hSignOne : ∀ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : Int) : F) = 1 := fun σ => by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · rw [h]; norm_num
    · rw [h]; simp [hNegOne]
  unfold detSocketMap permSocketMap
  congr 1
  funext j
  dsimp only
  split_ifs with h
  · exact hSignOne (Equiv.ofBijective _ h)
  · rfl

/-- Shared cut-flattening rank lower bound for both `detSocketMap` and `permSocketMap`:
any cut `S ⊆ activeSockets` with `S.card = k` has `Nat.choose n k ≤ socketCutRank`. -/
private theorem det_or_perm_socketCutRank_ge {F : Type} [Field F] {n : Nat} (hn : 1 ≤ n)
    (isDet : Bool) (S : Finset (SocketId n)) :
    let A := if isDet then detSocketMap F n hn else permSocketMap F n hn
    S ⊆ A.activeSockets → Nat.choose n S.card ≤ socketCutRank A S := by
  classical
  intro A hS
  have hActEq : A.activeSockets = (Finset.univ : Finset (Fin n)).image Option.some := by
    ext id; cases id with
    | none =>
        cases isDet <;>
          simp [A, SocketedMultilinearMap.mem_activeSockets, SocketedMultilinearMap.socketModes,
            detSocketMap, permSocketMap]
    | some i =>
        cases isDet <;>
          simp [A, SocketedMultilinearMap.mem_activeSockets, SocketedMultilinearMap.socketModes,
            detSocketMap, permSocketMap]
  let S_in : Finset (Fin n) := Finset.univ.filter fun i => some i ∈ S
  have hSImg : S = S_in.image Option.some := by
    ext id; cases id with
    | none =>
        simp only [Finset.mem_image, reduceCtorEq, and_false, exists_false, iff_false]
        intro h; have h1 := hActEq ▸ hS h; simp at h1
    | some i => simp [S_in]
  have hCardS : S_in.card = S.card := by
    rw [hSImg, Finset.card_image_of_injective _ (Option.some_injective _)]
  have hCardSc : (Finset.univ \ S_in).card = n - S.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hCardS]
  have hER : S.biUnion A.socketModes = S_in := by
    rw [hSImg]; ext i
    cases isDet <;> simp [A, SocketedMultilinearMap.socketModes, detSocketMap, permSocketMap]
  have hEC : (A.activeSockets \ S).biUnion A.socketModes = Finset.univ \ S_in := by
    rw [hActEq, hSImg, ← Finset.image_sdiff _ _ (Option.some_injective _)]
    ext i
    cases isDet <;> simp [A, SocketedMultilinearMap.socketModes, detSocketMap, permSocketMap]
  let k := S.card
  let ι := { U : Finset (Fin n) // U ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)) }
  have hCardι : Fintype.card ι = Nat.choose n k := by
    rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  let eS : Fin k ≃o S_in := S_in.orderIsoOfFin hCardS
  let eSc : Fin (n - k) ≃o (Finset.univ \ S_in : Finset (Fin n)) :=
    (Finset.univ \ S_in).orderIsoOfFin hCardSc
  let fRow : ι → ModePos (constModeTyping (Fin n) n hn) (S.biUnion A.socketModes) :=
    fun U e =>
      have heS : e.1 ∈ S_in := hER ▸ e.2
      have hUC : U.1.card = k := (Finset.mem_powersetCard.mp U.2).2
      let eU : Fin k ≃o U.1 := U.1.orderIsoOfFin hUC
      (eU (eS.symm ⟨e.1, heS⟩)).1
  let gCol : ι → ModePos (constModeTyping (Fin n) n hn) ((A.activeSockets \ S).biUnion A.socketModes) :=
    fun U e =>
      have heSc : e.1 ∈ Finset.univ \ S_in := hEC ▸ e.2
      have hUcC : (Finset.univ \ U.1).card = n - k := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
          (Finset.mem_powersetCard.mp U.2).2]
      let eUc : Fin (n - k) ≃o (Finset.univ \ U.1 : Finset (Fin n)) :=
        (Finset.univ \ U.1).orderIsoOfFin hUcC
      (eUc (eSc.symm ⟨e.1, heSc⟩)).1
  let mapOf : ι → ι → Fin n → Fin n := fun U₁ U₂ i =>
    if hi : i ∈ S_in then
      (U₁.1.orderIsoOfFin (Finset.mem_powersetCard.mp U₁.2).2 (eS.symm ⟨i, hi⟩)).1
    else
      ((Finset.univ \ U₂.1).orderIsoOfFin (by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
            (Finset.mem_powersetCard.mp U₂.2).2])
        (eSc.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩)).1
  have hBijSelf : ∀ U : ι, Function.Bijective (mapOf U U) := fun U => by
    have hUC : U.1.card = k := (Finset.mem_powersetCard.mp U.2).2
    have hUcC : (Finset.univ \ U.1).card = n - k := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hUC]
    refine (Finite.injective_iff_bijective).mp fun i₁ i₂ hEq => ?_
    dsimp only [mapOf] at hEq
    by_cases h1 : i₁ ∈ S_in <;> by_cases h2 : i₂ ∈ S_in
    · simp only [h1, h2, ↓reduceDIte] at hEq
      have hSub := Subtype.ext hEq
      have hS1 := (U.1.orderIsoOfFin hUC).injective hSub
      exact congrArg Subtype.val (eS.symm.injective hS1)
    · simp only [h1, h2, ↓reduceDIte] at hEq
      have hm1 := (U.1.orderIsoOfFin hUC (eS.symm ⟨i₁, h1⟩)).2
      have hm2 := ((Finset.univ \ U.1).orderIsoOfFin hUcC
        (eSc.symm ⟨i₂, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i₂, h2⟩⟩)).2
      exact False.elim ((Finset.mem_sdiff.mp (hEq ▸ hm2)).2 hm1)
    · simp only [h1, h2, ↓reduceDIte] at hEq
      have hm1 := ((Finset.univ \ U.1).orderIsoOfFin hUcC
        (eSc.symm ⟨i₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i₁, h1⟩⟩)).2
      have hm2 := (U.1.orderIsoOfFin hUC (eS.symm ⟨i₂, h2⟩)).2
      exact False.elim ((Finset.mem_sdiff.mp (hEq ▸ hm1)).2 hm2)
    · simp only [h1, h2, ↓reduceDIte] at hEq
      have hSub := Subtype.ext hEq
      have hS1 := ((Finset.univ \ U.1).orderIsoOfFin hUcC).injective hSub
      exact congrArg Subtype.val (eSc.symm.injective hS1)
  have hNotBijNe : ∀ U₁ U₂ : ι, U₁ ≠ U₂ → ¬ Function.Bijective (mapOf U₁ U₂) := fun U₁ U₂ hne hBij => by
    have hNeSet : U₁.1 ≠ U₂.1 := fun h => hne (Subtype.ext h)
    have hNotSub : ¬ U₁.1 ⊆ U₂.1 := fun hSub => hNeSet
      (Finset.eq_of_subset_of_card_le hSub (by
        rw [(Finset.mem_powersetCard.mp U₁.2).2, (Finset.mem_powersetCard.mp U₂.2).2]))
    obtain ⟨x, hx1, hx2⟩ := Finset.not_subset.mp hNotSub
    let eU1 := U₁.1.orderIsoOfFin (Finset.mem_powersetCard.mp U₁.2).2
    let eUc2 := (Finset.univ \ U₂.1).orderIsoOfFin (by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
        (Finset.mem_powersetCard.mp U₂.2).2])
    let i₁ : Fin n := (eS (eU1.symm ⟨x, hx1⟩)).1
    let i₂ : Fin n := (eSc (eUc2.symm ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx2⟩⟩)).1
    have hi1 : i₁ ∈ S_in := (eS _).2
    have hi2 : i₂ ∉ S_in := (Finset.mem_sdiff.mp (eSc _).2).2
    have hNeI : i₁ ≠ i₂ := fun h => hi2 (h ▸ hi1)
    have hVal1 : mapOf U₁ U₂ i₁ = x := by
      dsimp only [mapOf]; simp only [hi1, ↓reduceDIte]
      have h1 : (⟨i₁, hi1⟩ : S_in) = eS (eU1.symm ⟨x, hx1⟩) := Subtype.ext rfl
      rw [h1, OrderIso.symm_apply_apply, OrderIso.apply_symm_apply]
    have hVal2 : mapOf U₁ U₂ i₂ = x := by
      dsimp only [mapOf]; simp only [hi2, ↓reduceDIte]
      have h2 : (⟨i₂, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i₂, hi2⟩⟩ : (Finset.univ \ S_in : Finset (Fin n))) =
          eSc (eUc2.symm ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx2⟩⟩) := Subtype.ext rfl
      rw [h2, OrderIso.symm_apply_apply, OrderIso.apply_symm_apply]
    exact hNeI (hBij.1 (hVal1.trans hVal2.symm))
  let diagVal : ι → F := fun U =>
    if isDet then ((Equiv.Perm.sign (Equiv.ofBijective (mapOf U U) (hBijSelf U)) : Int) : F)
    else 1
  have hDiagNZ : ∀ U : ι, diagVal U ≠ 0 := fun U => by
    dsimp only [diagVal]
    cases isDet
    · simp
    · simp only [↓reduceIte]
      rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.ofBijective (mapOf U U) (hBijSelf U))) with h | h
      · rw [h]; norm_num
      · rw [h]; simp
  have hMemA : ∀ i : Fin n, i ∈ A.allModes := fun i => by
    cases isDet <;>
      simp [A, SocketedMultilinearMap.allModes, SocketedMultilinearMap.inModes,
        detSocketMap, permSocketMap]
  have hCoeffA : ∀ p : ModePos (constModeTyping (Fin n) n hn) A.allModes,
      A.coeff p =
        if isDet then
          (if h : Function.Bijective (fun i : Fin n => (⟨(p ⟨i, hMemA i⟩).1, (p ⟨i, hMemA i⟩).2⟩ : Fin n))
           then ((Equiv.Perm.sign (Equiv.ofBijective _ h) : Int) : F) else 0)
        else
          (if Function.Bijective (fun i : Fin n => (⟨(p ⟨i, hMemA i⟩).1, (p ⟨i, hMemA i⟩).2⟩ : Fin n))
           then 1 else 0) := fun p => by
    cases isDet <;> rfl
  have hEntry : ∀ U₁ U₂ : ι,
      socketCutFlattening A S (fRow U₁) (gCol U₂) = if U₁ = U₂ then diagVal U₁ else 0 := by
    intro U₁ U₂
    let jPos := gluePos (A.allModes_sub_cut_union S) (fRow U₁) (gCol U₂)
    have hMapEq : (fun i : Fin n =>
        (⟨(jPos ⟨i, hMemA i⟩).1, (jPos ⟨i, hMemA i⟩).2⟩ : Fin n)) = mapOf U₁ U₂ := by
      funext i
      dsimp only [jPos, gluePos, mapOf]
      by_cases hi : i ∈ S_in
      · have hiR : i ∈ S.biUnion A.socketModes := hER.symm ▸ hi
        simp only [hi, hiR, ↓reduceDIte, fRow]
      · have hiNR : i ∉ S.biUnion A.socketModes := fun h => hi (hER ▸ h)
        simp only [hi, hiNR, ↓reduceDIte, gCol]
    change A.coeff jPos = if U₁ = U₂ then diagVal U₁ else 0
    rw [hCoeffA jPos, hMapEq]
    by_cases hEq : U₁ = U₂
    · subst hEq
      have hB : Function.Bijective (mapOf U₁ U₁) := hBijSelf U₁
      cases isDet <;> simp only [diagVal, hB, ↓reduceIte, ↓reduceDIte, Bool.false_eq_true]
    · have hNB : ¬Function.Bijective (mapOf U₁ U₂) := hNotBijNe U₁ U₂ hEq
      cases isDet <;> simp only [hEq, hNB, ↓reduceIte, ↓reduceDIte, Bool.false_eq_true]
  rw [← hCardι]
  exact matrix_rank_ge_of_diag_submatrix (socketCutFlattening A S) fRow gCol diagVal hDiagNZ hEntry

/-- **`Lemma 7.2` (Determinant, All Fields `[Field F]` incl. `char = 2`):**
for every `n ≥ 2` and every field `F`,
`Nat.choose n ((n + 2) / 3) ≤ socketWidth (detSocketMap F n hn) _ ≤ (detSocketMap F n hn).mapCost`. -/
theorem detSocketMap_socketWidth_and_mapCost_ge (F : Type) [Field F] {n : Nat} (hn2 : 2 ≤ n) :
    let hn : 1 ≤ n := by omega
    let A := detSocketMap F n hn
    have hNum : A.numSockets = n :=
      A.numSockets_eq_of_form rfl (fun i => ⟨i, Finset.mem_singleton_self i⟩)
    have hNE : A.activeSockets.Nonempty := Finset.card_pos.mp (by rw [A.activeSockets_card, hNum]; omega)
    Nat.choose n ((n + 2) / 3) ≤ socketWidth A hNE ∧
      socketWidth A hNE ≤ A.mapCost := by
  intro hn A hNum hNE
  refine ⟨le_socketWidth_of_forall_tree A hNE _ fun T => ?_,
    socketWidth_le_mapCost A (by rw [hNum]; exact hn2)⟩
  have hLen : T.tree.leaves.length = n := by
    have h1 := List.toFinset_card_of_nodup T.leaves_nodup
    rw [T.leaves_eq_active, A.activeSockets_card, hNum] at h1
    exact h1.symm
  obtain ⟨sub, hSub, hLo, hHi⟩ := exists_balanced_subtree_card T.tree (by rw [hLen]; exact hn2)
  rw [hLen] at hLo hHi
  have hSubNd : sub.leaves.Nodup := by
    have hAux : ∀ {t₁ t₂ : BTree (SocketId n)}, ProperSubtree t₁ t₂ → t₂.leaves.Nodup → t₁.leaves.Nodup := by
      intro t₁ t₂ hp hnd
      induction hp with
      | left_child _ _ => exact (List.nodup_append.mp hnd).1
      | right_child _ _ => exact (List.nodup_append.mp hnd).2.1
      | in_left _ ihp => exact ihp (List.nodup_append.mp hnd).1
      | in_right _ ihp => exact ihp (List.nodup_append.mp hnd).2.1
    exact hAux hSub T.leaves_nodup
  have hCardSub : sub.leaves.toFinset.card = sub.leaves.length :=
    List.toFinset_card_of_nodup hSubNd
  have hSubAct : sub.leaves.toFinset ⊆ A.activeSockets := by
    rw [← T.leaves_eq_active]
    intro x hx; exact List.mem_toFinset.mpr (hSub.leaves_subset x (List.mem_toFinset.mp hx))
  have hRank := det_or_perm_socketCutRank_ge (F := F) hn true sub.leaves.toFinset hSubAct
  exact le_trans (choose_le_of_balanced hLo hHi)
    (le_trans (hCardSub ▸ hRank) (socketCutRank_le_socketCutMaxRank A hSub))

/-- **`Lemma 7.2` (Permanent, All Fields `[Field F]` incl. `char = 2`):**
for every `n ≥ 2` and every field `F`,
`Nat.choose n ((n + 2) / 3) ≤ socketWidth (permSocketMap F n hn) _ ≤ (permSocketMap F n hn).mapCost`. -/
theorem permSocketMap_socketWidth_and_mapCost_ge (F : Type) [Field F] {n : Nat} (hn2 : 2 ≤ n) :
    let hn : 1 ≤ n := by omega
    let A := permSocketMap F n hn
    have hNum : A.numSockets = n :=
      A.numSockets_eq_of_form rfl (fun i => ⟨i, Finset.mem_singleton_self i⟩)
    have hNE : A.activeSockets.Nonempty := Finset.card_pos.mp (by rw [A.activeSockets_card, hNum]; omega)
    Nat.choose n ((n + 2) / 3) ≤ socketWidth A hNE ∧
      socketWidth A hNE ≤ A.mapCost := by
  intro hn A hNum hNE
  refine ⟨le_socketWidth_of_forall_tree A hNE _ fun T => ?_,
    socketWidth_le_mapCost A (by rw [hNum]; exact hn2)⟩
  have hLen : T.tree.leaves.length = n := by
    have h1 := List.toFinset_card_of_nodup T.leaves_nodup
    rw [T.leaves_eq_active, A.activeSockets_card, hNum] at h1
    exact h1.symm
  obtain ⟨sub, hSub, hLo, hHi⟩ := exists_balanced_subtree_card T.tree (by rw [hLen]; exact hn2)
  rw [hLen] at hLo hHi
  have hSubNd : sub.leaves.Nodup := by
    have hAux : ∀ {t₁ t₂ : BTree (SocketId n)}, ProperSubtree t₁ t₂ → t₂.leaves.Nodup → t₁.leaves.Nodup := by
      intro t₁ t₂ hp hnd
      induction hp with
      | left_child _ _ => exact (List.nodup_append.mp hnd).1
      | right_child _ _ => exact (List.nodup_append.mp hnd).2.1
      | in_left _ ihp => exact ihp (List.nodup_append.mp hnd).1
      | in_right _ ihp => exact ihp (List.nodup_append.mp hnd).2.1
    exact hAux hSub T.leaves_nodup
  have hCardSub : sub.leaves.toFinset.card = sub.leaves.length :=
    List.toFinset_card_of_nodup hSubNd
  have hSubAct : sub.leaves.toFinset ⊆ A.activeSockets := by
    rw [← T.leaves_eq_active]
    intro x hx; exact List.mem_toFinset.mpr (hSub.leaves_subset x (List.mem_toFinset.mp hx))
  have hRank := det_or_perm_socketCutRank_ge (F := F) hn false sub.leaves.toFinset hSubAct
  exact le_trans (choose_le_of_balanced hLo hHi)
    (le_trans (hCardSub ▸ hRank) (socketCutRank_le_socketCutMaxRank A hSub))

/-! ## Section 3: Homomorphism Forms (`Claim 7.3`, `Lemma 7.4`), `bw(K_v)`, & `Lemma 7.5` -/

/-- **`Claim 7.3` of AKK '19 (`homCountMap_socketCutRank_ge`):**
for any finite hypergraph `P`, any `n ≥ 1`, any field `[Field F]`, and any list of hyperedges
`es : List (Fin P.numE)` (inducing socket subset `S = es.toFinset.image some`),
`n ^ cutOrder P es ≤ socketCutRank (homCountMap F P n hn) S`. -/
theorem homCountMap_socketCutRank_ge {F : Type} [Field F] (P : FiniteHypergraph)
    {n : Nat} (hn : 1 ≤ n)
    (hNonEmptyE : ∀ e : Fin P.numE, ∃ v : Fin P.numV, P.inc e v = true)
    (es : List (Fin P.numE)) :
    let A := homCountMap F P n hn
    let S : Finset (SocketId P.numE) := es.toFinset.image Option.some
    n ^ cutOrder P es ≤ socketCutRank A S := by
  classical
  intro A S
  have hActEq : A.activeSockets = (Finset.univ : Finset (Fin P.numE)).image Option.some := by
    ext id; cases id with
    | none =>
        simp [A, SocketedMultilinearMap.mem_activeSockets, SocketedMultilinearMap.socketModes,
          homCountMap]
    | some e =>
        obtain ⟨v, hv⟩ := hNonEmptyE e
        exact iff_of_true
          ((A.mem_activeSockets (some e)).mpr ⟨(e, v), (mem_homEdgeSocket P e (e, v)).mpr ⟨rfl, hv⟩⟩)
          (Finset.mem_image_of_mem Option.some (Finset.mem_univ e))
  have hER : S.biUnion A.socketModes =
      Finset.univ.filter fun p : Fin P.numE × Fin P.numV => p.1 ∈ es ∧ P.inc p.1 p.2 = true := by
    ext ⟨e, v⟩
    simp only [S, Finset.mem_biUnion, Finset.mem_image, List.mem_toFinset, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨e', he', rfl⟩, hMem⟩
      obtain ⟨rfl, hv⟩ := (mem_homEdgeSocket P e' (e, v)).mp hMem
      exact ⟨he', hv⟩
    · rintro ⟨he, hv⟩
      exact ⟨some e, ⟨e, he, rfl⟩, (mem_homEdgeSocket P e (e, v)).mpr ⟨rfl, hv⟩⟩
  have hEC : (A.activeSockets \ S).biUnion A.socketModes =
      Finset.univ.filter fun p : Fin P.numE × Fin P.numV => p.1 ∉ es ∧ P.inc p.1 p.2 = true := by
    rw [hActEq, show S = es.toFinset.image Option.some from rfl,
      ← Finset.image_sdiff _ _ (Option.some_injective _)]
    ext ⟨e, v⟩
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and,
      List.mem_toFinset, Finset.mem_filter]
    constructor
    · rintro ⟨_, ⟨e', he', rfl⟩, hMem⟩
      obtain ⟨rfl, hv⟩ := (mem_homEdgeSocket P e' (e, v)).mp hMem
      exact ⟨he', hv⟩
    · rintro ⟨he, hv⟩
      exact ⟨some e, ⟨e, he, rfl⟩, (mem_homEdgeSocket P e (e, v)).mpr ⟨rfl, hv⟩⟩
  let B : Finset (Fin P.numV) := (cutBoundary P es).toFinset
  have hBCard : B.card = cutOrder P es := by
    dsimp only [B, cutOrder, cutBoundary, cutBoundaryPred]
    exact List.toFinset_card_of_nodup (canonSubset_nodup _ _)
  let ι := B → Fin n
  have hCardι : Fintype.card ι = n ^ cutOrder P es := by
    rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, hBCard]
  let fRow : ι → ModePos (homModeTyping P n hn) (S.biUnion A.socketModes) :=
    fun σ p => if hv : p.1.2 ∈ B then σ ⟨p.1.2, hv⟩ else ⟨0, hn⟩
  let gCol : ι → ModePos (homModeTyping P n hn) ((A.activeSockets \ S).biUnion A.socketModes) :=
    fun σ p => if hv : p.1.2 ∈ B then σ ⟨p.1.2, hv⟩ else ⟨0, hn⟩
  have hDiag : ∀ σ₁ σ₂ : ι,
      socketCutFlattening A S (fRow σ₁) (gCol σ₂) = if σ₁ = σ₂ then (1 : F) else 0 := by
    intro σ₁ σ₂
    change (if ∀ p₁ p₂ : A.allModes, p₁.1.2 = p₂.1.2 →
        (gluePos (A.allModes_sub_cut_union S) (fRow σ₁) (gCol σ₂) p₁).1 =
        (gluePos (A.allModes_sub_cut_union S) (fRow σ₁) (gCol σ₂) p₂).1
      then (1 : F) else 0) = if σ₁ = σ₂ then (1 : F) else 0
    refine if_congr ⟨fun hAll => ?_, fun hEq => ?_⟩ rfl rfl
    · funext ⟨v, hvB⟩
      obtain ⟨⟨e₁, he1, hi1⟩, ⟨e₂, he2, hi2⟩⟩ :=
        (mem_cutBoundary_iff P es v).mp (List.mem_toFinset.mp hvB)
      have hp1All : (e₁, v) ∈ A.allModes :=
        Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e₁, Finset.mem_univ _,
          (mem_homEdgeSocket P e₁ (e₁, v)).mpr ⟨rfl, hi1⟩⟩)
      have hp2All : (e₂, v) ∈ A.allModes :=
        Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e₂, Finset.mem_univ _,
          (mem_homEdgeSocket P e₂ (e₂, v)).mpr ⟨rfl, hi2⟩⟩)
      have h12 := hAll ⟨(e₁, v), hp1All⟩ ⟨(e₂, v), hp2All⟩ rfl
      have hp1R : (e₁, v) ∈ S.biUnion A.socketModes :=
        hER.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, he1, hi1⟩
      have hp2NR : (e₂, v) ∉ S.biUnion A.socketModes := by
        rw [hER]; simp [he2]
      simp only [gluePos, hp1R, hp2NR, ↓reduceDIte, fRow, gCol, hvB] at h12
      exact Fin.ext h12
    · subst hEq
      intro p₁ p₂ hSameV
      have hVal : ∀ (p : A.allModes),
          gluePos (A.allModes_sub_cut_union S) (fRow σ₁) (gCol σ₁) p =
            if hv : p.1.2 ∈ B then σ₁ ⟨p.1.2, hv⟩ else ⟨0, hn⟩ := fun p => by
        by_cases hp : p.1 ∈ S.biUnion A.socketModes
        · by_cases hv : p.1.2 ∈ B <;> simp only [gluePos, hp, ↓reduceDIte, fRow, hv] <;>
            exact Fin.ext rfl
        · by_cases hv : p.1.2 ∈ B <;> simp only [gluePos, hp, ↓reduceDIte, gCol, hv] <;>
            exact Fin.ext rfl
      rw [hVal p₁, hVal p₂]
      by_cases hv1 : p₁.1.2 ∈ B
      · have hv2 : p₂.1.2 ∈ B := hSameV ▸ hv1
        simp only [hv1, hv2, ↓reduceDIte]
        have hSubEq : (⟨p₁.1.2, hv1⟩ : B) = ⟨p₂.1.2, hv2⟩ := Subtype.ext hSameV
        rw [hSubEq]
      · have hv2 : p₂.1.2 ∉ B := hSameV ▸ hv1
        simp only [hv1, hv2, ↓reduceDIte]
  rw [← hCardι]
  exact matrix_rank_ge_of_diag_submatrix (socketCutFlattening A S) fRow gCol (fun _ => 1)
    (fun _ => one_ne_zero) hDiag

/-- **`Lemma 7.4` of AKK '19 (`[AKK19-E3]`-Repaired):**
for every finite hypergraph `P` with at least two non-empty hyperedges (`2 ≤ P.numE`,
`∀ e, ∃ v, P.inc e v = true`), every `n ≥ 1`, and every field `[Field F]`,
`n ^ branchWidth P ≤ socketWidth (homCountMap F P n hn) _ ≤ (homCountMap F P n hn).mapCost`. -/
theorem homCountMap_socketWidth_and_mapCost_ge {F : Type} [Field F] (P : FiniteHypergraph)
    {n : Nat} (hn : 1 ≤ n) (hE2 : 2 ≤ P.numE)
    (hNonEmptyE : ∀ e : Fin P.numE, ∃ v : Fin P.numV, P.inc e v = true) :
    let A := homCountMap F P n hn
    have hNum : A.numSockets = P.numE :=
      A.numSockets_eq_of_form rfl (fun e =>
        let ⟨v, hv⟩ := hNonEmptyE e; ⟨(e, v), (mem_homEdgeSocket P e _).mpr ⟨rfl, hv⟩⟩)
    have hNE : A.activeSockets.Nonempty :=
      Finset.card_pos.mp (by rw [A.activeSockets_card, hNum]; omega)
    n ^ branchWidth P ≤ socketWidth A hNE ∧
      socketWidth A hNE ≤ A.mapCost := by
  classical
  intro A hNum hNE
  refine ⟨le_socketWidth_of_forall_tree A hNE _ fun T => ?_,
    socketWidth_le_mapCost A (by rw [hNum]; exact hE2)⟩
  have hActEq : A.activeSockets = (Finset.univ : Finset (Fin P.numE)).image Option.some := by
    ext id; cases id with
    | none =>
        simp [A, SocketedMultilinearMap.mem_activeSockets, SocketedMultilinearMap.socketModes,
          homCountMap]
    | some e =>
        obtain ⟨v, hv⟩ := hNonEmptyE e
        exact iff_of_true
          ((A.mem_activeSockets (some e)).mpr ⟨(e, v), (mem_homEdgeSocket P e (e, v)).mpr ⟨rfl, hv⟩⟩)
          (Finset.mem_image_of_mem Option.some (Finset.mem_univ e))
  let e0 : Fin P.numE := ⟨0, by omega⟩
  let toEdge : SocketId P.numE → Fin P.numE := fun id => id.getD e0
  have hAllSome : ∀ x ∈ T.tree.leaves, ∃ e : Fin P.numE, x = some e := fun x hx => by
    have hIn : x ∈ A.activeSockets := T.leaves_eq_active ▸ List.mem_toFinset.mpr hx
    rw [hActEq] at hIn
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hIn
    exact ⟨e, rfl⟩
  let tE : BTree (Fin P.numE) := btreeMap toEdge T.tree
  let bd : BranchDecomp P :=
    { tree := some tE
      empty_iff := ⟨fun h => (Option.some_ne_none _ h).elim, fun h0 => by omega⟩
      leaves_nodup := by
        dsimp only [tE]; rw [btreeMap_leaves]
        refine (List.nodup_map_iff_inj_on T.leaves_nodup).mpr fun a ha b hb hEq => ?_
        obtain ⟨ea, rfl⟩ := hAllSome a ha
        obtain ⟨eb, rfl⟩ := hAllSome b hb
        simp only [toEdge, Option.getD_some] at hEq
        rw [hEq]
      leaves_cover := fun e => by
        dsimp only [tE]; rw [btreeMap_leaves]
        have hIn : some e ∈ T.tree.leaves :=
          List.mem_toFinset.mp (T.leaves_eq_active.symm ▸ hActEq.symm ▸
            Finset.mem_image_of_mem _ (Finset.mem_univ e))
        exact List.mem_map.mpr ⟨some e, hIn, rfl⟩ }
  have hBwLe : branchWidth P ≤ bd.width := branchWidth_le_of_hasBranchWidth ⟨bd, le_rfl⟩
  have hPowMax : ∀ x y : Nat, n ^ max x y ≤ max (n ^ x) (n ^ y) := fun x y => by
    rcases le_total x y with h | h
    · rw [max_eq_right h]; exact le_max_right _ _
    · rw [max_eq_left h]; exact le_max_left _ _
  have hImgSome : ∀ sub : BTree (SocketId P.numE),
      (∀ x ∈ sub.leaves, ∃ e : Fin P.numE, x = some e) →
      (btreeMap toEdge sub).leaves.toFinset.image Option.some = sub.leaves.toFinset := by
    intro sub hSubSome
    rw [btreeMap_leaves, List.toFinset_map]
    ext x; simp only [Finset.mem_image, List.mem_toFinset]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      obtain ⟨ey, rfl⟩ := hSubSome y hy
      simpa [toEdge] using hy
    · intro hx
      obtain ⟨ex, rfl⟩ := hSubSome x hx
      exact ⟨ex, ⟨some ex, hx, rfl⟩, rfl⟩
  have hTreeLe : ∀ u : BTree (SocketId P.numE),
      (∀ x ∈ u.leaves, ∃ e : Fin P.numE, x = some e) →
      (btreeMap toEdge u).internalOrder P = 0 ∨
      n ^ (btreeMap toEdge u).internalOrder P ≤ u.socketCutMaxRank A := by
    intro u
    induction u with
    | leaf a => intro _; exact Or.inl rfl
    | node l r ihl ihr =>
        intro hSome
        right
        have hSomeL : ∀ x ∈ l.leaves, ∃ e : Fin P.numE, x = some e :=
          fun x hx => hSome x (List.mem_append_left _ hx)
        have hSomeR : ∀ x ∈ r.leaves, ∃ e : Fin P.numE, x = some e :=
          fun x hx => hSome x (List.mem_append_right _ hx)
        have hCutL : n ^ cutOrder P (btreeMap toEdge l).leaves ≤
            socketCutRank A l.leaves.toFinset := by
          have h1 := homCountMap_socketCutRank_ge (F := F) P hn hNonEmptyE (btreeMap toEdge l).leaves
          rwa [hImgSome l hSomeL] at h1
        have hCutR : n ^ cutOrder P (btreeMap toEdge r).leaves ≤
            socketCutRank A r.leaves.toFinset := by
          have h1 := homCountMap_socketCutRank_ge (F := F) P hn hNonEmptyE (btreeMap toEdge r).leaves
          rwa [hImgSome r hSomeR] at h1
        have hSubL : n ^ (btreeMap toEdge l).internalOrder P ≤
            max (socketCutRank A l.leaves.toFinset) (l.socketCutMaxRank A) := by
          rcases ihl hSomeL with h0 | hLe
          · rw [h0, Nat.pow_zero]
            exact le_trans (Nat.one_le_pow _ _ hn) (le_trans hCutL (le_max_left _ _))
          · exact le_trans hLe (le_max_right _ _)
        have hSubR : n ^ (btreeMap toEdge r).internalOrder P ≤
            max (socketCutRank A r.leaves.toFinset) (r.socketCutMaxRank A) := by
          rcases ihr hSomeR with h0 | hLe
          · rw [h0, Nat.pow_zero]
            exact le_trans (Nat.one_le_pow _ _ hn) (le_trans hCutR (le_max_left _ _))
          · exact le_trans hLe (le_max_right _ _)
        dsimp only [btreeMap, BTree.internalOrder, BTree.socketCutMaxRank]
        refine le_trans (hPowMax _ _) (max_le (le_trans hCutL (le_max_left _ _)) ?_)
        refine le_trans (hPowMax _ _) (max_le
          (le_trans hCutR (le_trans (le_max_left _ _) (le_max_right _ _))) ?_)
        refine le_trans (hPowMax _ _) (max_le ?_ ?_)
        · exact le_trans hSubL (max_le (le_max_left _ _)
            (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
        · exact le_trans hSubR (max_le
            (le_trans (le_max_left _ _) (le_max_right _ _))
            (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
  have hNonLeaf : ∃ l r, T.tree = .node l r := by
    cases hEq : T.tree with
    | leaf a =>
        have hC : T.tree.leaves.toFinset.card = 1 := by simp [hEq, BTree.leaves]
        rw [T.leaves_eq_active, A.activeSockets_card, hNum] at hC; omega
    | node l r => exact ⟨l, r, rfl⟩
  have hOrdLe : n ^ bd.width ≤ T.width := by
    change n ^ tE.internalOrder P ≤ T.tree.socketCutMaxRank A
    rcases hTreeLe T.tree hAllSome with h0 | hLe
    · obtain ⟨l, r, hEq⟩ := hNonLeaf
      rw [h0, Nat.pow_zero, hEq]
      have hSomeL : ∀ x ∈ l.leaves, ∃ e : Fin P.numE, x = some e :=
        fun x hx => hAllSome x (hEq ▸ List.mem_append_left _ hx)
      have hCutL : n ^ cutOrder P (btreeMap toEdge l).leaves ≤
          socketCutRank A l.leaves.toFinset := by
        have h1 := homCountMap_socketCutRank_ge (F := F) P hn hNonEmptyE (btreeMap toEdge l).leaves
        rwa [hImgSome l hSomeL] at h1
      dsimp only [BTree.socketCutMaxRank]
      exact le_trans (Nat.one_le_pow _ _ hn) (le_trans hCutL (le_max_left _ _))
    · exact hLe
  exact le_trans (Nat.pow_le_pow_right hn hBwLe) hOrdLe

/-- **`[AKK19-E3]` Direct `P.numE = 1` Discharge (`homCountMap_mapCost_eq_of_numE_one`):**
when `P.numE = 1`, `branchWidth P = 0` (`n^0 = 1`) and `Theorem 1.4` does not apply, yet
`mapCost_linearForm_eq_vol` directly pins `(homCountMap R P n hn).mapCost = n ^ |e_0|`. -/
theorem homCountMap_mapCost_eq_of_numE_one {R : Type} [CommRing R] (P : FiniteHypergraph)
    {n : Nat} (hn : 1 ≤ n) (hE1 : P.numE = 1) :
    (homCountMap R P n hn).mapCost = n ^ (P.incVerts ⟨0, by omega⟩).length := by
  have hEq : (homCountMap R P n hn).mapCost =
      (homModeTyping P n hn).modeVol (homEdgeSocket P ⟨0, by omega⟩) := by
    cases P with
    | mk numV numE inc =>
        dsimp only at hE1 ⊢
        subst hE1
        exact (homCountMap R ⟨numV, 1, inc⟩ n hn).mapCost_linearForm_eq_vol rfl
  rw [hEq, homEdgeSocket_modeVol]

/-! ### Exact `bw(K_v) = (2 * v + 2) / 3` (`v ≥ 3`) & `Lemma 7.5` (`bw(C([v], k)) = v`) -/

/-- Set of vertices of `H` touched by at least one hyperedge in list `es`. -/
def coveredVerts (H : FiniteHypergraph) (es : List (Fin H.numE)) : Finset (Fin H.numV) :=
  Finset.univ.filter fun v => ∃ e ∈ es, H.inc e v = true

/-- Every vertex in `coveredVerts H A ∩ coveredVerts H B` belongs to `cutBoundary H A` whenever `B`
is disjoint from `A`. -/
private theorem mem_cutBoundary_of_covered_disj (H : FiniteHypergraph)
    {A B : List (Fin H.numE)} (hDisj : ∀ e ∈ A, e ∉ B) {v : Fin H.numV}
    (hvA : v ∈ coveredVerts H A) (hvB : v ∈ coveredVerts H B) :
    v ∈ (cutBoundary H A).toFinset := by
  obtain ⟨e₁, he1, hi1⟩ := (Finset.mem_filter.mp hvA).2
  obtain ⟨e₂, he2, hi2⟩ := (Finset.mem_filter.mp hvB).2
  have he2NA : e₂ ∉ A := fun h => hDisj e₂ h he2
  exact List.mem_toFinset.mpr ((mem_cutBoundary_iff H A v).mpr ⟨⟨e₁, he1, hi1⟩, ⟨e₂, he2NA, hi2⟩⟩)

/-- **Shared Tree-Orientation Dichotomy (`branchDecomp_both_cover_or_three_noncover`):**
for any hypergraph `H` whose single edges never cover all vertices (`∀ e, coveredVerts H [e] ≠ univ`)
and whose every bipartition `(A, E \ A)` covers `univ` on at least one side, EVERY branch
decomposition `bd : BranchDecomp H` (`H.numE ≥ 2`) either:
- has an edge with `cutOrder = H.numV` (both sides cover `univ`), OR
- has an internal degree-3 partition `E = A₁ ⊔ A₂ ⊔ A₃` with `coveredVerts H A_i ≠ univ` and
  `(coveredVerts H A_i).card ≤ bd.width` for all `i ∈ {1, 2, 3}`! -/
private theorem branchDecomp_both_cover_or_three_noncover (H : FiniteHypergraph)
    (hE2 : 2 ≤ H.numE)
    (hSingle : ∀ e : Fin H.numE, coveredVerts H [e] ≠ Finset.univ)
    (hBip : ∀ A : List (Fin H.numE),
      coveredVerts H A = Finset.univ ∨
      coveredVerts H ((List.finRange H.numE).filter fun e => decide (e ∉ A)) = Finset.univ)
    (bd : BranchDecomp H) :
    H.numV ≤ bd.width ∨
    ∃ (A₁ A₂ A₃ : List (Fin H.numE)),
      (∀ e : Fin H.numE, e ∈ A₁ ∨ e ∈ A₂ ∨ e ∈ A₃) ∧
      coveredVerts H A₁ ≠ Finset.univ ∧
      coveredVerts H A₂ ≠ Finset.univ ∧
      coveredVerts H A₃ ≠ Finset.univ ∧
      (coveredVerts H A₁).card ≤ bd.width ∧
      (coveredVerts H A₂).card ≤ bd.width ∧
      (coveredVerts H A₃).card ≤ bd.width := by
  classical
  have hUnpack : ∀ t, bd.tree = some t →
      t.leaves.Nodup ∧ (∀ e : Fin H.numE, e ∈ t.leaves) ∧ bd.width = t.internalOrder H := by
    rcases bd with ⟨_ | t, _, h1, h2⟩
    · intro _ h; cases h
    · intro _ h; cases h; exact ⟨h1, h2, rfl⟩
  cases hT : bd.tree with
  | none =>
      have := bd.empty_iff.mp hT; omega
  | some t =>
      obtain ⟨hNd, hCov, hW⟩ := hUnpack t hT
      let complOf : List (Fin H.numE) → List (Fin H.numE) :=
        fun A => (List.finRange H.numE).filter fun e => decide (e ∉ A)
      have hCutOfCompl : ∀ A : List (Fin H.numE),
          coveredVerts H (complOf A) = Finset.univ →
          (coveredVerts H A).card ≤ cutOrder H A := by
        intro A hCompU
        have hSub : coveredVerts H A ⊆ (cutBoundary H A).toFinset := fun v hv =>
          mem_cutBoundary_of_covered_disj H
            (fun e heA heC => (of_decide_eq_true (List.mem_filter.mp heC).2) heA)
            hv (hCompU ▸ Finset.mem_univ v)
        have hCardB : (cutBoundary H A).toFinset.card = cutOrder H A := by
          dsimp only [cutOrder, cutBoundary, cutBoundaryPred]
          exact List.toFinset_card_of_nodup (canonSubset_nodup _ _)
        exact hCardB ▸ Finset.card_le_card hSub
      -- Walk down any subtree `u` whose `coveredVerts H u.leaves = univ` and whose complement
      -- `complOf u.leaves` does NOT cover `univ` (or at the root `u = t` where `complOf t.leaves = []`).
      have hWalk : ∀ u : BTree (Fin H.numE),
          (u = t ∨ ProperSubtree u t) →
          coveredVerts H u.leaves = Finset.univ →
          (∀ sub, ProperSubtree sub u → cutOrder H sub.leaves ≤ bd.width) →
          H.numV ≤ bd.width ∨
          ∃ (A₁ A₂ A₃ : List (Fin H.numE)),
            (∀ e : Fin H.numE, e ∈ A₁ ∨ e ∈ A₂ ∨ e ∈ A₃) ∧
            coveredVerts H A₁ ≠ Finset.univ ∧
            coveredVerts H A₂ ≠ Finset.univ ∧
            coveredVerts H A₃ ≠ Finset.univ ∧
            (coveredVerts H A₁).card ≤ bd.width ∧
            (coveredVerts H A₂).card ≤ bd.width ∧
            (coveredVerts H A₃).card ≤ bd.width := by
        intro u
        induction u with
        | leaf e =>
            intro _ hU _
            exact False.elim (hSingle e hU)
        | node l r ihl ihr =>
            intro hPos hU hSubW
            have hCutL : cutOrder H l.leaves ≤ bd.width := hSubW l (.left_child l r)
            have hCutR : cutOrder H r.leaves ≤ bd.width := hSubW r (.right_child l r)
            -- Check whether `l` covers `univ` or `r` covers `univ`.
            by_cases hL : coveredVerts H l.leaves = Finset.univ
            · by_cases hCL : coveredVerts H (complOf l.leaves) = Finset.univ
              · left
                have hLe := hCutOfCompl l.leaves hCL
                rw [hL, Finset.card_univ, Fintype.card_fin] at hLe
                exact le_trans hLe hCutL
              · exact ihl (Or.inr (hPos.elim (fun hEq => hEq ▸ .left_child l r)
                  (fun hp => by
                    -- `ProperSubtree l (.node l r)` composed with `ProperSubtree (.node l r) t`!
                    have hTrans : ∀ {a b c : BTree (Fin H.numE)},
                        ProperSubtree a b → ProperSubtree b c → ProperSubtree a c := by
                      intro a b c hab hbc
                      induction hbc with
                      | left_child _ _ => exact .in_left hab
                      | right_child _ _ => exact .in_right hab
                      | in_left _ ih => exact .in_left (ih hab)
                      | in_right _ ih => exact .in_right (ih hab)
                    exact hTrans (.left_child l r) hp))) hL
                  (fun sub hs => hSubW sub (.in_left hs))
            · by_cases hR : coveredVerts H r.leaves = Finset.univ
              · by_cases hCR : coveredVerts H (complOf r.leaves) = Finset.univ
                · left
                  have hLe := hCutOfCompl r.leaves hCR
                  rw [hR, Finset.card_univ, Fintype.card_fin] at hLe
                  exact le_trans hLe hCutR
                · exact ihr (Or.inr (hPos.elim (fun hEq => hEq ▸ .right_child l r)
                    (fun hp => by
                      have hTrans : ∀ {a b c : BTree (Fin H.numE)},
                          ProperSubtree a b → ProperSubtree b c → ProperSubtree a c := by
                        intro a b c hab hbc
                        induction hbc with
                        | left_child _ _ => exact .in_left hab
                        | right_child _ _ => exact .in_right hab
                        | in_left _ ih => exact .in_left (ih hab)
                        | in_right _ ih => exact .in_right (ih hab)
                      exact hTrans (.right_child l r) hp))) hR
                    (fun sub hs => hSubW sub (.in_right hs))
              · -- Neither `l` nor `r` covers `univ`! Check `complOf (.node l r).leaves`:
                let C := complOf (BTree.node l r).leaves
                by_cases hC : coveredVerts H C = Finset.univ
                · -- Both `(.node l r)` AND its complement `C` cover `univ`!
                  cases hPos with
                  | inl hEq =>
                      -- If `u = t`, then `C = []`, wait: `C` is empty so `coveredVerts H C = ∅` unless `H.numV = 0`!
                      have hCEmpty : C = [] := by
                        refine List.filter_eq_nil_iff.mpr fun e _ => ?_
                        simp [hEq, hCov e]
                      have hV0 : H.numV = 0 := by
                        have hCard : (coveredVerts H C).card = 0 := by
                          rw [hCEmpty]; simp [coveredVerts]
                        rw [hC, Finset.card_univ, Fintype.card_fin] at hCard; exact hCard
                      left; omega
                  | inr hProp =>
                      left
                      have hLe := hCutOfCompl (BTree.node l r).leaves hC
                      rw [hU, Finset.card_univ, Fintype.card_fin] at hLe
                      -- Also `cutOrder H (.node l r).leaves ≤ bd.width` since `ProperSubtree (.node l r) t`!
                      have hCutU : cutOrder H (BTree.node l r).leaves ≤ bd.width := by
                        rw [hW]
                        have hAux : ∀ {s w0 : BTree (Fin H.numE)},
                            ProperSubtree s w0 → cutOrder H s.leaves ≤ w0.internalOrder H := by
                          intro s w0 hp
                          induction hp with
                          | left_child _ _ => dsimp only [BTree.internalOrder]; exact le_max_left _ _
                          | right_child _ _ =>
                              dsimp only [BTree.internalOrder]
                              exact le_trans (le_max_left _ _) (le_max_right _ _)
                          | in_left _ ih =>
                              dsimp only [BTree.internalOrder]
                              exact le_trans ih (le_trans (le_max_left _ _)
                                (le_trans (le_max_right _ _) (le_max_right _ _)))
                          | in_right _ ih =>
                              dsimp only [BTree.internalOrder]
                              exact le_trans ih (le_trans (le_max_right _ _)
                                (le_trans (le_max_right _ _) (le_max_right _ _)))
                        exact hAux hProp
                      exact le_trans hLe hCutU
                · -- ALL THREE parts `l.leaves`, `r.leaves`, `C` fail to cover `univ`!
                  right
                  refine ⟨l.leaves, r.leaves, C, fun e => ?_, hL, hR, hC, ?_, ?_, ?_⟩
                  · by_cases he : e ∈ (BTree.node l r).leaves
                    · rcases List.mem_append.mp he with hl | hr
                      · exact Or.inl hl
                      · exact Or.inr (Or.inl hr)
                    · exact Or.inr (Or.inr (List.mem_filter.mpr ⟨List.mem_finRange e, decide_eq_true he⟩))
                  · exact le_trans (hCutOfCompl l.leaves ((hBip l.leaves).resolve_left hL)) hCutL
                  · exact le_trans (hCutOfCompl r.leaves ((hBip r.leaves).resolve_left hR)) hCutR
                  · -- For `C`, `coveredVerts H C ⊆ cutBoundary H (BTree.node l r).leaves` since `u` covers `univ`!
                    have hSubC : coveredVerts H C ⊆ (cutBoundary H (BTree.node l r).leaves).toFinset := by
                      intro v hvC
                      obtain ⟨e₁, he1, hi1⟩ := (Finset.mem_filter.mp (hU ▸ Finset.mem_univ v)).2
                      obtain ⟨e₂, he2, hi2⟩ := (Finset.mem_filter.mp hvC).2
                      have he2NU : e₂ ∉ (BTree.node l r).leaves :=
                        of_decide_eq_true (List.mem_filter.mp he2).2
                      exact List.mem_toFinset.mpr ((mem_cutBoundary_iff H _ v).mpr
                        ⟨⟨e₁, he1, hi1⟩, ⟨e₂, he2NU, hi2⟩⟩)
                    have hCardB : (cutBoundary H (BTree.node l r).leaves).toFinset.card =
                        cutOrder H (BTree.node l r).leaves := by
                      dsimp only [cutOrder, cutBoundary, cutBoundaryPred]
                      exact List.toFinset_card_of_nodup (canonSubset_nodup _ _)
                    cases hPos with
                    | inl hEq =>
                        have hCEmpty : C = [] := List.filter_eq_nil_iff.mpr fun e _ => by
                          simp [hEq, hCov e]
                        rw [hCEmpty]; simp [coveredVerts]
                    | inr hProp =>
                        have hCutU : cutOrder H (BTree.node l r).leaves ≤ bd.width := by
                          rw [hW]
                          have hAux : ∀ {s w0 : BTree (Fin H.numE)},
                              ProperSubtree s w0 → cutOrder H s.leaves ≤ w0.internalOrder H := by
                            intro s w0 hp
                            induction hp with
                            | left_child _ _ => dsimp only [BTree.internalOrder]; exact le_max_left _ _
                            | right_child _ _ =>
                                dsimp only [BTree.internalOrder]
                                exact le_trans (le_max_left _ _) (le_max_right _ _)
                            | in_left _ ih =>
                                dsimp only [BTree.internalOrder]
                                exact le_trans ih (le_trans (le_max_left _ _)
                                  (le_trans (le_max_right _ _) (le_max_right _ _)))
                            | in_right _ ih =>
                                dsimp only [BTree.internalOrder]
                                exact le_trans ih (le_trans (le_max_right _ _)
                                  (le_trans (le_max_right _ _) (le_max_right _ _)))
                          exact hAux hProp
                        exact le_trans (hCardB ▸ Finset.card_le_card hSubC) hCutU
      have hRootCov : coveredVerts H t.leaves = Finset.univ := by
        rcases hBip t.leaves with h1 | h2
        · exact h1
        · have hEmpty : complOf t.leaves = [] := List.filter_eq_nil_iff.mpr fun e _ => by
            simp [hCov e]
          have hEmptyCov : coveredVerts H (complOf t.leaves) = ∅ := by
            rw [hEmpty]; ext v; simp [coveredVerts]
          rw [hEmptyCov] at h2
          ext v
          exact False.elim (Finset.notMem_empty v (h2.symm ▸ Finset.mem_univ v))
      refine hWalk t (Or.inl rfl) hRootCov (fun sub hs => ?_)
      rw [hW]
      have hAux : ∀ {s w0 : BTree (Fin H.numE)},
          ProperSubtree s w0 → cutOrder H s.leaves ≤ w0.internalOrder H := by
        intro s w0 hp
        induction hp with
        | left_child _ _ => dsimp only [BTree.internalOrder]; exact le_max_left _ _
        | right_child _ _ =>
            dsimp only [BTree.internalOrder]
            exact le_trans (le_max_left _ _) (le_max_right _ _)
        | in_left _ ih =>
            dsimp only [BTree.internalOrder]
            exact le_trans ih (le_trans (le_max_left _ _)
              (le_trans (le_max_right _ _) (le_max_right _ _)))
        | in_right _ ih =>
            dsimp only [BTree.internalOrder]
            exact le_trans ih (le_trans (le_max_right _ _)
              (le_trans (le_max_right _ _) (le_max_right _ _)))
      exact hAux hs

/-- **Exact Branchwidth of the Complete Graph `K_v` (`3 ≤ v`):**
`branchWidth (completeGraphHypergraph v) = (2 * v + 2) / 3` (`⌈2v / 3⌉`). -/
theorem branchWidth_completeGraphHypergraph {v : Nat} (hv : 3 ≤ v) :
    branchWidth (completeGraphHypergraph v) = (2 * v + 2) / 3 := by
  classical
  let P := completeGraphHypergraph v
  apply le_antisymm
  · -- Upper bound: partition `[v]` into 3 balanced parts `P₁, P₂, P₃` of sizes `a, b, c`
    -- with `a + b, b + c, a + c ≤ (2 * v + 2) / 3`.
    let a := v / 3
    let b := (v + 1) / 3
    let c := (v + 2) / 3
    have habc : a + b + c = v := by dsimp only [a, b, c]; omega
    have hAB : a + b ≤ (2 * v + 2) / 3 := by dsimp only [a, b]; omega
    have hBC : b + c ≤ (2 * v + 2) / 3 := by dsimp only [b, c]; omega
    have hAC : a + c ≤ (2 * v + 2) / 3 := by dsimp only [a, c]; omega
    let in12 : Fin P.numV → Bool := fun x => decide (x.1 < a + b)
    let in23 : Fin P.numV → Bool := fun x => decide (a ≤ x.1)
    let in13 : Fin P.numV → Bool := fun x => decide (x.1 < a ∨ a + b ≤ x.1)
    let isE1 : Fin P.numE → Bool := fun e =>
      in12 ((cliquePairs v).get e).1 && in12 ((cliquePairs v).get e).2
    let isE2 : Fin P.numE → Bool := fun e =>
      !isE1 e && in23 ((cliquePairs v).get e).1 && in23 ((cliquePairs v).get e).2
    let isE3 : Fin P.numE → Bool := fun e => !isE1 e && !isE2 e
    let E1 := (List.finRange P.numE).filter isE1
    let E2 := (List.finRange P.numE).filter isE2
    let E3 := (List.finRange P.numE).filter isE3
    -- Helper: any comb over edges whose vertices lie in a set `V_cap` of card `≤ cap` has `internalOrder ≤ cap`.
    have hCombOrder : ∀ (V_cap : Finset (Fin P.numV)) (cap : Nat), V_cap.card ≤ cap →
        ∀ (es : List (Fin P.numE)) (hne : es ≠ []),
          (∀ e ∈ es, ∀ x : Fin P.numV, P.inc e x = true → x ∈ V_cap) →
          ∃ t : BTree (Fin P.numE), t.leaves = es ∧
            cutOrder P t.leaves ≤ cap ∧ t.internalOrder P ≤ cap := by
      intro V_cap cap hCap es hne hIn
      have hCutLe : ∀ sub : List (Fin P.numE),
          (∀ e ∈ sub, ∀ x : Fin P.numV, P.inc e x = true → x ∈ V_cap) →
          cutOrder P sub ≤ cap := by
        intro sub hSub
        have hSubB : (cutBoundary P sub).toFinset ⊆ V_cap := fun x hx => by
          obtain ⟨⟨e, he, hi⟩, _⟩ := (mem_cutBoundary_iff P sub x).mp (List.mem_toFinset.mp hx)
          exact hSub e he x hi
        have hCardB : (cutBoundary P sub).toFinset.card = cutOrder P sub := by
          dsimp only [cutOrder, cutBoundary, cutBoundaryPred]
          exact List.toFinset_card_of_nodup (canonSubset_nodup _ _)
        exact le_trans (hCardB ▸ Finset.card_le_card hSubB) hCap
      cases es with
      | nil => exact False.elim (hne rfl)
      | cons e0 rest =>
          have hAux : ∀ (a0 : Fin P.numE) (xs : List (Fin P.numE)),
              (∀ e ∈ a0 :: xs, ∀ x : Fin P.numV, P.inc e x = true → x ∈ V_cap) →
              (foldLeftBTree a0 xs).internalOrder P ≤ cap := by
            intro a0 xs hAll
            have hAux2 : ∀ (acc : BTree (Fin P.numE)) (ys : List (Fin P.numE)),
                acc.internalOrder P ≤ cap →
                (∀ e ∈ acc.leaves, ∀ x : Fin P.numV, P.inc e x = true → x ∈ V_cap) →
                (∀ e ∈ ys, ∀ x : Fin P.numV, P.inc e x = true → x ∈ V_cap) →
                (foldLeftBTree.foldLeftBTreeAux acc ys).internalOrder P ≤ cap := by
              intro acc ys
              induction ys generalizing acc with
              | nil => intro h1 _ _; exact h1
              | cons y ys ih =>
                  intro h1 hAcc hYs
                  dsimp only [foldLeftBTree.foldLeftBTreeAux]
                  refine ih (.node acc (.leaf y)) ?_ ?_ (fun e he => hYs e (List.mem_cons_of_mem y he))
                  · rw [BTree.internalOrder_le_iff]
                    exact ⟨hCutLe acc.leaves hAcc,
                      hCutLe [y] (fun e he => hYs e (List.mem_singleton.mp he ▸ List.mem_cons_self)),
                      h1, Nat.zero_le _⟩
                  · intro e he
                    rcases List.mem_append.mp he with hL | hR
                    · exact hAcc e hL
                    · exact hYs e (List.mem_singleton.mp hR ▸ List.mem_cons_self)
            cases xs with
            | nil => exact Nat.zero_le _
            | cons b bs =>
                exact hAux2 (.leaf a0) (b :: bs) (Nat.zero_le _)
                  (fun e he => hAll e (List.mem_singleton.mp he ▸ List.mem_cons_self))
                  (fun e he => hAll e (List.mem_cons_of_mem a0 he))
          exact ⟨foldLeftBTree e0 rest, foldLeftBTree_leaves e0 rest,
            by rw [foldLeftBTree_leaves]; exact hCutLe _ hIn, hAux e0 rest hIn⟩
    -- Nonemptiness and vertex-cap bounds for `E1`, `E2`, `E3`.
    have hE1NE : E1 ≠ [] := by
      have ha1 : 1 ≤ a := by dsimp only [a]; omega
      have hb1 : 1 ≤ b := by dsimp only [b]; omega
      let x0 : Fin v := ⟨0, by omega⟩
      let x1 : Fin v := ⟨a, by dsimp only [a]; omega⟩
      obtain ⟨e, hi0, hi1⟩ := completeGraphHypergraph_exists_edge (v := v) (i := x0) (j := x1)
        (fun h => by have := congrArg Fin.val h; dsimp only [x0, x1] at this; omega)
      have hMem : e ∈ E1 := by
        refine List.mem_filter.mpr ⟨List.mem_finRange e, ?_⟩
        have h0 := (completeGraphHypergraph_inc_iff e x0).mp hi0
        have h1 := (completeGraphHypergraph_inc_iff e x1).mp hi1
        dsimp only [isE1, in12]; simp only [Bool.and_eq_true, decide_eq_true_eq]
        rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
        · have := h0.trans h1.symm; have := congrArg Fin.val this; dsimp [x0, x1] at this; omega
        · rw [← h0, ← h1]; dsimp [x0, x1]; omega
        · rw [← h0, ← h1]; dsimp [x0, x1]; omega
        · have := h0.trans h1.symm; have := congrArg Fin.val this; dsimp [x0, x1] at this; omega
      exact List.ne_nil_of_mem hMem
    have hE2NE : E2 ≠ [] := by
      have ha1 : 1 ≤ a := by dsimp only [a]; omega
      have hb1 : 1 ≤ b := by dsimp only [b]; omega
      have hc1 : 1 ≤ c := by dsimp only [c]; omega
      let x1 : Fin v := ⟨a, by dsimp only [a]; omega⟩
      let x2 : Fin v := ⟨a + b, by dsimp only [a, b]; omega⟩
      obtain ⟨e, hi1, hi2⟩ := completeGraphHypergraph_exists_edge (v := v) (i := x1) (j := x2)
        (fun h => by have := congrArg Fin.val h; dsimp only [x1, x2] at this; omega)
      have hMem : e ∈ E2 := by
        refine List.mem_filter.mpr ⟨List.mem_finRange e, ?_⟩
        have h1 := (completeGraphHypergraph_inc_iff e x1).mp hi1
        have h2 := (completeGraphHypergraph_inc_iff e x2).mp hi2
        dsimp only [isE2, isE1, in12, in23]
        simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
          decide_eq_false_iff_not, decide_eq_true_eq]
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · have := h1.trans h2.symm; have := congrArg Fin.val this; dsimp [x1, x2] at this; omega
        · rw [← h1, ← h2]; dsimp [x1, x2]; exact ⟨⟨Or.inr (by omega), le_rfl⟩, by omega⟩
        · rw [← h1, ← h2]; dsimp [x1, x2]; exact ⟨⟨Or.inl (by omega), by omega⟩, le_rfl⟩
        · have := h1.trans h2.symm; have := congrArg Fin.val this; dsimp [x1, x2] at this; omega
      exact List.ne_nil_of_mem hMem
    have hE3NE : E3 ≠ [] := by
      have ha1 : 1 ≤ a := by dsimp only [a]; omega
      have hb1 : 1 ≤ b := by dsimp only [b]; omega
      have hc1 : 1 ≤ c := by dsimp only [c]; omega
      let x0 : Fin v := ⟨0, by omega⟩
      let x2 : Fin v := ⟨a + b, by dsimp only [a, b]; omega⟩
      obtain ⟨e, hi0, hi2⟩ := completeGraphHypergraph_exists_edge (v := v) (i := x0) (j := x2)
        (fun h => by have := congrArg Fin.val h; dsimp only [x0, x2] at this; omega)
      have hMem : e ∈ E3 := by
        refine List.mem_filter.mpr ⟨List.mem_finRange e, ?_⟩
        have h0 := (completeGraphHypergraph_inc_iff e x0).mp hi0
        have h2 := (completeGraphHypergraph_inc_iff e x2).mp hi2
        dsimp only [isE3, isE2, isE1, in12, in23]
        simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
          decide_eq_false_iff_not, decide_eq_true_eq]
        rcases h0 with h0 | h0 <;> rcases h2 with h2 | h2
        · have := h0.trans h2.symm; have := congrArg Fin.val this; dsimp [x0, x2] at this; omega
        · rw [← h0, ← h2]; dsimp [x0, x2]
          exact ⟨Or.inr (by omega), Or.inl (Or.inr (by omega))⟩
        · rw [← h0, ← h2]; dsimp [x0, x2]
          exact ⟨Or.inl (by omega), Or.inr (by omega)⟩
        · have := h0.trans h2.symm; have := congrArg Fin.val this; dsimp [x0, x2] at this; omega
      exact List.ne_nil_of_mem hMem
    -- Vertex cap sets and their cardinalities.
    let V12 : Finset (Fin P.numV) := Finset.univ.filter fun x => x.1 < a + b
    let V23 : Finset (Fin P.numV) := Finset.univ.filter fun x => a ≤ x.1
    let V13 : Finset (Fin P.numV) := Finset.univ.filter fun x => x.1 < a ∨ a + b ≤ x.1
    have hCardV12 : V12.card ≤ (2 * v + 2) / 3 := by
      have hSub : V12 ⊆ (Finset.range (a + b)).attach.image fun x =>
          (⟨x.1, by have := Finset.mem_range.mp x.2; change x.1 < v; omega⟩ : Fin P.numV) := by
        intro x hx; have hx1 := (Finset.mem_filter.mp hx).2
        exact Finset.mem_image.mpr ⟨⟨x.1, Finset.mem_range.mpr hx1⟩, Finset.mem_attach _ _, Fin.ext rfl⟩
      exact le_trans (Finset.card_le_card hSub) (le_trans Finset.card_image_le
        (by rw [Finset.card_attach, Finset.card_range]; exact hAB))
    have hCardV23 : V23.card ≤ (2 * v + 2) / 3 := by
      have hSub : V23 ⊆ (Finset.range (b + c)).attach.image fun x =>
          (⟨a + x.1, by have := Finset.mem_range.mp x.2; change a + x.1 < v; omega⟩ : Fin P.numV) := by
        intro x hx; have hx1 := (Finset.mem_filter.mp hx).2
        have hxV : x.1 < v := x.2
        exact Finset.mem_image.mpr ⟨⟨x.1 - a, Finset.mem_range.mpr (by omega)⟩,
          Finset.mem_attach _ _, Fin.ext (by dsimp; omega)⟩
      exact le_trans (Finset.card_le_card hSub) (le_trans Finset.card_image_le
        (by rw [Finset.card_attach, Finset.card_range]; exact hBC))
    have hCardV13 : V13.card ≤ (2 * v + 2) / 3 := by
      have hEq : V13 = (Finset.univ.filter fun x : Fin P.numV => x.1 < a) ∪
          (Finset.univ.filter fun x : Fin P.numV => a + b ≤ x.1) := by
        ext x; simp [V13]
      have hC1 : (Finset.univ.filter fun x : Fin P.numV => x.1 < a).card ≤ a := by
        have hSub : (Finset.univ.filter fun x : Fin P.numV => x.1 < a) ⊆
            (Finset.range a).attach.image fun x =>
              (⟨x.1, by have := Finset.mem_range.mp x.2; change x.1 < v; omega⟩ : Fin P.numV) := by
          intro x hx
          exact Finset.mem_image.mpr ⟨⟨x.1, Finset.mem_range.mpr (Finset.mem_filter.mp hx).2⟩,
            Finset.mem_attach _ _, Fin.ext rfl⟩
        exact le_trans (Finset.card_le_card hSub) (le_trans Finset.card_image_le
          (by rw [Finset.card_attach, Finset.card_range]))
      have hC2 : (Finset.univ.filter fun x : Fin P.numV => a + b ≤ x.1).card ≤ c := by
        have hSub : (Finset.univ.filter fun x : Fin P.numV => a + b ≤ x.1) ⊆
            (Finset.range c).attach.image fun x =>
              (⟨a + b + x.1, by have := Finset.mem_range.mp x.2; change a + b + x.1 < v; omega⟩ : Fin P.numV) := by
          intro x hx; have hx1 := (Finset.mem_filter.mp hx).2; have hxV : x.1 < v := x.2
          exact Finset.mem_image.mpr ⟨⟨x.1 - (a + b), Finset.mem_range.mpr (by omega)⟩,
            Finset.mem_attach _ _, Fin.ext (by dsimp; omega)⟩
        exact le_trans (Finset.card_le_card hSub) (le_trans Finset.card_image_le
          (by rw [Finset.card_attach, Finset.card_range]))
      rw [hEq]
      exact le_trans (Finset.card_union_le _ _) (le_trans (Nat.add_le_add hC1 hC2) hAC)
    obtain ⟨t1, ht1L, ht1C, ht1O⟩ := hCombOrder V12 ((2 * v + 2) / 3) hCardV12 E1 hE1NE
      (fun e he x hix => by
        have hf := (List.mem_filter.mp he).2
        dsimp only [isE1, in12] at hf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
        rcases (completeGraphHypergraph_inc_iff e x).mp hix with h | h
        · rw [h]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf.1⟩
        · rw [h]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf.2⟩)
    obtain ⟨t2, ht2L, ht2C, ht2O⟩ := hCombOrder V23 ((2 * v + 2) / 3) hCardV23 E2 hE2NE
      (fun e he x hix => by
        have hf := (List.mem_filter.mp he).2
        dsimp only [isE2, in23] at hf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
        rcases (completeGraphHypergraph_inc_iff e x).mp hix with h | h
        · rw [h]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf.1.2⟩
        · rw [h]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf.2⟩)
    obtain ⟨t3, ht3L, ht3C, ht3O⟩ := hCombOrder V13 ((2 * v + 2) / 3) hCardV13 E3 hE3NE
      (fun e he x hix => by
        have hf := (List.mem_filter.mp he).2
        have h1F : isE1 e = false :=
          (Bool.not_eq_true' _).mp ((Bool.and_eq_true _ _).mp hf).1
        have h2F : isE2 e = false :=
          (Bool.not_eq_true' _).mp ((Bool.and_eq_true _ _).mp hf).2
        have hNot1 : ¬(((cliquePairs v).get e).1.1 < a + b ∧
            ((cliquePairs v).get e).2.1 < a + b) := by
          simpa [isE1, in12] using h1F
        have hNot2 : ¬(a ≤ ((cliquePairs v).get e).1.1 ∧
            a ≤ ((cliquePairs v).get e).2.1) := by
          simpa [isE2, h1F, in23] using h2F
        have hLt := cliquePairs_get_lt e
        rcases (completeGraphHypergraph_inc_iff e x).mp hix with h | h
        · rw [h]; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ?_⟩; omega
        · rw [h]; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ?_⟩; omega)
    let T_bd : BTree (Fin P.numE) := .node (.node t1 t2) t3
    have hDisj12 : ∀ e ∈ E1, e ∉ E2 := fun e h1 h2 => by
      have hf1 := (List.mem_filter.mp h1).2
      have hf2 := (List.mem_filter.mp h2).2
      dsimp only [isE2] at hf2; simp [hf1] at hf2
    have hDisj13 : ∀ e ∈ E1, e ∉ E3 := fun e h1 h3 => by
      have hf1 := (List.mem_filter.mp h1).2
      have hf3 := (List.mem_filter.mp h3).2
      dsimp only [isE3] at hf3; simp [hf1] at hf3
    have hDisj23 : ∀ e ∈ E2, e ∉ E3 := fun e h2 h3 => by
      have hf2 := (List.mem_filter.mp h2).2
      have hf3 := (List.mem_filter.mp h3).2
      dsimp only [isE3] at hf3; simp [hf2] at hf3
    have hTLeaves : T_bd.leaves = E1 ++ E2 ++ E3 := by simp [T_bd, BTree.leaves, ht1L, ht2L, ht3L]
    let bd : BranchDecomp P :=
      { tree := some T_bd
        empty_iff := ⟨fun h => (Option.some_ne_none _ h).elim, fun h0 => by
          have h2 := completeGraphHypergraph_numE_ge_two hv
          change 2 ≤ P.numE at h2; omega⟩
        leaves_nodup := by
          dsimp only; rw [hTLeaves, List.nodup_append, List.nodup_append]
          refine ⟨⟨(List.nodup_finRange _).filter _, (List.nodup_finRange _).filter _,
            fun x hx y hy hEq => hDisj12 x hx (hEq ▸ hy)⟩,
            (List.nodup_finRange _).filter _, fun x hx y hy hEq => ?_⟩
          rcases List.mem_append.mp hx with h1 | h2
          · exact hDisj13 x h1 (hEq ▸ hy)
          · exact hDisj23 x h2 (hEq ▸ hy)
        leaves_cover := fun e => by
          rw [hTLeaves, List.mem_append, List.mem_append]
          cases h1 : isE1 e
          · cases h2 : isE2 e
            · exact Or.inr (List.mem_filter.mpr ⟨List.mem_finRange e, by simp [isE3, h1, h2]⟩)
            · exact Or.inl (Or.inr (List.mem_filter.mpr ⟨List.mem_finRange e, h2⟩))
          · exact Or.inl (Or.inl (List.mem_filter.mpr ⟨List.mem_finRange e, h1⟩)) }
    have hCut12Eq : cutOrder P (t1.leaves ++ t2.leaves) = cutOrder P t3.leaves := by
      have hSame : ∀ x : Fin P.numV,
          x ∈ cutBoundary P (t1.leaves ++ t2.leaves) ↔ x ∈ cutBoundary P t3.leaves := fun x => by
        rw [mem_cutBoundary_iff, mem_cutBoundary_iff, ht1L, ht2L, ht3L]
        have hIff : ∀ e : Fin P.numE, e ∈ E1 ++ E2 ↔ e ∉ E3 := fun e => by
          rw [List.mem_append]; dsimp only [E1, E2, E3]
          simp only [List.mem_filter, List.mem_finRange, true_and, isE3, Bool.and_eq_true,
            Bool.not_eq_true', not_and, Bool.not_eq_false]
          cases isE1 e <;> cases isE2 e <;> simp
        constructor
        · rintro ⟨⟨e1, h1, i1⟩, ⟨e2, h2, i2⟩⟩
          exact ⟨⟨e2, by by_contra h; exact h2 ((hIff e2).mpr h), i2⟩,
            ⟨e1, (hIff e1).mp h1, i1⟩⟩
        · rintro ⟨⟨e1, h1, i1⟩, ⟨e2, h2, i2⟩⟩
          exact ⟨⟨e2, (hIff e2).mpr h2, i2⟩,
            ⟨e1, fun h => (hIff e1).mp h h1, i1⟩⟩
      dsimp only [cutOrder, cutBoundary]
      exact le_antisymm
        (canonSubset_length_le fun x hx => mem_canonSubset.mp ((hSame x).mp (mem_canonSubset.mpr hx)))
        (canonSubset_length_le fun x hx => mem_canonSubset.mp ((hSame x).mpr (mem_canonSubset.mpr hx)))
    refine branchWidth_le_of_hasBranchWidth ⟨bd, ?_⟩
    change T_bd.internalOrder P ≤ (2 * v + 2) / 3
    dsimp only [T_bd]
    rw [BTree.internalOrder_le_iff]
    refine ⟨by change cutOrder P (t1.leaves ++ t2.leaves) ≤ _; rw [hCut12Eq]; exact ht3C,
      ht3C, ?_, ht3O⟩
    rw [BTree.internalOrder_le_iff]
    exact ⟨ht1C, ht2C, ht1O, ht2O⟩
  · -- Lower bound: `branchWidth P ≥ (2 * v + 2) / 3` via the 10-line tree-orientation dichotomy!
    obtain ⟨bd, hBdW⟩ := hasBranchWidth_branchWidth P
    have hE2 : 2 ≤ P.numE := completeGraphHypergraph_numE_ge_two hv
    have hSingle : ∀ e : Fin P.numE, coveredVerts P [e] ≠ Finset.univ := fun e hEq => by
      have hSub : coveredVerts P [e] ⊆ (P.incVerts e).toFinset := fun x hx => by
        obtain ⟨e', he', hi'⟩ := (Finset.mem_filter.mp hx).2
        rw [List.mem_singleton.mp he'] at hi'
        exact List.mem_toFinset.mpr ((mem_canonSubset).mpr hi')
      have hCard := Finset.card_le_card hSub
      rw [hEq, Finset.card_univ, Fintype.card_fin] at hCard
      have hLen : (P.incVerts e).toFinset.card ≤ 2 :=
        le_trans (List.toFinset_card_le _) (completeGraphHypergraph_incVerts_length v e).le
      have hPv : P.numV = v := rfl
      omega
    have hBip : ∀ A : List (Fin P.numE),
        coveredVerts P A = Finset.univ ∨
        coveredVerts P ((List.finRange P.numE).filter fun e => decide (e ∉ A)) = Finset.univ := by
      intro A
      by_contra hBoth
      push Not at hBoth
      obtain ⟨x, hx⟩ : ∃ x : Fin P.numV, x ∉ coveredVerts P A := by
        by_contra hAll; push Not at hAll
        exact hBoth.1 (Finset.eq_univ_of_forall hAll)
      obtain ⟨y, hy⟩ : ∃ y : Fin P.numV,
          y ∉ coveredVerts P ((List.finRange P.numE).filter fun e => decide (e ∉ A)) := by
        by_contra hAll; push Not at hAll
        exact hBoth.2 (Finset.eq_univ_of_forall hAll)
      by_cases hxy : x = y
      · subst hxy
        obtain ⟨e, he⟩ := completeGraphHypergraph_noIsolatedVerts (by omega : 2 ≤ v) x
        by_cases heA : e ∈ A
        · exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, e, heA, he⟩)
        · exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ x, e,
            List.mem_filter.mpr ⟨List.mem_finRange e, decide_eq_true heA⟩, he⟩)
      · obtain ⟨e, hex, hey⟩ := completeGraphHypergraph_exists_edge (v := v) (i := x) (j := y) hxy
        by_cases heA : e ∈ A
        · exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, e, heA, hex⟩)
        · exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, e,
            List.mem_filter.mpr ⟨List.mem_finRange e, decide_eq_true heA⟩, hey⟩)
    rcases branchDecomp_both_cover_or_three_noncover P hE2 hSingle hBip bd with hVLe |
      ⟨A₁, A₂, A₃, hCov3, hN1, hN2, hN3, hW1, hW2, hW3⟩
    · have hPv : P.numV = v := rfl
      have hVBr : v ≤ branchWidth P := le_trans (hPv ▸ hVLe) hBdW
      dsimp only [P] at hVBr; omega
    · -- Every vertex `x : Fin v` belongs to at least TWO of `coveredVerts P A₁`, `A₂`, `A₃`!
      -- Equivalently, `univ \ B₁`, `univ \ B₂`, `univ \ B₃` are pairwise disjoint, so
      -- `|B₁| + |B₂| + |B₃| ≥ 2 * v`.
      let B₁ := coveredVerts P A₁
      let B₂ := coveredVerts P A₂
      let B₃ := coveredVerts P A₃
      have hDisj12 : Disjoint (Finset.univ \ B₁) (Finset.univ \ B₂) :=
        Finset.disjoint_left.mpr fun x h1 h2 => by
          have hx1 : x ∉ B₁ := (Finset.mem_sdiff.mp h1).2
          have hx2 : x ∉ B₂ := (Finset.mem_sdiff.mp h2).2
          apply hN3; apply Finset.eq_univ_of_forall; intro y
          by_cases hxy : x = y
          · subst hxy
            obtain ⟨e, he⟩ := completeGraphHypergraph_noIsolatedVerts (by omega : 2 ≤ v) x
            rcases hCov3 e with he1 | he2 | he3
            · exact False.elim (hx1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he1, he⟩))
            · exact False.elim (hx2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he2, he⟩))
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he3, he⟩
          · obtain ⟨e, hex, hey⟩ := completeGraphHypergraph_exists_edge (v := v) (i := x) (j := y) hxy
            rcases hCov3 e with he1 | he2 | he3
            · exact False.elim (hx1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he1, hex⟩))
            · exact False.elim (hx2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he2, hex⟩))
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he3, hey⟩
      have hDisj13 : Disjoint (Finset.univ \ B₁) (Finset.univ \ B₃) :=
        Finset.disjoint_left.mpr fun x h1 h3 => by
          have hx1 : x ∉ B₁ := (Finset.mem_sdiff.mp h1).2
          have hx3 : x ∉ B₃ := (Finset.mem_sdiff.mp h3).2
          apply hN2; apply Finset.eq_univ_of_forall; intro y
          by_cases hxy : x = y
          · subst hxy
            obtain ⟨e, he⟩ := completeGraphHypergraph_noIsolatedVerts (by omega : 2 ≤ v) x
            rcases hCov3 e with he1 | he2 | he3
            · exact False.elim (hx1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he1, he⟩))
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he2, he⟩
            · exact False.elim (hx3 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he3, he⟩))
          · obtain ⟨e, hex, hey⟩ := completeGraphHypergraph_exists_edge (v := v) (i := x) (j := y) hxy
            rcases hCov3 e with he1 | he2 | he3
            · exact False.elim (hx1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he1, hex⟩))
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he2, hey⟩
            · exact False.elim (hx3 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he3, hex⟩))
      have hDisj23 : Disjoint (Finset.univ \ B₂) (Finset.univ \ B₃) :=
        Finset.disjoint_left.mpr fun x h2 h3 => by
          have hx2 : x ∉ B₂ := (Finset.mem_sdiff.mp h2).2
          have hx3 : x ∉ B₃ := (Finset.mem_sdiff.mp h3).2
          apply hN1; apply Finset.eq_univ_of_forall; intro y
          by_cases hxy : x = y
          · subst hxy
            obtain ⟨e, he⟩ := completeGraphHypergraph_noIsolatedVerts (by omega : 2 ≤ v) x
            rcases hCov3 e with he1 | he2 | he3
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he1, he⟩
            · exact False.elim (hx2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he2, he⟩))
            · exact False.elim (hx3 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he3, he⟩))
          · obtain ⟨e, hex, hey⟩ := completeGraphHypergraph_exists_edge (v := v) (i := x) (j := y) hxy
            rcases hCov3 e with he1 | he2 | he3
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he1, hey⟩
            · exact False.elim (hx2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he2, hex⟩))
            · exact False.elim (hx3 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he3, hex⟩))
      have hSumCompl : (Finset.univ \ B₁).card + (Finset.univ \ B₂).card + (Finset.univ \ B₃).card ≤ v := by
        have hDisj12_3 : Disjoint ((Finset.univ \ B₁) ∪ (Finset.univ \ B₂)) (Finset.univ \ B₃) :=
          Finset.disjoint_union_left.mpr ⟨hDisj13, hDisj23⟩
        rw [← Finset.card_union_of_disjoint hDisj12, ← Finset.card_union_of_disjoint hDisj12_3]
        exact le_trans (Finset.card_le_univ _) (by simp [P, completeGraphHypergraph])
      have hC1 : (Finset.univ \ B₁).card = v - B₁.card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]; rfl
      have hC2 : (Finset.univ \ B₂).card = v - B₂.card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]; rfl
      have hC3 : (Finset.univ \ B₃).card = v - B₃.card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]; rfl
      have hB1Le : B₁.card ≤ v := le_trans (Finset.card_le_univ _) (by simp [P, completeGraphHypergraph])
      have hB2Le : B₂.card ≤ v := le_trans (Finset.card_le_univ _) (by simp [P, completeGraphHypergraph])
      have hB3Le : B₃.card ≤ v := le_trans (Finset.card_le_univ _) (by simp [P, completeGraphHypergraph])
      change B₁.card ≤ bd.width at hW1
      change B₂.card ≤ bd.width at hW2
      change B₃.card ≤ bd.width at hW3
      dsimp only [P] at hBdW
      omega

/-- **Complete `k`-Uniform Hypergraph `C([v], k)` (`Section 7.2` of AKK '19):**
vertex set `Fin v`, hyperedges indexed by all `k`-element subsets of `Fin v`. -/
noncomputable def completeUniformHypergraph (v k : Nat) : FiniteHypergraph :=
  let edges : List (Finset (Fin v)) := (Finset.powersetCard k (Finset.univ : Finset (Fin v))).toList
  { numV := v
    numE := edges.length
    inc e x := decide (x ∈ edges.get ⟨e.1, e.2⟩) }

/-- **`Lemma 7.5` of AKK '19 (`branchWidth_completeUniformHypergraph`):**
for `3 ≤ k < v`, the complete `k`-uniform hypergraph on `v` vertices has exact branchwidth `v`. -/
theorem branchWidth_completeUniformHypergraph {v k : Nat} (hk : 3 ≤ k) (hkv : k < v) :
    branchWidth (completeUniformHypergraph v k) = v := by
  let P := completeUniformHypergraph v k
  let edges : List (Finset (Fin v)) := (Finset.powersetCard k (Finset.univ : Finset (Fin v))).toList
  have hExistsEdge : ∀ S : Finset (Fin v), S.card = k →
      ∃ e : Fin P.numE, ∀ x : Fin v, P.inc e x = true ↔ x ∈ S := by
    intro S hSC
    have hMem : S ∈ edges :=
      Finset.mem_toList.mpr (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hSC⟩)
    obtain ⟨⟨idx, hidx⟩, hget⟩ := List.mem_iff_get.mp hMem
    refine ⟨⟨idx, hidx⟩, fun x => ?_⟩
    change decide (x ∈ edges.get ⟨idx, hidx⟩) = true ↔ x ∈ S
    simp only [decide_eq_true_eq, hget]
  have hExtend : ∀ T : Finset (Fin v), T.card ≤ k →
      ∃ S : Finset (Fin v), T ⊆ S ∧ S.card = k := by
    intro T hTC
    have hRem : k - T.card ≤ (Finset.univ \ T).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨U, hUSub, hUCard⟩ := Finset.exists_subset_card_eq hRem
    have hDisj : Disjoint T U := Finset.disjoint_of_subset_right hUSub Finset.disjoint_sdiff
    refine ⟨T ∪ U, Finset.subset_union_left, ?_⟩
    rw [Finset.card_union_of_disjoint hDisj, hUCard]; omega
  have hE2 : 2 ≤ P.numE := by
    have hLen : P.numE = Nat.choose v k := by
      change edges.length = Nat.choose v k
      rw [Finset.length_toList, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have h1 : v ≤ Nat.choose v k := by
      have hC := choose_le_of_balanced (n := v) (a := 1) (k := k) (by omega) (by omega)
      rwa [Nat.choose_one_right] at hC
    omega
  apply le_antisymm
  · obtain ⟨bd, hBd⟩ := hasBranchWidth_branchWidth P
    exact le_trans (branchWidth_le_of_hasBranchWidth ⟨trivialBranchDecomp P,
      (trivialBranchDecomp P).width_le_numV⟩) le_rfl
  · obtain ⟨bd, hBd⟩ := hasBranchWidth_branchWidth P
    have hSingle : ∀ e : Fin P.numE, coveredVerts P [e] ≠ Finset.univ := fun e hEq => by
      have hSetMem : edges.get ⟨e.1, e.2⟩ ∈ Finset.powersetCard k (Finset.univ : Finset (Fin v)) :=
        Finset.mem_toList.mp (List.get_mem _ _)
      have hCardE : (edges.get ⟨e.1, e.2⟩).card = k := (Finset.mem_powersetCard.mp hSetMem).2
      let cov : Finset (Fin v) := coveredVerts P [e]
      have hSub : cov ⊆ edges.get ⟨e.1, e.2⟩ := fun x hx => by
        obtain ⟨e', he', hi'⟩ := (Finset.mem_filter.mp hx).2
        rw [List.mem_singleton.mp he'] at hi'
        change decide (x ∈ edges.get ⟨e.1, e.2⟩) = true at hi'
        simpa only [decide_eq_true_eq] using hi'
      have hC : (coveredVerts P [e]).card ≤ (edges.get ⟨e.1, e.2⟩).card := Finset.card_le_card hSub
      rw [hEq, Finset.card_univ, Fintype.card_fin] at hC
      change v ≤ (edges.get ⟨e.1, e.2⟩).card at hC
      rw [hCardE] at hC
      omega
    have hBip : ∀ A : List (Fin P.numE),
        coveredVerts P A = Finset.univ ∨
        coveredVerts P ((List.finRange P.numE).filter fun e => decide (e ∉ A)) = Finset.univ := by
      intro A
      by_contra hBoth; push Not at hBoth
      obtain ⟨x, hx⟩ : ∃ x : Fin v, x ∉ coveredVerts P A := by
        by_contra hAll; push Not at hAll; exact hBoth.1 (Finset.eq_univ_of_forall hAll)
      obtain ⟨y, hy⟩ : ∃ y : Fin v,
          y ∉ coveredVerts P ((List.finRange P.numE).filter fun e => decide (e ∉ A)) := by
        by_contra hAll; push Not at hAll; exact hBoth.2 (Finset.eq_univ_of_forall hAll)
      have hPairCard : ({x, y} : Finset (Fin v)).card ≤ k := by
        have h2 : ({x, y} : Finset (Fin v)).card ≤ 2 :=
          le_trans (Finset.card_insert_le x {y}) (by simp)
        omega
      obtain ⟨S, hSubS, hSC⟩ := hExtend {x, y} hPairCard
      obtain ⟨e, heIff⟩ := hExistsEdge S hSC
      have hix : P.inc e x = true := (heIff x).mpr (hSubS (Finset.mem_insert_self _ _))
      have hiy : P.inc e y = true :=
        (heIff y).mpr (hSubS (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      by_cases heA : e ∈ A
      · exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, heA, hix⟩)
      · exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e,
          List.mem_filter.mpr ⟨List.mem_finRange e, decide_eq_true heA⟩, hiy⟩)
    rcases branchDecomp_both_cover_or_three_noncover P hE2 hSingle hBip bd with hVLe |
      ⟨A₁, A₂, A₃, hCov3, hN1, hN2, hN3, _, _, _⟩
    · exact le_trans hVLe hBd
    · exfalso
      obtain ⟨x₁, hx1⟩ : ∃ x : Fin v, x ∉ coveredVerts P A₁ := by
        by_contra hAll; push Not at hAll; exact hN1 (Finset.eq_univ_of_forall hAll)
      obtain ⟨x₂, hx2⟩ : ∃ x : Fin v, x ∉ coveredVerts P A₂ := by
        by_contra hAll; push Not at hAll; exact hN2 (Finset.eq_univ_of_forall hAll)
      obtain ⟨x₃, hx3⟩ : ∃ x : Fin v, x ∉ coveredVerts P A₃ := by
        by_contra hAll; push Not at hAll; exact hN3 (Finset.eq_univ_of_forall hAll)
      have hTriCard : ({x₁, x₂, x₃} : Finset (Fin v)).card ≤ k := by
        have h1 : ({x₁, x₂, x₃} : Finset (Fin v)).card ≤ 3 :=
          le_trans (Finset.card_insert_le _ _)
            (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))
        omega
      obtain ⟨S, hSubS, hSC⟩ := hExtend {x₁, x₂, x₃} hTriCard
      obtain ⟨e, heIff⟩ := hExistsEdge S hSC
      have hi1 : P.inc e x₁ = true := (heIff x₁).mpr (hSubS (by simp))
      have hi2 : P.inc e x₂ = true := (heIff x₂).mpr (hSubS (by simp))
      have hi3 : P.inc e x₃ = true := (heIff x₃).mpr (hSubS (by simp))
      rcases hCov3 e with he1 | he2 | he3
      · exact hx1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he1, hi1⟩)
      · exact hx2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he2, hi2⟩)
      · exact hx3 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he3, hi3⟩)

/-- Immediate `K_v` homomorphism-count tensor-network lower bound (`3 ≤ v`):
`n ^ ((2 * v + 2) / 3) ≤ (homCountMap F (completeGraphHypergraph v) n hn).mapCost`. -/
theorem completeGraph_homCountMap_mapCost_ge (F : Type) [Field F] {v n : Nat}
    (hv : 3 ≤ v) (hn : 1 ≤ n) :
    n ^ ((2 * v + 2) / 3) ≤ (homCountMap F (completeGraphHypergraph v) n hn).mapCost := by
  have hNE : ∀ e : Fin (completeGraphHypergraph v).numE,
      ∃ x : Fin (completeGraphHypergraph v).numV, (completeGraphHypergraph v).inc e x = true :=
    fun e => ⟨((cliquePairs v).get e).1, (completeGraphHypergraph_inc_iff e _).mpr (Or.inl rfl)⟩
  have hLB := homCountMap_socketWidth_and_mapCost_ge (F := F) (completeGraphHypergraph v) hn
    (completeGraphHypergraph_numE_ge_two hv) hNE
  rw [branchWidth_completeGraphHypergraph hv] at hLB
  exact le_trans hLB.1 hLB.2

/-- Immediate `C([v], k)` homomorphism-count tensor-network lower bound (`3 ≤ k < v`, `Lemma 7.5`):
`n ^ v ≤ (homCountMap F (completeUniformHypergraph v k) n hn).mapCost`. -/
theorem completeUniform_homCountMap_mapCost_ge (F : Type) [Field F] {v k n : Nat}
    (hk : 3 ≤ k) (hkv : k < v) (hn : 1 ≤ n) :
    n ^ v ≤ (homCountMap F (completeUniformHypergraph v k) n hn).mapCost := by
  let P := completeUniformHypergraph v k
  let edges : List (Finset (Fin v)) := (Finset.powersetCard k (Finset.univ : Finset (Fin v))).toList
  have hE2 : 2 ≤ P.numE := by
    have hLen : P.numE = Nat.choose v k := by
      change edges.length = Nat.choose v k
      rw [Finset.length_toList, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have h1 : v ≤ Nat.choose v k := by
      have hC := choose_le_of_balanced (n := v) (a := 1) (k := k) (by omega) (by omega)
      rwa [Nat.choose_one_right] at hC
    omega
  have hNE : ∀ e : Fin P.numE, ∃ x : Fin P.numV, P.inc e x = true := fun e => by
    have hSetMem : edges.get ⟨e.1, e.2⟩ ∈ Finset.powersetCard k (Finset.univ : Finset (Fin v)) :=
      Finset.mem_toList.mp (List.get_mem _ _)
    have hCard : (edges.get ⟨e.1, e.2⟩).card = k := (Finset.mem_powersetCard.mp hSetMem).2
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (edges.get ⟨e.1, e.2⟩).card)
    exact ⟨x, show decide (x ∈ edges.get ⟨e.1, e.2⟩) = true from decide_eq_true hx⟩
  have hLB := homCountMap_socketWidth_and_mapCost_ge (F := F) P hn hE2 hNE
  rw [branchWidth_completeUniformHypergraph hk hkv] at hLB
  exact le_trans hLB.1 hLB.2

/-! ## Section 4: Kruskal Operator Lower Bound (`Lemma 7.6`) & `[AKK19-E2]` `ℓ = 1` Refutation -/

/-- Active sockets of `kruskalMap F ℓ n r` (`1 ≤ ℓ`) are all `ℓ` input sockets plus `none`. -/
theorem kruskalMap_activeSockets {R : Type} [CommRing R] {ℓ n r : Nat}
    (hℓ : 1 ≤ ℓ) (hn : 1 ≤ n) (hr : 1 ≤ r) :
    (kruskalMap R ℓ n r hn hr).activeSockets = Finset.univ := by
  ext id; cases id with
  | none =>
      simp only [SocketedMultilinearMap.mem_activeSockets, SocketedMultilinearMap.socketModes,
        kruskalMap, Finset.mem_univ, iff_true]
      exact ⟨KruskalMode.out ⟨0, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  | some s =>
      simp only [SocketedMultilinearMap.mem_activeSockets, SocketedMultilinearMap.socketModes,
        kruskalMap, Finset.mem_univ, iff_true]
      exact ⟨KruskalMode.rowIn s, Finset.mem_insert_self _ _⟩

/-- **`[AKK19-E2]` Mechanized `ℓ = 1` Refutation Witness of Unqualified `Lemma 7.6`:**
at `ℓ = 1, n = 2, r = 5` over any field `[Field F]`, the socket-width of `kruskalMap F 1 2 5` is at
most `2`, strictly refuting the unguarded `n ^ ⌈ℓ / 2⌉ * r = 2 ^ 1 * 5 = 10` socket-width claim
(`socketWidth ≤ 2 < 10`). -/
theorem kruskalMap_ell1_socketWidth_refutation (F : Type) [Field F] :
    let A := kruskalMap F 1 2 5 (by omega) (by omega)
    have hNE : A.activeSockets.Nonempty := by
      rw [kruskalMap_activeSockets (by omega)]; exact ⟨none, Finset.mem_univ _⟩
    socketWidth A hNE ≤ 2 ∧ 2 < 2 ^ ((1 + 1) / 2) * 5 := by
  intro A hNE
  have hAct : A.activeSockets = {some ⟨0, by omega⟩, none} := by
    rw [kruskalMap_activeSockets (by omega)]
    ext id; cases id with
    | none => simp
    | some s =>
        have hs : s = ⟨0, by omega⟩ := Fin.ext (by omega)
        simp [hs]
  let T : SocketTree A :=
    { tree := .node (.leaf (some ⟨0, by omega⟩)) (.leaf none)
      leaves_nodup := by simp [BTree.leaves]
      leaves_eq_active := by rw [hAct]; ext x; simp [BTree.leaves] }
  have hW : T.width ≤ 2 := by
    change (BTree.node (.leaf (some ⟨0, by omega⟩)) (.leaf none)).socketCutMaxRank A ≤ 2
    rw [BTree.socketCutMaxRank_le_iff]
    refine ⟨?_, ?_, Nat.zero_le _, Nat.zero_le _⟩
    · have hLeaf0 : (BTree.leaf (some (⟨0, by omega⟩ : Fin 1))).leaves.toFinset =
          ({some ⟨0, by omega⟩} : Finset (SocketId 1)) := by ext x; simp [BTree.leaves]
      rw [hLeaf0]
      have hCol : A.activeSockets \ ({some ⟨0, by omega⟩} : Finset (SocketId 1)) = {none} := by
        rw [hAct]; ext x; simp; cases x <;> simp
      have h1 := socketCutRank_le_colVol A ({some ⟨0, by omega⟩} : Finset (SocketId 1))
      have hVol : (kruskalModeTyping 1 2 5 (by omega) (by omega)).modeVol
          ((A.activeSockets \ {some ⟨0, by omega⟩}).biUnion A.socketModes) = 2 := by
        rw [hCol, Finset.singleton_biUnion]
        exact kruskalMap_outSocket_vol F (ℓ := 1) (n := 2) (r := 5) (by omega) (by omega)
      rw [hVol] at h1; exact h1
    · have hLeafN : (BTree.leaf (none : SocketId 1)).leaves.toFinset =
          ({none} : Finset (SocketId 1)) := by ext x; simp [BTree.leaves]
      rw [hLeafN]
      have h1 := socketCutRank_le_rowVol A ({none} : Finset (SocketId 1))
      have hVol : (kruskalModeTyping 1 2 5 (by omega) (by omega)).modeVol
          (({none} : Finset (SocketId 1)).biUnion A.socketModes) = 2 := by
        rw [Finset.singleton_biUnion]
        exact kruskalMap_outSocket_vol F (ℓ := 1) (n := 2) (r := 5) (by omega) (by omega)
      rw [hVol] at h1; exact h1
  exact ⟨le_trans (socketWidth_le_of_tree A hNE T) hW, by decide⟩

/-- **Exact Column Mode Count for `Lemma 7.6` (`[AKK19-E2]` typo correction `ℓ + 2 * (ℓ - u)`):**
for any subset `S_in ⊆ Fin ℓ` of `u` input sockets (`none ∉ S`), the complementary cut side
`activeSockets \ S` carries exactly `ℓ + 2 * (ℓ - S_in.card)` modes (correcting the paper's
`ℓ + 2 * (n - u)` typo). -/
theorem kruskalMap_cut_colModes_card {R : Type} [CommRing R] {ℓ n r : Nat}
    (hℓ : 1 ≤ ℓ) (hn : 1 ≤ n) (hr : 1 ≤ r) (S_in : Finset (Fin ℓ)) :
    let A := kruskalMap R ℓ n r hn hr
    ((A.activeSockets \ S_in.image Option.some).biUnion A.socketModes).card =
      ℓ + 2 * (ℓ - S_in.card) := by
  intro A
  have hCompl : A.activeSockets \ S_in.image Option.some =
      insert none ((Finset.univ \ S_in).image Option.some) := by
    rw [kruskalMap_activeSockets hℓ]; ext id; cases id with
    | none => simp
    | some s => simp
  rw [hCompl, Finset.biUnion_insert]
  have hDisj : Disjoint (A.socketModes none)
      (((Finset.univ \ S_in).image Option.some).biUnion A.socketModes) := by
    have hSing : ({none} : Finset (SocketId ℓ)).biUnion A.socketModes = A.socketModes none :=
      Finset.singleton_biUnion
    rw [← hSing]
    exact A.biUnion_socketModes_disjoint (Finset.disjoint_singleton_left.mpr (by simp))
  rw [Finset.card_union_of_disjoint hDisj]
  have hOutCard : (A.socketModes none).card = ℓ := by
    change (Finset.univ.image KruskalMode.out).card = ℓ
    rw [Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl),
      Finset.card_univ, Fintype.card_fin]
  have hInCard : (((Finset.univ \ S_in).image Option.some).biUnion A.socketModes).card =
      2 * (ℓ - S_in.card) := by
    rw [Finset.card_biUnion (fun a _ b _ hne => A.socketModes_pairwise_disjoint hne)]
    rw [Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
    have hEach : ∀ s ∈ Finset.univ \ S_in, (A.socketModes (some s)).card = 2 := fun s _ => by
      change ({KruskalMode.rowIn s, KruskalMode.colIn s} : Finset _).card = 2
      exact Finset.card_pair (by intro h; cases h)
    rw [Finset.sum_congr rfl hEach, Finset.sum_const, smul_eq_mul,
      Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, Nat.mul_comm]
  rw [hOutCard, hInCard]

/-- Tree-cut helper for `Lemma 7.6`: in every socket tree `T` of an `ℓ`-linear Kruskal operator
(`2 ≤ ℓ`), there is a proper subtree `sub` whose `none`-avoiding cut side `S_eff` satisfies
`(ℓ + 1) / 2 ≤ S_eff.card < ℓ`. -/
private theorem kruskal_exists_balanced_cut {ℓ : Nat} (hℓ : 2 ≤ ℓ)
    (t : BTree (SocketId ℓ)) (hNd : t.leaves.Nodup) (hFull : t.leaves.toFinset = Finset.univ) :
    ∃ sub, ProperSubtree sub t ∧
      let S_eff := if none ∈ sub.leaves.toFinset then
        Finset.univ \ sub.leaves.toFinset else sub.leaves.toFinset
      none ∉ S_eff ∧ (ℓ + 1) / 2 ≤ S_eff.card ∧ S_eff.card < ℓ := by
  classical
  let m := (ℓ + 1) / 2
  have hm1 : 1 ≤ m := by dsimp only [m]; omega
  have hml : m < ℓ := by dsimp only [m]; omega
  -- Helper: number of `some`-leaves in a subtree `u`.
  let inCount : BTree (SocketId ℓ) → Nat := fun u =>
    (u.leaves.toFinset.erase none).card
  have hLeafCount : ∀ u : BTree (SocketId ℓ), u.leaves.Nodup →
      (if none ∈ u.leaves.toFinset then inCount u + 1 else inCount u) = u.leaves.length := by
    intro u hu
    rw [← List.toFinset_card_of_nodup hu]
    dsimp only [inCount]
    split_ifs with h
    · exact Finset.card_erase_add_one h
    · rw [Finset.erase_eq_of_notMem h]
  have hInRoot : inCount t = ℓ := by
    dsimp only [inCount]; rw [hFull]
    have hEq : (Finset.univ : Finset (SocketId ℓ)).erase none = Finset.univ.image Option.some := by
      ext id; cases id <;> simp
    rw [hEq, Finset.card_image_of_injective _ (Option.some_injective _),
      Finset.card_univ, Fintype.card_fin]
  have hInNode : ∀ l r : BTree (SocketId ℓ), (BTree.node l r).leaves.Nodup →
      inCount (.node l r) = inCount l + inCount r := by
    intro l r hnd
    have hApp := List.nodup_append.mp hnd
    have hDisj : Disjoint (l.leaves.toFinset.erase none) (r.leaves.toFinset.erase none) :=
      Finset.disjoint_left.mpr fun x h1 h2 =>
        hApp.2.2 x (List.mem_toFinset.mp (Finset.mem_of_mem_erase h1)) x
          (List.mem_toFinset.mp (Finset.mem_of_mem_erase h2)) rfl
    dsimp only [inCount, BTree.leaves]
    rw [List.toFinset_append, Finset.erase_union_distrib, Finset.card_union_of_disjoint hDisj]
  -- Walk down any subtree `u` containing `none` with `ℓ - inCount u < m` (so `inCount u ≥ ℓ - m + 1 ≥ m`).
  have hWalk : ∀ u : BTree (SocketId ℓ),
      (u = t ∨ ProperSubtree u t) →
      u.leaves.Nodup →
      none ∈ u.leaves.toFinset →
      ℓ - inCount u < m →
      ∃ sub, ProperSubtree sub t ∧
        let S_eff := if none ∈ sub.leaves.toFinset then
          Finset.univ \ sub.leaves.toFinset else sub.leaves.toFinset
        none ∉ S_eff ∧ m ≤ S_eff.card ∧ S_eff.card < ℓ := by
    intro u
    induction u with
    | leaf id =>
        intro _ _ hMem hComp
        have hId : id = none := (by simpa [BTree.leaves] using hMem : none = id).symm
        subst hId
        have h0 : inCount (.leaf none) = 0 := by simp [inCount, BTree.leaves]
        rw [h0] at hComp; omega
    | node l r ihl ihr =>
        intro hPos hnd hMem hComp
        have hApp := List.nodup_append.mp hnd
        have hSum := hInNode l r hnd
        have hMkProper : ∀ {c : BTree (SocketId ℓ)}, ProperSubtree c (.node l r) → ProperSubtree c t := by
          intro c hc
          cases hPos with
          | inl hEq => exact hEq ▸ hc
          | inr hp =>
              have hTrans : ∀ {a b d : BTree (SocketId ℓ)},
                  ProperSubtree a b → ProperSubtree b d → ProperSubtree a d := by
                intro a b d hab hbd
                induction hbd with
                | left_child _ _ => exact .in_left hab
                | right_child _ _ => exact .in_right hab
                | in_left _ ih => exact .in_left (ih hab)
                | in_right _ ih => exact .in_right (ih hab)
              exact hTrans hc hp
        have hChildHelper : ∀ (a b : BTree (SocketId ℓ)),
            ProperSubtree a (.node l r) → ProperSubtree b (.node l r) →
            a.leaves.Nodup → b.leaves.Nodup →
            inCount (.node l r) = inCount a + inCount b →
            none ∉ a.leaves.toFinset → none ∈ b.leaves.toFinset →
            (∀ (hPosB : b = t ∨ ProperSubtree b t), b.leaves.Nodup → none ∈ b.leaves.toFinset →
              ℓ - inCount b < m → ∃ sub, ProperSubtree sub t ∧
                let S_eff := if none ∈ sub.leaves.toFinset then
                  Finset.univ \ sub.leaves.toFinset else sub.leaves.toFinset
                none ∉ S_eff ∧ m ≤ S_eff.card ∧ S_eff.card < ℓ) →
            ∃ sub, ProperSubtree sub t ∧
              let S_eff := if none ∈ sub.leaves.toFinset then
                Finset.univ \ sub.leaves.toFinset else sub.leaves.toFinset
              none ∉ S_eff ∧ m ≤ S_eff.card ∧ S_eff.card < ℓ := by
          intro a b haP hbP haNd hbNd hSumAB hNa hbIn ihB
          by_cases hCompB : ℓ - inCount b < m
          · exact ihB (Or.inr (hMkProper hbP)) hbNd hbIn hCompB
          · -- Now `ℓ - inCount b ≥ m`! Check if `inCount b ≥ 1`.
            by_cases hbPos : 1 ≤ inCount b
            · refine ⟨b, hMkProper hbP, ?_⟩
              simp only [hbIn, ↓reduceIte]
              have hCardCompl : (Finset.univ \ b.leaves.toFinset).card = ℓ - inCount b := by
                rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_option,
                  Fintype.card_fin, List.toFinset_card_of_nodup hbNd]
                have hLC := hLeafCount b hbNd
                simp only [hbIn, ↓reduceIte] at hLC
                omega
              exact ⟨by simp [hbIn], by omega, by omega⟩
            · -- `inCount b = 0`, so `inCount a = inCount (.node l r) ≥ ℓ - m + 1 ≥ m`!
              have hb0 : inCount b = 0 := by omega
              have haCard : a.leaves.toFinset.card = inCount a := by
                rw [List.toFinset_card_of_nodup haNd]
                have hLC := hLeafCount a haNd
                simp only [hNa, ↓reduceIte] at hLC
                exact hLC.symm
              by_cases haLt : inCount a < ℓ
              · refine ⟨a, hMkProper haP, ?_⟩
                have hSEq : (if none ∈ a.leaves.toFinset then Finset.univ \ a.leaves.toFinset
                    else a.leaves.toFinset) = a.leaves.toFinset := by simp [hNa]
                dsimp only; rw [hSEq]
                exact ⟨hNa, by dsimp only [m] at *; omega, by omega⟩
              · -- `inCount a = ℓ ≥ 2`, so `a = .node a1 a2`!
                have haEq : inCount a = ℓ := by
                  have hSub : a.leaves.toFinset.erase none ⊆ t.leaves.toFinset.erase none :=
                    Finset.erase_subset_erase _ (by rw [hFull]; exact Finset.subset_univ _)
                  have hLe := Finset.card_le_card hSub
                  change inCount a ≤ inCount t at hLe
                  rw [hInRoot] at hLe; omega
                cases a with
                | leaf x =>
                    have : inCount (.leaf x) ≤ 1 := by
                      dsimp only [inCount, BTree.leaves]
                      exact le_trans (Finset.card_le_card (Finset.erase_subset _ _)) (by simp)
                    omega
                | node a1 a2 =>
                    have haApp := List.nodup_append.mp haNd
                    have hSumA := hInNode a1 a2 haNd
                    have hNa1 : none ∉ a1.leaves.toFinset := fun h =>
                      hNa (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp h)))
                    have hNa2 : none ∉ a2.leaves.toFinset := fun h =>
                      hNa (List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_toFinset.mp h)))
                    have hPos1 : 1 ≤ inCount a1 := by
                      have hLC := hLeafCount a1 haApp.1; simp only [hNa1, ↓reduceIte] at hLC
                      have hne := a1.leaves_ne_nil
                      have hLPos : 0 < a1.leaves.length := List.length_pos_iff.mpr hne
                      omega
                    have hPos2 : 1 ≤ inCount a2 := by
                      have hLC := hLeafCount a2 haApp.2.1; simp only [hNa2, ↓reduceIte] at hLC
                      have hne := a2.leaves_ne_nil
                      have hLPos : 0 < a2.leaves.length := List.length_pos_iff.mpr hne
                      omega
                    have hTrans : ∀ {x y z : BTree (SocketId ℓ)},
                        ProperSubtree x y → ProperSubtree y z → ProperSubtree x z := by
                      intro x y z hxy hyz
                      induction hyz with
                      | left_child _ _ => exact .in_left hxy
                      | right_child _ _ => exact .in_right hxy
                      | in_left _ ih => exact .in_left (ih hxy)
                      | in_right _ ih => exact .in_right (ih hxy)
                    by_cases h1 : m ≤ inCount a1
                    · refine ⟨a1, hTrans (.left_child a1 a2) (hMkProper haP), ?_⟩
                      have hSEq : (if none ∈ a1.leaves.toFinset then
                          Finset.univ \ a1.leaves.toFinset else a1.leaves.toFinset) =
                          a1.leaves.toFinset := by simp [hNa1]
                      dsimp only; rw [hSEq]
                      have hC1 : a1.leaves.toFinset.card = inCount a1 := by
                        rw [List.toFinset_card_of_nodup haApp.1]
                        have hLC := hLeafCount a1 haApp.1
                        simp only [hNa1, ↓reduceIte] at hLC; exact hLC.symm
                      exact ⟨hNa1, by omega, by omega⟩
                    · refine ⟨a2, hTrans (.right_child a1 a2) (hMkProper haP), ?_⟩
                      have hSEq : (if none ∈ a2.leaves.toFinset then
                          Finset.univ \ a2.leaves.toFinset else a2.leaves.toFinset) =
                          a2.leaves.toFinset := by simp [hNa2]
                      dsimp only; rw [hSEq]
                      have hC2 : a2.leaves.toFinset.card = inCount a2 := by
                        rw [List.toFinset_card_of_nodup haApp.2.1]
                        have hLC := hLeafCount a2 haApp.2.1
                        simp only [hNa2, ↓reduceIte] at hLC; exact hLC.symm
                      exact ⟨hNa2, by dsimp only [m] at *; omega, by omega⟩
        have hMemLR : none ∈ l.leaves.toFinset ∨ none ∈ r.leaves.toFinset := by
          simpa [BTree.leaves, List.toFinset_append] using hMem
        rcases hMemLR with hInL | hInR
        · have hNr : none ∉ r.leaves.toFinset := fun h =>
            hApp.2.2 none (List.mem_toFinset.mp hInL) none (List.mem_toFinset.mp h) rfl
          exact hChildHelper r l (.right_child l r) (.left_child l r) hApp.2.1 hApp.1
            (by omega) hNr hInL ihl
        · have hNl : none ∉ l.leaves.toFinset := fun h =>
            hApp.2.2 none (List.mem_toFinset.mp h) none (List.mem_toFinset.mp hInR) rfl
          exact hChildHelper l r (.left_child l r) (.right_child l r) hApp.1 hApp.2.1
            hSum hNl hInR ihr
  exact hWalk t (Or.inl rfl) hNd (hFull ▸ Finset.mem_univ _) (by rw [hInRoot]; omega)

/-- **`Lemma 7.6` of AKK '19 (`[AKK19-E2]`-Repaired, `2 ≤ ℓ`):**
for `2 ≤ ℓ`, `1 ≤ n`, `1 ≤ r`, and any field `[Field F]`, the socket-width of `kruskalMap F ℓ n r`
satisfies `max (n ^ ℓ) (n ^ ((ℓ + 1) / 2) * r) ≤ socketWidth (kruskalMap F ℓ n r hn hr) _`. -/
theorem kruskalMap_socketWidth_ge (F : Type) [Field F] {ℓ n r : Nat}
    (hℓ : 2 ≤ ℓ) (hn : 1 ≤ n) (hr : 1 ≤ r) :
    let A := kruskalMap F ℓ n r hn hr
    have hNE : A.activeSockets.Nonempty := by
      rw [kruskalMap_activeSockets (by omega)]; exact ⟨none, Finset.mem_univ _⟩
    max (n ^ ℓ) (n ^ ((ℓ + 1) / 2) * r) ≤ socketWidth A hNE := by
  classical
  intro A hNE
  have hAct : A.activeSockets = Finset.univ := kruskalMap_activeSockets (by omega) hn hr
  refine le_socketWidth_of_forall_tree A hNE _ fun T => ?_
  have hTFull : T.tree.leaves.toFinset = Finset.univ := T.leaves_eq_active.trans hAct
  refine max_le ?_ ?_
  · -- Part 1: `n ^ ℓ ≤ T.width` via the leaf cut `{none}`.
    have hLeafProper : ∀ {α : Type} (x : α) (t : BTree α),
        x ∈ t.leaves → 2 ≤ t.leaves.length → ProperSubtree (.leaf x) t := by
      intro α x t
      induction t with
      | leaf a => intro _ h2; simp [BTree.leaves] at h2
      | node l r ihl ihr =>
          intro hx _
          rcases List.mem_append.mp hx with hl | hr'
          · cases l with
            | leaf a =>
                have : a = x := (List.mem_singleton.mp hl).symm
                subst this; exact .left_child _ _
            | node l1 l2 =>
                have hL2 : 2 ≤ (BTree.node l1 l2).leaves.length := by
                  simp only [BTree.leaves, List.length_append]
                  have h1 := List.length_pos_iff.mpr l1.leaves_ne_nil
                  have h2 := List.length_pos_iff.mpr l2.leaves_ne_nil; omega
                exact .in_left (ihl hl hL2)
          · cases r with
            | leaf a =>
                have : a = x := (List.mem_singleton.mp hr').symm
                subst this; exact .right_child _ _
            | node r1 r2 =>
                have hR2 : 2 ≤ (BTree.node r1 r2).leaves.length := by
                  simp only [BTree.leaves, List.length_append]
                  have h1 := List.length_pos_iff.mpr r1.leaves_ne_nil
                  have h2 := List.length_pos_iff.mpr r2.leaves_ne_nil; omega
                exact .in_right (ihr hr' hR2)
    have hLenT : 2 ≤ T.tree.leaves.length := by
      have hC := List.toFinset_card_of_nodup T.leaves_nodup
      rw [hTFull, Finset.card_univ, Fintype.card_option, Fintype.card_fin] at hC; omega
    have hNoneProp : ProperSubtree (.leaf none) T.tree :=
      hLeafProper none T.tree (List.mem_toFinset.mp (hTFull ▸ Finset.mem_univ _)) hLenT
    have hRankNone : n ^ ℓ ≤ socketCutRank A ({none} : Finset (SocketId ℓ)) := by
      let ι := Fin ℓ → Fin n
      have hCardι : Fintype.card ι = n ^ ℓ := by simp [ι]
      have hRowNone : ({none} : Finset (SocketId ℓ)).biUnion A.socketModes =
          Finset.univ.image KruskalMode.out := by
        rw [Finset.singleton_biUnion]; rfl
      let fRow : ι → ModePos (kruskalModeTyping ℓ n r hn hr)
          (({none} : Finset (SocketId ℓ)).biUnion A.socketModes) :=
        fun α m =>
          match h : m.1 with
          | .out s => α s
          | .rowIn s => False.elim (by
              have hx : KruskalMode.rowIn s ∈ Finset.univ.image KruskalMode.out := by
                rw [← hRowNone, ← h]; exact m.2
              simp at hx)
          | .colIn s => False.elim (by
              have hx : KruskalMode.colIn s ∈ Finset.univ.image KruskalMode.out := by
                rw [← hRowNone, ← h]; exact m.2
              simp at hx)
      let gCol : ι → ModePos (kruskalModeTyping ℓ n r hn hr)
          ((A.activeSockets \ {none}).biUnion A.socketModes) :=
        fun α m =>
          match m.1 with
          | .rowIn s => α s
          | .colIn _ => ⟨0, hr⟩
          | .out _ => ⟨0, hn⟩
      have hMemRow : ∀ s : Fin ℓ, KruskalMode.rowIn s ∈ A.allModes := fun s =>
        Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s,
          Finset.mem_insert_self _ _⟩)
      have hMemCol : ∀ s : Fin ℓ, KruskalMode.colIn s ∈ A.allModes := fun s =>
        Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s,
          Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
      have hMemOut : ∀ s : Fin ℓ, KruskalMode.out s ∈ A.allModes := fun s =>
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ s))
      have hDiag : ∀ α₁ α₂ : ι,
          socketCutFlattening A ({none} : Finset (SocketId ℓ)) (fRow α₁) (gCol α₂) =
            if α₁ = α₂ then (1 : F) else 0 := by
        intro α₁ α₂
        let jPos := gluePos (A.allModes_sub_cut_union ({none} : Finset (SocketId ℓ)))
          (fRow α₁) (gCol α₂)
        change (if (∀ s : Fin ℓ, (jPos ⟨.rowIn s, hMemRow s⟩).1 = (jPos ⟨.out s, hMemOut s⟩).1) ∧
            (∀ s₁ s₂ : Fin ℓ, (jPos ⟨.colIn s₁, hMemCol s₁⟩).1 = (jPos ⟨.colIn s₂, hMemCol s₂⟩).1)
          then (1 : F) else 0) = if α₁ = α₂ then (1 : F) else 0
        refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
        · funext s
          have h1 := h.1 s
          have hNotRow : KruskalMode.rowIn s ∉ ({none} : Finset (SocketId ℓ)).biUnion A.socketModes := by
            rw [hRowNone]; simp
          have hInOut : KruskalMode.out s ∈ ({none} : Finset (SocketId ℓ)).biUnion A.socketModes := by
            rw [hRowNone]; exact Finset.mem_image_of_mem _ (Finset.mem_univ s)
          dsimp only [jPos] at h1
          simp only [gluePos, hNotRow, hInOut, ↓reduceDIte, fRow, gCol] at h1
          exact Fin.ext h1.symm
        · subst h
          refine ⟨fun s => ?_, fun s₁ s₂ => ?_⟩
          · have hNotRow : KruskalMode.rowIn s ∉ ({none} : Finset (SocketId ℓ)).biUnion A.socketModes := by
              rw [hRowNone]; simp
            have hInOut : KruskalMode.out s ∈ ({none} : Finset (SocketId ℓ)).biUnion A.socketModes := by
              rw [hRowNone]; exact Finset.mem_image_of_mem _ (Finset.mem_univ s)
            dsimp only [jPos]
            simp only [gluePos, hNotRow, hInOut, ↓reduceDIte, fRow, gCol]
          · have hNot1 : KruskalMode.colIn s₁ ∉ ({none} : Finset (SocketId ℓ)).biUnion A.socketModes := by
              rw [hRowNone]; simp
            have hNot2 : KruskalMode.colIn s₂ ∉ ({none} : Finset (SocketId ℓ)).biUnion A.socketModes := by
              rw [hRowNone]; simp
            dsimp only [jPos]
            simp only [gluePos, hNot1, hNot2, ↓reduceDIte, gCol]
      rw [← hCardι]
      exact matrix_rank_ge_of_diag_submatrix (socketCutFlattening A _) fRow gCol (fun _ => 1)
        (fun _ => one_ne_zero) hDiag
    have hLeW : socketCutRank A ({none} : Finset (SocketId ℓ)) ≤ T.width := by
      have h1 := socketCutRank_le_socketCutMaxRank A hNoneProp
      have hLeafN : (BTree.leaf (none : SocketId ℓ)).leaves.toFinset = {none} := by
        ext x; simp [BTree.leaves]
      rw [hLeafN] at h1
      exact h1
    exact le_trans hRankNone hLeW
  · -- Part 2: `n ^ ((ℓ + 1) / 2) * r ≤ T.width` via `kruskal_exists_balanced_cut`.
    obtain ⟨sub, hSub, hCut⟩ := kruskal_exists_balanced_cut hℓ T.tree T.leaves_nodup hTFull
    let S_eff : Finset (SocketId ℓ) :=
      if none ∈ sub.leaves.toFinset then Finset.univ \ sub.leaves.toFinset else sub.leaves.toFinset
    have hNotNone : none ∉ S_eff := hCut.1
    have hLo : (ℓ + 1) / 2 ≤ S_eff.card := hCut.2.1
    have hHi : S_eff.card < ℓ := hCut.2.2
    have hRankRel : socketCutRank A S_eff ≤ T.width := by
      have hSubLe : socketCutRank A sub.leaves.toFinset ≤ T.width :=
        socketCutRank_le_socketCutMaxRank A hSub
      dsimp only [S_eff]
      split_ifs with hIn
      · rw [← hAct, socketCutRank_compl A (by rw [hAct]; exact Finset.subset_univ _)]
        exact hSubLe
      · exact hSubLe
    let S_in : Finset (Fin ℓ) := Finset.univ.filter fun s => some s ∈ S_eff
    have hSImg : S_eff = S_in.image Option.some := by
      ext id; cases id with
      | none => simp [S_in, hNotNone]
      | some s => simp [S_in]
    have hCardS : S_in.card = S_eff.card := by
      rw [hSImg, Finset.card_image_of_injective _ (Option.some_injective _)]
    have hSInNE : S_in.Nonempty := Finset.card_pos.mp (by omega)
    have hScNE : (Finset.univ \ S_in).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]; omega)
    obtain ⟨s0, hs0⟩ := hSInNE
    obtain ⟨s1, hs1⟩ := hScNE
    have hs1Not : s1 ∉ S_in := (Finset.mem_sdiff.mp hs1).2
    have hER : S_eff.biUnion A.socketModes =
        Finset.univ.filter fun m : KruskalMode ℓ =>
          (match m with
          | .rowIn s => decide (s ∈ S_in)
          | .colIn s => decide (s ∈ S_in)
          | .out _ => false) = true := by
      rw [hSImg]; ext m; cases m with
      | rowIn s => simp [A, SocketedMultilinearMap.socketModes, kruskalMap]
      | colIn s => simp [A, SocketedMultilinearMap.socketModes, kruskalMap]
      | out s => simp [A, SocketedMultilinearMap.socketModes, kruskalMap]
    let ι := (S_in → Fin n) × Fin r
    have hCardι : Fintype.card ι = n ^ S_in.card * r := by
      simp [ι, Fintype.card_prod, Fintype.card_fun]
    let fRow : ι → ModePos (kruskalModeTyping ℓ n r hn hr) (S_eff.biUnion A.socketModes) :=
      fun ⟨α, j⟩ m =>
        match h : m.1 with
        | .rowIn s =>
            have hs : s ∈ S_in := by simpa [hER, h] using m.2
            α ⟨s, hs⟩
        | .colIn _ => j
        | .out s => False.elim (by simpa [hER, h] using m.2)
    let gCol : ι → ModePos (kruskalModeTyping ℓ n r hn hr)
        ((A.activeSockets \ S_eff).biUnion A.socketModes) :=
      fun ⟨α, j⟩ m =>
        match m.1 with
        | .out s => if hs : s ∈ S_in then α ⟨s, hs⟩ else ⟨0, hn⟩
        | .rowIn _ => ⟨0, hn⟩
        | .colIn _ => j
    have hMemRow : ∀ s : Fin ℓ, KruskalMode.rowIn s ∈ A.allModes := fun s =>
      Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s,
        Finset.mem_insert_self _ _⟩)
    have hMemCol : ∀ s : Fin ℓ, KruskalMode.colIn s ∈ A.allModes := fun s =>
      Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s,
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
    have hMemOut : ∀ s : Fin ℓ, KruskalMode.out s ∈ A.allModes := fun s =>
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ s))
    have hDiag : ∀ p₁ p₂ : ι,
        socketCutFlattening A S_eff (fRow p₁) (gCol p₂) = if p₁ = p₂ then (1 : F) else 0 := by
      rintro ⟨α₁, j₁⟩ ⟨α₂, j₂⟩
      let jPos := gluePos (A.allModes_sub_cut_union S_eff) (fRow (α₁, j₁)) (gCol (α₂, j₂))
      change (if (∀ s : Fin ℓ, (jPos ⟨.rowIn s, hMemRow s⟩).1 = (jPos ⟨.out s, hMemOut s⟩).1) ∧
          (∀ s₁ s₂ : Fin ℓ, (jPos ⟨.colIn s₁, hMemCol s₁⟩).1 = (jPos ⟨.colIn s₂, hMemCol s₂⟩).1)
        then (1 : F) else 0) = if (α₁, j₁) = (α₂, j₂) then (1 : F) else 0
      refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
      · have hα : α₁ = α₂ := by
          funext ⟨s, hs⟩
          have h1 := h.1 s
          have hInR : KruskalMode.rowIn s ∈ S_eff.biUnion A.socketModes := by
            rw [hER]; simp [hs]
          have hOutNR : KruskalMode.out s ∉ S_eff.biUnion A.socketModes := by
            rw [hER]; simp
          dsimp only [jPos] at h1
          simp only [gluePos, hInR, hOutNR, ↓reduceDIte, fRow, gCol, hs] at h1
          exact Fin.ext h1
        have hj : j₁ = j₂ := by
          have h2 := h.2 s0 s1
          have h0R : KruskalMode.colIn s0 ∈ S_eff.biUnion A.socketModes := by
            rw [hER]; simp [hs0]
          have h1NR : KruskalMode.colIn s1 ∉ S_eff.biUnion A.socketModes := by
            rw [hER]; simp [hs1Not]
          dsimp only [jPos] at h2
          simp only [gluePos, h0R, h1NR, ↓reduceDIte, fRow, gCol] at h2
          exact Fin.ext h2
        rw [hα, hj]
      · cases h
        refine ⟨fun s => ?_, fun a b => ?_⟩
        · have hOutNR : KruskalMode.out s ∉ S_eff.biUnion A.socketModes := by
            rw [hER]; simp
          dsimp only [jPos]
          by_cases hs : s ∈ S_in
          · have hInR : KruskalMode.rowIn s ∈ S_eff.biUnion A.socketModes := by
              rw [hER]; simp [hs]
            simp only [gluePos, hInR, hOutNR, ↓reduceDIte, fRow, gCol, hs]
          · have hNotR : KruskalMode.rowIn s ∉ S_eff.biUnion A.socketModes := by
              rw [hER]; simp [hs]
            simp only [gluePos, hNotR, hOutNR, ↓reduceDIte, gCol, hs]
        · dsimp only [jPos]
          by_cases ha : a ∈ S_in <;> by_cases hb : b ∈ S_in
          · have haR : KruskalMode.colIn a ∈ S_eff.biUnion A.socketModes := by
              rw [hER]; simp [ha]
            have hbR : KruskalMode.colIn b ∈ S_eff.biUnion A.socketModes := by
              rw [hER]; simp [hb]
            simp only [gluePos, haR, hbR, ↓reduceDIte, fRow]
          · have haR : KruskalMode.colIn a ∈ S_eff.biUnion A.socketModes := by
              rw [hER]; simp [ha]
            have hbNR : KruskalMode.colIn b ∉ S_eff.biUnion A.socketModes := by
              rw [hER]; simp [hb]
            simp only [gluePos, haR, hbNR, ↓reduceDIte, fRow, gCol]
          · have haNR : KruskalMode.colIn a ∉ S_eff.biUnion A.socketModes := by
              rw [hER]; simp [ha]
            have hbR : KruskalMode.colIn b ∈ S_eff.biUnion A.socketModes := by
              rw [hER]; simp [hb]
            simp only [gluePos, haNR, hbR, ↓reduceDIte, fRow, gCol]
          · have haNR : KruskalMode.colIn a ∉ S_eff.biUnion A.socketModes := by
              rw [hER]; simp [ha]
            have hbNR : KruskalMode.colIn b ∉ S_eff.biUnion A.socketModes := by
              rw [hER]; simp [hb]
            simp only [gluePos, haNR, hbNR, ↓reduceDIte, gCol]
    have hRankSEff : n ^ S_in.card * r ≤ socketCutRank A S_eff := by
      rw [← hCardι]
      exact matrix_rank_ge_of_diag_submatrix (socketCutFlattening A S_eff) fRow gCol (fun _ => 1)
        (fun _ => one_ne_zero) hDiag
    have hMono : n ^ ((ℓ + 1) / 2) * r ≤ n ^ S_in.card * r :=
      Nat.mul_le_mul_right r (Nat.pow_le_pow_right hn (by omega))
    exact le_trans hMono (le_trans hRankSEff hRankRel)

/-- **All-`ℓ ≥ 1` Kruskal Operator Complexity Lower Bound (`kruskalMap_mapCost_ge`, `[AKK19-E2]`):**
for EVERY `1 ≤ ℓ`, `1 ≤ n`, `1 ≤ r`, and every field `[Field F]`,
`max (n ^ ℓ) (n ^ ((ℓ + 1) / 2) * r) ≤ (kruskalMap F ℓ n r hn hr).mapCost`
(using direct input-socket volume for `ℓ = 1` and repaired `Lemma 7.6` + `Theorem 1.4` for `2 ≤ ℓ`). -/
theorem kruskalMap_mapCost_ge (F : Type) [Field F] {ℓ n r : Nat}
    (hℓ : 1 ≤ ℓ) (hn : 1 ≤ n) (hr : 1 ≤ r) :
    max (n ^ ℓ) (n ^ ((ℓ + 1) / 2) * r) ≤ (kruskalMap F ℓ n r hn hr).mapCost := by
  by_cases h2 : 2 ≤ ℓ
  · have hW := kruskalMap_socketWidth_ge F h2 hn hr
    have hNum : (kruskalMap F ℓ n r hn hr).numSockets = ℓ + 1 := by
      rw [← (kruskalMap F ℓ n r hn hr).activeSockets_card, kruskalMap_activeSockets hℓ hn hr,
        Finset.card_univ, Fintype.card_option, Fintype.card_fin]
    exact le_trans hW (socketWidth_le_mapCost (kruskalMap F ℓ n r hn hr) (by omega))
  · have hℓ1 : ℓ = 1 := by omega
    subst hℓ1
    have hIn := (kruskalMap F 1 n r hn hr).inSocket_vol_le_mapCost ⟨0, by omega⟩
    rw [kruskalMap_inSocket_vol F hn hr] at hIn
    have hMax : max (n ^ 1) (n ^ ((1 + 1) / 2) * r) = n * r := by
      simp only [Nat.pow_one]
      have : (1 + 1) / 2 = 1 := by decide
      rw [this, Nat.pow_one]
      exact max_eq_right (Nat.le_mul_of_pos_right n (by omega))
    rw [hMax]; exact hIn

end PNP.AKK19SocketWidthFlatteningLowerBoundsTheorem
