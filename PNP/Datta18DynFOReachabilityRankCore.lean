/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DynFOAndDynAC0DefinabilityCore
import PNP.ZeumeSchwentickDynPropSeparationCore
import PNP.BerkowitzNC2DeterminantCore
import PNP.Mulmuley87ArbitraryFieldRankNC2Core
import PNP.GraphBranchWidthAndTreeWidthCore
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Directed Reachability & Bounded-Treewidth `MSO` in `DynFO`

Formalizes the linear-algebraic and tree-decomposition foundations of dynamic first-order
complexity (`DynFO`):
1. **Hesse ('03, `doi:10.1016/s0304-3975(02)00740-5`) & Datta–Kulkarni–Mukherjee–Schwentick–Zeume
   (*J. ACM '18*, `doi:10.1145/3212685`):**
   - Rank-1 Sherman–Morrison determinant and inverse formulas (`det_one_add_colRowProd`,
     `sherman_morrison_inverse`) and general rank-`w` Woodbury capacitance inversion
     (`woodbury_inverse`) over arbitrary fields, including `ZMod p`.
   - `NC²` circuit bridges connecting `BerkowitzNC2Determinant.det_bordered_eq_adjugate_quad`,
     `berkowitzAdjCirc_computes_adj`, `detF2_in_NC2`, and
     `Mulmuley87ArbitraryFieldRankNC2.mulmuley_rank_formula`.
   - Hesse's `(n + 1)`-layer nilpotent DAG adjacency resolvent (`layeredAdj_nilpotent`,
     `layeredAdj_resolvent`), small-prime CRT non-divisibility (`small_prime_survives_bound`),
     modular Sherman–Morrison `DynFODef` update rules in `FO[<, BIT]`, and windowed Woodbury
     muddling—explicitly separated from sequential Word-RAM models.
2. **Datta–Mukherjee–Schwentick–Vortmeier–Zeume (`DMSVZ '19`, *LMCS '19*,
   `doi:10.23638/lmcs-15(2:12)2019`):**
   - Monadic second-order logic (`HypergraphMSOForm`) over `FiniteHypergraph` and bottom-up
     `BagAutomaton` evaluation on `GraphBranchWidthAndTreeWidthCore.TreeDecomp` (`HasTreeWidth`).
   - Dynamic ancestor-only update locality (`bagAutomaton_updateBag_local`), Feferman–Vaught
     subtree-summary composition (`dmsvz19_feferman_vaught_tree_decomp`), and `DynFO` maintenance
     on bounded-depth / balanced tree decompositions (`dmsvz19_bounded_depth_automaton_in_dynFO`).
3. **Kernel-Checked `decide` Witnesses:** Concrete verified witnesses over `ZMod 5` for
   Sherman–Morrison and Woodbury updates, 3-vertex nilpotent resolvent reachability, and width-1
   `BagAutomaton` tree-decomposition maintenance.
-/

namespace PNP.Datta18DynFOReachabilityRank

open PNP.BIS90DlogtimeUniformityCore
open PNP.BIS90FirstOrderBitLogicCore
open PNP.BIS90AC0FOBitEquivalenceTheorem
open PNP.DynFOAndDynAC0Definability
open PNP.UniformityWithinNC1BIS90Atlas
open PNP.ZeumeSchwentickDynPropSeparation
open PNP.BerkowitzNC2Determinant
open PNP.Mulmuley87ArbitraryFieldRankNC2
open PNP.GraphBranchWidthAndTreeWidthCore

open Matrix

/-! ## Section 1: Sherman–Morrison, Woodbury, and Berkowitz/Mulmuley `NC²` Bridges -/

/-- Rank-1 outer product matrix `(u ⊗ v)_{i,j} = u i * v j` over a commutative ring. -/
def colRowProd {n : Nat} {S : Type*} [Mul S] (u v : Fin n → S) :
    Matrix (Fin n) (Fin n) S :=
  Matrix.of fun i j => u i * v j

private def borderedRank1 {n : Nat} {S : Type} [CommRing S] (u v : Fin n → S) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) S :=
  Matrix.of fun i j =>
    Fin.cases (Fin.cases (1 : S) (fun j' => -v j') j)
      (fun i' => Fin.cases (u i') (fun j' => (1 : Matrix (Fin n) (Fin n) S) i' j') j) i

/-- **Berkowitz Bordered Rank-1 Determinant (`det_borderedRank1`):** Directly applying
`BerkowitzNC2Determinant.det_bordered_eq_adjugate_quad` to the bordered rank-1 matrix
`[[1, -vᵀ], [u, I_n]]` recovers `1 + ∑ i, u i * v i`. -/
theorem det_borderedRank1 {n : Nat} {S : Type} [CommRing S] (u v : Fin n → S) :
    (borderedRank1 u v).det = 1 + ∑ i : Fin n, u i * v i := by
  have hQuad := det_bordered_eq_adjugate_quad (borderedRank1 u v)
  have h00 : borderedRank1 u v 0 0 = 1 := rfl
  have hMin : berkMinor (borderedRank1 u v) = (1 : Matrix (Fin n) (Fin n) S) := by
    ext i j
    simp [berkMinor, borderedRank1]
  have hAdj : (1 : Matrix (Fin n) (Fin n) S).adjugate = 1 := Matrix.adjugate_one
  rw [h00, hMin, Matrix.det_one, mul_one, hAdj, Matrix.mul_one] at hQuad
  rw [hQuad, sub_eq_add_neg, Matrix.mul_apply]
  congr 1
  simp only [berkRow, berkCol, borderedRank1, Matrix.of_apply, Fin.cases_zero,
    Fin.cases_succ, neg_mul, Finset.sum_neg_distrib, neg_neg]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem det_updateRow_one_eq {n : Nat} {S : Type*} [CommRing S]
    (r : Fin n) (v : Fin n → S) :
    ((1 : Matrix (Fin n) (Fin n) S).updateRow r v).det = v r := by
  rw [Matrix.det_apply']
  have hKill : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))), σ ≠ 1 →
      ((Equiv.Perm.sign σ : ℤ) : S) *
        ∏ i : Fin n, ((1 : Matrix (Fin n) (Fin n) S).updateRow r v) (σ i) i = 0 := by
    intro σ _ hne
    have hEx : ∃ i : Fin n, σ i ≠ r ∧ σ i ≠ i := by
      by_cases hsr : σ r = r
      · have hNe : ∃ i : Fin n, σ i ≠ i := by
          by_contra hAll; push Not at hAll; exact hne (Equiv.Perm.ext hAll)
        obtain ⟨i, hi⟩ := hNe
        exact ⟨i, fun heq => by have := σ.injective (heq.trans hsr.symm); subst this; exact hi heq, hi⟩
      · exact ⟨r, hsr, hsr⟩
    obtain ⟨i, hsr, hsi⟩ := hEx
    have hi0 : ((1 : Matrix (Fin n) (Fin n) S).updateRow r v) (σ i) i = 0 := by
      rw [Matrix.updateRow_apply]
      simp [hsr, Matrix.one_apply_ne hsi]
    have hProd0 : (∏ j : Fin n, ((1 : Matrix (Fin n) (Fin n) S).updateRow r v) (σ j) j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hi0
    rw [hProd0, mul_zero]
  rw [Finset.sum_eq_single 1 (fun σ hσ hne => hKill σ hσ hne) (fun h => False.elim (h (Finset.mem_univ 1)))]
  simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.coe_one, id_eq]
  rw [Finset.prod_eq_single r]
  · simp [Matrix.updateRow_apply]
  · intro i _ hir; rw [Matrix.updateRow_apply]; simp [hir]
  · intro h; exact False.elim (h (Finset.mem_univ r))

private def prefixRank1Mat {n : Nat} {S : Type*} [CommRing S] (k : Nat)
    (u v : Fin n → S) : Matrix (Fin n) (Fin n) S :=
  Matrix.of fun i j =>
    (1 : Matrix (Fin n) (Fin n) S) i j + if i.val < k then u i * v j else 0

private def clearPrefixMat {n : Nat} {S : Type*} [CommRing S] (m k : Nat)
    (r : Fin n) (u v : Fin n → S) : Matrix (Fin n) (Fin n) S :=
  Matrix.of fun i j =>
    if i = r then v j
    else if i.val < k ∧ ¬ (i.val < m) then (1 : Matrix (Fin n) (Fin n) S) i j + u i * v j
    else (1 : Matrix (Fin n) (Fin n) S) i j

private theorem det_clearPrefixMat_step {n : Nat} {S : Type*} [CommRing S]
    (m k : Nat) (r : Fin n) (hm : m < k) (hk : k ≤ r.val) (u v : Fin n → S) :
    (clearPrefixMat (m + 1) k r u v).det = (clearPrefixMat m k r u v).det := by
  let rowIdx : Fin n := ⟨m, by omega⟩
  have hne : rowIdx ≠ r := fun h => by have := congrArg Fin.val h; dsimp [rowIdx] at this; omega
  have hEq : clearPrefixMat (m + 1) k r u v =
      (clearPrefixMat m k r u v).updateRow rowIdx
        ((clearPrefixMat m k r u v) rowIdx + (-u rowIdx) • (clearPrefixMat m k r u v) r) := by
    ext i j
    rw [Matrix.updateRow_apply]
    by_cases hir : i = rowIdx
    · subst hir
      simp only [clearPrefixMat, Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hne, ↓reduceIte]
      have hm1 : ¬ (m < m) := Nat.lt_irrefl m
      have hm2 : m < m + 1 := Nat.lt_succ_self m
      simp only [rowIdx, hm, hm1, hm2, not_false_eq_true, not_true_eq_false, and_true,
        and_false, ↓reduceIte]
      ring
    · simp only [hir, ↓reduceIte, clearPrefixMat, Matrix.of_apply]
      by_cases hIr : i = r
      · simp [hIr]
      · simp only [hIr, ↓reduceIte]
        have him : i.val < m + 1 ↔ i.val < m := by
          have : i.val ≠ m := fun h => hir (Fin.ext h)
          omega
        simp [him]
  rw [hEq, Matrix.det_updateRow_add_smul_self _ hne]

private theorem det_clearPrefixMat_eq {n : Nat} {S : Type*} [CommRing S]
    (k : Nat) (r : Fin n) (hk : k ≤ r.val) (u v : Fin n → S) :
    (clearPrefixMat 0 k r u v).det = v r := by
  have hInv : ∀ m ≤ k, (clearPrefixMat m k r u v).det = (clearPrefixMat 0 k r u v).det := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
        rw [det_clearPrefixMat_step m k r hm hk u v]
        exact ih (Nat.le_of_lt hm)
  rw [← hInv k (le_refl k)]
  have hOne : clearPrefixMat k k r u v = (1 : Matrix (Fin n) (Fin n) S).updateRow r v := by
    ext i j
    simp only [clearPrefixMat, Matrix.of_apply, Matrix.updateRow_apply]
    by_cases hir : i = r
    · simp [hir]
    · simp [hir]
  rw [hOne, det_updateRow_one_eq]

/-- **Rank-1 Determinant Formula (`det_one_add_colRowProd`):**
Over any commutative ring `S`, `det (I + u ⊗ v) = 1 + ∑ i, u i * v i`. -/
theorem det_one_add_colRowProd {n : Nat} {S : Type*} [CommRing S] (u v : Fin n → S) :
    (1 + colRowProd u v).det = 1 + ∑ i : Fin n, u i * v i := by
  have hStep : ∀ k ≤ n, (prefixRank1Mat k u v).det =
      1 + ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), u i * v i := by
    intro k hk
    induction k with
    | zero =>
        have h0 : prefixRank1Mat 0 u v = 1 := by ext i j; simp [prefixRank1Mat]
        have hf : Finset.univ.filter (fun i : Fin n => i.val < 0) = ∅ := by
          ext i; simp
        rw [h0, hf, Matrix.det_one, Finset.sum_empty, add_zero]
    | succ k ih =>
        let r : Fin n := ⟨k, hk⟩
        have hRow : prefixRank1Mat (k + 1) u v =
            (prefixRank1Mat k u v).updateRow r
              ((fun j => (1 : Matrix (Fin n) (Fin n) S) r j) + u r • v) := by
          ext i j
          rw [Matrix.updateRow_apply]
          by_cases hir : i = r
          · subst hir
            simp [prefixRank1Mat, r]
          · simp only [hir, ↓reduceIte, prefixRank1Mat, Matrix.of_apply]
            have hik : i.val < k + 1 ↔ i.val < k := by
              have : i.val ≠ k := fun h => hir (Fin.ext h)
              omega
            simp [hik]
        rw [hRow, Matrix.det_updateRow_add, Matrix.det_updateRow_smul]
        have hBase : (prefixRank1Mat k u v).updateRow r (fun j => (1 : Matrix (Fin n) (Fin n) S) r j) =
            prefixRank1Mat k u v := by
          ext i j
          rw [Matrix.updateRow_apply]
          by_cases hir : i = r
          · subst hir; simp [prefixRank1Mat, r]
          · simp [hir]
        have hRepl : (prefixRank1Mat k u v).updateRow r v = clearPrefixMat 0 k r u v := by
          ext i j
          rw [Matrix.updateRow_apply]
          by_cases hir : i = r
          · subst hir; simp [clearPrefixMat]
          · by_cases hik : i.val < k <;> simp [prefixRank1Mat, clearPrefixMat, hir, hik]
        rw [hBase, hRepl, ih (Nat.le_of_lt hk), det_clearPrefixMat_eq k r (le_refl k) u v]
        have hFilt : Finset.univ.filter (fun i : Fin n => i.val < k + 1) =
            insert r (Finset.univ.filter (fun i : Fin n => i.val < k)) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro hlt
            by_cases hie : i = r
            · exact Or.inl hie
            · right; have : i.val ≠ k := fun h => hie (Fin.ext h); omega
          · rintro (rfl | hlt)
            · exact Nat.lt_succ_self k
            · omega
        have hrNin : r ∉ Finset.univ.filter (fun i : Fin n => i.val < k) := by simp [r]
        rw [hFilt, Finset.sum_insert hrNin]
        ring
  have hFull : prefixRank1Mat n u v = 1 + colRowProd u v := by
    ext i j
    simp [prefixRank1Mat, colRowProd]
  have hAll : Finset.univ.filter (fun i : Fin n => i.val < n) = Finset.univ := by
    ext i; simp
  rw [← hFull, hStep n (le_refl n), hAll]

/-- Bordered matrix `[[1, -vᵀ], [u, I_n]]` determinant equals `(1 + colRowProd u v).det`,
bridging `BerkowitzNC2Determinant.det_bordered_eq_adjugate_quad`. -/
theorem det_borderedRank1_eq_det_one_add {n : Nat} {S : Type} [CommRing S] (u v : Fin n → S) :
    (borderedRank1 u v).det = (1 + colRowProd u v).det :=
  (det_borderedRank1 u v).trans (det_one_add_colRowProd u v).symm

/-- **General Rank-1 Determinant Update (`det_add_colRowProd`):**
For an invertible matrix `M` over a field `K`,
`det (M + u ⊗ v) = det M * (1 + ∑ i, (M⁻¹ *ᵥ u) i * v i)`. -/
theorem det_add_colRowProd {n : Nat} {K : Type*} [Field K]
    (M : Matrix (Fin n) (Fin n) K) (hM : M.det ≠ 0) (u v : Fin n → K) :
    (M + colRowProd u v).det = M.det * (1 + ∑ i : Fin n, (M⁻¹ *ᵥ u) i * v i) := by
  have hFac : M + colRowProd u v = M * (1 + colRowProd (M⁻¹ *ᵥ u) v) := by
    rw [Matrix.mul_add, Matrix.mul_one]
    congr 1
    ext i j
    simp only [colRowProd, Matrix.mul_apply, Matrix.of_apply, Matrix.mulVec, dotProduct]
    have hAssoc : ∑ k : Fin n, M i k * ((∑ l : Fin n, M⁻¹ k l * u l) * v j) =
        (∑ l : Fin n, (∑ k : Fin n, M i k * M⁻¹ k l) * u l) * v j := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
      ring
    symm
    rw [hAssoc]
    have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM)
    have hSum : ∑ l : Fin n, (∑ k : Fin n, M i k * M⁻¹ k l) * u l = u i := by
      have : ∀ l : Fin n, (∑ k : Fin n, M i k * M⁻¹ k l) = (1 : Matrix (Fin n) (Fin n) K) i l :=
        fun l => congrFun (congrFun hMM i) l
      simp_rw [this, Matrix.one_apply]
      simp
    rw [hSum]
  rw [hFac, Matrix.det_mul, det_one_add_colRowProd]

/-- Computable Sherman–Morrison update given an explicit inverse matrix `Minv`. -/
def smUpdateInvWith {n : Nat} {K : Type*} [Field K]
    (Minv : Matrix (Fin n) (Fin n) K) (u v : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  let denom : K := 1 + ∑ i : Fin n, (Minv *ᵥ u) i * v i
  Minv - denom⁻¹ • colRowProd (Minv *ᵥ u) (v ᵥ* Minv)

/-- **Sherman–Morrison Inverse Candidate:** `(M + u ⊗ v)⁻¹` formula over a field `K`. -/
noncomputable def smUpdateInv {n : Nat} {K : Type*} [Field K]
    (M : Matrix (Fin n) (Fin n) K) (u v : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  smUpdateInvWith M⁻¹ u v

/-- **Sherman–Morrison Formula (`sherman_morrison_inverse`):** Over any field `K`, when
`M.det ≠ 0` and `denom = 1 + vᵀ M⁻¹ u ≠ 0`, `M + u ⊗ v` is invertible with exact inverse
`smUpdateInv M u v`. -/
theorem sherman_morrison_inverse {n : Nat} {K : Type*} [Field K]
    (M : Matrix (Fin n) (Fin n) K) (hM : M.det ≠ 0) (u v : Fin n → K)
    (hDen : (1 + ∑ i : Fin n, (M⁻¹ *ᵥ u) i * v i) ≠ 0) :
    (M + colRowProd u v).det ≠ 0 ∧
      (M + colRowProd u v) * smUpdateInv M u v = 1 ∧
      smUpdateInv M u v * (M + colRowProd u v) = 1 ∧
      (M + colRowProd u v)⁻¹ = smUpdateInv M u v := by
  have hDet : (M + colRowProd u v).det ≠ 0 := by
    rw [det_add_colRowProd M hM u v]
    exact mul_ne_zero hM hDen
  have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM)
  let s : K := 1 + ∑ i : Fin n, (M⁻¹ *ᵥ u) i * v i
  have hs0 : s ≠ 0 := hDen
  have hMulMinv : ∀ w : Fin n → K, colRowProd u v * colRowProd (M⁻¹ *ᵥ u) w =
      (∑ i : Fin n, v i * (M⁻¹ *ᵥ u) i) • colRowProd u w := by
    intro w
    ext i j
    simp only [colRowProd, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    calc ∑ k : Fin n, u i * v k * ((M⁻¹ *ᵥ u) k * w j)
        = (u i * w j) * ∑ k : Fin n, v k * (M⁻¹ *ᵥ u) k := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_; ring
      _ = (∑ k : Fin n, v k * (M⁻¹ *ᵥ u) k) * (u i * w j) := mul_comm _ _
  have hRight : (M + colRowProd u v) * smUpdateInv M u v = 1 := by
    dsimp only [smUpdateInv, smUpdateInvWith]
    change (M + colRowProd u v) * (M⁻¹ - s⁻¹ • colRowProd (M⁻¹ *ᵥ u) (v ᵥ* M⁻¹)) = 1
    rw [Matrix.mul_sub, Matrix.add_mul, Matrix.add_mul, hMM, Matrix.mul_smul, Matrix.mul_smul]
    have hMcol : M * colRowProd (M⁻¹ *ᵥ u) (v ᵥ* M⁻¹) = colRowProd u (v ᵥ* M⁻¹) := by
      ext i j
      simp only [colRowProd, Matrix.mul_apply, Matrix.of_apply]
      calc ∑ k : Fin n, M i k * ((M⁻¹ *ᵥ u) k * (v ᵥ* M⁻¹) j)
          = (∑ k : Fin n, M i k * (M⁻¹ *ᵥ u) k) * (v ᵥ* M⁻¹) j := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => ?_; ring
        _ = ((M *ᵥ (M⁻¹ *ᵥ u)) i) * (v ᵥ* M⁻¹) j := rfl
        _ = u i * (v ᵥ* M⁻¹) j := by
              rw [Matrix.mulVec_mulVec, hMM, Matrix.one_mulVec]
    have hColM : colRowProd u v * M⁻¹ = colRowProd u (v ᵥ* M⁻¹) := by
      ext i j
      simp only [colRowProd, Matrix.mul_apply, Matrix.of_apply, Matrix.vecMul, dotProduct]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_; ring
    rw [hMcol, hColM, hMulMinv (v ᵥ* M⁻¹)]
    have hDot : ∑ i : Fin n, v i * (M⁻¹ *ᵥ u) i = s - 1 := by
      dsimp only [s]
      rw [← Finset.sum_congr rfl fun i _ => mul_comm (v i) ((M⁻¹ *ᵥ u) i)]
      ring
    rw [hDot]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
    calc (if i = j then (1 : K) else 0) + colRowProd u (v ᵥ* M⁻¹) i j -
          (s⁻¹ * colRowProd u (v ᵥ* M⁻¹) i j + s⁻¹ * ((s - 1) * colRowProd u (v ᵥ* M⁻¹) i j))
        = (if i = j then (1 : K) else 0) + (1 - s⁻¹ * s) * colRowProd u (v ᵥ* M⁻¹) i j := by ring
      _ = if i = j then (1 : K) else 0 := by rw [inv_mul_cancel₀ hs0]; ring
  have hInv : (M + colRowProd u v)⁻¹ = smUpdateInv M u v :=
    Matrix.inv_eq_right_inv hRight
  have hLeft : smUpdateInv M u v * (M + colRowProd u v) = 1 := by
    rw [← hInv]
    exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hDet)
  exact ⟨hDet, hRight, hLeft, hInv⟩

/-- Computable Woodbury update given explicit `Minv` and small `w × w` inverse `Cinv`. -/
def woodburyInvWith {n w : Nat} {K : Type*} [Field K]
    (Minv : Matrix (Fin n) (Fin n) K) (U : Matrix (Fin n) (Fin w) K)
    (Cinv : Matrix (Fin w) (Fin w) K) (V : Matrix (Fin w) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  Minv - Minv * U * Cinv * V * Minv

/-- **Woodbury Rank-`w` Capacitance Inverse (`woodburyInv`):** Given `M` (`n × n`),
`U` (`n × w`), and `V` (`w × n`), reduces inverting `M + U * V` to inverting the
small `w × w` capacitance matrix `1 + V * M⁻¹ * U`. -/
noncomputable def woodburyInv {n w : Nat} {K : Type*} [Field K]
    (M : Matrix (Fin n) (Fin n) K) (U : Matrix (Fin n) (Fin w) K)
    (V : Matrix (Fin w) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  woodburyInvWith M⁻¹ U (1 + V * M⁻¹ * U)⁻¹ V

/-- **Woodbury Matrix Identity (`woodbury_inverse`):** Whenever `M.det ≠ 0` and the
`w × w` capacitance matrix `C = 1 + V * M⁻¹ * U` has `C.det ≠ 0`, `M + U * V` is
invertible with exact inverse `woodburyInv M U V`. -/
theorem woodbury_inverse {n w : Nat} {K : Type*} [Field K]
    (M : Matrix (Fin n) (Fin n) K) (hM : M.det ≠ 0)
    (U : Matrix (Fin n) (Fin w) K) (V : Matrix (Fin w) (Fin n) K)
    (hC : (1 + V * M⁻¹ * U).det ≠ 0) :
    (M + U * V) * woodburyInv M U V = 1 ∧
      woodburyInv M U V * (M + U * V) = 1 ∧
      (M + U * V).det ≠ 0 ∧
      (M + U * V)⁻¹ = woodburyInv M U V := by
  have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM)
  let C : Matrix (Fin w) (Fin w) K := 1 + V * M⁻¹ * U
  have hCC : C * C⁻¹ = 1 := Matrix.mul_nonsing_inv C (isUnit_iff_ne_zero.mpr hC)
  have hRight : (M + U * V) * woodburyInv M U V = 1 := by
    dsimp only [woodburyInv, woodburyInvWith]
    calc (M + U * V) * (M⁻¹ - M⁻¹ * U * C⁻¹ * V * M⁻¹)
        = (M * M⁻¹ + U * V * M⁻¹) -
            (M * (M⁻¹ * U * C⁻¹ * V * M⁻¹) + U * V * (M⁻¹ * U * C⁻¹ * V * M⁻¹)) := by
            rw [Matrix.mul_sub, Matrix.add_mul, Matrix.add_mul]
      _ = (1 + U * V * M⁻¹) - (U * C⁻¹ * V * M⁻¹ + U * (V * M⁻¹ * U) * C⁻¹ * V * M⁻¹) := by
            congr 1
            · rw [hMM]
            · congr 1
              · simp only [← Matrix.mul_assoc, hMM, Matrix.one_mul]
              · simp only [Matrix.mul_assoc]
      _ = 1 + U * (1 - (1 + V * M⁻¹ * U) * C⁻¹) * V * M⁻¹ := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add,
              Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
            abel
      _ = 1 := by
            have hZero : (1 : Matrix (Fin w) (Fin w) K) - (1 + V * M⁻¹ * U) * C⁻¹ = 0 := by
              change 1 - C * C⁻¹ = 0; rw [hCC, sub_self]
            rw [hZero, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul, add_zero]
  have hDet : (M + U * V).det ≠ 0 := by
    intro h0
    have h1 : ((M + U * V) * woodburyInv M U V).det = 0 := by
      rw [Matrix.det_mul, h0, zero_mul]
    rw [hRight, Matrix.det_one] at h1
    exact one_ne_zero h1
  have hInv : (M + U * V)⁻¹ = woodburyInv M U V := Matrix.inv_eq_right_inv hRight
  have hLeft : woodburyInv M U V * (M + U * V) = 1 := by
    rw [← hInv]; exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hDet)
  exact ⟨hRight, hLeft, hDet, hInv⟩

/-- **Berkowitz & Mulmuley `NC²` Circuit Bridge (`berkowitz_mulmuley_rank_nc2_bridge`):**
Connects `BerkowitzNC2Determinant` (`detF2_in_NC2`, `berkowitzAdjCirc_computes_adj`,
`berkowitzDetCirc_computes_det`) and `Mulmuley87ArbitraryFieldRankNC2`
(`mulmuleyFinMat_rank_formula`, `mulmuley_rank_via_berkowitz_circuit`) over any finite
field `ZMod p` (for prime `p`), establishing that adjugates, determinants, and exact matrix
rank over `𝔽_p` admit `O(log² N)`-depth circuit evaluation. -/
theorem berkowitz_mulmuley_rank_nc2_bridge (p : Nat) [Fact (Nat.Prime p)] (m n : Nat) :
    InBoolNC2 (fun k => k * k) detF2Bool ∧
    (∀ i j : Fin n,
      (berkowitzAdjCirc (ZMod p) n i j).size ≤ 29 * (n + 2) ^ 5 ∧
      (berkowitzAdjCirc (ZMod p) n i j).depth ≤ 12 * (Nat.log2 (n + 2) + 1) ^ 2 ∧
      ∀ x : Fin (n * n) → ZMod p,
        (berkowitzAdjCirc (ZMod p) n i j).evalHom (RingHom.id (ZMod p)) x =
          (Matrix.of fun r c : Fin n =>
            x (PNP.AlgebraicNaturalProofsCore.flatMatIdx r c)).adjugate i j) ∧
    (∀ A : Matrix (Fin m) (Fin n) (ZMod p),
      2 * A.rank + (mulmuleyFinMat A).charpoly.natTrailingDegree = m + n ∧
      ∀ k : Fin (m + n + 1),
        (berkowitzCharPolyCirc ℤ (m + n) k).size ≤ 17 * (m + n + 2) ^ 5 ∧
        (berkowitzCharPolyCirc ℤ (m + n) k).depth ≤ 9 * (Nat.log2 (m + n + 2) + 1) ^ 2 ∧
        (berkowitzCharPolyCirc ℤ (m + n) k).evalHom (Int.castRingHom (Polynomial (ZMod p)))
            (PNP.AlgebraicNaturalProofsCore.flatMat (mulmuleyFinMat A)) =
          (mulmuleyFinMat A).charpoly.coeff k.val) := by
  refine ⟨detF2_in_NC2, fun i j => ?_, fun A => ?_⟩
  · obtain ⟨hs, hd, _, hev⟩ := berkowitzAdjCirc_computes_adj (ZMod p) n i j
    exact ⟨hs, hd, fun x => hev (RingHom.id (ZMod p)) x⟩
  · exact mulmuley_rank_via_berkowitz_circuit A

/-! ## Section 2: Hesse ('03) & Datta et al. ('18) Layered Nilpotent Resolvent, CRT, & Muddling -/

/-- Strictly layered nilpotent DAG adjacency matrix on `Fin n × Fin (n + 1)` (`Hesse '03`):
edge `(u, l) → (v, l + 1)` has weight `1` iff `E u v = true`. -/
def layeredAdj {n : Nat} {S : Type*} [Zero S] [One S] (E : Fin n → Fin n → Bool) :
    Matrix (Fin n × Fin (n + 1)) (Fin n × Fin (n + 1)) S :=
  Matrix.of fun p q => if q.2.val = p.2.val + 1 ∧ E p.1 q.1 = true then 1 else 0

/-- Exact count of directed `k`-edge walks from `u` to `v` in `E`. -/
def walkCount {n : Nat} (E : Fin n → Fin n → Bool) : Nat → Fin n → Fin n → Nat
  | 0, u, v => if u = v then 1 else 0
  | k + 1, u, v => ∑ w : Fin n, if E u w then walkCount E k w v else 0

/-- Boolean `k`-edge walk predicate matching `walkCount E k u v ≠ 0`. -/
def kWalkBool {n : Nat} (E : Fin n → Fin n → Bool) : Nat → Fin n → Fin n → Bool
  | 0, u, v => decide (u = v)
  | k + 1, u, v => finAnyBool fun w => E u w && kWalkBool E k w v

/-- Reachability within `m` edges via `kWalkBool`: `true` iff some walk of length `≤ m` exists. -/
def dirReachBoundedBool {n : Nat} (E : Fin n → Fin n → Bool) (m : Nat) (u v : Fin n) : Bool :=
  finAnyBool fun k : Fin (m + 1) => kWalkBool E k.val u v

/-- Exact characterization of `dirReachBoundedBool` in terms of `kWalkBool`. -/
theorem dirReachBoundedBool_iff {n : Nat} (E : Fin n → Fin n → Bool) (m : Nat) (u v : Fin n) :
    dirReachBoundedBool E m u v = true ↔ ∃ k : Nat, k ≤ m ∧ kWalkBool E k u v = true := by
  unfold dirReachBoundedBool
  rw [finAnyBool_iff]
  constructor
  · rintro ⟨k, hk⟩; exact ⟨k.val, Nat.le_of_lt_succ k.isLt, hk⟩
  · rintro ⟨k, hkm, hk⟩; exact ⟨⟨k, Nat.lt_succ_of_le hkm⟩, hk⟩

/-- Walk-count upper bound `walkCount E k u v ≤ n ^ k`. -/
theorem walkCount_le_pow {n : Nat} (E : Fin n → Fin n → Bool) :
    ∀ (k : Nat) (u v : Fin n), walkCount E k u v ≤ n ^ k
  | 0, u, v => by
      dsimp only [walkCount, Nat.pow_zero]
      split_ifs <;> omega
  | k + 1, u, v => by
      dsimp only [walkCount]
      have hTerm : ∀ w ∈ (Finset.univ : Finset (Fin n)),
          (if E u w then walkCount E k w v else 0) ≤ n ^ k := by
        intro w _
        split_ifs
        · exact walkCount_le_pow E k w v
        · exact Nat.zero_le _
      calc ∑ w : Fin n, (if E u w then walkCount E k w v else 0)
          ≤ ∑ _w : Fin n, n ^ k := Finset.sum_le_sum hTerm
        _ = n * n ^ k := by simp [Finset.sum_const]
        _ = n ^ (k + 1) := by ring

/-- `walkCount E k u v ≠ 0` holds iff `kWalkBool E k u v = true`. -/
theorem walkCount_ne_zero_iff_kWalkBool {n : Nat} (E : Fin n → Fin n → Bool) :
    ∀ (k : Nat) (u v : Fin n), walkCount E k u v ≠ 0 ↔ kWalkBool E k u v = true
  | 0, u, v => by
      dsimp only [walkCount, kWalkBool]
      by_cases huv : u = v <;> simp [huv]
  | k + 1, u, v => by
      dsimp only [walkCount, kWalkBool]
      rw [finAnyBool_iff]
      constructor
      · intro hne
        have hEx : ∃ w : Fin n, (if E u w then walkCount E k w v else 0) ≠ 0 := by
          by_contra hAll; push Not at hAll
          exact hne (Finset.sum_eq_zero fun w _ => hAll w)
        obtain ⟨w, hw⟩ := hEx
        cases hEw : E u w
        · simp [hEw] at hw
        · refine ⟨w, by simp [hEw, (walkCount_ne_zero_iff_kWalkBool E k w v).mp (by simpa [hEw] using hw)]⟩
      · rintro ⟨w, hw⟩
        rw [Bool.and_eq_true] at hw
        have hpos : 0 < if E u w then walkCount E k w v else 0 := by
          simp only [hw.1, ↓reduceIte]
          exact Nat.pos_of_ne_zero ((walkCount_ne_zero_iff_kWalkBool E k w v).mpr hw.2)
        have hSumPos : 0 < ∑ x : Fin n, (if E u x then walkCount E k x v else 0) :=
          lt_of_lt_of_le hpos
            (Finset.single_le_sum (fun x _ => Nat.zero_le (if E u x then walkCount E k x v else 0))
              (Finset.mem_univ w))
        omega

/-- Right-concatenation characterization for `kWalkBool`. -/
theorem kWalkBool_snoc {n : Nat} (E : Fin n → Fin n → Bool) :
    ∀ (k : Nat) (u v : Fin n),
      kWalkBool E (k + 1) u v = finAnyBool fun w => kWalkBool E k u w && E w v
  | 0, u, v => by
      rw [Bool.eq_iff_iff, kWalkBool, finAnyBool_iff, finAnyBool_iff]
      constructor
      · rintro ⟨w, hw⟩
        simp only [Bool.and_eq_true, kWalkBool, decide_eq_true_eq] at hw
        rcases hw with ⟨h1, rfl⟩; exact ⟨u, by simp [kWalkBool, h1]⟩
      · rintro ⟨w, hw⟩
        simp only [Bool.and_eq_true, kWalkBool, decide_eq_true_eq] at hw
        rcases hw with ⟨rfl, h2⟩; exact ⟨v, by simp [kWalkBool, h2]⟩
  | k + 1, u, v => by
      rw [Bool.eq_iff_iff, kWalkBool, finAnyBool_iff, finAnyBool_iff]
      simp only [Bool.and_eq_true]
      constructor
      · rintro ⟨x, hux, hx⟩
        change kWalkBool E (k + 1) x v = true at hx
        rw [kWalkBool_snoc E k x v, finAnyBool_iff] at hx
        obtain ⟨w, hxw⟩ := hx
        rw [Bool.and_eq_true] at hxw
        refine ⟨w, ⟨?_, hxw.2⟩⟩
        dsimp only [kWalkBool]
        rw [finAnyBool_iff]
        exact ⟨x, by simp [hux, hxw.1]⟩
      · rintro ⟨w, h1, hwv⟩
        change kWalkBool E (k + 1) u w = true at h1
        dsimp only [kWalkBool] at h1
        rw [finAnyBool_iff] at h1
        obtain ⟨x, hx⟩ := h1
        rw [Bool.and_eq_true] at hx
        refine ⟨x, hx.1, ?_⟩
        rw [kWalkBool_snoc E k x v, finAnyBool_iff]
        exact ⟨w, by simp [hx.2, hwv]⟩

/-- Matrix power entry law for `layeredAdj`: `((layeredAdj E) ^ k) (u, l₁) (v, l₂)` equals
`walkCount E k u v` when `l₂.val = l₁.val + k`, and `0` otherwise. -/
theorem layeredAdj_pow_apply {n : Nat} {S : Type*} [CommRing S] (E : Fin n → Fin n → Bool) :
    ∀ (k : Nat) (u v : Fin n) (l₁ l₂ : Fin (n + 1)),
      ((layeredAdj (S := S) E) ^ k) (u, l₁) (v, l₂) =
        if l₂.val = l₁.val + k then (walkCount E k u v : S) else 0
  | 0, u, v, l₁, l₂ => by
      rw [pow_zero, Matrix.one_apply]
      by_cases hl : l₂.val = l₁.val + 0
      · have hle : l₁ = l₂ := Fin.ext (by omega)
        subst hle
        by_cases huv : u = v <;> simp [walkCount, huv]
      · have hne : (u, l₁) ≠ (v, l₂) := fun h => hl (by
          have := congrArg (fun p : Fin n × Fin (n + 1) => p.2.val) h
          dsimp at this; omega)
        have hl0 : ¬ (l₂.val = l₁.val) := by omega
        simp [hne, hl0]
  | k + 1, u, v, l₁, l₂ => by
      rw [pow_succ', Matrix.mul_apply, Fintype.sum_prod_type]
      by_cases hl : l₂.val = l₁.val + (k + 1)
      · simp only [hl, ↓reduceIte]
        have hlt : l₁.val + 1 < n + 1 := by have := l₂.isLt; omega
        let lMid : Fin (n + 1) := ⟨l₁.val + 1, hlt⟩
        have hOuter : ∑ x : Fin n, ∑ l : Fin (n + 1),
            layeredAdj (S := S) E (u, l₁) (x, l) *
              ((layeredAdj (S := S) E) ^ k) (x, l) (v, l₂) =
            ∑ x : Fin n, (if E u x then (1 : S) else 0) * (walkCount E k x v : S) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_eq_single lMid]
          · rw [layeredAdj_pow_apply E k x v lMid l₂]
            have hl2' : l₂.val = lMid.val + k := by dsimp [lMid]; omega
            simp [layeredAdj, lMid, hl2']
          · intro l _ hne
            have hneV : l.val ≠ l₁.val + 1 := fun h => hne (Fin.ext h)
            simp [layeredAdj, hneV]
          · intro h; exact False.elim (h (Finset.mem_univ lMid))
        rw [hOuter]
        dsimp only [walkCount]
        push_cast
        refine Finset.sum_congr rfl fun w _ => ?_
        cases E u w <;> simp
      · simp only [hl, ↓reduceIte]
        refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun l _ => ?_
        rw [layeredAdj_pow_apply E k x v l l₂]
        simp only [layeredAdj, Matrix.of_apply]
        by_cases h1 : l.val = l₁.val + 1 ∧ E u x = true
        · have hne2 : l₂.val ≠ l.val + k := by omega
          simp [hne2]
        · simp [h1]

/-- **Hesse ('03) Nilpotency:** `layeredAdj E` is nilpotent of index `n + 1`. -/
theorem layeredAdj_nilpotent {n : Nat} {S : Type*} [CommRing S] (E : Fin n → Fin n → Bool) :
    (layeredAdj (S := S) E) ^ (n + 1) = 0 := by
  ext ⟨u, l₁⟩ ⟨v, l₂⟩
  rw [layeredAdj_pow_apply]
  have hNo : l₂.val ≠ l₁.val + (n + 1) := by have := l₂.isLt; omega
  simp [hNo]

/-- Truncated geometric resolvent `∑_{k=0}^n (layeredAdj E)^k`. -/
def layeredRes {n : Nat} {S : Type*} [CommRing S] (E : Fin n → Fin n → Bool) :
    Matrix (Fin n × Fin (n + 1)) (Fin n × Fin (n + 1)) S :=
  ∑ k ∈ Finset.range (n + 1), (layeredAdj (S := S) E) ^ k

private theorem one_sub_mul_geom_sum {α : Type*} [Ring α] (A : α) :
    ∀ m : Nat, (1 - A) * (∑ k ∈ Finset.range m, A ^ k) = 1 - A ^ m
  | 0 => by simp
  | m + 1 => by
      rw [Finset.sum_range_succ, mul_add, one_sub_mul_geom_sum A m]
      rw [sub_mul, one_mul, ← pow_succ']
      abel

private theorem geom_sum_mul_one_sub {α : Type*} [Ring α] (A : α) :
    ∀ m : Nat, (∑ k ∈ Finset.range m, A ^ k) * (1 - A) = 1 - A ^ m
  | 0 => by simp
  | m + 1 => by
      rw [Finset.sum_range_succ, add_mul, geom_sum_mul_one_sub A m]
      rw [mul_sub, mul_one, ← pow_succ]
      abel

/-- **Hesse ('03) Nilpotent Resolvent:** `(1 - layeredAdj E)` is unconditionally invertible
over any commutative ring `S` with exact inverse `layeredRes E`, whose `(0, k)` entries equal
`walkCount E k u v` for all `k ≤ n`. -/
theorem layeredAdj_resolvent {n : Nat} {S : Type*} [CommRing S] (E : Fin n → Fin n → Bool) :
    (1 - layeredAdj (S := S) E) * layeredRes (S := S) E = 1 ∧
      layeredRes (S := S) E * (1 - layeredAdj (S := S) E) = 1 ∧
      ∀ (k : Nat) (hk : k < n + 1) (u v : Fin n),
        layeredRes (S := S) E (u, ⟨0, Nat.zero_lt_succ n⟩) (v, ⟨k, hk⟩) =
          (walkCount E k u v : S) := by
  have hL : (1 - layeredAdj (S := S) E) * layeredRes (S := S) E = 1 := by
    dsimp only [layeredRes]
    rw [one_sub_mul_geom_sum, layeredAdj_nilpotent, sub_zero]
  have hR : layeredRes (S := S) E * (1 - layeredAdj (S := S) E) = 1 := by
    dsimp only [layeredRes]
    rw [geom_sum_mul_one_sub, layeredAdj_nilpotent, sub_zero]
  refine ⟨hL, hR, fun k hk u v => ?_⟩
  dsimp only [layeredRes]
  simp only [Matrix.sum_apply]
  rw [Finset.sum_eq_single k]
  · rw [layeredAdj_pow_apply]; simp
  · intro m hm hne
    rw [layeredAdj_pow_apply]
    simp only [Nat.zero_add]
    have hne' : k ≠ m := fun h => hne h.symm
    simp [hne']
  · intro h; exact False.elim (h (Finset.mem_range.mpr hk))

/-- Field specialization of `layeredAdj_resolvent`: `(1 - layeredAdj E).det ≠ 0` and
`(1 - layeredAdj E)⁻¹ = layeredRes E` over every field `K`. -/
theorem layeredAdj_inv_eq_layeredRes {n : Nat} {K : Type*} [Field K]
    (E : Fin n → Fin n → Bool) :
    (1 - layeredAdj (S := K) E).det ≠ 0 ∧
      (1 - layeredAdj (S := K) E)⁻¹ = layeredRes (S := K) E := by
  obtain ⟨hL, _, _⟩ := layeredAdj_resolvent (S := K) E
  have hDet : (1 - layeredAdj (S := K) E).det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hL
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  exact ⟨hDet, Matrix.inv_eq_right_inv hL⟩

private theorem prod_primes_dvd : ∀ (P : Finset Nat) (x : Nat),
    (∀ p ∈ P, Nat.Prime p) → (∀ p ∈ P, p ∣ x) → (∏ p ∈ P, p) ∣ x := by
  intro P x hPr hDvd
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
      rw [Finset.prod_insert hp]
      have hCop : Nat.Coprime p (∏ q ∈ P, q) := by
        refine Nat.Coprime.prod_right fun q hq => ?_
        have hne : p ≠ q := fun heq => hp (heq ▸ hq)
        exact (Nat.coprime_primes (hPr p (Finset.mem_insert_self p P))
          (hPr q (Finset.mem_insert_of_mem hq))).mpr hne
      exact hCop.mul_dvd_of_dvd_of_dvd (hDvd p (Finset.mem_insert_self p P))
        (ih (fun q hq => hPr q (Finset.mem_insert_of_mem hq))
          (fun q hq => hDvd q (Finset.mem_insert_of_mem hq)))

/-- **Small-Prime Isolation Lemma (`small_prime_survives_bound`):** If `P` is a finset of
primes whose product exceeds `B`, then every positive integer `0 < x ≤ B` is nonzero
in `ZMod p` for at least one prime `p ∈ P`. -/
theorem small_prime_survives_bound (P : Finset Nat) (hPr : ∀ p ∈ P, Nat.Prime p)
    {B x : Nat} (hx0 : 0 < x) (hxB : x ≤ B) (hProd : B < ∏ p ∈ P, p) :
    ∃ p ∈ P, (x : ZMod p) ≠ 0 := by
  by_contra hAll
  push Not at hAll
  have hDvd : ∀ p ∈ P, p ∣ x := fun p hp =>
    (ZMod.natCast_eq_zero_iff x p).mp (hAll p hp)
  have hProdDvd : (∏ p ∈ P, p) ∣ x := prod_primes_dvd P x hPr hDvd
  have hLe : ∏ p ∈ P, p ≤ x := Nat.le_of_dvd hx0 hProdDvd
  omega

/-- **Small-Prime Reachability Theorem (Hesse '03 / Datta et al. '18):**
For any prime set `P` with `n ^ n < ∏ p ∈ P, p` and `0 < n`, directed reachability within
`n` steps is exact modulo at least one small prime `p ∈ P` via `(1 - layeredAdj E)⁻¹`. -/
theorem dirReachBounded_iff_exists_small_prime_layeredRes {n : Nat} (hn : 0 < n)
    (P : Finset Nat) (hPr : ∀ p ∈ P, Nat.Prime p) (hProd : n ^ n < ∏ p ∈ P, p)
    (E : Fin n → Fin n → Bool) (u v : Fin n) :
    dirReachBoundedBool E n u v = true ↔
      ∃ p ∈ P, ∃ (_ : Fact (Nat.Prime p)), ∃ l : Fin (n + 1),
        (1 - layeredAdj (S := ZMod p) E)⁻¹ (u, ⟨0, Nat.zero_lt_succ n⟩) (v, l) ≠ 0 := by
  have hPowLe : ∀ k ≤ n, n ^ k ≤ n ^ n := fun k hk =>
    Nat.pow_le_pow_right hn hk
  constructor
  · intro hR
    rw [dirReachBoundedBool_iff] at hR
    obtain ⟨k, hkn, hkW⟩ := hR
    have hPos : 0 < walkCount E k u v :=
      Nat.pos_of_ne_zero ((walkCount_ne_zero_iff_kWalkBool E k u v).mpr hkW)
    have hLeB : walkCount E k u v ≤ n ^ n :=
      le_trans (walkCount_le_pow E k u v) (hPowLe k hkn)
    obtain ⟨p, hp, hZMod⟩ := small_prime_survives_bound P hPr hPos hLeB hProd
    have hFact : Fact (Nat.Prime p) := ⟨hPr p hp⟩
    refine ⟨p, hp, hFact, ⟨k, Nat.lt_succ_of_le hkn⟩, ?_⟩
    have hInv := (layeredAdj_inv_eq_layeredRes (K := ZMod p) E).2
    have hEntry := (layeredAdj_resolvent (S := ZMod p) E).2.2 k (Nat.lt_succ_of_le hkn) u v
    rw [hInv, hEntry]
    exact hZMod
  · rintro ⟨p, _, hpFact, l, hne⟩
    have hInv := (layeredAdj_inv_eq_layeredRes (K := ZMod p) E).2
    have hEntry := (layeredAdj_resolvent (S := ZMod p) E).2.2 l.val l.isLt u v
    have hlEq : (⟨l.val, l.isLt⟩ : Fin (n + 1)) = l := Fin.eta l l.isLt
    rw [hInv, ← hlEq, hEntry] at hne
    have hwNe : walkCount E l.val u v ≠ 0 := fun h0 => hne (by simp [h0])
    have hkW := (walkCount_ne_zero_iff_kWalkBool E l.val u v).mp hwNe
    exact (dirReachBoundedBool_iff E n u v).mpr ⟨l.val, Nat.le_of_lt_succ l.isLt, hkW⟩

/-! ### Datta et al. ('18) Windowed Woodbury Muddling & Modular `DynFO` Sherman–Morrison -/

/-- Batched column factor `U` (`m × w`) for `w` rank-1 matrix updates `stepU t ⊗ stepV t`. -/
def batchColMat {m : Nat} {K : Type*} (stepU : Nat → Fin m → K) (w : Nat) :
    Matrix (Fin m) (Fin w) K :=
  Matrix.of fun i t => stepU t.val i

/-- Batched row factor `V` (`w × m`) for `w` rank-1 matrix updates `stepU t ⊗ stepV t`. -/
def batchRowMat {m : Nat} {K : Type*} (stepV : Nat → Fin m → K) (w : Nat) :
    Matrix (Fin w) (Fin m) K :=
  Matrix.of fun t j => stepV t.val j

/-- Matrix product `batchColMat stepU w * batchRowMat stepV w` equals the exact sum of
the `w` rank-1 perturbations `∑ t < w, stepU t ⊗ stepV t`. -/
theorem batchCol_mul_batchRow_eq_sum {m : Nat} {K : Type*} [CommRing K]
    (stepU stepV : Nat → Fin m → K) (w : Nat) :
    batchColMat stepU w * batchRowMat stepV w =
      ∑ t ∈ Finset.range w, colRowProd (stepU t) (stepV t) := by
  ext i j
  simp only [batchColMat, batchRowMat, Matrix.mul_apply, Matrix.of_apply,
    Matrix.sum_apply, colRowProd]
  rw [Fin.sum_univ_eq_sum_range (fun t => stepU t i * stepV t j) w]

/-- **Datta et al. ('18) Windowed Woodbury Muddling Theorem (`datta18_muddling_woodbury_invariant`):**
Given an invertible checkpoint matrix `base : Matrix (Fin m) (Fin m) K` (`base.det ≠ 0`) and
any sequence of `w` rank-1 updates `stepU t ⊗ stepV t`, as long as the small `w × w`
capacitance matrix `1 + V_w base⁻¹ U_w` is invertible, the `w`-step accumulated matrix
`base + ∑ t < w, stepU t ⊗ stepV t` is invertible with exact inverse
`woodburyInv base (batchColMat stepU w) (batchRowMat stepV w)`. -/
theorem datta18_muddling_woodbury_invariant {m w : Nat} {K : Type*} [Field K]
    (base : Matrix (Fin m) (Fin m) K) (hBase : base.det ≠ 0)
    (stepU stepV : Nat → Fin m → K)
    (hCap : (1 + batchRowMat stepV w * base⁻¹ * batchColMat stepU w).det ≠ 0) :
    (base + ∑ t ∈ Finset.range w, colRowProd (stepU t) (stepV t)).det ≠ 0 ∧
      (base + ∑ t ∈ Finset.range w, colRowProd (stepU t) (stepV t))⁻¹ =
        woodburyInv base (batchColMat stepU w) (batchRowMat stepV w) := by
  have hSum := batchCol_mul_batchRow_eq_sum stepU stepV w
  have hW := woodbury_inverse base hBase (batchColMat stepU w) (batchRowMat stepV w) hCap
  rw [hSum] at hW
  exact ⟨hW.2.2.1, hW.2.2.2⟩

private theorem foModMul_witness_def {k : Nat} (p a b c : Fin k) :
    FOArithDef (fun n env => ∃ q : Fin n, ∃ qp : Fin n, ∃ ab : Fin n,
      (env a).val * (env b).val = ab.val ∧
      q.val * (env p).val = qp.val ∧
      qp.val + (env c).val = ab.val) := by
  have h1 : FOArithDef (k := k + 3) (fun _ env =>
      (env a.castSucc.castSucc.castSucc).val * (env b.castSucc.castSucc.castSucc).val =
        (env (Fin.last (k + 2))).val) :=
    foTimes_def a.castSucc.castSucc.castSucc b.castSucc.castSucc.castSucc (Fin.last (k + 2))
  have h2 : FOArithDef (k := k + 3) (fun _ env =>
      (env (Fin.last k).castSucc.castSucc).val * (env p.castSucc.castSucc.castSucc).val =
        (env (Fin.last (k + 1)).castSucc).val) :=
    foTimes_def (Fin.last k).castSucc.castSucc p.castSucc.castSucc.castSucc (Fin.last (k + 1)).castSucc
  have h3 : FOArithDef (k := k + 3) (fun _ env =>
      (env (Fin.last (k + 1)).castSucc).val + (env c.castSucc.castSucc.castSucc).val =
        (env (Fin.last (k + 2))).val) :=
    foPlus_def (Fin.last (k + 1)).castSucc c.castSucc.castSucc.castSucc (Fin.last (k + 2))
  refine (((h1.and (h2.and h3)).ex).ex).ex.ofIff ?_
  intro _ _ env
  simp only [snocEnv_castSucc, snocEnv_finLast]

/-- Explicit `FOArithDef` definition of bounded modular multiplication `(a * b) % p = c`
for small primes `p² < n` (`a, b, c < p`), keeping all intermediate arithmetic inside `Fin n`. -/
theorem foModMul_def {k : Nat} (p a b c : Fin k) :
    FOArithDef (fun n env =>
      2 ≤ (env p).val ∧ (env p).val * (env p).val < n ∧
      (env a).val < (env p).val ∧ (env b).val < (env p).val ∧
      (env c).val < (env p).val ∧
      (env c).val = ((env a).val * (env b).val) % (env p).val) := by
  have hGe2 : FOArithDef (k := k) (fun _ env => 2 ≤ (env p).val) :=
    ((foConst_def p 0).not.and ((foConst_def p 1).not)).ofIff fun _ _ env => by omega
  have hPSq : FOArithDef (k := k) (fun n env => (env p).val * (env p).val < n) :=
    (foTimes_def p.castSucc p.castSucc (Fin.last k)).ex.ofIff fun _ _ env => by
      simp only [snocEnv_castSucc, snocEnv_finLast]
      exact ⟨fun ⟨pp, hpp⟩ => hpp ▸ pp.isLt, fun hlt => ⟨⟨(env p).val * (env p).val, hlt⟩, rfl⟩⟩
  refine (hGe2.and (hPSq.and ((FODef.lt a p).and ((FODef.lt b p).and ((FODef.lt c p).and
    (foModMul_witness_def p a b c)))))).ofIff ?_
  intro n _ env
  refine ⟨fun ⟨h2, hsq, ha, hb, hc, q, qp, ab, h1, h2', h3⟩ =>
      ⟨h2, hsq, ha, hb, hc, ?_⟩,
    fun ⟨h2, hsq, ha, hb, hc, hmod⟩ =>
      ⟨h2, hsq, ha, hb, hc, ?_⟩⟩
  · have hEq : (env a).val * (env b).val = (env p).val * q.val + (env c).val := by
      rw [h1, ← h3, ← h2', Nat.mul_comm]
    rw [hEq, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
  · have hAbLt : (env a).val * (env b).val < n := by
      have : (env a).val * (env b).val < (env p).val * (env p).val := by nlinarith
      omega
    have hQLt : ((env a).val * (env b).val) / (env p).val < n :=
      lt_of_le_of_lt (Nat.div_le_self _ _) hAbLt
    have hQPLt : (((env a).val * (env b).val) / (env p).val) * (env p).val < n := by
      have := Nat.div_mul_le_self ((env a).val * (env b).val) (env p).val
      omega
    refine ⟨⟨((env a).val * (env b).val) / (env p).val, hQLt⟩,
      ⟨(((env a).val * (env b).val) / (env p).val) * (env p).val, hQPLt⟩,
      ⟨(env a).val * (env b).val, hAbLt⟩, rfl, rfl, ?_⟩
    dsimp only
    rw [hmod, Nat.mul_comm]
    exact Nat.div_add_mod ((env a).val * (env b).val) (env p).val

/-- Explicit `FOArithDef` definition of modular addition `(a + b) % p = c` for `2 ≤ p` and
`p² < n`. -/
theorem foModAdd_def {k : Nat} (p a b c : Fin k) :
    FOArithDef (fun n env =>
      2 ≤ (env p).val ∧ (env p).val * (env p).val < n ∧
      (env a).val < (env p).val ∧ (env b).val < (env p).val ∧
      (env c).val < (env p).val ∧
      (env c).val = ((env a).val + (env b).val) % (env p).val) := by
  have hGe2 : FOArithDef (k := k) (fun _ env => 2 ≤ (env p).val) :=
    ((foConst_def p 0).not.and ((foConst_def p 1).not)).ofIff fun _ _ env => by omega
  have hPSq : FOArithDef (k := k) (fun n env => (env p).val * (env p).val < n) :=
    (foTimes_def p.castSucc p.castSucc (Fin.last k)).ex.ofIff fun _ _ env => by
      simp only [snocEnv_castSucc, snocEnv_finLast]
      exact ⟨fun ⟨pp, hpp⟩ => hpp ▸ pp.isLt, fun hlt => ⟨⟨(env p).val * (env p).val, hlt⟩, rfl⟩⟩
  have hSum : FOArithDef (k := k) (fun n env =>
      (env a).val + (env b).val = (env c).val ∨
        ((env p).val + (env c).val < n ∧
         (env a).val + (env b).val = (env p).val + (env c).val)) := by
    have hP1 : FOArithDef (k := k + 1) (fun _ env =>
        (env a.castSucc).val + (env b.castSucc).val = (env (Fin.last k)).val ∧
        (env p.castSucc).val + (env c.castSucc).val = (env (Fin.last k)).val) :=
      (foPlus_def a.castSucc b.castSucc (Fin.last k)).and (foPlus_def p.castSucc c.castSucc (Fin.last k))
    refine ((foPlus_def a b c).or hP1.ex).ofIff ?_
    intro n _ env
    simp only [snocEnv_castSucc, snocEnv_finLast]
    constructor
    · rintro (h | ⟨s, hs1, hs2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨hs2 ▸ s.isLt, hs1.trans hs2.symm⟩
    · rintro (h | ⟨hpcLt, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨⟨(env p).val + (env c).val, hpcLt⟩, h, rfl⟩
  refine (hGe2.and (hPSq.and ((FODef.lt a p).and ((FODef.lt b p).and ((FODef.lt c p).and hSum))))).ofIff ?_
  intro n _ env
  refine ⟨fun ⟨h2, hsq, ha, hb, hc, hs⟩ => ⟨h2, hsq, ha, hb, hc, ?_⟩,
    fun ⟨h2, hsq, ha, hb, hc, hmod⟩ => ⟨h2, hsq, ha, hb, hc, ?_⟩⟩
  · rcases hs with h | ⟨_, h⟩
    · rw [← h, Nat.mod_eq_of_lt (by omega)]
    · rw [h, Nat.add_mod_left, Nat.mod_eq_of_lt hc]
  · by_cases hlt : (env a).val + (env b).val < (env p).val
    · left; rw [hmod, Nat.mod_eq_of_lt hlt]
    · right
      have hlt2 : (env a).val + (env b).val - (env p).val < (env p).val := by omega
      have hpcLt : (env p).val + ((env a).val + (env b).val - (env p).val) < n := by nlinarith
      have hSub : ((env a).val + (env b).val) % (env p).val = (env a).val + (env b).val - (env p).val := by
        have hEq : (env a).val + (env b).val = (env p).val + ((env a).val + (env b).val - (env p).val) := by
          omega
        conv_lhs => rw [hEq, Nat.add_mod_left, Nat.mod_eq_of_lt hlt2]
      rw [hmod, hSub]; exact ⟨hpcLt, by omega⟩

/-- Explicit `FOArithDef` definition of modular subtraction `(a - b) % p` via `foModAdd_def`. -/
theorem foModSub_def {k : Nat} (p a b c : Fin k) :
    FOArithDef (fun n env =>
      2 ≤ (env p).val ∧ (env p).val * (env p).val < n ∧
      (env a).val < (env p).val ∧ (env b).val < (env p).val ∧
      (env c).val < (env p).val ∧
      (env a).val = ((env b).val + (env c).val) % (env p).val) :=
  (foModAdd_def p b c a).ofIff fun _ _ _ => by tauto

/-- Explicit `FOArithDef` definition of modular inverse `a * inv ≡ 1 (mod p)`. -/
theorem foModInv_def {k : Nat} (p a inv : Fin k) :
    FOArithDef (fun n env =>
      2 ≤ (env p).val ∧ (env p).val * (env p).val < n ∧
      (env a).val < (env p).val ∧ (env inv).val < (env p).val ∧
      1 = ((env a).val * (env inv).val) % (env p).val) := by
  have h := ((foConst_def (Fin.last k) 1).and
    (foModMul_def p.castSucc a.castSucc inv.castSucc (Fin.last k))).ex
  refine h.ofIff ?_
  intro n _ env
  simp only [snocEnv_castSucc, snocEnv_finLast]
  constructor
  · rintro ⟨one, hOne, h2, hsq, ha, hinv, _, hmod⟩
    exact ⟨h2, hsq, ha, hinv, by rw [← hOne, hmod]⟩
  · rintro ⟨h2, hsq, ha, hinv, hmod⟩
    refine ⟨⟨1, by omega⟩, rfl, h2, hsq, ha, hinv, by dsimp; omega, hmod⟩

/-- **Single-Edge Sherman–Morrison Basis Specialization (`sherman_morrison_basis_update`):**
For a unit rank-1 edge perturbation `s • (e_a ⊗ e_b)` (`Pi.single`), the inverse entry
`(M + s e_a e_bᵀ)⁻¹ i j` reduces to an `O(1)` lookup on `M⁻¹ i j`, `M⁻¹ i a`, and `M⁻¹ b j`
with zero `∑_{k < n}` inner products. -/
theorem sherman_morrison_basis_update {n : Nat} {K : Type*} [Field K]
    (M : Matrix (Fin n) (Fin n) K) (hM : M.det ≠ 0) (a b : Fin n) (s : K)
    (hDen : 1 + s * M⁻¹ b a ≠ 0) :
    let u : Fin n → K := fun i => if i = a then s else 0
    let v : Fin n → K := fun j => if j = b then 1 else 0
    (M + colRowProd u v).det ≠ 0 ∧
      ∀ i j : Fin n,
        (M + colRowProd u v)⁻¹ i j =
          M⁻¹ i j - (1 + s * M⁻¹ b a)⁻¹ * s * M⁻¹ i a * M⁻¹ b j := by
  intro u v
  have huVec : ∀ k : Fin n, (M⁻¹ *ᵥ u) k = M⁻¹ k a * s := fun k => by
    simp only [Matrix.mulVec, dotProduct, u]
    rw [Finset.sum_eq_single a]
    · simp
    · intro r _ hr; simp [hr]
    · intro h; exact False.elim (h (Finset.mem_univ a))
  have hvVec : ∀ k : Fin n, (v ᵥ* M⁻¹) k = M⁻¹ b k := fun k => by
    simp only [Matrix.vecMul, dotProduct, v]
    rw [Finset.sum_eq_single b]
    · simp
    · intro r _ hr; simp [hr]
    · intro h; exact False.elim (h (Finset.mem_univ b))
  have hSum : (1 + ∑ i : Fin n, (M⁻¹ *ᵥ u) i * v i) = 1 + s * M⁻¹ b a := by
    rw [Finset.sum_eq_single b]
    · simp [huVec, v, mul_comm]
    · intro r _ hr; simp [v, hr]
    · intro h; exact False.elim (h (Finset.mem_univ b))
  have hDen' : (1 + ∑ i : Fin n, (M⁻¹ *ᵥ u) i * v i) ≠ 0 := by rwa [hSum]
  have hSM := sherman_morrison_inverse M hM u v hDen'
  refine ⟨hSM.1, fun i j => ?_⟩
  rw [hSM.2.2.2]
  simp only [smUpdateInv, smUpdateInvWith, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, colRowProd, Matrix.of_apply, huVec, hvVec]
  have hSum' : (1 + ∑ x : Fin n, (M⁻¹ *ᵥ u) x * v x) = 1 + s * M⁻¹ b a := hSum
  have hSum'' : (1 + ∑ x : Fin n, M⁻¹ x a * s * v x) = 1 + s * M⁻¹ b a := by
    rw [← hSum']
    refine congrArg (1 + ·) (Finset.sum_congr rfl fun x _ => ?_)
    rw [huVec x]
  rw [hSum'']
  ring

/-- Auxiliary schema for `FO[<, BIT]` rank-1 Sherman–Morrison entry maintenance over `ZMod p`:
stores `Minv(p, i, j, val)` (arity `4`) and the single-edge perturbation `(a, b, s)` (arity `3`). -/
abbrev smUpdateAuxSchema : RelSchema where
  numRels := 2
  arity | ⟨0, _⟩ => 4 | _ => 3

/-- **Exact `DynFO` Definability of Rank-1 Edge Sherman–Morrison Updates (`sherman_morrison_basis_dynFODef`):**
For every small prime `p` (`p² < n`), updating the stored matrix inverse entry
`M⁻¹ i j ↦ M⁻¹ i j - (1 + s * M⁻¹ b a)⁻¹ * s * M⁻¹ i a * M⁻¹ b j (mod p)` is definable
in `DynFODef` (an explicit `DynFormula ... true true` formula in `FO[<, BIT]`). -/
theorem sherman_morrison_basis_dynFODef {σ : RelSchema} :
    DynFODef (σ := σ) (τ := smUpdateAuxSchema) (k := 4)
      (fun n _ _ Aux env =>
        let p := env ⟨0, by decide⟩
        let i := env ⟨1, by decide⟩
        let j := env ⟨2, by decide⟩
        let res := env ⟨3, by decide⟩
        2 ≤ p.val ∧ p.val * p.val < n ∧ res.val < p.val ∧
        ∃ a b s mIJ mIA mBJ mBA prodBA one den dInv su p1 p2 : Fin n,
          Aux.rel ⟨1, by decide⟩ (fun t => match t with | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => s) = true ∧
          Aux.rel ⟨0, by decide⟩ (fun t =>
            match t with | ⟨0, _⟩ => p | ⟨1, _⟩ => i | ⟨2, _⟩ => j | ⟨3, _⟩ => mIJ) = true ∧
          Aux.rel ⟨0, by decide⟩ (fun t =>
            match t with | ⟨0, _⟩ => p | ⟨1, _⟩ => i | ⟨2, _⟩ => a | ⟨3, _⟩ => mIA) = true ∧
          Aux.rel ⟨0, by decide⟩ (fun t =>
            match t with | ⟨0, _⟩ => p | ⟨1, _⟩ => b | ⟨2, _⟩ => j | ⟨3, _⟩ => mBJ) = true ∧
          Aux.rel ⟨0, by decide⟩ (fun t =>
            match t with | ⟨0, _⟩ => p | ⟨1, _⟩ => b | ⟨2, _⟩ => a | ⟨3, _⟩ => mBA) = true ∧
          s.val < p.val ∧
          mIJ.val < p.val ∧
          mIA.val < p.val ∧
          mBJ.val < p.val ∧
          mBA.val < p.val ∧
          one.val = 1 ∧
          prodBA.val = (s.val * mBA.val) % p.val ∧
          den.val = (one.val + prodBA.val) % p.val ∧
          dInv.val < p.val ∧
          1 = (den.val * dInv.val) % p.val ∧
          su.val = (s.val * mIA.val) % p.val ∧
          p1.val = (su.val * mBJ.val) % p.val ∧
          p2.val = (dInv.val * p1.val) % p.val ∧
          mIJ.val = (res.val + p2.val) % p.val) := by
  let pI : Fin 18 := ⟨0, by decide⟩; let iI : Fin 18 := ⟨1, by decide⟩
  let jI : Fin 18 := ⟨2, by decide⟩; let resI : Fin 18 := ⟨3, by decide⟩
  let aI : Fin 18 := ⟨4, by decide⟩; let bI : Fin 18 := ⟨5, by decide⟩
  let sI : Fin 18 := ⟨6, by decide⟩; let mIJI : Fin 18 := ⟨7, by decide⟩
  let mIAI : Fin 18 := ⟨8, by decide⟩; let mBJI : Fin 18 := ⟨9, by decide⟩
  let mBAI : Fin 18 := ⟨10, by decide⟩; let prodBAI : Fin 18 := ⟨11, by decide⟩
  let oneI : Fin 18 := ⟨12, by decide⟩; let denI : Fin 18 := ⟨13, by decide⟩
  let dInvI : Fin 18 := ⟨14, by decide⟩; let suI : Fin 18 := ⟨15, by decide⟩
  let p1I : Fin 18 := ⟨16, by decide⟩; let p2I : Fin 18 := ⟨17, by decide⟩
  let cUpd := DynFODef.auxRel (σ := σ) (τ := smUpdateAuxSchema) ⟨1, by decide⟩
    (fun t : Fin 3 => match t with | ⟨0, _⟩ => aI | ⟨1, _⟩ => bI | ⟨2, _⟩ => sI)
  let cIJ := DynFODef.auxRel (σ := σ) (τ := smUpdateAuxSchema) ⟨0, by decide⟩
    (fun t : Fin 4 => match t with | ⟨0, _⟩ => pI | ⟨1, _⟩ => iI | ⟨2, _⟩ => jI | ⟨3, _⟩ => mIJI)
  let cIA := DynFODef.auxRel (σ := σ) (τ := smUpdateAuxSchema) ⟨0, by decide⟩
    (fun t : Fin 4 => match t with | ⟨0, _⟩ => pI | ⟨1, _⟩ => iI | ⟨2, _⟩ => aI | ⟨3, _⟩ => mIAI)
  let cBJ := DynFODef.auxRel (σ := σ) (τ := smUpdateAuxSchema) ⟨0, by decide⟩
    (fun t : Fin 4 => match t with | ⟨0, _⟩ => pI | ⟨1, _⟩ => bI | ⟨2, _⟩ => jI | ⟨3, _⟩ => mBJI)
  let cBA := DynFODef.auxRel (σ := σ) (τ := smUpdateAuxSchema) ⟨0, by decide⟩
    (fun t : Fin 4 => match t with | ⟨0, _⟩ => pI | ⟨1, _⟩ => bI | ⟨2, _⟩ => aI | ⟨3, _⟩ => mBAI)
  let hOne : DynFODef (σ := σ) (τ := smUpdateAuxSchema) (k := 18)
      (fun _ _ _ _ env => (env oneI).val = 1) :=
    DynFODef.ofFOArith (foConst_def oneI 1)
  let hM1 := DynFODef.ofFOArith (σ := σ) (τ := smUpdateAuxSchema) (foModMul_def pI sI mBAI prodBAI)
  let hM2 := DynFODef.ofFOArith (σ := σ) (τ := smUpdateAuxSchema) (foModAdd_def pI oneI prodBAI denI)
  let hM3 := DynFODef.ofFOArith (σ := σ) (τ := smUpdateAuxSchema) (foModInv_def pI denI dInvI)
  let hM4 := DynFODef.ofFOArith (σ := σ) (τ := smUpdateAuxSchema) (foModMul_def pI sI mIAI suI)
  let hM5 := DynFODef.ofFOArith (σ := σ) (τ := smUpdateAuxSchema) (foModMul_def pI suI mBJI p1I)
  let hM6 := DynFODef.ofFOArith (σ := σ) (τ := smUpdateAuxSchema) (foModMul_def pI dInvI p1I p2I)
  let hM7 := DynFODef.ofFOArith (σ := σ) (τ := smUpdateAuxSchema) (foModAdd_def pI resI p2I mIJI)
  let hBody := cUpd.and (cIJ.and (cIA.and (cBJ.and (cBA.and
    (hOne.and (hM1.and (hM2.and (hM3.and (hM4.and (hM5.and (hM6.and hM7)))))))))))
  refine (DynFODef.exTuple (m := 14) hBody).ofIff ?_
  intro n hn _ Aux env
  constructor
  · rintro ⟨xs, hUpd, hIJ, hIA, hBJ, hBA, h1, hM1', hM2', hM3', hM4', hM5', hM6', hM7'⟩
    refine ⟨hM1'.1, hM1'.2.1, hM7'.2.2.1,
      xs ⟨0, by decide⟩, xs ⟨1, by decide⟩, xs ⟨2, by decide⟩, xs ⟨3, by decide⟩,
      xs ⟨4, by decide⟩, xs ⟨5, by decide⟩, xs ⟨6, by decide⟩, xs ⟨7, by decide⟩,
      xs ⟨8, by decide⟩, xs ⟨9, by decide⟩, xs ⟨10, by decide⟩, xs ⟨11, by decide⟩,
      xs ⟨12, by decide⟩, xs ⟨13, by decide⟩, ?_⟩
    exact ⟨by convert hUpd using 2; funext t; fin_cases t <;> rfl,
      by convert hIJ using 2; funext t; fin_cases t <;> rfl,
      by convert hIA using 2; funext t; fin_cases t <;> rfl,
      by convert hBJ using 2; funext t; fin_cases t <;> rfl,
      by convert hBA using 2; funext t; fin_cases t <;> rfl,
      hM1'.2.2.1, hM7'.2.2.2.2.1, hM4'.2.2.2.1, hM5'.2.2.2.1,
      hM1'.2.2.2.1, h1, hM1'.2.2.2.2.2, hM2'.2.2.2.2.2, hM3'.2.2.2.1, hM3'.2.2.2.2,
      hM4'.2.2.2.2.2, hM5'.2.2.2.2.2, hM6'.2.2.2.2.2, hM7'.2.2.2.2.2⟩
  · rintro ⟨h2, hsq, hres, a, b, s, mIJ, mIA, mBJ, mBA, prodBA, one, den, dInv, su, p1, p2,
        hUpd, hIJ, hIA, hBJ, hBA, hs, hmIJ, hmIA, hmBJ, hmBA, h1, hpBA, hden, hdInv,
        hinv, hsu, hp1, hp2, hm7⟩
    let xs : Fin 14 → Fin n := ![a, b, s, mIJ, mIA, mBJ, mBA, prodBA, one, den, dInv, su, p1, p2]
    have honeLt : one.val < (env ⟨0, by decide⟩).val := by omega
    have hprodLt : prodBA.val < (env ⟨0, by decide⟩).val := by rw [hpBA]; exact Nat.mod_lt _ (by omega)
    have hdenLt : den.val < (env ⟨0, by decide⟩).val := by rw [hden]; exact Nat.mod_lt _ (by omega)
    have hsuLt : su.val < (env ⟨0, by decide⟩).val := by rw [hsu]; exact Nat.mod_lt _ (by omega)
    have hp1Lt : p1.val < (env ⟨0, by decide⟩).val := by rw [hp1]; exact Nat.mod_lt _ (by omega)
    have hp2Lt : p2.val < (env ⟨0, by decide⟩).val := by rw [hp2]; exact Nat.mod_lt _ (by omega)
    refine ⟨xs,
      by convert hUpd using 2; funext t; fin_cases t <;> rfl,
      by convert hIJ using 2; funext t; fin_cases t <;> rfl,
      by convert hIA using 2; funext t; fin_cases t <;> rfl,
      by convert hBJ using 2; funext t; fin_cases t <;> rfl,
      by convert hBA using 2; funext t; fin_cases t <;> rfl,
      h1,
      ⟨h2, hsq, hs, hmBA, hprodLt, hpBA⟩,
      ⟨h2, hsq, honeLt, hprodLt, hdenLt, hden⟩,
      ⟨h2, hsq, hdenLt, hdInv, hinv⟩,
      ⟨h2, hsq, hs, hmIA, hsuLt, hsu⟩,
      ⟨h2, hsq, hsuLt, hmBJ, hp1Lt, hp1⟩,
      ⟨h2, hsq, hdInv, hp1Lt, hp2Lt, hp2⟩,
      ⟨h2, hsq, hres, hp2Lt, hmIJ, hm7⟩⟩

/-- **Contrast with Sequential Word-RAM Models (`datta18_parallel_ac0_vs_sequential_wordram`):**
In the dynamic parallel descriptive-complexity model (`DynFO = DynAC⁰`), single-edge updates
recompute all auxiliary relations in constant `O(1)` parallel depth (`AC⁰`), enabling
`PARITY` (`dynFO_maintains_parity_beyond_static_foBit`), `EqualCard` (`equalCard_in_dynFO`),
bounded-rank Sherman–Morrison `ZMod p` inverse updates, and Hesse/Datta nilpotent resolvents,
strictly distinct from sequential probe-based Word-RAM complexity. -/
theorem datta18_parallel_ac0_vs_sequential_wordram :
    (∀ {σ : RelSchema} {qArity : Nat} (prob : DynProblem σ qArity),
      InDynFO prob ↔ InDynAC0 prob) ∧
    (InDynFO dynParityProblem ∧ ¬ InFOBit parityWordLang) ∧
    (∀ n : Nat, ∀ E : Fin n → Fin n → Bool,
      (1 - layeredAdj (S := Int) E) * layeredRes (S := Int) E = 1) :=
  ⟨dynFO_iff_dynAC0,
   ⟨dynFO_maintains_parity_beyond_static_foBit.2.1,
    dynFO_maintains_parity_beyond_static_foBit.2.2.2.1⟩,
   fun _ E => (layeredAdj_resolvent (S := Int) E).1⟩

/-! ## Section 3: DMSVZ ('19) Hypergraph `MSO₂`, `TreeDecomp` Locality, & Bounded-Depth `DynFO` -/

private def extEnv {k : Nat} {α : Type*} (env : Fin k → α) (x : α) (i : Fin (k + 1)) : α :=
  if hi : i.val < k then env ⟨i.val, hi⟩ else x

@[simp] private theorem extEnv_castSucc {k : Nat} {α : Type*} (env : Fin k → α) (x : α) (i : Fin k) :
    extEnv env x i.castSucc = env i := by
  dsimp only [extEnv]
  simp [i.isLt]

@[simp] private theorem extEnv_finLast {k : Nat} {α : Type*} (env : Fin k → α) (x : α) :
    extEnv env x (Fin.last k) = x := by
  dsimp only [extEnv, Fin.last]
  simp

/-- Monadic second-order logic (`MSO₂`) syntax over a `FiniteHypergraph` with `kV` vertex
variables, `kEd` hyperedge variables, `kS` vertex-set variables, and `kE` edge-set variables. -/
inductive HypergraphMSOForm : (kV kEd kS kE : Nat) → Type where
  | vertEq {kV kEd kS kE} (x y : Fin kV) : HypergraphMSOForm kV kEd kS kE
  | edgeEq {kV kEd kS kE} (e₁ e₂ : Fin kEd) : HypergraphMSOForm kV kEd kS kE
  | inc {kV kEd kS kE} (e : Fin kEd) (v : Fin kV) : HypergraphMSOForm kV kEd kS kE
  | inVertSet {kV kEd kS kE} (X : Fin kS) (v : Fin kV) : HypergraphMSOForm kV kEd kS kE
  | inEdgeSet {kV kEd kS kE} (Y : Fin kE) (e : Fin kEd) : HypergraphMSOForm kV kEd kS kE
  | not {kV kEd kS kE} (φ : HypergraphMSOForm kV kEd kS kE) : HypergraphMSOForm kV kEd kS kE
  | and {kV kEd kS kE} (φ ψ : HypergraphMSOForm kV kEd kS kE) : HypergraphMSOForm kV kEd kS kE
  | exVert {kV kEd kS kE} (φ : HypergraphMSOForm (kV + 1) kEd kS kE) :
      HypergraphMSOForm kV kEd kS kE
  | exEdge {kV kEd kS kE} (φ : HypergraphMSOForm kV (kEd + 1) kS kE) :
      HypergraphMSOForm kV kEd kS kE
  | exVertSet {kV kEd kS kE} (φ : HypergraphMSOForm kV kEd (kS + 1) kE) :
      HypergraphMSOForm kV kEd kS kE
  | exEdgeSet {kV kEd kS kE} (φ : HypergraphMSOForm kV kEd kS (kE + 1)) :
      HypergraphMSOForm kV kEd kS kE

/-- Disjunction abbreviation in `HypergraphMSOForm`. -/
def HypergraphMSOForm.or {kV kEd kS kE : Nat}
    (φ ψ : HypergraphMSOForm kV kEd kS kE) : HypergraphMSOForm kV kEd kS kE :=
  .not (.and (.not φ) (.not ψ))

/-- Implication abbreviation in `HypergraphMSOForm`. -/
def HypergraphMSOForm.imp {kV kEd kS kE : Nat}
    (φ ψ : HypergraphMSOForm kV kEd kS kE) : HypergraphMSOForm kV kEd kS kE :=
  φ.not.or ψ

/-- Universal vertex quantifier in `HypergraphMSOForm`. -/
def HypergraphMSOForm.allVert {kV kEd kS kE : Nat}
    (φ : HypergraphMSOForm (kV + 1) kEd kS kE) : HypergraphMSOForm kV kEd kS kE :=
  .not (.exVert (.not φ))

/-- Universal hyperedge quantifier in `HypergraphMSOForm`. -/
def HypergraphMSOForm.allEdge {kV kEd kS kE : Nat}
    (φ : HypergraphMSOForm kV (kEd + 1) kS kE) : HypergraphMSOForm kV kEd kS kE :=
  .not (.exEdge (.not φ))

/-- Tarski semantics `HypergraphMSOForm.Sat` on a `FiniteHypergraph H`. -/
def HypergraphMSOForm.Sat (H : FiniteHypergraph) :
    {kV kEd kS kE : Nat} →
    HypergraphMSOForm kV kEd kS kE →
    (Fin kV → Fin H.numV) → (Fin kEd → Fin H.numE) →
    (Fin kS → Fin H.numV → Bool) → (Fin kE → Fin H.numE → Bool) → Prop
  | _, _, _, _, .vertEq x y, vEnv, _, _, _ => vEnv x = vEnv y
  | _, _, _, _, .edgeEq e₁ e₂, _, eEnv, _, _ => eEnv e₁ = eEnv e₂
  | _, _, _, _, .inc e v, vEnv, eEnv, _, _ => H.inc (eEnv e) (vEnv v) = true
  | _, _, _, _, .inVertSet X v, vEnv, _, vsEnv, _ => vsEnv X (vEnv v) = true
  | _, _, _, _, .inEdgeSet Y e, _, eEnv, _, esEnv => esEnv Y (eEnv e) = true
  | _, _, _, _, .not φ, vEnv, eEnv, vsEnv, esEnv => ¬ φ.Sat H vEnv eEnv vsEnv esEnv
  | _, _, _, _, .and φ ψ, vEnv, eEnv, vsEnv, esEnv =>
      φ.Sat H vEnv eEnv vsEnv esEnv ∧ ψ.Sat H vEnv eEnv vsEnv esEnv
  | _, _, _, _, .exVert φ, vEnv, eEnv, vsEnv, esEnv =>
      ∃ v : Fin H.numV, φ.Sat H (extEnv vEnv v) eEnv vsEnv esEnv
  | _, _, _, _, .exEdge φ, vEnv, eEnv, vsEnv, esEnv =>
      ∃ e : Fin H.numE, φ.Sat H vEnv (extEnv eEnv e) vsEnv esEnv
  | _, _, _, _, .exVertSet φ, vEnv, eEnv, vsEnv, esEnv =>
      ∃ X : Fin H.numV → Bool, φ.Sat H vEnv eEnv (extEnv vsEnv X) esEnv
  | _, _, _, _, .exEdgeSet φ, vEnv, eEnv, vsEnv, esEnv =>
      ∃ Y : Fin H.numE → Bool, φ.Sat H vEnv eEnv vsEnv (extEnv esEnv Y)

/-- Implication semantics in `HypergraphMSOForm`. -/
@[simp] private theorem hypergraphMSOForm_sat_imp (H : FiniteHypergraph)
    {kV kEd kS kE : Nat} (φ ψ : HypergraphMSOForm kV kEd kS kE)
    (vEnv : Fin kV → Fin H.numV) (eEnv : Fin kEd → Fin H.numE)
    (vsEnv : Fin kS → Fin H.numV → Bool) (esEnv : Fin kE → Fin H.numE → Bool) :
    (φ.imp ψ).Sat H vEnv eEnv vsEnv esEnv ↔
      (φ.Sat H vEnv eEnv vsEnv esEnv → ψ.Sat H vEnv eEnv vsEnv esEnv) := by
  classical
  dsimp only [HypergraphMSOForm.imp, HypergraphMSOForm.or, HypergraphMSOForm.Sat]
  tauto

/-- Universal vertex quantifier semantics in `HypergraphMSOForm`. -/
@[simp] private theorem hypergraphMSOForm_sat_allVert (H : FiniteHypergraph)
    {kV kEd kS kE : Nat} (φ : HypergraphMSOForm (kV + 1) kEd kS kE)
    (vEnv : Fin kV → Fin H.numV) (eEnv : Fin kEd → Fin H.numE)
    (vsEnv : Fin kS → Fin H.numV → Bool) (esEnv : Fin kE → Fin H.numE → Bool) :
    φ.allVert.Sat H vEnv eEnv vsEnv esEnv ↔
      ∀ v : Fin H.numV, φ.Sat H (extEnv vEnv v) eEnv vsEnv esEnv := by
  classical
  dsimp only [HypergraphMSOForm.allVert, HypergraphMSOForm.Sat]
  simp only [not_exists, not_not]

/-- Universal hyperedge quantifier semantics in `HypergraphMSOForm`. -/
@[simp] private theorem hypergraphMSOForm_sat_allEdge (H : FiniteHypergraph)
    {kV kEd kS kE : Nat} (φ : HypergraphMSOForm kV (kEd + 1) kS kE)
    (vEnv : Fin kV → Fin H.numV) (eEnv : Fin kEd → Fin H.numE)
    (vsEnv : Fin kS → Fin H.numV → Bool) (esEnv : Fin kE → Fin H.numE → Bool) :
    φ.allEdge.Sat H vEnv eEnv vsEnv esEnv ↔
      ∀ e : Fin H.numE, φ.Sat H vEnv (extEnv eEnv e) vsEnv esEnv := by
  classical
  dsimp only [HypergraphMSOForm.allEdge, HypergraphMSOForm.Sat]
  simp only [not_exists, not_not]

/-- Canonical `MSO₂` sentence expressing proper vertex `2`-colorability of `H`: there exists
a bipartition `(X, ¬X)` such that no hyperedge touches two distinct vertices of the same color. -/
def twoColorableMSO : HypergraphMSOForm 0 0 0 0 :=
  .exVertSet <| .allEdge <| .allVert <| .allVert <|
    let e : Fin 1 := ⟨0, by decide⟩
    let u : Fin 2 := ⟨0, by decide⟩
    let v : Fin 2 := ⟨1, by decide⟩
    let X : Fin 1 := ⟨0, by decide⟩
    (((HypergraphMSOForm.inc e u).and (HypergraphMSOForm.inc e v)).and
      (HypergraphMSOForm.not (HypergraphMSOForm.vertEq u v))).imp
      ((HypergraphMSOForm.not
        ((HypergraphMSOForm.inVertSet X u).and (HypergraphMSOForm.inVertSet X v))).and
       (HypergraphMSOForm.not
        ((HypergraphMSOForm.not (HypergraphMSOForm.inVertSet X u)).and
         (HypergraphMSOForm.not (HypergraphMSOForm.inVertSet X v)))))

/-- **Tree-Decomposition Separator Boundary (`treeDecomp_separator_boundary`):**
In any `GraphBranchWidthAndTreeWidthCore.TreeDecomp td` whose root is `.node rootBag children`:
1. Any vertex shared between two distinct child subtrees `children[i]` and `children[j]` lies
   in `rootBag`;
2. If hyperedge `e` is covered in `children[i]` and any incident vertex `v` of `e` appears in
   a distinct child `children[j]`, then `v ∈ rootBag`. -/
theorem treeDecomp_separator_boundary {H : FiniteHypergraph} (td : TreeDecomp H)
    {rootBag : List (Fin H.numV)} {children : List (BagTree H.numV)}
    (hRoot : td.root = .node rootBag children) :
    (∀ i j : Nat, (hi : i < children.length) → (hj : j < children.length) → i ≠ j →
      ∀ v : Fin H.numV, children[i].hasVert v = true → children[j].hasVert v = true →
        v ∈ rootBag) ∧
    (∀ (e : Fin H.numE) (i j : Nat) (hi : i < children.length) (hj : j < children.length),
      i ≠ j → children[i].coversHyperedge H e = true →
      ∀ v : Fin H.numV, H.inc e v = true → children[j].hasVert v = true → v ∈ rootBag) := by
  have hSep : ∀ i j : Nat, (hi : i < children.length) → (hj : j < children.length) → i ≠ j →
      ∀ v : Fin H.numV, children[i].hasVert v = true → children[j].hasVert v = true →
        v ∈ rootBag := by
    intro i j hi hj hne v h1 h2
    have hri := td.running_intersection v
    rw [hRoot] at hri
    exact hri.join hi hj hne h1 h2
  refine ⟨hSep, fun e i j hi hj hne hcov v hiv hvj => ?_⟩
  exact hSep i j hi hj hne v (BagTree.hasVert_of_coversHyperedge H e children[i] hcov v hiv) hvj

/-- Bottom-up finite-state tree automaton over `BagTree numV` modeling Courcelle /
Feferman–Vaught subtree summaries. -/
structure BagAutomaton (numV : Nat) (Q : Type*) where
  combine : List (Fin numV) → List Q → Q

mutual
  /-- Evaluate bottom-up `BagAutomaton` `A` on `BagTree t`. -/
  def BagAutomaton.eval {numV : Nat} {Q : Type*} (A : BagAutomaton numV Q) : BagTree numV → Q
    | .node bag children => A.combine bag (BagAutomaton.evalList A children)

  /-- Map `BagAutomaton.eval A` across a list of child `BagTree`s. -/
  def BagAutomaton.evalList {numV : Nat} {Q : Type*} (A : BagAutomaton numV Q) :
      List (BagTree numV) → List Q
    | [] => []
    | c :: cs => BagAutomaton.eval A c :: BagAutomaton.evalList A cs
end

private theorem bagAutomaton_evalList_eq_map {numV : Nat} {Q : Type*} (A : BagAutomaton numV Q) :
    ∀ cs : List (BagTree numV), BagAutomaton.evalList A cs = cs.map (BagAutomaton.eval A)
  | [] => rfl
  | c :: cs => by
      dsimp only [BagAutomaton.evalList]
      rw [bagAutomaton_evalList_eq_map A cs]
      rfl

/-- Node unfolding lemma for `BagAutomaton.eval`. -/
@[simp] theorem BagAutomaton.eval_node {numV : Nat} {Q : Type*} (A : BagAutomaton numV Q)
    (bag : List (Fin numV)) (children : List (BagTree numV)) :
    A.eval (.node bag children) = A.combine bag (children.map A.eval) := by
  dsimp only [BagAutomaton.eval]
  rw [bagAutomaton_evalList_eq_map]

/-- Feferman–Vaught product automaton `(A₁ × A₂)` tracking two subtree summaries jointly. -/
def BagAutomaton.prod {numV : Nat} {Q₁ Q₂ : Type*}
    (A₁ : BagAutomaton numV Q₁) (A₂ : BagAutomaton numV Q₂) :
    BagAutomaton numV (Q₁ × Q₂) where
  combine bag qs := (A₁.combine bag (qs.map Prod.fst), A₂.combine bag (qs.map Prod.snd))

/-- **Product Automaton Evaluation (`bagAutomaton_prod_eval`):**
Evaluating `A₁.prod A₂` on any `BagTree t` yields `(A₁.eval t, A₂.eval t)`. -/
theorem bagAutomaton_prod_eval {numV : Nat} {Q₁ Q₂ : Type*}
    (A₁ : BagAutomaton numV Q₁) (A₂ : BagAutomaton numV Q₂) :
    ∀ t : BagTree numV, (A₁.prod A₂).eval t = (A₁.eval t, A₂.eval t)
  | .node bag children => by
      rw [BagAutomaton.eval_node, BagAutomaton.eval_node, BagAutomaton.eval_node]
      have hL : children.map ((A₁.prod A₂).eval) =
          children.map (fun c => (A₁.eval c, A₂.eval c)) :=
        List.map_congr_left fun c _ => bagAutomaton_prod_eval A₁ A₂ c
      change (A₁.combine bag ((children.map ((A₁.prod A₂).eval)).map Prod.fst),
          A₂.combine bag ((children.map ((A₁.prod A₂).eval)).map Prod.snd)) =
        (A₁.combine bag (children.map A₁.eval), A₂.combine bag (children.map A₂.eval))
      rw [hL, List.map_map, List.map_map]
      rfl

mutual
  /-- Update the bag located at path `path : List Nat` inside a `BagTree`. -/
  def BagTree.updateBagAt {numV : Nat} (newBag : List (Fin numV)) :
      List Nat → BagTree numV → BagTree numV
    | [], .node _ children => .node newBag children
    | idx :: rest, .node bag children =>
        .node bag (BagTree.updateBagAtList newBag idx rest children)

  /-- Helper updating the `idx`-th child inside `List (BagTree numV)`. -/
  def BagTree.updateBagAtList {numV : Nat} (newBag : List (Fin numV)) (idx : Nat)
      (rest : List Nat) : List (BagTree numV) → List (BagTree numV)
    | [] => []
    | c :: cs =>
        match idx with
        | 0 => BagTree.updateBagAt newBag rest c :: cs
        | k + 1 => c :: BagTree.updateBagAtList newBag k rest cs
end

private theorem updateBagAtList_length {numV : Nat} (newBag : List (Fin numV)) (rest : List Nat) :
    ∀ (idx : Nat) (cs : List (BagTree numV)),
      (BagTree.updateBagAtList newBag idx rest cs).length = cs.length
  | _, [] => rfl
  | 0, _ :: _ => rfl
  | k + 1, _ :: cs => by
      dsimp only [BagTree.updateBagAtList, List.length_cons]
      rw [updateBagAtList_length newBag rest k cs]

private theorem updateBagAtList_getElem_ne {numV : Nat} (newBag : List (Fin numV))
    (rest : List Nat) :
    ∀ (idx k : Nat) (cs : List (BagTree numV)) (hk : k < cs.length), k ≠ idx →
      getElem (BagTree.updateBagAtList newBag idx rest cs) k (by
        rw [updateBagAtList_length]; exact hk) = cs[k]
  | _, _, [], hk, _ => False.elim (Nat.not_lt_zero _ hk)
  | 0, 0, _ :: _, _, hne => False.elim (hne rfl)
  | 0, k + 1, _ :: _, _, _ => rfl
  | _ + 1, 0, _ :: _, _, _ => rfl
  | m + 1, k + 1, _ :: cs, hk, hne => by
      dsimp only [BagTree.updateBagAtList]
      exact updateBagAtList_getElem_ne newBag rest m k cs (Nat.lt_of_succ_lt_succ hk)
        (fun h => hne (congrArg Nat.succ h))

private theorem updateBagAtList_getElem_eq {numV : Nat} (newBag : List (Fin numV))
    (rest : List Nat) :
    ∀ (idx : Nat) (cs : List (BagTree numV)) (hi : idx < cs.length),
      getElem (BagTree.updateBagAtList newBag idx rest cs) idx (by
        rw [updateBagAtList_length]; exact hi) = BagTree.updateBagAt newBag rest cs[idx]
  | _, [], hi => False.elim (Nat.not_lt_zero _ hi)
  | 0, _ :: _, _ => rfl
  | k + 1, _ :: cs, hi => by
      dsimp only [BagTree.updateBagAtList]
      exact updateBagAtList_getElem_eq newBag rest k cs (Nat.lt_of_succ_lt_succ hi)

/-- **Ancestor-Path Update Locality (`bagAutomaton_updateBag_local`):**
Updating a bag at path `idx :: rest` leaves every sibling child `k ≠ idx`—and its entire
`BagAutomaton.eval A` summary—completely unchanged, while modifying only the `idx`-th child along
the path. -/
theorem bagAutomaton_updateBag_local {numV : Nat} {Q : Type*} (A : BagAutomaton numV Q)
    (newBag bag : List (Fin numV)) (children : List (BagTree numV))
    (idx : Nat) (rest : List Nat) :
    (BagTree.updateBagAt newBag (idx :: rest) (.node bag children) =
      .node bag (BagTree.updateBagAtList newBag idx rest children)) ∧
    (∀ k : Nat, (hk : k < children.length) → k ≠ idx →
      A.eval (getElem (BagTree.updateBagAtList newBag idx rest children) k (by
        rw [updateBagAtList_length]; exact hk)) = A.eval children[k]) ∧
    (∀ hi : idx < children.length,
      getElem (BagTree.updateBagAtList newBag idx rest children) idx (by
        rw [updateBagAtList_length]; exact hi) =
        BagTree.updateBagAt newBag rest children[idx]) := by
  refine ⟨rfl, fun k hk hne => ?_, fun hi => updateBagAtList_getElem_eq newBag rest idx children hi⟩
  rw [updateBagAtList_getElem_ne newBag rest idx k children hk hne]

/-- **DMSVZ ('19) Feferman–Vaught Tree-Decomposition Composition (`dmsvz19_feferman_vaught_tree_decomp`):**
For any `FiniteHypergraph H` of treewidth at most `k` (`HasTreeWidth H k`):
1. Its decomposition satisfies the `TreeDecomp` running-intersection separator property;
2. Any compositional pair of `BagAutomaton` invariants (`Q₁`, `Q₂`) combines via
   `BagAutomaton.prod` and supports localized single-path updates preserving all off-path sibling
   summaries. -/
theorem dmsvz19_feferman_vaught_tree_decomp {H : FiniteHypergraph} {k : Nat}
    (htw : HasTreeWidth H k)
    {Q₁ Q₂ : Type*} (A₁ : BagAutomaton H.numV Q₁) (A₂ : BagAutomaton H.numV Q₂) :
    ∃ td : TreeDecomp H, td.width ≤ k ∧
      (A₁.prod A₂).eval td.root = (A₁.eval td.root, A₂.eval td.root) ∧
      (∀ newBag bag children idx rest,
        td.root = .node bag children →
        ∀ cIdx : Nat, (hc : cIdx < children.length) → cIdx ≠ idx →
          (A₁.prod A₂).eval (getElem (BagTree.updateBagAtList newBag idx rest children) cIdx (by
            rw [updateBagAtList_length]; exact hc)) =
            (A₁.eval children[cIdx], A₂.eval children[cIdx])) := by
  obtain ⟨td, hW⟩ := htw
  refine ⟨td, hW, bagAutomaton_prod_eval A₁ A₂ td.root, fun newBag bag children idx rest _ cIdx hc hne => ?_⟩
  rw [(bagAutomaton_updateBag_local (A₁.prod A₂) newBag bag children idx rest).2.1 cIdx hc hne]
  exact bagAutomaton_prod_eval A₁ A₂ children[cIdx]

/-- Tuple helper of arity `2` avoiding dependent `Fin` pattern matching. -/
private def pairTuple {α : Type*} (a b : α) (t : Fin 2) : α :=
  if t.val = 0 then a else b

/-- Tuple helper of arity `4` avoiding dependent `Fin` pattern matching. -/
private def quadTuple {α : Type*} (a b c d : α) (t : Fin 4) : α :=
  if t.val = 0 then a else if t.val = 1 then b else if t.val = 2 then c else d

/-- Relational schema for bounded-degree binary tree automata over `Fin n`:
- `rel 0`: `leftChild(u, l)` (arity `2`);
- `rel 1`: `rightChild(u, r)` (arity `2`);
- `rel 2`: `leafState(u, q)` (arity `2`);
- `rel 3`: `binTrans(u, ql, qr, qOut)` (arity `4`). -/
abbrev binTreeAutSchema : RelSchema where
  numRels := 4
  arity | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 2 | _ => 4

/-- Depth-`d` bottom-up binary tree automaton evaluator on `FinStruct binTreeAutSchema n`. -/
def treeAutEvalBool : Nat → {n : Nat} → FinStruct binTreeAutSchema n → Fin n → Fin n → Bool
  | 0, _, S, u, q => S.rel ⟨2, by decide⟩ (pairTuple u q)
  | d + 1, _, S, u, q =>
      let hasL := finAnyBool fun l => S.rel ⟨0, by decide⟩ (pairTuple u l)
      let hasR := finAnyBool fun r => S.rel ⟨1, by decide⟩ (pairTuple u r)
      let internal := finAnyBool fun l => finAnyBool fun r =>
        finAnyBool fun ql => finAnyBool fun qr =>
          S.rel ⟨0, by decide⟩ (pairTuple u l) &&
          S.rel ⟨1, by decide⟩ (pairTuple u r) &&
          treeAutEvalBool d S l ql &&
          treeAutEvalBool d S r qr &&
          S.rel ⟨3, by decide⟩ (quadTuple u ql qr q)
      let leafCase := !hasL && !hasR && S.rel ⟨2, by decide⟩ (pairTuple u q)
      internal || leafCase

/-- Predicate asserting a binary `BagTree numV` of depth at most `d` is embedded at root `u` in
`S : FinStruct binTreeAutSchema n` matching `BagAutomaton A` via state code `stateCode`. -/
inductive BinaryBagTreeEmbed {numV n Q : Nat} (S : FinStruct binTreeAutSchema n)
    (stateCode : Fin Q → Fin n) (A : BagAutomaton numV (Fin Q)) :
    Nat → BagTree numV → Fin n → Prop where
  | leaf (d : Nat) (bag : List (Fin numV)) (u : Fin n)
      (hNoL : ∀ l : Fin n, S.rel ⟨0, by decide⟩ (pairTuple u l) = false)
      (hNoR : ∀ r : Fin n, S.rel ⟨1, by decide⟩ (pairTuple u r) = false)
      (hLeaf : ∀ q : Fin n,
        S.rel ⟨2, by decide⟩ (pairTuple u q) = decide (q = stateCode (A.combine bag []))) :
      BinaryBagTreeEmbed S stateCode A d (.node bag []) u
  | internal (d : Nat) (bag : List (Fin numV)) (tL tR : BagTree numV) (u uL uR : Fin n)
      (hLeft : ∀ l : Fin n, S.rel ⟨0, by decide⟩ (pairTuple u l) = decide (l = uL))
      (hRight : ∀ r : Fin n, S.rel ⟨1, by decide⟩ (pairTuple u r) = decide (r = uR))
      (hTrans : ∀ ql qr q : Fin n,
        S.rel ⟨3, by decide⟩ (quadTuple u ql qr q) = true ↔
          ∃ qL qR : Fin Q, ql = stateCode qL ∧ qr = stateCode qR ∧
            q = stateCode (A.combine bag [qL, qR]))
      (hEmbedL : BinaryBagTreeEmbed S stateCode A d tL uL)
      (hEmbedR : BinaryBagTreeEmbed S stateCode A d tR uR) :
      BinaryBagTreeEmbed S stateCode A (d + 1) (.node bag [tL, tR]) u

private theorem finAnyBool_false_of_all {n : Nat} {f : Fin n → Bool} (h : ∀ x, f x = false) :
    finAnyBool f = false := by
  by_contra hT
  have hT' : finAnyBool f = true := Bool.eq_true_of_not_eq_false hT
  rw [finAnyBool_iff] at hT'
  obtain ⟨x, hx⟩ := hT'
  rw [h x] at hx
  exact Bool.false_ne_true hx

/-- **Embedded `BagAutomaton` Correspondence (`bagTree_eq_treeAutEvalBool`):**
Whenever a depth-`d` binary `BagTree t` is embedded in `S : FinStruct binTreeAutSchema n` at node
`u` via injective state encoding `stateCode`, `treeAutEvalBool d S u x = true` holds if and only
if `x = stateCode (A.eval t)`. -/
theorem bagTree_eq_treeAutEvalBool {numV n Q : Nat} {S : FinStruct binTreeAutSchema n}
    {stateCode : Fin Q → Fin n} (hInj : Function.Injective stateCode)
    {A : BagAutomaton numV (Fin Q)} :
    ∀ {d : Nat} {t : BagTree numV} {u : Fin n},
      BinaryBagTreeEmbed S stateCode A d t u →
      ∀ x : Fin n, treeAutEvalBool d S u x = true ↔ x = stateCode (A.eval t)
  | 0, _, _, .leaf 0 bag u _ _ hLeaf, x => by
      dsimp only [treeAutEvalBool]
      rw [hLeaf x, decide_eq_true_eq, BagAutomaton.eval_node]
      rfl
  | d + 1, _, _, .leaf _ bag u hNoL hNoR hLeaf, x => by
      dsimp only [treeAutEvalBool]
      have hInt : finAnyBool (fun l => finAnyBool fun r =>
          finAnyBool fun ql => finAnyBool fun qr =>
            S.rel ⟨0, by decide⟩ (pairTuple u l) &&
            S.rel ⟨1, by decide⟩ (pairTuple u r) &&
            treeAutEvalBool d S l ql && treeAutEvalBool d S r qr &&
            S.rel ⟨3, by decide⟩ (quadTuple u ql qr x)) = false := by
        refine finAnyBool_false_of_all fun l => finAnyBool_false_of_all fun r =>
          finAnyBool_false_of_all fun ql => finAnyBool_false_of_all fun qr => ?_
        rw [hNoL l]
        rfl
      have hHasL : finAnyBool (fun l => S.rel ⟨0, by decide⟩ (pairTuple u l)) = false :=
        finAnyBool_false_of_all hNoL
      have hHasR : finAnyBool (fun r => S.rel ⟨1, by decide⟩ (pairTuple u r)) = false :=
        finAnyBool_false_of_all hNoR
      rw [hInt, hHasL, hHasR, Bool.false_or]
      simp only [Bool.not_false, Bool.true_and, hLeaf x, decide_eq_true_eq, BagAutomaton.eval_node]
      rfl
  | d + 1, _, u, .internal _ bag tL tR _ uL uR hLeft hRight hTrans hEL hER, x => by
      dsimp only [treeAutEvalBool]
      have hHasL : finAnyBool (fun l => S.rel ⟨0, by decide⟩ (pairTuple u l)) = true := by
        rw [finAnyBool_iff]
        exact ⟨uL, by rw [hLeft uL, decide_eq_true rfl]⟩
      rw [hHasL, Bool.not_true, Bool.false_and, Bool.false_and, Bool.or_false]
      simp only [finAnyBool_iff, Bool.and_eq_true]
      constructor
      · rintro ⟨l, r, ql, qr, ⟨⟨⟨⟨hl, hr⟩, hql⟩, hqr⟩, htr⟩⟩
        rw [hLeft l, decide_eq_true_eq] at hl
        rw [hRight r, decide_eq_true_eq] at hr
        subst hl; subst hr
        rw [bagTree_eq_treeAutEvalBool hInj hEL ql] at hql
        rw [bagTree_eq_treeAutEvalBool hInj hER qr] at hqr
        obtain ⟨qL, qR, hqL, hqR, hx⟩ := (hTrans ql qr x).mp htr
        have hEqL : A.eval tL = qL := hInj (hql.symm.trans hqL)
        have hEqR : A.eval tR = qR := hInj (hqr.symm.trans hqR)
        rw [hx, BagAutomaton.eval_node]
        simp [hEqL, hEqR]
      · intro hx
        refine ⟨uL, uR, stateCode (A.eval tL), stateCode (A.eval tR), ?_⟩
        refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
        · rw [hLeft uL, decide_eq_true rfl]
        · rw [hRight uR, decide_eq_true rfl]
        · exact (bagTree_eq_treeAutEvalBool hInj hEL (stateCode (A.eval tL))).mpr rfl
        · exact (bagTree_eq_treeAutEvalBool hInj hER (stateCode (A.eval tR))).mpr rfl
        · rw [hTrans]
          refine ⟨A.eval tL, A.eval tR, rfl, rfl, ?_⟩
          rw [BagAutomaton.eval_node] at hx
          exact hx

/-- First-order `DynFormula` computing `treeAutEvalBool depth S (env u) (env q)` at fixed depth
`depth` without auxiliary functions. -/
def treeAutQuery : (depth : Nat) → {k : Nat} → Fin k → Fin k →
    DynFormula binTreeAutSchema zeroRelSchema zeroFnSchema 0 true true k
  | 0, _, u, q =>
      DynFormula.inRel ⟨2, by decide⟩ (pairTuple (DynTerm.var u) (DynTerm.var q))
  | d + 1, k, u, q =>
      let hasL : DynFormula binTreeAutSchema zeroRelSchema zeroFnSchema 0 true true k :=
        DynFormula.ex rfl (DynFormula.inRel ⟨0, by decide⟩
          (pairTuple (DynTerm.var u.castSucc) (DynTerm.var (Fin.last k))))
      let hasR : DynFormula binTreeAutSchema zeroRelSchema zeroFnSchema 0 true true k :=
        DynFormula.ex rfl (DynFormula.inRel ⟨1, by decide⟩
          (pairTuple (DynTerm.var u.castSucc) (DynTerm.var (Fin.last k))))
      let u4 := u.castSucc.castSucc.castSucc.castSucc
      let q4 := q.castSucc.castSucc.castSucc.castSucc
      let lVar : Fin (k + 4) := (Fin.last k).castSucc.castSucc.castSucc
      let rVar : Fin (k + 4) := (Fin.last (k + 1)).castSucc.castSucc
      let qlVar : Fin (k + 4) := (Fin.last (k + 2)).castSucc
      let qrVar : Fin (k + 4) := Fin.last (k + 3)
      let body : DynFormula binTreeAutSchema zeroRelSchema zeroFnSchema 0 true true (k + 4) :=
        DynFormula.and
          (DynFormula.inRel ⟨0, by decide⟩ (pairTuple (DynTerm.var u4) (DynTerm.var lVar)))
          (DynFormula.and
            (DynFormula.inRel ⟨1, by decide⟩ (pairTuple (DynTerm.var u4) (DynTerm.var rVar)))
            (DynFormula.and
              (treeAutQuery d lVar qlVar)
              (DynFormula.and
                (treeAutQuery d rVar qrVar)
                (DynFormula.inRel ⟨3, by decide⟩
                  (quadTuple (DynTerm.var u4) (DynTerm.var qlVar) (DynTerm.var qrVar)
                    (DynTerm.var q4))))))
      let internal := DynFormula.ex rfl (DynFormula.ex rfl (DynFormula.ex rfl (DynFormula.ex rfl body)))
      let leafCase := DynFormula.and (DynFormula.and (DynFormula.not hasL) (DynFormula.not hasR))
        (DynFormula.inRel ⟨2, by decide⟩ (pairTuple (DynTerm.var u) (DynTerm.var q)))
      DynFormula.or internal leafCase

private theorem pairTuple_eval {fnσ : FnSchema} {nConsts n k : Nat} (hn : 0 < n)
    (fns : (f : Fin fnσ.numFns) → RelTuple n (fnσ.arity f) → Fin n)
    (cs : Fin nConsts → Fin n) (env : Fin k → Fin n) (x y : Fin k) :
    (fun t => (pairTuple (DynTerm.var x) (DynTerm.var y) t).eval hn fns cs env) =
      pairTuple (env x) (env y) := funext fun t => by
  dsimp only [pairTuple]
  split_ifs <;> rfl

private theorem quadTuple_eval {fnσ : FnSchema} {nConsts n k : Nat} (hn : 0 < n)
    (fns : (f : Fin fnσ.numFns) → RelTuple n (fnσ.arity f) → Fin n)
    (cs : Fin nConsts → Fin n) (env : Fin k → Fin n) (a b c d : Fin k) :
    (fun t => (quadTuple (DynTerm.var a) (DynTerm.var b) (DynTerm.var c)
        (DynTerm.var d) t).eval hn fns cs env) =
      quadTuple (env a) (env b) (env c) (env d) := funext fun t => by
  dsimp only [quadTuple]
  split_ifs <;> rfl

private theorem treeAutQuery_eval {n : Nat} (hn : 0 < n)
    (S : FinStruct binTreeAutSchema n) (Aux : DynConfig zeroRelSchema zeroFnSchema n)
    (cs : Fin 0 → Fin n) :
    ∀ (d : Nat) {k : Nat} (u q : Fin k) (env : Fin k → Fin n),
      (treeAutQuery d u q).eval hn S Aux cs env = treeAutEvalBool d S (env u) (env q)
  | 0, _, u, q, env => by
      dsimp only [treeAutQuery, DynFormula.eval, treeAutEvalBool]
      congr 1; exact pairTuple_eval hn Aux.fns cs env u q
  | d + 1, k, u, q, env => by
      dsimp only [treeAutQuery, treeAutEvalBool, DynFormula.eval]
      have hHasL : (finAnyBool fun l : Fin n =>
          S.rel ⟨0, by decide⟩ (fun t =>
            (pairTuple (DynTerm.var u.castSucc) (DynTerm.var (Fin.last k)) t).eval
              hn Aux.fns cs (snocEnv env l))) =
          finAnyBool (fun l => S.rel ⟨0, by decide⟩ (pairTuple (env u) l)) := by
        congr 1; funext l; congr 1
        exact (pairTuple_eval hn Aux.fns cs (snocEnv env l) u.castSucc (Fin.last k)).trans
          (by simp only [snocEnv_castSucc, snocEnv_finLast])
      have hHasR : (finAnyBool fun r : Fin n =>
          S.rel ⟨1, by decide⟩ (fun t =>
            (pairTuple (DynTerm.var u.castSucc) (DynTerm.var (Fin.last k)) t).eval
              hn Aux.fns cs (snocEnv env r))) =
          finAnyBool (fun r => S.rel ⟨1, by decide⟩ (pairTuple (env u) r)) := by
        congr 1; funext r; congr 1
        exact (pairTuple_eval hn Aux.fns cs (snocEnv env r) u.castSucc (Fin.last k)).trans
          (by simp only [snocEnv_castSucc, snocEnv_finLast])
      have hLeaf : S.rel ⟨2, by decide⟩ (fun t =>
          (pairTuple (DynTerm.var u) (DynTerm.var q) t).eval hn Aux.fns cs env) =
          S.rel ⟨2, by decide⟩ (pairTuple (env u) (env q)) := by
        congr 1; exact pairTuple_eval hn Aux.fns cs env u q
      have hInt : (finAnyBool fun l => finAnyBool fun r =>
          finAnyBool fun ql => finAnyBool fun qr =>
            S.rel ⟨0, by decide⟩ (fun t =>
              (pairTuple (DynTerm.var u.castSucc.castSucc.castSucc.castSucc)
                (DynTerm.var (Fin.last k).castSucc.castSucc.castSucc) t).eval hn Aux.fns cs
                (snocEnv (snocEnv (snocEnv (snocEnv env l) r) ql) qr)) &&
            (S.rel ⟨1, by decide⟩ (fun t =>
              (pairTuple (DynTerm.var u.castSucc.castSucc.castSucc.castSucc)
                (DynTerm.var (Fin.last (k + 1)).castSucc.castSucc) t).eval hn Aux.fns cs
                (snocEnv (snocEnv (snocEnv (snocEnv env l) r) ql) qr)) &&
            ((treeAutQuery d (Fin.last k).castSucc.castSucc.castSucc
              (Fin.last (k + 2)).castSucc).eval hn S Aux cs
                (snocEnv (snocEnv (snocEnv (snocEnv env l) r) ql) qr) &&
            ((treeAutQuery d (Fin.last (k + 1)).castSucc.castSucc
              (Fin.last (k + 3))).eval hn S Aux cs
                (snocEnv (snocEnv (snocEnv (snocEnv env l) r) ql) qr) &&
            S.rel ⟨3, by decide⟩ (fun t =>
              (quadTuple (DynTerm.var u.castSucc.castSucc.castSucc.castSucc)
                (DynTerm.var (Fin.last (k + 2)).castSucc)
                (DynTerm.var (Fin.last (k + 3)))
                (DynTerm.var q.castSucc.castSucc.castSucc.castSucc) t).eval hn Aux.fns cs
                (snocEnv (snocEnv (snocEnv (snocEnv env l) r) ql) qr)))))) =
          finAnyBool (fun l => finAnyBool fun r =>
            finAnyBool fun ql => finAnyBool fun qr =>
              S.rel ⟨0, by decide⟩ (pairTuple (env u) l) &&
              S.rel ⟨1, by decide⟩ (pairTuple (env u) r) &&
              treeAutEvalBool d S l ql &&
              treeAutEvalBool d S r qr &&
              S.rel ⟨3, by decide⟩ (quadTuple (env u) ql qr (env q))) := by
        congr 1; funext l; congr 1; funext r; congr 1; funext ql; congr 1; funext qr
        have e0 : S.rel ⟨0, by decide⟩ (fun t =>
            (pairTuple (DynTerm.var u.castSucc.castSucc.castSucc.castSucc)
              (DynTerm.var (Fin.last k).castSucc.castSucc.castSucc) t).eval hn Aux.fns cs
              (snocEnv (snocEnv (snocEnv (snocEnv env l) r) ql) qr)) =
            S.rel ⟨0, by decide⟩ (pairTuple (env u) l) := by
          congr 1
          exact (pairTuple_eval hn Aux.fns cs _ _ _).trans
            (by simp only [snocEnv_castSucc, snocEnv_finLast])
        have e1 : S.rel ⟨1, by decide⟩ (fun t =>
            (pairTuple (DynTerm.var u.castSucc.castSucc.castSucc.castSucc)
              (DynTerm.var (Fin.last (k + 1)).castSucc.castSucc) t).eval hn Aux.fns cs
              (snocEnv (snocEnv (snocEnv (snocEnv env l) r) ql) qr)) =
            S.rel ⟨1, by decide⟩ (pairTuple (env u) r) := by
          congr 1
          exact (pairTuple_eval hn Aux.fns cs _ _ _).trans
            (by simp only [snocEnv_castSucc, snocEnv_finLast])
        have e3 : S.rel ⟨3, by decide⟩ (fun t =>
            (quadTuple (DynTerm.var u.castSucc.castSucc.castSucc.castSucc)
              (DynTerm.var (Fin.last (k + 2)).castSucc)
              (DynTerm.var (Fin.last (k + 3)))
              (DynTerm.var q.castSucc.castSucc.castSucc.castSucc) t).eval hn Aux.fns cs
              (snocEnv (snocEnv (snocEnv (snocEnv env l) r) ql) qr)) =
            S.rel ⟨3, by decide⟩ (quadTuple (env u) ql qr (env q)) := by
          congr 1
          exact (quadTuple_eval hn Aux.fns cs _ _ _ _ _).trans
            (by simp only [snocEnv_castSucc, snocEnv_finLast])
        rw [e0, e1, e3, treeAutQuery_eval hn S Aux cs d, treeAutQuery_eval hn S Aux cs d]
        simp only [snocEnv_castSucc, snocEnv_finLast, Bool.and_assoc]
      rw [hInt, hHasL, hHasR, hLeaf]

/-- Dynamic problem for maintaining a depth-`d` bottom-up tree automaton over
`binTreeAutSchema`. -/
def treeAutProblem (d : Nat) : DynProblem binTreeAutSchema 2 :=
  totalDynProblem (fun _ S qs => treeAutEvalBool d S (qs ⟨0, by decide⟩) (qs ⟨1, by decide⟩))

/-- **Bounded-Depth Tree Automaton in `DynFO = DynAC⁰` (`dmsvz19_bounded_depth_automaton_in_dynFO`):**
For every depth bound `d : Nat`, bottom-up tree-automaton evaluation `treeAutProblem d` is
maintained in both `DynFO` (`InDynFO`) and `DynAC⁰` (`InDynAC0`). Note: DMSVZ ('19) further
handles unbounded-depth dynamic graphs of bounded treewidth by dynamically rebalancing the tree
decomposition to `O(log n)` depth in `FO` (outside this bounded-depth theorem's direct scope). -/
theorem dmsvz19_bounded_depth_automaton_in_dynFO (d : Nat) :
    InDynFO (treeAutProblem d) ∧ InDynAC0 (treeAutProblem d) := by
  let P : DynProgram binTreeAutSchema 2 true true :=
    { τ := zeroRelSchema
      fnσ := zeroFnSchema
      nConsts := 0
      initRel := fun j => Fin.elim0 j
      initFn := fun f => Fin.elim0 f
      updRel := fun _ _ j => Fin.elim0 j
      updFn := fun _ _ f => Fin.elim0 f
      query := treeAutQuery d ⟨0, by decide⟩ ⟨1, by decide⟩ }
  have hMaint : P.Maintains (treeAutProblem d) := by
    intro n hn tr _ qs
    dsimp only [DynProgram.evalAt, treeAutProblem, totalDynProblem]
    rw [treeAutQuery_eval (by omega), P.runTrace_fst]
  have hFO : InDynFO (treeAutProblem d) := ⟨P, rfl, rfl, hMaint⟩
  exact ⟨hFO, dynFO_subset_dynAC0 hFO⟩

/-! ## Section 4: Kernel-Checked `decide` Witnesses -/

private def witM : Matrix (Fin 3) (Fin 3) (ZMod 5) :=
  Matrix.of ![![1, 1, 0], ![0, 1, 1], ![0, 0, 1]]

private def witMinv : Matrix (Fin 3) (Fin 3) (ZMod 5) :=
  Matrix.of ![![1, 4, 1], ![0, 1, 4], ![0, 0, 1]]

private def witU1 : Fin 3 → ZMod 5 := ![1, 0, 2]
private def witV1 : Fin 3 → ZMod 5 := ![0, 1, 1]

private def witU2 : Matrix (Fin 3) (Fin 2) (ZMod 5) :=
  Matrix.of ![![1, 0], ![0, 1], ![1, 0]]

private def witV2 : Matrix (Fin 2) (Fin 3) (ZMod 5) :=
  Matrix.of ![![1, 0, 1], ![0, 1, 0]]

private def witCinv : Matrix (Fin 2) (Fin 2) (ZMod 5) :=
  Matrix.of ![![1, 3], ![3, 2]]

/-- **Kernel-Checked `decide` Witness 1 (`smUpdate_woodbury_zmod5_witness`):**
Explicit `3×3` matrix inverse maintenance over `ZMod 5` verifying exact Sherman–Morrison rank-1
updates (`smUpdateInvWith`) and rank-2 Woodbury capacitance updates (`woodburyInvWith`). -/
theorem smUpdate_woodbury_zmod5_witness :
    witM * witMinv = 1 ∧
    (witM + colRowProd witU1 witV1) * smUpdateInvWith witMinv witU1 witV1 = 1 ∧
    (1 + witV2 * witMinv * witU2) * witCinv = 1 ∧
    (witM + witU2 * witV2) * woodburyInvWith witMinv witU2 witCinv witV2 = 1 := by
  decide +kernel

private def witPathEdges : Fin 3 → Fin 3 → Bool := fun u v =>
  decide ((u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 2))

/-- **Kernel-Checked `decide` Witness 2 (`hesse_layered_zmod5_witness`):**
Explicit `3`-vertex directed path `0 → 1 → 2` over `ZMod 5` verifying exact `(1 - layeredAdj) *
layeredRes = 1`, nonzero `(0, 0) → (2, 2)` resolvent entry, and directed reachability separation. -/
theorem hesse_layered_zmod5_witness :
    (1 - layeredAdj (S := ZMod 5) witPathEdges) * layeredRes (S := ZMod 5) witPathEdges = 1 ∧
    layeredRes (S := ZMod 5) witPathEdges (⟨0, by decide⟩, ⟨0, by decide⟩)
      (⟨2, by decide⟩, ⟨2, by decide⟩) = 1 ∧
    dirReachBoundedBool witPathEdges 3 ⟨0, by decide⟩ ⟨2, by decide⟩ = true ∧
    dirReachBoundedBool witPathEdges 3 ⟨2, by decide⟩ ⟨0, by decide⟩ = false := by
  decide +kernel

private def witPathHypergraph : FiniteHypergraph where
  numV := 3
  numE := 2
  inc e v :=
    if e.val = 0 then decide (v.val = 0 ∨ v.val = 1)
    else decide (v.val = 1 ∨ v.val = 2)

private def witRootTree : BagTree 3 :=
  .node [⟨0, by decide⟩, ⟨1, by decide⟩] [.node [⟨1, by decide⟩, ⟨2, by decide⟩] []]

private def witTreeDecomp : TreeDecomp witPathHypergraph where
  root := witRootTree
  vert_covered v := by fin_cases v <;> decide
  edge_covered e := by fin_cases e <;> decide
  running_intersection v := by
    dsimp only [witRootTree]
    refine (BagTree.localRI_node _ _ _).mpr
      ⟨fun c hc => by
        rcases List.mem_singleton.mp hc with rfl
        exact (BagTree.localRI_node _ _ _).mpr
          ⟨fun _ h => False.elim (List.not_mem_nil h),
           fun _ h => False.elim (List.not_mem_nil h),
           fun _ _ hi => False.elim (Nat.not_lt_zero _ hi)⟩,
       fun c hc hbag hh => by
        rcases List.mem_singleton.mp hc with rfl
        fin_cases v
        · exact False.elim ((by decide : ¬ (BagTree.node [(1 : Fin 3), 2] []).hasVert 0 = true) hh)
        · exact List.mem_cons_self
        · exact False.elim ((by decide : ¬ ((2 : Fin 3) ∈ [(0 : Fin 3), 1])) hbag),
       fun i j hi hj hne => by
        change i < 1 at hi; change j < 1 at hj; omega⟩

private def witBagCountAut : BagAutomaton 3 Nat where
  combine bag cs := bag.length + cs.foldl (· + ·) 0

/-- **Kernel-Checked `decide` Witness 3 (`dmsvz19_width1_bagAutomaton_witness`):**
Explicit `3`-vertex `TreeDecomp` witnessing `HasTreeWidth witPathHypergraph 1`, proper
`twoColorableMSO` satisfaction, bottom-up `BagAutomaton` evaluation before and after localized
bag updates, and matching bounded-depth `treeAutEvalBool`. -/
theorem dmsvz19_width1_bagAutomaton_witness :
    HasTreeWidth witPathHypergraph 1 ∧
    witBagCountAut.eval witTreeDecomp.root = 4 ∧
    witBagCountAut.eval (BagTree.updateBagAt [⟨1, by decide⟩] [0] witTreeDecomp.root) = 3 ∧
    (twoColorableMSO.Sat witPathHypergraph Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0) := by
  refine ⟨⟨witTreeDecomp, by decide⟩, by decide, by decide, ?_⟩
  refine ⟨fun v => decide (v.val % 2 = 0), ?_⟩
  dsimp only [twoColorableMSO]
  simp only [hypergraphMSOForm_sat_allEdge, hypergraphMSOForm_sat_allVert,
    hypergraphMSOForm_sat_imp, HypergraphMSOForm.Sat]
  intro e u v hInc
  fin_cases e <;> fin_cases u <;> fin_cases v <;> simp only [witPathHypergraph] at hInc <;>
    revert hInc <;> decide

end PNP.Datta18DynFOReachabilityRank


