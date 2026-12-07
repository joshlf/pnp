/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.HK71BilinearTensorRankCore
import PNP.KoszulFlatteningTensorCore

/-!
# Landsberg–Ottaviani (2015) `2n² - n` Matrix-Multiplication Border-Rank Lower Bound

This module proves the characteristic-free **Landsberg–Ottaviani (2015)** border-rank lower
bound for matrix multiplication:

- **J. M. Landsberg & Giorgio Ottaviani**, *"New lower bounds for the border rank of matrix
  multiplication"*, *Theory of Computing* 11:285–298 (2015),
  `doi:10.4086/toc.2015.v011a011`, building on
- **J. M. Landsberg & Giorgio Ottaviani**, *"Equations for secant varieties of Veronese and
  other varieties"*, *Annali di Matematica Pura ed Applicata* 192(4):569–606 (2013),
  `doi:10.1007/s10231-011-0238-6`.

## Relation to External Formalizations

- Credits `https://github.com/thomasahle/matrix-multiplication` (`d3fece88`:
  `AlgebraicComplexity/Tensor/KoszulFlattening.lean` and
  `MatrixMultiplication/KoszulBorderRank.lean`, which proves `rank ⟨2, 2, 2⟩ ≥ 6` while
  explicitly leaving general-`n` `borderRank ⟨n, n, n⟩ ≥ 2n² - n` unproved), alongside
  `https://github.com/cslib-community/cslib-frontier` and
  `https://github.com/google-deepmind/formal-papers`. This module delivers the unconditional
  general-`n` `2n² - n` (and rectangular `2nw - w`) border-rank lower bound over **every**
  field `K` via unimodular Hankel compression and acyclic triangular invertibility.

## Proof Architecture

1. **Direct-Sum Block Decomposition (`Section 1`):**
   - For any `m`-tuple of `n × n` matrices `A : Fin m → Matrix (Fin n) (Fin n) K`, projecting
     mode 1 of `matMulTensor K n n w` via `projOfMatTuple A` splits the Koszul flattening
     `(compressMode1 (projOfMatTuple A) (matMulTensor K n n w))^{\wedge p}` into `w` identical
     block-diagonal copies of the smaller `(n · C(m, p + 1)) × (n · C(m, p))` matrix
     `matTupleKoszulBlock p A`, proving exact rank multiplication
     `rank(compressed M_{⟨n,n,w⟩}^{\wedge p}) = w * rank(matTupleKoszulBlock p A)`.
2. **Acyclic-Support Triangular Invertibility & Unimodular Hankel Compression (`Section 2`):**
   - Proves `rank_eq_card_of_noDirectedCycle`: any square matrix `M : Matrix V V K` on a finite
     type `V` with nonzero diagonal entries and cycle-free off-diagonal support graph is
     injective on `mulVec`, hence has full rank `Fintype.card V` over **every** field `K`.
   - Introduces the unimodular `(2n - 1)`-tuple of `n × n` Hankel anti-diagonal matrices
     `hankelMatTuple R n` (`(A_r)_{i, j} = [i + j = r]`), together with its entry-zeroed
     variant `hankelZeroedMatTuple R n forb` (reused in
     `PNP.BorderSubstitutionAndSymmetryNormalForm` for Borel-fixed Young diagrams).
   - Constructs the explicit bijection
     `hankelBeta hn : (Fin n × ExtIdx (2 * n - 1) (n - 1)) → (Fin n × ExtIdx (2 * n - 1) ((n - 1) + 1))`
     mapping `(j, S) ↦ (c_j - j, insert c_j S)` where `c_0 < ⋯ < c_{n-1}` enumerates `Sᶜ`.
   - Proves by strong induction on `|A|` (`hankelStep_noCycle`) that the off-diagonal support
     graph of `matTupleKoszulBlock (n - 1) (hankelMatTuple K n)` reindexed by `hankelBeta hn`
     is **strictly acyclic** for every `n ≥ 1`, while every surviving diagonal entry is `±1 ≠ 0`
     over every field `K`.
   - Deduces both the full rank `n * Nat.choose (2 * n - 1) (n - 1)` for `hankelMatTuple K n`
     and the general entry-zeroed rank lower bound `rank_hankelZeroed_koszulBlock_ge_goodCard`.
3. **Landsberg–Ottaviani `2nw - w` and `2n² - n` Border-Rank Theorems (`Section 3`):**
   - `landsberg_ottaviani_rect_border_rank_lb`: for every field `K`, `1 ≤ n`, and `1 ≤ w`,
     `2 * n * w - w ≤ curveBorderRank (matMulTensor K n n w)`,
     `2 * n * w - w ≤ zariskiBorderRank (matMulTensor K n n w)`, and
     `2 * n * w - w ≤ bilinearRank (matMulTensor K n n w)`.
   - `landsberg_ottaviani_matmul_border_rank_lb`: for every field `K` and `1 ≤ n`,
     `2 * n ^ 2 - n ≤ curveBorderRank (matMulTensor K n n n)`,
     `2 * n ^ 2 - n ≤ zariskiBorderRank (matMulTensor K n n n)`, and
     `2 * n ^ 2 - n ≤ bilinearRank (matMulTensor K n n n)`.
4. **Characteristic-Zero vs. Finite-Field `𝔽₂` Projection Guard (`Section 4`):**
   - Verifies that on `M₂` (`m = 3, p = 1`), the integer projection
     `falsifierM2Proj := ![![1, 0, 0, 1], ![0, 1, 0, 1], ![0, 0, 1, 1]]` satisfies
     `M * adj = 2 • 1` (hence full block rank `6` and exact Koszul rank `12`, proving
     `borderRank ≥ 6` over `ℚ` and every field of `char ≠ 2`), whereas over `𝔽₂ = ZMod 2` it
     drops strictly to exact Koszul rank `10` (explicit nonzero kernel vector
     `![1, 1, 0, 1, 1, 0]` and invertible `5 × 5` submatrix), contrasting with the unimodular
     Hankel projection which maintains exact rank `12` over both `ℚ` and `ZMod 2`.
-/

namespace PNP.LandsbergOttavianiMatMulBorderLB

open scoped BigOperators
open Matrix
open PNP.HK71BilinearTensorRankCore
open PNP.KoszulFlatteningTensorCore

/-! ## Section 1: Matrix-Tuple Compression & Direct-Sum Block Decomposition -/

/-- Convert an `m`-tuple of `n × n` matrices `A : Fin m → Matrix (Fin n) (Fin n) R` into a
mode-1 projection matrix `Matrix (Fin m) (Fin (n * n)) R` acting on flattened `n × n` matrices
via `finProdFinEquiv`. -/
def projOfMatTuple {R : Type*} {m n : Nat} (A : Fin m → Matrix (Fin n) (Fin n) R) :
    Matrix (Fin m) (Fin (n * n)) R :=
  fun r idx => A r (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2

/-- Single-column Koszul flattening block
`Φ_{A, p} : K^n ⊗ Λ^p(K^m) → K^n ⊗ Λ^{p+1}(K^m)` associated to an `m`-tuple of `n × n` matrices
`A : Fin m → Matrix (Fin n) (Fin n) R`. -/
def matTupleKoszulBlock {R : Type*} [CommRing R] {m n : Nat} (p : Nat)
    (A : Fin m → Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n × ExtIdx m (p + 1)) (Fin n × ExtIdx m p) R :=
  fun row col => ∑ r : Fin m, A r row.1 col.1 * wedgeCoeff R r col.2 row.2

/-- Exact entry formula for `compressMode1 (projOfMatTuple A) (matMulTensor R n n w)`: it acts
identically and independently on each of the `w` columns. -/
theorem compressMode1_projOfMatTuple_matMul {R : Type*} [CommSemiring R] {m n w : Nat}
    (A : Fin m → Matrix (Fin n) (Fin n) R) (r : Fin m)
    (idxB : Fin (n * w)) (idxC : Fin (n * w)) :
    compressMode1 (projOfMatTuple A) (matMulTensor R n n w) r idxB idxC =
      if (finProdFinEquiv.symm idxB).2 = (finProdFinEquiv.symm idxC).2 then
        A r (finProdFinEquiv.symm idxC).1 (finProdFinEquiv.symm idxB).1
      else 0 := by
  simp only [compressMode1, projOfMatTuple, matMulTensor]
  let pB := finProdFinEquiv.symm idxB
  let pC := finProdFinEquiv.symm idxC
  change (∑ idxA : Fin (n * n),
      A r (finProdFinEquiv.symm idxA).1 (finProdFinEquiv.symm idxA).2 *
        (if (finProdFinEquiv.symm idxA).1 = pC.1 ∧
            (finProdFinEquiv.symm idxA).2 = pB.1 ∧ pB.2 = pC.2 then (1 : R) else 0)) =
      if pB.2 = pC.2 then A r pC.1 pB.1 else 0
  let target : Fin (n * n) := finProdFinEquiv (pC.1, pB.1)
  rw [Finset.sum_eq_single target]
  · simp only [target, Equiv.symm_apply_apply, true_and]
    split_ifs <;> simp
  · intro idxA _ hne
    split_ifs with hc
    · exfalso
      apply hne
      apply finProdFinEquiv.symm.injective
      rw [Equiv.symm_apply_apply]
      exact Prod.ext hc.1 hc.2.1
    · simp
  · intro habs; exact absurd (Finset.mem_univ target) habs

/-- Block-diagonal matrix repeating `w` identical copies of `B : Matrix I J R`. -/
def blockDiagConst {R : Type*} [Zero R] {I J : Type*} (w : Nat) (B : Matrix I J R) :
    Matrix (Fin w × I) (Fin w × J) R :=
  fun row col => if row.1 = col.1 then B row.2 col.2 else 0

/-- The rank of `w` identical block-diagonal copies of `B : Matrix I J K` over any field `K` is
exact: `(blockDiagConst w B).rank = w * B.rank`. -/
theorem rank_blockDiagConst {K I J : Type*} [Field K] [Fintype I] [Fintype J]
    (w : Nat) (B : Matrix I J K) :
    (blockDiagConst w B).rank = w * B.rank := by
  classical
  let eOut : (Fin w × I → K) ≃ₗ[K] (Fin w → (I → K)) :=
    { toFun := fun f a i => f (a, i)
      invFun := fun g p => g p.1 p.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let targetSub : Submodule K (Fin w → (I → K)) :=
    Submodule.pi Set.univ (fun _ : Fin w => LinearMap.range B.mulVecLin)
  have hmap : Submodule.map (eOut : (Fin w × I → K) →ₗ[K] (Fin w → (I → K)))
      (LinearMap.range (blockDiagConst w B).mulVecLin) = targetSub := by
    ext g
    simp only [Submodule.mem_map, LinearMap.mem_range, targetSub, Submodule.mem_pi,
      Set.mem_univ, forall_true_left]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩ a
      refine ⟨fun j => x (a, j), ?_⟩
      ext i
      simp only [eOut, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVecLin_apply, Matrix.mulVec,
        dotProduct, blockDiagConst]
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single a]
      · simp
      · intro a' _ hne
        apply Finset.sum_eq_zero
        intro j _
        simp [hne.symm]
      · intro habs; exact absurd (Finset.mem_univ a) habs
    · intro hg
      choose xs hxs using hg
      refine ⟨(blockDiagConst w B).mulVecLin (fun p => xs p.1 p.2), ⟨_, rfl⟩, ?_⟩
      ext a i
      simp only [eOut, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVecLin_apply, Matrix.mulVec,
        dotProduct, blockDiagConst]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
      · simp only [↓reduceIte]
        exact congrFun (hxs a) i
      · intro a' _ hne
        apply Finset.sum_eq_zero
        intro j _
        simp [hne.symm]
      · intro habs; exact absurd (Finset.mem_univ a) habs
  have hfin1 : (blockDiagConst w B).rank = Module.finrank K targetSub := by
    rw [Matrix.rank, ← hmap]
    exact (LinearEquiv.finrank_map_eq eOut _).symm
  rw [hfin1]
  let ePi : targetSub ≃ₗ[K] (Fin w → LinearMap.range B.mulVecLin) :=
    { toFun := fun g a => ⟨g.1 a, g.2 a (Set.mem_univ a)⟩
      invFun := fun h => ⟨fun a => (h a).1, fun a _ => (h a).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [LinearEquiv.finrank_eq ePi, Module.finrank_pi_fintype]
  simp [Matrix.rank]

/-- **Exact Direct-Sum Rank Theorem for Compressed Matrix Multiplication:** For every field `K`,
every `n, w, m, p : Nat`, and every `m`-tuple of `n × n` matrices `A`,
`(koszulFlattening p (compressMode1 (projOfMatTuple A) (matMulTensor K n n w))).rank =
  w * (matTupleKoszulBlock p A).rank`. -/
theorem rank_koszulFlattening_compress_matMul_eq {K : Type*} [Field K] {m n w : Nat} (p : Nat)
    (A : Fin m → Matrix (Fin n) (Fin n) K) :
    (koszulFlattening p (compressMode1 (projOfMatTuple A) (matMulTensor K n n w))).rank =
      w * (matTupleKoszulBlock p A).rank := by
  let eRow : (Fin w × (Fin n × ExtIdx m (p + 1))) ≃ (Fin (n * w) × ExtIdx m (p + 1)) :=
    { toFun := fun q => (finProdFinEquiv (q.2.1, q.1), q.2.2)
      invFun := fun q =>
        ((finProdFinEquiv.symm q.1).2, ((finProdFinEquiv.symm q.1).1, q.2))
      left_inv := fun ⟨a, ⟨i, T⟩⟩ => by simp
      right_inv := fun ⟨idx, T⟩ => by
        exact Prod.ext (finProdFinEquiv.apply_symm_apply idx) rfl }
  let eCol : (Fin w × (Fin n × ExtIdx m p)) ≃ (Fin (n * w) × ExtIdx m p) :=
    { toFun := fun q => (finProdFinEquiv (q.2.1, q.1), q.2.2)
      invFun := fun q =>
        ((finProdFinEquiv.symm q.1).2, ((finProdFinEquiv.symm q.1).1, q.2))
      left_inv := fun ⟨a, ⟨j, S⟩⟩ => by simp
      right_inv := fun ⟨idx, S⟩ => by
        exact Prod.ext (finProdFinEquiv.apply_symm_apply idx) rfl }
  have hsub :
      (koszulFlattening p (compressMode1 (projOfMatTuple A) (matMulTensor K n n w))).submatrix
        eRow eCol =
      blockDiagConst w (matTupleKoszulBlock p A) := by
    ext ⟨aC, ⟨iC, T⟩⟩ ⟨aB, ⟨iB, S⟩⟩
    simp only [Matrix.submatrix_apply, koszulFlattening, eRow, eCol, Equiv.coe_fn_mk,
      blockDiagConst, matTupleKoszulBlock]
    simp_rw [compressMode1_projOfMatTuple_matMul A]
    simp only [Equiv.symm_apply_apply]
    by_cases hEq : aC = aB
    · subst hEq; simp
    · have hne : aB ≠ aC := Ne.symm hEq
      simp [hEq, hne]
  have hrank_eq :
      (koszulFlattening p (compressMode1 (projOfMatTuple A) (matMulTensor K n n w))).rank =
      ((koszulFlattening p (compressMode1 (projOfMatTuple A) (matMulTensor K n n w))).submatrix
        eRow eCol).rank := by
    apply le_antisymm
    · have hback := Matrix.rank_submatrix_le
        ((koszulFlattening p (compressMode1 (projOfMatTuple A) (matMulTensor K n n w))).submatrix
          eRow eCol) eRow.symm eCol.symm
      have hid :
          ((koszulFlattening p (compressMode1 (projOfMatTuple A) (matMulTensor K n n w))).submatrix
            eRow eCol).submatrix eRow.symm eCol.symm =
          koszulFlattening p (compressMode1 (projOfMatTuple A) (matMulTensor K n n w)) := by
        ext r c; simp
      rwa [hid] at hback
    · exact Matrix.rank_submatrix_le _ eRow eCol
  rw [hrank_eq, hsub, rank_blockDiagConst]

/-! ## Section 2: Acyclic-Support Invertibility & the Unimodular Hankel Compression -/

/-- A directed graph `E : V → V → Prop` has no directed cycles of positive length. -/
def NoDirectedCycle {V : Type*} (E : V → V → Prop) : Prop :=
  ∀ (L : Nat) (p : Fin (L + 1) → V),
    (∀ k : Fin L, E (p k.castSucc) (p k.succ)) →
    E (p (Fin.last L)) (p 0) → False

/-- On any finite type `V`, a directed relation `E` with no directed cycle has a well-founded
reverse relation `fun v u => E u v` (every outgoing path has length `< Fintype.card V`). -/
theorem wellFounded_rev_of_noDirectedCycle {V : Type*} [Fintype V] {E : V → V → Prop}
    (hacyc : NoDirectedCycle E) : WellFounded (fun v u => E u v) := by
  -- Every directed path in `E` has length strictly less than `Fintype.card V`.
  have hbound : ∀ (u : V) (L : Nat) (p : Fin (L + 1) → V),
      p 0 = u → (∀ k : Fin L, E (p k.castSucc) (p k.succ)) → L < Fintype.card V := by
    intro u L p _ hsteps
    by_contra hge
    have hnotinj : ¬ Function.Injective p := by
      intro hinj
      have hle := Fintype.card_le_of_injective p hinj
      rw [Fintype.card_fin] at hle
      omega
    unfold Function.Injective at hnotinj
    push Not at hnotinj
    obtain ⟨i, j, heq, hne⟩ := hnotinj
    wlog hij : i < j generalizing i j
    · exact this j i heq.symm hne.symm (lt_of_le_of_ne (not_lt.mp hij) hne.symm)
    have hi_lt_j : i.1 < j.1 := hij
    have hj_lt : j.1 < L + 1 := j.2
    let M : Nat := j.1 - i.1 - 1
    refine hacyc M (fun k => p ⟨i.1 + k.1, by have := k.2; omega⟩) ?_ ?_
    · intro k
      have hk := hsteps ⟨i.1 + k.1, by have := k.2; omega⟩
      exact hk
    · have hlast := hsteps ⟨i.1 + M, by omega⟩
      have hEq1 : (⟨i.1 + M, by omega⟩ : Fin L).succ = j := Fin.ext (by
        dsimp only [Fin.succ]; omega)
      have hEq2 : (⟨i.1 + 0, by have := i.2; omega⟩ : Fin (L + 1)) = i := Fin.ext (by simp)
      rw [hEq1, ← heq] at hlast
      simpa [Fin.last, hEq2] using hlast
  -- Induct on an upper bound `m` on outgoing path lengths from `u`.
  have hacc : ∀ m : Nat, ∀ u : V,
      (∀ (L : Nat) (p : Fin (L + 1) → V),
        p 0 = u → (∀ k : Fin L, E (p k.castSucc) (p k.succ)) → L < m) →
      Acc (fun v u => E u v) u := by
    intro m
    induction m with
    | zero =>
        intro u hu
        exfalso
        have hlt := hu 0 (fun _ => u) rfl (fun k => Fin.elim0 k)
        omega
    | succ m ih =>
        intro u hu
        refine Acc.intro u fun v huv => ih v ?_
        intro L p hp0 hsteps
        let p' : Fin ((L + 1) + 1) → V := Fin.cons u p
        have hsteps' : ∀ k : Fin (L + 1), E (p' k.castSucc) (p' k.succ) := by
          intro k
          cases k using Fin.cases with
          | zero =>
              simpa [p', hp0] using huv
          | succ k' =>
              exact hsteps k'
        have hlt := hu (L + 1) p' rfl hsteps'
        omega
  exact ⟨fun u => hacc (Fintype.card V) u (hbound u)⟩

/-- **Acyclic-Support Triangular Invertibility:** Any square matrix `M : Matrix V V K` on a
finite type `V` over any field `K` whose diagonal entries are all nonzero and whose off-diagonal
support graph `u ≠ v ∧ M u v ≠ 0` has no directed cycle is injective on `mulVec`, hence has full
rank `Fintype.card V`. -/
theorem rank_eq_card_of_noDirectedCycle {K V : Type*} [Field K] [Fintype V] [DecidableEq V]
    (M : Matrix V V K) (hdiag : ∀ u : V, M u u ≠ 0)
    (hacyc : NoDirectedCycle (fun u v => u ≠ v ∧ M u v ≠ 0)) :
    M.rank = Fintype.card V := by
  have hwf := wellFounded_rev_of_noDirectedCycle hacyc
  have hinj : Function.Injective M.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    funext u
    refine hwf.induction u (C := fun u => x u = 0) ?_
    intro u ih
    have hrow : ∑ v : V, M u v * x v = 0 := congrFun hx u
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)] at hrow
    have hrest : ∑ v ∈ Finset.univ.erase u, M u v * x v = 0 := by
      refine Finset.sum_eq_zero fun v hv => ?_
      by_cases hM : M u v = 0
      · rw [hM, zero_mul]
      · have hne : u ≠ v := (Finset.ne_of_mem_erase hv).symm
        rw [ih v ⟨hne, hM⟩, mul_zero]
    rw [hrest, add_zero] at hrow
    exact (mul_eq_zero.mp hrow).resolve_left (hdiag u)
  rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj, Module.finrank_pi]

/-! ### Universal Acyclicity of the Hankel Transition Graph -/

/-- The `j`-th smallest element (0-indexed) of a `k`-element `Finset ℤ`. -/
noncomputable def kthInt {k : Nat} (A : {S : Finset Int // S.card = k}) (j : Fin k) : Int :=
  A.1.orderEmbOfFin A.2 j

/-- Abstract Hankel transition step on pairs `(j : Fin k, A : {S : Finset ℤ // S.card = k})`:
removes `c_j = kthInt A j` from `A` and inserts `r = c_j - j + j' ∉ A` (with `j' ≠ j`). -/
def HankelStep (k : Nat) (u v : Fin k × {S : Finset Int // S.card = k}) : Prop :=
  v.1 ≠ u.1 ∧
    let r : Int := kthInt u.2 u.1 - (u.1.1 : Int) + (v.1.1 : Int)
    r ∉ u.2.1 ∧ v.2.1 = insert r (u.2.1.erase (kthInt u.2 u.1))

/-- Order-index gap inequality: for `a ≤ b` in `Fin k`, `kthInt A a + (b - a) ≤ kthInt A b`. -/
private theorem kthInt_add_le_kthInt {k : Nat} (A : {S : Finset Int // S.card = k})
    {a b : Fin k} (hab : a ≤ b) :
    kthInt A a + ((b.1 : Int) - (a.1 : Int)) ≤ kthInt A b := by
  have hmono : StrictMono (A.1.orderEmbOfFin A.2) := (A.1.orderEmbOfFin A.2).strictMono
  have hind : ∀ d : Nat, ∀ a' b' : Fin k, a'.1 + d = b'.1 →
      kthInt A a' + (d : Int) ≤ kthInt A b' := by
    intro d
    induction d with
    | zero =>
        intro a' b' h
        have hEq : a' = b' := Fin.ext (by omega)
        subst hEq; simp
    | succ d ih =>
        intro a' b' h
        have hb' : b'.1 < k := b'.2
        let m : Fin k := ⟨a'.1 + d, by omega⟩
        have hm1 : kthInt A a' + (d : Int) ≤ kthInt A m := ih a' m rfl
        have hm2 : kthInt A m < kthInt A b' :=
          hmono (show m < b' by exact Fin.mk_lt_mk.mpr (by omega))
        omega
  have h := hind (b.1 - a.1) a b (by have : a.1 ≤ b.1 := hab; omega)
  have hsub : ((b.1 - a.1 : Nat) : Int) = (b.1 : Int) - (a.1 : Int) := by
    have : a.1 ≤ b.1 := hab
    omega
  rwa [hsub] at h

/-- Minimum element `kthInt A 0` is `≤` every element of `A`. -/
private theorem kthInt_zero_le_mem {k : Nat} (hk : 0 < k) (A : {S : Finset Int // S.card = k})
    {x : Int} (hx : x ∈ A.1) : kthInt A ⟨0, hk⟩ ≤ x := by
  obtain ⟨idx, rfl⟩ := (Finset.range_orderEmbOfFin A.1 A.2).symm.subset hx
  exact (A.1.orderEmbOfFin A.2).monotone (Fin.le_def.mpr (Nat.zero_le _))

/-- Every element of `A` is `≤` the maximum element `kthInt A ⟨k - 1, _⟩`. -/
private theorem mem_le_kthInt_last {k : Nat} (hk : 0 < k) (A : {S : Finset Int // S.card = k})
    {x : Int} (hx : x ∈ A.1) : x ≤ kthInt A ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ := by
  obtain ⟨idx, rfl⟩ := (Finset.range_orderEmbOfFin A.1 A.2).symm.subset hx
  have hidx : idx.1 < k := idx.2
  exact (A.1.orderEmbOfFin A.2).monotone (Fin.le_def.mpr (by dsimp only; omega))

/-- For any `k ≥ 1`, a `HankelStep` never decreases `kthInt · 0`, and strictly increases it
whenever `u.1 = 0`. -/
private theorem hankelStep_min_le {k : Nat} (hk : 0 < k)
    {u v : Fin k × {S : Finset Int // S.card = k}} (h : HankelStep k u v) :
    kthInt u.2 ⟨0, hk⟩ ≤ kthInt v.2 ⟨0, hk⟩ ∧
      (u.1.1 = 0 → kthInt u.2 ⟨0, hk⟩ < kthInt v.2 ⟨0, hk⟩) := by
  rcases h with ⟨hne, hr_notMem, hset⟩
  set r : Int := kthInt u.2 u.1 - (u.1.1 : Int) + (v.1.1 : Int)
  have hr_ge : kthInt u.2 ⟨0, hk⟩ ≤ r := by
    have hgap := kthInt_add_le_kthInt u.2 (show (⟨0, hk⟩ : Fin k) ≤ u.1 from
      Fin.le_def.mpr (Nat.zero_le _))
    have hv0 : (0 : Int) ≤ (v.1.1 : Int) := Nat.cast_nonneg _
    have h0 : ((⟨0, hk⟩ : Fin k).1 : Int) = 0 := rfl
    rw [h0] at hgap
    omega
  have hv0_mem : kthInt v.2 ⟨0, hk⟩ ∈ v.2.1 := Finset.orderEmbOfFin_mem _ _ _
  rw [hset] at hv0_mem
  constructor
  · rcases Finset.mem_insert.mp hv0_mem with hEq | herase
    · rw [hEq]; exact hr_ge
    · exact kthInt_zero_le_mem hk u.2 (Finset.mem_of_mem_erase herase)
  · intro hu0
    have huEq : u.1 = ⟨0, hk⟩ := Fin.ext hu0
    have hv_pos : 0 < v.1.1 := by
      have hne' : v.1.1 ≠ 0 := fun h0 => hne (Fin.ext (by omega))
      omega
    have hr_gt : kthInt u.2 ⟨0, hk⟩ < r := by
      have hr_eq : r = kthInt u.2 ⟨0, hk⟩ - 0 + (v.1.1 : Int) := by
        dsimp only [r]; rw [huEq]; rfl
      omega
    rcases Finset.mem_insert.mp hv0_mem with hEq | herase
    · rw [hEq]; exact hr_gt
    · have hne0 : kthInt v.2 ⟨0, hk⟩ ≠ kthInt u.2 ⟨0, hk⟩ := by
        have h1 : kthInt v.2 ⟨0, hk⟩ ≠ kthInt u.2 u.1 := Finset.ne_of_mem_erase herase
        rwa [huEq] at h1
      exact lt_of_le_of_ne (kthInt_zero_le_mem hk u.2 (Finset.mem_of_mem_erase herase))
        (Ne.symm hne0)

/-- For any `k ≥ 1`, a `HankelStep` never increases `kthInt · (k - 1)`, and strictly decreases it
whenever `u.1 = k - 1`. -/
private theorem hankelStep_max_le {k : Nat} (hk : 0 < k)
    {u v : Fin k × {S : Finset Int // S.card = k}} (h : HankelStep k u v) :
    kthInt v.2 ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ ≤
      kthInt u.2 ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ ∧
      (u.1.1 = k - 1 → kthInt v.2 ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ <
        kthInt u.2 ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩) := by
  rcases h with ⟨hne, hr_notMem, hset⟩
  set lastIdx : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
  set r : Int := kthInt u.2 u.1 - (u.1.1 : Int) + (v.1.1 : Int)
  have hu_lt : u.1.1 < k := u.1.2
  have hv_lt_k : v.1.1 < k := v.1.2
  have hr_le : r ≤ kthInt u.2 lastIdx := by
    have hgap := kthInt_add_le_kthInt u.2 (show u.1 ≤ lastIdx from
      Fin.le_def.mpr (by dsimp only [lastIdx]; omega))
    have hL : (lastIdx.1 : Int) = ((k - 1 : Nat) : Int) := rfl
    rw [hL] at hgap
    omega
  have hvL_mem : kthInt v.2 lastIdx ∈ v.2.1 := Finset.orderEmbOfFin_mem _ _ _
  rw [hset] at hvL_mem
  constructor
  · rcases Finset.mem_insert.mp hvL_mem with hEq | herase
    · rw [hEq]; exact hr_le
    · exact mem_le_kthInt_last hk u.2 (Finset.mem_of_mem_erase herase)
  · intro huL
    have huEq : u.1 = lastIdx := Fin.ext huL
    have hv_lt : v.1.1 < k - 1 := by
      have hne' : v.1.1 ≠ k - 1 := fun h0 => hne (Fin.ext (by omega))
      omega
    have hr_lt : r < kthInt u.2 lastIdx := by
      have hr_eq : r = kthInt u.2 lastIdx - ((k - 1 : Nat) : Int) + (v.1.1 : Int) := by
        dsimp only [r]; rw [huEq]
      omega
    rcases Finset.mem_insert.mp hvL_mem with hEq | herase
    · rw [hEq]; exact hr_lt
    · have hneL : kthInt v.2 lastIdx ≠ kthInt u.2 lastIdx := by
        have h1 : kthInt v.2 lastIdx ≠ kthInt u.2 u.1 := Finset.ne_of_mem_erase herase
        rwa [huEq] at h1
      exact lt_of_le_of_ne (mem_le_kthInt_last hk u.2 (Finset.mem_of_mem_erase herase)) hneL

/-- Removing the unique minimum and maximum elements from a `k + 2`-element set `A` shifts
`orderEmbOfFin` indices down by `1`. -/
private theorem kthInt_erase_min_max {k : Nat} (A : {S : Finset Int // S.card = k + 2})
    (hB : ((A.1.erase (kthInt A ⟨0, by omega⟩)).erase (kthInt A ⟨k + 1, by omega⟩)).card = k)
    (j : Fin k) :
    kthInt ⟨(A.1.erase (kthInt A ⟨0, by omega⟩)).erase (kthInt A ⟨k + 1, by omega⟩), hB⟩ j =
      kthInt A ⟨j.1 + 1, by have := j.2; omega⟩ := by
  let aMin := kthInt A ⟨0, by omega⟩
  let aMax := kthInt A ⟨k + 1, by omega⟩
  let B : Finset Int := (A.1.erase aMin).erase aMax
  let emb : Fin k ↪o Int :=
    OrderEmbedding.ofStrictMono (fun idx : Fin k => kthInt A ⟨idx.1 + 1, by have := idx.2; omega⟩)
      (by
        intro a b hab
        have hlt : a.1 + 1 < b.1 + 1 := Nat.add_lt_add_right hab 1
        exact (A.1.orderEmbOfFin A.2).strictMono (Fin.mk_lt_mk.mpr hlt))
  have hmem : ∀ idx : Fin k, emb idx ∈ B := by
    intro idx
    have hidx : idx.1 < k := idx.2
    simp only [B, Finset.mem_erase, emb]
    refine ⟨?_, ?_, Finset.orderEmbOfFin_mem A.1 A.2 _⟩
    · exact ne_of_lt ((A.1.orderEmbOfFin A.2).strictMono
        (Fin.mk_lt_mk.mpr (show idx.1 + 1 < k + 1 by omega)))
    · exact ne_of_gt ((A.1.orderEmbOfFin A.2).strictMono
        (Fin.mk_lt_mk.mpr (show 0 < idx.1 + 1 by omega)))
  have hEq : (emb : Fin k → Int) = (B.orderEmbOfFin hB : Fin k → Int) :=
    Finset.orderEmbOfFin_unique hB hmem emb.strictMono
  exact (congrFun hEq j).symm

/-- **Universal Acyclicity of the Hankel Transition Graph (`hankelStep_noCycle`):** For every
`k : Nat`, the Hankel transition graph `HankelStep k` has **no directed cycle** of positive
length. Proved by strong induction on `k` (peeling off the constant minimum and maximum
elements of `A` on any hypothetical cycle to obtain a cycle of size `k - 2`). -/
theorem hankelStep_noCycle : ∀ k : Nat, NoDirectedCycle (HankelStep k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      match k with
      | 0 =>
          intro L p _ _
          exact Fin.elim0 (p 0).1
      | 1 =>
          intro L p _ hlast
          have h0 : (p 0).1 = 0 := Subsingleton.elim _ _
          have hL : (p (Fin.last L)).1 = 0 := Subsingleton.elim _ _
          exact hlast.1 (h0.trans hL.symm)
      | k' + 2 =>
          intro L p hsteps hclose
          have hkpos : 0 < k' + 2 := by omega
          let cyc : Nat → Fin (L + 1) := fun m => ⟨m % (L + 1), Nat.mod_lt _ (Nat.succ_pos L)⟩
          have hcyc_step : ∀ m : Nat, HankelStep (k' + 2) (p (cyc m)) (p (cyc (m + 1))) := by
            intro m
            by_cases hrem : m % (L + 1) < L
            · have h1 : cyc m = (⟨m % (L + 1), hrem⟩ : Fin L).castSucc := rfl
              have h2 : cyc (m + 1) = (⟨m % (L + 1), hrem⟩ : Fin L).succ := by
                apply Fin.ext
                dsimp only [cyc, Fin.succ]
                rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < L + 1 by omega),
                  Nat.mod_eq_of_lt (show m % (L + 1) + 1 < L + 1 by omega)]
              rw [h1, h2]
              exact hsteps ⟨m % (L + 1), hrem⟩
            · have heqL : m % (L + 1) = L := by
                have hlt : m % (L + 1) < L + 1 := Nat.mod_lt m (Nat.succ_pos L)
                omega
              have h1 : cyc m = Fin.last L := Fin.ext heqL
              have h2 : cyc (m + 1) = 0 := by
                apply Fin.ext
                dsimp only [cyc]
                rw [Nat.add_mod, heqL]
                by_cases hL0 : L = 0
                · subst hL0; decide
                · rw [Nat.mod_eq_of_lt (show 1 < L + 1 by omega), Nat.mod_self]; rfl
              rw [h1, h2]
              exact hclose
          have hcyc_wrap : ∀ a b : Nat, a ≤ b →
              kthInt (p (cyc a)).2 ⟨0, hkpos⟩ ≤ kthInt (p (cyc b)).2 ⟨0, hkpos⟩ ∧
              kthInt (p (cyc b)).2 ⟨k' + 1, by omega⟩ ≤ kthInt (p (cyc a)).2 ⟨k' + 1, by omega⟩ := by
            intro a b hab
            obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
            clear hab
            induction d with
            | zero => simp
            | succ d ihd =>
                have hsMin := (hankelStep_min_le hkpos (hcyc_step (a + d))).1
                have hsMax := (hankelStep_max_le hkpos (hcyc_step (a + d))).1
                have hMin' : kthInt (p (cyc (a + d))).2 ⟨0, hkpos⟩ ≤
                    kthInt (p (cyc (a + (d + 1)))).2 ⟨0, hkpos⟩ := by
                  simpa [Nat.add_assoc] using hsMin
                have hMax' : kthInt (p (cyc (a + (d + 1)))).2 ⟨k' + 1, by omega⟩ ≤
                    kthInt (p (cyc (a + d))).2 ⟨k' + 1, by omega⟩ := by
                  simpa [Nat.add_assoc] using hsMax
                exact ⟨ihd.1.trans hMin', hMax'.trans ihd.2⟩
          have hmin_const : ∀ idx : Fin (L + 1),
              kthInt (p idx).2 ⟨0, hkpos⟩ = kthInt (p 0).2 ⟨0, hkpos⟩ := by
            intro idx
            have h1 := (hcyc_wrap 0 idx.1 (Nat.zero_le _)).1
            have h2 := (hcyc_wrap idx.1 (L + 1) (Nat.le_of_lt idx.2)).1
            have hidx_eq : cyc idx.1 = idx := Fin.ext (Nat.mod_eq_of_lt idx.2)
            have h0_eq : cyc 0 = 0 := Fin.ext (Nat.zero_mod _)
            have hL1_eq : cyc (L + 1) = 0 := Fin.ext (Nat.mod_self _)
            rw [hidx_eq, h0_eq] at h1
            rw [hidx_eq, hL1_eq] at h2
            exact le_antisymm h2 h1
          have hmax_const : ∀ idx : Fin (L + 1),
              kthInt (p idx).2 ⟨k' + 1, by omega⟩ = kthInt (p 0).2 ⟨k' + 1, by omega⟩ := by
            intro idx
            have h1 := (hcyc_wrap 0 idx.1 (Nat.zero_le _)).2
            have h2 := (hcyc_wrap idx.1 (L + 1) (Nat.le_of_lt idx.2)).2
            have hidx_eq : cyc idx.1 = idx := Fin.ext (Nat.mod_eq_of_lt idx.2)
            have h0_eq : cyc 0 = 0 := Fin.ext (Nat.zero_mod _)
            have hL1_eq : cyc (L + 1) = 0 := Fin.ext (Nat.mod_self _)
            rw [hidx_eq, h0_eq] at h1
            rw [hidx_eq, hL1_eq] at h2
            exact le_antisymm h1 h2
          have hj_bounds : ∀ idx : Fin (L + 1), 1 ≤ (p idx).1.1 ∧ (p idx).1.1 ≤ k' := by
            intro idx
            have hstep_idx : HankelStep (k' + 2) (p idx) (p (cyc (idx.1 + 1))) := by
              have hEq : cyc idx.1 = idx := Fin.ext (Nat.mod_eq_of_lt idx.2)
              simpa [hEq] using hcyc_step idx.1
            have hne0 : (p idx).1.1 ≠ 0 := by
              intro h0
              have hlt := (hankelStep_min_le hkpos hstep_idx).2 h0
              rw [hmin_const idx, hmin_const (cyc (idx.1 + 1))] at hlt
              exact lt_irrefl _ hlt
            have hneL : (p idx).1.1 ≠ k' + 1 := by
              intro hL
              have hlt : kthInt (p (cyc (idx.1 + 1))).2 ⟨k' + 1, by omega⟩ <
                  kthInt (p idx).2 ⟨k' + 1, by omega⟩ :=
                (hankelStep_max_le hkpos hstep_idx).2 hL
              rw [hmax_const idx, hmax_const (cyc (idx.1 + 1))] at hlt
              exact lt_irrefl _ hlt
            have hlt_all := (p idx).1.2
            omega
          set aMin : Int := kthInt (p 0).2 ⟨0, hkpos⟩
          set aMax : Int := kthInt (p 0).2 ⟨k' + 1, by omega⟩
          have haMin_lt_aMax : aMin < aMax :=
            ((p 0).2.1.orderEmbOfFin (p 0).2.2).strictMono (Fin.mk_lt_mk.mpr (by omega))
          let reduce : Fin (L + 1) → Fin k' × {S : Finset Int // S.card = k'} := fun idx =>
            let hjb := hj_bounds idx
            let B : Finset Int := ((p idx).2.1.erase aMin).erase aMax
            have hB : B.card = k' := by
              have hmin_mem : aMin ∈ (p idx).2.1 := by
                rw [← hmin_const idx]; exact Finset.orderEmbOfFin_mem _ _ _
              have hmax_mem : aMax ∈ (p idx).2.1 := by
                rw [← hmax_const idx]; exact Finset.orderEmbOfFin_mem _ _ _
              have hmax_in : aMax ∈ (p idx).2.1.erase aMin :=
                Finset.mem_erase.mpr ⟨ne_of_gt haMin_lt_aMax, hmax_mem⟩
              rw [Finset.card_erase_of_mem hmax_in, Finset.card_erase_of_mem hmin_mem, (p idx).2.2]
              omega
            (⟨(p idx).1.1 - 1, by omega⟩, ⟨B, hB⟩)
          have hred_kth : ∀ idx : Fin (L + 1),
              kthInt (reduce idx).2 (reduce idx).1 = kthInt (p idx).2 (p idx).1 := by
            intro idx
            have hjb := hj_bounds idx
            have hB_eq : (reduce idx).2.1 =
                ((p idx).2.1.erase (kthInt (p idx).2 ⟨0, hkpos⟩)).erase
                  (kthInt (p idx).2 ⟨k' + 1, by omega⟩) := by
              dsimp only [reduce]
              rw [hmin_const idx, hmax_const idx]
            have hBcard :
                (((p idx).2.1.erase (kthInt (p idx).2 ⟨0, hkpos⟩)).erase
                  (kthInt (p idx).2 ⟨k' + 1, by omega⟩)).card = k' := by
              rw [← hB_eq]; exact (reduce idx).2.2
            have hsub_eq : (reduce idx).2 = ⟨_, hBcard⟩ := Subtype.ext hB_eq
            rw [hsub_eq, kthInt_erase_min_max (p idx).2 hBcard (reduce idx).1]
            congr 1
            apply Fin.ext
            dsimp only [reduce]
            omega
          have hred_step : ∀ uIdx vIdx : Fin (L + 1),
              HankelStep (k' + 2) (p uIdx) (p vIdx) →
              HankelStep k' (reduce uIdx) (reduce vIdx) := by
            intro uIdx vIdx hs
            rcases hs with ⟨hne, hr_notMem, hset⟩
            have hju := hj_bounds uIdx
            have hjv := hj_bounds vIdx
            have hne' : (reduce vIdx).1 ≠ (reduce uIdx).1 := by
              intro hEq
              apply hne
              apply Fin.ext
              have hval := congrArg Fin.val hEq
              dsimp only [reduce] at hval
              omega
            have hr_eq :
                kthInt (reduce uIdx).2 (reduce uIdx).1 - ((reduce uIdx).1.1 : Int) +
                  ((reduce vIdx).1.1 : Int) =
                kthInt (p uIdx).2 (p uIdx).1 - ((p uIdx).1.1 : Int) + ((p vIdx).1.1 : Int) := by
              rw [hred_kth uIdx]
              dsimp only [reduce]
              omega
            refine ⟨hne', ?_, ?_⟩
            · rw [hr_eq]
              intro hmem
              exact hr_notMem (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hmem))
            · rw [hr_eq, hred_kth uIdx]
              set r : Int :=
                kthInt (p uIdx).2 (p uIdx).1 - ((p uIdx).1.1 : Int) + ((p vIdx).1.1 : Int)
              have hr_ne_min : r ≠ aMin := by
                intro hEq; apply hr_notMem; rw [hEq, ← hmin_const uIdx]
                exact Finset.orderEmbOfFin_mem _ _ _
              have hr_ne_max : r ≠ aMax := by
                intro hEq; apply hr_notMem; rw [hEq, ← hmax_const uIdx]
                exact Finset.orderEmbOfFin_mem _ _ _
              have hcj_ne_min : kthInt (p uIdx).2 (p uIdx).1 ≠ aMin := by
                rw [← hmin_const uIdx]
                exact ne_of_gt (((p uIdx).2.1.orderEmbOfFin (p uIdx).2.2).strictMono
                  (Fin.mk_lt_mk.mpr (show 0 < (p uIdx).1.1 by omega)))
              have hcj_ne_max : kthInt (p uIdx).2 (p uIdx).1 ≠ aMax := by
                rw [← hmax_const uIdx]
                exact ne_of_lt (((p uIdx).2.1.orderEmbOfFin (p uIdx).2.2).strictMono
                  (Fin.mk_lt_mk.mpr (show (p uIdx).1.1 < k' + 1 by omega)))
              dsimp only [reduce]
              rw [hset]
              ext x
              simp only [Finset.mem_erase, Finset.mem_insert]
              constructor
              · rintro ⟨hxMax, hxMin, hx | ⟨hxC, hxU⟩⟩
                · exact Or.inl hx
                · exact Or.inr ⟨hxC, hxMax, hxMin, hxU⟩
              · rintro (rfl | ⟨hxC, hxMax, hxMin, hxU⟩)
                · exact ⟨hr_ne_max, hr_ne_min, Or.inl rfl⟩
                · exact ⟨hxMax, hxMin, Or.inr ⟨hxC, hxU⟩⟩
          exact ih k' (by omega) L reduce
            (fun m => hred_step m.castSucc m.succ (hsteps m))
            (hred_step (Fin.last L) 0 hclose)

/-! ### Explicit Unimodular Hankel Matrix Tuple, Zeroed Variant, & Bijection `hankelBeta` -/

/-- The unimodular `(2n - 1)`-tuple of `n × n` Hankel anti-diagonal matrices:
`(hankelMatTuple R n r)_{i, j} = 1` iff `i + j = r`, and `0` otherwise. -/
def hankelMatTuple (R : Type*) [Zero R] [One R] (n : Nat) :
    Fin (2 * n - 1) → Matrix (Fin n) (Fin n) R :=
  fun r i j => if i.1 + j.1 = r.1 then 1 else 0

/-- Entry-zeroed variant of `hankelMatTuple`: zeros out all entries `(i, j) ∈ forb` while
retaining `1` on all remaining anti-diagonal positions `i + j = r`. -/
def hankelZeroedMatTuple (R : Type*) [Zero R] [One R] (n : Nat)
    (forb : Finset (Fin n × Fin n)) :
    Fin (2 * n - 1) → Matrix (Fin n) (Fin n) R :=
  fun r i j => if (i, j) ∈ forb then 0 else if i.1 + j.1 = r.1 then 1 else 0

/-- Setting `forb = ∅` recovers `hankelMatTuple R n`. -/
theorem hankelZeroedMatTuple_empty (R : Type*) [Zero R] [One R] (n : Nat) :
    hankelZeroedMatTuple R n ∅ = hankelMatTuple R n := by
  funext r i j
  simp [hankelZeroedMatTuple, hankelMatTuple]

/-- Complement of `S : ExtIdx (2 * n - 1) (n - 1)` inside `Fin (2 * n - 1)`, which has exact
cardinality `n` whenever `1 ≤ n`. -/
def extCompl {n : Nat} (hn : 1 ≤ n) (S : ExtIdx (2 * n - 1) (n - 1)) :
    {C : Finset (Fin (2 * n - 1)) // C.card = n} :=
  ⟨S.1ᶜ, by
    rw [Finset.card_compl, Fintype.card_fin, S.2]
    omega⟩

/-- The `j`-th smallest element `c_j ∈ Sᶜ ⊆ Fin (2 * n - 1)`. -/
noncomputable def complElem {n : Nat} (hn : 1 ≤ n) (S : ExtIdx (2 * n - 1) (n - 1))
    (j : Fin n) : Fin (2 * n - 1) :=
  (extCompl hn S).1.orderEmbOfFin (extCompl hn S).2 j

/-- `complElem hn S j` never belongs to `S`. -/
theorem complElem_notMem {n : Nat} (hn : 1 ≤ n) (S : ExtIdx (2 * n - 1) (n - 1)) (j : Fin n) :
    complElem hn S j ∉ S.1 := by
  have hm : complElem hn S j ∈ S.1ᶜ :=
    Finset.orderEmbOfFin_mem (extCompl hn S).1 (extCompl hn S).2 j
  exact Finset.mem_compl.mp hm

/-- Bounds `j ≤ (complElem hn S j).1 ≤ n - 1 + j`, so `i = c_j - j ∈ Fin n`. -/
theorem complElem_bounds {n : Nat} (hn : 1 ≤ n) (S : ExtIdx (2 * n - 1) (n - 1)) (j : Fin n) :
    j.1 ≤ (complElem hn S j).1 ∧ (complElem hn S j).1 ≤ n - 1 + j.1 := by
  have hmono : StrictMono ((extCompl hn S).1.orderEmbOfFin (extCompl hn S).2) :=
    ((extCompl hn S).1.orderEmbOfFin (extCompl hn S).2).strictMono
  have hstep : ∀ a b : Fin n, a ≤ b →
      (complElem hn S a).1 + (b.1 - a.1) ≤ (complElem hn S b).1 := by
    intro a b hab
    have hind : ∀ d : Nat, ∀ a' b' : Fin n, a'.1 + d = b'.1 →
        (complElem hn S a').1 + d ≤ (complElem hn S b').1 := by
      intro d
      induction d with
      | zero =>
          intro a' b' h; have hEq : a' = b' := Fin.ext (by omega); subst hEq; simp
      | succ d ih =>
          intro a' b' h
          have hb' : b'.1 < n := b'.2
          let m : Fin n := ⟨a'.1 + d, by omega⟩
          have hm1 := ih a' m rfl
          have hm2 : (complElem hn S m).1 < (complElem hn S b').1 :=
            hmono (Fin.mk_lt_mk.mpr (by omega))
          omega
    exact hind (b.1 - a.1) a b (by have : a.1 ≤ b.1 := hab; omega)
  have hj_lt : j.1 < n := j.2
  constructor
  · have h0 := hstep ⟨0, by omega⟩ j (Fin.le_def.mpr (Nat.zero_le _))
    dsimp only at h0
    omega
  · have hL := hstep j ⟨n - 1, by omega⟩ (Fin.le_def.mpr (by dsimp only; omega))
    have hlt := (complElem hn S ⟨n - 1, by omega⟩).2
    dsimp only at hL
    omega

/-- Explicit row index `i = c_j - j ∈ Fin n` paired with column `(j, S)` under `hankelBeta`. -/
noncomputable def hankelRowIdx {n : Nat} (hn : 1 ≤ n)
    (u : Fin n × ExtIdx (2 * n - 1) (n - 1)) : Fin n :=
  ⟨(complElem hn u.2 u.1).1 - u.1.1, by
    have hb := complElem_bounds hn u.2 u.1
    omega⟩

/-- Explicit row-set `T = insert c_j S ∈ ExtIdx (2 * n - 1) ((n - 1) + 1)` paired with `(j, S)`. -/
noncomputable def hankelRowSet {n : Nat} (hn : 1 ≤ n)
    (u : Fin n × ExtIdx (2 * n - 1) (n - 1)) : ExtIdx (2 * n - 1) ((n - 1) + 1) :=
  ⟨insert (complElem hn u.2 u.1) u.2.1, by
    rw [Finset.card_insert_of_notMem (complElem_notMem hn u.2 u.1), u.2.2]⟩

/-- Explicit map `hankelBeta hn` pairing column `(j, S)` with row `(c_j - j, insert c_j S)`. -/
noncomputable def hankelBeta {n : Nat} (hn : 1 ≤ n)
    (u : Fin n × ExtIdx (2 * n - 1) (n - 1)) : Fin n × ExtIdx (2 * n - 1) ((n - 1) + 1) :=
  (hankelRowIdx hn u, hankelRowSet hn u)

/-- Exact identity `(hankelRowIdx hn u).1 + u.1.1 = (complElem hn u.2 u.1).1`. -/
theorem hankelRowIdx_add_col {n : Nat} (hn : 1 ≤ n)
    (u : Fin n × ExtIdx (2 * n - 1) (n - 1)) :
    (hankelRowIdx hn u).1 + u.1.1 = (complElem hn u.2 u.1).1 := by
  have hb := complElem_bounds hn u.2 u.1
  dsimp only [hankelRowIdx]
  omega

/-- The surviving column index type for `hankelZeroedMatTuple R n forb`: all `(j, S)` whose
paired diagonal cell `(hankelRowIdx hn (j, S), j)` is not in `forb`. -/
abbrev HankelGoodCol {n : Nat} (hn : 1 ≤ n) (forb : Finset (Fin n × Fin n)) : Type :=
  {u : Fin n × ExtIdx (2 * n - 1) (n - 1) // (hankelRowIdx hn u, u.1) ∉ forb}

/-- Converting `extCompl hn S` into a `Finset ℤ` of cardinality `n` via `Fin.val ↦ Nat.cast`. -/
def complToIntSet {n : Nat} (hn : 1 ≤ n) (S : ExtIdx (2 * n - 1) (n - 1)) :
    {A : Finset Int // A.card = n} :=
  ⟨(extCompl hn S).1.image (fun x : Fin (2 * n - 1) => (x.1 : Int)), by
    rw [Finset.card_image_of_injective _ (fun a b h => Fin.ext (by exact_mod_cast h)),
      (extCompl hn S).2]⟩

/-- Compatibility of `kthInt` with `complElem`:
`kthInt (complToIntSet hn S) j = (complElem hn S j).1`. -/
private theorem kthInt_complToIntSet {n : Nat} (hn : 1 ≤ n)
    (S : ExtIdx (2 * n - 1) (n - 1)) (j : Fin n) :
    kthInt (complToIntSet hn S) j = ((complElem hn S j).1 : Int) := by
  let emb : Fin n ↪o Int :=
    OrderEmbedding.ofStrictMono (fun idx : Fin n => ((complElem hn S idx).1 : Int)) (by
      intro a b hab
      have hlt : (complElem hn S a).1 < (complElem hn S b).1 :=
        ((extCompl hn S).1.orderEmbOfFin (extCompl hn S).2).strictMono hab
      exact Int.ofNat_lt.mpr hlt)
  have hmem : ∀ idx : Fin n, emb idx ∈ (complToIntSet hn S).1 := by
    intro idx
    simp only [complToIntSet, Finset.mem_image, emb]
    exact ⟨complElem hn S idx, Finset.orderEmbOfFin_mem _ _ _, rfl⟩
  have hEq : (emb : Fin n → Int) =
      ((complToIntSet hn S).1.orderEmbOfFin (complToIntSet hn S).2 : Fin n → Int) :=
    Finset.orderEmbOfFin_unique (complToIntSet hn S).2 hmem emb.strictMono
  exact (congrFun hEq j).symm

/-- Diagonal entry identity: on every surviving column `u : HankelGoodCol hn forb`, the diagonal
entry of the `hankelBeta`-reindexed `hankelZeroedMatTuple` Koszul block is `±1 ≠ 0`. -/
private theorem hankelZeroed_diag_ne_zero {K : Type*} [Field K] {n : Nat} (hn : 1 ≤ n)
    (forb : Finset (Fin n × Fin n)) (u : HankelGoodCol hn forb) :
    matTupleKoszulBlock (n - 1) (hankelZeroedMatTuple K n forb)
      (hankelBeta hn u.1) u.1 ≠ 0 := by
  let c : Fin (2 * n - 1) := complElem hn u.1.2 u.1.1
  have hnotMem : c ∉ u.1.2.1 := complElem_notMem hn u.1.2 u.1.1
  have hval :
      matTupleKoszulBlock (n - 1) (hankelZeroedMatTuple K n forb)
        (hankelBeta hn u.1) u.1 = wedgeSign K c u.1.2 := by
    simp only [matTupleKoszulBlock, hankelBeta]
    rw [Finset.sum_eq_single c]
    · simp only [hankelZeroedMatTuple, u.2, ↓reduceIte, hankelRowIdx_add_col hn u.1, c, one_mul,
        wedgeCoeff, hankelRowSet]
      have hnm : complElem hn u.1.2 u.1.1 ∉ u.1.2.1 := hnotMem
      simp [hnm]
    · intro r _ hne
      simp only [hankelZeroedMatTuple, u.2, ↓reduceIte, hankelRowIdx_add_col hn u.1]
      have hne' : c.1 ≠ r.1 := fun h => hne (Fin.ext h.symm)
      simp [hne', c]
    · intro habs; exact absurd (Finset.mem_univ c) habs
  rw [hval]
  exact wedgeSign_ne_zero K c u.1.2

/-- Off-diagonal support lemma: if `(u, v)` is a nonzero off-diagonal entry of the
`hankelBeta`-reindexed `hankelZeroedMatTuple` Koszul block, then
`HankelStep n (u.1, complToIntSet hn u.2) (v.1, complToIntSet hn v.2)`. -/
private theorem hankelZeroed_offdiag_step {K : Type*} [Field K] {n : Nat} (hn : 1 ≤ n)
    (forb : Finset (Fin n × Fin n))
    {u v : Fin n × ExtIdx (2 * n - 1) (n - 1)} (hne : u ≠ v)
    (hnz : matTupleKoszulBlock (n - 1) (hankelZeroedMatTuple K n forb)
      (hankelBeta hn u) v ≠ 0) :
    HankelStep n (u.1, complToIntSet hn u.2) (v.1, complToIntSet hn v.2) := by
  simp only [matTupleKoszulBlock, hankelBeta] at hnz
  obtain ⟨r, _, hrnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
  have h1 : hankelZeroedMatTuple K n forb r (hankelRowIdx hn u) v.1 ≠ 0 :=
    left_ne_zero_of_mul hrnz
  have h2 : wedgeCoeff K r v.2 (hankelRowSet hn u) ≠ 0 := right_ne_zero_of_mul hrnz
  have hr_sum : (hankelRowIdx hn u).1 + v.1.1 = r.1 := by
    unfold hankelZeroedMatTuple at h1
    by_contra hne_r
    simp [hne_r] at h1
  have hwc : r ∉ v.2.1 ∧ insert r v.2.1 = (hankelRowSet hn u).1 := by
    unfold wedgeCoeff at h2
    by_contra hnc
    simp [hnc] at h2
  obtain ⟨hr_notMem_v, hr_ins⟩ := hwc
  set c : Fin (2 * n - 1) := complElem hn u.2 u.1
  have hc_notMem_u : c ∉ u.2.1 := complElem_notMem hn u.2 u.1
  have hv1_ne : v.1 ≠ u.1 := by
    intro hEq
    apply hne
    have hr_eq_c : r = c := Fin.ext (by
      have h := hankelRowIdx_add_col hn u
      have hv_u : v.1.1 = u.1.1 := congrArg Fin.val hEq
      omega)
    have hS_eq : u.2 = v.2 := by
      apply Subtype.ext
      have her := congrArg (fun X => X.erase c) hr_ins
      rw [hr_eq_c] at her hr_notMem_v
      dsimp only [hankelRowSet] at her
      rw [Finset.erase_insert hr_notMem_v, Finset.erase_insert hc_notMem_u] at her
      exact her.symm
    exact Prod.ext hEq.symm hS_eq
  have hr_ne_c : r ≠ c := by
    intro hEq
    apply hv1_ne
    apply Fin.ext
    have h := hankelRowIdx_add_col hn u
    have hrc : r.1 = c.1 := congrArg Fin.val hEq
    omega
  have hr_in_u : r ∈ u.2.1 := by
    have hmem : r ∈ (hankelRowSet hn u).1 := by
      rw [← hr_ins]; exact Finset.mem_insert_self r v.2.1
    dsimp only [hankelRowSet] at hmem
    exact (Finset.mem_insert.mp hmem).resolve_left hr_ne_c
  have hr_int :
      kthInt (complToIntSet hn u.2) u.1 - (u.1.1 : Int) + (v.1.1 : Int) = (r.1 : Int) := by
    rw [kthInt_complToIntSet hn u.2 u.1]
    have h1' := hankelRowIdx_add_col hn u
    have h3 : u.1.1 ≤ c.1 := (complElem_bounds hn u.2 u.1).1
    omega
  refine ⟨hv1_ne, ?_, ?_⟩
  · rw [hr_int]
    intro hmem
    simp only [complToIntSet, extCompl, Finset.mem_image, Finset.mem_compl] at hmem
    obtain ⟨x, hx, hxeq⟩ := hmem
    have hxr : x = r := Fin.ext (by exact_mod_cast hxeq)
    subst hxr
    exact hx hr_in_u
  · rw [hr_int, kthInt_complToIntSet hn u.2 u.1]
    have hcompl_eq : (extCompl hn v.2).1 = insert r ((extCompl hn u.2).1.erase c) := by
      ext x
      simp only [extCompl, Finset.mem_compl, Finset.mem_insert, Finset.mem_erase]
      have hx_iff : x ∈ insert r v.2.1 ↔ x ∈ insert c u.2.1 := by
        rw [hr_ins]; rfl
      simp only [Finset.mem_insert] at hx_iff
      by_cases hxr : x = r
      · subst hxr; simp [hr_notMem_v]
      · by_cases hxc : x = c
        · subst hxc
          have hc_in_v : c ∈ v.2.1 := (hx_iff.mpr (Or.inl rfl)).resolve_left hxr
          simp [hc_in_v, hxr]
        · have hx_uv : x ∈ v.2.1 ↔ x ∈ u.2.1 := by
            constructor
            · intro h; exact (hx_iff.mp (Or.inr h)).resolve_left hxc
            · intro h; exact (hx_iff.mpr (Or.inr h)).resolve_left hxr
          simp [hxr, hxc, hx_uv]
    change (extCompl hn v.2).1.image (fun x : Fin (2 * n - 1) => (x.1 : Int)) =
      insert (r.1 : Int)
        (((extCompl hn u.2).1.image (fun x : Fin (2 * n - 1) => (x.1 : Int))).erase (c.1 : Int))
    rw [hcompl_eq, Finset.image_insert,
      Finset.image_erase (fun a b h => Fin.ext (by exact_mod_cast h))]

/-- **General Zeroed-Hankel Koszul Block Rank Lower Bound (Characteristic-Free):** For every
field `K`, every `1 ≤ n`, and every forbidden cell set `forb : Finset (Fin n × Fin n)`,
`Fintype.card (HankelGoodCol hn forb) ≤
  (matTupleKoszulBlock (n - 1) (hankelZeroedMatTuple K n forb)).rank`. -/
theorem rank_hankelZeroed_koszulBlock_ge_goodCard {K : Type*} [Field K] {n : Nat} (hn : 1 ≤ n)
    (forb : Finset (Fin n × Fin n)) :
    Fintype.card (HankelGoodCol hn forb) ≤
      (matTupleKoszulBlock (n - 1) (hankelZeroedMatTuple K n forb)).rank := by
  classical
  let M : Matrix (HankelGoodCol hn forb) (HankelGoodCol hn forb) K :=
    (matTupleKoszulBlock (n - 1) (hankelZeroedMatTuple K n forb)).submatrix
      (fun u : HankelGoodCol hn forb => hankelBeta hn u.1)
      (fun v : HankelGoodCol hn forb => v.1)
  have hsub : M.rank ≤ (matTupleKoszulBlock (n - 1) (hankelZeroedMatTuple K n forb)).rank :=
    Matrix.rank_submatrix_le _ _ _
  have hdiag : ∀ u : HankelGoodCol hn forb, M u u ≠ 0 :=
    fun u => hankelZeroed_diag_ne_zero hn forb u
  have hacyc : NoDirectedCycle (fun u v : HankelGoodCol hn forb => u ≠ v ∧ M u v ≠ 0) := by
    intro L p hsteps hclose
    let q : Fin (L + 1) → Fin n × {A : Finset Int // A.card = n} :=
      fun idx => ((p idx).1.1, complToIntSet hn (p idx).1.2)
    refine hankelStep_noCycle n L q ?_ ?_
    · intro k
      have hk := hsteps k
      exact hankelZeroed_offdiag_step hn forb (fun h => hk.1 (Subtype.ext h)) hk.2
    · exact hankelZeroed_offdiag_step hn forb (fun h => hclose.1 (Subtype.ext h)) hclose.2
  have hfull := rank_eq_card_of_noDirectedCycle M hdiag hacyc
  rw [hfull] at hsub
  exact hsub

/-- **Exact Full Rank of the Unimodular Hankel Koszul Block (Every Field `K`!):** For every
field `K` (arbitrary characteristic) and every `1 ≤ n`,
`(matTupleKoszulBlock (n - 1) (hankelMatTuple K n)).rank = n * Nat.choose (2 * n - 1) (n - 1)`. -/
theorem rank_hankel_koszulBlock_eq {K : Type*} [Field K] {n : Nat} (hn : 1 ≤ n) :
    (matTupleKoszulBlock (n - 1) (hankelMatTuple K n)).rank =
      n * Nat.choose (2 * n - 1) (n - 1) := by
  classical
  apply le_antisymm
  · have hle : (matTupleKoszulBlock (n - 1) (hankelMatTuple K n)).rank ≤
        Fintype.card (Fin n × ExtIdx (2 * n - 1) (n - 1)) := by
      rw [Matrix.rank]
      exact (LinearMap.finrank_range_le _).trans (by simp)
    rwa [Fintype.card_prod, Fintype.card_fin, card_extIdx] at hle
  · have hge := rank_hankelZeroed_koszulBlock_ge_goodCard (K := K) hn ∅
    rw [hankelZeroedMatTuple_empty] at hge
    have hcard : Fintype.card (HankelGoodCol hn ∅) = n * Nat.choose (2 * n - 1) (n - 1) := by
      let e : HankelGoodCol hn ∅ ≃ Fin n × ExtIdx (2 * n - 1) (n - 1) :=
        { toFun := Subtype.val
          invFun := fun u => ⟨u, Finset.notMem_empty _⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, card_extIdx]
    rwa [hcard] at hge

/-! ## Section 3: Landsberg–Ottaviani (2015) `2nw - w` and `2n² - n` Border-Rank Lower Bounds -/

/-- Exact binomial identity `n * C(2n - 1, n - 1) = (2n - 1) * C(2n - 2, n - 1)` for `1 ≤ n`. -/
theorem mul_choose_two_mul_sub_one {n : Nat} (hn : 1 ≤ n) :
    n * Nat.choose (2 * n - 1) (n - 1) = (2 * n - 1) * Nat.choose (2 * n - 2) (n - 1) := by
  have hm : 1 ≤ 2 * n - 1 := by omega
  have hp : n - 1 ≤ (2 * n - 1) - 1 := by omega
  have h := sub_mul_choose_eq hm hp
  have h1 : 2 * n - 1 - (n - 1) = n := by omega
  have h2 : 2 * n - 1 - 1 = 2 * n - 2 := by omega
  rw [h1, h2] at h
  exact h

/-- **Landsberg–Ottaviani (2015) Rectangular Matrix-Multiplication Border-Rank Lower Bound:**
Over **every** field `K` (characteristic-free) and for all `1 ≤ n`, `1 ≤ w`,
`2 * n * w - w` lower-bounds the curve border rank, Zariski border rank, and exact bilinear
tensor rank of `matMulTensor K n n w`. -/
theorem landsberg_ottaviani_rect_border_rank_lb (K : Type*) [Field K] {n w : Nat}
    (hn : 1 ≤ n) (hw : 1 ≤ w) :
    2 * n * w - w ≤ curveBorderRank (matMulTensor K n n w) ∧
    2 * n * w - w ≤ zariskiBorderRank (matMulTensor K n n w) ∧
    2 * n * w - w ≤ bilinearRank (matMulTensor K n n w) := by
  have hm : 1 ≤ 2 * n - 1 := by omega
  have hc_pos : 0 < Nat.choose (2 * n - 2) (n - 1) := Nat.choose_pos (by omega)
  have hrank :
      (koszulFlattening (n - 1)
        (compressMode1 (projOfMatTuple (hankelMatTuple K n)) (matMulTensor K n n w))).rank =
      (2 * n * w - w) * Nat.choose (2 * n - 2) (n - 1) := by
    rw [rank_koszulFlattening_compress_matMul_eq, rank_hankel_koszulBlock_eq hn]
    have hmul := mul_choose_two_mul_sub_one hn
    have h2 : w * (2 * n - 1) = 2 * n * w - w := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
      ring_nf
    calc
      w * (n * Nat.choose (2 * n - 1) (n - 1))
          = w * ((2 * n - 1) * Nat.choose (2 * n - 2) (n - 1)) := by rw [hmul]
      _ = (w * (2 * n - 1)) * Nat.choose (2 * n - 2) (n - 1) := by ring
      _ = (2 * n * w - w) * Nat.choose (2 * n - 2) (n - 1) := by rw [h2]
  have hsub2 : 2 * n - 1 - 1 = 2 * n - 2 := by omega
  have hcurve : 2 * n * w - w ≤ curveBorderRank (matMulTensor K n n w) := by
    have hlb := koszulFlattening_curveBorderRank_lb hm (n - 1)
      (projOfMatTuple (hankelMatTuple K n)) (matMulTensor K n n w)
    rw [hrank, hsub2] at hlb
    exact Nat.le_of_mul_le_mul_right hlb hc_pos
  have hzar : 2 * n * w - w ≤ zariskiBorderRank (matMulTensor K n n w) := by
    have hlb := koszulFlattening_zariskiBorderRank_lb hm (n - 1)
      (projOfMatTuple (hankelMatTuple K n)) (matMulTensor K n n w)
    rw [hrank, hsub2] at hlb
    exact Nat.le_of_mul_le_mul_right hlb hc_pos
  have hexact : 2 * n * w - w ≤ bilinearRank (matMulTensor K n n w) :=
    hcurve.trans (curveBorderRank_le_bilinearRank _)
  have _ := hw
  exact ⟨hcurve, hzar, hexact⟩

/-- **Landsberg–Ottaviani (2015) Square Matrix-Multiplication Border-Rank Lower Bound
(`borderRank(M_n) ≥ 2n² - n`):** Over **every** field `K` and for every `1 ≤ n`,
`2 * n ^ 2 - n` lower-bounds `curveBorderRank`, `zariskiBorderRank`, and `bilinearRank` of
`matMulTensor K n n n`. -/
theorem landsberg_ottaviani_matmul_border_rank_lb (K : Type*) [Field K] {n : Nat} (hn : 1 ≤ n) :
    2 * n ^ 2 - n ≤ curveBorderRank (matMulTensor K n n n) ∧
    2 * n ^ 2 - n ≤ zariskiBorderRank (matMulTensor K n n n) ∧
    2 * n ^ 2 - n ≤ bilinearRank (matMulTensor K n n n) := by
  have h := landsberg_ottaviani_rect_border_rank_lb K hn hn
  have hsq : 2 * n * n - n = 2 * n ^ 2 - n := by ring_nf
  rwa [hsq] at h

/-! ## Section 4: `CharZero` vs. `𝔽₂` Projection Guard (`M₂`, `m = 3, p = 1`) -/

/-- The `3`-tuple of `2 × 2` integer matrices corresponding to the integer projection
`[[1, 0, 0, 1], [0, 1, 0, 1], [0, 0, 1, 1]]` on `M₂`:
`A₀ = I₂`, `A₁ = [[0, 1], [0, 1]]`, `A₂ = [[0, 0], [1, 1]]`. -/
def falsifierM2Tuple (R : Type*) [CommRing R] : Fin 3 → Matrix (Fin 2) (Fin 2) R
  | ⟨0, _⟩ => ![![1, 0], ![0, 1]]
  | ⟨1, _⟩ => ![![0, 1], ![0, 1]]
  | ⟨2, _⟩ => ![![0, 0], ![1, 1]]

/-- Explicit `3 × 4` projection matrix `[[1, 0, 0, 1], [0, 1, 0, 1], [0, 0, 1, 1]]` induced by
`falsifierM2Tuple R`. -/
def falsifierM2Proj (R : Type*) [CommRing R] : Matrix (Fin 3) (Fin 4) R :=
  projOfMatTuple (falsifierM2Tuple R)

/-- Confirm `falsifierM2Proj ℤ` equals the exact integer matrix
`![![1, 0, 0, 1], ![0, 1, 0, 1], ![0, 0, 1, 1]]`. -/
theorem falsifierM2Proj_eq_explicit :
    falsifierM2Proj ℤ = ![![1, 0, 0, 1], ![0, 1, 0, 1], ![0, 0, 1, 1]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Explicit `6 × 6` integer matrix for `matTupleKoszulBlock 1 (falsifierM2Tuple R)` under the
canonical ordering of `Fin 2 × ExtIdx 3 2` and `Fin 2 × ExtIdx 3 1`. -/
def falsifierM2BlockExplicit (R : Type*) [CommRing R] : Matrix (Fin 6) (Fin 6) R :=
  ![![ 0,  1,  0, -1,  0,  0],
    ![ 0,  0,  1,  0,  0,  0],
    ![ 0,  0,  0,  0,  0,  1],
    ![ 0,  0,  0, -1,  1,  0],
    ![-1,  0,  0, -1,  0,  1],
    ![ 0, -1,  0,  0, -1,  1]]

/-- Explicit `6 × 6` scaled inverse `B` satisfying `falsifierM2BlockExplicit R * B = (2 : R) • 1`
over every commutative ring `R`. -/
def falsifierM2BlockScaledInv (R : Type*) [CommRing R] : Matrix (Fin 6) (Fin 6) R :=
  ![![ 1,  0,  1,  1, -2,  1],
    ![ 1,  0,  1, -1,  0, -1],
    ![ 0,  2,  0,  0,  0,  0],
    ![-1,  0,  1, -1,  0, -1],
    ![-1,  0,  1,  1,  0, -1],
    ![ 0,  0,  2,  0,  0,  0]]

/-- Explicit `5 × 5` inverse over `ZMod 2` of the lower-right `5 × 5` submatrix of
`falsifierM2BlockExplicit (ZMod 2)`. -/
def falsifierM2Sub5InvGF2 : Matrix (Fin 5) (Fin 5) (ZMod 2) :=
  ![![0, 0, 1, 1, 1],
    ![1, 0, 0, 0, 0],
    ![0, 1, 0, 1, 0],
    ![0, 1, 1, 1, 0],
    ![0, 1, 0, 0, 0]]

/-- Helper equivalence `Fin 3 ≃ ExtIdx 3 1` enumerating `{0}, {1}, {2}`. -/
private def ext31Equiv : Fin 3 ≃ ExtIdx 3 1 where
  toFun
    | ⟨0, _⟩ => ⟨{0}, by decide⟩
    | ⟨1, _⟩ => ⟨{1}, by decide⟩
    | ⟨2, _⟩ => ⟨{2}, by decide⟩
  invFun := fun S =>
    if (0 : Fin 3) ∈ S.1 then 0 else if (1 : Fin 3) ∈ S.1 then 1 else 2
  left_inv := fun i => by fin_cases i <;> decide
  right_inv := fun S => by
    rcases S with ⟨s, hs⟩
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hs
    apply Subtype.ext
    fin_cases x <;> simp

/-- Helper equivalence `Fin 3 ≃ ExtIdx 3 2` enumerating `{0, 1}, {0, 2}, {1, 2}`. -/
private def ext32Equiv : Fin 3 ≃ ExtIdx 3 2 where
  toFun
    | ⟨0, _⟩ => ⟨{0, 1}, by decide⟩
    | ⟨1, _⟩ => ⟨{0, 2}, by decide⟩
    | ⟨2, _⟩ => ⟨{1, 2}, by decide⟩
  invFun := fun T =>
    if (2 : Fin 3) ∉ T.1 then 0 else if (1 : Fin 3) ∉ T.1 then 1 else 2
  left_inv := fun i => by fin_cases i <;> decide
  right_inv := fun T => by
    rcases T with ⟨t, ht⟩
    have hc : tᶜ.card = 1 := by rw [Finset.card_compl, Fintype.card_fin, ht]
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc
    have ht_eq : t = ({x} : Finset (Fin 3))ᶜ := by rw [← hx, compl_compl]
    subst ht_eq
    apply Subtype.ext
    fin_cases x <;> simp [Finset.ext_iff] <;> decide

/-- Explicit enumeration `Fin 6 ≃ Fin 2 × ExtIdx 3 1`. -/
private def fin6ToCol31 : Fin 6 ≃ Fin 2 × ExtIdx 3 1 where
  toFun
    | ⟨0, _⟩ => (0, ext31Equiv 0)
    | ⟨1, _⟩ => (0, ext31Equiv 1)
    | ⟨2, _⟩ => (0, ext31Equiv 2)
    | ⟨3, _⟩ => (1, ext31Equiv 0)
    | ⟨4, _⟩ => (1, ext31Equiv 1)
    | ⟨5, _⟩ => (1, ext31Equiv 2)
  invFun := fun p => ⟨p.1.1 * 3 + (ext31Equiv.symm p.2).1, by
    have h1 := p.1.2; have h2 := (ext31Equiv.symm p.2).2; omega⟩
  left_inv := fun i => by fin_cases i <;> decide
  right_inv := fun ⟨a, S⟩ => by
    obtain ⟨j, rfl⟩ := ext31Equiv.surjective S
    fin_cases a <;> fin_cases j <;> rfl

/-- Explicit enumeration `Fin 6 ≃ Fin 2 × ExtIdx 3 2`. -/
private def fin6ToRow32 : Fin 6 ≃ Fin 2 × ExtIdx 3 2 where
  toFun
    | ⟨0, _⟩ => (0, ext32Equiv 0)
    | ⟨1, _⟩ => (0, ext32Equiv 1)
    | ⟨2, _⟩ => (0, ext32Equiv 2)
    | ⟨3, _⟩ => (1, ext32Equiv 0)
    | ⟨4, _⟩ => (1, ext32Equiv 1)
    | ⟨5, _⟩ => (1, ext32Equiv 2)
  invFun := fun p => ⟨p.1.1 * 3 + (ext32Equiv.symm p.2).1, by
    have h1 := p.1.2; have h2 := (ext32Equiv.symm p.2).2; omega⟩
  left_inv := fun i => by fin_cases i <;> decide
  right_inv := fun ⟨a, T⟩ => by
    obtain ⟨j, rfl⟩ := ext32Equiv.surjective T
    fin_cases a <;> fin_cases j <;> rfl

/-- Integer identity identifying `matTupleKoszulBlock 1 (falsifierM2Tuple ℤ)` with
`falsifierM2BlockExplicit ℤ` (verified by `decide`). -/
private theorem falsifierM2_block_submatrix_eq_int :
    (matTupleKoszulBlock 1 (falsifierM2Tuple ℤ)).submatrix fin6ToRow32 fin6ToCol31 =
      falsifierM2BlockExplicit ℤ := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Exact identification of the `6 × 6` block `matTupleKoszulBlock 1 (falsifierM2Tuple R)` with
`falsifierM2BlockExplicit R` over every commutative ring `R`. -/
theorem falsifierM2_block_submatrix_eq (R : Type*) [CommRing R] :
    (matTupleKoszulBlock 1 (falsifierM2Tuple R)).submatrix fin6ToRow32 fin6ToCol31 =
      falsifierM2BlockExplicit R := by
  have hcast_tuple : ∀ r i j, falsifierM2Tuple R r i j = (falsifierM2Tuple ℤ r i j : R) := by
    intro r i j
    fin_cases r <;> fin_cases i <;> fin_cases j <;> simp [falsifierM2Tuple]
  have hcast_wc : ∀ (r : Fin 3) (S : ExtIdx 3 1) (T : ExtIdx 3 2),
      wedgeCoeff R r S T = (wedgeCoeff ℤ r S T : R) := by
    intro r S T; simp only [wedgeCoeff, wedgeSign]; split_ifs <;> simp
  have hcast_exp : ∀ i j, falsifierM2BlockExplicit R i j = (falsifierM2BlockExplicit ℤ i j : R) := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [falsifierM2BlockExplicit]
  ext i j
  have hZ := congrFun (congrFun falsifierM2_block_submatrix_eq_int i) j
  rw [hcast_exp i j, ← hZ]
  simp only [Matrix.submatrix_apply, matTupleKoszulBlock, Int.cast_sum, Int.cast_mul,
    hcast_tuple, hcast_wc]

/-- Integer scaled-inverse identity `falsifierM2BlockExplicit ℤ * falsifierM2BlockScaledInv ℤ =
(2 : ℤ) • 1` (verified by `decide`). -/
private theorem falsifierM2_block_mul_scaledInv_int :
    falsifierM2BlockExplicit ℤ * falsifierM2BlockScaledInv ℤ =
      (2 : ℤ) • (1 : Matrix (Fin 6) (Fin 6) ℤ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Algebraic invertibility identity `falsifierM2BlockExplicit R * falsifierM2BlockScaledInv R =
(2 : R) • 1` over every commutative ring `R` (so invertible over every field of `char ≠ 2`). -/
theorem falsifierM2_block_mul_scaledInv (R : Type*) [CommRing R] :
    falsifierM2BlockExplicit R * falsifierM2BlockScaledInv R =
      (2 : R) • (1 : Matrix (Fin 6) (Fin 6) R) := by
  have hcast_exp : ∀ i j, falsifierM2BlockExplicit R i j = (falsifierM2BlockExplicit ℤ i j : R) := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [falsifierM2BlockExplicit]
  have hcast_inv : ∀ i j,
      falsifierM2BlockScaledInv R i j = (falsifierM2BlockScaledInv ℤ i j : R) := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [falsifierM2BlockScaledInv]
  ext i j
  have hZ := congrArg (Int.cast (R := R)) (congrFun (congrFun falsifierM2_block_mul_scaledInv_int i) j)
  simpa only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    Int.cast_sum, Int.cast_mul, hcast_exp, hcast_inv, apply_ite (Int.cast (R := R)),
    Int.cast_one, Int.cast_zero, Int.cast_ofNat] using hZ

/-- The lower-right `5 × 5` submatrix of `falsifierM2BlockExplicit (ZMod 2)` is invertible over
`ZMod 2` with explicit inverse `falsifierM2Sub5InvGF2` (verified by `decide`). -/
theorem falsifierM2_block_sub5_mul_inv_gf2 :
    ((falsifierM2BlockExplicit (ZMod 2)).submatrix Fin.succ Fin.succ) * falsifierM2Sub5InvGF2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Explicit nonzero kernel vector `![1, 1, 0, 1, 1, 0]` of `falsifierM2BlockExplicit (ZMod 2)`
over `ZMod 2` (verified by `decide`). -/
theorem falsifierM2_block_gf2_kernel :
    (falsifierM2BlockExplicit (ZMod 2)).mulVec ![1, 1, 0, 1, 1, 0] = 0 ∧
    (![1, 1, 0, 1, 1, 0] : Fin 6 → ZMod 2) ≠ 0 := by
  decide

/-- **Mandatory `CharZero` vs. Finite-Field `𝔽₂` Projection Guard (`M₂`, `m = 3, p = 1`):**
1. Over `ℚ`, compressing `M₂` by `falsifierM2Proj ℚ = [[1,0,0,1],[0,1,0,1],[0,0,1,1]]` yields
   exact Koszul flattening rank `12`, proving `6 ≤ curveBorderRank (matMulTensor ℚ 2 2 2)` and
   `6 ≤ bilinearRank (matMulTensor ℚ 2 2 2)`.
2. Over `𝔽₂ = ZMod 2`, the **same** integer projection `falsifierM2Proj (ZMod 2)` drops strictly
   to exact Koszul flattening rank `10` (block rank `5 < 6`, because the scaled inverse
   identity degenerates modulo `2`).
3. By contrast, the unimodular Hankel projection `hankelMatTuple` maintains full rank `12`
   (yielding `borderRank ≥ 6`) over **both** `ℚ` and `ZMod 2`. -/
theorem charZero_vs_gf2_m2_projection_guard :
    -- (1) Over `ℚ`, `falsifierM2Proj` achieves exact Koszul rank `12` (`⇒ R(M₂) ≥ 6`):
    ((koszulFlattening 1 (compressMode1 (falsifierM2Proj ℚ) (matMulTensor ℚ 2 2 2))).rank = 12 ∧
     6 ≤ curveBorderRank (matMulTensor ℚ 2 2 2) ∧
     6 ≤ bilinearRank (matMulTensor ℚ 2 2 2)) ∧
    -- (2) Over `𝔽₂ = ZMod 2`, `falsifierM2Proj` drops strictly to exact Koszul rank `10`:
    (koszulFlattening 1
      (compressMode1 (falsifierM2Proj (ZMod 2)) (matMulTensor (ZMod 2) 2 2 2))).rank = 10 ∧
    -- (3) Unimodular Hankel projection achieves exact Koszul rank `12` over BOTH `ℚ` and `𝔽₂`:
    ((koszulFlattening 1
      (compressMode1 (projOfMatTuple (hankelMatTuple ℚ 2)) (matMulTensor ℚ 2 2 2))).rank = 12 ∧
     (koszulFlattening 1
      (compressMode1 (projOfMatTuple (hankelMatTuple (ZMod 2) 2))
        (matMulTensor (ZMod 2) 2 2 2))).rank = 12) := by
  have hrank_block : ∀ (K : Type) [Field K],
      (matTupleKoszulBlock 1 (falsifierM2Tuple K)).rank =
        (falsifierM2BlockExplicit K).rank := by
    intro K _
    rw [← falsifierM2_block_submatrix_eq K]
    apply le_antisymm
    · have hb := Matrix.rank_submatrix_le
        ((matTupleKoszulBlock 1 (falsifierM2Tuple K)).submatrix fin6ToRow32 fin6ToCol31)
        fin6ToRow32.symm fin6ToCol31.symm
      have hid :
          ((matTupleKoszulBlock 1 (falsifierM2Tuple K)).submatrix fin6ToRow32 fin6ToCol31).submatrix
            fin6ToRow32.symm fin6ToCol31.symm =
          matTupleKoszulBlock 1 (falsifierM2Tuple K) := by
        ext r c; simp
      rwa [hid] at hb
    · exact Matrix.rank_submatrix_le _ _ _
  -- Part (1): `ℚ` rank = 12 (explicit right inverse `(2 : ℚ)⁻¹ • falsifierM2BlockScaledInv ℚ`).
  have hdetQ : (falsifierM2BlockExplicit ℚ).det ≠ 0 := by
    intro h0
    have hmul := congrArg Matrix.det (falsifierM2_block_mul_scaledInv ℚ)
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_smul, Matrix.det_one, Fintype.card_fin] at hmul
    norm_num at hmul
  have hblockQ : (matTupleKoszulBlock 1 (falsifierM2Tuple ℚ)).rank = 6 := by
    rw [hrank_block ℚ, Matrix.rank_of_det_ne_zero hdetQ, Fintype.card_fin]
  have hrankQ :
      (koszulFlattening 1 (compressMode1 (falsifierM2Proj ℚ) (matMulTensor ℚ 2 2 2))).rank = 12 := by
    unfold falsifierM2Proj
    rw [rank_koszulFlattening_compress_matMul_eq, hblockQ]
  have hlbQ_curve : 6 ≤ curveBorderRank (matMulTensor ℚ 2 2 2) := by
    have hlb := koszulFlattening_curveBorderRank_lb (by decide : 1 ≤ 3) 1
      (falsifierM2Proj ℚ) (matMulTensor ℚ 2 2 2)
    rw [hrankQ] at hlb
    have hc : Nat.choose (3 - 1) 1 = 2 := by decide
    rw [hc] at hlb
    omega
  have hlbQ_exact : 6 ≤ bilinearRank (matMulTensor ℚ 2 2 2) :=
    hlbQ_curve.trans (curveBorderRank_le_bilinearRank _)
  -- Part (2): `ZMod 2` rank = 10 (`block rank = 5`).
  have hblockF2 : (matTupleKoszulBlock 1 (falsifierM2Tuple (ZMod 2))).rank = 5 := by
    rw [hrank_block (ZMod 2)]
    apply le_antisymm
    · have hker := falsifierM2_block_gf2_kernel
      have hker_pos : 0 < Module.finrank (ZMod 2)
          (LinearMap.ker (falsifierM2BlockExplicit (ZMod 2)).mulVecLin) := by
        rw [Module.finrank_pos_iff_exists_ne_zero]
        refine ⟨⟨![1, 1, 0, 1, 1, 0], hker.1⟩, ?_⟩
        intro hEq
        exact hker.2 (congrArg Subtype.val hEq)
      have hnull := LinearMap.finrank_range_add_finrank_ker
        (falsifierM2BlockExplicit (ZMod 2)).mulVecLin
      rw [Module.finrank_pi, Fintype.card_fin] at hnull
      rw [Matrix.rank]
      omega
    · have hsub := Matrix.rank_submatrix_le (falsifierM2BlockExplicit (ZMod 2)) Fin.succ Fin.succ
      have hdet5 : ((falsifierM2BlockExplicit (ZMod 2)).submatrix Fin.succ Fin.succ).det ≠ 0 := by
        intro h0
        have hmul := congrArg Matrix.det falsifierM2_block_sub5_mul_inv_gf2
        rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hmul
        exact zero_ne_one hmul
      rw [Matrix.rank_of_det_ne_zero hdet5, Fintype.card_fin] at hsub
      exact hsub
  have hrankF2 :
      (koszulFlattening 1
        (compressMode1 (falsifierM2Proj (ZMod 2)) (matMulTensor (ZMod 2) 2 2 2))).rank = 10 := by
    unfold falsifierM2Proj
    rw [rank_koszulFlattening_compress_matMul_eq, hblockF2]
  -- Part (3): Hankel achieves rank `12` over both `ℚ` and `ZMod 2`.
  have hHankelQ :
      (koszulFlattening 1
        (compressMode1 (projOfMatTuple (hankelMatTuple ℚ 2)) (matMulTensor ℚ 2 2 2))).rank = 12 := by
    rw [rank_koszulFlattening_compress_matMul_eq, rank_hankel_koszulBlock_eq (by decide : 1 ≤ 2)]
    decide
  have hHankelF2 :
      (koszulFlattening 1
        (compressMode1 (projOfMatTuple (hankelMatTuple (ZMod 2) 2))
          (matMulTensor (ZMod 2) 2 2 2))).rank = 12 := by
    rw [rank_koszulFlattening_compress_matMul_eq, rank_hankel_koszulBlock_eq (by decide : 1 ≤ 2)]
    decide
  exact ⟨⟨hrankQ, hlbQ_curve, hlbQ_exact⟩, hrankF2, ⟨hHankelQ, hHankelF2⟩⟩

end PNP.LandsbergOttavianiMatMulBorderLB
