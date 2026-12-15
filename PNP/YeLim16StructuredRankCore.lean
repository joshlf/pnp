/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.YeLim16CohnUmansCore
import PNP.BT88HankelLocatorCore
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Ye–Lim (2016) Sections 6–14: Structured Matrix–Vector Bilinear Complexity

Formalizes the matrix–vector bilinear complexity results of Ke Ye and Lek-Heng Lim,
*"Fast Structured Matrix Computations: Tensor Rank and Cohn–Umans Method"*
(*Found. Comput. Math.*, 2018, `arXiv:1601.00292v2`), covering Sections 6–14 without external
black-box complexity citations (`0`-BB) and repairing falsification errata `[YeLim16-E1..E2]`:

- **Section 6:** Sparse (`Proposition 6.1`), repaired banded (`Corollary 6.2`, fixing strict
  `k < j - i < l` to `-l ≤ j - i ≤ k`), and upper-triangular (`Corollary 6.3`) matrix–vector ranks.
- **Sections 7–8:** Circulant `Circ_n` (`Proposition 7.1`), `f`-circulant `Circ_{n,f}` for
  `f = α^n ≠ 0` (`Proposition 8.1`, plus the `f = 0` refutation at `n = 2`), and `2 × 2`
  skew-circulant field sensitivity (`Proposition 8.2`: rank `3` when `-1` is a non-square vs. `2`
  when `i^2 = -1`, `char ≠ 2`).
- **Sections 9–10:** Toeplitz `Toep_n` (`Theorem 9.1`) and Hankel `Hank_n` (`Corollary 10.1`)
  exact rank `2n - 1` via both Vandermonde polynomial interpolation and zero-mode `Circ_{2n}` DFT.
- **Section 11:** Triangular Toeplitz `Toep_n^Δ` (`Theorem 11.1`) exact rank `2n - 1`, proved
  inline over every field via `HK71` slice-drop (`alder_strassen_slice_drop`) without Winograd BB.
- **Section 12 (`[YeLim16-E2]`):** Repaired Toeplitz + Hankel `Toep_n + Hank_n` rank `4n - 4`
  for all `n ≥ 2` (refuting the published `4n - 3` formula via `dim(Toep_n ∩ Hank_n) = 2` and
  explicit simultaneous cancellation of DFT modes `{0, 1, n}`).
- **Section 13:** Kronecker-product structure (`Lemma 13.1`, `Theorem 13.3`) and `BTTB` rank
  `(2k - 1)(2n - 1)` (`Proposition 13.4`).
- **Section 14 (`[YeLim16-E1]`):** Symmetric matrix–vector rank `n(n+1)/2` (`Theorem 14.1`),
  refuting the published `⌊n/2⌋` summation off-by-one for even `n`, proving the repaired
  `⌊(n-1)/2⌋` formula, and constructing recursive Hankel peeling (including the 2-layer `4 × 4`
  `7 + 3 = 10` witness).
-/

open PNP.HK71BilinearTensorRankCore
open PNP.YeLim16CohnUmansCore

namespace PNP.YeLim16StructuredRankCore

/-! ## Rank-One Matrix Basis Helpers -/

/-- Any family of `s` matrices that are each rank-`1` (`B l = rankOneMat (u l) (v l)`) yields
`bilinearRank (subspaceMatVecTensor B) ≤ s` over any commutative semiring `F`. -/
theorem rankOneSubspace_rank_le {F : Type*} [CommSemiring F] {m n s : Nat}
    (B : Fin s → Matrix (Fin m) (Fin n) F) (u : Fin s → Fin m → F) (v : Fin s → Fin n → F)
    (hB : ∀ l : Fin s, B l = rankOneMat (u l) (v l)) :
    bilinearRank (subspaceMatVecTensor B) ≤ s := by
  rw [bilinearRank_le_iff]
  refine ⟨⟨
    (fun t p => if t = p then 1 else 0),
    v,
    u,
    fun p j i => ?_⟩⟩
  rw [Finset.sum_eq_single p]
  · simp [subspaceMatVecTensor, hB p, rankOneMat, mul_comm]
  · intro t _ hne
    simp [hne]
  · intro hp
    exact absurd (Finset.mem_univ p) hp

/-- If a linearly independent family `B : Fin s → Matrix (Fin m) (Fin n) F` over a field `F`
consists entirely of rank-`1` matrices, then `bilinearRank (subspaceMatVecTensor B) = s`. -/
theorem rank_eq_of_rankOneBasis {F : Type*} [Field F] {m n s : Nat}
    (B : Fin s → Matrix (Fin m) (Fin n) F) (u : Fin s → Fin m → F) (v : Fin s → Fin n → F)
    (hli : LinearIndependent F B) (hB : ∀ l : Fin s, B l = rankOneMat (u l) (v l)) :
    bilinearRank (subspaceMatVecTensor B) = s :=
  le_antisymm (rankOneSubspace_rank_le B u v hB) (prop3_2_rank_ge_of_linearIndependent B hli)

/-! ## Section 6: Sparse, Banded, and Triangular Matrices -/

/-- Canonical rank-`1` coordinate basis for matrices supported on `S : Finset (Fin m × Fin n)`. -/
noncomputable def sparseBasis {F : Type*} [CommSemiring F] {m n : Nat}
    (S : Finset (Fin m × Fin n)) :
    Fin S.card → Matrix (Fin m) (Fin n) F :=
  fun k i j => if (i, j) = (S.equivFin.symm k).1 then 1 else 0

/-- Linear independence of `sparseBasis S` over any field `F`. -/
theorem sparseBasis_linearIndependent {F : Type*} [Field F] {m n : Nat}
    (S : Finset (Fin m × Fin n)) :
    LinearIndependent F (sparseBasis (F := F) S) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg k
  have hcoord := congrFun (congrFun hg (S.equivFin.symm k).1.1) (S.equivFin.symm k).1.2
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply,
    sparseBasis] at hcoord
  rw [Finset.sum_eq_single k] at hcoord
  · simpa using hcoord
  · intro l _ hne
    have hneq : (S.equivFin.symm k).1 ≠ (S.equivFin.symm l).1 := by
      intro heq
      apply hne
      have hsub : S.equivFin.symm k = S.equivFin.symm l := Subtype.ext heq
      exact S.equivFin.symm.injective hsub |>.symm
    simp [hneq]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- **Proposition 6.1 (Sparse Matrix–Vector Rank):** For any sparsity pattern `S ⊆ Fin m × Fin n`,
`bilinearRank (subspaceMatVecTensor (sparseBasis S)) = S.card` over any field `F`. -/
theorem prop6_1_sparse_rank {F : Type*} [Field F] {m n : Nat} (S : Finset (Fin m × Fin n)) :
    bilinearRank (subspaceMatVecTensor (sparseBasis (F := F) S)) = S.card := by
  let u : Fin S.card → Fin m → F :=
    fun k i => if i = (S.equivFin.symm k).1.1 then 1 else 0
  let v : Fin S.card → Fin n → F :=
    fun k j => if j = (S.equivFin.symm k).1.2 then 1 else 0
  refine rank_eq_of_rankOneBasis (sparseBasis S) u v (sparseBasis_linearIndependent S) fun l => ?_
  ext i j
  simp only [sparseBasis, rankOneMat, u, v, Prod.ext_iff]
  by_cases hi : i = (S.equivFin.symm l).1.1 <;>
  by_cases hj : j = (S.equivFin.symm l).1.2 <;>
  simp [hi, hj]

-- Auxiliary counting lemma: number of `j : Fin n` with `t ≤ j.val` is `n - t`.
private theorem card_filter_ge (n t : Nat) :
    (Finset.univ.filter fun j : Fin n => t ≤ j.val).card = n - t := by
  rw [← Finset.card_range (n - t)]
  refine Finset.card_bij (fun (j : Fin n) _ => j.val - t) ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_filter] at hj
    rw [Finset.mem_range]
    have := j.isLt
    omega
  · intro a ha b hb h
    rw [Finset.mem_filter] at ha hb
    exact Fin.ext (by omega)
  · intro k hk
    rw [Finset.mem_range] at hk
    exact ⟨⟨k + t, by omega⟩, by simp, by dsimp; omega⟩

-- Auxiliary sum identity: `2 * ∑ i ∈ Finset.range n, (n - (i + d + 1)) = (n - 1 - d) * (n - d)`.
private theorem sum_range_sub_mul_two (n d : Nat) (hd : d < n) :
    2 * ∑ i ∈ Finset.range n, (n - (i + d + 1)) = (n - 1 - d) * (n - d) := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [Finset.sum_range_succ']
    have hShift : ∑ x ∈ Finset.range m, (m + 1 - (x + 1 + d + 1)) =
        ∑ x ∈ Finset.range m, (m - (x + d + 1)) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      omega
    rw [hShift]
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hd) with hEq | hlt
    · rw [← hEq]
      have h0 : ∑ x ∈ Finset.range d, (d - (x + d + 1)) = 0 :=
        Finset.sum_eq_zero fun x _ => by omega
      rw [h0]
      have h1 : d + 1 - (0 + d + 1) = 0 := by omega
      have h2 : d + 1 - 1 - d = 0 := by omega
      rw [h1, h2]
      simp
    · have hih := ih hlt
      rw [Nat.mul_add, hih]
      have h1m : 1 ≤ m := by omega
      have hdm : d ≤ m - 1 := by omega
      have h1 : m + 1 - (0 + d + 1) = m - d := by omega
      have h2 : m + 1 - 1 - d = m - d := by omega
      rw [h1, h2]
      zify [h1m, hdm, hlt.le, show d ≤ m + 1 by omega]
      ring

/-- Repaired support set of `(k, l)`-banded `m × n` matrices (`-l ≤ j - i ≤ k`), correcting the
published strict-inequality typo `k < j - i < l` in Section 6 (`arXiv.tex` L785). -/
def bandedSupport (m n k l : Nat) : Finset (Fin m × Fin n) :=
  Finset.univ.filter fun p =>
    (p.1.val : Int) ≤ (p.2.val : Int) + (l : Int) ∧
    (p.2.val : Int) ≤ (p.1.val : Int) + (k : Int)

/-- **Corollary 6.2 (Repaired Banded Rank):** Over any field `F`,
`bilinearRank (subspaceMatVecTensor (sparseBasis (bandedSupport m n k l))) = (bandedSupport m n k l).card`. -/
theorem cor6_2_banded_rank {F : Type*} [Field F] (m n k l : Nat) :
    bilinearRank (subspaceMatVecTensor (sparseBasis (F := F) (bandedSupport m n k l))) =
      (bandedSupport m n k l).card :=
  prop6_1_sparse_rank (bandedSupport m n k l)

/-- Closed-form cardinality of `bandedSupport n n k l` for `k < n` and `l < n`:
`2 * (bandedSupport n n k l).card = 2 * (k + l + 1) * n - k * (k + 1) - l * (l + 1)`. -/
theorem cor6_2_banded_card_formula (n k l : Nat) (hk : k < n) (hl : l < n) :
    2 * (bandedSupport n n k l).card = 2 * (k + l + 1) * n - k * (k + 1) - l * (l + 1) := by
  let S_all : Finset (Fin n × Fin n) := Finset.univ
  let S_hi : Finset (Fin n × Fin n) := S_all.filter fun p => (p.1.val : Int) + k < p.2.val
  let S_lo : Finset (Fin n × Fin n) := S_all.filter fun p => (p.2.val : Int) + l < p.1.val
  have hPart : bandedSupport n n k l = S_all \ (S_hi ∪ S_lo) := by
    ext p
    simp only [bandedSupport, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union,
      Finset.mem_univ, true_and, S_all, S_hi, S_lo]
    omega
  have hSub : S_hi ∪ S_lo ⊆ S_all := Finset.subset_univ _
  have hDisj : Disjoint S_hi S_lo := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter, S_hi, S_lo] at hp1 hp2
    omega
  have hCardDiff : (bandedSupport n n k l).card = n * n - (S_hi.card + S_lo.card) := by
    rw [hPart, Finset.card_sdiff_of_subset hSub, Finset.card_union_of_disjoint hDisj]
    simp [S_all]
  have hTriangle : ∀ d : Nat, d < n →
      2 * (S_all.filter fun p : Fin n × Fin n => (p.1.val : Int) + d < p.2.val).card =
        (n - 1 - d) * (n - d) := by
    intro d hd
    let P : Fin n × Fin n → Prop := fun p => (p.1.val : Int) + d < p.2.val
    have hCount : (S_all.filter P).card =
        ∑ i : Fin n, (Finset.univ.filter fun j : Fin n => i.val + d + 1 ≤ j.val).card := by
      have hSum1 : (S_all.filter P).card = ∑ p : Fin n × Fin n, if P p then 1 else 0 := by
        rw [Finset.card_filter]
      rw [hSum1, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hiff : P (i, j) ↔ i.val + d + 1 ≤ j.val := by dsimp [P]; omega
      simp [hiff]
    rw [hCount]
    have hRow : (∑ i : Fin n, (Finset.univ.filter fun j : Fin n => i.val + d + 1 ≤ j.val).card) =
        ∑ i ∈ Finset.range n, (n - (i + d + 1)) := by
      have hEqFin : (∑ i : Fin n, (Finset.univ.filter fun j : Fin n =>
            i.val + d + 1 ≤ j.val).card) = ∑ i : Fin n, (n - (i.val + d + 1)) := by
        refine Finset.sum_congr rfl fun i _ => card_filter_ge n (i.val + d + 1)
      rw [hEqFin, Fin.sum_univ_eq_sum_range (fun i => n - (i + d + 1)) n]
    rw [hRow]
    exact sum_range_sub_mul_two n d hd
  have hSwapSym : S_lo.card =
      (S_all.filter fun p : Fin n × Fin n => (p.1.val : Int) + l < p.2.val).card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [S_lo, S_all, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro a _ b _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp
      simp only [S_lo, S_all, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨(p.2, p.1), hp, rfl⟩
  have hTriK := hTriangle k hk
  have hTriL := hTriangle l hl
  rw [← hSwapSym] at hTriL
  change 2 * S_hi.card = _ at hTriK
  have hLe : S_hi.card + S_lo.card ≤ n * n := by
    rw [← Finset.card_union_of_disjoint hDisj]
    calc
      (S_hi ∪ S_lo).card ≤ S_all.card := Finset.card_le_card hSub
      _ = n * n := by simp [S_all]
  have h1n : 1 ≤ n := by omega
  have hkn1 : k ≤ n - 1 := by omega
  have hln1 : l ≤ n - 1 := by omega
  have hSubK1 : (↑(n - 1 - k) : Int) = (n : Int) - 1 - k := by zify [h1n, hkn1]
  have hSubK2 : (↑(n - k) : Int) = (n : Int) - k := by zify [hk.le]
  have hSubL1 : (↑(n - 1 - l) : Int) = (n : Int) - 1 - l := by zify [h1n, hln1]
  have hSubL2 : (↑(n - l) : Int) = (n : Int) - l := by zify [hl.le]
  have hRhsLe1 : k * (k + 1) ≤ 2 * (k + l + 1) * n := by nlinarith
  have hRhsLe2 : k * (k + 1) + l * (l + 1) ≤ 2 * (k + l + 1) * n := by nlinarith
  have hRhsSub : l * (l + 1) ≤ 2 * (k + l + 1) * n - k * (k + 1) := by omega
  zify [hLe] at hCardDiff
  have hTriK_Z : (2 : Int) * S_hi.card = ((n : Int) - 1 - k) * ((n : Int) - k) := by
    have hz := congrArg (Nat.cast (R := Int)) hTriK
    push_cast at hz
    rwa [hSubK1, hSubK2] at hz
  have hTriL_Z : (2 : Int) * S_lo.card = ((n : Int) - 1 - l) * ((n : Int) - l) := by
    have hz := congrArg (Nat.cast (R := Int)) hTriL
    push_cast at hz
    rwa [hSubL1, hSubL2] at hz
  have hFinalZ : ((2 * (bandedSupport n n k l).card : Nat) : Int) =
      ((2 * (k + l + 1) * n - k * (k + 1) - l * (l + 1) : Nat) : Int) := by
    zify [hRhsSub, hRhsLe1]
    rw [hCardDiff]
    linarith [hTriK_Z, hTriL_Z]
  exact Int.ofNat.inj hFinalZ

/-- Refutation witness for Section 6 typo (`k < j - i < l` vs `-l ≤ j - i ≤ k`):
at `n = 3, k = 1, l = 1`, strict `1 < j - i < 1` is empty (`card = 0`), whereas the repaired
tridiagonal support has `7` nonzeros. -/
theorem cor6_2_typo_witness :
    (Finset.univ.filter fun p : Fin 3 × Fin 3 =>
      (1 : Int) < (p.2.val : Int) - (p.1.val : Int) ∧
      (p.2.val : Int) - (p.1.val : Int) < (1 : Int)).card = 0 ∧
    (bandedSupport 3 3 1 1).card = 7 := by
  decide

/-- Support of `n × n` upper-triangular matrices (`i ≤ j`). -/
def upperTriSupport (n : Nat) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1.val ≤ p.2.val

/-- Cardinality of `upperTriSupport n`: `2 * (upperTriSupport n).card = n * (n + 1)`. -/
theorem upperTriSupport_card_mul_two (n : Nat) :
    2 * (upperTriSupport n).card = n * (n + 1) := by
  have hCount : (upperTriSupport n).card = ∑ i : Fin n, (n - i.val) := by
    have h1 : (upperTriSupport n).card = ∑ i : Fin n,
        (Finset.univ.filter fun j : Fin n => i.val ≤ j.val).card := by
      rw [upperTriSupport, Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.card_filter]
    rw [h1]
    refine Finset.sum_congr rfl fun i _ => card_filter_ge n i.val
  rw [hCount, two_mul]
  have hRev : (∑ i : Fin n, (n - i.val)) = ∑ i : Fin n, (n - (Fin.revPerm i).val) :=
    (Fintype.sum_equiv Fin.revPerm _ _ fun _ => rfl).symm
  conv_lhs => rhs; rw [hRev]
  rw [← Finset.sum_add_distrib]
  have hPair : ∀ i : Fin n, (n - i.val) + (n - (Fin.revPerm i).val) = n + 1 := by
    intro i
    simp only [Fin.revPerm_apply, Fin.val_rev]
    have hi := i.isLt
    omega
  simp_rw [hPair, Finset.sum_const, Finset.card_fin, smul_eq_mul]

/-- **Corollary 6.3 (Upper-Triangular Matrix–Vector Rank):** Over any field `F`,
`bilinearRank (subspaceMatVecTensor (sparseBasis (upperTriSupport n))) = n * (n + 1) / 2`. -/
theorem cor6_3_upperTriangular_rank {F : Type*} [Field F] (n : Nat) :
    bilinearRank (subspaceMatVecTensor (sparseBasis (F := F) (upperTriSupport n))) =
      n * (n + 1) / 2 := by
  rw [prop6_1_sparse_rank, ← upperTriSupport_card_mul_two n]
  omega

/-! ## Sections 7–8: Circulant, `f`-Circulant, and `2 × 2` Skew-Circulant Matrices -/

/-- Matrix basis for the `n`-dimensional space of `f`-circulant matrices `Circ_{n, f}`. -/
def fCircBasis (F : Type*) [CommSemiring F] (n : Nat) (f : F) :
    Fin n → Matrix (Fin n) (Fin n) F :=
  fun l i j =>
    if j.val ≤ i.val then (if i.val - j.val = l.val then 1 else 0)
    else (if i.val + n - j.val = l.val then f else 0)

/-- Matrix–vector multiplication by `f`-circulant matrices is literally `polyModBinomTensor F n f`. -/
theorem subspaceMatVec_fCircBasis_eq_polyModBinom {F : Type*} [CommSemiring F] (n : Nat) (f : F) :
    subspaceMatVecTensor (fCircBasis F n f) = polyModBinomTensor F n f := by
  ext l j i
  simp only [subspaceMatVecTensor, fCircBasis, polyModBinomTensor]
  by_cases hij : j.val ≤ i.val <;> by_cases hlj : l.val + j.val < n
  · have h1 : (i.val - j.val = l.val) ↔ (i.val = l.val + j.val) := by omega
    by_cases heq : i.val - j.val = l.val
    · simp [hlj, h1.mp heq]
    · have hne : i.val ≠ l.val + j.val := fun h => heq (h1.mpr h)
      simp [hij, hlj, heq, hne]
  · have hne1 : i.val - j.val ≠ l.val := by omega
    have hne2 : i.val + n ≠ l.val + j.val := by omega
    simp [hij, hlj, hne1, hne2]
  · have hne1 : i.val + n - j.val ≠ l.val := by omega
    have hne2 : i.val ≠ l.val + j.val := by omega
    simp [hij, hlj, hne1, hne2]
  · have h1 : (i.val + n - j.val = l.val) ↔ (i.val + n = l.val + j.val) := by omega
    by_cases heq : i.val + n - j.val = l.val
    · simp [hij, hlj, h1.mp heq]
    · have hne : i.val + n ≠ l.val + j.val := fun h => heq (h1.mpr h)
      simp [hij, hlj, heq, hne]

/-- **Proposition 7.1 (Circulant Matrix–Vector Rank):** Over any field `F` with `(n : F) ≠ 0`
and a primitive `n`-th root of unity `ω` (`1 ≤ n`),
`bilinearRank (subspaceMatVecTensor (fCircBasis F n 1)) = n`. -/
theorem prop7_1_circulant_rank {F : Type*} [Field F] {n : Nat}
    (hn : 1 ≤ n) {ω : F} (hωn : ω ^ n = 1) (hωp : ∀ k : ℕ, 0 < k → k < n → ω ^ k ≠ 1)
    (hn0 : (n : F) ≠ 0) :
    bilinearRank (subspaceMatVecTensor (fCircBasis F n 1)) = n := by
  rw [subspaceMatVec_fCircBasis_eq_polyModBinom]
  exact bilinearRank_polyModXSubOne hn hωn hωp hn0

/-- **Proposition 8.1 (`f`-Circulant Matrix–Vector Rank, `f = α^n ≠ 0`):**
Whenever `α ≠ 0`, diagonal similarity conjugates `Circ_{n, α^n}` into `Circ_n`, yielding
`bilinearRank (subspaceMatVecTensor (fCircBasis F n (α ^ n))) = n` whenever `F` has a primitive
`n`-th root of unity (`(n : F) ≠ 0`). -/
theorem prop8_1_fCirculant_rank {F : Type*} [Field F] {n : Nat}
    (hn : 1 ≤ n) {α : F} (hα : α ≠ 0) {ω : F} (hωn : ω ^ n = 1)
    (hωp : ∀ k : ℕ, 0 < k → k < n → ω ^ k ≠ 1) (hn0 : (n : F) ≠ 0) :
    bilinearRank (subspaceMatVecTensor (fCircBasis F n (α ^ n))) = n := by
  rw [subspaceMatVec_fCircBasis_eq_polyModBinom]
  let D : Matrix (Fin n) (Fin n) F := fun i j => if i = j then α ^ i.val else 0
  let Dinv : Matrix (Fin n) (Fin n) F := fun i j => if i = j then (α ^ i.val)⁻¹ else 0
  have hDD : Dinv * D = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Dinv, D]
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j
      · subst hij; simp [pow_ne_zero _ hα]
      · simp [hij]
    · intro k _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hConj : polyModBinomTensor F n (α ^ n) =
      mapModes D D Dinv (polyModBinomTensor F n 1) := by
    ext i j k
    rw [mapModes]
    simp only [D, Dinv]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single k]
        · simp only [↓reduceIte, polyModBinomTensor]
          by_cases hlt : i.val + j.val < n
          · by_cases hk : k.val = i.val + j.val
            · simp only [hlt, hk, ↓reduceIte, mul_one]
              rw [← pow_add, ← hk, mul_inv_cancel₀ (pow_ne_zero k.val hα)]
            · simp [hlt, hk]
          · by_cases hk : k.val + n = i.val + j.val
            · have heq : i.val + j.val = k.val + n := hk.symm
              simp only [hlt, ↓reduceIte, hk, mul_one]
              rw [← pow_add, heq, pow_add]
              field_simp [pow_ne_zero k.val hα]
            · simp [hlt, hk]
        · intro k' _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ k) h
      · intro j' _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ j) h
    · intro i' _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [hConj, bilinearRank_mapModes_eq_of_leftInv D Dinv D Dinv Dinv D hDD hDD (mul_eq_one_comm.mp hDD)]
  exact bilinearRank_polyModXSubOne hn hωn hωp hn0

/-- **Proposition 8.2 (`2 × 2` Skew-Circulant Rank, Non-Square `-1`):**
Over any field `F` in which `-1` is not a square (`∀ z : F, z ^ 2 ≠ -1`), `2 × 2` skew-circulant
matrix–vector multiplication (`fCircBasis F 2 (-1)`) has exact bilinear rank `3`. -/
theorem prop8_2_skewCirc2_rank_eq_three {F : Type*} [Field F] (hno : ∀ z : F, z ^ 2 ≠ -1) :
    bilinearRank (subspaceMatVecTensor (fCircBasis F 2 (-1))) = 3 := by
  have hEq : subspaceMatVecTensor (fCircBasis F 2 (-1)) = fieldSensitiveTensor F := by
    rw [subspaceMatVec_fCircBasis_eq_polyModBinom]
    ext i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
    · simp [polyModBinomTensor, fieldSensitiveTensor, cplxMulTensor]
  rw [hEq]
  exact fieldSensitiveTensor_rank_eq_three_of_no_sqrt_neg_one hno

/-- **Proposition 8.2 (`2 × 2` Skew-Circulant Rank, Square Root of `-1` Present):**
If `i : F` satisfies `i ^ 2 = -1` and `(2 : F) ≠ 0`, `2 × 2` skew-circulant matrix–vector
multiplication drops to bilinear rank `2`. -/
theorem prop8_2_skewCirc2_rank_eq_two {F : Type*} [Field F]
    (i : F) (hi : i ^ 2 = -1) (h2 : (2 : F) ≠ 0) :
    bilinearRank (subspaceMatVecTensor (fCircBasis F 2 (-1))) = 2 := by
  have hEq : subspaceMatVecTensor (fCircBasis F 2 (-1)) = fieldSensitiveTensor F := by
    rw [subspaceMatVec_fCircBasis_eq_polyModBinom]
    ext p q r
    fin_cases p <;> fin_cases q <;> fin_cases r <;>
    · simp [polyModBinomTensor, fieldSensitiveTensor, cplxMulTensor]
  rw [hEq]
  exact fieldSensitiveTensor_rank_eq_two_of_sqrt_neg_one i hi h2

/-! ## Sections 9–10: Toeplitz and Hankel Matrix–Vector Complexity -/

/-- Basis of `(2n - 1)` `n × n` Toeplitz diagonal indicator matrices (`i + (n - 1) = l + j`). -/
def toepBasis (F : Type*) [CommSemiring F] (n : Nat) :
    Fin (2 * n - 1) → Matrix (Fin n) (Fin n) F :=
  fun l i j => if i.val + (n - 1) = l.val + j.val then 1 else 0

/-- Basis of `(2n - 1)` `n × n` Hankel anti-diagonal indicator matrices (`i + j = l`). -/
def hankBasis (F : Type*) [CommSemiring F] (n : Nat) :
    Fin (2 * n - 1) → Matrix (Fin n) (Fin n) F :=
  fun l i j => if i.val + j.val = l.val then 1 else 0

/-- Reversal permutation matrix `J_n` (`(J_n)_{i, j} = δ_{i + j, n - 1}`). -/
def revPermMat (F : Type*) [CommSemiring F] (n : Nat) : Matrix (Fin n) (Fin n) F :=
  fun i j => if i.val + j.val = n - 1 then 1 else 0

/-- `revPermMat F n` is an involution (`J_n * J_n = 1`). -/
theorem revPermMat_mul_self {F : Type*} [CommSemiring F] (n : Nat) :
    revPermMat F n * revPermMat F n = 1 := by
  ext i j
  simp only [Matrix.mul_apply, revPermMat, Matrix.one_apply]
  let k₀ : Fin n := ⟨n - 1 - i.val, by omega⟩
  rw [Finset.sum_eq_single k₀]
  · by_cases hij : i = j
    · subst hij
      have hk1 : i.val + k₀.val = n - 1 := by simp [k₀]; omega
      simp [hk1, Nat.add_comm]
    · have hk1 : k₀.val + j.val ≠ n - 1 := by
        simp only [k₀]
        intro heq
        apply hij
        exact Fin.ext (by omega)
      simp [hk1, hij]
  · intro k _ hne
    have hneq : i.val + k.val ≠ n - 1 := by
      intro heq
      apply hne
      exact Fin.ext (by simp [k₀]; omega)
    simp [hneq]
  · intro h; exact absurd (Finset.mem_univ k₀) h

/-- Structure tensor for degree-`(n-1)` polynomial multiplication `(∑ x_i t^i)(∑ y_j t^j)`
represented in the `2n - 1` coefficient basis. -/
def polyMulTensor (F : Type*) [CommSemiring F] (n : Nat) : Tensor3 F n n (2 * n - 1) :=
  fun i j l => if i.val + j.val = l.val then 1 else 0

/-- `hankBasis F n` is linearly independent over every field `F`. -/
theorem hankBasis_linearIndependent {F : Type*} [Field F] (n : Nat) :
    LinearIndependent F (hankBasis F n) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg l
  by_cases hl : l.val < n
  · have hcoord := congrFun (congrFun hg ⟨l.val, hl⟩) ⟨0, by omega⟩
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply,
      hankBasis, add_zero] at hcoord
    rw [Finset.sum_eq_single l] at hcoord
    · simpa using hcoord
    · intro l' _ hne
      have hne' : l.val ≠ l'.val := fun h => hne (Fin.ext h.symm)
      simp [hne']
    · intro h; exact absurd (Finset.mem_univ l) h
  · have hn : 0 < n := by omega
    have hcoord := congrFun (congrFun hg ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩)
      ⟨l.val - (n - 1), by omega⟩
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply,
      hankBasis] at hcoord
    rw [Finset.sum_eq_single l] at hcoord
    · have heq : n - 1 + (l.val - (n - 1)) = l.val := by omega
      simpa [heq] using hcoord
    · intro l' _ hne
      have hne' : n - 1 + (l.val - (n - 1)) ≠ l'.val := fun h => hne (Fin.ext (by omega))
      simp [hne']
    · intro h; exact absurd (Finset.mem_univ l) h

/-- Linear independence of `toepBasis F n` over every field `F`. -/
theorem toepBasis_linearIndependent {F : Type*} [Field F] (n : Nat) :
    LinearIndependent F (toepBasis F n) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg l
  have hl_lt := l.isLt
  by_cases hl : l.val < n
  · have hcoord := congrFun (congrFun hg ⟨0, by omega⟩) ⟨n - 1 - l.val, by omega⟩
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply,
      toepBasis, zero_add] at hcoord
    rw [Finset.sum_eq_single l] at hcoord
    · have heq : n - 1 = l.val + (n - 1 - l.val) := by omega
      rw [← heq] at hcoord
      simp only [↓reduceIte, mul_one] at hcoord
      exact hcoord
    · intro l' _ hne
      have hl' := l'.isLt
      have hne' : n - 1 ≠ l'.val + (n - 1 - l.val) := by
        intro h1; apply hne; exact Fin.ext (by omega)
      simp [hne']
    · intro h; exact absurd (Finset.mem_univ l) h
  · have hn : 0 < n := by omega
    have hcoord := congrFun (congrFun hg ⟨l.val - (n - 1), by omega⟩) ⟨0, hn⟩
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply,
      toepBasis, add_zero] at hcoord
    rw [Finset.sum_eq_single l] at hcoord
    · have heq : (l.val - (n - 1)) + (n - 1) = l.val := by omega
      rw [heq] at hcoord
      simp only [↓reduceIte, mul_one] at hcoord
      exact hcoord
    · intro l' _ hne
      have hl' := l'.isLt
      have hne' : (l.val - (n - 1)) + (n - 1) ≠ l'.val := by
        intro h1; apply hne; exact Fin.ext (by omega)
      simp [hne']
    · intro h; exact absurd (Finset.mem_univ l) h

/-- Reversal equivalence equates `bilinearRank (subspaceMatVecTensor (hankBasis F n))`
and `bilinearRank (subspaceMatVecTensor (toepBasis F n))` over any commutative semiring `F`. -/
theorem hankMatVec_rank_eq_toepMatVec_rank {F : Type*} [CommSemiring F] (n : Nat) :
    bilinearRank (subspaceMatVecTensor (hankBasis F n)) =
      bilinearRank (subspaceMatVecTensor (toepBasis F n)) := by
  let J := revPermMat F n
  have hJJ : J * J = 1 := revPermMat_mul_self n
  have hMap : subspaceMatVecTensor (toepBasis F n) =
      mapModes 1 (Matrix.transpose J) 1 (subspaceMatVecTensor (hankBasis F n)) := by
    ext l j i
    have hj_lt := j.isLt
    simp only [mapModes, Matrix.one_apply, Matrix.transpose_apply,
      subspaceMatVecTensor, toepBasis, hankBasis]
    rw [Finset.sum_eq_single l]
    · let j'₀ : Fin n := ⟨n - 1 - j.val, by omega⟩
      rw [Finset.sum_eq_single j'₀]
      · rw [Finset.sum_eq_single i]
        · have hJ : J j'₀ j = 1 := by
            dsimp only [J, revPermMat, j'₀]
            have hsum : n - 1 - j.val + j.val = n - 1 := by omega
            simp [hsum]
          have hiff : i.val + j'₀.val = l.val ↔ i.val + (n - 1) = l.val + j.val := by
            dsimp [j'₀]; omega
          simp only [↓reduceIte, one_mul, hJ, mul_one]
          by_cases hc : i.val + j'₀.val = l.val
          · simp [hc, hiff.mp hc]
          · simp [hc, mt hiff.mpr hc]
        · intro i' _ hne
          have hne' : i ≠ i' := hne.symm
          simp [hne']
        · intro h; exact absurd (Finset.mem_univ i) h
      · intro j' _ hne
        have hJ0 : J j' j = 0 := by
          dsimp only [J, revPermMat]
          by_cases heq : j'.val + j.val = n - 1
          · exfalso; apply hne; exact Fin.ext (by dsimp [j'₀]; omega)
          · simp [heq]
        refine Finset.sum_eq_zero fun i' _ => ?_
        simp [hJ0]
      · intro h; exact absurd (Finset.mem_univ j'₀) h
    · intro l' _ hne
      have hne' : l ≠ l' := hne.symm
      simp [hne']
    · intro h; exact absurd (Finset.mem_univ l) h
  rw [hMap, bilinearRank_mapModes_eq_of_leftInv 1 1 (Matrix.transpose J) (Matrix.transpose J) 1 1
    (Matrix.one_mul (1 : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) F))
    (by
      calc
        Matrix.transpose J * Matrix.transpose J = Matrix.transpose (J * J) :=
          (Matrix.transpose_mul J J).symm
        _ = Matrix.transpose (1 : Matrix (Fin n) (Fin n) F) := by rw [hJJ]
        _ = 1 := Matrix.transpose_one)
    (Matrix.one_mul (1 : Matrix (Fin n) (Fin n) F))
    (subspaceMatVecTensor (hankBasis F n))]

/-- Every infinite field contains `k` pairwise distinct elements for Vandermonde interpolation. -/
theorem exists_injective_fin_of_infinite (F : Type*) [Infinite F] (k : Nat) :
    ∃ pts : Fin k → F, Function.Injective pts := by
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq F k
  refine ⟨fun i => (s.equivFin.symm (i.cast hs.symm)).1, ?_⟩
  intro i j hij
  have hsub : s.equivFin.symm (i.cast hs.symm) = s.equivFin.symm (j.cast hs.symm) :=
    Subtype.ext hij
  have hcast : i.cast hs.symm = j.cast hs.symm := s.equivFin.symm.injective hsub
  exact Fin.ext (Fin.mk.inj hcast)

/-- Degree-`(n-1)` polynomial multiplication has bilinear rank `≤ 2n - 1` whenever `F` possesses
`2n - 1` distinct evaluation points (`BT88`/`Matrix.det_vandermonde_ne_zero_iff`). -/
theorem polyMulTensor_rank_le_of_pts {F : Type*} [Field F] {n : Nat} (hn : 1 ≤ n)
    (hpts : ∃ pts : Fin (2 * n - 1) → F, Function.Injective pts) :
    bilinearRank (polyMulTensor F n) ≤ 2 * n - 1 := by
  obtain ⟨pts, hinj⟩ := hpts
  let V := Matrix.vandermonde pts
  have hVdet : V.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hinj
  let Vinv := V⁻¹
  have hVV : Vinv * V = 1 := Matrix.nonsing_inv_mul V hVdet.isUnit
  rw [bilinearRank_le_iff]
  refine ⟨⟨
    (fun t i => pts t ^ i.val),
    (fun t j => pts t ^ j.val),
    (fun t l => Vinv l t),
    fun i j l => ?_⟩⟩
  let k₀ : Fin (2 * n - 1) := ⟨i.val + j.val, by omega⟩
  have hSum : (∑ t : Fin (2 * n - 1), pts t ^ i.val * pts t ^ j.val * Vinv l t) =
      (Vinv * V) l k₀ := by
    simp only [Matrix.mul_apply, V, Matrix.vandermonde_apply, k₀]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← pow_add, mul_comm]
  rw [hSum, hVV, Matrix.one_apply, polyMulTensor]
  have hk_iff : l = k₀ ↔ i.val + j.val = l.val := by
    simp only [Fin.ext_iff, k₀]; constructor <;> intro h <;> exact h.symm
  by_cases h : l = k₀
  · simp [h, hk_iff.mp h]
  · simp [h, mt hk_iff.mpr h]

/-- Transposing `(i, j, l) ↦ (l, j, i)` converts a `polyMulTensor F n` decomposition directly
into a `subspaceMatVecTensor (hankBasis F n)` decomposition (`Toep`/`Hank` via interpolation). -/
theorem hankMatVec_rank_le_polyMul_rank {F : Type*} [CommSemiring F] (n : Nat) :
    bilinearRank (subspaceMatVecTensor (hankBasis F n)) ≤ bilinearRank (polyMulTensor F n) := by
  have hr : HasBilinearDecomp (polyMulTensor F n) (bilinearRank (polyMulTensor F n)) :=
    (bilinearRank_le_iff _).mp le_rfl
  obtain ⟨D⟩ := hr
  rw [bilinearRank_le_iff]
  refine ⟨⟨D.right, D.mid, D.left, fun l j i => ?_⟩⟩
  calc
    subspaceMatVecTensor (hankBasis F n) l j i = polyMulTensor F n i j l := rfl
    _ = ∑ t, D.left t i * D.mid t j * D.right t l := D.decomp i j l
    _ = ∑ t, D.right t l * D.mid t j * D.left t i := by
      refine Finset.sum_congr rfl fun t _ => by ring

-- Geometric sum identity: `z ^ m = 1` with `z ≠ 1` gives `∑ k : Fin m, z^k = 0`.
private theorem geom_sum_eq_zero_of_pow_eq_one {F : Type*} [Field F] {m : Nat} (hm : 1 ≤ m)
    {z : F} (hzm : z ^ m = 1) (hzne : z ≠ 1) :
    (∑ k : Fin m, z ^ k.val) = 0 := by
  have htel : (∑ k : Fin m, z ^ k.val) * (z - 1) = 0 := by
    calc
      (∑ k : Fin m, z ^ k.val) * (z - 1) =
          (∑ k : Fin m, z ^ (k.val + 1)) - ∑ k : Fin m, z ^ k.val := by
        rw [mul_sub, mul_one, Finset.sum_mul]
        refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun k _ => ?_) rfl
        rw [pow_succ]
      _ = z ^ m - 1 := by
        clear hzm hzne
        induction m with
        | zero => omega
        | succ m' ih =>
          rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]
          cases m' with
          | zero => simp
          | succ m'' =>
            have hk' := ih (Nat.succ_pos m'')
            calc
              (∑ x : Fin (m'' + 1), z ^ (x.val + 1)) + z ^ (m'' + 1 + 1) -
                  ((∑ x : Fin (m'' + 1), z ^ x.val) + z ^ (m'' + 1))
                  = ((∑ x : Fin (m'' + 1), z ^ (x.val + 1)) - ∑ x : Fin (m'' + 1), z ^ x.val) +
                    (z ^ (m'' + 1 + 1) - z ^ (m'' + 1)) := by ring
              _ = (z ^ (m'' + 1) - 1) + (z ^ (m'' + 1 + 1) - z ^ (m'' + 1)) := by rw [hk']
              _ = z ^ (m'' + 1 + 1) - 1 := by ring
      _ = 0 := by rw [hzm, sub_self]
  exact (mul_eq_zero.mp htel).resolve_right (sub_ne_zero.mpr hzne)

-- Shared inverse-DFT orthogonality identity `∑ k, (m⁻¹ * (ω⁻¹)^(r*k)) * ω^(k*c) = δ_{r, c}`.
private theorem idft_mul_dft_entry {F : Type*} [Field F] {m : Nat} (hm : 1 ≤ m)
    {ω : F} (hωm : ω ^ m = 1) (hωp : ∀ k : ℕ, 0 < k → k < m → ω ^ k ≠ 1)
    (hm0 : (m : F) ≠ 0) (r c : Fin m) :
    (∑ k : Fin m, ((m : F)⁻¹ * (ω⁻¹) ^ (r.val * k.val)) * ω ^ (k.val * c.val)) =
      if r = c then 1 else 0 := by
  have hω0 : ω ≠ 0 := fun h => one_ne_zero (by rw [← hωm, h, zero_pow (by omega)])
  simp only [mul_assoc, ← Finset.mul_sum]
  have hprod : ∀ k : Fin m, (ω⁻¹) ^ (r.val * k.val) * ω ^ (k.val * c.val) =
      ((ω⁻¹) ^ r.val * ω ^ c.val) ^ k.val := by
    intro k; rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm k.val c.val]
  simp_rw [hprod]
  let z : F := (ω⁻¹) ^ r.val * ω ^ c.val
  have hzm : z ^ m = 1 := by
    dsimp [z]
    rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm r.val m,
      Nat.mul_comm c.val m, pow_mul, pow_mul, inv_pow, hωm, inv_one, one_pow, one_pow, one_mul]
  by_cases hrc : r = c
  · subst hrc
    have hz1 : z = 1 := by dsimp [z]; rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hω0)]
    have hsum1 : (∑ k : Fin m, z ^ k.val) = (m : F) := by simp [hz1]
    change (m : F)⁻¹ * (∑ k : Fin m, z ^ k.val) = if r = r then 1 else 0
    rw [hsum1, inv_mul_cancel₀ hm0]
    simp
  · have hz_ne1 : z ≠ 1 := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hrc) with hlt | hgt
      · have hdz : z = ω ^ (c.val - r.val) := by
          have hc : c.val = r.val + (c.val - r.val) := (Nat.add_sub_cancel' hlt.le).symm
          calc
            (ω⁻¹) ^ r.val * ω ^ c.val = (ω⁻¹) ^ r.val * ω ^ (r.val + (c.val - r.val)) := by
              rw [← hc]
            _ = ((ω⁻¹) ^ r.val * ω ^ r.val) * ω ^ (c.val - r.val) := by rw [pow_add]; ring
            _ = ω ^ (c.val - r.val) := by
              rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hω0), one_mul]
        rw [hdz]
        exact hωp (c.val - r.val) (Nat.sub_pos_of_lt hlt) (by omega)
      · have hdz : z = (ω ^ (r.val - c.val))⁻¹ := by
          have hr : r.val = c.val + (r.val - c.val) := (Nat.add_sub_cancel' hgt.le).symm
          calc
            (ω⁻¹) ^ r.val * ω ^ c.val = (ω⁻¹) ^ (c.val + (r.val - c.val)) * ω ^ c.val := by
              rw [← hr]
            _ = ((ω⁻¹) ^ c.val * ω ^ c.val) * (ω⁻¹) ^ (r.val - c.val) := by rw [pow_add]; ring
            _ = (ω ^ (r.val - c.val))⁻¹ := by
              rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hω0), one_mul, inv_pow]
        rw [hdz]
        intro hinv
        exact hωp (r.val - c.val) (Nat.sub_pos_of_lt hgt) (by omega) (inv_eq_one.mp hinv)
    have hsum0 := geom_sum_eq_zero_of_pow_eq_one hm hzm hz_ne1
    change (m : F)⁻¹ * (∑ k : Fin m, z ^ k.val) = if r = c then 1 else 0
    rw [hsum0, mul_zero]
    simp [hrc]

-- Helper reducing `ω ^ (k * e)` to `ω ^ (k * (e % m))` when `ω ^ m = 1`.
private theorem pow_mul_mod_eq {F : Type*} [Monoid F] {m : Nat} {ω : F} (hωm : ω ^ m = 1)
    (k e : Nat) : ω ^ (k * e) = ω ^ (k * (e % m)) := by
  have hdiv : e = m * (e / m) + e % m := (Nat.div_add_mod e m).symm
  conv_lhs => rw [hdiv, Nat.mul_add, pow_add]
  have hq : ω ^ (k * (m * (e / m))) = 1 := by
    rw [Nat.mul_left_comm, pow_mul, hωm, one_pow]
  rw [hq, one_mul]

/-- Zero-mode DFT elimination in `Circ_{2n}` (`Section 9`, `2n`-th PRU `ω`, `(2n : F) ≠ 0`):
`bilinearRank (subspaceMatVecTensor (toepBasis F n)) ≤ 2 * n - 1`. -/
theorem toepMatVec_rank_le_of_circ2n {F : Type*} [Field F] {n : Nat} (hn : 1 ≤ n)
    {ω : F} (hωn : ω ^ (2 * n) = 1) (hωp : ∀ k : ℕ, 0 < k → k < 2 * n → ω ^ k ≠ 1)
    (hn0 : ((2 * n : Nat) : F) ≠ 0) :
    bilinearRank (subspaceMatVecTensor (toepBasis F n)) ≤ 2 * n - 1 := by
  rw [bilinearRank_le_iff]
  let leftD : Fin (2 * n - 1) → Fin (2 * n - 1) → F :=
    fun t l => ω ^ ((t.val + 1) * l.val) - ω ^ ((t.val + 1) * (2 * n - 1))
  let midD : Fin (2 * n - 1) → Fin n → F := fun t j => ω ^ ((t.val + 1) * j.val)
  let rightD : Fin (2 * n - 1) → Fin n → F :=
    fun t i => ((2 * n : Nat) : F)⁻¹ * (ω⁻¹) ^ ((n - 1 + i.val) * (t.val + 1))
  refine ⟨⟨leftD, midD, rightD, fun l j i => ?_⟩⟩
  let fullSum : Fin (2 * n) → F := fun k =>
    (ω ^ (k.val * l.val) - ω ^ (k.val * (2 * n - 1))) * ω ^ (k.val * j.val) *
      (((2 * n : Nat) : F)⁻¹ * (ω⁻¹) ^ ((n - 1 + i.val) * k.val))
  have hNat : 2 * n = (2 * n - 1) + 1 := by omega
  have hCast : (∑ t : Fin (2 * n - 1), leftD t l * midD t j * rightD t i) =
      ∑ k : Fin (2 * n), fullSum k := by
    let g : Fin ((2 * n - 1) + 1) → F := fun k => fullSum (k.cast hNat.symm)
    have hZero : g 0 = 0 := by simp [g, fullSum]
    have hRest : (∑ t : Fin (2 * n - 1), leftD t l * midD t j * rightD t i) =
        ∑ t : Fin (2 * n - 1), g t.succ := by
      refine Finset.sum_congr rfl fun t _ => ?_
      simp [g, fullSum, leftD, midD, rightD]
    rw [hRest, ← zero_add (∑ t : Fin (2 * n - 1), g t.succ), ← hZero,
      ← Fin.sum_univ_succ g]
    exact (Fintype.sum_equiv (Fin.castOrderIso hNat.symm).toEquiv _ _ fun _ => rfl)
  rw [hCast]
  let r : Fin (2 * n) := ⟨n - 1 + i.val, by omega⟩
  let c₁ : Fin (2 * n) := ⟨(l.val + j.val) % (2 * n), Nat.mod_lt _ (by omega)⟩
  let c₂ : Fin (2 * n) := ⟨(2 * n - 1 + j.val) % (2 * n), Nat.mod_lt _ (by omega)⟩
  have hDecomp : (∑ k : Fin (2 * n), fullSum k) =
      (∑ k : Fin (2 * n), ((2 * n : Nat) : F)⁻¹ * (ω⁻¹) ^ (r.val * k.val) *
        ω ^ (k.val * c₁.val)) -
      (∑ k : Fin (2 * n), ((2 * n : Nat) : F)⁻¹ * (ω⁻¹) ^ (r.val * k.val) *
        ω ^ (k.val * c₂.val)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp [fullSum, r, c₁, c₂]
    rw [← pow_mul_mod_eq hωn k.val (l.val + j.val),
      ← pow_mul_mod_eq hωn k.val (2 * n - 1 + j.val), Nat.mul_add, Nat.mul_add,
      pow_add, pow_add]
    ring
  rw [hDecomp,
    idft_mul_dft_entry (by omega) hωn hωp hn0 r c₁,
    idft_mul_dft_entry (by omega) hωn hωp hn0 r c₂]
  have hi_lt : i.val < n := i.isLt
  have hj_lt : j.val < n := j.isLt
  have hl_lt : l.val < 2 * n - 1 := l.isLt
  have hNe2 : r ≠ c₂ := by
    intro heq
    have hval := congrArg Fin.val heq
    dsimp [r, c₂] at hval
    rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
    · have hmod : (2 * n - 1 + j.val) % (2 * n) = 2 * n - 1 := by
        rw [hj0, add_zero]
        exact Nat.mod_eq_of_lt (by omega)
      omega
    · have hmod : (2 * n - 1 + j.val) % (2 * n) = j.val - 1 := by
        have h1 : 2 * n - 1 + j.val = (j.val - 1) + 2 * n * 1 := by omega
        rw [h1, Nat.add_mul_mod_self_left]
        exact Nat.mod_eq_of_lt (by omega)
      omega
  have hIff1 : r = c₁ ↔ i.val + (n - 1) = l.val + j.val := by
    rw [Fin.ext_iff]
    dsimp only [r, c₁]
    by_cases hlt : l.val + j.val < 2 * n
    · rw [Nat.mod_eq_of_lt hlt]
      omega
    · have hmod : (l.val + j.val) % (2 * n) = l.val + j.val - 2 * n := by
        have h1 : l.val + j.val = (l.val + j.val - 2 * n) + 2 * n * 1 := by omega
        rw [h1, Nat.add_mul_mod_self_left]
        rw [← h1]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      constructor <;> intro h <;> omega
  simp only [hNe2, ↓reduceIte, sub_zero, subspaceMatVecTensor, toepBasis]
  by_cases hc : r = c₁
  · simp [hc, hIff1.mp hc]
  · simp [hc, mt hIff1.mpr hc]

/-- **Theorem 9.1 (Toeplitz Matrix–Vector Rank via Interpolation):**
Over any field `F` with `1 ≤ n` and `2n - 1` distinct points,
`bilinearRank (subspaceMatVecTensor (toepBasis F n)) = 2 * n - 1`. -/
theorem thm9_1_toep_rank_eq {F : Type*} [Field F] {n : Nat} (hn : 1 ≤ n)
    (hpts : ∃ pts : Fin (2 * n - 1) → F, Function.Injective pts) :
    bilinearRank (subspaceMatVecTensor (toepBasis F n)) = 2 * n - 1 := by
  apply le_antisymm
  · rw [← hankMatVec_rank_eq_toepMatVec_rank]
    exact (hankMatVec_rank_le_polyMul_rank n).trans (polyMulTensor_rank_le_of_pts hn hpts)
  · exact prop3_2_rank_ge_of_linearIndependent (toepBasis F n) (toepBasis_linearIndependent n)

/-- **Theorem 9.1 (Toeplitz Rank over Infinite Fields):**
Over any infinite field `F` (`1 ≤ n`), `bilinearRank (subspaceMatVecTensor (toepBasis F n)) = 2 * n - 1`. -/
theorem thm9_1_toep_rank_eq_of_infinite {F : Type*} [Field F] [Infinite F] {n : Nat}
    (hn : 1 ≤ n) :
    bilinearRank (subspaceMatVecTensor (toepBasis F n)) = 2 * n - 1 :=
  thm9_1_toep_rank_eq hn (exists_injective_fin_of_infinite F (2 * n - 1))

/-- **Theorem 9.1 (Toeplitz Rank via `Circ_{2n}` DFT):**
Whenever `F` has a primitive `(2n)`-th root of unity and `(2n : F) ≠ 0` (`1 ≤ n`),
`bilinearRank (subspaceMatVecTensor (toepBasis F n)) = 2 * n - 1`. -/
theorem thm9_1_toep_rank_eq_of_circ2n {F : Type*} [Field F] {n : Nat} (hn : 1 ≤ n)
    {ω : F} (hωn : ω ^ (2 * n) = 1) (hωp : ∀ k : ℕ, 0 < k → k < 2 * n → ω ^ k ≠ 1)
    (hn0 : ((2 * n : Nat) : F) ≠ 0) :
    bilinearRank (subspaceMatVecTensor (toepBasis F n)) = 2 * n - 1 :=
  le_antisymm (toepMatVec_rank_le_of_circ2n hn hωn hωp hn0)
    (prop3_2_rank_ge_of_linearIndependent (toepBasis F n) (toepBasis_linearIndependent n))

/-- **Corollary 10.1 (Hankel Matrix–Vector Rank):**
Under the same hypothesis (`2n - 1` distinct points),
`bilinearRank (subspaceMatVecTensor (hankBasis F n)) = 2 * n - 1`. -/
theorem cor10_1_hank_rank_eq {F : Type*} [Field F] {n : Nat} (hn : 1 ≤ n)
    (hpts : ∃ pts : Fin (2 * n - 1) → F, Function.Injective pts) :
    bilinearRank (subspaceMatVecTensor (hankBasis F n)) = 2 * n - 1 := by
  rw [hankMatVec_rank_eq_toepMatVec_rank]
  exact thm9_1_toep_rank_eq hn hpts

/-- **Corollary 10.1 (Hankel Rank over Infinite Fields):**
Over any infinite field `F` (`1 ≤ n`), `bilinearRank (subspaceMatVecTensor (hankBasis F n)) = 2 * n - 1`. -/
theorem cor10_1_hank_rank_eq_of_infinite {F : Type*} [Field F] [Infinite F] {n : Nat}
    (hn : 1 ≤ n) :
    bilinearRank (subspaceMatVecTensor (hankBasis F n)) = 2 * n - 1 :=
  cor10_1_hank_rank_eq hn (exists_injective_fin_of_infinite F (2 * n - 1))

/-! ## Section 11: Triangular Toeplitz Complexity (`0`-BB Inline Slice Drop) -/

-- Helper proving any upper-unitriangular `n × n` matrix has full matrix rank `n`.
private theorem upperUnitri_rank_eq {F : Type*} [Field F] {n : Nat}
    (A : Matrix (Fin n) (Fin n) F)
    (hUT : ∀ a b : Fin n, b.val ≤ a.val → A a b = if a.val = b.val then 1 else 0) :
    A.rank = n := by
  have hInj : Function.Injective A.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have hmv : A.mulVec v = 0 := hv
    have hInd : ∀ k : Nat, ∀ a : Fin n, n - 1 - a.val ≤ k → v a = 0 := by
      intro k
      induction k with
      | zero =>
        intro a ha
        have hRow := congrFun hmv a
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hRow
        rw [Finset.sum_eq_single a] at hRow
        · have haa : A a a = 1 := by simpa using hUT a a (le_refl a.val)
          simpa [haa] using hRow
        · intro b _ hne
          have hb_lt : b.val ≤ a.val := by omega
          have hne_val : a.val ≠ b.val := fun h => hne (Fin.ext h.symm)
          have h0 : A a b = 0 := by simpa [hne_val] using hUT a b hb_lt
          simp [h0]
        · intro ha'; exact absurd (Finset.mem_univ a) ha'
      | succ k' ih =>
        intro a ha
        have hRow := congrFun hmv a
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hRow
        rw [Finset.sum_eq_single a] at hRow
        · have haa : A a a = 1 := by simpa using hUT a a (le_refl a.val)
          simpa [haa] using hRow
        · intro b _ hne
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
          · have h0 : A a b = 0 := by
              have hne_val : a.val ≠ b.val := fun h => hne (Fin.ext h.symm)
              simpa [hne_val] using hUT a b hlt.le
            simp [h0]
          · have hvb : v b = 0 := ih b (by omega)
            simp [hvb]
        · intro ha'; exact absurd (Finset.mem_univ a) ha'
    funext a
    exact hInd (n - 1) a (by omega)
  calc
    A.rank = Module.finrank F (LinearMap.range A.mulVecLin) := rfl
    _ = Module.finrank F (Fin n → F) := LinearMap.finrank_range_of_inj hInj
    _ = n := Module.finrank_fin_fun F

-- Inductive slice-drop proof that `s + n ≤ r` whenever `s + 1` slices agree with nilpotent shifts
-- `N^s, ..., N^0` above diagonal offset `s` (`HK71.alder_strassen_slice_drop`).
private theorem slice_drop_upperTri {F : Type*} [Field F] {n : Nat} :
    ∀ (s r : Nat) (_hs : s < n) (S : Fin (s + 1) → Matrix (Fin n) (Fin n) F),
      HasMatrixFamilyRank S r →
      (∀ (l : Fin (s + 1)) (a b : Fin n), b.val ≤ a.val + s →
        S l a b = if a.val + s = b.val + l.val then 1 else 0) →
      s + n ≤ r := by
  intro s
  induction s with
  | zero =>
    intro r hs S hRank hInv
    have hUpper : ∀ a b : Fin n, b.val ≤ a.val → S 0 a b = if a.val = b.val then 1 else 0 := by
      intro a b hab
      simpa using hInv 0 a b hab
    have hSum : (∑ l : Fin 1, (1 : F) • S l) = S 0 := by simp
    have hRkLe : (S 0).rank ≤ r := by
      have hBnd := (rank_ge_row_col_space_dim S hRank).2 (fun _ => 1)
      simpa [hSum] using hBnd
    rw [upperUnitri_rank_eq (S 0) hUpper] at hRkLe
    omega
  | succ s' ih =>
    intro r hs S hRank hInv
    have hS0 : S 0 ≠ 0 := by
      intro h0
      have hent := congrFun (congrFun h0 ⟨0, by omega⟩) ⟨s' + 1, hs⟩
      have hval := hInv 0 ⟨0, by omega⟩ ⟨s' + 1, hs⟩ (by simp)
      simp only [Fin.val_zero, zero_add, add_zero, ↓reduceIte, Matrix.zero_apply] at hval hent
      rw [hent] at hval
      exact one_ne_zero hval.symm
    obtain ⟨hr1, c, hNext⟩ := alder_strassen_slice_drop S hS0 hRank
    have hNextInv : ∀ (l : Fin (s' + 1)) (a b : Fin n), b.val ≤ a.val + s' →
        (S l.succ - c l • S 0) a b = if a.val + s' = b.val + l.val then 1 else 0 := by
      intro l a b hab
      have h1 := hInv l.succ a b (by omega)
      have h0 := hInv 0 a b (by omega)
      have h0zero : a.val + (s' + 1) ≠ b.val := by omega
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Fin.val_succ, Fin.val_zero,
        add_zero] at h1 h0 ⊢
      rw [h1, h0]
      simp only [h0zero, ↓reduceIte, mul_zero, sub_zero]
      have hiff : a.val + (s' + 1) = b.val + (l.val + 1) ↔ a.val + s' = b.val + l.val := by omega
      by_cases h : a.val + s' = b.val + l.val
      · simp [h, hiff.mpr h]
      · simp [h, mt hiff.mp h]
    have hIH := ih (r - 1) (by omega) (fun l => S l.succ - c l • S 0) hNext hNextInv
    omega

/-- **Theorem 11.1 Lower Bound (Unconditional `0`-BB Slice Drop):**
Over EVERY field `F` and for every `1 ≤ n`, triangular Toeplitz matrix–vector multiplication
(`polyModBinomTensor F n 0`, identically `Toep_n^Δ`) has bilinear rank `≥ 2n - 1`. -/
theorem toepUpperTri_rank_ge {F : Type*} [Field F] {n : Nat} (hn : 1 ≤ n) :
    2 * n - 1 ≤ bilinearRank (polyModBinomTensor F n 0) := by
  let r := bilinearRank (polyModBinomTensor F n 0)
  have hFam : HasMatrixFamilyRank (leftSlice (polyModBinomTensor F n 0)) r :=
    (bilinearRank_le_iff _).mp le_rfl
  let s := n - 1
  have hs : s < n := by omega
  have hCard : s + 1 = n := by omega
  let perm : Fin (s + 1) → Fin n := fun l => ⟨s - l.val, by omega⟩
  let S : Fin (s + 1) → Matrix (Fin n) (Fin n) F :=
    fun l => leftSlice (polyModBinomTensor F n 0) (perm l)
  have hSFam : HasMatrixFamilyRank S r := by
    rw [hasMatrixFamilyRank_iff] at hFam ⊢
    obtain ⟨u, v, c, hc⟩ := hFam
    exact ⟨u, v, fun l t => c (perm l) t, fun l => hc (perm l)⟩
  have hInv : ∀ (l : Fin (s + 1)) (a b : Fin n), b.val ≤ a.val + s →
      S l a b = if a.val + s = b.val + l.val then 1 else 0 := by
    intro l a b hab
    simp only [S, leftSlice, polyModBinomTensor, perm]
    have hiff : (perm l).val + a.val = b.val ↔ a.val + s = b.val + l.val := by
      simp only [perm]; omega
    by_cases hlt : (s - l.val) + a.val < n
    · simp only [hlt, ↓reduceIte]
      have hiff' : b.val = (s - l.val) + a.val ↔ a.val + s = b.val + l.val := by omega
      by_cases h : a.val + s = b.val + l.val
      · simp [h, hiff'.mpr h]
      · simp [h, mt hiff'.mp h]
    · have hneq : a.val + s ≠ b.val + l.val := by omega
      simp [hlt, hneq]
  have hBnd := slice_drop_upperTri s r hs S hSFam hInv
  omega

/-- **Theorem 11.1 (Triangular Toeplitz Rank):**
Whenever `F` has `2n - 1` distinct points (`1 ≤ n`),
`bilinearRank (polyModBinomTensor F n 0) = 2 * n - 1`. -/
theorem thm11_1_toepTri_rank_eq {F : Type*} [Field F] {n : Nat} (hn : 1 ≤ n)
    (hpts : ∃ pts : Fin (2 * n - 1) → F, Function.Injective pts) :
    bilinearRank (polyModBinomTensor F n 0) = 2 * n - 1 := by
  apply le_antisymm _ (toepUpperTri_rank_ge hn)
  let Pi : Matrix (Fin n) (Fin (2 * n - 1)) F := fun i l => if i.val = l.val then 1 else 0
  have hMap : polyModBinomTensor F n 0 = mapModes 1 1 Pi (polyMulTensor F n) := by
    ext l j i
    simp only [mapModes, Matrix.one_apply, polyModBinomTensor, polyMulTensor, Pi]
    rw [Finset.sum_eq_single l, Finset.sum_eq_single j]
    · simp only [↓reduceIte, one_mul, mul_one]
      let k₀ : Fin (2 * n - 1) := ⟨l.val + j.val, by omega⟩
      have hk_eq : (∑ k : Fin (2 * n - 1), (if i.val = k.val then (1 : F) else 0) *
            (if l.val + j.val = k.val then 1 else 0)) =
          if i.val = l.val + j.val then 1 else 0 := by
        rw [Finset.sum_eq_single k₀]
        · simp [k₀]
        · intro k _ hne
          have hneq : l.val + j.val ≠ k.val := fun h => hne (Fin.ext (by simp [k₀, h]))
          simp [hneq]
        · intro h; exact absurd (Finset.mem_univ k₀) h
      rw [hk_eq]
      by_cases hlt : l.val + j.val < n
      · simp [hlt]
      · have hne : i.val ≠ l.val + j.val := by omega
        simp [hlt, hne]
    · intro j' _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ j) h
    · intro l' _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ l) h
  rw [hMap]
  exact (bilinearRank_mapModes_le 1 1 Pi (polyMulTensor F n)).trans
    (polyMulTensor_rank_le_of_pts hn hpts)

/-- **Theorem 11.1 (Triangular Toeplitz Rank over Infinite Fields):**
Over any infinite field `F` (`1 ≤ n`), `bilinearRank (polyModBinomTensor F n 0) = 2 * n - 1`. -/
theorem thm11_1_toepTri_rank_eq_of_infinite {F : Type*} [Field F] [Infinite F] {n : Nat}
    (hn : 1 ≤ n) :
    bilinearRank (polyModBinomTensor F n 0) = 2 * n - 1 :=
  thm11_1_toepTri_rank_eq hn (exists_injective_fin_of_infinite F (2 * n - 1))

/-- **Proposition 8.1 (`f = 0` Guard) / `n = 2` Triangular Toeplitz:**
Over EVERY field `F` (including `ZMod 2`), `bilinearRank (polyModBinomTensor F 2 0) = 3` (`≠ 2`). -/
theorem prop8_1_fZero_rank_three_at_two {F : Type*} [Field F] :
    bilinearRank (polyModBinomTensor F 2 0) = 3 := by
  apply le_antisymm
  · rw [bilinearRank_le_iff]
    refine ⟨⟨
      ![![1, 0], ![1, 0], ![0, 1]],
      ![![1, 0], ![0, 1], ![1, 0]],
      ![![1, 0], ![0, 1], ![0, 1]],
      fun i j k => ?_⟩⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
    · simp [polyModBinomTensor, Fin.sum_univ_three]
  · exact toepUpperTri_rank_ge (F := F) (n := 2) (by omega)

/-! ## Section 12 (`[YeLim16-E2]`): Toeplitz + Hankel Complexity (`4n - 4`) -/

/-- `(4n - 4)`-element basis for `Toep_n + Hank_n` (`2 ≤ n`), combining all `2n - 1` Toeplitz
basis matrices with the `2n - 3` Hankel basis matrices `hankBasis F n k` (`k ≥ 2`). -/
def toepPlusHankBasis (F : Type*) [CommSemiring F] (n : Nat) :
    Fin (4 * n - 4) → Matrix (Fin n) (Fin n) F :=
  fun l =>
    if h : l.val < 2 * n - 1 then toepBasis F n ⟨l.val, h⟩
    else hankBasis F n ⟨(l.val - (2 * n - 1)) + 2, by omega⟩

/-- Structural lemma on `Toep_n ∩ Hank_n`: for `2 ≤ n`, any matrix `M` that is simultaneously
Toeplitz and Hankel satisfies the 2-parameter checkerboard law
`M i j = if (i + j) % 2 = 0 then h 0 else h 1`. -/
theorem toepHankInter_eq_checkerboard {F : Type*} [CommRing F] {n : Nat} (hn : 2 ≤ n)
    (t h : Fin (2 * n - 1) → F)
    (heq : ∀ i j : Fin n,
      t ⟨n - 1 + i.val - j.val, by omega⟩ = h ⟨i.val + j.val, by omega⟩) :
    ∀ i j : Fin n,
      h ⟨i.val + j.val, by omega⟩ =
        if (i.val + j.val) % 2 = 0 then h ⟨0, by omega⟩ else h ⟨1, by omega⟩ := by
  have hStep : ∀ s : Nat, (hs : s < 2 * n - 1) →
      h ⟨s, hs⟩ = if s % 2 = 0 then h ⟨0, by omega⟩ else h ⟨1, by omega⟩ := by
    intro s
    induction s using Nat.strongRecOn with
    | ind s ih =>
      intro hs
      rcases eq_or_lt_of_le (Nat.zero_le s) with rfl | hpos
      · simp
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with h1 | hge2
      · subst h1; simp
      · have hMod : s % 2 = (s - 2) % 2 := by omega
        rw [hMod, ← ih (s - 2) (by omega) (by omega)]
        by_cases hsn : s < n
        · have h10 := heq ⟨1, by omega⟩ ⟨s - 1, by omega⟩
          have hIdx1 : (⟨n - 1 + 1 - (s - 1), by omega⟩ : Fin (2 * n - 1)) =
              ⟨n - 1 + 0 - (s - 2), by omega⟩ := Fin.ext (by dsimp; omega)
          have hIdx2 : (⟨1 + (s - 1), by omega⟩ : Fin (2 * n - 1)) = ⟨s, hs⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hIdx1, hIdx2] at h10
          have h02 := heq ⟨0, by omega⟩ ⟨s - 2, by omega⟩
          have hIdx3 :
              (⟨n - 1 + (⟨0, by omega⟩ : Fin n).val - (⟨s - 2, by omega⟩ : Fin n).val,
                by omega⟩ : Fin (2 * n - 1)) = ⟨n - 1 + 0 - (s - 2), by omega⟩ :=
            Fin.ext (by dsimp)
          have hIdx4 :
              (⟨(⟨0, by omega⟩ : Fin n).val + (⟨s - 2, by omega⟩ : Fin n).val,
                by omega⟩ : Fin (2 * n - 1)) = ⟨s - 2, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hIdx3, hIdx4] at h02
          exact h10.symm.trans h02
        · have hs_ge : n ≤ s := Nat.le_of_not_lt hsn
          have e1 := heq ⟨s - (n - 1), by omega⟩ ⟨n - 1, by omega⟩
          have e2 := heq ⟨s - 1 - (n - 1), by omega⟩ ⟨n - 2, by omega⟩
          have hT : (⟨n - 1 + (s - (n - 1)) - (n - 1), by omega⟩ : Fin (2 * n - 1)) =
              ⟨n - 1 + (s - 1 - (n - 1)) - (n - 2), by omega⟩ := Fin.ext (by dsimp; omega)
          have hH1 : (⟨(s - (n - 1)) + (n - 1), by omega⟩ : Fin (2 * n - 1)) =
              ⟨s, hs⟩ := Fin.ext (by dsimp; omega)
          have hH2 : (⟨(s - 1 - (n - 1)) + (n - 2), by omega⟩ : Fin (2 * n - 1)) =
              ⟨s - 2, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hT, hH1] at e1
          rw [hH2] at e2
          exact e1.symm.trans e2
  intro i j
  have hi := i.isLt; have hj := j.isLt
  exact hStep (i.val + j.val) (by omega)

/-- Over every field `F` (`2 ≤ n`), the `4n - 4` family `toepPlusHankBasis F n` is
linearly independent. -/
theorem toepPlusHankBasis_linearIndependent {F : Type*} [Field F] {n : Nat} (hn : 2 ≤ n) :
    LinearIndependent F (toepPlusHankBasis F n) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg l
  let t : Fin (2 * n - 1) → F := fun k => g ⟨k.val, by omega⟩
  let h : Fin (2 * n - 1) → F := fun k =>
    if hk : k.val < 2 then 0 else - g ⟨2 * n - 1 + (k.val - 2), by omega⟩
  have heq : ∀ i j : Fin n,
      t ⟨n - 1 + i.val - j.val, by omega⟩ = h ⟨i.val + j.val, by omega⟩ := by
    intro i j
    have hi := i.isLt; have hj := j.isLt
    have hij := congrFun (congrFun hg i) j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hij
    have hSplit :
        (∑ k : Fin (4 * n - 4), g k * toepPlusHankBasis F n k i j) =
        (∑ k : Fin (2 * n - 1), t k * toepBasis F n k i j) +
        (∑ k : Fin (2 * n - 1), (-h k) * hankBasis F n k i j) := by
      have hNat : 4 * n - 4 = (2 * n - 1) + (2 * n - 3) := by omega
      have hLeft : (∑ k : Fin (4 * n - 4), g k * toepPlusHankBasis F n k i j) =
          (∑ k : Fin (2 * n - 1), t k * toepBasis F n k i j) +
          (∑ k : Fin (2 * n - 3), g ⟨2 * n - 1 + k.val, by omega⟩ *
            hankBasis F n ⟨k.val + 2, by omega⟩ i j) := by
        let f' : Fin ((2 * n - 1) + (2 * n - 3)) → F := fun k =>
          g (k.cast hNat.symm) * toepPlusHankBasis F n (k.cast hNat.symm) i j
        have hF : (∑ k : Fin (4 * n - 4), g k * toepPlusHankBasis F n k i j) =
            ∑ k : Fin ((2 * n - 1) + (2 * n - 3)), f' k :=
          Fintype.sum_equiv (Fin.castOrderIso hNat).toEquiv _ _ fun _ => rfl
        rw [hF, Fin.sum_univ_add]
        congr 1
        · refine Finset.sum_congr rfl fun k _ => ?_
          have hk := k.isLt
          have hBasis : toepPlusHankBasis F n ((Fin.castAdd (2 * n - 3) k).cast hNat.symm) =
              toepBasis F n k := by
            unfold toepPlusHankBasis
            split_ifs with hlt
            · exact congrArg (toepBasis F n) (Fin.ext (by dsimp))
            · exfalso; simp at hlt
          have htEq : g ((Fin.castAdd (2 * n - 3) k).cast hNat.symm) = t k :=
            congrArg g (Fin.ext (by dsimp))
          dsimp only [f']
          rw [hBasis, htEq]
        · refine Finset.sum_congr rfl fun k _ => ?_
          have hk := k.isLt
          have hBasis : toepPlusHankBasis F n ((Fin.natAdd (2 * n - 1) k).cast hNat.symm) =
              hankBasis F n ⟨k.val + 2, by omega⟩ := by
            unfold toepPlusHankBasis
            split_ifs with hlt
            · exfalso; simp at hlt
            · exact congrArg (hankBasis F n) (Fin.ext (by dsimp; omega))
          have hgEq : g ((Fin.natAdd (2 * n - 1) k).cast hNat.symm) =
              g ⟨2 * n - 1 + k.val, by omega⟩ :=
            congrArg g (Fin.ext (by dsimp))
          dsimp only [f']
          rw [hBasis, hgEq]
      have hRight : (∑ k : Fin (2 * n - 1), (-h k) * hankBasis F n k i j) =
          ∑ k : Fin (2 * n - 3), g ⟨2 * n - 1 + k.val, by omega⟩ *
            hankBasis F n ⟨k.val + 2, by omega⟩ i j := by
        have hNat2 : 2 * n - 1 = 2 + (2 * n - 3) := by omega
        let q : Fin (2 + (2 * n - 3)) → F := fun k =>
          (-h (k.cast hNat2.symm)) * hankBasis F n (k.cast hNat2.symm) i j
        have hQ : (∑ k : Fin (2 * n - 1), (-h k) * hankBasis F n k i j) =
            ∑ k : Fin (2 + (2 * n - 3)), q k :=
          Fintype.sum_equiv (Fin.castOrderIso hNat2).toEquiv _ _ fun _ => rfl
        rw [hQ, Fin.sum_univ_add]
        have h0 : (∑ k : Fin 2, q (Fin.castAdd (2 * n - 3) k)) = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          have hk := k.isLt
          have hVal : h ((Fin.castAdd (2 * n - 3) k).cast hNat2.symm) = 0 := by
            simp only [h]
            split_ifs with hlt
            · rfl
            · exfalso; simp at hlt; omega
          dsimp only [q]
          rw [hVal, neg_zero, zero_mul]
        rw [h0, zero_add]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hk := k.isLt
        have hVal : -h ((Fin.natAdd 2 k).cast hNat2.symm) = g ⟨2 * n - 1 + k.val, by omega⟩ := by
          dsimp [h]
          split_ifs with hlt
          · exfalso; simp at hlt; omega
          · rw [neg_neg]
            exact congrArg g (Fin.ext (by dsimp; omega))
        have hHank : hankBasis F n ((Fin.natAdd 2 k).cast hNat2.symm) =
            hankBasis F n ⟨k.val + 2, by omega⟩ :=
          congrArg (hankBasis F n) (Fin.ext (by dsimp; omega))
        dsimp only [q]
        rw [hVal, hHank]
      exact hLeft.trans (congrArg₂ (· + ·) rfl hRight.symm)
    rw [hSplit] at hij
    have hSumT : (∑ k : Fin (2 * n - 1), t k * toepBasis F n k i j) =
        t ⟨n - 1 + i.val - j.val, by omega⟩ := by
      rw [Finset.sum_eq_single ⟨n - 1 + i.val - j.val, by omega⟩]
      · simp [toepBasis]; omega
      · intro k _ hne
        have hk := k.isLt
        have hneq : i.val + (n - 1) ≠ k.val + j.val := by
          intro h1; apply hne; exact Fin.ext (by dsimp; omega)
        simp [toepBasis, hneq]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    have hSumH : (∑ k : Fin (2 * n - 1), (-h k) * hankBasis F n k i j) =
        -h ⟨i.val + j.val, by omega⟩ := by
      rw [Finset.sum_eq_single ⟨i.val + j.val, by omega⟩]
      · simp [hankBasis]
      · intro k _ hne
        have hneq : i.val + j.val ≠ k.val := fun h1 => hne (Fin.ext h1.symm)
        simp [hankBasis, hneq]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [hSumT, hSumH] at hij
    rw [← sub_eq_add_neg] at hij
    exact eq_of_sub_eq_zero hij
  have hCheck := toepHankInter_eq_checkerboard hn t h heq
  have hZeroH : ∀ k : Fin (2 * n - 1), h k = 0 := by
    intro k
    have hk_lt := k.isLt
    have h0 : h ⟨0, by omega⟩ = 0 := by simp [h]
    have h1 : h ⟨1, by omega⟩ = 0 := by simp [h]
    rcases Nat.lt_or_ge k.val n with hlt | hge
    · have hk := hCheck ⟨0, by omega⟩ ⟨k.val, hlt⟩
      simp only [zero_add] at hk
      have hk' : h k = if k.val % 2 = 0 then h ⟨0, by omega⟩ else h ⟨1, by omega⟩ := by
        simpa using hk
      rw [hk', h0, h1, ite_self]
    · have hk := hCheck ⟨n - 1, by omega⟩ ⟨k.val - (n - 1), by omega⟩
      have hsum : (⟨n - 1 + (k.val - (n - 1)), by omega⟩ : Fin (2 * n - 1)) = k :=
        Fin.ext (by dsimp; omega)
      rw [hsum, h0, h1, ite_self] at hk
      exact hk
  have hZeroT : ∀ k : Fin (2 * n - 1), t k = 0 := by
    intro k
    have hk_lt := k.isLt
    rcases Nat.lt_or_ge k.val n with hlt | hge
    · have h0 := heq ⟨0, by omega⟩ ⟨n - 1 - k.val, by omega⟩
      have hidx : (⟨n - 1 + 0 - (n - 1 - k.val), by omega⟩ : Fin (2 * n - 1)) = k :=
        Fin.ext (by dsimp; omega)
      rw [hidx, hZeroH] at h0
      exact h0
    · have h0 := heq ⟨k.val - (n - 1), by omega⟩ ⟨0, by omega⟩
      have hidx : (⟨n - 1 + (k.val - (n - 1)) - 0, by omega⟩ : Fin (2 * n - 1)) = k :=
        Fin.ext (by dsimp; omega)
      rw [hidx, hZeroH] at h0
      exact h0
  have hl_lt := l.isLt
  by_cases hl : l.val < 2 * n - 1
  · exact hZeroT ⟨l.val, hl⟩
  · have hk := hZeroH ⟨l.val - (2 * n - 1) + 2, by omega⟩
    have hVal : h ⟨l.val - (2 * n - 1) + 2, by omega⟩ = - g l := by
      dsimp [h]
      exact congrArg (fun x => -g x) (Fin.ext (by dsimp; omega))
    rw [hVal, neg_eq_zero] at hk
    exact hk

/-- **Erratum `[YeLim16-E2]` Exact Subspace Dimension:**
For `2 ≤ n` over every field `F`, `span (range (toepBasis F n) ∪ range (hankBasis F n))`
equals `span (range (toepPlusHankBasis F n))`, so its dimension is `4n - 4`. -/
theorem toepPlusHank_span_eq {F : Type*} [Field F] {n : Nat} (hn : 2 ≤ n) :
    Submodule.span F (Set.range (toepBasis F n) ∪ Set.range (hankBasis F n)) =
      Submodule.span F (Set.range (toepPlusHankBasis F n)) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro M (⟨l, rfl⟩ | ⟨l, rfl⟩)
    · apply Submodule.subset_span
      refine ⟨⟨l.val, by omega⟩, ?_⟩
      simp [toepPlusHankBasis, l.isLt]
    · by_cases hl2 : l.val < 2
      · let E_even : Matrix (Fin n) (Fin n) F :=
          ∑ k : Fin (2 * n - 1),
            (if (k.val + (n - 1)) % 2 = 0 then (1 : F) else 0) • toepBasis F n k
        let E_odd : Matrix (Fin n) (Fin n) F :=
          ∑ k : Fin (2 * n - 1),
            (if (k.val + (n - 1)) % 2 = 1 then (1 : F) else 0) • toepBasis F n k
        have hEvenMem : E_even ∈ Submodule.span F (Set.range (toepPlusHankBasis F n)) := by
          refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
          exact ⟨⟨k.val, by omega⟩, by simp [toepPlusHankBasis, k.isLt]⟩
        have hOddMem : E_odd ∈ Submodule.span F (Set.range (toepPlusHankBasis F n)) := by
          refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
          exact ⟨⟨k.val, by omega⟩, by simp [toepPlusHankBasis, k.isLt]⟩
        have hCheckEven : ∀ i j : Fin n,
            E_even i j = if (i.val + j.val) % 2 = 0 then 1 else 0 := by
          intro i j
          have hi := i.isLt; have hj := j.isLt
          simp only [E_even, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, toepBasis]
          rw [Finset.sum_eq_single ⟨n - 1 + i.val - j.val, by omega⟩]
          · have h1 : i.val + (n - 1) = (n - 1 + i.val - j.val) + j.val := by omega
            have hpar : (n - 1 + i.val - j.val + (n - 1)) % 2 = (i.val + j.val) % 2 := by omega
            simp [h1, hpar]
          · intro k _ hne
            have hk := k.isLt
            have hneq : i.val + (n - 1) ≠ k.val + j.val := fun h => hne (Fin.ext (by dsimp; omega))
            simp [hneq]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hCheckOdd : ∀ i j : Fin n,
            E_odd i j = if (i.val + j.val) % 2 = 1 then 1 else 0 := by
          intro i j
          have hi := i.isLt; have hj := j.isLt
          simp only [E_odd, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, toepBasis]
          rw [Finset.sum_eq_single ⟨n - 1 + i.val - j.val, by omega⟩]
          · have h1 : i.val + (n - 1) = (n - 1 + i.val - j.val) + j.val := by omega
            have hpar : (n - 1 + i.val - j.val + (n - 1)) % 2 = (i.val + j.val) % 2 := by omega
            simp [h1, hpar]
          · intro k _ hne
            have hk := k.isLt
            have hneq : i.val + (n - 1) ≠ k.val + j.val := fun h => hne (Fin.ext (by dsimp; omega))
            simp [hneq]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hTailMem : ∀ p : Nat, (hp : 2 ≤ p) → (hlt : p < 2 * n - 1) →
            hankBasis F n ⟨p, hlt⟩ ∈ Submodule.span F (Set.range (toepPlusHankBasis F n)) := by
          intro p hp hlt
          apply Submodule.subset_span
          refine ⟨⟨2 * n - 1 + (p - 2), by omega⟩, ?_⟩
          unfold toepPlusHankBasis
          split_ifs with hlt2
          · exfalso; simp at hlt2
          · exact congrArg (hankBasis F n) (Fin.ext (by dsimp; omega))
        rcases Nat.eq_zero_or_pos l.val with hl0 | hlpos
        · have hlEq : hankBasis F n l = E_even - ∑ k : Fin (2 * n - 1),
              (if 2 ≤ k.val ∧ k.val % 2 = 0 then (1 : F) else 0) • hankBasis F n k := by
            ext i j
            have hi := i.isLt; have hj := j.isLt
            rw [Matrix.sub_apply, hCheckEven]
            simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hankBasis]
            rw [Finset.sum_eq_single ⟨i.val + j.val, by omega⟩]
            · simp only [hl0, ↓reduceIte, mul_one]
              split_ifs <;> first | (exfalso; omega) | ring
            · intro k _ hne
              have hneq : i.val + j.val ≠ k.val := fun h => hne (Fin.ext h.symm)
              simp [hneq]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hlEq]
          refine Submodule.sub_mem _ hEvenMem (Submodule.sum_mem _ fun k _ => ?_)
          by_cases hk : 2 ≤ k.val ∧ k.val % 2 = 0
          · have hkSmul : (if 2 ≤ k.val ∧ k.val % 2 = 0 then (1 : F) else 0) • hankBasis F n k =
                hankBasis F n k := by simp [hk]
            rw [hkSmul]
            exact hTailMem k.val hk.1 k.isLt
          · have hkSmul : (if 2 ≤ k.val ∧ k.val % 2 = 0 then (1 : F) else 0) • hankBasis F n k =
                0 := by simp [hk]
            rw [hkSmul]
            exact Submodule.zero_mem _
        · have hl1 : l.val = 1 := by omega
          have hlEq : hankBasis F n l = E_odd - ∑ k : Fin (2 * n - 1),
              (if 2 ≤ k.val ∧ k.val % 2 = 1 then (1 : F) else 0) • hankBasis F n k := by
            ext i j
            have hi := i.isLt; have hj := j.isLt
            rw [Matrix.sub_apply, hCheckOdd]
            simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hankBasis]
            rw [Finset.sum_eq_single ⟨i.val + j.val, by omega⟩]
            · simp only [hl1, ↓reduceIte, mul_one]
              split_ifs <;> first | (exfalso; omega) | ring
            · intro k _ hne
              have hneq : i.val + j.val ≠ k.val := fun h => hne (Fin.ext h.symm)
              simp [hneq]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hlEq]
          refine Submodule.sub_mem _ hOddMem (Submodule.sum_mem _ fun k _ => ?_)
          by_cases hk : 2 ≤ k.val ∧ k.val % 2 = 1
          · have hkSmul : (if 2 ≤ k.val ∧ k.val % 2 = 1 then (1 : F) else 0) • hankBasis F n k =
                hankBasis F n k := by simp [hk]
            rw [hkSmul]
            exact hTailMem k.val hk.1 k.isLt
          · have hkSmul : (if 2 ≤ k.val ∧ k.val % 2 = 1 then (1 : F) else 0) • hankBasis F n k =
                0 := by simp [hk]
            rw [hkSmul]
            exact Submodule.zero_mem _
      · have hl_lt := l.isLt
        apply Submodule.subset_span
        refine ⟨⟨2 * n - 1 + (l.val - 2), by omega⟩, ?_⟩
        unfold toepPlusHankBasis
        split_ifs with hlt2
        · exfalso; simp at hlt2
        · exact congrArg (hankBasis F n) (Fin.ext (by dsimp; omega))
  · rw [Submodule.span_le]
    rintro M ⟨l, rfl⟩
    apply Submodule.subset_span
    by_cases hl : l.val < 2 * n - 1
    · left; refine ⟨⟨l.val, hl⟩, ?_⟩; simp [toepPlusHankBasis, hl]
    · right; refine ⟨⟨(l.val - (2 * n - 1)) + 2, by omega⟩, ?_⟩; simp [toepPlusHankBasis, hl]

/-- **Erratum `[YeLim16-E2]` Refutation:** For all `n ≥ 2` and every field `F`, the true
dimension of `Toep_n + Hank_n` is `4n - 4 < 4n - 3`, refuting Proposition 12.2's published
`4n - 3` formula (for example, `dim(Toep_2 + Hank_2) = 4 < 5`). -/
theorem prop12_2_4n_sub_3_refuted {F : Type*} [Field F] {n : Nat} (hn : 2 ≤ n) :
    Module.finrank F (Submodule.span F (Set.range (toepBasis F n) ∪ Set.range (hankBasis F n))) =
      4 * n - 4 ∧
    Module.finrank F (Submodule.span F (Set.range (toepBasis F n) ∪ Set.range (hankBasis F n))) <
      4 * n - 3 := by
  have hdim : Module.finrank F
      (Submodule.span F (Set.range (toepBasis F n) ∪ Set.range (hankBasis F n))) = 4 * n - 4 := by
    rw [toepPlusHank_span_eq hn, finrank_span_eq_card (toepPlusHankBasis_linearIndependent hn)]
    simp
  exact ⟨hdim, by omega⟩

/-- **Proposition 12.2 (Repaired `Toep_n + Hank_n` Rank):**
For `2 ≤ n` over any field `F` with `(2n : F) ≠ 0` and a primitive `(2n)`-th root of unity `ω`,
`bilinearRank (subspaceMatVecTensor (toepPlusHankBasis F n)) = 4 * n - 4`. -/
theorem prop12_2_toepPlusHank_rank_eq {F : Type*} [Field F] {n : Nat} (hn : 2 ≤ n)
    {ω : F} (hωn : ω ^ (2 * n) = 1) (hωp : ∀ k : ℕ, 0 < k → k < 2 * n → ω ^ k ≠ 1)
    (hn0 : ((2 * n : Nat) : F) ≠ 0) :
    bilinearRank (subspaceMatVecTensor (toepPlusHankBasis F n)) = 4 * n - 4 := by
  apply le_antisymm _
    (prop3_2_rank_ge_of_linearIndependent (toepPlusHankBasis F n)
      (toepPlusHankBasis_linearIndependent hn))
  rw [bilinearRank_le_iff]
  have hωneg : ω ^ n = -1 := by
    have hsq : (ω ^ n) ^ 2 = 1 := by rw [← pow_mul, Nat.mul_comm n 2]; exact hωn
    rcases sq_eq_one_iff.mp hsq with h1 | hm1
    · exact absurd h1 (hωp n (by omega) (by omega))
    · exact hm1
  have hω0 : ω ≠ 0 := fun h => one_ne_zero (by rw [← hωn, h, zero_pow (by omega)])
  have hGeo : ∀ r : Fin (2 * n), ∀ b : Fin (2 * n), b.val = 0 ∨ b.val = n →
      (∑ d : Fin (2 * n), ω ^ (r.val * d.val) * ω ^ (b.val * d.val)) =
        if (r.val + b.val) % (2 * n) = 0 then ((2 * n : Nat) : F) else 0 := by
    intro r b hb
    let s : F := ω ^ (r.val + b.val)
    have hsum : (∑ d : Fin (2 * n), ω ^ (r.val * d.val) * ω ^ (b.val * d.val)) =
        ∑ d : Fin (2 * n), s ^ d.val := by
      refine Finset.sum_congr rfl fun d _ => ?_
      dsimp [s]; rw [← pow_add, ← pow_mul, ← Nat.add_mul, Nat.mul_comm (r.val + b.val) d.val]
    rw [hsum]
    have hsm : s ^ (2 * n) = 1 := by
      dsimp [s]; rw [← pow_mul, Nat.mul_comm (r.val + b.val) (2 * n), pow_mul, hωn, one_pow]
    by_cases hmod : (r.val + b.val) % (2 * n) = 0
    · obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod
      have hs1 : s = 1 := by dsimp [s]; rw [hq, pow_mul, hωn, one_pow]
      simp [hs1, hmod]
    · have hsne : s ≠ 1 := by
        intro hs1
        have hred : s = ω ^ ((r.val + b.val) % (2 * n)) := by
          dsimp [s]
          have hd := Nat.div_add_mod (r.val + b.val) (2 * n)
          conv_lhs => rw [← hd, pow_add, pow_mul, hωn, one_pow, one_mul]
        rw [hred] at hs1
        exact hωp _ (Nat.pos_of_ne_zero hmod) (Nat.mod_lt _ (by omega)) hs1
      have hz := geom_sum_eq_zero_of_pow_eq_one (by omega) hsm hsne
      simp [hz, hmod]
  let hModeIdx : Fin (2 * n - 3) → Fin (2 * n) := fun t =>
    if t.val + 2 < n then ⟨t.val + 2, by omega⟩ else ⟨t.val + 3, by omega⟩
  have hModeNe : ∀ t : Fin (2 * n - 3),
      hModeIdx t ≠ ⟨0, by omega⟩ ∧ hModeIdx t ≠ ⟨1, by omega⟩ ∧ hModeIdx t ≠ ⟨n, by omega⟩ := by
    intro t
    have ht := t.isLt
    dsimp [hModeIdx]
    split_ifs with hlt <;> refine ⟨Fin.ext_iff.not.mpr (by dsimp; omega),
      Fin.ext_iff.not.mpr (by dsimp; omega), Fin.ext_iff.not.mpr (by dsimp; omega)⟩
  have hModeInj : Function.Injective hModeIdx := by
    intro a b hab
    have ha_lt := a.isLt; have hb_lt := b.isLt
    dsimp [hModeIdx] at hab
    split_ifs at hab with ha hb <;> apply Fin.ext <;> have hval := congrArg Fin.val hab <;>
      dsimp at hval <;> omega
  let zCoeff : Fin (4 * n - 4) → F := fun l =>
    if hl : l.val < 2 * n - 1 then 0
    else -ω * ω ^ ((l.val - (2 * n - 1)) + 2)
  let aCoeff : Fin (4 * n - 4) → F := fun l =>
    if hl : l.val < 2 * n - 1 then 0
    else -((1 + zCoeff l) * ((2 * n : Nat) : F)⁻¹)
  let bCoeff : Fin (4 * n - 4) → F := fun l =>
    if hl : l.val < 2 * n - 1 then 0
    else -(((-1 : F) ^ ((l.val - (2 * n - 1)) + 2) - zCoeff l) * ((2 * n : Nat) : F)⁻¹)
  let tVec : Fin (4 * n - 4) → Fin (2 * n - 1) → F := fun l d =>
    (if hl : l.val < 2 * n - 1 then (if d.val = l.val then 1 else 0) else 0) -
      (aCoeff l + (-1 : F) ^ (n - 1 + d.val) * bCoeff l)
  let hVec : Fin (4 * n - 4) → Fin (2 * n) → F := fun l d =>
    (if hl : l.val < 2 * n - 1 then 0
     else if d.val = (l.val - (2 * n - 1)) + 2 then 1 else 0) +
    aCoeff l + (-1 : F) ^ d.val * bCoeff l +
    if d.val = 2 * n - 1 then zCoeff l else 0
  let tDummy : Fin (4 * n - 4) → F := fun l => - ∑ d : Fin (2 * n - 1), tVec l d
  let uT : Fin (4 * n - 4) → Fin (2 * n) → F := fun l d =>
    if hd : d.val < 2 * n - 1 then tVec l ⟨d.val, hd⟩ else tDummy l
  have hNat4 : 4 * n - 4 = (2 * n - 1) + (2 * n - 3) := by omega
  let leftD : Fin (4 * n - 4) → Fin (4 * n - 4) → F := fun idx =>
    Fin.addCases
      (fun k l => ∑ d : Fin (2 * n), ω ^ ((k.val + 1) * d.val) * uT l d)
      (fun t l => let m := hModeIdx t; ∑ d : Fin (2 * n), ω ^ (m.val * d.val) * hVec l d)
      (idx.cast hNat4)
  let midD : Fin (4 * n - 4) → Fin n → F := fun idx =>
    Fin.addCases
      (fun k j => ω ^ ((k.val + 1) * j.val))
      (fun t j => let m := hModeIdx t; ω ^ (m.val * (n - 1 - j.val)))
      (idx.cast hNat4)
  let rightD : Fin (4 * n - 4) → Fin n → F := fun idx =>
    Fin.addCases
      (fun k i => ((2 * n : Nat) : F)⁻¹ * (ω⁻¹) ^ ((n - 1 + i.val) * (k.val + 1)))
      (fun t i => let m := hModeIdx t; ((2 * n : Nat) : F)⁻¹ * (ω⁻¹) ^ ((n - 1 + i.val) * m.val))
      (idx.cast hNat4)
  refine ⟨⟨leftD, midD, rightD, fun l j i => ?_⟩⟩
  have hi_lt := i.isLt; have hj_lt := j.isLt; have hl_lt := l.isLt
  have hModeVanish : ∀ r : Fin (2 * n), r = ⟨0, by omega⟩ ∨ r = ⟨1, by omega⟩ ∨ r = ⟨n, by omega⟩ →
      ∑ d : Fin (2 * n), ω ^ (r.val * d.val) * hVec l d = 0 := by
    intro r hr
    have hNeg1Pow : ∀ d : Fin (2 * n), (-1 : F) ^ d.val = ω ^ (n * d.val) := by
      intro d; rw [pow_mul, hωneg]
    have hSplit :
        (∑ d : Fin (2 * n), ω ^ (r.val * d.val) * hVec l d) =
        (∑ d : Fin (2 * n), ω ^ (r.val * d.val) *
          (if hl : l.val < 2 * n - 1 then (0 : F)
           else if d.val = (l.val - (2 * n - 1)) + 2 then 1 else 0)) +
        aCoeff l * (∑ d : Fin (2 * n), ω ^ (r.val * d.val) * ω ^ (0 * d.val)) +
        bCoeff l * (∑ d : Fin (2 * n), ω ^ (r.val * d.val) * ω ^ (n * d.val)) +
        ω ^ (r.val * (2 * n - 1)) * zCoeff l := by
      simp_rw [hVec, hNeg1Pow]
      have hZTerm : (∑ d : Fin (2 * n), ω ^ (r.val * d.val) *
            (if d.val = 2 * n - 1 then zCoeff l else 0)) =
          ω ^ (r.val * (2 * n - 1)) * zCoeff l := by
        rw [Finset.sum_eq_single ⟨2 * n - 1, by omega⟩]
        · simp
        · intro d _ hne
          have hne' : d.val ≠ 2 * n - 1 := fun h => hne (Fin.ext h)
          simp [hne']
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [← hZTerm, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      simp only [zero_mul, pow_zero, mul_one]; ring
    rw [hSplit, hGeo r ⟨0, by omega⟩ (Or.inl rfl), hGeo r ⟨n, by omega⟩ (Or.inr rfl)]
    by_cases hl : l.val < 2 * n - 1
    · simp [hl, aCoeff, bCoeff, zCoeff]
    · let m' := (l.val - (2 * n - 1)) + 2
      have hm' : m' < 2 * n := by omega
      have hBase : (∑ d : Fin (2 * n), ω ^ (r.val * d.val) *
            (if _ : l.val < 2 * n - 1 then (0 : F)
             else if d.val = m' then 1 else 0)) = ω ^ (r.val * m') := by
        rw [Finset.sum_eq_single ⟨m', hm'⟩]
        · simp [hl]
        · intro d _ hne
          have hne' : d.val ≠ m' := fun h => hne (Fin.ext h)
          simp [hl, hne']
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hBase]
      have haVal : aCoeff l = -((1 + zCoeff l) * ((2 * n : Nat) : F)⁻¹) := by
        simp [aCoeff, hl]
      have hbVal : bCoeff l =
          -(((-1 : F) ^ ((l.val - (2 * n - 1)) + 2) - zCoeff l) * ((2 * n : Nat) : F)⁻¹) := by
        simp [bCoeff, hl]
      have hzVal : zCoeff l = -ω * ω ^ ((l.val - (2 * n - 1)) + 2) := by
        simp [zCoeff, hl]
      rcases hr with rfl | rfl | rfl
      · have hn0_lt : (0 + n) % (2 * n) = n := by
          rw [zero_add]
          exact Nat.mod_eq_of_lt (by omega)
        have hn_ne : n ≠ 0 := by omega
        dsimp only
        simp only [zero_mul, pow_zero, add_zero, Nat.zero_mod, ↓reduceIte, hn0_lt,
          hn_ne, mul_zero]
        rw [haVal]
        have hnz : ((2 * n : Nat) : F) ≠ 0 := hn0
        field_simp [hnz]
        ring
      · have hmod1 : (1 + 0) % (2 * n) = 1 := Nat.mod_eq_of_lt (by omega)
        have hmod2 : (1 + n) % (2 * n) = 1 + n := Nat.mod_eq_of_lt (by omega)
        have hne1 : 1 ≠ 0 := one_ne_zero
        have hne2 : 1 + n ≠ 0 := by omega
        dsimp only
        simp only [one_mul, hmod1, hne1, ↓reduceIte, mul_zero, hmod2, hne2, add_zero]
        rw [hzVal]
        have heq_pow : ω ^ (2 * n - 1) * (-ω * ω ^ m') = - (ω ^ (2 * n) * ω ^ m') := by
          have hpow : ω ^ (2 * n - 1) * ω = ω ^ (2 * n) := by
            rw [← pow_succ]; congr 1; omega
          calc
            ω ^ (2 * n - 1) * (-ω * ω ^ m') = -((ω ^ (2 * n - 1) * ω) * ω ^ m') := by ring
            _ = -(ω ^ (2 * n) * ω ^ m') := by rw [hpow]
        change ω ^ m' + ω ^ (2 * n - 1) * (-ω * ω ^ m') = 0
        rw [heq_pow, hωn, one_mul, add_neg_cancel]
      · have hmod1 : (n + 0) % (2 * n) = n := Nat.mod_eq_of_lt (by omega)
        have hmod2 : (n + n) % (2 * n) = 0 := by
          have h1 : n + n = 2 * n := by omega
          rw [h1, Nat.mod_self]
        have hne1 : n ≠ 0 := by omega
        dsimp only
        rw [hmod1, hmod2]
        simp only [hne1, ↓reduceIte, mul_zero, add_zero]
        have hwm : ω ^ (n * m') = (-1 : F) ^ m' := by rw [pow_mul, hωneg]
        have hwn2n : ω ^ (n * (2 * n - 1)) = -1 := by
          rw [pow_mul, hωneg]
          have hodd : (2 * n - 1) % 2 = 1 := by omega
          exact Odd.neg_one_pow (Nat.odd_iff.mpr hodd)
        rw [hwm, hwn2n, hbVal]
        have hm'Neg : (-1 : F) ^ (l.val - (2 * n - 1) + 2) = (-1 : F) ^ m' := rfl
        rw [hm'Neg]
        have hnz : ((2 * n : Nat) : F) ≠ 0 := hn0
        field_simp [hnz]
        ring
  have hT0 : ∑ d : Fin (2 * n), ω ^ (0 * d.val) * uT l d = 0 := by
    simp only [zero_mul, pow_zero, one_mul]
    have hNat1 : 2 * n = (2 * n - 1) + 1 := by omega
    let g' : Fin ((2 * n - 1) + 1) → F := fun d => uT l (d.cast hNat1.symm)
    have hEqSum : (∑ d : Fin (2 * n), uT l d) = ∑ d : Fin ((2 * n - 1) + 1), g' d :=
      Fintype.sum_equiv (Fin.castOrderIso hNat1).toEquiv _ _ fun _ => rfl
    rw [hEqSum, Fin.sum_univ_castSucc]
    have hInit : (∑ d : Fin (2 * n - 1), g' d.castSucc) = ∑ d : Fin (2 * n - 1), tVec l d := by
      refine Finset.sum_congr rfl fun d _ => ?_
      dsimp only [g', uT]
      simp only [Fin.val_cast, Fin.val_castSucc, d.isLt, ↓reduceDIte]
    have hLast : g' (Fin.last (2 * n - 1)) = tDummy l := by
      dsimp only [g', uT]
      have hnot : ¬ ((Fin.last (2 * n - 1)).cast hNat1.symm).val < 2 * n - 1 := by simp
      simp only [hnot, ↓reduceDIte]
    rw [hInit, hLast]
    simp [tDummy]
  have hSplit4 : (∑ idx : Fin (4 * n - 4), leftD idx l * midD idx j * rightD idx i) =
      (∑ k : Fin (2 * n),
        (∑ d : Fin (2 * n), ω ^ (k.val * d.val) * uT l d) * ω ^ (k.val * j.val) *
          (((2 * n : Nat) : F)⁻¹ * (ω⁻¹) ^ ((n - 1 + i.val) * k.val))) +
      (∑ k : Fin (2 * n),
        (∑ d : Fin (2 * n), ω ^ (k.val * d.val) * hVec l d) * ω ^ (k.val * (n - 1 - j.val)) *
          (((2 * n : Nat) : F)⁻¹ * (ω⁻¹) ^ ((n - 1 + i.val) * k.val))) := by
    let g : Fin ((2 * n - 1) + (2 * n - 3)) → F := fun k =>
      leftD (k.cast hNat4.symm) l * midD (k.cast hNat4.symm) j * rightD (k.cast hNat4.symm) i
    have hEqSum : (∑ idx : Fin (4 * n - 4), leftD idx l * midD idx j * rightD idx i) =
        ∑ k : Fin ((2 * n - 1) + (2 * n - 3)), g k :=
      Fintype.sum_equiv (Fin.castOrderIso hNat4).toEquiv _ _ fun _ => rfl
    have hCastId : ∀ x : Fin ((2 * n - 1) + (2 * n - 3)), (x.cast hNat4.symm).cast hNat4 = x :=
      fun _ => Fin.ext rfl
    rw [hEqSum, Fin.sum_univ_add]
    congr 1
    · have hSucc : (∑ k : Fin (2 * n - 1), g (Fin.castAdd (2 * n - 3) k)) =
          ∑ k : Fin (2 * n - 1),
            (∑ d : Fin (2 * n), ω ^ ((k.val + 1) * d.val) * uT l d) *
              ω ^ ((k.val + 1) * j.val) *
              (((2 * n : Nat) : F)⁻¹ * (ω⁻¹) ^ ((n - 1 + i.val) * (k.val + 1))) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only [g, leftD, midD, rightD]
        rw [hCastId]
        simp only [Fin.addCases_left]
      rw [hSucc]
      let fT : Fin (2 * n) → F := fun k =>
        (∑ d : Fin (2 * n), ω ^ (k.val * d.val) * uT l d) * ω ^ (k.val * j.val) *
          (((2 * n : Nat) : F)⁻¹ * (ω⁻¹) ^ ((n - 1 + i.val) * k.val))
      have hNat1 : 2 * n = (2 * n - 1) + 1 := by omega
      have hSumT := Fin.sum_univ_succ (fun k : Fin ((2 * n - 1) + 1) => fT (k.cast hNat1.symm))
      have hZeroT : fT ((0 : Fin ((2 * n - 1) + 1)).cast hNat1.symm) = 0 := by
        dsimp [fT]
        rw [hT0, zero_mul, zero_mul]
      rw [hZeroT, zero_add] at hSumT
      have hEqT2 : (∑ k : Fin (2 * n), fT k) =
          ∑ k : Fin ((2 * n - 1) + 1), fT (k.cast hNat1.symm) :=
        Fintype.sum_equiv (Fin.castOrderIso hNat1).toEquiv _ _ fun _ => rfl
      rw [hEqT2, hSumT]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [fT]
    · have hRem : (∑ k : Fin (2 * n - 3), g (Fin.natAdd (2 * n - 1) k)) =
          ∑ t : Fin (2 * n - 3),
            (∑ d : Fin (2 * n), ω ^ ((hModeIdx t).val * d.val) * hVec l d) *
              ω ^ ((hModeIdx t).val * (n - 1 - j.val)) *
              (((2 * n : Nat) : F)⁻¹ * (ω⁻¹) ^ ((n - 1 + i.val) * (hModeIdx t).val)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only [g, leftD, midD, rightD]
        rw [hCastId]
        simp only [Fin.addCases_right]
      rw [hRem]
      let fH : Fin (2 * n) → F := fun k =>
        (∑ d : Fin (2 * n), ω ^ (k.val * d.val) * hVec l d) * ω ^ (k.val * (n - 1 - j.val)) *
          (((2 * n : Nat) : F)⁻¹ * (ω⁻¹) ^ ((n - 1 + i.val) * k.val))
      have hZeroH : ∀ k : Fin (2 * n), k ∉ Finset.image hModeIdx Finset.univ → fH k = 0 := by
        intro k hk
        have hk_lt := k.isLt
        have hIn : k = ⟨0, by omega⟩ ∨ k = ⟨1, by omega⟩ ∨ k = ⟨n, by omega⟩ := by
          by_contra hcon
          push Not at hcon
          apply hk
          rw [Finset.mem_image]
          have hk0 : k.val ≠ 0 := fun h => hcon.1 (Fin.ext h)
          have hk1 : k.val ≠ 1 := fun h => hcon.2.1 (Fin.ext h)
          have hkn' : k.val ≠ n := fun h => hcon.2.2 (Fin.ext h)
          by_cases hkn : k.val < n
          · refine ⟨⟨k.val - 2, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
            dsimp [hModeIdx]
            split_ifs with hlt <;> dsimp <;> omega
          · refine ⟨⟨k.val - 3, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
            dsimp [hModeIdx]
            split_ifs with hlt <;> dsimp <;> omega
        dsimp [fH]
        rw [hModeVanish k hIn, zero_mul, zero_mul]
      calc
        ∑ t : Fin (2 * n - 3), fH (hModeIdx t)
            = ∑ k ∈ Finset.image hModeIdx Finset.univ, fH k :=
          (Finset.sum_image (fun a _ b _ h => hModeInj h)).symm
        _ = ∑ k : Fin (2 * n), fH k := by
          refine Finset.sum_subset (Finset.subset_univ _) fun k _ hnot => hZeroH k hnot
  rw [hSplit4]
  have hEvalT : (∑ k : Fin (2 * n),
      (∑ d : Fin (2 * n), ω ^ (k.val * d.val) * uT l d) * ω ^ (k.val * j.val) *
        (((2 * n : Nat) : F)⁻¹ * (ω⁻¹) ^ ((n - 1 + i.val) * k.val))) =
      tVec l ⟨n - 1 + i.val - j.val, by omega⟩ := by
    let rIdx : Fin (2 * n) := ⟨n - 1 + i.val, by omega⟩
    have hSwap : (∑ k : Fin (2 * n),
        (∑ d : Fin (2 * n), ω ^ (k.val * d.val) * uT l d) * ω ^ (k.val * j.val) *
          (((2 * n : Nat) : F)⁻¹ * (ω⁻¹) ^ ((n - 1 + i.val) * k.val))) =
        ∑ d : Fin (2 * n), uT l d *
          (∑ k : Fin (2 * n), ((2 * n : Nat) : F)⁻¹ * (ω⁻¹) ^ (rIdx.val * k.val) *
            ω ^ (k.val * ((d.val + j.val) % (2 * n)))) := by
      calc
        _ = ∑ k : Fin (2 * n), ∑ d : Fin (2 * n),
            uT l d * (((2 * n : Nat) : F)⁻¹ * (ω⁻¹) ^ (rIdx.val * k.val) *
              ω ^ (k.val * ((d.val + j.val) % (2 * n)))) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun d _ => ?_
          dsimp [rIdx]
          rw [← pow_mul_mod_eq hωn k.val (d.val + j.val), Nat.mul_add, pow_add]
          ring
        _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [← Finset.mul_sum]
    rw [hSwap]
    let d₀ : Fin (2 * n) := ⟨n - 1 + i.val - j.val, by omega⟩
    rw [Finset.sum_eq_single d₀]
    · have hmod : (d₀.val + j.val) % (2 * n) = rIdx.val := by
        have hadd : d₀.val + j.val = rIdx.val := by dsimp [d₀, rIdx]; omega
        rw [hadd]
        exact Nat.mod_eq_of_lt (by dsimp [rIdx]; omega)
      have hId := idft_mul_dft_entry (by omega) hωn hωp hn0 rIdx
        ⟨(d₀.val + j.val) % (2 * n), Nat.mod_lt _ (by omega)⟩
      have hEqIdx : rIdx = ⟨(d₀.val + j.val) % (2 * n), Nat.mod_lt _ (by omega)⟩ :=
        Fin.ext hmod.symm
      rw [hId]
      simp only [hEqIdx, ↓reduceIte, mul_one]
      have hd0 : d₀.val < 2 * n - 1 := by dsimp [d₀]; omega
      dsimp only [uT]
      simp only [hd0, ↓reduceDIte]
      rfl
    · intro d _ hne
      have hd_lt := d.isLt
      have hId := idft_mul_dft_entry (by omega) hωn hωp hn0 rIdx
        ⟨(d.val + j.val) % (2 * n), Nat.mod_lt _ (by omega)⟩
      have hNeIdx : rIdx ≠ ⟨(d.val + j.val) % (2 * n), Nat.mod_lt _ (by omega)⟩ := by
        intro heq
        have hval := congrArg Fin.val heq
        dsimp [rIdx] at hval
        by_cases hlt : d.val + j.val < 2 * n
        · rw [Nat.mod_eq_of_lt hlt] at hval
          exact hne (Fin.ext (by dsimp [d₀]; omega))
        · have hmod : (d.val + j.val) % (2 * n) = d.val + j.val - 2 * n := by
            have h1 : d.val + j.val = (d.val + j.val - 2 * n) + 2 * n * 1 := by omega
            conv_lhs => rw [h1, Nat.add_mul_mod_self_left]
            exact Nat.mod_eq_of_lt (by omega)
          rw [hmod] at hval
          omega
      rw [hId]
      simp [hNeIdx]
    · intro h; exact absurd (Finset.mem_univ d₀) h
  have hEvalH : (∑ k : Fin (2 * n),
      (∑ d : Fin (2 * n), ω ^ (k.val * d.val) * hVec l d) * ω ^ (k.val * (n - 1 - j.val)) *
        (((2 * n : Nat) : F)⁻¹ * (ω⁻¹) ^ ((n - 1 + i.val) * k.val))) =
      hVec l ⟨i.val + j.val, by omega⟩ := by
    let rIdx : Fin (2 * n) := ⟨n - 1 + i.val, by omega⟩
    have hSwap : (∑ k : Fin (2 * n),
        (∑ d : Fin (2 * n), ω ^ (k.val * d.val) * hVec l d) * ω ^ (k.val * (n - 1 - j.val)) *
          (((2 * n : Nat) : F)⁻¹ * (ω⁻¹) ^ ((n - 1 + i.val) * k.val))) =
        ∑ d : Fin (2 * n), hVec l d *
          (∑ k : Fin (2 * n), ((2 * n : Nat) : F)⁻¹ * (ω⁻¹) ^ (rIdx.val * k.val) *
            ω ^ (k.val * ((d.val + (n - 1 - j.val)) % (2 * n)))) := by
      calc
        _ = ∑ k : Fin (2 * n), ∑ d : Fin (2 * n),
            hVec l d * (((2 * n : Nat) : F)⁻¹ * (ω⁻¹) ^ (rIdx.val * k.val) *
              ω ^ (k.val * ((d.val + (n - 1 - j.val)) % (2 * n)))) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun d _ => ?_
          dsimp [rIdx]
          rw [← pow_mul_mod_eq hωn k.val (d.val + (n - 1 - j.val)), Nat.mul_add, pow_add]
          ring
        _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [← Finset.mul_sum]
    rw [hSwap]
    let d₁ : Fin (2 * n) := ⟨i.val + j.val, by omega⟩
    rw [Finset.sum_eq_single d₁]
    · have hmod : (d₁.val + (n - 1 - j.val)) % (2 * n) = rIdx.val := by
        dsimp [d₁, rIdx]
        have heq : i.val + j.val + (n - 1 - j.val) = n - 1 + i.val := by omega
        rw [heq]
        exact Nat.mod_eq_of_lt (by omega)
      have hId := idft_mul_dft_entry (by omega) hωn hωp hn0 rIdx
        ⟨(d₁.val + (n - 1 - j.val)) % (2 * n), Nat.mod_lt _ (by omega)⟩
      have hEqIdx : rIdx = ⟨(d₁.val + (n - 1 - j.val)) % (2 * n), Nat.mod_lt _ (by omega)⟩ :=
        Fin.ext hmod.symm
      rw [hId]
      simp only [hEqIdx, ↓reduceIte, mul_one]
      rfl
    · intro d _ hne
      have hd_lt := d.isLt
      have hId := idft_mul_dft_entry (by omega) hωn hωp hn0 rIdx
        ⟨(d.val + (n - 1 - j.val)) % (2 * n), Nat.mod_lt _ (by omega)⟩
      have hNeIdx : rIdx ≠ ⟨(d.val + (n - 1 - j.val)) % (2 * n), Nat.mod_lt _ (by omega)⟩ := by
        intro heq
        have hval := congrArg Fin.val heq
        dsimp [rIdx] at hval
        by_cases hlt : d.val + (n - 1 - j.val) < 2 * n
        · rw [Nat.mod_eq_of_lt hlt] at hval
          exact hne (Fin.ext (by dsimp [d₁]; omega))
        · have hmod : (d.val + (n - 1 - j.val)) % (2 * n) = d.val + (n - 1 - j.val) - 2 * n := by
            have h1 : d.val + (n - 1 - j.val) = (d.val + (n - 1 - j.val) - 2 * n) + 2 * n * 1 := by
              omega
            conv_lhs => rw [h1, Nat.add_mul_mod_self_left]
            exact Nat.mod_eq_of_lt (by omega)
          rw [hmod] at hval
          omega
      rw [hId]
      simp [hNeIdx]
    · intro h; exact absurd (Finset.mem_univ d₁) h
  rw [hEvalT, hEvalH]
  dsimp only [tVec, hVec, subspaceMatVecTensor, toepPlusHankBasis]
  by_cases hl : l.val < 2 * n - 1
  · have hlt2 : ¬ (i.val + j.val = 2 * n - 1) := by omega
    simp only [hl, ↓reduceDIte, ↓reduceIte, aCoeff, bCoeff, zCoeff, add_zero, hlt2, toepBasis]
    have hiff : n - 1 + i.val - j.val = l.val ↔ i.val + (n - 1) = l.val + j.val := by omega
    by_cases h1 : n - 1 + i.val - j.val = l.val
    · simp [h1, hiff.mp h1]
    · simp [h1, mt hiff.mpr h1]
  · have hneDummy : ¬ (i.val + j.val = 2 * n - 1) := by omega
    simp only [hl, ↓reduceDIte, ↓reduceIte, hneDummy, add_zero, zero_sub]
    have hpar : (-1 : F) ^ (n - 1 + (n - 1 + i.val - j.val)) = (-1 : F) ^ (i.val + j.val) := by
      have heq_par : (n - 1 + (n - 1 + i.val - j.val)) = (i.val + j.val) + 2 * (n - 1 - j.val) := by
        omega
      rw [heq_par, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
    rw [hpar]
    have hCancel : -(aCoeff l + (-1 : F) ^ (i.val + j.val) * bCoeff l) +
        ((if i.val + j.val = (l.val - (2 * n - 1)) + 2 then (1 : F) else 0) +
          aCoeff l + (-1 : F) ^ (i.val + j.val) * bCoeff l) =
        if i.val + j.val = (l.val - (2 * n - 1)) + 2 then 1 else 0 := by ring
    rw [hCancel]
    simp only [hankBasis]

/-- Explicit `n = 2` consequence of `[YeLim16-E2]`: over any field `F` with `(4 : F) ≠ 0` and
primitive `4`-th root of unity `ω` (e.g., `ZMod 5` with `ω = 2`),
`bilinearRank (subspaceMatVecTensor (toepPlusHankBasis F 2)) = 4` (`≠ 5`). -/
theorem prop12_2_toepPlusHank_n2_rank_eq_four {F : Type*} [Field F] {ω : F}
    (hω4 : ω ^ 4 = 1) (hωp : ∀ k : ℕ, 0 < k → k < 4 → ω ^ k ≠ 1) (h40 : ((4 : Nat) : F) ≠ 0) :
    bilinearRank (subspaceMatVecTensor (toepPlusHankBasis F 2)) = 4 :=
  prop12_2_toepPlusHank_rank_eq (n := 2) (le_refl 2) hω4 hωp h40

/-! ## Section 13: Kronecker Structure and BTTB Complexity -/

/-- Kronecker-product matrix family `(B₁ l₁ ⊗ₖ B₂ l₂)` flattened via `finProdFinEquiv`. -/
def kronBasis {F : Type*} [Mul F] {m₁ n₁ s₁ m₂ n₂ s₂ : Nat}
    (B₁ : Fin s₁ → Matrix (Fin m₁) (Fin n₁) F)
    (B₂ : Fin s₂ → Matrix (Fin m₂) (Fin n₂) F) :
    Fin (s₁ * s₂) → Matrix (Fin (m₁ * m₂)) (Fin (n₁ * n₂)) F :=
  fun l i j =>
    let pl := finProdFinEquiv.symm l
    let pi := finProdFinEquiv.symm i
    let pj := finProdFinEquiv.symm j
    B₁ pl.1 pi.1 pj.1 * B₂ pl.2 pi.2 pj.2

/-- **Lemma 13.1 (Kronecker Vectorization Identity):** Applying `(A ⊗ₖ B)` in `Matrix.kroneckerMap`
coordinates to the vectorized matrix `X` computes `B * X * Aᵀ` entrywise. -/
theorem lem13_1_kron_vec_identity {F : Type*} [CommSemiring F] {m₁ n₁ m₂ n₂ : Nat}
    (A : Matrix (Fin m₁) (Fin n₁) F) (B : Matrix (Fin m₂) (Fin n₂) F)
    (X : Matrix (Fin n₂) (Fin n₁) F) (i₁ : Fin m₁) (i₂ : Fin m₂) :
    ((Matrix.kroneckerMap (· * ·) A B).mulVec (fun p => X p.2 p.1)) (i₁, i₂) =
      (B * X * Matrix.transpose A) i₂ i₁ := by
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun j₁ _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j₂ _ => by ring

/-- Kronecker products of linearly independent matrix families over any field `F` remain linearly
independent. -/
theorem kronBasis_linearIndependent {F : Type*} [Field F] {m₁ n₁ s₁ m₂ n₂ s₂ : Nat}
    (B₁ : Fin s₁ → Matrix (Fin m₁) (Fin n₁) F) (B₂ : Fin s₂ → Matrix (Fin m₂) (Fin n₂) F)
    (h₁ : LinearIndependent F B₁) (h₂ : LinearIndependent F B₂) :
    LinearIndependent F (kronBasis B₁ B₂) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg l
  let pl := finProdFinEquiv.symm l
  have hL1 : ∀ (i₂ : Fin m₂) (j₂ : Fin n₂) (l₁ : Fin s₁),
      (∑ l₂ : Fin s₂, g (finProdFinEquiv (l₁, l₂)) * B₂ l₂ i₂ j₂) = 0 := by
    intro i₂ j₂ l₁
    have hMat : ∑ l₁' : Fin s₁,
        (∑ l₂ : Fin s₂, g (finProdFinEquiv (l₁', l₂)) * B₂ l₂ i₂ j₂) • B₁ l₁' = 0 := by
      ext i₁ j₁
      have hij := congrFun (congrFun hg (finProdFinEquiv (i₁, i₂))) (finProdFinEquiv (j₁, j₂))
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hij ⊢
      calc
        ∑ l₁' : Fin s₁, (∑ l₂ : Fin s₂, g (finProdFinEquiv (l₁', l₂)) * B₂ l₂ i₂ j₂) *
            B₁ l₁' i₁ j₁
            = ∑ p : Fin s₁ × Fin s₂, g (finProdFinEquiv p) *
                (B₁ p.1 i₁ j₁ * B₂ p.2 i₂ j₂) := by
              rw [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun l₁' _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun l₂ _ => by ring
        _ = ∑ q : Fin (s₁ * s₂), g q *
              kronBasis B₁ B₂ q (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, j₂)) := by
              refine (Fintype.sum_equiv finProdFinEquiv _ _ fun p => ?_)
              simp [kronBasis]
        _ = 0 := hij
    exact Fintype.linearIndependent_iff.mp h₁ _ hMat l₁
  have hMat2 : ∑ l₂ : Fin s₂, g (finProdFinEquiv (pl.1, l₂)) • B₂ l₂ = 0 := by
    ext i₂ j₂
    simpa [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using hL1 i₂ j₂ pl.1
  have hres := Fintype.linearIndependent_iff.mp h₂ _ hMat2 pl.2
  have hpl : finProdFinEquiv (pl.1, pl.2) = l := finProdFinEquiv.apply_symm_apply l
  rwa [hpl] at hres

/-- Kronecker-product bilinear rank upper bound for `subspaceMatVecTensor (kronBasis B₁ B₂)`. -/
theorem kronBasis_rank_le {F : Type*} [CommSemiring F] {m₁ n₁ s₁ m₂ n₂ s₂ : Nat}
    (B₁ : Fin s₁ → Matrix (Fin m₁) (Fin n₁) F)
    (B₂ : Fin s₂ → Matrix (Fin m₂) (Fin n₂) F) :
    bilinearRank (subspaceMatVecTensor (kronBasis B₁ B₂)) ≤
      bilinearRank (subspaceMatVecTensor B₁) * bilinearRank (subspaceMatVecTensor B₂) := by
  have h1 : HasBilinearDecomp (subspaceMatVecTensor B₁) (bilinearRank (subspaceMatVecTensor B₁)) :=
    (bilinearRank_le_iff _).mp le_rfl
  have h2 : HasBilinearDecomp (subspaceMatVecTensor B₂) (bilinearRank (subspaceMatVecTensor B₂)) :=
    (bilinearRank_le_iff _).mp le_rfl
  obtain ⟨D₁⟩ := h1
  obtain ⟨D₂⟩ := h2
  have hDecomp : HasBilinearDecomp (subspaceMatVecTensor (kronBasis B₁ B₂))
      (bilinearRank (subspaceMatVecTensor B₁) * bilinearRank (subspaceMatVecTensor B₂)) := by
    refine ⟨⟨
      (fun t l => let pt := finProdFinEquiv.symm t; let pl := finProdFinEquiv.symm l
        D₁.left pt.1 pl.1 * D₂.left pt.2 pl.2),
      (fun t j => let pt := finProdFinEquiv.symm t; let pj := finProdFinEquiv.symm j
        D₁.mid pt.1 pj.1 * D₂.mid pt.2 pj.2),
      (fun t i => let pt := finProdFinEquiv.symm t; let pi := finProdFinEquiv.symm i
        D₁.right pt.1 pi.1 * D₂.right pt.2 pi.2),
      fun l j i => ?_⟩⟩
    let pl := finProdFinEquiv.symm l
    let pj := finProdFinEquiv.symm j
    let pi := finProdFinEquiv.symm i
    dsimp only
    symm
    calc
      ∑ t : Fin (bilinearRank (subspaceMatVecTensor B₁) * bilinearRank (subspaceMatVecTensor B₂)),
          (D₁.left (finProdFinEquiv.symm t).1 pl.1 * D₂.left (finProdFinEquiv.symm t).2 pl.2) *
          (D₁.mid (finProdFinEquiv.symm t).1 pj.1 * D₂.mid (finProdFinEquiv.symm t).2 pj.2) *
          (D₁.right (finProdFinEquiv.symm t).1 pi.1 * D₂.right (finProdFinEquiv.symm t).2 pi.2)
          = ∑ p : Fin (bilinearRank (subspaceMatVecTensor B₁)) ×
              Fin (bilinearRank (subspaceMatVecTensor B₂)),
              (D₁.left p.1 pl.1 * D₁.mid p.1 pj.1 * D₁.right p.1 pi.1) *
              (D₂.left p.2 pl.2 * D₂.mid p.2 pj.2 * D₂.right p.2 pi.2) := by
            refine Fintype.sum_equiv finProdFinEquiv.symm _ _ fun t => ?_
            ring
      _ = (∑ t₁, D₁.left t₁ pl.1 * D₁.mid t₁ pj.1 * D₁.right t₁ pi.1) *
            (∑ t₂, D₂.left t₂ pl.2 * D₂.mid t₂ pj.2 * D₂.right t₂ pi.2) := by
            rw [Fintype.sum_prod_type, Finset.sum_mul]
            refine Finset.sum_congr rfl fun t₁ _ => ?_
            rw [Finset.mul_sum]
      _ = subspaceMatVecTensor B₁ pl.1 pj.1 pi.1 * subspaceMatVecTensor B₂ pl.2 pj.2 pi.2 := by
            rw [D₁.decomp pl.1 pj.1 pi.1, D₂.decomp pl.2 pj.2 pi.2]
      _ = subspaceMatVecTensor (kronBasis B₁ B₂) l j i := by
            simp only [subspaceMatVecTensor, kronBasis, pl, pj, pi]
  exact (bilinearRank_le_iff _).mpr hDecomp

/-- **Theorem 13.3 (Exact Kronecker Rank Multiplicativity for Tight Subspaces):**
Whenever `B₁` and `B₂` are linearly independent bases over `F` and each factor achieves minimal
rank equal to its subspace dimension (`r₁ = s₁`, `r₂ = s₂`),
`bilinearRank (subspaceMatVecTensor (kronBasis B₁ B₂)) = s₁ * s₂`. -/
theorem thm13_3_kronBasis_rank_eq {F : Type*} [Field F] {m₁ n₁ s₁ m₂ n₂ s₂ : Nat}
    (B₁ : Fin s₁ → Matrix (Fin m₁) (Fin n₁) F) (B₂ : Fin s₂ → Matrix (Fin m₂) (Fin n₂) F)
    (h₁ : LinearIndependent F B₁) (h₂ : LinearIndependent F B₂)
    (hr₁ : bilinearRank (subspaceMatVecTensor B₁) = s₁)
    (hr₂ : bilinearRank (subspaceMatVecTensor B₂) = s₂) :
    bilinearRank (subspaceMatVecTensor (kronBasis B₁ B₂)) = s₁ * s₂ := by
  apply le_antisymm
  · calc
      bilinearRank (subspaceMatVecTensor (kronBasis B₁ B₂)) ≤
          bilinearRank (subspaceMatVecTensor B₁) * bilinearRank (subspaceMatVecTensor B₂) :=
        kronBasis_rank_le B₁ B₂
      _ = s₁ * s₂ := by rw [hr₁, hr₂]
  · exact prop3_2_rank_ge_of_linearIndependent (kronBasis B₁ B₂)
      (kronBasis_linearIndependent B₁ B₂ h₁ h₂)

/-- Basis of `k × k` blocks of `n × n` Toeplitz matrices (`BTTB(k, n)` = `Toep_k ⊗ₖ Toep_n`). -/
def bttbBasis (F : Type*) [CommSemiring F] (k n : Nat) :
    Fin ((2 * k - 1) * (2 * n - 1)) → Matrix (Fin (k * n)) (Fin (k * n)) F :=
  kronBasis (toepBasis F k) (toepBasis F n)

/-- **Proposition 13.4 (`BTTB` Exact Rank):** For `1 ≤ k`, `1 ≤ n`, over any field `F` with
`max (2k - 1) (2n - 1)` distinct points (in particular every infinite field),
`bilinearRank (subspaceMatVecTensor (bttbBasis F k n)) = (2 * k - 1) * (2 * n - 1)`. -/
theorem prop13_4_bttb_rank_eq {F : Type*} [Field F] {k n : Nat} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hptsK : ∃ pts : Fin (2 * k - 1) → F, Function.Injective pts)
    (hptsN : ∃ pts : Fin (2 * n - 1) → F, Function.Injective pts) :
    bilinearRank (subspaceMatVecTensor (bttbBasis F k n)) = (2 * k - 1) * (2 * n - 1) :=
  thm13_3_kronBasis_rank_eq (toepBasis F k) (toepBasis F n)
    (toepBasis_linearIndependent k) (toepBasis_linearIndependent n)
    (thm9_1_toep_rank_eq hk hptsK) (thm9_1_toep_rank_eq hn hptsN)

/-! ## Section 14 (`[YeLim16-E1]`): Symmetric Matrix–Vector Rank `n(n + 1)/2` -/

/-- Canonical `(n(n + 1)/2)`-element basis `E_{i, j} + E_{j, i}` (`i < j`), `E_{i, i}` (`i = j`)
for the space `Sym_n` of symmetric `n × n` matrices. -/
noncomputable def symBasis (F : Type*) [CommSemiring F] (n : Nat) :
    Fin (upperTriSupport n).card → Matrix (Fin n) (Fin n) F :=
  fun k i j =>
    let p := ((upperTriSupport n).equivFin.symm k).1
    if (i, j) = p ∨ (j, i) = p then 1 else 0

/-- Linear independence of `symBasis F n` over every field `F`. -/
theorem symBasis_linearIndependent {F : Type*} [Field F] (n : Nat) :
    LinearIndependent F (symBasis F n) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg k
  let p := ((upperTriSupport n).equivFin.symm k).1
  have hpMem : p ∈ upperTriSupport n := ((upperTriSupport n).equivFin.symm k).2
  have hpLe : p.1.val ≤ p.2.val := by simpa [upperTriSupport] using hpMem
  have hcoord := congrFun (congrFun hg p.1) p.2
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, symBasis] at hcoord
  rw [Finset.sum_eq_single k] at hcoord
  · simpa [p] using hcoord
  · intro l _ hne
    let q := ((upperTriSupport n).equivFin.symm l).1
    have hqMem : q ∈ upperTriSupport n := ((upperTriSupport n).equivFin.symm l).2
    have hqLe : q.1.val ≤ q.2.val := by simpa [upperTriSupport] using hqMem
    have hpq : p ≠ q := by
      intro heq
      apply hne
      have hsub : (upperTriSupport n).equivFin.symm k = (upperTriSupport n).equivFin.symm l :=
        Subtype.ext heq
      exact ((upperTriSupport n).equivFin.symm.injective hsub).symm
    have hnot : ¬ ((p = q) ∨ (p.2, p.1) = q) := by
      rintro (h1 | h2)
      · exact hpq h1
      · have h12 : p.2 = q.1 ∧ p.1 = q.2 := Prod.ext_iff.mp h2
        have hpEq : p.1 = p.2 := Fin.ext (by omega)
        apply hpq
        exact Prod.ext (hpEq.trans h12.1) (hpEq.symm.trans h12.2)
    change g l * (if p = q ∨ (p.2, p.1) = q then 1 else 0) = 0
    simp [hnot]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Published (buggy) summation formula from Section 14 (`arXiv.tex` L1381/1396):
`∑_{i=0}^{⌊n/2⌋} (2(n - 2i) - 1)`, which appends a spurious `-1` term at `i = n / 2` for even `n`. -/
def paperSymRankSum (n : Nat) : Int :=
  ∑ i ∈ Finset.range (n / 2 + 1), (2 * ((n : Int) - 2 * (i : Int)) - 1)

/-- Repaired summation formula over `0 ≤ i < ⌊(n + 1)/2⌋` (equivalently `i ∈ Fin ((n + 1) / 2)`):
`∑_{i=0}^{⌊(n-1)/2⌋} (2(n - 2i) - 1)`. -/
def repairedSymRankSum (n : Nat) : Nat :=
  ∑ i ∈ Finset.range ((n + 1) / 2), (2 * (n - 2 * i) - 1)

/-- **Erratum `[YeLim16-E1]` Refutation:** `paperSymRankSum n` is strictly wrong at `n = 2, 4, 6`
(and for every even `n`: it equals `(n * (n + 1) / 2 : Int) - 1` instead of `n * (n + 1) / 2`). -/
theorem sym_e1_paper_sum_refuted :
    paperSymRankSum 2 = 2 ∧ 2 * 3 / 2 = 3 ∧
    paperSymRankSum 4 = 9 ∧ 4 * 5 / 2 = 10 ∧
    paperSymRankSum 6 = 20 ∧ 6 * 7 / 2 = 21 ∧
    ∀ k : Nat, paperSymRankSum (2 * k) = ((2 * k * (2 * k + 1) / 2 : Nat) : Int) - 1 := by
  refine ⟨by decide, rfl, by decide, rfl, by decide, rfl, ?_⟩
  intro k
  induction k with
  | zero => simp [paperSymRankSum]
  | succ m ih =>
    have hsplit : (2 * (m + 1)) / 2 + 1 = (m + 1) + 1 := by omega
    have hprev : (2 * m) / 2 + 1 = m + 1 := by omega
    simp only [paperSymRankSum] at ih ⊢
    rw [hsplit]
    rw [Finset.sum_range_succ']
    have hShift : ∑ x ∈ Finset.range (m + 1),
        (2 * ((↑(2 * (m + 1)) : Int) - 2 * (↑(x + 1) : Int)) - 1) =
        ∑ x ∈ Finset.range (m + 1), (2 * ((↑(2 * m) : Int) - 2 * (x : Int)) - 1) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      push_cast; ring
    rw [hShift]
    rw [hprev] at ih
    rw [ih]
    have hDiv1 : (2 * (m + 1) * (2 * (m + 1) + 1)) / 2 = (m + 1) * (2 * m + 3) := by
      calc
        (2 * (m + 1) * (2 * (m + 1) + 1)) / 2 = (2 * ((m + 1) * (2 * m + 3))) / 2 := by ring_nf
        _ = (m + 1) * (2 * m + 3) := Nat.mul_div_right _ (by omega)
    have hDiv0 : (2 * m * (2 * m + 1)) / 2 = m * (2 * m + 1) := by
      calc
        (2 * m * (2 * m + 1)) / 2 = (2 * (m * (2 * m + 1))) / 2 := by ring_nf
        _ = m * (2 * m + 1) := Nat.mul_div_right _ (by omega)
    rw [hDiv1, hDiv0]
    push_cast
    ring

/-- **Erratum `[YeLim16-E1]` Repaired Summation Identity:**
For every `n : ℕ`, `repairedSymRankSum n = n * (n + 1) / 2`. -/
theorem sym_e1_repaired_sum_eq (n : Nat) :
    repairedSymRankSum n = n * (n + 1) / 2 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | h1
    · simp [repairedSymRankSum]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt h1) with rfl | h2
    · simp [repairedSymRankSum]
    have hidx : (n + 1) / 2 = ((n - 2) + 1) / 2 + 1 := by omega
    simp only [repairedSymRankSum] at ih ⊢
    rw [hidx, Finset.sum_range_succ']
    have hShift : ∑ x ∈ Finset.range (((n - 2) + 1) / 2), (2 * (n - 2 * (x + 1)) - 1) =
        ∑ x ∈ Finset.range (((n - 2) + 1) / 2), (2 * ((n - 2) - 2 * x) - 1) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.mem_range] at hx
      congr 1; omega
    rw [hShift, ih (n - 2) (by omega)]
    have hEvenDiv : (n * (n + 1)) = (n - 2) * (n - 1) + 2 * (2 * n - 1) := by
      zify [show 2 ≤ n by omega, show 1 ≤ n by omega, show 1 ≤ 2 * n by omega]; ring
    have hRem : (2 * n - 1) + ((n - 2) * ((n - 2) + 1)) / 2 = n * (n + 1) / 2 := by
      have hSub : (n - 2) + 1 = n - 1 := by omega
      rw [hSub, hEvenDiv, Nat.add_mul_div_left _ _ (by omega)]
      omega
    simpa [Nat.add_comm] using hRem

/-- Boundary-matching Hankel coefficients for peeling row/col `0` and row/col `m + 1` of a
symmetric `(m + 2) × (m + 2)` matrix `A`. -/
def symBoundaryHankelCoeff {F : Type*} (n : Nat) (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) F) : Fin (2 * n - 1) → F := fun d =>
  if hd : d.val < n then A ⟨0, hn⟩ ⟨d.val, hd⟩
  else A ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ ⟨d.val - (n - 1), by omega⟩

/-- **Recursive Symmetric-to-Hankel Peeling Step (`Eq. (14.4)`):**
Any bilinear decomposition of `Hank_{m+2}` in `2(m+2) - 1` mults and of `Sym_m` in `r_inner`
mults yields a decomposition of `Sym_{m+2}` in `(2 * (m + 2) - 1) + r_inner` mults. -/
theorem sym_peeling_hankel_plus_interior {F : Type*} [CommRing F] {m r_inner : Nat}
    (hHank : HasBilinearDecomp (subspaceMatVecTensor (hankBasis F (m + 2))) (2 * (m + 2) - 1))
    (hInner : HasBilinearDecomp (subspaceMatVecTensor (symBasis F m)) r_inner) :
    HasBilinearDecomp (subspaceMatVecTensor (symBasis F (m + 2)))
      ((2 * (m + 2) - 1) + r_inner) := by
  obtain ⟨D_H⟩ := hHank
  obtain ⟨D_I⟩ := hInner
  let n := m + 2
  have hn : 1 ≤ n := by omega
  let c_H : Fin (upperTriSupport n).card → Fin (2 * n - 1) → F :=
    fun l => symBoundaryHankelCoeff n hn (symBasis F n l)
  let H_part : Fin (upperTriSupport n).card → Matrix (Fin n) (Fin n) F :=
    fun l => ∑ d : Fin (2 * n - 1), c_H l d • hankBasis F n d
  let R_mat : Fin (upperTriSupport n).card → Matrix (Fin n) (Fin n) F :=
    fun l => symBasis F n l - H_part l
  let S_inner : Fin (upperTriSupport n).card → Matrix (Fin m) (Fin m) F :=
    fun l r c => R_mat l r.succ.castSucc c.succ.castSucc
  let c_I : Fin (upperTriSupport n).card → Fin (upperTriSupport m).card → F :=
    fun l q =>
      let pq := ((upperTriSupport m).equivFin.symm q).1
      S_inner l pq.1 pq.2
  have hSymBasis_symm : ∀ l (i j : Fin n), symBasis F n l i j = symBasis F n l j i := by
    intro l i j
    simp only [symBasis]
    by_cases h : (i, j) = ((upperTriSupport n).equivFin.symm l).1 ∨
        (j, i) = ((upperTriSupport n).equivFin.symm l).1
    · have h' : (j, i) = ((upperTriSupport n).equivFin.symm l).1 ∨
          (i, j) = ((upperTriSupport n).equivFin.symm l).1 := h.symm
      simp [h, h']
    · have h' : ¬ ((j, i) = ((upperTriSupport n).equivFin.symm l).1 ∨
          (i, j) = ((upperTriSupport n).equivFin.symm l).1) := fun h0 => h h0.symm
      simp [h, h']
  have hH_eval : ∀ l (i j : Fin n),
      H_part l i j = c_H l ⟨i.val + j.val, by omega⟩ := by
    intro l i j
    simp only [H_part, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hankBasis]
    rw [Finset.sum_eq_single ⟨i.val + j.val, by omega⟩]
    · simp
    · intro d _ hne
      have hne' : i.val + j.val ≠ d.val := fun h => hne (Fin.ext h.symm)
      simp [hne']
    · intro h; exact absurd (Finset.mem_univ _) h
  have hBorder0 : ∀ l (i j : Fin n),
      i.val = 0 ∨ i.val = n - 1 ∨ j.val = 0 ∨ j.val = n - 1 →
      R_mat l i j = 0 := by
    intro l i j hborder
    have hi_lt := i.isLt; have hj_lt := j.isLt
    simp only [R_mat, Matrix.sub_apply, hH_eval, c_H, symBoundaryHankelCoeff]
    rcases hborder with hi0 | hin | hj0 | hjn
    · have hlt : i.val + j.val < n := by omega
      simp only [hlt, ↓reduceDIte]
      have h1 : (⟨0, hn⟩ : Fin n) = i := Fin.ext hi0.symm
      have h2 : (⟨i.val + j.val, hlt⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
      rw [h1, h2, sub_self]
    · by_cases hjz : j.val = 0
      · have hlt : i.val + j.val < n := by omega
        simp only [hlt, ↓reduceDIte]
        have h1 : (⟨0, hn⟩ : Fin n) = j := Fin.ext hjz.symm
        have h2 : (⟨i.val + j.val, hlt⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
        rw [h1, h2, hSymBasis_symm l i j, sub_self]
      · have hge : ¬ (i.val + j.val < n) := by omega
        simp only [hge, ↓reduceDIte]
        have h1 : (⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ : Fin n) = i := Fin.ext hin.symm
        have h2 : (⟨i.val + j.val - (n - 1), by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
        rw [h1, h2, sub_self]
    · have hlt : i.val + j.val < n := by omega
      simp only [hlt, ↓reduceDIte]
      have h1 : (⟨0, hn⟩ : Fin n) = j := Fin.ext hj0.symm
      have h2 : (⟨i.val + j.val, hlt⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
      rw [h1, h2, hSymBasis_symm l i j, sub_self]
    · by_cases hiz : i.val = 0
      · have hlt : i.val + j.val < n := by omega
        simp only [hlt, ↓reduceDIte]
        have h1 : (⟨0, hn⟩ : Fin n) = i := Fin.ext hiz.symm
        have h2 : (⟨i.val + j.val, hlt⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
        rw [h1, h2, sub_self]
      · have hge : ¬ (i.val + j.val < n) := by omega
        simp only [hge, ↓reduceDIte]
        have h1 : (⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ : Fin n) = j := Fin.ext hjn.symm
        have h2 : (⟨i.val + j.val - (n - 1), by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
        rw [h1, h2, hSymBasis_symm l i j, sub_self]
  have hS_inner_symm : ∀ l (a b : Fin m), S_inner l a b = S_inner l b a := by
    intro l a b
    simp only [S_inner, R_mat, Matrix.sub_apply, hH_eval, hSymBasis_symm l, Nat.add_comm]
  have hInnerExpand : ∀ l (a b : Fin m),
      (∑ q : Fin (upperTriSupport m).card, c_I l q * symBasis F m q a b) = S_inner l a b := by
    intro l a b
    rcases le_total a.val b.val with hab | hba
    · let q₀ := (upperTriSupport m).equivFin ⟨(a, b), by simpa [upperTriSupport] using hab⟩
      rw [Finset.sum_eq_single q₀]
      · simp [c_I, symBasis, q₀]
      · intro q _ hne
        let pq := ((upperTriSupport m).equivFin.symm q).1
        have hpqMem : pq ∈ upperTriSupport m := ((upperTriSupport m).equivFin.symm q).2
        have hpqLe : pq.1.val ≤ pq.2.val := by simpa [upperTriSupport] using hpqMem
        have hnot : ¬ ((a, b) = pq ∨ (b, a) = pq) := by
          rintro (h1 | h2)
          · apply hne
            have heq : ((upperTriSupport m).equivFin.symm q) =
                ⟨(a, b), by simpa [upperTriSupport] using hab⟩ := Subtype.ext h1.symm
            exact ((upperTriSupport m).equivFin.symm_apply_eq).mp heq
          · have h12 : b = pq.1 ∧ a = pq.2 := Prod.ext_iff.mp h2
            have hab_eq : a = b := Fin.ext (by omega)
            apply hne
            have heq : ((upperTriSupport m).equivFin.symm q) =
                ⟨(a, b), by simpa [upperTriSupport] using hab⟩ :=
              Subtype.ext (Prod.ext (hab_eq.trans h12.1) (hab_eq.symm.trans h12.2) |>.symm)
            exact ((upperTriSupport m).equivFin.symm_apply_eq).mp heq
        change c_I l q * (if (a, b) = pq ∨ (b, a) = pq then 1 else 0) = 0
        simp [hnot]
      · intro h; exact absurd (Finset.mem_univ q₀) h
    · let q₀ := (upperTriSupport m).equivFin ⟨(b, a), by simpa [upperTriSupport] using hba⟩
      rw [Finset.sum_eq_single q₀]
      · simp [c_I, symBasis, q₀, hS_inner_symm l b a]
      · intro q _ hne
        let pq := ((upperTriSupport m).equivFin.symm q).1
        have hpqMem : pq ∈ upperTriSupport m := ((upperTriSupport m).equivFin.symm q).2
        have hpqLe : pq.1.val ≤ pq.2.val := by simpa [upperTriSupport] using hpqMem
        have hnot : ¬ ((a, b) = pq ∨ (b, a) = pq) := by
          rintro (h1 | h2)
          · have h12 : a = pq.1 ∧ b = pq.2 := Prod.ext_iff.mp h1
            have hab_eq : b = a := Fin.ext (by omega)
            apply hne
            have heq : ((upperTriSupport m).equivFin.symm q) =
                ⟨(b, a), by simpa [upperTriSupport] using hba⟩ :=
              Subtype.ext (Prod.ext (hab_eq.trans h12.1) (hab_eq.symm.trans h12.2) |>.symm)
            exact ((upperTriSupport m).equivFin.symm_apply_eq).mp heq
          · apply hne
            have heq : ((upperTriSupport m).equivFin.symm q) =
                ⟨(b, a), by simpa [upperTriSupport] using hba⟩ := Subtype.ext h2.symm
            exact ((upperTriSupport m).equivFin.symm_apply_eq).mp heq
        change c_I l q * (if (a, b) = pq ∨ (b, a) = pq then 1 else 0) = 0
        simp [hnot]
      · intro h; exact absurd (Finset.mem_univ q₀) h
  let leftD : Fin ((2 * n - 1) + r_inner) → Fin (upperTriSupport n).card → F := fun t l =>
    Fin.addCases (fun t₁ => ∑ d : Fin (2 * n - 1), D_H.left t₁ d * c_H l d)
      (fun t₂ => ∑ q : Fin (upperTriSupport m).card, D_I.left t₂ q * c_I l q) t
  let midD : Fin ((2 * n - 1) + r_inner) → Fin n → F := fun t j =>
    Fin.addCases (fun t₁ => D_H.mid t₁ j)
      (fun t₂ => if hj0 : j.val = 0 then 0 else if hjn : j.val = n - 1 then 0
        else D_I.mid t₂ ⟨j.val - 1, by omega⟩) t
  let rightD : Fin ((2 * n - 1) + r_inner) → Fin n → F := fun t i =>
    Fin.addCases (fun t₁ => D_H.right t₁ i)
      (fun t₂ => if hi0 : i.val = 0 then 0 else if hin : i.val = n - 1 then 0
        else D_I.right t₂ ⟨i.val - 1, by omega⟩) t
  refine ⟨⟨leftD, midD, rightD, fun l j i => ?_⟩⟩
  rw [Fin.sum_univ_add]
  have hFirst : (∑ t₁ : Fin (2 * n - 1),
      leftD (Fin.castAdd r_inner t₁) l * midD (Fin.castAdd r_inner t₁) j *
        rightD (Fin.castAdd r_inner t₁) i) = H_part l i j := by
    simp only [leftD, midD, rightD, Fin.addCases_left]
    calc
      ∑ t₁ : Fin (2 * n - 1),
          (∑ d : Fin (2 * n - 1), D_H.left t₁ d * c_H l d) * D_H.mid t₁ j * D_H.right t₁ i
          = ∑ d : Fin (2 * n - 1), c_H l d *
              ∑ t₁ : Fin (2 * n - 1), D_H.left t₁ d * D_H.mid t₁ j * D_H.right t₁ i := by
            have h1 : ∀ t₁, (∑ d : Fin (2 * n - 1), D_H.left t₁ d * c_H l d) *
                D_H.mid t₁ j * D_H.right t₁ i =
                ∑ d : Fin (2 * n - 1), c_H l d *
                  (D_H.left t₁ d * D_H.mid t₁ j * D_H.right t₁ i) := by
              intro t₁
              rw [Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun d _ => by ring
            simp_rw [h1]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [← Finset.mul_sum]
      _ = ∑ d : Fin (2 * n - 1), c_H l d * subspaceMatVecTensor (hankBasis F n) d j i := by
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [D_H.decomp d j i]
      _ = H_part l i j := by
            simp only [H_part, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
              subspaceMatVecTensor]
  have hSecond : (∑ t₂ : Fin r_inner,
      leftD (Fin.natAdd (2 * n - 1) t₂) l * midD (Fin.natAdd (2 * n - 1) t₂) j *
        rightD (Fin.natAdd (2 * n - 1) t₂) i) = R_mat l i j := by
    simp only [leftD, midD, rightD, Fin.addCases_right]
    by_cases hBorder : i.val = 0 ∨ i.val = n - 1 ∨ j.val = 0 ∨ j.val = n - 1
    · rw [hBorder0 l i j hBorder]
      refine Finset.sum_eq_zero fun t₂ _ => ?_
      rcases hBorder with hi0 | hin | hj0 | hjn
      · simp [hi0]
      · simp [hin]
      · simp [hj0]
      · simp [hjn]
    · push Not at hBorder
      rcases hBorder with ⟨hi0, hin, hj0, hjn⟩
      simp only [hi0, hin, hj0, hjn, ↓reduceDIte]
      let a : Fin m := ⟨i.val - 1, by have := i.isLt; omega⟩
      let b : Fin m := ⟨j.val - 1, by have := j.isLt; omega⟩
      calc
        ∑ t₂ : Fin r_inner,
            (∑ q : Fin (upperTriSupport m).card, D_I.left t₂ q * c_I l q) *
              D_I.mid t₂ b * D_I.right t₂ a
            = ∑ q : Fin (upperTriSupport m).card, c_I l q *
                ∑ t₂ : Fin r_inner, D_I.left t₂ q * D_I.mid t₂ b * D_I.right t₂ a := by
              have h1 : ∀ t₂, (∑ q : Fin (upperTriSupport m).card, D_I.left t₂ q * c_I l q) *
                  D_I.mid t₂ b * D_I.right t₂ a =
                  ∑ q : Fin (upperTriSupport m).card, c_I l q *
                    (D_I.left t₂ q * D_I.mid t₂ b * D_I.right t₂ a) := by
                intro t₂
                rw [Finset.sum_mul, Finset.sum_mul]
                refine Finset.sum_congr rfl fun q _ => by ring
              simp_rw [h1]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun q _ => ?_
              rw [← Finset.mul_sum]
        _ = ∑ q : Fin (upperTriSupport m).card, c_I l q * symBasis F m q a b := by
              refine Finset.sum_congr rfl fun q _ => ?_
              rw [← D_I.decomp q b a]
              rfl
        _ = S_inner l a b := hInnerExpand l a b
        _ = R_mat l i j := by
              simp only [S_inner, a, b]
              congr 1 <;> exact Fin.ext (by have := i.isLt; have := j.isLt; simp; omega)
  rw [hFirst, hSecond]
  simp only [R_mat, Matrix.sub_apply, subspaceMatVecTensor]
  ring

-- Helper restricting an injective point family on `Fin N` down to `Fin k` (`k ≤ N`).
private theorem exists_injective_prefix {F : Type*} {N k : Nat} (hk : k ≤ N)
    (hpts : ∃ pts : Fin N → F, Function.Injective pts) :
    ∃ pts : Fin k → F, Function.Injective pts := by
  obtain ⟨pts, hinj⟩ := hpts
  exact ⟨fun i => pts ⟨i.val, by omega⟩, fun a b hab => Fin.ext (Fin.mk.inj (hinj hab))⟩

/-- **Theorem 14.1 (Repaired Symmetric Matrix–Vector Rank):**
For any `n : ℕ` and any field `F` with `2n - 1` distinct points (in particular every infinite
field), `bilinearRank (subspaceMatVecTensor (symBasis F n)) = n * (n + 1) / 2`. -/
theorem prop14_1_sym_rank_eq {F : Type*} [Field F] {n : Nat}
    (hpts : ∃ pts : Fin (2 * n - 1) → F, Function.Injective pts) :
    bilinearRank (subspaceMatVecTensor (symBasis F n)) = n * (n + 1) / 2 := by
  apply le_antisymm
  · induction n using Nat.strongRecOn with
    | ind n ih =>
      rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | h1
      · rw [bilinearRank_le_iff]
        have hCard0 : (upperTriSupport 0).card = 0 := by
          have := upperTriSupport_card_mul_two 0; omega
        refine ⟨⟨Fin.elim0, Fin.elim0, Fin.elim0, fun l => ?_⟩⟩
        have hlLt : (l : Nat) < (upperTriSupport 0).card := l.isLt
        omega
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt h1) with rfl | h2
      · rw [bilinearRank_le_iff]
        refine ⟨⟨(fun _ _ => 1), (fun _ _ => 1), (fun _ _ => 1), fun l j i => ?_⟩⟩
        fin_cases i; fin_cases j
        let p := ((upperTriSupport (Nat.succ 0)).equivFin.symm l).1
        have hp1 : p.1 = 0 := Fin.ext (by have := p.1.isLt; dsimp; omega)
        have hp2 : p.2 = 0 := Fin.ext (by have := p.2.isLt; dsimp; omega)
        have hp0 : ((upperTriSupport (Nat.succ 0)).equivFin.symm l).1 = (0, 0) := Prod.ext hp1 hp2
        simp [subspaceMatVecTensor, symBasis, hp0]
      · obtain ⟨m, hm_eq⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
        subst hm_eq
        have hptsInner := exists_injective_prefix (show 2 * m - 1 ≤ 2 * (m + 2) - 1 by omega) hpts
        have hInnerRank : bilinearRank (subspaceMatVecTensor (symBasis F m)) ≤
            m * (m + 1) / 2 := ih m (by omega) hptsInner
        have hInnerDecomp : HasBilinearDecomp (subspaceMatVecTensor (symBasis F m))
            (m * (m + 1) / 2) := (bilinearRank_le_iff _).mp hInnerRank
        have hHankRank : bilinearRank (subspaceMatVecTensor (hankBasis F (m + 2))) ≤
            2 * (m + 2) - 1 := (cor10_1_hank_rank_eq (by omega) hpts).le
        have hHankDecomp : HasBilinearDecomp (subspaceMatVecTensor (hankBasis F (m + 2)))
            (2 * (m + 2) - 1) := (bilinearRank_le_iff _).mp hHankRank
        have hComb := sym_peeling_hankel_plus_interior hHankDecomp hInnerDecomp
        have hLe := (bilinearRank_le_iff _).mpr hComb
        have hSum : (2 * (m + 2) - 1) + m * (m + 1) / 2 = (m + 2) * (m + 2 + 1) / 2 := by
          have hStep : (m + 2) * (m + 2 + 1) = m * (m + 1) + 2 * (2 * (m + 2) - 1) := by
            zify [show 1 ≤ 2 * (m + 2) by omega]
            ring
          rw [hStep, Nat.add_mul_div_left _ _ (by omega), Nat.add_comm]
        exact hLe.trans (le_of_eq hSum)
  · have hGe := prop3_2_rank_ge_of_linearIndependent (symBasis F n) (symBasis_linearIndependent n)
    have hCard := upperTriSupport_card_mul_two n
    omega

/-- **Theorem 14.1 over Infinite Fields:** For any `n : ℕ` over any infinite field `F`,
`bilinearRank (subspaceMatVecTensor (symBasis F n)) = n * (n + 1) / 2`. -/
theorem prop14_1_sym_rank_eq_of_infinite {F : Type*} [Field F] [Infinite F] (n : Nat) :
    bilinearRank (subspaceMatVecTensor (symBasis F n)) = n * (n + 1) / 2 :=
  prop14_1_sym_rank_eq (exists_injective_fin_of_infinite F (2 * n - 1))

/-- **Exact `4 × 4` Symmetric Witness (`7 + 3 = 10` mults, 2-Layer Peeling):**
Whenever `F` has `7` distinct points (e.g., `ℚ` or `ZMod 7`), `4 × 4` symmetric matrix–vector
multiplication has exact bilinear rank `10` (refuting the `9` value from `[YeLim16-E1]`). -/
theorem sym4_exact_rank_ten {F : Type*} [Field F]
    (hpts : ∃ pts : Fin 7 → F, Function.Injective pts) :
    bilinearRank (subspaceMatVecTensor (symBasis F 4)) = 10 :=
  prop14_1_sym_rank_eq hpts

end PNP.YeLim16StructuredRankCore


