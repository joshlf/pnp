/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.TotalUnimodularityCharacterizationsCore
import PNP.BrandenHuhLorentzianCore
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Seymour's `R₁₀`, Regular-Matroid Sums, and Tutte's Excluded Minors

This module studies Seymour's regular matroid `R₁₀`, the matrix sums that build regular
matroids, and Tutte's excluded minors, using the exact total-unimodularity checker of
`PNP.TotalUnimodularityCharacterizationsCore`.

1. **Column matroids.** `ColsDependent A S` (a nonzero integer kernel vector supported on `S`)
   and `IsColBasis A cs` (a nonsingular square column submatrix). A nonzero square minor makes
   its columns independent (`not_colsDependent_of_listDet_ne_zero`), which turns finite minor
   checks into girth statements (`not_colsDependent_of_minor_check`).
2. **`R₁₀`.** `A_{R₁₀}` is the symmetric circulant matrix with first row `[-1, 1, 0, 0, 1]`. It is
   totally unimodular with determinant `1`, so `[I₅ | A_{R₁₀}]` represents a regular matroid
   (`r10Rep_isTotallyUnimodular`). The matroid has exactly `162` bases (`r10_basis_count`), girth
   `4` (`r10_girth_four`), and is self-dual under `i ↦ i + 5 (mod 10)` (`r10_self_dual`).
3. **Not graphic (Mantel).** Every `10`-edge graph on `6` vertices contains a triangle
   (`mantel_six`, sharp by `K₃,₃`). Hence every directed graph with `10` arcs on `6` vertices has a
   dependent set of at most `3` incidence columns (`digraph_six_short_dependency`), and since
   `R₁₀` has girth `4` it is not the cycle matroid of any such graph
   (`r10_not_graphic_on_six_vertices`). A connected graphic representation of a rank-`5`
   matroid has exactly `6` vertices, and `R₁₀` is self-dual, so this is the counting core of the
   classical argument that `R₁₀` is neither graphic nor cographic; the reduction from arbitrary
   graphs to connected six-vertex graphs is not formalized here.
4. **Two-pivot `{0, 1}` representation.** Pivoting `A_{R₁₀}` on `(0, 0)` and then on `(1, 2)`,
   followed by sign normalization, gives a totally unimodular `{0, 1}` matrix `A^{01}_{R₁₀}` whose
   standard representation has the same bases up to the relabeling `0 ↔ 5`, `1 ↔ 7`
   (`r10_two_pivot_representation`). A single pivot on a diagonal entry is never
   sign-normalizable, while a single pivot on an off-diagonal entry is
   (`r10_offdiagonal_pivot_normalizable`).
5. **Sums.** Definitions of the `1`-, `2`-, and `3`-sums (`oneSum`, `twoSum`, `threeSum`, with
   the `3`-sum summands `threeSumLeft`, `threeSumRight`). The `1`-sum of two totally unimodular
   matrices is totally unimodular (`oneSum_isTotallyUnimodular`, for arbitrary index types): a
   square submatrix with as many rows as columns in the first block is block diagonal after
   reordering, and otherwise a block of columns is supported on fewer rows
   (`det_eq_zero_of_cols_supported`). Finite totally unimodular instances
   (`sum_witnesses_totallyUnimodular`), and the sign guard: replacing the shared block `a bᵀ` by
   `-a bᵀ` creates a subdeterminant `-2` (`threeSum_sign_guard`).
6. **Excluded minors.** `U₂,₄` is not binary (`u24_not_binary`). The binary representation
   `[I₃ | F]` realizes `BrandenHuhLorentzianCore.fanoMatroid` (`fanoFullRep_realizes_fanoMatroid`),
   and none of the `512` signings of `F` is totally unimodular (`fano_no_tu_signing`); exactly
   `256` of them have largest subdeterminant `2` and the other `256` have `3`
   (`fano_signing_census`). The same holds
   for `F₇*` (`fano_dual_no_tu_signing`).

## Scope

Seymour's decomposition theorem (every regular matroid is built by `1`-, `2`-, and `3`-sums from
graphic matroids, cographic matroids, and `R₁₀`) is not formalized here, and of the closure
theorems only the `1`-sum case is proved in general; the `2`- and `3`-sums are evaluated on finite
instances only. The composition direction of Seymour's theorem has been formalized independently in Lean
by Dvořák, Kolmogorov, Sergeev, and coauthors. Tutte's theorem that `U₂,₄`, `F₇`, `F₇*` are the
only excluded minors is likewise not formalized; the module proves the finite facts about these
three matroids that the theorem relies on.

## References

- P. D. Seymour, *Decomposition of regular matroids*, J. Combin. Theory Ser. B 28 (1980),
  305–359, doi:10.1016/0095-8956(80)90075-1.
- P. D. Seymour, *Recognizing graphic matroids*, Combinatorica 1 (1981), 75–78,
  doi:10.1007/BF02579179.
- R. E. Bixby and D. K. Wagner, *An almost linear-time algorithm for graph realization*, Math.
  Oper. Res. 13 (1988), 99–123, doi:10.1287/moor.13.1.99.
- K. Truemper, *A decomposition theory for matroids. V. Testing of matrix total unimodularity*,
  J. Combin. Theory Ser. B 49 (1990), 241–281, doi:10.1016/0095-8956(90)90030-4.
- M. Walter and K. Truemper, *Implementation of a unimodularity test*, Math. Program. Comput. 5
  (2013), 57–73, doi:10.1007/s12532-012-0048-x.
- W. T. Tutte, *A homotopy theorem for matroids, I, II*, Trans. Amer. Math. Soc. 88 (1958),
  144–174, doi:10.2307/1993243, doi:10.2307/1993244.
-/

set_option linter.unusedSectionVars false

namespace PNP.SeymourR10AndRegularMatroidDecompCore

open Matrix
open PNP.TotalUnimodularityCharacterizationsCore

/-! ## Section 1: Column Matroids of Integer Matrices -/

/-- The columns of `A` indexed by `S` are *dependent* if some nonzero integer vector supported on
`S` lies in the kernel of `A`. Over `ℤ` this is the same as linear dependence over `ℚ`. -/
def ColsDependent {m n : Type*} [Fintype n] (A : Matrix m n ℤ) (S : Finset n) : Prop :=
  ∃ c : n → ℤ, c ≠ 0 ∧ (∀ j ∉ S, c j = 0) ∧ A *ᵥ c = 0

/-- A sorted list `cs` of `m` column indices is a *basis* of the column matroid of
`A : Matrix (Fin m) (Fin n) ℤ` if the square submatrix on these columns is nonsingular. -/
def IsColBasis {m n : Nat} (A : Matrix (Fin m) (Fin n) ℤ) (cs : List (Fin n)) : Prop :=
  listDetU A (List.finRange m) cs ≠ 0

instance {m n : Nat} (A : Matrix (Fin m) (Fin n) ℤ) (cs : List (Fin n)) :
    Decidable (IsColBasis A cs) := by
  unfold IsColBasis
  infer_instance

/-- A nonzero square minor on rows `rs` and columns `cs` makes every column set `S ⊆ cs`
independent. -/
theorem not_colsDependent_of_listDet_ne_zero {m n : Nat} {A : Matrix (Fin m) (Fin n) ℤ}
    {rs : List (Fin m)} {cs : List (Fin n)} {S : Finset (Fin n)} (hcs : cs.Nodup)
    (hlen : cs.length = rs.length) (hS : ∀ j ∈ S, j ∈ cs) (hdet : listDet A rs cs ≠ 0) :
    ¬ ColsDependent A S := by
  rintro ⟨c, hc0, hcS, hAc⟩
  rw [listDet_eq_det A rs cs hlen] at hdet
  set e : Fin rs.length → Fin n := fun t => cs.get (Fin.cast hlen.symm t) with he_def
  have he : e.Injective := (List.nodup_iff_injective_get.mp hcs).comp (Fin.cast_injective _)
  have hsupp : ∀ j, j ∉ Set.range e → c j = 0 := by
    intro j hj
    apply hcS
    intro hjS
    obtain ⟨t, ht⟩ := List.mem_iff_get.mp (hS j hjS)
    exact hj ⟨Fin.cast hlen t, by simpa [e] using ht⟩
  have hv : (A.submatrix rs.get e) *ᵥ (c ∘ e) = 0 := by
    funext t
    have h := congrFun hAc (rs.get t)
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply,
      Pi.zero_apply] at h ⊢
    rw [← h, ← Finset.sum_image (f := fun j => A (rs.get t) j * c j) (fun x _ y _ hxy => he hxy)]
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
    rw [hsupp j (by simpa using hj), mul_zero]
  have hz := Matrix.eq_zero_of_mulVec_eq_zero hdet hv
  apply hc0
  funext j
  by_cases hj : j ∈ Set.range e
  · obtain ⟨t, rfl⟩ := hj
    exact congrFun hz t
  · exact hsupp j hj

/-- Every basis of the column matroid is an independent set of columns. -/
theorem IsColBasis.not_colsDependent {m n : Nat} {A : Matrix (Fin m) (Fin n) ℤ}
    {cs : List (Fin n)} (hcs : cs.Nodup) (hlen : cs.length = m) (h : IsColBasis A cs) :
    ¬ ColsDependent A cs.toFinset :=
  not_colsDependent_of_listDet_ne_zero hcs (by rw [List.length_finRange]; exact hlen)
    (fun j hj => by simpa using hj)
    (by rwa [IsColBasis, listDetU_eq_listDet] at h)

/-- The increasing list of the elements of a finset of `Fin n`. -/
def finsetList {n : Nat} (S : Finset (Fin n)) : List (Fin n) :=
  (List.finRange n).filter fun j => decide (j ∈ S)

/-- Membership in `finsetList S` is membership in `S`. -/
theorem mem_finsetList {n : Nat} (S : Finset (Fin n)) (j : Fin n) : j ∈ finsetList S ↔ j ∈ S := by
  simp [finsetList]

/-- `finsetList S` has no duplicates. -/
theorem finsetList_nodup {n : Nat} (S : Finset (Fin n)) : (finsetList S).Nodup :=
  (List.nodup_finRange n).filter _

/-- `finsetList S` is an increasing sublist of length `S.card` of `List.finRange n`. -/
theorem finsetList_mem_sublistsLen {n : Nat} (S : Finset (Fin n)) :
    finsetList S ∈ List.sublistsLen S.card (List.finRange n) := by
  refine List.mem_sublistsLen.mpr ⟨List.filter_sublist, ?_⟩
  rw [← List.toFinset_card_of_nodup (finsetList_nodup S)]
  congr 1
  ext j
  simp [mem_finsetList]

/-- Girth certificate: if every increasing column list of length `k ≤ g` has some nonzero square
minor, then no set of at most `g` columns is dependent. -/
theorem not_colsDependent_of_minor_check {m n : Nat} {A : Matrix (Fin m) (Fin n) ℤ} {g : ℕ}
    (hchk : ∀ k ≤ g, ∀ cs ∈ List.sublistsLen k (List.finRange n),
      ∃ rs ∈ List.sublistsLen k (List.finRange m), listDet A rs cs ≠ 0)
    (S : Finset (Fin n)) (hS : S.card ≤ g) : ¬ ColsDependent A S := by
  obtain ⟨rs, hrs, hdet⟩ := hchk S.card hS (finsetList S) (finsetList_mem_sublistsLen S)
  have hlen : (finsetList S).length = rs.length := by
    rw [(List.mem_sublistsLen.mp hrs).2, (List.mem_sublistsLen.mp (finsetList_mem_sublistsLen S)).2]
  exact not_colsDependent_of_listDet_ne_zero (finsetList_nodup S) hlen
    (fun j hj => (mem_finsetList S j).mpr hj) hdet

/-! ## Section 2: Seymour's Matroid `R₁₀` -/

/-- Seymour's matrix `A_{R₁₀}`: the symmetric circulant `5 × 5` matrix with first row
`[-1, 1, 0, 0, 1]`. The regular matroid `R₁₀` is the column matroid of `[I₅ | A_{R₁₀}]`. -/
def r10Matrix : Matrix (Fin 5) (Fin 5) ℤ :=
  !![-1, 1, 0, 0, 1;
      1, -1, 1, 0, 0;
      0, 1, -1, 1, 0;
      0, 0, 1, -1, 1;
      1, 0, 0, 1, -1]

/-- The standard representation `[I₅ | A_{R₁₀}]` of `R₁₀`, with columns indexed by `Fin 10`
(the identity columns come first). -/
def r10Rep : Matrix (Fin 5) (Fin 10) ℤ :=
  ![![1, 0, 0, 0, 0, -1, 1, 0, 0, 1],
    ![0, 1, 0, 0, 0, 1, -1, 1, 0, 0],
    ![0, 0, 1, 0, 0, 0, 1, -1, 1, 0],
    ![0, 0, 0, 1, 0, 0, 0, 1, -1, 1],
    ![0, 0, 0, 0, 1, 1, 0, 0, 1, -1]]

/-- `r10Rep` is `[I₅ | A_{R₁₀}]`, i.e. `Matrix.fromCols 1 A_{R₁₀}` with columns reindexed by
`Fin 10`. -/
theorem r10Rep_eq_fromCols : r10Rep =
    (Matrix.fromCols (1 : Matrix (Fin 5) (Fin 5) ℤ) r10Matrix).submatrix id
      (finSumFinEquiv (m := 5) (n := 5)).symm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- `A_{R₁₀}` is a symmetric circulant: it is its own transpose and is invariant under the
cyclic shift `(i, j) ↦ (i + 1, j + 1)`. -/
theorem r10Matrix_symm_circulant :
    r10Matrix.transpose = r10Matrix ∧ ∀ i j : Fin 5, r10Matrix (i + 1) (j + 1) = r10Matrix i j := by
  refine ⟨?_, fun i j => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · fin_cases i <;> fin_cases j <;> rfl

/-- `det A_{R₁₀} = 1`. -/
theorem r10Matrix_det : r10Matrix.det = 1 := by
  rw [det_eq_detLap]
  decide +kernel

/-- `A_{R₁₀}` is totally unimodular (exact checker over all `251` nonempty square submatrices). -/
theorem r10Matrix_isTotallyUnimodular : r10Matrix.IsTotallyUnimodular := by
  rw [isTotallyUnimodular_iff_check]
  decide +kernel

/-- The representation `[I₅ | A_{R₁₀}]` is totally unimodular, so `R₁₀` is regular. -/
theorem r10Rep_isTotallyUnimodular : r10Rep.IsTotallyUnimodular := by
  rw [r10Rep_eq_fromCols]
  exact r10Matrix_isTotallyUnimodular.one_fromCols.submatrix _ _

/-- The `162` bases of `R₁₀`, as increasing lists of column indices. -/
def r10BasesList : List (List (Fin 10)) :=
  [[5, 6, 7, 8, 9], [4, 5, 7, 8, 9], [4, 5, 6, 8, 9], [4, 5, 6, 7, 8], [3, 6, 7, 8, 9],
   [3, 5, 7, 8, 9], [3, 5, 6, 7, 9], [3, 4, 7, 8, 9], [3, 4, 6, 8, 9], [3, 4, 6, 7, 8],
   [3, 4, 5, 8, 9], [3, 4, 5, 7, 9], [3, 4, 5, 7, 8], [3, 4, 5, 6, 9], [3, 4, 5, 6, 7],
   [2, 6, 7, 8, 9], [2, 5, 6, 8, 9], [2, 5, 6, 7, 8], [2, 4, 7, 8, 9], [2, 4, 6, 8, 9],
   [2, 4, 6, 7, 8], [2, 4, 5, 8, 9], [2, 4, 5, 7, 8], [2, 3, 7, 8, 9], [2, 3, 6, 8, 9],
   [2, 3, 6, 7, 9], [2, 3, 6, 7, 8], [2, 3, 5, 8, 9], [2, 3, 5, 7, 8], [2, 3, 5, 6, 9],
   [2, 3, 5, 6, 7], [2, 3, 4, 7, 9], [2, 3, 4, 6, 9], [2, 3, 4, 6, 7], [2, 3, 4, 5, 9],
   [2, 3, 4, 5, 7], [1, 5, 7, 8, 9], [1, 5, 6, 7, 9], [1, 5, 6, 7, 8], [1, 4, 5, 8, 9],
   [1, 4, 5, 7, 9], [1, 4, 5, 6, 9], [1, 4, 5, 6, 8], [1, 4, 5, 6, 7], [1, 3, 7, 8, 9],
   [1, 3, 6, 7, 9], [1, 3, 6, 7, 8], [1, 3, 5, 7, 8], [1, 3, 5, 6, 7], [1, 3, 4, 8, 9],
   [1, 3, 4, 7, 9], [1, 3, 4, 6, 9], [1, 3, 4, 6, 8], [1, 3, 4, 6, 7], [1, 3, 4, 5, 8],
   [1, 3, 4, 5, 7], [1, 3, 4, 5, 6], [1, 2, 7, 8, 9], [1, 2, 6, 7, 9], [1, 2, 6, 7, 8],
   [1, 2, 5, 8, 9], [1, 2, 5, 7, 8], [1, 2, 5, 6, 9], [1, 2, 5, 6, 8], [1, 2, 5, 6, 7],
   [1, 2, 4, 8, 9], [1, 2, 4, 7, 9], [1, 2, 4, 6, 9], [1, 2, 4, 6, 8], [1, 2, 4, 6, 7],
   [1, 2, 4, 5, 9], [1, 2, 4, 5, 8], [1, 2, 4, 5, 7], [1, 2, 3, 8, 9], [1, 2, 3, 6, 9],
   [1, 2, 3, 6, 8], [1, 2, 3, 5, 8], [1, 2, 3, 5, 6], [1, 2, 3, 4, 9], [1, 2, 3, 4, 6],
   [1, 2, 3, 4, 5], [0, 6, 7, 8, 9], [0, 5, 6, 8, 9], [0, 5, 6, 7, 9], [0, 4, 7, 8, 9],
   [0, 4, 6, 8, 9], [0, 4, 6, 7, 8], [0, 4, 5, 8, 9], [0, 4, 5, 7, 9], [0, 4, 5, 6, 9],
   [0, 4, 5, 6, 8], [0, 4, 5, 6, 7], [0, 3, 7, 8, 9], [0, 3, 6, 8, 9], [0, 3, 5, 8, 9],
   [0, 3, 5, 7, 9], [0, 3, 5, 6, 9], [0, 3, 4, 7, 8], [0, 3, 4, 6, 8], [0, 3, 4, 5, 8],
   [0, 3, 4, 5, 7], [0, 3, 4, 5, 6], [0, 2, 6, 7, 9], [0, 2, 6, 7, 8], [0, 2, 5, 6, 9],
   [0, 2, 5, 6, 8], [0, 2, 5, 6, 7], [0, 2, 4, 7, 9], [0, 2, 4, 7, 8], [0, 2, 4, 6, 9],
   [0, 2, 4, 6, 8], [0, 2, 4, 6, 7], [0, 2, 4, 5, 9], [0, 2, 4, 5, 8], [0, 2, 4, 5, 7],
   [0, 2, 3, 7, 9], [0, 2, 3, 7, 8], [0, 2, 3, 6, 9], [0, 2, 3, 6, 8], [0, 2, 3, 5, 9],
   [0, 2, 3, 5, 8], [0, 2, 3, 5, 7], [0, 2, 3, 5, 6], [0, 2, 3, 4, 7], [0, 2, 3, 4, 6],
   [0, 2, 3, 4, 5], [0, 1, 7, 8, 9], [0, 1, 6, 7, 9], [0, 1, 6, 7, 8], [0, 1, 5, 8, 9],
   [0, 1, 5, 7, 9], [0, 1, 5, 6, 9], [0, 1, 5, 6, 8], [0, 1, 5, 6, 7], [0, 1, 4, 8, 9],
   [0, 1, 4, 7, 9], [0, 1, 4, 6, 9], [0, 1, 4, 6, 8], [0, 1, 4, 6, 7], [0, 1, 3, 8, 9],
   [0, 1, 3, 7, 9], [0, 1, 3, 7, 8], [0, 1, 3, 6, 9], [0, 1, 3, 6, 8], [0, 1, 3, 5, 8],
   [0, 1, 3, 5, 7], [0, 1, 3, 5, 6], [0, 1, 3, 4, 8], [0, 1, 3, 4, 7], [0, 1, 3, 4, 6],
   [0, 1, 2, 7, 9], [0, 1, 2, 7, 8], [0, 1, 2, 5, 9], [0, 1, 2, 5, 8], [0, 1, 2, 5, 7],
   [0, 1, 2, 4, 9], [0, 1, 2, 4, 8], [0, 1, 2, 4, 7], [0, 1, 2, 3, 9], [0, 1, 2, 3, 8],
   [0, 1, 2, 3, 5], [0, 1, 2, 3, 4]]

/-- The bases of `R₁₀` are exactly the column lists in `r10BasesList`. -/
theorem r10_bases_eq :
    ((List.finRange 10).sublistsLen 5).filter (fun cs => decide (IsColBasis r10Rep cs)) =
      r10BasesList := by
  decide +kernel

/-- A five-element increasing column list is a basis of `R₁₀` iff it lies in `r10BasesList`. -/
theorem isColBasis_r10Rep_iff {cs : List (Fin 10)} (hcs : cs ∈ (List.finRange 10).sublistsLen 5) :
    IsColBasis r10Rep cs ↔ cs ∈ r10BasesList := by
  rw [← r10_bases_eq, List.mem_filter]
  simp [hcs]

/-- `R₁₀` has exactly `162` bases among the `252` five-element column sets. -/
theorem r10_basis_count :
    ((List.finRange 10).sublistsLen 5).countP (fun cs => decide (IsColBasis r10Rep cs)) = 162 ∧
      ((List.finRange 10).sublistsLen 5).length = 252 := by
  rw [List.countP_eq_length_filter, r10_bases_eq]
  exact ⟨rfl, by decide +kernel⟩

/-- Girth certificate for `R₁₀`: every increasing column list of length at most `3` has a
nonzero square minor. -/
theorem r10Rep_minor_check : ∀ k ≤ 3, ∀ cs ∈ List.sublistsLen k (List.finRange 10),
    ∃ rs ∈ List.sublistsLen k (List.finRange 5), listDet r10Rep rs cs ≠ 0 := by
  decide +kernel

/-- The `4`-circuit `{e₀, e₁, e₂, a₁}` of `R₁₀`: `-e₀ + e₁ - e₂ + a₁ = 0`. -/
def r10Circuit4 : Fin 10 → ℤ :=
  ![-1, 1, -1, 0, 0, 0, 1, 0, 0, 0]

/-- **`R₁₀` has girth `4`.** No set of at most `3` elements is dependent, while
`{0, 1, 2, 6}` is dependent. In particular `R₁₀` is simple and has no triangles. -/
theorem r10_girth_four :
    (∀ S : Finset (Fin 10), S.card ≤ 3 → ¬ ColsDependent r10Rep S) ∧
      ColsDependent r10Rep {0, 1, 2, 6} := by
  refine ⟨fun S hS => not_colsDependent_of_minor_check r10Rep_minor_check S hS, r10Circuit4,
    ?_, ?_, ?_⟩
  · intro h
    have := congrFun h 0
    simp [r10Circuit4] at this
  · intro j hj
    fin_cases j <;> simp_all [r10Circuit4]
  · decide +kernel

/-- The involution `i ↦ i + 5 (mod 10)` exchanging identity columns and `A_{R₁₀}` columns. -/
def shiftFive (j : Fin 10) : Fin 10 :=
  ⟨(j.val + 5) % 10, Nat.mod_lt _ (by decide)⟩

/-- For a column list `cs`, the increasing list of `shiftFive (E \ cs)`, i.e. the image of the
complementary set under the shift. -/
def dualShift (cs : List (Fin 10)) : List (Fin 10) :=
  (List.finRange 10).filter fun j => decide (shiftFive j ∉ cs)

/-- **Self-duality of `R₁₀`.** A five-element set `B` is a basis exactly when
`shiftFive (E \ B)` is a basis, i.e. the dual matroid `R₁₀*` is isomorphic to `R₁₀` via
`i ↦ i + 5`. -/
theorem r10_self_dual : ∀ cs ∈ (List.finRange 10).sublistsLen 5,
    (dualShift cs).length = 5 ∧ (IsColBasis r10Rep cs ↔ IsColBasis r10Rep (dualShift cs)) := by
  have hlen : ∀ cs ∈ (List.finRange 10).sublistsLen 5,
      (dualShift cs).length = 5 ∧ (cs ∈ r10BasesList ↔ dualShift cs ∈ r10BasesList) := by
    decide +kernel
  intro cs hcs
  obtain ⟨h5, hiff⟩ := hlen cs hcs
  have hd : dualShift cs ∈ (List.finRange 10).sublistsLen 5 :=
    List.mem_sublistsLen.mpr ⟨List.filter_sublist, h5⟩
  exact ⟨h5, by rw [isColBasis_r10Rep_iff hcs, isColBasis_r10Rep_iff hd, hiff]⟩

/-! ## Section 3: `R₁₀` Is Not the Cycle Matroid of a Six-Vertex Graph (Mantel) -/

/-- The `15` edges of `K₆`, each written with the smaller endpoint first. -/
def k6Edges : List (Fin 6 × Fin 6) :=
  (List.finRange 6).flatMap fun i => ((List.finRange 6).filter fun j => i < j).map fun j => (i, j)

/-- `k6Edges` has no duplicates. -/
theorem k6Edges_nodup : k6Edges.Nodup := by
  decide +kernel

/-- Membership in `k6Edges` means the first endpoint is smaller. -/
theorem mem_k6Edges_iff : ∀ p : Fin 6 × Fin 6, p ∈ k6Edges ↔ p.1 < p.2 := by
  decide +kernel

/-- An edge list contains a triangle `(x, y), (y, z), (x, z)`. -/
def hasTriangle (es : List (Fin 6 × Fin 6)) : Bool :=
  es.any fun p => es.any fun q => decide (p.2 = q.1) && es.contains (p.1, q.2)

/-- **Mantel's bound on six vertices.** Every `10`-edge subgraph of `K₆` contains a triangle,
since a triangle-free graph on `6` vertices has at most `⌊6² / 4⌋ = 9` edges. -/
theorem mantel_six : ∀ es ∈ List.sublistsLen 10 k6Edges, hasTriangle es = true := by
  decide +kernel

/-- The bound is sharp: `K₃,₃` is a triangle-free graph on `6` vertices with `9` edges. -/
theorem k33_triangle_free :
    let es : List (Fin 6 × Fin 6) :=
      [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)]
    es.length = 9 ∧ List.Sublist es k6Edges ∧ hasTriangle es = false := by
  decide +kernel

/-- The underlying edge of an arc, written with the smaller endpoint first. -/
def undEdge (a : Fin 6 × Fin 6) : Fin 6 × Fin 6 :=
  if a.1 < a.2 then a else a.swap

/-- Arcs with the same underlying edge are equal or reversed. -/
theorem undEdge_eq : ∀ a b : Fin 6 × Fin 6, undEdge a = undEdge b → a = b ∨ a = b.swap := by
  decide +kernel

/-- Orientation sign of an arc relative to an edge: `1` if they agree, `-1` otherwise. -/
def orient (a p : Fin 6 × Fin 6) : ℤ :=
  if a = p then 1 else -1

/-- Orientation signs are nonzero. -/
theorem orient_ne_zero (a p : Fin 6 × Fin 6) : orient a p ≠ 0 := by
  unfold orient
  split_ifs <;> decide

/-- An oriented incidence column, multiplied by its orientation sign, is the incidence column of
the underlying edge. -/
theorem orient_col : ∀ a : Fin 6 × Fin 6, a.1 ≠ a.2 → ∀ v : Fin 6,
    orient a (undEdge a) * ((if v = a.2 then 1 else 0) - (if v = a.1 then 1 else 0)) =
      (if v = (undEdge a).2 then 1 else 0) - (if v = (undEdge a).1 then 1 else 0) := by
  decide +kernel

/-- **Short dependencies in six-vertex graphs.** For every directed graph with `10` arcs on `6`
vertices, some set of at most `3` columns of its incidence matrix is dependent: a loop, a pair of
parallel arcs, or (by `mantel_six`) a triangle. -/
theorem digraph_six_short_dependency (arcs : Fin 10 → Fin 6 × Fin 6) :
    ∃ S : Finset (Fin 10), S.card ≤ 3 ∧ ColsDependent (incidenceMatrix arcs) S := by
  by_cases hloop : ∃ e, (arcs e).1 = (arcs e).2
  · obtain ⟨e, he⟩ := hloop
    refine ⟨{e}, by simp, Pi.single e 1, fun h => by simpa using congrFun h e, ?_, ?_⟩
    · intro j hj
      simp only [Finset.mem_singleton] at hj
      simp [hj]
    · rw [Matrix.mulVec_single_one]
      funext v
      simp [Matrix.col, incidenceMatrix, he]
  push Not at hloop
  by_cases hpar : ∃ e e', e ≠ e' ∧ (arcs e = arcs e' ∨ arcs e = (arcs e').swap)
  · obtain ⟨e, e', hne, h | h⟩ := hpar
    · refine ⟨{e, e'}, Finset.card_le_two.trans (by norm_num), Pi.single e 1 - Pi.single e' 1, fun h0 => ?_, ?_, ?_⟩
      · simpa [Pi.single_apply, hne] using congrFun h0 e
      · intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        simp [hj.1, hj.2]
      · rw [Matrix.mulVec_sub, Matrix.mulVec_single_one, Matrix.mulVec_single_one]
        funext v
        simp [Matrix.col, incidenceMatrix, h]
    · refine ⟨{e, e'}, Finset.card_le_two.trans (by norm_num), Pi.single e 1 + Pi.single e' 1, fun h0 => ?_, ?_, ?_⟩
      · simpa [Pi.single_apply, hne] using congrFun h0 e
      · intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        simp [hj.1, hj.2]
      · rw [Matrix.mulVec_add, Matrix.mulVec_single_one, Matrix.mulVec_single_one]
        funext v
        simp only [Matrix.col, Matrix.transpose_apply, incidenceMatrix, h, Prod.fst_swap,
          Prod.snd_swap, of_apply, Pi.add_apply, Pi.zero_apply]
        ring
  push Not at hpar
  have hinj : (fun e => undEdge (arcs e)).Injective := by
    intro e e' h
    by_contra hne
    rcases undEdge_eq _ _ h with h' | h'
    · exact (hpar e e' hne).1 h'
    · exact (hpar e e' hne).2 h'
  have hmem : ∀ e, undEdge (arcs e) ∈ k6Edges := by
    intro e
    rw [mem_k6Edges_iff]
    have := hloop e
    unfold undEdge
    split_ifs with h
    · exact h
    · simp only [Prod.fst_swap, Prod.snd_swap]
      exact lt_of_le_of_ne (not_lt.mp h) (Ne.symm this)
  set es := k6Edges.filter fun p => decide (∃ e, undEdge (arcs e) = p) with hes_def
  have hes : es ∈ List.sublistsLen 10 k6Edges := by
    refine List.mem_sublistsLen.mpr ⟨List.filter_sublist, ?_⟩
    rw [← List.toFinset_card_of_nodup (k6Edges_nodup.filter _)]
    have : es.toFinset = Finset.univ.image fun e => undEdge (arcs e) := by
      ext p
      simp only [hes_def, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_image,
        Finset.mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · rintro ⟨e, rfl⟩
        exact ⟨hmem e, e, rfl⟩
    rw [this, Finset.card_image_of_injective _ hinj]
    rfl
  have htri := mantel_six es hes
  simp only [hasTriangle, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.contains_iff_mem] at htri
  obtain ⟨p, hp, q, hq, hpq, hr⟩ := htri
  have hget : ∀ x ∈ es, ∃ e, undEdge (arcs e) = x := fun x hx => by
    simpa [hes_def] using (List.mem_filter.mp hx).2
  obtain ⟨e₁, he₁⟩ := hget p hp
  obtain ⟨e₂, he₂⟩ := hget q hq
  obtain ⟨e₃, he₃⟩ := hget _ hr
  have hlt : ∀ x ∈ es, x.1 < x.2 := fun x hx =>
    (mem_k6Edges_iff x).mp (List.mem_filter.mp hx).1
  have hp' := hlt p hp
  have hq' := hlt q hq
  have hr' := hlt _ hr
  have h12 : e₁ ≠ e₂ := by
    rintro rfl
    have hpq' : p = q := he₁.symm.trans he₂
    rw [← hpq'] at hpq
    exact absurd hpq.symm (ne_of_lt hp')
  have h13 : e₁ ≠ e₃ := by
    rintro rfl
    have h' : p = (p.1, q.2) := he₁.symm.trans he₃
    have h2 : p.2 = q.2 := (Prod.ext_iff.mp h').2
    exact absurd (hpq.symm.trans h2) (ne_of_lt hq')
  set c : Fin 10 → ℤ := orient (arcs e₁) p • Pi.single e₁ 1 + orient (arcs e₂) q • Pi.single e₂ 1 -
    orient (arcs e₃) (p.1, q.2) • Pi.single e₃ 1 with hc
  refine ⟨{e₁, e₂, e₃}, Finset.card_le_three, c, fun h0 => ?_, ?_, ?_⟩
  · have hce : c e₁ = orient (arcs e₁) p := by
      simp [hc, h12, h13]
    have := congrFun h0 e₁
    rw [Pi.zero_apply, hce] at this
    exact orient_ne_zero _ _ this
  · intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    simp [hc, hj.1, hj.2.1, hj.2.2]
  · rw [hc, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_smul, Matrix.mulVec_single_one, Matrix.mulVec_single_one,
      Matrix.mulVec_single_one]
    funext v
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.col,
      Matrix.transpose_apply, incidenceMatrix, of_apply, Pi.zero_apply]
    have k₁ := orient_col (arcs e₁) (hloop e₁) v
    have k₂ := orient_col (arcs e₂) (hloop e₂) v
    have k₃ := orient_col (arcs e₃) (hloop e₃) v
    rw [he₁] at k₁
    rw [he₂] at k₂
    rw [he₃] at k₃
    rw [k₁, k₂, k₃, hpq]
    ring

/-- **`R₁₀` is not the cycle matroid of a six-vertex graph.** For every directed graph with `10`
arcs on `6` vertices and every relabeling `π` of the ground set, the dependent sets of the
incidence matrix and of `[I₅ | A_{R₁₀}]` differ. The graph has a dependent set of size at most
`3` (`digraph_six_short_dependency`), while `R₁₀` has girth `4` (`r10_girth_four`). -/
theorem r10_not_graphic_on_six_vertices (arcs : Fin 10 → Fin 6 × Fin 6)
    (π : Equiv.Perm (Fin 10)) :
    ¬ ∀ S : Finset (Fin 10),
      ColsDependent (incidenceMatrix arcs) S ↔ ColsDependent r10Rep (S.map π.toEmbedding) := by
  intro h
  obtain ⟨S, hS, hdep⟩ := digraph_six_short_dependency arcs
  exact r10_girth_four.1 (S.map π.toEmbedding) (by simpa using hS) ((h S).mp hdep)

/-! ## Section 4: The Two-Pivot `{0, 1}` Representation of `R₁₀` -/

/-- Integer pivot of `A` on entry `(p, q)` (with `A p q = ε = ±1`): the pivot entry becomes `-ε`,
row `p` is multiplied by `ε`, column `q` is multiplied by `ε`, and every other entry becomes
`A i j - ε A i q A p j`. Pivoting `[I | A]` exchanges the basis element `p` with the
non-basis element `q`, so it does not change the represented matroid. -/
def pivot {m n : Nat} (A : Matrix (Fin m) (Fin n) ℤ) (p : Fin m) (q : Fin n) :
    Matrix (Fin m) (Fin n) ℤ :=
  Matrix.of fun i j =>
    if i = p ∧ j = q then -A p q
    else if i = p then A p q * A p j
    else if j = q then A p q * A i q
    else A i j - A p q * A i q * A p j

/-- `A` can be turned into a nonnegative matrix by multiplying rows and columns by signs. -/
def IsSignNormalizable {m n : Nat} (A : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  ∃ r : Fin m → Bool, ∃ c : Fin n → Bool, ∀ i j,
    0 ≤ (if r i then 1 else -1) * A i j * (if c j then 1 else -1)

/-- Boolean checker for `IsSignNormalizable`. -/
def signNormCheck {m n : Nat} (A : Matrix (Fin m) (Fin n) ℤ) : Bool :=
  (boolVecs m).any fun r => (boolVecs n).any fun c =>
    (List.finRange m).all fun i => (List.finRange n).all fun j =>
      decide (0 ≤ (if r i then 1 else -1) * A i j * (if c j then 1 else -1))

/-- `signNormCheck` decides `IsSignNormalizable`. -/
theorem signNormCheck_iff {m n : Nat} (A : Matrix (Fin m) (Fin n) ℤ) :
    signNormCheck A = true ↔ IsSignNormalizable A := by
  rw [signNormCheck, any_boolVecs_iff]
  refine exists_congr fun r => ?_
  rw [any_boolVecs_iff]
  refine exists_congr fun c => ?_
  simp [List.all_eq_true]

instance {m n : Nat} (A : Matrix (Fin m) (Fin n) ℤ) : Decidable (IsSignNormalizable A) :=
  decidable_of_iff _ (signNormCheck_iff A)

/-- The `{0, 1}` matrix obtained from `A_{R₁₀}` by pivoting on `(0, 0)` and then on `(1, 2)`,
followed by sign normalization. -/
def r10Matrix01 : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1, 1, 0, 0, 1;
     1, 0, 1, 0, 1;
     1, 1, 1, 1, 1;
     1, 0, 1, 1, 0;
     1, 1, 0, 1, 0]

/-- Row signs used to normalize the two-pivot matrix. -/
def r10RowSigns : Fin 5 → ℤ := ![1, -1, -1, 1, -1]

/-- Column signs used to normalize the two-pivot matrix. -/
def r10ColSigns : Fin 5 → ℤ := ![1, -1, 1, -1, -1]

/-- The standard representation `[I₅ | A^{01}_{R₁₀}]`. -/
def r10Rep01 : Matrix (Fin 5) (Fin 10) ℤ :=
  ![![1, 0, 0, 0, 0, 1, 1, 0, 0, 1],
    ![0, 1, 0, 0, 0, 1, 0, 1, 0, 1],
    ![0, 0, 1, 0, 0, 1, 1, 1, 1, 1],
    ![0, 0, 0, 1, 0, 1, 0, 1, 1, 0],
    ![0, 0, 0, 0, 1, 1, 1, 0, 1, 0]]

/-- `r10Rep01` is `Matrix.fromCols 1 A^{01}_{R₁₀}` with columns reindexed by `Fin 10`. -/
theorem r10Rep01_eq_fromCols : r10Rep01 =
    (Matrix.fromCols (1 : Matrix (Fin 5) (Fin 5) ℤ) r10Matrix01).submatrix id
      (finSumFinEquiv (m := 5) (n := 5)).symm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The element relabeling induced by the two pivots: `0 ↔ 5` and `1 ↔ 7`. -/
def r10PivotPerm : Fin 10 → Fin 10 :=
  ![5, 7, 2, 3, 4, 0, 6, 1, 8, 9]

/-- The image of a column list under `r10PivotPerm`, as an increasing list. -/
def pivotImage (cs : List (Fin 10)) : List (Fin 10) :=
  (List.finRange 10).filter fun j => decide (r10PivotPerm j ∈ cs)

/-- **Two-pivot `{0, 1}` representation of `R₁₀`.**
1. `A^{01}_{R₁₀}` is the sign normalization of the two-pivot matrix
   `pivot (pivot A_{R₁₀} 0 0) 1 2`, and it is a totally unimodular `{0, 1}` matrix.
2. `[I₅ | A^{01}_{R₁₀}]` represents the same matroid: its bases correspond exactly to the bases
   of `[I₅ | A_{R₁₀}]` under the relabeling `0 ↔ 5`, `1 ↔ 7`.
3. A single pivot on any diagonal entry of `A_{R₁₀}` is not sign-normalizable, so starting from
   the diagonal two pivots are needed. -/
theorem r10_two_pivot_representation :
    (r10Matrix01 = Matrix.of fun i j =>
        r10RowSigns i * pivot (pivot r10Matrix 0 0) 1 2 i j * r10ColSigns j) ∧
      (∀ i j, r10Matrix01 i j = 0 ∨ r10Matrix01 i j = 1) ∧
      r10Matrix01.IsTotallyUnimodular ∧ r10Rep01.IsTotallyUnimodular ∧
      (∀ cs ∈ (List.finRange 10).sublistsLen 5,
        (pivotImage cs).length = 5 ∧ (IsColBasis r10Rep01 cs ↔ IsColBasis r10Rep (pivotImage cs))) ∧
      (∀ p : Fin 5, ¬ IsSignNormalizable (pivot r10Matrix p p)) := by
  have hTU : r10Matrix01.IsTotallyUnimodular := by
    rw [isTotallyUnimodular_iff_check]
    decide +kernel
  have h01 : ∀ i j, r10Matrix01 i j = 0 ∨ r10Matrix01 i j = 1 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [r10Matrix01]
  have hpiv : r10Matrix01 = Matrix.of fun i j =>
      r10RowSigns i * pivot (pivot r10Matrix 0 0) 1 2 i j * r10ColSigns j := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hiso : ∀ cs ∈ (List.finRange 10).sublistsLen 5,
      (pivotImage cs).length = 5 ∧ (IsColBasis r10Rep01 cs ↔ pivotImage cs ∈ r10BasesList) := by
    decide +kernel
  refine ⟨hpiv, h01, hTU, ?_, fun cs hcs => ?_, by decide +kernel⟩
  · rw [r10Rep01_eq_fromCols]
    exact hTU.one_fromCols.submatrix _ _
  · obtain ⟨h5, hiff⟩ := hiso cs hcs
    have hp : pivotImage cs ∈ (List.finRange 10).sublistsLen 5 :=
      List.mem_sublistsLen.mpr ⟨List.filter_sublist, h5⟩
    exact ⟨h5, by rw [hiff, isColBasis_r10Rep_iff hp]⟩

/-- A single pivot on an off-diagonal entry already yields a sign-normalizable totally unimodular
matrix, so the two-pivot route above is one of several equivalent normalizations. -/
theorem r10_offdiagonal_pivot_normalizable :
    IsSignNormalizable (pivot r10Matrix 0 1) ∧ (pivot r10Matrix 0 1).IsTotallyUnimodular := by
  refine ⟨by decide +kernel, ?_⟩
  rw [isTotallyUnimodular_iff_check]
  decide +kernel

/-! ## Section 5: One-, Two-, and Three-Sums -/

/-- Reindex a block matrix on `Fin a ⊕ Fin b` by `Fin (a + b)` (and likewise for columns). -/
def finReindex {a b c d : Nat} (M : Matrix (Fin a ⊕ Fin b) (Fin c ⊕ Fin d) ℤ) :
    Matrix (Fin (a + b)) (Fin (c + d)) ℤ :=
  M.submatrix finSumFinEquiv.symm finSumFinEquiv.symm

/-- Reindexing a block matrix does not change total unimodularity. -/
theorem finReindex_isTotallyUnimodular_iff {a b c d : Nat}
    (M : Matrix (Fin a ⊕ Fin b) (Fin c ⊕ Fin d) ℤ) :
    (finReindex M).IsTotallyUnimodular ↔ M.IsTotallyUnimodular :=
  Matrix.reindex_isTotallyUnimodular M finSumFinEquiv finSumFinEquiv

/-- The `1`-sum `A ⊕₁ B = [[A, 0], [0, B]]`. -/
def oneSum {m n m' n' : Type*} (A : Matrix m n ℤ) (B : Matrix m' n' ℤ) :
    Matrix (m ⊕ m') (n ⊕ n') ℤ :=
  Matrix.fromBlocks A 0 0 B

/-- The `2`-sum `[A a] ⊕₂ [bᵀ; B] = [[A, a bᵀ], [0, B]]`. -/
def twoSum {m n m' n' : Type*} (A : Matrix m n ℤ) (a : m → ℤ) (b : n' → ℤ)
    (B : Matrix m' n' ℤ) : Matrix (m ⊕ m') (n ⊕ n') ℤ :=
  Matrix.fromBlocks A (Matrix.vecMulVec a b) 0 B

/-- The `3`-sum `[[A, a, a], [cᵀ, 0, 1]] ⊕₃ [[1, 0, bᵀ], [d, d, B]] = [[A, a bᵀ], [d cᵀ, B]]`. -/
def threeSum {m n m' n' : Type*} (A : Matrix m n ℤ) (a : m → ℤ) (c : n → ℤ)
    (B : Matrix m' n' ℤ) (b : n' → ℤ) (d : m' → ℤ) : Matrix (m ⊕ m') (n ⊕ n') ℤ :=
  Matrix.fromBlocks A (Matrix.vecMulVec a b) (Matrix.vecMulVec d c) B

/-- The left summand `[[A, a, a], [cᵀ, 0, 1]]` of a `3`-sum. -/
def threeSumLeft {m n : Type*} (A : Matrix m n ℤ) (a : m → ℤ) (c : n → ℤ) :
    Matrix (m ⊕ Fin 1) (n ⊕ Fin 2) ℤ :=
  Matrix.fromBlocks A (Matrix.of fun i _ => a i) (Matrix.of fun _ j => c j) !![0, 1]

/-- The right summand `[[1, 0, bᵀ], [d, d, B]]` of a `3`-sum. -/
def threeSumRight {m' n' : Type*} (B : Matrix m' n' ℤ) (b : n' → ℤ) (d : m' → ℤ) :
    Matrix (Fin 1 ⊕ m') (Fin 2 ⊕ n') ℤ :=
  Matrix.fromBlocks !![1, 0] (Matrix.of fun _ j => b j) (Matrix.of fun i _ => d i) B

/-- Absolute determinant is invariant under reindexing rows and columns by two equivalences. -/
theorem natAbs_det_submatrix_equiv₂ {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (N : Matrix κ κ ℤ) (σ τ : ι ≃ κ) :
    (N.submatrix σ τ).det.natAbs = N.det.natAbs := by
  have hπ : N.submatrix σ τ = (N.submatrix σ σ).submatrix id (τ.trans σ.symm) := by
    ext i j
    simp
  rw [hπ, Matrix.det_permute', Matrix.det_submatrix_equiv_self, Int.natAbs_mul, Int.cast_id,
    Int.units_natAbs, one_mul]

/-- A square integer matrix has determinant `0` if some set `C` of its columns is supported on a
set `R` of fewer rows. -/
theorem det_eq_zero_of_cols_supported {k : ℕ} (N : Matrix (Fin k) (Fin k) ℤ)
    (R C : Finset (Fin k)) (hcard : R.card < C.card)
    (hsupp : ∀ i j, j ∈ C → i ∉ R → N i j = 0) : N.det = 0 := by
  let M' : Matrix R C ℚ := fun i j => (N i j : ℚ)
  have hlt : Module.finrank ℚ (R → ℚ) < Module.finrank ℚ (C → ℚ) := by
    simpa [Module.finrank_fintype_fun_eq_card] using hcard
  have hker := LinearMap.ker_ne_bot_of_finrank_lt (f := M'.mulVecLin) hlt
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp hker
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
  let w : Fin k → ℚ := fun j => if h : j ∈ C then v ⟨j, h⟩ else 0
  have hw0 : w ≠ 0 := by
    intro hw
    apply hv0
    funext j
    have := congrFun hw j
    simpa [w, j.2] using this
  have hNw : N.map (Int.castRingHom ℚ) *ᵥ w = 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply]
    have hsplit : ∑ j, (Int.castRingHom ℚ) (N i j) * w j = ∑ j ∈ C, (N i j : ℚ) * w j := by
      rw [← Finset.sum_subset (Finset.subset_univ C)]
      · simp
      · intro j _ hj
        simp [w, hj]
    rw [hsplit, ← Finset.sum_attach]
    by_cases hi : i ∈ R
    · have := congrFun hv ⟨i, hi⟩
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, M'] at this
      rw [← this]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [w, j.2]
    · refine Finset.sum_eq_zero fun j _ => ?_
      simp [hsupp i j j.2 hi]
  have hdq : (N.map (Int.castRingHom ℚ)).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hw0, hNw⟩
  rw [show (N.map (Int.castRingHom ℚ)).det = (Int.castRingHom ℚ) N.det from
    (RingHom.map_det _ N).symm] at hdq
  simpa using hdq

/-- **`1`-sums preserve total unimodularity.** If `A` and `B` are totally unimodular, so is
`A ⊕₁ B = [[A, 0], [0, B]]`. A square submatrix with as many rows as columns in the `A`-block is,
after reordering, block diagonal with a square submatrix of `A` and one of `B`; otherwise some
block of columns is supported on fewer rows and the determinant vanishes. -/
theorem oneSum_isTotallyUnimodular {m n m' n' : Type*} {A : Matrix m n ℤ} {B : Matrix m' n' ℤ}
    (hA : A.IsTotallyUnimodular) (hB : B.IsTotallyUnimodular) :
    (oneSum A B).IsTotallyUnimodular := by
  classical
  rw [isTotallyUnimodular_iff_hasSubdetBound_one]
  intro k f g _ _
  set N := (oneSum A B).submatrix f g with hN
  have hzero : ∀ i j, (f i).isLeft ≠ (g j).isLeft → N i j = 0 := by
    intro i j h
    simp only [hN, Matrix.submatrix_apply, oneSum]
    cases hfi : f i <;> cases hgj : g j <;> simp_all
  let R : Finset (Fin k) := Finset.univ.filter fun i => (f i).isLeft
  let C : Finset (Fin k) := Finset.univ.filter fun j => (g j).isLeft
  rcases lt_trichotomy R.card C.card with hlt | heq | hgt
  · rw [det_eq_zero_of_cols_supported N R C hlt fun i j hj hi => hzero i j (by
      simp only [R, C, Finset.mem_filter, Finset.mem_univ, true_and] at hj hi
      rw [hj]
      simpa using hi)]
    simp
  · let p : Fin k → Prop := fun i => (f i).isLeft = true
    let q : Fin k → Prop := fun j => (g j).isLeft = true
    have hst : Fintype.card {j // q j} = Fintype.card {i // p i} := by
      rw [Fintype.card_subtype, Fintype.card_subtype]
      exact heq.symm
    have hstc : Fintype.card {j // ¬ q j} = Fintype.card {i // ¬ p i} := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, hst]
    let e₁ : {j // q j} ≃ {i // p i} := Fintype.equivOfCardEq hst
    let e₂ : {j // ¬ q j} ≃ {i // ¬ p i} := Fintype.equivOfCardEq hstc
    let σ : {i // p i} ⊕ {i // ¬ p i} ≃ Fin k := Equiv.sumCompl p
    let τ : {i // p i} ⊕ {i // ¬ p i} ≃ Fin k :=
      (Equiv.sumCongr e₁.symm e₂.symm).trans (Equiv.sumCompl q)
    set N' := N.submatrix σ τ with hN'
    have h21 : N'.toBlocks₂₁ = 0 := by
      ext a b
      have ha : (f a.1).isLeft = false := by simpa [p] using a.2
      have hb : (g (e₁.symm b).1).isLeft = true := (e₁.symm b).2
      show N a.1 (e₁.symm b).1 = 0
      exact hzero _ _ (by rw [ha, hb]; decide)
    have hblk : N' = Matrix.fromBlocks N'.toBlocks₁₁ N'.toBlocks₁₂ 0 N'.toBlocks₂₂ := by
      rw [← h21, Matrix.fromBlocks_toBlocks]
    have h11 : N'.toBlocks₁₁.det.natAbs ≤ 1 := by
      have hfL : (fun a : {i // p i} => f a.1) = fun a => Sum.inl ((f a.1).getLeft a.2) :=
        funext fun a => (Sum.inl_getLeft _ _).symm
      have hgL : (fun b : {i // p i} => g (e₁.symm b).1) =
          fun b => Sum.inl ((g (e₁.symm b).1).getLeft (e₁.symm b).2) :=
        funext fun b => (Sum.inl_getLeft _ _).symm
      have hsub : N'.toBlocks₁₁ =
          (oneSum A B).submatrix (fun a : {i // p i} => f a.1) (fun b => g (e₁.symm b).1) := rfl
      rw [hsub, hfL, hgL, ← mem_range_signType_cast_iff]
      exact (Matrix.isTotallyUnimodular_iff_fintype A).mp hA {i // p i} _ _
    have h22 : N'.toBlocks₂₂.det.natAbs ≤ 1 := by
      have hfR : (fun a : {i // ¬ p i} => f a.1) =
          fun a => Sum.inr ((f a.1).getRight (by simpa [p] using a.2)) :=
        funext fun a => (Sum.inr_getRight _ _).symm
      have hgR : (fun b : {i // ¬ p i} => g (e₂.symm b).1) =
          fun b => Sum.inr ((g (e₂.symm b).1).getRight (by simpa [q] using (e₂.symm b).2)) :=
        funext fun b => (Sum.inr_getRight _ _).symm
      have hsub : N'.toBlocks₂₂ =
          (oneSum A B).submatrix (fun a : {i // ¬ p i} => f a.1) (fun b => g (e₂.symm b).1) := rfl
      rw [hsub, hfR, hgR, ← mem_range_signType_cast_iff]
      exact (Matrix.isTotallyUnimodular_iff_fintype B).mp hB {i // ¬ p i} _ _
    rw [← natAbs_det_submatrix_equiv₂ N σ τ, ← hN', hblk, Matrix.det_fromBlocks_zero₂₁,
      Int.natAbs_mul]
    calc _ ≤ 1 * 1 := Nat.mul_le_mul h11 h22
      _ = 1 := rfl
  · have hlt' : Rᶜ.card < Cᶜ.card := by
      rw [Finset.card_compl, Finset.card_compl]
      have := R.card_le_univ
      have := C.card_le_univ
      simp only [Fintype.card_fin] at *
      omega
    rw [det_eq_zero_of_cols_supported N Rᶜ Cᶜ hlt' fun i j hj hi => hzero i j (by
      simp only [R, C, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
        not_not] at hj hi
      rw [hi]
      simpa using hj)]
    simp

/-- Left block of the `3`-sum witness. -/
def sumA : Matrix (Fin 2) (Fin 2) ℤ := !![-1, 0; 1, -1]

/-- Right block of the `3`-sum witness. -/
def sumB : Matrix (Fin 2) (Fin 2) ℤ := !![-1, 0; 0, 0]

/-- Connecting vector `a` of the `3`-sum witness. -/
def sumVa : Fin 2 → ℤ := ![-1, 1]

/-- Connecting vector `b` of the `3`-sum witness. -/
def sumVb : Fin 2 → ℤ := ![-1, 1]

/-- Connecting vector `c` of the `3`-sum witness. -/
def sumVc : Fin 2 → ℤ := ![1, -1]

/-- Connecting vector `d` of the `3`-sum witness. -/
def sumVd : Fin 2 → ℤ := ![1, 1]

/-- **Finite `1`-, `2`-, and `3`-sum witnesses.** For the totally unimodular blocks `sumA`,
`sumB` (and the totally unimodular `3`-sum summands built from them and the connecting vectors),
the `1`-sum, the `2`-sum, and the `3`-sum are totally unimodular. -/
theorem sum_witnesses_totallyUnimodular :
    (finReindex (threeSumLeft sumA sumVa sumVc)).IsTotallyUnimodular ∧
      (finReindex (threeSumRight sumB sumVb sumVd)).IsTotallyUnimodular ∧
      (finReindex (oneSum sumA sumB)).IsTotallyUnimodular ∧
      (finReindex (twoSum sumA sumVa sumVb sumB)).IsTotallyUnimodular ∧
      (finReindex (threeSum sumA sumVa sumVc sumB sumVb sumVd)).IsTotallyUnimodular := by
  simp only [isTotallyUnimodular_iff_check]
  decide +kernel

/-- **Three-sum sign guard.** Flipping the sign of the shared rank-one block, i.e. replacing
`a bᵀ` by `-a bᵀ` in the `3`-sum of `sum_witnesses_totallyUnimodular`, destroys total
unimodularity: the result has a square submatrix of determinant `-2` (rows `1, 2`, columns
`0, 2`), and every square submatrix still has determinant of absolute value at most `2`. -/
theorem threeSum_sign_guard :
    let M := finReindex (threeSum sumA (-sumVa) sumVc sumB sumVb sumVd)
    listDet M [1, 2] [0, 2] = -2 ∧ ¬ M.IsTotallyUnimodular ∧ HasSubdetBound M 2 := by
  refine ⟨by decide +kernel, ?_, ?_⟩
  · rw [isTotallyUnimodular_iff_check]
    decide +kernel
  · rw [← subdetBoundCheck_iff]
    decide +kernel

/-! ## Section 6: Tutte's Excluded Minors `U₂,₄`, `F₇`, `F₇*` -/

/-- **`U₂,₄` is not binary.** There are no four pairwise distinct nonzero vectors in `GF(2)²`
(written as Boolean pairs), so the rank-`2` uniform matroid on `4` elements has no binary
representation, and hence no totally unimodular one. -/
theorem u24_not_binary : ∀ v : Fin 4 → Fin 2 → Bool,
    ¬ ((∀ i, v i ≠ fun _ => false) ∧ ∀ i j, i ≠ j → v i ≠ v j) := by
  decide +kernel

/-- The `{0, 1}` part `F` of the binary standard representation `[I₃ | F]` of the Fano matroid
`F₇`; its columns are `(1,1,0)`, `(1,0,1)`, `(0,1,1)`, `(1,1,1)`. -/
def fanoBinaryRep : Matrix (Fin 3) (Fin 4) ℤ :=
  !![1, 1, 0, 1;
     1, 0, 1, 1;
     0, 1, 1, 1]

/-- The full binary representation `[I₃ | F]` of `F₇`, columns indexed by `Fin 7`. -/
def fanoFullRep : Matrix (Fin 3) (Fin 7) ℤ :=
  !![1, 0, 0, 1, 1, 0, 1;
      0, 1, 0, 1, 0, 1, 1;
      0, 0, 1, 0, 1, 1, 1]

/-- `fanoFullRep` is `Matrix.fromCols 1 F` with columns reindexed by `Fin 7`. -/
theorem fanoFullRep_eq_fromCols : fanoFullRep =
    (Matrix.fromCols (1 : Matrix (Fin 3) (Fin 3) ℤ) fanoBinaryRep).submatrix id
      (finSumFinEquiv (m := 3) (n := 4)).symm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Relabeling from the point labels of `BrandenHuhLorentzianCore.fanoMatroid` to the columns of
`fanoFullRep` (it swaps `2` and `3`). -/
def fanoRelabel : Fin 7 → Fin 7 :=
  ![0, 1, 3, 2, 4, 5, 6]

/-- **The binary representation realizes `fanoMatroid`.** A three-element set `T` is a basis of
`BrandenHuhLorentzianCore.fanoMatroid` exactly when the corresponding `3 × 3` minor of `[I₃ | F]`
is odd, i.e. nonsingular over `GF(2)`. -/
theorem fanoFullRep_realizes_fanoMatroid : ∀ T ∈ (List.finRange 7).sublistsLen 3,
    (T.toFinset ∈ PNP.BrandenHuhLorentzianCore.fanoMatroid.bases ↔
      (listDet fanoFullRep (List.finRange 3) (T.map fanoRelabel)).natAbs % 2 = 1) := by
  decide +kernel

/-- Numbering of the `9` nonzero entries of `F` (row by row); zero entries get the dummy
index `0`. -/
def fanoIdx : Fin 3 → Fin 4 → Fin 9 :=
  ![![0, 1, 0, 2], ![3, 0, 4, 5], ![0, 6, 7, 8]]

/-- The signing of `F` given by `s : Fin 9 → Bool`: the `t`-th nonzero entry becomes `-1` if
`s t` holds and `1` otherwise. -/
def fanoSigning (s : Fin 9 → Bool) : Matrix (Fin 3) (Fin 4) ℤ :=
  Matrix.of fun i j => if fanoBinaryRep i j = 0 then 0 else if s (fanoIdx i j) then -1 else 1

/-- Every signing has the same support as `F`. -/
theorem fanoSigning_support : ∀ s : Fin 9 → Bool, ∀ i j,
    (fanoSigning s i j).natAbs = (fanoBinaryRep i j).natAbs := by
  have hF : ∀ (i : Fin 3) (j : Fin 4), (fanoBinaryRep i j : ℤ) ≠ 0 → (fanoBinaryRep i j : ℤ) = 1 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [fanoBinaryRep]
  intro s i j
  simp only [fanoSigning, Matrix.of_apply]
  by_cases h : fanoBinaryRep i j = 0
  · simp [h]
  · simp only [hF i j h]
    split_ifs <;> simp_all

/-- The values `Δ(S)` of the `512` signings `S` of `F`. -/
def fanoDeltas : List ℕ :=
  (boolVecs 9).map fun s => maxSubdet (fanoSigning s)

/-- One-pass histogram of `fanoDeltas`: no signing has `Δ ≤ 1`, `256` have `Δ = 2`, and `256`
have `Δ = 3`. -/
theorem fanoDeltas_hist : deltaHist fanoDeltas = (0, 256, 256) := by
  decide +kernel

/-- **Exact signing census for `F₇`.** Of the `512` signings of `F`, none has all
subdeterminants in `{0, ±1}` (none is totally unimodular), exactly `256` have largest
subdeterminant `2` (they are bimodular), and the remaining `256` have largest subdeterminant
`3`. -/
theorem fano_signing_census :
    fanoDeltas.length = 512 ∧ fanoDeltas.countP (fun d => decide (d ≤ 1)) = 0 ∧
      fanoDeltas.countP (fun d => decide (d = 2)) = 256 ∧
      fanoDeltas.countP (fun d => decide (d = 3)) = 256 := by
  have h := fanoDeltas_hist
  rw [deltaHist_eq] at h
  simp only [Prod.mk.injEq] at h
  exact ⟨by simp only [fanoDeltas, List.length_map]; decide +kernel, h.1, h.2.1, h.2.2⟩

/-- **`F₇` has no totally unimodular signing (`0 / 512`).** None of the `512` signings of the
binary representation `F` of the Fano matroid is totally unimodular, so neither is `[I₃ | S]`
for any signing `S`. -/
theorem fano_no_tu_signing (s : Fin 9 → Bool) :
    ¬ (fanoSigning s).IsTotallyUnimodular ∧
      ¬ (Matrix.fromCols (1 : Matrix (Fin 3) (Fin 3) ℤ) (fanoSigning s)).IsTotallyUnimodular := by
  have h : ¬ (fanoSigning s).IsTotallyUnimodular := by
    rw [isTotallyUnimodular_iff_maxSubdet_le_one]
    have h0 := fano_signing_census.2.1
    have hz := List.countP_eq_zero.mp h0 (maxSubdet (fanoSigning s))
      (List.mem_map.mpr ⟨s, mem_boolVecs 9 s, rfl⟩)
    simpa using hz
  exact ⟨h, fun h' => h ((Matrix.one_fromCols_isTotallyUnimodular_iff _).mp h')⟩

/-- **`F₇*` has no totally unimodular signing.** The dual Fano matroid is represented by
`[Fᵀ | I₄]`; transposition preserves total unimodularity, so no signing of `Fᵀ` is totally
unimodular. -/
theorem fano_dual_no_tu_signing (s : Fin 9 → Bool) : ¬ (fanoSigning s).transpose.IsTotallyUnimodular :=
  fun h => (fano_no_tu_signing s).1 ((Matrix.transpose_isTotallyUnimodular_iff _).mp h)

end PNP.SeymourR10AndRegularMatroidDecompCore
