/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.List.Sublists
import Mathlib.Data.List.FinRange
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Int.NatAbs

/-!
# Total Unimodularity: Exact Checker, Closure, Network Matrices, and Integrality

This module develops totally unimodular (TU) matrices on top of Mathlib's
`Matrix.IsTotallyUnimodular`: a matrix is TU when every square submatrix (rows and columns chosen
injectively, in any order) has determinant `-1`, `0`, or `1`.

1. **An exact, kernel-evaluable checker.** `detLap` computes determinants by Laplace expansion
   and agrees with `Matrix.det` (`detLap_eq_det`). `HasSubdetBound A Δ` bounds every square
   subdeterminant by `Δ`; TU is the case `Δ = 1`
   (`isTotallyUnimodular_iff_hasSubdetBound_one`). The Boolean checker `subdetBoundCheck`
   enumerates increasing row and column lists and is sound and complete
   (`subdetBoundCheck_iff`, `isTotallyUnimodular_iff_check`). Soundness reorders an arbitrary
   injective choice of rows and columns into increasing order, which changes the determinant
   only by a sign.
2. **Closure.** TU is preserved by transposition, negation, identity blocks, and multiplying rows
   or columns by signs (`isTotallyUnimodular_closure`); subdeterminant bounds pass to
   submatrices.
3. **Network matrices.** Every matrix whose columns have at most one `1` and at most one `-1` is
   TU (`isTotallyUnimodular_of_networkLike`). Consequences: the directed incidence matrix of
   every directed graph is TU (Poincaré, `incidenceMatrix_isTotallyUnimodular`), and so is the
   incidence matrix of every bipartite graph (Kőnig–Egerváry,
   `bipartiteIncidence_isTotallyUnimodular`).
4. **Necessity of two classical criteria.** In a TU matrix every nonsingular square submatrix
   has a row with an odd number of nonzero entries (Camion, `exists_odd_row_of_det_ne_zero`,
   proved by reduction modulo `2`), and no square submatrix has determinant `±2` (Gomory,
   `no_det_two_of_isTotallyUnimodular`).
5. **Hoffman–Kruskal integrality.** If `M` is TU, every basic solution of `{x | M x ≤ c}` with
   integral `c` is integral (`integral_of_isBasicSolution`, via Cramer's rule). Applied to
   `[A; -I]`, every vertex of `{x ≥ 0 | A x ≤ b}` is integral
   (`hoffman_kruskal_integral_vertices`).
6. **Ghouila-Houri and Camion properties** as decidable predicates with exact checkers:
   `HasEquitableBicolorings` (every column subset has a `±1` signing with all row sums in
   `{-1, 0, 1}`) and `HasCamionProperty` (every Eulerian square submatrix has entry sum divisible
   by `4`).
7. **`Δ(A)`.** `maxSubdet A` is the largest absolute subdeterminant, computed by enumeration,
   and `HasSubdetBound A Δ ↔ maxSubdet A ≤ Δ` (`hasSubdetBound_iff_maxSubdet_le`).
8. **Finite witnesses.** The odd triangle has determinant `2`, fails every characterization, and
   has the fractional vertex `(1/2, 1/2, 1/2)` (`oddTriangle_witnesses`). The directed incidence
   matrix of `K₄` (graphic) and a representation of the cographic matroid `M*(K₃,₃)` are TU and
   satisfy both properties (`k4_incidence_witnesses`, `k33_cographic_witnesses`).

## Scope

The following are proved here in general: the integrality direction of Hoffman–Kruskal, total
unimodularity of network-like and incidence matrices, and the necessity of Camion's odd-row
criterion and Gomory's `±2` criterion. The converse of Hoffman–Kruskal (integral vertices for
every integral `b` implies TU), both directions of the Ghouila-Houri theorem, and both directions
of Camion's Eulerian mod-`4` theorem are not formalized in general; these characterizations are
evaluated exactly on the finite witnesses only. Mathlib's TU interface (Dvořák, Kolmogorov,
Sergeev, Mehta) supplies transposition, reindexing, and identity-block closure.

## References

- A. J. Hoffman and J. B. Kruskal, *Integral boundary points of convex polyhedra* (1956),
  reprinted in *50 Years of Integer Programming 1958–2008*, Springer, 2010,
  doi:10.1007/978-3-540-68279-0_3.
- A. Ghouila-Houri, *Caractérisation des matrices totalement unimodulaires*, C. R. Acad. Sci.
  Paris 254 (1962), 1192–1194.
- P. Camion, *Characterization of totally unimodular matrices*, Proc. Amer. Math. Soc. 16
  (1965), 1068–1073, doi:10.1090/S0002-9939-1965-0180568-2.
- W. T. Tutte, *A homotopy theorem for matroids, I, II*, Trans. Amer. Math. Soc. 88 (1958),
  144–174, doi:10.2307/1993243, doi:10.2307/1993244.
- A. Schrijver, *Theory of Linear and Integer Programming*, Wiley, 1986, Chapter 19.
-/

set_option linter.unusedSectionVars false

namespace PNP.TotalUnimodularityCharacterizationsCore

open Matrix

/-! ## Section 1: A Computable Laplace Determinant -/

/-- Determinant of a `k × k` integer matrix by Laplace expansion along the first row. The
definition only uses `List.ofFn`, `Fin.succ`, and `Fin.succAbove`, so the kernel can evaluate it
on concrete matrices. -/
def detLap : (k : Nat) → (Fin k → Fin k → ℤ) → ℤ
  | 0, _ => 1
  | k + 1, M => (List.ofFn fun j : Fin (k + 1) =>
      (-1) ^ (j : Nat) * M 0 j * detLap k (fun i j' => M i.succ (j.succAbove j'))).sum

/-- `detLap` agrees with Mathlib's `Matrix.det`. -/
theorem detLap_eq_det : ∀ (k : Nat) (M : Fin k → Fin k → ℤ), detLap k M = (Matrix.of M).det
  | 0, M => by simp [detLap]
  | k + 1, M => by
    rw [Matrix.det_succ_row_zero, detLap, List.sum_ofFn]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [detLap_eq_det k]
    rfl

/-- Determinant of the square submatrix of `A` with row list `rs` and column list `cs` (in the
listed order). It is `0` when the two lists have different lengths. -/
def listDet {m n : Nat} (A : Matrix (Fin m) (Fin n) ℤ) (rs : List (Fin m)) (cs : List (Fin n)) :
    ℤ :=
  if h : cs.length = rs.length then
    detLap rs.length (fun i j => A (rs.get i) (cs.get (Fin.cast h.symm j)))
  else 0

/-- For lists of equal length, `listDet` is the determinant of the corresponding submatrix. -/
theorem listDet_eq_det {m n : Nat} (A : Matrix (Fin m) (Fin n) ℤ) (rs : List (Fin m))
    (cs : List (Fin n)) (h : cs.length = rs.length) :
    listDet A rs cs = (A.submatrix rs.get (fun j => cs.get (Fin.cast h.symm j))).det := by
  unfold listDet
  split
  · rw [detLap_eq_det]
    rfl
  · contradiction

/-- The position of the unique nonzero entry of `v`, if `v` has exactly one nonzero entry. -/
def unitPos {k : Nat} (v : Fin k → ℤ) : Option (Fin k) :=
  (List.finRange k).find? fun r => v r != 0 && (List.finRange k).all fun i => i == r || v i == 0

/-- If `unitPos v = some r`, every entry of `v` other than `v r` vanishes. -/
theorem unitPos_spec {k : Nat} {v : Fin k → ℤ} {r : Fin k} (h : unitPos v = some r) :
    ∀ i, i ≠ r → v i = 0 := by
  have hp := List.find?_some h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.or_eq_true, beq_iff_eq] at hp
  intro i hi
  rcases hp.2 i with h' | h'
  · exact absurd h' hi
  · simpa using h'

/-- Laplace determinant that first expands along the first column whenever that column has a
single nonzero entry (as for the identity columns of a standard representation `[I | A]`), and
otherwise expands along the first row. -/
def detLapU : (k : Nat) → (Fin k → Fin k → ℤ) → ℤ
  | 0, _ => 1
  | k + 1, M =>
    match unitPos (fun i => M i 0) with
    | some r => (-1) ^ (r : Nat) * M r 0 * detLapU k (fun i j => M (r.succAbove i) j.succ)
    | none => (List.ofFn fun j : Fin (k + 1) =>
        (-1) ^ (j : Nat) * M 0 j * detLapU k (fun i j' => M i.succ (j.succAbove j'))).sum

/-- `detLapU` agrees with Mathlib's `Matrix.det`. -/
theorem detLapU_eq_det : ∀ (k : Nat) (M : Fin k → Fin k → ℤ), detLapU k M = (Matrix.of M).det
  | 0, M => by simp [detLapU]
  | k + 1, M => by
    rw [detLapU]
    split
    · rename_i r hr
      have hz : ∀ i, i ≠ r → M i 0 = 0 := unitPos_spec hr
      rw [Matrix.det_succ_column (Matrix.of M) 0,
        Fintype.sum_eq_single r (fun i hi => by simp [hz i hi]), detLapU_eq_det k]
      simp only [Fin.val_zero, add_zero, Matrix.of_apply, Fin.succAbove_zero]
      rfl
    · rw [Matrix.det_succ_row_zero, List.sum_ofFn]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [detLapU_eq_det k]
      rfl

/-- `listDet` computed with `detLapU`. -/
def listDetU {m n : Nat} (A : Matrix (Fin m) (Fin n) ℤ) (rs : List (Fin m)) (cs : List (Fin n)) :
    ℤ :=
  if h : cs.length = rs.length then
    detLapU rs.length (fun i j => A (rs.get i) (cs.get (Fin.cast h.symm j)))
  else 0

/-- `listDetU` and `listDet` compute the same value. -/
theorem listDetU_eq_listDet {m n : Nat} (A : Matrix (Fin m) (Fin n) ℤ) (rs : List (Fin m))
    (cs : List (Fin n)) : listDetU A rs cs = listDet A rs cs := by
  unfold listDetU listDet
  split
  · rw [detLapU_eq_det, detLap_eq_det]
  · rfl

/-! ## Section 2: Subdeterminant Bounds and the Exact Checker -/

/-- `HasSubdetBound A Δ`: every square submatrix of `A` (rows and columns chosen injectively) has
determinant of absolute value at most `Δ`. Total unimodularity is the case `Δ = 1`. -/
def HasSubdetBound {m n : Type*} (A : Matrix m n ℤ) (Δ : ℕ) : Prop :=
  ∀ (k : ℕ) (f : Fin k → m) (g : Fin k → n), f.Injective → g.Injective →
    (A.submatrix f g).det.natAbs ≤ Δ

/-- An integer lies in the range of `SignType.cast` exactly when its absolute value is at most `1`. -/
theorem mem_range_signType_cast_iff (d : ℤ) : d ∈ Set.range SignType.cast ↔ d.natAbs ≤ 1 := by
  constructor
  · rintro ⟨s, rfl⟩
    cases s <;> simp
  · intro h
    have : d = -1 ∨ d = 0 ∨ d = 1 := by omega
    rcases this with rfl | rfl | rfl
    · exact ⟨SignType.neg, by simp⟩
    · exact ⟨SignType.zero, by simp⟩
    · exact ⟨SignType.pos, by simp⟩

/-- Total unimodularity is exactly the subdeterminant bound `Δ = 1`. -/
theorem isTotallyUnimodular_iff_hasSubdetBound_one {m n : Type*} (A : Matrix m n ℤ) :
    A.IsTotallyUnimodular ↔ HasSubdetBound A 1 := by
  unfold IsTotallyUnimodular HasSubdetBound
  simp only [mem_range_signType_cast_iff]

/-- Subdeterminant bounds are monotone in `Δ`. -/
theorem HasSubdetBound.mono {m n : Type*} {A : Matrix m n ℤ} {Δ Δ' : ℕ} (h : HasSubdetBound A Δ)
    (hle : Δ ≤ Δ') : HasSubdetBound A Δ' :=
  fun k f g hf hg => (h k f g hf hg).trans hle

/-- Every entry of a matrix with subdeterminant bound `Δ` has absolute value at most `Δ`. -/
theorem HasSubdetBound.entry_le {m n : Type*} {A : Matrix m n ℤ} {Δ : ℕ} (h : HasSubdetBound A Δ)
    (i : m) (j : n) : (A i j).natAbs ≤ Δ := by
  have := h 1 (fun _ => i) (fun _ => j) (fun a b _ => Subsingleton.elim a b)
    (fun a b _ => Subsingleton.elim a b)
  simpa [Matrix.det_unique] using this

/-- Subdeterminant bounds pass to submatrices along injective row and column maps. -/
theorem HasSubdetBound.submatrix {m n m' n' : Type*} {A : Matrix m n ℤ} {Δ : ℕ}
    (h : HasSubdetBound A Δ) {f : m' → m} {g : n' → n} (hf : f.Injective) (hg : g.Injective) :
    HasSubdetBound (A.submatrix f g) Δ := by
  intro k f' g' hf' hg'
  rw [Matrix.submatrix_submatrix]
  exact h k _ _ (hf.comp hf') (hg.comp hg')

/-- Subdeterminant bounds are preserved by transposition. -/
theorem HasSubdetBound.transpose {m n : Type*} {A : Matrix m n ℤ} {Δ : ℕ}
    (h : HasSubdetBound A Δ) : HasSubdetBound A.transpose Δ := by
  intro k f g hf hg
  rw [← Matrix.transpose_submatrix, Matrix.det_transpose]
  exact h k g f hg hf

/-- Subdeterminant bounds are preserved by negation. -/
theorem HasSubdetBound.neg {m n : Type*} {A : Matrix m n ℤ} {Δ : ℕ} (h : HasSubdetBound A Δ) :
    HasSubdetBound (-A) Δ := by
  intro k f g hf hg
  have hsub : (-A).submatrix f g = -(A.submatrix f g) := rfl
  rw [hsub, Matrix.det_neg, Int.natAbs_mul, Int.natAbs_pow]
  simpa using h k f g hf hg

/-- The Boolean subdeterminant checker: for every `k ≤ min m n` and every pair of strictly
increasing row and column index lists of length `k`, the corresponding determinant has absolute
value at most `Δ`. -/
def subdetBoundCheck {m n : Nat} (A : Matrix (Fin m) (Fin n) ℤ) (Δ : ℕ) : Bool :=
  (List.range (min m n + 1)).all fun k =>
    (List.sublistsLen k (List.finRange m)).all fun rs =>
      (List.sublistsLen k (List.finRange n)).all fun cs => decide ((listDet A rs cs).natAbs ≤ Δ)

/-- The increasing list of the elements of `Fin m` in the range of `f`. -/
def rangeList {m k : Nat} (f : Fin k → Fin m) : List (Fin m) :=
  (List.finRange m).filter fun i => decide (∃ x, f x = i)

/-- `rangeList f` is a sublist of `List.finRange m`. -/
theorem rangeList_sublist {m k : Nat} (f : Fin k → Fin m) :
    List.Sublist (rangeList f) (List.finRange m) :=
  List.filter_sublist

/-- `rangeList f` has no duplicates. -/
theorem rangeList_nodup {m k : Nat} (f : Fin k → Fin m) : (rangeList f).Nodup :=
  (List.nodup_finRange m).filter _

/-- Membership in `rangeList f` is membership in the range of `f`. -/
theorem mem_rangeList {m k : Nat} (f : Fin k → Fin m) (i : Fin m) :
    i ∈ rangeList f ↔ ∃ x, f x = i := by
  simp [rangeList]

/-- For injective `f`, `rangeList f` has length `k`. -/
theorem rangeList_length {m k : Nat} {f : Fin k → Fin m} (hf : f.Injective) :
    (rangeList f).length = k := by
  rw [← List.toFinset_card_of_nodup (rangeList_nodup f)]
  have : (rangeList f).toFinset = Finset.univ.image f := by
    ext i
    simp [mem_rangeList, eq_comm]
  rw [this, Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]

/-- The position map `Fin k → Fin (rangeList f).length` sending `x` to the index of `f x`. -/
def rangeIdx {m k : Nat} (f : Fin k → Fin m) (x : Fin k) : Fin (rangeList f).length :=
  ⟨(rangeList f).idxOf (f x), List.idxOf_lt_length_of_mem ((mem_rangeList f _).mpr ⟨x, rfl⟩)⟩

/-- `rangeList f` at position `rangeIdx f x` is `f x`. -/
theorem rangeList_get_rangeIdx {m k : Nat} (f : Fin k → Fin m) (x : Fin k) :
    (rangeList f).get (rangeIdx f x) = f x := by
  simp [rangeIdx, List.getElem_idxOf]

/-- For injective `f`, `rangeIdx f` is a bijection. -/
theorem rangeIdx_bijective {m k : Nat} {f : Fin k → Fin m} (hf : f.Injective) :
    (rangeIdx f).Bijective := by
  have hinj : (rangeIdx f).Injective := by
    intro x y hxy
    apply hf
    rw [← rangeList_get_rangeIdx f x, ← rangeList_get_rangeIdx f y, hxy]
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, ?_⟩
  simp [rangeList_length hf]

/-- The absolute value of a determinant is unchanged when rows and columns are reordered by two
(possibly different) bijections onto the same index type. -/
theorem natAbs_det_submatrix_equiv {k a : Nat} (N : Matrix (Fin a) (Fin a) ℤ)
    (σ τ : Fin k ≃ Fin a) : (N.submatrix σ τ).det.natAbs = N.det.natAbs := by
  have hπ : N.submatrix σ τ = (N.submatrix σ σ).submatrix id (τ.trans σ.symm) := by
    ext i j
    simp
  rw [hπ, Matrix.det_permute', Matrix.det_submatrix_equiv_self, Int.natAbs_mul, Int.cast_id,
    Int.units_natAbs, one_mul]

/-- **Soundness of the checker.** If `subdetBoundCheck A Δ` evaluates to `true`, then `A` has
subdeterminant bound `Δ`. -/
theorem hasSubdetBound_of_check {m n : Nat} {A : Matrix (Fin m) (Fin n) ℤ} {Δ : ℕ}
    (hc : subdetBoundCheck A Δ = true) : HasSubdetBound A Δ := by
  intro k f g hf hg
  have hkm : k ≤ m := by simpa using Fintype.card_le_of_injective f hf
  have hkn : k ≤ n := by simpa using Fintype.card_le_of_injective g hg
  have hrs := rangeList_length hf
  have hcs := rangeList_length hg
  have hmem := hc
  simp only [subdetBoundCheck, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hmem
  have hbound := hmem k (by omega) (rangeList f)
    (List.mem_sublistsLen.mpr ⟨rangeList_sublist f, hrs⟩) (rangeList g)
    (List.mem_sublistsLen.mpr ⟨rangeList_sublist g, hcs⟩)
  have hlen : (rangeList g).length = (rangeList f).length := by rw [hrs, hcs]
  rw [listDet_eq_det A _ _ hlen] at hbound
  set N := A.submatrix (rangeList f).get (fun j => (rangeList g).get (Fin.cast hlen.symm j))
  let σ : Fin k ≃ Fin (rangeList f).length := Equiv.ofBijective _ (rangeIdx_bijective hf)
  let τ : Fin k ≃ Fin (rangeList f).length :=
    (Equiv.ofBijective _ (rangeIdx_bijective hg)).trans (finCongr hlen)
  have hsub : A.submatrix f g = N.submatrix σ τ := by
    ext x y
    simp only [Matrix.submatrix_apply, N, σ, τ, Equiv.ofBijective_apply, Equiv.trans_apply,
      finCongr_apply, Fin.cast_cast, Fin.cast_eq_self, rangeList_get_rangeIdx]
  rw [hsub, natAbs_det_submatrix_equiv]
  exact hbound

/-- **Completeness of the checker.** If `A` has subdeterminant bound `Δ`, then
`subdetBoundCheck A Δ` evaluates to `true`. -/
theorem check_of_hasSubdetBound {m n : Nat} {A : Matrix (Fin m) (Fin n) ℤ} {Δ : ℕ}
    (h : HasSubdetBound A Δ) : subdetBoundCheck A Δ = true := by
  simp only [subdetBoundCheck, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  intro k _ rs hrs cs hcs
  obtain ⟨hrs1, hrs2⟩ := List.mem_sublistsLen.mp hrs
  obtain ⟨hcs1, hcs2⟩ := List.mem_sublistsLen.mp hcs
  have hlen : cs.length = rs.length := by rw [hrs2, hcs2]
  rw [listDet_eq_det A _ _ hlen]
  have hrinj : rs.get.Injective :=
    List.nodup_iff_injective_get.mp (hrs1.nodup (List.nodup_finRange m))
  have hcinj : cs.get.Injective :=
    List.nodup_iff_injective_get.mp (hcs1.nodup (List.nodup_finRange n))
  exact h _ _ _ hrinj (hcinj.comp (Fin.cast_injective _))

/-- The checker decides subdeterminant bounds exactly. -/
theorem subdetBoundCheck_iff {m n : Nat} (A : Matrix (Fin m) (Fin n) ℤ) (Δ : ℕ) :
    subdetBoundCheck A Δ = true ↔ HasSubdetBound A Δ :=
  ⟨hasSubdetBound_of_check, check_of_hasSubdetBound⟩

/-- The checker decides total unimodularity exactly: `A` is totally unimodular iff
`subdetBoundCheck A 1` evaluates to `true`. -/
theorem isTotallyUnimodular_iff_check {m n : Nat} (A : Matrix (Fin m) (Fin n) ℤ) :
    A.IsTotallyUnimodular ↔ subdetBoundCheck A 1 = true := by
  rw [subdetBoundCheck_iff, isTotallyUnimodular_iff_hasSubdetBound_one]

/-! ## Section 3: Closure Properties of Total Unimodularity -/

/-- A product of signs `±1` has absolute value `1`. -/
theorem natAbs_prod_signs {ι : Type*} [Fintype ι] (s : ι → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    (∏ i, s i).natAbs = 1 := by
  rw [show (∏ i, s i).natAbs = ∏ i, (s i).natAbs from map_prod Int.natAbsHom s Finset.univ]
  exact Finset.prod_eq_one fun i _ => by rcases hs i with h | h <;> simp [h]

/-- Multiplying the rows of `A` by signs `±1` preserves every subdeterminant bound. -/
theorem HasSubdetBound.rowSigns {m n : Type*} {A : Matrix m n ℤ} {Δ : ℕ}
    (h : HasSubdetBound A Δ) (s : m → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    HasSubdetBound (Matrix.of fun i j => s i * A i j) Δ := by
  intro k f g hf hg
  have hsub : (Matrix.of fun i j => s i * A i j).submatrix f g =
      Matrix.of fun i j => s (f i) * (A.submatrix f g) i j := rfl
  rw [hsub, Matrix.det_mul_column, Int.natAbs_mul, natAbs_prod_signs _ (fun i => hs _), one_mul]
  exact h k f g hf hg

/-- Multiplying the columns of `A` by signs `±1` preserves every subdeterminant bound. -/
theorem HasSubdetBound.colSigns {m n : Type*} {A : Matrix m n ℤ} {Δ : ℕ}
    (h : HasSubdetBound A Δ) (s : n → ℤ) (hs : ∀ j, s j = 1 ∨ s j = -1) :
    HasSubdetBound (Matrix.of fun i j => A i j * s j) Δ := by
  have ht := (h.transpose.rowSigns s hs).transpose
  have heq : (Matrix.of fun j i => s j * A.transpose j i).transpose =
      Matrix.of fun i j => A i j * s j := by
    ext i j
    simp [mul_comm]
  rwa [heq] at ht

/-- **Closure of total unimodularity.** Total unimodularity is preserved by transposition,
negation, reindexing of rows and columns, passing to submatrices, appending an identity block of
rows or columns, and multiplying rows or columns by signs. -/
theorem isTotallyUnimodular_closure {m n : Type*} [DecidableEq m] [DecidableEq n]
    {A : Matrix m n ℤ} (hA : A.IsTotallyUnimodular) :
    A.transpose.IsTotallyUnimodular ∧ (-A).IsTotallyUnimodular ∧
      (Matrix.fromRows A (1 : Matrix n n ℤ)).IsTotallyUnimodular ∧
      (Matrix.fromCols A (1 : Matrix m m ℤ)).IsTotallyUnimodular ∧
      (∀ s : m → ℤ, (∀ i, s i = 1 ∨ s i = -1) →
        (Matrix.of fun i j => s i * A i j).IsTotallyUnimodular) ∧
      (∀ s : n → ℤ, (∀ j, s j = 1 ∨ s j = -1) →
        (Matrix.of fun i j => A i j * s j).IsTotallyUnimodular) := by
  have h1 := (isTotallyUnimodular_iff_hasSubdetBound_one A).mp hA
  refine ⟨hA.transpose, ?_, hA.fromRows_one, hA.fromCols_one, fun s hs => ?_, fun s hs => ?_⟩
  · exact (isTotallyUnimodular_iff_hasSubdetBound_one _).mpr h1.neg
  · exact (isTotallyUnimodular_iff_hasSubdetBound_one _).mpr (h1.rowSigns s hs)
  · exact (isTotallyUnimodular_iff_hasSubdetBound_one _).mpr (h1.colSigns s hs)

/-! ## Section 4: Network-Like Matrices and Directed Incidence Matrices -/

/-- A matrix is *network-like* if every column has entries in `{-1, 0, 1}`, with at most one
entry `1` and at most one entry `-1`. Directed incidence matrices of graphs are the main example. -/
def IsNetworkLike {m n : Type*} (A : Matrix m n ℤ) : Prop :=
  ∀ j, (∀ i, A i j = 0 ∨ A i j = 1 ∨ A i j = -1) ∧
    (∀ i i', A i j = 1 → A i' j = 1 → i = i') ∧ (∀ i i', A i j = -1 → A i' j = -1 → i = i')

/-- Network-likeness passes to submatrices along injective row maps. -/
theorem IsNetworkLike.submatrix {m n m' n' : Type*} {A : Matrix m n ℤ} (h : IsNetworkLike A)
    {f : m' → m} (hf : f.Injective) (g : n' → n) : IsNetworkLike (A.submatrix f g) := fun j =>
  ⟨fun i => (h (g j)).1 (f i), fun _ _ h1 h2 => hf ((h (g j)).2.1 _ _ h1 h2),
    fun _ _ h1 h2 => hf ((h (g j)).2.2 _ _ h1 h2)⟩

/-- In a network-like column with two distinct nonzero entries, all other entries vanish and the
two nonzero entries cancel. -/
theorem IsNetworkLike.col_sum_zero {k : ℕ} {M : Matrix (Fin k) (Fin k) ℤ} (hM : IsNetworkLike M)
    (j : Fin k) {i₁ i₂ : Fin k} (hne : i₂ ≠ i₁) (h₁ : M i₁ j ≠ 0) (h₂ : M i₂ j ≠ 0) :
    ∑ i, M i j = 0 := by
  obtain ⟨hent, hpos, hneg⟩ := hM j
  have hrest : ∀ i, i ≠ i₂ ∧ i ≠ i₁ → M i j = 0 := by
    rintro i ⟨hi₂, hi₁⟩
    rcases hent i with h | h | h
    · exact h
    · rcases hent i₁ with g₁ | g₁ | g₁
      · exact absurd g₁ h₁
      · exact absurd (hpos _ _ h g₁) hi₁
      · rcases hent i₂ with g₂ | g₂ | g₂
        · exact absurd g₂ h₂
        · exact absurd (hpos _ _ h g₂) hi₂
        · exact absurd (hneg _ _ g₂ g₁) hne
    · rcases hent i₁ with g₁ | g₁ | g₁
      · exact absurd g₁ h₁
      · rcases hent i₂ with g₂ | g₂ | g₂
        · exact absurd g₂ h₂
        · exact absurd (hpos _ _ g₂ g₁) hne
        · exact absurd (hneg _ _ h g₂) hi₂
      · exact absurd (hneg _ _ h g₁) hi₁
  rw [Fintype.sum_eq_add i₂ i₁ hne hrest]
  rcases hent i₁ with g₁ | g₁ | g₁
  · exact absurd g₁ h₁
  · rcases hent i₂ with g₂ | g₂ | g₂
    · exact absurd g₂ h₂
    · exact absurd (hpos _ _ g₂ g₁) hne
    · rw [g₁, g₂]; rfl
  · rcases hent i₂ with g₂ | g₂ | g₂
    · exact absurd g₂ h₂
    · rw [g₁, g₂]; rfl
    · exact absurd (hneg _ _ g₂ g₁) hne

/-- Every square network-like matrix has determinant in `{-1, 0, 1}`. The proof is the classical
induction: a zero column gives determinant `0`; a column with a single nonzero entry is expanded
along; otherwise every column has one `1` and one `-1`, so the rows sum to zero. -/
theorem natAbs_det_le_one_of_networkLike :
    ∀ (k : ℕ) (M : Matrix (Fin k) (Fin k) ℤ), IsNetworkLike M → M.det.natAbs ≤ 1
  | 0, M, _ => by simp [Matrix.det_isEmpty]
  | k + 1, M, hM => by
    by_cases hz : ∃ j, ∀ i, M i j = 0
    · obtain ⟨j, hj⟩ := hz
      rw [Matrix.det_eq_zero_of_column_eq_zero j hj]
      simp
    push Not at hz
    by_cases hs : ∃ j i₀, ∀ i, i ≠ i₀ → M i j = 0
    · obtain ⟨j, i₀, hi⟩ := hs
      rw [Matrix.det_succ_column M j,
        Fintype.sum_eq_single i₀ (fun i hi' => by rw [hi i hi', mul_zero, zero_mul])]
      have hent : (M i₀ j).natAbs ≤ 1 := by rcases (hM j).1 i₀ with h | h | h <;> simp [h]
      have hminor := natAbs_det_le_one_of_networkLike k _
        (hM.submatrix (Fin.succAbove_right_injective (p := i₀)) (Fin.succAbove j))
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow]
      simp only [Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul]
      calc _ ≤ 1 * 1 := Nat.mul_le_mul hent hminor
        _ = 1 := rfl
    · push Not at hs
      have hcol : ∀ j, ∑ i, M i j = 0 := by
        intro j
        obtain ⟨i₁, hi₁⟩ := hz j
        obtain ⟨i₂, hne, hi₂⟩ := hs j i₁
        exact hM.col_sum_zero j hne hi₁ hi₂
      have hdet : M.det = 0 := by
        refine Matrix.exists_vecMul_eq_zero_iff.mp ⟨fun _ => 1, fun h => ?_, ?_⟩
        · simpa using congrFun h 0
        · funext j
          simp [Matrix.vecMul, dotProduct, hcol j]
      rw [hdet]
      simp

/-- **Network-like matrices are totally unimodular.** -/
theorem isTotallyUnimodular_of_networkLike {m n : Type*} {A : Matrix m n ℤ}
    (hA : IsNetworkLike A) : A.IsTotallyUnimodular := by
  rw [isTotallyUnimodular_iff_hasSubdetBound_one]
  intro k f g hf _
  exact natAbs_det_le_one_of_networkLike k _ (hA.submatrix hf g)

/-- The directed vertex-arc incidence matrix of a directed graph with arcs `arc e = (tail, head)`:
the entry at `(v, e)` is `1` if `v` is the head of `e`, `-1` if `v` is the tail, and `0` otherwise
(loops give a zero column). -/
def incidenceMatrix {V E : Type*} [DecidableEq V] (arc : E → V × V) : Matrix V E ℤ :=
  Matrix.of fun v e => (if v = (arc e).2 then 1 else 0) - (if v = (arc e).1 then 1 else 0)

/-- Directed incidence matrices are network-like. -/
theorem incidenceMatrix_isNetworkLike {V E : Type*} [DecidableEq V] (arc : E → V × V) :
    IsNetworkLike (incidenceMatrix arc) := by
  intro e
  refine ⟨fun v => ?_, fun v v' h₁ h₂ => ?_, fun v v' h₁ h₂ => ?_⟩
  · simp only [incidenceMatrix, of_apply]
    split_ifs <;> simp
  · simp only [incidenceMatrix, of_apply] at h₁ h₂
    split_ifs at h₁ h₂ <;> simp_all
  · simp only [incidenceMatrix, of_apply] at h₁ h₂
    split_ifs at h₁ h₂ <;> simp_all

/-- **Poincaré's theorem.** The directed incidence matrix of every directed graph is totally
unimodular, and so is its transpose. -/
theorem incidenceMatrix_isTotallyUnimodular {V E : Type*} [DecidableEq V] (arc : E → V × V) :
    (incidenceMatrix arc).IsTotallyUnimodular ∧ (incidenceMatrix arc).transpose.IsTotallyUnimodular :=
  ⟨isTotallyUnimodular_of_networkLike (incidenceMatrix_isNetworkLike arc),
    (isTotallyUnimodular_of_networkLike (incidenceMatrix_isNetworkLike arc)).transpose⟩

/-- The (unsigned) incidence matrix of a bipartite graph with sides `L` and `R`, whose edge `e`
joins `(ends e).1 ∈ L` and `(ends e).2 ∈ R`. -/
def bipartiteIncidence {L R E : Type*} [DecidableEq L] [DecidableEq R] (ends : E → L × R) :
    Matrix (L ⊕ R) E ℤ :=
  Matrix.of fun v e => match v with
    | Sum.inl l => if l = (ends e).1 then 1 else 0
    | Sum.inr r => if r = (ends e).2 then 1 else 0

/-- The sign vector that is `1` on the left side and `-1` on the right side. -/
def sideSign {L R : Type*} : L ⊕ R → ℤ
  | Sum.inl _ => 1
  | Sum.inr _ => -1

/-- **Kőnig–Egerváry.** The incidence matrix of every bipartite graph is totally unimodular. -/
theorem bipartiteIncidence_isTotallyUnimodular {L R E : Type*} [DecidableEq L] [DecidableEq R]
    (ends : E → L × R) : (bipartiteIncidence ends).IsTotallyUnimodular := by
  have hs : ∀ v : L ⊕ R, sideSign v = 1 ∨ sideSign v = -1 := by
    rintro (l | r) <;> simp [sideSign]
  have hnet : IsNetworkLike (Matrix.of fun v e => sideSign v * bipartiteIncidence ends v e) := by
    intro e
    refine ⟨fun v => ?_, fun v v' h₁ h₂ => ?_, fun v v' h₁ h₂ => ?_⟩
    · rcases v with l | r <;> simp only [of_apply, bipartiteIncidence, sideSign] <;>
        split_ifs <;> simp
    · rcases v with l | r <;> rcases v' with l' | r' <;>
        simp only [of_apply, bipartiteIncidence, sideSign] at h₁ h₂ <;>
        split_ifs at h₁ h₂ <;> simp_all
    · rcases v with l | r <;> rcases v' with l' | r' <;>
        simp only [of_apply, bipartiteIncidence, sideSign] at h₁ h₂ <;>
        split_ifs at h₁ h₂ <;> simp_all
  have h1 := ((isTotallyUnimodular_iff_hasSubdetBound_one _).mp
    (isTotallyUnimodular_of_networkLike hnet)).rowSigns sideSign hs
  have heq : (Matrix.of fun v e => sideSign v *
      (Matrix.of fun v e => sideSign v * bipartiteIncidence ends v e) v e) =
      bipartiteIncidence ends := by
    ext v e
    rcases hs v with h | h <;> simp [h]
  rw [heq] at h1
  exact (isTotallyUnimodular_iff_hasSubdetBound_one _).mpr h1

/-! ## Section 5: Camion's Odd-Row Criterion and Gomory's `±2` Criterion -/

/-- **Camion's odd-row criterion (necessity).** In a totally unimodular matrix, every nonsingular
square submatrix of positive size has a row with an odd number of nonzero entries. The proof
reduces modulo `2`: if every row had an even number of nonzero entries, the all-ones vector would
lie in the kernel over `ZMod 2`, while the determinant `±1` is a unit in `ZMod 2`. -/
theorem exists_odd_row_of_det_ne_zero {m n : Type*} {A : Matrix m n ℤ}
    (hA : A.IsTotallyUnimodular) {k : ℕ} (hk : 0 < k) (f : Fin k → m) (g : Fin k → n)
    (hf : f.Injective) (hg : g.Injective) (hdet : (A.submatrix f g).det ≠ 0) :
    ∃ i, Odd (Finset.univ.filter fun j => A (f i) (g j) ≠ 0).card := by
  by_contra hcon
  push Not at hcon
  have h1 := (isTotallyUnimodular_iff_hasSubdetBound_one A).mp hA
  set N := A.submatrix f g with hN
  have hent : ∀ i j, N i j = 0 ∨ N i j = 1 ∨ N i j = -1 := by
    intro i j
    have := h1.entry_le (f i) (g j)
    simp only [hN, Matrix.submatrix_apply]
    omega
  let φ := Int.castRingHom (ZMod 2)
  have hcast : ∀ i j, φ (N i j) = if N i j ≠ 0 then 1 else 0 := by
    intro i j
    rcases hent i j with h | h | h <;> simp [h, φ]
  have hv : N.map φ *ᵥ (fun _ => 1) = 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, mul_one, Matrix.map_apply, hcast, Pi.zero_apply]
    rw [Finset.sum_boole]
    exact (ZMod.natCast_eq_zero_iff_even).mpr (Nat.not_odd_iff_even.mp (hcon i))
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h0 : (N.map φ).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨fun _ => 1, fun h => by
      simpa using congrFun h ⟨0, hk⟩, hv⟩
  have hmap : (N.map φ).det = φ N.det := (RingHom.map_det φ N).symm
  have hdet1 : N.det = 1 ∨ N.det = -1 := by
    have := h1 k f g hf hg
    rw [← hN] at this
    omega
  rw [hmap] at h0
  rcases hdet1 with h | h <;> rw [h] at h0 <;> simp [φ] at h0

/-- **Gomory's criterion (necessity).** No square submatrix of a totally unimodular matrix has
determinant `2` or `-2`. -/
theorem no_det_two_of_isTotallyUnimodular {m n : Type*} {A : Matrix m n ℤ}
    (hA : A.IsTotallyUnimodular) (k : ℕ) (f : Fin k → m) (g : Fin k → n) (hf : f.Injective)
    (hg : g.Injective) : (A.submatrix f g).det.natAbs ≠ 2 := by
  have := (isTotallyUnimodular_iff_hasSubdetBound_one A).mp hA k f g hf hg
  omega

/-! ## Section 6: Hoffman–Kruskal Integrality -/

/-- `x` is a *basic solution* (a vertex) of the polyhedron `{x | M x ≤ c}`: it is feasible, and
some square choice of rows `f` is nonsingular and tight at `x`. -/
def IsBasicSolution {r n : Type*} [Fintype n] [DecidableEq n] (M : Matrix r n ℤ) (c : r → ℤ)
    (x : n → ℚ) : Prop :=
  (∀ i, ∑ j, (M i j : ℚ) * x j ≤ c i) ∧
    ∃ f : n → r, (M.submatrix f id).det ≠ 0 ∧ ∀ j, ∑ j', (M (f j) j' : ℚ) * x j' = c (f j)

/-- **Cramer integrality.** If `M` is totally unimodular and `c` is integral, every basic solution
of `{x | M x ≤ c}` is integral. The tight square system has determinant `±1`, so its unique
solution is `det • cramer`, an integer vector. -/
theorem integral_of_isBasicSolution {r n : Type*} [Fintype n] [DecidableEq n] {M : Matrix r n ℤ}
    (hM : M.IsTotallyUnimodular) {c : r → ℤ} {x : n → ℚ} (hx : IsBasicSolution M c x) :
    ∀ j, ∃ z : ℤ, x j = z := by
  obtain ⟨_, f, hdet, htight⟩ := hx
  set N := M.submatrix f id with hNdef
  have hN : N.det = 1 ∨ N.det = -1 := by
    have h : N.det ∈ Set.range SignType.cast := (Matrix.isTotallyUnimodular_iff_fintype M).mp hM n f id
    rw [mem_range_signType_cast_iff] at h
    omega
  have hsq : (N.det : ℚ) * N.det = 1 := by rcases hN with h | h <;> simp [h]
  let φ := Int.castRingHom ℚ
  set y := N.cramer (fun j => c (f j)) with hy
  have hNy : N *ᵥ y = N.det • (fun j => c (f j)) := Matrix.mulVec_cramer N _
  have hNx : N.map φ *ᵥ x = fun j => (c (f j) : ℚ) := by
    funext j
    simp [Matrix.mulVec, dotProduct, hNdef, φ, htight j]
  have hNz : N.map φ *ᵥ (fun j => (N.det : ℚ) * y j) = fun j => (c (f j) : ℚ) := by
    funext j
    have h1 := RingHom.map_mulVec φ N y j
    rw [hNy] at h1
    have h2 : N.map φ *ᵥ (fun j => (N.det : ℚ) * y j) = (N.det : ℚ) • (N.map φ *ᵥ (φ ∘ y)) := by
      rw [← Matrix.mulVec_smul]
      rfl
    rw [h2, Pi.smul_apply, ← h1]
    simp only [Pi.smul_apply, smul_eq_mul, φ, eq_intCast, Int.cast_mul]
    rw [← mul_assoc, hsq, one_mul]
  have hdetq : (N.map φ).det ≠ 0 := by
    rw [show (N.map φ).det = φ N.det from (RingHom.map_det φ N).symm]
    simpa [φ] using hdet
  have hdiff : N.map φ *ᵥ (x - fun j => (N.det : ℚ) * y j) = 0 := by
    rw [Matrix.mulVec_sub, hNx, hNz, sub_self]
  have hxz := Matrix.eq_zero_of_mulVec_eq_zero hdetq hdiff
  intro j
  refine ⟨N.det * y j, ?_⟩
  have := congrFun hxz j
  simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at this
  rw [this]
  push_cast
  rfl

/-- The constraint matrix of `{x | A x ≤ b, x ≥ 0}`, written as `[A; -I] x ≤ [b; 0]`. -/
def hkSystem {m n : Type*} [DecidableEq n] (A : Matrix m n ℤ) : Matrix (m ⊕ n) n ℤ :=
  Matrix.fromRows A (-1)

/-- If `A` is totally unimodular, so is the constraint matrix `[A; -I]`. -/
theorem hkSystem_isTotallyUnimodular {m n : Type*} [DecidableEq n] {A : Matrix m n ℤ}
    (hA : A.IsTotallyUnimodular) : (hkSystem A).IsTotallyUnimodular := by
  refine hA.fromRows_unitlike fun _ i => ⟨i, SignType.neg, ?_⟩
  funext j
  simp [Pi.single_apply, Matrix.one_apply, eq_comm]
  split_ifs <;> simp

/-- **Hoffman–Kruskal (integrality direction).** If `A` is totally unimodular, then for every
integral right-hand side `b`, every vertex of `{x | A x ≤ b, x ≥ 0}` is integral. -/
theorem hoffman_kruskal_integral_vertices {m n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix m n ℤ} (hA : A.IsTotallyUnimodular) (b : m → ℤ) {x : n → ℚ}
    (hx : IsBasicSolution (hkSystem A) (Sum.elim b 0) x) : ∀ j, ∃ z : ℤ, x j = z :=
  integral_of_isBasicSolution (hkSystem_isTotallyUnimodular hA) hx

/-- `Matrix.det` of a square integer matrix on `Fin k`, computed by `detLap`. -/
theorem det_eq_detLap {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ) : M.det = detLap k M :=
  (detLap_eq_det k M).symm

/-! ## Section 7: Ghouila-Houri and Camion Checkers -/

/-- All Boolean vectors of length `n`, listed recursively. -/
def boolVecs : (n : Nat) → List (Fin n → Bool)
  | 0 => [Fin.elim0]
  | n + 1 => (boolVecs n).flatMap fun v => [Fin.cons false v, Fin.cons true v]

/-- Every Boolean vector of length `n` occurs in `boolVecs n`. -/
theorem mem_boolVecs : ∀ (n : Nat) (v : Fin n → Bool), v ∈ boolVecs n
  | 0, v => by
    simp only [boolVecs, List.mem_singleton]
    exact funext fun i => i.elim0
  | n + 1, v => by
    simp only [boolVecs, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨Fin.tail v, mem_boolVecs n _, ?_⟩
    cases h : v 0
    · left
      rw [← h]
      exact (Fin.cons_self_tail v).symm
    · right
      rw [← h]
      exact (Fin.cons_self_tail v).symm

/-- A universal statement over Boolean vectors is decided by `boolVecs`. -/
theorem all_boolVecs_iff {n : Nat} (p : (Fin n → Bool) → Bool) :
    (boolVecs n).all p = true ↔ ∀ v, p v = true := by
  simp only [List.all_eq_true]
  exact ⟨fun h v => h v (mem_boolVecs n v), fun h v _ => h v⟩

/-- An existential statement over Boolean vectors is decided by `boolVecs`. -/
theorem any_boolVecs_iff {n : Nat} (p : (Fin n → Bool) → Bool) :
    (boolVecs n).any p = true ↔ ∃ v, p v = true := by
  simp only [List.any_eq_true]
  exact ⟨fun ⟨v, _, hv⟩ => ⟨v, hv⟩, fun ⟨v, hv⟩ => ⟨v, mem_boolVecs n v, hv⟩⟩

/-- Signed partial row sum: for a column subset `J` and a signing `s` (`true` means `+1`), the
sum of `s_j A i j` over `j ∈ J`. -/
def signedRowSum {m n : Nat} (A : Matrix (Fin m) (Fin n) ℤ) (J s : Fin n → Bool) (i : Fin m) :
    ℤ :=
  (List.ofFn fun j => if J j then (if s j then A i j else -A i j) else 0).sum

/-- **Ghouila-Houri property.** Every subset `J` of columns has a signing `s : J → {±1}` such
that every row sum `∑_{j ∈ J} s_j A i j` lies in `{-1, 0, 1}`. -/
def HasEquitableBicolorings {m n : Nat} (A : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  ∀ J : Fin n → Bool, ∃ s : Fin n → Bool, ∀ i, (signedRowSum A J s i).natAbs ≤ 1

/-- Boolean checker for the Ghouila-Houri property. -/
def ghCheck {m n : Nat} (A : Matrix (Fin m) (Fin n) ℤ) : Bool :=
  (boolVecs n).all fun J => (boolVecs n).any fun s =>
    (List.finRange m).all fun i => decide ((signedRowSum A J s i).natAbs ≤ 1)

/-- `ghCheck` decides the Ghouila-Houri property exactly. -/
theorem ghCheck_iff {m n : Nat} (A : Matrix (Fin m) (Fin n) ℤ) :
    ghCheck A = true ↔ HasEquitableBicolorings A := by
  rw [ghCheck, all_boolVecs_iff]
  refine forall_congr' fun J => ?_
  rw [any_boolVecs_iff]
  refine exists_congr fun s => ?_
  simp [List.all_eq_true]

instance {m n : Nat} (A : Matrix (Fin m) (Fin n) ℤ) : Decidable (HasEquitableBicolorings A) :=
  decidable_of_iff _ (ghCheck_iff A)

/-- Number of `true` entries of a Boolean vector. -/
def boolCount {n : Nat} (v : Fin n → Bool) : ℕ :=
  (List.ofFn v).count true

/-- The row and column selections `R`, `C` define an *Eulerian square* submatrix of `A`: equally
many rows and columns are selected, and every selected row and every selected column has an even
number of nonzero entries inside the submatrix. -/
def IsEulerianSquare {m n : Nat} (A : Matrix (Fin m) (Fin n) ℤ) (R : Fin m → Bool)
    (C : Fin n → Bool) : Prop :=
  boolCount R = boolCount C ∧
    (∀ i, R i = true → Even (boolCount fun j => C j && decide (A i j ≠ 0))) ∧
    (∀ j, C j = true → Even (boolCount fun i => R i && decide (A i j ≠ 0)))

instance {m n : Nat} (A : Matrix (Fin m) (Fin n) ℤ) (R : Fin m → Bool) (C : Fin n → Bool) :
    Decidable (IsEulerianSquare A R C) := by
  unfold IsEulerianSquare
  infer_instance

/-- Sum of the entries of `A` in the submatrix selected by `R` and `C`. -/
def blockSum {m n : Nat} (A : Matrix (Fin m) (Fin n) ℤ) (R : Fin m → Bool) (C : Fin n → Bool) :
    ℤ :=
  (List.ofFn fun i => (List.ofFn fun j => if R i && C j then A i j else 0).sum).sum

/-- **Camion property.** The entry sum of every Eulerian square submatrix is divisible by `4`. -/
def HasCamionProperty {m n : Nat} (A : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  ∀ R C, IsEulerianSquare A R C → 4 ∣ blockSum A R C

/-- Boolean checker for the Camion property. -/
def camionCheck {m n : Nat} (A : Matrix (Fin m) (Fin n) ℤ) : Bool :=
  (boolVecs m).all fun R => (boolVecs n).all fun C =>
    decide (IsEulerianSquare A R C → 4 ∣ blockSum A R C)

/-- `camionCheck` decides the Camion property exactly. -/
theorem camionCheck_iff {m n : Nat} (A : Matrix (Fin m) (Fin n) ℤ) :
    camionCheck A = true ↔ HasCamionProperty A := by
  rw [camionCheck, all_boolVecs_iff]
  refine forall_congr' fun R => ?_
  rw [all_boolVecs_iff]
  simp only [decide_eq_true_eq]

instance {m n : Nat} (A : Matrix (Fin m) (Fin n) ℤ) : Decidable (HasCamionProperty A) :=
  decidable_of_iff _ (camionCheck_iff A)

/-! ## Section 8: Finite Witnesses -/

/-- The vertex-edge incidence matrix of the odd triangle (rows are the edges `{0,1}`, `{1,2}`,
`{0,2}`). It is the smallest matrix that is not totally unimodular in the `{0, 1}` world. -/
def oddTriangle : Matrix (Fin 3) (Fin 3) ℤ :=
  !![1, 1, 0; 0, 1, 1; 1, 0, 1]

/-- The odd triangle has determinant `2`. -/
theorem oddTriangle_det : oddTriangle.det = 2 := by
  rw [det_eq_detLap]
  decide +kernel

/-- The all-halves point `(1/2, 1/2, 1/2)` is a vertex of `{x ≥ 0 | T x ≤ 1}` for the odd
triangle `T`. -/
theorem oddTriangle_half_isBasicSolution :
    IsBasicSolution (hkSystem oddTriangle) (Sum.elim (fun _ => 1) 0) (fun _ => 1 / 2) := by
  refine ⟨?_, Sum.inl, ?_, ?_⟩
  · rintro (i | i) <;> fin_cases i <;>
      simp [hkSystem, oddTriangle, Fin.sum_univ_three, Matrix.one_apply] <;> norm_num
  · have hsub : (hkSystem oddTriangle).submatrix Sum.inl id = oddTriangle := by
      ext i j
      rfl
    rw [hsub, oddTriangle_det]
    decide
  · intro j
    fin_cases j <;> simp [hkSystem, oddTriangle, Fin.sum_univ_three] <;> norm_num

/-- **Odd-triangle witnesses.** The odd triangle has determinant `2`; it is not totally
unimodular, fails the Ghouila-Houri and Camion properties, and the polyhedron
`{x ≥ 0 | T x ≤ 1}` has the fractional vertex `(1/2, 1/2, 1/2)`. So the integrality conclusion of
`hoffman_kruskal_integral_vertices` fails without total unimodularity. -/
theorem oddTriangle_witnesses :
    oddTriangle.det = 2 ∧ ¬ oddTriangle.IsTotallyUnimodular ∧
      ¬ HasEquitableBicolorings oddTriangle ∧ ¬ HasCamionProperty oddTriangle ∧
      IsBasicSolution (hkSystem oddTriangle) (Sum.elim (fun _ => 1) 0) (fun _ => 1 / 2) ∧
      ¬ ∃ z : ℤ, (1 / 2 : ℚ) = z := by
  refine ⟨oddTriangle_det, ?_, by decide +kernel, by decide +kernel,
    oddTriangle_half_isBasicSolution, ?_⟩
  · rw [isTotallyUnimodular_iff_check]
    decide +kernel
  · rintro ⟨z, hz⟩
    have h2 : (2 : ℚ) * z = 1 := by rw [← hz]; norm_num
    have h3 : (2 * z : ℤ) = 1 := by exact_mod_cast h2
    omega

/-- The arcs of the complete directed graph on `4` vertices, oriented from smaller to larger. -/
def k4Arcs : Fin 6 → Fin 4 × Fin 4 :=
  ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- **Graphic witness.** The directed incidence matrix of `K_4` is totally unimodular (by
`incidenceMatrix_isTotallyUnimodular`), the exact checker confirms this, and it has the
Ghouila-Houri and Camion properties. -/
theorem k4_incidence_witnesses :
    (incidenceMatrix k4Arcs).IsTotallyUnimodular ∧ subdetBoundCheck (incidenceMatrix k4Arcs) 1 = true ∧
      HasEquitableBicolorings (incidenceMatrix k4Arcs) ∧
      HasCamionProperty (incidenceMatrix k4Arcs) :=
  ⟨(incidenceMatrix_isTotallyUnimodular k4Arcs).1, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

/-- The transpose of the network matrix of `K_{3,3}` for the spanning tree
`a₀b₀, a₀b₁, a₀b₂, a₁b₀, a₂b₀` (columns indexed by tree edges, rows by the non-tree edges
`a₁b₁, a₁b₂, a₂b₁, a₂b₂`). Together with an identity block it represents the cographic matroid
`M*(K_{3,3})`. -/
def k33CographicRep : Matrix (Fin 4) (Fin 5) ℤ :=
  !![-1, 1, 0, 1, 0; -1, 0, 1, 1, 0; -1, 1, 0, 0, 1; -1, 0, 1, 0, 1]

/-- **Cographic witness.** The cographic representation of `M*(K_{3,3})` is totally unimodular
(exact checker), also after appending the identity block, and it has the Ghouila-Houri and Camion
properties. -/
theorem k33_cographic_witnesses :
    k33CographicRep.IsTotallyUnimodular ∧
      (Matrix.fromCols k33CographicRep (1 : Matrix (Fin 4) (Fin 4) ℤ)).IsTotallyUnimodular ∧
      HasEquitableBicolorings k33CographicRep ∧ HasCamionProperty k33CographicRep := by
  have h : k33CographicRep.IsTotallyUnimodular := by
    rw [isTotallyUnimodular_iff_check]
    decide +kernel
  exact ⟨h, h.fromCols_one, by decide +kernel, by decide +kernel⟩

/-! ## Section 9: The Largest Subdeterminant `Δ(A)` -/

/-- The list of absolute values of all square subdeterminants enumerated by `subdetBoundCheck`. -/
def subdetValues {m n : Nat} (A : Matrix (Fin m) (Fin n) ℤ) : List ℕ :=
  (List.range (min m n + 1)).flatMap fun k =>
    (List.sublistsLen k (List.finRange m)).flatMap fun rs =>
      (List.sublistsLen k (List.finRange n)).map fun cs => (listDet A rs cs).natAbs

/-- `Δ(A)`: the largest absolute value of a square subdeterminant of `A`. -/
def maxSubdet {m n : Nat} (A : Matrix (Fin m) (Fin n) ℤ) : ℕ :=
  (subdetValues A).foldr max 0

/-- A `foldr max` is bounded by `Δ` exactly when every element is. -/
theorem foldr_max_le_iff (l : List ℕ) (Δ : ℕ) : l.foldr max 0 ≤ Δ ↔ ∀ x ∈ l, x ≤ Δ := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

/-- The checker accepts `Δ` exactly when every enumerated subdeterminant is at most `Δ`. -/
theorem subdetBoundCheck_iff_values {m n : Nat} (A : Matrix (Fin m) (Fin n) ℤ) (Δ : ℕ) :
    subdetBoundCheck A Δ = true ↔ ∀ x ∈ subdetValues A, x ≤ Δ := by
  simp only [subdetBoundCheck, subdetValues, List.all_eq_true, decide_eq_true_eq,
    List.mem_flatMap, List.mem_map]
  constructor
  · rintro h x ⟨k, hk, rs, hrs, cs, hcs, rfl⟩
    exact h k hk rs hrs cs hcs
  · intro h k hk rs hrs cs hcs
    exact h _ ⟨k, hk, rs, hrs, cs, hcs, rfl⟩

/-- `A` has subdeterminant bound `Δ` iff `Δ(A) ≤ Δ`. -/
theorem hasSubdetBound_iff_maxSubdet_le {m n : Nat} (A : Matrix (Fin m) (Fin n) ℤ) (Δ : ℕ) :
    HasSubdetBound A Δ ↔ maxSubdet A ≤ Δ := by
  rw [← subdetBoundCheck_iff, subdetBoundCheck_iff_values, maxSubdet, foldr_max_le_iff]

/-- `Δ(A)` is itself a subdeterminant bound of `A`. -/
theorem hasSubdetBound_maxSubdet {m n : Nat} (A : Matrix (Fin m) (Fin n) ℤ) :
    HasSubdetBound A (maxSubdet A) :=
  (hasSubdetBound_iff_maxSubdet_le A _).mpr le_rfl

/-- `A` is totally unimodular iff `Δ(A) ≤ 1`. -/
theorem isTotallyUnimodular_iff_maxSubdet_le_one {m n : Nat} (A : Matrix (Fin m) (Fin n) ℤ) :
    A.IsTotallyUnimodular ↔ maxSubdet A ≤ 1 := by
  rw [isTotallyUnimodular_iff_hasSubdetBound_one, hasSubdetBound_iff_maxSubdet_le]

/-- One-pass histogram of a list of `Δ` values: the number of entries `≤ 1`, `= 2`, and `= 3`. -/
def deltaHist (l : List ℕ) : ℕ × ℕ × ℕ :=
  l.foldr (fun d acc => (acc.1 + (if d ≤ 1 then 1 else 0), acc.2.1 + (if d = 2 then 1 else 0),
    acc.2.2 + (if d = 3 then 1 else 0))) (0, 0, 0)

/-- The components of `deltaHist` are the corresponding counts. -/
theorem deltaHist_eq (l : List ℕ) :
    deltaHist l = (l.countP (fun d => decide (d ≤ 1)), l.countP (fun d => decide (d = 2)),
      l.countP (fun d => decide (d = 3))) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [deltaHist, List.foldr_cons] at ih ⊢
    rw [ih]
    simp only [List.countP_cons, decide_eq_true_eq]

end PNP.TotalUnimodularityCharacterizationsCore
