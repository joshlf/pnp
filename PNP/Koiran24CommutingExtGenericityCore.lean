/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Koiran24CommutingExtensionsCore
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Koiran (2024) Section 5: Constructive Cauchy Witnesses and Zariski Genericity

This module formalizes Section 5 of Pascal Koiran, *"On the Uniqueness and Computation of
Commuting Extensions"* (`arXiv:2401.01302v1`), including the block-identity and witness repairs:

1. **Cauchy Total Nonsingularity**: over any field `K` with an embedding `Fin (2 * r) ↪ K`,
   the `r × r` Cauchy matrix `C i j = (x i - y j)⁻¹` is invertible and every square submatrix of
   `C` is invertible.
2. **Repaired Lemma 18 & Rank-to-Minor Bridge**: block decomposition `R = fromRows U U'` and
   `R⁻¹ = fromCols V' V` satisfying `U * V' = 1`, `U * V = 0`, `U' * V' = 0`, `U' * V = 1`,
   `V' * U + V * U' = 1`, together with minor invertibility for `U'` and full column rank for
   submatrices of `U`.
3. **Repaired Lemma 19 & Constructive `0/1` Diagonal Witnesses (Cor 20 – Thm 25)**: exact block
   determinant identity for `fromCols (diagonal (1_I) * V) W`, exact formal-polynomial
   criterion over any commutative ring, and constructive `0/1` diagonal witnesses establishing
   `ker B_k = 0`, pair commutator rank `2 * (r - n)`, triple intersection, and `TripleHypothesis`
   over any field with `|K| ≥ 2 * r`.
4. **Zariski Genericity (Theorem 14 & Remark 17)**: clearing denominators with `adjugate R`,
   evaluating our constructive Cauchy/`0/1` witnesses to show the bad-minor polynomial is
   formally nonzero, bounding its total degree, and applying `MvPolynomial.schwartz_zippel_totalDegree`
   over arbitrary large subsets and infinite fields.
-/

namespace PNP.Koiran24CommutingExtGenericityCore

open scoped BigOperators Matrix Finset
open PNP.Koiran24CommutingExtensionsCore

/-! ## Section 1: Cauchy Matrices and Total Nonsingularity -/

section CauchyTotalNonsingularity

/-- The `m × n` Cauchy matrix with entries `(x i - y j)⁻¹`. -/
def cauchyMat {K : Type*} [Field K] {m n : Nat} (x : Fin m → K) (y : Fin n → K) :
    Matrix (Fin m) (Fin n) K :=
  fun i j => (x i - y j)⁻¹

/-- Submatrices of a Cauchy matrix are Cauchy matrices on the restricted node tuples. -/
theorem cauchyMat_submatrix {K : Type*} [Field K] {m n m' n' : Nat}
    (x : Fin m → K) (y : Fin n → K) (r : Fin m' → Fin m) (c : Fin n' → Fin n) :
    (cauchyMat x y).submatrix r c = cauchyMat (x ∘ r) (y ∘ c) :=
  rfl

/-- Cauchy determinant nonvanishing over any field: for injective, mutually disjoint node
families `x, y : Fin k → K`, `det (cauchyMat x y) ≠ 0`. -/
theorem cauchyMat_det_ne_zero {K : Type*} [Field K] :
    ∀ {k : Nat} (x y : Fin k → K),
      Function.Injective x → Function.Injective y → (∀ i j, x i ≠ y j) →
      (cauchyMat x y).det ≠ 0
  | 0, _, _, _, _, _ => by simp [Matrix.det_fin_zero]
  | k + 1, x, y, hx, hy, hxy => by
    let A : Matrix (Fin (k + 1)) (Fin (k + 1)) K := cauchyMat x y
    let B : Matrix (Fin (k + 1)) (Fin (k + 1)) K :=
      Matrix.of fun i j => A i j + (if i = 0 then (0 : K) else -1) * A 0 j
    have hBA : B.det = A.det :=
      Matrix.det_eq_of_forall_row_eq_smul_add_const
        (fun i => if i = 0 then (0 : K) else -1) 0 (by simp) (fun _ _ => rfl)
    let B' : Matrix (Fin (k + 1)) (Fin (k + 1)) K :=
      Matrix.of fun i j => if i = 0 then 1 else (x 0 - x i) * (x i - y j)⁻¹
    have hB_row : B = Matrix.of fun i j => (x 0 - y j)⁻¹ * B' i j := by
      ext i j
      simp only [Matrix.of_apply]
      by_cases hi : i = 0
      · subst hi
        simp [B, B', A, cauchyMat]
      · have h0j : x 0 - y j ≠ 0 := sub_ne_zero.mpr (hxy 0 j)
        have hij : x i - y j ≠ 0 := sub_ne_zero.mpr (hxy i j)
        dsimp only [B, B', A, cauchyMat]
        simp only [Matrix.of_apply, ite_eq_right hi]
        field_simp
        ring
    have hBB' : B.det = (∏ j : Fin (k + 1), (x 0 - y j)⁻¹) * B'.det := by
      rw [hB_row, Matrix.det_mul_row (fun j => (x 0 - y j)⁻¹) B']
    let C' : Matrix (Fin (k + 1)) (Fin (k + 1)) K :=
      Matrix.of fun i j => B' i j + B' i 0 * (if j = 0 then (0 : K) else -1)
    have hCB' : C'.det = B'.det := by
      rw [← Matrix.det_transpose C', ← Matrix.det_transpose B']
      exact Matrix.det_eq_of_forall_row_eq_smul_add_const
        (fun j => if j = 0 then (0 : K) else -1) 0 (by simp) (fun j i => by
          simp [C', Matrix.transpose_apply, mul_comm])
    have hC0 : ∀ j : Fin k, C' 0 j.succ = 0 := fun j => by
      simp [C', B', Fin.succ_ne_zero]
    have hC00 : C' 0 0 = 1 := by simp [C', B']
    have hCsub : C'.submatrix Fin.succ Fin.succ =
        Matrix.of fun i j : Fin k =>
          ((x 0 - x i.succ) * (x i.succ - y 0)⁻¹) *
            (cauchyMat (x ∘ Fin.succ) (y ∘ Fin.succ) i j * (y j.succ - y 0)) := by
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.of_apply, C', B', cauchyMat, Function.comp_apply,
        Fin.succ_ne_zero, ↓reduceIte]
      have hi0 : x i.succ - y 0 ≠ 0 := sub_ne_zero.mpr (hxy i.succ 0)
      have hij : x i.succ - y j.succ ≠ 0 := sub_ne_zero.mpr (hxy i.succ j.succ)
      field_simp
      ring
    have hDetC : C'.det = (C'.submatrix Fin.succ Fin.succ).det := by
      rw [Matrix.det_succ_row_zero C', Fin.sum_univ_succ]
      have hSum0 : (∑ j : Fin k,
          (-1 : K) ^ (j.succ : Nat) * C' 0 j.succ *
            (C'.submatrix Fin.succ j.succ.succAbove).det) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [hC0 j, mul_zero, zero_mul]
      rw [hSum0, add_zero, Fin.val_zero, pow_zero, one_mul, hC00, one_mul, Fin.succAbove_zero]
    have hSubDet : (C'.submatrix Fin.succ Fin.succ).det =
        (∏ i : Fin k, (x 0 - x i.succ) * (x i.succ - y 0)⁻¹) *
          ((∏ j : Fin k, (y j.succ - y 0)) *
            (cauchyMat (x ∘ Fin.succ) (y ∘ Fin.succ)).det) := by
      rw [hCsub]
      change (Matrix.of fun i j : Fin k =>
          ((x 0 - x i.succ) * (x i.succ - y 0)⁻¹) *
            ((Matrix.of fun i j : Fin k =>
              cauchyMat (x ∘ Fin.succ) (y ∘ Fin.succ) i j * (y j.succ - y 0)) i j)).det = _
      rw [Matrix.det_mul_column
        (fun i : Fin k => (x 0 - x i.succ) * (x i.succ - y 0)⁻¹)
        (Matrix.of fun i j : Fin k =>
          cauchyMat (x ∘ Fin.succ) (y ∘ Fin.succ) i j * (y j.succ - y 0))]
      congr 1
      have hMulRow : (Matrix.of fun i j : Fin k =>
          cauchyMat (x ∘ Fin.succ) (y ∘ Fin.succ) i j * (y j.succ - y 0)) =
          Matrix.of fun i j : Fin k =>
            (y j.succ - y 0) * cauchyMat (x ∘ Fin.succ) (y ∘ Fin.succ) i j := by
        ext i j; simp [mul_comm]
      rw [hMulRow, Matrix.det_mul_row]
    have hIH : (cauchyMat (x ∘ Fin.succ) (y ∘ Fin.succ)).det ≠ 0 :=
      cauchyMat_det_ne_zero (x ∘ Fin.succ) (y ∘ Fin.succ)
        (hx.comp (Fin.succ_injective k)) (hy.comp (Fin.succ_injective k))
        (fun i j => hxy i.succ j.succ)
    have hp1 : (∏ j : Fin (k + 1), (x 0 - y j)⁻¹) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro j _
      exact inv_ne_zero (sub_ne_zero.mpr (hxy 0 j))
    have hp2 : (∏ i : Fin k, (x 0 - x i.succ) * (x i.succ - y 0)⁻¹) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro i _
      refine mul_ne_zero (sub_ne_zero.mpr ?_) (inv_ne_zero (sub_ne_zero.mpr (hxy i.succ 0)))
      intro heq
      exact Fin.succ_ne_zero i (hx heq).symm
    have hp3 : (∏ j : Fin k, (y j.succ - y 0)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro j _
      refine sub_ne_zero.mpr ?_
      intro heq
      exact Fin.succ_ne_zero j (hy heq)
    rw [← hBA, hBB', ← hCB', hDetC, hSubDet]
    exact mul_ne_zero hp1 (mul_ne_zero hp2 (mul_ne_zero hp3 hIH))

/-- Node pairing built from an embedding `s : Fin (2 * r) ↪ K`: left `r` nodes. -/
def cauchyLeft {K : Type*} {r : Nat} (s : Fin (2 * r) ↪ K) : Fin r → K :=
  fun i => s ⟨i.val, by omega⟩

/-- Node pairing built from an embedding `s : Fin (2 * r) ↪ K`: right `r` nodes. -/
def cauchyRight {K : Type*} {r : Nat} (s : Fin (2 * r) ↪ K) : Fin r → K :=
  fun j => s ⟨r + j.val, by omega⟩

/-- The `r × r` Cauchy matrix built from `s : Fin (2 * r) ↪ K`. -/
def cauchySquare {K : Type*} [Field K] {r : Nat} (s : Fin (2 * r) ↪ K) :
    Matrix (Fin r) (Fin r) K :=
  cauchyMat (cauchyLeft s) (cauchyRight s)

/-- Every square submatrix of `cauchySquare s` has nonzero determinant. -/
theorem cauchySquare_submatrix_det_ne_zero {K : Type*} [Field K] {r k : Nat}
    (s : Fin (2 * r) ↪ K) (rows : Fin k ↪ Fin r) (cols : Fin k ↪ Fin r) :
    ((cauchySquare s).submatrix rows cols).det ≠ 0 := by
  rw [cauchySquare, cauchyMat_submatrix]
  refine cauchyMat_det_ne_zero _ _ ?_ ?_ ?_
  · intro i j h
    apply rows.injective
    have hs := s.injective h
    exact Fin.ext (by simpa [Fin.ext_iff] using hs)
  · intro i j h
    apply cols.injective
    have hs := s.injective h
    exact Fin.ext (by
      have hv : r + (cols i).val = r + (cols j).val := by simpa [Fin.ext_iff] using hs
      omega)
  · intro i j h
    have hs := s.injective h
    have hv : (rows i).val = r + (cols j).val := by simpa [Fin.ext_iff] using hs
    have hi := (rows i).isLt
    omega

/-- In particular, `cauchySquare s` itself is invertible over `K`. -/
theorem cauchySquare_det_ne_zero {K : Type*} [Field K] {r : Nat} (s : Fin (2 * r) ↪ K) :
    (cauchySquare s).det ≠ 0 := by
  have h := cauchySquare_submatrix_det_ne_zero s (Function.Embedding.refl (Fin r))
    (Function.Embedding.refl (Fin r))
  rwa [show (cauchySquare s).submatrix (Function.Embedding.refl (Fin r))
      (Function.Embedding.refl (Fin r)) = cauchySquare s from rfl] at h

/-- From any `Finset K` of cardinality at least `m`, construct an embedding `Fin m ↪ K`. -/
theorem exists_embedding_of_finset_card {K : Type*} {m : Nat} {S : Finset K}
    (hCard : m ≤ S.card) : Nonempty (Fin m ↪ K) := by
  let e : S ≃ Fin S.card := S.equivFin
  refine ⟨⟨fun i => (e.symm ⟨i.val, lt_of_lt_of_le i.isLt hCard⟩).1, ?_⟩⟩
  intro i j hij
  have hSub : e.symm ⟨i.val, lt_of_lt_of_le i.isLt hCard⟩ =
      e.symm ⟨j.val, lt_of_lt_of_le j.isLt hCard⟩ := Subtype.ext hij
  have hFin := congrArg Fin.val (e.symm.injective hSub)
  exact Fin.ext (by simpa using hFin)

/-- Over an infinite field `K`, for any `m : Nat` there exists an embedding `Fin m ↪ K`. -/
theorem exists_embedding_infinite {K : Type*} [Infinite K] (m : Nat) :
    Nonempty (Fin m ↪ K) := by
  obtain ⟨S, hCard⟩ := Infinite.exists_subset_card_eq K m
  exact exists_embedding_of_finset_card (le_of_eq hCard.symm)

end CauchyTotalNonsingularity

/-! ## Section 2: Rank-to-Minor Bridge and Repaired `Lemma 18` -/

section BlockIdentitiesAndMinors

/-- Extract `s` linearly independent column indices (`ker = ⊥`) from `s ≤ M.rank`. -/
theorem exists_cols_ker_eq_bot_of_le_rank {K : Type*} [Field K] :
    ∀ {m n s : Nat} (M : Matrix (Fin m) (Fin n) K), s ≤ M.rank →
      ∃ c : Fin s → Fin n, LinearMap.ker (M.submatrix id c).mulVecLin = ⊥
  | _, _, 0, _, _ => by
    refine ⟨Fin.elim0, ?_⟩
    rw [LinearMap.ker_eq_bot']
    intro v _
    exact Subsingleton.elim v 0
  | m, n, s + 1, M, hRk => by
    obtain ⟨c₀, hc₀⟩ := exists_cols_ker_eq_bot_of_le_rank M (Nat.le_of_succ_le hRk)
    let M₀ : Matrix (Fin m) (Fin s) K := M.submatrix id c₀
    let S₀ : Submodule K (Fin m → K) := LinearMap.range M₀.mulVecLin
    have hDimS₀ : Module.finrank K S₀ = s := by
      have hRK := LinearMap.finrank_range_add_finrank_ker M₀.mulVecLin
      rw [hc₀, finrank_bot, add_zero, Module.finrank_pi, Fintype.card_fin] at hRK
      exact hRK
    have hNotLe : ¬ (LinearMap.range M.mulVecLin ≤ S₀) := by
      intro hLe
      have hFin := Submodule.finrank_mono hLe
      change M.rank ≤ Module.finrank K S₀ at hFin
      rw [hDimS₀] at hFin
      omega
    obtain ⟨y, ⟨x, rfl⟩, hyNot⟩ := SetLike.not_le_iff_exists.mp hNotLe
    have hColNot : ∃ j₀ : Fin n, M.col j₀ ∉ S₀ := by
      by_contra hAll
      push Not at hAll
      apply hyNot
      have hEq : M.mulVecLin x = ∑ j : Fin n, x j • M.col j := by
        ext i
        simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
      rw [hEq]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hAll j)
    obtain ⟨j₀, hj₀⟩ := hColNot
    refine ⟨Fin.cons j₀ c₀, ?_⟩
    rw [LinearMap.ker_eq_bot']
    intro v hv
    have hvEq : v 0 • M.col j₀ + M₀.mulVec (v ∘ Fin.succ) = 0 := by
      have h1 : (M.submatrix id (Fin.cons j₀ c₀)).mulVec v =
          v 0 • M.col j₀ + M₀.mulVec (v ∘ Fin.succ) := by
        ext i
        simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq,
          Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Pi.add_apply, Pi.smul_apply,
          Matrix.col_apply, smul_eq_mul, mul_comm, M₀]
        rfl
      rw [← h1]
      exact hv
    have hv0 : v 0 = 0 := by
      by_contra hnz
      apply hj₀
      have hMem : M.col j₀ = -(v 0)⁻¹ • M₀.mulVec (v ∘ Fin.succ) := by
        have h2 : v 0 • M.col j₀ = -M₀.mulVec (v ∘ Fin.succ) := eq_neg_of_add_eq_zero_left hvEq
        calc
          M.col j₀ = (v 0)⁻¹ • (v 0 • M.col j₀) := by
            rw [smul_smul, inv_mul_cancel₀ hnz, one_smul]
          _ = (v 0)⁻¹ • (-M₀.mulVec (v ∘ Fin.succ)) := by rw [h2]
          _ = -(v 0)⁻¹ • M₀.mulVec (v ∘ Fin.succ) := by simp
      rw [hMem]
      exact S₀.smul_mem _ ⟨v ∘ Fin.succ, rfl⟩
    have hvSucc : M₀.mulVec (v ∘ Fin.succ) = 0 := by
      simpa [hv0] using hvEq
    have hvTail : v ∘ Fin.succ = 0 := (LinearMap.ker_eq_bot'.mp hc₀) _ hvSucc
    ext i
    refine Fin.cases hv0 (fun j => congrFun hvTail j) i

/-- Rank-to-minor bridge over any field `K`: if `M.rank = s`, then `M` admits an `s × s`
submatrix with nonzero determinant (in fact with injective `Fin s → ...` row/col maps). -/
theorem exists_submatrix_det_ne_zero_of_rank_eq {K : Type*} [Field K]
    {m n s : Nat} (M : Matrix (Fin m) (Fin n) K) (hRk : s ≤ M.rank) :
    ∃ (r : Fin s → Fin m) (c : Fin s → Fin n), (M.submatrix r c).det ≠ 0 := by
  obtain ⟨c, hc⟩ := exists_cols_ker_eq_bot_of_le_rank M hRk
  let B : Matrix (Fin m) (Fin s) K := M.submatrix id c
  have hBRk : B.rank = s := by
    have hRK := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    rw [hc, finrank_bot, add_zero, Module.finrank_pi, Fintype.card_fin] at hRK
    exact hRK
  have hBTRk : s ≤ Bᵀ.rank := by
    rw [Matrix.rank_transpose, hBRk]
  obtain ⟨r, hr⟩ := exists_cols_ker_eq_bot_of_le_rank Bᵀ hBTRk
  let A : Matrix (Fin s) (Fin s) K := Bᵀ.submatrix id r
  have hARange : LinearMap.range A.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hRK := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rw [hr, finrank_bot, add_zero, Module.finrank_pi, Fintype.card_fin] at hRK
    rw [hRK, Module.finrank_pi, Fintype.card_fin]
  have hRightInv : ∀ j : Fin s, ∃ col_j : Fin s → K, A.mulVec col_j = Pi.single j 1 := by
    intro j
    have hMem : (Pi.single j 1 : Fin s → K) ∈ LinearMap.range A.mulVecLin := by
      rw [hARange]; trivial
    exact hMem
  choose colFn hColEq using hRightInv
  let AInv : Matrix (Fin s) (Fin s) K := fun i j => colFn j i
  have hMul : A * AInv = 1 := by
    ext i j
    have h1 := congrFun (hColEq j) i
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply] at h1
    dsimp only [AInv]
    rw [h1]
  have hDetA : A.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hMul
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  refine ⟨r, c, ?_⟩
  have hAT : A = (M.submatrix r c)ᵀ := by
    ext i j
    rfl
  rw [hAT, Matrix.det_transpose] at hDetA
  exact hDetA

/-- Top `n` rows `U : Matrix (Fin n) (Fin r) K` of an `r × r` matrix `R`. -/
def rowTopBlock {K : Type*} {n r : Nat} (hnr : n ≤ r) (R : Matrix (Fin r) (Fin r) K) :
    Matrix (Fin n) (Fin r) K :=
  fun i j => R ⟨i.val, Nat.lt_of_lt_of_le i.isLt hnr⟩ j

/-- Bottom `r - n` rows `U' : Matrix (Fin (r - n)) (Fin r) K` of an `r × r` matrix `R`. -/
def rowBotBlock {K : Type*} {n r : Nat} (hnr : n ≤ r) (R : Matrix (Fin r) (Fin r) K) :
    Matrix (Fin (r - n)) (Fin r) K :=
  fun i j => R ⟨n + i.val, by omega⟩ j

/-- Left `n` columns `V' : Matrix (Fin r) (Fin n) K` of an `r × r` matrix `RInv`. -/
def colLeftBlock {K : Type*} {n r : Nat} (hnr : n ≤ r) (RInv : Matrix (Fin r) (Fin r) K) :
    Matrix (Fin r) (Fin n) K :=
  fun i j => RInv i ⟨j.val, Nat.lt_of_lt_of_le j.isLt hnr⟩

/-- Right `r - n` columns `V : Matrix (Fin r) (Fin (r - n)) K` of an `r × r` matrix `RInv`. -/
def colRightBlock {K : Type*} {n r : Nat} (hnr : n ≤ r) (RInv : Matrix (Fin r) (Fin r) K) :
    Matrix (Fin r) (Fin (r - n)) K :=
  fun i j => RInv i ⟨n + j.val, by omega⟩

/-- Helper: split a sum over `Fin r` at `n ≤ r` into `Fin n` and `Fin (r - n)`. -/
theorem sum_fin_split {M : Type*} [AddCommMonoid M] {n r : Nat} (hnr : n ≤ r) (f : Fin r → M) :
    (∑ t : Fin r, f t) =
      (∑ i : Fin n, f ⟨i.val, Nat.lt_of_lt_of_le i.isLt hnr⟩) +
        (∑ j : Fin (r - n), f ⟨n + j.val, by omega⟩) := by
  let e : Fin n ⊕ Fin (r - n) ≃ Fin r :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hnr))
  rw [← Fintype.sum_equiv e (fun x => f (e x)) f (fun _ => rfl), Fintype.sum_sum_type]
  congr 1

/-- Helper: split a sum over `Fin (a + b)` cleanly into `Fin a` and `Fin b`. -/
theorem sum_fin_add {M : Type*} [AddCommMonoid M] {a b : Nat} (f : Fin (a + b) → M) :
    (∑ t : Fin (a + b), f t) =
      (∑ i : Fin a, f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩) +
        (∑ j : Fin b, f ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩) := by
  rw [← Fintype.sum_equiv finSumFinEquiv (fun x => f (finSumFinEquiv x)) f (fun _ => rfl),
    Fintype.sum_sum_type]
  rfl

/-- Repaired `Lemma 18`: for any `R * RInv = 1` and `RInv * R = 1`, setting `U = rowTopBlock R`,
`U' = rowBotBlock R`, `V' = colLeftBlock RInv`, `V = colRightBlock RInv` yields the exact block
equations `U * V' = 1`, `U * V = 0`, `U' * V' = 0`, `U' * V = 1`, and `V' * U + V * U' = 1`. -/
theorem lemma18_block_identities {K : Type*} [CommRing K] {n r : Nat} (hnr : n ≤ r)
    (R RInv : Matrix (Fin r) (Fin r) K)
    (hRRInv : R * RInv = 1) (hRInvR : RInv * R = 1) :
    let U := rowTopBlock hnr R
    let U' := rowBotBlock hnr R
    let V' := colLeftBlock hnr RInv
    let V := colRightBlock hnr RInv
    U * V' = 1 ∧ U * V = 0 ∧ U' * V' = 0 ∧ U' * V = 1 ∧ V' * U + V * U' = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    have h := congrFun (congrFun hRRInv ⟨i.val, Nat.lt_of_lt_of_le i.isLt hnr⟩)
      ⟨j.val, Nat.lt_of_lt_of_le j.isLt hnr⟩
    simpa [rowTopBlock, colLeftBlock, Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using h
  · ext i j
    have h := congrFun (congrFun hRRInv ⟨i.val, Nat.lt_of_lt_of_le i.isLt hnr⟩)
      ⟨n + j.val, by omega⟩
    have hne : (⟨i.val, Nat.lt_of_lt_of_le i.isLt hnr⟩ : Fin r) ≠ ⟨n + j.val, by omega⟩ := by
      intro he; have hv := congrArg Fin.val he; have := i.isLt; dsimp at hv; omega
    simpa [rowTopBlock, colRightBlock, Matrix.mul_apply, Matrix.one_apply, hne] using h
  · ext i j
    have h := congrFun (congrFun hRRInv ⟨n + i.val, by omega⟩)
      ⟨j.val, Nat.lt_of_lt_of_le j.isLt hnr⟩
    have hne : (⟨n + i.val, by omega⟩ : Fin r) ≠ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hnr⟩ := by
      intro he; have hv := congrArg Fin.val he; have := j.isLt; dsimp at hv; omega
    simpa [rowBotBlock, colLeftBlock, Matrix.mul_apply, Matrix.one_apply, hne] using h
  · ext i j
    have h := congrFun (congrFun hRRInv ⟨n + i.val, by omega⟩) ⟨n + j.val, by omega⟩
    simpa [rowBotBlock, colRightBlock, Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using h
  · ext i j
    have h := congrFun (congrFun hRInvR i) j
    have hSplit := sum_fin_split hnr (fun t => RInv i t * R t j)
    rw [Matrix.mul_apply] at h
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
    dsimp only [colLeftBlock, rowTopBlock, colRightBlock, rowBotBlock]
    rw [hSplit] at h
    exact h

/-- Block decomposition of `R * M * RInv` into `(U, U', V', V)` blocks. -/
theorem conjMat_blocks {K : Type*} [CommRing K] {n r : Nat} (hnr : n ≤ r)
    (R RInv M : Matrix (Fin r) (Fin r) K) :
    topLeftBlock hnr (R * M * RInv) = rowTopBlock hnr R * M * colLeftBlock hnr RInv ∧
    topRightBlock hnr (R * M * RInv) = rowTopBlock hnr R * M * colRightBlock hnr RInv ∧
    botLeftBlock hnr (R * M * RInv) = rowBotBlock hnr R * M * colLeftBlock hnr RInv ∧
    botRightBlock hnr (R * M * RInv) = rowBotBlock hnr R * M * colRightBlock hnr RInv := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;>
    simp [topLeftBlock, topRightBlock, botLeftBlock, botRightBlock, castTop, castBot, Fin.castLE,
      rowTopBlock, rowBotBlock, colLeftBlock, colRightBlock, Matrix.mul_apply, Finset.sum_mul,
      mul_assoc]

/-- Conjugating diagonal matrices `D k = diagonal (d k)` by invertible `(R, RInv)` yields a
commuting extension of its top-left blocks. -/
theorem conjDiag_isCommutingExt {K : Type*} [CommRing K] {p n r : Nat} (hnr : n ≤ r)
    (R RInv : Matrix (Fin r) (Fin r) K) (_hInv1 : R * RInv = 1) (hInv2 : RInv * R = 1)
    (d : Fin p → Fin r → K) :
    let Z : Fin p → Matrix (Fin r) (Fin r) K := fun k => R * Matrix.diagonal (d k) * RInv
    IsCommutingExt hnr (fun k => topLeftBlock hnr (Z k)) Z := by
  refine ⟨fun i j => ?_, fun _ => rfl⟩
  have hDiag : Matrix.diagonal (d i) * Matrix.diagonal (d j) =
      Matrix.diagonal (d j) * Matrix.diagonal (d i) := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; funext t; exact mul_comm _ _
  calc
    (R * Matrix.diagonal (d i) * RInv) * (R * Matrix.diagonal (d j) * RInv)
      = R * Matrix.diagonal (d i) * (RInv * R) * Matrix.diagonal (d j) * RInv := by
          simp only [Matrix.mul_assoc]
    _ = R * (Matrix.diagonal (d i) * Matrix.diagonal (d j)) * RInv := by
          rw [hInv2, Matrix.mul_one, Matrix.mul_assoc R]
    _ = R * (Matrix.diagonal (d j) * Matrix.diagonal (d i)) * RInv := by
          rw [hDiag]
    _ = (R * Matrix.diagonal (d j) * RInv) * (R * Matrix.diagonal (d i) * RInv) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc RInv R, hInv2, Matrix.one_mul]

/-- Helper: given any subset `I` of `Fin r` of size `s ≤ r`, construct a splitting bijection
`Fin s ⊕ Fin (r - s) ≃ Fin r` whose left summand lands in `I` and right summand in `Iᶜ`. -/
noncomputable def splitSubsetEquiv {r s : Nat} (I : Finset (Fin r)) (hI : I.card = s) :
    Fin s ⊕ Fin (r - s) ≃ Fin r :=
  let eL : Fin s ≃ {i : Fin r // i ∈ I} := (Finset.equivFinOfCardEq hI).symm
  let hComp : Fintype.card {i : Fin r // i ∉ I} = r - s := by
    have h1 := Fintype.card_subtype_compl (fun i : Fin r => i ∈ I)
    simp only [Fintype.card_fin, Fintype.card_coe, hI] at h1
    exact h1
  let eR : Fin (r - s) ≃ {i : Fin r // i ∉ I} := (Fintype.equivFinOfCardEq hComp).symm
  (Equiv.sumCongr eL eR).trans (Equiv.sumCompl (fun i : Fin r => i ∈ I))

/-- Left summands of `splitSubsetEquiv I hI` belong to `I`. -/
theorem splitSubsetEquiv_inl_mem {r s : Nat} (I : Finset (Fin r)) (hI : I.card = s) (i : Fin s) :
    splitSubsetEquiv I hI (Sum.inl i) ∈ I := by
  simp [splitSubsetEquiv]

/-- Right summands of `splitSubsetEquiv I hI` do not belong to `I`. -/
theorem splitSubsetEquiv_inr_notMem {r s : Nat} (I : Finset (Fin r)) (hI : I.card = s)
    (j : Fin (r - s)) :
    splitSubsetEquiv I hI (Sum.inr j) ∉ I := by
  dsimp only [splitSubsetEquiv]
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCompl_apply_inr]
  exact (fun x : {i : Fin r // i ∉ I} => x.2) _

/-- Left restriction of `splitSubsetEquiv` as an embedding `Fin s ↪ Fin r`. -/
noncomputable def subsetEmb {r s : Nat} (I : Finset (Fin r)) (hI : I.card = s) : Fin s ↪ Fin r :=
  ⟨fun i => splitSubsetEquiv I hI (Sum.inl i), fun _ _ h =>
    Sum.inl.inj ((splitSubsetEquiv I hI).injective h)⟩

/-- Application formula for `subsetEmb`. -/
@[simp]
theorem subsetEmb_apply {r s : Nat} (I : Finset (Fin r)) (hI : I.card = s) (i : Fin s) :
    subsetEmb I hI i = splitSubsetEquiv I hI (Sum.inl i) :=
  rfl

/-- Right complement restriction of `splitSubsetEquiv` as an embedding `Fin (r - s) ↪ Fin r`. -/
noncomputable def complEmb {r s : Nat} (I : Finset (Fin r)) (hI : I.card = s) :
    Fin (r - s) ↪ Fin r :=
  ⟨fun j => splitSubsetEquiv I hI (Sum.inr j), fun _ _ h =>
    Sum.inr.inj ((splitSubsetEquiv I hI).injective h)⟩

/-- Application formula for `complEmb`. -/
@[simp]
theorem complEmb_apply {r s : Nat} (I : Finset (Fin r)) (hI : I.card = s) (j : Fin (r - s)) :
    complEmb I hI j = splitSubsetEquiv I hI (Sum.inr j) :=
  rfl

/-- Every `(r - n) × (r - n)` column-submatrix of `U' = rowBotBlock R` is invertible whenever
all `n × n` row-submatrices of `V' = colLeftBlock RInv` are invertible. -/
theorem rowBotBlock_minor_det_ne_zero {K : Type*} [Field K] {n r : Nat} (hnr : n ≤ r)
    (R RInv : Matrix (Fin r) (Fin r) K) (hRInvR : RInv * R = 1) (hRRInv : R * RInv = 1)
    (hV' : ∀ rows : Fin n ↪ Fin r, ((colLeftBlock hnr RInv).submatrix rows id).det ≠ 0)
    (I : Finset (Fin r)) (hI : I.card = r - n) :
    ((rowBotBlock hnr R).submatrix id (subsetEmb I hI)).det ≠ 0 := by
  let U := rowTopBlock hnr R
  let U' := rowBotBlock hnr R
  let V' := colLeftBlock hnr RInv
  let V := colRightBlock hnr RInv
  have hId := lemma18_block_identities hnr R RInv hRRInv hRInvR
  let eCast : Fin n ≃ Fin (r - (r - n)) := finCongr (by omega)
  let fRows : Fin n ↪ Fin r :=
    ⟨fun i => (complEmb I hI) (eCast i), fun a b h => eCast.injective ((complEmb I hI).injective h)⟩
  have hV'F : (V'.submatrix fRows id).det ≠ 0 := hV' fRows
  let U'I : Matrix (Fin (r - n)) (Fin (r - n)) K := U'.submatrix id (subsetEmb I hI)
  have hKer : LinearMap.ker U'I.mulVecLin = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro w hw
    let y : Fin r → K := fun t => if ht : t ∈ I then w ((Finset.equivFinOfCardEq hI) ⟨t, ht⟩) else 0
    have hyI : ∀ i : Fin (r - n), y (subsetEmb I hI i) = w i := fun i => by
      have hMem : subsetEmb I hI i ∈ I := splitSubsetEquiv_inl_mem I hI i
      dsimp only [y]
      split_ifs
      · congr 1
        apply (Finset.equivFinOfCardEq hI).symm.injective
        rw [Equiv.symm_apply_apply]
        apply Subtype.ext
        simp [splitSubsetEquiv]
    have hyC : ∀ j : Fin n, y (fRows j) = 0 := fun j => by
      have hNot := splitSubsetEquiv_inr_notMem I hI (eCast j)
      change y (splitSubsetEquiv I hI (Sum.inr (eCast j))) = 0
      simp [y, hNot]
    have hU'y : U'.mulVec y = 0 := by
      ext a
      have hSplit : (∑ t : Fin r, U' a t * y t) =
          (∑ t ∈ I, U' a t * y t) + (∑ t ∈ Iᶜ, U' a t * y t) :=
        (Finset.sum_add_sum_compl I (fun t => U' a t * y t)).symm
      have hComp0 : (∑ t ∈ Iᶜ, U' a t * y t) = 0 := Finset.sum_eq_zero fun t ht => by
        have hnt : t ∉ I := (Finset.mem_compl.mp ht)
        simp [y, hnt]
      have hEquivI : (∑ t ∈ I, U' a t * y t) = ∑ i : Fin (r - n), U'I a i * w i := by
        rw [← Finset.sum_coe_sort I]
        refine (Fintype.sum_equiv (Finset.equivFinOfCardEq hI).symm _ _ fun i => ?_).symm
        simp only [U'I, Matrix.submatrix_apply, id_eq, ← hyI i]
        rfl
      have hwa := congrFun hw a
      change (∑ i : Fin (r - n), U'I a i * w i) = 0 at hwa
      change (∑ t : Fin r, U' a t * y t) = 0
      rw [hSplit, hComp0, add_zero, hEquivI, hwa]
    have hyV' : y = V'.mulVec (U.mulVec y) := by
      have h1 := congrArg (fun M : Matrix (Fin r) (Fin r) K => M.mulVec y) hId.2.2.2.2
      rw [Matrix.one_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        show U'.mulVec y = 0 from hU'y, Matrix.mulVec_zero, add_zero] at h1
      exact h1.symm
    have hz0 : (V'.submatrix fRows id).mulVec (U.mulVec y) = 0 := by
      ext j
      have h2 := congrFun hyV' (fRows j)
      rw [hyC j] at h2
      simpa [Matrix.mulVec, dotProduct] using h2.symm
    have hzZero : U.mulVec y = 0 := by
      have hInj := Matrix.mulVec_injective_of_det_mem_nonZeroDivisors
        (mem_nonZeroDivisors_of_ne_zero hV'F)
      exact hInj (by simpa using hz0)
    have hy0 : y = 0 := by rw [hyV', hzZero, Matrix.mulVec_zero]
    ext i
    rw [← hyI i, hy0]
    rfl
  have hRK := LinearMap.finrank_range_add_finrank_ker U'I.mulVecLin
  rw [hKer, finrank_bot, add_zero, Module.finrank_pi, Fintype.card_fin] at hRK
  have hARange : LinearMap.range U'I.mulVecLin = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [hRK, Module.finrank_pi, Fintype.card_fin])
  have hCols : ∀ j : Fin (r - n), ∃ col_j, U'I.mulVec col_j = Pi.single j 1 := fun j => by
    have : (Pi.single j 1 : Fin (r - n) → K) ∈ LinearMap.range U'I.mulVecLin := by
      rw [hARange]; trivial
    exact this
  choose colFn hColEq using hCols
  let U'Inv : Matrix (Fin (r - n)) (Fin (r - n)) K := fun i j => colFn j i
  have hMul : U'I * U'Inv = 1 := by
    ext i j
    have h1 := congrFun (hColEq j) i
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply] at h1
    dsimp only [U'Inv]
    rw [h1]
  intro hDet0
  have h1 := congrArg Matrix.det hMul
  rw [Matrix.det_mul, hDet0, zero_mul, Matrix.det_one] at h1
  exact zero_ne_one h1

/-- For any `s ≤ n` (`r - n ≤ r - s`), if every `(r - n) × (r - n)` row-submatrix of
`V = colRightBlock RInv` is invertible, then every `n × s` column-submatrix `U_S` of
`U = rowTopBlock R` has trivial kernel (`ker = ⊥`) and rank `s`. -/
theorem rowTopBlock_minor_ker_eq_bot {K : Type*} [Field K] {n r s : Nat} (hnr : n ≤ r)
    (hsn : s ≤ n) (R RInv : Matrix (Fin r) (Fin r) K)
    (hRInvR : RInv * R = 1) (hRRInv : R * RInv = 1)
    (hV : ∀ rows : Fin (r - n) ↪ Fin r, ((colRightBlock hnr RInv).submatrix rows id).det ≠ 0)
    (S : Finset (Fin r)) (hS : S.card = s) :
    LinearMap.ker ((rowTopBlock hnr R).submatrix id (subsetEmb S hS)).mulVecLin = ⊥ := by
  let U := rowTopBlock hnr R
  let U' := rowBotBlock hnr R
  let V' := colLeftBlock hnr RInv
  let V := colRightBlock hnr RInv
  have hId := lemma18_block_identities hnr R RInv hRRInv hRInvR
  have hComplGe : r - n ≤ Sᶜ.card := by
    have h1 := Finset.card_compl S
    simp only [Fintype.card_fin, hS] at h1
    omega
  obtain ⟨T, hTSub, hTCard⟩ := Finset.exists_subset_card_eq hComplGe
  have hVT : (V.submatrix (subsetEmb T hTCard) id).det ≠ 0 := hV (subsetEmb T hTCard)
  let US := U.submatrix id (subsetEmb S hS)
  rw [LinearMap.ker_eq_bot']
  intro w hw
  let y : Fin r → K := fun t => if ht : t ∈ S then w ((Finset.equivFinOfCardEq hS) ⟨t, ht⟩) else 0
  have hyS : ∀ i : Fin s, y (subsetEmb S hS i) = w i := fun i => by
    have hMem : subsetEmb S hS i ∈ S := splitSubsetEquiv_inl_mem S hS i
    dsimp only [y]
    split_ifs
    · congr 1
      apply (Finset.equivFinOfCardEq hS).symm.injective
      rw [Equiv.symm_apply_apply]
      apply Subtype.ext
      simp [splitSubsetEquiv]
  have hyT : ∀ j : Fin (r - n), y (subsetEmb T hTCard j) = 0 := fun j => by
    have hMemT : subsetEmb T hTCard j ∈ T := splitSubsetEquiv_inl_mem T hTCard j
    have hNotS : subsetEmb T hTCard j ∉ S := Finset.mem_compl.mp (hTSub hMemT)
    dsimp only [y]
    simp only [hNotS, ↓reduceDIte]
  have hUy : U.mulVec y = 0 := by
    ext a
    have hSplit : (∑ t : Fin r, U a t * y t) =
        (∑ t ∈ S, U a t * y t) + (∑ t ∈ Sᶜ, U a t * y t) :=
      (Finset.sum_add_sum_compl S (fun t => U a t * y t)).symm
    have hComp0 : (∑ t ∈ Sᶜ, U a t * y t) = 0 := Finset.sum_eq_zero fun t ht => by
      have hnt : t ∉ S := Finset.mem_compl.mp ht
      simp [y, hnt]
    have hEquivS : (∑ t ∈ S, U a t * y t) = ∑ i : Fin s, US a i * w i := by
      rw [← Finset.sum_coe_sort S]
      refine (Fintype.sum_equiv (Finset.equivFinOfCardEq hS).symm _ _ fun i => ?_).symm
      simp only [US, Matrix.submatrix_apply, id_eq, ← hyS i]
      rfl
    have hwa := congrFun hw a
    change (∑ i : Fin s, US a i * w i) = 0 at hwa
    change (∑ t : Fin r, U a t * y t) = 0
    rw [hSplit, hComp0, add_zero, hEquivS, hwa]
  have hyV : y = V.mulVec (U'.mulVec y) := by
    have h1 := congrArg (fun M : Matrix (Fin r) (Fin r) K => M.mulVec y) hId.2.2.2.2
    rw [Matrix.one_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      show U.mulVec y = 0 from hUy, Matrix.mulVec_zero, zero_add] at h1
    exact h1.symm
  have hz0 : (V.submatrix (subsetEmb T hTCard) id).mulVec (U'.mulVec y) = 0 := by
    ext j
    have h2 := congrFun hyV (subsetEmb T hTCard j)
    rw [hyT j] at h2
    simpa [Matrix.mulVec, dotProduct] using h2.symm
  have hzZero : U'.mulVec y = 0 := by
    have hInj := Matrix.mulVec_injective_of_det_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero hVT)
    exact hInj (by simpa using hz0)
  have hy0 : y = 0 := by rw [hyV, hzZero, Matrix.mulVec_zero]
  ext i
  rw [← hyS i, hy0]
  rfl

/-- Rank consequence of `rowTopBlock_minor_ker_eq_bot`: `US.rank = s`. -/
theorem rowTopBlock_minor_rank_eq {K : Type*} [Field K] {n r s : Nat} (hnr : n ≤ r)
    (hsn : s ≤ n) (R RInv : Matrix (Fin r) (Fin r) K)
    (hRInvR : RInv * R = 1) (hRRInv : R * RInv = 1)
    (hV : ∀ rows : Fin (r - n) ↪ Fin r, ((colRightBlock hnr RInv).submatrix rows id).det ≠ 0)
    (S : Finset (Fin r)) (hS : S.card = s) :
    ((rowTopBlock hnr R).submatrix id (subsetEmb S hS)).rank = s := by
  have hKer := rowTopBlock_minor_ker_eq_bot hnr hsn R RInv hRInvR hRRInv hV S hS
  have hRK := LinearMap.finrank_range_add_finrank_ker
    ((rowTopBlock hnr R).submatrix id (subsetEmb S hS)).mulVecLin
  rw [hKer, finrank_bot, add_zero, Module.finrank_pi, Fintype.card_fin] at hRK
  exact hRK

/-- Full row-rank consequence for `(V')_S` (`|S| ≤ n`): when every `s × s` submatrix of `V'`
is invertible, `((colLeftBlock hnr RInv).submatrix (subsetEmb S hS) id)ᵀ` has trivial kernel and
rank `s`. -/
theorem colLeftBlock_minor_rank_eq {K : Type*} [Field K] {n r s : Nat} (hnr : n ≤ r)
    (hsn : s ≤ n) (RInv : Matrix (Fin r) (Fin r) K)
    (hV' : ∀ (rows : Fin s ↪ Fin r) (cols : Fin s ↪ Fin n),
      ((colLeftBlock hnr RInv).submatrix rows cols).det ≠ 0)
    (S : Finset (Fin r)) (hS : S.card = s) :
    LinearMap.ker ((colLeftBlock hnr RInv).submatrix (subsetEmb S hS) id)ᵀ.mulVecLin = ⊥ ∧
    ((colLeftBlock hnr RInv).submatrix (subsetEmb S hS) id).rank = s := by
  let cols : Fin s ↪ Fin n := ⟨fun j => ⟨j.val, lt_of_lt_of_le j.isLt hsn⟩,
    fun _ _ h => Fin.ext (by simpa [Fin.ext_iff] using h)⟩
  let Sub : Matrix (Fin s) (Fin s) K := (colLeftBlock hnr RInv).submatrix (subsetEmb S hS) cols
  have hDet : Sub.det ≠ 0 := hV' (subsetEmb S hS) cols
  have hDetT : Subᵀ.det ≠ 0 := by rw [Matrix.det_transpose]; exact hDet
  have hKerT : LinearMap.ker ((colLeftBlock hnr RInv).submatrix (subsetEmb S hS) id)ᵀ.mulVecLin = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have hSub : Subᵀ.mulVec x = 0 := by
      ext j
      have h1 := congrFun hx (cols j)
      simpa [Sub, Matrix.mulVec, dotProduct, Matrix.transpose_apply] using h1
    exact (Matrix.mulVec_injective_of_det_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero hDetT)) (by simpa using hSub)
  have hRkT : ((colLeftBlock hnr RInv).submatrix (subsetEmb S hS) id)ᵀ.rank = s := by
    have hRK := LinearMap.finrank_range_add_finrank_ker
      ((colLeftBlock hnr RInv).submatrix (subsetEmb S hS) id)ᵀ.mulVecLin
    rw [hKerT, finrank_bot, add_zero, Module.finrank_pi, Fintype.card_fin] at hRK
    exact hRK
  rw [Matrix.rank_transpose] at hRkT
  exact ⟨hKerT, hRkT⟩

end BlockIdentitiesAndMinors

/-! ## Section 3: Repaired `Lemma 19` and Constructive `0/1` Diagonal Witnesses -/

section ConstructiveZeroOneWitnesses

/-- Indicator vector `1_I : Fin r → K` taking `1` on `I` and `0` outside `I`. -/
def indicatorVec {K : Type*} [Zero K] [One K] {r : Nat} (I : Finset (Fin r)) : Fin r → K :=
  fun i => if i ∈ I then 1 else 0

/-- Exact block determinant formula for `Lemma 19` evaluated at indicator `1_I`:
reordering rows by `splitSubsetEquiv I hI` makes `(fromCols (diagonal 1_I * V) W)` block upper
triangular with diagonal blocks `V_I` and `W_{Iᶜ}`. -/
theorem lemma19_indicator_block_det {K : Type*} [CommRing K] {r s : Nat} (_hs : s ≤ r)
    (V : Matrix (Fin r) (Fin s) K) (W : Matrix (Fin r) (Fin (r - s)) K)
    (I : Finset (Fin r)) (hI : I.card = s) :
    ((Matrix.fromCols (Matrix.diagonal (indicatorVec (K := K) I) * V) W).submatrix
        (splitSubsetEquiv I hI) id).det =
      (V.submatrix (subsetEmb I hI) id).det *
        (W.submatrix (complEmb I hI) id).det := by
  let M := (Matrix.fromCols (Matrix.diagonal (indicatorVec (K := K) I) * V) W).submatrix
    (splitSubsetEquiv I hI) id
  have hBlock : M = Matrix.fromBlocks
      (V.submatrix (subsetEmb I hI) id)
      (W.submatrix (subsetEmb I hI) id)
      (0 : Matrix (Fin (r - s)) (Fin s) K)
      (W.submatrix (complEmb I hI) id) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · have hMem := splitSubsetEquiv_inl_mem I hI i
      simp only [M, Matrix.submatrix_apply, id_eq, Matrix.fromCols_apply_inl,
        Matrix.diagonal_mul, indicatorVec, hMem, ↓reduceIte, one_mul, subsetEmb_apply,
        Matrix.fromBlocks_apply₁₁]
    · simp only [M, Matrix.submatrix_apply, id_eq, Matrix.fromCols_apply_inr, subsetEmb_apply,
        Matrix.fromBlocks_apply₁₂]
    · have hNot := splitSubsetEquiv_inr_notMem I hI i
      simp only [M, Matrix.submatrix_apply, id_eq, Matrix.fromCols_apply_inl,
        Matrix.diagonal_mul, indicatorVec, hNot, ↓reduceIte, zero_mul, Matrix.fromBlocks_apply₂₁,
        Matrix.zero_apply]
    · simp only [M, Matrix.submatrix_apply, id_eq, Matrix.fromCols_apply_inr, complEmb_apply,
        Matrix.fromBlocks_apply₂₂]
  change M.det = _
  rw [hBlock, Matrix.det_fromBlocks_zero₂₁]

/-- Exact `0/1` iff criterion of `Lemma 19` over any field or integral domain `K`. -/
theorem lemma19_indicator_det_ne_zero_iff {K : Type*} [CommRing K] [IsDomain K] {r s : Nat}
    (hs : s ≤ r) (V : Matrix (Fin r) (Fin s) K) (W : Matrix (Fin r) (Fin (r - s)) K)
    (I : Finset (Fin r)) (hI : I.card = s) :
    ((Matrix.fromCols (Matrix.diagonal (indicatorVec (K := K) I) * V) W).submatrix
        (splitSubsetEquiv I hI) id).det ≠ 0 ↔
      (V.submatrix (subsetEmb I hI) id).det ≠ 0 ∧
      (W.submatrix (complEmb I hI) id).det ≠ 0 := by
  rw [lemma19_indicator_block_det hs V W I hI, mul_ne_zero_iff]

/-- Full formal-polynomial `Lemma 19` equivalence over any commutative ring with `[IsDomain K]`:
`det (fromCols (diagonal X * V) W) ≠ 0` in `MvPolynomial (Fin r) K` iff there exists an
`s`-element subset `I` whose corresponding `V_I` and `W_{Iᶜ}` minors are both nonzero. -/
theorem lemma19_fromCols_poly_ne_zero_iff {K : Type*} [CommRing K] [IsDomain K]
    {r s : Nat} (hs : s ≤ r) (V : Matrix (Fin r) (Fin s) K) (W : Matrix (Fin r) (Fin (r - s)) K) :
    let Xdiag : Matrix (Fin r) (Fin r) (MvPolynomial (Fin r) K) :=
      Matrix.diagonal (fun i => MvPolynomial.X i)
    let M : Matrix (Fin s ⊕ Fin (r - s)) (Fin s ⊕ Fin (r - s)) (MvPolynomial (Fin r) K) :=
      (Matrix.fromCols (Xdiag * V.map MvPolynomial.C) (W.map MvPolynomial.C)).submatrix
        (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hs))) id
    M.det ≠ 0 ↔ ∃ (I : Finset (Fin r)) (hI : I.card = s),
      (V.submatrix (subsetEmb I hI) id).det ≠ 0 ∧ (W.submatrix (complEmb I hI) id).det ≠ 0 := by
  intro Xdiag M
  let eDef : Fin s ⊕ Fin (r - s) ≃ Fin r :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hs))
  constructor
  · intro hPolyNe
    by_contra hAllZero
    push Not at hAllZero
    let imageL (σ : Equiv.Perm (Fin s ⊕ Fin (r - s))) : Finset (Fin r) :=
      Finset.univ.image (fun j : Fin s => eDef (σ (Sum.inl j)))
    have hMaps : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin s ⊕ Fin (r - s)))),
        imageL σ ∈ Finset.powersetCard s Finset.univ := by
      intro σ _
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      dsimp only [imageL]
      rw [Finset.card_image_of_injective _ (fun a b h =>
        Sum.inl.inj (σ.injective (eDef.injective h))), Finset.card_fin]
    rw [Matrix.det_apply, ← Finset.sum_fiberwise_of_maps_to hMaps] at hPolyNe
    apply hPolyNe
    refine Finset.sum_eq_zero fun I hI => ?_
    have hICard : I.card = s := (Finset.mem_powersetCard.mp hI).2
    let eI := splitSubsetEquiv I hICard
    let fRel : Equiv.Perm (Fin s ⊕ Fin (r - s)) := eI.trans eDef.symm
    let fiberEquiv : (Equiv.Perm (Fin s) × Equiv.Perm (Fin (r - s))) ≃
        {σ : Equiv.Perm (Fin s ⊕ Fin (r - s)) // imageL σ = I} :=
      { toFun := fun ⟨α, β⟩ =>
          ⟨(Equiv.Perm.sumCongr α β).trans fRel, by
            ext x
            simp only [imageL, Finset.mem_image, Finset.mem_univ, true_and,
              Equiv.trans_apply, Equiv.Perm.sumCongr_apply, Sum.map_inl, fRel]
            constructor
            · rintro ⟨j, rfl⟩
              rw [Equiv.apply_symm_apply eDef]
              exact splitSubsetEquiv_inl_mem I hICard (α j)
            · intro hxI
              let j0 : Fin s := (Finset.equivFinOfCardEq hICard) ⟨x, hxI⟩
              have hj0 : eI (Sum.inl j0) = x := by simp [eI, j0, splitSubsetEquiv]
              refine ⟨α.symm j0, ?_⟩
              rw [Equiv.apply_symm_apply eDef]
              simpa [eI] using hj0⟩
        invFun := fun ⟨σ, hσ⟩ =>
          let τ : Equiv.Perm (Fin s ⊕ Fin (r - s)) := σ.trans fRel.symm
          have hL : ∀ j : Fin s, ∃ j', τ (Sum.inl j) = Sum.inl j' := fun j => by
            have hIn : eDef (σ (Sum.inl j)) ∈ I := by
              rw [← hσ]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
            rcases hEq : eI.symm (eDef (σ (Sum.inl j))) with j' | j'
            · refine ⟨j', ?_⟩
              simpa [τ, fRel] using hEq
            · have hNot := splitSubsetEquiv_inr_notMem I hICard j'
              have hAp := congrArg eI hEq
              simp only [Equiv.apply_symm_apply] at hAp
              rw [← hAp] at hNot
              exact absurd hIn hNot
          have hR : ∀ j : Fin (r - s), ∃ j', τ (Sum.inr j) = Sum.inr j' := fun j => by
            by_contra hNo
            have hSub : ∃ j', τ (Sum.inr j) = Sum.inl j' := by
              rcases hT : τ (Sum.inr j) with a | b
              · exact ⟨a, rfl⟩
              · exact absurd ⟨b, hT⟩ hNo
            obtain ⟨j', hj'⟩ := hSub
            have hInI : eDef (σ (Sum.inr j)) ∈ I := by
              have hEq1 : eI (Sum.inl j') = eDef (σ (Sum.inr j)) := by
                simpa [τ, fRel] using (congrArg eI hj').symm
              rw [← hEq1]; exact splitSubsetEquiv_inl_mem I hICard j'
            rw [← hσ] at hInI
            obtain ⟨j0, _, hj0⟩ := Finset.mem_image.mp hInI
            have hInj := σ.injective (eDef.injective hj0)
            cases hInj
          have hPreL : ∀ j' : Fin s, ∃ j : Fin s, τ (Sum.inl j) = Sum.inl j' := fun j' => by
            rcases hEq : τ.symm (Sum.inl j') with a | b
            · refine ⟨a, ?_⟩
              rw [← hEq, τ.apply_symm_apply]
            · obtain ⟨c, hc⟩ := hR b
              have hContra := (congrArg τ hEq).symm.trans (τ.apply_symm_apply _)
              rw [hc] at hContra
              cases hContra
          have hPreR : ∀ j' : Fin (r - s),
              ∃ j : Fin (r - s), τ (Sum.inr j) = Sum.inr j' := fun j' => by
            rcases hEq : τ.symm (Sum.inr j') with a | b
            · obtain ⟨c, hc⟩ := hL a
              have hContra := (congrArg τ hEq).symm.trans (τ.apply_symm_apply _)
              rw [hc] at hContra
              cases hContra
            · refine ⟨b, ?_⟩
              rw [← hEq, τ.apply_symm_apply]
          ⟨{ toFun := fun j => Classical.choose (hL j)
             invFun := fun j' => Classical.choose (hPreL j')
             left_inv := fun j => by
               have h1 := Classical.choose_spec (hPreL (Classical.choose (hL j)))
               exact Sum.inl.inj (τ.injective (h1.trans (Classical.choose_spec (hL j)).symm))
             right_inv := fun j' => by
               apply Sum.inl.inj
               exact (Classical.choose_spec (hL (Classical.choose (hPreL j')))).symm.trans
                 (Classical.choose_spec (hPreL j')) },
           { toFun := fun j => Classical.choose (hR j)
             invFun := fun j' => Classical.choose (hPreR j')
             left_inv := fun j => by
               have h1 := Classical.choose_spec (hPreR (Classical.choose (hR j)))
               exact Sum.inr.inj (τ.injective (h1.trans (Classical.choose_spec (hR j)).symm))
             right_inv := fun j' => by
               apply Sum.inr.inj
               exact (Classical.choose_spec (hR (Classical.choose (hPreR j')))).symm.trans
                 (Classical.choose_spec (hPreR j')) }⟩
        left_inv := fun ⟨α, β⟩ => by
          ext : 1
          · refine Equiv.Perm.ext fun j => ?_
            simp only [Equiv.coe_fn_mk]
            have h1 := Classical.choose_spec (show ∃ j',
                (((Equiv.Perm.sumCongr α β).trans fRel).trans fRel.symm) (Sum.inl j) =
                  Sum.inl j' from ⟨α j, by simp⟩)
            have h2 : (((Equiv.Perm.sumCongr α β).trans fRel).trans fRel.symm) (Sum.inl j) =
                Sum.inl (α j) := by simp
            exact Sum.inl.inj (h1.symm.trans h2)
          · refine Equiv.Perm.ext fun j => ?_
            simp only [Equiv.coe_fn_mk]
            have h1 := Classical.choose_spec (show ∃ j',
                (((Equiv.Perm.sumCongr α β).trans fRel).trans fRel.symm) (Sum.inr j) =
                  Sum.inr j' from ⟨β j, by simp⟩)
            have h2 : (((Equiv.Perm.sumCongr α β).trans fRel).trans fRel.symm) (Sum.inr j) =
                Sum.inr (β j) := by simp
            exact Sum.inr.inj (h1.symm.trans h2)
        right_inv := fun ⟨σ, hσ⟩ => by
          apply Subtype.ext
          ext j
          rcases j with j | j
          · simp only [Equiv.trans_apply, Equiv.Perm.sumCongr_apply, Sum.map_inl, fRel,
              Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.coe_fn_mk]
            have hEx : ∃ j', (σ.trans (eI.trans eDef.symm).symm) (Sum.inl j) = Sum.inl j' := by
              have hIn : eDef (σ (Sum.inl j)) ∈ I := by
                rw [← hσ]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
              rcases hEq : eI.symm (eDef (σ (Sum.inl j))) with j' | j'
              · exact ⟨j', by simp [hEq]⟩
              · have hNot := splitSubsetEquiv_inr_notMem I hICard j'
                have hAp := congrArg eI hEq
                simp only [Equiv.apply_symm_apply] at hAp
                rw [← hAp] at hNot
                exact absurd hIn hNot
            have hSpec := Classical.choose_spec hEx
            have h2 := congrArg eI (by simpa using hSpec)
            simp only [Equiv.apply_symm_apply] at h2
            rw [← h2, Equiv.symm_apply_apply]
          · simp only [Equiv.trans_apply, Equiv.Perm.sumCongr_apply, Sum.map_inr, fRel,
              Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.coe_fn_mk]
            have hEx : ∃ j', (σ.trans (eI.trans eDef.symm).symm) (Sum.inr j) = Sum.inr j' := by
              by_contra hNo
              have hSub : ∃ j', (σ.trans (eI.trans eDef.symm).symm) (Sum.inr j) = Sum.inl j' := by
                rcases hT : (σ.trans (eI.trans eDef.symm).symm) (Sum.inr j) with a | b
                · exact ⟨a, rfl⟩
                · exact absurd ⟨b, hT⟩ hNo
              obtain ⟨j', hj'⟩ := hSub
              have hInI : eDef (σ (Sum.inr j)) ∈ I := by
                have hEq1 : eI (Sum.inl j') = eDef (σ (Sum.inr j)) := by
                  simpa using (congrArg eI hj').symm
                rw [← hEq1]; exact splitSubsetEquiv_inl_mem I hICard j'
              rw [← hσ] at hInI
              obtain ⟨j0, _, hj0⟩ := Finset.mem_image.mp hInI
              cases σ.injective (eDef.injective hj0)
            have hSpec := Classical.choose_spec hEx
            have h2 := congrArg eI (by simpa using hSpec)
            simp only [Equiv.apply_symm_apply] at h2
            rw [← h2, Equiv.symm_apply_apply] }
    have hFact :
        (∑ p : Equiv.Perm (Fin s) × Equiv.Perm (Fin (r - s)),
          Equiv.Perm.sign (fiberEquiv p).1 • ∏ j : Fin s ⊕ Fin (r - s),
            M ((fiberEquiv p).1 j) j) =
          (Equiv.Perm.sign fRel : ℤ) •
            ((∏ i ∈ I, MvPolynomial.X i) *
              MvPolynomial.C ((V.submatrix (subsetEmb I hICard) id).det *
                (W.submatrix (complEmb I hICard) id).det)) := by
      have hTerm : ∀ (α : Equiv.Perm (Fin s)) (β : Equiv.Perm (Fin (r - s))),
          Equiv.Perm.sign (fiberEquiv (α, β)).1 •
              ∏ j : Fin s ⊕ Fin (r - s), M ((fiberEquiv (α, β)).1 j) j =
            (Equiv.Perm.sign fRel : ℤ) •
              ((∏ i ∈ I, MvPolynomial.X i) *
                ((Equiv.Perm.sign α • ∏ j₁ : Fin s,
                    MvPolynomial.C (V (subsetEmb I hICard (α j₁)) j₁)) *
                  (Equiv.Perm.sign β • ∏ j₂ : Fin (r - s),
                    MvPolynomial.C (W (complEmb I hICard (β j₂)) j₂)))) := by
        intro α β
        have hSign : Equiv.Perm.sign (fiberEquiv (α, β)).1 =
            Equiv.Perm.sign fRel * (Equiv.Perm.sign α * Equiv.Perm.sign β) := by
          have hComp : (fiberEquiv (α, β)).1 = fRel * Equiv.Perm.sumCongr α β := by
            ext x; rfl
          rw [hComp, Equiv.Perm.sign_mul, Equiv.Perm.sign_sumCongr]
        have hProd : (∏ j : Fin s ⊕ Fin (r - s), M ((fiberEquiv (α, β)).1 j) j) =
            (∏ i ∈ I, MvPolynomial.X i) *
              ((∏ j₁ : Fin s, MvPolynomial.C (V (subsetEmb I hICard (α j₁)) j₁)) *
               (∏ j₂ : Fin (r - s), MvPolynomial.C (W (complEmb I hICard (β j₂)) j₂))) := by
          rw [Fintype.prod_sum_type]
          have hL : (∏ j₁ : Fin s, M ((fiberEquiv (α, β)).1 (Sum.inl j₁)) (Sum.inl j₁)) =
              (∏ i ∈ I, MvPolynomial.X i) *
                (∏ j₁ : Fin s, MvPolynomial.C (V (subsetEmb I hICard (α j₁)) j₁)) := by
            have hEnt : ∀ j₁ : Fin s, M ((fiberEquiv (α, β)).1 (Sum.inl j₁)) (Sum.inl j₁) =
                MvPolynomial.X (subsetEmb I hICard (α j₁)) *
                  MvPolynomial.C (V (subsetEmb I hICard (α j₁)) j₁) := fun j₁ => by
              simp [M, fiberEquiv, fRel, Xdiag, Matrix.diagonal_mul,
                Matrix.fromCols_apply_inl, eDef, eI]
            simp_rw [hEnt, Finset.prod_mul_distrib]
            congr 1
            rw [← Finset.prod_coe_sort I]
            refine Fintype.prod_equiv
              (α.trans (Finset.equivFinOfCardEq hICard).symm) _ _ fun j₁ => ?_
            simp [splitSubsetEquiv]
          have hR : (∏ j₂ : Fin (r - s), M ((fiberEquiv (α, β)).1 (Sum.inr j₂)) (Sum.inr j₂)) =
              ∏ j₂ : Fin (r - s), MvPolynomial.C (W (complEmb I hICard (β j₂)) j₂) := by
            refine Finset.prod_congr rfl fun j₂ _ => ?_
            simp [M, fiberEquiv, fRel, Matrix.fromCols_apply_inr, eDef, eI]
          rw [hL, hR, mul_assoc]
        rw [hSign, hProd]
        simp only [Units.smul_def, zsmul_eq_mul, Units.val_mul, Int.cast_mul]
        ring
      simp_rw [hTerm, ← Finset.smul_sum, ← Finset.mul_sum, Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul]
      congr 2
      have hDV : (∑ α : Equiv.Perm (Fin s), Equiv.Perm.sign α •
          ∏ j₁ : Fin s, (MvPolynomial.C (V (subsetEmb I hICard (α j₁)) j₁) :
            MvPolynomial (Fin r) K)) =
          MvPolynomial.C (V.submatrix (subsetEmb I hICard) id).det := by
        rw [Matrix.det_apply, map_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul, map_mul, map_intCast,
          map_prod]
        rfl
      have hDW : (∑ β : Equiv.Perm (Fin (r - s)), Equiv.Perm.sign β •
          ∏ j₂ : Fin (r - s), (MvPolynomial.C (W (complEmb I hICard (β j₂)) j₂) :
            MvPolynomial (Fin r) K)) =
          MvPolynomial.C (W.submatrix (complEmb I hICard) id).det := by
        rw [Matrix.det_apply, map_sum]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul, map_mul, map_intCast,
          map_prod]
        rfl
      rw [hDV, hDW, map_mul]
    have hZero : (V.submatrix (subsetEmb I hICard) id).det *
        (W.submatrix (complEmb I hICard) id).det = 0 := by
      by_contra hnz
      obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hnz
      exact h2 (hAllZero I hICard h1)
    have hSumEq : (∑ p ∈ Finset.univ.filter (fun σ => imageL σ = I),
        Equiv.Perm.sign p • ∏ j, M (p j) j) =
        ∑ p : Equiv.Perm (Fin s) × Equiv.Perm (Fin (r - s)),
          Equiv.Perm.sign (fiberEquiv p).1 • ∏ j, M ((fiberEquiv p).1 j) j := by
      refine (Finset.sum_bij (fun (p : Equiv.Perm (Fin s) × Equiv.Perm (Fin (r - s))) _ =>
          (fiberEquiv p).1) ?_ ?_ ?_ ?_).symm
      · intro p _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (fiberEquiv p).2
      · intro a _ b _ hEq
        exact fiberEquiv.injective (Subtype.ext hEq)
      · intro σ hσ
        rw [Finset.mem_filter] at hσ
        exact ⟨fiberEquiv.symm ⟨σ, hσ.2⟩, Finset.mem_univ _, by simp⟩
      · intro _ _; rfl
    rw [hSumEq]
    simpa [hZero] using hFact
  · rintro ⟨I, hI, hV, hW⟩ hZero
    have hEval : MvPolynomial.eval (indicatorVec (K := K) I) M.det = 0 := by rw [hZero, map_zero]
    rw [RingHom.map_det (MvPolynomial.eval (indicatorVec (K := K) I)) M] at hEval
    have hMat : (MvPolynomial.eval (indicatorVec (K := K) I)).mapMatrix M =
        ((Matrix.fromCols (Matrix.diagonal (indicatorVec (K := K) I) * V) W).submatrix eDef id) := by
      ext i j
      rcases j with j | j <;>
        simp [M, Xdiag, Matrix.diagonal_mul, Matrix.fromCols_apply_inl,
          Matrix.fromCols_apply_inr, eDef]
    rw [hMat] at hEval
    let ePerm : Equiv.Perm (Fin s ⊕ Fin (r - s)) := eDef.trans (splitSubsetEquiv I hI).symm
    have hPerm : ((Matrix.fromCols (Matrix.diagonal (indicatorVec (K := K) I) * V) W).submatrix
          eDef id) =
        ((Matrix.fromCols (Matrix.diagonal (indicatorVec (K := K) I) * V) W).submatrix
          (splitSubsetEquiv I hI) id).submatrix ePerm id := by
      ext i j; simp [ePerm]
    rw [hPerm, Matrix.det_permute, lemma19_indicator_block_det hs V W I hI] at hEval
    have hSignNe : ((Equiv.Perm.sign ePerm : ℤ) : K) ≠ 0 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign ePerm) with h | h <;> simp [h]
    have hNe : ((Equiv.Perm.sign ePerm : ℤ) : K) *
        ((V.submatrix (subsetEmb I hI) id).det * (W.submatrix (complEmb I hI) id).det) ≠ 0 :=
      mul_ne_zero hSignNe (mul_ne_zero hV hW)
    exact hNe (by simpa [Units.smul_def, zsmul_eq_mul] using hEval)

/-- `Corollary 20` (`0/1` constructive witness): over any field `K` with `s : Fin (2 * r) ↪ K`,
taking `RInv = cauchySquare s`, `R = RInv⁻¹`, and `D = diagonal (indicatorVec I)` for any
`(r - n)`-element subset `I` with `2 * (r - n) ≤ r` gives `ker B_I = ⊥`, `B_I.rank = r - n`,
`colSpace B_I = colSpace (U.submatrix id (subsetEmb I hI))`, and `C_I.rank = r - n` with
`colSpace C_Iᵀ = colSpace (V'.submatrix (subsetEmb I hI) id)ᵀ`. -/
theorem cor20_indicator_ranks {K : Type*} [Field K] {n r : Nat} (hnr : n ≤ r) (hn : 2 * (r - n) ≤ r)
    (s : Fin (2 * r) ↪ K) (I : Finset (Fin r)) (hI : I.card = r - n) :
    let RInv := cauchySquare s
    let R := RInv⁻¹
    let Z := R * Matrix.diagonal (indicatorVec (K := K) I) * RInv
    let B := topRightBlock hnr Z
    let C := botLeftBlock hnr Z
    LinearMap.ker B.mulVecLin = ⊥ ∧ B.rank = r - n ∧
    colSpace B = colSpace ((rowTopBlock hnr R).submatrix id (subsetEmb I hI)) ∧
    C.rank = r - n ∧
    colSpace Cᵀ = colSpace ((colLeftBlock hnr RInv).submatrix (subsetEmb I hI) id)ᵀ := by
  let RInv := cauchySquare s
  have hDetRInv : RInv.det ≠ 0 := cauchySquare_det_ne_zero s
  have hRRInv : RInv⁻¹ * RInv = 1 := Matrix.nonsing_inv_mul RInv (Ne.isUnit hDetRInv)
  have hRInvR : RInv * RInv⁻¹ = 1 := Matrix.mul_nonsing_inv RInv (Ne.isUnit hDetRInv)
  let R := RInv⁻¹
  let U := rowTopBlock hnr R
  let U' := rowBotBlock hnr R
  let V' := colLeftBlock hnr RInv
  let V := colRightBlock hnr RInv
  have hSubV : ∀ (k : Nat) (rows : Fin k ↪ Fin r) (cols : Fin k ↪ Fin (r - n)),
      (V.submatrix rows cols).det ≠ 0 := fun k rows cols => by
    let colsR : Fin k ↪ Fin r :=
      ⟨fun j => ⟨n + (cols j).val, by omega⟩, fun a b h => by
        apply cols.injective; apply Fin.ext
        have := (cols a).isLt; have := (cols b).isLt
        have hv := congrArg Fin.val h; dsimp at hv; omega⟩
    exact cauchySquare_submatrix_det_ne_zero s rows colsR
  have hSubV' : ∀ (k : Nat) (rows : Fin k ↪ Fin r) (cols : Fin k ↪ Fin n),
      (V'.submatrix rows cols).det ≠ 0 := fun k rows cols => by
    let colsR : Fin k ↪ Fin r :=
      ⟨fun j => ⟨(cols j).val, lt_of_lt_of_le (cols j).isLt hnr⟩, fun a b h => by
        apply cols.injective; apply Fin.ext
        simpa [Fin.ext_iff] using h⟩
    exact cauchySquare_submatrix_det_ne_zero s rows colsR
  let VI : Matrix (Fin (r - n)) (Fin (r - n)) K :=
    V.submatrix (subsetEmb I hI) id
  have hVI : VI.det ≠ 0 := hSubV (r - n) (subsetEmb I hI) (Function.Embedding.refl _)
  let UI : Matrix (Fin n) (Fin (r - n)) K := U.submatrix id (subsetEmb I hI)
  have hB_eq : topRightBlock hnr (R * Matrix.diagonal (indicatorVec (K := K) I) * RInv) = UI * VI := by
    rw [(conjMat_blocks hnr R RInv (Matrix.diagonal (indicatorVec (K := K) I))).2.1]
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    have hSplit : (∑ t : Fin r, (U * Matrix.diagonal (indicatorVec (K := K) I)) i t * V t j) =
        (∑ t ∈ I, U i t * V t j) + (∑ t ∈ Iᶜ, (0 : K)) := by
      rw [← Finset.sum_add_sum_compl I]
      congr 1
      · refine Finset.sum_congr rfl fun t ht => ?_
        simp [Matrix.mul_diagonal, indicatorVec, ht]
      · refine Finset.sum_congr rfl fun t ht => ?_
        have hnt : t ∉ I := Finset.mem_compl.mp ht
        simp [Matrix.mul_diagonal, indicatorVec, hnt]
    rw [hSplit, Finset.sum_const_zero, add_zero, ← Finset.sum_coe_sort I]
    refine (Fintype.sum_equiv (Finset.equivFinOfCardEq hI).symm _ _ fun a => ?_).symm
    simp only [UI, VI, Matrix.submatrix_apply, id_eq, subsetEmb, splitSubsetEquiv]
    rfl
  have hU'I : (U'.submatrix id (subsetEmb I hI)).det ≠ 0 :=
    rowBotBlock_minor_det_ne_zero hnr R RInv hRInvR hRRInv
      (fun rows => hSubV' n rows (Function.Embedding.refl _)) I hI
  let U'I : Matrix (Fin (r - n)) (Fin (r - n)) K := U'.submatrix id (subsetEmb I hI)
  let V'I : Matrix (Fin (r - n)) (Fin n) K := V'.submatrix (subsetEmb I hI) id
  have hC_eq : botLeftBlock hnr (R * Matrix.diagonal (indicatorVec (K := K) I) * RInv) = U'I * V'I := by
    rw [(conjMat_blocks hnr R RInv (Matrix.diagonal (indicatorVec (K := K) I))).2.2.1]
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    have hSplit : (∑ t : Fin r, (U' * Matrix.diagonal (indicatorVec (K := K) I)) i t * V' t j) =
        (∑ t ∈ I, U' i t * V' t j) + (∑ t ∈ Iᶜ, (0 : K)) := by
      rw [← Finset.sum_add_sum_compl I]
      congr 1
      · refine Finset.sum_congr rfl fun t ht => ?_
        simp [Matrix.mul_diagonal, indicatorVec, ht]
      · refine Finset.sum_congr rfl fun t ht => ?_
        have hnt : t ∉ I := Finset.mem_compl.mp ht
        simp [Matrix.mul_diagonal, indicatorVec, hnt]
    rw [hSplit, Finset.sum_const_zero, add_zero, ← Finset.sum_coe_sort I]
    refine (Fintype.sum_equiv (Finset.equivFinOfCardEq hI).symm _ _ fun a => ?_).symm
    simp only [U'I, V'I, Matrix.submatrix_apply, id_eq, subsetEmb, splitSubsetEquiv]
    rfl
  have hrnn : r - n ≤ n := by omega
  have hKerUI : LinearMap.ker UI.mulVecLin = ⊥ :=
    rowTopBlock_minor_ker_eq_bot hnr hrnn R RInv hRInvR hRRInv
      (fun rows => hSubV (r - n) rows (Function.Embedding.refl _)) I hI
  have hKerB : LinearMap.ker (UI * VI).mulVecLin = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have hx1 : UI.mulVec (VI.mulVec x) = 0 := by
      rwa [Matrix.mulVec_mulVec]
    have hx2 : VI.mulVec x = 0 := (LinearMap.ker_eq_bot'.mp hKerUI) _ hx1
    exact (Matrix.mulVec_injective_of_det_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero hVI)) (by simpa using hx2)
  have hRkB : (UI * VI).rank = r - n := by
    rw [Matrix.rank_mul_eq_left_of_det_ne_zero _ _ hVI]
    exact rowTopBlock_minor_rank_eq hnr hrnn R RInv hRInvR hRRInv
      (fun rows => hSubV (r - n) rows (Function.Embedding.refl _)) I hI
  have hColB : colSpace (UI * VI) = colSpace UI := by
    apply le_antisymm
    · rintro y ⟨x, rfl⟩
      refine ⟨VI.mulVec x, ?_⟩
      exact Matrix.mulVec_mulVec x UI VI
    · rintro y ⟨x, rfl⟩
      refine ⟨VI⁻¹.mulVec x, ?_⟩
      rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
        Matrix.mul_assoc, Matrix.mul_nonsing_inv VI (Ne.isUnit hVI), Matrix.mul_one]
  have hRkC : (U'I * V'I).rank = r - n := by
    rw [Matrix.rank_mul_eq_right_of_det_ne_zero U'I V'I hU'I]
    exact (colLeftBlock_minor_rank_eq hnr hrnn RInv (hSubV' (r - n)) I hI).2
  have hColC : colSpace (U'I * V'I)ᵀ = colSpace V'Iᵀ := by
    rw [Matrix.transpose_mul]
    have hDetT : U'Iᵀ.det ≠ 0 := by rw [Matrix.det_transpose]; exact hU'I
    apply le_antisymm
    · rintro y ⟨x, rfl⟩
      refine ⟨U'Iᵀ.mulVec x, ?_⟩
      exact Matrix.mulVec_mulVec x V'Iᵀ U'Iᵀ
    · rintro y ⟨x, rfl⟩
      refine ⟨(U'Iᵀ)⁻¹.mulVec x, ?_⟩
      rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
        Matrix.mul_assoc, Matrix.mul_nonsing_inv U'Iᵀ (Ne.isUnit hDetT), Matrix.mul_one]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hB_eq]; exact hKerB
  · rw [hB_eq]; exact hRkB
  · rw [hB_eq]; exact hColB
  · rw [hC_eq]; exact hRkC
  · rw [hC_eq]; exact hColC

/-- Horizontal concatenation `[P | Q]` of two `m × a` and `m × b` matrices. -/
def horizConcat {K : Type*} {m a b : Nat} (P : Matrix (Fin m) (Fin a) K)
    (Q : Matrix (Fin m) (Fin b) K) : Matrix (Fin m) (Fin (a + b)) K :=
  fun i j => if hj : j.val < a then P i ⟨j.val, hj⟩ else Q i ⟨j.val - a, by omega⟩

/-- Vertical concatenation of two `a × k` and `b × k` matrices. -/
def vertConcat {K : Type*} {a b k : Nat} (X : Matrix (Fin a) (Fin k) K)
    (Y : Matrix (Fin b) (Fin k) K) : Matrix (Fin (a + b)) (Fin k) K :=
  fun i j =>
    if hi : i.val < a then X ⟨i.val, hi⟩ j
    else Y ⟨i.val - a, have := i.isLt; by omega⟩ j

/-- Helper: `colSpace` of `horizConcat P Q` equals `colSpace P ⊔ colSpace Q`. -/
theorem colSpace_horizConcat_eq_sup {K : Type*} [Field K] {m a b : Nat}
    (P : Matrix (Fin m) (Fin a) K) (Q : Matrix (Fin m) (Fin b) K) :
    colSpace (horizConcat P Q) = colSpace P ⊔ colSpace Q := by
  apply le_antisymm
  · rintro y ⟨x, rfl⟩
    have hMul : (horizConcat P Q).mulVec x =
        P.mulVec (fun i => x ⟨i.val, by omega⟩) + Q.mulVec (fun j => x ⟨a + j.val, by omega⟩) := by
      ext r0
      simp only [Matrix.mulVec, dotProduct, horizConcat, Pi.add_apply]
      rw [sum_fin_add]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs with h
        · rfl
        · exact absurd i.isLt h
      · refine Finset.sum_congr rfl fun j _ => ?_
        have hGe : ¬ a + j.val < a := by omega
        split_ifs with h
        · exact absurd h hGe
        · rw [show (⟨a + j.val - a, by omega⟩ : Fin b) = j from
            Fin.ext (Nat.add_sub_cancel_left a j.val)]
    change (horizConcat P Q).mulVec x ∈ colSpace P ⊔ colSpace Q
    rw [hMul]
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨_, rfl⟩) (Submodule.mem_sup_right ⟨_, rfl⟩)
  · refine sup_le ?_ ?_
    · rintro y ⟨x, rfl⟩
      refine ⟨fun t => if ht : t.val < a then x ⟨t.val, ht⟩ else 0, ?_⟩
      ext r0
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, horizConcat]
      rw [sum_fin_add]
      refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero _)
      · refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs with h
        · rfl
        · exact absurd i.isLt h
      · refine Finset.sum_eq_zero fun j _ => ?_
        have hGe : ¬ a + j.val < a := by omega
        split_ifs with h
        · exact absurd h hGe
        · simp
    · rintro y ⟨x, rfl⟩
      refine ⟨fun t => if ht : t.val < a then 0 else x ⟨t.val - a, by omega⟩, ?_⟩
      ext r0
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, horizConcat]
      rw [sum_fin_add]
      refine (congrArg₂ (· + ·) ?_ ?_).trans (zero_add _)
      · refine Finset.sum_eq_zero fun i _ => ?_
        split_ifs with h
        · simp
        · exact absurd i.isLt h
      · refine Finset.sum_congr rfl fun j _ => ?_
        have hGe : ¬ a + j.val < a := by omega
        split_ifs with h
        · exact absurd h hGe
        · rw [show (⟨a + j.val - a, by omega⟩ : Fin b) = j from
            Fin.ext (Nat.add_sub_cancel_left a j.val)]

/-- Helper: `horizConcat P Q` times `vertConcat X Y` equals `P * X + Q * Y`. -/
theorem horizConcat_mul_vertConcat_gen {K : Type*} [CommRing K] {m a b k : Nat}
    (P : Matrix (Fin m) (Fin a) K) (Q : Matrix (Fin m) (Fin b) K)
    (X : Matrix (Fin a) (Fin k) K) (Y : Matrix (Fin b) (Fin k) K) :
    horizConcat P Q * vertConcat X Y = P * X + Q * Y := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.add_apply, horizConcat, vertConcat]
  rw [sum_fin_add]
  congr 1
  · refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs with h
    · rfl
    · exact absurd t.isLt h
  · refine Finset.sum_congr rfl fun t _ => ?_
    have hGe : ¬ a + t.val < a := by omega
    split_ifs with h
    · exact absurd h hGe
    · rw [show (⟨a + t.val - a, by omega⟩ : Fin b) = t from
        Fin.ext (Nat.add_sub_cancel_left a t.val)]

/-- Monotonicity of column space under `subsetEmb`: `S ⊆ T` embeds every column-submatrix
combination of `M_S` into `M_T`. -/
theorem colSpace_subsetEmb_mono {K : Type*} [Field K] {m r s t : Nat}
    (M : Matrix (Fin m) (Fin r) K) {S : Finset (Fin r)} (hS : S.card = s)
    {T : Finset (Fin r)} (hT : T.card = t) (hST : S ⊆ T) :
    colSpace (M.submatrix id (subsetEmb S hS)) ≤ colSpace (M.submatrix id (subsetEmb T hT)) := by
  rintro y ⟨x, rfl⟩
  have hEq : (M.submatrix id (subsetEmb S hS)).mulVecLin x =
      ∑ a : Fin s, x a • M.col (subsetEmb S hS a) := by
    ext i
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  rw [hEq]
  refine Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ ?_
  have hMemT : subsetEmb S hS a ∈ T := hST (splitSubsetEquiv_inl_mem S hS a)
  let a' : Fin t := (Finset.equivFinOfCardEq hT) ⟨subsetEmb S hS a, hMemT⟩
  refine ⟨Pi.single a' 1, ?_⟩
  ext i
  change ((M.submatrix id (subsetEmb T hT)).mulVec (Pi.single a' 1)) i =
    M.col (subsetEmb S hS a) i
  rw [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.col_apply,
    Matrix.submatrix_apply, id_eq]
  have hSubEq : subsetEmb T hT a' = subsetEmb S hS a := by
    simp [a', splitSubsetEquiv]
  rw [hSubEq]

/-- Column space union under `subsetEmb`: `colSpace M_{S₁} ⊔ colSpace M_{S₂} = colSpace M_{S₁ ∪ S₂}`. -/
theorem colSpace_subsetEmb_union {K : Type*} [Field K] {m r s₁ s₂ s₁₂ : Nat}
    (M : Matrix (Fin m) (Fin r) K) {S₁ S₂ : Finset (Fin r)}
    (h1 : S₁.card = s₁) (h2 : S₂.card = s₂) (h12 : (S₁ ∪ S₂).card = s₁₂) :
    colSpace (M.submatrix id (subsetEmb S₁ h1)) ⊔ colSpace (M.submatrix id (subsetEmb S₂ h2)) =
      colSpace (M.submatrix id (subsetEmb (S₁ ∪ S₂) h12)) := by
  apply le_antisymm
  · exact sup_le (colSpace_subsetEmb_mono M h1 h12 Finset.subset_union_left)
      (colSpace_subsetEmb_mono M h2 h12 Finset.subset_union_right)
  · rintro y ⟨x, rfl⟩
    have hEq : (M.submatrix id (subsetEmb (S₁ ∪ S₂) h12)).mulVecLin x =
        ∑ b : Fin s₁₂, x b • M.col (subsetEmb (S₁ ∪ S₂) h12 b) := by
      ext i
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [hEq]
    refine Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ ?_
    have hMem := splitSubsetEquiv_inl_mem (S₁ ∪ S₂) h12 b
    rcases Finset.mem_union.mp hMem with hb1 | hb2
    · let a₁ : Fin s₁ := (Finset.equivFinOfCardEq h1) ⟨subsetEmb (S₁ ∪ S₂) h12 b, hb1⟩
      refine Submodule.mem_sup_left ⟨Pi.single a₁ 1, ?_⟩
      ext i
      change ((M.submatrix id (subsetEmb S₁ h1)).mulVec (Pi.single a₁ 1)) i =
        M.col (subsetEmb (S₁ ∪ S₂) h12 b) i
      rw [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.col_apply,
        Matrix.submatrix_apply, id_eq]
      congr 1; simp [a₁, splitSubsetEquiv]
    · let a₂ : Fin s₂ := (Finset.equivFinOfCardEq h2) ⟨subsetEmb (S₁ ∪ S₂) h12 b, hb2⟩
      refine Submodule.mem_sup_right ⟨Pi.single a₂ 1, ?_⟩
      ext i
      change ((M.submatrix id (subsetEmb S₂ h2)).mulVec (Pi.single a₂ 1)) i =
        M.col (subsetEmb (S₁ ∪ S₂) h12 b) i
      rw [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.col_apply,
        Matrix.submatrix_apply, id_eq]
      congr 1; simp [a₂, splitSubsetEquiv]

/-- `Proposition 21` & `Theorem 22` & `Corollary 23` (`0/1` constructive witness): for disjoint
`(r - n)`-element subsets `I_k, I_l` and `2 * (r - n) ≤ n`, `colSpace B_k` and `colSpace B_l`
are disjoint, `colSpace C_kᵀ` and `colSpace C_lᵀ` are disjoint, `(commMat (A k) (A l)).rank =
2 * (r - n)`, and `colSpace (commMat (A k) (A l)) = colSpace B_k ⊔ colSpace B_l`. -/
theorem prop21_thm22_cor23_pair {K : Type*} [Field K] {n r : Nat} (hnr : n ≤ r)
    (h2 : 2 * (r - n) ≤ n) (s : Fin (2 * r) ↪ K)
    (Ik Il : Finset (Fin r)) (hIk : Ik.card = r - n) (hIl : Il.card = r - n)
    (hDisj : Disjoint Ik Il) :
    let RInv := cauchySquare s
    let R := RInv⁻¹
    let Zk := R * Matrix.diagonal (indicatorVec (K := K) Ik) * RInv
    let Zl := R * Matrix.diagonal (indicatorVec (K := K) Il) * RInv
    let Ak := topLeftBlock hnr Zk
    let Al := topLeftBlock hnr Zl
    let Bk := topRightBlock hnr Zk
    let Bl := topRightBlock hnr Zl
    let Ck := botLeftBlock hnr Zk
    let Cl := botLeftBlock hnr Zl
    Disjoint (colSpace Bk) (colSpace Bl) ∧
    (horizConcat Bk Bl).rank = 2 * (r - n) ∧
    Disjoint (colSpace Ckᵀ) (colSpace Clᵀ) ∧
    (horizConcat Ckᵀ Clᵀ).rank = 2 * (r - n) ∧
    (commMat Ak Al).rank = 2 * (r - n) ∧
    colSpace (commMat Ak Al) = colSpace Bk ⊔ colSpace Bl := by
  let RInv := cauchySquare s
  have hDetRInv : RInv.det ≠ 0 := cauchySquare_det_ne_zero s
  have hRRInv : RInv⁻¹ * RInv = 1 := Matrix.nonsing_inv_mul RInv (Ne.isUnit hDetRInv)
  have hRInvR : RInv * RInv⁻¹ = 1 := Matrix.mul_nonsing_inv RInv (Ne.isUnit hDetRInv)
  let R := RInv⁻¹
  let U := rowTopBlock hnr R
  let V' := colLeftBlock hnr RInv
  let V := colRightBlock hnr RInv
  let Zk := R * Matrix.diagonal (indicatorVec (K := K) Ik) * RInv
  let Zl := R * Matrix.diagonal (indicatorVec (K := K) Il) * RInv
  let Ak := topLeftBlock hnr Zk
  let Al := topLeftBlock hnr Zl
  let Bk := topRightBlock hnr Zk
  let Bl := topRightBlock hnr Zl
  let Ck := botLeftBlock hnr Zk
  let Cl := botLeftBlock hnr Zl
  have hn2r : 2 * (r - n) ≤ r := by omega
  have h20k := cor20_indicator_ranks hnr hn2r s Ik hIk
  have h20l := cor20_indicator_ranks hnr hn2r s Il hIl
  have hCardKL : (Ik ∪ Il).card = 2 * (r - n) := by
    rw [Finset.card_union_of_disjoint hDisj, hIk, hIl]; omega
  let S_kl := Ik ∪ Il
  have hSubV : ∀ (rows : Fin (r - n) ↪ Fin r), (V.submatrix rows id).det ≠ 0 := fun rows => by
    let colsR : Fin (r - n) ↪ Fin r :=
      ⟨fun j => ⟨n + j.val, by omega⟩, fun a b h => by
        apply Fin.ext; have := congrArg Fin.val h; dsimp at this; omega⟩
    exact cauchySquare_submatrix_det_ne_zero s rows colsR
  have hSubV' : ∀ (k : Nat) (rows : Fin k ↪ Fin r) (cols : Fin k ↪ Fin n),
      (V'.submatrix rows cols).det ≠ 0 := fun k rows cols => by
    let colsR : Fin k ↪ Fin r :=
      ⟨fun j => ⟨(cols j).val, lt_of_lt_of_le (cols j).isLt hnr⟩, fun a b h => by
        apply cols.injective; apply Fin.ext; simpa [Fin.ext_iff] using h⟩
    exact cauchySquare_submatrix_det_ne_zero s rows colsR
  let US_kl := U.submatrix id (subsetEmb S_kl hCardKL)
  have hRkUS : US_kl.rank = 2 * (r - n) :=
    rowTopBlock_minor_rank_eq hnr h2 R RInv hRInvR hRRInv hSubV S_kl hCardKL
  have hColUnionB : colSpace Bk ⊔ colSpace Bl = colSpace US_kl := by
    rw [h20k.2.2.1, h20l.2.2.1]
    exact colSpace_subsetEmb_union U hIk hIl hCardKL
  have hSupFinB : Module.finrank K ↥(colSpace Bk ⊔ colSpace Bl) = 2 * (r - n) := by
    rw [hColUnionB]; exact hRkUS
  have hDisjB : Disjoint (colSpace Bk) (colSpace Bl) := by
    rw [disjoint_iff]
    apply Submodule.finrank_eq_zero.mp
    have hMod := Submodule.finrank_sup_add_finrank_inf_eq (colSpace Bk) (colSpace Bl)
    change Module.finrank K ↥(colSpace Bk ⊔ colSpace Bl) +
        Module.finrank K ↥(colSpace Bk ⊓ colSpace Bl) = Bk.rank + Bl.rank at hMod
    rw [hSupFinB, h20k.2.1, h20l.2.1] at hMod
    omega
  have hCatB : (horizConcat Bk Bl).rank = 2 * (r - n) := by
    change Module.finrank K ↥(colSpace (horizConcat Bk Bl)) = 2 * (r - n)
    rw [colSpace_horizConcat_eq_sup, hSupFinB]
  have hVS := colLeftBlock_minor_rank_eq hnr h2 RInv (hSubV' (2 * (r - n))) S_kl hCardKL
  have hColUnionC : colSpace Ckᵀ ⊔ colSpace Clᵀ =
      colSpace ((V'.submatrix (subsetEmb S_kl hCardKL) id)ᵀ) := by
    have hTr : ∀ {k : Nat} (S : Finset (Fin r)) (hS : S.card = k),
        (V'.submatrix (subsetEmb S hS) id)ᵀ = V'ᵀ.submatrix id (subsetEmb S hS) := fun _ _ => rfl
    rw [h20k.2.2.2.2, h20l.2.2.2.2, hTr Ik hIk, hTr Il hIl, hTr S_kl hCardKL]
    exact colSpace_subsetEmb_union V'ᵀ hIk hIl hCardKL
  have hSupFinC : Module.finrank K ↥(colSpace Ckᵀ ⊔ colSpace Clᵀ) = 2 * (r - n) := by
    rw [hColUnionC]
    change (V'.submatrix (subsetEmb S_kl hCardKL) id)ᵀ.rank = 2 * (r - n)
    rw [Matrix.rank_transpose]
    exact hVS.2
  have hDisjC : Disjoint (colSpace Ckᵀ) (colSpace Clᵀ) := by
    rw [disjoint_iff]
    apply Submodule.finrank_eq_zero.mp
    have hMod := Submodule.finrank_sup_add_finrank_inf_eq (colSpace Ckᵀ) (colSpace Clᵀ)
    change Module.finrank K ↥(colSpace Ckᵀ ⊔ colSpace Clᵀ) +
        Module.finrank K ↥(colSpace Ckᵀ ⊓ colSpace Clᵀ) = Ckᵀ.rank + Clᵀ.rank at hMod
    rw [hSupFinC, Matrix.rank_transpose, Matrix.rank_transpose, h20k.2.2.2.1, h20l.2.2.2.1] at hMod
    omega
  have hCatC : (horizConcat Ckᵀ Clᵀ).rank = 2 * (r - n) := by
    change Module.finrank K ↥(colSpace (horizConcat Ckᵀ Clᵀ)) = 2 * (r - n)
    rw [colSpace_horizConcat_eq_sup, hSupFinC]
  have hCommBlocks : commMat Ak Al = Bl * Ck - Bk * Cl := by
    have hZ2 : IsCommutingExt hnr (fun i : Fin 2 => match i with | 0 => Ak | 1 => Al)
        (fun i : Fin 2 => match i with | 0 => Zk | 1 => Zl) := by
      let d2 : Fin 2 → Fin r → K
        | ⟨0, _⟩ => indicatorVec Ik
        | ⟨1, _⟩ => indicatorVec Il
      have hFunA : (fun i : Fin 2 => match i with | 0 => Ak | 1 => Al) =
          (fun i : Fin 2 => topLeftBlock hnr (R * Matrix.diagonal (d2 i) * RInv)) := by
        funext i; fin_cases i <;> rfl
      have hFunZ : (fun i : Fin 2 => match i with | 0 => Zk | 1 => Zl) =
          (fun i : Fin 2 => R * Matrix.diagonal (d2 i) * RInv) := by
        funext i; fin_cases i <;> rfl
      rw [hFunA, hFunZ]
      exact conjDiag_isCommutingExt hnr R RInv hRRInv hRInvR d2
    exact lemma3_commutator_eq_blocks hnr hZ2 0 1
  let P : Matrix (Fin n) (Fin (r - n + (r - n))) K := horizConcat Bl (-Bk)
  let Q : Matrix (Fin (r - n + (r - n))) (Fin n) K := vertConcat Ck Cl
  have hFactComm : commMat Ak Al = P * Q := by
    rw [hCommBlocks, horizConcat_mul_vertConcat_gen, Matrix.neg_mul, ← sub_eq_add_neg]
  have hPRk : P.rank = 2 * (r - n) := by
    change Module.finrank K ↥(colSpace (horizConcat Bl (-Bk))) = 2 * (r - n)
    rw [colSpace_horizConcat_eq_sup, colSpace_neg, sup_comm, hSupFinB]
  have hQT : Qᵀ = horizConcat Ckᵀ Clᵀ := by
    ext i j
    simp only [Q, Matrix.transpose_apply, horizConcat, vertConcat]
  have hQRk : Q.rank = 2 * (r - n) := by
    rw [← Matrix.rank_transpose, hQT]
    exact hCatC
  have hQTop : LinearMap.range Q.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    change Q.rank = Module.finrank K (Fin (r - n + (r - n)) → K)
    rw [hQRk, Module.finrank_pi, Fintype.card_fin]; omega
  have hQCols : ∀ j : Fin (r - n + (r - n)), ∃ col_j : Fin n → K, Q.mulVec col_j = Pi.single j 1 := by
    intro j
    have : (Pi.single j 1 : Fin (r - n + (r - n)) → K) ∈ LinearMap.range Q.mulVecLin := by
      rw [hQTop]; trivial
    exact this
  choose qCol hqCol using hQCols
  let QRight : Matrix (Fin n) (Fin (r - n + (r - n))) K := fun i j => qCol j i
  have hQQRight : Q * QRight = 1 := by
    ext i j
    have h1 := congrFun (hqCol j) i
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply] at h1
    dsimp only [QRight]
    rw [h1]
  have hCommRk : (commMat Ak Al).rank = 2 * (r - n) := by
    apply le_antisymm
    · rw [hFactComm]
      exact (Matrix.rank_mul_le_left P Q).trans (by rw [hPRk])
    · have h1 : P = (P * Q) * QRight := by
        rw [Matrix.mul_assoc, hQQRight, Matrix.mul_one]
      calc
        2 * (r - n) = P.rank := hPRk.symm
        _ = ((P * Q) * QRight).rank := by rw [← h1]
        _ ≤ (P * Q).rank := Matrix.rank_mul_le_left _ _
        _ = (commMat Ak Al).rank := by rw [← hFactComm]
  have hColComm : colSpace (commMat Ak Al) = colSpace Bk ⊔ colSpace Bl := by
    have hSub : colSpace (commMat Ak Al) ≤ colSpace P := by
      rw [hFactComm]
      rintro y ⟨x, rfl⟩
      exact ⟨Q.mulVec x, Matrix.mulVec_mulVec x P Q⟩
    have hPEq : colSpace P = colSpace Bk ⊔ colSpace Bl := by
      dsimp only [P]
      rw [colSpace_horizConcat_eq_sup, colSpace_neg, sup_comm]
    rw [hPEq] at hSub
    apply Submodule.eq_of_le_of_finrank_eq hSub
    change (commMat Ak Al).rank = Module.finrank K ↥(colSpace Bk ⊔ colSpace Bl)
    rw [hCommRk, hSupFinB]
  exact ⟨hDisjB, hCatB, hDisjC, hCatC, hCommRk, hColComm⟩

/-- `Proposition 24` & `Theorem 25` (`0/1` constructive witness): for three pairwise disjoint
`(r - n)`-element subsets `I_0, I_1, I_2` with `3 * (r - n) ≤ n`, `Theorem 10` uniqueness and
`TripleHypothesis hnr A 0 1 2` hold constructively over ANY field `K` with `s : Fin (2 * r) ↪ K`. -/
theorem prop24_thm25_triple_witness {K : Type*} [Field K] {n r : Nat} (hnr : n ≤ r)
    (h3 : 3 * (r - n) ≤ n) (s : Fin (2 * r) ↪ K)
    (I₀ I₁ I₂ : Finset (Fin r))
    (hI₀ : I₀.card = r - n) (hI₁ : I₁.card = r - n) (hI₂ : I₂.card = r - n)
    (h01 : Disjoint I₀ I₁) (h02 : Disjoint I₀ I₂) (h12 : Disjoint I₁ I₂) :
    let RInv := cauchySquare s
    let R := RInv⁻¹
    let d : Fin 3 → Fin r → K
      | ⟨0, _⟩ => indicatorVec I₀
      | ⟨1, _⟩ => indicatorVec I₁
      | ⟨2, _⟩ => indicatorVec I₂
    let Z : Fin 3 → Matrix (Fin r) (Fin r) K := fun k => R * Matrix.diagonal (d k) * RInv
    let A : Fin 3 → Matrix (Fin n) (Fin n) K := fun k => topLeftBlock hnr (Z k)
    IsCommutingExt hnr A Z ∧
    TripleHypothesis hnr A 0 1 2 ∧
    (∀ l : Fin 3, l ≠ 0 → ∃ m : Fin 3, m ≠ 0 ∧ m ≠ l ∧ TripleHypothesis hnr A 0 l m) ∧
    EssentiallyUnique hnr A := by
  let RInv := cauchySquare s
  have hDetRInv : RInv.det ≠ 0 := cauchySquare_det_ne_zero s
  have hRRInv : RInv⁻¹ * RInv = 1 := Matrix.nonsing_inv_mul RInv (Ne.isUnit hDetRInv)
  have hRInvR : RInv * RInv⁻¹ = 1 := Matrix.mul_nonsing_inv RInv (Ne.isUnit hDetRInv)
  let R := RInv⁻¹
  let d : Fin 3 → Fin r → K
    | ⟨0, _⟩ => indicatorVec I₀
    | ⟨1, _⟩ => indicatorVec I₁
    | ⟨2, _⟩ => indicatorVec I₂
  let Z : Fin 3 → Matrix (Fin r) (Fin r) K := fun k => R * Matrix.diagonal (d k) * RInv
  let A : Fin 3 → Matrix (Fin n) (Fin n) K := fun k => topLeftBlock hnr (Z k)
  have hExt : IsCommutingExt hnr A Z := conjDiag_isCommutingExt hnr R RInv hRRInv hRInvR d
  have h2 : 2 * (r - n) ≤ n := by omega
  have hP01 := prop21_thm22_cor23_pair hnr h2 s I₀ I₁ hI₀ hI₁ h01
  have hP02 := prop21_thm22_cor23_pair hnr h2 s I₀ I₂ hI₀ hI₂ h02
  have hP12 := prop21_thm22_cor23_pair hnr h2 s I₁ I₂ hI₁ hI₂ h12
  have hSubV : ∀ (rows : Fin (r - n) ↪ Fin r),
      ((colRightBlock hnr RInv).submatrix rows id).det ≠ 0 := fun rows => by
    let colsR : Fin (r - n) ↪ Fin r :=
      ⟨fun j => ⟨n + j.val, by omega⟩, fun a b h => by
        apply Fin.ext; have := congrArg Fin.val h; dsimp at this; omega⟩
    exact cauchySquare_submatrix_det_ne_zero s rows colsR
  let U := rowTopBlock hnr R
  have hn3r : 3 * (r - n) ≤ r := by omega
  have hn2r : 2 * (r - n) ≤ r := by omega
  have h20_0 := cor20_indicator_ranks hnr hn2r s I₀ hI₀
  have h20_1 := cor20_indicator_ranks hnr hn2r s I₁ hI₁
  have h20_2 := cor20_indicator_ranks hnr hn2r s I₂ hI₂
  have h012Disj : Disjoint (I₀ ∪ I₁) I₂ := Finset.disjoint_union_left.mpr ⟨h02, h12⟩
  let S₀₁₂ := I₀ ∪ I₁ ∪ I₂
  have hCard01 : (I₀ ∪ I₁).card = 2 * (r - n) := by
    rw [Finset.card_union_of_disjoint h01, hI₀, hI₁]; omega
  have hCard012 : S₀₁₂.card = 3 * (r - n) := by
    rw [Finset.card_union_of_disjoint h012Disj, hCard01, hI₂]; omega
  have hRkU012 : (U.submatrix id (subsetEmb S₀₁₂ hCard012)).rank = 3 * (r - n) :=
    rowTopBlock_minor_rank_eq hnr h3 R RInv hRInvR hRRInv hSubV S₀₁₂ hCard012
  let B₀ := topRightBlock hnr (Z 0)
  let B₁ := topRightBlock hnr (Z 1)
  let B₂ := topRightBlock hnr (Z 2)
  have hSpanB : colSpace B₀ ⊔ colSpace B₁ ⊔ colSpace B₂ =
      colSpace (U.submatrix id (subsetEmb S₀₁₂ hCard012)) := by
    rw [h20_0.2.2.1, h20_1.2.2.1, h20_2.2.2.1,
      colSpace_subsetEmb_union U hI₀ hI₁ hCard01,
      colSpace_subsetEmb_union U hCard01 hI₂ hCard012]
  have hFin3 : Module.finrank K ↥(colSpace B₀ ⊔ colSpace B₁ ⊔ colSpace B₂) = 3 * (r - n) := by
    rw [hSpanB]; exact hRkU012
  have hTri : TripleHypothesis hnr A 0 1 2 := by
    have hc01 : colSpace (commMat (A 0) (A 1)) = colSpace B₀ ⊔ colSpace B₁ := hP01.2.2.2.2.2
    have hc02 : colSpace (commMat (A 0) (A 2)) = colSpace B₀ ⊔ colSpace B₂ := hP02.2.2.2.2.2
    have hc12 : colSpace (commMat (A 1) (A 2)) = colSpace B₁ ⊔ colSpace B₂ := hP12.2.2.2.2.2
    have hc10 : colSpace (commMat (A 1) (A 0)) = colSpace B₀ ⊔ colSpace B₁ := by
      rw [colSpace_commMat_swap, hc01]
    have hc20 : colSpace (commMat (A 2) (A 0)) = colSpace B₀ ⊔ colSpace B₂ := by
      rw [colSpace_commMat_swap, hc02]
    have hc21 : colSpace (commMat (A 2) (A 1)) = colSpace B₁ ⊔ colSpace B₂ := by
      rw [colSpace_commMat_swap, hc12]
    refine ⟨hP01.2.2.2.2.1, hP02.2.2.2.2.1, hP12.2.2.2.2.1, ?_, ?_, ?_⟩
    · rw [hc01, hc02, show (colSpace B₀ ⊔ colSpace B₁) ⊔ (colSpace B₀ ⊔ colSpace B₂) =
          colSpace B₀ ⊔ colSpace B₁ ⊔ colSpace B₂ by ac_rfl, hFin3]
    · rw [hc10, hc12, show (colSpace B₀ ⊔ colSpace B₁) ⊔ (colSpace B₁ ⊔ colSpace B₂) =
          colSpace B₀ ⊔ colSpace B₁ ⊔ colSpace B₂ by ac_rfl, hFin3]
    · rw [hc20, hc21, show (colSpace B₀ ⊔ colSpace B₂) ⊔ (colSpace B₁ ⊔ colSpace B₂) =
          colSpace B₀ ⊔ colSpace B₁ ⊔ colSpace B₂ by ac_rfl, hFin3]
  have hAllT : ∀ l : Fin 3, l ≠ 0 → ∃ m : Fin 3, m ≠ 0 ∧ m ≠ l ∧ TripleHypothesis hnr A 0 l m := by
    intro l hl
    fin_cases l
    · exact absurd rfl hl
    · exact ⟨2, by decide, by decide, hTri⟩
    · refine ⟨1, by decide, by decide, ?_⟩
      rcases hTri with ⟨h01r, h02r, h12r, s0, s1, s2⟩
      have h21r : (commMat (A 2) (A 1)).rank = 2 * (r - n) := by
        change Module.finrank K ↥(colSpace (commMat (A 2) (A 1))) = 2 * (r - n)
        rw [colSpace_commMat_swap]; exact h12r
      refine ⟨h02r, h01r, h21r, ?_, s2, s1⟩
      rw [sup_comm]; exact s0
  exact ⟨hExt, hTri, hAllT, (theorem10_uniqueness hnr (by omega : 3 ≤ 3) hAllT).2⟩

/-- Canonical pairwise-disjoint `(r - n)`-subset triple `(I₀, I₁, I₂)` inside `Fin r` when
`3 * (r - n) ≤ r`. -/
def canonicalTripleSubsets (n r : Nat) (_h3 : 3 * (r - n) ≤ r) :
    Finset (Fin r) × Finset (Fin r) × Finset (Fin r) :=
  let d := r - n
  (Finset.univ.filter (fun i : Fin r => i.val < d),
   Finset.univ.filter (fun i : Fin r => d ≤ i.val ∧ i.val < 2 * d),
   Finset.univ.filter (fun i : Fin r => 2 * d ≤ i.val ∧ i.val < 3 * d))

/-- Cardinality and disjointness properties of `canonicalTripleSubsets`. -/
theorem canonicalTripleSubsets_spec (n r : Nat) (h3 : 3 * (r - n) ≤ r) :
    let (I₀, I₁, I₂) := canonicalTripleSubsets n r h3
    I₀.card = r - n ∧ I₁.card = r - n ∧ I₂.card = r - n ∧
    Disjoint I₀ I₁ ∧ Disjoint I₀ I₂ ∧ Disjoint I₁ I₂ := by
  let d := r - n
  let I₀ := (Finset.univ : Finset (Fin r)).filter (fun i : Fin r => i.val < d)
  let I₁ := (Finset.univ : Finset (Fin r)).filter (fun i : Fin r => d ≤ i.val ∧ i.val < 2 * d)
  let I₂ := (Finset.univ : Finset (Fin r)).filter (fun i : Fin r => 2 * d ≤ i.val ∧ i.val < 3 * d)
  have hI₀ : I₀.card = d := by
    have hBij : I₀ = Finset.univ.image (fun j : Fin d => ⟨j.val, by omega⟩) := by
      ext i
      simp only [I₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hi; exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
      · rintro ⟨j, rfl⟩; exact j.isLt
    rw [hBij, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa using h)),
      Finset.card_fin]
  have hI₁ : I₁.card = d := by
    have hBij : I₁ = Finset.univ.image (fun j : Fin d => ⟨d + j.val, by omega⟩) := by
      ext i
      simp only [I₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hi; exact ⟨⟨i.val - d, by omega⟩, Fin.ext (by dsimp; omega)⟩
      · rintro ⟨j, rfl⟩; dsimp; omega
    rw [hBij, Finset.card_image_of_injective _ (fun a b h => by
      apply Fin.ext; have := congrArg Fin.val h; dsimp at this; omega), Finset.card_fin]
  have hI₂ : I₂.card = d := by
    have hBij : I₂ = Finset.univ.image (fun j : Fin d => ⟨2 * d + j.val, by omega⟩) := by
      ext i
      simp only [I₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hi; exact ⟨⟨i.val - 2 * d, by omega⟩, Fin.ext (by dsimp; omega)⟩
      · rintro ⟨j, rfl⟩; dsimp; omega
    rw [hBij, Finset.card_image_of_injective _ (fun a b h => by
      apply Fin.ext; have := congrArg Fin.val h; dsimp at this; omega), Finset.card_fin]
  refine ⟨hI₀, hI₁, hI₂, ?_, ?_, ?_⟩ <;>
    rw [Finset.disjoint_left] <;> intro i h1 h2 <;>
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2 <;> omega

end ConstructiveZeroOneWitnesses

/-! ## Section 4: Polynomial Genericity (`Theorem 14` & `Remark 17`) via Schwartz-Zippel -/

section ZariskiGenericity

/-- Variable index for entry `(i, j)` of the conjugation matrix `R` in `Fin (r * r + p * r)`. -/
def varR (p r : Nat) (i j : Fin r) : Fin (r * r + p * r) :=
  ⟨i.val * r + j.val, by
    have h1 : i.val * r + j.val < (i.val + 1) * r := by rw [Nat.add_mul, Nat.one_mul]; omega
    have h2 : (i.val + 1) * r ≤ r * r := Nat.mul_le_mul_right r i.isLt
    omega⟩

/-- Variable index for diagonal entry `i` of `D_k` in `Fin (r * r + p * r)`. -/
def varD (p r : Nat) (k : Fin p) (i : Fin r) : Fin (r * r + p * r) :=
  ⟨r * r + k.val * r + i.val, by
    have h1 : k.val * r + i.val < (k.val + 1) * r := by rw [Nat.add_mul, Nat.one_mul]; omega
    have h2 : (k.val + 1) * r ≤ p * r := Nat.mul_le_mul_right r k.isLt
    omega⟩

/-- Generic `r × r` variable matrix `R_poly` over `MvPolynomial (Fin (r * r + p * r)) K`. -/
noncomputable def R_poly (K : Type*) [CommRing K] (p r : Nat) :
    Matrix (Fin r) (Fin r) (MvPolynomial (Fin (r * r + p * r)) K) :=
  fun i j => MvPolynomial.X (varR p r i j)

/-- Generic `r × r` diagonal matrix `D_poly k` over `MvPolynomial (Fin (r * r + p * r)) K`. -/
noncomputable def D_poly (K : Type*) [CommRing K] (p r : Nat) (k : Fin p) :
    Matrix (Fin r) (Fin r) (MvPolynomial (Fin (r * r + p * r)) K) :=
  Matrix.diagonal (fun i => MvPolynomial.X (varD p r k i))

/-- Denominator-cleared commuting matrix `Ztilde_poly k = R_poly * D_poly k * adjugate R_poly`. -/
noncomputable def Ztilde_poly (K : Type*) [CommRing K] (p r : Nat) (k : Fin p) :
    Matrix (Fin r) (Fin r) (MvPolynomial (Fin (r * r + p * r)) K) :=
  R_poly K p r * D_poly K p r k * Matrix.adjugate (R_poly K p r)

/-- Top-left `n × n` block `Atilde_poly k` of `Ztilde_poly k`. -/
noncomputable def Atilde_poly (K : Type*) [CommRing K] (p n r : Nat) (hnr : n ≤ r) (k : Fin p) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin (r * r + p * r)) K) :=
  fun i j => Ztilde_poly K p r k ⟨i.val, Nat.lt_of_lt_of_le i.isLt hnr⟩
    ⟨j.val, Nat.lt_of_lt_of_le j.isLt hnr⟩

/-- Denominator-cleared commutator `[Atilde_poly i, Atilde_poly j]`. -/
noncomputable def commTilde_poly (K : Type*) [CommRing K] (p n r : Nat) (hnr : n ≤ r)
    (i j : Fin p) : Matrix (Fin n) (Fin n) (MvPolynomial (Fin (r * r + p * r)) K) :=
  Atilde_poly K p n r hnr i * Atilde_poly K p n r hnr j -
    Atilde_poly K p n r hnr j * Atilde_poly K p n r hnr i

/-- Build a valuation `Fin (r * r + p * r) → K` from concrete `(R, d)`. -/
def packRD {K : Type*} [Zero K] (p r : Nat) (R : Matrix (Fin r) (Fin r) K)
    (d : Fin p → Fin r → K) : Fin (r * r + p * r) → K :=
  fun t =>
    if h1 : t.val < r * r then
      if hr : 0 < r then
        R ⟨t.val / r, (Nat.div_lt_iff_lt_mul hr).mpr h1⟩ ⟨t.val % r, Nat.mod_lt _ hr⟩
      else 0
    else
      if hr : 0 < r then
        let u := t.val - r * r
        have hk : u / r < p := by
          rw [Nat.div_lt_iff_lt_mul hr]
          have := t.isLt
          omega
        d ⟨u / r, hk⟩ ⟨u % r, Nat.mod_lt _ hr⟩
      else 0

/-- Evaluating `packRD` at `varR p r i j` recovers `R i j`. -/
theorem packRD_varR {K : Type*} [Zero K] {p r : Nat} (R : Matrix (Fin r) (Fin r) K)
    (d : Fin p → Fin r → K) (i j : Fin r) :
    packRD p r R d (varR p r i j) = R i j := by
  have hr : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hLt : (varR p r i j).val < r * r := by
    dsimp only [varR]
    have h1 : i.val * r + j.val < (i.val + 1) * r := by rw [Nat.add_mul, Nat.one_mul]; omega
    exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right r i.isLt)
  dsimp only [packRD]
  split_ifs
  · dsimp only [varR]
    have hDiv : (i.val * r + j.val) / r = i.val := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hr, Nat.div_eq_of_lt j.isLt, zero_add]
    have hMod : (i.val * r + j.val) % r = j.val := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
    exact congrArg₂ R (Fin.ext hDiv) (Fin.ext hMod)

/-- Evaluating `packRD` at `varD p r k i` recovers `d k i`. -/
theorem packRD_varD {K : Type*} [Zero K] {p r : Nat} (R : Matrix (Fin r) (Fin r) K)
    (d : Fin p → Fin r → K) (k : Fin p) (i : Fin r) :
    packRD p r R d (varD p r k i) = d k i := by
  have hr : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hGe : ¬ (varD p r k i).val < r * r := by
    dsimp only [varD]; omega
  dsimp only [packRD]
  split_ifs
  dsimp only [varD]
  have hSub : r * r + k.val * r + i.val - r * r = k.val * r + i.val := by omega
  have hDiv : (r * r + k.val * r + i.val - r * r) / r = k.val := by
    rw [hSub, Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hr,
      Nat.div_eq_of_lt i.isLt, zero_add]
  have hMod : (r * r + k.val * r + i.val - r * r) % r = i.val := by
    rw [hSub, Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
  exact congrArg₂ (fun a b => d a b) (Fin.ext hDiv) (Fin.ext hMod)

/-- Evaluating `Atilde_poly` at `packRD p r R d` scales `topLeftBlock (R * diagonal (d k) * R⁻¹)`
by `R.det` when `R.det ≠ 0`. -/
theorem eval_commTilde_poly {K : Type*} [Field K] {p n r : Nat} (hnr : n ≤ r)
    (R : Matrix (Fin r) (Fin r) K) (hDet : R.det ≠ 0) (d : Fin p → Fin r → K) (i j : Fin p) :
    let Z : Fin p → Matrix (Fin r) (Fin r) K := fun k => R * Matrix.diagonal (d k) * R⁻¹
    let A : Fin p → Matrix (Fin n) (Fin n) K := fun k => topLeftBlock hnr (Z k)
    ((commTilde_poly K p n r hnr i j).map (MvPolynomial.eval (packRD p r R d))) =
      R.det ^ 2 • commMat (A i) (A j) := by
  let f := MvPolynomial.eval (packRD p r R d)
  have hR : f.mapMatrix (R_poly K p r) = R := by
    ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, R_poly, f, MvPolynomial.eval_X]
    exact packRD_varR R d a b
  have hD : ∀ k : Fin p, f.mapMatrix (D_poly K p r k) = Matrix.diagonal (d k) := fun k => by
    ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, D_poly, Matrix.diagonal_apply]
    split_ifs
    · simp only [f, MvPolynomial.eval_X]; exact packRD_varD R d k a
    · simp
  have hAdj : f.mapMatrix (Matrix.adjugate (R_poly K p r)) = Matrix.adjugate R := by
    ext a b
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.adjugate_apply, Matrix.adjugate_apply,
      f.map_det]
    congr 1
    ext x y
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.updateRow_apply, Matrix.updateRow_apply]
    split_ifs with hxb
    · rw [Pi.single_apply, Pi.single_apply]; split_ifs <;> simp
    · simp only [R_poly, f, MvPolynomial.eval_X]; exact packRD_varR R d x y
  have hAdjEq : Matrix.adjugate R = R.det • R⁻¹ := by
    have h1 := Matrix.mul_adjugate R
    have h2 := congrArg (R⁻¹ * ·) h1
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul R (Ne.isUnit hDet), Matrix.one_mul,
      Matrix.mul_smul, Matrix.mul_one] at h2
    exact h2
  have hZ : ∀ k : Fin p, f.mapMatrix (Ztilde_poly K p r k) =
      R.det • (R * Matrix.diagonal (d k) * R⁻¹) := fun k => by
    have hM1 : f.mapMatrix (R_poly K p r * D_poly K p r k * Matrix.adjugate (R_poly K p r)) =
        f.mapMatrix (R_poly K p r) * f.mapMatrix (D_poly K p r k) *
          f.mapMatrix (Matrix.adjugate (R_poly K p r)) := by
      simp [map_mul]
    change f.mapMatrix (R_poly K p r * D_poly K p r k * Matrix.adjugate (R_poly K p r)) = _
    rw [hM1, hR, hD k, hAdj, hAdjEq, Matrix.mul_smul, Matrix.mul_assoc]
  have hA : ∀ k : Fin p, f.mapMatrix (Atilde_poly K p n r hnr k) =
      R.det • topLeftBlock hnr (R * Matrix.diagonal (d k) * R⁻¹) := fun k => by
    ext a b
    have hEntry := congrFun (congrFun (hZ k) ⟨a.val, Nat.lt_of_lt_of_le a.isLt hnr⟩)
      ⟨b.val, Nat.lt_of_lt_of_le b.isLt hnr⟩
    exact hEntry
  ext a b
  have hSub : ∀ (X Y : Matrix (Fin n) (Fin n) (MvPolynomial (Fin (r * r + p * r)) K)),
      (X - Y).map f = X.map f - Y.map f := fun X Y => by ext p q; exact map_sub f _ _
  have hMul : ∀ (X Y : Matrix (Fin n) (Fin n) (MvPolynomial (Fin (r * r + p * r)) K)),
      (X * Y).map f = X.map f * Y.map f := fun X Y => by
    ext p q; simp [Matrix.mul_apply, map_sum, map_mul]
  dsimp only [commTilde_poly]
  rw [hSub, hMul, hMul]
  change (f.mapMatrix (Atilde_poly K p n r hnr i) * f.mapMatrix (Atilde_poly K p n r hnr j) -
      f.mapMatrix (Atilde_poly K p n r hnr j) * f.mapMatrix (Atilde_poly K p n r hnr i)) a b = _
  rw [hA i, hA j]
  have hComm : (R.det • topLeftBlock hnr (R * Matrix.diagonal (d i) * R⁻¹)) *
      (R.det • topLeftBlock hnr (R * Matrix.diagonal (d j) * R⁻¹)) -
      (R.det • topLeftBlock hnr (R * Matrix.diagonal (d j) * R⁻¹)) *
      (R.det • topLeftBlock hnr (R * Matrix.diagonal (d i) * R⁻¹)) =
      R.det ^ 2 • commMat (topLeftBlock hnr (R * Matrix.diagonal (d i) * R⁻¹))
        (topLeftBlock hnr (R * Matrix.diagonal (d j) * R⁻¹)) := by
    ext x y
    simp only [commMat, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum, mul_sub]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    ring
  rw [hComm]

private theorem totalDegree_X_le_one {σ K : Type*} [CommSemiring K] (s : σ) :
    (MvPolynomial.X s : MvPolynomial σ K).totalDegree ≤ 1 := by
  rcases subsingleton_or_nontrivial K with _ | _
  · have : (MvPolynomial.X s : MvPolynomial σ K) = 0 := Subsingleton.elim _ _
    simp [this]
  · exact (MvPolynomial.totalDegree_X s).le

/-- Entrywise total degree bound for matrix subtraction. -/
theorem totalDegree_matSub_le {σ K : Type*} [CommRing K] {m n : Nat} {B : Nat}
    (X Y : Matrix (Fin m) (Fin n) (MvPolynomial σ K))
    (hX : ∀ i j, (X i j).totalDegree ≤ B) (hY : ∀ i j, (Y i j).totalDegree ≤ B)
    (i : Fin m) (j : Fin n) : ((X - Y) i j).totalDegree ≤ B := by
  have hNeg : (-Y i j).totalDegree ≤ B := by
    rw [← neg_one_smul K (Y i j)]
    exact (MvPolynomial.totalDegree_smul_le (-1 : K) (Y i j)).trans (hY i j)
  rw [Matrix.sub_apply, sub_eq_add_neg]
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hX i j) hNeg)

/-- Entrywise total degree bound for matrix multiplication. -/
theorem totalDegree_matMul_le {σ K : Type*} [CommRing K] {a b c B₁ B₂ : Nat}
    (X : Matrix (Fin a) (Fin b) (MvPolynomial σ K))
    (Y : Matrix (Fin b) (Fin c) (MvPolynomial σ K))
    (hX : ∀ i t, (X i t).totalDegree ≤ B₁) (hY : ∀ t j, (Y t j).totalDegree ≤ B₂)
    (i : Fin a) (j : Fin c) : ((X * Y) i j).totalDegree ≤ B₁ + B₂ := by
  rw [Matrix.mul_apply]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun t _ => ?_)
  exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hX i t) (hY t j))

/-- Total degree bound for matrix determinant from an entrywise degree bound. -/
theorem totalDegree_det_le {ι K : Type*} [CommRing K] {d B : Nat}
    (M : Matrix (Fin d) (Fin d) (MvPolynomial ι K))
    (hM : ∀ i j, (M i j).totalDegree ≤ B) :
    M.det.totalDegree ≤ d * B := by
  rw [Matrix.det_apply]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun perm _ => ?_)
  rw [Units.smul_def, zsmul_eq_mul, ← map_intCast (MvPolynomial.C : K →+* MvPolynomial ι K)]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc
    ∑ j : Fin d, (M (perm j) j).totalDegree ≤ ∑ _ : Fin d, B := Finset.sum_le_sum fun j _ => hM _ _
    _ = d * B := by simp

/-- Every entry of `adjugate (R_poly K p r)` has total degree at most `r - 1`. -/
theorem totalDegree_adjugate_R_poly_le {K : Type*} [CommRing K] (p r : Nat) (i j : Fin r) :
    (Matrix.adjugate (R_poly K p r) i j).totalDegree ≤ r - 1 := by
  rw [Matrix.adjugate_apply, Matrix.det_apply]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ _ => ?_)
  rw [Units.smul_def, zsmul_eq_mul, ← map_intCast (MvPolynomial.C : K →+* MvPolynomial _ K)]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  have hr : 1 ≤ r := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  let k0 : Fin r := σ⁻¹ j
  have hTerm : ∀ t : Fin r,
      ((R_poly K p r).updateRow j (Pi.single i 1) (σ t) t).totalDegree ≤
        if t = k0 then 0 else 1 := fun t => by
    rw [Matrix.updateRow_apply]
    by_cases h1 : σ t = j <;> by_cases h2 : t = k0
    · simp only [h1, ↓reduceIte]
      simp only [h2, ↓reduceIte, Pi.single_apply]
      split_ifs <;> simp
    · exact absurd ((σ.symm_apply_apply t).symm.trans (congrArg σ.symm h1)) h2
    · exact absurd ((congrArg σ h2).trans (σ.apply_symm_apply j)) h1
    · simp only [h1, ↓reduceIte]
      simp only [h2, ↓reduceIte]
      exact totalDegree_X_le_one _
  calc
    ∑ t : Fin r, ((R_poly K p r).updateRow j (Pi.single i 1) (σ t) t).totalDegree
      ≤ ∑ t : Fin r, (if t = k0 then 0 else 1) := Finset.sum_le_sum fun t _ => hTerm t
    _ = ∑ t ∈ Finset.univ.erase k0, (1 : Nat) + 0 := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k0)]
          simp only [↓reduceIte, zero_add]
          rw [add_zero]
          refine Finset.sum_congr rfl fun t ht => ?_
          have hne : t ≠ k0 := (Finset.mem_erase.mp ht).1
          simp [hne]
    _ = r - 1 := by simp

/-- Every entry of `commTilde_poly K p n r hnr i j` has total degree at most `2 * (r + 1)`. -/
theorem totalDegree_commTilde_le {K : Type*} [CommRing K] {p n r : Nat} (hnr : n ≤ r)
    (i j : Fin p) (a b : Fin n) :
    (commTilde_poly K p n r hnr i j a b).totalDegree ≤ 2 * (r + 1) := by
  have hr : 1 ≤ r := Nat.lt_of_le_of_lt (Nat.zero_le _) (lt_of_lt_of_le a.isLt hnr)
  have hRD : ∀ (k : Fin p) (x y : Fin r),
      ((R_poly K p r * D_poly K p r k) x y).totalDegree ≤ 2 := fun k x y => by
    refine totalDegree_matMul_le (B₁ := 1) (B₂ := 1) (R_poly K p r) (D_poly K p r k) ?_ ?_ x y
    · intro u v; dsimp only [R_poly]; exact totalDegree_X_le_one _
    · intro u v; dsimp only [D_poly, Matrix.diagonal_apply]
      split_ifs
      · exact totalDegree_X_le_one _
      · simp
  have hZ : ∀ (k : Fin p) (x y : Fin r),
      (Ztilde_poly K p r k x y).totalDegree ≤ r + 1 := fun k x y => by
    have hLe := totalDegree_matMul_le (R_poly K p r * D_poly K p r k)
      (Matrix.adjugate (R_poly K p r)) (hRD k) (totalDegree_adjugate_R_poly_le p r) x y
    change ((R_poly K p r * D_poly K p r k * Matrix.adjugate (R_poly K p r)) x y).totalDegree ≤
      r + 1
    omega
  have hA : ∀ (k : Fin p) (x y : Fin n),
      (Atilde_poly K p n r hnr k x y).totalDegree ≤ r + 1 := fun k x y => hZ k _ _
  have hMul : ∀ k l x y, ((Atilde_poly K p n r hnr k * Atilde_poly K p n r hnr l) x y).totalDegree ≤
      2 * (r + 1) := fun k l x y => by
    have := totalDegree_matMul_le (Atilde_poly K p n r hnr k) (Atilde_poly K p n r hnr l)
      (hA k) (hA l) x y
    omega
  exact totalDegree_matSub_le _ _ (hMul i j) (hMul j i) a b

/-- Fixed minor polynomial for pair `(i, j)` using witness row/column selectors. -/
noncomputable def genPairPoly (K : Type*) [CommRing K] {p n r : Nat} (hnr : n ≤ r)
    (rows : Fin (2 * (r - n)) → Fin n) (cols : Fin (2 * (r - n)) → Fin n)
    (i j : Fin p) : MvPolynomial (Fin (r * r + p * r)) K :=
  ((commTilde_poly K p n r hnr i j).submatrix rows cols).det

/-- Fixed minor polynomial for triple `(i, j, l)` using witness row/column selectors on
`[commTilde i j | commTilde i l]`. -/
noncomputable def genTriplePoly (K : Type*) [CommRing K] {p n r : Nat} (hnr : n ≤ r)
    (rows : Fin (3 * (r - n)) → Fin n) (cols : Fin (3 * (r - n)) → Fin (n + n))
    (i j l : Fin p) : MvPolynomial (Fin (r * r + p * r)) K :=
  ((horizConcat (commTilde_poly K p n r hnr i j)
      (commTilde_poly K p n r hnr i l)).submatrix rows cols).det

/-- Polynomial degree upper bound used in `Theorem 14`. -/
def genDegBound (p n r : Nat) : Nat :=
  r + p * p * (4 * (r - n) * (r + 1)) + p * p * p * (6 * (r - n) * (r + 1))

/-- Full Zariski non-degeneracy polynomial `genBadPoly` (`Theorem 14` & `Remark 17`). -/
noncomputable def genBadPoly (K : Type*) [CommRing K] (p : Nat) {n r : Nat} (hnr : n ≤ r)
    (pRows : Fin (2 * (r - n)) → Fin n) (pCols : Fin (2 * (r - n)) → Fin n)
    (tRows : Fin (3 * (r - n)) → Fin n) (tCols : Fin (3 * (r - n)) → Fin (n + n)) :
    MvPolynomial (Fin (r * r + p * r)) K :=
  let pairFin : Finset (Fin p × Fin p) := Finset.univ.filter (fun q => q.1 ≠ q.2)
  let tripFin : Finset (Fin p × Fin p × Fin p) :=
    Finset.univ.filter (fun q => q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2 ∧ q.2.1 ≠ q.2.2)
  (R_poly K p r).det *
    (∏ q ∈ pairFin, genPairPoly K hnr pRows pCols q.1 q.2) *
    (∏ q ∈ tripFin, genTriplePoly K hnr tRows tCols q.1 q.2.1 q.2.2)

/-- `Theorem 14` degree bound: `(genBadPoly ...).totalDegree ≤ genDegBound p n r`. -/
theorem genBadPoly_totalDegree_le {K : Type*} [CommRing K] (p : Nat) {n r : Nat} (hnr : n ≤ r)
    (pRows : Fin (2 * (r - n)) → Fin n) (pCols : Fin (2 * (r - n)) → Fin n)
    (tRows : Fin (3 * (r - n)) → Fin n) (tCols : Fin (3 * (r - n)) → Fin (n + n)) :
    (genBadPoly K p hnr pRows pCols tRows tCols).totalDegree ≤ genDegBound p n r := by
  let pairFin : Finset (Fin p × Fin p) := Finset.univ.filter (fun q => q.1 ≠ q.2)
  let tripFin : Finset (Fin p × Fin p × Fin p) :=
    Finset.univ.filter (fun q => q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2 ∧ q.2.1 ≠ q.2.2)
  have hDetR : (R_poly K p r).det.totalDegree ≤ r := by
    have := totalDegree_det_le (R_poly K p r) fun i j => totalDegree_X_le_one _
    simpa using this
  have hPair : ∀ i j : Fin p,
      (genPairPoly K hnr pRows pCols i j).totalDegree ≤ 4 * (r - n) * (r + 1) := by
    intro i j
    have hD := totalDegree_det_le ((commTilde_poly K p n r hnr i j).submatrix pRows pCols)
      fun a b => totalDegree_commTilde_le hnr i j (pRows a) (pCols b)
    calc
      (genPairPoly K hnr pRows pCols i j).totalDegree ≤ 2 * (r - n) * (2 * (r + 1)) := hD
      _ = 4 * (r - n) * (r + 1) := by ring
  have hTrip : ∀ i j l : Fin p, (genTriplePoly K hnr tRows tCols i j l).totalDegree ≤
      6 * (r - n) * (r + 1) := by
    intro i j l
    have hEnt : ∀ a b : Fin (3 * (r - n)),
        (((horizConcat (commTilde_poly K p n r hnr i j)
          (commTilde_poly K p n r hnr i l)).submatrix tRows tCols) a b).totalDegree ≤
          2 * (r + 1) := fun a b => by
      simp only [Matrix.submatrix_apply, horizConcat]
      split_ifs <;> exact totalDegree_commTilde_le hnr _ _ _ _
    have hD := totalDegree_det_le _ hEnt
    calc
      (genTriplePoly K hnr tRows tCols i j l).totalDegree ≤ 3 * (r - n) * (2 * (r + 1)) := hD
      _ = 6 * (r - n) * (r + 1) := by ring
  have hProdPair : (∏ q ∈ pairFin, genPairPoly K hnr pRows pCols q.1 q.2).totalDegree ≤
      p * p * (4 * (r - n) * (r + 1)) := by
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    calc
      ∑ q ∈ pairFin, (genPairPoly K hnr pRows pCols q.1 q.2).totalDegree
        ≤ ∑ _ ∈ pairFin, 4 * (r - n) * (r + 1) := Finset.sum_le_sum fun q _ => hPair q.1 q.2
      _ = pairFin.card * (4 * (r - n) * (r + 1)) := by simp
      _ ≤ (Finset.univ : Finset (Fin p × Fin p)).card * (4 * (r - n) * (r + 1)) :=
            Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.filter_subset _ _))
      _ = p * p * (4 * (r - n) * (r + 1)) := by simp [Fintype.card_prod]
  have hProdTrip : (∏ q ∈ tripFin, genTriplePoly K hnr tRows tCols q.1 q.2.1 q.2.2).totalDegree ≤
      p * p * p * (6 * (r - n) * (r + 1)) := by
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    calc
      ∑ q ∈ tripFin, (genTriplePoly K hnr tRows tCols q.1 q.2.1 q.2.2).totalDegree
        ≤ ∑ _ ∈ tripFin, 6 * (r - n) * (r + 1) := Finset.sum_le_sum fun q _ => hTrip _ _ _
      _ = tripFin.card * (6 * (r - n) * (r + 1)) := by simp
      _ ≤ (Finset.univ : Finset (Fin p × Fin p × Fin p)).card * (6 * (r - n) * (r + 1)) :=
            Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.filter_subset _ _))
      _ = p * p * p * (6 * (r - n) * (r + 1)) := by simp [Fintype.card_prod, mul_assoc]
  dsimp only [genBadPoly]
  have h1 := MvPolynomial.totalDegree_mul
    ((R_poly K p r).det * ∏ q ∈ pairFin, genPairPoly K hnr pRows pCols q.1 q.2)
    (∏ q ∈ tripFin, genTriplePoly K hnr tRows tCols q.1 q.2.1 q.2.2)
  have h2 := MvPolynomial.totalDegree_mul (R_poly K p r).det
    (∏ q ∈ pairFin, genPairPoly K hnr pRows pCols q.1 q.2)
  exact h1.trans (Nat.add_le_add (h2.trans (Nat.add_le_add hDetR hProdPair)) hProdTrip)

/-- Helper: existence of witness `(pRows, pCols, tRows, tCols)` making `genBadPoly ≠ 0` from a
Cauchy embedding `sEmb : Fin (2 * r) ↪ K` whenever `3 * (r - n) ≤ n` and `3 ≤ p`. -/
theorem exists_witness_genBadPoly_ne_zero {K : Type*} [Field K] {p n r : Nat}
    (hnr : n ≤ r) (h3 : 3 * (r - n) ≤ n) (_hp : 3 ≤ p) (sEmb : Fin (2 * r) ↪ K) :
    ∃ (pRows : Fin (2 * (r - n)) → Fin n) (pCols : Fin (2 * (r - n)) → Fin n)
      (tRows : Fin (3 * (r - n)) → Fin n) (tCols : Fin (3 * (r - n)) → Fin (n + n)),
      genBadPoly K p hnr pRows pCols tRows tCols ≠ 0 := by
  have hn3r : 3 * (r - n) ≤ r := by omega
  let trip := canonicalTripleSubsets n r hn3r
  let I₀ := trip.1
  let I₁ := trip.2.1
  let I₂ := trip.2.2
  have hSpec := canonicalTripleSubsets_spec n r hn3r
  change I₀.card = r - n ∧ I₁.card = r - n ∧ I₂.card = r - n ∧
      Disjoint I₀ I₁ ∧ Disjoint I₀ I₂ ∧ Disjoint I₁ I₂ at hSpec
  have hWit := prop24_thm25_triple_witness hnr h3 sEmb I₀ I₁ I₂
    hSpec.1 hSpec.2.1 hSpec.2.2.1 hSpec.2.2.2.1 hSpec.2.2.2.2.1 hSpec.2.2.2.2.2
  dsimp only at hWit
  let RInv := cauchySquare sEmb
  have hDetRInv : RInv.det ≠ 0 := cauchySquare_det_ne_zero sEmb
  let R := RInv⁻¹
  have hDetR : R.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det (Matrix.nonsing_inv_mul RInv (Ne.isUnit hDetRInv))
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  let d3 : Fin 3 → Fin r → K
    | ⟨0, _⟩ => indicatorVec I₀
    | ⟨1, _⟩ => indicatorVec I₁
    | ⟨2, _⟩ => indicatorVec I₂
  let Z3 : Fin 3 → Matrix (Fin r) (Fin r) K := fun k => R * Matrix.diagonal (d3 k) * RInv
  let A3 : Fin 3 → Matrix (Fin n) (Fin n) K := fun k => topLeftBlock hnr (Z3 k)
  obtain ⟨pRows, pCols, hpDet⟩ := exists_submatrix_det_ne_zero_of_rank_eq
    (commMat (A3 0) (A3 1)) (le_of_eq hWit.2.1.1.symm)
  have hCatRk : (horizConcat (commMat (A3 0) (A3 1)) (commMat (A3 0) (A3 2))).rank = 3 * (r - n) := by
    change Module.finrank K ↥(colSpace (horizConcat (commMat (A3 0) (A3 1))
      (commMat (A3 0) (A3 2)))) = 3 * (r - n)
    rw [colSpace_horizConcat_eq_sup]
    exact hWit.2.1.2.2.2.1
  obtain ⟨tRows, tCols, htDet⟩ := exists_submatrix_det_ne_zero_of_rank_eq
    (horizConcat (commMat (A3 0) (A3 1)) (commMat (A3 0) (A3 2))) (le_of_eq hCatRk.symm)
  refine ⟨pRows, pCols, tRows, tCols, ?_⟩
  have hNeR : (R_poly K p r).det ≠ 0 := by
    intro h0
    have h1 := congrArg (MvPolynomial.eval (packRD p r R (fun _ _ => 0))) h0
    rw [map_zero, (MvPolynomial.eval (packRD p r R (fun _ _ => 0))).map_det] at h1
    have hMat : (MvPolynomial.eval (packRD p r R (fun _ _ => 0))).mapMatrix (R_poly K p r) = R := by
      ext a b
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, R_poly, MvPolynomial.eval_X]
      exact packRD_varR R (fun _ _ => 0) a b
    rw [hMat] at h1
    exact hDetR h1
  have hRInvEq : R⁻¹ = RInv := by
    have h1 := Matrix.nonsing_inv_mul RInv (Ne.isUnit hDetRInv)
    have h2 := congrArg (R⁻¹ * ·) h1
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul R (Ne.isUnit hDetR), Matrix.one_mul,
      Matrix.mul_one] at h2
    exact h2.symm
  have hNePair : ∀ i j : Fin p, i ≠ j → genPairPoly K hnr pRows pCols i j ≠ 0 := by
    intro i j hij h0
    let dIJ : Fin p → Fin r → K := fun k =>
      if k = i then indicatorVec I₀ else if k = j then indicatorVec I₁ else 0
    have h1 := congrArg (MvPolynomial.eval (packRD p r R dIJ)) h0
    rw [map_zero] at h1
    dsimp only [genPairPoly] at h1
    rw [(MvPolynomial.eval (packRD p r R dIJ)).map_det] at h1
    have hSub : (MvPolynomial.eval (packRD p r R dIJ)).mapMatrix
        ((commTilde_poly K p n r hnr i j).submatrix pRows pCols) =
        ((R.det ^ 2 • commMat (A3 0) (A3 1)).submatrix pRows pCols) := by
      have hEv := eval_commTilde_poly hnr R hDetR dIJ i j
      have hEqDi : dIJ i = d3 0 := by simp [dIJ, d3]
      have hEqDj : dIJ j = d3 1 := by simp [dIJ, d3, hij.symm]
      ext a b
      have hEnt := congrFun (congrFun hEv (pRows a)) (pCols b)
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply]
      change ((commTilde_poly K p n r hnr i j).map (MvPolynomial.eval (packRD p r R dIJ)))
          (pRows a) (pCols b) = _
      rw [hEnt]
      simp [A3, Z3, RInv, hRInvEq, hEqDi, hEqDj]
    rw [hSub] at h1
    have hDetScal : ((R.det ^ 2 • commMat (A3 0) (A3 1)).submatrix pRows pCols).det =
        (R.det ^ 2) ^ (2 * (r - n)) * ((commMat (A3 0) (A3 1)).submatrix pRows pCols).det := by
      have hSm : (R.det ^ 2 • commMat (A3 0) (A3 1)).submatrix pRows pCols =
          R.det ^ 2 • (commMat (A3 0) (A3 1)).submatrix pRows pCols := by
        ext a b; rfl
      rw [hSm, Matrix.det_smul, Fintype.card_fin]
    rw [hDetScal] at h1
    have hPowNe : (R.det ^ 2) ^ (2 * (r - n)) ≠ 0 := pow_ne_zero _ (pow_ne_zero 2 hDetR)
    exact mul_ne_zero hPowNe hpDet h1
  have hNeTrip : ∀ i j l : Fin p, i ≠ j → i ≠ l → j ≠ l →
      genTriplePoly K hnr tRows tCols i j l ≠ 0 := by
    intro i j l hij hil hjl h0
    let dIJL : Fin p → Fin r → K := fun k =>
      if k = i then indicatorVec I₀ else if k = j then indicatorVec I₁ else
        if k = l then indicatorVec I₂ else 0
    have h1 := congrArg (MvPolynomial.eval (packRD p r R dIJL)) h0
    rw [map_zero] at h1
    dsimp only [genTriplePoly] at h1
    rw [(MvPolynomial.eval (packRD p r R dIJL)).map_det] at h1
    have hSub : (MvPolynomial.eval (packRD p r R dIJL)).mapMatrix
        ((horizConcat (commTilde_poly K p n r hnr i j)
          (commTilde_poly K p n r hnr i l)).submatrix tRows tCols) =
        ((R.det ^ 2 • horizConcat (commMat (A3 0) (A3 1)) (commMat (A3 0) (A3 2))).submatrix
          tRows tCols) := by
      have hEv1 := eval_commTilde_poly hnr R hDetR dIJL i j
      have hEv2 := eval_commTilde_poly hnr R hDetR dIJL i l
      have hEqDi : dIJL i = d3 0 := by simp [dIJL, d3]
      have hEqDj : dIJL j = d3 1 := by simp [dIJL, d3, hij.symm]
      have hEqDl : dIJL l = d3 2 := by simp [dIJL, d3, hil.symm, hjl.symm]
      ext a b
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, horizConcat,
        Matrix.smul_apply, smul_eq_mul]
      split_ifs with hb
      · have hEnt := congrFun (congrFun hEv1 (tRows a)) ⟨(tCols b).val, hb⟩
        change ((commTilde_poly K p n r hnr i j).map (MvPolynomial.eval (packRD p r R dIJL)))
            (tRows a) ⟨(tCols b).val, hb⟩ = _
        rw [hEnt]
        simp [A3, Z3, RInv, hRInvEq, hEqDi, hEqDj]
      · have hEnt := congrFun (congrFun hEv2 (tRows a)) ⟨(tCols b).val - n, by omega⟩
        change ((commTilde_poly K p n r hnr i l).map (MvPolynomial.eval (packRD p r R dIJL)))
            (tRows a) ⟨(tCols b).val - n, by omega⟩ = _
        rw [hEnt]
        simp [A3, Z3, RInv, hRInvEq, hEqDi, hEqDl]
    rw [hSub] at h1
    have hDetScal : ((R.det ^ 2 • horizConcat (commMat (A3 0) (A3 1))
        (commMat (A3 0) (A3 2))).submatrix tRows tCols).det =
        (R.det ^ 2) ^ (3 * (r - n)) *
          ((horizConcat (commMat (A3 0) (A3 1)) (commMat (A3 0) (A3 2))).submatrix
            tRows tCols).det := by
      have hSm : (R.det ^ 2 • horizConcat (commMat (A3 0) (A3 1))
          (commMat (A3 0) (A3 2))).submatrix tRows tCols =
          R.det ^ 2 • (horizConcat (commMat (A3 0) (A3 1))
            (commMat (A3 0) (A3 2))).submatrix tRows tCols := by
        ext a b; rfl
      rw [hSm, Matrix.det_smul, Fintype.card_fin]
    rw [hDetScal] at h1
    have hPowNe : (R.det ^ 2) ^ (3 * (r - n)) ≠ 0 := pow_ne_zero _ (pow_ne_zero 2 hDetR)
    exact mul_ne_zero hPowNe htDet h1
  dsimp only [genBadPoly]
  refine mul_ne_zero (mul_ne_zero hNeR ?_) ?_
  · rw [Finset.prod_ne_zero_iff]
    intro q hq
    exact hNePair q.1 q.2 (Finset.mem_filter.mp hq).2
  · rw [Finset.prod_ne_zero_iff]
    intro q hq
    have hCond := (Finset.mem_filter.mp hq).2
    exact hNeTrip q.1 q.2.1 q.2.2 hCond.1 hCond.2.1 hCond.2.2

/-- `packRD` applied to unpacked `(R, d)` reproduces `pt` identically. -/
theorem packRD_unpack_eq {K : Type*} [Zero K] {p r : Nat} (pt : Fin (r * r + p * r) → K) :
    packRD p r (fun i j => pt (varR p r i j)) (fun k i => pt (varD p r k i)) = pt := by
  funext t
  by_cases h1 : t.val < r * r
  · have hr : 0 < r := Nat.pos_of_ne_zero fun h0 => by simp [h0] at h1
    simp only [packRD, h1, hr, ↓reduceDIte]
    congr 1
    apply Fin.ext
    dsimp only [varR]
    exact Nat.div_add_mod' t.val r
  · have htLt := t.isLt
    have hprPos : 0 < p * r := by omega
    have hr : 0 < r := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hprPos
    simp only [packRD, h1, hr, ↓reduceDIte]
    congr 1
    apply Fin.ext
    dsimp only [varD]
    have hMod : ((t.val - r * r) / r) * r + (t.val - r * r) % r = t.val - r * r :=
      Nat.div_add_mod' (t.val - r * r) r
    omega

/-- Soundness of any non-root `pt` of `genBadPoly`: unpacks `(R, d)` giving a commuting
extension `Z k = R * diagonal (d k) * R⁻¹` whose top-left projections `A` satisfy all
pairwise rank `2*(r-n)` conditions, all distinct `TripleHypothesis`, and `EssentiallyUnique`. -/
theorem genBadPoly_eval_ne_zero_implies {K : Type*} [Field K] (p : Nat) {n r : Nat} (hnr : n ≤ r)
    (hp : 3 ≤ p) (pRows : Fin (2 * (r - n)) → Fin n) (pCols : Fin (2 * (r - n)) → Fin n)
    (tRows : Fin (3 * (r - n)) → Fin n) (tCols : Fin (3 * (r - n)) → Fin (n + n))
    (pt : Fin (r * r + p * r) → K)
    (hEval : MvPolynomial.eval pt (genBadPoly K p hnr pRows pCols tRows tCols) ≠ 0) :
    let R : Matrix (Fin r) (Fin r) K := fun i j => pt (varR p r i j)
    let d : Fin p → Fin r → K := fun k i => pt (varD p r k i)
    let Z : Fin p → Matrix (Fin r) (Fin r) K := fun k => R * Matrix.diagonal (d k) * R⁻¹
    let A : Fin p → Matrix (Fin n) (Fin n) K := fun k => topLeftBlock hnr (Z k)
    R.det ≠ 0 ∧
    IsCommutingExt hnr A Z ∧
    (∀ i j : Fin p, i ≠ j → (commMat (A i) (A j)).rank = 2 * (r - n)) ∧
    (∀ i j l : Fin p, i ≠ j → i ≠ l → j ≠ l → TripleHypothesis hnr A i j l) ∧
    EssentiallyUnique hnr A := by
  have : NeZero p := ⟨by omega⟩
  let R : Matrix (Fin r) (Fin r) K := fun i j => pt (varR p r i j)
  let d : Fin p → Fin r → K := fun k i => pt (varD p r k i)
  let Z : Fin p → Matrix (Fin r) (Fin r) K := fun k => R * Matrix.diagonal (d k) * R⁻¹
  let A : Fin p → Matrix (Fin n) (Fin n) K := fun k => topLeftBlock hnr (Z k)
  let pairFin : Finset (Fin p × Fin p) := Finset.univ.filter (fun q => q.1 ≠ q.2)
  let tripFin : Finset (Fin p × Fin p × Fin p) :=
    Finset.univ.filter (fun q => q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2 ∧ q.2.1 ≠ q.2.2)
  have hPack : packRD p r R d = pt := packRD_unpack_eq pt
  dsimp only [genBadPoly] at hEval
  rw [map_mul, map_mul, mul_ne_zero_iff, mul_ne_zero_iff, map_prod, map_prod,
    Finset.prod_ne_zero_iff, Finset.prod_ne_zero_iff] at hEval
  rcases hEval with ⟨⟨hR_ev, hPair_ev⟩, hTrip_ev⟩
  have hDetR : R.det ≠ 0 := by
    rw [(MvPolynomial.eval pt).map_det] at hR_ev
    have hMat : (MvPolynomial.eval pt).mapMatrix (R_poly K p r) = R := by
      ext a b; simp [R_poly, R]
    rwa [hMat] at hR_ev
  have hRRInv : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R (Ne.isUnit hDetR)
  have hRInvR : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R (Ne.isUnit hDetR)
  have hExt : IsCommutingExt hnr A Z := conjDiag_isCommutingExt hnr R R⁻¹ hRRInv hRInvR d
  have hPairRk : ∀ i j : Fin p, i ≠ j → (commMat (A i) (A j)).rank = 2 * (r - n) := by
    intro i j hij
    have hEv := hPair_ev ⟨i, j⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
    dsimp only [genPairPoly] at hEv
    rw [← hPack, (MvPolynomial.eval (packRD p r R d)).map_det] at hEv
    have hSub : (MvPolynomial.eval (packRD p r R d)).mapMatrix
        ((commTilde_poly K p n r hnr i j).submatrix pRows pCols) =
        ((R.det ^ 2 • commMat (A i) (A j)).submatrix pRows pCols) := by
      have hEvC := eval_commTilde_poly hnr R hDetR d i j
      ext a b
      have hEnt := congrFun (congrFun hEvC (pRows a)) (pCols b)
      exact hEnt
    rw [hSub] at hEv
    have hSm : (R.det ^ 2 • commMat (A i) (A j)).submatrix pRows pCols =
        R.det ^ 2 • (commMat (A i) (A j)).submatrix pRows pCols := by
      ext a b; rfl
    rw [hSm, Matrix.det_smul, Fintype.card_fin] at hEv
    have hDetSub : ((commMat (A i) (A j)).submatrix pRows pCols).det ≠ 0 :=
      (mul_ne_zero_iff.mp hEv).2
    have hGe : 2 * (r - n) ≤ (commMat (A i) (A j)).rank := by
      calc
        2 * (r - n) = ((commMat (A i) (A j)).submatrix pRows pCols).rank :=
            by rw [Matrix.rank_of_det_ne_zero hDetSub, Fintype.card_fin]
        _ ≤ (commMat (A i) (A j)).rank := Matrix.rank_submatrix_le _ _ _
    have hLe : (commMat (A i) (A j)).rank ≤ 2 * (r - n) := by
      have hEq := lemma3_commutator_eq_blocks hnr hExt i j
      have hFac : commMat (A i) (A j) =
          horizConcat (topRightBlock hnr (Z j)) (-topRightBlock hnr (Z i)) *
            vertConcat (botLeftBlock hnr (Z i)) (botLeftBlock hnr (Z j)) := by
        rw [hEq, horizConcat_mul_vertConcat_gen, Matrix.neg_mul, ← sub_eq_add_neg]
      rw [hFac]
      calc
        (horizConcat (topRightBlock hnr (Z j)) (-topRightBlock hnr (Z i)) *
            vertConcat (botLeftBlock hnr (Z i)) (botLeftBlock hnr (Z j))).rank
          ≤ (horizConcat (topRightBlock hnr (Z j)) (-topRightBlock hnr (Z i))).rank :=
              Matrix.rank_mul_le_left _ _
        _ ≤ r - n + (r - n) := Matrix.rank_le_width _
        _ = 2 * (r - n) := by omega
    omega
  have hTrip : ∀ i j l : Fin p, i ≠ j → i ≠ l → j ≠ l → TripleHypothesis hnr A i j l := by
    intro i j l hij hil hjl
    have hSpan : ∀ a b c : Fin p, a ≠ b → a ≠ c → b ≠ c →
        Module.finrank K ↥(colSpace (commMat (A a) (A b)) ⊔ colSpace (commMat (A a) (A c))) =
          3 * (r - n) := by
      intro a b c hab hac hbc
      have hEv := hTrip_ev ⟨a, b, c⟩
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, hac, hbc⟩)
      dsimp only [genTriplePoly] at hEv
      rw [← hPack, (MvPolynomial.eval (packRD p r R d)).map_det] at hEv
      have hSub : (MvPolynomial.eval (packRD p r R d)).mapMatrix
          ((horizConcat (commTilde_poly K p n r hnr a b)
            (commTilde_poly K p n r hnr a c)).submatrix tRows tCols) =
          ((R.det ^ 2 • horizConcat (commMat (A a) (A b))
            (commMat (A a) (A c))).submatrix tRows tCols) := by
        have hEv1 := eval_commTilde_poly hnr R hDetR d a b
        have hEv2 := eval_commTilde_poly hnr R hDetR d a c
        ext u v
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, horizConcat,
          Matrix.smul_apply, smul_eq_mul]
        split_ifs with hv
        · exact congrFun (congrFun hEv1 (tRows u)) ⟨(tCols v).val, hv⟩
        · exact congrFun (congrFun hEv2 (tRows u)) ⟨(tCols v).val - n, by omega⟩
      rw [hSub] at hEv
      have hSm : (R.det ^ 2 • horizConcat (commMat (A a) (A b))
          (commMat (A a) (A c))).submatrix tRows tCols =
          R.det ^ 2 • (horizConcat (commMat (A a) (A b))
            (commMat (A a) (A c))).submatrix tRows tCols := by
        ext u v; rfl
      rw [hSm, Matrix.det_smul, Fintype.card_fin] at hEv
      have hDetSub : ((horizConcat (commMat (A a) (A b))
          (commMat (A a) (A c))).submatrix tRows tCols).det ≠ 0 :=
        (mul_ne_zero_iff.mp hEv).2
      have hGe : 3 * (r - n) ≤ Module.finrank K
          ↥(colSpace (commMat (A a) (A b)) ⊔ colSpace (commMat (A a) (A c))) := by
        rw [← colSpace_horizConcat_eq_sup]
        change 3 * (r - n) ≤ (horizConcat (commMat (A a) (A b)) (commMat (A a) (A c))).rank
        calc
          3 * (r - n) = ((horizConcat (commMat (A a) (A b))
              (commMat (A a) (A c))).submatrix tRows tCols).rank :=
              by rw [Matrix.rank_of_det_ne_zero hDetSub, Fintype.card_fin]
          _ ≤ (horizConcat (commMat (A a) (A b)) (commMat (A a) (A c))).rank :=
              Matrix.rank_submatrix_le _ _ _
      have hColPair : ∀ x y : Fin p, colSpace (commMat (A x) (A y)) ≤
          colSpace (topRightBlock hnr (Z x)) ⊔ colSpace (topRightBlock hnr (Z y)) := by
        intro x y
        have hEq := lemma3_commutator_eq_blocks hnr hExt x y
        rw [hEq]
        rintro v ⟨w, rfl⟩
        change (topRightBlock hnr (Z y) * botLeftBlock hnr (Z x) -
            topRightBlock hnr (Z x) * botLeftBlock hnr (Z y)).mulVec w ∈ _
        rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        exact Submodule.sub_mem _
          (Submodule.mem_sup_right ⟨(botLeftBlock hnr (Z x)).mulVec w, rfl⟩)
          (Submodule.mem_sup_left ⟨(botLeftBlock hnr (Z y)).mulVec w, rfl⟩)
      have hSupLe : colSpace (commMat (A a) (A b)) ⊔ colSpace (commMat (A a) (A c)) ≤
          colSpace (topRightBlock hnr (Z a)) ⊔ colSpace (topRightBlock hnr (Z b)) ⊔
            colSpace (topRightBlock hnr (Z c)) := by
        refine sup_le ?_ ?_
        · exact (hColPair a b).trans (le_sup_left)
        · exact (hColPair a c).trans (sup_le (le_trans le_sup_left le_sup_left) le_sup_right)
      have hLe : Module.finrank K
          ↥(colSpace (commMat (A a) (A b)) ⊔ colSpace (commMat (A a) (A c))) ≤ 3 * (r - n) := by
        have h1 := Submodule.finrank_mono hSupLe
        have h2 := finrank_sup_le (colSpace (topRightBlock hnr (Z a)) ⊔
          colSpace (topRightBlock hnr (Z b))) (colSpace (topRightBlock hnr (Z c)))
        have h3 := finrank_sup_le (colSpace (topRightBlock hnr (Z a)))
          (colSpace (topRightBlock hnr (Z b)))
        have hRa : (topRightBlock hnr (Z a)).rank ≤ r - n := Matrix.rank_le_width _
        have hRb : (topRightBlock hnr (Z b)).rank ≤ r - n := Matrix.rank_le_width _
        have hRc : (topRightBlock hnr (Z c)).rank ≤ r - n := Matrix.rank_le_width _
        change Module.finrank K ↥(colSpace (commMat (A a) (A b)) ⊔
            colSpace (commMat (A a) (A c))) ≤ _ at h1
        simp_rw [colSpace_finrank_eq_rank] at h2 h3
        omega
      omega
    exact ⟨hPairRk i j hij, hPairRk i l hil, hPairRk j l hjl,
      hSpan i j l hij hil hjl,
      hSpan j i l hij.symm hjl hil,
      hSpan l i j hil.symm hjl.symm hij⟩
  have hTripClean : ∀ i j l : Fin p, i ≠ j → i ≠ l → j ≠ l → TripleHypothesis hnr A i j l := by
    intro i j l hij hil hjl
    refine ⟨hPairRk i j hij, hPairRk i l hil, hPairRk j l hjl, ?_, ?_, ?_⟩
    · exact (hTrip i j l hij hil hjl).2.2.2.1
    · exact (hTrip j i l hij.symm hjl hil).2.2.2.1
    · exact (hTrip l i j hil.symm hjl.symm hij).2.2.2.1
  have hAllT : ∀ l : Fin p, l ≠ 0 → ∃ m : Fin p, m ≠ 0 ∧ m ≠ l ∧ TripleHypothesis hnr A 0 l m := by
    intro l hl
    by_cases h1 : l.val = 1
    · refine ⟨⟨2, by omega⟩, ?_, ?_, hTripClean 0 l ⟨2, by omega⟩ hl.symm ?_ ?_⟩ <;>
        intro h <;> (have hv := congrArg Fin.val h; simp only [Fin.val_zero] at hv; omega)
    · refine ⟨⟨1, by omega⟩, ?_, ?_, hTripClean 0 l ⟨1, by omega⟩ hl.symm ?_ ?_⟩ <;>
        intro h <;> (have hv := congrArg Fin.val h; simp only [Fin.val_zero] at hv; omega)
  exact ⟨hDetR, hExt, hPairRk, hTripClean, (theorem10_uniqueness hnr hp hAllT).2⟩

/-- Helper: when `1 ≤ r - n`, `3 * (r - n) ≤ n`, and `3 ≤ p`, `2 * r ≤ genDegBound p n r + 1`. -/
theorem two_mul_r_le_genDegBound {p n r : Nat} (hnr : n ≤ r) (hrn : 1 ≤ r - n)
    (h3 : 3 * (r - n) ≤ n) (hp : 3 ≤ p) : 2 * r ≤ genDegBound p n r := by
  have hr4 : 4 ≤ r := by omega
  have h1 : 9 * 4 * (r + 1) ≤ p * p * (4 * (r - n) * (r + 1)) := by
    have hp2 : 9 ≤ p * p := Nat.mul_le_mul hp hp
    have h4 : 4 * (r + 1) ≤ 4 * (r - n) * (r + 1) := by
      have : 4 ≤ 4 * (r - n) := by omega
      exact Nat.mul_le_mul_right (r + 1) this
    calc
      9 * 4 * (r + 1) = 9 * (4 * (r + 1)) := by ring
      _ ≤ (p * p) * (4 * (r - n) * (r + 1)) := Nat.mul_le_mul hp2 h4
      _ = p * p * (4 * (r - n) * (r + 1)) := by ring
  dsimp only [genDegBound]
  omega

/-- `Theorem 14` (quantitative Schwartz-Zippel version over ANY finite box `S : Finset K` with
`genDegBound p n r < S.card`): non-degeneracy holds for at most `genDegBound / |S| < 1` fraction
of tuples in `S^(r*r + p*r)`, and hence a generic tuple `(R, d)` with `IsCommutingExt`, all full
pair commutator ranks, all `TripleHypothesis`, and `EssentiallyUnique` exists inside `S`. -/
theorem theorem14_zariski_schwartz_zippel {K : Type*} [Field K] [DecidableEq K]
    {p n r : Nat} (hnr : n ≤ r) (h3 : 3 * (r - n) ≤ n) (hp : 3 ≤ p)
    (S : Finset K) (hCard : genDegBound p n r < S.card) :
    ∃ (R : Matrix (Fin r) (Fin r) K) (d : Fin p → Fin r → K),
      (∀ i j, R i j ∈ S) ∧ (∀ k i, d k i ∈ S) ∧ R.det ≠ 0 ∧
      let Z : Fin p → Matrix (Fin r) (Fin r) K := fun k => R * Matrix.diagonal (d k) * R⁻¹
      let A : Fin p → Matrix (Fin n) (Fin n) K := fun k => topLeftBlock hnr (Z k)
      IsCommutingExt hnr A Z ∧
      (∀ i j : Fin p, i ≠ j → (commMat (A i) (A j)).rank = 2 * (r - n)) ∧
      (∀ i j l : Fin p, i ≠ j → i ≠ l → j ≠ l → TripleHypothesis hnr A i j l) ∧
      EssentiallyUnique hnr A := by
  have : NeZero p := ⟨by omega⟩
  by_cases hrn0 : r - n = 0
  · obtain ⟨s0, hs0⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hCard)
    have hrLt : r < S.card := by
      have : r ≤ genDegBound p n r := by dsimp only [genDegBound]; omega
      exact lt_of_le_of_lt this hCard
    let PR := (R_poly K 0 r).det
    have hPRNe : PR ≠ 0 := by
      intro h0
      have h1 := congrArg (MvPolynomial.eval (packRD 0 r (1 : Matrix (Fin r) (Fin r) K) Fin.elim0)) h0
      rw [map_zero, RingHom.map_det] at h1
      have hMat : (MvPolynomial.eval (packRD 0 r (1 : Matrix (Fin r) (Fin r) K) Fin.elim0)).mapMatrix
          (R_poly K 0 r) = 1 := by
        ext a b
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, R_poly, MvPolynomial.eval_X]
        exact packRD_varR (1 : Matrix (Fin r) (Fin r) K) Fin.elim0 a b
      rw [hMat, Matrix.det_one] at h1
      exact one_ne_zero h1
    have hPRDeg : PR.totalDegree ≤ r := by
      have := totalDegree_det_le (R_poly K 0 r) fun _ _ => totalDegree_X_le_one _
      simpa using this
    have hSZR := MvPolynomial.schwartz_zippel_totalDegree (p := PR) hPRNe S
    have hGoodR : ∃ pt ∈ Fintype.piFinset (fun _ : Fin (r * r + 0 * r) => S),
        MvPolynomial.eval pt PR ≠ 0 := by
      by_contra hAllZero
      push Not at hAllZero
      have hSC : (0 : ℚ≥0) < (S.card : ℚ≥0) := by exact_mod_cast (by omega : 0 < S.card)
      have hPowPos : (0 : ℚ≥0) < (S.card : ℚ≥0) ^ (r * r + 0 * r) := pow_pos hSC _
      have hFilt : {f ∈ Fintype.piFinset (fun _ : Fin (r * r + 0 * r) => S) |
          MvPolynomial.eval f PR = 0} = Fintype.piFinset (fun _ : Fin (r * r + 0 * r) => S) := by
        ext f; simp only [Finset.mem_filter, and_iff_left_iff_imp]; exact hAllZero f
      have hOne : (1 : ℚ≥0) ≤ (PR.totalDegree : ℚ≥0) / S.card := by
        rw [hFilt, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Nat.cast_pow, div_self (ne_of_gt hPowPos)] at hSZR
        exact hSZR
      have hLt : (PR.totalDegree : ℚ≥0) / S.card < 1 := by
        rw [div_lt_iff₀ hSC, one_mul]
        exact_mod_cast (lt_of_le_of_lt hPRDeg hrLt)
      exact absurd (lt_of_le_of_lt hOne hLt) (lt_irrefl 1)
    obtain ⟨ptR, hPtRMem, hPtRNe⟩ := hGoodR
    let R : Matrix (Fin r) (Fin r) K := fun i j => ptR (varR 0 r i j)
    have hDet : R.det ≠ 0 := by
      intro h0
      have hMat : (MvPolynomial.eval ptR).mapMatrix (R_poly K 0 r) = R := by
        ext a b; simp [R_poly, R]
      rw [RingHom.map_det] at hPtRNe
      rw [hMat, h0] at hPtRNe
      exact hPtRNe rfl
    have hRRInv : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R (Ne.isUnit hDet)
    have hRInvR : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R (Ne.isUnit hDet)
    let d : Fin p → Fin r → K := fun _ _ => s0
    have hDiagSmul : ∀ k : Fin p, R * Matrix.diagonal (d k) * R⁻¹ = s0 • (1 : Matrix (Fin r) (Fin r) K) := by
      intro k
      have hD : Matrix.diagonal (d k) = s0 • (1 : Matrix (Fin r) (Fin r) K) := by
        ext i j; simp [d, Matrix.diagonal_apply, Matrix.one_apply]
      rw [hD, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hRRInv]
    have hExt : IsCommutingExt hnr
        (fun k => topLeftBlock hnr (R * Matrix.diagonal (d k) * R⁻¹))
        (fun k => R * Matrix.diagonal (d k) * R⁻¹) :=
      conjDiag_isCommutingExt hnr R R⁻¹ hRRInv hRInvR d
    have hZEq : ∀ i j : Fin p, topLeftBlock hnr (R * Matrix.diagonal (d i) * R⁻¹) =
        topLeftBlock hnr (R * Matrix.diagonal (d j) * R⁻¹) := fun i j => by
      rw [hDiagSmul i]
    have hComm0 : ∀ i j : Fin p,
        commMat (topLeftBlock hnr (R * Matrix.diagonal (d i) * R⁻¹))
          (topLeftBlock hnr (R * Matrix.diagonal (d j) * R⁻¹)) = 0 := fun i j => by
      simp only [commMat, hZEq i j, sub_self]
    have hCol0 : ∀ i j : Fin p,
        colSpace (commMat (topLeftBlock hnr (R * Matrix.diagonal (d i) * R⁻¹))
          (topLeftBlock hnr (R * Matrix.diagonal (d j) * R⁻¹))) = ⊥ := fun i j => by
      rw [hComm0 i j]
      exact Submodule.finrank_eq_zero.mp (by rw [colSpace_finrank_eq_rank, Matrix.rank_zero])
    have hPair0 : ∀ i j : Fin p, i ≠ j →
        (commMat (topLeftBlock hnr (R * Matrix.diagonal (d i) * R⁻¹))
          (topLeftBlock hnr (R * Matrix.diagonal (d j) * R⁻¹))).rank = 2 * (r - n) :=
      fun i j _ => by rw [hComm0 i j, hrn0, mul_zero, Matrix.rank_zero]
    have hTrip0 : ∀ i j l : Fin p, i ≠ j → i ≠ l → j ≠ l →
        TripleHypothesis hnr (fun k => topLeftBlock hnr (R * Matrix.diagonal (d k) * R⁻¹)) i j l := by
      intro i j l hij hil hjl
      refine ⟨hPair0 i j hij, hPair0 i l hil, hPair0 j l hjl, ?_, ?_, ?_⟩ <;>
        · rw [hCol0 0 0, bot_sup_eq, finrank_bot, hrn0, mul_zero]
    have hAllT : ∀ l : Fin p, l ≠ 0 → ∃ m : Fin p, m ≠ 0 ∧ m ≠ l ∧
        TripleHypothesis hnr (fun k => topLeftBlock hnr (R * Matrix.diagonal (d k) * R⁻¹)) 0 l m := by
      intro l hl
      by_cases h1 : l.val = 1
      · refine ⟨⟨2, by omega⟩, ?_, ?_, hTrip0 0 l ⟨2, by omega⟩ hl.symm ?_ ?_⟩ <;>
          intro h <;> (have hv := congrArg Fin.val h; simp only [Fin.val_zero] at hv; omega)
      · refine ⟨⟨1, by omega⟩, ?_, ?_, hTrip0 0 l ⟨1, by omega⟩ hl.symm ?_ ?_⟩ <;>
          intro h <;> (have hv := congrArg Fin.val h; simp only [Fin.val_zero] at hv; omega)
    refine ⟨R, d, ?_, ?_, hDet, hExt, hPair0, hTrip0, (theorem10_uniqueness hnr hp hAllT).2⟩
    · intro i j; exact Fintype.mem_piFinset.mp hPtRMem (varR 0 r i j)
    · intro _ _; exact hs0
  · have hrn1 : 1 ≤ r - n := Nat.pos_of_ne_zero hrn0
    have h2r : 2 * r ≤ S.card :=
      le_trans (two_mul_r_le_genDegBound hnr hrn1 h3 hp) (Nat.le_of_lt hCard)
    obtain ⟨sEmb⟩ := exists_embedding_of_finset_card h2r
    obtain ⟨pRows, pCols, tRows, tCols, hPNe⟩ :=
      exists_witness_genBadPoly_ne_zero (K := K) hnr h3 hp sEmb
    let P := genBadPoly K p hnr pRows pCols tRows tCols
    have hSZ := MvPolynomial.schwartz_zippel_totalDegree (p := P) hPNe S
    have hDegLe : P.totalDegree ≤ genDegBound p n r :=
      genBadPoly_totalDegree_le p hnr pRows pCols tRows tCols
    have hGood : ∃ pt ∈ Fintype.piFinset (fun _ : Fin (r * r + p * r) => S),
        MvPolynomial.eval pt P ≠ 0 := by
      by_contra hAllZero
      push Not at hAllZero
      have hCardPi : (Fintype.piFinset (fun _ : Fin (r * r + p * r) => S)).card =
          S.card ^ (r * r + p * r) := by
        simp [Fintype.card_piFinset]
      have hSC : (0 : ℚ≥0) < (S.card : ℚ≥0) := by exact_mod_cast (by omega : 0 < S.card)
      have hPowPos : (0 : ℚ≥0) < (S.card : ℚ≥0) ^ (r * r + p * r) := pow_pos hSC _
      have hOneLe : (1 : ℚ≥0) ≤ (P.totalDegree : ℚ≥0) / (S.card : ℚ≥0) := by
        have h1 : #{f ∈ Fintype.piFinset (fun _ : Fin (r * r + p * r) => S) |
            MvPolynomial.eval f P = 0} = S.card ^ (r * r + p * r) := by
          have hSub : {f ∈ Fintype.piFinset (fun _ : Fin (r * r + p * r) => S) |
              MvPolynomial.eval f P = 0} =
              Fintype.piFinset (fun _ : Fin (r * r + p * r) => S) := by
            ext f
            simp only [Finset.mem_filter, and_iff_left_iff_imp]
            exact hAllZero f
          rw [hSub, hCardPi]
        rw [h1, Nat.cast_pow, div_self (ne_of_gt hPowPos)] at hSZ
        exact hSZ
      have hLtOne : (P.totalDegree : ℚ≥0) / (S.card : ℚ≥0) < 1 := by
        rw [div_lt_iff₀ hSC, one_mul]
        exact_mod_cast (lt_of_le_of_lt hDegLe hCard)
      exact absurd (lt_of_le_of_lt hOneLe hLtOne) (lt_irrefl 1)
    obtain ⟨pt, hPtMem, hPtNe⟩ := hGood
    have hMemS : ∀ t : Fin (r * r + p * r), pt t ∈ S := Fintype.mem_piFinset.mp hPtMem
    have hRes := genBadPoly_eval_ne_zero_implies p hnr hp pRows pCols tRows tCols pt hPtNe
    refine ⟨fun i j => pt (varR p r i j), fun k i => pt (varD p r k i),
      fun i j => hMemS _, fun k i => hMemS _, hRes⟩

/-- `Theorem 14` over any `[Infinite K]` field (e.g. `ℚ`, `ℝ`, `ℂ`, algebraic closures):
generic simultaneously diagonalizable extensions `Z k = R * diagonal (d k) * R⁻¹` exist and
satisfy all `TripleHypothesis` conditions and `Theorem 10` uniqueness (`EssentiallyUnique`). -/
theorem theorem14_infinite_field {K : Type*} [Field K] [Infinite K]
    {p n r : Nat} (hnr : n ≤ r) (h3 : 3 * (r - n) ≤ n) (hp : 3 ≤ p) :
    ∃ (R : Matrix (Fin r) (Fin r) K) (d : Fin p → Fin r → K),
      R.det ≠ 0 ∧
      let Z : Fin p → Matrix (Fin r) (Fin r) K := fun k => R * Matrix.diagonal (d k) * R⁻¹
      let A : Fin p → Matrix (Fin n) (Fin n) K := fun k => topLeftBlock hnr (Z k)
      IsCommutingExt hnr A Z ∧
      (∀ i j : Fin p, i ≠ j → (commMat (A i) (A j)).rank = 2 * (r - n)) ∧
      (∀ i j l : Fin p, i ≠ j → i ≠ l → j ≠ l → TripleHypothesis hnr A i j l) ∧
      EssentiallyUnique hnr A := by
  classical
  obtain ⟨S, hS⟩ := Infinite.exists_subset_card_eq K (genDegBound p n r + 1)
  obtain ⟨R, d, _, _, hDet, hExt, hPair, hTrip, hUniq⟩ :=
    theorem14_zariski_schwartz_zippel hnr h3 hp S (by omega)
  exact ⟨R, d, hDet, hExt, hPair, hTrip, hUniq⟩

/-- `Remark 17`: simultaneously diagonalizable generic extensions `Z_k = R * D_k * R⁻¹` exist
on a Zariski-open locus of `(R, d)` inside any finite box `S` with `genDegBound p n r < S.card`,
witnessing `HasCommutingExt` with `EssentiallyUnique` extensions. -/
theorem remark17_simultaneous_diagonalizable_generic {K : Type*} [Field K] [DecidableEq K]
    {p n r : Nat} (hnr : n ≤ r) (h3 : 3 * (r - n) ≤ n) (hp : 3 ≤ p)
    (S : Finset K) (hCard : genDegBound p n r < S.card) :
    ∃ (A : Fin p → Matrix (Fin n) (Fin n) K),
      HasCommutingExt hnr A ∧ EssentiallyUnique hnr A ∧
      (∀ i j : Fin p, i ≠ j → (commMat (A i) (A j)).rank = 2 * (r - n)) ∧
      (∀ i j l : Fin p, i ≠ j → i ≠ l → j ≠ l → TripleHypothesis hnr A i j l) := by
  obtain ⟨R, d, _, _, _, hExt, hPair, hTrip, hUniq⟩ :=
    theorem14_zariski_schwartz_zippel hnr h3 hp S hCard
  exact ⟨fun k => topLeftBlock hnr (R * Matrix.diagonal (d k) * R⁻¹),
    ⟨fun k => R * Matrix.diagonal (d k) * R⁻¹, hExt⟩, hUniq, hPair, hTrip⟩

end ZariskiGenericity

end PNP.Koiran24CommutingExtGenericityCore
