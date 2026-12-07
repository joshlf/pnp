/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.KrauseWaackSymBottomGateCore
import PNP.ThresholdAndNaturalProofsFrontier

/-!
# Exponential Depth-2 Lower Bounds and Unconditional Circuit Separations

This module establishes unconditional exponential depth-2 circuit lower bounds and separations
combining the Krause–Waack (1991/1995) variation-rank / matrix-rank compression framework with
Forster's (2002) spectral sign-rank lower bound and prime-modulus polynomial rank:

1. **Matrix & Polynomial Helpers (`Section 1`):**
   - Exact list-product perturbation estimate `prod_one_add_mul_sub_bound` showing
     `∏_{a ∈ l} (1 + t · a) = 1 + t · ∑_{a ∈ l} a + O(t²)` without calculus imports.
   - Rank-1 determinant identity `(1 + t • vecMulVec z z).det = 1 + t * (z ⬝ᵥ z)` via
     `Matrix.charpoly_vecMulVec`, positivity for `|t| * (z ⬝ᵥ z) < 1`, and symmetric
     positive-definite square-root factorization `hermitian_sqrt_factor`.

2. **Forster's Radial Isotropy & Spectral Sign-Rank Lower Bound (`Sections 2–3`):**
   - Minimizes the scale-invariant potential
     `Ψ(P) = (∏_{x ∈ S₀} (U x ⬝ᵥ (P *ᵥ U x))^k) / P.det^{|S₀|}` over positive-definite
     unit-trace Hermitian matrices under strict subspace stability.
   - Proves coercivity (`forster_boundary_gap`) via compact subsequence extraction of ordered
     eigenpairs and ratio telescoping, derives the exact radial isotropy identity
     `forster_radial_isotropy`, and establishes `forster_signRank_lb`: for every communication matrix
     `M : CommMat X Y` with `HasSignRank M d` and spectral bound
     `∀ v, ∑ x, (∑ y, boolSign ℝ (M x y) * v y)^2 ≤ B * ∑ y, v y ^ 2`, we have
     `(Fintype.card X : ℝ) * (Fintype.card Y : ℝ) ≤ (d : ℝ)^2 * B`.

3. **Unconditional Exponential Lower Bounds (`Section 4`):**
   - **Inner Product mod 2 (`ip2Mat n`)**: bridges `ThresholdAndNaturalProofsFrontier.ip2_row_orthogonality`
     to `signRank (ip2Mat n) ≥ 2^(n / 2)` (`ip2Mat_signRank_lb`), yielding unconditional exponential
     lower bounds against unrestricted-real-weight `THR ∘ SYM` (`2^(n/2) ≤ C.size * (B + 1) + 1`),
     `THR ∘ NearlySym_k` (`2^(n/2) ≤ C.size * (B + 1)^k + 1`), and `THR ∘ MOD_m`
     (`2^(n/2) ≤ C.size * m + 1`).
   - **Identity (`idMat n`)**: `toMat01 (ZMod p) (idMat n)` is the `2^n × 2^n` identity matrix of
     rank `2^n`, yielding exponential `MOD_p ∘ SYM` lower bounds `2^n ≤ p * (1 + (C.size * (B + 1) + 1)^(p - 1))`
     (and `2^n ≤ (C.size * (B + 1))^(p - 1)` for standard `sum ≠ 0` gates) plus `SYM ∘ SYM`
     bounds `2^n ≤ (B + 1)^C.size`.

4. **Linear-Size Upper Bounds & Unconditional Separations (`Section 5`):**
   - Explicit `n`-gate `THR ∘ LitSYM` circuits for `idMat n` and `disjMat n`, explicit `n`-gate
     `MOD₂ ∘ AND₂` (`SYM ∘ AND`) circuit for `ip2Mat n`, and explicit `≤ 4n + 2`-gate, unit-weight,
     depth-`≤ 3` `TC⁰` circuit for `ip2Mat n` via `ip2_in_TC0_depth3`, yielding unconditional
     exponential separations `THR ∘ SYM ⊊ MOD₂ ∘ AND₂ ⊆ SYM ∘ AND`, `THR ∘ SYM ⊊ TC⁰₃`, and
     `MOD_p ∘ SYM` vs `THR ∘ SYM` on `ID_n`.

## References

- Matthias Krause and Stephan Waack (1991/1995), *Variation Ranks of Communication Matrices and
  Lower Bounds for Depth-Two Circuits Having Nearly Symmetric Gates with Unbounded Fan-In*,
  *FOCS* 1991, pp. 777–782 (`doi:10.1109/sfcs.1991.185448`); *Math. Systems Theory*
  28(6):553–564, 1995 (`doi:10.1007/bf01204170`).
- Jürgen Forster (2002), *A linear lower bound on the unbounded error probabilistic communication
  complexity*, *J. Comput. System Sci.* 65(4):612–625 (`doi:10.1016/S0022-0000(02)00019-3`).
-/

namespace PNP.KrauseWaackExpDepth2LowerBounds

open scoped BigOperators InnerProductSpace
open Matrix Filter Topology
open PNP.KrauseWaackVariationRankCore
open PNP.KrauseWaackSymBottomGateCore
open PNP.ThresholdAndNaturalProofsFrontier

/-! ## Section 1: Elementary Product Expansion, Cauchy–Schwarz, & Positive-Definite Helpers -/

private def prodErrBound : List ℝ → ℝ
  | [] => 0
  | a :: rest => (1 + |a|) * prodErrBound rest + |a| * (rest.map abs).sum

private theorem prodErrBound_nonneg (l : List ℝ) : 0 ≤ prodErrBound l := by
  induction l with
  | nil => exact le_rfl
  | cons a rest ih =>
      have hsum : 0 ≤ (rest.map abs).sum :=
        List.sum_nonneg fun _ hx => by
          obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
          exact abs_nonneg y
      exact add_nonneg (mul_nonneg (add_nonneg zero_le_one (abs_nonneg a)) ih)
        (mul_nonneg (abs_nonneg a) hsum)

private theorem abs_list_sum_le_map_abs (l : List ℝ) : |l.sum| ≤ (l.map abs).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
      simp only [List.sum_cons, List.map_cons]
      exact (abs_add_le a rest.sum).trans (add_le_add le_rfl ih)

private theorem prod_one_add_mul_sub_bound (l : List ℝ) (t : ℝ) (ht : |t| ≤ 1) :
    |(l.map (fun a => 1 + t * a)).prod - (1 + t * l.sum)| ≤ t ^ 2 * prodErrBound l := by
  induction l with
  | nil => simp [prodErrBound]
  | cons a rest ih =>
      let P := (rest.map (fun r => 1 + t * r)).prod
      let S := rest.sum
      have hdecomp : (1 + t * a) * P - (1 + t * (a + S)) =
          (1 + t * a) * (P - (1 + t * S)) + t ^ 2 * (a * S) := by ring
      have h1 : |1 + t * a| ≤ 1 + |a| := by
        refine (abs_add_le 1 (t * a)).trans ?_
        rw [abs_one, abs_mul]
        exact add_le_add le_rfl (by simpa [one_mul] using mul_le_mul_of_nonneg_right ht (abs_nonneg a))
      have h2 : |t ^ 2 * (a * S)| ≤ t ^ 2 * (|a| * (rest.map abs).sum) := by
        rw [abs_mul, abs_sq, abs_mul]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (abs_list_sum_le_map_abs rest) (abs_nonneg a)) (sq_nonneg t)
      have h3 : |(1 + t * a) * (P - (1 + t * S))| ≤ (1 + |a|) * (t ^ 2 * prodErrBound rest) := by
        rw [abs_mul]
        exact mul_le_mul h1 ih (abs_nonneg _) (add_nonneg zero_le_one (abs_nonneg a))
      simp only [List.map_cons, List.prod_cons, List.sum_cons, prodErrBound]
      rw [hdecomp]
      refine (abs_add_le _ _).trans ((add_le_add h3 h2).trans_eq ?_)
      ring

/-- Finite Cauchy–Schwarz inequality for `dotProduct` on `Fin k → ℝ` via Lagrange's identity. -/
theorem dotProduct_sq_le_mul {k : Nat} (w z : Fin k → ℝ) :
    (w ⬝ᵥ z) ^ 2 ≤ (w ⬝ᵥ w) * (z ⬝ᵥ z) := by
  have hnn : 0 ≤ ∑ i : Fin k, ∑ j : Fin k, (w i * z j - w j * z i) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsum_sq : ∀ f g : Fin k → ℝ,
      ∑ i : Fin k, ∑ j : Fin k, (f i * g j) ^ 2 = (∑ i, f i * f i) * (∑ j, g j * g j) := by
    intro f g
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hid : ∑ i : Fin k, ∑ j : Fin k, (w i * z j - w j * z i) ^ 2 =
      2 * ((w ⬝ᵥ w) * (z ⬝ᵥ z) - (w ⬝ᵥ z) ^ 2) := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, dotProduct]
    have hB : ∑ i : Fin k, ∑ j : Fin k, (w j * z i) ^ 2 =
        (∑ i : Fin k, w i * w i) * (∑ j : Fin k, z j * z j) := by
      rw [Finset.sum_comm]
      exact hsum_sq w z
    have hC : ∑ i : Fin k, ∑ j : Fin k, 2 * (w i * z j) * (w j * z i) =
        2 * (∑ i : Fin k, w i * z i) ^ 2 := by
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hsum_sq w z, hB, hC]
    ring
  rw [hid] at hnn
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hnn zero_lt_two)

/-- Finite Cauchy–Schwarz inequality for arbitrary `Fintype` functions `a b : ι → ℝ`. -/
theorem fintype_sum_mul_sq_le {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    (∑ i : ι, a i * b i) ^ 2 ≤ (∑ i : ι, a i ^ 2) * (∑ i : ι, b i ^ 2) := by
  let e := Fintype.equivFin ι
  have h := dotProduct_sq_le_mul (fun k => a (e.symm k)) (fun k => b (e.symm k))
  have ha : ∑ k : Fin (Fintype.card ι), a (e.symm k) * a (e.symm k) = ∑ i : ι, a i ^ 2 := by
    rw [Equiv.sum_comp e.symm (fun i => a i * a i)]
    exact Finset.sum_congr rfl fun i _ => (sq (a i)).symm
  have hb : ∑ k : Fin (Fintype.card ι), b (e.symm k) * b (e.symm k) = ∑ i : ι, b i ^ 2 := by
    rw [Equiv.sum_comp e.symm (fun i => b i * b i)]
    exact Finset.sum_congr rfl fun i _ => (sq (b i)).symm
  have hab : ∑ k : Fin (Fintype.card ι), a (e.symm k) * b (e.symm k) = ∑ i : ι, a i * b i :=
    Equiv.sum_comp e.symm (fun i => a i * b i)
  simpa only [dotProduct, ha, hb, hab] using h

/-- Positive-definiteness of `w ↦ w ⬝ᵥ w` on nonzero vectors in `Fin k → ℝ`. -/
theorem dotProduct_self_pos_of_ne_zero {k : Nat} {w : Fin k → ℝ} (hw : w ≠ 0) :
    0 < w ⬝ᵥ w := by
  have hex : ∃ i, w i ≠ 0 := by
    by_contra hnone
    exact hw (funext fun i => not_not.mp fun hne => hnone ⟨i, hne⟩)
  obtain ⟨i0, hi0⟩ := hex
  exact (mul_self_pos.mpr hi0).trans_le
    (Finset.single_le_sum (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i0))

private theorem dotProduct_mulVec_left {k : Nat} (A : Matrix (Fin k) (Fin k) ℝ)
    (u v : Fin k → ℝ) : (A *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (Aᵀ *ᵥ v) := by
  simp only [dotProduct, mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem dotProduct_mulVec_right {k : Nat} (A : Matrix (Fin k) (Fin k) ℝ)
    (u v : Fin k → ℝ) : u ⬝ᵥ (A *ᵥ v) = (Aᵀ *ᵥ u) ⬝ᵥ v := by
  rw [dotProduct_comm, dotProduct_mulVec_left, dotProduct_comm]

private theorem mulVec_vecMulVec_dot {k : Nat} (z w : Fin k → ℝ) :
    Matrix.vecMulVec z z *ᵥ w = (z ⬝ᵥ w) • z := by
  ext i
  simp only [mulVec, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => (mul_assoc (z i) (z j) (w j)).trans (mul_comm (z i) _)

private theorem posSemidef_of_dotProduct_nonneg {k : Nat} {P : Matrix (Fin k) (Fin k) ℝ}
    (hHerm : P.IsHermitian) (h : ∀ z : Fin k → ℝ, 0 ≤ z ⬝ᵥ (P *ᵥ z)) : P.PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun z => by
    simpa [star_trivial] using h z

private theorem posSemidef_dotProduct_nonneg {k : Nat} {P : Matrix (Fin k) (Fin k) ℝ}
    (hP : P.PosSemidef) (z : Fin k → ℝ) : 0 ≤ z ⬝ᵥ (P *ᵥ z) := by
  simpa [star_trivial] using hP.dotProduct_mulVec_nonneg z

private theorem posDef_of_dotProduct_pos {k : Nat} {P : Matrix (Fin k) (Fin k) ℝ}
    (hHerm : P.IsHermitian) (h : ∀ z : Fin k → ℝ, z ≠ 0 → 0 < z ⬝ᵥ (P *ᵥ z)) : P.PosDef :=
  Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hHerm, fun z hz => by
    simpa [star_trivial] using h z hz⟩

private theorem real_prod_le_prod {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi]
      have hfi : 0 ≤ f i := hf i (Finset.mem_insert_self i s)
      exact mul_le_mul (hfg i (Finset.mem_insert_self i s))
        (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
          (fun j hj => hfg j (Finset.mem_insert_of_mem hj)))
        (Finset.prod_nonneg fun j hj => hf j (Finset.mem_insert_of_mem hj))
        (hfi.trans (hfg i (Finset.mem_insert_self i s)))

/-- Sylvester rank-1 determinant update: `(1 + t • vecMulVec z z).det = 1 + t * (z ⬝ᵥ z)`. -/
theorem det_one_add_smul_vecMulVec {k : Nat} (t : ℝ) (z : Fin k → ℝ) :
    ((1 : Matrix (Fin k) (Fin k) ℝ) + t • Matrix.vecMulVec z z).det = 1 + t * (z ⬝ᵥ z) := by
  cases k with
  | zero =>
      simp [dotProduct]
  | succ k' =>
      have hev : (Polynomial.evalRingHom (1 : ℝ)) (Matrix.vecMulVec ((-t) • z) z).charmatrix.det =
          ((1 : Matrix (Fin (k' + 1)) (Fin (k' + 1)) ℝ) + t • Matrix.vecMulVec z z).det := by
        rw [RingHom.map_det]
        congr 1
        ext i j
        dsimp only [Matrix.charmatrix, Matrix.scalar_apply]
        by_cases hij : i = j <;> simp [hij, Matrix.vecMulVec_apply]
      have hev' : (Matrix.vecMulVec ((-t) • z) z).charpoly.eval (1 : ℝ) =
          ((1 : Matrix (Fin (k' + 1)) (Fin (k' + 1)) ℝ) + t • Matrix.vecMulVec z z).det := by
        simpa [Matrix.charpoly, Polynomial.coe_evalRingHom] using hev
      rw [← hev', Matrix.charpoly_vecMulVec]
      simp [smul_eq_mul]

/-- Rank-1 update `1 + t • vecMulVec z z` is positive definite whenever `|t| * (z ⬝ᵥ z) < 1`. -/
theorem posDef_one_add_smul_vecMulVec {k : Nat} {t : ℝ} {z : Fin k → ℝ}
    (ht : |t| * (z ⬝ᵥ z) < 1) :
    ((1 : Matrix (Fin k) (Fin k) ℝ) + t • Matrix.vecMulVec z z).PosDef := by
  have hherm : ((1 : Matrix (Fin k) (Fin k) ℝ) + t • Matrix.vecMulVec z z).IsHermitian := by
    ext i j
    simp [Matrix.one_apply, Matrix.vecMulVec_apply, eq_comm, mul_comm]
  refine posDef_of_dotProduct_pos hherm fun w hw => ?_
  have hww : 0 < w ⬝ᵥ w := dotProduct_self_pos_of_ne_zero hw
  have hcs : (w ⬝ᵥ z) ^ 2 ≤ (w ⬝ᵥ w) * (z ⬝ᵥ z) := dotProduct_sq_le_mul w z
  have hquad : w ⬝ᵥ (((1 : Matrix (Fin k) (Fin k) ℝ) + t • Matrix.vecMulVec z z) *ᵥ w) =
      (w ⬝ᵥ w) + t * (w ⬝ᵥ z) ^ 2 := by
    simp only [add_mulVec, one_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
      mulVec_vecMulVec_dot]
    rw [dotProduct_comm z w, sq]
  rw [hquad]
  have h1 : |t * (w ⬝ᵥ z) ^ 2| ≤ |t| * ((w ⬝ᵥ w) * (z ⬝ᵥ z)) := by
    rw [abs_mul, abs_sq]
    exact mul_le_mul_of_nonneg_left (by simpa [sq] using hcs) (abs_nonneg t)
  have hneg : -(|t| * ((w ⬝ᵥ w) * (z ⬝ᵥ z))) ≤ t * (w ⬝ᵥ z) ^ 2 := (abs_le.mp h1).1
  have hrem : 0 < (w ⬝ᵥ w) * (1 - |t| * (z ⬝ᵥ z)) := mul_pos hww (sub_pos.mpr ht)
  linarith

/-- Symmetric positive-definite square-root factor `S` of a positive-definite real matrix `P`:
`S.IsHermitian`, `S * S = P`, `S.det ≠ 0`, and `∀ u, (S *ᵥ u) ⬝ᵥ (S *ᵥ u) = u ⬝ᵥ (P *ᵥ u)`. -/
theorem hermitian_sqrt_factor {k : Nat} {P : Matrix (Fin k) (Fin k) ℝ} (hP : P.PosDef) :
    ∃ S : Matrix (Fin k) (Fin k) ℝ, S.IsHermitian ∧ S * S = P ∧ S.det ≠ 0 ∧
      ∀ u : Fin k → ℝ, (S *ᵥ u) ⬝ᵥ (S *ᵥ u) = u ⬝ᵥ (P *ᵥ u) := by
  let U : Matrix (Fin k) (Fin k) ℝ := hP.isHermitian.eigenvectorUnitary
  let dSqrt : Fin k → ℝ := fun i => Real.sqrt (hP.isHermitian.eigenvalues i)
  let S : Matrix (Fin k) (Fin k) ℝ := U * Matrix.diagonal dSqrt * Uᵀ
  have hUU : Uᵀ * U = 1 := by
    simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hP.isHermitian.eigenvectorUnitary
  have hHerm : S.IsHermitian := by
    dsimp only [S]
    rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_eq_transpose_of_trivial, conjTranspose_eq_transpose_of_trivial,
      conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hSq : S * S = P := by
    have hspec : P = U * Matrix.diagonal hP.isHermitian.eigenvalues * Uᵀ := by
      simpa [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
        conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id] using
        hP.isHermitian.spectral_theorem
    have hDD : Matrix.diagonal dSqrt * Matrix.diagonal dSqrt =
        Matrix.diagonal hP.isHermitian.eigenvalues := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij; simp [dSqrt, Real.mul_self_sqrt (hP.eigenvalues_pos i).le]
      · simp [hij]
    calc
      S * S = U * (Matrix.diagonal dSqrt * (Uᵀ * U) * Matrix.diagonal dSqrt) * Uᵀ := by
          simp only [S, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal dSqrt * Matrix.diagonal dSqrt) * Uᵀ := by
          rw [hUU, Matrix.mul_one]
      _ = U * Matrix.diagonal hP.isHermitian.eigenvalues * Uᵀ := by rw [hDD]
      _ = P := hspec.symm
  have hPdet_pos : 0 < P.det := by
    rw [hP.isHermitian.det_eq_prod_eigenvalues]
    exact Finset.prod_pos fun i _ => by simpa using hP.eigenvalues_pos i
  have hSdet : S.det ≠ 0 := fun h0 =>
    hPdet_pos.ne' (by rw [← hSq, Matrix.det_mul, h0, zero_mul])
  have hST : Sᵀ = S := by simpa [conjTranspose_eq_transpose_of_trivial] using hHerm.eq
  have hnorm : ∀ u : Fin k → ℝ, (S *ᵥ u) ⬝ᵥ (S *ᵥ u) = u ⬝ᵥ (P *ᵥ u) := fun u => by
    rw [dotProduct_mulVec_left S u (S *ᵥ u), hST, mulVec_mulVec, hSq]
  exact ⟨S, hHerm, hSq, hSdet, hnorm⟩

/-! ## Section 2: Forster's Radial Isotropy Theorem via Potential Minimization -/

private def unitTraceHermPSD (k : Nat) : Set (Matrix (Fin k) (Fin k) ℝ) :=
  {P | P.IsHermitian ∧ P.PosSemidef ∧ P.trace = 1}

private def boundedMinEigSet (k : Nat) (r : ℝ) : Set (Matrix (Fin k) (Fin k) ℝ) :=
  {P ∈ unitTraceHermPSD k | ∀ z : Fin k → ℝ, r * (z ⬝ᵥ z) ≤ z ⬝ᵥ (P *ᵥ z)}

section
open Classical

private noncomputable def forsterPotential {X : Type*} (S₀ : Finset X) (k : Nat)
    (U : X → Fin k → ℝ) (P : Matrix (Fin k) (Fin k) ℝ) : ℝ :=
  (∏ x ∈ S₀, (U x ⬝ᵥ (P *ᵥ U x)) ^ k) / P.det ^ S₀.card

private theorem unitTraceHermPSD_entries_bounded {k : Nat} {P : Matrix (Fin k) (Fin k) ℝ}
    (hP : P ∈ unitTraceHermPSD k) : ∀ i j : Fin k, P i j ∈ Set.Icc (-1 : ℝ) 1 := by
  rcases hP with ⟨hHerm, hPSD, htr⟩
  have hdiag_nn : ∀ i : Fin k, 0 ≤ P i i := fun i => by
    simpa [dotProduct, mulVec, Pi.single_apply] using
      posSemidef_dotProduct_nonneg hPSD (Pi.single i (1 : ℝ))
  have hdiag_le : ∀ i : Fin k, P i i ≤ 1 := fun i =>
    (Finset.single_le_sum (fun j _ => hdiag_nn j) (Finset.mem_univ i)).trans_eq htr
  intro i j
  by_cases hij : i = j
  · subst hij; exact ⟨by linarith [hdiag_nn i], hdiag_le i⟩
  · have hsym : P j i = P i j :=
      (congrArg (fun M : Matrix (Fin k) (Fin k) ℝ => M j i) hHerm.eq).symm
    have hquad : ∀ s : ℝ, 0 ≤ P i i + s ^ 2 * P j j + 2 * s * P i j := fun s => by
      have h0 := posSemidef_dotProduct_nonneg hPSD (Pi.single i (1 : ℝ) + s • Pi.single j (1 : ℝ))
      have hcalc : (Pi.single i (1 : ℝ) + s • Pi.single j (1 : ℝ)) ⬝ᵥ
          (P *ᵥ (Pi.single i (1 : ℝ) + s • Pi.single j (1 : ℝ))) =
          P i i + s ^ 2 * P j j + 2 * s * P i j := by
        simp only [dotProduct, mulVec, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
          Finset.sum_add_distrib, mul_add, add_mul, ite_mul, mul_ite, one_mul, mul_one,
          zero_mul, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hsym]
        ring
      linarith
    have h1 := hquad 1
    have h2 := hquad (-1)
    have hd1 := hdiag_le i
    have hd2 := hdiag_le j
    exact ⟨by linarith, by linarith⟩

private theorem unitTraceHermPSD_isCompact (k : Nat) :
    IsCompact (unitTraceHermPSD k) := by
  have hbox : IsCompact ((Set.Icc (-1 : ℝ) 1).matrix : Set (Matrix (Fin k) (Fin k) ℝ)) :=
    IsCompact.matrix isCompact_Icc
  have hsub : unitTraceHermPSD k ⊆ (Set.Icc (-1 : ℝ) 1).matrix :=
    fun P hP i j => unitTraceHermPSD_entries_bounded hP i j
  have h1 : IsClosed {P : Matrix (Fin k) (Fin k) ℝ | P.IsHermitian} := by
    have : {P : Matrix (Fin k) (Fin k) ℝ | P.IsHermitian} =
        ⋂ i : Fin k, ⋂ j : Fin k, {P | P j i = P i j} := by
      ext P
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun h i j => by simpa [Matrix.conjTranspose_apply, star_trivial] using
          (congrArg (fun M : Matrix (Fin k) (Fin k) ℝ => M j i) h).symm,
        fun h => Matrix.ext fun i j => by
          simpa [Matrix.conjTranspose_apply, star_trivial] using (h j i).symm⟩
    rw [this]
    refine isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_eq (continuous_id.matrix_elem j i) (continuous_id.matrix_elem i j)
  have h2 : IsClosed {P : Matrix (Fin k) (Fin k) ℝ | P.PosSemidef} := by
    have : {P : Matrix (Fin k) (Fin k) ℝ | P.PosSemidef} =
        {P | P.IsHermitian} ∩ ⋂ z : Fin k → ℝ, {P | 0 ≤ z ⬝ᵥ (P *ᵥ z)} := by
      ext P
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun h => ⟨h.1, posSemidef_dotProduct_nonneg h⟩,
        fun h => posSemidef_of_dotProduct_nonneg h.1 h.2⟩
    rw [this]
    exact h1.inter (isClosed_iInter fun z => isClosed_le continuous_const
      (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)))
  have h3 : IsClosed {P : Matrix (Fin k) (Fin k) ℝ | P.trace = 1} :=
    isClosed_eq continuous_id.matrix_trace continuous_const
  exact hbox.of_isClosed_subset (h1.inter (h2.inter h3)) hsub

private theorem boundedMinEigSet_isCompact (k : Nat) (r : ℝ) :
    IsCompact (boundedMinEigSet k r) := by
  have hclosed : IsClosed {P : Matrix (Fin k) (Fin k) ℝ |
      ∀ z : Fin k → ℝ, r * (z ⬝ᵥ z) ≤ z ⬝ᵥ (P *ᵥ z)} := by
    have : {P : Matrix (Fin k) (Fin k) ℝ | ∀ z : Fin k → ℝ, r * (z ⬝ᵥ z) ≤ z ⬝ᵥ (P *ᵥ z)} =
        ⋂ z : Fin k → ℝ, {P | r * (z ⬝ᵥ z) ≤ z ⬝ᵥ (P *ᵥ z)} := by
      ext P; simp
    rw [this]
    exact isClosed_iInter fun z => isClosed_le continuous_const
      (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const))
  exact (unitTraceHermPSD_isCompact k).inter_right hclosed

private theorem one_div_card_mem_boundedMinEigSet {k : Nat} (hk : 1 ≤ k) :
    ((1 / (k : ℝ)) • (1 : Matrix (Fin k) (Fin k) ℝ)) ∈ boundedMinEigSet k (1 / (k : ℝ)) := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hHerm : ((1 / (k : ℝ)) • (1 : Matrix (Fin k) (Fin k) ℝ)).IsHermitian := by
    ext i j
    by_cases hij : i = j <;> simp [hij, eq_comm]
  have hPSD : ((1 / (k : ℝ)) • (1 : Matrix (Fin k) (Fin k) ℝ)).PosSemidef := by
    refine posSemidef_of_dotProduct_nonneg hHerm fun z => ?_
    simp only [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg (one_div_nonneg.mpr hkpos.le) (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  refine ⟨⟨hHerm, hPSD, ?_⟩, fun z => ?_⟩
  · simp [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, ne_of_gt hkpos]
  · simp [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]

private theorem forsterPotential_smul {X : Type*} (S₀ : Finset X) (k : Nat) (U : X → Fin k → ℝ)
    {P : Matrix (Fin k) (Fin k) ℝ} {c : ℝ} (hc : 0 < c) :
    forsterPotential S₀ k U (c • P) = forsterPotential S₀ k U P := by
  have hnum : (∏ x ∈ S₀, (U x ⬝ᵥ ((c • P) *ᵥ U x)) ^ k) =
      c ^ (k * S₀.card) * ∏ x ∈ S₀, (U x ⬝ᵥ (P *ᵥ U x)) ^ k := by
    have hterm : ∀ x ∈ S₀, (U x ⬝ᵥ ((c • P) *ᵥ U x)) ^ k =
        c ^ k * (U x ⬝ᵥ (P *ᵥ U x)) ^ k := fun x _ => by
      simp [smul_mulVec, dotProduct_smul, smul_eq_mul, mul_pow]
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const, ← pow_mul]
  have hden : (c • P).det ^ S₀.card = c ^ (k * S₀.card) * P.det ^ S₀.card := by
    rw [Matrix.det_smul, Fintype.card_fin, mul_pow, ← pow_mul]
  dsimp only [forsterPotential]
  rw [hnum, hden, mul_div_mul_left _ _ (pow_ne_zero _ (ne_of_gt hc))]

private theorem forsterPotential_continuousOn {X : Type*} (S₀ : Finset X) (k : Nat)
    (U : X → Fin k → ℝ) {r : ℝ} (hr : 0 < r) :
    ContinuousOn (forsterPotential S₀ k U) (boundedMinEigSet k r) := by
  refine ContinuousOn.div ?_ (continuous_id.matrix_det.pow S₀.card).continuousOn fun P hP => ?_
  · refine (continuous_finsetProd _ fun x _ =>
      (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)).pow k).continuousOn
  · have hP_pos : P.PosDef := posDef_of_dotProduct_pos hP.1.1 fun w hw =>
      (mul_pos hr (dotProduct_self_pos_of_ne_zero hw)).trans_le (hP.2 w)
    have hdet : 0 < P.det := by
      rw [hP_pos.isHermitian.det_eq_prod_eigenvalues]
      exact Finset.prod_pos fun i _ => by simpa using hP_pos.eigenvalues_pos i
    exact pow_ne_zero _ (ne_of_gt hdet)

private theorem quadForm_spectral_expansion {k : Nat} {P : Matrix (Fin k) (Fin k) ℝ}
    (hHerm : P.IsHermitian) (u : Fin k → ℝ) :
    u ⬝ᵥ (P *ᵥ u) = ∑ j : Fin k, hHerm.eigenvalues j * (u ⬝ᵥ ⇑(hHerm.eigenvectorBasis j)) ^ 2 := by
  let U : Matrix (Fin k) (Fin k) ℝ := hHerm.eigenvectorUnitary
  have hspec : P = U * (Matrix.diagonal hHerm.eigenvalues * Uᵀ) := by
    simpa [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Matrix.mul_assoc] using
      hHerm.spectral_theorem
  have hUT : ∀ j : Fin k, (Uᵀ *ᵥ u) j = u ⬝ᵥ ⇑(hHerm.eigenvectorBasis j) := fun j => by
    simp only [U, mulVec, dotProduct, transpose_apply, hHerm.eigenvectorUnitary_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  calc
    u ⬝ᵥ (P *ᵥ u) = u ⬝ᵥ (U *ᵥ (Matrix.diagonal hHerm.eigenvalues *ᵥ (Uᵀ *ᵥ u))) := by
        conv_lhs => rw [hspec]
        simp only [mulVec_mulVec]
    _ = (Uᵀ *ᵥ u) ⬝ᵥ (Matrix.diagonal hHerm.eigenvalues *ᵥ (Uᵀ *ᵥ u)) :=
        dotProduct_mulVec_right U u _
    _ = ∑ j : Fin k, (Uᵀ *ᵥ u) j * (hHerm.eigenvalues j * (Uᵀ *ᵥ u) j) := by
        simp [dotProduct, Matrix.mulVec_diagonal]
    _ = ∑ j : Fin k, hHerm.eigenvalues j * (u ⬝ᵥ ⇑(hHerm.eigenvectorBasis j)) ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hUT j, sq, mul_left_comm]

private theorem basis_orthonormal_parseval {k : Nat} (w : Fin k → Fin k → ℝ)
    (horth : ∀ i j : Fin k, w i ⬝ᵥ w j = if i = j then 1 else 0) :
    (∀ u : Fin k → ℝ, ∑ i : Fin k, (u ⬝ᵥ w i) ^ 2 = u ⬝ᵥ u) ∧
      (∀ u : Fin k → ℝ, u = ∑ i : Fin k, (u ⬝ᵥ w i) • w i) ∧
      LinearIndependent ℝ w := by
  let W : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => w i j
  have hWWT : W * Wᵀ = 1 := by
    ext i j
    simp only [W, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Matrix.one_apply]
    exact horth i j
  have hWTW : Wᵀ * W = 1 := _root_.mul_eq_one_comm.mp hWWT
  have hpar : ∀ u : Fin k → ℝ, ∑ i : Fin k, (u ⬝ᵥ w i) ^ 2 = u ⬝ᵥ u := fun u => by
    have hWu : ∀ i : Fin k, (W *ᵥ u) i = u ⬝ᵥ w i := fun i => by
      simp only [W, mulVec, dotProduct, Matrix.of_apply]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    calc
      ∑ i : Fin k, (u ⬝ᵥ w i) ^ 2 = (W *ᵥ u) ⬝ᵥ (W *ᵥ u) := by
          simp only [dotProduct]
          exact Finset.sum_congr rfl fun i _ => by rw [hWu i, sq]; rfl
      _ = u ⬝ᵥ (Wᵀ *ᵥ (W *ᵥ u)) := dotProduct_mulVec_left W u (W *ᵥ u)
      _ = u ⬝ᵥ u := by rw [mulVec_mulVec, hWTW, one_mulVec]
  have hrep : ∀ u : Fin k → ℝ, u = ∑ i : Fin k, (u ⬝ᵥ w i) • w i := fun u => by
    have hdiff : ∀ j : Fin k, (u - ∑ i : Fin k, (u ⬝ᵥ w i) • w i) ⬝ᵥ w j = 0 := fun j => by
      rw [sub_dotProduct, sum_dotProduct]
      have hterm : ∑ i : Fin k, ((u ⬝ᵥ w i) • w i) ⬝ᵥ w j = u ⬝ᵥ w j := by
        simp only [smul_dotProduct, smul_eq_mul]
        rw [Finset.sum_eq_single j]
        · rw [horth j j]; simp
        · intro i _ hne; rw [horth i j]; simp [hne]
        · intro hnot; exact absurd (Finset.mem_univ j) hnot
      rw [hterm, sub_self]
    have hzero : (u - ∑ i : Fin k, (u ⬝ᵥ w i) • w i) ⬝ᵥ (u - ∑ i : Fin k, (u ⬝ᵥ w i) • w i) = 0 := by
      rw [← hpar]; simp [hdiff]
    by_contra hne
    exact (dotProduct_self_pos_of_ne_zero (sub_ne_zero.mpr hne)).ne' hzero
  have hlin : LinearIndependent ℝ w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hd := congrArg (fun v : Fin k → ℝ => v ⬝ᵥ w j) hc
    simp only [sum_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct] at hd
    have hsingle : ∑ i : Fin k, c i * (w i ⬝ᵥ w j) = c j := by
      rw [Finset.sum_eq_single j]
      · rw [horth j j]; simp
      · intro i _ hne; rw [horth i j]; simp [hne]
      · intro hnot; exact absurd (Finset.mem_univ j) hnot
    exact hsingle.symm.trans hd
  exact ⟨hpar, hrep, hlin⟩

private theorem fin_filter_le_card (k : Nat) (r : Fin (k - 1)) :
    (Finset.univ.filter (fun j : Fin k => j.1 ≤ r.1)).card = r.1 + 1 := by
  have hr : r.1 + 1 ≤ k := by have := r.isLt; omega
  rw [← Finset.card_range (r.1 + 1)]
  refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2)
  · intro _ _ _ _ heq
    exact Fin.ext heq
  · intro a ha
    have ha_lt : a < r.1 + 1 := Finset.mem_range.mp ha
    exact ⟨⟨a, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp ha_lt⟩, rfl⟩

private noncomputable def ratioNat {k : Nat} (lam : Fin k → ℝ) (i : Nat) : ℝ :=
  if h : i + 1 < k then lam ⟨i, Nat.lt_of_succ_lt h⟩ / lam ⟨i + 1, h⟩ else 1

private theorem prod_telescoping_ico_add {k : Nat} (lam : Fin k → ℝ) (hpos : ∀ j, 0 < lam j)
    (a d : Nat) (had : a + d < k) :
    ∏ i ∈ Finset.Ico a (a + d), ratioNat lam i = lam ⟨a, by omega⟩ / lam ⟨a + d, had⟩ := by
  induction d with
  | zero => simp [div_self (ne_of_gt (hpos _))]
  | succ d ih =>
      conv_lhs => rw [← add_assoc, Finset.prod_Ico_succ_top (Nat.le_add_right a d)]
      rw [ih (by omega)]
      simp only [ratioNat, show a + d + 1 < k by omega, ↓reduceDIte]
      exact div_mul_div_cancel₀ (ne_of_gt (hpos _))

private theorem prod_telescoping_ico {k : Nat} (lam : Fin k → ℝ) (hpos : ∀ j, 0 < lam j)
    {a b : Nat} (hab : a ≤ b) (hb : b < k) :
    ∏ i ∈ Finset.Ico a b, ratioNat lam i = lam ⟨a, by omega⟩ / lam ⟨b, hb⟩ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  exact prod_telescoping_ico_add lam hpos a d hb

private theorem prod_pow_telescoping {k : Nat} (hk : 2 ≤ k) (lam : Fin k → ℝ)
    (hpos : ∀ j, 0 < lam j) {Y : Type*} (T : Finset Y) (f : Y → Fin k) (c : Nat) :
    let last : Fin k := ⟨k - 1, by omega⟩
    let q : Fin (k - 1) → ℝ := fun r => lam ⟨r.1, by omega⟩ / lam ⟨r.1 + 1, by omega⟩
    ∏ y ∈ T, lam (f y) ^ c =
      lam last ^ (c * T.card) *
        ∏ r : Fin (k - 1), q r ^ (c * (T.filter (fun y => (f y).1 ≤ r.1)).card) := by
  intro last q
  have htel : ∀ j : Fin k, lam j = lam last * ∏ r : Fin (k - 1), (if j.1 ≤ r.1 then q r else 1) := by
    intro j
    have hfilt : (∏ r : Fin (k - 1), (if j.1 ≤ r.1 then q r else 1)) =
        ∏ r ∈ Finset.univ.filter (fun r : Fin (k - 1) => j.1 ≤ r.1), q r := by
      rw [← Finset.prod_filter]
    have hico : (∏ r ∈ Finset.univ.filter (fun r : Fin (k - 1) => j.1 ≤ r.1), q r) =
        ∏ i ∈ Finset.Ico j.1 (k - 1), ratioNat lam i := by
      refine Finset.prod_bij (fun r _ => r.1) ?_ ?_ ?_ ?_
      · intro r hr; exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hr).2, r.isLt⟩
      · intro _ _ _ _ heq; exact Fin.ext heq
      · intro i hi
        obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hi
        exact ⟨⟨i, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩
      · intro r _
        have hr_lt : r.1 + 1 < k := by have := r.isLt; omega
        simp [q, ratioNat, hr_lt]
    rw [hfilt, hico]
    have hj_lt := j.isLt
    have hj : j.1 ≤ k - 1 := by omega
    rw [prod_telescoping_ico lam hpos hj (by omega),
      mul_div_cancel₀ _ (ne_of_gt (hpos _))]
  have hpow : ∀ y ∈ T, lam (f y) ^ c =
      lam last ^ c * ∏ r : Fin (k - 1), (if (f y).1 ≤ r.1 then q r ^ c else 1) := fun y _ => by
    conv_lhs => rw [htel (f y), mul_pow, ← Finset.prod_pow]
    congr 1
    exact Finset.prod_congr rfl fun r _ => by split_ifs <;> simp
  rw [Finset.prod_congr rfl hpow, Finset.prod_mul_distrib, Finset.prod_const,
    ← pow_mul, Finset.prod_comm]
  congr 1
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, ← pow_mul]

private theorem prod_telescoping_ratio_identity {k : Nat} (hk : 2 ≤ k) (lam : Fin k → ℝ)
    (hpos : ∀ j, 0 < lam j) {X : Type*} (S₀ : Finset X) (s : X → Fin k) :
    let q : Fin (k - 1) → ℝ := fun r => lam ⟨r.1, by omega⟩ / lam ⟨r.1 + 1, by omega⟩
    let expt : Fin (k - 1) → Int := fun r =>
      (k : Int) * ((S₀.filter (fun x => (s x).1 ≤ r.1)).card : Int) -
        (S₀.card : Int) * ((r.1 + 1 : Nat) : Int)
    (∏ x ∈ S₀, lam (s x) ^ k) / (∏ j : Fin k, lam j ^ S₀.card) =
      ∏ r : Fin (k - 1), q r ^ (expt r) := by
  intro q expt
  let last : Fin k := ⟨k - 1, by omega⟩
  have hnum := prod_pow_telescoping hk lam hpos S₀ s k
  have hden0 := prod_pow_telescoping hk lam hpos (Finset.univ : Finset (Fin k)) id S₀.card
  simp only [Finset.card_univ, Fintype.card_fin, id_eq] at hden0
  have hden : ∏ j : Fin k, lam j ^ S₀.card =
      lam last ^ (k * S₀.card) * ∏ r : Fin (k - 1), q r ^ (S₀.card * (r.1 + 1)) := by
    rw [hden0, mul_comm S₀.card k]
    congr 1
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [fin_filter_le_card k r]
  have hlam_ne : lam last ^ (k * S₀.card) ≠ 0 := pow_ne_zero _ (ne_of_gt (hpos last))
  rw [hnum, hden, mul_div_mul_left _ _ hlam_ne, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun r _ => ?_
  have hq_ne : q r ≠ 0 := div_ne_zero (ne_of_gt (hpos _)) (ne_of_gt (hpos _))
  dsimp only [expt]
  rw [← zpow_natCast (q r), ← zpow_natCast (q r), ← zpow_sub₀ hq_ne]
  simp

private theorem sorted_eigenvectorBasis_orth {k : Nat} {P : Matrix (Fin k) (Fin k) ℝ}
    (hHerm : P.IsHermitian) (σ : Equiv.Perm (Fin k)) :
    let v : Fin k → Fin k → ℝ := fun j => ⇑(hHerm.eigenvectorBasis (σ j))
    (∀ j₁ j₂ : Fin k, v j₁ ⬝ᵥ v j₂ = if j₁ = j₂ then 1 else 0) ∧
    (∀ j i : Fin k, v j i ∈ Set.Icc (-1 : ℝ) 1) := by
  intro v
  have horth : ∀ j₁ j₂ : Fin k, v j₁ ⬝ᵥ v j₂ = if j₁ = j₂ then 1 else 0 := by
    intro j₁ j₂
    have hbi : ⟪hHerm.eigenvectorBasis (σ j₁), hHerm.eigenvectorBasis (σ j₂)⟫_ℝ =
        if σ j₁ = σ j₂ then 1 else 0 := by
      by_cases hij : σ j₁ = σ j₂
      · simp only [hij, ↓reduceIte]
        rw [real_inner_self_eq_norm_sq, hHerm.eigenvectorBasis.orthonormal.1 (σ j₂), one_pow]
      · simp only [hij, ↓reduceIte]
        exact hHerm.eigenvectorBasis.orthonormal.2 hij
    have hinner : ⟪hHerm.eigenvectorBasis (σ j₁), hHerm.eigenvectorBasis (σ j₂)⟫_ℝ =
        v j₂ ⬝ᵥ v j₁ := by
      simpa [v, star_trivial] using
        EuclideanSpace.inner_eq_star_dotProduct
          (hHerm.eigenvectorBasis (σ j₁)) (hHerm.eigenvectorBasis (σ j₂))
    rw [dotProduct_comm, ← hinner, hbi]
    by_cases hij : j₁ = j₂
    · simp [hij]
    · simp [hij, σ.injective.ne hij]
  refine ⟨horth, fun j i => ?_⟩
  have hsq1 : ∑ a : Fin k, v j a ^ 2 = 1 := by
    simpa [dotProduct, sq] using horth j j
  have hle1 : v j i ^ 2 ≤ 1 :=
    (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans_eq hsq1
  exact abs_le.mp (by rw [← sq_le_one_iff_abs_le_one]; exact hle1)

private theorem forster_boundary_gap_expt_neg {X : Type*} (S₀ : Finset X) {k : Nat} (hk2 : 2 ≤ k)
    (U : X → Fin k → ℝ) (vstar : Fin k → Fin k → ℝ)
    (hrep_star : ∀ u : Fin k → ℝ, u = ∑ j : Fin k, (u ⬝ᵥ vstar j) • vstar j)
    (hlin_star : LinearIndependent ℝ vstar) (s : X → Fin k)
    (hs_gt_zero : ∀ x ∈ S₀, ∀ j : Fin k, (s x).1 < j.1 → U x ⬝ᵥ vstar j = 0)
    (hstab : ∀ W : Submodule ℝ (Fin k → ℝ), ⊥ < W → W < ⊤ →
      ((S₀.filter (fun x => U x ∈ W)).card : ℝ) * (k : ℝ) <
        (S₀.card : ℝ) * (Module.finrank ℝ W : ℝ)) :
    ∀ r : Fin (k - 1),
      (k : Int) * ((S₀.filter (fun x => (s x).1 ≤ r.1)).card : Int) -
        (S₀.card : Int) * ((r.1 + 1 : Nat) : Int) ≤ -1 := by
  intro r
  let subIdx := {j : Fin k // j.1 ≤ r.1}
  let W : Submodule ℝ (Fin k → ℝ) := Submodule.span ℝ (Set.range (fun j : subIdx => vstar j.1))
  have hlin_sub : LinearIndependent ℝ (fun j : subIdx => vstar j.1) :=
    hlin_star.comp Subtype.val Subtype.val_injective
  have hdim_W : Module.finrank ℝ W = r.1 + 1 := by
    rw [finrank_span_eq_card hlin_sub, ← fin_filter_le_card k r]
    refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
    · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩
    · intro _ _ _ _ heq; exact Subtype.ext heq
    · intro j hj; exact ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩
  have hW_bot : ⊥ < W := bot_lt_iff_ne_bot.mpr fun hbot => by
    rw [hbot, finrank_bot] at hdim_W; omega
  have hW_top : W < ⊤ := lt_top_iff_ne_top.mpr fun htop => by
    rw [htop, finrank_top, Module.finrank_fin_fun] at hdim_W
    have := r.isLt; omega
  have hst := hstab W hW_bot hW_top
  rw [hdim_W] at hst
  have hsub_S : S₀.filter (fun x => (s x).1 ≤ r.1) ⊆ S₀.filter (fun x => U x ∈ W) := by
    intro x hx
    obtain ⟨hxS, hsr⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨hxS, ?_⟩
    rw [hrep_star (U x)]
    refine Submodule.sum_mem W fun j _ => ?_
    by_cases hjr : j.1 ≤ r.1
    · exact Submodule.smul_mem W _ (Submodule.subset_span ⟨⟨j, hjr⟩, rfl⟩)
    · rw [hs_gt_zero x hxS j (by omega), zero_smul]
      exact W.zero_mem
  have hcard_le : ((S₀.filter (fun x => (s x).1 ≤ r.1)).card : ℝ) ≤
      ((S₀.filter (fun x => U x ∈ W)).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub_S)
  have hstrictR : (k : ℝ) * ((S₀.filter (fun x => (s x).1 ≤ r.1)).card : ℝ) <
      (S₀.card : ℝ) * ((r.1 + 1 : Nat) : ℝ) := by
    rw [mul_comm (k : ℝ)]
    exact (mul_le_mul_of_nonneg_right hcard_le (Nat.cast_nonneg k)).trans_lt hst
  have hstrictI : (k : Int) * ((S₀.filter (fun x => (s x).1 ≤ r.1)).card : Int) <
      (S₀.card : Int) * ((r.1 + 1 : Nat) : Int) := by exact_mod_cast hstrictR
  omega

private theorem forster_boundary_gap_blowup {X : Type*} (S₀ : Finset X) {k : Nat} (hk_pos : 1 ≤ k)
    (hk2 : 2 ≤ k) (U : X → Fin k → ℝ) {P : Matrix (Fin k) (Fin k) ℝ} (hHerm : P.IsHermitian)
    (hPos : P.PosDef) (σ : Equiv.Perm (Fin k))
    (hmono : Monotone (fun j => hHerm.eigenvalues (σ j)))
    (htr : P.trace = 1) (s : X → Fin k)
    (hexpt_neg : ∀ r : Fin (k - 1),
      (k : Int) * ((S₀.filter (fun x => (s x).1 ≤ r.1)).card : Int) -
        (S₀.card : Int) * ((r.1 + 1 : Nat) : Int) ≤ -1)
    {Cprod : ℝ} (hCprod_pos : 0 < Cprod)
    (hnum_lb : Cprod * (∏ x ∈ S₀, hHerm.eigenvalues (σ (s x)) ^ k) ≤
      ∏ x ∈ S₀, (U x ⬝ᵥ (P *ᵥ U x)) ^ k) :
    Cprod / ((k : ℝ) * hHerm.eigenvalues (σ ⟨0, hk_pos⟩)) ≤ forsterPotential S₀ k U P := by
  let lam : Fin k → ℝ := fun j => hHerm.eigenvalues (σ j)
  have hlam_pos : ∀ j, 0 < lam j := fun j => hPos.eigenvalues_pos _
  have hlam_sum : ∑ j : Fin k, lam j = 1 := by
    rw [Equiv.sum_comp σ hHerm.eigenvalues]
    simpa [htr] using hHerm.trace_eq_sum_eigenvalues.symm
  have hlam_last_ge : 1 / (k : ℝ) ≤ lam ⟨k - 1, by omega⟩ := by
    have hsum_le : ∑ j : Fin k, lam j ≤ ∑ _j : Fin k, lam ⟨k - 1, by omega⟩ :=
      Finset.sum_le_sum fun j _ => hmono (Fin.mk_le_mk.mpr (by omega))
    rw [hlam_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
    exact (div_le_iff₀ (Nat.cast_pos.mpr hk_pos)).mpr (by linarith)
  have hdet_eq : P.det ^ S₀.card = ∏ j : Fin k, lam j ^ S₀.card := by
    rw [hHerm.det_eq_prod_eigenvalues]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    rw [(Equiv.prod_comp σ hHerm.eigenvalues).symm, Finset.prod_pow]
  have hdet_pos : 0 < P.det ^ S₀.card := by
    rw [hdet_eq]; exact Finset.prod_pos fun j _ => pow_pos (hlam_pos j) _
  have htel := prod_telescoping_ratio_identity hk2 lam hlam_pos S₀ s
  let q : Fin (k - 1) → ℝ := fun r => lam ⟨r.1, by omega⟩ / lam ⟨r.1 + 1, by omega⟩
  have hq_inv_lb : ∏ r : Fin (k - 1), (q r)⁻¹ ≤
      ∏ r : Fin (k - 1), q r ^ ((k : Int) * ((S₀.filter (fun x => (s x).1 ≤ r.1)).card : Int) -
        (S₀.card : Int) * ((r.1 + 1 : Nat) : Int)) := by
    refine real_prod_le_prod Finset.univ
      (fun r _ => inv_nonneg.mpr (div_pos (hlam_pos _) (hlam_pos _)).le) fun r _ => ?_
    have hpos_r : 0 < q r := div_pos (hlam_pos _) (hlam_pos _)
    have hle1_r : q r ≤ 1 := (div_le_one (hlam_pos _)).mpr (hmono (Fin.mk_le_mk.mpr (Nat.le_succ r.1)))
    have hinv_ge : 1 ≤ (q r)⁻¹ := (one_le_inv₀ hpos_r).mpr hle1_r
    have he_neg := hexpt_neg r
    let n_pos : Nat := Int.toNat (-((k : Int) * ((S₀.filter (fun x => (s x).1 ≤ r.1)).card : Int) -
      (S₀.card : Int) * ((r.1 + 1 : Nat) : Int)))
    have hn_pos : 1 ≤ n_pos := by omega
    have he_eq : ((k : Int) * ((S₀.filter (fun x => (s x).1 ≤ r.1)).card : Int) -
        (S₀.card : Int) * ((r.1 + 1 : Nat) : Int)) = -(n_pos : Int) := by omega
    rw [he_eq, _root_.zpow_neg, zpow_natCast, ← inv_pow]
    calc (q r)⁻¹ = (q r)⁻¹ ^ 1 := (pow_one _).symm
      _ ≤ (q r)⁻¹ ^ n_pos := pow_le_pow_right₀ hinv_ge hn_pos
  have hprod_inv_q : ∏ r : Fin (k - 1), (q r)⁻¹ = lam ⟨k - 1, by omega⟩ / lam ⟨0, hk_pos⟩ := by
    have hq_eq : ∀ r : Fin (k - 1), (q r)⁻¹ = lam ⟨r.1 + 1, by omega⟩ / lam ⟨r.1, by omega⟩ :=
      fun r => inv_div _ _
    simp_rw [hq_eq]
    have hico : (∏ r : Fin (k - 1), lam ⟨r.1 + 1, by omega⟩ / lam ⟨r.1, by omega⟩) =
        (∏ i ∈ Finset.Ico 0 (k - 1), ratioNat lam i)⁻¹ := by
      rw [← Finset.prod_inv_distrib]
      refine Finset.prod_bij (fun r _ => r.1) ?_ ?_ ?_ ?_
      · intro r _; exact Finset.mem_Ico.mpr ⟨Nat.zero_le _, r.isLt⟩
      · intro _ _ _ _ h; exact Fin.ext h
      · intro i hi; exact ⟨⟨i, (Finset.mem_Ico.mp hi).2⟩, Finset.mem_univ _, rfl⟩
      · intro r _
        have hr_lt : r.1 + 1 < k := by have := r.isLt; omega
        simp [ratioNat, hr_lt, inv_div]
    rw [hico, prod_telescoping_ico lam hlam_pos (Nat.zero_le (k - 1)) (by omega), inv_div]
  have hlb_ratio : 1 / ((k : ℝ) * lam ⟨0, hk_pos⟩) ≤ ∏ r : Fin (k - 1), (q r)⁻¹ := by
    rw [hprod_inv_q]
    calc
      1 / ((k : ℝ) * lam ⟨0, hk_pos⟩) = (1 / (k : ℝ)) * (lam ⟨0, hk_pos⟩)⁻¹ := by
          rw [one_div, mul_inv, one_div]
      _ ≤ lam ⟨k - 1, by omega⟩ * (lam ⟨0, hk_pos⟩)⁻¹ :=
          mul_le_mul_of_nonneg_right hlam_last_ge (inv_nonneg.mpr (hlam_pos ⟨0, hk_pos⟩).le)
      _ = lam ⟨k - 1, by omega⟩ / lam ⟨0, hk_pos⟩ := (div_eq_mul_inv _ _).symm
  calc
    Cprod / ((k : ℝ) * lam ⟨0, hk_pos⟩) = Cprod * (1 / ((k : ℝ) * lam ⟨0, hk_pos⟩)) :=
        mul_one_div Cprod _ |>.symm
    _ ≤ Cprod * (∏ r : Fin (k - 1), (q r)⁻¹) := mul_le_mul_of_nonneg_left hlb_ratio hCprod_pos.le
    _ ≤ Cprod * (∏ r : Fin (k - 1), q r ^ ((k : Int) *
          ((S₀.filter (fun x => (s x).1 ≤ r.1)).card : Int) -
            (S₀.card : Int) * ((r.1 + 1 : Nat) : Int))) :=
        mul_le_mul_of_nonneg_left hq_inv_lb hCprod_pos.le
    _ = Cprod * ((∏ x ∈ S₀, lam (s x) ^ k) / (∏ j : Fin k, lam j ^ S₀.card)) := by rw [← htel]
    _ = (Cprod * ∏ x ∈ S₀, lam (s x) ^ k) / P.det ^ S₀.card := by rw [hdet_eq, mul_div_assoc]
    _ ≤ (∏ x ∈ S₀, (U x ⬝ᵥ (P *ᵥ U x)) ^ k) / P.det ^ S₀.card :=
        div_le_div_of_nonneg_right hnum_lb hdet_pos.le

private theorem forster_boundary_gap {X : Type*} (S₀ : Finset X) (_hk : 1 ≤ S₀.card)
    {k : Nat} (hk_pos : 1 ≤ k) (U : X → Fin k → ℝ) (hU : ∀ x ∈ S₀, U x ≠ 0)
    (hstab : ∀ W : Submodule ℝ (Fin k → ℝ), ⊥ < W → W < ⊤ →
      ((S₀.filter (fun x => U x ∈ W)).card : ℝ) * (k : ℝ) <
        (S₀.card : ℝ) * (Module.finrank ℝ W : ℝ)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / (k : ℝ) ∧
      ∀ P ∈ unitTraceHermPSD k, P.PosDef →
        forsterPotential S₀ k U P ≤ forsterPotential S₀ k U ((1 / (k : ℝ)) • 1) →
        P ∈ boundedMinEigSet k δ := by
  let M₀ := forsterPotential S₀ k U ((1 / (k : ℝ)) • (1 : Matrix (Fin k) (Fin k) ℝ))
  by_cases hk1 : k = 1
  · subst hk1
    refine ⟨1, zero_lt_one, by simp, fun P hP _ _ => ⟨hP, fun z => ?_⟩⟩
    have htr : P 0 0 = 1 := by simpa [Matrix.trace] using hP.2.2
    have hcalc : z ⬝ᵥ (P *ᵥ z) = (1 : ℝ) * (z ⬝ᵥ z) := by simp [dotProduct, mulVec, htr]
    linarith
  · have hk2 : 2 ≤ k := by omega
    by_contra hno
    push Not at hno
    have hseq : ∀ t : Nat, ∃ P ∈ unitTraceHermPSD k, P.PosDef ∧
        forsterPotential S₀ k U P ≤ M₀ ∧
        ¬ (∀ z : Fin k → ℝ, (1 / ((t + 1 : Nat) : ℝ)) * (z ⬝ᵥ z) ≤ z ⬝ᵥ (P *ᵥ z)) := fun t => by
      have hmin : min (1 / ((t + 1 : Nat) : ℝ)) (1 / (k : ℝ)) > 0 :=
        lt_min (div_pos zero_lt_one (by positivity)) (div_pos zero_lt_one (by positivity))
      obtain ⟨P, hP, hPos, hle, hnot⟩ := hno _ hmin (min_le_right _ _)
      refine ⟨P, hP, hPos, hle, fun hz => hnot ⟨hP, fun z => ?_⟩⟩
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _)
        (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)).trans (hz z)
    choose P hPK hPpos hPpsi hPnot using hseq
    let σ : Nat → Equiv.Perm (Fin k) := fun t => Tuple.sort (hPK t).1.eigenvalues
    let lam : Nat → Fin k → ℝ := fun t j => (hPK t).1.eigenvalues (σ t j)
    let v : Nat → Fin k → Fin k → ℝ := fun t j => ⇑((hPK t).1.eigenvectorBasis (σ t j))
    have hlam_pos : ∀ t j, 0 < lam t j := fun t j => (hPpos t).eigenvalues_pos _
    have hlam_mono : ∀ t, Monotone (lam t) := fun t => Tuple.monotone_sort (hPK t).1.eigenvalues
    have hv_props : ∀ t, (∀ j₁ j₂ : Fin k, v t j₁ ⬝ᵥ v t j₂ = if j₁ = j₂ then 1 else 0) ∧
        (∀ j i : Fin k, v t j i ∈ Set.Icc (-1 : ℝ) 1) :=
      fun t => sorted_eigenvectorBasis_orth (hPK t).1 (σ t)
    have hlam0_lt : ∀ t, lam t ⟨0, hk_pos⟩ < 1 / ((t + 1 : Nat) : ℝ) := fun t => by
      by_contra hge
      push Not at hge
      apply hPnot t
      intro z
      rw [quadForm_spectral_expansion (hPK t).1 z]
      have hcomp : ∑ j : Fin k, (hPK t).1.eigenvalues j *
            (z ⬝ᵥ ⇑((hPK t).1.eigenvectorBasis j)) ^ 2 =
          ∑ j : Fin k, lam t j * (z ⬝ᵥ v t j) ^ 2 :=
        (Equiv.sum_comp (σ t) _).symm
      rw [hcomp]
      have hparseval : ∑ j : Fin k, (z ⬝ᵥ v t j) ^ 2 = z ⬝ᵥ z :=
        (basis_orthonormal_parseval (v t) (hv_props t).1).1 z
      calc
        (1 / ((t + 1 : Nat) : ℝ)) * (z ⬝ᵥ z)
            = ∑ j : Fin k, (1 / ((t + 1 : Nat) : ℝ)) * (z ⬝ᵥ v t j) ^ 2 := by
              rw [← Finset.mul_sum, hparseval]
        _ ≤ ∑ j : Fin k, lam t j * (z ⬝ᵥ v t j) ^ 2 :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
                (hge.trans (hlam_mono t (Fin.mk_le_mk.mpr (Nat.zero_le j.1)))) (sq_nonneg _)
    let state : Nat → Fin k → Fin k → Set.Icc (-1 : ℝ) 1 :=
      fun t j i => ⟨v t j i, (hv_props t).2 j i⟩
    obtain ⟨limState, φ, hφ_mono, hφ_lim⟩ := CompactSpace.tendsto_subseq state
    let vstar : Fin k → Fin k → ℝ := fun j i => (limState j i).1
    have hv_tend : ∀ j i, Tendsto (fun t => v (φ t) j i) atTop (𝓝 (vstar j i)) := fun j i =>
      continuous_subtype_val.continuousAt.tendsto.comp
        (((continuous_apply i).comp (continuous_apply j)).continuousAt.tendsto.comp hφ_lim)
    have hvstar_orth : ∀ j₁ j₂ : Fin k, vstar j₁ ⬝ᵥ vstar j₂ = if j₁ = j₂ then 1 else 0 := by
      intro j₁ j₂
      have htend_dot : Tendsto (fun t => v (φ t) j₁ ⬝ᵥ v (φ t) j₂) atTop
          (𝓝 (vstar j₁ ⬝ᵥ vstar j₂)) := by
        simp only [dotProduct]
        exact tendsto_finsetSum _ fun i _ => (hv_tend j₁ i).mul (hv_tend j₂ i)
      have hconst : (fun t => v (φ t) j₁ ⬝ᵥ v (φ t) j₂) =
          fun _ => if j₁ = j₂ then (1 : ℝ) else 0 := funext fun t => (hv_props (φ t)).1 j₁ j₂
      rw [hconst] at htend_dot
      exact tendsto_nhds_unique htend_dot tendsto_const_nhds
    obtain ⟨hpar_star, hrep_star, hlin_star⟩ := basis_orthonormal_parseval vstar hvstar_orth
    let nonZeroIdxs : X → Finset (Fin k) := fun x =>
      Finset.univ.filter (fun j : Fin k => U x ⬝ᵥ vstar j ≠ 0)
    have hnz_ne : ∀ x ∈ S₀, (nonZeroIdxs x).Nonempty := fun x hx => by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hzero_all : ∀ j : Fin k, U x ⬝ᵥ vstar j = 0 := fun j => by
        by_contra hnz
        have hmem : j ∈ nonZeroIdxs x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩
        rw [hempty] at hmem; cases hmem
      have hnorm0 : U x ⬝ᵥ U x = 0 := by rw [← hpar_star (U x)]; simp [hzero_all]
      exact (dotProduct_self_pos_of_ne_zero (hU x hx)).ne' hnorm0
    let s : X → Fin k := fun x =>
      if h : (nonZeroIdxs x).Nonempty then (nonZeroIdxs x).max' h else ⟨0, hk_pos⟩
    have hs_mem : ∀ x ∈ S₀, U x ⬝ᵥ vstar (s x) ≠ 0 := fun x hx => by
      simp only [s, hnz_ne x hx, ↓reduceDIte]
      exact (Finset.mem_filter.mp (Finset.max'_mem (nonZeroIdxs x) (hnz_ne x hx))).2
    have hs_gt_zero : ∀ x ∈ S₀, ∀ j : Fin k, (s x).1 < j.1 → U x ⬝ᵥ vstar j = 0 := by
      intro x hx j hj
      by_contra hnz
      have hle : j ≤ (nonZeroIdxs x).max' (hnz_ne x hx) :=
        Finset.le_max' _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩)
      have hs_eq : s x = (nonZeroIdxs x).max' (hnz_ne x hx) := by
        simp only [s, hnz_ne x hx, ↓reduceDIte]
      rw [← hs_eq] at hle
      exact absurd hj (not_lt_of_ge (Fin.le_iff_val_le_val.mp hle))
    have hcoeff_tend : ∀ x ∈ S₀, ∃ T : Nat, ∃ c : ℝ, 0 < c ∧
        ∀ t ≥ T, c ≤ (U x ⬝ᵥ v (φ t) (s x)) ^ 2 := fun x hx => by
      have htend : Tendsto (fun t => (U x ⬝ᵥ v (φ t) (s x)) ^ 2) atTop
          (𝓝 ((U x ⬝ᵥ vstar (s x)) ^ 2)) :=
        (tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul (hv_tend (s x) i)).pow 2
      have hlim_pos : 0 < (U x ⬝ᵥ vstar (s x)) ^ 2 := sq_pos_of_ne_zero (hs_mem x hx)
      have hhalf : (U x ⬝ᵥ vstar (s x)) ^ 2 / 2 < (U x ⬝ᵥ vstar (s x)) ^ 2 := half_lt_self hlim_pos
      obtain ⟨T, hT⟩ := eventually_atTop.mp (htend.eventually (lt_mem_nhds hhalf))
      exact ⟨T, (U x ⬝ᵥ vstar (s x)) ^ 2 / 2, half_pos hlim_pos, fun t ht => (hT t ht).le⟩
    choose Tx cx hcx_pos hcx_le using fun x (hx : x ∈ S₀) => hcoeff_tend x hx
    let Tmax : Nat := S₀.attach.sup (fun x => Tx x.1 x.2)
    let Cprod : ℝ := ∏ x ∈ S₀.attach, (cx x.1 x.2) ^ k
    have hCprod_pos : 0 < Cprod := Finset.prod_pos fun x _ => pow_pos (hcx_pos x.1 x.2) k
    have hexpt_neg := forster_boundary_gap_expt_neg S₀ hk2 U vstar hrep_star hlin_star s
      hs_gt_zero hstab
    have hblow : ∀ t ≥ Tmax,
        Cprod / ((k : ℝ) * lam (φ t) ⟨0, hk_pos⟩) ≤ forsterPotential S₀ k U (P (φ t)) := by
      intro t ht
      have hnum_lb : Cprod * (∏ x ∈ S₀, lam (φ t) (s x) ^ k) ≤
          ∏ x ∈ S₀, (U x ⬝ᵥ (P (φ t) *ᵥ U x)) ^ k := by
        have hterm : ∀ x : {x // x ∈ S₀}, (cx x.1 x.2) ^ k * lam (φ t) (s x.1) ^ k ≤
            (U x.1 ⬝ᵥ (P (φ t) *ᵥ U x.1)) ^ k := fun ⟨x, hx⟩ => by
          have hTmax_ge : Tx x hx ≤ Tmax :=
            Finset.le_sup (f := fun y : {x // x ∈ S₀} => Tx y.1 y.2) (Finset.mem_attach S₀ ⟨x, hx⟩)
          have hlow : cx x hx * lam (φ t) (s x) ≤ U x ⬝ᵥ (P (φ t) *ᵥ U x) := by
            rw [quadForm_spectral_expansion (hPK (φ t)).1 (U x)]
            have hcomp : ∑ j : Fin k, (hPK (φ t)).1.eigenvalues j *
                  (U x ⬝ᵥ ⇑((hPK (φ t)).1.eigenvectorBasis j)) ^ 2 =
                ∑ j : Fin k, lam (φ t) j * (U x ⬝ᵥ v (φ t) j) ^ 2 :=
              (Equiv.sum_comp (σ (φ t)) _).symm
            rw [hcomp]
            have hsingle : lam (φ t) (s x) * (U x ⬝ᵥ v (φ t) (s x)) ^ 2 ≤
                ∑ j : Fin k, lam (φ t) j * (U x ⬝ᵥ v (φ t) j) ^ 2 :=
              Finset.single_le_sum
                (fun j _ => mul_nonneg (hlam_pos (φ t) j).le (sq_nonneg (U x ⬝ᵥ v (φ t) j)))
                (Finset.mem_univ (s x))
            calc
              cx x hx * lam (φ t) (s x) = lam (φ t) (s x) * cx x hx := mul_comm _ _
              _ ≤ lam (φ t) (s x) * (U x ⬝ᵥ v (φ t) (s x)) ^ 2 :=
                  mul_le_mul_of_nonneg_left (hcx_le x hx t (hTmax_ge.trans ht))
                    (hlam_pos (φ t) (s x)).le
              _ ≤ ∑ j : Fin k, lam (φ t) j * (U x ⬝ᵥ v (φ t) j) ^ 2 := hsingle
          rw [← mul_pow]
          exact pow_le_pow_left₀ (mul_nonneg (hcx_pos x hx).le (hlam_pos (φ t) (s x)).le) hlow k
        have hprod := real_prod_le_prod S₀.attach
          (fun x _ => mul_nonneg (pow_nonneg (hcx_pos x.1 x.2).le k)
            (pow_nonneg (hlam_pos (φ t) (s x.1)).le k))
          (fun x _ => hterm x)
        rw [Finset.prod_mul_distrib, Finset.prod_attach S₀ (fun x => lam (φ t) (s x) ^ k),
          Finset.prod_attach S₀ (fun x => (U x ⬝ᵥ (P (φ t) *ᵥ U x)) ^ k)] at hprod
        exact hprod
      exact forster_boundary_gap_blowup S₀ hk_pos hk2 U (hPK (φ t)).1 (hPpos (φ t)) (σ (φ t))
        (hlam_mono (φ t)) (hPK (φ t)).2.2 s hexpt_neg hCprod_pos hnum_lb
    obtain ⟨N, hN⟩ := exists_nat_gt (k * max M₀ 0 / Cprod)
    let t := max Tmax N
    have h1 := hblow t (le_max_left _ _)
    have h2 := hPpsi (φ t)
    have h3 : lam (φ t) ⟨0, hk_pos⟩ < 1 / ((φ t + 1 : Nat) : ℝ) := hlam0_lt (φ t)
    have ht_ge : (N : ℝ) ≤ ((φ t + 1 : Nat) : ℝ) := by
      exact_mod_cast (le_max_right Tmax N).trans (Nat.le_succ_of_le (hφ_mono.id_le t))
    have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
    have hlam_pos0 : 0 < lam (φ t) ⟨0, hk_pos⟩ := hlam_pos (φ t) ⟨0, hk_pos⟩
    have hdiv : ((φ t + 1 : Nat) : ℝ) < 1 / lam (φ t) ⟨0, hk_pos⟩ := by
      rw [lt_div_iff₀ hlam_pos0]
      calc
        ((φ t + 1 : Nat) : ℝ) * lam (φ t) ⟨0, hk_pos⟩
            < ((φ t + 1 : Nat) : ℝ) * (1 / ((φ t + 1 : Nat) : ℝ)) :=
              mul_lt_mul_of_pos_left h3 (by positivity)
        _ = 1 := mul_one_div_cancel (by positivity)
    have hprod_lt :
        Cprod * ((φ t + 1 : Nat) : ℝ) / (k : ℝ) < Cprod / ((k : ℝ) * lam (φ t) ⟨0, hk_pos⟩) := by
      have h1 : Cprod * ((φ t + 1 : Nat) : ℝ) / (k : ℝ) <
          Cprod * (1 / lam (φ t) ⟨0, hk_pos⟩) / (k : ℝ) :=
        div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hdiv hCprod_pos) hkpos
      rwa [mul_one_div, div_div, mul_comm (lam (φ t) ⟨0, hk_pos⟩) (k : ℝ)] at h1
    have hN_gt : M₀ < Cprod * ((φ t + 1 : Nat) : ℝ) / (k : ℝ) := by
      have hmul := mul_lt_mul_of_pos_left (lt_of_lt_of_le hN ht_ge) hCprod_pos
      rw [mul_div_cancel₀ _ (ne_of_gt hCprod_pos)] at hmul
      have hle_M : M₀ * (k : ℝ) ≤ (k : ℝ) * max M₀ 0 := by
        rw [mul_comm (k : ℝ)]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hkpos.le
      rw [lt_div_iff₀ hkpos]
      exact lt_of_le_of_lt hle_M hmul
    linarith

private theorem le_of_quad_perturbation {A B C ε : ℝ} (hε : 0 < ε) (hC : 0 ≤ C)
    (hbound : ∀ t : ℝ, |t| ≤ ε → A * t - C * t ^ 2 ≤ B * t) : A ≤ B := by
  by_contra hlt
  push Not at hlt
  let gap := A - B
  let t := min ε (gap / (2 * (C + 1)))
  have ht_pos : 0 < t := lt_min hε (div_pos (by linarith) (by linarith))
  have ht_abs : |t| ≤ ε := by rw [abs_of_pos ht_pos]; exact min_le_left _ _
  have hd := hbound t ht_abs
  have hc : C * t < gap / 2 := by
    calc
      C * t ≤ C * (gap / (2 * (C + 1))) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC
      _ < (C + 1) * (gap / (2 * (C + 1))) := by
          have : 0 < gap / (2 * (C + 1)) := div_pos (by linarith) (by linarith)
          linarith
      _ = gap / 2 := by field_simp [show C + 1 ≠ 0 by linarith]
  have hmul : gap * t ≤ C * t ^ 2 := by linarith
  have hdiv := (mul_le_mul_iff_of_pos_right ht_pos).mp (by linarith : gap * t ≤ (C * t) * t)
  linarith

private theorem forster_radial_perturbation {X : Type*} (S₀ : Finset X) {k : Nat}
    (U : X → Fin k → ℝ) (Pstar S : Matrix (Fin k) (Fin k) ℝ)
    (hPstar_pos : Pstar.PosDef) (hPstar_lb : ∃ δ : ℝ, 0 < δ ∧
      ∀ w : Fin k → ℝ, δ * (w ⬝ᵥ w) ≤ w ⬝ᵥ (Pstar *ᵥ w))
    (hSherm : S.IsHermitian) (hSS : S * S = Pstar)
    (hSnorm : ∀ u : Fin k → ℝ, (S *ᵥ u) ⬝ᵥ (S *ᵥ u) = u ⬝ᵥ (Pstar *ᵥ u))
    (hw_pos : ∀ x ∈ S₀, 0 < (S *ᵥ U x) ⬝ᵥ (S *ᵥ U x))
    (hglobal : ∀ Q : Matrix (Fin k) (Fin k) ℝ, Q.PosDef →
      forsterPotential S₀ k U Pstar ≤ forsterPotential S₀ k U Q)
    (z : Fin k → ℝ) :
    let a : X → ℝ := fun x => ((S *ᵥ U x) ⬝ᵥ z) ^ 2 / ((S *ᵥ U x) ⬝ᵥ (S *ᵥ U x))
    let zz : ℝ := z ⬝ᵥ z
    let ε : ℝ := min 1 (1 / (2 * (zz + 1)))
    ∀ t : ℝ, |t| ≤ ε → (1 + t * zz) ^ S₀.card ≤ ∏ x ∈ S₀, (1 + t * a x) ^ k := by
  intro a zz ε t ht
  obtain ⟨δ, hδpos, hδlb⟩ := hPstar_lb
  have hST : Sᵀ = S := by simpa [conjTranspose_eq_transpose_of_trivial] using hSherm.eq
  have hzz_nn : 0 ≤ zz := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have htz : |t| * zz < 1 := by
    have ht2 : |t| ≤ 1 / (2 * (zz + 1)) := ht.trans (min_le_right _ _)
    calc
      |t| * zz ≤ (1 / (2 * (zz + 1))) * zz := mul_le_mul_of_nonneg_right ht2 hzz_nn
      _ < 1 := by rw [div_mul_eq_mul_div, div_lt_one (by linarith)]; linarith
  have hM_pos : ((1 : Matrix (Fin k) (Fin k) ℝ) + t • Matrix.vecMulVec z z).PosDef :=
    posDef_one_add_smul_vecMulVec htz
  let Pt : Matrix (Fin k) (Fin k) ℝ := S * (1 + t • Matrix.vecMulVec z z) * S
  have hPt_pos : Pt.PosDef := by
    have hHermPt : Pt.IsHermitian := by
      dsimp only [Pt]
      rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul, hSherm.eq,
        hM_pos.isHermitian.eq, Matrix.mul_assoc]
    refine posDef_of_dotProduct_pos hHermPt fun w hw => ?_
    have hSw_ne : S *ᵥ w ≠ 0 := fun hz => by
      have h0 : w ⬝ᵥ (Pstar *ᵥ w) = 0 := by
        rw [← hSS, ← mulVec_mulVec, hz, mulVec_zero, dotProduct_zero]
      have hpos : 0 < w ⬝ᵥ (Pstar *ᵥ w) :=
        (mul_pos hδpos (dotProduct_self_pos_of_ne_zero hw)).trans_le (hδlb w)
      exact hpos.ne' h0
    have hcalc : w ⬝ᵥ (Pt *ᵥ w) =
        (S *ᵥ w) ⬝ᵥ ((1 + t • Matrix.vecMulVec z z) *ᵥ (S *ᵥ w)) := by
      dsimp only [Pt]
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec_right S w, hST]
    rw [hcalc]
    simpa [star_trivial] using hM_pos.dotProduct_mulVec_pos hSw_ne
  have hPtdet : Pt.det = Pstar.det * (1 + t * zz) := by
    simp only [Pt, Matrix.det_mul, det_one_add_smul_vecMulVec]
    rw [mul_right_comm S.det (1 + t * zz) S.det, ← Matrix.det_mul, hSS]
  have hUquad : ∀ x ∈ S₀, U x ⬝ᵥ (Pt *ᵥ U x) =
      ((S *ᵥ U x) ⬝ᵥ (S *ᵥ U x)) * (1 + t * a x) := fun x hx => by
    have hwne : (S *ᵥ U x) ⬝ᵥ (S *ᵥ U x) ≠ 0 := ne_of_gt (hw_pos x hx)
    have h1 : U x ⬝ᵥ (Pt *ᵥ U x) =
        (S *ᵥ U x) ⬝ᵥ ((1 + t • Matrix.vecMulVec z z) *ᵥ (S *ᵥ U x)) := by
      dsimp only [Pt]
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec_right S (U x), hST]
    have h2 : (S *ᵥ U x) ⬝ᵥ ((1 + t • Matrix.vecMulVec z z) *ᵥ (S *ᵥ U x)) =
        ((S *ᵥ U x) ⬝ᵥ (S *ᵥ U x)) + t * ((S *ᵥ U x) ⬝ᵥ z) ^ 2 := by
      simp only [add_mulVec, one_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul, mulVec_vecMulVec_dot]
      rw [dotProduct_comm z (S *ᵥ U x), sq]
    rw [h1, h2]
    dsimp only [a]
    rw [mul_add, mul_one, mul_left_comm, mul_div_cancel₀ _ hwne]
  have hpot := hglobal Pt hPt_pos
  have hbase_num_pos : 0 < ∏ x ∈ S₀, ((S *ᵥ U x) ⬝ᵥ (S *ᵥ U x)) ^ k :=
    Finset.prod_pos fun x hx => pow_pos (hw_pos x hx) k
  have hPdet_pos : 0 < Pstar.det := by
    rw [hPstar_pos.isHermitian.det_eq_prod_eigenvalues]
    exact Finset.prod_pos fun i _ => by simpa using hPstar_pos.eigenvalues_pos i
  have h1tz_pos : 0 < 1 + t * zz := by
    have htz_abs : |t * zz| < 1 := by rwa [abs_mul, abs_of_nonneg hzz_nn]
    simpa [add_comm] using add_lt_add_left (abs_lt.mp htz_abs).1 1
  have hnum_star : ∏ x ∈ S₀, (U x ⬝ᵥ (Pstar *ᵥ U x)) ^ k =
      ∏ x ∈ S₀, ((S *ᵥ U x) ⬝ᵥ (S *ᵥ U x)) ^ k :=
    Finset.prod_congr rfl fun x _ => by rw [hSnorm]
  have hnum_pt : ∏ x ∈ S₀, (U x ⬝ᵥ (Pt *ᵥ U x)) ^ k =
      (∏ x ∈ S₀, ((S *ᵥ U x) ⬝ᵥ (S *ᵥ U x)) ^ k) * ∏ x ∈ S₀, (1 + t * a x) ^ k := by
    have hterm : ∀ x ∈ S₀, (U x ⬝ᵥ (Pt *ᵥ U x)) ^ k =
        ((S *ᵥ U x) ⬝ᵥ (S *ᵥ U x)) ^ k * (1 + t * a x) ^ k := fun x hx => by
      rw [hUquad x hx, mul_pow]
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib]
  dsimp only [forsterPotential] at hpot
  rw [hnum_star, hnum_pt, hPtdet, mul_pow] at hpot
  have hdiv_pos : 0 < (∏ x ∈ S₀, ((S *ᵥ U x) ⬝ᵥ (S *ᵥ U x)) ^ k) / Pstar.det ^ S₀.card :=
    div_pos hbase_num_pos (pow_pos hPdet_pos S₀.card)
  have hmul_pos : ((∏ x ∈ S₀, ((S *ᵥ U x) ⬝ᵥ (S *ᵥ U x)) ^ k) / Pstar.det ^ S₀.card) *
      (1 + t * zz) ^ S₀.card ≤
      ((∏ x ∈ S₀, ((S *ᵥ U x) ⬝ᵥ (S *ᵥ U x)) ^ k) / Pstar.det ^ S₀.card) *
        ∏ x ∈ S₀, (1 + t * a x) ^ k := by
    have h1 := mul_le_mul_of_nonneg_right hpot (pow_nonneg h1tz_pos.le S₀.card)
    have hne2 : (1 + t * zz) ^ S₀.card ≠ 0 := pow_ne_zero _ (ne_of_gt h1tz_pos)
    rwa [← div_div, div_mul_cancel₀ _ hne2, mul_div_right_comm] at h1
  exact le_of_mul_le_mul_left hmul_pos hdiv_pos

/-- **Forster's Radial Isotropy Theorem (`forster_radial_isotropy`):**
Under strict subspace stability `(H_stab)` for nonzero vectors `U : S₀ → (Fin k → ℝ)`, there
exists a symmetric positive-definite matrix `S : Matrix (Fin k) (Fin k) ℝ` such that the
transformed vectors `w x := S *ᵥ U x` satisfy the exact isotropy identity
`k * ∑_{x ∈ S₀} (w x ⬝ᵥ z)^2 / (w x ⬝ᵥ w x) = |S₀| * (z ⬝ᵥ z)` for all `z : Fin k → ℝ`. -/
theorem forster_radial_isotropy {X : Type*} (S₀ : Finset X) (hk : 1 ≤ S₀.card)
    {k : Nat} (hk_pos : 1 ≤ k) (U : X → Fin k → ℝ) (hU : ∀ x ∈ S₀, U x ≠ 0)
    (hstab : ∀ W : Submodule ℝ (Fin k → ℝ), ⊥ < W → W < ⊤ →
      ((S₀.filter (fun x => U x ∈ W)).card : ℝ) * (k : ℝ) <
        (S₀.card : ℝ) * (Module.finrank ℝ W : ℝ)) :
    ∃ S : Matrix (Fin k) (Fin k) ℝ, S.IsHermitian ∧ S.det ≠ 0 ∧
      (∀ x ∈ S₀, 0 < (S *ᵥ U x) ⬝ᵥ (S *ᵥ U x)) ∧
      (∀ z : Fin k → ℝ,
        (k : ℝ) * ∑ x ∈ S₀, ((S *ᵥ U x) ⬝ᵥ z) ^ 2 / ((S *ᵥ U x) ⬝ᵥ (S *ᵥ U x)) =
          (S₀.card : ℝ) * (z ⬝ᵥ z)) := by
  obtain ⟨δ, hδpos, hδle, hgap⟩ := forster_boundary_gap S₀ hk hk_pos U hU hstab
  have hcomp : IsCompact (boundedMinEigSet k δ) := boundedMinEigSet_isCompact k δ
  have h1k_mem : ((1 / (k : ℝ)) • (1 : Matrix (Fin k) (Fin k) ℝ)) ∈ boundedMinEigSet k δ := by
    have hmem := one_div_card_mem_boundedMinEigSet hk_pos
    exact ⟨hmem.1, fun z => (mul_le_mul_of_nonneg_right hδle
      (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)).trans (hmem.2 z)⟩
  obtain ⟨Pstar, hPstar_mem, hPstar_min⟩ :=
    hcomp.exists_isMinOn ⟨_, h1k_mem⟩ (forsterPotential_continuousOn S₀ k U hδpos)
  have hPstar_pos : Pstar.PosDef := posDef_of_dotProduct_pos hPstar_mem.1.1 fun w hw =>
    (mul_pos hδpos (dotProduct_self_pos_of_ne_zero hw)).trans_le (hPstar_mem.2 w)
  have hglobal : ∀ Q : Matrix (Fin k) (Fin k) ℝ, Q.PosDef →
      forsterPotential S₀ k U Pstar ≤ forsterPotential S₀ k U Q := by
    intro Q hQ
    have hQtr : 0 < Q.trace := by
      rw [hQ.isHermitian.trace_eq_sum_eigenvalues]
      exact Finset.sum_pos (fun i _ => by simpa using hQ.eigenvalues_pos i)
        ⟨⟨0, hk_pos⟩, Finset.mem_univ _⟩
    let Q' : Matrix (Fin k) (Fin k) ℝ := (Q.trace)⁻¹ • Q
    have hQ'herm : Q'.IsHermitian := by
      ext i j
      have h := congrArg (fun M : Matrix (Fin k) (Fin k) ℝ => M j i) hQ.isHermitian.eq
      simp only [Q', Matrix.conjTranspose_apply, star_trivial, Matrix.smul_apply, smul_eq_mul]
      simpa using congrArg ((Q.trace)⁻¹ * ·) h.symm
    have hQ'pos : Q'.PosDef := posDef_of_dotProduct_pos hQ'herm fun z hz => by
      simp only [Q', smul_mulVec, dotProduct_smul, smul_eq_mul]
      exact mul_pos (inv_pos.mpr hQtr) (by simpa [star_trivial] using hQ.dotProduct_mulVec_pos hz)
    have hQ'mem : Q' ∈ unitTraceHermPSD k := ⟨hQ'pos.isHermitian, hQ'pos.posSemidef, by
      simp [Q', Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ (ne_of_gt hQtr)]⟩
    have hpot_eq := forsterPotential_smul S₀ k U (inv_pos.mpr hQtr) (P := Q)
    rw [← hpot_eq]
    by_cases hle0 : forsterPotential S₀ k U Q' ≤ forsterPotential S₀ k U ((1 / (k : ℝ)) • 1)
    · exact hPstar_min (hgap Q' hQ'mem hQ'pos hle0)
    · exact (hPstar_min h1k_mem).trans (le_of_not_ge hle0)
  obtain ⟨S, hSherm, hSS, hSdet, hSnorm⟩ := hermitian_sqrt_factor hPstar_pos
  have hw_pos : ∀ x ∈ S₀, 0 < (S *ᵥ U x) ⬝ᵥ (S *ᵥ U x) := fun x hx => by
    have hne_w : S *ᵥ U x ≠ 0 := fun hz => by
      have h0 : U x ⬝ᵥ (Pstar *ᵥ U x) = 0 := by
        rw [← hSS, ← mulVec_mulVec, hz, mulVec_zero, dotProduct_zero]
      have hpos : 0 < U x ⬝ᵥ (Pstar *ᵥ U x) :=
        (mul_pos hδpos (dotProduct_self_pos_of_ne_zero (hU x hx))).trans_le (hPstar_mem.2 (U x))
      exact hpos.ne' h0
    exact dotProduct_self_pos_of_ne_zero hne_w
  refine ⟨S, hSherm, hSdet, hw_pos, fun z => ?_⟩
  let a : X → ℝ := fun x => ((S *ᵥ U x) ⬝ᵥ z) ^ 2 / ((S *ᵥ U x) ⬝ᵥ (S *ᵥ U x))
  let zz : ℝ := z ⬝ᵥ z
  let ε : ℝ := min 1 (1 / (2 * (zz + 1)))
  have hzz_nn : 0 ≤ zz := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos zero_lt_one (by linarith))
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have hpert := forster_radial_perturbation S₀ U Pstar S hPstar_pos ⟨δ, hδpos, hPstar_mem.2⟩
    hSherm hSS hSnorm hw_pos hglobal z
  let lL : List ℝ := List.replicate S₀.card zz
  let lR : List ℝ := S₀.toList.flatMap (fun x => List.replicate k (a x))
  have hlL_prod : ∀ t : ℝ, (lL.map (fun r => 1 + t * r)).prod = (1 + t * zz) ^ S₀.card := fun t => by
    simp [lL, List.map_replicate, List.prod_replicate]
  have hlL_sum : lL.sum = (S₀.card : ℝ) * zz := by
    simp [lL, List.sum_replicate, nsmul_eq_mul]
  have hlR_prod : ∀ t : ℝ, (lR.map (fun r => 1 + t * r)).prod =
      ∏ x ∈ S₀, (1 + t * a x) ^ k := fun t => by
    rw [← Finset.prod_map_toList S₀ (fun x => (1 + t * a x) ^ k)]
    dsimp only [lR]
    induction S₀.toList with
    | nil => simp
    | cons x rest ih =>
        simp only [List.flatMap_cons, List.map_append, List.prod_append, List.map_cons,
          List.prod_cons, List.map_replicate, List.prod_replicate, ih]
  have hlR_sum : lR.sum = (k : ℝ) * ∑ x ∈ S₀, a x := by
    rw [← Finset.sum_map_toList S₀ a]
    dsimp only [lR]
    induction S₀.toList with
    | nil => simp
    | cons x rest ih =>
        simp only [List.flatMap_cons, List.sum_append, List.sum_replicate, nsmul_eq_mul,
          List.map_cons, List.sum_cons, ih, mul_add]
  let Ctot : ℝ := prodErrBound lL + prodErrBound lR
  have hCtot_nn : 0 ≤ Ctot := add_nonneg (prodErrBound_nonneg lL) (prodErrBound_nonneg lR)
  have hdiff_bound : ∀ t : ℝ, |t| ≤ ε →
      (S₀.card : ℝ) * zz * t - Ctot * t ^ 2 ≤ (k : ℝ) * (∑ x ∈ S₀, a x) * t := fun t ht => by
    have h1 := prod_one_add_mul_sub_bound lL t (ht.trans hε_le1)
    have h2 := prod_one_add_mul_sub_bound lR t (ht.trans hε_le1)
    rw [hlL_prod, hlL_sum] at h1
    rw [hlR_prod, hlR_sum] at h2
    have h1_low : 1 + t * ((S₀.card : ℝ) * zz) - t ^ 2 * prodErrBound lL ≤ (1 + t * zz) ^ S₀.card := by
      linarith [(abs_le.mp h1).1]
    have h2_high : ∏ x ∈ S₀, (1 + t * a x) ^ k ≤
        1 + t * ((k : ℝ) * ∑ x ∈ S₀, a x) + t ^ 2 * prodErrBound lR := by
      linarith [(abs_le.mp h2).2]
    have hmid := hpert t ht
    linarith
  have hle_right : (S₀.card : ℝ) * zz ≤ (k : ℝ) * ∑ x ∈ S₀, a x :=
    le_of_quad_perturbation hε_pos hCtot_nn hdiff_bound
  have hge_right : (k : ℝ) * ∑ x ∈ S₀, a x ≤ (S₀.card : ℝ) * zz := by
    have hneg_bound : ∀ t : ℝ, |t| ≤ ε →
        (-((S₀.card : ℝ) * zz)) * t - Ctot * t ^ 2 ≤ (-((k : ℝ) * ∑ x ∈ S₀, a x)) * t := by
      intro t ht
      have hd := hdiff_bound (-t) (by simpa [abs_neg] using ht)
      simpa [mul_neg, neg_mul, neg_sq] using hd
    exact neg_le_neg_iff.mp (le_of_quad_perturbation hε_pos hCtot_nn hneg_bound)
  exact le_antisymm hge_right hle_right

/-! ## Section 3: Forster's Spectral Sign-Rank Lower Bound -/

private noncomputable def spanSubmodule {X : Type*} {r : Nat}
    (u' : X → Fin r → ℝ) (S : Finset X) : Submodule ℝ (Fin r → ℝ) :=
  Submodule.span ℝ ((S.image u' : Finset (Fin r → ℝ)) : Set (Fin r → ℝ))

private noncomputable def spanDim {X : Type*} {r : Nat} (u' : X → Fin r → ℝ) (S : Finset X) : Nat :=
  Module.finrank ℝ (spanSubmodule u' S)

private theorem spanDim_pos {X : Type*} {r : Nat} (u' : X → Fin r → ℝ)
    (hu_nz : ∀ x : X, u' x ≠ 0) {S : Finset X} (hS : S.Nonempty) : 1 ≤ spanDim u' S := by
  obtain ⟨x, hx⟩ := hS
  by_contra h0
  have hz : Module.finrank ℝ (spanSubmodule u' S) = 0 := by
    dsimp only [spanDim] at h0; omega
  have hzero : ∀ w : spanSubmodule u' S, w = 0 := finrank_zero_iff_forall_zero.mp hz
  have hxmem : u' x ∈ spanSubmodule u' S :=
    Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem u' hx))
  exact hu_nz x (congrArg Subtype.val (hzero ⟨u' x, hxmem⟩))

private theorem spanDim_le {X : Type*} {r : Nat} (u' : X → Fin r → ℝ) (S : Finset X) :
    spanDim u' S ≤ r :=
  (Submodule.finrank_le (spanSubmodule u' S)).trans_eq (Module.finrank_fin_fun ℝ)

private theorem exists_optimal_subspace {X : Type*} [Fintype X] [Nonempty X] {r : Nat}
    (u' : X → Fin r → ℝ) (hu_nz : ∀ x : X, u' x ≠ 0) (_hr_pos : 1 ≤ r) :
    ∃ S₀ : Finset X, S₀.Nonempty ∧
      (∀ S : Finset X, S.Nonempty →
        ((S.card : ℚ) / (spanDim u' S : ℚ)) ≤ (S₀.card : ℚ) / (spanDim u' S₀ : ℚ)) ∧
      (∀ S : Finset X, S.Nonempty →
        ((S.card : ℚ) / (spanDim u' S : ℚ)) = (S₀.card : ℚ) / (spanDim u' S₀ : ℚ) →
        S₀.card ≤ S.card) ∧
      ((Fintype.card X : ℝ) / (r : ℝ)) ≤ (S₀.card : ℝ) / (spanDim u' S₀ : ℝ) := by
  obtain ⟨x0⟩ := ‹Nonempty X›
  let ratio : Finset X → ℚ := fun S => (S.card : ℚ) / (spanDim u' S : ℚ)
  let nonEmpties : Finset (Finset X) := Finset.univ.filter Finset.Nonempty
  have hne_ne : nonEmpties.Nonempty :=
    ⟨{x0}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x0, Finset.mem_singleton_self _⟩⟩⟩
  obtain ⟨Smax, hSmax_mem, hSmax_max⟩ := nonEmpties.exists_max_image ratio hne_ne
  let cands : Finset (Finset X) := nonEmpties.filter (fun S => ratio S = ratio Smax)
  have hcands_ne : cands.Nonempty := ⟨Smax, Finset.mem_filter.mpr ⟨hSmax_mem, rfl⟩⟩
  obtain ⟨S₀, hS₀_mem, hS₀_min⟩ := cands.exists_min_image Finset.card hcands_ne
  have hS₀_ne : S₀.Nonempty := (Finset.mem_filter.mp (Finset.mem_filter.mp hS₀_mem).1).2
  have hS₀_ratio : ratio S₀ = ratio Smax := (Finset.mem_filter.mp hS₀_mem).2
  have hS₀_max : ∀ S : Finset X, S.Nonempty → ratio S ≤ ratio S₀ := fun S hS => by
    rw [hS₀_ratio]; exact hSmax_max S (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩)
  have hratio_univ : ((Fintype.card X : ℝ) / (r : ℝ)) ≤ (S₀.card : ℝ) / (spanDim u' S₀ : ℝ) := by
    have huniv := hS₀_max Finset.univ ⟨x0, Finset.mem_univ _⟩
    have hrQ : (Fintype.card X : ℚ) / (r : ℚ) ≤ ratio Finset.univ :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _)
        (Nat.cast_pos.mpr (spanDim_pos u' hu_nz ⟨x0, Finset.mem_univ _⟩))
        (Nat.cast_le.mpr (spanDim_le u' Finset.univ))
    have hQ : (Fintype.card X : ℚ) / (r : ℚ) ≤ ratio S₀ := hrQ.trans huniv
    simpa [ratio] using Rat.cast_le (K := ℝ).mpr hQ
  refine ⟨S₀, hS₀_ne, hS₀_max, fun S hS hEq => ?_, hratio_univ⟩
  exact hS₀_min S (Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩, hEq.trans hS₀_ratio⟩)

private theorem subspace_stab_of_optimal {X : Type*} {r : Nat}
    (u' : X → Fin r → ℝ) (S₀ : Finset X) (hS₀_card_pos : 1 ≤ S₀.card)
    (hu_nz : ∀ x : X, u' x ≠ 0)
    (hS₀_max : ∀ S : Finset X, S.Nonempty →
      ((S.card : ℚ) / (spanDim u' S : ℚ)) ≤ (S₀.card : ℚ) / (spanDim u' S₀ : ℚ))
    (hS₀_min : ∀ S : Finset X, S.Nonempty →
      ((S.card : ℚ) / (spanDim u' S : ℚ)) = (S₀.card : ℚ) / (spanDim u' S₀ : ℚ) →
      S₀.card ≤ S.card)
    (U : X → Fin (spanDim u' S₀) → ℝ)
    (toSub : (Fin (spanDim u' S₀) → ℝ) ≃ₗ[ℝ] spanSubmodule u' S₀)
    (hU_toSub : ∀ x ∈ S₀, (toSub (U x) : Fin r → ℝ) = u' x)
    (W : Submodule ℝ (Fin (spanDim u' S₀) → ℝ)) (hW_bot : ⊥ < W) (hW_top : W < ⊤) :
    ((S₀.filter (fun x => U x ∈ W)).card : ℝ) * (spanDim u' S₀ : ℝ) <
      (S₀.card : ℝ) * (Module.finrank ℝ W : ℝ) := by
  let k := spanDim u' S₀
  let V₀ := spanSubmodule u' S₀
  let W₀ : Submodule ℝ (Fin r → ℝ) := (W.map toSub.toLinearMap).map V₀.subtype
  have hdim_W₀ : Module.finrank ℝ W₀ = Module.finrank ℝ W := by
    dsimp only [W₀]
    rw [Submodule.finrank_map_subtype_eq V₀ (W.map toSub.toLinearMap), LinearEquiv.finrank_map_eq]
  have hdim_W_pos : 0 < Module.finrank ℝ W := by
    by_contra h0
    have hz : Module.finrank ℝ W = 0 := by omega
    have hbot : W = ⊥ := Submodule.finrank_eq_zero.mp hz
    rw [hbot] at hW_bot
    exact lt_irrefl _ hW_bot
  let S₁ := S₀.filter (fun x => U x ∈ W)
  by_cases hS₁_ne : S₁.Nonempty
  · have hS₁_sub : S₁ ⊆ S₀ := Finset.filter_subset _ _
    have hspan_le : spanSubmodule u' S₁ ≤ W₀ := by
      rw [spanSubmodule, Submodule.span_le]
      intro z hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
      obtain ⟨hx0, hxW⟩ := Finset.mem_filter.mp hx
      have hmem_W₀ : (toSub (U x) : Fin r → ℝ) ∈ W₀ :=
        Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hxW)
      rwa [hU_toSub x hx0] at hmem_W₀
    have hsubDim1 : spanDim u' S₁ ≤ Module.finrank ℝ W := by
      rw [← hdim_W₀]; exact Submodule.finrank_mono hspan_le
    have hcard_lt : S₁.card < S₀.card := by
      have hle := Finset.card_le_card hS₁_sub
      by_contra hge
      have hEq : S₁ = S₀ := Finset.eq_of_subset_of_card_le hS₁_sub (by omega)
      have hV₀_le_W₀ : V₀ ≤ W₀ := by
        dsimp only [V₀, spanSubmodule]
        rw [Submodule.span_le]
        intro z hz
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
        have hx1 : x ∈ S₁ := by rw [hEq]; exact hx
        have hmem_W₀ : (toSub (U x) : Fin r → ℝ) ∈ W₀ :=
          Submodule.mem_map_of_mem (Submodule.mem_map_of_mem (Finset.mem_filter.mp hx1).2)
        rwa [hU_toSub x hx] at hmem_W₀
      have hdim_le : k ≤ Module.finrank ℝ W := by
        rw [← hdim_W₀]; exact Submodule.finrank_mono hV₀_le_W₀
      have hW_lt : Module.finrank ℝ W < k := by
        simpa [Module.finrank_fin_fun] using Submodule.finrank_lt_finrank_of_lt hW_top
      omega
    have hratio_strict : ((S₁.card : ℚ) / (spanDim u' S₁ : ℚ)) <
        ((S₀.card : ℚ) / (spanDim u' S₀ : ℚ)) := by
      by_contra hge
      push Not at hge
      have hEq_ratio : ((S₁.card : ℚ) / (spanDim u' S₁ : ℚ)) =
          ((S₀.card : ℚ) / (spanDim u' S₀ : ℚ)) := le_antisymm (hS₀_max S₁ hS₁_ne) hge
      have hmin1 := hS₀_min S₁ hS₁_ne hEq_ratio
      omega
    have hratio_Q : ((S₁.card : ℚ) / (Module.finrank ℝ W : ℚ)) <
        ((S₀.card : ℚ) / (spanDim u' S₀ : ℚ)) :=
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _)
        (Nat.cast_pos.mpr (spanDim_pos u' hu_nz hS₁_ne))
        (Nat.cast_le.mpr hsubDim1)).trans_lt hratio_strict
    have hlt_R : (S₁.card : ℝ) / (Module.finrank ℝ W : ℝ) < (S₀.card : ℝ) / (k : ℝ) := by
      simpa using (Rat.cast_lt (K := ℝ).mpr hratio_Q)
    have hk_pos : 0 < k := spanDim_pos u' hu_nz (Finset.card_pos.mp hS₀_card_pos)
    rwa [div_lt_div_iff₀ (Nat.cast_pos.mpr hdim_W_pos) (Nat.cast_pos.mpr hk_pos)] at hlt_R
  · rw [Finset.not_nonempty_iff_eq_empty] at hS₁_ne
    change (S₁.card : ℝ) * (k : ℝ) < (S₀.card : ℝ) * (Module.finrank ℝ W : ℝ)
    rw [hS₁_ne, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact mul_pos (Nat.cast_pos.mpr hS₀_card_pos) (Nat.cast_pos.mpr hdim_W_pos)

private theorem subspace_orthonormal_proj {X Y : Type*} [Nonempty Y] {r : Nat}
    (u' : X → Fin r → ℝ) (v' : Y → Fin r → ℝ) (A : Matrix X Y ℝ)
    (hdot : ∀ x y, u' x ⬝ᵥ v' y = A x y)
    (S₀ : Finset X) (hS₀_ne : S₀.Nonempty) (hS₀_card_pos : 1 ≤ S₀.card)
    (hu_nz : ∀ x : X, u' x ≠ 0)
    (hS₀_max : ∀ S : Finset X, S.Nonempty →
      ((S.card : ℚ) / (spanDim u' S : ℚ)) ≤ (S₀.card : ℚ) / (spanDim u' S₀ : ℚ))
    (hS₀_min : ∀ S : Finset X, S.Nonempty →
      ((S.card : ℚ) / (spanDim u' S : ℚ)) = (S₀.card : ℚ) / (spanDim u' S₀ : ℚ) →
      S₀.card ≤ S.card)
    (hA_nz : ∀ x y, A x y ≠ 0) :
    let k := spanDim u' S₀
    ∃ U : X → Fin k → ℝ, ∃ V : Y → Fin k → ℝ,
      (∀ x ∈ S₀, ∀ y : Y, U x ⬝ᵥ V y = A x y) ∧
      (∀ x ∈ S₀, U x ≠ 0) ∧
      (∀ y : Y, V y ≠ 0) ∧
      (∀ W : Submodule ℝ (Fin k → ℝ), ⊥ < W → W < ⊤ →
        ((S₀.filter (fun x => U x ∈ W)).card : ℝ) * (k : ℝ) <
          (S₀.card : ℝ) * (Module.finrank ℝ W : ℝ)) := by
  intro k
  let V₀ : Submodule ℝ (Fin r → ℝ) := spanSubmodule u' S₀
  let toEuc : (Fin r → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin r) :=
    (WithLp.linearEquiv 2 ℝ (Fin r → ℝ)).symm
  let V₀Euc : Submodule ℝ (EuclideanSpace ℝ (Fin r)) := V₀.map toEuc.toLinearMap
  have hdim_V₀Euc : Module.finrank ℝ V₀Euc = k := LinearEquiv.finrank_map_eq toEuc V₀
  let b : OrthonormalBasis (Fin k) ℝ V₀Euc :=
    (stdOrthonormalBasis ℝ V₀Euc).reindex (finCongr hdim_V₀Euc)
  let U : X → Fin k → ℝ := fun x i => ⟪((b i : V₀Euc) : EuclideanSpace ℝ (Fin r)), toEuc (u' x)⟫_ℝ
  let V : Y → Fin k → ℝ := fun y i => ⟪((b i : V₀Euc) : EuclideanSpace ℝ (Fin r)), toEuc (v' y)⟫_ℝ
  have hU_mem : ∀ x ∈ S₀, toEuc (u' x) ∈ V₀Euc := fun x hx =>
    Submodule.mem_map_of_mem (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem u' hx)))
  have hdot_UV : ∀ x ∈ S₀, ∀ y : Y, U x ⬝ᵥ V y = A x y := fun x hx y => by
    let uxEuc : V₀Euc := ⟨toEuc (u' x), hU_mem x hx⟩
    have hsum_ux : toEuc (u' x) =
        ∑ i : Fin k, U x i • ((b i : V₀Euc) : EuclideanSpace ℝ (Fin r)) := by
      have h1 := congrArg Subtype.val (b.sum_repr uxEuc)
      simp only [Submodule.coe_sum, SetLike.val_smul, b.repr_apply_apply] at h1
      exact h1.symm
    calc
      U x ⬝ᵥ V y =
          ∑ i : Fin k, U x i * ⟪((b i : V₀Euc) : EuclideanSpace ℝ (Fin r)), toEuc (v' y)⟫_ℝ := rfl
      _ = ⟪∑ i : Fin k, U x i • ((b i : V₀Euc) : EuclideanSpace ℝ (Fin r)), toEuc (v' y)⟫_ℝ := by
          rw [sum_inner]
          exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_left]
      _ = ⟪toEuc (u' x), toEuc (v' y)⟫_ℝ := by rw [← hsum_ux]
      _ = u' x ⬝ᵥ v' y := by
          simpa [toEuc, star_trivial, dotProduct_comm] using
            EuclideanSpace.inner_toLp_toLp (u' x) (v' y)
      _ = A x y := hdot x y
  have hU_nz : ∀ x ∈ S₀, U x ≠ 0 := fun x hx hz =>
    hA_nz x (Classical.arbitrary Y) (by rw [← hdot_UV x hx _, hz, zero_dotProduct])
  have hV_nz : ∀ y : Y, V y ≠ 0 := fun y hz => by
    obtain ⟨x1, hx1⟩ := hS₀_ne
    exact hA_nz x1 y (by rw [← hdot_UV x1 hx1 y, hz, dotProduct_zero])
  let toSub : (Fin k → ℝ) ≃ₗ[ℝ] V₀ :=
    (((WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).symm.trans b.repr.symm.toLinearEquiv).trans
      (Submodule.equivMapOfInjective toEuc.toLinearMap toEuc.injective V₀).symm)
  have hmap_symm : ∀ y : V₀Euc,
      ((Submodule.equivMapOfInjective toEuc.toLinearMap toEuc.injective V₀).symm y : Fin r → ℝ) =
        toEuc.symm (y : EuclideanSpace ℝ (Fin r)) := fun y => by
    have h := congrArg (fun z : V₀Euc => toEuc.symm (z : EuclideanSpace ℝ (Fin r)))
      ((Submodule.equivMapOfInjective toEuc.toLinearMap toEuc.injective V₀).apply_symm_apply y)
    exact toEuc.symm_apply_apply _ ▸ h
  have hU_toSub : ∀ x ∈ S₀, (toSub (U x) : Fin r → ℝ) = u' x := fun x hx => by
    let uxEuc : V₀Euc := ⟨toEuc (u' x), hU_mem x hx⟩
    have h2 : WithLp.toLp 2 (U x) = b.repr uxEuc := by
      ext i; exact (b.repr_apply_apply uxEuc i).symm
    have h1 : b.repr.symm (WithLp.toLp 2 (U x)) = uxEuc := by
      rw [h2, b.repr.symm_apply_apply]
    calc
      (toSub (U x) : Fin r → ℝ) =
          toEuc.symm ((b.repr.symm (WithLp.toLp 2 (U x)) : V₀Euc) : EuclideanSpace ℝ (Fin r)) :=
          hmap_symm (b.repr.symm (WithLp.toLp 2 (U x)))
      _ = toEuc.symm (toEuc (u' x)) := by rw [h1]
      _ = u' x := toEuc.symm_apply_apply _
  exact ⟨U, V, hdot_UV, hU_nz, hV_nz,
    subspace_stab_of_optimal u' S₀ hS₀_card_pos hu_nz hS₀_max hS₀_min U toSub hU_toSub⟩

private theorem unit_scale_dot_self {k : Nat} {v : Fin k → ℝ} (hv : 0 < v ⬝ᵥ v) :
    ((1 / Real.sqrt (v ⬝ᵥ v)) • v) ⬝ᵥ ((1 / Real.sqrt (v ⬝ᵥ v)) • v) = 1 := by
  have hsq : Real.sqrt (v ⬝ᵥ v) ^ 2 = v ⬝ᵥ v := Real.sq_sqrt hv.le
  simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul, one_div]
  rw [← mul_assoc, ← mul_inv, ← pow_two, hsq, inv_mul_cancel₀ hv.ne']

private theorem forster_sign_ineq {k : Nat} {M_xy : Bool} {A_xy : ℝ}
    (hsign : 0 < A_xy * boolSign ℝ M_xy)
    {wHat zHat : Fin k → ℝ} (hw1 : wHat ⬝ᵥ wHat = 1) (hz1 : zHat ⬝ᵥ zHat = 1)
    {sc : ℝ} (hsc : 0 < sc) (hdot : wHat ⬝ᵥ zHat = sc * A_xy) :
    (wHat ⬝ᵥ zHat) ^ 2 ≤ boolSign ℝ M_xy * (wHat ⬝ᵥ zHat) := by
  have hpos_M : 0 < (wHat ⬝ᵥ zHat) * boolSign ℝ M_xy := by
    rw [hdot, mul_assoc]; exact mul_pos hsc hsign
  have hcs : (wHat ⬝ᵥ zHat) ^ 2 ≤ 1 := by
    calc (wHat ⬝ᵥ zHat) ^ 2 ≤ (wHat ⬝ᵥ wHat) * (zHat ⬝ᵥ zHat) := dotProduct_sq_le_mul _ _
      _ = 1 := by rw [hw1, hz1, mul_one]
  have habs : |wHat ⬝ᵥ zHat| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]; exact hcs
  have hsq_le_abs : (wHat ⬝ᵥ zHat) ^ 2 ≤ |wHat ⬝ᵥ zHat| := by
    calc (wHat ⬝ᵥ zHat) ^ 2 = |wHat ⬝ᵥ zHat| * |wHat ⬝ᵥ zHat| := by rw [← sq_abs, sq]
      _ ≤ 1 * |wHat ⬝ᵥ zHat| := mul_le_mul_of_nonneg_right habs (abs_nonneg _)
      _ = |wHat ⬝ᵥ zHat| := one_mul _
  have habs_eq : |wHat ⬝ᵥ zHat| = boolSign ℝ M_xy * (wHat ⬝ᵥ zHat) := by
    cases hm : M_xy
    · simp only [boolSign, hm, Bool.false_eq_true, ↓reduceIte, mul_neg, mul_one] at hpos_M ⊢
      rw [abs_of_neg (neg_pos.mp hpos_M), neg_mul, one_mul]
    · simp only [boolSign, hm, ↓reduceIte, mul_one, one_mul] at hpos_M ⊢
      exact abs_of_pos hpos_M
  exact habs_eq ▸ hsq_le_abs

private theorem forster_signRank_counting {X Y : Type*} [Fintype X] [Fintype Y]
    {M : CommMat X Y} {A : Matrix X Y ℝ} {B : ℝ}
    (hAsig : SignRepresents A M)
    (hspec : ∀ v : Y → ℝ, ∑ x : X, (∑ y : Y, boolSign ℝ (M x y) * v y) ^ 2 ≤ B * ∑ y : Y, v y ^ 2)
    (S₀ : Finset X) (hS₀_card_pos : 1 ≤ S₀.card) (hY_pos : 1 ≤ Fintype.card Y)
    {k : Nat} (hk_pos : 1 ≤ k) (U : X → Fin k → ℝ) (V : Y → Fin k → ℝ)
    (hdot_UV : ∀ x ∈ S₀, ∀ y : Y, U x ⬝ᵥ V y = A x y) (hV_nz : ∀ y : Y, V y ≠ 0)
    (Smat : Matrix (Fin k) (Fin k) ℝ) (hSherm : Smat.IsHermitian) (hSdet : Smat.det ≠ 0)
    (hw_pos : ∀ x ∈ S₀, 0 < (Smat *ᵥ U x) ⬝ᵥ (Smat *ᵥ U x))
    (hiso : ∀ z : Fin k → ℝ,
      (k : ℝ) * ∑ x ∈ S₀, ((Smat *ᵥ U x) ⬝ᵥ z) ^ 2 / ((Smat *ᵥ U x) ⬝ᵥ (Smat *ᵥ U x)) =
        (S₀.card : ℝ) * (z ⬝ᵥ z)) :
    (S₀.card : ℝ) / (k : ℝ) * (Fintype.card Y : ℝ) ≤ (k : ℝ) * B := by
  have hSmatT : Smatᵀ = Smat := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hSherm.eq
  let w : X → Fin k → ℝ := fun x => Smat *ᵥ U x
  let wHat : X → Fin k → ℝ := fun x => (1 / Real.sqrt (w x ⬝ᵥ w x)) • w x
  let zRaw : Y → Fin k → ℝ := fun y => Smat⁻¹ *ᵥ V y
  have hzRaw_nz : ∀ y : Y, zRaw y ≠ 0 := fun y hz => by
    apply hV_nz y
    have hunit : IsUnit Smat.det := isUnit_iff_ne_zero.mpr hSdet
    calc V y = (Smat * Smat⁻¹) *ᵥ V y := by rw [Matrix.mul_nonsing_inv _ hunit, one_mulVec]
      _ = Smat *ᵥ zRaw y := by rw [mulVec_mulVec]
      _ = 0 := by rw [hz, mulVec_zero]
  let zHat : Y → Fin k → ℝ := fun y => (1 / Real.sqrt (zRaw y ⬝ᵥ zRaw y)) • zRaw y
  have hwHat_norm : ∀ x ∈ S₀, wHat x ⬝ᵥ wHat x = 1 := fun x hx =>
    unit_scale_dot_self (hw_pos x hx)
  have hzHat_norm : ∀ y : Y, zHat y ⬝ᵥ zHat y = 1 := fun y =>
    unit_scale_dot_self (dotProduct_self_pos_of_ne_zero (hzRaw_nz y))
  have hsign_wHat_zHat : ∀ x ∈ S₀, ∀ y : Y,
      (wHat x ⬝ᵥ zHat y) ^ 2 ≤ boolSign ℝ (M x y) * (wHat x ⬝ᵥ zHat y) := by
    intro x hx y
    have hwz : w x ⬝ᵥ zRaw y = A x y := by
      have hunit : IsUnit Smat.det := isUnit_iff_ne_zero.mpr hSdet
      calc
        (Smat *ᵥ U x) ⬝ᵥ zRaw y = U x ⬝ᵥ (Smatᵀ *ᵥ zRaw y) :=
            dotProduct_mulVec_left Smat (U x) (zRaw y)
        _ = U x ⬝ᵥ ((Smat * Smat⁻¹) *ᵥ V y) := by rw [hSmatT, mulVec_mulVec]
        _ = U x ⬝ᵥ V y := by rw [Matrix.mul_nonsing_inv _ hunit, one_mulVec]
        _ = A x y := hdot_UV x hx y
    let sc := (1 / Real.sqrt (w x ⬝ᵥ w x)) * (1 / Real.sqrt (zRaw y ⬝ᵥ zRaw y))
    have hsc_pos : 0 < sc :=
      mul_pos (div_pos zero_lt_one (Real.sqrt_pos.mpr (hw_pos x hx)))
        (div_pos zero_lt_one (Real.sqrt_pos.mpr (dotProduct_self_pos_of_ne_zero (hzRaw_nz y))))
    have hdot_sc : wHat x ⬝ᵥ zHat y = sc * A x y := by
      simp only [wHat, zHat, dotProduct_smul, smul_dotProduct, smul_eq_mul, hwz, sc,
        mul_left_comm, mul_assoc]
    exact forster_sign_ineq ((signRepresents_iff_mul_pos A M).mp hAsig x y)
      (hwHat_norm x hx) (hzHat_norm y) hsc_pos hdot_sc
  have hLHS : (k : ℝ) * ∑ y : Y, ∑ x ∈ S₀, (wHat x ⬝ᵥ zHat y) ^ 2 =
      (S₀.card : ℝ) * (Fintype.card Y : ℝ) := by
    have hterm : ∀ y : Y, (k : ℝ) * ∑ x ∈ S₀, (wHat x ⬝ᵥ zHat y) ^ 2 = (S₀.card : ℝ) := fun y => by
      have hstep : ∀ x ∈ S₀, (wHat x ⬝ᵥ zHat y) ^ 2 =
          (w x ⬝ᵥ zHat y) ^ 2 / (w x ⬝ᵥ w x) := fun x hx => by
        have hpos := hw_pos x hx
        have hsq : Real.sqrt (w x ⬝ᵥ w x) ^ 2 = w x ⬝ᵥ w x := Real.sq_sqrt hpos.le
        simp only [wHat, smul_dotProduct, smul_eq_mul, mul_pow, one_div]
        rw [inv_pow, hsq, div_eq_mul_inv, mul_comm]
      rw [Finset.sum_congr rfl hstep]
      simpa [hzHat_norm y] using hiso (zHat y)
    rw [Finset.mul_sum, Finset.sum_congr rfl fun y _ => hterm y]
    simp [mul_comm]
  have hRHS_ub : (∑ x ∈ S₀, ∑ y : Y, boolSign ℝ (M x y) * (wHat x ⬝ᵥ zHat y)) ^ 2 ≤
      (S₀.card : ℝ) * B * (Fintype.card Y : ℝ) := by
    let fIdx : Fin k × X → ℝ := fun p => if p.2 ∈ S₀ then wHat p.2 p.1 else 0
    let gIdx : Fin k × X → ℝ := fun p => ∑ y : Y, boolSign ℝ (M p.2 y) * zHat y p.1
    have hprod_sum : ∑ p : Fin k × X, fIdx p * gIdx p =
        ∑ x : X, ∑ i : Fin k, fIdx (i, x) * gIdx (i, x) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    have heq_sum : ∑ x ∈ S₀, ∑ y : Y, boolSign ℝ (M x y) * (wHat x ⬝ᵥ zHat y) =
        ∑ p : Fin k × X, fIdx p * gIdx p := by
      rw [hprod_sum]
      calc
        ∑ x ∈ S₀, ∑ y : Y, boolSign ℝ (M x y) * (wHat x ⬝ᵥ zHat y)
            = ∑ x ∈ S₀, ∑ i : Fin k, wHat x i * gIdx (i, x) := by
                refine Finset.sum_congr rfl fun x _ => ?_
                simp only [dotProduct, gIdx, Finset.mul_sum]
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun i _ =>
                  Finset.sum_congr rfl fun y _ => by rw [mul_left_comm]
        _ = ∑ x : X, ∑ i : Fin k, fIdx (i, x) * gIdx (i, x) := by
                have hfilt : S₀ = Finset.univ.filter (· ∈ S₀) := by simp
                rw [hfilt, Finset.sum_filter]
                refine Finset.sum_congr rfl fun x _ => ?_
                by_cases hx : x ∈ S₀ <;> simp [fIdx, hx]
    have hf_sq : ∑ p : Fin k × X, fIdx p ^ 2 = (S₀.card : ℝ) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      calc
        ∑ x : X, ∑ i : Fin k, fIdx (i, x) ^ 2
            = ∑ x : X, if x ∈ S₀ then wHat x ⬝ᵥ wHat x else 0 := by
                refine Finset.sum_congr rfl fun x _ => ?_
                by_cases hx : x ∈ S₀
                · simp only [fIdx, hx, ↓reduceIte, dotProduct]
                  exact Finset.sum_congr rfl fun i _ => sq _
                · simp [fIdx, hx]
        _ = ∑ x ∈ S₀, (1 : ℝ) := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
            exact Finset.sum_congr rfl fun x hx => hwHat_norm x hx
        _ = (S₀.card : ℝ) := by simp
    have hg_sq : ∑ p : Fin k × X, gIdx p ^ 2 ≤ B * (Fintype.card Y : ℝ) := by
      rw [Fintype.sum_prod_type]
      calc
        ∑ i : Fin k, ∑ x : X, gIdx (i, x) ^ 2
            ≤ ∑ i : Fin k, B * ∑ y : Y, zHat y i ^ 2 :=
                Finset.sum_le_sum fun i _ => hspec (fun y => zHat y i)
        _ = B * ∑ y : Y, zHat y ⬝ᵥ zHat y := by
                rw [← Finset.mul_sum, Finset.sum_comm]
                congr 1
                refine Finset.sum_congr rfl fun y _ => ?_
                simp only [dotProduct]
                exact Finset.sum_congr rfl fun i _ => sq _
        _ = B * (Fintype.card Y : ℝ) := by simp [hzHat_norm]
    rw [heq_sum]
    calc
      (∑ p : Fin k × X, fIdx p * gIdx p) ^ 2
          ≤ (∑ p : Fin k × X, fIdx p ^ 2) * (∑ p : Fin k × X, gIdx p ^ 2) :=
          fintype_sum_mul_sq_le fIdx gIdx
      _ = (S₀.card : ℝ) * (∑ p : Fin k × X, gIdx p ^ 2) := by rw [hf_sq]
      _ ≤ (S₀.card : ℝ) * (B * (Fintype.card Y : ℝ)) :=
          mul_le_mul_of_nonneg_left hg_sq (Nat.cast_nonneg _)
      _ = (S₀.card : ℝ) * B * (Fintype.card Y : ℝ) := (mul_assoc _ _ _).symm
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hLHS_le : (S₀.card : ℝ) * (Fintype.card Y : ℝ) / (k : ℝ) ≤
      ∑ x ∈ S₀, ∑ y : Y, boolSign ℝ (M x y) * (wHat x ⬝ᵥ zHat y) := by
    have h1 : (S₀.card : ℝ) * (Fintype.card Y : ℝ) / (k : ℝ) =
        ∑ x ∈ S₀, ∑ y : Y, (wHat x ⬝ᵥ zHat y) ^ 2 := by
      rw [Finset.sum_comm, ← hLHS, mul_div_cancel_left₀ _ (ne_of_gt hkR)]
    rw [h1]
    exact Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y _ => hsign_wHat_zHat x hx y
  have hcomp_chain : ((S₀.card : ℝ) * (Fintype.card Y : ℝ) / (k : ℝ)) ^ 2 ≤
      (S₀.card : ℝ) * B * (Fintype.card Y : ℝ) :=
    (pow_le_pow_left₀ (by positivity) hLHS_le 2).trans hRHS_ub
  have hSY_pos : 0 < (S₀.card : ℝ) * (Fintype.card Y : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hS₀_card_pos) (Nat.cast_pos.mpr hY_pos)
  have hmul : ((S₀.card : ℝ) * (Fintype.card Y : ℝ)) *
      ((S₀.card : ℝ) * (Fintype.card Y : ℝ) / (k : ℝ) ^ 2) ≤
      ((S₀.card : ℝ) * (Fintype.card Y : ℝ)) * B := by
    have hsq_eq : ((S₀.card : ℝ) * (Fintype.card Y : ℝ)) *
        ((S₀.card : ℝ) * (Fintype.card Y : ℝ) / (k : ℝ) ^ 2) =
        ((S₀.card : ℝ) * (Fintype.card Y : ℝ) / (k : ℝ)) ^ 2 := by
      rw [mul_div_assoc', div_pow, sq, sq]
    rw [hsq_eq]
    exact hcomp_chain.trans_eq (mul_right_comm (S₀.card : ℝ) B (Fintype.card Y : ℝ))
  have hdiv := le_of_mul_le_mul_left hmul hSY_pos
  have hmul_k : (S₀.card : ℝ) / (k : ℝ) * (Fintype.card Y : ℝ) =
      (k : ℝ) * ((S₀.card : ℝ) * (Fintype.card Y : ℝ) / (k : ℝ) ^ 2) := by
    rw [mul_div_assoc', sq, mul_div_mul_left _ _ (ne_of_gt hkR), div_mul_eq_mul_div]
  rw [hmul_k]
  exact mul_le_mul_of_nonneg_left hdiv hkR.le

/-- **Forster's Spectral Sign-Rank Lower Bound (`forster_signRank_lb`):**
For every communication matrix `M : CommMat X Y` of real sign-rank `HasSignRank M d`
whose signed matrix `M_pm x y := boolSign ℝ (M x y)` satisfies the operator-norm bound
`∀ v : Y → ℝ, ∑ x, (∑ y, boolSign ℝ (M x y) * v y) ^ 2 ≤ B * ∑ y, v y ^ 2` (`0 ≤ B`),
the matrix dimensions satisfy `(Fintype.card X : ℝ) * (Fintype.card Y : ℝ) ≤ (d : ℝ) ^ 2 * B`. -/
theorem forster_signRank_lb {X Y : Type*} [Fintype X] [Fintype Y]
    {M : CommMat X Y} {d : Nat} {B : ℝ} (hB : 0 ≤ B)
    (hsig : HasSignRank M d)
    (hspec : ∀ v : Y → ℝ,
      ∑ x : X, (∑ y : Y, boolSign ℝ (M x y) * v y) ^ 2 ≤ B * ∑ y : Y, v y ^ 2) :
    (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) ≤ (d : ℝ) ^ 2 * B := by
  classical
  by_cases hXY : Fintype.card X = 0 ∨ Fintype.card Y = 0
  · rcases hXY with hX | hY
    · rw [hX]; simp; positivity
    · rw [hY]; simp; positivity
  · have hX_pos : 1 ≤ Fintype.card X := Nat.pos_of_ne_zero (fun h => hXY (Or.inl h))
    have hY_pos : 1 ≤ Fintype.card Y := Nat.pos_of_ne_zero (fun h => hXY (Or.inr h))
    obtain ⟨x0⟩ := Fintype.card_pos_iff.mp hX_pos
    obtain ⟨y0⟩ := Fintype.card_pos_iff.mp hY_pos
    have : Nonempty X := ⟨x0⟩
    have : Nonempty Y := ⟨y0⟩
    obtain ⟨A, hArank, hAsig⟩ := hsig
    obtain ⟨u_raw, v_raw, hAfac⟩ := matrix_hasFactorRankU_rank A
    let r := A.rank
    have hA_nz : ∀ x y, A x y ≠ 0 := fun x y h0 => by
      rcases hAsig x y with ⟨ht, hf⟩
      cases hm0 : M x y
      · exact lt_irrefl (0 : ℝ) (h0 ▸ hf hm0)
      · exact lt_irrefl (0 : ℝ) (h0 ▸ ht hm0)
    have hr_pos : 1 ≤ r := by
      by_contra h0
      have hr0 : r = 0 := by omega
      have hA0 : A x0 y0 = 0 := by
        have := congrArg (fun M => M x0 y0) hAfac
        simp [r, hr0] at this
        exact this
      exact hA_nz x0 y0 hA0
    let u' : X → Fin r → ℝ := fun x t => u_raw t x
    let v' : Y → Fin r → ℝ := fun y t => v_raw t y
    have hdot : ∀ x y, u' x ⬝ᵥ v' y = A x y := fun x y => by
      have := congrArg (fun M => M x y) hAfac
      simpa [u', v', dotProduct, Matrix.sum_apply, Matrix.vecMulVec_apply] using this.symm
    have hu_nz : ∀ x : X, u' x ≠ 0 := fun x hz =>
      hA_nz x y0 (by rw [← hdot x y0, hz, zero_dotProduct])
    obtain ⟨S₀, hS₀_ne, hS₀_max, hS₀_min, hratio_univ⟩ :=
      exists_optimal_subspace u' hu_nz hr_pos
    have hS₀_card_pos : 1 ≤ S₀.card := Finset.Nonempty.card_pos hS₀_ne
    let k := spanDim u' S₀
    have hk_pos : 1 ≤ k := spanDim_pos u' hu_nz hS₀_ne
    have hk_le : k ≤ r := spanDim_le u' S₀
    obtain ⟨U, V, hdot_UV, hU_nz, hV_nz, hstab_U⟩ :=
      subspace_orthonormal_proj u' v' A hdot S₀ hS₀_ne hS₀_card_pos hu_nz hS₀_max hS₀_min hA_nz
    obtain ⟨Smat, hSherm, hSdet, hw_pos, hiso⟩ :=
      forster_radial_isotropy S₀ hS₀_card_pos hk_pos U hU_nz hstab_U
    have hS₀_bound := forster_signRank_counting hAsig hspec S₀ hS₀_card_pos hY_pos hk_pos
      U V hdot_UV hV_nz Smat hSherm hSdet hw_pos hiso
    have hk_le_d : (k : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (hk_le.trans hArank)
    have hr_le_d : (r : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hArank
    have hrR : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
    have hX_div : (Fintype.card X : ℝ) / (r : ℝ) * (Fintype.card Y : ℝ) ≤
        (S₀.card : ℝ) / (k : ℝ) * (Fintype.card Y : ℝ) :=
      mul_le_mul_of_nonneg_right hratio_univ (Nat.cast_nonneg _)
    calc
      (Fintype.card X : ℝ) * (Fintype.card Y : ℝ)
          = (r : ℝ) * ((Fintype.card X : ℝ) / (r : ℝ) * (Fintype.card Y : ℝ)) := by
              field_simp [ne_of_gt hrR]
      _ ≤ (r : ℝ) * ((k : ℝ) * B) := mul_le_mul_of_nonneg_left (hX_div.trans hS₀_bound) hrR.le
      _ ≤ (d : ℝ) * ((d : ℝ) * B) :=
          mul_le_mul hr_le_d (mul_le_mul_of_nonneg_right hk_le_d hB) (by positivity) (by positivity)
      _ = (d : ℝ) ^ 2 * B := by ring

/-- Natural-number corollary of `forster_signRank_lb` specialized to minimal `signRank M`. -/
theorem forster_signRank_nat_lb {X Y : Type*} [Fintype X] [Fintype Y]
    {M : CommMat X Y} {B : Nat}
    (hspec : ∀ v : Y → ℝ,
      ∑ x : X, (∑ y : Y, boolSign ℝ (M x y) * v y) ^ 2 ≤ (B : ℝ) * ∑ y : Y, v y ^ 2) :
    Fintype.card X * Fintype.card Y ≤ (signRank M) ^ 2 * B := by
  exact_mod_cast forster_signRank_lb (Nat.cast_nonneg B) (hasSignRank_signRank M) hspec

end

/-! ## Section 4: Exponential Depth-2 Lower Bounds for `IP₂` and `IDₙ` -/

/-- `n`-bit inner product mod 2 communication matrix on `(Fin n → Bool) × (Fin n → Bool)`. -/
def ip2Mat (n : Nat) : CommMat (Fin n → Bool) (Fin n → Bool) :=
  fun x y => ThresholdAndNaturalProofsFrontier.ip2 (List.ofFn x) (List.ofFn y)

/-- Explicit index-filter characterization `ip2Mat n x y = decide (|{i | x i && y i}| % 2 = 1)`. -/
theorem ip2Mat_eq_filter_card (n : Nat) (x y : Fin n → Bool) :
    ip2Mat n x y = decide ((Finset.univ.filter (fun i : Fin n => (x i && y i) = true)).card % 2 = 1) := by
  induction n with
  | zero =>
      simp [ip2Mat, ThresholdAndNaturalProofsFrontier.ip2]
  | succ n ih =>
      have hcard : (Finset.univ.filter (fun i : Fin (n + 1) => (x i && y i) = true)).card =
          (if x 0 && y 0 then 1 else 0) +
            (Finset.univ.filter (fun i : Fin n => (x i.succ && y i.succ) = true)).card := by
        rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
      have ih'' := ih (fun i : Fin n => x i.succ) (fun i : Fin n => y i.succ)
      simp only [ip2Mat, List.ofFn_succ, ThresholdAndNaturalProofsFrontier.ip2] at ih'' ⊢
      rw [ih'', hcard]
      cases h0 : x 0 && y 0 with
      | false => simp
      | true =>
          simp only [↓reduceIte, Bool.true_xor]
          rw [Nat.add_mod]
          have hlt := Nat.mod_lt
            (Finset.univ.filter (fun i : Fin n => (x i.succ && y i.succ) = true)).card
            (by decide : 0 < 2)
          cases hmod : (Finset.univ.filter (fun i : Fin n => (x i.succ && y i.succ) = true)).card % 2 with
          | zero => rfl
          | succ m =>
              rw [hmod] at hlt
              have hm0 : m = 0 := by omega
              subst hm0
              rfl

/-- Symmetry of `ThresholdAndNaturalProofsFrontier.ip2` under argument exchange. -/
theorem ip2_symm (xs ys : Word) :
    ThresholdAndNaturalProofsFrontier.ip2 xs ys = ThresholdAndNaturalProofsFrontier.ip2 ys xs := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons a xs ih =>
      cases ys with
      | nil => rfl
      | cons b ys => simp only [ThresholdAndNaturalProofsFrontier.ip2, Bool.and_comm a b, ih ys]

private theorem intSum_eq_sum_toFinset_real {α : Type} [DecidableEq α]
    (l : List α) (hl : l.Nodup) (f : α → Int) :
    (intSum l f : ℝ) = ∑ a ∈ l.toFinset, (f a : ℝ) := by
  induction l with
  | nil => simp [intSum]
  | cons a rest ih =>
      obtain ⟨ha, hrest⟩ := List.nodup_cons.mp hl
      have ha' : a ∉ rest.toFinset := by simpa using ha
      rw [intSum_cons, Int.cast_add, ih hrest, List.toFinset_cons, Finset.sum_insert ha']

private theorem wordsOfLen_toFinset_eq_image_ofFn (n : Nat) :
    (ConstructiveKarpLipton.wordsOfLen n).toFinset =
      (Finset.univ : Finset (Fin n → Bool)).image List.ofFn := by
  ext w
  simp only [List.mem_toFinset, ConstructiveKarpLipton.mem_wordsOfLen_iff, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · intro hw
    refine ⟨fun i : Fin n => w[i.1]'(hw ▸ i.isLt), ?_⟩
    apply List.ext_getElem
    · simp [hw]
    · intro i _ _; simp
  · rintro ⟨x, rfl⟩; simp

/-- Walsh–Hadamard row orthogonality lifted to `ip2Mat n` on `Fin n → Bool`. -/
theorem ip2Mat_row_orthogonality (n : Nat) (x₁ x₂ : Fin n → Bool) :
    ∑ y : Fin n → Bool, boolSign ℝ (ip2Mat n x₁ y) * boolSign ℝ (ip2Mat n x₂ y) =
      if x₁ = x₂ then (2 ^ n : ℝ) else 0 := by
  have hrow := ip2_row_orthogonality n (List.length_ofFn (f := x₁)) (List.length_ofFn (f := x₂))
  have hcast : ((intSum (ConstructiveKarpLipton.wordsOfLen n) (fun y =>
        hadamardEntry (List.ofFn x₁) y * hadamardEntry (List.ofFn x₂) y) : Int) : ℝ) =
      if x₁ = x₂ then (2 ^ n : ℝ) else 0 := by
    rw [hrow]
    by_cases heq : x₁ = x₂
    · subst heq; simp
    · have hne : List.ofFn x₁ ≠ List.ofFn x₂ := fun h => heq (List.ofFn_inj.mp h)
      simp [heq, hne]
  rw [intSum_eq_sum_toFinset_real (ConstructiveKarpLipton.wordsOfLen n)
    (ConstructiveKarpLipton.wordsOfLen_nodup n), wordsOfLen_toFinset_eq_image_ofFn,
    Finset.sum_image (fun a _ b _ h => List.ofFn_inj.mp h)] at hcast
  rw [← hcast]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hhad : ∀ x : Fin n → Bool,
      ((hadamardEntry (List.ofFn x) (List.ofFn y) : Int) : ℝ) = -boolSign ℝ (ip2Mat n x y) := by
    intro x
    cases h : ip2Mat n x y <;>
      simp [ip2Mat, boolSign] at h ⊢ <;>
      simp [hadamardEntry, h]
  simp only [Int.cast_mul, hhad x₁, hhad x₂, neg_mul_neg]

/-- Exact spectral norm equality for `ip2Mat n`: `‖H_n v‖₂² = 2^n · ‖v‖₂²`. -/
theorem ip2Mat_spectral_bound (n : Nat) (v : (Fin n → Bool) → ℝ) :
    ∑ x : Fin n → Bool, (∑ y : Fin n → Bool, boolSign ℝ (ip2Mat n x y) * v y) ^ 2 ≤
      (2 ^ n : ℝ) * ∑ y : Fin n → Bool, v y ^ 2 := by
  have heq : ∑ x : Fin n → Bool, (∑ y : Fin n → Bool, boolSign ℝ (ip2Mat n x y) * v y) ^ 2 =
      (2 ^ n : ℝ) * ∑ y : Fin n → Bool, v y ^ 2 := by
    have hsq : ∀ x : Fin n → Bool,
        (∑ y : Fin n → Bool, boolSign ℝ (ip2Mat n x y) * v y) ^ 2 =
          ∑ y₁ : Fin n → Bool, ∑ y₂ : Fin n → Bool,
            v y₁ * v y₂ * (boolSign ℝ (ip2Mat n y₁ x) * boolSign ℝ (ip2Mat n y₂ x)) := fun x => by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y₂ _ => ?_
      simp only [ip2Mat]
      rw [ip2_symm (List.ofFn x) (List.ofFn y₁), ip2_symm (List.ofFn x) (List.ofFn y₂)]
      ring
    rw [Finset.sum_congr rfl fun x _ => hsq x, Finset.sum_comm]
    have h2 : ∑ y₁ : Fin n → Bool, ∑ x : Fin n → Bool, ∑ y₂ : Fin n → Bool,
          v y₁ * v y₂ * (boolSign ℝ (ip2Mat n y₁ x) * boolSign ℝ (ip2Mat n y₂ x)) =
        ∑ y₁ : Fin n → Bool, ∑ y₂ : Fin n → Bool,
          v y₁ * v y₂ * (∑ x : Fin n → Bool, boolSign ℝ (ip2Mat n y₁ x) *
            boolSign ℝ (ip2Mat n y₂ x)) := by
      refine Finset.sum_congr rfl fun y₁ _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y₂ _ => (Finset.mul_sum _ _ _).symm
    rw [h2]
    simp_rw [ip2Mat_row_orthogonality]
    calc
      ∑ y₁ : Fin n → Bool, ∑ y₂ : Fin n → Bool,
          v y₁ * v y₂ * (if y₁ = y₂ then (2 ^ n : ℝ) else 0)
          = ∑ y₁ : Fin n → Bool, ∑ y₂ : Fin n → Bool,
              if y₂ = y₁ then (2 ^ n : ℝ) * v y₁ ^ 2 else 0 := by
            refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => ?_
            by_cases hy : y₁ = y₂
            · subst hy; simp; ring
            · simp [hy, Ne.symm hy]
      _ = ∑ y₁ : Fin n → Bool, (2 ^ n : ℝ) * v y₁ ^ 2 :=
            Finset.sum_congr rfl fun y₁ _ => by simp
      _ = (2 ^ n : ℝ) * ∑ y₁ : Fin n → Bool, v y₁ ^ 2 := (Finset.mul_sum _ _ _).symm
  exact hsq_or_eq (heq := heq)
where
  hsq_or_eq {a b : ℝ} (heq : a = b) : a ≤ b := le_of_eq heq

/-- **Exponential Sign-Rank Lower Bound for `ip2Mat n` (`ip2Mat_signRank_lb`):**
`2 ^ n ≤ (signRank (ip2Mat n)) ^ 2` and `2 ^ (n / 2) ≤ signRank (ip2Mat n)`. -/
theorem ip2Mat_signRank_lb (n : Nat) :
    2 ^ n ≤ (signRank (ip2Mat n)) ^ 2 ∧ 2 ^ (n / 2) ≤ signRank (ip2Mat n) := by
  have hfor := forster_signRank_nat_lb (B := 2 ^ n) (by simpa using ip2Mat_spectral_bound n)
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hfor
  have h2 : 2 ^ n ≤ (signRank (ip2Mat n)) ^ 2 :=
    Nat.le_of_mul_le_mul_right hfor (Nat.two_pow_pos n)
  have h3 : 2 ^ (n / 2) ≤ signRank (ip2Mat n) := by
    have hpow : (2 ^ (n / 2)) ^ 2 ≤ (signRank (ip2Mat n)) ^ 2 := by
      calc (2 ^ (n / 2)) ^ 2 = 2 ^ (2 * (n / 2)) := by rw [← Nat.pow_mul, Nat.mul_comm]
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
        _ ≤ (signRank (ip2Mat n)) ^ 2 := h2
    by_contra hlt
    exact absurd hpow (not_le.mpr (Nat.pow_lt_pow_left (Nat.lt_of_not_ge hlt) (by decide)))
  exact ⟨h2, h3⟩

/-- **Unconditional Exponential `THR ∘ SYM` Lower Bound on `ip2Mat n` (`ip2_thr_sym_exp_lb`):**
Every arbitrary-real-weight `Depth2THRSymCircuit n n` computing `ip2Mat n` with `∀ j, boundA ≤ B`
must satisfy `2 ^ n ≤ (C.size * (B + 1) + 1) ^ 2` and `2 ^ (n / 2) ≤ C.size * (B + 1) + 1`. -/
theorem ip2_thr_sym_exp_lb {n B : Nat} (C : Depth2THRSymCircuit n n)
    (hB : ∀ j, (C.gates j).boundA ≤ B) (heval : C.eval = ip2Mat n) :
    2 ^ n ≤ (C.size * (B + 1) + 1) ^ 2 ∧ 2 ^ (n / 2) ≤ C.size * (B + 1) + 1 := by
  have hsig : signRank (ip2Mat n) ≤ C.size * (B + 1) + 1 := by
    rw [← heval]; exact (kw95_thr_sym_signRank_le C hB).2
  exact ⟨(ip2Mat_signRank_lb n).1.trans (Nat.pow_le_pow_left hsig 2),
    (ip2Mat_signRank_lb n).2.trans hsig⟩

/-- Specialization of `ip2_thr_sym_exp_lb` to concrete `Depth2THRLitSymCircuit n n`:
`2 ^ (n / 2) ≤ C.size * (n + 1) + 1`. -/
theorem ip2_thr_litSym_exp_lb {n : Nat} (C : Depth2THRLitSymCircuit n n)
    (heval : C.eval = ip2Mat n) :
    2 ^ n ≤ (C.size * (n + 1) + 1) ^ 2 ∧ 2 ^ (n / 2) ≤ C.size * (n + 1) + 1 :=
  ip2_thr_sym_exp_lb C.toDepth2THRSymCircuit (fun _ => le_rfl) heval

/-- **Unconditional Exponential `THR ∘ NearlySym_k` Lower Bound on `ip2Mat n`:**
Every arbitrary-real-weight `Depth2THRNearlySymCircuit k n n` with `∀ j r, boundA r ≤ B`
computing `ip2Mat n` satisfies `2 ^ (n / 2) ≤ C.size * (B + 1) ^ k + 1`. -/
theorem ip2_thr_nearlySym_exp_lb {k n B : Nat} (C : Depth2THRNearlySymCircuit k n n)
    (hB : ∀ j r, (C.gates j).boundA r ≤ B) (heval : C.eval = ip2Mat n) :
    2 ^ n ≤ (C.size * (B + 1) ^ k + 1) ^ 2 ∧ 2 ^ (n / 2) ≤ C.size * (B + 1) ^ k + 1 := by
  have hsig : signRank (ip2Mat n) ≤ C.size * (B + 1) ^ k + 1 := by
    rw [← heval]; exact (kw95_thr_nearlySym_signRank_le C hB).2
  exact ⟨(ip2Mat_signRank_lb n).1.trans (Nat.pow_le_pow_left hsig 2),
    (ip2Mat_signRank_lb n).2.trans hsig⟩

/-- **Unconditional Exponential `THR ∘ MOD_m` Lower Bound on `ip2Mat n`:**
Every arbitrary-real-weight `Depth2THRModCircuit m n n` computing `ip2Mat n` satisfies
`2 ^ (n / 2) ≤ C.size * m + 1`. -/
theorem ip2_thr_modM_exp_lb {m n : Nat} (C : Depth2THRModCircuit m n n)
    (heval : C.eval = ip2Mat n) :
    2 ^ n ≤ (C.size * m + 1) ^ 2 ∧ 2 ^ (n / 2) ≤ C.size * m + 1 := by
  have hsig : signRank (ip2Mat n) ≤ C.size * m + 1 := by
    rw [← heval]; exact (kw95_thr_modM_signRank_le C).2
  exact ⟨(ip2Mat_signRank_lb n).1.trans (Nat.pow_le_pow_left hsig 2),
    (ip2Mat_signRank_lb n).2.trans hsig⟩

/-- `n`-bit identity (equality) communication matrix `x = y` on `(Fin n → Bool) × (Fin n → Bool)`. -/
def idMat (n : Nat) : CommMat (Fin n → Bool) (Fin n → Bool) :=
  fun x y => decide (x = y)

/-- `n`-bit set-disjointness matrix `∀ i, ¬(x i ∧ y i)` on `(Fin n → Bool) × (Fin n → Bool)`. -/
def disjMat (n : Nat) : CommMat (Fin n → Bool) (Fin n → Bool) :=
  fun x y => decide (∀ i : Fin n, !(x i && y i))

/-- Over every field `F`, `toMat01 F (idMat n)` is the identity matrix, of exact rank `2 ^ n`. -/
theorem idMat_fpRank_eq (F : Type*) [Field F] (n : Nat) :
    (toMat01 F (idMat n)).rank = 2 ^ n := by
  classical
  have h1 : toMat01 F (idMat n) = (1 : Matrix (Fin n → Bool) (Fin n → Bool) F) := by
    ext x y
    by_cases h : x = y <;> simp [toMat01, idMat, boolZeroOne, Matrix.one_apply, h]
  rw [h1, Matrix.rank_one, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- `idMat n` has `2 ^ n` distinct rows. -/
theorem idMat_distinctRows_eq (n : Nat) : distinctRowCount (idMat n) = 2 ^ n := by
  classical
  have hinj : Function.Injective (idMat n) := fun x₁ x₂ heq =>
    (by simpa [idMat] using congrFun heq x₁ : x₂ = x₁).symm
  rw [distinctRowCount, Finset.card_image_of_injective _ hinj, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- `disjMat n` has `2 ^ n` distinct rows (since for `x₁ ≠ x₂`, the complement of `x₁` separates them). -/
theorem disjMat_distinctRows_eq (n : Nat) : distinctRowCount (disjMat n) = 2 ^ n := by
  classical
  have hdiag : ∀ x : Fin n → Bool, disjMat n x (fun i => !(x i)) = true := fun x => by
    simp only [disjMat, decide_eq_true_eq]
    intro i; cases x i <;> rfl
  have hinj : Function.Injective (disjMat n) := fun x₁ x₂ heq => by
    have hx₂ : disjMat n x₂ (fun i => !(x₁ i)) = true := (congrFun heq _) ▸ hdiag x₁
    have hx₁ : disjMat n x₁ (fun i => !(x₂ i)) = true := (congrFun heq _).symm ▸ hdiag x₂
    ext i
    have a := of_decide_eq_true hx₂ i
    have b := of_decide_eq_true hx₁ i
    cases hx1 : x₁ i <;> cases hx2 : x₂ i <;> simp [hx1, hx2] at a b ⊢
  rw [distinctRowCount, Finset.card_image_of_injective _ hinj, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- **Unconditional Exponential `MOD_p ∘ SYM` Lower Bound on `IDₙ` (`id_modP_sym_exp_lb`):**
For every prime `p` (`[Fact p.Prime]`), any `Depth2ModPSymCircuit p n n` computing `idMat n` with
`∀ j, boundA ≤ B` satisfies `2 ^ n ≤ p * (1 + (C.size * (B + 1) + 1) ^ (p - 1))`, and for
standard `acc r = decide (r ≠ 0)` satisfies `2 ^ n ≤ (C.size * (B + 1)) ^ (p - 1)`. -/
theorem id_modP_sym_exp_lb {p n B : Nat} [Fact p.Prime] (C : Depth2ModPSymCircuit p n n)
    (hB : ∀ j, (C.gates j).boundA ≤ B) (heval : C.eval = idMat n) :
    2 ^ n ≤ p * (1 + (C.size * (B + 1) + 1) ^ (p - 1)) ∧
      (C.acc = (fun r => decide (r ≠ 0)) → 2 ^ n ≤ (C.size * (B + 1)) ^ (p - 1)) := by
  have hr := kw95_modP_sym_fpRank_le C hB
  rw [heval, idMat_fpRank_eq (ZMod p) n] at hr
  refine ⟨hr, fun hacc => ?_⟩
  have hnz := kw95_modP_sym_nonzero_fpRank_le C hacc hB
  rwa [heval, idMat_fpRank_eq (ZMod p) n] at hnz

/-- **`SYM ∘ SYM` / `ANY ∘ SYM` Row-Count Lower Bound on `IDₙ` (`id_sym_sym_size_lb`):**
Any `Depth2SymSymCircuit n n` computing `idMat n` with `∀ j, boundA ≤ B` satisfies
`2 ^ n ≤ (B + 1) ^ C.size`. -/
theorem id_sym_sym_size_lb {n B : Nat} (C : Depth2SymSymCircuit n n)
    (hB : ∀ j, (C.gates j).boundA ≤ B) (heval : C.eval = idMat n) :
    2 ^ n ≤ (B + 1) ^ C.size := by
  have hr := kw95_sym_sym_distinctRows_le C hB
  rwa [heval, idMat_distinctRows_eq n] at hr

/-! ## Section 5: Linear-Size Upper Bounds and Unconditional Depth-2 Separations -/

/-- Explicit `n`-gate `Depth2THRLitSymCircuit n n` computing `idMat n` using equality checks
`(x i == y i)` on single variable pairs (`boundA = 1`, `weights = 1`, `threshold = n`). -/
def idTHRLitSymCircuit (n : Nat) : Depth2THRLitSymCircuit n n where
  size := n
  gates := fun i =>
    { varsA := {i}
      negA := fun _ => false
      varsB := {i}
      negB := fun _ => false
      pred := fun k => decide (k ≠ 1) }
  weights := fun _ => 1
  threshold := (n : ℝ)

/-- **`IDₙ ∈ THR ∘ SYM` in Size `n` (`id_in_thr_sym_linear`):**
`idTHRLitSymCircuit n` has size `n` and evaluates to `idMat n`. -/
theorem id_in_thr_sym_linear (n : Nat) :
    (idTHRLitSymCircuit n).size = n ∧ (idTHRLitSymCircuit n).eval = idMat n := by
  refine ⟨rfl, funext fun x => funext fun y => ?_⟩
  have hsingleton : ∀ (i : Fin n) (f : Fin n → Bool),
      (({i} : Finset (Fin n)).filter (fun a => xor (f a) false)).card = if f i then 1 else 0 := by
    intro i f
    rw [Finset.card_filter, Finset.sum_singleton]
    cases f i <;> rfl
  have hgate : ∀ i : Fin n, ((idTHRLitSymCircuit n).gates i).eval x y = decide (x i = y i) := fun i => by
    dsimp only [LitSymGate.eval, idTHRLitSymCircuit, LitSymGate.countA, LitSymGate.countB]
    simp only [hsingleton i x, hsingleton i y]
    cases x i <;> cases y i <;> rfl
  change decide ((n : ℝ) ≤
      ∑ j : Fin n, (1 : ℝ) * boolZeroOne ℝ (((idTHRLitSymCircuit n).gates j).eval x y)) =
    decide (x = y)
  have hsum : ∑ i : Fin n, (1 : ℝ) * boolZeroOne ℝ (((idTHRLitSymCircuit n).gates i).eval x y) =
      ((Finset.univ.filter (fun i : Fin n => x i = y i)).card : ℝ) := by
    have hterm : ∀ i : Fin n,
        (1 : ℝ) * boolZeroOne ℝ (((idTHRLitSymCircuit n).gates i).eval x y) =
          if x i = y i then 1 else 0 := fun i => by
      rw [hgate i, one_mul]
      by_cases h : x i = y i <;> simp [boolZeroOne, h]
    simp_rw [hterm, Finset.sum_boole]
  rw [hsum]
  by_cases hxy : x = y
  · subst hxy; simp
  · obtain ⟨i0, hi0⟩ : ∃ i : Fin n, x i ≠ y i := by
      by_contra hnone; exact hxy (funext fun i => not_not.mp fun hne => hnone ⟨i, hne⟩)
    have hsub : Finset.univ.filter (fun i : Fin n => x i = y i) ⊂ Finset.univ :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq => by
        have hmem : i0 ∈ Finset.univ.filter (fun i : Fin n => x i = y i) := heq.symm ▸ Finset.mem_univ i0
        exact hi0 (Finset.mem_filter.mp hmem).2⟩
    have hltR : ((Finset.univ.filter (fun i : Fin n => x i = y i)).card : ℝ) < (n : ℝ) :=
      Nat.cast_lt.mpr (by simpa using Finset.card_lt_card hsub)
    simp [hxy, not_le.mpr hltR]

/-- Explicit `n`-gate `Depth2THRLitSymCircuit n n` computing `disjMat n` using `and2SymGate`s
with weights `-1` and threshold `0`. -/
noncomputable def disjTHRLitSymCircuit (n : Nat) : Depth2THRLitSymCircuit n n where
  size := n
  gates := fun i => and2SymGate n n i i true true
  weights := fun _ => -1
  threshold := 0

/-- **`DISJₙ ∈ THR ∘ SYM` in Size `n` (`disj_in_thr_sym_linear`):**
`disjTHRLitSymCircuit n` has size `n` and evaluates to `disjMat n`. -/
theorem disj_in_thr_sym_linear (n : Nat) :
    (disjTHRLitSymCircuit n).size = n ∧ (disjTHRLitSymCircuit n).eval = disjMat n := by
  refine ⟨rfl, funext fun x => funext fun y => ?_⟩
  change decide ((0 : ℝ) ≤
      ∑ j : Fin n, (-1 : ℝ) * boolZeroOne ℝ (((disjTHRLitSymCircuit n).gates j).eval x y)) =
    disjMat n x y
  have hsum : ∑ i : Fin n, (-1 : ℝ) *
        boolZeroOne ℝ (((disjTHRLitSymCircuit n).gates i).eval x y) =
      -((Finset.univ.filter (fun i : Fin n => (x i && y i) = true)).card : ℝ) := by
    have hterm : ∀ i : Fin n, (-1 : ℝ) *
        boolZeroOne ℝ (((disjTHRLitSymCircuit n).gates i).eval x y) =
        -(if (x i && y i) = true then (1 : ℝ) else 0) := fun i => by
      dsimp only [disjTHRLitSymCircuit]
      rw [and2SymGate_eval]
      cases hx : x i <;> cases hy : y i <;> simp [boolZeroOne]
    simp_rw [hterm, Finset.sum_neg_distrib, Finset.sum_boole]
  rw [hsum]
  dsimp only [disjMat]
  by_cases hdisj : ∀ i : Fin n, (!(x i && y i)) = true
  · have hempty : Finset.univ.filter (fun i : Fin n => (x i && y i) = true) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun i _ => by
        have hi := hdisj i; cases hxy : x i && y i <;> simp [hxy] at hi ⊢
    exact (decide_eq_true (by rw [hempty, Finset.card_empty, Nat.cast_zero, neg_zero])).trans
      (decide_eq_true hdisj).symm
  · have hne : (Finset.univ.filter (fun i : Fin n => (x i && y i) = true)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hempty
      exact hdisj fun i => by
        have hi := hempty (Finset.mem_univ i); cases hxy : x i && y i <;> simp [hxy] at hi ⊢
    have hpos : (0 : ℝ) < ((Finset.univ.filter (fun i : Fin n => (x i && y i) = true)).card : ℝ) :=
      Nat.cast_pos.mpr hne.card_pos
    exact (decide_eq_false (not_le.mpr (neg_lt_zero.mpr hpos))).trans (decide_eq_false hdisj).symm

/-- Explicit `n`-gate `Depth2Mod2And2Circuit n` computing `ip2Mat n` via `XOR_{i < n} (x i ∧ y i)`. -/
def ip2Mod2And2Circuit (n : Nat) : Depth2Mod2And2Circuit n where
  size := n
  idxA := id
  idxB := id
  signA := fun _ => true
  signB := fun _ => true
  bias := false

/-- **`IP₂ ∈ MOD₂ ∘ AND₂` (`⊆ SYM ∘ AND`) in Size `n` (`ip2_in_mod2_and_linear`):**
`ip2Mod2And2Circuit n` has size `n` and evaluates identically to `ip2Mat n` (and similarly embeds
into `Depth2SymSymCircuit n n` of size `n`). -/
theorem ip2_in_mod2_and_linear (n : Nat) :
    (ip2Mod2And2Circuit n).size = n ∧
      (ip2Mod2And2Circuit n).eval = ip2Mat n ∧
      (ip2Mod2And2Circuit n).toDepth2SymSymCircuit.eval = ip2Mat n := by
  have hev : (ip2Mod2And2Circuit n).eval = ip2Mat n := by
    funext x y
    rw [ip2Mat_eq_filter_card]
    change Bool.xor false (decide ((Finset.univ.filter (fun j : Fin n =>
      (decide (x j = true) && decide (y j = true)) = true)).card % 2 = 1)) =
      decide ((Finset.univ.filter (fun i : Fin n => (x i && y i) = true)).card % 2 = 1)
    rw [Bool.false_xor]
    have hfilt : Finset.univ.filter (fun j : Fin n =>
        (decide (x j = true) && decide (y j = true)) = true) =
        Finset.univ.filter (fun i : Fin n => (x i && y i) = true) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      cases x i <;> cases y i <;> simp
    rw [hfilt]
  exact ⟨rfl, hev, by rw [Depth2Mod2And2Circuit.toDepth2SymSymCircuit_eval, hev]⟩

/-- **Explicit Depth-`≤ 3` Linear-Size `TC⁰` Upper Bound for `ip2Mat n` (`ip2_in_tc0_depth3_linear`):**
Wraps `ThresholdAndNaturalProofsFrontier.ip2_in_TC0_depth3 (2 * n)`, giving a well-formed
depth-`≤ 3`, size-`≤ 4 * n + 2`, unit-weight `TC0Circuit` evaluating `ip2Mat n` on `List.ofFn x ++ List.ofFn y`. -/
theorem ip2_in_tc0_depth3_linear (n : Nat) :
    (ip2TC0Depth3Circuit (2 * n)).WellFormed ∧
      (ip2TC0Depth3Circuit (2 * n)).varCount = 2 * n ∧
      (ip2TC0Depth3Circuit (2 * n)).depth ≤ 3 ∧
      (ip2TC0Depth3Circuit (2 * n)).gates.length ≤ 4 * n + 2 ∧
      (ip2TC0Depth3Circuit (2 * n)).maxAbsWeight ≤ 1 ∧
      (∀ x y : Fin n → Bool,
        (ip2TC0Depth3Circuit (2 * n)).eval (List.ofFn x ++ List.ofFn y) = ip2Mat n x y) := by
  have h := ip2_in_TC0_depth3 (2 * n)
  refine ⟨h.1, h.2.1, h.2.2.1, by omega, h.2.2.2.2.1, fun x y => ?_⟩
  have hlen : (List.ofFn x ++ List.ofFn y).length = 2 * n := by
    simp [List.length_append, List.length_ofFn]; omega
  rw [h.2.2.2.2.2 (List.ofFn x ++ List.ofFn y) hlen,
    ip2Word_append_eq (List.length_ofFn (f := x)) (List.length_ofFn (f := y))]
  rfl

/-- **Unconditional Separation `THR ∘ SYM ⊊ MOD₂ ∘ AND₂` (`sep_mod2_and2_vs_thr_sym`):**
`ip2Mat n` admits an `n`-gate `MOD₂ ∘ AND₂` circuit (hence an `n`-gate `SYM ∘ AND` circuit),
whereas every arbitrary-real-weight `THR ∘ SYM` (`THR ∘ NearlySym_k`) circuit computing `ip2Mat n`
requires `2 ^ (n / 2) ≤ C.size * (B + 1) + 1` (`2 ^ (n / 2) ≤ C.size * (B + 1) ^ k + 1`). -/
theorem sep_mod2_and2_vs_thr_sym (n : Nat) :
    (∃ C : Depth2Mod2And2Circuit n, C.size = n ∧ C.eval = ip2Mat n ∧
      C.toDepth2SymSymCircuit.eval = ip2Mat n) ∧
    (∀ {B : Nat} (C : Depth2THRSymCircuit n n),
      (∀ j, (C.gates j).boundA ≤ B) → C.eval = ip2Mat n →
      2 ^ (n / 2) ≤ C.size * (B + 1) + 1) ∧
    (∀ {k B : Nat} (C : Depth2THRNearlySymCircuit k n n),
      (∀ j r, (C.gates j).boundA r ≤ B) → C.eval = ip2Mat n →
      2 ^ (n / 2) ≤ C.size * (B + 1) ^ k + 1) :=
  ⟨⟨ip2Mod2And2Circuit n, ip2_in_mod2_and_linear n⟩,
   fun C hB he => (ip2_thr_sym_exp_lb C hB he).2,
   fun C hB he => (ip2_thr_nearlySym_exp_lb C hB he).2⟩

/-- **Unconditional Separation `THR ∘ SYM ⊊ TC⁰₃` (`sep_tc0_depth3_vs_thr_sym`):**
`ip2Mat n` is computed by a depth-`≤ 3`, size-`≤ 4 * n + 2`, unit-weight `TC⁰` circuit while
forcing exponential size against arbitrary-weight `THR ∘ SYM`. -/
theorem sep_tc0_depth3_vs_thr_sym (n : Nat) :
    ((ip2TC0Depth3Circuit (2 * n)).WellFormed ∧
      (ip2TC0Depth3Circuit (2 * n)).depth ≤ 3 ∧
      (ip2TC0Depth3Circuit (2 * n)).gates.length ≤ 4 * n + 2 ∧
      (ip2TC0Depth3Circuit (2 * n)).maxAbsWeight ≤ 1 ∧
      (∀ x y : Fin n → Bool,
        (ip2TC0Depth3Circuit (2 * n)).eval (List.ofFn x ++ List.ofFn y) = ip2Mat n x y)) ∧
    (∀ {B : Nat} (C : Depth2THRSymCircuit n n),
      (∀ j, (C.gates j).boundA ≤ B) → C.eval = ip2Mat n →
      2 ^ (n / 2) ≤ C.size * (B + 1) + 1) := by
  have h := ip2_in_tc0_depth3_linear n
  exact ⟨⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩,
    fun C hB he => (ip2_thr_sym_exp_lb C hB he).2⟩

/-- **Unconditional Separation `THR ∘ SYM` vs `MOD_p ∘ SYM` on `IDₙ` (`sep_thr_sym_vs_modP_sym`):**
`idMat n` is computed by an explicit `n`-gate `Depth2THRLitSymCircuit n n` (with `{0, 1}` weights)
yet forces exponential size `2^n ≤ p * (1 + (C.size * (B + 1) + 1)^(p - 1))` against every prime
`MOD_p ∘ SYM` circuit (and `2^n ≤ (B + 1)^C.size` against arbitrary `Depth2SymSymCircuit n n`). -/
theorem sep_thr_sym_vs_modP_sym (n : Nat) :
    (∃ C : Depth2THRLitSymCircuit n n, C.size = n ∧ C.eval = idMat n) ∧
    (∀ (p : Nat) [Fact p.Prime] {B : Nat} (C : Depth2ModPSymCircuit p n n),
      (∀ j, (C.gates j).boundA ≤ B) → C.eval = idMat n →
      2 ^ n ≤ p * (1 + (C.size * (B + 1) + 1) ^ (p - 1))) ∧
    (∀ {B : Nat} (C : Depth2SymSymCircuit n n),
      (∀ j, (C.gates j).boundA ≤ B) → C.eval = idMat n →
      2 ^ n ≤ (B + 1) ^ C.size) :=
  ⟨⟨idTHRLitSymCircuit n, id_in_thr_sym_linear n⟩,
   fun _ [Fact _] {_} C hB he => (id_modP_sym_exp_lb C hB he).1,
   fun {_} C hB he => id_sym_sym_size_lb C hB he⟩

end PNP.KrauseWaackExpDepth2LowerBounds
