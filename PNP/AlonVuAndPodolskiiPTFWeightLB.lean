/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.AntiHadamardMatrixAndHastad94WeightLB

/-!
# Alon–Vu Asymmetric Anti-Hadamard Extremes and Podolskii `PTF_d` Weight Lower Bounds

Asymmetric `{0, 1}`-vs-`{-1, +1}` anti-Hadamard determinant extremes (Alon–Vu '97) and
super- and doubly-exponential degree-`d` polynomial threshold function (`PTF_d`) weight lower bounds
(Podolskii '09, '13):

1. **Alon–Vu `{0, 1}` Anti-Hadamard Extremes & Col-0 `LT_1` (`Section 1`):** bordering identity
   `(borderPmOne M).det = 2^n * M.det`, cofactor bound `(2^(n-1) * |(M⁻¹) x j|)^2 ≤ n^n`, col-0
   `{0, 1} ↔ {-1, +1}` reduction, and unimodular `{0, 1}` family `hastad01Mat k` (`N^{(1/4 - o(1)) N}`;
   note Alon–Vu's `N^{(1/2 - o(1)) N}` lower-bound construction is explicitly noted as unformalized).
2. **`PTF_d` Engine & Parity Symmetrization (`Section 2`):** `PolyExpr n`, `HasDegBound`, `weight`,
   exact affine substitution `substPoly`, and group-sign symmetrization `filterGroupsOdd`.
3. **Podolskii '13 `GT` (`2^{Ω(2^{n/4})}`) (`Section 3`):** alternating `ordGT`/`buildAltTuples`,
   `altChainInduction`, and `W(f, d) ≥ 2 ^ ((k_d - 2) ∏ k_i) / 2^d` (`k_i = 2, k_d = 4`).
4. **Podolskii '09 `n^{Ω(n^d)}` via `hastadMat` (`Section 4`):** `hastadMat r` + signed-binary
   perturbation `vStar09 r` beneath `d - 1` `GT` blocks (`2 ^ (hastadWeightExp r * ∏ k_i) ≤ 2^d * W`).
The improved Podolskii '13 `g_1 / g_0` bound (`2^{Ω(2^{2n/5})}`), the `d ≤ (1 - ε) n` XOR degree
padding, and the concrete `decide` witnesses live in `PNP.Podolskii13ImprovedPTFWeightLB`, which
reuses the engine and alternating induction exported by this module.

## Attribution & References
- Noga Alon & Van H. Vu, *J. Combin. Theory Ser. A* 79(1):133–160, 1997, `doi:10.1006/jcta.1997.2780`.
- Vladimir V. Podolskii, *Problems Inform. Transmission* 45(1):46–53, 2009, `doi:10.1134/S0032946009010062`.
- Vladimir V. Podolskii, *LMCS* 9(2:13):1–17, 2013, `doi:10.2168/LMCS-9(2:13)2013` (`arXiv:1204.2652`).
- Johan Håstad, *SIAM J. Discrete Math.* 7(3):484–492, 1994, `doi:10.1137/S0895480192235878`.
-/

namespace PNP.AlonVuAndPodolskiiPTFWeightLB

open scoped BigOperators Matrix
open PNP.ThresholdAndNaturalProofsFrontier (LTFGate)
open PNP.GHRWeightBoundMurogaCore (BoolVec bitInt bitReal bitInt_cast_real RealLTF ltfMaxWeight
  ltf_weight_natAbs_le_maxWeight ltfGate_weightedSum_eq_sum int_matrix_det_sq_le_of_abs_le_one
  pairVec)
open PNP.AntiHadamardMatrixAndHastad94WeightLB (intMatCast_mul intMatCast_one
  hastadP hastadQ hastadMat hastadMatInv hastadMat_entry_abs_le_one
  hastadMat_det_natAbs hastadMat_mul_inv hastadMatInv_mul hastadWeightExp
  hastadMat_inv_entry_ge)

/-! ## Section 1: Alon–Vu '97 Asymmetric `{0, 1}` Anti-Hadamard Extremes & Col-0 `LT_1` -/

/-- Matrix entrywise `{0, 1}` predicate. -/
def IsZeroOneMat {m n : Nat} (M : Matrix (Fin m) (Fin n) ℤ) : Prop := ∀ i j, M i j = 0 ∨ M i j = 1
private def IsPmOneMat {m n : Nat} (C : Matrix (Fin m) (Fin n) ℤ) : Prop := ∀ i j, C i j = -1 ∨ C i j = 1
private def borderPmOne {n : Nat} (M : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  Matrix.of fun i j =>
    Fin.cases
      (fun _ => 1)
      (fun r => Fin.cases (-1) (fun c => 2 * M r c - 1))
      i j
private theorem borderPmOne_isPmOne {n : Nat} {M : Matrix (Fin n) (Fin n) ℤ} (hM : IsZeroOneMat M) :
    IsPmOneMat (borderPmOne M) := by
  intro i j; refine Fin.cases (by right; simp [borderPmOne]) (fun r => Fin.cases (by left; simp [borderPmOne])
    (fun c => by simp only [borderPmOne, Matrix.of_apply, Fin.cases_succ]; rcases hM r c with h | h <;> simp [h]) j) i
private def shiftedBorder {n : Nat} (M : Matrix (Fin n) (Fin n) ℤ) (k : Nat) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  Matrix.of fun i j => Fin.cases (fun _ => 1)
    (fun r => if r.val < k then Fin.cases 0 (fun c => 2 * M r c) else Fin.cases (-1) (fun c => 2 * M r c - 1)) i j
private theorem shiftedBorder_zero {n : Nat} (M : Matrix (Fin n) (Fin n) ℤ) : shiftedBorder M 0 = borderPmOne M := by
  ext i j; refine Fin.cases (by simp [shiftedBorder, borderPmOne]) (fun r => by simp [shiftedBorder, borderPmOne]) i
private theorem det_updateRow_add_row {n : Nat} (A : Matrix (Fin n) (Fin n) ℤ) {i j : Fin n} (hij : i ≠ j) :
    (A.updateRow i (A i + A j)).det = A.det := by
  have hself : A.updateRow i (A i) = A := by ext r c; by_cases hr : r = i <;> simp [hr, Matrix.updateRow_ne]
  have hzero : (A.updateRow i (A j)).det = 0 :=
    Matrix.det_zero_of_row_eq hij (by ext c; simp [Matrix.updateRow_self, Matrix.updateRow_ne hij.symm])
  rw [Matrix.det_updateRow_add, hself, hzero, add_zero]
private theorem shiftedBorder_det_succ {n : Nat} (M : Matrix (Fin n) (Fin n) ℤ) (k : Nat) (hk : k < n) :
    (shiftedBorder M (k + 1)).det = (shiftedBorder M k).det := by
  let A := shiftedBorder M k; let kf : Fin n := ⟨k, hk⟩
  have hupd : shiftedBorder M (k + 1) = A.updateRow kf.succ (A kf.succ + A 0) := by
    ext i j; refine Fin.cases (by simp [A, shiftedBorder, Matrix.updateRow_ne (Fin.succ_ne_zero kf).symm])
      (fun r => ?_) i
    by_cases hr : r = kf
    · subst hr; simp only [shiftedBorder, A, Matrix.of_apply, Fin.cases_succ, Matrix.updateRow_self,
        Pi.add_apply, kf, Nat.lt_succ_self, Nat.lt_irrefl, ↓reduceIte]; refine Fin.cases (by simp) (fun c => by simp) j
    · have hiff : r.val < k + 1 ↔ r.val < k := by have : r.val ≠ k := fun h => hr (Fin.ext h); omega
      simp only [shiftedBorder, A, Matrix.updateRow_ne (fun h => hr (Fin.succ_inj.mp h)),
        Matrix.of_apply, Fin.cases_succ, hiff]
  rw [hupd, det_updateRow_add_row A (Fin.succ_ne_zero kf)]
private theorem shiftedBorder_det_ge {n : Nat} (M : Matrix (Fin n) (Fin n) ℤ) :
    ∀ k, (shiftedBorder M k).det = (borderPmOne M).det
  | 0 => by rw [shiftedBorder_zero]
  | k + 1 => if hk : k < n then (shiftedBorder_det_succ M k hk).trans (shiftedBorder_det_ge M k) else by
      have heq : shiftedBorder M (k + 1) = shiftedBorder M k := by
        ext i j; refine Fin.cases (by simp [shiftedBorder]) (fun r => ?_) i
        simp [shiftedBorder, show r.val ≤ k by omega, show r.val < k by omega]
      rw [heq, shiftedBorder_det_ge M k]
private theorem borderPmOne_det {n : Nat} (M : Matrix (Fin n) (Fin n) ℤ) :
    (borderPmOne M).det = (2 : ℤ) ^ n * M.det := by
  rw [← shiftedBorder_det_ge M n, Matrix.det_succ_column_zero]
  have h0 : (∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : Nat) * shiftedBorder M n i 0 *
        ((shiftedBorder M n).submatrix i.succAbove Fin.succ).det) =
      (-1 : ℤ) ^ 0 * shiftedBorder M n 0 0 *
        ((shiftedBorder M n).submatrix (0 : Fin (n + 1)).succAbove Fin.succ).det := by
    refine Finset.sum_eq_single 0 (fun i _ hi => ?_) (fun h => absurd (Finset.mem_univ 0) h)
    obtain ⟨r, rfl⟩ := Fin.eq_succ_of_ne_zero hi; simp [shiftedBorder]
  have hsub : (shiftedBorder M n).submatrix (0 : Fin (n + 1)).succAbove Fin.succ = (2 : ℤ) • M := by
    ext r c; simp [shiftedBorder, Fin.succAbove_zero]
  rw [h0, show shiftedBorder M n 0 0 = 1 by simp [shiftedBorder], hsub, Matrix.det_smul, Fintype.card_fin]; ring

/-- **Alon–Vu Asymmetric `{0, 1}` Determinant Upper Bound (`alonVu_01_det_sq_le`):**
for every `n × n` `{0, 1}` matrix `M`, `(2 ^ n * |det M|) ^ 2 ≤ (n + 1) ^ (n + 1)`
(beating Hadamard's `{-1, +1}` bound `n^n` by a `2^{-2n}` factor). -/
theorem alonVu_01_det_sq_le {n : Nat} {M : Matrix (Fin n) (Fin n) ℤ} (hM : IsZeroOneMat M) :
    (2 ^ n * M.det.natAbs) ^ 2 ≤ (n + 1) ^ (n + 1) := by
  have hhad := int_matrix_det_sq_le_of_abs_le_one (borderPmOne M) fun i j => by
    rcases borderPmOne_isPmOne hM i j with h | h <;> simp [h]
  rw [borderPmOne_det] at hhad
  have hnat : ((2 : ℤ) ^ n * M.det).natAbs = 2 ^ n * M.det.natAbs := by rw [Int.natAbs_mul, Int.natAbs_pow]; rfl
  simpa [hnat] using hhad
private theorem int_mat_mul_comm {n : Nat} {M B : Matrix (Fin n) (Fin n) ℤ} (hMB : M * B = 1) : B * M = 1 := by
  have hdet1 : M.det.natAbs = 1 := Nat.eq_one_of_mul_eq_one_right <| by
    rw [← Int.natAbs_mul, ← Matrix.det_mul, hMB, Matrix.det_one]; decide
  have hsq : M.det * M.det = 1 := by
    have := Int.natAbs_sq M.det; rw [hdet1] at this; norm_num at this; rw [← sq]; exact this.symm
  calc B * M = (1 : Matrix (Fin n) (Fin n) ℤ) * (B * M) := (Matrix.one_mul _).symm
    _ = (M.det • (M.det • (1 : Matrix (Fin n) (Fin n) ℤ))) * (B * M) := by rw [smul_smul, hsq, one_smul]
    _ = (M.det • (M.adjugate * M)) * (B * M) := by rw [(Matrix.adjugate_mul M).symm]
    _ = M.det • ((M.adjugate * (M * B)) * M) := by
        rw [Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
    _ = M.det • (M.det • 1) := by rw [hMB, Matrix.mul_one, Matrix.adjugate_mul]
    _ = 1 := by rw [smul_smul, hsq, one_smul]

/-- **Alon–Vu `χ_1(n) ≤ 2^{-(n-1)} n^{n/2}` Inverse Upper Bound (`alonVu_01_inv_entry_le`):**
every invertible `n × n` `{0, 1}` matrix `M` (`M * B = 1`, `n ≥ 1`) satisfies
`(2 ^ (n - 1) * |(B x j)|) ^ 2 ≤ n ^ n`. -/
theorem alonVu_01_inv_entry_le {n : Nat} (hn : 1 ≤ n) {M B : Matrix (Fin n) (Fin n) ℤ}
    (hM : IsZeroOneMat M) (hMB : M * B = 1) (x j : Fin n) : (2 ^ (n - 1) * (B x j).natAbs) ^ 2 ≤ n ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hdet1 : M.det.natAbs = 1 := Nat.eq_one_of_mul_eq_one_right <| by
    rw [← Int.natAbs_mul, ← Matrix.det_mul, hMB, Matrix.det_one]; decide
  have hBadj : B = M.det • M.adjugate := by
    have hsq : M.det * M.det = 1 := by
      have := Int.natAbs_sq M.det; rw [hdet1] at this; norm_num at this; rw [← sq]; exact this.symm
    calc B = 1 * B := (Matrix.one_mul B).symm
      _ = (M.det * M.det) • (1 * B) := by rw [hsq, one_smul]
      _ = M.det • (M.det • 1 * B) := by rw [Matrix.smul_mul, smul_smul]
      _ = M.det • ((M.adjugate * M) * B) := by rw [Matrix.adjugate_mul]
      _ = M.det • (M.adjugate * (M * B)) := by rw [Matrix.mul_assoc]
      _ = M.det • M.adjugate := by rw [hMB, Matrix.mul_one]
  have hBnat : (B x j).natAbs = (M.adjugate x j).natAbs := by
    rw [hBadj, Matrix.smul_apply, smul_eq_mul, Int.natAbs_mul, hdet1, one_mul]
  rw [hBnat, Matrix.adjugate_apply]; let eR : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 j
  let eC : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 x
  let C : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := (M.updateRow j (Pi.single x 1)).submatrix eR eC
  have hdetC : C.det.natAbs = (M.updateRow j (Pi.single x 1)).det.natAbs := by
    change (((M.updateRow j (Pi.single x 1)).submatrix eR id).submatrix id eC).det.natAbs = _
    rw [Matrix.det_permute', Matrix.det_permute, Int.natAbs_mul, Int.natAbs_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign eC) with hc | hc <;>
      rcases Int.units_eq_one_or (Equiv.Perm.sign eR) with hr | hr <;> simp [hc, hr]
  let S : Matrix (Fin m) (Fin m) ℤ := C.submatrix Fin.succ Fin.succ
  have hdetS : C.det = S.det := by
    rw [Matrix.det_succ_row_zero]
    have hsum : (∑ c : Fin (m + 1), (-1 : ℤ) ^ (c : Nat) * C 0 c * (C.submatrix Fin.succ c.succAbove).det) =
        (-1 : ℤ) ^ 0 * C 0 0 * (C.submatrix Fin.succ (0 : Fin (m + 1)).succAbove).det := by
      refine Finset.sum_eq_single 0 (fun c _ hc => ?_) (fun h => absurd (Finset.mem_univ 0) h)
      have hne : eC c ≠ x := fun h => hc (eC.injective (by simpa [eC] using h))
      simp [C, Matrix.submatrix_apply, eR, Pi.single_eq_of_ne hne]
    have hsub : C.submatrix Fin.succ (0 : Fin (m + 1)).succAbove = S := by ext r c; simp [S, Fin.succAbove_zero]
    rw [hsum, show C 0 0 = 1 by simp [C, eR, eC], hsub]; simp
  have hS01 : IsZeroOneMat S := fun r c => by
    have hne : eR r.succ ≠ j := fun h => Fin.succ_ne_zero r (eR.injective (h.trans (by simp [eR])))
    simp only [S, C, Matrix.submatrix_apply, Matrix.updateRow_ne hne]; exact hM (eR r.succ) (eC c.succ)
  have hbound := alonVu_01_det_sq_le hS01; rw [← hdetS, hdetC] at hbound; simpa using hbound

/-- Transform an `n × n` `{0, 1}` matrix `M` whose column `0` is all `1`s into an `n × n`
`{-1, +1}` matrix `C` with `C i 0 = 1` and `C i j = 2 * M i j - 1` for `1 ≤ j`. -/
def col0OnesToPmOne {n : Nat} (M : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => if j.val = 0 then 1 else 2 * M i j - 1

/-- Transform an `n × n` `{-1, +1}` matrix `C` (after normalizing column `0` to `+1`s) back to
an `n × n` `{0, 1}` matrix `M` with column `0` all `1`s and `M i j = (1 + C i j) / 2` for
`1 ≤ j`. -/
def pmOneCol0OnesToZeroOne {n : Nat} (C : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => if j.val = 0 then 1 else (1 + C i j) / 2

/-- Round-trip identity `pmOneCol0OnesToZeroOne (col0OnesToPmOne M) = M` when column `0` of `M`
is all `1`s. -/
theorem pmOneCol0OnesToZeroOne_leftInverse {n : Nat} {M : Matrix (Fin n) (Fin n) ℤ}
    (hcol0 : ∀ i, M i ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt⟩ = 1) :
    pmOneCol0OnesToZeroOne (col0OnesToPmOne M) = M := by
  ext i j; simp only [pmOneCol0OnesToZeroOne, col0OnesToPmOne, Matrix.of_apply]
  by_cases hj : j.val = 0
  · simp only [hj, ↓reduceIte]; have heq : j = ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt⟩ := Fin.ext hj
    rw [heq]; exact (hcol0 i).symm
  · simp only [hj, ↓reduceIte]; omega

/-- Column-`0` `= 1` `{0, 1}` matrix determinant identity:
`(col0OnesToPmOne M).det = 2 ^ (n - 1) * M.det` (by adding column `0` to columns `1 .. n - 1`
in the transpose). -/
theorem col0OnesToPmOne_det {n : Nat} (hn : 1 ≤ n) {M : Matrix (Fin n) (Fin n) ℤ}
    (hcol0 : ∀ i, M i ⟨0, hn⟩ = 1) : (col0OnesToPmOne M).det = (2 : ℤ) ^ (n - 1) * M.det := by
  let S (k : Nat) : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j =>
    if j.val = 0 then 1 else if j.val ≤ k then 2 * M i j else 2 * M i j - 1
  have hS0 : S 0 = col0OnesToPmOne M := by ext i j; by_cases hj : j.val = 0 <;> simp [S, col0OnesToPmOne, hj]
  have hSstep : ∀ k (hk : k + 1 < n), (S (k + 1)).det = (S k).det := by
    intro k hk; let jk : Fin n := ⟨k + 1, hk⟩; rw [← Matrix.det_transpose (S (k + 1)), ← Matrix.det_transpose (S k)]
    have hupd : (S (k + 1)).transpose =
        (S k).transpose.updateRow jk ((S k).transpose jk + (S k).transpose ⟨0, hn⟩) := by
      ext j i; by_cases hj : j = jk
      · subst hj; simp [S, Matrix.updateRow_self, jk, show ¬ k + 1 ≤ k by omega]
      · have hjne : j.val ≠ k + 1 := fun h => hj (Fin.ext h)
        simp [S, Matrix.updateRow_ne hj, show j.val ≤ k + 1 ↔ j.val ≤ k by omega]
    rw [hupd, det_updateRow_add_row _ (fun h => by have := congrArg Fin.val h; simp [jk] at this)]
  have hSall : ∀ k, (S k).det = (col0OnesToPmOne M).det := by
    intro k; induction k with | zero => rw [hS0] | succ k ih =>
      by_cases hk : k + 1 < n
      · rw [hSstep k hk, ih]
      · have heq : S (k + 1) = S k := by
          ext i j; by_cases hj : j.val = 0 <;>
            simp [S, hj, show j.val ≤ k + 1 by omega, show j.val ≤ k by omega]
        rw [heq, ih]
  rw [← hSall (n - 1)]
  let D : Matrix (Fin n) (Fin n) ℤ := Matrix.diagonal fun j : Fin n => if j.val = 0 then 1 else 2
  have hmul : M * D = S (n - 1) := by
    ext i j; rw [Matrix.mul_diagonal]; simp only [S, Matrix.of_apply]
    by_cases hj : j.val = 0
    · simp [show j = ⟨0, hn⟩ from Fin.ext hj, hcol0 i]
    · simp [hj, show j.val ≤ n - 1 by omega]; ring
  rw [← hmul, Matrix.det_mul, Matrix.det_diagonal]
  have hprod : (∏ j : Fin n, if j.val = 0 then (1 : ℤ) else 2) = (2 : ℤ) ^ (n - 1) := by
    let j0 : Fin n := ⟨0, hn⟩; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0)]
    simp only [j0, ↓reduceIte, one_mul]
    have hcongr : ∀ x ∈ Finset.univ.erase j0, (if x.val = 0 then (1 : ℤ) else 2) = 2 := fun x hx => by
      have hxne : x.val ≠ 0 := fun h => (Finset.mem_erase.mp hx).1 (Fin.ext h)
      simp [hxne]
    rw [Finset.prod_congr rfl hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j0),
      Finset.card_univ, Fintype.card_fin]
  rw [hprod, mul_comm]

/-- **Column-0 `= 1` `{0, 1}` Matrix to `(n - 1)`-Variable `LT_1` Weight Reduction
(`ltf_weight_lb_of_zeroOne_col0_ones`):** if `M` is an `(n + 1) × (n + 1)` `{0, 1}` matrix whose
column `0` is all `1`s and `M * B = 1`, then for any coordinate `k : Fin n` (`k.succ : Fin (n+1)`)
and any column `j`, there exists `gStar : RealLTF n` (on ONLY `n` Boolean inputs, without `2n`
doubling) whose every equivalent integer `LTFGate n` satisfies `(B k.succ j).natAbs ≤ 2 * ltfMaxWeight g`. -/
theorem ltf_weight_lb_of_zeroOne_col0_ones {n : Nat} {M B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ}
    (hM : IsZeroOneMat M) (hcol0 : ∀ i, M i 0 = 1) (hMB : M * B = 1) (k : Fin n) (j : Fin (n + 1)) :
    ∃ gStar : RealLTF n, ∀ g : LTFGate n, (∀ x : BoolVec n, g.eval x = gStar.eval x) →
    (B k.succ j).natAbs ≤ 2 * ltfMaxWeight g := by
  let s : Fin (n + 1) → ℝ := fun i => if 0 ≤ B k.succ i then 1 else -1
  let BReal := B.map (Int.cast : ℤ → ℝ); let MReal := M.map (Int.cast : ℤ → ℝ)
  have hMBReal : MReal * BReal = 1 := by dsimp only [MReal, BReal]; rw [← intMatCast_mul, hMB, intMatCast_one]
  let wStar : Fin (n + 1) → ℝ := BReal.mulVec s
  have hMw : MReal.mulVec wStar = s := by dsimp only [wStar]; rw [Matrix.mulVec_mulVec, hMBReal, Matrix.one_mulVec]
  let gStar : RealLTF n := { weights := fun c => wStar c.succ, threshold := - wStar 0 }
  refine ⟨gStar, fun g hcomp => ?_⟩
  let uInt : Fin (n + 1) → ℤ := Fin.cases (1 - 2 * g.threshold) (fun c => 2 * g.weights c)
  have hrow : ∀ i : Fin (n + 1), (1 : ℤ) ≤ (if 0 ≤ B k.succ i then (1 : ℤ) else -1) * (M.mulVec uInt) i := by
    intro i; let rowVec : BoolVec n := fun c => decide (M i c.succ = 1)
    have hrowBit : ∀ c : Fin n, bitInt (rowVec c) = M i c.succ := fun c => by
      rcases hM i c.succ with h | h <;> simp [rowVec, h, bitInt]
    have hMu : (M.mulVec uInt) i = 2 * (g.weightedSum rowVec - g.threshold) + 1 := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, ltfGate_weightedSum_eq_sum]
      simp only [hcol0 i, one_mul, uInt, Fin.cases_zero, Fin.cases_succ]
      rw [show (∑ c : Fin n, M i c.succ * (2 * g.weights c)) = 2 * ∑ c : Fin n, g.weights c * bitInt (rowVec c)
        by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by rw [hrowBit c]; ring]; ring
    have hgStar_row : gStar.weightedSum rowVec - gStar.threshold = s i := by
      unfold RealLTF.weightedSum gStar; dsimp only
      have h1 : (∑ c : Fin n, wStar c.succ * bitReal (rowVec c)) - (-wStar 0) = (MReal.mulVec wStar) i := by
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, show MReal i 0 = 1 by simp [MReal, hcol0 i], one_mul]
        have hsumR : (∑ c : Fin n, wStar c.succ * bitReal (rowVec c)) = ∑ c : Fin n, MReal i c.succ * wStar c.succ :=
          Finset.sum_congr rfl fun c _ => by
            have := congrArg (Int.cast : ℤ → ℝ) (hrowBit c); rw [bitInt_cast_real] at this
            rw [this]; simp [MReal, mul_comm]
        rw [hsumR]; ring
      rw [h1, hMw]
    by_cases hB : 0 ≤ B k.succ i
    · have hgStarT : gStar.eval rowVec = true := (RealLTF.eval_eq_true_iff gStar rowVec).mpr <| by
        unfold RealLTF.fires; linarith [hgStar_row, show s i = 1 by simp [s, hB]]
      have hgT : g.threshold ≤ g.weightedSum rowVec := of_decide_eq_true <| by
        change g.eval rowVec = true; rw [hcomp]; exact hgStarT
      simp only [hB, ↓reduceIte, one_mul]; omega
    · have hgStarF : gStar.eval rowVec = false := (RealLTF.eval_eq_false_iff gStar rowVec).mpr <| by
        unfold RealLTF.fires; linarith [hgStar_row, show s i = -1 by simp [s, hB]]
      have hgF : g.weightedSum rowVec < g.threshold := lt_of_not_ge <| of_decide_eq_false <| by
        change g.eval rowVec = false; rw [hcomp]; exact hgStarF
      simp only [hB, ↓reduceIte]; omega
  have hsum_eq : (∑ i : Fin (n + 1), B k.succ i * (M.mulVec uInt) i) = 2 * g.weights k := by
    simpa [Matrix.mulVec, dotProduct] using show (B.mulVec (M.mulVec uInt)) k.succ = 2 * g.weights k by
      rw [Matrix.mulVec_mulVec, int_mat_mul_comm hMB, Matrix.one_mulVec]; simp [uInt]
  have hsum_pos : (B k.succ j).natAbs ≤ 2 * g.weights k := by
    rw [← hsum_eq]
    have hterm : ∀ i : Fin (n + 1), ((B k.succ i).natAbs : ℤ) ≤ B k.succ i * (M.mulVec uInt) i := fun i => by
      have hi := hrow i; by_cases hB : 0 ≤ B k.succ i
      · simp only [hB, ↓reduceIte, one_mul] at hi; rw [Int.natAbs_of_nonneg hB]; nlinarith
      · simp only [hB, ↓reduceIte] at hi; rw [Int.ofNat_natAbs_of_nonpos (le_of_not_ge hB)]; nlinarith
    have hsingle := Finset.single_le_sum (f := fun i => (B k.succ i).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have hsumZ : ((∑ i : Fin (n + 1), (B k.succ i).natAbs : Nat) : ℤ) ≤
        ∑ i : Fin (n + 1), B k.succ i * (M.mulVec uInt) i := by
      rw [Nat.cast_sum]; exact Finset.sum_le_sum fun i _ => hterm i
    omega
  have hw := ltf_weight_natAbs_le_maxWeight g k
  have hnat2 : ((B k.succ j).natAbs : ℤ) ≤ 2 * ((ltfMaxWeight g : Nat) : ℤ) := by
    have := Int.le_natAbs (a := g.weights k); omega
  exact_mod_cast hnat2

/-- Explicit unimodular `(2 * 2^k) × (2 * 2^k)` `{0, 1}` anti-Hadamard block matrix
`[[hastadP k, hastadQ k], [1, 1]]` obtained by splitting `hastadMat k = P_k - Q_k`. -/
def hastad01Mat (k : Nat) : Matrix (Fin (2 * 2 ^ k)) (Fin (2 * 2 ^ k)) ℤ := Matrix.of fun i j =>
    let m := 2 ^ k
    if hi : i.val < m then
      if hj : j.val < m then bitInt (hastadP k ⟨i.val, hi⟩ ⟨j.val, hj⟩)
      else bitInt (hastadQ k ⟨i.val, hi⟩ ⟨j.val - m, by omega⟩)
    else
      if hj : j.val < m then if i.val - m = j.val then 1 else 0
      else if i.val - m = j.val - m then 1 else 0

/-- Every entry of `hastad01Mat k` lies in `{0, 1}`. -/
theorem hastad01Mat_isZeroOne (k : Nat) : IsZeroOneMat (hastad01Mat k) := fun i j => by
  unfold hastad01Mat; dsimp only [Matrix.of_apply]; split_ifs with hi hj hj2
  · cases hastadP k ⟨i.val, hi⟩ ⟨j.val, hj⟩ <;> simp [bitInt]
  · cases hastadQ k ⟨i.val, hi⟩ ⟨j.val - 2 ^ k, by omega⟩ <;> simp [bitInt]
  · right; rfl
  · left; rfl
  · right; rfl
  · left; rfl

/-- Explicit exact integer inverse of `hastad01Mat k`:
`[[B_k, -B_k * Q_k], [-B_k, I + B_k * Q_k]]` where `B_k = hastadMatInv k`. -/
def hastad01MatInv (k : Nat) : Matrix (Fin (2 * 2 ^ k)) (Fin (2 * 2 ^ k)) ℤ :=
  let m := 2 ^ k; let B := hastadMatInv k; let Q : Matrix (Fin m) (Fin m) ℤ := fun a b => bitInt (hastadQ k a b)
  let BQ := B * Q
  Matrix.of fun i j =>
    if hi : i.val < m then
      if hj : j.val < m then B ⟨i.val, hi⟩ ⟨j.val, hj⟩ else - BQ ⟨i.val, hi⟩ ⟨j.val - m, by omega⟩
    else if hj : j.val < m then - B ⟨i.val - m, by omega⟩ ⟨j.val, hj⟩
      else (if i.val - m = j.val - m then 1 else 0) + BQ ⟨i.val - m, by omega⟩ ⟨j.val - m, by omega⟩

/-- Exact inverse verification `hastad01Mat k * hastad01MatInv k = 1` for every `k ≥ 1`. -/
theorem hastad01Mat_mul_inv {k : Nat} (hk : 1 ≤ k) : hastad01Mat k * hastad01MatInv k = 1 := by
  let m := 2 ^ k; let B := hastadMatInv k; let P : Matrix (Fin m) (Fin m) ℤ := fun a b => bitInt (hastadP k a b)
  let Q : Matrix (Fin m) (Fin m) ℤ := fun a b => bitInt (hastadQ k a b)
  have hAB : (P - Q) * B = 1 := by
    have hA : P - Q = hastadMat k := by ext a b; rfl
    rw [hA, hastadMat_mul_inv hk]
  let e : Fin m ⊕ Fin m ≃ Fin (2 * m) := finSumFinEquiv.trans (finCongr (by omega : m + m = 2 * m))
  have heL : ∀ x : Fin m, (e (Sum.inl x)).val = x.val := fun _ => rfl
  have heR : ∀ x : Fin m, (e (Sum.inr x)).val = m + x.val := fun x => by simp [e, finSumFinEquiv, Nat.add_comm]
  have hna : ∀ u : Fin m, ¬ (m + u.val < m) := fun _ => by omega
  have hM : (hastad01Mat k).submatrix e e = Matrix.fromBlocks P Q 1 1 := by
    ext a b; rcases a with a | a <;> rcases b with b | b <;>
      simp [hastad01Mat, Matrix.fromBlocks, heL, heR, hna, P, Q, Matrix.one_apply, Fin.ext_iff, m]
  have hI : (hastad01MatInv k).submatrix e e = Matrix.fromBlocks B (-(B * Q)) (-B) (1 + B * Q) := by
    ext a b; rcases a with a | a <;> rcases b with b | b <;>
      simp [hastad01MatInv, Matrix.fromBlocks, heL, heR, hna, B, Q, Matrix.one_apply, Fin.ext_iff, m]
  have hMul : (hastad01Mat k * hastad01MatInv k).submatrix e e =
      (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℤ).submatrix e e := by
    rw [← Matrix.submatrix_mul_equiv _ _ e e e, hM, hI, Matrix.fromBlocks_multiply]
    have h11 : P * B + Q * (-B) = 1 := by rw [mul_neg, ← sub_eq_add_neg, ← sub_mul]; exact hAB
    have h12 : P * (-(B * Q)) + Q * (1 + B * Q) = 0 := by
      have hEq : P * (-(B * Q)) + Q * (1 + B * Q) = (1 - (P - Q) * B) * Q := by noncomm_ring
      rw [hEq, hAB, sub_self, zero_mul]
    have h21 : (1 : Matrix (Fin m) (Fin m) ℤ) * B + 1 * (-B) = 0 := by simp
    have h22 : (1 : Matrix (Fin m) (Fin m) ℤ) * (-(B * Q)) + 1 * (1 + B * Q) = 1 := by simp
    rw [h11, h12, h21, h22, Matrix.fromBlocks_one]; ext a b; simp [Matrix.one_apply, e.injective.eq_iff]
  ext i j; have h1 := congrFun (congrFun hMul (e.symm i)) (e.symm j)
  rw [Matrix.submatrix_apply, Matrix.submatrix_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h1; exact h1
private theorem hastad01Mat_det_natAbs {k : Nat} (hk : 1 ≤ k) : (hastad01Mat k).det.natAbs = 1 :=
  Nat.eq_one_of_mul_eq_one_right <| by
    rw [← Int.natAbs_mul, ← Matrix.det_mul, hastad01Mat_mul_inv hk, Matrix.det_one]; decide
private theorem hastad01Mat_inv_entry_ge {k : Nat} (hk : 2 ≤ k) : ∃ x : Fin (2 * 2 ^ k),
    (2 : ℤ) ^ (hastadWeightExp k) ≤
        |(hastad01MatInv k) x ⟨1, by have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega); omega⟩| := by
  obtain ⟨x0, hx0⟩ := hastadMat_inv_entry_ge hk; refine ⟨⟨x0.val, by omega⟩, ?_⟩
  have hm : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega); have hlt1 : (1 : Nat) < 2 ^ k := by omega
  simpa [hastad01MatInv, x0.isLt, hlt1] using hx0
private def antiHad01Witness4 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, 1; 0, 0, 1, 1; 0, 1, 0, 1; 1, 1, 1, 0]
private def antiHad01Witness4Inv : Matrix (Fin 4) (Fin 4) ℤ := !![2, -1, -1, 1; -1, 0, 1, 0; -1, 1, 0, 0; 1, 0, 0, 0]
private def antiHad01Witness8 : Matrix (Fin 8) (Fin 8) ℤ := !![0, 1, 1, 0, 0, 0, 0, 0; 0, 1, 1, 1, 1, 0, 0, 1;
     1, 1, 1, 1, 0, 1, 1, 0; 1, 0, 0, 0, 0, 1, 0, 1;
     0, 0, 0, 1, 1, 1, 1, 0; 1, 0, 0, 1, 0, 0, 1, 1;
     1, 0, 1, 0, 1, 0, 1, 0; 0, 1, 1, 0, 0, 0, 1, 1]
private def antiHad01Witness8Inv : Matrix (Fin 8) (Fin 8) ℤ :=
  !![7, -2, -3, 1, 2, 3, 0, -2; 18, -5, -8, 2, 6, 7, -1, -4;
     -17, 5, 8, -2, -6, -7, 1, 4; -6, 2, 3, -1, -2, -2, 0, 1;
     8, -2, -4, 1, 3, 3, 0, -2; -4, 1, 2, 0, -1, -2, 0, 1;
     2, -1, -1, 0, 1, 1, 0, 0; -3, 1, 1, 0, -1, -1, 0, 1]
private theorem antiHad01Witness_decide :
    antiHad01Witness4 * antiHad01Witness4Inv = 1 ∧ antiHad01Witness4Inv 0 0 = 2 ∧
    antiHad01Witness8 * antiHad01Witness8Inv = 1 ∧ antiHad01Witness8Inv 1 0 = 18 := by decide

/-! ## Section 2: Multivariate `PTF_d` Engine, Affine Substitution & Parity Symmetrization -/

/-- Formal sum of integer monomials `∑ (coeff, vars)` over `n` variables, representing a degree-`≤ d`
polynomial threshold gate with explicit coefficient `L₁` weight. -/
abbrev PolyExpr (n : Nat) := List (ℤ × List (Fin n))

/-- Evaluate a `PolyExpr n` at an integer vector `x : Fin n → ℤ`. -/
def PolyExpr.eval {n : Nat} (p : PolyExpr n) (x : Fin n → ℤ) : ℤ := (p.map fun t => t.1 * (t.2.map x).prod).sum

/-- Total `L₁` coefficient weight `∑ |c|` of a `PolyExpr n`. -/
def PolyExpr.weight {n : Nat} (p : PolyExpr n) : Nat := (p.map fun t => t.1.natAbs).sum

/-- Predicate asserting every monomial in `p` has length (degree) at most `d`. -/
def PolyExpr.HasDegBound {n : Nat} (p : PolyExpr n) (d : Nat) : Prop := ∀ t ∈ p, t.2.length ≤ d

/-- `PTF_d` sign-representation predicate over a domain predicate `dom : (Fin n → ℤ) → Prop`:
`p` has degree `≤ d` and `0 ≤ p.eval x ↔ f x = true` for all `x` in `dom`. -/
def IsPTF {n : Nat} (d : Nat) (dom : (Fin n → ℤ) → Prop) (f : (Fin n → ℤ) → Bool) (p : PolyExpr n) : Prop :=
  p.HasDegBound d ∧ ∀ x, dom x → (0 ≤ p.eval x ↔ f x = true)

/-- Boolean domain `{0, 1}^n` for `Fin n → ℤ`. -/
def IsBitVec {n : Nat} (x : Fin n → ℤ) : Prop := ∀ i, x i = 0 ∨ x i = 1
private def IsPmVec {n : Nat} (x : Fin n → ℤ) : Prop := ∀ i, x i = -1 ∨ x i = 1

/-- Scalar multiple `k * p` of a `PolyExpr`. -/
def PolyExpr.smul {n : Nat} (k : ℤ) (p : PolyExpr n) : PolyExpr n := p.map fun t => (k * t.1, t.2)

/-- Product of two `PolyExpr` values by distributing monomials. -/
def PolyExpr.mul {n : Nat} (a b : PolyExpr n) : PolyExpr n :=
  a.flatMap fun t1 => b.map fun t2 => (t1.1 * t2.1, t1.2 ++ t2.2)

/-- Linear combination `∑ (c, v)` represented as a `PolyExpr`. -/
def PolyExpr.ofLin {n : Nat} (l : List (ℤ × Fin n)) : PolyExpr n := l.map fun t => (t.1, [t.2])
private def substMonom {n m : Nat} (d : Nat) (sub : Fin n → List (ℤ × Fin m))
    (c : ℤ) (vs : List (Fin n)) : PolyExpr m :=
  let core := vs.foldl (fun acc v => PolyExpr.mul acc (PolyExpr.ofLin (sub v))) [(1, [])]
  PolyExpr.smul (c * (2 : ℤ) ^ (d - vs.length)) core

/-- Exact `2^d`-scaled affine substitution `substPoly d sub p`. -/
def substPoly {n m : Nat} (d : Nat) (sub : Fin n → List (ℤ × Fin m)) (p : PolyExpr n) : PolyExpr m :=
  p.flatMap fun t => substMonom d sub t.1 t.2
/-- Evaluating the empty polynomial expression yields `0`. -/
@[simp] theorem PolyExpr.eval_nil {n : Nat} (x : Fin n → ℤ) : PolyExpr.eval ([] : PolyExpr n) x = 0 := rfl
/-- Evaluating a cons polynomial expression adds the leading monomial to the tail. -/
@[simp] theorem PolyExpr.eval_cons {n : Nat} (t : ℤ × List (Fin n)) (p : PolyExpr n) (x : Fin n → ℤ) :
    PolyExpr.eval (t :: p) x = t.1 * (t.2.map x).prod + PolyExpr.eval p x := rfl
private theorem PolyExpr.eval_append {n : Nat} (p q : PolyExpr n) (x : Fin n → ℤ) :
    PolyExpr.eval (p ++ q) x = PolyExpr.eval p x + PolyExpr.eval q x := by
  induction p with | nil => simp | cons t p ih => simp only [List.cons_append, PolyExpr.eval_cons, ih]; ring
/-- The L₁ weight of the empty polynomial expression is `0`. -/
@[simp] theorem PolyExpr.weight_nil {n : Nat} : PolyExpr.weight ([] : PolyExpr n) = 0 := rfl
/-- The L₁ weight of a cons polynomial expression adds `|t.1|` to the tail weight. -/
@[simp] theorem PolyExpr.weight_cons {n : Nat} (t : ℤ × List (Fin n)) (p : PolyExpr n) :
    PolyExpr.weight (t :: p) = t.1.natAbs + PolyExpr.weight p := rfl
private theorem PolyExpr.weight_append {n : Nat} (p q : PolyExpr n) :
    PolyExpr.weight (p ++ q) = PolyExpr.weight p + PolyExpr.weight q := by
  induction p with | nil => simp | cons t p ih => simp only [List.cons_append, PolyExpr.weight_cons, ih]; omega
private theorem PolyExpr.smul_eval {n : Nat} (k : ℤ) (p : PolyExpr n) (x : Fin n → ℤ) :
    PolyExpr.eval (PolyExpr.smul k p) x = k * PolyExpr.eval p x := by
  induction p with
  | nil => simp [PolyExpr.smul]
  | cons t p ih => simp only [PolyExpr.smul, List.map_cons, PolyExpr.eval_cons] at ih ⊢; rw [ih]; ring
private theorem PolyExpr.smul_weight {n : Nat} (k : ℤ) (p : PolyExpr n) :
    PolyExpr.weight (PolyExpr.smul k p) = k.natAbs * PolyExpr.weight p := by
  induction p with
  | nil => simp [PolyExpr.smul]
  | cons t p ih => simp only [PolyExpr.smul, List.map_cons, PolyExpr.weight_cons] at ih ⊢; rw [ih, Int.natAbs_mul]; ring
private theorem PolyExpr.smul_deg {n d : Nat} (k : ℤ) {p : PolyExpr n} (hp : PolyExpr.HasDegBound p d) :
    PolyExpr.HasDegBound (PolyExpr.smul k p) d := by
  intro t ht; simp only [PolyExpr.smul, List.mem_map] at ht; obtain ⟨u, hu, rfl⟩ := ht; exact hp u hu
/-- Evaluation of a polynomial product is the product of the evaluations. -/
theorem PolyExpr.mul_eval {n : Nat} (a b : PolyExpr n) (x : Fin n → ℤ) :
    PolyExpr.eval (PolyExpr.mul a b) x = PolyExpr.eval a x * PolyExpr.eval b x := by
  induction a with
  | nil => simp [PolyExpr.mul]
  | cons t a ih =>
    have hcons : PolyExpr.mul (t :: a) b = (b.map fun t2 => (t.1 * t2.1, t.2 ++ t2.2)) ++ PolyExpr.mul a b := rfl
    have hmap : PolyExpr.eval (b.map fun t2 => (t.1 * t2.1, t.2 ++ t2.2)) x =
        t.1 * (t.2.map x).prod * PolyExpr.eval b x := by
      clear ih hcons a; induction b with | nil => simp | cons t2 b ihb =>
        simp only [List.map_cons, PolyExpr.eval_cons, List.map_append, List.prod_append] at ihb ⊢; rw [ihb]; ring
    rw [hcons, PolyExpr.eval_append, ih, PolyExpr.eval_cons, hmap]; ring
private theorem PolyExpr.mul_weight_le {n : Nat} (a b : PolyExpr n) :
    PolyExpr.weight (PolyExpr.mul a b) ≤ PolyExpr.weight a * PolyExpr.weight b := by
  induction a with
  | nil => simp [PolyExpr.mul]
  | cons t a ih =>
    have hcons : PolyExpr.mul (t :: a) b = (b.map fun t2 => (t.1 * t2.1, t.2 ++ t2.2)) ++ PolyExpr.mul a b := rfl
    have hmap : PolyExpr.weight (b.map fun t2 => (t.1 * t2.1, t.2 ++ t2.2)) = t.1.natAbs * PolyExpr.weight b := by
      clear ih hcons a; induction b with | nil => simp | cons t2 b ihb =>
        simp only [List.map_cons, PolyExpr.weight_cons, Int.natAbs_mul] at ihb ⊢; rw [ihb]; ring
    rw [hcons, PolyExpr.weight_append, PolyExpr.weight_cons, hmap, Nat.add_mul]; exact Nat.add_le_add_left ih _
/-- Degree bounds add under polynomial multiplication. -/
theorem PolyExpr.mul_deg {n da db : Nat} {a b : PolyExpr n}
    (ha : PolyExpr.HasDegBound a da) (hb : PolyExpr.HasDegBound b db) :
    PolyExpr.HasDegBound (PolyExpr.mul a b) (da + db) := fun t ht => by
  simp only [PolyExpr.mul, List.mem_flatMap, List.mem_map] at ht
  obtain ⟨t1, ht1, t2, ht2, rfl⟩ := ht; simp only [List.length_append]; exact Nat.add_le_add (ha t1 ht1) (hb t2 ht2)
/-- A linear form built by `PolyExpr.ofLin` has degree at most `1`. -/
theorem PolyExpr.ofLin_deg {n : Nat} (l : List (ℤ × Fin n)) : PolyExpr.HasDegBound (PolyExpr.ofLin l) 1 := by
  intro t ht; simp only [PolyExpr.ofLin, List.mem_map] at ht; obtain ⟨u, _, rfl⟩ := ht; simp
private theorem foldl_mul_ofLin_eval {n m : Nat} (sub : Fin n → List (ℤ × Fin m)) (x : Fin n → ℤ) (z : Fin m → ℤ)
    (hSub : ∀ v, PolyExpr.eval (PolyExpr.ofLin (sub v)) z = 2 * x v) (init : PolyExpr m) :
    ∀ (vs : List (Fin n)), PolyExpr.eval (vs.foldl (fun acc v => PolyExpr.mul acc (PolyExpr.ofLin (sub v))) init) z =
    PolyExpr.eval init z * (2 : ℤ) ^ vs.length * (vs.map x).prod
  | [] => by simp
  | v :: vs => by
    simp only [List.foldl_cons, List.length_cons, List.map_cons, List.prod_cons]
    rw [foldl_mul_ofLin_eval sub x z hSub (PolyExpr.mul init (PolyExpr.ofLin (sub v))) vs, PolyExpr.mul_eval,
      hSub v, pow_succ']; ring
private theorem foldl_mul_ofLin_weight_deg {n m : Nat} (sub : Fin n → List (ℤ × Fin m))
    (B : Nat) (hB : ∀ v, PolyExpr.weight (PolyExpr.ofLin (sub v)) ≤ B)
    (init : PolyExpr m) (d0 : Nat) (hd0 : PolyExpr.HasDegBound init d0) (vs : List (Fin n)) :
    let res := vs.foldl (fun acc v => PolyExpr.mul acc (PolyExpr.ofLin (sub v))) init
    PolyExpr.weight res ≤ PolyExpr.weight init * B ^ vs.length ∧ PolyExpr.HasDegBound res (d0 + vs.length) := by
  induction vs generalizing init d0 with
  | nil => exact ⟨by simp, by simpa using hd0⟩
  | cons v vs ih =>
    simp only [List.foldl_cons, List.length_cons]
    have ih' := ih (PolyExpr.mul init (PolyExpr.ofLin (sub v))) (d0 + 1)
      (PolyExpr.mul_deg hd0 (PolyExpr.ofLin_deg (sub v)))
    refine ⟨?_, by have := ih'.2; rwa [show d0 + 1 + vs.length = d0 + (vs.length + 1) by omega] at this⟩
    calc PolyExpr.weight (vs.foldl (fun acc v => PolyExpr.mul acc (PolyExpr.ofLin (sub v)))
            (PolyExpr.mul init (PolyExpr.ofLin (sub v))))
          ≤ PolyExpr.weight (PolyExpr.mul init (PolyExpr.ofLin (sub v))) * B ^ vs.length := ih'.1
        _ ≤ (PolyExpr.weight init * PolyExpr.weight (PolyExpr.ofLin (sub v))) * B ^ vs.length :=
            Nat.mul_le_mul_right _ (PolyExpr.mul_weight_le _ _)
        _ ≤ (PolyExpr.weight init * B) * B ^ vs.length := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hB v))
        _ = PolyExpr.weight init * B ^ (vs.length + 1) := by rw [pow_succ']; ring

/-- Exact `2 ^ d`-scaled evaluation of `substPoly d sub p`. -/
theorem substPoly_eval {n m : Nat} (d : Nat) (sub : Fin n → List (ℤ × Fin m))
    {p : PolyExpr n} (hp : PolyExpr.HasDegBound p d) (x : Fin n → ℤ) (z : Fin m → ℤ)
    (hSub : ∀ v, PolyExpr.eval (PolyExpr.ofLin (sub v)) z = 2 * x v) :
    PolyExpr.eval (substPoly d sub p) z = (2 : ℤ) ^ d * PolyExpr.eval p x := by
  induction p with
  | nil => simp [substPoly]
  | cons t p ih =>
    have hcons : substPoly d sub (t :: p) = substMonom d sub t.1 t.2 ++ substPoly d sub p := rfl
    have hm : PolyExpr.eval (substMonom d sub t.1 t.2) z = (2 : ℤ) ^ d * (t.1 * (t.2.map x).prod) := by
      unfold substMonom; rw [PolyExpr.smul_eval, foldl_mul_ofLin_eval sub x z hSub [(1, [])] t.2]
      have h1 : PolyExpr.eval ([(1, ([] : List (Fin m)))] : PolyExpr m) z = 1 := by simp
      have hle : t.2.length ≤ d := hp t List.mem_cons_self
      have hpow : (2 : ℤ) ^ (d - t.2.length) * (2 : ℤ) ^ t.2.length = (2 : ℤ) ^ d := by rw [← pow_add]; congr 1; omega
      rw [h1, one_mul]; calc t.1 * (2 : ℤ) ^ (d - t.2.length) * ((2 : ℤ) ^ t.2.length * (t.2.map x).prod)
          = t.1 * ((2 : ℤ) ^ (d - t.2.length) * (2 : ℤ) ^ t.2.length) * (t.2.map x).prod := by ring
        _ = (2 : ℤ) ^ d * (t.1 * (t.2.map x).prod) := by rw [hpow]; ring
    rw [hcons, PolyExpr.eval_append, ih (fun u hu => hp u (List.mem_cons_of_mem t hu)), PolyExpr.eval_cons, hm]; ring

/-- Weight bound `PolyExpr.weight (substPoly d sub p) ≤ B ^ d * PolyExpr.weight p` whenever
`2 ≤ B` and every `sub v` has weight `≤ B`. -/
theorem substPoly_weight_le {n m : Nat} (d B : Nat) (hB2 : 2 ≤ B)
    (sub : Fin n → List (ℤ × Fin m)) (hSub : ∀ v, PolyExpr.weight (PolyExpr.ofLin (sub v)) ≤ B)
    {p : PolyExpr n} (hp : PolyExpr.HasDegBound p d) :
    PolyExpr.weight (substPoly d sub p) ≤ B ^ d * PolyExpr.weight p := by
  induction p with
  | nil => simp [substPoly]
  | cons t p ih =>
    have hcons : substPoly d sub (t :: p) = substMonom d sub t.1 t.2 ++ substPoly d sub p := rfl
    rw [hcons, PolyExpr.weight_append, PolyExpr.weight_cons, Nat.mul_add]
    refine Nat.add_le_add ?_ (ih fun u hu => hp u (List.mem_cons_of_mem t hu))
    unfold substMonom; rw [PolyExpr.smul_weight]; have hspec := foldl_mul_ofLin_weight_deg sub B hSub [(1, [])] 0
      (fun u hu => by simp only [List.mem_singleton] at hu; subst hu; simp) t.2
    have hw1 : PolyExpr.weight ([(1, ([] : List (Fin m)))] : PolyExpr m) = 1 := by simp
    have hcore := hspec.1; rw [hw1, one_mul] at hcore; have hle : t.2.length ≤ d := hp t List.mem_cons_self
    have hpow2 : ((2 : ℤ) ^ (d - t.2.length)).natAbs = 2 ^ (d - t.2.length) := by rw [Int.natAbs_pow]; rfl
    have hprod : 2 ^ (d - t.2.length) * B ^ t.2.length ≤ B ^ d :=
      calc 2 ^ (d - t.2.length) * B ^ t.2.length ≤ B ^ (d - t.2.length) * B ^ t.2.length :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hB2 _)
        _ = B ^ (d - t.2.length + t.2.length) := (Nat.pow_add _ _ _).symm
        _ = B ^ d := by congr 1; omega
    rw [Int.natAbs_mul, hpow2]
    calc (t.1.natAbs * 2 ^ (d - t.2.length)) * PolyExpr.weight (t.2.foldl _ [(1, [])])
        ≤ (t.1.natAbs * 2 ^ (d - t.2.length)) * B ^ t.2.length := Nat.mul_le_mul_left _ hcore
      _ = (2 ^ (d - t.2.length) * B ^ t.2.length) * t.1.natAbs := by ring
      _ ≤ B ^ d * t.1.natAbs := Nat.mul_le_mul_right _ hprod
/-- Affine substitution `substPoly d sub` preserves a degree bound `d`. -/
theorem substPoly_hasDegBound {n m : Nat} (d : Nat) (sub : Fin n → List (ℤ × Fin m))
    {p : PolyExpr n} (hp : PolyExpr.HasDegBound p d) : PolyExpr.HasDegBound (substPoly d sub p) d := fun t ht => by
  simp only [substPoly, List.mem_flatMap] at ht; obtain ⟨u, hu, ht⟩ := ht; unfold substMonom at ht
  have hspec := foldl_mul_ofLin_weight_deg sub (Finset.univ.sup fun v => PolyExpr.weight (PolyExpr.ofLin (sub v)))
    (fun v => Finset.le_sup (f := fun w => PolyExpr.weight (PolyExpr.ofLin (sub w))) (Finset.mem_univ v))
    [(1, [])] 0 (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; simp) u.2
  have hlen := (PolyExpr.smul_deg (u.1 * (2 : ℤ) ^ (d - u.2.length)) hspec.2) t ht
  have hle : u.2.length ≤ d := hp u hu; omega
/-- Negate the coordinates of `z` indexed by the group `S` (the group sign-flip action). -/
def flipSign {m : Nat} (S : Finset (Fin m)) (z : Fin m → ℤ) (v : Fin m) : ℤ :=
  if v ∈ S then - z v else z v
private def filterGroupOdd {m : Nat} (S : Finset (Fin m)) (p : PolyExpr m) : PolyExpr m :=
  p.filter fun t => decide (t.2.countP (fun v => decide (v ∈ S)) % 2 = 1)
private def filterGroupEven {m : Nat} (S : Finset (Fin m)) (p : PolyExpr m) : PolyExpr m :=
  p.filter fun t => decide (t.2.countP (fun v => decide (v ∈ S)) % 2 = 0)
private theorem prod_map_flipSign {m : Nat} (S : Finset (Fin m)) (z : Fin m → ℤ) (vs : List (Fin m)) :
    (vs.map (flipSign S z)).prod = (-1 : ℤ) ^ (vs.countP fun v => decide (v ∈ S)) * (vs.map z).prod := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    simp only [List.map_cons, List.prod_cons, List.countP_cons, flipSign]; rw [ih]
    by_cases hv : v ∈ S <;> simp [hv, pow_succ] <;> ring
private theorem neg_one_pow_parity (k : Nat) : (-1 : ℤ) ^ k = if k % 2 = 1 then -1 else 1 := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [← two_mul, pow_mul]; simp
  · rw [pow_add, pow_mul]; simp
private theorem filterGroupOdd_even_decomp {m : Nat} (S : Finset (Fin m)) (p : PolyExpr m) (z : Fin m → ℤ) :
    PolyExpr.eval p z = PolyExpr.eval (filterGroupEven S p) z + PolyExpr.eval (filterGroupOdd S p) z ∧
    PolyExpr.eval p (flipSign S z) =
    PolyExpr.eval (filterGroupEven S p) z - PolyExpr.eval (filterGroupOdd S p) z := by
  induction p with
  | nil => simp [filterGroupEven, filterGroupOdd]
  | cons t p ih =>
    have hprod := prod_map_flipSign S z t.2; rw [neg_one_pow_parity] at hprod
    simp only [filterGroupEven, filterGroupOdd] at ih ⊢
    by_cases hodd : t.2.countP (fun v => decide (v ∈ S)) % 2 = 1
    · have hev : t.2.countP (fun v => decide (v ∈ S)) % 2 ≠ 0 := by omega
      simp only [List.filter_cons, decide_eq_true hodd, decide_eq_false hev, Bool.false_eq_true,
        ↓reduceIte, PolyExpr.eval_cons]
      simp only [hodd, ↓reduceIte] at hprod; rw [hprod, ih.1, ih.2]; constructor <;> ring
    · have hev : t.2.countP (fun v => decide (v ∈ S)) % 2 = 0 := by omega
      simp only [List.filter_cons, decide_eq_false hodd, decide_eq_true hev, Bool.false_eq_true,
        ↓reduceIte, PolyExpr.eval_cons]
      simp only [hodd, ↓reduceIte] at hprod; rw [hprod, one_mul, ih.1, ih.2]; constructor <;> ring
private theorem filter_weight_le {m : Nat} (pred : ℤ × List (Fin m) → Bool) :
    ∀ (p : PolyExpr m), PolyExpr.weight (p.filter pred) ≤ p.weight
  | [] => le_rfl
  | t :: p => by have ih := filter_weight_le pred p; by_cases h : pred t <;> simp [h, PolyExpr.weight_cons] <;> omega
private theorem filterGroupOdd_spec {m d : Nat} (S : Finset (Fin m)) (I : (Fin m → ℤ) → Prop) (f : (Fin m → ℤ) → Bool)
    (hI : ∀ z, I z → I (flipSign S z)) (hflip : ∀ z, I z → f (flipSign S z) = !(f z))
    {p : PolyExpr m} (hpDeg : PolyExpr.HasDegBound p d) (hpSign : ∀ z, I z → (0 ≤ PolyExpr.eval p z ↔ f z = true)) :
    PolyExpr.HasDegBound (filterGroupOdd S p) d ∧ PolyExpr.weight (filterGroupOdd S p) ≤ PolyExpr.weight p ∧
    (∀ t ∈ filterGroupOdd S p, t.2.countP (fun v => decide (v ∈ S)) % 2 = 1) ∧
    (∀ z, I z → ((0 < PolyExpr.eval (filterGroupOdd S p) z ↔ f z = true) ∧
    (0 ≤ PolyExpr.eval (filterGroupOdd S p) z ↔ f z = true) ∧
    (PolyExpr.eval (filterGroupOdd S p) z < 0 ↔ f z = false))) := by
  refine ⟨fun t ht => hpDeg t (List.mem_of_mem_filter ht), filter_weight_le _ p,
    fun t ht => by simp only [filterGroupOdd, List.mem_filter, decide_eq_true_eq] at ht; exact ht.2, fun z hz => ?_⟩
  obtain ⟨h1, h2⟩ := filterGroupOdd_even_decomp S p z; have hp1 := hpSign z hz
  have hp2 := hpSign (flipSign S z) (hI z hz); rw [hflip z hz] at hp2
  cases hfz : f z
  · simp only [hfz, Bool.false_eq_true, Bool.not_false] at hp1 hp2
    have hp1lt : PolyExpr.eval p z < 0 := lt_of_not_ge (fun h => absurd (hp1.mp h) (by decide))
    have hp2ge : 0 ≤ PolyExpr.eval p (flipSign S z) := hp2.mpr trivial
    have hBneg : PolyExpr.eval (filterGroupOdd S p) z < 0 := by linarith
    exact ⟨by simp only [Bool.false_eq_true, iff_false, not_lt]; exact le_of_lt hBneg,
      by simp only [Bool.false_eq_true, iff_false, not_le]; exact hBneg, by simpa [hfz] using hBneg⟩
  · simp only [hfz, Bool.not_true, Bool.false_eq_true] at hp1 hp2
    have hp1ge : 0 ≤ PolyExpr.eval p z := hp1.mpr trivial
    have hp2lt : PolyExpr.eval p (flipSign S z) < 0 := lt_of_not_ge (fun h => absurd (hp2.mp h) (by decide))
    have hBpos : 0 < PolyExpr.eval (filterGroupOdd S p) z := by linarith
    exact ⟨by simpa [hfz] using hBpos, by simpa [hfz] using le_of_lt hBpos,
      by simp only [Bool.true_eq_false, iff_false, not_lt]; exact le_of_lt hBpos⟩
/-- Keep only the monomials that meet every group in `gs` an odd number of times. -/
def filterGroupsOdd {m : Nat} (gs : List (Finset (Fin m))) (p : PolyExpr m) : PolyExpr m :=
  gs.foldl (fun acc S => filterGroupOdd S acc) p
private theorem filterGroupsOdd_props {m : Nat} : ∀ (gs : List (Finset (Fin m))) (p : PolyExpr m),
    (filterGroupsOdd gs p).weight ≤ p.weight ∧ (∀ d, p.HasDegBound d → (filterGroupsOdd gs p).HasDegBound d) ∧
    (∀ t ∈ filterGroupsOdd gs p, ∀ S ∈ gs, t.2.countP (fun v => decide (v ∈ S)) % 2 = 1) ∧
    (∀ t ∈ filterGroupsOdd gs p, t ∈ p)
  | [], p => ⟨le_rfl, fun _ h => h, fun _ _ _ h => absurd h (by simp), fun _ h => h⟩
  | S :: gs, p => by
    have ih := filterGroupsOdd_props gs (filterGroupOdd S p)
    have hmem : ∀ t ∈ filterGroupOdd S p, t ∈ p := fun t ht => List.mem_of_mem_filter ht
    have hoddS : ∀ t ∈ filterGroupOdd S p, t.2.countP (fun v => decide (v ∈ S)) % 2 = 1 :=
      fun t ht => by simp [filterGroupOdd] at ht; exact ht.2
    refine ⟨le_trans ih.1 (filter_weight_le _ p), fun d hp => ih.2.1 d (fun t ht => hp t (hmem t ht)),
      fun t ht S' hS' => ?_, fun t ht => hmem t (ih.2.2.2 t ht)⟩
    rcases List.mem_cons.mp hS' with rfl | hS''
    · exact hoddS t (ih.2.2.2 t ht)
    · exact ih.2.2.1 t ht S' hS''
private theorem sum_indicator_le_one_of_pairwise_disjoint {m : Nat} (v : Fin m) :
    ∀ (gs : List (Finset (Fin m))), gs.Pairwise Disjoint → (gs.map fun S => if v ∈ S then 1 else 0).sum ≤ 1
  | [], _ => by simp
  | S :: gs, hpw => by
    rw [List.pairwise_cons] at hpw
    by_cases hv : v ∈ S
    · have hrest : (gs.map fun S' => if v ∈ S' then 1 else 0).sum = 0 := by
        have hp1 := hpw.1; clear hpw; induction gs with
        | nil => simp
        | cons S' gs' ih =>
          have hv' : v ∉ S' := Finset.disjoint_left.mp (hp1 S' List.mem_cons_self) hv
          simp [hv', ih (fun T hT => hp1 T (List.mem_cons_of_mem S' hT))]
      simp [hv, hrest]
    · have ih := sum_indicator_le_one_of_pairwise_disjoint v gs hpw.2; simp [hv, ih]
private theorem countP_sum_le_length_of_pairwise_disjoint {m : Nat} (vs : List (Fin m))
    (gs : List (Finset (Fin m))) (hpw : gs.Pairwise Disjoint) :
    (gs.map fun S => vs.countP (fun v => decide (v ∈ S))).sum ≤ vs.length := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    have hsplit : (gs.map fun S => (v :: vs).countP (fun u => decide (u ∈ S))).sum =
        (gs.map fun S => if v ∈ S then 1 else 0).sum + (gs.map fun S => vs.countP (fun u => decide (u ∈ S))).sum := by
      clear ih hpw; induction gs with
      | nil => simp
      | cons S gs' ihg =>
        simp only [List.map_cons, List.sum_cons]; rw [ihg]; simp only [List.countP_cons, decide_eq_true_eq]
        split_ifs <;> omega
    rw [hsplit, List.length_cons]; have h1 := sum_indicator_le_one_of_pairwise_disjoint v gs hpw; omega
private def pickGroupVar {m : Nat} (S : Finset (Fin m)) (vs : List (Fin m)) : Option (Fin m) :=
  vs.find? fun v => decide (v ∈ S)
private theorem find?_eq_some_of_countP_pos {α : Type*} (p : α → Bool) :
    ∀ (l : List α), 1 ≤ l.countP p → ∃ a ∈ l, l.find? p = some a ∧ p a = true
  | [], h => by simp at h
  | a :: l, h => by
    by_cases ha : p a = true
    · exact ⟨a, List.mem_cons_self, by simp [List.find?, ha], ha⟩
    · have haF : p a = false := Bool.eq_false_iff.mpr ha
      have h' : 1 ≤ l.countP p := by
        simp only [List.countP_cons, haF, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h; exact h
      obtain ⟨b, hb, hfind, hpb⟩ := find?_eq_some_of_countP_pos p l h'
      exact ⟨b, List.mem_cons_of_mem a hb, by simp [List.find?, haF, hfind], hpb⟩
private theorem list_prod_map_erase {m : Nat} (z : Fin m → ℤ) {v : Fin m} :
    ∀ {vs : List (Fin m)}, v ∈ vs → (vs.map z).prod = z v * ((vs.erase v).map z).prod
  | [], hv => by simp at hv
  | u :: us, hv => by
    by_cases huv : u = v
    · subst huv; simp [List.erase_cons_head]
    · have hvus : v ∈ us := (List.mem_cons.mp hv).resolve_left (Ne.symm huv)
      simp only [List.erase_cons, beq_false_of_ne huv, Bool.false_eq_true, ↓reduceIte,
        List.map_cons, List.prod_cons, list_prod_map_erase z hvus]; ring
private theorem countP_erase_of_not_pred {α : Type*} [DecidableEq α] (q : α → Bool) {v : α}
    (hq : q v = false) : ∀ (vs : List α), (vs.erase v).countP q = vs.countP q
  | [] => rfl
  | u :: us => by
    by_cases huv : u = v
    · subst huv; simp [List.erase_cons_head, hq]
    · simp only [List.erase_cons, beq_false_of_ne huv, Bool.false_eq_true, ↓reduceIte,
        List.countP_cons, countP_erase_of_not_pred q hq us]
private theorem find?_erase_of_not_pred {α : Type*} [DecidableEq α] (q : α → Bool) {v : α}
    (hq : q v = false) : ∀ (vs : List α), (vs.erase v).find? q = vs.find? q
  | [] => rfl
  | u :: us => by
    by_cases huv : u = v
    · subst huv; simp [List.erase_cons_head, hq]
    · simp only [List.erase_cons, beq_false_of_ne huv, Bool.false_eq_true, ↓reduceIte, List.find?]
      cases q u <;> simp [find?_erase_of_not_pred q hq us]
private theorem prod_eq_pickGroupVar_prod {m : Nat} (z : Fin m → ℤ) :
    ∀ (gs : List (Finset (Fin m))) (vs : List (Fin m)), gs.Pairwise Disjoint → vs.length = gs.length →
    (∀ S ∈ gs, vs.countP (fun v => decide (v ∈ S)) = 1) →
    (vs.map z).prod = (gs.map fun S => match pickGroupVar S vs with | some v => z v | none => 0).prod
  | [], [], _, _, _ => by simp
  | [], _ :: _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, hlen, _ => by simp at hlen
  | S :: gs, vs, hpw, hlen, hcnt => by
    rw [List.pairwise_cons] at hpw
    have h1 : 1 ≤ vs.countP (fun v => decide (v ∈ S)) := by have := hcnt S List.mem_cons_self; omega
    obtain ⟨v, hvMem, hvFind, hvIn⟩ := find?_eq_some_of_countP_pos (fun u => decide (u ∈ S)) vs h1
    have hvInS : v ∈ S := of_decide_eq_true hvIn
    have hlen' : (vs.erase v).length = gs.length := by
      have := List.length_erase_of_mem hvMem; have := List.length_pos_of_mem hvMem; simp at hlen; omega
    have hcnt' : ∀ S' ∈ gs, (vs.erase v).countP (fun u => decide (u ∈ S')) = 1 := fun S' hS' => by
      have hvNot : v ∉ S' := Finset.disjoint_left.mp (hpw.1 S' hS') hvInS
      rw [countP_erase_of_not_pred (fun u => decide (u ∈ S')) (decide_eq_false hvNot) vs]
      exact hcnt S' (List.mem_cons_of_mem S hS')
    have ih := prod_eq_pickGroupVar_prod z gs (vs.erase v) hpw.2 hlen' hcnt'
    have hpickS : pickGroupVar S vs = some v := hvFind
    simp only [List.map_cons, List.prod_cons, hpickS, list_prod_map_erase z hvMem, ih]
    congr 1; congr 1; refine List.map_congr_left fun S' hS' => ?_
    have hvNot : v ∉ S' := Finset.disjoint_left.mp (hpw.1 S' hS') hvInS
    rw [pickGroupVar, pickGroupVar, find?_erase_of_not_pred (fun u => decide (u ∈ S')) (decide_eq_false hvNot) vs]
/-- Total coefficient of the monomials of `q` whose per-group variable pick equals `tup`. -/
def extractGroupCoeff {m : Nat} (gs : List (Finset (Fin m))) (q : PolyExpr m) (tup : List (Fin m)) : ℤ :=
  ((q.filter fun t => decide ((gs.map fun S => pickGroupVar S t.2) = tup.map some)).map Prod.fst).sum
private theorem sum_natAbs_extract_step {m : Nat} (gs : List (Finset (Fin m)))
    (t : ℤ × List (Fin m)) (q' : PolyExpr m) : ∀ l : List (List (Fin m)), l.Nodup →
    (l.map fun tup => (extractGroupCoeff gs (t :: q') tup).natAbs).sum ≤
    t.1.natAbs + (l.map fun tup => (extractGroupCoeff gs q' tup).natAbs).sum
  | [], _ => by simp
  | tup :: rest, hnd => by
    rw [List.nodup_cons] at hnd; let k := gs.map fun S => pickGroupVar S t.2
    by_cases hhit : k = tup.map some
    · have hmiss : ∀ r ∈ rest, k ≠ r.map some := fun r hr heq => hnd.1 <| by
        simpa [List.map_injective_iff.mpr (fun _ _ h => Option.some.inj h) (hhit.symm.trans heq)] using hr
      have hrest : (rest.map fun r => (extractGroupCoeff gs (t :: q') r).natAbs).sum =
          (rest.map fun r => (extractGroupCoeff gs q' r).natAbs).sum := by
        congr 1; refine List.map_congr_left fun r hr => ?_
        dsimp only [extractGroupCoeff]; rw [List.filter_cons, decide_eq_false (hmiss r hr)]; simp
      have hhead : (extractGroupCoeff gs (t :: q') tup).natAbs ≤
          t.1.natAbs + (extractGroupCoeff gs q' tup).natAbs := by
        dsimp only [extractGroupCoeff]; rw [List.filter_cons, decide_eq_true hhit]; simpa using Int.natAbs_add_le t.1 _
      simp only [List.map_cons, List.sum_cons]; rw [hrest]; omega
    · have hhead : extractGroupCoeff gs (t :: q') tup = extractGroupCoeff gs q' tup := by
        dsimp only [extractGroupCoeff]; rw [List.filter_cons, decide_eq_false hhit]; simp
      have ihr := sum_natAbs_extract_step gs t q' rest hnd.2
      simp only [List.map_cons, List.sum_cons]; rw [hhead]; omega
/-- Summing `|extractGroupCoeff|` over distinct tuples never exceeds the total weight of `q`. -/
theorem sum_natAbs_extractGroupCoeff_le {m : Nat} (gs : List (Finset (Fin m))) (q : PolyExpr m)
    (tups : List (List (Fin m))) (hnodup : tups.Nodup) :
    (tups.map fun tup => (extractGroupCoeff gs q tup).natAbs).sum ≤ PolyExpr.weight q := by
  induction q with
  | nil =>
    have h0 : ∀ l : List (List (Fin m)), (l.map fun tup => (extractGroupCoeff gs [] tup).natAbs).sum = 0 := fun l => by
      induction l with | nil => simp | cons _ _ _ => simp [extractGroupCoeff]
    simp [h0]
  | cons t q' ih =>
    simp only [PolyExpr.weight_cons]
    exact le_trans (sum_natAbs_extract_step gs t q' tups hnodup) (Nat.add_le_add_left ih _)
private theorem map_sum_eq_length_imp_eq_one {α : Type*} (f : α → Nat) :
    ∀ (l : List α), (∀ a ∈ l, 1 ≤ f a) → (l.map f).sum = l.length → ∀ a ∈ l, f a = 1
  | [], _, _, _, ha => absurd ha (by simp)
  | x :: l, hge, hsum, a, ha => by
    have hge_l : l.length ≤ (l.map f).sum := by
      clear ha hsum; induction l with
      | nil => simp
      | cons y ys ih =>
        have ih' := ih (fun b hb => hge b (by rcases List.mem_cons.mp hb with rfl | hb' <;> simp_all))
        have hy : 1 ≤ f y := hge y (by simp); simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
    have hx := hge x List.mem_cons_self; simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum
    have hfx : f x = 1 := by omega
    have hsuml : (l.map f).sum = l.length := by omega
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact hfx
    · exact map_sum_eq_length_imp_eq_one f l (fun b hb => hge b (List.mem_cons_of_mem x hb)) hsuml a ha'
private theorem prod_match_pickGroupVar_eq {m : Nat} (z : Fin m → ℤ)
    (gs : List (Finset (Fin m))) (vs : List (Fin m)) (tup : List (Fin m))
    (h : (gs.map fun S => pickGroupVar S vs) = tup.map some) :
    (gs.map fun S => match pickGroupVar S vs with | some v => z v | none => 0).prod = (tup.map z).prod := by
  have hcomp : (fun S => match pickGroupVar S vs with | some v => z v | none => 0) =
      (fun o => match o with | some v => z v | none => 0) ∘ (fun S => pickGroupVar S vs) := rfl
  rw [hcomp, ← List.map_map, h, List.map_map]; rfl
private theorem exists_ne_of_map_ne {α β γ : Type*} (f : α → γ) (g : β → γ) :
    ∀ (l1 : List α) (l2 : List β), l1.length = l2.length → l1.map f ≠ l2.map g →
    ∃ (i : Nat) (hi1 : i < l1.length) (hi2 : i < l2.length), f (l1[i]) ≠ g (l2[i])
  | [], [], _, hne => absurd rfl hne
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | a :: l1, b :: l2, hlen, hne => by
    by_cases h0 : f a = g b
    · have hne' : l1.map f ≠ l2.map g := fun heq => hne (by simp [List.map_cons, h0, heq])
      obtain ⟨i, hi1, hi2, hneq⟩ := exists_ne_of_map_ne f g l1 l2 (by simpa using hlen) hne'
      exact ⟨i + 1, Nat.succ_lt_succ hi1, Nat.succ_lt_succ hi2, hneq⟩
    · exact ⟨0, Nat.zero_lt_succ _, Nat.zero_lt_succ _, h0⟩
private theorem termShape_of_filterGroupsOdd {m : Nat} (gs : List (Finset (Fin m)))
    (hpw : gs.Pairwise Disjoint) {q : PolyExpr m} (hqDeg : PolyExpr.HasDegBound q gs.length)
    (hqOdd : ∀ t ∈ q, ∀ S ∈ gs, t.2.countP (fun v => decide (v ∈ S)) % 2 = 1) :
    ∀ t ∈ q, t.2.length = gs.length ∧ ∀ S ∈ gs, t.2.countP (fun v => decide (v ∈ S)) = 1 := by
  intro t ht; have h1 : ∀ S ∈ gs, 1 ≤ t.2.countP (fun v => decide (v ∈ S)) := fun S hS => by
    have := hqOdd t ht S hS; omega
  have hsum_ge : gs.length ≤ (gs.map fun S => t.2.countP (fun v => decide (v ∈ S))).sum := by
    clear hqOdd hqDeg hpw ht; induction gs with
    | nil => simp
    | cons S gs' ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have := h1 S List.mem_cons_self; have := ih (fun S' hS' => h1 S' (List.mem_cons_of_mem S hS')); omega
  have hsum_le := countP_sum_le_length_of_pairwise_disjoint t.2 gs hpw
  have hlen_le := hqDeg t ht; have hlen_eq : t.2.length = gs.length := by omega
  exact ⟨hlen_eq, map_sum_eq_length_imp_eq_one (fun S => t.2.countP (fun v => decide (v ∈ S))) gs h1 (by omega)⟩
private theorem prod_eq_zero_of_group_ne {m : Nat} (gs sub : List (Finset (Fin m)))
    (tupSub : List (Fin m)) (z : Fin m → ℤ) (vs : List (Fin m))
    (hLen : tupSub.length = sub.length) (hSub : ∀ S ∈ sub, S ∈ gs)
    (hcnt : ∀ S ∈ gs, vs.countP (fun v => decide (v ∈ S)) = 1)
    (hz : ∀ (i : Nat) (hi : i < sub.length), ∀ v ∈ sub[i], v ≠ tupSub[i]'(by omega) → z v = 0)
    (hne : (sub.map fun S => pickGroupVar S vs) ≠ tupSub.map some) :
    (gs.map fun S => match pickGroupVar S vs with | some v => z v | none => 0).prod = 0 := by
  obtain ⟨i, hi1, _, hneq⟩ := exists_ne_of_map_ne (fun S => pickGroupVar S vs) some sub tupSub hLen.symm hne
  have hcnt1 : 1 ≤ vs.countP (fun v => decide (v ∈ sub[i])) := by
    have := hcnt sub[i] (hSub sub[i] (List.getElem_mem hi1)); omega
  obtain ⟨v, _, hvFind, hvIn⟩ := find?_eq_some_of_countP_pos (fun u => decide (u ∈ sub[i])) vs hcnt1
  have hvpick : pickGroupVar sub[i] vs = some v := hvFind
  have hmem : (match pickGroupVar sub[i] vs with | some w => z w | none => 0) = 0 := by
    rw [hvpick]; exact hz i hi1 v (of_decide_eq_true hvIn) fun heq => hneq (by rw [hvpick, heq])
  exact List.prod_eq_zero (List.mem_map.mpr ⟨sub[i], hSub sub[i] (List.getElem_mem hi1), hmem⟩)
private theorem eval_slice_eq_sum_extractGroupCoeff {m : Nat}
    (pref : List (Finset (Fin m))) (Sl : Finset (Fin m)) (suff : List (Finset (Fin m)))
    (hpw : (pref ++ [Sl] ++ suff).Pairwise Disjoint)
    {q : PolyExpr m} (hqDeg : PolyExpr.HasDegBound q (pref ++ [Sl] ++ suff).length)
    (hqOdd : ∀ t ∈ q, ∀ S ∈ pref ++ [Sl] ++ suff, t.2.countP (fun v => decide (v ∈ S)) % 2 = 1)
    (tupPref tupSuff : List (Fin m)) (hLenP : tupPref.length = pref.length) (hLenS : tupSuff.length = suff.length)
    (z : Fin m → ℤ) (hzP : ∀ (i : Nat) (hi : i < pref.length), ∀ v ∈ pref[i], v ≠ tupPref[i]'(by omega) → z v = 0)
    (hzS : ∀ (i : Nat) (hi : i < suff.length), ∀ v ∈ suff[i], v ≠ tupSuff[i]'(by omega) → z v = 0) :
    PolyExpr.eval q z = ((tupPref.map z).prod * (tupSuff.map z).prod) *
    ∑ v ∈ Sl, extractGroupCoeff (pref ++ [Sl] ++ suff) q (tupPref ++ [v] ++ tupSuff) * z v := by
  let gs := pref ++ [Sl] ++ suff; have hshape := termShape_of_filterGroupsOdd gs hpw hqDeg hqOdd; clear hqDeg hqOdd
  induction q with
  | nil => simp [extractGroupCoeff]
  | cons t q ih =>
    have ih' := ih (fun u hu => hshape u (List.mem_cons_of_mem t hu))
    have htShape := hshape t List.mem_cons_self
    have hprod_t := prod_eq_pickGroupVar_prod z gs t.2 hpw htShape.1 htShape.2
    have hcntSl : 1 ≤ t.2.countP (fun v => decide (v ∈ Sl)) := by have := htShape.2 Sl (by simp [gs]); omega
    obtain ⟨v0, _, hv0pick, hv0In⟩ := find?_eq_some_of_countP_pos (fun u => decide (u ∈ Sl)) t.2 hcntSl
    by_cases hPS : (pref.map fun S => pickGroupVar S t.2) = tupPref.map some ∧
        (suff.map fun S => pickGroupVar S t.2) = tupSuff.map some
    · have hex : ∀ v ∈ Sl, extractGroupCoeff gs (t :: q) (tupPref ++ [v] ++ tupSuff) =
          (if v = v0 then t.1 else 0) + extractGroupCoeff gs q (tupPref ++ [v] ++ tupSuff) := fun v _ => by
        have hcond : (gs.map fun S => pickGroupVar S t.2) = (tupPref ++ [v] ++ tupSuff).map some ↔ v = v0 := by
          have hv0p : pickGroupVar Sl t.2 = some v0 := hv0pick
          simp only [gs, List.map_append, List.map_cons, List.map_nil, hv0p, hPS.1, hPS.2]
          refine ⟨fun h => ?_, fun h => h ▸ rfl⟩; rw [List.append_assoc, List.append_assoc] at h
          simpa using (congrArg List.head? (List.append_cancel_left h)).symm
        by_cases hv : v = v0
        · dsimp only [extractGroupCoeff]; rw [List.filter_cons, decide_eq_true (hcond.mpr hv)]; simp [hv]
        · dsimp only [extractGroupCoeff]; rw [List.filter_cons, decide_eq_false (fun h => hv (hcond.mp h))]; simp [hv]
      have hsum : (∑ v ∈ Sl, extractGroupCoeff gs (t :: q) (tupPref ++ [v] ++ tupSuff) * z v) =
          t.1 * z v0 + ∑ v ∈ Sl, extractGroupCoeff gs q (tupPref ++ [v] ++ tupSuff) * z v := by
        rw [show (∑ v ∈ Sl, extractGroupCoeff gs (t :: q) (tupPref ++ [v] ++ tupSuff) * z v) =
            ∑ v ∈ Sl, ((if v = v0 then t.1 * z v else 0) +
              extractGroupCoeff gs q (tupPref ++ [v] ++ tupSuff) * z v) from
          Finset.sum_congr rfl fun v hv => by rw [hex v hv]; split_ifs <;> ring,
          Finset.sum_add_distrib, Finset.sum_ite_eq' Sl v0]; simp [of_decide_eq_true hv0In]
      have htz : (t.2.map z).prod = (tupPref.map z).prod * (tupSuff.map z).prod * z v0 := by
        have hv0p : pickGroupVar Sl t.2 = some v0 := hv0pick
        rw [hprod_t]; simp only [gs, List.map_append, List.map_cons, List.map_nil,
          List.prod_append, List.prod_cons, List.prod_nil, mul_one, hv0p,
          prod_match_pickGroupVar_eq z pref t.2 tupPref hPS.1,
          prod_match_pickGroupVar_eq z suff t.2 tupSuff hPS.2]; ring
      rw [PolyExpr.eval_cons, ih', hsum, htz]; ring
    · have hex : ∀ v ∈ Sl, extractGroupCoeff gs (t :: q) (tupPref ++ [v] ++ tupSuff) =
          extractGroupCoeff gs q (tupPref ++ [v] ++ tupSuff) := fun v _ => by
        have hf : (gs.map fun S => pickGroupVar S t.2) ≠ (tupPref ++ [v] ++ tupSuff).map some := fun h => hPS <| by
          simp only [gs, List.map_append, List.map_cons, List.map_nil] at h
          have hP : (pref.map fun S => pickGroupVar S t.2) = tupPref.map some := by
            have hl1 : (pref.map fun S => pickGroupVar S t.2).length = pref.length := by simp
            have hl2 : (tupPref.map some).length = pref.length := by simp [hLenP]
            simpa [List.take_append_of_le_length, hl1, hl2] using congrArg (List.take pref.length) h
          have hS : (suff.map fun S => pickGroupVar S t.2) = tupSuff.map some := by
            have hd := congrArg (List.drop (pref.length + 1)) h
            simp only [List.append_assoc, List.cons_append, List.nil_append] at hd
            have hd1 : (List.map (fun S => pickGroupVar S t.2) pref ++
                pickGroupVar Sl t.2 :: List.map (fun S => pickGroupVar S t.2) suff).drop
                  (pref.length + 1) = List.map (fun S => pickGroupVar S t.2) suff := by
              rw [List.drop_append, List.drop_of_length_le (by simp), List.nil_append]
              rw [show pref.length + 1 - (pref.map fun S => pickGroupVar S t.2).length = 1 by simp]; rfl
            have hd2 : (List.map some tupPref ++ some v :: List.map some tupSuff).drop
                (pref.length + 1) = List.map some tupSuff := by
              rw [List.drop_append, List.drop_of_length_le (by simp [hLenP]), List.nil_append]
              rw [show pref.length + 1 - (tupPref.map some).length = 1 by simp [hLenP]]; rfl
            rwa [hd1, hd2] at hd
          exact ⟨hP, hS⟩
        dsimp only [extractGroupCoeff]; rw [List.filter_cons, decide_eq_false hf]; simp
      have hzero : (t.2.map z).prod = 0 := by
        rw [hprod_t]; by_cases hP : (pref.map fun S => pickGroupVar S t.2) = tupPref.map some
        · exact prod_eq_zero_of_group_ne gs suff tupSuff z t.2 hLenS (fun S hS => by simp [gs, hS])
            htShape.2 hzS (fun hs => hPS ⟨hP, hs⟩)
        · exact prod_eq_zero_of_group_ne gs pref tupPref z t.2 hLenP (fun S hS => by simp [gs, hS])
            htShape.2 hzP hP
      rw [PolyExpr.eval_cons, hzero, mul_zero, zero_add, Finset.sum_congr rfl fun v hv => by rw [hex v hv], ih']

/-! ## Section 3: Unified Alternating Induction & Podolskii '13 `GT` (`2^{Ω(2^{n/4})}`) -/
private theorem filterGroupsOdd_preserve_strict {m d : Nat} :
    ∀ (gs : List (Finset (Fin m))) (I : (Fin m → ℤ) → Prop) (f : (Fin m → ℤ) → Bool) (p : PolyExpr m),
    (∀ S ∈ gs, ∀ z, I z → I (flipSign S z)) → (∀ S ∈ gs, ∀ z, I z → f (flipSign S z) = !(f z)) →
    PolyExpr.HasDegBound p d →
    (∀ z, I z → ((0 < PolyExpr.eval p z ↔ f z = true) ∧ (0 ≤ PolyExpr.eval p z ↔ f z = true) ∧
    (PolyExpr.eval p z < 0 ↔ f z = false))) → ∀ z, I z → ((0 < PolyExpr.eval (filterGroupsOdd gs p) z ↔ f z = true) ∧
    (0 ≤ PolyExpr.eval (filterGroupsOdd gs p) z ↔ f z = true) ∧
    (PolyExpr.eval (filterGroupsOdd gs p) z < 0 ↔ f z = false))
  | [], _, _, _, _, _, _, hpStrict => hpStrict
  | S :: gs, I, f, p, hI, hflip, hpDeg, hpStrict => by
    have hS := filterGroupOdd_spec S I f (hI S List.mem_cons_self)
      (hflip S List.mem_cons_self) hpDeg (fun z hz => (hpStrict z hz).2.1)
    exact filterGroupsOdd_preserve_strict gs I f (filterGroupOdd S p)
      (fun T hT => hI T (List.mem_cons_of_mem S hT)) (fun T hT => hflip T (List.mem_cons_of_mem S hT)) hS.1 hS.2.2.2
/-- Parity symmetrization: for a sign-flip-odd `f`, filtering to group-odd monomials keeps the degree,
    does not increase weight, and yields a strict sign representation of `f`. -/
theorem filterGroupsOdd_strict_spec {m d : Nat} (S : Finset (Fin m)) (gs : List (Finset (Fin m)))
    (I : (Fin m → ℤ) → Prop) (f : (Fin m → ℤ) → Bool) (p : PolyExpr m)
    (hI : ∀ T ∈ S :: gs, ∀ z, I z → I (flipSign T z)) (hflip : ∀ T ∈ S :: gs, ∀ z, I z → f (flipSign T z) = !(f z))
    (hpDeg : PolyExpr.HasDegBound p d) (hpSign : ∀ z, I z → (0 ≤ PolyExpr.eval p z ↔ f z = true)) :
    PolyExpr.HasDegBound (filterGroupsOdd (S :: gs) p) d ∧
    PolyExpr.weight (filterGroupsOdd (S :: gs) p) ≤ PolyExpr.weight p ∧
    (∀ t ∈ filterGroupsOdd (S :: gs) p, ∀ T ∈ S :: gs, t.2.countP (fun v => decide (v ∈ T)) % 2 = 1) ∧
    (∀ z, I z → ((0 < PolyExpr.eval (filterGroupsOdd (S :: gs) p) z ↔ f z = true) ∧
    (PolyExpr.eval (filterGroupsOdd (S :: gs) p) z < 0 ↔ f z = false))) := by
  have hp := filterGroupsOdd_props (S :: gs) p
  have hS := filterGroupOdd_spec S I f (hI S List.mem_cons_self) (hflip S List.mem_cons_self) hpDeg hpSign
  have hTail := filterGroupsOdd_preserve_strict gs I f (filterGroupOdd S p)
    (fun T hT => hI T (List.mem_cons_of_mem S hT)) (fun T hT => hflip T (List.mem_cons_of_mem S hT)) hS.1 hS.2.2.2
  exact ⟨hp.2.1 d hpDeg, hp.1, hp.2.2.1, fun z hz => ⟨(hTail z hz).1, (hTail z hz).2.2⟩⟩
/-- Weighted sum `∑ base^(k + i) * e_i`, so later polynomials dominate earlier ones. -/
def weightedDomFrom {m : Nat} (base k : Nat) : List (PolyExpr m) → PolyExpr m
  | [] => []
  | e :: es => PolyExpr.smul ((base : ℤ) ^ k) e ++ weightedDomFrom base (k + 1) es
/-- Value at `z` of the last polynomial in the list that does not vanish at `z`, if any. -/
def domLastOpt {m : Nat} (z : Fin m → ℤ) : List (PolyExpr m) → Option ℤ
  | [] => none
  | e :: es => match domLastOpt z es with
    | some v => some v | none => let v := PolyExpr.eval e z; if v = 0 then none else some v
/-- The dominance sum `weightedDomFrom` preserves a common degree bound. -/
theorem weightedDomFrom_deg {m d : Nat} (base : Nat) : ∀ (k : Nat) (es : List (PolyExpr m)),
    (∀ e ∈ es, PolyExpr.HasDegBound e d) → PolyExpr.HasDegBound (weightedDomFrom base k es) d
  | _, [], _ => fun _ ht => by simp [weightedDomFrom] at ht
  | k, e :: es, hdeg => fun t ht => by
    simp only [weightedDomFrom, List.mem_append] at ht; rcases ht with ht1 | ht2
    · exact PolyExpr.smul_deg ((base : ℤ) ^ k) (hdeg e List.mem_cons_self) t ht1
    · exact weightedDomFrom_deg base (k + 1) es (fun u hu => hdeg u (List.mem_cons_of_mem e hu)) t ht2
/-- `domLastOpt z es` is `none` exactly when every polynomial in `es` vanishes at `z`. -/
theorem domLastOpt_eq_none_iff {m : Nat} (z : Fin m → ℤ) :
    ∀ (es : List (PolyExpr m)), domLastOpt z es = none ↔ ∀ e ∈ es, PolyExpr.eval e z = 0
  | [] => by simp [domLastOpt]
  | e :: es => by
    have ih := domLastOpt_eq_none_iff z es; unfold domLastOpt
    cases htail : domLastOpt z es with
    | some v =>
      constructor
      · intro h; simp at h
      · intro h; exfalso; have h1 : domLastOpt z es = none := ih.mpr fun e' he' => h e' (List.mem_cons_of_mem e he')
        rw [htail] at h1; simp at h1
    | none =>
      have hall : ∀ e' ∈ es, PolyExpr.eval e' z = 0 := ih.mp htail
      by_cases he : PolyExpr.eval e z = 0
      · simp only [he, ↓reduceIte, List.mem_cons, forall_eq_or_imp, true_and, true_iff]; exact hall
      · simp [he]
/-- With entries bounded by `M < base`, the sign of the dominance sum is the sign of `domLastOpt`. -/
theorem weightedDomFrom_spec {m : Nat} (base M : Nat) (hM : 1 ≤ M) (hbase : M + 1 ≤ base) (z : Fin m → ℤ) :
    ∀ (k : Nat) (es : List (PolyExpr m)), (∀ e ∈ es, |PolyExpr.eval e z| ≤ (M : ℤ)) →
    (domLastOpt z es = none → PolyExpr.eval (weightedDomFrom base k es) z = 0) ∧
    (∀ sgn, domLastOpt z es = some sgn → sgn ≠ 0 ∧
    (0 < sgn → (base : ℤ) ^ k ≤ PolyExpr.eval (weightedDomFrom base k es) z) ∧
    (sgn < 0 → PolyExpr.eval (weightedDomFrom base k es) z ≤ - (base : ℤ) ^ k))
  | _, [], _ => ⟨fun _ => by simp [weightedDomFrom], fun _ h => by simp [domLastOpt] at h⟩
  | k, e :: es, hbd => by
    have hbd_e : |PolyExpr.eval e z| ≤ (M : ℤ) := hbd e List.mem_cons_self
    have ih := weightedDomFrom_spec base M hM hbase z (k + 1) es (fun u hu => hbd u (List.mem_cons_of_mem e hu))
    have hbaseZ : ((M : ℤ) + 1) ≤ (base : ℤ) := by exact_mod_cast hbase
    have hpowPos : (0 : ℤ) < (base : ℤ) ^ k := pow_pos (by omega : (0 : ℤ) < base) k
    have hstep_neg : -(base : ℤ) ^ k * (M : ℤ) ≤ (base : ℤ) ^ k * PolyExpr.eval e z := by
      have := neg_le_of_abs_le hbd_e; nlinarith
    have hstep_pos : (base : ℤ) ^ k * PolyExpr.eval e z ≤ (base : ℤ) ^ k * (M : ℤ) := by
      have := le_of_abs_le hbd_e; nlinarith
    have heval_cons : PolyExpr.eval (weightedDomFrom base k (e :: es)) z =
        (base : ℤ) ^ k * PolyExpr.eval e z + PolyExpr.eval (weightedDomFrom base (k + 1) es) z := by
      simp [weightedDomFrom, PolyExpr.eval_append, PolyExpr.smul_eval]
    refine ⟨fun hnone => ?_, fun sgn hsgn => ?_⟩
    · have hall := (domLastOpt_eq_none_iff z (e :: es)).mp hnone
      rw [heval_cons, hall e List.mem_cons_self, ih.1 ((domLastOpt_eq_none_iff z es).mpr
        fun u hu => hall u (List.mem_cons_of_mem e hu)), mul_zero, zero_add]
    · cases htail : domLastOpt z es with
      | none =>
        have htail0 := ih.1 htail
        by_cases he0 : PolyExpr.eval e z = 0 <;> simp [domLastOpt, htail, he0] at hsgn
        subst hsgn; refine ⟨he0, fun hpos => ?_, fun hneg => ?_⟩
        · rw [heval_cons, htail0, add_zero]; nlinarith [hpowPos.le]
        · rw [heval_cons, htail0, add_zero]; nlinarith [hpowPos.le]
      | some v =>
        simp only [domLastOpt, htail, Option.some.injEq] at hsgn; obtain ⟨hvne, hvpos, hvneg⟩ := ih.2 v htail
        have hpow1 : (base : ℤ) ^ (k + 1) = (base : ℤ) ^ k * (base : ℤ) := pow_succ _ _
        refine ⟨hsgn ▸ hvne, fun hpos => ?_, fun hneg => ?_⟩
        · have hT := hvpos (hsgn ▸ hpos); rw [heval_cons]; nlinarith
        · have hT := hvneg (hsgn ▸ hneg); rw [heval_cons]; nlinarith
/-- Starting coordinate of block `i` in the concatenation of blocks of sizes `szs`. -/
def blockOffset (szs : List Nat) (i : Nat) : Nat := (szs.take i).sum
/-- A coordinate inside block `i` lies below the total size `szs.sum`. -/
theorem blockOffset_add_lt :
    ∀ (szs : List Nat) (i : Nat) (hi : i < szs.length) (j : Nat), j < szs[i] → blockOffset szs i + j < szs.sum
  | [], _, hi, _, _ => by simp at hi
  | k :: ks, 0, _, j, hj => by
    simp only [blockOffset, List.take_zero, List.sum_nil, zero_add, List.getElem_cons_zero] at hj ⊢
    simp only [List.sum_cons]; omega
  | k :: ks, i + 1, hi, j, hj => by
    have ih := blockOffset_add_lt ks i (by simp at hi; exact hi) j (by simpa using hj)
    simp only [blockOffset, List.take_succ_cons, List.sum_cons] at ih ⊢; omega
/-- Block offsets are monotone in the block index. -/
theorem blockOffset_mono : ∀ (szs : List Nat) {a b : Nat}, a ≤ b → blockOffset szs a ≤ blockOffset szs b
  | [], _, _, _ => by simp [blockOffset]
  | k :: ks, 0, b, _ => by simp [blockOffset]
  | k :: ks, a + 1, b + 1, hab => by
    have ih := blockOffset_mono ks (Nat.le_of_succ_le_succ hab)
    simp only [blockOffset, List.take_succ_cons, List.sum_cons] at ih ⊢; omega
/-- The next block starts right after block `i`. -/
theorem blockOffset_succ_eq :
    ∀ (szs : List Nat) (i : Nat) (hi : i < szs.length), blockOffset szs (i + 1) = blockOffset szs i + szs[i]
  | [], _, hi => by simp at hi
  | k :: ks, 0, _ => by simp [blockOffset]
  | k :: ks, i + 1, hi => by
    have ih := blockOffset_succ_eq ks i (by simp at hi; exact hi)
    simp only [blockOffset, List.take_succ_cons, List.sum_cons, List.getElem_cons_succ] at ih ⊢; omega
private def liftFinset {a b : Nat} (h : a ≤ b) (S : Finset (Fin a)) : Finset (Fin b) :=
  S.map ⟨fun v => ⟨v.val, lt_of_lt_of_le v.isLt h⟩, fun _ _ heq => Fin.ext (Fin.mk.inj heq)⟩
/-- Membership in a coordinate-lifted finset is membership of the underlying index. -/
theorem mem_liftFinset {a b : Nat} (h : a ≤ b) (S : Finset (Fin a)) (v : Fin b) :
    v ∈ liftFinset h S ↔ ∃ u ∈ S, u.val = v.val := by
  unfold liftFinset; rw [Finset.mem_map]
  exact ⟨fun ⟨u, hu, he⟩ => ⟨u, hu, he ▸ rfl⟩, fun ⟨u, hu, huv⟩ => ⟨u, hu, Fin.ext huv⟩⟩
private theorem liftFinset_pairwise_disjoint {a b : Nat} (h : a ≤ b) :
    ∀ (gs : List (Finset (Fin a))), gs.Pairwise Disjoint → (gs.map (liftFinset h)).Pairwise Disjoint := by
  intro gs hpw; refine hpw.map _ fun {S T} hdisj => ?_; rw [Finset.disjoint_left] at hdisj ⊢
  intro v hvS hvT; obtain ⟨u1, hu1, huv1⟩ := (mem_liftFinset h S v).mp hvS
  obtain ⟨u2, hu2, huv2⟩ := (mem_liftFinset h T v).mp hvT
  have huEq : u1 = u2 := Fin.ext (huv1.trans huv2.symm); subst huEq; exact hdisj hu1 hu2
private def blockFinset (szs : List Nat) (i : Fin szs.length) : Finset (Fin szs.sum) :=
  Finset.univ.filter fun v => blockOffset szs i.val ≤ v.val ∧ v.val < blockOffset szs i.val + szs[i.val]
/-- Membership in block `i` is the half-open interval `[offset, offset + size)`. -/
theorem mem_blockFinset (szs : List Nat) (i : Fin szs.length) (v : Fin szs.sum) :
    v ∈ blockFinset szs i ↔ blockOffset szs i.val ≤ v.val ∧ v.val < blockOffset szs i.val + szs[i.val] := by
  simp [blockFinset]
private theorem blockFinset_pairwise_disjoint (szs : List Nat) :
    ((List.finRange szs.length).map (blockFinset szs)).Pairwise Disjoint := by
  have h1 : (List.finRange szs.length).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]; intro a b ha hb hab; simp [hab]
  refine h1.map _ fun {i j} hij => ?_; rw [Finset.disjoint_left]; intro v hvi hvj
  rw [mem_blockFinset] at hvi hvj; have hle : i.val + 1 ≤ j.val := hij; have hm := blockOffset_mono szs hle
  have hsucc := blockOffset_succ_eq szs i.val i.isLt; omega
/-- Chain-start coordinates for each block of `ks`, alternating the start parity. -/
def altStartList (chainHead : Bool → Nat → Nat) (bStart : Bool) : Bool → List Nat → List Nat
  | _, [] => []
  | b, k :: ks => chainHead b k :: altStartList chainHead bStart bStart ks
private def altEndList (chainHead chainLast : Bool → Nat → Nat) (bStart : Bool) : Bool → List Nat → List Nat
  | _, [] => []
  | b, k :: ks => chainLast b k :: altStartList chainHead bStart bStart ks
/-- Start tuple for the alternating chain: per-block chain heads plus the last-block start. -/
def altFullStart (chainHead : Bool → Nat → Nat) (lastStart : Bool → Nat) (bStart : Bool)
    (b : Bool) (ks : List Nat) : List Nat :=
  altStartList chainHead bStart b ks ++ [lastStart (match ks with | [] => b | _ :: _ => bStart)]
/-- End tuple for the alternating chain: per-block chain ends plus the last-block end. -/
def altFullEnd (chainHead chainLast : Bool → Nat → Nat) (lastStart lastEnd : Bool → Nat)
    (bStart : Bool) (b : Bool) (ks : List Nat) : List Nat :=
  altEndList chainHead chainLast bStart b ks ++ [match ks with | [] => lastEnd b | _ :: _ => lastStart bStart]
private theorem altFullEnd_eq_start (chainHead chainLast : Bool → Nat → Nat)
    (lastStart lastEnd : Bool → Nat) (bStart : Bool) (hChainEq : ∀ b k, chainLast b k = chainHead (!b) k)
    (hLastEq : ∀ b, lastEnd b = lastStart (!b)) : ∀ (b : Bool) (ks : List Nat),
    altFullEnd chainHead chainLast lastStart lastEnd bStart b ks = altFullStart chainHead lastStart bStart (!b) ks
  | b, [] => by simp [altFullEnd, altFullStart, altEndList, altStartList, hLastEq b]
  | b, k :: ks => by
    simp only [altFullEnd, altFullStart, altEndList, altStartList, hChainEq b k]
/-- Order of the coordinates `0..k-1` in one `GT` block: increasing if `b`, decreasing otherwise. -/
def ordGT (b : Bool) (k : Nat) : List Nat :=
  if b then List.range k else (List.range k).reverse
/-- `ordGT b k` lists exactly `k` coordinates. -/
theorem ordGT_length (b : Bool) (k : Nat) : (ordGT b k).length = k := by cases b <;> simp [ordGT]
/-- `ordGT b k` has no repeated coordinates. -/
theorem ordGT_nodup (b : Bool) (k : Nat) : (ordGT b k).Nodup := by
  cases b <;> simp [ordGT, List.nodup_reverse, List.nodup_range]
/-- `ordGT b k` contains exactly the coordinates below `k`. -/
theorem mem_ordGT_iff (b : Bool) (k a : Nat) : a ∈ ordGT b k ↔ a < k := by cases b <;> simp [ordGT]
/-- Head, last element, and length of `ordGT b k` for `2 ≤ k`. -/
theorem ordGT_head_eq (b : Bool) (k : Nat) (hk : 2 ≤ k) :
    ∃ x0 xs, ordGT b k = x0 :: xs ∧ x0 = (if b then 0 else k - 1) ∧
    (x0 :: xs).getLast (by simp) = (if b then k - 1 else 0) ∧ (x0 :: xs).length = k := by
  have hne : ordGT b k ≠ [] := fun h => by
    have h0 := congrArg List.length h; rw [ordGT_length] at h0; simp at h0; omega
  obtain ⟨x0, xs, hx⟩ := List.exists_cons_of_ne_nil hne
  have hlen : (x0 :: xs).length = k := by rw [← hx, ordGT_length]
  have h0? : (ordGT b k).head? = some x0 := by rw [hx]; rfl
  have hL? : (ordGT b k).getLast? = some ((x0 :: xs).getLast (by simp)) := by
    rw [← List.getLast?_eq_some_getLast (by simp), ← hx]
  obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  refine ⟨x0, xs, hx, ?_, ?_, hlen⟩ <;> cases b
  · exact Option.some.inj (h0?.symm.trans (by simp [ordGT, hm, List.range_succ]))
  · exact Option.some.inj (h0?.symm.trans (by simp [ordGT, hm, List.range_succ_eq_map]))
  · exact Option.some.inj (hL?.symm.trans (by simp [ordGT, hm, List.range_succ_eq_map]))
  · exact Option.some.inj (hL?.symm.trans (by simp [ordGT, hm, List.range_succ]))
private theorem ordGT_adj_spec : ∀ (b : Bool) (k i : Nat) (hi : i + 1 < (ordGT b k).length),
    (b = true → (ordGT b k).get ⟨i + 1, hi⟩ = (ordGT b k).get ⟨i, by omega⟩ + 1 ∧
    (ordGT b k).get ⟨i, by omega⟩ + 1 < k) ∧
    (b = false → (ordGT b k).get ⟨i, by omega⟩ = (ordGT b k).get ⟨i + 1, hi⟩ + 1 ∧
    (ordGT b k).get ⟨i, by omega⟩ < k) := by
  intro b k i hi; have hlen : i + 1 < k := by rw [ordGT_length] at hi; exact hi
  cases b
  · have hget : ∀ m (hm : m < (ordGT false k).length), (ordGT false k).get ⟨m, hm⟩ = k - 1 - m := fun m hm => by
      simp only [ordGT, Bool.false_eq_true, ↓reduceIte, List.get_eq_getElem,
        List.getElem_reverse, List.length_range, List.getElem_range] at hm ⊢
    exact ⟨fun h => Bool.noConfusion h, fun _ => by rw [hget i (by omega), hget (i + 1) hi]; omega⟩
  · have hget : ∀ m (hm : m < (ordGT true k).length), (ordGT true k).get ⟨m, hm⟩ = m := fun m hm => by
      simp only [ordGT, ↓reduceIte, List.get_eq_getElem, List.getElem_range]
    exact ⟨fun _ => by rw [hget i (by omega), hget (i + 1) hi]; omega, fun h => Bool.noConfusion h⟩
/-- Tag each list element with an alternating parity bit starting from `b`. -/
def altStep (b : Bool) : List Nat → List (Nat × Bool)
  | [] => []
  | a :: xs => (a, b) :: altStep (!b) xs
/-- Parity bit that `altStep b` assigns to `a` in the list (or `true` if absent). -/
def findParity (a : Nat) (b : Bool) : List Nat → Bool
  | [] => true
  | x :: xs => if x = a then b else findParity a (!b) xs
/-- Every element tagged by `altStep` comes from the input list. -/
theorem mem_altStep_fst {a : Nat} : ∀ {b p : Bool} {xs : List Nat}, (a, p) ∈ altStep b xs → a ∈ xs
  | _, _, [], h => by simp [altStep] at h
  | _, _, x :: _, h => by
    simp only [altStep, List.mem_cons, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩ | h'
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem x (mem_altStep_fst h')
/-- For a duplicate-free list, `altStep` tags each element with its `findParity` bit. -/
theorem mem_altStep_nodup {a : Nat} :
    ∀ {b p : Bool} {xs : List Nat}, xs.Nodup → ((a, p) ∈ altStep b xs ↔ a ∈ xs ∧ p = findParity a b xs)
  | _, _, [], _ => by simp [altStep]
  | b, p, x :: xs, hnd => by
    rw [List.nodup_cons] at hnd; by_cases hax : a = x
    · subst hax; simp only [altStep, findParity, ↓reduceIte]; constructor
      · intro h; rcases List.mem_cons.mp h with hEq | hmem
        · cases hEq; exact ⟨List.mem_cons_self, rfl⟩
        · exact False.elim (hnd.1 (mem_altStep_fst hmem))
      · rintro ⟨_, rfl⟩; exact List.mem_cons_self
    · have ih := mem_altStep_nodup (a := a) (b := !b) (p := p) hnd.2
      simp only [altStep, List.mem_cons, Prod.mk.injEq, hax, false_and, false_or, ih, findParity,
        Ne.symm hax, ↓reduceIte]
/-- Forgetting the parity tags of `altStep` recovers the input list. -/
theorem altStep_map_fst : ∀ (b : Bool) (xs : List Nat), (altStep b xs).map Prod.fst = xs
  | _, [] => rfl
  | b, x :: xs => by simp [altStep, altStep_map_fst (!b) xs]
private theorem nodup_filter_eq_singleton {α : Type*} [DecidableEq α] (a : α) :
    ∀ (xs : List α), xs.Nodup → a ∈ xs → xs.filter (fun x => decide (x = a)) = [a]
  | [], _, ha => by simp at ha
  | x :: xs, hnd, ha => by
    rw [List.nodup_cons] at hnd; by_cases hax : a = x
    · subst hax; have hnil : xs.filter (fun y => decide (y = a)) = [] :=
        List.filter_eq_nil_iff.mpr fun y hy hyEq => hnd.1 ((of_decide_eq_true hyEq) ▸ hy)
      simp [hnil]
    · simp [decide_eq_false (Ne.symm hax),
        nodup_filter_eq_singleton a xs hnd.2 ((List.mem_cons.mp ha).resolve_left hax)]
/-- All coordinate tuples in alternating block order, each block ordered by the parity inherited from
    the earlier choices. -/
def buildAltTuples (ord : Bool → Nat → List Nat) (baseTails : Bool → List (List Nat)) :
    Bool → List Nat → List (List Nat)
  | b, [] => baseTails b
  | b, k :: szs => (altStep true (ord b k)).flatMap fun q => (buildAltTuples ord baseTails q.2 szs).map (q.1 :: ·)
/-- Parity bit governing the next block after choosing the prefix `pref` of block coordinates. -/
def parityAfter (ord : Bool → Nat → List Nat) : Bool → List Nat → List Nat → Bool
  | b, [], _ => b
  | b, _ :: _, [] => b
  | b, k :: szs, a :: as => parityAfter ord (findParity a true (ord b k)) szs as
/-- Extending the prefix by one coordinate updates the parity via `findParity`. -/
theorem parityAfter_append_singleton (ord : Bool → Nat → List Nat) :
    ∀ (b0 : Bool) (prefSzs pref : List Nat) (k x : Nat), pref.length = prefSzs.length →
    parityAfter ord b0 (prefSzs ++ [k]) (pref ++ [x]) = findParity x true (ord (parityAfter ord b0 prefSzs pref) k)
  | _, [], [], _, _, _ => rfl
  | _, [], _ :: _, _, _, h => by simp at h
  | _, _ :: _, [], _, _, h => by simp at h
  | b0, kp :: prefSzs, p :: pref, k, x, h => by
    simp only [List.cons_append, parityAfter]
    exact parityAfter_append_singleton ord (findParity p true (ord b0 kp)) prefSzs pref k x (by simpa using h)
/-- In a duplicate-free list, the parity of the `i`-th element is `b` iff `i` is even. -/
theorem findParity_getElem_nodup : ∀ (l : List Nat) (b : Bool) (i : Nat) (hi : i < l.length),
    l.Nodup → findParity (l[i]'hi) b l = (if i % 2 = 0 then b else !b)
  | [], _, _, hi, _ => by simp at hi
  | x :: l, b, 0, _, _ => by simp [findParity]
  | x :: l, b, i + 1, hi, hnd => by
    rw [List.nodup_cons] at hnd; have hii : i < l.length := by simpa using hi
    have hxne : x ≠ l[i]'hii := fun heq => hnd.1 (heq ▸ List.getElem_mem hii)
    simp only [List.getElem_cons_succ, findParity, hxne, ↓reduceIte, findParity_getElem_nodup l (!b) i hii hnd.2]
    by_cases h0 : i % 2 = 0 <;> simp [h0, show (i + 1) % 2 = 0 ↔ ¬ i % 2 = 0 by omega]
/-- The chain-start list has one in-range coordinate per block. -/
theorem altStartList_spec (kOk : Nat → Prop) (lo : Nat) (chainHead : Bool → Nat → Nat)
    (bStart : Bool) (hHead : ∀ b k, kOk k → lo ≤ chainHead b k ∧ chainHead b k < k) :
    ∀ (ks : List Nat) (_hks : ∀ k ∈ ks, kOk k) (b : Bool), (altStartList chainHead bStart b ks).length = ks.length ∧
    ∀ m (hm : m < ks.length), lo ≤ (altStartList chainHead bStart b ks).getD m 0 ∧
      (altStartList chainHead bStart b ks).getD m 0 < ks[m]
  | [], _, _ => ⟨rfl, fun _ hm => by simp at hm⟩
  | k :: ks, hks, b => by
    have hk := hks k List.mem_cons_self; have ih := altStartList_spec kOk lo chainHead bStart hHead ks
      (fun k' hk' => hks k' (List.mem_cons_of_mem k hk')) bStart
    refine ⟨by simp [altStartList, ih.1], fun m hm => ?_⟩
    cases m with
    | zero => simpa [altStartList] using hHead b k hk
    | succ m' => simpa [altStartList] using ih.2 m' (by simp only [List.length_cons] at hm; omega)
private theorem altFullStart_spec (kOk : Nat → Prop) (lo : Nat) (chainHead : Bool → Nat → Nat)
    (lastStart : Bool → Nat) (bStart : Bool) (kd : Nat)
    (hHead : ∀ b k, kOk k → lo ≤ chainHead b k ∧ chainHead b k < k) (hLast : ∀ b, lastStart b < kd) :
    ∀ (ks : List Nat) (_hks : ∀ k ∈ ks, kOk k) (b : Bool), let szs := ks ++ [kd]
      (altFullStart chainHead lastStart bStart b ks).length = szs.length ∧
      ∀ m (hm : m < szs.length), (m + 1 < szs.length → lo ≤ (altFullStart chainHead lastStart bStart b ks).getD m 0) ∧
        (altFullStart chainHead lastStart bStart b ks).getD m 0 < szs[m] := by
  intro ks hks b szs; have hPref := altStartList_spec kOk lo chainHead bStart hHead ks hks b
  refine ⟨by simp [altFullStart, hPref.1, szs], fun m hm => ?_⟩
  by_cases hmk : m < ks.length
  · have h1 : (altFullStart chainHead lastStart bStart b ks).getD m 0 =
        (altStartList chainHead bStart b ks).getD m 0 := by
      simp [altFullStart, List.getD_eq_getElem?_getD, List.getElem?_append_left (hPref.1 ▸ hmk)]
    rw [h1]; dsimp only [szs]; rw [List.getElem_append_left hmk]; exact ⟨fun _ => (hPref.2 m hmk).1, (hPref.2 m hmk).2⟩
  · have hm0 : m = ks.length := by simp [szs] at hm; omega
    subst hm0; refine ⟨fun hlt => by simp [szs] at hlt, ?_⟩
    cases ks with
    | nil => simpa [altFullStart, altStartList, szs] using hLast b
    | cons kh kt =>
      have h1 : (altFullStart chainHead lastStart bStart b (kh :: kt)).getD (kh :: kt).length 0 =
          lastStart bStart := by simp [altFullStart, List.getD_eq_getElem?_getD, hPref.1]
      have h2 : szs[(kh :: kt).length]'(by simp [szs]) = kd := by simp [szs]
      rw [h1, h2]; exact hLast bStart
private theorem altChainLoop (chainHead : Bool → Nat → Nat) (lastStart : Bool → Nat)
    (bStart : Bool) (tailKs : List Nat) (C P : Nat) (pref : List Nat) (w : List Nat → ℤ)
    (fPar : Nat → Bool) (xsAll : List Nat) (hIH : ∀ x ∈ xsAll, ∀ (b : Bool), fPar x = b →
    (C : ℤ) ^ P * w (pref ++ [x] ++ altFullStart chainHead lastStart bStart b tailKs) ≤
    w (pref ++ [x] ++ altFullStart chainHead lastStart bStart (!b) tailKs)) :
    ∀ (xs : List Nat) (x0 : Nat) (curB : Bool), (∀ x ∈ x0 :: xs, x ∈ xsAll) → fPar x0 = curB →
    (∀ i (hi : i + 1 < (x0 :: xs).length),
    fPar ((x0 :: xs).get ⟨i + 1, hi⟩) = !(fPar ((x0 :: xs).get ⟨i, by omega⟩))) →
    (∀ i (hi : i + 1 < (x0 :: xs).length), let x := (x0 :: xs).get ⟨i, by omega⟩; let y := (x0 :: xs).get ⟨i + 1, hi⟩
        ∀ b', w (pref ++ [x] ++ altFullStart chainHead lastStart bStart b' tailKs) ≤
          w (pref ++ [y] ++ altFullStart chainHead lastStart bStart b' tailKs)) →
      (C : ℤ) ^ ((x0 :: xs).length * P) * w (pref ++ [x0] ++ altFullStart chainHead lastStart bStart curB tailKs) ≤
        w (pref ++ [(x0 :: xs).getLast (by simp)] ++
          altFullStart chainHead lastStart bStart (if (x0 :: xs).length % 2 = 0 then curB else !curB) tailKs)
  | [], x0, curB, hIn, hPar0, _, _ => by simpa [Nat.one_mul] using hIH x0 (hIn x0 List.mem_cons_self) curB hPar0
  | x1 :: xs, x0, curB, hIn, hPar0, hParStep, hMono => by
    have hPar1 : fPar x1 = !curB := by simpa [hPar0] using hParStep 0 (by simp)
    have ih := altChainLoop chainHead lastStart bStart tailKs C P pref w fPar xsAll hIH xs x1 (!curB)
      (fun x hx => hIn x (List.mem_cons_of_mem x0 hx)) hPar1
      (fun i hi => by simpa using hParStep (i + 1) (by simp only [List.length_cons] at hi ⊢; omega))
      (fun i hi => by simpa using hMono (i + 1) (by simp only [List.length_cons] at hi ⊢; omega))
    have hstep1 := hIH x0 (hIn x0 List.mem_cons_self) curB hPar0; have hm0 := hMono 0 (by simp) (!curB)
    have hstep12 : (C : ℤ) ^ P * w (pref ++ [x0] ++ altFullStart chainHead lastStart bStart curB tailKs) ≤
        w (pref ++ [x1] ++ altFullStart chainHead lastStart bStart (!curB) tailKs) :=
      le_trans hstep1 (by simpa using hm0)
    have hcomb := le_trans
      (mul_le_mul_of_nonneg_left hstep12 (by positivity : (0 : ℤ) ≤ (C : ℤ) ^ ((x1 :: xs).length * P))) ih
    have hpow : (C : ℤ) ^ ((x0 :: x1 :: xs).length * P) = (C : ℤ) ^ ((x1 :: xs).length * P) * (C : ℤ) ^ P := by
      rw [show (x0 :: x1 :: xs).length * P = (x1 :: xs).length * P + P by simp only [List.length_cons]; ring, pow_add]
    have hlast : (x0 :: x1 :: xs).getLast (by simp) = (x1 :: xs).getLast (by simp) := by simp [List.getLast_cons]
    have hpar : (if (x0 :: x1 :: xs).length % 2 = 0 then curB else !curB) =
        (if (x1 :: xs).length % 2 = 0 then !curB else !(!curB)) := by
      simp only [List.length_cons]
      by_cases h : (xs.length + 1) % 2 = 0 <;>
        simp [h, show (xs.length + 1 + 1) % 2 = 0 ↔ ¬ (xs.length + 1) % 2 = 0 by omega]
    rw [hlast, hpar, hpow, mul_assoc]; exact hcomb
private theorem altFullStart_getLast (chainHead : Bool → Nat → Nat) (lastStart : Bool → Nat)
    (bStart b : Bool) (ks : List Nat) :
    (altFullStart chainHead lastStart bStart b ks).getLast? = some (lastStart true) ∨
    (altFullStart chainHead lastStart bStart b ks).getLast? = some (lastStart false) := by
  simp only [altFullStart, List.getLast?_append]
  cases (match ks with | [] => b | _ :: _ => bStart) <;> simp
/-- Unified alternating induction: chaining per-block weight increments across all blocks multiplies
    the start-to-end weight ratio by `C`. -/
theorem altChainInduction (kOk : Nat → Prop) (lo : Nat) (ord : Bool → Nat → List Nat) (b0 : Bool)
    (chain : Bool → Nat → List Nat) (chainHead chainLast : Bool → Nat → Nat)
    (lastStart lastEnd : Bool → Nat) (chainSize : Nat → Nat)
    (bStart : Bool) (kd C : Nat) (w : List Nat → ℤ) (fullKs : List Nat)
    (hChainEq : ∀ b k, chainLast b k = chainHead (!b) k) (hLastEq : ∀ b, lastEnd b = lastStart (!b))
    (hHeadLt : ∀ b k, kOk k → lo ≤ chainHead b k ∧ chainHead b k < k) (hLastLt : ∀ b, lastStart b < kd)
    (hChainSpec : ∀ b k, kOk k → ∃ x0 xs, chain b k = x0 :: xs ∧
    x0 = chainHead b k ∧ (x0 :: xs).getLast (by simp) = chainLast b k ∧
    (x0 :: xs).length = chainSize k ∧ (x0 :: xs).length % 2 = 0 ∧ findParity x0 true (ord b k) = bStart ∧
    (∀ i (hi : i + 1 < (x0 :: xs).length), findParity ((x0 :: xs).get ⟨i + 1, hi⟩) true (ord b k) =
    !(findParity ((x0 :: xs).get ⟨i, by omega⟩) true (ord b k))) ∧ (∀ x ∈ x0 :: xs, lo ≤ x ∧ x < k))
    (hBase : ∀ prefSzs pref, prefSzs = fullKs → pref.length = prefSzs.length →
    (∀ m (hm : m < prefSzs.length), lo ≤ pref.getD m 0 ∧ pref.getD m 0 < prefSzs[m]) →
      let b := parityAfter ord b0 prefSzs pref
      (C : ℤ) * w (pref ++ [lastStart b]) ≤ w (pref ++ [lastEnd b]))
    (hMono : ∀ prefSzs pref k (suffSzs rest : List Nat),
      prefSzs ++ [k] ++ suffSzs = fullKs ++ [kd] → pref.length = prefSzs.length →
      (∀ m (hm : m < prefSzs.length), lo ≤ pref.getD m 0 ∧ pref.getD m 0 < prefSzs[m]) →
      kOk k → rest.length = suffSzs.length →
      (∀ m (hm : m < suffSzs.length), (m + 1 < suffSzs.length → lo ≤ rest.getD m 0) ∧ rest.getD m 0 < suffSzs[m]) →
      (rest.getLast? = some (lastStart true) ∨ rest.getLast? = some (lastStart false)) →
      let b := parityAfter ord b0 prefSzs pref
      ∀ i (hi : i + 1 < (chain b k).length),
        let x := (chain b k).get ⟨i, by omega⟩; let y := (chain b k).get ⟨i + 1, hi⟩
        w (pref ++ [x] ++ rest) ≤ w (pref ++ [y] ++ rest)) :
    ∀ (ks prefSzs pref : List Nat), prefSzs ++ ks = fullKs → (∀ k ∈ ks, kOk k) → pref.length = prefSzs.length →
      (∀ m (hm : m < prefSzs.length), lo ≤ pref.getD m 0 ∧ pref.getD m 0 < prefSzs[m]) →
      let b := parityAfter ord b0 prefSzs pref
      (C : ℤ) ^ (ks.map chainSize).prod * w (pref ++ altFullStart chainHead lastStart bStart b ks) ≤
        w (pref ++ altFullEnd chainHead chainLast lastStart lastEnd bStart b ks)
  | [], prefSzs, pref, hEqK, _, hLen, hLt => by
    simpa [altFullStart, altFullEnd, altStartList, altEndList] using hBase prefSzs pref (by simpa using hEqK) hLen hLt
  | k :: ks, prefSzs, pref, hEqK, hks, hLen, hLt => by
    intro b; have hk : kOk k := hks k List.mem_cons_self
    have hks' : ∀ k' ∈ ks, kOk k' := fun k' hk' => hks k' (List.mem_cons_of_mem k hk')
    obtain ⟨x0, xs, hch, hx0, hxLast, hxLen, hxEven, hx0Par, hParStep, hElt⟩ := hChainSpec b k hk
    have hIH : ∀ x ∈ x0 :: xs, ∀ (b' : Bool), parityAfter ord b0 (prefSzs ++ [k]) (pref ++ [x]) = b' →
        (C : ℤ) ^ (ks.map chainSize).prod * w (pref ++ [x] ++ altFullStart chainHead lastStart bStart b' ks) ≤
          w (pref ++ [x] ++ altFullStart chainHead lastStart bStart (!b') ks) := by
      intro x hx b' hbx; let p' := prefSzs ++ [k]; let pref' := pref ++ [x]
      have hLen' : pref'.length = p'.length := by simp [pref', p', hLen]
      have hLt' : ∀ m (hm : m < p'.length), lo ≤ pref'.getD m 0 ∧ pref'.getD m 0 < p'[m] := fun m hm => by
        by_cases hmp : m < prefSzs.length
        · have h1 : pref'.getD m 0 = pref.getD m 0 := by
            simp [pref', List.getD_eq_getElem?_getD, List.getElem?_append_left (hLen ▸ hmp)]
          rw [h1]; dsimp only [p']; rw [List.getElem_append_left hmp]; exact hLt m hmp
        · have hm0 : m = prefSzs.length := by simp [p'] at hm; omega
          subst hm0; have h1 : pref'.getD prefSzs.length 0 = x := by simp [pref', List.getD_eq_getElem?_getD, hLen]
          rw [h1]; dsimp only [p']; rw [List.getElem_append_right (le_refl _)]; simp [hElt x hx]
      have hMain := altChainInduction kOk lo ord b0 chain chainHead chainLast lastStart lastEnd
        chainSize bStart kd C w fullKs hChainEq hLastEq hHeadLt hLastLt hChainSpec hBase hMono
        ks p' pref' (by dsimp only [p']; rw [List.append_assoc, List.singleton_append]; exact hEqK) hks' hLen' hLt'
      dsimp only [p', pref'] at hMain; rw [hbx] at hMain
      rw [← altFullEnd_eq_start chainHead chainLast lastStart lastEnd bStart hChainEq hLastEq b' ks]
      simpa [List.append_assoc] using hMain
    have hTailSpec := altFullStart_spec kOk lo chainHead lastStart bStart kd hHeadLt hLastLt ks hks'
    have hloop := altChainLoop chainHead lastStart bStart ks C (ks.map chainSize).prod pref w
      (fun x => parityAfter ord b0 (prefSzs ++ [k]) (pref ++ [x]))
      (x0 :: xs) hIH xs x0 bStart (fun x hx => hx)
      (by rw [parityAfter_append_singleton ord b0 prefSzs pref k x0 hLen]; exact hx0Par)
      (fun i hi => by
        rw [parityAfter_append_singleton ord b0 prefSzs pref k _ hLen,
          parityAfter_append_singleton ord b0 prefSzs pref k _ hLen]
        exact hParStep i hi)
      (fun i hi b' => by
        have hi' : i + 1 < (chain (parityAfter ord b0 prefSzs pref) k).length := by simpa [b, hch] using hi
        have hEqF : prefSzs ++ [k] ++ (ks ++ [kd]) = fullKs ++ [kd] := by
          have := congrArg (· ++ [kd]) hEqK
          simpa only [List.append_assoc, List.cons_append, List.nil_append] using this
        have hm := hMono prefSzs pref k (ks ++ [kd])
          (altFullStart chainHead lastStart bStart b' ks) hEqF hLen hLt hk
          (hTailSpec b').1 (hTailSpec b').2 (altFullStart_getLast chainHead lastStart bStart b' ks) i hi'
        simpa [b, hch] using hm)
    have hlenProd : chainSize k * (ks.map chainSize).prod = ((k :: ks).map chainSize).prod := rfl
    rw [hxLen, hlenProd, hxLast, hx0] at hloop
    have hpar : (if chainSize k % 2 = 0 then bStart else !bStart) = bStart := by
      have hcs : chainSize k % 2 = 0 := hxLen ▸ hxEven; simp [hcs]
    rw [hpar] at hloop
    cases ks <;> simpa [altFullStart, altFullEnd, altStartList, altEndList, List.append_assoc] using hloop
/-- Whether a tuple has prefix `p` and suffix `s` around a single free middle coordinate. -/
def sliceMatch : List Nat → List Nat → List Nat → Bool
  | [], tupSuff, _ :: rest => decide (rest = tupSuff)
  | p :: ps, tupSuff, a :: rest => decide (a = p) && sliceMatch ps tupSuff rest
  | _, _, [] => false
private theorem list_nodup_flatMap_cons {α : Type*} (f : α → List (List Nat)) (l : List (Nat × α))
    (hl : (l.map Prod.fst).Nodup) (hf : ∀ p ∈ l, (f p.2).Nodup) :
    (l.flatMap fun p => (f p.2).map (p.1 :: ·)).Nodup := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.map_cons, List.nodup_cons] at hl; rw [List.flatMap_cons, List.nodup_append]
    refine ⟨(hf p List.mem_cons_self).map (fun _ _ h => (List.cons.inj h).2),
      ih hl.2 (fun q hq => hf q (List.mem_cons_of_mem p hq)), ?_⟩
    intro xs hxs ys hys heq; obtain ⟨u, _, rfl⟩ := List.mem_map.mp hxs
    obtain ⟨q, hql, hqmap⟩ := List.mem_flatMap.mp hys; obtain ⟨v, _, hveq⟩ := List.mem_map.mp hqmap
    rw [← hveq] at heq; exact hl.1 (List.mem_map.mpr ⟨q, hql, (List.cons.inj heq).1.symm⟩)
private theorem buildAltTuples_nodup (ord : Bool → Nat → List Nat) (baseTails : Bool → List (List Nat))
    (hOrdNd : ∀ b k, (ord b k).Nodup) (hBaseNd : ∀ b, (baseTails b).Nodup) :
    ∀ (b : Bool) (szs : List Nat), (buildAltTuples ord baseTails b szs).Nodup
  | b, [] => hBaseNd b
  | b, k :: szs => by
    unfold buildAltTuples
    refine list_nodup_flatMap_cons (fun bNext => buildAltTuples ord baseTails bNext szs)
      (altStep true (ord b k)) (by rw [altStep_map_fst]; exact hOrdNd b k)
      (fun q _ => buildAltTuples_nodup ord baseTails hOrdNd hBaseNd q.2 szs)
private theorem buildAltTuples_mem_iff_indep (ord : Bool → Nat → List Nat) (baseTails : Bool → List (List Nat))
    (hOrdNd : ∀ b k, (ord b k).Nodup) (hOrdEq : ∀ b1 b2 k a, a ∈ ord b1 k ↔ a ∈ ord b2 k)
    (hBaseEq : ∀ b1 b2 t, t ∈ baseTails b1 ↔ t ∈ baseTails b2) : ∀ (szs : List Nat) (b1 b2 : Bool) (t : List Nat),
    t ∈ buildAltTuples ord baseTails b1 szs ↔ t ∈ buildAltTuples ord baseTails b2 szs
  | [], b1, b2, t => hBaseEq b1 b2 t
  | k :: szs, b1, b2, t => by
    simp only [buildAltTuples, List.mem_flatMap, List.mem_map]; constructor <;> rintro ⟨q, hq, u, hu, rfl⟩
    · exact ⟨(q.1, findParity q.1 true (ord b2 k)),
        (mem_altStep_nodup (hOrdNd b2 k)).mpr ⟨(hOrdEq b1 b2 k q.1).mp (mem_altStep_fst hq), rfl⟩, u,
        (buildAltTuples_mem_iff_indep ord baseTails hOrdNd hOrdEq hBaseEq szs q.2 _ u).mp hu, rfl⟩
    · exact ⟨(q.1, findParity q.1 true (ord b1 k)),
        (mem_altStep_nodup (hOrdNd b1 k)).mpr ⟨(hOrdEq b2 b1 k q.1).mp (mem_altStep_fst hq), rfl⟩, u,
        (buildAltTuples_mem_iff_indep ord baseTails hOrdNd hOrdEq hBaseEq szs q.2 _ u).mp hu, rfl⟩
private theorem buildAltTuples_mem_spec (ord : Bool → Nat → List Nat) (baseTails : Bool → List (List Nat))
    (nBase : Nat) (hOrdIn : ∀ b k a, a ∈ ord b k → a < k) (hBaseIn : ∀ b t, t ∈ baseTails b → t.length = nBase) :
    ∀ (szs : List Nat) (b : Bool) (t : List Nat), t ∈ buildAltTuples ord baseTails b szs →
    t.length = szs.length + nBase ∧ ∀ (i : Nat) (hi : i < szs.length), t.getD i 0 < szs[i]
  | [], b, t, ht => ⟨by simpa using hBaseIn b t ht, fun i hi => by simp at hi⟩
  | k :: szs, b, t, ht => by
    simp only [buildAltTuples, List.mem_flatMap, List.mem_map] at ht; obtain ⟨q, hq, u, hu, rfl⟩ := ht
    have ih := buildAltTuples_mem_spec ord baseTails nBase hOrdIn hBaseIn szs q.2 u hu
    refine ⟨by rw [List.length_cons, ih.1, List.length_cons]; omega, fun i hi => ?_⟩
    cases i with
    | zero => simpa using hOrdIn b k q.1 (mem_altStep_fst hq)
    | succ i' => simpa using ih.2 i' (by simp only [List.length_cons] at hi; omega)
private theorem buildAltTuples_mem_all (ord : Bool → Nat → List Nat) (baseTails : Bool → List (List Nat))
    (hOrdNd : ∀ b k, (ord b k).Nodup) (hOrdAll : ∀ b k a, a < k → a ∈ ord b k) :
    ∀ (szs : List Nat) (b : Bool) (t : List Nat), t.length = szs.length →
    (∀ i (hi : i < szs.length), t.getD i 0 < szs[i]) → (∀ b', [] ∈ baseTails b') →
    t ∈ buildAltTuples ord baseTails b szs
  | [], b, t, htLen, _, hbase => by obtain rfl : t = [] := List.eq_nil_of_length_eq_zero htLen; exact hbase b
  | k :: szs, b, t, htLen, htLt, hbase => by
    cases t with
    | nil => simp at htLen
    | cons a u =>
      have hq : (a, findParity a true (ord b k)) ∈ altStep true (ord b k) :=
        (mem_altStep_nodup (hOrdNd b k)).mpr ⟨hOrdAll b k a (htLt 0 (by simp)), rfl⟩
      have huLt : ∀ i (hi : i < szs.length), u.getD i 0 < szs[i] := fun i hi => by
        have hl := htLt (i + 1) (by simp only [List.length_cons]; omega); simpa using hl
      have huMem := buildAltTuples_mem_all ord baseTails hOrdNd hOrdAll szs (findParity a true (ord b k)) u
        (by simpa using htLen) huLt hbase
      simp only [buildAltTuples, List.mem_flatMap, List.mem_map]
      exact ⟨(a, findParity a true (ord b k)), hq, u, huMem, rfl⟩
private theorem list_filter_flatMap {α β : Type*} (p : β → Bool) (f : α → List β) (xs : List α) :
    (xs.flatMap f).filter p = xs.flatMap fun x => (f x).filter p := by
  induction xs with | nil => simp | cons x xs ih => simp [List.filter_append, ih]
/-- Selecting the unique pair with first component `p` from a key-distinct list. -/
theorem flatMap_ite_eq {β γ : Type*} (p : Nat) (b0 : β) (f : β → List γ) :
    ∀ (l : List (Nat × β)), (l.map Prod.fst).Nodup → (p, b0) ∈ l →
    (l.flatMap fun q => if q.1 = p then f q.2 else []) = f b0
  | [], _, h => by simp at h
  | q :: l, hnd, hmem => by
    rw [List.map_cons, List.nodup_cons] at hnd; rw [List.flatMap_cons]; rcases List.mem_cons.mp hmem with rfl | hmem'
    · have hnil : (l.flatMap fun r => if r.1 = p then f r.2 else []) = [] :=
        List.flatMap_eq_nil_iff.mpr fun r hr => by
          have hne : r.1 ≠ p := fun heq => hnd.1 (List.mem_map.mpr ⟨r, hr, heq⟩); simp [hne]
      simp [hnil]
    · have hne : q.1 ≠ p := fun heq => hnd.1 (heq ▸ List.mem_map.mpr ⟨(p, b0), hmem', rfl⟩)
      simp [hne, flatMap_ite_eq p b0 f l hnd.2 hmem']
private theorem flatMap_filter_congr {α β : Type*} (p : β → Bool) (f g : α → List β) (l : List α)
    (h : ∀ x ∈ l, (f x).filter p = g x) : l.flatMap (fun x => (f x).filter p) = l.flatMap g := by
  induction l with | nil => simp | cons x xs ih =>
    rw [List.flatMap_cons, List.flatMap_cons, h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem x hy))]
/-- The alternating tuples matching a prefix/suffix slice are exactly the middle-block orbit. -/
theorem buildAltTuples_filter_slice (ord : Bool → Nat → List Nat) (baseTails : Bool → List (List Nat))
    (hOrdNd : ∀ b k, (ord b k).Nodup) (hBaseNd : ∀ b, (baseTails b).Nodup)
    (hOrdEq : ∀ b1 b2 k a, a ∈ ord b1 k ↔ a ∈ ord b2 k) (hBaseEq : ∀ b1 b2 t, t ∈ baseTails b1 ↔ t ∈ baseTails b2) :
    ∀ (prefSzs : List Nat) (k : Nat) (suffSzs : List Nat) (b : Bool) (tupPref tupSuff : List Nat),
    tupPref.length = prefSzs.length → (∀ i (hi : i < prefSzs.length), tupPref.getD i 0 ∈ ord true prefSzs[i]) →
    tupSuff ∈ buildAltTuples ord baseTails true suffSzs →
    (buildAltTuples ord baseTails b (prefSzs ++ [k] ++ suffSzs)).filter (sliceMatch tupPref tupSuff) =
    (ord (parityAfter ord b prefSzs tupPref) k).map (fun a => tupPref ++ [a] ++ tupSuff)
  | [], k, suffSzs, b, tupPref, tupSuff => by
    intro hLenP _ hSuffMem; obtain rfl : tupPref = [] := List.eq_nil_of_length_eq_zero hLenP
    simp only [List.nil_append, List.singleton_append, parityAfter, buildAltTuples, list_filter_flatMap]
    refine Eq.trans (flatMap_filter_congr (sliceMatch [] tupSuff)
      (fun q : Nat × Bool => (buildAltTuples ord baseTails q.2 suffSzs).map (q.1 :: ·))
      (fun q : Nat × Bool => [q.1 :: tupSuff]) _ fun q _ => ?_) ?_
    · rw [List.filter_map]
      have hpred : (sliceMatch [] tupSuff ∘ fun x => q.1 :: x) = fun x => decide (x = tupSuff) := rfl
      rw [hpred, nodup_filter_eq_singleton tupSuff _ (buildAltTuples_nodup ord baseTails hOrdNd hBaseNd q.2 suffSzs)
        ((buildAltTuples_mem_iff_indep ord baseTails hOrdNd hOrdEq hBaseEq suffSzs true q.2 tupSuff).mp hSuffMem)]; rfl
    · have hflat : ∀ l : List (Nat × Bool),
          l.flatMap (fun q => [q.1 :: tupSuff]) = (l.map Prod.fst).map (· :: tupSuff) := fun l => by
        induction l with | nil => rfl | cons _ _ ih => simp [ih]
      rw [hflat, altStep_map_fst]
  | kp :: prefSzs, k, suffSzs, b, tupPref, tupSuff => by
    intro hLenP hPrefOrd hSuffMem; cases tupPref with
    | nil => simp at hLenP
    | cons p ps =>
      have hpOrd : p ∈ ord b kp := (hOrdEq true b kp p).mp (hPrefOrd 0 (by simp))
      have hpsLen : ps.length = prefSzs.length := by simpa using hLenP
      have hpsOrd : ∀ i (hi : i < prefSzs.length), ps.getD i 0 ∈ ord true prefSzs[i] := fun i hi => by
        have h1 := hPrefOrd (i + 1) (by simp only [List.length_cons]; omega); simpa using h1
      simp only [List.cons_append, parityAfter, buildAltTuples, list_filter_flatMap]
      refine Eq.trans (flatMap_filter_congr (sliceMatch (p :: ps) tupSuff)
        (fun q : Nat × Bool => (buildAltTuples ord baseTails q.2 (prefSzs ++ [k] ++ suffSzs)).map (q.1 :: ·))
        (fun q : Nat × Bool => if q.1 = p then
          ((buildAltTuples ord baseTails q.2 (prefSzs ++ [k] ++ suffSzs)).filter (sliceMatch ps tupSuff)).map (p :: ·)
          else []) _ fun q _ => ?_) ?_
      · rw [List.filter_map]; by_cases hqp : q.1 = p
        · subst hqp; simp [show (sliceMatch (q.1 :: ps) tupSuff ∘ fun x => q.1 :: x) = sliceMatch ps tupSuff by
            funext x; simp [sliceMatch]]
        · simp [show (sliceMatch (p :: ps) tupSuff ∘ fun x => q.1 :: x) = fun _ => false by
            funext x; simp [sliceMatch, hqp], hqp]
      · rw [flatMap_ite_eq p (findParity p true (ord b kp))
          (fun bNext => ((buildAltTuples ord baseTails bNext (prefSzs ++ [k] ++ suffSzs)).filter
            (sliceMatch ps tupSuff)).map (p :: ·))
          _ (by rw [altStep_map_fst]; exact hOrdNd b kp) ((mem_altStep_nodup (hOrdNd b kp)).mpr ⟨hpOrd, rfl⟩)]
        rw [buildAltTuples_filter_slice ord baseTails hOrdNd hBaseNd hOrdEq hBaseEq
          prefSzs k suffSzs (findParity p true (ord b kp)) ps tupSuff hpsLen hpsOrd hSuffMem, List.map_map]
        simp [Function.comp_def]
/-- Dropping polynomials that vanish at `z` does not change `domLastOpt`. -/
theorem domLastOpt_filter_map_eq {m : Nat} {α : Type*} (z : Fin m → ℤ)
    (poly : α → PolyExpr m) (pred : α → Bool) :
    ∀ (xs : List α), (∀ x ∈ xs, PolyExpr.eval (poly x) z ≠ 0 → pred x = true) →
    domLastOpt z (xs.map poly) = domLastOpt z ((xs.filter pred).map poly)
  | [], _ => rfl
  | x :: xs, hpred => by
    have ih := domLastOpt_filter_map_eq z poly pred xs (fun u hu => hpred u (List.mem_cons_of_mem x hu))
    by_cases hp : pred x = true
    · simp only [List.map_cons, List.filter_cons, hp, ↓reduceIte, domLastOpt]; rw [ih]
    · have hpF : pred x = false := Bool.eq_false_iff.mpr hp
      have hx0 : PolyExpr.eval (poly x) z = 0 := by by_contra hne; exact hp (hpred x List.mem_cons_self hne)
      simp only [List.map_cons, List.filter_cons, hpF, Bool.false_eq_true, ↓reduceIte, domLastOpt]
      rw [ih]; cases domLastOpt z ((xs.filter pred).map poly) with | some v => rfl | none => simp [hx0]
/-- If every polynomial flips sign between `z1` and `z2`, so does `domLastOpt`. -/
theorem domLastOpt_map_neg {m : Nat} (z1 z2 : Fin m → ℤ) :
    ∀ (es : List (PolyExpr m)), (∀ e ∈ es, PolyExpr.eval e z2 = - PolyExpr.eval e z1) →
    domLastOpt z2 es = Option.map (- ·) (domLastOpt z1 es)
  | [], _ => rfl
  | e :: es, hneg => by
    have ih := domLastOpt_map_neg z1 z2 es (fun u hu => hneg u (List.mem_cons_of_mem e hu))
    have he := hneg e List.mem_cons_self; unfold domLastOpt; rw [ih]
    cases h1 : domLastOpt z1 es with | some v => rfl | none => by_cases he0 : PolyExpr.eval e z1 = 0 <;> simp [he, he0]
private def gtCoordX (szs : List Nat) (i : Fin szs.length) (j : Nat) (hj : j < szs[i.val]) : Fin (2 * szs.sum) :=
  ⟨blockOffset szs i.val + j, by have h1 := blockOffset_add_lt szs i.val i.isLt j hj; omega⟩
private def gtCoordY (szs : List Nat) (i : Fin szs.length) (j : Nat) (hj : j < szs[i.val]) : Fin (2 * szs.sum) :=
  ⟨szs.sum + (blockOffset szs i.val + j), by have h1 := blockOffset_add_lt szs i.val i.isLt j hj; omega⟩
private def gtDiffLin (szs : List Nat) (i : Fin szs.length) (j : Nat) (hj : j < szs[i.val]) : PolyExpr (2 * szs.sum) :=
  PolyExpr.ofLin [(1, gtCoordX szs i j hj), (-1, gtCoordY szs i j hj)]
private def gtTuplePolyFrom (szs : List Nat) : Nat → List Nat → List Nat → PolyExpr (2 * szs.sum)
  | _, [], _ => [(1, [])]
  | idx, _ :: rest, a :: tup =>
    if h1 : idx < szs.length then
      if h2 : a < szs[idx]'h1 then PolyExpr.mul (gtDiffLin szs ⟨idx, h1⟩ a h2) (gtTuplePolyFrom szs (idx + 1) rest tup)
      else [(1, [])]
    else [(1, [])]
  | _, _ :: _, [] => [(1, [])]
private theorem gtDiffLin_eval (szs : List Nat) (i : Fin szs.length) (j : Nat) (hj : j < szs[i.val])
    (z : Fin (2 * szs.sum) → ℤ) :
    PolyExpr.eval (gtDiffLin szs i j hj) z = z (gtCoordX szs i j hj) - z (gtCoordY szs i j hj) := by
  simp [gtDiffLin, PolyExpr.ofLin, PolyExpr.eval_cons]; ring
private theorem gtTuplePolyFrom_deg (szs : List Nat) :
    ∀ (idx : Nat) (restSzs tup : List Nat), PolyExpr.HasDegBound (gtTuplePolyFrom szs idx restSzs tup) restSzs.length
  | _, [], _ => fun _ ht => by simp [gtTuplePolyFrom] at ht; subst ht; simp
  | idx, k :: rest, [] => fun _ ht => by simp [gtTuplePolyFrom] at ht; subst ht; simp
  | idx, k :: rest, a :: tup => by
    unfold gtTuplePolyFrom; split_ifs with h1 h2
    · have hd : PolyExpr.HasDegBound (gtDiffLin szs ⟨idx, h1⟩ a h2) 1 := PolyExpr.ofLin_deg _
      simpa [Nat.add_comm] using PolyExpr.mul_deg hd (gtTuplePolyFrom_deg szs (idx + 1) rest tup)
    · intro t ht; simp at ht; subst ht; simp
    · intro t ht; simp at ht; subst ht; simp
private def gtListProd (szs : List Nat) (z : Fin (2 * szs.sum) → ℤ) : Nat → List Nat → List Nat → ℤ
  | _, [], _ => 1
  | _, _ :: _, [] => 1
  | idx, _ :: rest, a :: tup =>
    if h1 : idx < szs.length then
      if h2 : a < szs[idx]'h1 then
        (z (gtCoordX szs ⟨idx, h1⟩ a h2) - z (gtCoordY szs ⟨idx, h1⟩ a h2)) * gtListProd szs z (idx + 1) rest tup
      else 1
    else 1
private theorem gtTuplePolyFrom_eval (szs : List Nat) (z : Fin (2 * szs.sum) → ℤ) :
    ∀ (idx : Nat) (restSzs tup : List Nat),
    PolyExpr.eval (gtTuplePolyFrom szs idx restSzs tup) z = gtListProd szs z idx restSzs tup
  | _, [], _ => by simp [gtTuplePolyFrom, gtListProd]
  | _, _ :: _, [] => by simp [gtTuplePolyFrom, gtListProd]
  | idx, _ :: rest, a :: tup => by
    unfold gtTuplePolyFrom gtListProd; by_cases h1 : idx < szs.length
    · by_cases h2 : a < szs[idx]'h1
      · rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h1),
          dite_eq_left_of_eq_true (eq_true h2), dite_eq_left_of_eq_true (eq_true h2),
          PolyExpr.mul_eval, gtDiffLin_eval, gtTuplePolyFrom_eval szs z (idx + 1) rest tup]
      · simp [h1, h2]
    · simp [h1]
private theorem gtTuplePolyFrom_abs_le_one_gen (szs : List Nat) (z : Fin (2 * szs.sum) → ℤ) (hz : IsBitVec z) :
    ∀ (idx : Nat) (restSzs tup : List Nat), |PolyExpr.eval (gtTuplePolyFrom szs idx restSzs tup) z| ≤ 1
  | _, [], _ => by simp [gtTuplePolyFrom]
  | _, _ :: _, [] => by simp [gtTuplePolyFrom]
  | idx, _ :: rest, a :: tup => by
    unfold gtTuplePolyFrom; by_cases h1 : idx < szs.length
    · by_cases h2 : a < szs[idx]'h1
      · rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2),
          PolyExpr.mul_eval, abs_mul, gtDiffLin_eval]
        have hd : |z (gtCoordX szs ⟨idx, h1⟩ a h2) - z (gtCoordY szs ⟨idx, h1⟩ a h2)| ≤ 1 := by
          rcases hz (gtCoordX szs ⟨idx, h1⟩ a h2) with hx | hx <;>
            rcases hz (gtCoordY szs ⟨idx, h1⟩ a h2) with hy | hy <;> simp [hx, hy]
        have ih := gtTuplePolyFrom_abs_le_one_gen szs z hz (idx + 1) rest tup
        nlinarith [abs_nonneg (PolyExpr.eval (gtTuplePolyFrom szs (idx + 1) rest tup) z)]
      · simp [h1, h2]
    · simp [h1]
private theorem gtTuplePolyFrom_abs_le_one (szs : List Nat) (z : Fin (2 * szs.sum) → ℤ)
    (hz : IsBitVec z) (tup : List Nat) :
    |PolyExpr.eval (gtTuplePolyFrom szs 0 szs tup) z| ≤ 1 :=
  gtTuplePolyFrom_abs_le_one_gen szs z hz 0 szs tup
private def gtAllTuples (ks : List Nat) (kd : Nat) : List (List Nat) :=
  buildAltTuples ordGT (fun _ => [[]]) true (ks ++ [kd])
private def gtPoly (ks : List Nat) (kd : Nat) : PolyExpr (2 * (ks ++ [kd]).sum) := weightedDomFrom 2 0
    ((gtAllTuples ks kd).map fun tup => gtTuplePolyFrom (ks ++ [kd]) 0 (ks ++ [kd]) tup)

/-- **Explicit Podolskii '13 `GT` Boolean function `podolskiiGTFn ks kd`** on `2 * (ks.sum + kd)` bits:
returns `true` if `x = y` in some block, else the sign of the highest-rank alternating nonzero
difference product `∏ (x^i_{α_i} - y^i_{α_i})`. -/
def podolskiiGTFn (ks : List Nat) (kd : Nat) (z : Fin (2 * (ks ++ [kd]).sum) → ℤ) : Bool :=
  match domLastOpt z
    ((gtAllTuples ks kd).map fun tup => gtTuplePolyFrom (ks ++ [kd]) 0 (ks ++ [kd]) tup) with
  | none => true
  | some v => decide (0 < v)

/-- **`deg_±(podolskiiGTFn) ≤ ks.length + 1`:** explicit degree-`d` PTF witness `gtPoly ks kd`. -/
theorem podolskii13_gt_deg_le (ks : List Nat) (kd : Nat) :
    IsPTF (ks.length + 1) IsBitVec (podolskiiGTFn ks kd) (gtPoly ks kd) := by
  let szs := ks ++ [kd]
  have hdeg : PolyExpr.HasDegBound (gtPoly ks kd) szs.length := weightedDomFrom_deg 2 0 _ fun e he => by
    obtain ⟨tup, _, rfl⟩ := List.mem_map.mp he; exact gtTuplePolyFrom_deg szs 0 szs tup
  refine ⟨by simpa [szs] using hdeg, fun z hz => ?_⟩
  have hbd : ∀ e ∈ (gtAllTuples ks kd).map (gtTuplePolyFrom szs 0 szs), |PolyExpr.eval e z| ≤ (1 : ℤ) := by
    intro e he; obtain ⟨tup, _, rfl⟩ := List.mem_map.mp he; exact gtTuplePolyFrom_abs_le_one szs z hz tup
  have hspec := weightedDomFrom_spec 2 1 (by decide) (by decide) z 0
    ((gtAllTuples ks kd).map (gtTuplePolyFrom szs 0 szs)) hbd
  change 0 ≤ PolyExpr.eval (weightedDomFrom 2 0 ((gtAllTuples ks kd).map (gtTuplePolyFrom szs 0 szs))) z ↔
    (match domLastOpt z ((gtAllTuples ks kd).map (gtTuplePolyFrom szs 0 szs)) with
      | none => true | some v => decide (0 < v)) = true
  cases hlast : domLastOpt z ((gtAllTuples ks kd).map (gtTuplePolyFrom szs 0 szs)) with
  | none => simp [hspec.1 hlast]
  | some v =>
    obtain ⟨hvne, hvpos, hvneg⟩ := hspec.2 v hlast
    by_cases hv : 0 < v
    · have h0 : 0 ≤ PolyExpr.eval (weightedDomFrom 2 0
          ((gtAllTuples ks kd).map (gtTuplePolyFrom szs 0 szs))) z := by linarith [hvpos hv]
      simp [hv, h0]
    · have hnot : ¬ (0 ≤ PolyExpr.eval (weightedDomFrom 2 0
          ((gtAllTuples ks kd).map (gtTuplePolyFrom szs 0 szs))) z) := by linarith [hvneg (by omega)]
      simp [hv, hnot]
/-- Evaluate a block-indexed function `f block j` at a flat coordinate `c`. -/
def evalBlockFn : List Nat → Nat → (Nat → Nat → ℤ) → Nat → ℤ
  | [], _, _, _ => 0
  | k :: ks, idx, f, c => if c < k then f idx c else evalBlockFn ks (idx + 1) f (c - k)
/-- `evalBlockFn` at the flat coordinate of `(i, j)` is `f (idx + i) j`. -/
theorem evalBlockFn_eq :
    ∀ (szs : List Nat) (idx i j : Nat) (f : Nat → Nat → ℤ) (hi : i < szs.length) (_hj : j < szs[i]),
    evalBlockFn szs idx f (blockOffset szs i + j) = f (idx + i) j
  | [], _, _, _, _, hi, _ => by simp at hi
  | k :: _, idx, 0, j, f, _, hj => by
    simp only [blockOffset, List.take_zero, List.sum_nil, zero_add, evalBlockFn, Nat.add_zero]
    simp only [List.getElem_cons_zero] at hj; simp [hj]
  | k :: ks, idx, i + 1, j, f, hi, hj => by
    have ih := evalBlockFn_eq ks (idx + 1) i j f (by simp at hi; exact hi) (by simpa using hj)
    have hbo : blockOffset (k :: ks) (i + 1) + j = k + ((ks.take i).sum + j) := by simp [blockOffset, add_assoc]
    rw [hbo]; dsimp only [evalBlockFn]; have hnot : ¬ (k + ((ks.take i).sum + j) < k) := by omega
    simp only [hnot, ↓reduceIte, show k + ((ks.take i).sum + j) - k = (ks.take i).sum + j by omega]
    rw [blockOffset] at ih; rwa [show idx + (i + 1) = idx + 1 + i by omega]
private def gtSub (szs : List Nat) (c : Fin (2 * szs.sum)) : List (ℤ × Fin (2 * szs.sum)) :=
  if hc : c.val < szs.sum then [(1, ⟨c.val, by omega⟩), (1, ⟨szs.sum + c.val, by omega⟩)]
  else [(-1, ⟨c.val - szs.sum, by omega⟩), (1, ⟨c.val, by omega⟩)]
private theorem gtSub_weight_le (szs : List Nat) (c : Fin (2 * szs.sum)) :
    PolyExpr.weight (PolyExpr.ofLin (gtSub szs c)) ≤ 2 := by
  unfold gtSub; split_ifs <;> simp [PolyExpr.ofLin, PolyExpr.weight]
private def uvOfXY (szs : List Nat) (x y : Fin szs.sum → ℤ) (c : Fin (2 * szs.sum)) : ℤ :=
  if hc : c.val < szs.sum then x ⟨c.val, hc⟩ - y ⟨c.val, hc⟩
  else x ⟨c.val - szs.sum, by omega⟩ + y ⟨c.val - szs.sum, by omega⟩
private def xyOfVec (szs : List Nat) (x y : Fin szs.sum → ℤ) (c : Fin (2 * szs.sum)) : ℤ :=
  if hc : c.val < szs.sum then x ⟨c.val, hc⟩ else y ⟨c.val - szs.sum, by omega⟩
private theorem gtSub_eval (szs : List Nat) (x y : Fin szs.sum → ℤ) (c : Fin (2 * szs.sum)) :
    PolyExpr.eval (PolyExpr.ofLin (gtSub szs c)) (uvOfXY szs x y) = 2 * xyOfVec szs x y c := by
  unfold gtSub uvOfXY xyOfVec; by_cases hc : c.val < szs.sum
  · have h1 : ¬ (szs.sum + c.val < szs.sum) := by omega
    simp [hc, h1, show szs.sum + c.val - szs.sum = c.val by omega, PolyExpr.ofLin, PolyExpr.eval_cons]; ring
  · simp [hc, show c.val - szs.sum < szs.sum by omega, PolyExpr.ofLin, PolyExpr.eval_cons]; ring
private theorem xyOfVec_isBitVec (szs : List Nat) {x y : Fin szs.sum → ℤ}
    (hx : ∀ c, x c = 0 ∨ x c = 1) (hy : ∀ c, y c = 0 ∨ y c = 1) : IsBitVec (xyOfVec szs x y) := by
  intro c; unfold xyOfVec; split_ifs <;> [exact hx _; exact hy _]
/-- Group `i` of `GT` variables: block `i` lifted into the `2 * szs.sum` variables. -/
def gtGroupAt (szs : List Nat) (i : Nat) : Finset (Fin (2 * szs.sum)) :=
  if hi : i < szs.length then liftFinset (by omega : szs.sum ≤ 2 * szs.sum) (blockFinset szs ⟨i, hi⟩) else ∅
/-- All `GT` sign-flip groups, one per block. -/
def gtGroups (szs : List Nat) : List (Finset (Fin (2 * szs.sum))) := (List.range szs.length).map (gtGroupAt szs)
private theorem gtGroups_eq_map_finRange (szs : List Nat) : gtGroups szs = (List.finRange szs.length).map fun i =>
    liftFinset (by omega : szs.sum ≤ 2 * szs.sum) (blockFinset szs i) := by
  unfold gtGroups; refine List.ext_getElem (by simp) fun i hi1 _ => ?_
  have hi : i < szs.length := by simpa using hi1
  simp [gtGroupAt, hi]
private theorem gtGroups_pairwise_disjoint (szs : List Nat) : (gtGroups szs).Pairwise Disjoint := by
  have h1 : gtGroups szs = ((List.finRange szs.length).map (blockFinset szs)).map
      (liftFinset (by omega : szs.sum ≤ 2 * szs.sum)) := by rw [gtGroups_eq_map_finRange, List.map_map]; rfl
  rw [h1]; exact liftFinset_pairwise_disjoint _ _ (blockFinset_pairwise_disjoint szs)
private theorem gtGroups_length (szs : List Nat) : (gtGroups szs).length = szs.length := by simp [gtGroups]
/-- Flat variable for coordinate `a` of block `i` (defaulting to `0` when out of range). -/
def gtVar (szs : List Nat) (hPos : 0 < szs.sum) (i a : Nat) : Fin (2 * szs.sum) :=
  if h : blockOffset szs i + a < 2 * szs.sum then ⟨blockOffset szs i + a, h⟩ else ⟨0, by omega⟩
/-- In range, `gtVar` is the flat coordinate `blockOffset szs i + a`. -/
theorem gtVar_val_of_lt (szs : List Nat) (hPos : 0 < szs.sum) (i a : Nat)
    (h : blockOffset szs i + a < 2 * szs.sum) : (gtVar szs hPos i a).val = blockOffset szs i + a := by
  unfold gtVar; split_ifs; rfl
private theorem gtVar_eq_coordX (szs : List Nat) (hPos : 0 < szs.sum) (i : Fin szs.length) (a : Nat)
    (ha : a < szs[i.val]) : gtVar szs hPos i.val a = gtCoordX szs i a ha := by
  have hlt := blockOffset_add_lt szs i.val i.isLt a ha; ext; exact gtVar_val_of_lt szs hPos i.val a (by omega)
private theorem gtVar_mem_group (szs : List Nat) (hPos : 0 < szs.sum) (i a : Nat)
    (hi : i < szs.length) (ha : a < szs[i]) : gtVar szs hPos i a ∈ gtGroupAt szs i := by
  rw [gtGroupAt, dite_eq_left_of_eq_true (eq_true hi), mem_liftFinset]; have hlt := blockOffset_add_lt szs i hi a ha
  exact ⟨⟨blockOffset szs i + a, hlt⟩, (mem_blockFinset szs ⟨i, hi⟩ _).mpr (by dsimp; omega),
    (gtVar_val_of_lt szs hPos i a (by omega)).symm⟩
/-- Map a per-block coordinate tuple to the corresponding list of flat variables. -/
def gtVarListFrom (szs : List Nat) (hPos : 0 < szs.sum) : Nat → List Nat → List (Fin (2 * szs.sum))
  | _, [] => []
  | idx, a :: as => gtVar szs hPos idx a :: gtVarListFrom szs hPos (idx + 1) as
private theorem gtVarListFrom_append (szs : List Nat) (hPos : 0 < szs.sum) : ∀ (idx : Nat) (xs ys : List Nat),
    gtVarListFrom szs hPos idx (xs ++ ys) =
    gtVarListFrom szs hPos idx xs ++ gtVarListFrom szs hPos (idx + xs.length) ys
  | _, [], ys => by simp [gtVarListFrom]
  | idx, x :: xs, ys => by
    simp only [List.cons_append, gtVarListFrom, List.length_cons,
      gtVarListFrom_append szs hPos (idx + 1) xs ys, show idx + 1 + xs.length = idx + (xs.length + 1) by omega]
private theorem gtVarListFrom_length (szs : List Nat) (hPos : 0 < szs.sum) :
    ∀ idx tup, (gtVarListFrom szs hPos idx tup).length = tup.length
  | _, [] => rfl
  | idx, _ :: tup => by simp [gtVarListFrom, gtVarListFrom_length szs hPos (idx + 1) tup]
private theorem gtVarListFrom_getElem (szs : List Nat) (hPos : 0 < szs.sum) :
    ∀ (idx : Nat) (ts : List Nat) (m : Nat) (hm : m < ts.length), let l := gtVarListFrom szs hPos idx ts
      l[m]'(by rw [gtVarListFrom_length]; exact hm) = gtVar szs hPos (idx + m) (ts.getD m 0)
  | _, [], _, hm => by simp at hm
  | idx, x :: _, 0, _ => by simp [gtVarListFrom]
  | idx, _ :: xs, m + 1, hm => by
    have ih := gtVarListFrom_getElem szs hPos (idx + 1) xs m (by simpa using hm)
    simpa [gtVarListFrom, show idx + 1 + m = idx + (m + 1) by omega] using ih
private def IsGTUV (szs : List Nat) (z : Fin (2 * szs.sum) → ℤ) : Prop := ∃ x y : Fin szs.sum → ℤ,
    (∀ c, x c = 0 ∨ x c = 1) ∧ (∀ c, y c = 0 ∨ y c = 1) ∧ (∀ i : Fin szs.length, ∃ j : Nat, ∃ hj : j < szs[i.val],
      x ⟨blockOffset szs i.val + j, blockOffset_add_lt szs i.val i.isLt j hj⟩ ≠
        y ⟨blockOffset szs i.val + j, blockOffset_add_lt szs i.val i.isLt j hj⟩) ∧
    z = uvOfXY szs x y
private def swapBlockXY (szs : List Nat) (i : Fin szs.length) (x y : Fin szs.sum → ℤ) : Fin szs.sum → ℤ := fun c =>
    if blockOffset szs i.val ≤ c.val ∧ c.val < blockOffset szs i.val + szs[i.val] then y c else x c
private theorem flipSign_gtGroup_uvOfXY (szs : List Nat) (i : Fin szs.length) (x y : Fin szs.sum → ℤ) :
    flipSign (gtGroupAt szs i.val) (uvOfXY szs x y) = uvOfXY szs (swapBlockXY szs i x y) (swapBlockXY szs i y x) := by
  funext c
  by_cases hc : c.val < szs.sum
  · have hm : c ∈ gtGroupAt szs i.val ↔
        (blockOffset szs i.val ≤ c.val ∧ c.val < blockOffset szs i.val + szs[i.val]) := by
      rw [gtGroupAt, dite_eq_left_of_eq_true (eq_true i.isLt), mem_liftFinset]
      refine ⟨fun ⟨u, hu, huv⟩ => by rw [mem_blockFinset] at hu; dsimp at hu; omega,
        fun hb => ⟨⟨c.val, hc⟩, (mem_blockFinset szs ⟨i.val, i.isLt⟩ _).mpr (by dsimp; exact hb), rfl⟩⟩
    by_cases hb : blockOffset szs i.val ≤ c.val ∧ c.val < blockOffset szs i.val + szs[i.val]
    · simp only [flipSign, hm.mpr hb, ↓reduceIte, uvOfXY, hc, ↓reduceDIte, swapBlockXY, hb, and_self]; ring
    · simp only [flipSign, mt hm.mp hb, ↓reduceIte, uvOfXY, hc, ↓reduceDIte, swapBlockXY]
      split_ifs with h1 <;> [exact absurd h1 hb; rfl]
  · have hnot : c ∉ gtGroupAt szs i.val := by
      rw [gtGroupAt, dite_eq_left_of_eq_true (eq_true i.isLt), mem_liftFinset]
      rintro ⟨u, _, huv⟩; exact hc (huv ▸ u.isLt)
    simp only [flipSign, hnot, ↓reduceIte, uvOfXY, hc, ↓reduceDIte, swapBlockXY]; split_ifs <;> ring
private theorem isGTUV_flipSign (szs : List Nat) :
    ∀ S ∈ gtGroups szs, ∀ z, IsGTUV szs z → IsGTUV szs (flipSign S z) := by
  intro S hS z ⟨x, y, hx, hy, hdiff, hz⟩
  rw [gtGroups, List.mem_map] at hS; obtain ⟨i, hi, rfl⟩ := hS; rw [List.mem_range] at hi
  rw [hz, flipSign_gtGroup_uvOfXY szs ⟨i, hi⟩ x y]
  refine ⟨swapBlockXY szs ⟨i, hi⟩ x y, swapBlockXY szs ⟨i, hi⟩ y x,
    fun c => by dsimp only [swapBlockXY]; split_ifs <;> [exact hy c; exact hx c],
    fun c => by dsimp only [swapBlockXY]; split_ifs <;> [exact hx c; exact hy c], fun j => ?_, rfl⟩
  obtain ⟨k, hk, hne⟩ := hdiff j; refine ⟨k, hk, ?_⟩
  dsimp only [swapBlockXY]; split_ifs <;> [exact Ne.symm hne; exact hne]
private def uvOfSignedU (szs : List Nat) (u : Fin szs.sum → ℤ) : Fin (2 * szs.sum) → ℤ :=
  uvOfXY szs (fun c => if u c = 1 then 1 else 0) (fun c => if u c = -1 then 1 else 0)
private def xyOfSignedU (szs : List Nat) (u : Fin szs.sum → ℤ) : Fin (2 * szs.sum) → ℤ :=
  xyOfVec szs (fun c => if u c = 1 then 1 else 0) (fun c => if u c = -1 then 1 else 0)
private theorem fin_sum_split_blocks : ∀ (szs : List Nat) (c : Nat), c < szs.sum →
    ∃ i j, ∃ (_ : i < szs.length), ∃ (_ : j < szs[i]), c = blockOffset szs i + j
  | [], _, hc => by simp at hc
  | k :: ks, c, hc => by
    by_cases hck : c < k
    · exact ⟨0, c, by simp, by simpa using hck, by simp [blockOffset]⟩
    · have hc' : c - k < ks.sum := by have hs : (k :: ks).sum = k + ks.sum := List.sum_cons; omega
      obtain ⟨i, j, hi, hj, heq⟩ := fin_sum_split_blocks ks (c - k) hc'
      let l := k :: ks; have hi' : i + 1 < l.length := by simp [l, hi]
      refine ⟨i + 1, j, hi', (by simpa [l] using hj), ?_⟩
      dsimp only [blockOffset] at heq; simp only [blockOffset, List.take_succ_cons, List.sum_cons]; omega
private theorem gtGroups_split {szs prefSzs : List Nat} {k : Nat} {suffSzs : List Nat}
    (hEq : szs = prefSzs ++ [k] ++ suffSzs) : gtGroups szs = (List.range prefSzs.length).map (gtGroupAt szs) ++
    [gtGroupAt szs prefSzs.length] ++
    (List.range suffSzs.length).map (fun j => gtGroupAt szs (prefSzs.length + 1 + j)) := by
  subst hEq; have hlen : (prefSzs ++ [k] ++ suffSzs).length = prefSzs.length + 1 + suffSzs.length := by simp; omega
  unfold gtGroups; rw [hlen, List.range_add, List.range_add, List.range_one]
  simp only [List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def, List.append_assoc]; rfl
private theorem gtGroupAt_mem_bounds {szs : List Nat} (hPos : 0 < szs.sum) {idx : Nat}
    (hi : idx < szs.length) {v : Fin (2 * szs.sum)} (hv : v ∈ gtGroupAt szs idx) :
    ∃ a, ∃ (_ : a < szs[idx]), v = gtVar szs hPos idx a := by
  simp only [gtGroupAt, hi, ↓reduceDIte, mem_liftFinset] at hv
  obtain ⟨u0, hu0, huv⟩ := hv; rw [mem_blockFinset] at hu0; dsimp at hu0
  refine ⟨u0.val - blockOffset szs idx, by omega, ?_⟩
  have hlt := blockOffset_add_lt szs idx hi (u0.val - blockOffset szs idx) (by omega)
  ext; rw [gtVar_val_of_lt szs hPos idx _ (by omega)]; omega
private theorem gtVarListFrom_prod_one (szs : List Nat) (hPos : 0 < szs.sum) (z : Fin (2 * szs.sum) → ℤ) (idx : Nat) :
    ∀ (ts : List Nat), (∀ m, m < ts.length → z (gtVar szs hPos (idx + m) (ts.getD m 0)) = 1) →
    ((gtVarListFrom szs hPos idx ts).map z).prod = 1
  | [], _ => by simp [gtVarListFrom]
  | a :: ts, hval => by
    simp only [gtVarListFrom, List.map_cons, List.prod_cons]
    have h0' : z (gtVar szs hPos idx a) = 1 := by simpa using hval 0 (by simp)
    have ih' := gtVarListFrom_prod_one szs hPos z (idx + 1) ts fun m hm => by
      simpa [show idx + 1 + m = idx + (m + 1) by omega] using hval (m + 1) (by simp only [List.length_cons]; omega)
    rw [h0', ih', mul_one]
private theorem list_getElem_append3_left {α : Type*} (a : List α) (x : α) (b : List α) {i : Nat} (hi : i < a.length) :
    let l := a ++ [x] ++ b; l[i]'(by simp [l]; omega) = a[i] := by
  intro l; simp only [l, List.append_assoc, List.getElem_append_left hi]
private theorem list_getElem_append3_mid {α : Type*} (a : List α) (x : α) (b : List α) :
    let l := a ++ [x] ++ b; l[a.length]'(by simp [l]) = x := by
  intro l; simp only [l, List.append_assoc]; rw [List.getElem_append_right (le_refl _)]; simp
private theorem list_getElem_append3_right {α : Type*} (a : List α) (x : α) (b : List α) {i : Nat} (hi : i < b.length) :
    let l := a ++ [x] ++ b; l[a.length + 1 + i]'(by simp [l]; omega) = b[i] := by
  intro l; simp only [l, List.append_assoc]; rw [List.getElem_append_right (by omega)]
  simp only [show a.length + 1 + i - a.length = i + 1 by omega, List.singleton_append, List.getElem_cons_succ]
/-- Indexing `a ++ [x] ++ b` inside `a`. -/
theorem getElem_append3_left_eq {α : Type*} {l a b : List α} {x : α} (h : l = a ++ [x] ++ b) {i : Nat}
    (hi : i < a.length) : l[i]'(by simp [h]; omega) = a[i] := by subst h; exact list_getElem_append3_left a x b hi
/-- Indexing `a ++ [x] ++ b` at the middle element `x`. -/
theorem getElem_append3_mid_eq {α : Type*} {l a b : List α} {x : α} (h : l = a ++ [x] ++ b) :
    l[a.length]'(by simp [h]) = x := by subst h; exact list_getElem_append3_mid a x b
/-- Indexing `a ++ [x] ++ b` inside `b`. -/
theorem getElem_append3_right_idx {α : Type*} {l a b : List α} {x : α} (h : l = a ++ [x] ++ b)
    {i : Nat} (h1 : a.length < i) (h2 : i < l.length) :
    l[i]'h2 = b[i - a.length - 1]'(by subst h; simp at h2; omega) := by
  subst h; have hi : i - a.length - 1 < b.length := by simp at h2; omega
  simpa [show a.length + 1 + (i - a.length - 1) = i by omega] using list_getElem_append3_right a x b hi
/-- Restricting a group-odd `GT` polynomial to one free block gives a linear form whose coefficients
    are the extracted group coefficients. -/
theorem gtGroups_slice_eval (szs prefSzs : List Nat) (k : Nat) (suffSzs : List Nat)
    (hEq : szs = prefSzs ++ [k] ++ suffSzs) (hPos : 0 < szs.sum) {q : PolyExpr (2 * szs.sum)}
    (hqDeg : PolyExpr.HasDegBound q szs.length)
    (hqOdd : ∀ t ∈ q, ∀ S ∈ gtGroups szs, t.2.countP (fun v => decide (v ∈ S)) % 2 = 1)
    (tupPref tupSuff : List Nat) (hLenP : tupPref.length = prefSzs.length) (hLenS : tupSuff.length = suffSzs.length)
    (hPrefLt : ∀ i (hi : i < prefSzs.length), tupPref.getD i 0 < prefSzs[i])
    (hSuffLt : ∀ i (hi : i < suffSzs.length), tupSuff.getD i 0 < suffSzs[i])
    (gBlock : Nat → ℤ) (z : Fin (2 * szs.sum) → ℤ)
    (hz_coord : ∀ i (hi : i < szs.length) a (_ha : a < szs[i]), z (gtVar szs hPos i a) =
      if i < prefSzs.length then (if a = tupPref.getD i 0 then 1 else 0)
      else if i = prefSzs.length then gBlock a else (if a = tupSuff.getD (i - prefSzs.length - 1) 0 then 1 else 0)) :
    PolyExpr.eval q z = ∑ j ∈ Finset.range k, extractGroupCoeff (gtGroups szs) q
        (gtVarListFrom szs hPos 0 (tupPref ++ [j] ++ tupSuff)) * gBlock j := by
  let l := prefSzs.length; have hSlen : szs.length = l + 1 + suffSzs.length := by simp [hEq, l]; omega
  have hMid := getElem_append3_mid_eq hEq
  let prefGs := (List.range l).map (gtGroupAt szs); let Sl := gtGroupAt szs l
  let suffGs := (List.range suffSzs.length).map fun j => gtGroupAt szs (l + 1 + j)
  have hgsEq : gtGroups szs = prefGs ++ [Sl] ++ suffGs := gtGroups_split hEq
  have hpw : (prefGs ++ [Sl] ++ suffGs).Pairwise Disjoint := hgsEq ▸ gtGroups_pairwise_disjoint szs
  have hdeg' : PolyExpr.HasDegBound q (prefGs ++ [Sl] ++ suffGs).length := by
    rw [← hgsEq, gtGroups_length]; exact hqDeg
  have hodd' : ∀ t ∈ q, ∀ S ∈ prefGs ++ [Sl] ++ suffGs,
      t.2.countP (fun v => decide (v ∈ S)) % 2 = 1 := by rw [← hgsEq]; exact hqOdd
  let pVars := gtVarListFrom szs hPos 0 tupPref; let sVars := gtVarListFrom szs hPos (l + 1) tupSuff
  have hpLen : pVars.length = prefGs.length := by simp [pVars, prefGs, gtVarListFrom_length, hLenP, l]
  have hsLen : sVars.length = suffGs.length := by simp [sVars, suffGs, gtVarListFrom_length, hLenS]
  have hzP : ∀ i (hi : i < prefGs.length), ∀ v ∈ prefGs[i], v ≠ pVars[i]'(by omega) → z v = 0 := by
    intro i hi v hv hne; have hil : i < l := by simp [prefGs] at hi; exact hi
    obtain ⟨a, ha, rfl⟩ := gtGroupAt_mem_bounds hPos (by omega : i < szs.length) (by simpa [prefGs] using hv)
    have hpv : pVars[i]'(by omega) = gtVar szs hPos i (tupPref.getD i 0) := by
      simpa using gtVarListFrom_getElem szs hPos 0 tupPref i (by omega)
    have hane : a ≠ tupPref.getD i 0 := fun haeq => hne (by rw [hpv, haeq])
    rw [hz_coord i (by omega) a ha]; simp only [show i < prefSzs.length from hil, ↓reduceIte, hane]
  have hzS : ∀ i (hi : i < suffGs.length), ∀ v ∈ suffGs[i], v ≠ sVars[i]'(by omega) → z v = 0 := by
    intro i hi v hv hne; have hisuff : i < suffSzs.length := by simp [suffGs] at hi; exact hi
    obtain ⟨a, ha, rfl⟩ := gtGroupAt_mem_bounds hPos (by omega : l + 1 + i < szs.length)
      (by simpa [suffGs] using hv)
    have hsv : sVars[i]'(by omega) = gtVar szs hPos (l + 1 + i) (tupSuff.getD i 0) :=
      gtVarListFrom_getElem szs hPos (l + 1) tupSuff i (by omega)
    have hane : a ≠ tupSuff.getD i 0 := fun haeq => hne (by rw [hsv, haeq])
    rw [hz_coord (l + 1 + i) (by omega) a ha]
    simp only [show ¬ (l + 1 + i < prefSzs.length) by omega, show ¬ (l + 1 + i = prefSzs.length) by omega, ↓reduceIte,
      show l + 1 + i - prefSzs.length - 1 = i by omega, hane]
  have hslice := eval_slice_eq_sum_extractGroupCoeff prefGs Sl suffGs hpw hdeg' hodd' pVars sVars hpLen hsLen z hzP hzS
  have hp1 : (pVars.map z).prod = 1 := gtVarListFrom_prod_one szs hPos z 0 tupPref fun m hm => by
    have hm' : m < prefSzs.length := hLenP ▸ hm
    rw [Nat.zero_add, hz_coord m (by omega) _ (getElem_append3_left_eq hEq hm' ▸ hPrefLt m hm')]; simp [hm']
  have hs1 : (sVars.map z).prod = 1 := gtVarListFrom_prod_one szs hPos z (l + 1) tupSuff fun m hm => by
    have hm' : m < suffSzs.length := hLenS ▸ hm
    have hget1 := getElem_append3_right_idx hEq (by show prefSzs.length < l + 1 + m; omega)
      (by omega : l + 1 + m < szs.length)
    have hcongr : ∀ {i j : Nat} (hi : i < suffSzs.length) (hj : j < suffSzs.length),
        i = j → suffSzs[i]'hi = suffSzs[j]'hj := fun _ _ hij => by subst hij; rfl
    rw [hz_coord (l + 1 + m) (by omega) _ ((hget1.trans (hcongr _ hm' (by dsimp [l]; omega))) ▸ hSuffLt m hm')]
    simp [show ¬ (l + 1 + m < prefSzs.length) by omega, show ¬ (l + 1 + m = prefSzs.length) by omega,
      show l + 1 + m - prefSzs.length - 1 = m by omega]
  rw [hp1, hs1, one_mul, one_mul, ← hgsEq] at hslice; rw [hslice]; have hls : l < szs.length := by omega
  refine Finset.sum_nbij' (fun v => v.val - blockOffset szs l) (gtVar szs hPos l)
    (fun v hv => Finset.mem_range.mpr <| by
      obtain ⟨j, hj, rfl⟩ := gtGroupAt_mem_bounds hPos hls hv
      rw [gtVar_val_of_lt szs hPos l j (by have := blockOffset_add_lt szs l hls j hj; omega)]
      dsimp only [l] at hj; rw [← hMid]; simpa using hj)
    (fun j hj => gtVar_mem_group szs hPos l j hls (hMid.symm ▸ Finset.mem_range.mp hj))
    (fun v hv => by
      obtain ⟨j, hj, rfl⟩ := gtGroupAt_mem_bounds hPos hls hv
      rw [show (gtVar szs hPos l j).val - blockOffset szs l = j by
        rw [gtVar_val_of_lt szs hPos l j (by have := blockOffset_add_lt szs l hls j hj; omega)]; omega])
    (fun j hj => by
      have := blockOffset_add_lt szs l hls j (hMid.symm ▸ Finset.mem_range.mp hj)
      rw [gtVar_val_of_lt szs hPos l j (by omega)]; omega)
    (fun v hv => by
      obtain ⟨j, hj, rfl⟩ := gtGroupAt_mem_bounds hPos hls hv; have := blockOffset_add_lt szs l hls j hj
      have hjEq : (gtVar szs hPos l j).val - blockOffset szs l = j := by
        rw [gtVar_val_of_lt szs hPos l j (by omega)]; omega
      have hvList : pVars ++ [gtVar szs hPos l j] ++ sVars =
          gtVarListFrom szs hPos 0 (tupPref ++ [j] ++ tupSuff) := by
        simp [pVars, sVars, gtVarListFrom_append, hLenP, gtVarListFrom, l]
      rw [hjEq, hvList, hz_coord l hls j hj]; simp [l])

private theorem gtLike_slice_spec (szs prefSzs : List Nat) (k : Nat) (suffSzs : List Nat)
    (hEq : szs = prefSzs ++ [k] ++ suffSzs) (hPos : 0 < szs.sum) {q : PolyExpr (2 * szs.sum)}
    (hqDeg : PolyExpr.HasDegBound q szs.length)
    (hqOdd : ∀ t ∈ q, ∀ S ∈ gtGroups szs, t.2.countP (fun v => decide (v ∈ S)) % 2 = 1)
    (tupPref tupSuff : List Nat) (hLenP : tupPref.length = prefSzs.length) (hLenS : tupSuff.length = suffSzs.length)
    (hPrefLt : ∀ i (hi : i < prefSzs.length), tupPref.getD i 0 < prefSzs[i])
    (hSuffLt : ∀ i (hi : i < suffSzs.length), tupSuff.getD i 0 < suffSzs[i])
    (gBlock : Nat → ℤ) (hgVals : ∀ j, j < k → gBlock j = -1 ∨ gBlock j = 0 ∨ gBlock j = 1)
    (hgNe : ∃ j0, j0 < k ∧ gBlock j0 ≠ 0) : let l := prefSzs.length
    let fSlice : Nat → Nat → ℤ := fun i j =>
      if i < l then (if j = tupPref.getD i 0 then 1 else 0)
      else if i = l then gBlock j else (if j = tupSuff.getD (i - l - 1) 0 then 1 else 0)
    let u : Fin szs.sum → ℤ := fun c => evalBlockFn szs 0 fSlice c.val
    let z := uvOfSignedU szs u; let xy := xyOfSignedU szs u
    IsGTUV szs z ∧ (∀ i (hi : i < szs.length) a (ha : a < szs[i]),
      xy (gtCoordX szs ⟨i, hi⟩ a ha) - xy (gtCoordY szs ⟨i, hi⟩ a ha) = fSlice i a) ∧
    PolyExpr.eval q z = ∑ j ∈ Finset.range k, extractGroupCoeff (gtGroups szs) q
        (gtVarListFrom szs hPos 0 (tupPref ++ [j] ++ tupSuff)) * gBlock j := by
  intro l fSlice u z xy; have hSlen : szs.length = l + 1 + suffSzs.length := by simp [hEq, l]; omega
  have hMid := getElem_append3_mid_eq hEq
  have hfVals : ∀ i (hi : i < szs.length) j (hj : j < szs[i]),
      fSlice i j = -1 ∨ fSlice i j = 0 ∨ fSlice i j = 1 := fun i _ j hj => by
    dsimp only [fSlice]; split_ifs
    · right; right; rfl
    · right; left; rfl
    · exact hgVals j (by rw [← hMid]; simpa [l, ‹i = l›] using hj)
    · right; right; rfl
    · right; left; rfl
  have hz_coord : ∀ i (hi : i < szs.length) a (ha : a < szs[i]),
      z (gtVar szs hPos i a) = fSlice i a := fun i hi a ha => by
    have hlt := blockOffset_add_lt szs i hi a ha
    have hvEq : gtVar szs hPos i a = ⟨blockOffset szs i + a, by omega⟩ :=
      Fin.ext (gtVar_val_of_lt szs hPos i a (by omega))
    have huEq : u ⟨blockOffset szs i + a, hlt⟩ = fSlice i a := by simpa [u] using evalBlockFn_eq szs 0 i a fSlice hi ha
    rw [hvEq]; dsimp only [z, uvOfSignedU, uvOfXY]; simp only [hlt, ↓reduceDIte, huEq]
    rcases hfVals i hi a ha with h | h | h <;> simp [h]
  have hxyDiff : ∀ i (hi : i < szs.length) a (ha : a < szs[i]),
      xy (gtCoordX szs ⟨i, hi⟩ a ha) - xy (gtCoordY szs ⟨i, hi⟩ a ha) = fSlice i a := fun i hi a ha => by
    have hlt := blockOffset_add_lt szs i hi a ha
    have huEq : u ⟨blockOffset szs i + a, hlt⟩ = fSlice i a := by simpa [u] using evalBlockFn_eq szs 0 i a fSlice hi ha
    dsimp only [xy, xyOfSignedU, xyOfVec, gtCoordX, gtCoordY]
    simp only [hlt, show ¬ (szs.sum + (blockOffset szs i + a) < szs.sum) by omega, ↓reduceDIte,
      show szs.sum + (blockOffset szs i + a) - szs.sum = blockOffset szs i + a by omega, huEq]
    rcases hfVals i hi a ha with h | h | h <;> simp [h]
  have his : IsGTUV szs z := by
    refine ⟨fun c => if u c = 1 then 1 else 0, fun c => if u c = -1 then 1 else 0,
      fun c => by dsimp only; split_ifs <;> simp, fun c => by dsimp only; split_ifs <;> simp, fun i => ?_, rfl⟩
    have hsz : ∃ j < szs[i.val], fSlice i.val j ≠ 0 := by
      by_cases hml : i.val < l
      · exact ⟨tupPref.getD i.val 0, getElem_append3_left_eq hEq hml ▸ hPrefLt i.val hml,
          by simp only [fSlice, hml, ↓reduceIte]; decide⟩
      · by_cases hmeq : i.val = l
        · obtain ⟨j0, hj0, hgj0⟩ := hgNe
          exact ⟨j0, by rw [show szs[i.val] = k by simpa [l, hmeq] using hMid]; exact hj0,
            by simp only [fSlice, hmeq, lt_irrefl, ↓reduceIte]; exact hgj0⟩
        · have hmgt : i.val - l - 1 < suffSzs.length := by omega
          exact ⟨tupSuff.getD (i.val - l - 1) 0,
            (getElem_append3_right_idx hEq (by show prefSzs.length < i.val; omega) i.isLt) ▸ hSuffLt _ hmgt,
            by simp only [fSlice, hml, hmeq, ↓reduceIte]; decide⟩
    obtain ⟨j, hj, hne⟩ := hsz; refine ⟨j, hj, ?_⟩
    have huEq : u ⟨blockOffset szs i.val + j, blockOffset_add_lt szs i.val i.isLt j hj⟩ = fSlice i.val j := by
      simpa [u] using evalBlockFn_eq szs 0 i.val j fSlice i.isLt hj
    have hv := hfVals i.val i.isLt j hj; dsimp only; rw [huEq]; rcases hv with h | h | h <;> simp [h] at hne ⊢
  exact ⟨his, hxyDiff, gtGroups_slice_eval szs prefSzs k suffSzs hEq hPos hqDeg hqOdd
    tupPref tupSuff hLenP hLenS hPrefLt hSuffLt gBlock z hz_coord⟩
/-- Last nonzero value in a list of integers, if any. -/
def lastNonzeroVal : List ℤ → Option ℤ
  | [] => none
  | v :: vs => match lastNonzeroVal vs with | some r => some r | none => if v = 0 then none else some v
/-- `domLastOpt` is `lastNonzeroVal` of the evaluations. -/
theorem domLastOpt_eq_lastNonzeroVal {m : Nat} {α : Type*} (z : Fin m → ℤ) (poly : α → PolyExpr m) :
    ∀ (xs : List α), domLastOpt z (xs.map poly) = lastNonzeroVal (xs.map fun x => PolyExpr.eval (poly x) z)
  | [] => rfl
  | x :: xs => by simp only [List.map_cons, domLastOpt, lastNonzeroVal, domLastOpt_eq_lastNonzeroVal z poly xs]
private theorem lastNonzeroVal_append : ∀ (a b : List ℤ),
    lastNonzeroVal (a ++ b) = match lastNonzeroVal b with | some r => some r | none => lastNonzeroVal a
  | [], b => by cases h : lastNonzeroVal b <;> simp [h, lastNonzeroVal]
  | x :: a, b => by
    have ih := lastNonzeroVal_append a b; simp only [List.cons_append, lastNonzeroVal]; rw [ih]
    cases lastNonzeroVal b <;> rfl
private theorem domLastOpt_append {m : Nat} (z : Fin m → ℤ) : ∀ (a b : List (PolyExpr m)),
    domLastOpt z (a ++ b) = match domLastOpt z b with | some r => some r | none => domLastOpt z a
  | [], b => by cases h : domLastOpt z b <;> simp [h, domLastOpt]
  | e :: a, b => by
    have ih := domLastOpt_append z a b; simp only [List.cons_append, domLastOpt]; rw [ih]
    cases domLastOpt z b <;> rfl
private theorem domLastOpt_flatMap_none {m : Nat} {α : Type*} (z : Fin m → ℤ) (f : α → List (PolyExpr m)) :
    ∀ (xs : List α), (∀ x ∈ xs, domLastOpt z (f x) = none) → domLastOpt z (xs.flatMap f) = none
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.flatMap_cons, domLastOpt_append,
      domLastOpt_flatMap_none z f xs (fun u hu => h u (List.mem_cons_of_mem x hu)), h x List.mem_cons_self]
private theorem domLastOpt_flatMap_eq_some {m : Nat} {α : Type*} (z : Fin m → ℤ) (f : α → List (PolyExpr m)) (V : ℤ) :
    ∀ (xs : List α), (∃ x0 ∈ xs, domLastOpt z (f x0) = some V) →
    (∀ x ∈ xs, domLastOpt z (f x) = none ∨ domLastOpt z (f x) = some V) → domLastOpt z (xs.flatMap f) = some V
  | [], ⟨_, h, _⟩, _ => by simp at h
  | x :: xs, ⟨x0, hx0, hV0⟩, hcases => by
    rw [List.flatMap_cons, domLastOpt_append]
    by_cases htail : ∃ y ∈ xs, domLastOpt z (f y) ≠ none
    · obtain ⟨y, hy, hyne⟩ := htail
      rcases hcases y (List.mem_cons_of_mem x hy) with h | h
      · exact absurd h hyne
      · rw [domLastOpt_flatMap_eq_some z f V xs ⟨y, hy, h⟩ (fun u hu => hcases u (List.mem_cons_of_mem x hu))]
    · have hnone := domLastOpt_flatMap_none z f xs fun u hu => Classical.not_not.mp fun hne => htail ⟨u, hu, hne⟩
      rw [hnone]; rcases List.mem_cons.mp hx0 with rfl | hx0'
      · exact hV0
      · exfalso; exact htail ⟨x0, hx0', by simp [hV0]⟩
private def recoverXY (szs : List Nat) (z : Fin (2 * szs.sum) → ℤ) (c : Fin (2 * szs.sum)) : ℤ :=
  PolyExpr.eval (PolyExpr.ofLin (gtSub szs c)) z / 2
private theorem recoverXY_uvOfXY (szs : List Nat) (x y : Fin szs.sum → ℤ) :
    recoverXY szs (uvOfXY szs x y) = xyOfVec szs x y := by funext c; simp [recoverXY, gtSub_eval]
private theorem gtOddReduce (szs : List Nat) (hNe : szs ≠ []) (f : (Fin (2 * szs.sum) → ℤ) → Bool)
    (hSw : ∀ (i : Fin szs.length) x y, IsGTUV szs (uvOfXY szs x y) →
    f (xyOfVec szs (swapBlockXY szs i x y) (swapBlockXY szs i y x)) = !(f (xyOfVec szs x y)))
    {p : PolyExpr (2 * szs.sum)} (hp : IsPTF szs.length IsBitVec f p) : ∃ q : PolyExpr (2 * szs.sum),
    PolyExpr.HasDegBound q szs.length ∧ (∀ t ∈ q, ∀ S ∈ gtGroups szs, t.2.countP (fun v => decide (v ∈ S)) % 2 = 1) ∧
    q.weight ≤ 2 ^ szs.length * p.weight ∧ (∀ z, IsGTUV szs z → (0 < PolyExpr.eval q z ↔ f (recoverXY szs z) = true) ∧
    (PolyExpr.eval q z < 0 ↔ f (recoverXY szs z) = false)) := by
  have hgsNe : gtGroups szs ≠ [] := fun h => by
    have hl := congrArg List.length h; rw [gtGroups_length] at hl; exact hNe (List.eq_nil_of_length_eq_zero hl)
  obtain ⟨S0, gsRest, hgs⟩ := List.exists_cons_of_ne_nil hgsNe; let p' := substPoly szs.length (gtSub szs) p
  have hpDeg : PolyExpr.HasDegBound p' szs.length := substPoly_hasDegBound szs.length _ hp.1
  have hpW : p'.weight ≤ 2 ^ szs.length * p.weight :=
    substPoly_weight_le szs.length 2 (le_refl 2) (gtSub szs) (gtSub_weight_le szs) hp.1
  have hfl : ∀ T ∈ S0 :: gsRest, ∀ z, IsGTUV szs z → f (recoverXY szs (flipSign T z)) = !(f (recoverXY szs z)) := by
    intro T hT z ⟨x, y, hx, hy, hdiff, hz⟩
    have hTin : T ∈ gtGroups szs := hgs ▸ hT; rw [gtGroups, List.mem_map] at hTin
    obtain ⟨i, hi, rfl⟩ := hTin; rw [List.mem_range] at hi
    rw [hz, flipSign_gtGroup_uvOfXY szs ⟨i, hi⟩ x y, recoverXY_uvOfXY, recoverXY_uvOfXY]
    exact hSw ⟨i, hi⟩ x y ⟨x, y, hx, hy, hdiff, rfl⟩
  have hps : ∀ z, IsGTUV szs z → (0 ≤ PolyExpr.eval p' z ↔ f (recoverXY szs z) = true) := by
    intro z ⟨x, y, hx, hy, _, hz⟩
    rw [hz, recoverXY_uvOfXY, substPoly_eval szs.length (gtSub szs) hp.1
      (xyOfVec szs x y) (uvOfXY szs x y) (gtSub_eval szs x y)]
    rw [mul_nonneg_iff_of_pos_left (by positivity : (0 : ℤ) < (2 : ℤ) ^ szs.length)]
    exact hp.2 (xyOfVec szs x y) (xyOfVec_isBitVec szs hx hy)
  have hsp := filterGroupsOdd_strict_spec S0 gsRest (IsGTUV szs)
    (fun z => f (recoverXY szs z)) p' (fun T hT => isGTUV_flipSign szs T (hgs ▸ hT)) hfl hpDeg hps
  rw [← hgs] at hsp; exact ⟨filterGroupsOdd (gtGroups szs) p', hsp.1, hsp.2.2.1, le_trans hsp.2.1 hpW, hsp.2.2.2⟩
private theorem seq_doubling_bound (w : Nat → ℤ) (N : Nat) (hw0 : 1 ≤ w 0)
    (hstep : ∀ j, 1 ≤ j → j < N → (∑ m ∈ Finset.range j, w m) + 1 ≤ w j) :
    ∀ j, 1 ≤ j → j < N → (2 : ℤ) ^ (j - 1) * w 0 ≤ ∑ m ∈ Finset.range j, w m
  | 0, hj, _ => by omega
  | 1, _, _ => by simp
  | j + 2, _, hlt => by
    have ih := seq_doubling_bound w N hw0 hstep (j + 1) (by omega) (by omega)
    have hs := hstep (j + 1) (by omega) (by omega)
    rw [Finset.sum_range_succ, show j + 2 - 1 = (j + 1 - 1) + 1 by omega, pow_succ', mul_assoc]; linarith

/-! ## Section 3b: Podolskii '13 `GT` Weight Lower Bound (`2^{Ω(2^{n/4})}`) -/
private theorem domLastOpt_ne_zero {m : Nat} (z : Fin m → ℤ) :
    ∀ (es : List (PolyExpr m)) (v : ℤ), domLastOpt z es = some v → v ≠ 0
  | [], _, h => by simp [domLastOpt] at h
  | e :: es, v, h => by
    unfold domLastOpt at h; cases ht : domLastOpt z es with
    | some r => simp [ht] at h; subst h; exact domLastOpt_ne_zero z es r ht
    | none =>
      simp only [ht] at h; by_cases he0 : PolyExpr.eval e z = 0
      · simp [he0] at h
      · simp only [he0, ↓reduceIte, Option.some.injEq] at h; exact h ▸ he0
private theorem xyOfVec_swap_diff (szs : List Nat) (i k : Fin szs.length) (a : Nat)
    (ha : a < szs[k.val]) (x y : Fin szs.sum → ℤ) : let xy := xyOfVec szs x y
    let xy' := xyOfVec szs (swapBlockXY szs i x y) (swapBlockXY szs i y x)
    xy' (gtCoordX szs k a ha) - xy' (gtCoordY szs k a ha) =
      (if k = i then -1 else 1) * (xy (gtCoordX szs k a ha) - xy (gtCoordY szs k a ha)) := by
  have hlt := blockOffset_add_lt szs k.val k.isLt a ha
  have hge : ¬ (szs.sum + (blockOffset szs k.val + a) < szs.sum) := by omega
  simp only [xyOfVec, gtCoordX, gtCoordY, hlt, hge, ↓reduceDIte,
    show szs.sum + (blockOffset szs k.val + a) - szs.sum = blockOffset szs k.val + a by omega, swapBlockXY]
  by_cases hki : k = i
  · subst hki; have hc : blockOffset szs k.val ≤ blockOffset szs k.val + a ∧
      blockOffset szs k.val + a < blockOffset szs k.val + szs[k.val] := ⟨by omega, by omega⟩
    simp only [hc, and_self, ↓reduceIte]; ring
  · have hnot : ¬ (blockOffset szs i.val ≤ blockOffset szs k.val + a ∧
        blockOffset szs k.val + a < blockOffset szs i.val + szs[i.val]) := by
      rcases Nat.lt_or_gt_of_ne (fun heq => hki (Fin.ext heq)) with hklt | hilt
      · have h1 := blockOffset_succ_eq szs k.val k.isLt
        have h2 := blockOffset_mono szs (show k.val + 1 ≤ i.val by omega); omega
      · have h1 := blockOffset_succ_eq szs i.val i.isLt
        have h2 := blockOffset_mono szs (show i.val + 1 ≤ k.val by omega); omega
    simp [hki, hnot]
private theorem gtListProd_swap_block (szs : List Nat) (i : Fin szs.length) (x y : Fin szs.sum → ℤ) :
    ∀ (idx : Nat) (rest t : List Nat) (_hBd : idx + rest.length ≤ szs.length) (hLen : t.length = rest.length),
    (∀ m (hm : m < rest.length), t[m]'(hLen ▸ hm) < szs[idx + m]'(by omega)) →
    gtListProd szs (xyOfVec szs (swapBlockXY szs i x y) (swapBlockXY szs i y x)) idx rest t =
    (if idx ≤ i.val ∧ i.val < idx + rest.length then -1 else 1) * gtListProd szs (xyOfVec szs x y) idx rest t
  | _, [], _, _, _, _ => by simp [gtListProd]
  | idx, _ :: rest, [], _, hLen, _ => by simp at hLen
  | idx, k :: rest, a :: t, hBd, hLen, hLt => by
    have hidx : idx < szs.length := by simp at hBd; omega
    have ha : a < szs[idx]'hidx := hLt 0 (by simp)
    have ih := gtListProd_swap_block szs i x y (idx + 1) rest t (by simp at hBd; omega)
      (by simpa using hLen) fun m hm => by
        simpa [show idx + 1 + m = idx + (m + 1) by omega] using hLt (m + 1) (by simp; omega)
    unfold gtListProd; simp only [dite_eq_left_of_eq_true (eq_true hidx), dite_eq_left_of_eq_true (eq_true ha)]
    rw [xyOfVec_swap_diff szs i ⟨idx, hidx⟩ a ha x y, ih]
    by_cases heq : idx = i.val
    · have hki : (⟨idx, hidx⟩ : Fin szs.length) = i := Fin.ext heq
      simp only [hki, ↓reduceIte,
        show (idx ≤ i.val ∧ i.val < idx + (k :: rest).length) = True from eq_true (by simp; omega),
        show (idx + 1 ≤ i.val ∧ i.val < idx + 1 + rest.length) = False from eq_false (by omega)]; ring
    · have hki : (⟨idx, hidx⟩ : Fin szs.length) ≠ i := fun h => heq (congrArg Fin.val h)
      have h1 : (idx + 1 ≤ i.val ∧ i.val < idx + 1 + rest.length) ↔
          (idx ≤ i.val ∧ i.val < idx + (k :: rest).length) := by simp; omega
      simp only [hki, ↓reduceIte, h1]; split_ifs <;> ring
private theorem gtListProd_ne_zero (szs : List Nat) (xy : Fin (2 * szs.sum) → ℤ) :
    ∀ (idx : Nat) (rest t : List Nat) (_hBd : idx + rest.length ≤ szs.length) (hLen : t.length = rest.length),
    (∀ m (hm : m < rest.length), ∃ (ha : t[m]'(hLen ▸ hm) < szs[idx + m]'(by omega)),
    xy (gtCoordX szs ⟨idx + m, by omega⟩ (t[m]'(hLen ▸ hm)) ha) -
    xy (gtCoordY szs ⟨idx + m, by omega⟩ (t[m]'(hLen ▸ hm)) ha) ≠ 0) → gtListProd szs xy idx rest t ≠ 0
  | _, [], _, _, _, _ => by simp [gtListProd]
  | idx, _ :: rest, [], _, hLen, _ => by simp at hLen
  | idx, k :: rest, a :: t, hBd, hLen, hq => by
    have hidx : idx < szs.length := by simp at hBd; omega
    obtain ⟨ha, hne⟩ := hq 0 (by simp); simp only [List.getElem_cons_zero, Nat.add_zero] at ha hne
    unfold gtListProd; rw [dite_eq_left_of_eq_true (eq_true hidx), dite_eq_left_of_eq_true (eq_true ha)]
    refine mul_ne_zero hne (gtListProd_ne_zero szs xy (idx + 1) rest t (by simp at hBd; omega)
      (by simpa using hLen) fun m hm => by
        obtain ⟨ha', hne'⟩ := hq (m + 1) (by simp; omega)
        exact ⟨by simpa [show idx + 1 + m = idx + (m + 1) by omega] using ha',
          by simpa [show idx + 1 + m = idx + (m + 1) by omega] using hne'⟩)
private theorem isGTUV_diff_of_uvOfXY (szs : List Nat) (x y : Fin szs.sum → ℤ)
    (hgt : IsGTUV szs (uvOfXY szs x y)) :
    ∀ i : Fin szs.length, ∃ j, ∃ hj : j < szs[i.val],
      x ⟨blockOffset szs i.val + j, blockOffset_add_lt szs i.val i.isLt j hj⟩ ≠
      y ⟨blockOffset szs i.val + j, blockOffset_add_lt szs i.val i.isLt j hj⟩ := by
  obtain ⟨x0, y0, _, _, hdiff, huv⟩ := hgt
  have hpair : ∀ c : Fin szs.sum, x0 c = x c ∧ y0 c = y c := fun c => by
    have hc : c.val < szs.sum := c.isLt
    have h1 := congrFun huv ⟨c.val, by omega⟩; have h2 := congrFun huv ⟨szs.sum + c.val, by omega⟩
    simp only [uvOfXY, hc, ↓reduceDIte, show ¬ (szs.sum + c.val < szs.sum) by omega,
      show szs.sum + c.val - szs.sum = c.val by omega] at h1 h2; constructor <;> linarith
  have hx : x0 = x := funext fun c => (hpair c).1; have hy : y0 = y := funext fun c => (hpair c).2
  subst hx hy; exact hdiff
private theorem gtTuple_witness_ne_zero (szs : List Nat) (x y : Fin szs.sum → ℤ)
    (hdiff : ∀ i : Fin szs.length, ∃ j, ∃ hj : j < szs[i.val],
      x ⟨blockOffset szs i.val + j, blockOffset_add_lt szs i.val i.isLt j hj⟩ ≠
      y ⟨blockOffset szs i.val + j, blockOffset_add_lt szs i.val i.isLt j hj⟩)
    (wt : List Nat) (hwL : wt.length = szs.length)
    (hwAt : ∀ m (hm : m < szs.length), wt[m]'(hwL ▸ hm) = Classical.choose (hdiff ⟨m, hm⟩)) :
    PolyExpr.eval (gtTuplePolyFrom szs 0 szs wt) (xyOfVec szs x y) ≠ 0 := by
  rw [gtTuplePolyFrom_eval]; refine gtListProd_ne_zero szs (xyOfVec szs x y) 0 szs wt (by simp) hwL fun m hm => ?_
  have hm' : m < szs.length := by simpa using hm
  let w := Classical.choose (hdiff ⟨m, hm'⟩); have hsp := Classical.choose_spec (hdiff ⟨m, hm'⟩)
  have hwm : wt[m]'(hwL ▸ hm') = w := hwAt m hm'
  have hwLt := blockOffset_add_lt szs m hm' w hsp.1
  refine ⟨by simpa [hwm] using hsp.1, ?_⟩; dsimp only [xyOfVec, gtCoordX, gtCoordY]
  simp only [Nat.zero_add, hwm, hwLt, show ¬ (szs.sum + (blockOffset szs m + w) < szs.sum) by omega, ↓reduceDIte,
    show szs.sum + (blockOffset szs m + w) - szs.sum = blockOffset szs m + w by omega]; exact sub_ne_zero.mpr hsp.2
/-- If `domLastOpt` negates and is nonzero, its sign test flips. -/
theorem domLastOpt_swap_flip {m : Nat} (xy xy' : Fin m → ℤ) (es : List (PolyExpr m))
    (hmap : domLastOpt xy' es = (domLastOpt xy es).map (-·)) (hne : domLastOpt xy es ≠ none) :
    (match domLastOpt xy' es with | none => true | some v => decide (0 < v)) =
      !(match domLastOpt xy es with | none => true | some v => decide (0 < v)) := by
  cases hd : domLastOpt xy es with
  | none => exact absurd hd hne
  | some v =>
    have hvne : v ≠ 0 := domLastOpt_ne_zero _ _ v hd; rw [hmap, hd]; simp only [Option.map_some]
    by_cases hv : 0 < v <;> simp [hv] <;> omega
private theorem podolskiiGTFn_swap (ks : List Nat) (kd : Nat) (_hkd : 2 ≤ kd)
    (i : Fin (ks ++ [kd]).length) (x y : Fin (ks ++ [kd]).sum → ℤ)
    (hgt : IsGTUV (ks ++ [kd]) (uvOfXY (ks ++ [kd]) x y)) :
    podolskiiGTFn ks kd (xyOfVec (ks ++ [kd]) (swapBlockXY (ks ++ [kd]) i x y)
    (swapBlockXY (ks ++ [kd]) i y x)) = !(podolskiiGTFn ks kd (xyOfVec (ks ++ [kd]) x y)) := by
  let szs := ks ++ [kd]; let xy := xyOfVec szs x y
  let xy' := xyOfVec szs (swapBlockXY szs i x y) (swapBlockXY szs i y x)
  have hneg : ∀ e ∈ (gtAllTuples ks kd).map (gtTuplePolyFrom szs 0 szs),
      PolyExpr.eval e xy' = - PolyExpr.eval e xy := fun e he => by
    obtain ⟨tup, ht, rfl⟩ := List.mem_map.mp he
    have hsp := buildAltTuples_mem_spec ordGT (fun _ => [[]]) 0
      (fun b k a ha => (mem_ordGT_iff b k a).mp ha) (fun _ _ h => by simp at h; simp [h]) szs true tup ht
    dsimp only [xy', xy]; rw [gtTuplePolyFrom_eval, gtTuplePolyFrom_eval,
      gtListProd_swap_block szs i x y 0 szs tup (by simp) (by simpa using hsp.1) fun m hm => by
        simpa [List.getD_eq_getElem?_getD, hsp.1, hm] using hsp.2 m hm]; simp
  have hdiff := isGTUV_diff_of_uvOfXY szs x y hgt
  let wit : List Nat := (List.finRange szs.length).map fun m => Classical.choose (hdiff m)
  have hwMem : wit ∈ gtAllTuples ks kd := buildAltTuples_mem_all ordGT _ ordGT_nodup
    (fun b k a ha => (mem_ordGT_iff b k a).mpr ha) szs true wit (by simp [wit])
    (fun m hm => by simpa [wit, List.getD_eq_getElem?_getD, hm] using (Classical.choose_spec (hdiff ⟨m, hm⟩)).1)
    (fun _ => List.mem_cons_self)
  have hne : domLastOpt xy ((gtAllTuples ks kd).map (gtTuplePolyFrom szs 0 szs)) ≠ none := fun h0 =>
    gtTuple_witness_ne_zero szs x y hdiff wit (by simp [wit]) (fun m hm => by simp [wit])
      ((domLastOpt_eq_none_iff xy _).mp h0 _ (List.mem_map.mpr ⟨wit, hwMem, rfl⟩))
  exact domLastOpt_swap_flip xy xy' _ (domLastOpt_map_neg xy xy' _ hneg) hne
private theorem gtListProd_append (szs : List Nat) (xy : Fin (2 * szs.sum) → ℤ) :
    ∀ (idx : Nat) (a b ta tb : List Nat) (_hBd : idx + a.length ≤ szs.length) (hLen : ta.length = a.length),
    (∀ m (hm : m < a.length), ta[m]'(hLen ▸ hm) < szs[idx + m]'(by omega)) →
    gtListProd szs xy idx (a ++ b) (ta ++ tb) = gtListProd szs xy idx a ta * gtListProd szs xy (idx + a.length) b tb
  | _, [], b, [], tb, _, _, _ => by simp [gtListProd]
  | _, [], _, _ :: _, _, _, hL, _ => by simp at hL
  | _, _ :: _, _, [], _, _, hL, _ => by simp at hL
  | idx, k :: a, b, x :: ta, tb, hBd, hLen, hLt => by
    have hidx : idx < szs.length := by simp at hBd; omega
    have hx : x < szs[idx]'hidx := hLt 0 (by simp)
    have ih := gtListProd_append szs xy (idx + 1) a b ta tb (by simp at hBd; omega)
      (by simpa using hLen) fun m hm => by
        simpa [show idx + 1 + m = idx + (m + 1) by omega] using hLt (m + 1) (by simp; omega)
    conv_lhs => simp only [List.cons_append]; unfold gtListProd
    conv_rhs => arg 1; unfold gtListProd
    simp only [List.length_cons, dite_eq_left_of_eq_true (eq_true hidx), dite_eq_left_of_eq_true (eq_true hx)]
    rw [ih, show idx + (a.length + 1) = idx + 1 + a.length by omega]; exact Eq.symm (Int.mul_assoc _ _ _)
private theorem gtListProd_eq_ite_one (szs : List Nat) (xy : Fin (2 * szs.sum) → ℤ) :
    ∀ (idx : Nat) (subSzs subTup ref : List Nat)
    (_hBd : idx + subSzs.length ≤ szs.length) (hL : subTup.length = subSzs.length) (hR : ref.length = subSzs.length),
    (∀ m (hm : m < subSzs.length), subTup[m]'(hL ▸ hm) < szs[idx + m]'(by omega)) →
    (∀ m (hm : m < subSzs.length) (ha : subTup[m]'(hL ▸ hm) < szs[idx + m]'(by omega)),
    xy (gtCoordX szs ⟨idx + m, by omega⟩ (subTup[m]'(hL ▸ hm)) ha) -
    xy (gtCoordY szs ⟨idx + m, by omega⟩ (subTup[m]'(hL ▸ hm)) ha) =
    if subTup[m]'(hL ▸ hm) = ref[m]'(hR ▸ hm) then 1 else 0) →
    gtListProd szs xy idx subSzs subTup = if subTup = ref then 1 else 0
  | _, [], [], [], _, _, _, _, _ => by simp [gtListProd]
  | _, [], _ :: _, _, _, hL, _, _, _ => by simp at hL
  | _, [], _, _ :: _, _, _, hR, _, _ => by simp at hR
  | _, _ :: _, [], _, _, hL, _, _, _ => by simp at hL
  | _, _ :: _, _ :: _, [], _, _, hR, _, _ => by simp at hR
  | idx, k :: subSzs, x :: subTup, r :: ref, hBd, hL, hR, hLt, hDiff => by
    have hidx : idx < szs.length := by simp at hBd; omega
    have hx : x < szs[idx]'hidx := hLt 0 (by simp); have h0 := hDiff 0 (by simp) hx
    have ih := gtListProd_eq_ite_one szs xy (idx + 1) subSzs subTup ref
      (by simp at hBd; omega) (by simpa using hL) (by simpa using hR)
      (fun m hm => by
        simpa [show idx + 1 + m = idx + (m + 1) by omega] using hLt (m + 1) (by simp; omega))
      (fun m hm ha => by
        let xs := x :: subTup
        have hmxs : m + 1 < xs.length := by simp only [xs, hL, List.length_cons]; simp at hm ⊢; omega
        have ha' : xs[m + 1]'hmxs < szs[idx + (m + 1)]'(by simp at hBd; omega) := by
          simpa [xs, show idx + (m + 1) = idx + 1 + m by omega] using ha
        simpa [xs, show idx + 1 + m = idx + (m + 1) by omega] using hDiff (m + 1) (by simp; omega) ha')
    unfold gtListProd; rw [dite_eq_left_of_eq_true (eq_true hidx), dite_eq_left_of_eq_true (eq_true hx), ih]
    simp only [Nat.add_zero, List.getElem_cons_zero] at h0; rw [h0]
    by_cases hxr : x = r <;> by_cases hts : subTup = ref <;> simp [hxr, hts]
/-- `sliceMatch` holds exactly when the tuple has the given prefix and suffix. -/
theorem sliceMatch_eq_true_iff : ∀ (p s t : List Nat), t.length = p.length + 1 + s.length →
    (sliceMatch p s t = true ↔ t.take p.length = p ∧ t.drop (p.length + 1) = s)
  | [], _, [], h => by simp at h; omega
  | [], s, _ :: rest, _ => by simp [sliceMatch]
  | _ :: _, _, [], h => by simp at h; omega
  | p :: ps, s, a :: rest, h => by
    simp only [sliceMatch, Bool.and_eq_true, decide_eq_true_eq, List.length_cons,
      List.take_succ_cons, List.drop_succ_cons, List.cons.injEq]
    have ih := sliceMatch_eq_true_iff ps s rest (by simp at h; omega); constructor <;> rintro ⟨h1, h2⟩
    · have ⟨ht, hd⟩ := ih.mp h2; exact ⟨⟨h1, ht⟩, hd⟩
    · exact ⟨h1.1, ih.mpr ⟨h1.2, h2⟩⟩
/-- If entry `idx` is nonzero and all later entries vanish, `lastNonzeroVal` returns entry `idx`. -/
theorem lastNonzeroVal_getElem_eq (f : Nat → ℤ) :
    ∀ (xs : List Nat) (idx : Nat) (hi : idx < xs.length), f (xs[idx]'hi) ≠ 0 →
    (∀ m (hm : m < xs.length), idx < m → f (xs[m]'hm) = 0) → lastNonzeroVal (xs.map f) = some (f (xs[idx]'hi))
  | [], _, hi, _, _ => by simp at hi
  | x :: xs, 0, _, hne, hzero => by
    have hn : ∀ (l : List Nat), (∀ u ∈ l, f u = 0) → lastNonzeroVal (l.map f) = none := by
      intro l hl; induction l with
      | nil => rfl
      | cons a as ih => simp [lastNonzeroVal, ih fun u hu => hl u (List.mem_cons_of_mem a hu), hl a List.mem_cons_self]
    have hnone := hn xs fun u hu => by
      obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hu; exact hzero (m + 1) (by simp; omega) (by omega)
    simp [lastNonzeroVal, hnone]; exact hne
  | x :: xs, idx + 1, hi, hne, hzero => by
    have ih := lastNonzeroVal_getElem_eq f xs idx (by simpa using hi) hne fun m hm hgt =>
      hzero (m + 1) (by simp; omega) (by omega)
    simp only [List.map_cons, lastNonzeroVal]; rw [ih]; rfl
/-- A prefix/middle/suffix tuple with in-range parts is entrywise below its block sizes. -/
theorem append3_lt_of_eq {sub prefSzs suffSzs : List Nat} {k a : Nat}
    (hEq : sub = prefSzs ++ [k] ++ suffSzs) (tupPref tupSuff : List Nat)
    (hLenP : tupPref.length = prefSzs.length) (hLenS : tupSuff.length = suffSzs.length)
    (hPrefLt : ∀ i (hi : i < prefSzs.length), tupPref.getD i 0 < prefSzs[i])
    (hSuffLt : ∀ i (hi : i < suffSzs.length), tupSuff.getD i 0 < suffSzs[i]) (ha : a < k) :
    let t := tupPref ++ [a] ++ tupSuff
    ∀ m (hm : m < sub.length), t[m]'(by simp [t, hEq, hLenP, hLenS] at hm ⊢; exact hm) < sub[m] := by
  intro t m hm; let l := prefSzs.length
  by_cases hml : m < l
  · have hmp : m < tupPref.length := hLenP.symm ▸ hml
    rw [list_getElem_append3_left tupPref a tupSuff hmp, getElem_append3_left_eq hEq hml]
    have hpr := hPrefLt m hml; rw [List.getD_eq_getElem?_getD] at hpr; simpa [hmp] using hpr
  · by_cases hmeq : m = l
    · subst hmeq; rw [show t[l]'(by simp [t, hLenP, l]) = a by simp [t, l, ← hLenP],
        getElem_append3_mid_eq hEq]; exact ha
    · have hSlen : sub.length = l + 1 + suffSzs.length := by simp [hEq, l]; omega
      have hmgt : m - l - 1 < suffSzs.length := by omega
      have hms : m - l - 1 < tupSuff.length := hLenS.symm ▸ hmgt
      have h2 : t[m]'(by simp [t, hEq, hLenP, hLenS] at hm ⊢; exact hm) = tupSuff[m - l - 1]'hms := by
        simpa [t, show tupPref.length + 1 + (m - l - 1) = m by rw [hLenP]; omega] using
          list_getElem_append3_right tupPref a tupSuff hms
      rw [h2, getElem_append3_right_idx hEq (by show prefSzs.length < m; omega) hm]
      have hsuf := hSuffLt (m - l - 1) hmgt; rw [List.getD_eq_getElem?_getD] at hsuf; simpa [hms] using hsuf
private theorem gtTuplePolyFrom_slice3_eval (szs sub prefSzs suffSzs : List Nat) (k : Nat)
    (hSubLen : sub.length ≤ szs.length) (hSubAt : ∀ m (hm : m < sub.length), szs[m]'(by omega) = sub[m])
    (hEq : sub = prefSzs ++ [k] ++ suffSzs) (xy : Fin (2 * szs.sum) → ℤ)
    (tupPref tupSuff : List Nat) (hLenP : tupPref.length = prefSzs.length) (hLenS : tupSuff.length = suffSzs.length)
    (gBlock : Nat → ℤ)
    (hxy : ∀ i (hi : i < sub.length) a (ha : a < szs[i]'(by omega)),
      xy (gtCoordX szs ⟨i, by omega⟩ a ha) - xy (gtCoordY szs ⟨i, by omega⟩ a ha) =
        if i < prefSzs.length then (if a = tupPref.getD i 0 then 1 else 0)
        else if i = prefSzs.length then gBlock a else (if a = tupSuff.getD (i - prefSzs.length - 1) 0 then 1 else 0))
    (tup : List Nat) (hL : tup.length = sub.length)
    (hLt : ∀ m (hm : m < sub.length), tup[m]'(hL ▸ hm) < sub[m]) :
    PolyExpr.eval (gtTuplePolyFrom szs 0 sub tup) xy =
      if tup.take prefSzs.length = tupPref ∧ tup.drop (prefSzs.length + 1) = tupSuff then
        gBlock (tup[prefSzs.length]'(by simp [hL, hEq])) else 0 := by
  let l := prefSzs.length; have hSlen : sub.length = prefSzs.length + 1 + suffSzs.length := by simp [hEq]; omega
  let tk := tup.take prefSzs.length; let dr := tup.drop (prefSzs.length + 1)
  have hTakeEq : tup = tk ++ [tup[prefSzs.length]'(by omega)] ++ dr := by
    calc tup = tup.take prefSzs.length ++ tup.drop prefSzs.length := (List.take_append_drop _ tup).symm
      _ = tk ++ [tup[prefSzs.length]'(by omega)] ++ dr := by
        rw [List.drop_eq_getElem_cons (by omega)]; simp [tk, dr]
  have hL1 : tk.length = prefSzs.length := by simp [tk, hL]; omega
  have hL2 : dr.length = suffSzs.length := by simp [dr, hL]; omega
  have hP1 := gtListProd_eq_ite_one szs xy 0 prefSzs tk tupPref (by omega) hL1 hLenP
    (fun m hm => by simp only [tk, Nat.zero_add, List.getElem_take]; rw [hSubAt m (by omega)]; exact hLt m (by omega))
    (fun m hm ha => by
      simpa [tk, hm, Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hLenP ▸ hm),
        Option.getD_some, List.getElem_take] using hxy m (by omega) _ (by simpa [tk] using ha))
  have hS1 := gtListProd_eq_ite_one szs xy (prefSzs.length + 1) suffSzs dr tupSuff (by omega) hL2 hLenS
    (fun m hm => by
      simp only [dr, List.getElem_drop]; rw [hSubAt (prefSzs.length + 1 + m) (by omega)]
      exact hLt (prefSzs.length + 1 + m) (by omega))
    (fun m hm ha => by
      simpa [dr, show ¬ (prefSzs.length + 1 + m < prefSzs.length) by omega,
        show ¬ (prefSzs.length + 1 + m = prefSzs.length) by omega,
        show prefSzs.length + 1 + m - prefSzs.length - 1 = m by omega, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (hLenS ▸ hm), Option.getD_some, List.getElem_drop] using
        hxy (prefSzs.length + 1 + m) (by omega) _ ha)
  have hmid : gtListProd szs xy prefSzs.length [k] [tup[prefSzs.length]'(by omega)] =
      gBlock (tup[prefSzs.length]'(by omega)) := by
    have hat : tup[prefSzs.length]'(by omega) < szs[prefSzs.length]'(by omega) := by
      rw [hSubAt prefSzs.length (by omega)]; exact hLt prefSzs.length (by omega)
    unfold gtListProd; rw [dite_eq_left_of_eq_true (eq_true (by omega)), dite_eq_left_of_eq_true (eq_true hat)]
    have hxyL := hxy prefSzs.length (by omega) _ hat; simp only [gtListProd, mul_one, lt_irrefl, ↓reduceIte] at hxyL ⊢
    exact hxyL
  rw [gtTuplePolyFrom_eval, show gtListProd szs xy 0 sub tup =
      gtListProd szs xy 0 (prefSzs ++ ([k] ++ suffSzs)) (tk ++ ([tup[prefSzs.length]'(by omega)] ++ dr)) by
    rw [← List.append_assoc, ← hEq, ← List.append_assoc, ← hTakeEq]]
  rw [gtListProd_append szs xy 0 prefSzs ([k] ++ suffSzs) tk _ (by omega) hL1
      (fun m hm => by
        simp only [tk, Nat.zero_add, List.getElem_take]; rw [hSubAt m (by omega)]; exact hLt m (by omega)),
    Nat.zero_add,
    gtListProd_append szs xy prefSzs.length [k] suffSzs [tup[prefSzs.length]'(by omega)] dr (by simp; omega) rfl
      (fun m hm => by
        simp at hm; subst hm; simp only [Nat.add_zero, List.getElem_singleton]
        rw [hSubAt prefSzs.length (by omega)]; exact hLt prefSzs.length (by omega)),
    hP1, hmid, List.length_singleton, hS1]
  by_cases h1 : tk = tupPref <;> by_cases h2 : dr = tupSuff <;> (dsimp only [tk, dr] at h1 h2 ⊢; simp [h1, h2])
private theorem gtSlice_eval_dom (szs prefSzs : List Nat) (k : Nat) (suffSzs : List Nat)
    (hEq : szs = prefSzs ++ [k] ++ suffSzs) (hPos : 0 < szs.sum) {q : PolyExpr (2 * szs.sum)}
    (hqDeg : PolyExpr.HasDegBound q szs.length)
    (hqOdd : ∀ t ∈ q, ∀ S ∈ gtGroups szs, t.2.countP (fun v => decide (v ∈ S)) % 2 = 1)
    (hqStrict : ∀ z, IsGTUV szs z → (0 < PolyExpr.eval q z ↔ (match domLastOpt (recoverXY szs z)
    ((buildAltTuples ordGT (fun _ => [[]]) true szs).map (gtTuplePolyFrom szs 0 szs)) with
        | none => true | some v => decide (0 < v)) = true))
    (tupPref tupSuff : List Nat) (hLenP : tupPref.length = prefSzs.length)
    (hLenS : tupSuff.length = suffSzs.length)
    (hPrefLt : ∀ i (hi : i < prefSzs.length), tupPref.getD i 0 < prefSzs[i])
    (hSuffLt : ∀ i (hi : i < suffSzs.length), tupSuff.getD i 0 < suffSzs[i])
    (gBlock : Nat → ℤ) (hgVals : ∀ j < k, gBlock j = -1 ∨ gBlock j = 0 ∨ gBlock j = 1)
    (hgNe : ∃ j0 < k, gBlock j0 ≠ 0) :
    (0 < ∑ j ∈ Finset.range k,
        extractGroupCoeff (gtGroups szs) q (gtVarListFrom szs hPos 0 (tupPref ++ [j] ++ tupSuff)) * gBlock j) ↔
      (match lastNonzeroVal ((ordGT (parityAfter ordGT true prefSzs tupPref) k).map gBlock) with
        | none => true | some v => decide (0 < v)) = true := by
  have hsp := gtLike_slice_spec szs prefSzs k suffSzs hEq hPos hqDeg hqOdd tupPref tupSuff
    hLenP hLenS hPrefLt hSuffLt gBlock hgVals hgNe
  dsimp only at hsp; obtain ⟨his, hxy, heval⟩ := hsp; let l := prefSzs.length
  let fSlice : Nat → Nat → ℤ := fun i j =>
    if i < prefSzs.length then (if j = tupPref.getD i 0 then 1 else 0)
    else if i = prefSzs.length then gBlock j else (if j = tupSuff.getD (i - prefSzs.length - 1) 0 then 1 else 0)
  let u : Fin szs.sum → ℤ := fun c => evalBlockFn szs 0 fSlice c.val
  let z := uvOfSignedU szs u; let xy := xyOfSignedU szs u
  have hrec : recoverXY szs z = xy := recoverXY_uvOfXY szs _ _
  have hSlen : szs.length = l + 1 + suffSzs.length := by simp [hEq, l]; omega
  have hProd := gtTuplePolyFrom_slice3_eval szs szs prefSzs suffSzs k (le_refl _) (fun _ _ => rfl)
    hEq xy tupPref tupSuff hLenP hLenS gBlock hxy
  have hdom : domLastOpt xy ((buildAltTuples ordGT (fun _ => [[]]) true szs).map (gtTuplePolyFrom szs 0 szs)) =
      lastNonzeroVal ((ordGT (parityAfter ordGT true prefSzs tupPref) k).map gBlock) := by
    rw [domLastOpt_filter_map_eq xy _ (sliceMatch tupPref tupSuff) _ fun tup ht hne => by
      have hspT := buildAltTuples_mem_spec ordGT _ 0 (fun b k' a ha => (mem_ordGT_iff b k' a).mp ha)
        (fun _ _ h => by simp at h; simp [h]) szs true tup ht
      have he0 := hProd tup (by simpa using hspT.1) fun m hm => by
        simpa [List.getD_eq_getElem?_getD, hspT.1, hm] using hspT.2 m hm
      have hsm := sliceMatch_eq_true_iff tupPref tupSuff tup (by simp [hspT.1, hSlen, hLenP, hLenS]; omega)
      rw [hLenP] at hsm; by_contra hf
      have hnot : ¬ (tup.take prefSzs.length = tupPref ∧ tup.drop (prefSzs.length + 1) = tupSuff) := by
        rw [← hsm]; exact hf
      simp only [hnot, ↓reduceIte] at he0; exact hne he0]
    have hfilt := buildAltTuples_filter_slice ordGT (fun _ => [[]]) ordGT_nodup
      (fun _ => List.nodup_singleton _) (fun _ _ _ _ => by simp [mem_ordGT_iff]) (fun _ _ _ => Iff.rfl)
      prefSzs k suffSzs true tupPref tupSuff hLenP (fun i hi => (mem_ordGT_iff _ _ _).mpr (hPrefLt i hi))
      (buildAltTuples_mem_all ordGT _ ordGT_nodup (fun b k' a ha => (mem_ordGT_iff b k' a).mpr ha)
        suffSzs true tupSuff hLenS hSuffLt (fun _ => List.mem_cons_self))
    rw [← hEq] at hfilt; rw [hfilt, List.map_map, domLastOpt_eq_lastNonzeroVal]; congr 1
    refine List.map_congr_left fun a ha => ?_
    have ha' : a < k := (mem_ordGT_iff _ _ _).mp ha; let ta := tupPref ++ [a] ++ tupSuff
    have hev := hProd ta (by simp [ta, hEq, hLenP, hLenS])
      (append3_lt_of_eq hEq tupPref tupSuff hLenP hLenS hPrefLt hSuffLt ha')
    rw [show ta.take prefSzs.length = tupPref by simp [ta, hLenP], show ta.drop (prefSzs.length + 1) = tupSuff by
      simp [ta, hLenP, List.drop_append], show ta[prefSzs.length]'(by simp [ta, hLenP]) = a by
        simp [ta, ← hLenP]] at hev
    simpa [ta] using hev
  have hs := hqStrict z his; rw [heval, hrec, hdom] at hs; exact hs
private theorem nodup_list_map_sum_eq_finset_sum (F : Nat → ℤ) :
    ∀ (l : List Nat), l.Nodup → (l.map F).sum = ∑ a ∈ l.toFinset, F a
  | [], _ => by simp
  | a :: l, hnd => by
    rw [List.nodup_cons] at hnd; simp [List.toFinset_cons, Finset.sum_insert (mt List.mem_toFinset.mp hnd.1),
      nodup_list_map_sum_eq_finset_sum F l hnd.2]
private theorem sum_range_eq_list_map_sum (F : Nat → ℤ) {k : Nat} (l : List Nat) (hNd : l.Nodup)
    (hLen : l.length = k) (hLt : ∀ a ∈ l, a < k) : ∑ a ∈ Finset.range k, F a = (l.map F).sum := by
  have heq : l.toFinset = Finset.range k := Finset.eq_of_subset_of_card_le
    (fun a ha => Finset.mem_range.mpr (hLt a (List.mem_toFinset.mp ha)))
    (by rw [Finset.card_range, List.toFinset_card_of_nodup hNd, hLen])
  rw [← heq, nodup_list_map_sum_eq_finset_sum F l hNd]
private theorem list_map_ite_eq_zero_of_not_mem (w : Nat → ℤ) (x : Nat) :
    ∀ (ys : List Nat), x ∉ ys → (ys.map fun a => if a = x then w a else 0).sum = 0
  | [], _ => rfl
  | y :: ys, hnx => by
    have hxy : y ≠ x := fun h => hnx (h ▸ List.mem_cons_self)
    simp [hxy, list_map_ite_eq_zero_of_not_mem w x ys fun h => hnx (List.mem_cons_of_mem y h)]
private theorem list_map_prefix_diff_sum (w : Nat → ℤ) : ∀ (l : List Nat) (j : Nat) (hj : j < l.length), l.Nodup →
    (l.map fun a => w a * (if a = l[j]'hj then 1 else if a ∈ l.take j then -1 else 0)).sum =
    w (l[j]'hj) - ((l.take j).map w).sum
  | [], _, hj, _ => by simp at hj
  | x :: l, 0, _, hnd => by rw [List.nodup_cons] at hnd; simp [list_map_ite_eq_zero_of_not_mem w x l hnd.1]
  | x :: l, j + 1, hj, hnd => by
    rw [List.nodup_cons] at hnd; have hj' : j < l.length := by simp at hj; exact hj
    have hxne : x ≠ l[j]'hj' := fun h => hnd.1 (h ▸ List.getElem_mem hj')
    have ih := list_map_prefix_diff_sum w l j hj' hnd.2
    have htail : (l.map fun a => w a * (if a = l[j]'hj' then 1 else if a = x ∨ a ∈ l.take j then -1 else 0)).sum =
        (l.map fun a => w a * (if a = l[j]'hj' then 1 else if a ∈ l.take j then -1 else 0)).sum := by
      congr 1; refine List.map_congr_left fun a ha => by have hax : a ≠ x := fun h => hnd.1 (h ▸ ha); simp [hax]
    simp only [List.map_cons, List.sum_cons, List.getElem_cons_succ, List.take_succ_cons,
      List.mem_cons, true_or, ↓reduceIte, hxne, mul_neg, mul_one, htail, ih]; ring
private theorem list_map_take_sum (w : Nat → ℤ) : ∀ (l : List Nat) (j : Nat),
    ((l.take j).map w).sum = ∑ m ∈ Finset.range j, if hm : m < l.length then w (l[m]'hm) else 0
  | _, 0 => by simp | [], _ + 1 => by simp
  | x :: l, j + 1 => by
    simp only [List.take_succ_cons, List.map_cons, List.sum_cons, list_map_take_sum w l j,
      Finset.sum_range_succ', List.length_cons, Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero,
      Nat.add_lt_add_iff_right, List.getElem_cons_succ, add_comm]
/-- A linear form that sign-represents last-nonzero dominance along order `l` has strictly increasing
    positive weights along `l`. -/
theorem ord_slice_bounds (k : Nat) (l : List Nat) (hNd : l.Nodup)
    (hLen : l.length = k) (hLt : ∀ a ∈ l, a < k) (w : Nat → ℤ)
    (hDom : ∀ (gBlock : Nat → ℤ), (∀ j < k, gBlock j = -1 ∨ gBlock j = 0 ∨ gBlock j = 1) →
    (∃ j0 < k, gBlock j0 ≠ 0) → ((0 < ∑ j ∈ Finset.range k, w j * gBlock j) ↔
    (match lastNonzeroVal (l.map gBlock) with | none => true | some v => decide (0 < v)) = true)) :
    (∀ a < k, (1 : ℤ) ≤ w a) ∧
    (∀ i j (hi : i < l.length) (hj : j < l.length), i < j → w (l[i]'hi) + 1 ≤ w (l[j]'hj)) ∧
    (∀ (hk : 2 ≤ k), (2 : ℤ) ^ (k - 2) * w (l[0]'(hLen ▸ by omega)) ≤ w (l[k - 1]'(hLen ▸ by omega))) := by
  have heqFin : l.toFinset = Finset.range k := Finset.eq_of_subset_of_card_le
    (fun a ha => Finset.mem_range.mpr (hLt a (List.mem_toFinset.mp ha)))
    (by rw [Finset.card_range, List.toFinset_card_of_nodup hNd, hLen])
  have hpos : ∀ a < k, (1 : ℤ) ≤ w a := fun a ha => by
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (heqFin ▸ Finset.mem_range.mpr ha))
    let g : Nat → ℤ := fun j => if j = l[idx]'hidx then 1 else 0
    have hlast := lastNonzeroVal_getElem_eq g l idx hidx (by simp [g]) fun m hm hgt => by
      have hmne : l[m]'hm ≠ l[idx]'hidx := fun h => by have := hNd.getElem_inj_iff.mp h; omega
      simp [g, hmne]
    have hs := (hDom g (fun j _ => by dsimp only [g]; split_ifs <;> simp) ⟨l[idx], ha, by simp [g]⟩).mpr
      (by simp [hlast, g])
    rw [Finset.sum_eq_single l[idx] (fun b _ hb => by simp [g, hb])
      (fun h => absurd (Finset.mem_range.mpr ha) h)] at hs
    simp only [g, ↓reduceIte, mul_one] at hs; omega
  have hstep : ∀ i j (hi : i < l.length) (hj : j < l.length), i < j →
      w (l[i]'hi) + 1 ≤ w (l[j]'hj) := fun i j hi hj hij => by
    let g : Nat → ℤ := fun a => if a = l[j]'hj then 1 else if a = l[i]'hi then -1 else 0
    have hne : l[j]'hj ≠ l[i]'hi := fun h => by have := hNd.getElem_inj_iff.mp h; omega
    have hlast := lastNonzeroVal_getElem_eq g l j hj (by simp [g]) fun m hm hgt => by
      have hm1 : l[m]'hm ≠ l[j]'hj := fun h => by have := hNd.getElem_inj_iff.mp h; omega
      have hm2 : l[m]'hm ≠ l[i]'hi := fun h => by have := hNd.getElem_inj_iff.mp h; omega
      simp [g, hm1, hm2]
    have hs := (hDom g (fun a _ => by dsimp only [g]; split_ifs <;> simp)
      ⟨l[j]'hj, hLt _ (List.getElem_mem hj), by simp [g]⟩).mpr (by simp [hlast, g])
    have hiK : l[i]'hi ∈ Finset.range k := Finset.mem_range.mpr (hLt _ (List.getElem_mem hi))
    have hjK : l[j]'hj ∈ (Finset.range k).erase (l[i]'hi) :=
      Finset.mem_erase.mpr ⟨hne, Finset.mem_range.mpr (hLt _ (List.getElem_mem hj))⟩
    rw [← Finset.add_sum_erase _ _ hiK, ← Finset.add_sum_erase _ _ hjK] at hs
    have h0 : ∑ b ∈ ((Finset.range k).erase (l[i]'hi)).erase (l[j]'hj), w b * g b = 0 :=
      Finset.sum_eq_zero fun b hb => by
        simp [g, (Finset.mem_erase.mp hb).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1]
    rw [h0, add_zero] at hs; simp only [g, ↓reduceIte, hne.symm] at hs; omega
  refine ⟨hpos, hstep, fun hk2 => ?_⟩
  let seq : Nat → ℤ := fun m => if hm : m < l.length then w (l[m]'hm) else 0
  have hseqStep : ∀ j, 1 ≤ j → j < k → (∑ m ∈ Finset.range j, seq m) + 1 ≤ seq j := fun j _ hjK => by
    have hjl : j < l.length := hLen ▸ hjK
    let g : Nat → ℤ := fun a => if a = l[j]'hjl then 1 else if a ∈ l.take j then -1 else 0
    have hlast := lastNonzeroVal_getElem_eq g l j hjl (by simp [g]) fun m hm hgt => by
      have hm1 : l[m]'hm ≠ l[j]'hjl := fun h => by have := hNd.getElem_inj_iff.mp h; omega
      have hm2 : l[m]'hm ∉ l.take j := fun h => by
        obtain ⟨r, hr, hrEq⟩ := List.mem_iff_getElem.mp h; have hrJ : r < j := by simp at hr; omega
        have hrL : r < l.length := by omega
        have := hNd.getElem_inj_iff.mp ((by simpa [List.getElem_take] using hrEq : l[r]'hrL = l[m]'hm)); omega
      simp [g, hm1, hm2]
    have hs := (hDom g (fun a _ => by dsimp only [g]; split_ifs <;> simp)
      ⟨l[j]'hjl, hLt _ (List.getElem_mem hjl), by simp [g]⟩).mpr (by simp [hlast, g])
    rw [sum_range_eq_list_map_sum _ l hNd hLen hLt, list_map_prefix_diff_sum w l j hjl hNd,
      list_map_take_sum w l j] at hs
    dsimp only [seq] at hs ⊢; simp only [hjl, ↓reduceDIte] at hs ⊢; omega
  have hw0 : 1 ≤ seq 0 := by
    simp only [seq, show 0 < l.length by omega, ↓reduceDIte]; exact hpos _ (hLt _ (List.getElem_mem _))
  have hdoub := seq_doubling_bound seq k hw0 hseqStep (k - 1) (by omega) (by omega)
  by_cases hkeq : k = 2
  · subst hkeq; have h1 := hstep 0 1 (by omega) (by omega) (by omega)
    simp only [Nat.sub_self, pow_zero, one_mul, show (2 : Nat) - 1 = 1 by rfl]; omega
  · have hlast := hseqStep (k - 1) (by omega) (by omega)
    have h2 : (2 : ℤ) ^ (k - 2) * seq 0 ≤ seq (k - 1) := by
      have hsub : k - 1 - 1 = k - 2 := by omega
      rw [hsub] at hdoub; omega
    simpa [seq, show 0 < l.length by omega, show k - 1 < l.length by omega] using h2
private theorem ordGT_chain_spec : ∀ b k, (2 ≤ k ∧ k % 2 = 0) → ∃ x0 xs, ordGT b k = x0 :: xs ∧
    x0 = (if b then 0 else k - 1) ∧ (x0 :: xs).getLast (by simp) = (if b then k - 1 else 0) ∧
    (x0 :: xs).length = id k ∧ (x0 :: xs).length % 2 = 0 ∧ findParity x0 true (ordGT b k) = true ∧
    (∀ i (hi : i + 1 < (x0 :: xs).length), findParity ((x0 :: xs).get ⟨i + 1, hi⟩) true (ordGT b k) =
    !(findParity ((x0 :: xs).get ⟨i, by omega⟩) true (ordGT b k))) ∧
    (∀ x ∈ x0 :: xs, x < k) := fun b k ⟨hk2, hkEv⟩ => by
  obtain ⟨x0, xs, hx, hx0, hLast, hLen⟩ := ordGT_head_eq b k hk2; have hOrdEq : x0 :: xs = ordGT b k := hx.symm
  refine ⟨x0, xs, hx, hx0, hLast, hLen, hLen ▸ hkEv, ?_, ?_, fun x hxMem => (mem_ordGT_iff b k x).mp (hx ▸ hxMem)⟩
  · have h0 := findParity_getElem_nodup (x0 :: xs) true 0 (by simp) (hOrdEq ▸ ordGT_nodup b k)
    rw [← hOrdEq]; simpa using h0
  · intro i hi; have hL := findParity_getElem_nodup (x0 :: xs) true i (by omega) (hOrdEq ▸ ordGT_nodup b k)
    have hR := findParity_getElem_nodup (x0 :: xs) true (i + 1) hi (hOrdEq ▸ ordGT_nodup b k)
    simp only [List.get_eq_getElem, ← hOrdEq, hL, hR]
    by_cases h0 : i % 2 = 0 <;> simp [h0, show (i + 1) % 2 = 0 ↔ ¬ i % 2 = 0 by omega]

/-- **Podolskii '13 `GT` Weight Lower Bound (`podolskii13_gt_weight_lb`):**
for prefix even block sizes `ks` (`∀ k ∈ ks, 2 ≤ k ∧ k % 2 = 0`) and final block size `kd ≥ 2`,
every degree-`(ks.length + 1)` PTF for `podolskiiGTFn ks kd` has L₁ weight
`2 ^ ((kd - 2) * ks.prod) ≤ 2 ^ (ks.length + 1) * p.weight`. -/
theorem podolskii13_gt_weight_lb (ks : List Nat) (hks : ∀ k ∈ ks, 2 ≤ k ∧ k % 2 = 0)
    (kd : Nat) (hkd : 2 ≤ kd) {p : PolyExpr (2 * (ks ++ [kd]).sum)}
    (hp : IsPTF (ks.length + 1) IsBitVec (podolskiiGTFn ks kd) p) :
    (2 : ℤ) ^ ((kd - 2) * ks.prod) ≤ (2 : ℤ) ^ (ks.length + 1) * p.weight := by
  let szs := ks ++ [kd]; have hNe : szs ≠ [] := by simp [szs]
  have hPos : 0 < szs.sum := by dsimp only [szs]; rw [List.sum_append, List.sum_singleton]; omega
  obtain ⟨q, hqDeg, hqOdd, hqW, hqStrict⟩ := gtOddReduce szs hNe (podolskiiGTFn ks kd)
    (fun i x y hgt => podolskiiGTFn_swap ks kd hkd i x y hgt) (by simpa [szs] using hp)
  have hqDeg' : PolyExpr.HasDegBound q szs.length := by simpa [szs] using hqDeg
  have hqStrict' : ∀ z, IsGTUV szs z → (0 < PolyExpr.eval q z ↔
      (match domLastOpt (recoverXY szs z) ((buildAltTuples ordGT (fun _ => [[]]) true szs).map
        (gtTuplePolyFrom szs 0 szs)) with | none => true | some v => decide (0 < v)) = true) :=
    fun z hz => (hqStrict z hz).1
  let w : List Nat → ℤ := fun tup => extractGroupCoeff (gtGroups szs) q (gtVarListFrom szs hPos 0 tup)
  have bnd := fun prefSzs k suffSzs (hEq : szs = prefSzs ++ [k] ++ suffSzs) pref suff hLP hLS hP hS =>
    ord_slice_bounds k (ordGT (parityAfter ordGT true prefSzs pref) k) (ordGT_nodup _ k)
      (ordGT_length _ k) (fun a ha => (mem_ordGT_iff _ _ _).mp ha) (fun j => w (pref ++ [j] ++ suff))
      (fun g hgV hgN => gtSlice_eval_dom szs prefSzs k suffSzs hEq hPos hqDeg' hqOdd hqStrict'
        pref suff hLP hLS hP hS g hgV hgN)
  let cH : Bool → Nat → Nat := fun b k => if b then 0 else k - 1
  let cL : Bool → Nat → Nat := fun b k => if b then k - 1 else 0
  let lS : Bool → Nat := fun b => if b then 0 else kd - 1
  let lE : Bool → Nat := fun b => if b then kd - 1 else 0
  have hBase : ∀ prefSzs pref, prefSzs = ks → pref.length = prefSzs.length →
      (∀ m (hm : m < prefSzs.length), pref.getD m 0 < prefSzs[m]) → let b := parityAfter ordGT true prefSzs pref
      ((2 ^ (kd - 2) : Nat) : ℤ) * w (pref ++ [lS b]) ≤ w (pref ++ [lE b]) := by
    intro prefSzs pref hEqKs hLen hLt b
    have hbnd := (bnd prefSzs kd [] (by simp [szs, hEqKs]) pref [] hLen rfl hLt (fun _ hm => by simp at hm)).2.2 hkd
    obtain ⟨x0, xs, hx, hx0, hLast, hLenO⟩ := ordGT_head_eq b kd hkd; let ol := ordGT b kd
    have hGet0 : ol[0]'(by simp [ol, ordGT_length]; omega) = lS b := by simp [ol, hx, hx0, lS]
    have hGetLast : ol[kd - 1]'(by simp [ol, ordGT_length]; omega) = lE b := by
      have hg := List.getLast_eq_getElem (l := x0 :: xs) (by simp); simp only [List.length_cons] at hLenO hg
      rw [show ol[kd - 1]'(by simp [ol, ordGT_length]; omega) = (x0 :: xs).getLast (by simp) by
        simp [ol, hx, hg, show xs.length = kd - 1 by omega], hLast]
    change (2 : ℤ) ^ (kd - 2) * w (pref ++ [ol[0]'(by simp [ol, ordGT_length]; omega)] ++ []) ≤
      w (pref ++ [ol[kd - 1]'(by simp [ol, ordGT_length]; omega)] ++ []) at hbnd
    rw [hGet0, hGetLast] at hbnd; simpa [lS, lE] using hbnd
  have hMono : ∀ prefSzs pref k suffSzs rest, prefSzs ++ [k] ++ suffSzs = ks ++ [kd] →
      pref.length = prefSzs.length → (∀ m (hm : m < prefSzs.length), pref.getD m 0 < prefSzs[m]) →
      (2 ≤ k ∧ k % 2 = 0) → rest.length = suffSzs.length →
      (∀ m (hm : m < suffSzs.length), rest.getD m 0 < suffSzs[m]) →
      (rest.getLast? = some (lS true) ∨ rest.getLast? = some (lS false)) →
      let b := parityAfter ordGT true prefSzs pref
      ∀ i (hi : i + 1 < (ordGT b k).length), w (pref ++ [(ordGT b k).get ⟨i, by omega⟩] ++ rest) ≤
          w (pref ++ [(ordGT b k).get ⟨i + 1, hi⟩] ++ rest) := by
    intro prefSzs pref k suffSzs rest hEqKs hLP hP _ hLS hS _ b i hi
    have hbnd := (bnd prefSzs k suffSzs (by simpa [szs] using hEqKs.symm) pref rest hLP hLS hP hS).2.1
      i (i + 1) (by dsimp only [b] at hi; rw [ordGT_length] at hi ⊢; omega)
      (by dsimp only [b] at hi; exact hi) (by omega)
    dsimp only [b]; simp only [List.get_eq_getElem]; omega
  have hChain := altChainInduction (fun k => 2 ≤ k ∧ k % 2 = 0) 0 ordGT true ordGT cH cL lS lE id true kd
    (2 ^ (kd - 2)) w ks (fun b _ => by cases b <;> rfl) (fun b => by cases b <;> rfl)
    (fun b k hk => by cases b <;> simp [cH] <;> omega) (fun b => by cases b <;> simp [lS] <;> omega)
    (fun b k hk => by
      obtain ⟨x0, xs, h1, h2, h3, h4, h5, h6, h7, h8⟩ := ordGT_chain_spec b k hk
      exact ⟨x0, xs, h1, h2, h3, h4, h5, h6, h7, fun x hx => ⟨Nat.zero_le _, h8 x hx⟩⟩)
    (fun p pr he hl hlt => hBase p pr he hl fun m hm => (hlt m hm).2)
    (fun p pr k s r he hl hp hk hls hs hlast => hMono p pr k s r he hl (fun m hm => (hp m hm).2) hk hls
      (fun m hm => (hs m hm).2) hlast)
    ks [] [] (by simp) hks rfl (fun _ hm => by simp at hm)
  have hPrefSpec := altStartList_spec (fun k => 2 ≤ k ∧ k % 2 = 0) 0 cH true
    (fun b k hk => by cases b <;> simp [cH] <;> omega) ks hks true
  have hStartGe : (1 : ℤ) ≤ w (altFullStart cH lS true true ks) := by
    have hb1 := (bnd ks kd [] (by simp [szs]) (altStartList cH true true ks) []
      hPrefSpec.1 rfl (fun m hm => (hPrefSpec.2 m hm).2) (fun _ hm => by simp at hm)).1 0 (by omega)
    have hmatch : (match ks with | [] => true | _ :: _ => true) = true := by cases ks <;> rfl
    simpa [altFullStart, lS, hmatch] using hb1
  have hEndLe : w (altFullEnd cH cL lS lE true true ks) ≤ (q.weight : ℤ) := by
    let sVars := gtVarListFrom szs hPos 0 (altFullEnd cH cL lS lE true true ks)
    have hsn := sum_natAbs_extractGroupCoeff_le (gtGroups szs) q [sVars] (List.nodup_singleton sVars)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hsn
    exact le_trans Int.le_natAbs (Int.ofNat_le.mpr hsn)
  have hChain' : (2 : ℤ) ^ ((kd - 2) * ks.prod) * w (altFullStart cH lS true true ks) ≤
      w (altFullEnd cH cL lS lE true true ks) := by
    dsimp only [parityAfter] at hChain; rw [List.map_id] at hChain; push_cast at hChain; rwa [← pow_mul] at hChain
  have hPowPos : (0 : ℤ) ≤ (2 : ℤ) ^ ((kd - 2) * ks.prod) := by positivity
  have hWle : (q.weight : ℤ) ≤ (2 : ℤ) ^ (ks.length + 1) * p.weight := by simpa [szs] using (Int.ofNat_le.mpr hqW)
  calc (2 : ℤ) ^ ((kd - 2) * ks.prod) = (2 : ℤ) ^ ((kd - 2) * ks.prod) * 1 := (mul_one _).symm
    _ ≤ (2 : ℤ) ^ ((kd - 2) * ks.prod) * w (altFullStart cH lS true true ks) :=
        mul_le_mul_of_nonneg_left hStartGe hPowPos
    _ ≤ w (altFullEnd cH cL lS lE true true ks) := hChain'
    _ ≤ (q.weight : ℤ) := hEndLe
    _ ≤ (2 : ℤ) ^ (ks.length + 1) * p.weight := hWle

/-- **Podolskii '13 `2^{Ω(2^{n/4})}` Corollary (`podolskii13_gt_exp_n4_cor`):**
setting `k_i = 2` (`d - 1` blocks) and `kd = 4` on `n = 4d + 4` variables yields `2^{2^d} ≤ 2^d * weight`. -/
theorem podolskii13_gt_exp_n4_cor (d : Nat) (hd : 1 ≤ d) {p : PolyExpr (2 * (List.replicate (d - 1) 2 ++ [4]).sum)}
    (hp : IsPTF d IsBitVec (podolskiiGTFn (List.replicate (d - 1) 2) 4) p) :
    (2 : ℤ) ^ (2 ^ d) ≤ (2 : ℤ) ^ d * p.weight := by
  have hks : ∀ k ∈ List.replicate (d - 1) 2, 2 ≤ k ∧ k % 2 = 0 := fun k hk => by
    rcases (List.mem_replicate.mp hk).2; decide
  have hdEq : (List.replicate (d - 1) 2).length + 1 = d := by simp; omega
  have hp' : IsPTF ((List.replicate (d - 1) 2).length + 1) IsBitVec
      (podolskiiGTFn (List.replicate (d - 1) 2) 4) p := hdEq.symm ▸ hp
  have hlb := podolskii13_gt_weight_lb (List.replicate (d - 1) 2) hks 4 (by decide) hp'
  have hexp : (4 - 2) * (List.replicate (d - 1) 2).prod = 2 ^ d := by
    rw [List.prod_replicate, show (4 - 2 : Nat) = 2 by rfl, ← pow_succ']; congr 1; omega
  rw [hdEq, hexp] at hlb; exact hlb

/-! ## Section 4: Podolskii '09 PTF Weight Lower Bound (`n^{Ω(n^d)}`, `hastadMat`) -/
private def hastadX0 (r : Nat) : Fin (2 ^ r) :=
  ((List.finRange (2 ^ r)).find? fun x => decide ((2 : ℤ) ^ (hastadWeightExp r) ≤
    |hastadMatInv r x ⟨1 % 2 ^ r, Nat.mod_lt _ (pow_pos (by decide : 0 < 2) r)⟩|)).getD
    ⟨0, pow_pos (by decide : 0 < 2) r⟩
private theorem hastadX0_spec {r : Nat} (hr : 2 ≤ r) : (2 : ℤ) ^ (hastadWeightExp r) ≤ |hastadMatInv r (hastadX0 r)
    ⟨1, lt_of_lt_of_le (by decide : 1 < 2 ^ 2) (Nat.pow_le_pow_right (by decide : 0 < 2) hr)⟩| := by
  have hm1 : 1 < 2 ^ r := lt_of_lt_of_le (by decide : 1 < 2 ^ 2) (Nat.pow_le_pow_right (by decide : 0 < 2) hr)
  have hmod : (⟨1 % 2 ^ r, Nat.mod_lt _ (pow_pos (by decide : 0 < 2) r)⟩ : Fin (2 ^ r)) = ⟨1, hm1⟩ := by
    ext; simp [Nat.mod_eq_of_lt hm1]
  obtain ⟨x, hx⟩ := hastadMat_inv_entry_ge hr
  let pred : Fin (2 ^ r) → Bool := fun y => decide ((2 : ℤ) ^ (hastadWeightExp r) ≤
    |hastadMatInv r y ⟨1 % 2 ^ r, Nat.mod_lt _ (pow_pos (by decide : 0 < 2) r)⟩|)
  cases hf : (List.finRange (2 ^ r)).find? pred with
  | none =>
    have hnone := List.find?_eq_none.mp hf x (List.mem_finRange x)
    simp only [pred, hmod, decide_eq_true_eq] at hnone; exact absurd hx hnone
  | some y =>
    have heq : hastadX0 r = y := by
      unfold hastadX0; change ((List.finRange (2 ^ r)).find? pred).getD _ = y; rw [hf]; rfl
    have hsome := of_decide_eq_true (List.find?_some (p := pred) hf); simpa [heq, pred, hmod] using hsome
private def sSign09 (r : Nat) (a : Fin (2 ^ r)) : ℤ := if 0 ≤ hastadMatInv r (hastadX0 r) a then 1 else -1
private def vStar09 (r : Nat) (j : Fin (2 ^ r)) : ℤ := 2 * ∑ a : Fin (2 ^ r), hastadMatInv r j a * sSign09 r a
private theorem vStar09_mul_hastad {r : Nat} (hr : 1 ≤ r) (a : Fin (2 ^ r)) :
    ∑ j : Fin (2 ^ r), vStar09 r j * (sSign09 r a * hastadMat r a j) = 2 := by
  have hM : hastadMat r * hastadMatInv r = 1 := hastadMat_mul_inv hr
  have hrow : ∀ b : Fin (2 ^ r), (∑ j : Fin (2 ^ r), hastadMat r a j * hastadMatInv r j b) = if a = b then 1 else 0 :=
    fun b => by simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hM a) b
  calc ∑ j : Fin (2 ^ r), vStar09 r j * (sSign09 r a * hastadMat r a j)
      = ∑ j : Fin (2 ^ r), ∑ b : Fin (2 ^ r),
          2 * sSign09 r a * (sSign09 r b * (hastadMat r a j * hastadMatInv r j b)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [vStar09, Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ => ?_; ring
    _ = 2 * sSign09 r a * ∑ j : Fin (2 ^ r), ∑ b : Fin (2 ^ r),
          sSign09 r b * (hastadMat r a j * hastadMatInv r j b) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; rw [Finset.mul_sum]
    _ = 2 * sSign09 r a * ∑ b : Fin (2 ^ r), sSign09 r b * ∑ j : Fin (2 ^ r), hastadMat r a j * hastadMatInv r j b := by
        congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_; rw [Finset.mul_sum]
    _ = 2 * sSign09 r a * sSign09 r a := by
        congr 1; simp only [hrow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    _ = 2 := by unfold sSign09; split_ifs <;> norm_num
private theorem vStar09_x0_ge {r : Nat} (hr : 2 ≤ r) : 2 * (2 : ℤ) ^ (hastadWeightExp r) ≤ vStar09 r (hastadX0 r) := by
  have hm1 : 1 < 2 ^ r := lt_of_lt_of_le (by decide : 1 < 2 ^ 2) (Nat.pow_le_pow_right (by decide : 0 < 2) hr)
  have hsum : ∑ a : Fin (2 ^ r), hastadMatInv r (hastadX0 r) a * sSign09 r a =
      ∑ a : Fin (2 ^ r), |hastadMatInv r (hastadX0 r) a| := by
    refine Finset.sum_congr rfl fun a _ => ?_; unfold sSign09; split_ifs with h
    · rw [mul_one, abs_of_nonneg h]
    · rw [mul_neg_one, abs_of_neg (lt_of_not_ge h)]
  have h1 := Finset.single_le_sum (f := fun a : Fin (2 ^ r) => |hastadMatInv r (hastadX0 r) a|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ ⟨1, hm1⟩)
  unfold vStar09; rw [hsum]; linarith [hastadX0_spec hr]
private def coeff09 (r : Nat) (c : Fin (2 ^ r + 1)) : ℤ := Fin.cases 1 (fun j => vStar09 r j) c
private def idx09 (r : Nat) (b : Bool) : Equiv.Perm (Fin (2 ^ r + 1)) :=
  if b then Equiv.refl _ else Equiv.swap 0 ⟨(hastadX0 r).val + 1, by omega⟩
private theorem idx09_symm_eq (r : Nat) (b : Bool) : (idx09 r b).symm = idx09 r b := by cases b <;> simp [idx09]
private def hastadLin09Expr (ks : List Nat) (r : Nat) (b : Bool) : PolyExpr (2 * (ks ++ [2 ^ r + 1]).sum) :=
  (List.finRange (2 ^ r + 1)).flatMap fun c => PolyExpr.smul (coeff09 r (idx09 r b c))
    (gtDiffLin (ks ++ [2 ^ r + 1]) ⟨ks.length, by simp⟩ c.val (by simp [c.isLt]))
private def M09 (r : Nat) : Nat := (1 + ∑ j : Fin (2 ^ r), (vStar09 r j).natAbs) + 1
private theorem eval_flatMap {m : Nat} {α : Type*} (f : α → PolyExpr m) (z : Fin m → ℤ) :
    ∀ (l : List α), PolyExpr.eval (l.flatMap f) z = (l.map fun a => PolyExpr.eval (f a) z).sum
  | [] => rfl
  | a :: l => by simp [List.flatMap_cons, PolyExpr.eval_append, eval_flatMap f z l]
private theorem finRange_map_sum : ∀ (m : Nat) (g : Fin m → ℤ), ((List.finRange m).map g).sum = ∑ c : Fin m, g c
  | 0, _ => by simp
  | m + 1, g => by rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map,
      finRange_map_sum m (g ∘ Fin.succ), Fin.sum_univ_succ]; rfl
private theorem hastadLin09Expr_deg (ks : List Nat) (r : Nat) (b : Bool) :
    PolyExpr.HasDegBound (hastadLin09Expr ks r b) 1 := fun t ht => by
  simp only [hastadLin09Expr, List.mem_flatMap] at ht; obtain ⟨c, _, htc⟩ := ht
  exact PolyExpr.smul_deg _ (PolyExpr.ofLin_deg _) t htc
private theorem hastadLin09Expr_eval (ks : List Nat) (r : Nat) (b : Bool) (z : Fin (2 * (ks ++ [2 ^ r + 1]).sum) → ℤ) :
    PolyExpr.eval (hastadLin09Expr ks r b) z = ∑ c : Fin (2 ^ r + 1), coeff09 r (idx09 r b c) *
    (z (gtCoordX (ks ++ [2 ^ r + 1]) ⟨ks.length, by simp⟩ c.val (by simp [c.isLt])) -
    z (gtCoordY (ks ++ [2 ^ r + 1]) ⟨ks.length, by simp⟩ c.val (by simp [c.isLt]))) := by
  unfold hastadLin09Expr; rw [eval_flatMap]
  have hmap : ((List.finRange (2 ^ r + 1)).map fun c => PolyExpr.eval (PolyExpr.smul (coeff09 r (idx09 r b c))
        (gtDiffLin (ks ++ [2 ^ r + 1]) ⟨ks.length, by simp⟩ c.val (by simp [c.isLt]))) z) =
      (List.finRange (2 ^ r + 1)).map fun c => coeff09 r (idx09 r b c) *
        (z (gtCoordX (ks ++ [2 ^ r + 1]) ⟨ks.length, by simp⟩ c.val (by simp [c.isLt])) -
         z (gtCoordY (ks ++ [2 ^ r + 1]) ⟨ks.length, by simp⟩ c.val (by simp [c.isLt]))) :=
    List.map_congr_left fun c _ => by rw [PolyExpr.smul_eval, gtDiffLin_eval]
  rw [hmap, finRange_map_sum]
private theorem hastadLin09Expr_abs_le (ks : List Nat) (r : Nat) (b : Bool)
    {z : Fin (2 * (ks ++ [2 ^ r + 1]).sum) → ℤ} (hz : IsBitVec z) :
    |PolyExpr.eval (hastadLin09Expr ks r b) z| ≤ (M09 r : ℤ) := by
  rw [hastadLin09Expr_eval]; refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  have hterm : ∀ c : Fin (2 ^ r + 1),
      |coeff09 r (idx09 r b c) * (z (gtCoordX (ks ++ [2 ^ r + 1]) ⟨ks.length, by simp⟩ c.val (by simp [c.isLt])) -
         z (gtCoordY (ks ++ [2 ^ r + 1]) ⟨ks.length, by simp⟩ c.val (by simp [c.isLt])))| ≤
      |coeff09 r (idx09 r b c)| := fun c => by
    rw [abs_mul]
    have hd : |z (gtCoordX (ks ++ [2 ^ r + 1]) ⟨ks.length, by simp⟩ c.val (by simp [c.isLt])) -
        z (gtCoordY (ks ++ [2 ^ r + 1]) ⟨ks.length, by simp⟩ c.val (by simp [c.isLt]))| ≤ 1 := by
      rcases hz (gtCoordX (ks ++ [2 ^ r + 1]) ⟨ks.length, by simp⟩ c.val (by simp [c.isLt])) with h1 | h1 <;>
        rcases hz (gtCoordY (ks ++ [2 ^ r + 1]) ⟨ks.length, by simp⟩ c.val (by simp [c.isLt])) with h2 | h2 <;>
        rw [h1, h2] <;> decide
    nlinarith [abs_nonneg (coeff09 r (idx09 r b c))]
  refine le_trans (Finset.sum_le_sum fun c _ => hterm c) ?_
  rw [Equiv.sum_comp (idx09 r b) (fun c => |coeff09 r c|), Fin.sum_univ_succ]
  dsimp only [coeff09, M09]; simp only [Fin.cases_zero, Fin.cases_succ, abs_one]; push_cast
  have hsum : (∑ j : Fin (2 ^ r), |vStar09 r j|) = ∑ j : Fin (2 ^ r), ((vStar09 r j).natAbs : ℤ) :=
    Finset.sum_congr rfl fun j _ => (Int.natCast_natAbs _).symm
  omega
private def podolskii09PairExprs (ks : List Nat) (r : Nat) (tup : List Nat) :
    List (PolyExpr (2 * (ks ++ [2 ^ r + 1]).sum)) :=
  let szs := ks ++ [2 ^ r + 1]
  ((List.range (2 ^ r + 1)).map fun j => gtTuplePolyFrom szs 0 szs (tup ++ [j])) ++
    [PolyExpr.mul (gtTuplePolyFrom szs 0 ks tup) (hastadLin09Expr ks r (parityAfter ordGT true ks tup))]

/-- Full expression list for Podolskii '09 across all prefix alternating tuples. -/
def podolskii09Exprs (ks : List Nat) (r : Nat) : List (PolyExpr (2 * (ks ++ [2 ^ r + 1]).sum)) :=
  (buildAltTuples ordGT (fun _ => [[]]) true ks).flatMap (podolskii09PairExprs ks r)
private def podolskii09Poly (ks : List Nat) (r : Nat) : PolyExpr (2 * (ks ++ [2 ^ r + 1]).sum) :=
  weightedDomFrom (M09 r + 1) 0 (podolskii09Exprs ks r)

/-- **Explicit Podolskii '09 Boolean Function (`podolskii09Fn ks r`):**
sign of last nonzero entry in `podolskii09Exprs ks r`. -/
def podolskii09Fn (ks : List Nat) (r : Nat) (z : Fin (2 * (ks ++ [2 ^ r + 1]).sum) → ℤ) : Bool :=
  match domLastOpt z (podolskii09Exprs ks r) with | none => true | some v => decide (0 < v)

/-- **`deg_±(podolskii09Fn) ≤ ks.length + 1`:** explicit PTF witness `podolskii09Poly ks r`. -/
theorem podolskii09_hastad_deg_le (ks : List Nat) (r : Nat) :
    IsPTF (ks.length + 1) IsBitVec (podolskii09Fn ks r) (podolskii09Poly ks r) := by
  let szs := ks ++ [2 ^ r + 1]
  have hdegExpr : ∀ e ∈ podolskii09Exprs ks r, PolyExpr.HasDegBound e (ks.length + 1) := fun e he => by
    simp only [podolskii09Exprs, List.mem_flatMap] at he; obtain ⟨tup, _, hte⟩ := he
    simp only [podolskii09PairExprs, List.mem_append, List.mem_map, List.mem_singleton] at hte
    rcases hte with ⟨j, _, rfl⟩ | rfl
    · simpa [szs] using gtTuplePolyFrom_deg szs 0 szs (tup ++ [j])
    · exact PolyExpr.mul_deg (gtTuplePolyFrom_deg szs 0 ks tup) (hastadLin09Expr_deg ks r _)
  refine ⟨weightedDomFrom_deg (M09 r + 1) 0 _ hdegExpr, fun z hz => ?_⟩
  have hbd : ∀ e ∈ podolskii09Exprs ks r, |PolyExpr.eval e z| ≤ (M09 r : ℤ) := fun e he => by
    simp only [podolskii09Exprs, List.mem_flatMap] at he; obtain ⟨tup, _, hte⟩ := he
    simp only [podolskii09PairExprs, List.mem_append, List.mem_map, List.mem_singleton] at hte
    rcases hte with ⟨j, _, rfl⟩ | rfl
    · exact le_trans (gtTuplePolyFrom_abs_le_one szs z hz (tup ++ [j]))
        (Int.ofNat_le.mpr (by dsimp only [M09]; omega))
    · rw [PolyExpr.mul_eval, abs_mul]; have h1 := gtTuplePolyFrom_abs_le_one_gen szs z hz 0 ks tup
      have h2 := hastadLin09Expr_abs_le ks r (parityAfter ordGT true ks tup) hz
      nlinarith [abs_nonneg (PolyExpr.eval (hastadLin09Expr ks r (parityAfter ordGT true ks tup)) z)]
  have hspec := weightedDomFrom_spec (M09 r + 1) (M09 r) (by dsimp only [M09]; omega) (le_refl _)
    z 0 (podolskii09Exprs ks r) hbd
  change 0 ≤ PolyExpr.eval (weightedDomFrom (M09 r + 1) 0 (podolskii09Exprs ks r)) z ↔
    (match domLastOpt z (podolskii09Exprs ks r) with | none => true | some v => decide (0 < v)) = true
  cases hlast : domLastOpt z (podolskii09Exprs ks r) with
  | none => simp [hspec.1 hlast]
  | some v =>
    obtain ⟨_, hvpos, hvneg⟩ := hspec.2 v hlast
    by_cases hv : 0 < v
    · simp [hv, show 0 ≤ PolyExpr.eval (weightedDomFrom (M09 r + 1) 0 (podolskii09Exprs ks r)) z by linarith [hvpos hv]]
    · simp [hv, show ¬ (0 ≤ PolyExpr.eval (weightedDomFrom (M09 r + 1) 0 (podolskii09Exprs ks r)) z) by
        linarith [hvneg (by omega)]]
private theorem hastadLin09Expr_swap (ks : List Nat) (r : Nat) (b : Bool)
    (i : Fin (ks ++ [2 ^ r + 1]).length) (x y : Fin (ks ++ [2 ^ r + 1]).sum → ℤ) : let szs := ks ++ [2 ^ r + 1]
    PolyExpr.eval (hastadLin09Expr ks r b) (xyOfVec szs (swapBlockXY szs i x y) (swapBlockXY szs i y x)) =
      (if i.val = ks.length then -1 else 1) * PolyExpr.eval (hastadLin09Expr ks r b) (xyOfVec szs x y) := by
  dsimp only; rw [hastadLin09Expr_eval, hastadLin09Expr_eval, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [xyOfVec_swap_diff (ks ++ [2 ^ r + 1]) i ⟨ks.length, by simp⟩ c.val (by simp [c.isLt]) x y]
  have heq : ((⟨ks.length, by simp⟩ : Fin (ks ++ [2 ^ r + 1]).length) = i) ↔ i.val = ks.length :=
    ⟨fun h => (congrArg Fin.val h).symm, fun h => Fin.ext h.symm⟩
  simp only [heq]; ring
private theorem podolskii09Fn_swap (ks : List Nat) (r : Nat)
    (i : Fin (ks ++ [2 ^ r + 1]).length) (x y : Fin (ks ++ [2 ^ r + 1]).sum → ℤ)
    (hgt : IsGTUV (ks ++ [2 ^ r + 1]) (uvOfXY (ks ++ [2 ^ r + 1]) x y)) :
    podolskii09Fn ks r (xyOfVec (ks ++ [2 ^ r + 1]) (swapBlockXY (ks ++ [2 ^ r + 1]) i x y)
    (swapBlockXY (ks ++ [2 ^ r + 1]) i y x)) = !(podolskii09Fn ks r (xyOfVec (ks ++ [2 ^ r + 1]) x y)) := by
  let szs := ks ++ [2 ^ r + 1]; let xy := xyOfVec szs x y
  let xy' := xyOfVec szs (swapBlockXY szs i x y) (swapBlockXY szs i y x)
  have hneg : ∀ e ∈ podolskii09Exprs ks r, PolyExpr.eval e xy' = - PolyExpr.eval e xy := by
    intro e he; simp only [podolskii09Exprs, List.mem_flatMap] at he; obtain ⟨tup, ht, hte⟩ := he
    have hsp := buildAltTuples_mem_spec ordGT (fun _ => [[]]) 0
      (fun b k a ha => (mem_ordGT_iff b k a).mp ha) (fun _ _ h => by simp at h; simp [h]) ks true tup ht
    have hltK : ∀ m (hm : m < ks.length), tup[m]'(by simpa [hsp.1] using hm) <
        szs[m]'(by dsimp only [szs]; rw [List.length_append]; omega) := fun m hm => by
      have h1 := hsp.2 m hm; have hm' : m < tup.length := by simpa [hsp.1] using hm
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm', Option.getD_some] at h1
      simpa [szs, List.getElem_append_left hm] using h1
    simp only [podolskii09PairExprs, List.mem_append, List.mem_map, List.mem_singleton] at hte
    rcases hte with ⟨j, hj, rfl⟩ | rfl
    · have hjLt : j < 2 ^ r + 1 := List.mem_range.mp hj; let tj := tup ++ [j]
      have hltAll : ∀ m (hm : m < szs.length), tj[m]'(by simp [tj, szs, hsp.1] at hm ⊢; omega) <
          szs[0 + m]'(by omega) := fun m hm => by
        by_cases hml : m < ks.length
        · simpa [tj, Nat.zero_add, List.getElem_append_left (show m < tup.length by omega)] using hltK m hml
        · have hmEq : m = ks.length := by simp [szs] at hm; omega
          subst hmEq; simpa [tj, szs, hsp.1] using hjLt
      dsimp only [xy', xy]; rw [gtTuplePolyFrom_eval, gtTuplePolyFrom_eval,
        gtListProd_swap_block szs i x y 0 szs tj (by simp) (by simp [tj, szs, hsp.1]) hltAll]; simp; rfl
    · dsimp only [xy', xy]; rw [PolyExpr.mul_eval, PolyExpr.mul_eval, gtTuplePolyFrom_eval, gtTuplePolyFrom_eval,
        gtListProd_swap_block szs i x y 0 ks tup (by simp [szs]) (by simpa using hsp.1)
          (fun m hm => by simpa [Nat.zero_add] using hltK m hm)]
      dsimp only [szs]; rw [hastadLin09Expr_swap]; have hiBd : i.val < ks.length + 1 := by simpa [szs] using i.isLt
      by_cases hil : i.val < ks.length <;>
        simp [hil, show i.val = ks.length ↔ ¬ i.val < ks.length by omega]
  have hdiff := isGTUV_diff_of_uvOfXY szs x y hgt
  let witP : List Nat := (List.finRange ks.length).map fun m =>
    Classical.choose (hdiff ⟨m.val, by simp [szs]⟩)
  have hwPMem : witP ∈ buildAltTuples ordGT (fun _ => [[]]) true ks := buildAltTuples_mem_all ordGT _ ordGT_nodup
    (fun b k a ha => (mem_ordGT_iff b k a).mpr ha) ks true witP (by simp [witP])
    (fun m hm => by
      have h1 := (Classical.choose_spec (hdiff ⟨m, by simp [szs]; exact Nat.le_of_lt hm⟩)).1
      simpa [witP, List.getD_eq_getElem?_getD, hm, szs, List.getElem_append_left hm] using h1)
    (fun _ => List.mem_cons_self)
  let j0 := Classical.choose (hdiff ⟨ks.length, by simp [szs]⟩)
  have hj0Lt : j0 < 2 ^ r + 1 := by
    have hsp := (Classical.choose_spec (hdiff ⟨ks.length, by simp [szs]⟩)).1
    change j0 < szs[ks.length]'(by simp [szs]) at hsp; simpa [szs] using hsp
  let wt := witP ++ [j0]
  have hwMem : gtTuplePolyFrom szs 0 szs wt ∈ podolskii09Exprs ks r := by
    simp only [podolskii09Exprs, List.mem_flatMap, podolskii09PairExprs, List.mem_append, List.mem_map,
      List.mem_singleton]; exact ⟨witP, hwPMem, Or.inl ⟨j0, List.mem_range.mpr hj0Lt, rfl⟩⟩
  have hwNe : PolyExpr.eval (gtTuplePolyFrom szs 0 szs wt) xy ≠ 0 :=
    gtTuple_witness_ne_zero szs x y hdiff wt (by simp [wt, witP, szs]) fun m hm => by
      by_cases hml : m < ks.length
      · rw [List.getElem_append_left (by simp [witP, hml])]; simp [witP]
      · have hmEq : m = ks.length := by simp [szs] at hm; omega
        subst hmEq; rw [List.getElem_append_right (by simp [witP])]; simp [witP, j0]
  have hne : domLastOpt xy (podolskii09Exprs ks r) ≠ none := fun h0 =>
    hwNe ((domLastOpt_eq_none_iff xy _).mp h0 _ hwMem)
  exact domLastOpt_swap_flip xy xy' (podolskii09Exprs ks r) (domLastOpt_map_neg xy xy' _ hneg) hne
private theorem domLastOpt_flatMap_filter {m : Nat} {α : Type*} (z : Fin m → ℤ)
    (f : α → List (PolyExpr m)) (pred : α → Bool) :
    ∀ (xs : List α), (∀ x ∈ xs, pred x = false → domLastOpt z (f x) = none) →
    domLastOpt z (xs.flatMap f) = domLastOpt z ((xs.filter pred).flatMap f)
  | [], _ => rfl
  | x :: xs, h => by
    have ih := domLastOpt_flatMap_filter z f pred xs fun u hu => h u (List.mem_cons_of_mem x hu)
    by_cases hp : pred x = true
    · simp only [List.flatMap_cons, List.filter_cons, hp, ↓reduceIte, domLastOpt_append, ih]
    · have hpf : pred x = false := Bool.eq_false_iff.mpr hp
      simp only [List.flatMap_cons, List.filter_cons, hpf, Bool.false_eq_true, ↓reduceIte, domLastOpt_append, ih,
        h x List.mem_cons_self hpf]; cases domLastOpt z ((xs.filter pred).flatMap f) <;> rfl
private theorem domLastOpt_flatMap_pos_scale_pair {m : Nat} {α : Type*} (z : Fin m → ℤ)
    (f : α → List (PolyExpr m)) (g : α → ℤ) (C : α → ℤ) : ∀ (xs : List α), (∀ a ∈ xs, 0 < C a ∧
    ((g a = 0 ∧ domLastOpt z (f a) = none) ∨ (g a ≠ 0 ∧ domLastOpt z (f a) = some (g a * C a)))) →
    (domLastOpt z (xs.flatMap f) = none ∧ lastNonzeroVal (xs.map g) = none) ∨
    (∃ v1 v2, domLastOpt z (xs.flatMap f) = some v1 ∧ lastNonzeroVal (xs.map g) = some v2 ∧ (0 < v1 ↔ 0 < v2))
  | [], _ => Or.inl ⟨rfl, rfl⟩
  | a :: xs, h => by
    have ih := domLastOpt_flatMap_pos_scale_pair z f g C xs fun u hu => h u (List.mem_cons_of_mem a hu)
    obtain ⟨hCpos, ha⟩ := h a List.mem_cons_self
    simp only [List.flatMap_cons, domLastOpt_append, List.map_cons, lastNonzeroVal]
    rcases ih with ⟨hd, hl⟩ | ⟨v1, v2, hd, hl, hiff⟩
    · rw [hd, hl]
      rcases ha with ⟨hg0, hfa⟩ | ⟨hgne, hfa⟩
      · left; exact ⟨hfa, by simp [hg0]⟩
      · right; refine ⟨g a * C a, g a, hfa, by simp [hgne], mul_pos_iff_of_pos_right hCpos⟩
    · right; exact ⟨v1, v2, by rw [hd], by rw [hl], hiff⟩
private theorem domLastOpt_flatMap_pos_scale {m : Nat} {α : Type*} (z : Fin m → ℤ)
    (f : α → List (PolyExpr m)) (g : α → ℤ) (C : α → ℤ) (xs : List α) (h : ∀ a ∈ xs, 0 < C a ∧
    ((g a = 0 ∧ domLastOpt z (f a) = none) ∨ (g a ≠ 0 ∧ domLastOpt z (f a) = some (g a * C a)))) :
    (match domLastOpt z (xs.flatMap f) with | none => true | some v => decide (0 < v)) =
    (match lastNonzeroVal (xs.map g) with | none => true | some v => decide (0 < v)) := by
  rcases domLastOpt_flatMap_pos_scale_pair z f g C xs h with ⟨h1, h2⟩ | ⟨v1, v2, h1, h2, hiff⟩
  · simp [h1, h2]
  · simp [h1, h2, hiff]
private theorem coeff09_idx09_pos {r : Nat} (hr : 2 ≤ r) (b : Bool) (c : Fin (2 ^ r + 1))
    (hc : c = 0 ∨ c = ⟨(hastadX0 r).val + 1, by omega⟩) : 0 < coeff09 r (idx09 r b c) := by
  have hx0 : 0 < vStar09 r (hastadX0 r) := by
    have h1 : (1 : ℤ) ≤ 2 * (2 : ℤ) ^ (hastadWeightExp r) := by
      have : (1 : ℤ) ≤ 2 ^ (hastadWeightExp r) := one_le_pow₀ (by decide); omega
    exact lt_of_lt_of_le (by omega) (vStar09_x0_ge hr)
  have hsucc : (⟨(hastadX0 r).val + 1, by omega⟩ : Fin (2 ^ r + 1)) = (hastadX0 r).succ := rfl
  rcases hc with rfl | rfl <;> cases b <;>
    simp [idx09, coeff09, Equiv.swap_apply_left, Equiv.swap_apply_right, hsucc, hx0]
private theorem podolskii09_prefix_dom (ks : List Nat) (r : Nat) (hr : 2 ≤ r) (hPos : 0 < (ks ++ [2 ^ r + 1]).sum)
    {q : PolyExpr (2 * (ks ++ [2 ^ r + 1]).sum)} (hqDeg : PolyExpr.HasDegBound q (ks ++ [2 ^ r + 1]).length)
    (hqOdd : ∀ t ∈ q, ∀ S ∈ gtGroups (ks ++ [2 ^ r + 1]), t.2.countP (fun v => decide (v ∈ S)) % 2 = 1)
    (hqStrict : ∀ z, IsGTUV (ks ++ [2 ^ r + 1]) z → (0 < PolyExpr.eval q z ↔
    (match domLastOpt (recoverXY (ks ++ [2 ^ r + 1]) z) (podolskii09Exprs ks r) with
        | none => true | some v => decide (0 < v)) = true))
    (prefSzs : List Nat) (k : Nat) (suffK : List Nat) (hEqK : ks = prefSzs ++ [k] ++ suffK)
    (tupPref restK : List Nat) (bL : Bool) (hLenP : tupPref.length = prefSzs.length)
    (hLenR : restK.length = suffK.length) (hPrefLt : ∀ i (hi : i < prefSzs.length), tupPref.getD i 0 < prefSzs[i])
    (hRestLt : ∀ i (hi : i < suffK.length), restK.getD i 0 < suffK[i])
    (gBlock : Nat → ℤ) (hgVals : ∀ j < k, gBlock j = -1 ∨ gBlock j = 0 ∨ gBlock j = 1)
    (hgNe : ∃ j0 < k, gBlock j0 ≠ 0) :
    (0 < ∑ j ∈ Finset.range k, extractGroupCoeff (gtGroups (ks ++ [2 ^ r + 1])) q
        (gtVarListFrom (ks ++ [2 ^ r + 1]) hPos 0
          (tupPref ++ [j] ++ (restK ++ [if bL then 0 else (hastadX0 r).val + 1]))) * gBlock j) ↔
      (match lastNonzeroVal ((ordGT (parityAfter ordGT true prefSzs tupPref) k).map gBlock) with
        | none => true | some v => decide (0 < v)) = true := by
  let szs : List Nat := ks ++ [2 ^ r + 1]; let lastJ := if bL then 0 else (hastadX0 r).val + 1
  let tupSuff := restK ++ [lastJ]; let suffSzs := suffK ++ [2 ^ r + 1]
  have hEq : szs = prefSzs ++ [k] ++ suffSzs := by simp [szs, suffSzs, hEqK, List.append_assoc]
  have hLastLt : lastJ < 2 ^ r + 1 := by
    cases bL with
    | false => exact Nat.succ_lt_succ (hastadX0 r).isLt
    | true => exact Nat.zero_lt_succ _
  have hLenS : tupSuff.length = suffSzs.length := by simp [tupSuff, suffSzs, hLenR]
  have hSuffLt : ∀ m (hm : m < suffSzs.length), tupSuff.getD m 0 < suffSzs[m] := fun m hm => by
    by_cases hmK : m < suffK.length
    · simpa [tupSuff, suffSzs, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (show m < restK.length by omega), List.getElem_append_left hmK] using hRestLt m hmK
    · have hmEq : m = suffK.length := by simp [suffSzs] at hm; omega
      subst hmEq; simp [tupSuff, suffSzs, List.getD_eq_getElem?_getD, hLenR, hLastLt]
  have hsp := gtLike_slice_spec szs prefSzs k suffSzs hEq hPos hqDeg hqOdd tupPref tupSuff
    hLenP hLenS hPrefLt hSuffLt gBlock hgVals hgNe
  dsimp only at hsp; obtain ⟨his, hxy, heval⟩ := hsp; let l := prefSzs.length
  let fSlice : Nat → Nat → ℤ := fun i j =>
    if i < prefSzs.length then (if j = tupPref.getD i 0 then 1 else 0)
    else if i = prefSzs.length then gBlock j else (if j = tupSuff.getD (i - prefSzs.length - 1) 0 then 1 else 0)
  let u : Fin szs.sum → ℤ := fun c => evalBlockFn szs 0 fSlice c.val
  let z := uvOfSignedU szs u; let xy := xyOfSignedU szs u
  have hrec : recoverXY szs z = xy := recoverXY_uvOfXY szs _ _
  have hKlen : ks.length = prefSzs.length + 1 + suffK.length := by simp [hEqK]; omega
  have hLinEval : ∀ b', PolyExpr.eval (hastadLin09Expr ks r b') xy =
      coeff09 r (idx09 r b' ⟨lastJ, hLastLt⟩) := fun b' => by
    rw [hastadLin09Expr_eval]
    have hsum : ∀ c : Fin (2 ^ r + 1), coeff09 r (idx09 r b' c) *
        (xy (gtCoordX (ks ++ [2 ^ r + 1]) ⟨ks.length, by simp⟩ c.val (by simp [c.isLt])) -
         xy (gtCoordY (ks ++ [2 ^ r + 1]) ⟨ks.length, by simp⟩ c.val (by simp [c.isLt]))) =
        if c = ⟨lastJ, hLastLt⟩ then coeff09 r (idx09 r b' ⟨lastJ, hLastLt⟩) else 0 := fun c => by
      have hxyK := hxy ks.length (by simp [szs]) c.val (by simp [szs, c.isLt])
      have hidx : ks.length - prefSzs.length - 1 = suffK.length := by omega
      dsimp only [xy, u, szs] at hxyK ⊢; rw [hxyK]
      simp only [show ¬ (ks.length < prefSzs.length) by omega, show ks.length ≠ prefSzs.length by omega, ↓reduceIte,
        hidx, tupSuff, List.getD_eq_getElem?_getD, ← hLenR, List.getElem?_append_right (le_refl _), Nat.sub_self,
        List.getElem?_cons_zero, Option.getD_some]
      by_cases hc : c = ⟨lastJ, hLastLt⟩
      · subst hc; simp
      · have hne : c.val ≠ lastJ := fun h => hc (Fin.ext h)
        simp [hc, hne]
    rw [Finset.sum_congr rfl fun c _ => hsum c, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
  have hProdKS := gtTuplePolyFrom_slice3_eval szs ks prefSzs suffK k (by simp [szs])
    (fun m hm => by simp [szs, List.getElem_append_left hm]) hEqK xy tupPref restK hLenP hLenR gBlock
    (fun i hi a ha => by
      have hxyI := hxy i (by simp [szs]; omega) a ha; dsimp only [xy, u] at hxyI ⊢; rw [hxyI]
      by_cases h1 : i < prefSzs.length
      · simp [h1]
      · by_cases h2 : i = prefSzs.length
        · simp [h2]
        · have hmi : i - prefSzs.length - 1 < restK.length := by omega
          simp [h1, h2, tupSuff, List.getD_eq_getElem?_getD, List.getElem?_append_left hmi])
  have hPairEq : ∀ (tup : List Nat) (hL : tup.length = ks.length)
      (hLt : ∀ m (hm : m < ks.length), tup[m]'(hL ▸ hm) < ks[m]) (j : Nat) (hj : j < 2 ^ r + 1),
      PolyExpr.eval (gtTuplePolyFrom szs 0 szs (tup ++ [j])) xy =
        PolyExpr.eval (gtTuplePolyFrom szs 0 ks tup) xy * (if j = lastJ then 1 else 0) := fun tup hL hLt j hj => by
    rw [gtTuplePolyFrom_eval, gtTuplePolyFrom_eval]
    have hsplit : gtListProd szs xy 0 szs (tup ++ [j]) =
        gtListProd szs xy 0 ks tup * gtListProd szs xy (0 + ks.length) [2 ^ r + 1] [j] :=
      gtListProd_append szs xy 0 ks [2 ^ r + 1] tup [j] (by simp [szs]) hL
        (fun m hm => by simpa [szs, Nat.zero_add, List.getElem_append_left hm] using hLt m hm)
    rw [hsplit, Nat.zero_add]; congr 1; unfold gtListProd
    rw [dite_eq_left_of_eq_true (eq_true (by simp [szs])),
      dite_eq_left_of_eq_true (eq_true (by simpa [szs] using hj))]
    have hxyK := hxy ks.length (by simp [szs]) j (by simpa [szs] using hj)
    have hidx : ks.length - prefSzs.length - 1 = suffK.length := by omega
    dsimp only [xy, u] at hxyK ⊢; rw [hxyK]
    simp only [gtListProd, mul_one, show ¬ (ks.length < prefSzs.length) by omega,
      show ks.length ≠ prefSzs.length by omega, ↓reduceIte, hidx, tupSuff, List.getD_eq_getElem?_getD,
      ← hLenR, List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  have hPairNone : ∀ tup ∈ buildAltTuples ordGT (fun _ => [[]]) true ks,
      sliceMatch tupPref restK tup = false → domLastOpt xy (podolskii09PairExprs ks r tup) = none := by
    intro tup ht hsm
    have hspT := buildAltTuples_mem_spec ordGT _ 0 (fun b k' a ha => (mem_ordGT_iff b k' a).mp ha)
      (fun _ _ h => by simp at h; simp [h]) ks true tup ht
    have hLtT : ∀ m (hm : m < ks.length), tup[m]'(by simpa using hspT.1 ▸ hm) < ks[m] := fun m hm => by
      simpa [List.getD_eq_getElem?_getD, hspT.1, hm] using hspT.2 m hm
    have hnot : ¬ (tup.take prefSzs.length = tupPref ∧ tup.drop (prefSzs.length + 1) = restK) := by
      have heq := sliceMatch_eq_true_iff tupPref restK tup (by simp [hspT.1, hKlen, hLenP, hLenR])
      rw [hLenP] at heq; rw [← heq]; simp [hsm]
    refine (domLastOpt_eq_none_iff xy _).mpr fun e he => ?_
    simp only [podolskii09PairExprs, List.mem_append, List.mem_map, List.mem_singleton] at he
    rcases he with ⟨j, hj, rfl⟩ | rfl
    · rw [hPairEq tup (by simpa using hspT.1) hLtT j (List.mem_range.mp hj),
        hProdKS tup (by simpa using hspT.1) hLtT]; simp [hnot]
    · rw [PolyExpr.mul_eval, hProdKS tup (by simpa using hspT.1) hLtT]; simp [hnot]
  have hfilt := buildAltTuples_filter_slice ordGT (fun _ => [[]]) ordGT_nodup
    (fun _ => List.nodup_singleton _) (fun _ _ _ _ => by simp [mem_ordGT_iff]) (fun _ _ _ => Iff.rfl)
    prefSzs k suffK true tupPref restK hLenP (fun i hi => (mem_ordGT_iff _ _ _).mpr (hPrefLt i hi))
    (buildAltTuples_mem_all ordGT _ ordGT_nodup (fun b k' a ha => (mem_ordGT_iff b k' a).mpr ha)
      suffK true restK hLenR hRestLt (fun _ => List.mem_cons_self))
  rw [← hEqK] at hfilt
  have hdom : (match domLastOpt xy (podolskii09Exprs ks r) with | none => true | some v => decide (0 < v)) =
      (match lastNonzeroVal ((ordGT (parityAfter ordGT true prefSzs tupPref) k).map gBlock) with
        | none => true | some v => decide (0 < v)) := by
    unfold podolskii09Exprs
    rw [domLastOpt_flatMap_filter xy (podolskii09PairExprs ks r) (sliceMatch tupPref restK) _ hPairNone,
      hfilt, List.flatMap_map]
    let C : Nat → ℤ := fun a => coeff09 r
      (idx09 r (parityAfter ordGT true ks (tupPref ++ [a] ++ restK)) ⟨lastJ, hLastLt⟩)
    refine domLastOpt_flatMap_pos_scale xy (fun a => podolskii09PairExprs ks r (tupPref ++ [a] ++ restK))
      gBlock C (ordGT (parityAfter ordGT true prefSzs tupPref) k) fun a ha => ?_
    have ha' : a < k := (mem_ordGT_iff _ _ _).mp ha; let ta := tupPref ++ [a] ++ restK
    have hLta : ta.length = ks.length := by simp [ta, hKlen, hLenP, hLenR]; omega
    have hLtTa := append3_lt_of_eq hEqK tupPref restK hLenP hLenR hPrefLt hRestLt ha'
    have hKSa : PolyExpr.eval (gtTuplePolyFrom szs 0 ks ta) xy = gBlock a := by
      rw [hProdKS ta hLta hLtTa, show ta.take prefSzs.length = tupPref by simp [ta, hLenP],
        show ta.drop (prefSzs.length + 1) = restK by simp [ta, hLenP, List.drop_append],
        show ta[prefSzs.length]'(by simp [ta, hLenP]) = a by simp [ta, ← hLenP]]
      simp
    have hCpos : 0 < C a := coeff09_idx09_pos hr _ ⟨lastJ, hLastLt⟩ <| by
      cases bL with
      | false => right; ext; simp [lastJ]
      | true => left; ext; simp [lastJ]
    refine ⟨hCpos, ?_⟩; by_cases hg0 : gBlock a = 0
    · left; refine ⟨hg0, (domLastOpt_eq_none_iff xy _).mpr fun e he => ?_⟩
      simp only [podolskii09PairExprs, List.mem_append, List.mem_map, List.mem_singleton] at he
      rcases he with ⟨j, hj, rfl⟩ | rfl
      · rw [hPairEq ta hLta hLtTa j (List.mem_range.mp hj), hKSa, hg0, zero_mul]
      · rw [PolyExpr.mul_eval, hKSa, hg0, zero_mul]
    · right; refine ⟨hg0, ?_⟩; rw [podolskii09PairExprs, domLastOpt_append]
      have hlastV : PolyExpr.eval (PolyExpr.mul (gtTuplePolyFrom szs 0 ks ta)
          (hastadLin09Expr ks r (parityAfter ordGT true ks ta))) xy = gBlock a * C a := by
        rw [PolyExpr.mul_eval, hKSa, hLinEval]
      have hne0 : gBlock a * C a ≠ 0 := mul_ne_zero hg0 hCpos.ne'
      have h1 : domLastOpt xy [PolyExpr.mul (gtTuplePolyFrom szs 0 ks ta)
          (hastadLin09Expr ks r (parityAfter ordGT true ks ta))] = some (gBlock a * C a) := by
        simp only [domLastOpt, hlastV, hne0, ↓reduceIte]
      rw [h1]
  have hs := hqStrict z his; rw [heval, hrec, hdom] at hs; exact hs
private theorem podolskii09_last_dot_pos (ks : List Nat) (r : Nat) (hPos : 0 < (ks ++ [2 ^ r + 1]).sum)
    {q : PolyExpr (2 * (ks ++ [2 ^ r + 1]).sum)} (hqDeg : PolyExpr.HasDegBound q (ks ++ [2 ^ r + 1]).length)
    (hqOdd : ∀ t ∈ q, ∀ S ∈ gtGroups (ks ++ [2 ^ r + 1]), t.2.countP (fun v => decide (v ∈ S)) % 2 = 1)
    (hqStrict : ∀ z, IsGTUV (ks ++ [2 ^ r + 1]) z → (0 < PolyExpr.eval q z ↔
    (match domLastOpt (recoverXY (ks ++ [2 ^ r + 1]) z) (podolskii09Exprs ks r) with
        | none => true | some v => decide (0 < v)) = true))
    (tupPref : List Nat) (hLenP : tupPref.length = ks.length)
    (hPrefLt : ∀ i (hi : i < ks.length), tupPref.getD i 0 < ks[i])
    (gBlock : Nat → ℤ) (hgVals : ∀ j < 2 ^ r + 1, gBlock j = -1 ∨ gBlock j = 0 ∨ gBlock j = 1)
    (hgNe : ∃ j0 < 2 ^ r + 1, gBlock j0 ≠ 0)
    (hDotPos : 0 < ∑ c : Fin (2 ^ r + 1), coeff09 r (idx09 r (parityAfter ordGT true ks tupPref) c) * gBlock c.val) :
    0 < ∑ j ∈ Finset.range (2 ^ r + 1), extractGroupCoeff (gtGroups (ks ++ [2 ^ r + 1])) q
        (gtVarListFrom (ks ++ [2 ^ r + 1]) hPos 0 (tupPref ++ [j])) * gBlock j := by
  let szs : List Nat := ks ++ [2 ^ r + 1]
  have hsp := gtLike_slice_spec szs ks (2 ^ r + 1) [] (by simp [szs]) hPos hqDeg hqOdd tupPref []
    hLenP rfl hPrefLt (fun _ hm => by simp at hm) gBlock hgVals hgNe
  dsimp only at hsp; obtain ⟨his, hxy, heval⟩ := hsp
  let fSlice : Nat → Nat → ℤ := fun i j =>
    if i < ks.length then (if j = tupPref.getD i 0 then 1 else 0)
    else if i = ks.length then gBlock j else (if j = ([] : List Nat).getD (i - ks.length - 1) 0 then 1 else 0)
  let u : Fin szs.sum → ℤ := fun c => evalBlockFn szs 0 fSlice c.val
  let z := uvOfSignedU szs u; let xy := xyOfSignedU szs u
  have hrec : recoverXY szs z = xy := recoverXY_uvOfXY szs _ _
  have hLinEval : ∀ b', PolyExpr.eval (hastadLin09Expr ks r b') xy =
      ∑ c : Fin (2 ^ r + 1), coeff09 r (idx09 r b' c) * gBlock c.val := fun b' => by
    rw [hastadLin09Expr_eval]; refine Finset.sum_congr rfl fun c _ => ?_
    have hxyK := hxy ks.length (by simp [szs]) c.val (by simp [szs, c.isLt])
    dsimp only [szs, xy, u] at hxyK ⊢; rw [hxyK]; simp only [lt_irrefl, ↓reduceIte]
  have hProdKS : ∀ (tup : List Nat) (hL : tup.length = ks.length)
      (hLt : ∀ m (hm : m < ks.length), tup[m]'(hL ▸ hm) < ks[m]),
      PolyExpr.eval (gtTuplePolyFrom szs 0 ks tup) xy = if tup = tupPref then 1 else 0 := fun tup hL hLt => by
    rw [gtTuplePolyFrom_eval]; exact gtListProd_eq_ite_one szs xy 0 ks tup tupPref (by simp [szs]) hL hLenP
      (fun m hm => by simpa [szs, Nat.zero_add, List.getElem_append_left hm] using hLt m hm)
      (fun m hm ha => by
        have hxyM := hxy m (by simp [szs]; omega) (tup[m]'(hL ▸ hm)) (by simpa [Nat.zero_add] using ha)
        simpa [xy, u, fSlice, hm, Nat.zero_add, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (hLenP ▸ hm), Option.getD_some] using hxyM)
  have hPairNone : ∀ tup ∈ buildAltTuples ordGT (fun _ => [[]]) true ks,
      decide (tup = tupPref) = false → domLastOpt xy (podolskii09PairExprs ks r tup) = none := by
    intro tup ht hne
    have hspT := buildAltTuples_mem_spec ordGT _ 0 (fun b k' a ha => (mem_ordGT_iff b k' a).mp ha)
      (fun _ _ h => by simp at h; simp [h]) ks true tup ht
    have hLtT : ∀ m (hm : m < ks.length), tup[m]'(by simpa using hspT.1 ▸ hm) < ks[m] := fun m hm => by
      simpa [List.getD_eq_getElem?_getD, hspT.1, hm] using hspT.2 m hm
    have hK0 : PolyExpr.eval (gtTuplePolyFrom szs 0 ks tup) xy = 0 := by
      rw [hProdKS tup (by simpa using hspT.1) hLtT]; simp [of_decide_eq_false hne]
    refine (domLastOpt_eq_none_iff xy _).mpr fun e he => ?_
    simp only [podolskii09PairExprs, List.mem_append, List.mem_map, List.mem_singleton] at he
    rcases he with ⟨j, _, rfl⟩ | rfl
    · rw [gtTuplePolyFrom_eval]
      have hsplit : gtListProd szs xy 0 szs (tup ++ [j]) =
          gtListProd szs xy 0 ks tup * gtListProd szs xy (0 + ks.length) [2 ^ r + 1] [j] :=
        gtListProd_append szs xy 0 ks [2 ^ r + 1] tup [j] (by simp [szs]) (by simpa using hspT.1)
          (fun m hm => by simpa [szs, Nat.zero_add, List.getElem_append_left hm] using hLtT m hm)
      rw [hsplit, ← gtTuplePolyFrom_eval, hK0, zero_mul]
    · rw [PolyExpr.mul_eval, hK0, zero_mul]
  have htMem := buildAltTuples_mem_all ordGT (fun _ => [[]]) ordGT_nodup
    (fun b k' a ha => (mem_ordGT_iff b k' a).mpr ha) ks true tupPref hLenP hPrefLt (fun _ => List.mem_cons_self)
  have hfilt := nodup_filter_eq_singleton tupPref (buildAltTuples ordGT (fun _ => [[]]) true ks)
    (buildAltTuples_nodup ordGT _ ordGT_nodup (fun _ => List.nodup_singleton _) true ks) htMem
  have hdom : domLastOpt xy (podolskii09Exprs ks r) =
      some (∑ c : Fin (2 ^ r + 1), coeff09 r (idx09 r (parityAfter ordGT true ks tupPref) c) * gBlock c.val) := by
    unfold podolskii09Exprs
    rw [domLastOpt_flatMap_filter xy (podolskii09PairExprs ks r) (fun tup => decide (tup = tupPref)) _ hPairNone,
      hfilt, List.flatMap_singleton, podolskii09PairExprs, domLastOpt_append]
    have hK1 : PolyExpr.eval (gtTuplePolyFrom szs 0 ks tupPref) xy = 1 := by
      rw [hProdKS tupPref hLenP (fun m hm => by simpa [List.getD_eq_getElem?_getD, hLenP, hm] using hPrefLt m hm)]; simp
    have hval : PolyExpr.eval (PolyExpr.mul (gtTuplePolyFrom szs 0 ks tupPref)
        (hastadLin09Expr ks r (parityAfter ordGT true ks tupPref))) xy =
        ∑ c : Fin (2 ^ r + 1), coeff09 r (idx09 r (parityAfter ordGT true ks tupPref) c) * gBlock c.val := by
      rw [PolyExpr.mul_eval, hK1, one_mul, hLinEval]
    have h1 : domLastOpt xy [PolyExpr.mul (gtTuplePolyFrom szs 0 ks tupPref)
        (hastadLin09Expr ks r (parityAfter ordGT true ks tupPref))] =
        some (∑ c : Fin (2 ^ r + 1), coeff09 r (idx09 r (parityAfter ordGT true ks tupPref) c) * gBlock c.val) := by
      simp only [domLastOpt, hval, hDotPos.ne', ↓reduceIte]
    rw [h1]
  have hs := hqStrict z his; rw [heval, hrec, hdom] at hs
  simpa [List.append_assoc, hDotPos] using hs.mpr (by simp [hDotPos])

/-- **Podolskii '09 PTF Weight Lower Bound (`podolskii09_hastad_weight_lb`):**
for prefix even block sizes `ks` (`∀ k ∈ ks, 2 ≤ k ∧ k % 2 = 0`) and Håstad block parameter `r ≥ 2`,
every degree-`(ks.length + 1)` PTF for `podolskii09Fn ks r` has L₁ weight
`2 ^ (hastadWeightExp r * ks.prod) ≤ 2 ^ (ks.length + 1) * p.weight`. -/
theorem podolskii09_hastad_weight_lb (ks : List Nat) (hks : ∀ k ∈ ks, 2 ≤ k ∧ k % 2 = 0)
    (r : Nat) (hr : 2 ≤ r) {p : PolyExpr (2 * (ks ++ [2 ^ r + 1]).sum)}
    (hp : IsPTF (ks.length + 1) IsBitVec (podolskii09Fn ks r) p) :
    (2 : ℤ) ^ (hastadWeightExp r * ks.prod) ≤ (2 : ℤ) ^ (ks.length + 1) * p.weight := by
  let szs : List Nat := ks ++ [2 ^ r + 1]; have hNe : szs ≠ [] := by simp [szs]
  have hPos : 0 < szs.sum := by
    dsimp only [szs]; rw [List.sum_append, List.sum_singleton]; exact Nat.add_pos_right _ (Nat.succ_pos _)
  obtain ⟨q, hqDeg, hqOdd, hqW, hqStrict⟩ := gtOddReduce szs hNe (podolskii09Fn ks r)
    (fun i x y hgt => podolskii09Fn_swap ks r i x y hgt) (by simpa [szs] using hp)
  have hqDeg' : PolyExpr.HasDegBound q szs.length := by simpa [szs] using hqDeg
  have hqStrict' : ∀ z, IsGTUV szs z → (0 < PolyExpr.eval q z ↔
      (match domLastOpt (recoverXY szs z) (podolskii09Exprs ks r) with
        | none => true | some v => decide (0 < v)) = true) := fun z hz => (hqStrict z hz).1
  let w : List Nat → ℤ := fun tup => extractGroupCoeff (gtGroups szs) q (gtVarListFrom szs hPos 0 tup)
  have hChSpec := ordGT_chain_spec; let cH : Bool → Nat → Nat := fun b k => if b then 0 else k - 1
  let cL : Bool → Nat → Nat := fun b k => if b then k - 1 else 0
  let x0p : Fin (2 ^ r + 1) := (hastadX0 r).succ; let lS : Bool → Nat := fun b => if b then 0 else x0p.val
  let lE : Bool → Nat := fun b => lS (!b)
  have hr1 : 1 ≤ r := by omega
  have hwPosSingle : ∀ (pref : List Nat) (hLen : pref.length = ks.length)
      (hLt : ∀ m (hm : m < ks.length), pref.getD m 0 < ks[m]),
      1 ≤ w (pref ++ [lS (parityAfter ordGT true ks pref)]) := fun pref hLen hLt => by
    let b := parityAfter ordGT true ks pref; have hlt : lS b < 2 ^ r + 1 := by cases b <;> simp [lS, x0p]
    let gBlock : Nat → ℤ := fun j => if j = lS b then 1 else 0
    have hDot : 0 < ∑ c : Fin (2 ^ r + 1), coeff09 r (idx09 r b c) * gBlock c.val := by
      rw [Finset.sum_eq_single ⟨lS b, hlt⟩ (fun c _ hc => by
          dsimp only [gBlock]; simp [show c.val ≠ lS b from fun h => hc (Fin.ext h)])
        (fun h => absurd (Finset.mem_univ _) h)]
      have hmem : (⟨lS b, hlt⟩ : Fin (2 ^ r + 1)) = 0 ∨
          (⟨lS b, hlt⟩ : Fin (2 ^ r + 1)) = ⟨(hastadX0 r).val + 1, by omega⟩ := by
        revert hlt; cases b <;> intro hlt
        · right; ext; rfl
        · left; ext; rfl
      simpa [gBlock] using coeff09_idx09_pos hr b ⟨lS b, hlt⟩ hmem
    have hpos := podolskii09_last_dot_pos ks r hPos hqDeg' hqOdd hqStrict' pref hLen hLt gBlock
      (fun j _ => by dsimp only [gBlock]; split_ifs <;> simp) ⟨lS b, hlt, by simp [gBlock]⟩ hDot
    rw [Finset.sum_eq_single (lS b) (fun j _ hj => by dsimp only [gBlock]; simp [hj])
      (fun h => absurd (Finset.mem_range.mpr hlt) h)] at hpos
    simp only [gBlock, ↓reduceIte, mul_one] at hpos; change 0 < w (pref ++ [lS b]) at hpos
    dsimp only [b] at hpos; omega
  have hBase : ∀ prefSzs pref, prefSzs = ks → pref.length = prefSzs.length →
      (∀ m (hm : m < prefSzs.length), pref.getD m 0 < prefSzs[m]) → let b := parityAfter ordGT true prefSzs pref
      ((2 ^ (hastadWeightExp r) : Nat) : ℤ) * w (pref ++ [lS b]) ≤ w (pref ++ [lE b]) := by
    intro prefSzs pref hEqKs hLen hLt b; subst prefSzs
    have hrow : ∀ a : Fin (2 ^ r), w (pref ++ [lS b]) + 1 ≤
        ∑ j : Fin (2 ^ r), w (pref ++ [(idx09 r b j.succ).val]) * (sSign09 r a * hastadMat r a j) := fun a => by
      let gFin : Fin (2 ^ r + 1) → ℤ := Fin.cases (-1) fun j => sSign09 r a * hastadMat r a j
      let gBlock : Nat → ℤ := fun j => if hj : j < 2 ^ r + 1 then gFin (idx09 r b ⟨j, hj⟩) else 0
      have hgVals : ∀ j < 2 ^ r + 1, gBlock j = -1 ∨ gBlock j = 0 ∨ gBlock j = 1 := fun j hj => by
        dsimp only [gBlock]; rw [dite_eq_left_of_eq_true (eq_true hj)]
        induction idx09 r b ⟨j, hj⟩ using Fin.cases with
        | zero => simp [gFin]
        | succ k =>
          have hm := hastadMat_entry_abs_le_one r a k; rw [abs_le] at hm; simp only [gFin, Fin.cases_succ, sSign09]
          split_ifs <;> simp only [one_mul, neg_one_mul] <;> omega
      have hgNe : ∃ j0 < 2 ^ r + 1, gBlock j0 ≠ 0 := ⟨(idx09 r b 0).val, (idx09 r b 0).isLt, by
        dsimp only [gBlock]; rw [dite_eq_left_of_eq_true (eq_true (idx09 r b 0).isLt), Fin.eta]
        rw [show idx09 r b (idx09 r b 0) = 0 by cases b <;> simp [idx09]]; simp [gFin]⟩
      have hgC : ∀ c : Fin (2 ^ r + 1), gBlock c.val = gFin (idx09 r b c) := fun c => by
        dsimp only [gBlock]; rw [dite_eq_left_of_eq_true (eq_true c.isLt), Fin.eta]
      have hDotEq : ∑ c : Fin (2 ^ r + 1), coeff09 r (idx09 r b c) * gBlock c.val = 1 := by
        simp_rw [hgC]; rw [Equiv.sum_comp (idx09 r b) fun c' => coeff09 r c' * gFin c', Fin.sum_univ_succ]
        simp only [coeff09, gFin, Fin.cases_zero, Fin.cases_succ, vStar09_mul_hastad hr1 a]; norm_num
      have hpos := podolskii09_last_dot_pos ks r hPos hqDeg' hqOdd hqStrict' pref hLen hLt gBlock hgVals hgNe
        (hDotEq.symm ▸ zero_lt_one)
      change 0 < ∑ j ∈ Finset.range (2 ^ r + 1), w (pref ++ [j]) * gBlock j at hpos
      rw [← Fin.sum_univ_eq_sum_range (fun j => w (pref ++ [j]) * gBlock j)] at hpos
      have hcomp : ∑ c : Fin (2 ^ r + 1), w (pref ++ [c.val]) * gFin (idx09 r b c) =
          - w (pref ++ [lS b]) + ∑ j : Fin (2 ^ r),
            w (pref ++ [(idx09 r b j.succ).val]) * (sSign09 r a * hastadMat r a j) := by
        have hcomp' := Equiv.sum_comp (idx09 r b)
          (fun c' : Fin (2 ^ r + 1) => w (pref ++ [(idx09 r b c').val]) * gFin c')
        have hinv : ∀ c : Fin (2 ^ r + 1), idx09 r b (idx09 r b c) = c := fun c => by cases b <;> simp [idx09]
        simp_rw [hinv] at hcomp'; rw [hcomp', Fin.sum_univ_succ]
        have hlS0 : (idx09 r b 0).val = lS b := by cases b <;> simp [idx09, lS, x0p]
        simp only [gFin, Fin.cases_zero, Fin.cases_succ, hlS0]; ring
      have hposF : 0 < ∑ c : Fin (2 ^ r + 1), w (pref ++ [c.val]) * gFin (idx09 r b c) :=
        lt_of_lt_of_eq hpos (Finset.sum_congr rfl fun c _ => by rw [hgC])
      rw [hcomp] at hposF; omega
    have habs : ∀ a : Fin (2 ^ r), |hastadMatInv r (hastadX0 r) a| = hastadMatInv r (hastadX0 r) a * sSign09 r a :=
      fun a => by
        unfold sSign09
        split_ifs with h <;> [rw [mul_one, abs_of_nonneg h]; rw [mul_neg_one, abs_of_neg (lt_of_not_ge h)]]
    have hsumAbs : (2 : ℤ) ^ (hastadWeightExp r) ≤ ∑ a : Fin (2 ^ r), |hastadMatInv r (hastadX0 r) a| := by
      have h1 := vStar09_x0_ge hr; unfold vStar09 at h1
      rw [Finset.sum_congr rfl fun a _ => (habs a).symm] at h1; linarith
    have hmul := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (hrow a) (abs_nonneg (hastadMatInv r (hastadX0 r) a))
    have hRHS : (∑ a : Fin (2 ^ r), |hastadMatInv r (hastadX0 r) a| *
        ∑ j : Fin (2 ^ r), w (pref ++ [(idx09 r b j.succ).val]) * (sSign09 r a * hastadMat r a j)) =
        w (pref ++ [lE b]) := by
      have h1 : ∀ a : Fin (2 ^ r), |hastadMatInv r (hastadX0 r) a| *
          ∑ j : Fin (2 ^ r), w (pref ++ [(idx09 r b j.succ).val]) * (sSign09 r a * hastadMat r a j) =
          ∑ j : Fin (2 ^ r), w (pref ++ [(idx09 r b j.succ).val]) * (hastadMatInv r (hastadX0 r) a * hastadMat r a j) :=
        fun a => by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; rw [habs a]
          have hss : sSign09 r a * sSign09 r a = 1 := by unfold sSign09; split_ifs <;> norm_num
          linear_combination
            (w (pref ++ [(idx09 r b j.succ).val]) * hastadMatInv r (hastadX0 r) a * hastadMat r a j) * hss
      rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_comm]
      have hcol : ∀ j : Fin (2 ^ r), (∑ a : Fin (2 ^ r), hastadMatInv r (hastadX0 r) a * hastadMat r a j) =
          if hastadX0 r = j then 1 else 0 := fun j => by
        simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun (hastadMatInv_mul hr1) (hastadX0 r)) j
      rw [Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum, hcol j]]; simp only [mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have hsw : (idx09 r false x0p).val = 0 := by show (Equiv.swap (0 : Fin (2 ^ r + 1)) x0p x0p).val = 0; simp
      cases b <;> [simpa [lE, lS, x0p] using congrArg (fun t => w (pref ++ [t])) hsw; simp [lE, lS, idx09, x0p]]
    rw [← Finset.sum_mul, hRHS] at hmul; have hw0 := hwPosSingle pref hLen hLt
    have hpowPos : (0 : ℤ) ≤ (2 : ℤ) ^ (hastadWeightExp r) := by positivity
    push_cast; nlinarith
  have hMono : ∀ prefSzs pref k suffSzs rest, prefSzs ++ [k] ++ suffSzs = ks ++ [2 ^ r + 1] →
      pref.length = prefSzs.length → (∀ m (hm : m < prefSzs.length), pref.getD m 0 < prefSzs[m]) →
      (2 ≤ k ∧ k % 2 = 0) → rest.length = suffSzs.length →
      (∀ m (hm : m < suffSzs.length), rest.getD m 0 < suffSzs[m]) →
      (rest.getLast? = some (lS true) ∨ rest.getLast? = some (lS false)) →
      let b := parityAfter ordGT true prefSzs pref
      ∀ i (hi : i + 1 < (ordGT b k).length), w (pref ++ [(ordGT b k).get ⟨i, by omega⟩] ++ rest) ≤
          w (pref ++ [(ordGT b k).get ⟨i + 1, hi⟩] ++ rest) := by
    intro prefSzs pref k suffSzs rest hEqKs hLP hP _ hLS hS hLast b i hi
    have hSNe : suffSzs ≠ [] := fun hs => by subst hs; cases rest <;> simp at hLast hLS
    let suffK := suffSzs.dropLast; let kd' := suffSzs.getLast hSNe
    have hEqS : suffK ++ [kd'] = suffSzs := List.dropLast_append_getLast hSNe
    have hEqKs' : (prefSzs ++ [k] ++ suffK) ++ [kd'] = ks ++ [2 ^ r + 1] := by
      simpa [← hEqS, List.append_assoc] using hEqKs
    have hEqK : ks = prefSzs ++ [k] ++ suffK := (List.append_inj_left' hEqKs' rfl).symm
    have hRNe : rest ≠ [] := fun hr0 => by subst hr0; simp at hLast
    have hRestEq : rest = rest.dropLast ++ [rest.getLast hRNe] := (List.dropLast_append_getLast hRNe).symm
    have hRLen : rest.dropLast.length = suffK.length := by simp [suffK, hLS]
    have hRLt : ∀ m (hm : m < suffK.length), rest.dropLast.getD m 0 < suffK[m] := fun m hm => by
      have h1 := hS m (by rw [← hEqS]; simp; omega); have hm' : m < rest.length - 1 := by simp [suffK] at hm; omega
      have h2 : rest.dropLast.getD m 0 = rest.getD m 0 := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_dropLast]; simp [hm']
      rw [h2]; simpa [← hEqS, List.getElem_append_left hm] using h1
    obtain ⟨bL, hbLEq⟩ : ∃ bL : Bool, rest.getLast hRNe = lS bL := by
      rw [List.getLast?_eq_some_getLast hRNe] at hLast; rcases hLast with h | h <;>
        [exact ⟨true, Option.some.inj h⟩; exact ⟨false, Option.some.inj h⟩]
    have hbnd := (ord_slice_bounds k (ordGT (parityAfter ordGT true prefSzs pref) k) (ordGT_nodup _ k)
      (ordGT_length _ k) (fun a ha => (mem_ordGT_iff _ _ _).mp ha) (fun j => w (pref ++ [j] ++ rest))
      (fun g hgV hgN => by
        have hpd := podolskii09_prefix_dom ks r hr hPos hqDeg' hqOdd hqStrict' prefSzs k suffK hEqK pref
          rest.dropLast bL hLP hRLen hP hRLt g hgV hgN
        have hRest2 : rest.dropLast ++ [if bL = true then 0 else (hastadX0 r).val + 1] = rest := by
          rw [show (if bL = true then 0 else (hastadX0 r).val + 1) = lS bL by cases bL <;> rfl, ← hbLEq, ← hRestEq]
        simpa [w, szs, hRest2] using hpd)).2.1
      i (i + 1) (by dsimp only [b] at hi; rw [ordGT_length] at hi ⊢; omega) (by exact hi) (by omega)
    dsimp only [b]; simp only [List.get_eq_getElem]; omega
  have hChain := altChainInduction (fun k => 2 ≤ k ∧ k % 2 = 0) 0 ordGT true ordGT cH cL lS lE id true
    (2 ^ r + 1) (2 ^ (hastadWeightExp r)) w ks (fun b _ => by cases b <;> rfl) (fun b => by cases b <;> rfl)
    (fun b k hk => by cases b <;> simp [cH] <;> omega) (fun b => by cases b <;> simp [lS, x0p])
    (fun b k hk => by
      obtain ⟨x0, xs, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hChSpec b k hk
      exact ⟨x0, xs, h1, h2, h3, h4, h5, h6, h7, fun x hx => ⟨Nat.zero_le _, h8 x hx⟩⟩)
    (fun p pr he hl hlt => hBase p pr he hl fun m hm => (hlt m hm).2)
    (fun p pr k s r he hl hp hk hls hs hlast => hMono p pr k s r he hl (fun m hm => (hp m hm).2) hk hls
      (fun m hm => (hs m hm).2) hlast)
    ks [] [] (by simp) hks rfl (fun _ hm => by simp at hm)
  have hPrefSpec := altStartList_spec (fun k => 2 ≤ k ∧ k % 2 = 0) 0 cH true
    (fun b k hk => by cases b <;> simp [cH] <;> omega) ks hks true
  have hStartGe : (1 : ℤ) ≤ w (altFullStart cH lS true true ks) := by
    have hParStart : ∀ (l : List Nat), (∀ k ∈ l, 2 ≤ k ∧ k % 2 = 0) → ∀ b : Bool,
        parityAfter ordGT b l (altStartList cH true b l) = (match l with | [] => b | _ :: _ => true) := by
      intro l; induction l with
      | nil => intro _ _; rfl
      | cons k ls ih =>
        intro hl b; obtain ⟨x0, xs, _, hx0, _, _, _, hf0, _, _⟩ := ordGT_chain_spec b k (hl k List.mem_cons_self)
        have hfp : findParity (cH b k) true (ordGT b k) = true := by rwa [show cH b k = x0 from hx0.symm]
        simp only [altStartList, parityAfter, hfp]
        rw [ih (fun k' hk' => hl k' (List.mem_cons_of_mem k hk')) true]; cases ls <;> rfl
    have hpos := hwPosSingle (altStartList cH true true ks) hPrefSpec.1 (fun m hm => (hPrefSpec.2 m hm).2)
    have hbEq : parityAfter ordGT true ks (altStartList cH true true ks) = true := by
      rw [hParStart ks hks true]; cases ks <;> rfl
    rw [hbEq] at hpos; cases ks <;> simpa [altFullStart] using hpos
  have hEndLe : w (altFullEnd cH cL lS lE true true ks) ≤ (q.weight : ℤ) := by
    have hsn := sum_natAbs_extractGroupCoeff_le (gtGroups szs) q
      [gtVarListFrom szs hPos 0 (altFullEnd cH cL lS lE true true ks)] (List.nodup_singleton _)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hsn
    exact le_trans Int.le_natAbs (Int.ofNat_le.mpr hsn)
  have hChain' : (2 : ℤ) ^ (hastadWeightExp r * ks.prod) * w (altFullStart cH lS true true ks) ≤
      w (altFullEnd cH cL lS lE true true ks) := by
    dsimp only [parityAfter] at hChain; rw [List.map_id] at hChain; push_cast at hChain; rwa [← pow_mul] at hChain
  have hPowPos : (0 : ℤ) ≤ (2 : ℤ) ^ (hastadWeightExp r * ks.prod) := by positivity
  have hWle : (q.weight : ℤ) ≤ (2 : ℤ) ^ (ks.length + 1) * p.weight := by simpa [szs] using (Int.ofNat_le.mpr hqW)
  nlinarith

/-- **Podolskii '09 `n^{Ω(n^d)}` Corollary (`podolskii09_n_pow_d_cor`):**
for `6 ≤ r`, setting `k_i = 2^r` (`d - 1` blocks, all even `≥ 64`) and final block `2^r + 1` gives
`(2^r)^{2^{r-2} * (2^r)^{d-1}} ≤ 2^d * p.weight` (`n^{Ω(n^d)}` for `d`-PTFs). -/
theorem podolskii09_n_pow_d_cor (d r : Nat) (hd : 1 ≤ d) (hr : 6 ≤ r)
    {p : PolyExpr (2 * (List.replicate (d - 1) (2 ^ r) ++ [2 ^ r + 1]).sum)}
    (hp : IsPTF d IsBitVec (podolskii09Fn (List.replicate (d - 1) (2 ^ r)) r) p) :
    ((2 ^ r : ℤ)) ^ (2 ^ (r - 2) * (2 ^ r) ^ (d - 1)) ≤ (2 : ℤ) ^ d * p.weight := by
  have h2r : 2 ≤ 2 ^ r := le_trans (by decide : 2 ≤ 2 ^ 6) (Nat.pow_le_pow_right (by decide : 0 < 2) hr)
  have hks : ∀ k ∈ List.replicate (d - 1) (2 ^ r), 2 ≤ k ∧ k % 2 = 0 := fun k hk => by
    rcases (List.mem_replicate.mp hk).2; refine ⟨h2r, ?_⟩; rw [show r = (r - 1) + 1 by omega, pow_succ]; omega
  have hdEq : (List.replicate (d - 1) (2 ^ r)).length + 1 = d := by simp; omega
  have hp' : IsPTF ((List.replicate (d - 1) (2 ^ r)).length + 1) IsBitVec
      (podolskii09Fn (List.replicate (d - 1) (2 ^ r)) r) p := by rwa [hdEq]
  have hlb := podolskii09_hastad_weight_lb (List.replicate (d - 1) (2 ^ r)) hks r (by omega) hp'
  have hr2p : ∀ m, 6 ≤ m → m ≤ 2 ^ (m - 2) := fun m hm => by
    induction m, hm using Nat.le_induction with
    | base => decide | succ m _ ih => rw [show m + 1 - 2 = (m - 2) + 1 by omega, pow_succ]; omega
  have hexpR : r * 2 ^ (r - 2) ≤ hastadWeightExp r := by
    have hrPow := hr2p r hr; unfold hastadWeightExp
    have hpow1 : 2 ^ (r - 1) = 2 * 2 ^ (r - 2) := by
      conv_lhs => rw [show r - 1 = (r - 2) + 1 by omega]
      rw [pow_succ']
    have hpow0 : 2 ^ r = 4 * 2 ^ (r - 2) := by
      conv_lhs => rw [show r = (r - 2) + 2 by omega]
      rw [pow_add]; ring
    have hmul2 : r * 2 ^ (r - 1) = r * 2 ^ (r - 2) + r * 2 ^ (r - 2) := by rw [hpow1]; ring
    have h6 : 6 * 2 ^ (r - 2) ≤ r * 2 ^ (r - 2) := Nat.mul_le_mul_right _ hr; omega
  have hProd : (List.replicate (d - 1) (2 ^ r)).prod = (2 ^ r) ^ (d - 1) := by simp [List.prod_replicate]
  have hPowLe : ((2 ^ r : ℤ)) ^ (2 ^ (r - 2) * (2 ^ r) ^ (d - 1)) ≤
      (2 : ℤ) ^ (hastadWeightExp r * (List.replicate (d - 1) (2 ^ r)).prod) := by
    rw [← pow_mul, hProd]; refine pow_le_pow_right₀ (by decide) ?_
    calc r * (2 ^ (r - 2) * (2 ^ r) ^ (d - 1)) = (r * 2 ^ (r - 2)) * (2 ^ r) ^ (d - 1) := by ring
      _ ≤ hastadWeightExp r * (2 ^ r) ^ (d - 1) := Nat.mul_le_mul_right _ hexpR
  rw [hdEq] at hlb; exact le_trans hPowLe hlb

end PNP.AlonVuAndPodolskiiPTFWeightLB
