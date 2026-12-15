/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.DM20BlowupRegularityCore
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Explicit Higman Linearization, Partition LCM Repair `M(d)`, and Repaired Theorem 1.4

This module formalizes the constructive core and exact partition repair of Harm Derksen and
Visu Makam, *"The regularity lemma is false over small fields"*, *Communications in Algebra*
48(3):1335–1340 (2020) (`https://doi.org/10.1080/00927872.2019.1684507`, `arXiv:1812.02223`):

1. **Explicit `s × s` Higman Binomial Linear Matrix and `Lemma 4.2` (`Section 1`):**
   - Constructs `higmanBinomMat R s : LinMat R 2 s s` for `f(T_1) = T_1^s - T_1` (`s ≥ 2`) over
     every ring `R`.
   - Exhibits closed-form invertible block-elimination matrices `higmanBinomLeft s A` and
     `higmanBinomRight s A` with explicit two-sided inverses over every ring `R`, proving
     `higmanBinomMat_isHigmanLinearization` (**Lemma 4.2**) and exact rank formula
     `rank(L_f(I_d, A)) = d * (s - 1) + rank(A^s - A)`.
   - Proves the uniform `r = 0` boundary failure (`higmanBinomMat_r_zero_regular`): at `t_0 = 0`,
     `L_f(0, I_d)` is an involution (`M * M = 1`), forcing `rk(L_f^{d,d}) = s * d` whenever `r = 0`.
2. **Non-Vanishing of `ev_d(T_1^s - T_1)` (`Section 2`):**
   - Exhibits the nilpotent elementary matrix `E_{0, d-1}` (`nilpWitnessMat R d hd`, `d ≥ 2`),
     proving `E_{0, d-1}^s = 0` for `s ≥ 2` and therefore `E_{0, d-1}^s - E_{0, d-1} ≠ 0` over
     every nontrivial ring `R`.
3. **Sharp Partition Repair `M(d) = lcm(d, lcm(1, …, ⌊d/2⌋))` (`Section 3`):**
   - Defines `lcmUpTo` and `partitionLcm d := Nat.lcm d (lcmUpTo (d / 2))`.
   - Proves `partitionLcm_hits_every_partition`: every positive integer partition of `d ≥ 2`
     contains a part dividing `partitionLcm d`.
   - Proves `exists_irred_dvd_degree_dvd_partitionLcm`: every monic polynomial of degree `d ≥ 2`
     over any field `K` admits an irreducible factor whose degree divides `partitionLcm d`.
4. **Finite-Field Frobenius Singularity, Repaired `Lemma 4.1`, and Repaired `Theorem 1.4`
   (`Section 4`):**
   - Proves `det_pow_card_pow_partitionLcm_sub_eq_zero`: for EVERY finite field `K` (`q = |K|`),
     EVERY `d ≥ 2`, and EVERY `A ∈ Mat_{d,d}(K)`, `det(A^{q^{M(d)}} - A) = 0`.
   - Deduces **Repaired `Lemma 4.1`** (`repaired_lemma_4_1`), **Repaired `Theorem 1.4`**
     (`repaired_theorem_1_4` and ambient `n × n` subspace form `repaired_theorem_1_4_subspace`,
     proving `finrank X = 2` and `¬ d ∣ rk(X^{d,d})` for ALL `d ≥ 2`, ALL finite fields `K`,
     and ALL `n ≥ |K|^{M(d)} + 1`), and confirms that the published exponent `s = |K|^d` holds on
     `d ∈ {2, 3, 4, 6}` where `M(d) = d`.
-/

set_option autoImplicit false

namespace PNP.DM20HigmanAndPartitionRepairTheorem

open scoped BigOperators Matrix Kronecker Polynomial
open PNP.DerksenMakamMatrixSemiInvariantsCore
open PNP.IQSArbitraryCharNonCommRankCore
open PNP.DM20BlowupRegularityCore

/-! ## Section 1: Explicit `s × s` Higman Linear Matrix (`higmanBinomMat`) and `Lemma 4.2` -/

/-- The univariate non-commutative binomial polynomial `T_1^s - T_1 ∈ K⟨T_1⟩`. -/
noncomputable def binomPoly (K : Type*) [CommRing K] (s : ℕ) : FreeAlgebra K (Fin 1) :=
  FreeAlgebra.ι K 0 ^ s - FreeAlgebra.ι K 0

/-- Evaluating `binomPoly K s` at a `1`-tuple `A` of `d × d` matrices yields `(A 0)^s - A 0`. -/
@[simp]
theorem ncEval_binomPoly {K : Type*} [CommRing K] {s d : ℕ}
    (A : Fin 1 → Matrix (Fin d) (Fin d) K) :
    ncEval 1 d (binomPoly K s) A = (A 0) ^ s - A 0 := by
  unfold binomPoly
  have hmap : ncEval 1 d (FreeAlgebra.ι K 0 ^ s - FreeAlgebra.ι K 0) =
      (ncEval 1 d (FreeAlgebra.ι K 0)) ^ s - ncEval 1 d (FreeAlgebra.ι K 0) := by
    rw [map_sub, map_pow]
  have happ := congrFun hmap A
  simp only [Pi.sub_apply, Pi.pow_apply, ncEval_ι] at happ
  exact happ

/-- Explicit `s × s` Higman linear matrix `L(t_0, t_1)` for `f = T_1^s - T_1` (`Lemma 4.2` and
`Theorem 1.4`): index `0` is the coefficient of `t_0` (superdiagonal `1`s), and index `1` is the
coefficient of `t_1` (`+1` at `(0, 0)`, `-1` on diagonal entries `(i, i)` for `i ≥ 1`, and `-1`
at bottom-left `(s - 1, 0)`). -/
def higmanBinomMat (R : Type*) [Ring R] (s : ℕ) : LinMat R 2 s s
  | ⟨0, _⟩ => Matrix.of fun i j => if i.val + 1 = j.val then 1 else 0
  | ⟨1, _⟩ => Matrix.of fun i j =>
      if i.val = 0 ∧ j.val = 0 then 1
      else if (i.val = j.val ∧ 1 ≤ i.val) ∨ (i.val + 1 = s ∧ j.val = 0) then -1
      else 0

/-- Entrywise closed form of `L(I_d, A)` for `higmanBinomMat R s` (`2 ≤ s`). -/
theorem higmanBinomMat_eval_one_apply {R : Type*} [Ring R] {s d : ℕ} (hs : 2 ≤ s)
    (A : Matrix (Fin d) (Fin d) R) (p q : Fin s × Fin d) :
    linMatEval (higmanBinomMat R s) (Fin.cons 1 (fun _ => A)) p q =
      (if p.1.val + 1 = q.1.val then (1 : Matrix (Fin d) (Fin d) R) p.2 q.2 else 0) +
      (if p.1.val = 0 ∧ q.1.val = 0 then A p.2 q.2
       else if (p.1.val = q.1.val ∧ 1 ≤ p.1.val) ∨ (p.1.val + 1 = s ∧ q.1.val = 0) then
         (-A) p.2 q.2
       else 0) := by
  have _ := hs
  simp only [linMatEval, Matrix.sum_apply, Fin.sum_univ_two, Matrix.kroneckerMap_apply,
    higmanBinomMat, Matrix.of_apply, Fin.cons_zero]
  congr 1
  · split_ifs <;> simp
  · split_ifs <;> simp

/-- Closed-form lower-triangular block-row elimination matrix `P(A)` for `Lemma 4.2`:
block `(i, j)` equals `A^(i - j)` if `j ≤ i`, and `0` otherwise. -/
def higmanBinomLeft {R : Type*} [Ring R] (s : ℕ) {d : ℕ}
    (A : Matrix (Fin d) (Fin d) R) :
    Matrix (Fin s × Fin d) (Fin s × Fin d) R :=
  Matrix.of fun p q =>
    if q.1.val ≤ p.1.val then (A ^ (p.1.val - q.1.val)) p.2 q.2 else 0

/-- Explicit bidiagonal two-sided inverse `P(A)⁻¹` of `higmanBinomLeft s A`:
`I_d` on the diagonal, `-A` on the first subdiagonal, and `0` elsewhere. -/
def higmanBinomLeftInv {R : Type*} [Ring R] (s : ℕ) {d : ℕ}
    (A : Matrix (Fin d) (Fin d) R) :
    Matrix (Fin s × Fin d) (Fin s × Fin d) R :=
  Matrix.of fun p q =>
    if p.1 = q.1 then (1 : Matrix (Fin d) (Fin d) R) p.2 q.2
    else if q.1.val + 1 = p.1.val then (-A) p.2 q.2
    else 0

/-- Left-inverse identity `P(A)⁻¹ * P(A) = 1` over every ring `R`. -/
theorem higmanBinomLeftInv_mul {R : Type*} [Ring R] (s : ℕ) {d : ℕ}
    (A : Matrix (Fin d) (Fin d) R) :
    higmanBinomLeftInv s A * higmanBinomLeft s A = 1 := by
  ext ⟨i, a⟩ ⟨k, c⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hi0 : i.val = 0
  · have hsum : (∑ j : Fin s, ∑ b : Fin d,
        higmanBinomLeftInv s A (i, a) (j, b) * higmanBinomLeft s A (j, b) (k, c)) =
        ∑ b : Fin d, (1 : Matrix (Fin d) (Fin d) R) a b * higmanBinomLeft s A (i, b) (k, c) := by
      rw [Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun b _ => ?_
        simp [higmanBinomLeftInv]
      · intro j _ hji
        refine Finset.sum_eq_zero fun b _ => ?_
        have hneq : j.val + 1 ≠ i.val := by omega
        simp [higmanBinomLeftInv, Ne.symm hji, hneq]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum]
    have hmul : (∑ b : Fin d, (1 : Matrix (Fin d) (Fin d) R) a b *
        higmanBinomLeft s A (i, b) (k, c)) = higmanBinomLeft s A (i, a) (k, c) := by
      simpa [Matrix.mul_apply, Matrix.one_mul] using
        congrFun (congrFun (Matrix.one_mul (Matrix.of fun b c' =>
          higmanBinomLeft s A (i, b) (k, c'))) a) c
    rw [hmul]
    by_cases hik : i = k
    · subst hik
      simp [higmanBinomLeft, Matrix.one_apply]
    · have hkgt : ¬ (k ≤ i) := by
        intro hle
        exact hik (Fin.ext (by have := Fin.le_def.mp hle; omega))
      simp [higmanBinomLeft, hkgt, hik]
  · let im1 : Fin s := ⟨i.val - 1, by omega⟩
    have him1_ne : im1 ≠ i := by
      intro h; have := congrArg Fin.val h; dsimp [im1] at this; omega
    have hsum : (∑ j : Fin s, ∑ b : Fin d,
        higmanBinomLeftInv s A (i, a) (j, b) * higmanBinomLeft s A (j, b) (k, c)) =
        (∑ b : Fin d, (1 : Matrix (Fin d) (Fin d) R) a b * higmanBinomLeft s A (i, b) (k, c)) +
        (∑ b : Fin d, (-A) a b * higmanBinomLeft s A (im1, b) (k, c)) := by
      have hpair : ({i, im1} : Finset (Fin s)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hpair]
      · rw [Finset.sum_pair him1_ne.symm]
        congr 1
        · refine Finset.sum_congr rfl fun b _ => ?_
          simp [higmanBinomLeftInv]
        · refine Finset.sum_congr rfl fun b _ => ?_
          have h1 : im1.val + 1 = i.val := by dsimp [im1]; omega
          simp [higmanBinomLeftInv, him1_ne.symm, h1]
      · intro j _ hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        refine Finset.sum_eq_zero fun b _ => ?_
        have h1 : j.val + 1 ≠ i.val := by
          intro h; apply hj.2; exact Fin.ext (by dsimp [im1]; omega)
        simp [higmanBinomLeftInv, Ne.symm hj.1, h1]
    rw [hsum]
    have hterm1 : (∑ b : Fin d, (1 : Matrix (Fin d) (Fin d) R) a b *
        higmanBinomLeft s A (i, b) (k, c)) = higmanBinomLeft s A (i, a) (k, c) := by
      simpa [Matrix.mul_apply, Matrix.one_mul] using
        congrFun (congrFun (Matrix.one_mul (Matrix.of fun b c' =>
          higmanBinomLeft s A (i, b) (k, c'))) a) c
    rw [hterm1]
    by_cases hki : k ≤ i
    · have hki_val : k.val ≤ i.val := Fin.le_def.mp hki
      by_cases hik : k.val = i.val
      · have hfin : i = k := Fin.ext hik.symm
        have hnot : ¬ (k ≤ im1) := by
          intro h; have := Fin.le_def.mp h; dsimp [im1] at this; omega
        have hterm2 : (∑ b : Fin d, (-A) a b * higmanBinomLeft s A (im1, b) (k, c)) = 0 := by
          refine Finset.sum_eq_zero fun b _ => ?_
          simp [higmanBinomLeft, hnot]
        rw [hterm2, add_zero]
        subst hfin
        simp [higmanBinomLeft, Matrix.one_apply]
      · have hle_im1 : k ≤ im1 := Fin.le_def.mpr (by dsimp [im1]; omega)
        have hfin_ne : i ≠ k := fun h => hik (congrArg Fin.val h).symm
        have hterm2 : (∑ b : Fin d, (-A) a b * higmanBinomLeft s A (im1, b) (k, c)) =
            ((-A) * A ^ (im1.val - k.val)) a c := by
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun b _ => ?_
          simp [higmanBinomLeft, hle_im1]
        rw [hterm2]
        have hexp : i.val - k.val = (im1.val - k.val) + 1 := by dsimp [im1]; omega
        have hpow : (-A) * A ^ (im1.val - k.val) = -(A ^ (i.val - k.val)) := by
          rw [hexp, pow_succ', Matrix.neg_mul]
        rw [hpow]
        simp [higmanBinomLeft, hki, hfin_ne]
    · have hki_nval : ¬ (k.val ≤ i.val) := fun h => hki (Fin.le_def.mpr h)
      have hnot_im1 : ¬ (k ≤ im1) := by
        intro h; have := Fin.le_def.mp h; dsimp [im1] at this; omega
      have hfin_ne : i ≠ k := fun h => hki (by rw [h])
      have hterm2 : (∑ b : Fin d, (-A) a b * higmanBinomLeft s A (im1, b) (k, c)) = 0 := by
        refine Finset.sum_eq_zero fun b _ => ?_
        simp [higmanBinomLeft, hnot_im1]
      rw [hterm2, add_zero]
      simp [higmanBinomLeft, hki, hfin_ne]

/-- Right-inverse identity `P(A) * P(A)⁻¹ = 1` over every ring `R`. -/
theorem mul_higmanBinomLeftInv {R : Type*} [Ring R] (s : ℕ) {d : ℕ}
    (A : Matrix (Fin d) (Fin d) R) :
    higmanBinomLeft s A * higmanBinomLeftInv s A = 1 := by
  ext ⟨i, a⟩ ⟨k, c⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hks : k.val + 1 < s
  · let kp1 : Fin s := ⟨k.val + 1, hks⟩
    have hkp1_ne : kp1 ≠ k := by
      intro h; have := congrArg Fin.val h; dsimp [kp1] at this; omega
    have hsum : (∑ j : Fin s, ∑ b : Fin d,
        higmanBinomLeft s A (i, a) (j, b) * higmanBinomLeftInv s A (j, b) (k, c)) =
        (∑ b : Fin d, higmanBinomLeft s A (i, a) (k, b) * (1 : Matrix (Fin d) (Fin d) R) b c) +
        (∑ b : Fin d, higmanBinomLeft s A (i, a) (kp1, b) * (-A) b c) := by
      have hpair : ({k, kp1} : Finset (Fin s)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hpair]
      · rw [Finset.sum_pair hkp1_ne.symm]
        congr 1
        · refine Finset.sum_congr rfl fun b _ => ?_
          simp [higmanBinomLeftInv]
        · refine Finset.sum_congr rfl fun b _ => ?_
          simp [higmanBinomLeftInv, hkp1_ne, kp1]
      · intro j _ hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        refine Finset.sum_eq_zero fun b _ => ?_
        have h1 : k.val + 1 ≠ j.val := by
          intro h; apply hj.2; exact Fin.ext (by dsimp [kp1]; omega)
        simp [higmanBinomLeftInv, hj.1, h1]
    rw [hsum]
    have hterm1 : (∑ b : Fin d, higmanBinomLeft s A (i, a) (k, b) *
        (1 : Matrix (Fin d) (Fin d) R) b c) = higmanBinomLeft s A (i, a) (k, c) := by
      simpa [Matrix.mul_apply, Matrix.mul_one] using
        congrFun (congrFun (Matrix.mul_one (Matrix.of fun a' b =>
          higmanBinomLeft s A (i, a') (k, b))) a) c
    rw [hterm1]
    by_cases hki : k ≤ i
    · have hki_val : k.val ≤ i.val := Fin.le_def.mp hki
      by_cases hik : k.val = i.val
      · have hfin : i = k := Fin.ext hik.symm
        have hnot : ¬ (kp1 ≤ i) := by
          intro h; have := Fin.le_def.mp h; dsimp [kp1] at this; omega
        have hterm2 : (∑ b : Fin d, higmanBinomLeft s A (i, a) (kp1, b) * (-A) b c) = 0 := by
          refine Finset.sum_eq_zero fun b _ => ?_
          simp [higmanBinomLeft, hnot]
        rw [hterm2, add_zero]
        subst hfin
        simp [higmanBinomLeft, Matrix.one_apply]
      · have hle_kp1 : kp1 ≤ i := Fin.le_def.mpr (by dsimp [kp1]; omega)
        have hfin_ne : i ≠ k := fun h => hik (congrArg Fin.val h).symm
        have hterm2 : (∑ b : Fin d, higmanBinomLeft s A (i, a) (kp1, b) * (-A) b c) =
            (A ^ (i.val - kp1.val) * (-A)) a c := by
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun b _ => ?_
          simp [higmanBinomLeft, hle_kp1]
        rw [hterm2]
        have hexp : i.val - k.val = (i.val - kp1.val) + 1 := by dsimp [kp1]; omega
        have hpow : A ^ (i.val - kp1.val) * (-A) = -(A ^ (i.val - k.val)) := by
          rw [hexp, pow_succ, Matrix.mul_neg]
        rw [hpow]
        simp [higmanBinomLeft, hki, hfin_ne]
    · have hki_nval : ¬ (k.val ≤ i.val) := fun h => hki (Fin.le_def.mpr h)
      have hnot_kp1 : ¬ (kp1 ≤ i) := by
        intro h; have := Fin.le_def.mp h; dsimp [kp1] at this; omega
      have hfin_ne : i ≠ k := fun h => hki (by rw [h])
      have hterm2 : (∑ b : Fin d, higmanBinomLeft s A (i, a) (kp1, b) * (-A) b c) = 0 := by
        refine Finset.sum_eq_zero fun b _ => ?_
        simp [higmanBinomLeft, hnot_kp1]
      rw [hterm2, add_zero]
      simp [higmanBinomLeft, hki, hfin_ne]
  · have hsum : (∑ j : Fin s, ∑ b : Fin d,
        higmanBinomLeft s A (i, a) (j, b) * higmanBinomLeftInv s A (j, b) (k, c)) =
        ∑ b : Fin d, higmanBinomLeft s A (i, a) (k, b) * (1 : Matrix (Fin d) (Fin d) R) b c := by
      rw [Finset.sum_eq_single k]
      · refine Finset.sum_congr rfl fun b _ => ?_
        simp [higmanBinomLeftInv]
      · intro j _ hjk
        refine Finset.sum_eq_zero fun b _ => ?_
        have h1 : k.val + 1 ≠ j.val := by omega
        simp [higmanBinomLeftInv, hjk, h1]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [hsum]
    have hterm1 : (∑ b : Fin d, higmanBinomLeft s A (i, a) (k, b) *
        (1 : Matrix (Fin d) (Fin d) R) b c) = higmanBinomLeft s A (i, a) (k, c) := by
      simpa [Matrix.mul_apply, Matrix.mul_one] using
        congrFun (congrFun (Matrix.mul_one (Matrix.of fun a' b =>
          higmanBinomLeft s A (i, a') (k, b))) a) c
    rw [hterm1]
    by_cases hik : i = k
    · subst hik
      simp [higmanBinomLeft, Matrix.one_apply]
    · have hnot : ¬ (k ≤ i) := by
        intro hle
        exact hik (Fin.ext (by have := Fin.le_def.mp hle; omega))
      simp [higmanBinomLeft, hnot, hik]

/-- `higmanBinomLeft s A` is invertible over every ring `R`. -/
theorem isUnit_higmanBinomLeft {R : Type*} [Ring R] (s : ℕ) {d : ℕ}
    (A : Matrix (Fin d) (Fin d) R) :
    IsUnit (higmanBinomLeft s A) :=
  ⟨⟨higmanBinomLeft s A, higmanBinomLeftInv s A,
    mul_higmanBinomLeftInv s A, higmanBinomLeftInv_mul s A⟩, rfl⟩

/-- Closed-form right block-column elimination + cyclic permutation matrix `Q(A)` for `Lemma 4.2`. -/
def higmanBinomRight {R : Type*} [Ring R] (s : ℕ) {d : ℕ}
    (A : Matrix (Fin d) (Fin d) R) :
    Matrix (Fin s × Fin d) (Fin s × Fin d) R :=
  Matrix.of fun p q =>
    if q.1.val + 1 < s then
      if p.1.val = q.1.val + 1 then (1 : Matrix (Fin d) (Fin d) R) p.2 q.2 else 0
    else
      if p.1.val = 0 then (1 : Matrix (Fin d) (Fin d) R) p.2 q.2 else (-(A ^ p.1.val)) p.2 q.2

/-- Explicit two-sided inverse `Q(A)⁻¹` of `higmanBinomRight s A`. -/
def higmanBinomRightInv {R : Type*} [Ring R] (s : ℕ) {d : ℕ}
    (A : Matrix (Fin d) (Fin d) R) :
    Matrix (Fin s × Fin d) (Fin s × Fin d) R :=
  Matrix.of fun p q =>
    if p.1.val + 1 < s then
      if q.1.val = 0 then (A ^ (p.1.val + 1)) p.2 q.2
      else if q.1.val = p.1.val + 1 then (1 : Matrix (Fin d) (Fin d) R) p.2 q.2
      else 0
    else
      if q.1.val = 0 then (1 : Matrix (Fin d) (Fin d) R) p.2 q.2 else 0

/-- Left-inverse identity `Q(A)⁻¹ * Q(A) = 1` over every ring `R` (`2 ≤ s`). -/
theorem higmanBinomRightInv_mul {R : Type*} [Ring R] {s d : ℕ} (hs : 2 ≤ s)
    (A : Matrix (Fin d) (Fin d) R) :
    higmanBinomRightInv s A * higmanBinomRight s A = 1 := by
  ext ⟨k, a⟩ ⟨l, c⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  let z0 : Fin s := ⟨0, by omega⟩
  by_cases hks : k.val + 1 < s
  · let kp1 : Fin s := ⟨k.val + 1, hks⟩
    have hkp1_ne : kp1 ≠ z0 := by
      intro h; have := congrArg Fin.val h; dsimp [kp1, z0] at this; omega
    have hsum : (∑ j : Fin s, ∑ b : Fin d,
        higmanBinomRightInv s A (k, a) (j, b) * higmanBinomRight s A (j, b) (l, c)) =
        (∑ b : Fin d, (A ^ (k.val + 1)) a b * higmanBinomRight s A (z0, b) (l, c)) +
        (∑ b : Fin d, (1 : Matrix (Fin d) (Fin d) R) a b * higmanBinomRight s A (kp1, b) (l, c)) := by
      have hpair : ({z0, kp1} : Finset (Fin s)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hpair]
      · rw [Finset.sum_pair hkp1_ne.symm]
        congr 1
        · refine Finset.sum_congr rfl fun b _ => ?_
          simp [higmanBinomRightInv, hks, z0]
        · refine Finset.sum_congr rfl fun b _ => ?_
          simp [higmanBinomRightInv, hks, kp1]
      · intro j _ hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        refine Finset.sum_eq_zero fun b _ => ?_
        have hnz : j.val ≠ 0 := fun h => hj.1 (Fin.ext h)
        have hne : j.val ≠ k.val + 1 := fun h => hj.2 (Fin.ext h)
        simp [higmanBinomRightInv, hks, hnz, hne]
    rw [hsum]
    have hterm2 : (∑ b : Fin d, (1 : Matrix (Fin d) (Fin d) R) a b *
        higmanBinomRight s A (kp1, b) (l, c)) = higmanBinomRight s A (kp1, a) (l, c) := by
      simpa [Matrix.mul_apply, Matrix.one_mul] using
        congrFun (congrFun (Matrix.one_mul (Matrix.of fun b c' =>
          higmanBinomRight s A (kp1, b) (l, c'))) a) c
    rw [hterm2]
    by_cases hls : l.val + 1 < s
    · have hterm1 : (∑ b : Fin d, (A ^ (k.val + 1)) a b *
          higmanBinomRight s A (z0, b) (l, c)) = 0 := by
        refine Finset.sum_eq_zero fun b _ => ?_
        simp [higmanBinomRight, hls, z0]
      rw [hterm1, zero_add]
      by_cases hkl : k = l
      · subst hkl
        simp [higmanBinomRight, hls, kp1, Matrix.one_apply]
      · have hne : kp1.val ≠ l.val + 1 := by
          intro h; apply hkl; exact Fin.ext (by dsimp [kp1] at h; omega)
        simp [higmanBinomRight, hls, hne, Matrix.one_apply, hkl]
    · have hkl : k ≠ l := by
        intro h; subst h; exact hls hks
      have hterm1 : (∑ b : Fin d, (A ^ (k.val + 1)) a b *
          higmanBinomRight s A (z0, b) (l, c)) = (A ^ (k.val + 1)) a c := by
        have h1 : (∑ b : Fin d, (A ^ (k.val + 1)) a b *
            (1 : Matrix (Fin d) (Fin d) R) b c) = (A ^ (k.val + 1)) a c := by
          simpa [Matrix.mul_apply, Matrix.mul_one] using
            congrFun (congrFun (Matrix.mul_one (A ^ (k.val + 1))) a) c
        rw [← h1]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp [higmanBinomRight, hls, z0]
      rw [hterm1]
      simp [higmanBinomRight, hls, kp1, Matrix.one_apply, hkl]
  · have hsum : (∑ j : Fin s, ∑ b : Fin d,
        higmanBinomRightInv s A (k, a) (j, b) * higmanBinomRight s A (j, b) (l, c)) =
        ∑ b : Fin d, (1 : Matrix (Fin d) (Fin d) R) a b * higmanBinomRight s A (z0, b) (l, c) := by
      rw [Finset.sum_eq_single z0]
      · refine Finset.sum_congr rfl fun b _ => ?_
        simp [higmanBinomRightInv, hks, z0]
      · intro j _ hj0
        refine Finset.sum_eq_zero fun b _ => ?_
        have hnz : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
        simp [higmanBinomRightInv, hks, hnz]
      · intro h0; exact absurd (Finset.mem_univ z0) h0
    rw [hsum]
    have hterm : (∑ b : Fin d, (1 : Matrix (Fin d) (Fin d) R) a b *
        higmanBinomRight s A (z0, b) (l, c)) = higmanBinomRight s A (z0, a) (l, c) := by
      simpa [Matrix.mul_apply, Matrix.one_mul] using
        congrFun (congrFun (Matrix.one_mul (Matrix.of fun b c' =>
          higmanBinomRight s A (z0, b) (l, c'))) a) c
    rw [hterm]
    by_cases hls : l.val + 1 < s
    · have hkl : k ≠ l := by intro h; subst h; exact hks hls
      simp [higmanBinomRight, hls, z0, Matrix.one_apply, hkl]
    · have hkl : k = l := Fin.ext (by omega)
      subst hkl
      simp [higmanBinomRight, hls, z0, Matrix.one_apply]

/-- Right-inverse identity `Q(A) * Q(A)⁻¹ = 1` over every ring `R` (`2 ≤ s`). -/
theorem mul_higmanBinomRightInv {R : Type*} [Ring R] {s d : ℕ} (hs : 2 ≤ s)
    (A : Matrix (Fin d) (Fin d) R) :
    higmanBinomRight s A * higmanBinomRightInv s A = 1 := by
  ext ⟨j, a⟩ ⟨m, c⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  let last : Fin s := ⟨s - 1, by omega⟩
  have hlast_not : ¬ (last.val + 1 < s) := by dsimp [last]; omega
  by_cases hj0 : j.val = 0
  · have hsum : (∑ k : Fin s, ∑ b : Fin d,
        higmanBinomRight s A (j, a) (k, b) * higmanBinomRightInv s A (k, b) (m, c)) =
        ∑ b : Fin d, (1 : Matrix (Fin d) (Fin d) R) a b *
          higmanBinomRightInv s A (last, b) (m, c) := by
      rw [Finset.sum_eq_single last]
      · refine Finset.sum_congr rfl fun b _ => ?_
        simp [higmanBinomRight, hlast_not, hj0]
      · intro k _ hkl
        refine Finset.sum_eq_zero fun b _ => ?_
        have hks : k.val + 1 < s := by
          by_contra h
          apply hkl
          exact Fin.ext (by dsimp [last]; omega)
        have h0ne : j.val ≠ k.val + 1 := by omega
        simp [higmanBinomRight, hks, h0ne]
      · intro hl; exact absurd (Finset.mem_univ last) hl
    rw [hsum]
    have hterm : (∑ b : Fin d, (1 : Matrix (Fin d) (Fin d) R) a b *
        higmanBinomRightInv s A (last, b) (m, c)) = higmanBinomRightInv s A (last, a) (m, c) := by
      simpa [Matrix.mul_apply, Matrix.one_mul] using
        congrFun (congrFun (Matrix.one_mul (Matrix.of fun b c' =>
          higmanBinomRightInv s A (last, b) (m, c'))) a) c
    rw [hterm]
    by_cases hm0 : m.val = 0
    · have hjm : j = m := Fin.ext (by omega)
      subst hjm
      simp [higmanBinomRightInv, hlast_not, hm0, Matrix.one_apply]
    · have hjm : j ≠ m := fun h => hm0 (by rw [← h]; exact hj0)
      simp [higmanBinomRightInv, hlast_not, hm0, Matrix.one_apply, hjm]
  · let jm1 : Fin s := ⟨j.val - 1, by omega⟩
    have hjm1_lt : jm1.val + 1 < s := by dsimp [jm1]; omega
    have hjm1_ne : jm1 ≠ last := by
      intro h; have := congrArg Fin.val h; dsimp [jm1, last] at this; omega
    have hsum : (∑ k : Fin s, ∑ b : Fin d,
        higmanBinomRight s A (j, a) (k, b) * higmanBinomRightInv s A (k, b) (m, c)) =
        (∑ b : Fin d, (1 : Matrix (Fin d) (Fin d) R) a b *
          higmanBinomRightInv s A (jm1, b) (m, c)) +
        (∑ b : Fin d, (-(A ^ j.val)) a b * higmanBinomRightInv s A (last, b) (m, c)) := by
      have hpair : ({jm1, last} : Finset (Fin s)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hpair]
      · rw [Finset.sum_pair hjm1_ne]
        congr 1
        · refine Finset.sum_congr rfl fun b _ => ?_
          have heq : j.val = jm1.val + 1 := by dsimp [jm1]; omega
          simp [higmanBinomRight, hjm1_lt, heq]
        · refine Finset.sum_congr rfl fun b _ => ?_
          simp [higmanBinomRight, hlast_not, hj0]
      · intro k _ hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        refine Finset.sum_eq_zero fun b _ => ?_
        have hks : k.val + 1 < s := by
          by_contra h; apply hk.2; exact Fin.ext (by dsimp [last]; omega)
        have hne : j.val ≠ k.val + 1 := by
          intro h; apply hk.1; exact Fin.ext (by dsimp [jm1]; omega)
        simp [higmanBinomRight, hks, hne]
    rw [hsum]
    have hterm1 : (∑ b : Fin d, (1 : Matrix (Fin d) (Fin d) R) a b *
        higmanBinomRightInv s A (jm1, b) (m, c)) = higmanBinomRightInv s A (jm1, a) (m, c) := by
      simpa [Matrix.mul_apply, Matrix.one_mul] using
        congrFun (congrFun (Matrix.one_mul (Matrix.of fun b c' =>
          higmanBinomRightInv s A (jm1, b) (m, c'))) a) c
    rw [hterm1]
    by_cases hm0 : m.val = 0
    · have hjm : j ≠ m := fun h => hj0 (by rw [h]; exact hm0)
      have hterm2 : (∑ b : Fin d, (-(A ^ j.val)) a b *
          higmanBinomRightInv s A (last, b) (m, c)) = (-(A ^ j.val)) a c := by
        have h1 : (∑ b : Fin d, (-(A ^ j.val)) a b * (1 : Matrix (Fin d) (Fin d) R) b c) =
            (-(A ^ j.val)) a c := by
          simpa [Matrix.mul_apply, Matrix.mul_one] using
            congrFun (congrFun (Matrix.mul_one (-(A ^ j.val))) a) c
        rw [← h1]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp [higmanBinomRightInv, hlast_not, hm0]
      rw [hterm2]
      have hexp : jm1.val + 1 = j.val := by dsimp [jm1]; omega
      simp [higmanBinomRightInv, hm0, hexp, Matrix.one_apply, hjm]
    · have hterm2 : (∑ b : Fin d, (-(A ^ j.val)) a b *
          higmanBinomRightInv s A (last, b) (m, c)) = 0 := by
        refine Finset.sum_eq_zero fun b _ => ?_
        simp [higmanBinomRightInv, hlast_not, hm0]
      rw [hterm2, add_zero]
      have hexp : jm1.val + 1 = j.val := by dsimp [jm1]; omega
      by_cases hjm : j = m
      · subst hjm
        simp [higmanBinomRightInv, hm0, hexp, Matrix.one_apply]
      · have hne : m.val ≠ jm1.val + 1 := by
          intro h; exact hjm (Fin.ext (by omega))
        simp [higmanBinomRightInv, hjm1_lt, hm0, hne, Matrix.one_apply, hjm]

/-- `higmanBinomRight s A` is invertible over every ring `R` (`2 ≤ s`). -/
theorem isUnit_higmanBinomRight {R : Type*} [Ring R] {s d : ℕ} (hs : 2 ≤ s)
    (A : Matrix (Fin d) (Fin d) R) :
    IsUnit (higmanBinomRight s A) :=
  ⟨⟨higmanBinomRight s A, higmanBinomRightInv s A,
    mul_higmanBinomRightInv hs A, higmanBinomRightInv_mul hs A⟩, rfl⟩

-- Intermediate product `P(A) * L(I_d, A)` for `Lemma 4.2`.
private theorem higmanBinomLeft_mul_eval {R : Type*} [Ring R] {s d : ℕ} (hs : 2 ≤ s)
    (A : Matrix (Fin d) (Fin d) R) (p q : Fin s × Fin d) :
    (higmanBinomLeft s A * linMatEval (higmanBinomMat R s) (Fin.cons 1 (fun _ => A))) p q =
      if q.1.val = 0 then
        if p.1.val + 1 = s then (A ^ s - A) p.2 q.2 else (A ^ (p.1.val + 1)) p.2 q.2
      else
        if p.1.val + 1 = q.1.val then (1 : Matrix (Fin d) (Fin d) R) p.2 q.2 else 0 := by
  rcases p with ⟨i, a⟩
  rcases q with ⟨k, c⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hk0 : k.val = 0
  · let z0 : Fin s := ⟨0, by omega⟩
    let last : Fin s := ⟨s - 1, by omega⟩
    have hz_ne : z0 ≠ last := by
      intro h; have := congrArg Fin.val h; dsimp [z0, last] at this; omega
    have hsum : (∑ j : Fin s, ∑ b : Fin d,
        higmanBinomLeft s A (i, a) (j, b) *
          linMatEval (higmanBinomMat R s) (Fin.cons 1 (fun _ => A)) (j, b) (k, c)) =
        (∑ b : Fin d, higmanBinomLeft s A (i, a) (z0, b) * A b c) +
        (∑ b : Fin d, higmanBinomLeft s A (i, a) (last, b) * (-A) b c) := by
      have hpair : ({z0, last} : Finset (Fin s)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hpair]
      · rw [Finset.sum_pair hz_ne]
        congr 1
        · refine Finset.sum_congr rfl fun b _ => ?_
          rw [higmanBinomMat_eval_one_apply hs]
          simp [z0, hk0]
        · refine Finset.sum_congr rfl fun b _ => ?_
          rw [higmanBinomMat_eval_one_apply hs]
          have h1 : last.val + 1 = s := by dsimp [last]; omega
          have h2 : last.val ≠ 0 := by dsimp [last]; omega
          have hs0 : s ≠ 0 := by omega
          simp [h1, h2, hs0, hk0]
      · intro j _ hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        refine Finset.sum_eq_zero fun b _ => ?_
        rw [higmanBinomMat_eval_one_apply hs]
        have h2 : j.val ≠ 0 := fun h => hj.1 (Fin.ext h)
        have h3 : j.val + 1 ≠ s := fun h => hj.2 (Fin.ext (by dsimp [last]; omega))
        simp [h2, h3, hk0]
    rw [hsum]
    have hterm1 : (∑ b : Fin d, higmanBinomLeft s A (i, a) (z0, b) * A b c) =
        (A ^ (i.val + 1)) a c := by
      have hmul : (A ^ i.val * A) a c = (A ^ (i.val + 1)) a c := by rw [pow_succ]
      have hzle : z0 ≤ i := Fin.le_def.mpr (by dsimp [z0]; omega)
      rw [← hmul, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp [higmanBinomLeft, hzle, z0]
    rw [hterm1]
    by_cases his : i.val + 1 = s
    · have hle : last ≤ i := Fin.le_def.mpr (by dsimp [last]; omega)
      have hsub : i.val - last.val = 0 := by dsimp [last]; omega
      have hterm2 : (∑ b : Fin d, higmanBinomLeft s A (i, a) (last, b) * (-A) b c) = (-A) a c := by
        have h1 : (∑ b : Fin d, (1 : Matrix (Fin d) (Fin d) R) a b * (-A) b c) = (-A) a c := by
          simpa [Matrix.mul_apply, Matrix.one_mul] using
            congrFun (congrFun (Matrix.one_mul (-A)) a) c
        rw [← h1]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp [higmanBinomLeft, hle, hsub]
      rw [hterm2]
      simp [hk0, his, sub_eq_add_neg]
    · have hnot : ¬ (last ≤ i) := by
        intro h; have := Fin.le_def.mp h; dsimp [last] at this; omega
      have hterm2 : (∑ b : Fin d, higmanBinomLeft s A (i, a) (last, b) * (-A) b c) = 0 := by
        refine Finset.sum_eq_zero fun b _ => ?_
        simp [higmanBinomLeft, hnot]
      rw [hterm2, add_zero]
      simp [hk0, his]
  · let km1 : Fin s := ⟨k.val - 1, by omega⟩
    have hkm1_ne : km1 ≠ k := by
      intro h; have := congrArg Fin.val h; dsimp [km1] at this; omega
    have hsum : (∑ j : Fin s, ∑ b : Fin d,
        higmanBinomLeft s A (i, a) (j, b) *
          linMatEval (higmanBinomMat R s) (Fin.cons 1 (fun _ => A)) (j, b) (k, c)) =
        (∑ b : Fin d, higmanBinomLeft s A (i, a) (km1, b) *
          (1 : Matrix (Fin d) (Fin d) R) b c) +
        (∑ b : Fin d, higmanBinomLeft s A (i, a) (k, b) * (-A) b c) := by
      have hpair : ({km1, k} : Finset (Fin s)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hpair]
      · rw [Finset.sum_pair hkm1_ne]
        congr 1
        · refine Finset.sum_congr rfl fun b _ => ?_
          rw [higmanBinomMat_eval_one_apply hs]
          have h1 : km1.val + 1 = k.val := by dsimp [km1]; omega
          have h2 : km1.val ≠ k.val := by dsimp [km1]; omega
          simp [h1, h2, hk0]
        · refine Finset.sum_congr rfl fun b _ => ?_
          rw [higmanBinomMat_eval_one_apply hs]
          have h2 : 1 ≤ k.val := by omega
          simp [h2, hk0]
      · intro j _ hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        refine Finset.sum_eq_zero fun b _ => ?_
        rw [higmanBinomMat_eval_one_apply hs]
        have h1 : j.val + 1 ≠ k.val := fun h => hj.1 (Fin.ext (by dsimp [km1]; omega))
        have h2 : j.val ≠ k.val := fun h => hj.2 (Fin.ext h)
        simp [h1, h2, hk0]
    rw [hsum]
    have hterm1 : (∑ b : Fin d, higmanBinomLeft s A (i, a) (km1, b) *
        (1 : Matrix (Fin d) (Fin d) R) b c) = higmanBinomLeft s A (i, a) (km1, c) := by
      simpa [Matrix.mul_apply, Matrix.mul_one] using
        congrFun (congrFun (Matrix.mul_one (Matrix.of fun a' b =>
          higmanBinomLeft s A (i, a') (km1, b))) a) c
    rw [hterm1]
    by_cases hik1 : i.val + 1 = k.val
    · have hle : km1 ≤ i := Fin.le_def.mpr (by dsimp [km1]; omega)
      have hsub : i.val - km1.val = 0 := by dsimp [km1]; omega
      have hnot : ¬ (k ≤ i) := by
        intro h; have := Fin.le_def.mp h; omega
      have hterm2 : (∑ b : Fin d, higmanBinomLeft s A (i, a) (k, b) * (-A) b c) = 0 := by
        refine Finset.sum_eq_zero fun b _ => ?_
        simp [higmanBinomLeft, hnot]
      rw [hterm2, add_zero]
      simp [higmanBinomLeft, hle, hsub, hk0, hik1]
    · by_cases hki : k ≤ i
      · have hki_val : k.val ≤ i.val := Fin.le_def.mp hki
        have hle_km1 : km1 ≤ i := Fin.le_def.mpr (by dsimp [km1]; omega)
        have hterm2 : (∑ b : Fin d, higmanBinomLeft s A (i, a) (k, b) * (-A) b c) =
            (A ^ (i.val - k.val) * (-A)) a c := by
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun b _ => ?_
          simp [higmanBinomLeft, hki]
        rw [hterm2]
        have hexp : i.val - km1.val = (i.val - k.val) + 1 := by dsimp [km1]; omega
        have hpow : A ^ (i.val - k.val) * (-A) = -(A ^ (i.val - km1.val)) := by
          rw [hexp, pow_succ, Matrix.mul_neg]
        rw [hpow]
        simp [higmanBinomLeft, hle_km1, hk0, hik1]
      · have hki_nval : ¬ (k.val ≤ i.val) := fun h => hki (Fin.le_def.mpr h)
        have hnot_km1 : ¬ (km1 ≤ i) := by
          intro h; have := Fin.le_def.mp h; dsimp [km1] at this; omega
        have hterm2 : (∑ b : Fin d, higmanBinomLeft s A (i, a) (k, b) * (-A) b c) = 0 := by
          refine Finset.sum_eq_zero fun b _ => ?_
          simp [higmanBinomLeft, hki]
        rw [hterm2, add_zero]
        simp [higmanBinomLeft, hnot_km1, hk0, hik1]

/-- **Exact Closed-Form Block Elimination Identity (`Lemma 4.2`):** over every ring `R`, every
`s ≥ 2`, and every `A ∈ Mat_{d,d}(R)`,
`P(A) * L(I_d, A) * Q(A) = diag(I_d, …, I_d, A^s - A)`. -/
theorem higmanBinomMat_elimination {R : Type*} [Ring R] {s d : ℕ} (hs : 2 ≤ s)
    (A : Matrix (Fin d) (Fin d) R) :
    higmanBinomLeft s A *
        linMatEval (higmanBinomMat R s) (Fin.cons 1 (fun _ => A)) *
        higmanBinomRight s A =
      higmanNormalForm s d (A ^ s - A) := by
  ext ⟨i, a⟩ ⟨k, c⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hks : k.val + 1 < s
  · let kp1 : Fin s := ⟨k.val + 1, hks⟩
    have hsum : (∑ j : Fin s, ∑ b : Fin d,
        (higmanBinomLeft s A * linMatEval (higmanBinomMat R s) (Fin.cons 1 (fun _ => A)))
          (i, a) (j, b) *
        higmanBinomRight s A (j, b) (k, c)) =
        ∑ b : Fin d,
          (higmanBinomLeft s A * linMatEval (higmanBinomMat R s) (Fin.cons 1 (fun _ => A)))
            (i, a) (kp1, b) *
          (1 : Matrix (Fin d) (Fin d) R) b c := by
      rw [Finset.sum_eq_single kp1]
      · refine Finset.sum_congr rfl fun b _ => ?_
        simp [higmanBinomRight, hks, kp1]
      · intro j _ hjk
        refine Finset.sum_eq_zero fun b _ => ?_
        have hne : j.val ≠ k.val + 1 := fun h => hjk (Fin.ext h)
        simp [higmanBinomRight, hks, hne]
      · intro hkp; exact absurd (Finset.mem_univ kp1) hkp
    rw [hsum]
    have hterm : (∑ b : Fin d,
        (higmanBinomLeft s A * linMatEval (higmanBinomMat R s) (Fin.cons 1 (fun _ => A)))
          (i, a) (kp1, b) *
        (1 : Matrix (Fin d) (Fin d) R) b c) =
        (higmanBinomLeft s A * linMatEval (higmanBinomMat R s) (Fin.cons 1 (fun _ => A)))
          (i, a) (kp1, c) := by
      simpa [Matrix.mul_apply, Matrix.mul_one] using
        congrFun (congrFun (Matrix.mul_one (Matrix.of fun a' b =>
          (higmanBinomLeft s A * linMatEval (higmanBinomMat R s) (Fin.cons 1 (fun _ => A)))
            (i, a') (kp1, b))) a) c
    rw [hterm, higmanBinomLeft_mul_eval hs]
    have hkp1_nz : kp1.val ≠ 0 := by dsimp [kp1]; omega
    by_cases hik : i = k
    · subst hik
      have hne_s : i.val + 1 ≠ s := by omega
      simp [kp1, higmanNormalForm, hne_s]
    · have hne : i.val + 1 ≠ kp1.val := by
        intro h; exact hik (Fin.ext (by dsimp [kp1] at h; omega))
      simp [hkp1_nz, hne, higmanNormalForm, hik]
  · let z0 : Fin s := ⟨0, by omega⟩
    have hks_eq : k.val + 1 = s := by omega
    by_cases his : i.val + 1 < s
    · let ip1 : Fin s := ⟨i.val + 1, his⟩
      have hip1_ne : ip1 ≠ z0 := by
        intro h; have := congrArg Fin.val h; dsimp [ip1, z0] at this; omega
      have hsum : (∑ j : Fin s, ∑ b : Fin d,
          (higmanBinomLeft s A * linMatEval (higmanBinomMat R s) (Fin.cons 1 (fun _ => A)))
            (i, a) (j, b) *
          higmanBinomRight s A (j, b) (k, c)) =
          (∑ b : Fin d, (A ^ (i.val + 1)) a b * (1 : Matrix (Fin d) (Fin d) R) b c) +
          (∑ b : Fin d, (1 : Matrix (Fin d) (Fin d) R) a b * (-(A ^ ip1.val)) b c) := by
        have hpair : ({z0, ip1} : Finset (Fin s)) ⊆ Finset.univ := Finset.subset_univ _
        rw [← Finset.sum_subset hpair]
        · rw [Finset.sum_pair hip1_ne.symm]
          congr 1
          · refine Finset.sum_congr rfl fun b _ => ?_
            rw [higmanBinomLeft_mul_eval hs]
            have hne_s : i.val + 1 ≠ s := by omega
            simp [z0, hne_s, higmanBinomRight, hks]
          · refine Finset.sum_congr rfl fun b _ => ?_
            rw [higmanBinomLeft_mul_eval hs]
            simp [ip1, higmanBinomRight, hks]
        · intro j _ hj
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          refine Finset.sum_eq_zero fun b _ => ?_
          rw [higmanBinomLeft_mul_eval hs]
          have hnz : j.val ≠ 0 := fun h => hj.1 (Fin.ext h)
          have hne : i.val + 1 ≠ j.val := fun h => hj.2 (Fin.ext h.symm)
          simp [hnz, hne]
      rw [hsum]
      have h1 : (∑ b : Fin d, (A ^ (i.val + 1)) a b * (1 : Matrix (Fin d) (Fin d) R) b c) =
          (A ^ (i.val + 1)) a c := by
        simpa [Matrix.mul_apply, Matrix.mul_one] using
          congrFun (congrFun (Matrix.mul_one (A ^ (i.val + 1))) a) c
      have h2 : (∑ b : Fin d, (1 : Matrix (Fin d) (Fin d) R) a b * (-(A ^ ip1.val)) b c) =
          (-(A ^ (i.val + 1))) a c := by
        have h := congrFun (congrFun (Matrix.one_mul (-(A ^ ip1.val))) a) c
        simpa [Matrix.mul_apply, Matrix.one_mul, ip1] using h
      have hik : i ≠ k := by intro h; subst h; exact hks his
      rw [h1, h2]
      simp [higmanNormalForm, hik]
    · have his_eq : i.val + 1 = s := by omega
      have hik : i = k := Fin.ext (by omega)
      have hsum : (∑ j : Fin s, ∑ b : Fin d,
          (higmanBinomLeft s A * linMatEval (higmanBinomMat R s) (Fin.cons 1 (fun _ => A)))
            (i, a) (j, b) *
          higmanBinomRight s A (j, b) (k, c)) =
          ∑ b : Fin d, (A ^ s - A) a b * (1 : Matrix (Fin d) (Fin d) R) b c := by
        rw [Finset.sum_eq_single z0]
        · refine Finset.sum_congr rfl fun b _ => ?_
          rw [higmanBinomLeft_mul_eval hs]
          simp [z0, his_eq, higmanBinomRight, hks]
        · intro j _ hj0
          refine Finset.sum_eq_zero fun b _ => ?_
          rw [higmanBinomLeft_mul_eval hs]
          have hnz : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
          have hne : i.val + 1 ≠ j.val := by omega
          simp [hnz, hne]
        · intro h0; exact absurd (Finset.mem_univ z0) h0
      rw [hsum]
      have h1 : (∑ b : Fin d, (A ^ s - A) a b * (1 : Matrix (Fin d) (Fin d) R) b c) =
          (A ^ s - A) a c := by
        simpa [Matrix.mul_apply, Matrix.mul_one] using
          congrFun (congrFun (Matrix.mul_one (A ^ s - A)) a) c
      rw [h1]
      simp [higmanNormalForm, hik, hks_eq]

/-- **Lemma 4.2 (Derksen–Makam 2020):** For every `s ≥ 2` and every commutative ring `K`,
`higmanBinomMat K s` is a universal Higman linearization of `T_1^s - T_1`. -/
theorem higmanBinomMat_isHigmanLinearization {K : Type*} [CommRing K] {s : ℕ} (hs : 2 ≤ s) :
    IsHigmanLinearization (higmanBinomMat K s) (binomPoly K s) := by
  intro d A
  refine ⟨higmanBinomLeft s (A 0), higmanBinomRight s (A 0),
    isUnit_higmanBinomLeft s (A 0), isUnit_higmanBinomRight hs (A 0), ?_⟩
  dsimp only
  rw [ncEval_binomPoly]
  have hA : A = fun _ : Fin 1 => A 0 := by
    funext j
    fin_cases j
    rfl
  rw [hA]
  exact higmanBinomMat_elimination hs (A 0)

/-- Exact rank identity of **Lemma 4.2** over every field `K`:
`rank(L(I_d, A)) = d * (s - 1) + rank(A^s - A)`. -/
theorem lemma_4_2_rank {K : Type*} [Field K] {s d : ℕ} (hs : 2 ≤ s)
    (A : Matrix (Fin d) (Fin d) K) :
    (linMatEval (higmanBinomMat K s) (Fin.cons 1 (fun _ => A))).rank =
      d * (s - 1) + (A ^ s - A).rank := by
  have h := (higmanBinomMat_isHigmanLinearization (K := K) hs d).rank_eval_one (by omega)
    (fun _ => A)
  simpa [ncEval_binomPoly] using h

/-- Exact rank identity for the padded matrix `D_{s,r}(I_d, A) = padLinMat (higmanBinomMat K s) r`
at `(I_d, A)`: `rank(D_{s,r}(I_d, A)) = d * (s + r - 1) + rank(A^s - A)`. -/
theorem rank_pad_higmanBinomMat_eval_one {K : Type*} [Field K] {s r d : ℕ} (hs : 2 ≤ s)
    (A : Matrix (Fin d) (Fin d) K) :
    (linMatEval (padLinMat (higmanBinomMat K s) r) (Fin.cons 1 (fun _ => A))).rank =
      d * (s + r - 1) + (A ^ s - A).rank := by
  rw [rank_padLinMatEval, Fin.cons_zero, lemma_4_2_rank hs]
  have h1 : (1 : Matrix (Fin d) (Fin d) K).rank = d := by
    have h := (matrix_rank_eq_card_iff_det_ne_zero (1 : Matrix (Fin d) (Fin d) K)).mpr
      (by rw [Matrix.det_one]; exact one_ne_zero)
    simp only [Fintype.card_fin] at h
    exact h
  rw [h1]
  have hsub : s + r - 1 = (s - 1) + r := by omega
  rw [hsub]
  ring

/-- At `t_0 = 0, t_1 = I_d`, the unpadded Higman matrix `L(0, I_d)` is an involution
(`L(0, I_d) * L(0, I_d) = 1`) over every ring `R` (`2 ≤ s`). -/
theorem higmanBinomMat_eval_zero_one_sq {R : Type*} [Ring R] {s d : ℕ} (hs : 2 ≤ s) :
    linMatEval (higmanBinomMat R s) (Fin.cons 0 (fun _ => (1 : Matrix (Fin d) (Fin d) R))) *
      linMatEval (higmanBinomMat R s) (Fin.cons 0 (fun _ => (1 : Matrix (Fin d) (Fin d) R))) =
      1 := by
  let M := linMatEval (higmanBinomMat R s) (Fin.cons 0 (fun _ => (1 : Matrix (Fin d) (Fin d) R)))
  have hM : ∀ (i k : Fin s) (a c : Fin d), M (i, a) (k, c) =
      (if i.val = 0 ∧ k.val = 0 then (1 : Matrix (Fin d) (Fin d) R) a c
       else if (i.val = k.val ∧ 1 ≤ i.val) ∨ (i.val + 1 = s ∧ k.val = 0) then
         (-(1 : Matrix (Fin d) (Fin d) R)) a c
       else 0) := by
    intro i k a c
    simp only [M, linMatEval, Fin.sum_univ_two, Matrix.add_apply, Matrix.kroneckerMap_apply,
      higmanBinomMat, Matrix.of_apply, Fin.cons_zero, Matrix.zero_apply,
      mul_zero, zero_add]
    split_ifs <;> simp
  ext ⟨i, a⟩ ⟨k, c⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  change (∑ j : Fin s, ∑ b : Fin d, M (i, a) (j, b) * M (j, b) (k, c)) = _
  let z0 : Fin s := ⟨0, by omega⟩
  by_cases hi0 : i.val = 0
  · have hsum : (∑ j : Fin s, ∑ b : Fin d, M (i, a) (j, b) * M (j, b) (k, c)) =
        ∑ b : Fin d, (1 : Matrix (Fin d) (Fin d) R) a b * M (z0, b) (k, c) := by
      rw [Finset.sum_eq_single z0]
      · refine Finset.sum_congr rfl fun b _ => ?_
        rw [hM]; simp [hi0, z0]
      · intro j _ hj0
        refine Finset.sum_eq_zero fun b _ => ?_
        have hnz : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
        rw [hM]; simp [hi0, hnz]
      · intro h0; exact absurd (Finset.mem_univ z0) h0
    rw [hsum]
    have h1 : (∑ b : Fin d, (1 : Matrix (Fin d) (Fin d) R) a b * M (z0, b) (k, c)) =
        M (z0, a) (k, c) := by
      simpa [Matrix.mul_apply, Matrix.one_mul] using
        congrFun (congrFun (Matrix.one_mul (Matrix.of fun b c' => M (z0, b) (k, c'))) a) c
    rw [h1, hM]
    by_cases hik : i = k
    · subst hik; simp [z0, hi0, Matrix.one_apply]
    · have hk_nz : k.val ≠ 0 := fun h => hik (Fin.ext (by omega))
      simp [z0, hk_nz, hik]
  · by_cases his : i.val + 1 = s
    · have hi_ne : i ≠ z0 := fun h => hi0 (by rw [h])
      have hsum : (∑ j : Fin s, ∑ b : Fin d, M (i, a) (j, b) * M (j, b) (k, c)) =
          (∑ b : Fin d, (-(1 : Matrix (Fin d) (Fin d) R)) a b * M (z0, b) (k, c)) +
          (∑ b : Fin d, (-(1 : Matrix (Fin d) (Fin d) R)) a b * M (i, b) (k, c)) := by
        have hpair : ({z0, i} : Finset (Fin s)) ⊆ Finset.univ := Finset.subset_univ _
        rw [← Finset.sum_subset hpair]
        · rw [Finset.sum_pair hi_ne.symm]
          congr 1
          · refine Finset.sum_congr rfl fun b _ => ?_
            rw [hM]; simp [hi0, his, z0]
          · refine Finset.sum_congr rfl fun b _ => ?_
            have hge : 1 ≤ i.val := by omega
            rw [hM]; simp [hi0, hge]
        · intro j _ hj
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          refine Finset.sum_eq_zero fun b _ => ?_
          have hnz : j.val ≠ 0 := fun h => hj.1 (Fin.ext h)
          have hne : i.val ≠ j.val := fun h => hj.2 (Fin.ext h.symm)
          rw [hM]; simp [hi0, hnz, hne]
      rw [hsum]
      have h1 : (∑ b : Fin d, (-(1 : Matrix (Fin d) (Fin d) R)) a b * M (z0, b) (k, c)) =
          -M (z0, a) (k, c) := by
        simpa [Matrix.mul_apply, Matrix.neg_mul, Matrix.one_mul] using
          congrFun (congrFun (Matrix.neg_mul (1 : Matrix (Fin d) (Fin d) R)
            (Matrix.of fun b c' => M (z0, b) (k, c'))) a) c
      have h2 : (∑ b : Fin d, (-(1 : Matrix (Fin d) (Fin d) R)) a b * M (i, b) (k, c)) =
          -M (i, a) (k, c) := by
        simpa [Matrix.mul_apply, Matrix.neg_mul, Matrix.one_mul] using
          congrFun (congrFun (Matrix.neg_mul (1 : Matrix (Fin d) (Fin d) R)
            (Matrix.of fun b c' => M (i, b) (k, c'))) a) c
      rw [h1, h2, hM, hM]
      by_cases hk0 : k.val = 0
      · have hik : i ≠ k := fun h => hi0 (by rw [h]; exact hk0)
        simp [z0, hi0, his, hk0, Matrix.one_apply, hik]
      · by_cases hik : i = k
        · subst hik
          have hge : 1 ≤ i.val := by omega
          simp [z0, hi0, hge, Matrix.one_apply]
        · have hne : i.val ≠ k.val := fun h => hik (Fin.ext h)
          simp [z0, hi0, hk0, hne, hik]
    · have hsum : (∑ j : Fin s, ∑ b : Fin d, M (i, a) (j, b) * M (j, b) (k, c)) =
          ∑ b : Fin d, (-(1 : Matrix (Fin d) (Fin d) R)) a b * M (i, b) (k, c) := by
        rw [Finset.sum_eq_single i]
        · refine Finset.sum_congr rfl fun b _ => ?_
          have hge : 1 ≤ i.val := by omega
          rw [hM]; simp [hi0, hge]
        · intro j _ hji
          refine Finset.sum_eq_zero fun b _ => ?_
          have hne : i.val ≠ j.val := fun h => hji (Fin.ext h.symm)
          rw [hM]; simp [hi0, his, hne]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hsum]
      have h2 : (∑ b : Fin d, (-(1 : Matrix (Fin d) (Fin d) R)) a b * M (i, b) (k, c)) =
          -M (i, a) (k, c) := by
        simpa [Matrix.mul_apply, Matrix.neg_mul, Matrix.one_mul] using
          congrFun (congrFun (Matrix.neg_mul (1 : Matrix (Fin d) (Fin d) R)
            (Matrix.of fun b c' => M (i, b) (k, c'))) a) c
      rw [h2, hM]
      by_cases hik : i = k
      · subst hik
        have hge : 1 ≤ i.val := by omega
        simp [hi0, hge, Matrix.one_apply]
      · have hne : i.val ≠ k.val := fun h => hik (Fin.ext h)
        simp [hi0, his, hne, hik]

/-- **Uniform `r = 0` Boundary Counterexample:** Without the `r ≥ 1` padding block `t_0`, the
`s × s` Higman linear matrix `higmanBinomMat K s` (`s ≥ 2`) ALWAYS achieves full blow-up rank
`s * d` (via `t_0 = 0, t_1 = I_d`), so `d ∣ rk(L^{d,d})` holds for EVERY field `K` and EVERY `d`. -/
theorem higmanBinomMat_r_zero_regular {K : Type*} [Field K] {s d : ℕ} (hs : 2 ≤ s) :
    linMatBlowupRank (higmanBinomMat K s) d d = s * d ∧
    SatisfiesRegularityAt (subspaceOfLinMat (higmanBinomMat K s)) d := by
  apply prop32_requires_r_pos
  refine ⟨fun _ => 1, ?_⟩
  have hsq := higmanBinomMat_eval_zero_one_sq (R := K) (d := d) hs
  have hdet : (linMatEval (higmanBinomMat K s)
      (Fin.cons 0 (fun _ => (1 : Matrix (Fin d) (Fin d) K)))).det *
      (linMatEval (higmanBinomMat K s)
        (Fin.cons 0 (fun _ => (1 : Matrix (Fin d) (Fin d) K)))).det = 1 := by
    rw [← Matrix.det_mul, hsq, Matrix.det_one]
  exact isUnit_iff_exists_inv.mpr ⟨_, hdet⟩

/-! ## Section 2: Non-Vanishing of `ev_d(T_1^s - T_1)` via `E_{0, d-1}` -/

/-- The nilpotent `d × d` matrix unit `E_{0, d-1}` (for `2 ≤ d`) with `1` in position `(0, d - 1)`
and `0` elsewhere (Lemma 4.1). -/
def nilpWitnessMat (R : Type*) [Semiring R] (d : ℕ) : Matrix (Fin d) (Fin d) R :=
  Matrix.of fun i j => if i.val = 0 ∧ j.val = d - 1 then 1 else 0

/-- For every `d ≥ 2`, `E_{0, d-1}^2 = 0`. -/
theorem nilpWitnessMat_sq {R : Type*} [Semiring R] {d : ℕ} (hd : 2 ≤ d) :
    nilpWitnessMat R d ^ 2 = 0 := by
  rw [sq]
  ext i j
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  simp only [nilpWitnessMat, Matrix.of_apply]
  by_cases h1 : k.val = d - 1
  · have h2 : d - 1 ≠ 0 := by omega
    simp [h1, h2]
  · simp [h1]

/-- For every `d ≥ 2` and `s ≥ 2`, `E_{0, d-1}^s = 0`. -/
theorem nilpWitnessMat_pow_eq_zero {R : Type*} [Semiring R] {d s : ℕ}
    (hd : 2 ≤ d) (hs : 2 ≤ s) :
    nilpWitnessMat R d ^ s = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hs
  rw [pow_add, nilpWitnessMat_sq hd, mul_zero]

/-- For every nontrivial ring `R`, `d ≥ 2`, and `s ≥ 2`, `E_{0, d-1}^s - E_{0, d-1} ≠ 0`, certifying
that `ev_d(T_1^s - T_1) ≠ 0`. -/
theorem binom_eval_nilpWitnessMat_ne_zero {R : Type*} [Ring R] [Nontrivial R] {d s : ℕ}
    (hd : 2 ≤ d) (hs : 2 ≤ s) :
    nilpWitnessMat R d ^ s - nilpWitnessMat R d ≠ 0 := by
  rw [nilpWitnessMat_pow_eq_zero hd hs, zero_sub]
  intro h
  have h0 := congrFun (congrFun h ⟨0, by omega⟩) ⟨d - 1, by omega⟩
  simp only [Matrix.neg_apply, nilpWitnessMat, Matrix.of_apply, Matrix.zero_apply,
    and_self, ↓reduceIte] at h0
  exact neg_ne_zero.mpr (one_ne_zero (α := R)) h0

/-- Non-vanishing of the `FreeAlgebra` evaluation `ncEval 1 d (binomPoly K s) ≠ 0` for all
nontrivial commutative rings `K`, `d ≥ 2`, and `s ≥ 2`. -/
theorem ncEval_binomPoly_ne_zero {K : Type*} [CommRing K] [Nontrivial K] {d s : ℕ}
    (hd : 2 ≤ d) (hs : 2 ≤ s) :
    ncEval 1 d (binomPoly K s) ≠ 0 := by
  intro h
  have hval := congrFun h (fun _ => nilpWitnessMat K d)
  rw [ncEval_binomPoly] at hval
  exact binom_eval_nilpWitnessMat_ne_zero hd hs hval

/-! ## Section 3: Sharp Partition Repair `M(d) = lcm(d, lcm(1, …, ⌊d/2⌋))` -/

/-- Least common multiple `lcm(1, 2, …, n)` of all positive integers up to `n`. -/
def lcmUpTo : ℕ → ℕ
  | 0 => 1
  | n + 1 => Nat.lcm (lcmUpTo n) (n + 1)

/-- `lcmUpTo n` is always strictly positive. -/
theorem lcmUpTo_pos (n : ℕ) : 0 < lcmUpTo n := by
  induction n with
  | zero => decide
  | succ k ih =>
      unfold lcmUpTo
      exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero (Nat.ne_of_gt ih) (Nat.succ_ne_zero k))

/-- Every integer `k` with `1 ≤ k ≤ n` divides `lcmUpTo n`. -/
theorem dvd_lcmUpTo {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) : k ∣ lcmUpTo n := by
  induction n with
  | zero => omega
  | succ m ih =>
      unfold lcmUpTo
      by_cases hkm : k ≤ m
      · exact dvd_trans (ih hkm) (Nat.dvd_lcm_left _ _)
      · have hkeq : k = m + 1 := by omega
        rw [hkeq]
        exact Nat.dvd_lcm_right _ _

/-- The repaired Derksen–Makam exponent `M(d) := lcm(d, lcm(1, …, ⌊d/2⌋))`.
It equals `d` precisely for `d ∈ {2, 3, 4, 6}` and repairs every `d ∈ {5} ∪ {d ≥ 7}` by
guaranteeing that every partition of `d` has a part dividing `M(d)`. -/
def partitionLcm (d : ℕ) : ℕ :=
  Nat.lcm d (lcmUpTo (d / 2))

/-- `partitionLcm d` is strictly positive for all `d ≥ 1`. -/
theorem partitionLcm_pos {d : ℕ} (hd : 1 ≤ d) : 0 < partitionLcm d := by
  unfold partitionLcm
  exact Nat.pos_of_ne_zero
    (Nat.lcm_ne_zero (by omega) (Nat.ne_of_gt (lcmUpTo_pos (d / 2))))

/-- `d` always divides `partitionLcm d`. -/
theorem dvd_partitionLcm_self (d : ℕ) : d ∣ partitionLcm d :=
  Nat.dvd_lcm_left d (lcmUpTo (d / 2))

/-- Every positive integer `k ≤ d / 2` divides `partitionLcm d`. -/
theorem dvd_partitionLcm_of_le_half {d k : ℕ} (hk1 : 1 ≤ k) (hkh : k ≤ d / 2) :
    k ∣ partitionLcm d :=
  dvd_trans (dvd_lcmUpTo hk1 hkh) (Nat.dvd_lcm_right d (lcmUpTo (d / 2)))

/-- Exact values of `partitionLcm d` for `d = 2, …, 10`. -/
theorem partitionLcm_small :
    partitionLcm 2 = 2 ∧ partitionLcm 3 = 3 ∧ partitionLcm 4 = 4 ∧
    partitionLcm 5 = 10 ∧ partitionLcm 6 = 6 ∧ partitionLcm 7 = 42 ∧
    partitionLcm 8 = 24 ∧ partitionLcm 9 = 36 ∧ partitionLcm 10 = 60 := by
  decide

/-- Predicate asserting that every positive integer partition of `d` contains at least one part
dividing `m`. -/
def HasDividingPart (d m : ℕ) : Prop :=
  ∀ P : List ℕ, (∀ k ∈ P, 1 ≤ k) → P.sum = d → ∃ k ∈ P, k ∣ m

/-- **Partition-Divisibility Theorem:** For every `d ≥ 2`, every positive integer partition of `d`
either equals `[d]` or has a part `≤ d / 2`, and therefore contains a part dividing
`partitionLcm d`. -/
theorem partitionLcm_hits_every_partition {d : ℕ} (hd : 2 ≤ d) :
    HasDividingPart d (partitionLcm d) := by
  intro P hpos hsum
  cases P with
  | nil =>
      simp at hsum
      omega
  | cons a t =>
      cases t with
      | nil =>
          simp at hsum
          refine ⟨a, List.mem_cons_self, ?_⟩
          rw [hsum]
          exact dvd_partitionLcm_self d
      | cons b rest =>
          have ha : 1 ≤ a := hpos a List.mem_cons_self
          have hb : 1 ≤ b := hpos b (List.mem_cons_of_mem a List.mem_cons_self)
          have hsum_ab : a + b ≤ d := by
            simp only [List.sum_cons] at hsum
            omega
          by_cases hab : a ≤ b
          · refine ⟨a, List.mem_cons_self, dvd_partitionLcm_of_le_half ha (by omega)⟩
          · refine ⟨b, List.mem_cons_of_mem a List.mem_cons_self,
              dvd_partitionLcm_of_le_half hb (by omega)⟩

-- Auxiliary: every polynomial of degree `≥ 1` over a field has an irreducible divisor.
private theorem exists_irred_dvd_of_natDegree_pos {K : Type*} [Field K] :
    ∀ n : ℕ, ∀ f : K[X], f.natDegree = n → 1 ≤ n →
      ∃ p : K[X], Irreducible p ∧ p ∣ f ∧ 1 ≤ p.natDegree ∧ p.natDegree ≤ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro f hdeg hn1
      have hf0 : f ≠ 0 := by
        intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg; omega
      by_cases hirr : Irreducible f
      · exact ⟨f, hirr, dvd_refl f, by omega, by omega⟩
      · have hnotu : ¬ IsUnit f := by
          intro hu
          have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
          omega
        rw [irreducible_iff] at hirr
        push Not at hirr
        obtain ⟨a, b, hfab, hna, hnb⟩ := hirr hnotu
        have ha0 : a ≠ 0 := fun h0 => hf0 (by rw [hfab, h0, zero_mul])
        have hb0 : b ≠ 0 := fun h0 => hf0 (by rw [hfab, h0, mul_zero])
        have hadeg : 1 ≤ a.natDegree := by
          by_contra h0
          have ha_eq : a.natDegree = 0 := by omega
          apply hna
          rw [Polynomial.eq_C_of_natDegree_eq_zero ha_eq]
          have hc0 : a.coeff 0 ≠ 0 := by
            intro hc
            apply ha0
            rw [Polynomial.eq_C_of_natDegree_eq_zero ha_eq, hc, map_zero]
          exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0)
        have hbdeg : 1 ≤ b.natDegree := by
          by_contra h0
          have hb_eq : b.natDegree = 0 := by omega
          apply hnb
          rw [Polynomial.eq_C_of_natDegree_eq_zero hb_eq]
          have hc0 : b.coeff 0 ≠ 0 := by
            intro hc
            apply hb0
            rw [Polynomial.eq_C_of_natDegree_eq_zero hb_eq, hc, map_zero]
          exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0)
        have hadd : a.natDegree + b.natDegree = n := by
          rw [← hdeg, hfab, Polynomial.natDegree_mul ha0 hb0]
        obtain ⟨p, hpirr, hpa, hp1, hple⟩ := ih a.natDegree (by omega) a rfl hadeg
        exact ⟨p, hpirr, dvd_trans hpa ⟨b, hfab⟩, hp1, by omega⟩

/-- Every nonzero polynomial `f ∈ K[X]` of degree `n ≥ 1` factors into a list of irreducible
polynomials whose degrees are `≥ 1` and sum to `n`. -/
theorem exists_irred_factor_list {K : Type*} [Field K] :
    ∀ n : ℕ, ∀ f : K[X], f.natDegree = n → 1 ≤ n →
      ∃ ps : List K[X],
        (∀ p ∈ ps, Irreducible p ∧ p ∣ f ∧ 1 ≤ p.natDegree) ∧
        (ps.map Polynomial.natDegree).sum = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro f hdeg hn1
      obtain ⟨p, hpirr, hpdvd, hp1, hple⟩ := exists_irred_dvd_of_natDegree_pos n f hdeg hn1
      obtain ⟨q, hfq⟩ := hpdvd
      have hf0 : f ≠ 0 := by
        intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg; omega
      have hp0 : p ≠ 0 := hpirr.ne_zero
      have hq0 : q ≠ 0 := fun h0 => hf0 (by rw [hfq, h0, mul_zero])
      have hadd : p.natDegree + q.natDegree = n := by
        rw [← hdeg, hfq, Polynomial.natDegree_mul hp0 hq0]
      by_cases hqdeg : q.natDegree = 0
      · refine ⟨[p], ?_, ?_⟩
        · intro r hr
          simp only [List.mem_singleton] at hr
          subst hr
          exact ⟨hpirr, ⟨q, hfq⟩, hp1⟩
        · simp; omega
      · obtain ⟨ps, hps_mem, hps_sum⟩ := ih q.natDegree (by omega) q rfl (by omega)
        refine ⟨p :: ps, ?_, ?_⟩
        · intro r hr
          simp only [List.mem_cons] at hr
          rcases hr with rfl | hr
          · exact ⟨hpirr, ⟨q, hfq⟩, hp1⟩
          · obtain ⟨hrirr, hrq, hr1⟩ := hps_mem r hr
            exact ⟨hrirr, dvd_trans hrq ⟨p, by rw [hfq, mul_comm]⟩, hr1⟩
        · simp [hps_sum]; omega

/-- For any exponent `m` satisfying `HasDividingPart d m` (`d ≥ 1`), every polynomial `f ∈ K[X]`
of degree `d` admits an irreducible factor `p ∣ f` with `p.natDegree ∣ m`. -/
theorem exists_irred_dvd_of_hasDividingPart {K : Type*} [Field K] {d m : ℕ}
    (hd : 1 ≤ d) (hpart : HasDividingPart d m) {f : K[X]} (hdeg : f.natDegree = d) :
    ∃ p : K[X], Irreducible p ∧ p ∣ f ∧ p.natDegree ∣ m := by
  obtain ⟨ps, hps_mem, hps_sum⟩ := exists_irred_factor_list d f hdeg hd
  have hpos : ∀ k ∈ ps.map Polynomial.natDegree, 1 ≤ k := by
    intro k hk
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hk
    exact (hps_mem p hp).2.2
  obtain ⟨k, hk_mem, hk_dvd⟩ := hpart (ps.map Polynomial.natDegree) hpos hps_sum
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hk_mem
  exact ⟨p, (hps_mem p hp).1, (hps_mem p hp).2.1, hk_dvd⟩

/-- Every polynomial `f ∈ K[X]` of degree `d ≥ 2` admits an irreducible factor `p ∣ f` whose
degree divides `partitionLcm d`. -/
theorem exists_irred_dvd_degree_dvd_partitionLcm {K : Type*} [Field K] {d : ℕ} (hd : 2 ≤ d)
    {f : K[X]} (hdeg : f.natDegree = d) :
    ∃ p : K[X], Irreducible p ∧ p ∣ f ∧ p.natDegree ∣ partitionLcm d :=
  exists_irred_dvd_of_hasDividingPart (by omega) (partitionLcm_hits_every_partition hd) hdeg

/-! ## Section 4: Finite-Field Frobenius Singularity, Repaired `Lemma 4.1`, and Repaired `Theorem 1.4` -/

-- Auxiliary: eigenvector powers `(M ^ k) *ᵥ v = (α ^ k) • v`.
private theorem matrix_pow_mulVec_of_eigenvector {L : Type*} [CommRing L] {d : ℕ}
    (M : Matrix (Fin d) (Fin d) L) (α : L) (v : Fin d → L)
    (hv : M.mulVec v = α • v) :
    ∀ k : ℕ, (M ^ k).mulVec v = (α ^ k) • v := by
  intro k
  induction k with
  | zero => simp [Matrix.one_mulVec]
  | succ n ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv, smul_smul, mul_comm,
        ← pow_succ']

-- Auxiliary: if a matrix `M` over a field has determinant `0`, it has a nonzero kernel vector.
private theorem exists_ne_zero_mulVec_eq_zero_of_det_eq_zero {L : Type*} [Field L] {d : ℕ}
    (M : Matrix (Fin d) (Fin d) L) (hdet : M.det = 0) :
    ∃ v : Fin d → L, v ≠ 0 ∧ M.mulVec v = 0 := by
  have hlt : M.rank < Fintype.card (Fin d) :=
    (matrix_rank_lt_card_iff_det_eq_zero M).mpr hdet
  have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_pi] at hrn
  have hrank : M.rank = Module.finrank L (LinearMap.range M.mulVecLin) := rfl
  have hker_pos : 0 < Module.finrank L (LinearMap.ker M.mulVecLin) := by omega
  have hker_ne : LinearMap.ker M.mulVecLin ≠ ⊥ := fun hbot => by
    rw [hbot, finrank_bot] at hker_pos
    omega
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  exact ⟨v, hv_ne, hv_mem⟩

-- Auxiliary: `(M.map i) ^ k = (M ^ k).map i` for any ring hom `i`.
private theorem matrix_map_pow {K L : Type*} [Semiring K] [Semiring L] {d : ℕ}
    (i : K →+* L) (M : Matrix (Fin d) (Fin d) K) (k : ℕ) :
    (M.map i) ^ k = (M ^ k).map i := by
  induction k with
  | zero =>
      ext r c
      simp [Matrix.one_apply, apply_ite i]
  | succ n ih =>
      rw [pow_succ, pow_succ, ih, ← Matrix.map_mul]

/-- **General Finite-Field Frobenius Eigenvalue Singularity Theorem:**
Let `K` be any finite field (`q = |K|`) and let `d, m ≥ 1` satisfy `HasDividingPart d m`.
Then for EVERY matrix `A ∈ Mat_{d,d}(K)`, `det(A^{q^m} - A) = 0`. -/
theorem det_pow_card_pow_sub_eq_zero_of_hasDividingPart {K : Type*} [Field K] [Fintype K]
    {d m : ℕ} (hd : 1 ≤ d) (hpart : HasDividingPart d m) (A : Matrix (Fin d) (Fin d) K) :
    (A ^ ((Fintype.card K) ^ m) - A).det = 0 := by
  have hdeg : A.charpoly.natDegree = d := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  obtain ⟨p, hpirr, hpdvd, hpdiv⟩ :=
    exists_irred_dvd_of_hasDividingPart hd hpart hdeg
  have : Fact (Irreducible p) := ⟨hpirr⟩
  let L := AdjoinRoot p
  let α : L := AdjoinRoot.root p
  let ι : K →+* L := AdjoinRoot.of p
  -- Step 1: `p ∣ X^{q^m} - X`, hence `α^{q^m} = α` in `L = AdjoinRoot p`.
  have hdiv_poly : p ∣ (Polynomial.X : K[X]) ^ ((Nat.card K) ^ m) - Polynomial.X :=
    hpirr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp hpdiv
  have hα_pow : α ^ ((Fintype.card K) ^ m) = α := by
    have hcard : Nat.card K = Fintype.card K := Nat.card_eq_fintype_card
    rw [hcard] at hdiv_poly
    obtain ⟨g, hg⟩ := hdiv_poly
    have hev : Polynomial.aeval α
        ((Polynomial.X : K[X]) ^ ((Fintype.card K) ^ m) - Polynomial.X) = 0 := by
      rw [hg, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
    simp only [map_sub, map_pow, Polynomial.aeval_X] at hev
    exact sub_eq_zero.mp hev
  -- Step 2: `α` is a root of `(A.map ι).charpoly`, so `det(α • 1 - A.map ι) = 0`.
  have hdet_eig : (Matrix.scalar (Fin d) α - A.map ι).det = 0 := by
    have hroot : Polynomial.eval α (A.map ι).charpoly = 0 := by
      rw [Matrix.charpoly_map A ι]
      obtain ⟨r, hr⟩ := hpdvd
      rw [hr, Polynomial.map_mul, Polynomial.eval_mul]
      have hp0 : Polynomial.eval α (Polynomial.map ι p) = 0 := by
        rw [← Polynomial.eval₂_eq_eval_map]
        exact AdjoinRoot.eval₂_root p
      rw [hp0, zero_mul]
    have heval_det : Polynomial.eval α (A.map ι).charpoly =
        (Matrix.scalar (Fin d) α - A.map ι).det := by
      unfold Matrix.charpoly Matrix.charmatrix
      change Polynomial.evalRingHom α _ = _
      rw [RingHom.map_det]
      congr 1
      ext r c
      by_cases hrc : r = c
      · subst hrc
        simp [Matrix.scalar_apply, Matrix.diagonal_apply_eq]
      · simp [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hrc]
    rw [← heval_det]
    exact hroot
  -- Step 3: Pick nonzero eigenvector `v ∈ L^d` with `(A.map ι) *ᵥ v = α • v`.
  obtain ⟨v, hv_ne, hv_ker⟩ :=
    exists_ne_zero_mulVec_eq_zero_of_det_eq_zero (Matrix.scalar (Fin d) α - A.map ι) hdet_eig
  have heig : (A.map ι).mulVec v = α • v := by
    have hsub : (Matrix.scalar (Fin d) α).mulVec v - (A.map ι).mulVec v = 0 := by
      simpa [Matrix.sub_mulVec] using hv_ker
    have hsc : (Matrix.scalar (Fin d) α).mulVec v = α • v := by
      funext r
      simp [Matrix.mulVec, dotProduct, Matrix.scalar_apply, Matrix.diagonal_apply]
    rw [hsc] at hsub
    exact (sub_eq_zero.mp hsub).symm
  -- Step 4: `((A.map ι)^{q^m} - A.map ι) *ᵥ v = (α^{q^m} - α) • v = 0`, forcing `det = 0`.
  have hkill : ((A.map ι) ^ ((Fintype.card K) ^ m) - A.map ι).mulVec v = 0 := by
    rw [Matrix.sub_mulVec, matrix_pow_mulVec_of_eigenvector (A.map ι) α v heig, heig, hα_pow,
      sub_self]
  have hdet_L : ((A.map ι) ^ ((Fintype.card K) ^ m) - A.map ι).det = 0 := by
    by_contra hne
    have hunit : IsUnit ((A.map ι) ^ ((Fintype.card K) ^ m) - A.map ι).det :=
      isUnit_iff_ne_zero.mpr hne
    have hv0 : v = 0 := by
      let B := (A.map ι) ^ ((Fintype.card K) ^ m) - A.map ι
      calc v = (1 : Matrix (Fin d) (Fin d) L).mulVec v := (Matrix.one_mulVec v).symm
        _ = (B⁻¹ * B).mulVec v := by rw [Matrix.nonsing_inv_mul B hunit]
        _ = B⁻¹.mulVec (B.mulVec v) := (Matrix.mulVec_mulVec v B⁻¹ B).symm
        _ = B⁻¹.mulVec 0 := by rw [hkill]
        _ = 0 := Matrix.mulVec_zero B⁻¹
    exact hv_ne hv0
  -- Step 5: Pull determinant back from `L` to `K` via injective `ι : K →+* L`.
  have hmap_eq : (A ^ ((Fintype.card K) ^ m) - A).map ι =
      (A.map ι) ^ ((Fintype.card K) ^ m) - A.map ι := by
    rw [matrix_map_pow]
    ext r c
    simp [Matrix.map_apply, map_sub]
  have hι_det : ι (A ^ ((Fintype.card K) ^ m) - A).det = 0 := by
    rw [RingHom.map_det]
    change ((A ^ ((Fintype.card K) ^ m) - A).map ι).det = 0
    rw [hmap_eq]
    exact hdet_L
  exact ι.injective (by rw [hι_det, map_zero])

/-- **Repaired Frobenius Singularity Theorem (`M(d)`):** For EVERY finite field `K`, EVERY `d ≥ 2`,
and EVERY `A ∈ Mat_{d,d}(K)`, `det(A^{|K|^{M(d)}} - A) = 0`. -/
theorem det_pow_card_pow_partitionLcm_sub_eq_zero {K : Type*} [Field K] [Fintype K]
    {d : ℕ} (hd : 2 ≤ d) (A : Matrix (Fin d) (Fin d) K) :
    (A ^ ((Fintype.card K) ^ partitionLcm d) - A).det = 0 :=
  det_pow_card_pow_sub_eq_zero_of_hasDividingPart (by omega)
    (partitionLcm_hits_every_partition hd) A

/-- For any finite field `K` and any `m ≥ 1`, `2 ≤ (Fintype.card K) ^ m`. -/
theorem two_le_card_pow {K : Type*} [Field K] [Fintype K] {m : ℕ} (hm : 1 ≤ m) :
    2 ≤ (Fintype.card K) ^ m := by
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  calc 2 ≤ Fintype.card K := hq
    _ = (Fintype.card K) ^ 1 := (pow_one _).symm
    _ ≤ (Fintype.card K) ^ m := Nat.pow_le_pow_right (by omega) hm

/-- **Repaired `Lemma 4.1` (Sharp `M(d)` Repair):** For EVERY finite field `K` (`q = |K|`) and
EVERY `d ≥ 2`, setting `s := q^{M(d)}` where `M(d) = partitionLcm d`, the polynomial
`f = T_1^s - T_1` satisfies ALL hypotheses of Proposition 3.2:
1. `2 ≤ s`,
2. `f(A)` is singular (`det(A^s - A) = 0`) for every `A ∈ Mat_{d,d}(K)`, and
3. `ev_d(f) ≠ 0` (witnessed by `E_{0, d-1}`). -/
theorem repaired_lemma_4_1 {K : Type*} [Field K] [Fintype K] {d : ℕ} (hd : 2 ≤ d) :
    let s := (Fintype.card K) ^ partitionLcm d
    2 ≤ s ∧
    (∀ A : Fin 1 → Matrix (Fin d) (Fin d) K, (ncEval 1 d (binomPoly K s) A).det = 0) ∧
    ncEval 1 d (binomPoly K s) ≠ 0 := by
  have hs : 2 ≤ (Fintype.card K) ^ partitionLcm d :=
    two_le_card_pow (partitionLcm_pos (by omega))
  refine ⟨hs, fun A => ?_, ncEval_binomPoly_ne_zero hd hs⟩
  rw [ncEval_binomPoly]
  exact det_pow_card_pow_partitionLcm_sub_eq_zero hd (A 0)

/-- The `2`-dimensional linear subspace `subspaceOfLinMat (padLinMat (higmanBinomMat K s) r)`
has exact `K`-dimension `2` for every `s ≥ 2` and every `r`. -/
theorem finrank_subspace_pad_higmanBinomMat {K : Type*} [Field K] {s r : ℕ} (hs : 2 ≤ s) :
    Module.finrank K (subspaceOfLinMat (padLinMat (higmanBinomMat K s) r)) = 2 := by
  let D := padLinMat (higmanBinomMat K s) r
  let f : (Fin 2 → K) →ₗ[K] subspaceOfLinMat D :=
    { toFun := fun a => ⟨linMatScalarEval D a, (mem_subspaceOfLinMat_iff D _).mpr ⟨a, rfl⟩⟩
      map_add' := fun a b => by
        apply Subtype.ext
        simp [linMatScalarEval, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c a => by
        apply Subtype.ext
        simp [linMatScalarEval, mul_smul] }
  have hsurj : Function.Surjective f := by
    rintro ⟨M, hM⟩
    obtain ⟨a, rfl⟩ := (mem_subspaceOfLinMat_iff D M).mp hM
    exact ⟨a, rfl⟩
  have hinj : Function.Injective f := by
    intro a b hab
    have hmat : linMatScalarEval D a = linMatScalarEval D b := congrArg Subtype.val hab
    have h01 := congrFun (congrFun hmat ⟨0, by omega⟩) ⟨1, by omega⟩
    have h00 := congrFun (congrFun hmat ⟨0, by omega⟩) ⟨0, by omega⟩
    have hlt0 : (0 : ℕ) < s := by omega
    have hlt1 : (1 : ℕ) < s := by omega
    have h01' : a 0 = b 0 := by
      have h1ne : (1 : ℕ) ≠ 0 := by omega
      simpa [linMatScalarEval, Fin.sum_univ_two, D, padLinMat, higmanBinomMat, hlt0, hlt1, h1ne]
        using h01
    have h00' : a 1 = b 1 := by
      simpa [linMatScalarEval, Fin.sum_univ_two, D, padLinMat, higmanBinomMat, hlt0] using h00
    funext i
    fin_cases i
    · exact h01'
    · exact h00'
  let e := LinearEquiv.ofBijective f ⟨hinj, hsurj⟩
  rw [← e.finrank_eq, Module.finrank_pi, Fintype.card_fin]

/-- **Repaired `Theorem 1.4` (Sharp `M(d)` Repair for ALL `d ≥ 2` and ALL Finite Fields `𝔽_q`):**
For EVERY finite field `K` (`q = |K|`), EVERY `d ≥ 2`, and EVERY `n ≥ q^{M(d)} + 1`
(setting `s := q^{M(d)}` and `r := n - s ≥ 1`), the `2`-dimensional subspace
`X = subspaceOfLinMat (padLinMat (higmanBinomMat K s) r)` of `(s + r) × (s + r)` matrices
(`s + r = n`) violates the regularity lemma at blow-up dimension `d`:
1. `s + r = n` and `Module.finrank K X = 2`,
2. `d * (n - 1) < rk(X^{d,d}) < d * n`, and
3. `¬ SatisfiesRegularityAt X d` (`d ∤ rk(X^{d,d})`). -/
theorem repaired_theorem_1_4 {K : Type*} [Field K] [Fintype K] {d n : ℕ}
    (hd : 2 ≤ d) (hn : (Fintype.card K) ^ partitionLcm d + 1 ≤ n) :
    let s := (Fintype.card K) ^ partitionLcm d
    let r := n - s
    let X := subspaceOfLinMat (padLinMat (higmanBinomMat K s) r)
    s + r = n ∧
    Module.finrank K X = 2 ∧
    d * (n - 1) < subspaceBlowupRank X d d ∧
    subspaceBlowupRank X d d < d * n ∧
    ¬ SatisfiesRegularityAt X d := by
  intro s r X
  have hsr : s + r = n := by omega
  have hr : 1 ≤ r := by omega
  have hlem := repaired_lemma_4_1 (K := K) hd
  have hs : 2 ≤ s := hlem.1
  have hcor := corollary_3_3_freeAlgebra (K := K) (d := d) (r := r) (by omega) hr
    (higmanBinomMat K s) (binomPoly K s)
    (higmanBinomMat_isHigmanLinearization hs)
    hlem.2.1 hlem.2.2
  refine ⟨hsr, finrank_subspace_pad_higmanBinomMat hs, ?_, ?_, hcor.2.2⟩
  · simpa [hsr] using hcor.1
  · simpa [hsr] using hcor.2.1

/-- Ambient `n × n` subspace form of **Repaired `Theorem 1.4`**: explicitly produces a
`2`-dimensional linear subspace `X : LinearMatrixSubspace K n n` violating `d ∣ rk(X^{d,d})` for
every finite field `K`, every `d ≥ 2`, and every `n ≥ |K|^{M(d)} + 1`. -/
theorem repaired_theorem_1_4_subspace {K : Type*} [Field K] [Fintype K] {d n : ℕ}
    (hd : 2 ≤ d) (hn : (Fintype.card K) ^ partitionLcm d + 1 ≤ n) :
    ∃ X : LinearMatrixSubspace K n n,
      Module.finrank K X = 2 ∧
      d * (n - 1) < subspaceBlowupRank X d d ∧
      subspaceBlowupRank X d d < d * n ∧
      ¬ SatisfiesRegularityAt X d := by
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, (Fintype.card K) ^ partitionLcm d + r = n :=
    ⟨n - (Fintype.card K) ^ partitionLcm d, by omega⟩
  let s := (Fintype.card K) ^ partitionLcm d
  have hr : 1 ≤ r := by omega
  have hlem := repaired_lemma_4_1 (K := K) hd
  have hs : 2 ≤ s := hlem.1
  have hcor := corollary_3_3_freeAlgebra (K := K) (d := d) (r := r) (by omega) hr
    (higmanBinomMat K s) (binomPoly K s)
    (higmanBinomMat_isHigmanLinearization hs)
    hlem.2.1 hlem.2.2
  exact ⟨subspaceOfLinMat (padLinMat (higmanBinomMat K s) r),
    finrank_subspace_pad_higmanBinomMat hs, hcor.1, hcor.2.1, hcor.2.2⟩

/-- **Positive Regime of Published `Theorem 1.4` (`d ∈ {2, 3, 4, 6}`):**
Whenever `d ∈ {2, 3, 4, 6}`, `partitionLcm d = d`, so the original exponent `s = |K|^d` and
original matrix-size bound `n ≥ |K|^d + 1` DO yield a valid `2`-dimensional counterexample
violating `d ∣ rk(X^{d,d})`. -/
theorem published_theorem_1_4_holds_for_2_3_4_6 {K : Type*} [Field K] [Fintype K] {d n : ℕ}
    (hd : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6) (hn : (Fintype.card K) ^ d + 1 ≤ n) :
    let s := (Fintype.card K) ^ d
    let r := n - s
    let X := subspaceOfLinMat (padLinMat (higmanBinomMat K s) r)
    s + r = n ∧
    Module.finrank K X = 2 ∧
    d * (n - 1) < subspaceBlowupRank X d d ∧
    subspaceBlowupRank X d d < d * n ∧
    ¬ SatisfiesRegularityAt X d := by
  rcases hd with rfl | rfl | rfl | rfl
  · exact repaired_theorem_1_4 (d := 2) (by decide) hn
  · exact repaired_theorem_1_4 (d := 3) (by decide) hn
  · exact repaired_theorem_1_4 (d := 4) (by decide) hn
  · exact repaired_theorem_1_4 (d := 6) (by decide) hn

end PNP.DM20HigmanAndPartitionRepairTheorem
