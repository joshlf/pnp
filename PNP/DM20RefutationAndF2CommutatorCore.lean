/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.DM20HigmanAndPartitionRepairTheorem
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Nuclear Refutation of Published Lemma 4.1 / Theorem 1.4 and Inline Remark 4.3 (`𝔽_2` Commutator)

This module establishes two major developments for Harm Derksen and Visu Makam, *"The regularity
lemma is false over small fields"*, *Communications in Algebra* 48(3):1335–1340 (2020)
(`https://doi.org/10.1080/00927872.2019.1684507`, `arXiv:1812.02223`):

1. **Exact `{2, 3, 4, 6}` Partition Obstruction Classification (`Section 1`):**
   - Proves `exists_nondividing_two_part_partition`: every `d ∈ {5} ∪ {d ≥ 7}` admits a `2`-part
     partition `d = a + b` (`a, b ≥ 2`) with `a ∤ d` and `b ∤ d` (`[2, d - 2]` for odd `d ≥ 5`;
     `[d / 2 - 1, d / 2 + 1]` for even `d ≥ 8`).
   - Proves the exact `3`-way equivalence for all `d ≥ 2`:
     `HasDividingPart d d ↔ partitionLcm d = d ↔ (d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6)`.
2. **Nuclear Refutation of Published `Lemma 4.1` and `Theorem 1.4` (`Section 2`):**
   - **Concrete `d = 5, K = ZMod 2` Counterexample:** constructs the explicit block-diagonal
     companion matrix `counterexA5 = C(x^2 + x + 1) ⊕ C(x^3 + x + 1) ∈ Mat_{5,5}(ZMod 2)`,
     exhibiting its explicit inverse for `A_5^{32} - A_5` and proving
     `(A_5^{32} - A_5).det = 1`, `(A_5^{32} - A_5).rank = 5`, and
     `rk(D_{32, 1}^{5, 5}) = 165 = 5 * 33` (a multiple of `5`!), directly refuting published
     `Lemma 4.1` and `Theorem 1.4` while contrasting with the repaired exponent `M(5) = 10`.
   - **Universal Refutation Across ALL Finite Fields `K` and ALL `d ∈ {5} ∪ {d ≥ 7}`:** via
     `FiniteField.Extension` and the elementary divisibility law `(q^a - 1) ∣ (q^d - 1) ↔ a ∣ d`,
     constructs `A ∈ Mat_{d,d}(K)` with `IsUnit (A^{q^d} - A).det` for EVERY finite field `K` and
     EVERY `d ∈ {5} ∪ {d ≥ 7}`, proving the **complete `iff` characterization**: published
     `Lemma 4.1` and `Theorem 1.4` (with `s = |K|^d`) succeed **if and only if**
     `d ∈ {2, 3, 4, 6}`.
3. **Inline Zero-Black-Box `Remark 4.3` over `Mat_{2,2}(ZMod 2)` (`Section 3`):**
   - Proves algebraically via `tr([A, B]) = 0` and the `2 × 2` determinant identity
     `det(C + 1) = det(C) + tr(C) + 1` that `f(A, B) = [A, B]^2 + [A, B]` is singular on EVERY
     pair `(A, B) ∈ Mat_{2,2}(ZMod 2)^2`.
   - Proves that `f(A, B) ≠ 0` on **exactly `144`** of the `256` pairs in `Mat_{2,2}(ZMod 2)^2`
     (with explicit witness `E_{00}, E_{01}`).
   - Constructs the repaired `3`-parameter `7 × 7` linear matrix `remark43LinMat` (dropping the
     unused phantom parameter `c` printed in the paper) as `padLinMat remark43Higman 1`, proves
     via explicit invertible `6 × 6` block matrices over EVERY ring `R` that `remark43Higman` is a
     Higman linearization of `[A, B] - [A, B]^2`, proves `finrank X = 3`, and deduces via
     Corollary 3.3 that **`rk(X^{2,2}) = 13`** (`¬ 2 ∣ 13`, `¬ SatisfiesRegularityAt X 2`).
-/

set_option autoImplicit false

namespace PNP.DM20RefutationAndF2CommutatorCore

open scoped BigOperators Matrix Kronecker
open PNP.DerksenMakamMatrixSemiInvariantsCore
open PNP.IQSArbitraryCharNonCommRankCore
open PNP.DM20BlowupRegularityCore
open PNP.DM20HigmanAndPartitionRepairTheorem

private theorem zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem zmod2_sub_eq_add (x y : ZMod 2) : x - y = x + y := by
  fin_cases x <;> fin_cases y <;> decide

/-! ## Section 1: Exact `{2, 3, 4, 6}` Partition Obstruction Classification -/

/-- Every integer `d ∈ {5} ∪ {d ≥ 7}` admits a `2`-part partition `d = a + b` with `a, b ≥ 2`
such that neither `a` nor `b` divides `d` (`[2, d - 2]` for odd `d ≥ 5`, `[d/2 - 1, d/2 + 1]`
for even `d ≥ 8`). -/
theorem exists_nondividing_two_part_partition {d : ℕ} (hd : d = 5 ∨ 7 ≤ d) :
    ∃ a b : ℕ, 2 ≤ a ∧ 2 ≤ b ∧ a + b = d ∧ ¬ (a ∣ d) ∧ ¬ (b ∣ d) := by
  by_cases hodd : d % 2 = 1
  · refine ⟨2, d - 2, le_rfl, by omega, by omega, ?_, ?_⟩
    · intro h2
      omega
    · rintro ⟨k, hk⟩
      rcases k with _ | _ | k'
      · omega
      · omega
      · have hge : (d - 2) * 2 ≤ (d - 2) * (k' + 2) := Nat.mul_le_mul_left (d - 2) (by omega)
        rw [← hk] at hge
        omega
  · have hd8 : 8 ≤ d := by omega
    let m := d / 2
    have hm4 : 4 ≤ m := by omega
    have h2m : 2 * m = d := by omega
    refine ⟨m - 1, m + 1, by omega, by omega, by omega, ?_, ?_⟩
    · rintro ⟨k, hk⟩
      rcases k with _ | _ | _ | k'
      · omega
      · omega
      · omega
      · have hge : (m - 1) * 3 ≤ (m - 1) * (k' + 3) := Nat.mul_le_mul_left (m - 1) (by omega)
        rw [← hk] at hge
        omega
    · rintro ⟨k, hk⟩
      rcases k with _ | _ | k'
      · omega
      · omega
      · have hge : (m + 1) * 2 ≤ (m + 1) * (k' + 2) := Nat.mul_le_mul_left (m + 1) (by omega)
        rw [← hk] at hge
        omega

/-- **Exact `{2, 3, 4, 6}` Partition-Divisibility Classification (`hasDividingPart_self_iff`):**
for every `d ≥ 2`, every positive partition of `d` has a part dividing `d` **if and only if**
`d ∈ {2, 3, 4, 6}`. -/
theorem hasDividingPart_self_iff {d : ℕ} (hd : 2 ≤ d) :
    HasDividingPart d d ↔ (d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6) := by
  constructor
  · intro hpart
    by_contra hnot
    have hbad : d = 5 ∨ 7 ≤ d := by omega
    obtain ⟨a, b, ha, hb, hab, hna, hnb⟩ := exists_nondividing_two_part_partition hbad
    have hpos : ∀ k ∈ ([a, b] : List ℕ), 1 ≤ k := by
      intro k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl <;> omega
    have hsum : ([a, b] : List ℕ).sum = d := by simp [hab]
    obtain ⟨k, hk_mem, hk_dvd⟩ := hpart [a, b] hpos hsum
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk_mem
    rcases hk_mem with rfl | rfl
    · exact hna hk_dvd
    · exact hnb hk_dvd
  · intro h
    have hMd : partitionLcm d = d := by
      rcases h with rfl | rfl | rfl | rfl <;> decide
    have hp := partitionLcm_hits_every_partition hd
    rwa [hMd] at hp

/-- **Exact `{2, 3, 4, 6}` Fixed-Point Classification of `partitionLcm`:**
for every `d ≥ 2`, `M(d) = d` **if and only if** `d ∈ {2, 3, 4, 6}`. -/
theorem partitionLcm_eq_self_iff {d : ℕ} (hd : 2 ≤ d) :
    partitionLcm d = d ↔ (d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6) := by
  constructor
  · intro hEq
    rw [← hasDividingPart_self_iff hd]
    have hp := partitionLcm_hits_every_partition hd
    rwa [hEq] at hp
  · intro h
    rcases h with rfl | rfl | rfl | rfl <;> decide

/-! ## Section 2: Nuclear Refutation of Published `Lemma 4.1` and `Theorem 1.4` -/

/-- Companion matrix `C(x^2 + x + 1)` over `ZMod 2`. -/
def compPoly2F2 : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  !![0, 1; 1, 1]

/-- Companion matrix `C(x^3 + x + 1)` over `ZMod 2`. -/
def compPoly3F2 : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  !![0, 0, 1; 1, 0, 1; 0, 1, 0]

/-- Explicit `5 × 5` nuclear counterexample `A_5 = C(x^2 + x + 1) ⊕ C(x^3 + x + 1) ∈ Mat_{5,5}(ZMod 2)`
refuting published `Lemma 4.1` and `Theorem 1.4` at `d = 5, K = 𝔽_2, s = 2^5 = 32`. -/
def counterexA5 : Matrix (Fin 5) (Fin 5) (ZMod 2) :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 1 | 1, 0 | 1, 1 | 2, 4 | 3, 2 | 3, 4 | 4, 3 => 1
    | _, _ => 0

/-- Explicit `5 × 5` matrix equal to `counterexA5 ^ 32 - counterexA5` (`I_2 ⊕ C(x^3 + x + 1)^2`). -/
def counterexA5Pow32Sub : Matrix (Fin 5) (Fin 5) (ZMod 2) :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 | 1, 1 | 2, 3 | 3, 3 | 3, 4 | 4, 2 | 4, 4 => 1
    | _, _ => 0

/-- Explicit `5 × 5` inverse of `counterexA5 ^ 32 - counterexA5` over `ZMod 2`
(`I_2 ⊕ C(x^3 + x + 1)^5`). -/
def counterexA5Pow32SubInv : Matrix (Fin 5) (Fin 5) (ZMod 2) :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 | 1, 1 | 2, 2 | 2, 3 | 2, 4 | 3, 2 | 4, 2 | 4, 3 => 1
    | _, _ => 0

private def counterexA5Sq : Matrix (Fin 5) (Fin 5) (ZMod 2) :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 | 0, 1 | 1, 0 | 2, 3 | 3, 3 | 3, 4 | 4, 2 | 4, 4 => 1
    | _, _ => 0

private def counterexA5Pow4 : Matrix (Fin 5) (Fin 5) (ZMod 2) :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 1 | 1, 0 | 1, 1 | 2, 3 | 2, 4 | 3, 2 | 3, 3 | 4, 2 | 4, 3 | 4, 4 => 1
    | _, _ => 0

private def counterexA5Pow8 : Matrix (Fin 5) (Fin 5) (ZMod 2) :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 | 0, 1 | 1, 0 | 2, 4 | 3, 2 | 3, 4 | 4, 3 => 1
    | _, _ => 0

private def counterexA5Pow16 : Matrix (Fin 5) (Fin 5) (ZMod 2) :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 1 | 1, 0 | 1, 1 | 2, 3 | 3, 3 | 3, 4 | 4, 2 | 4, 4 => 1
    | _, _ => 0

/-- Exact computation of `counterexA5 ^ 32 - counterexA5 = counterexA5Pow32Sub` over `ZMod 2`. -/
theorem counterexA5_pow32_sub_eq :
    counterexA5 ^ 32 - counterexA5 = counterexA5Pow32Sub := by
  have h2 : counterexA5 ^ 2 = counterexA5Sq := by
    rw [sq]; decide
  have h4 : counterexA5 ^ 4 = counterexA5Pow4 := by
    have : counterexA5 ^ 4 = counterexA5 ^ 2 * counterexA5 ^ 2 := by rw [← pow_add]
    rw [this, h2]; decide
  have h8 : counterexA5 ^ 8 = counterexA5Pow8 := by
    have : counterexA5 ^ 8 = counterexA5 ^ 4 * counterexA5 ^ 4 := by rw [← pow_add]
    rw [this, h4]; decide
  have h16 : counterexA5 ^ 16 = counterexA5Pow16 := by
    have : counterexA5 ^ 16 = counterexA5 ^ 8 * counterexA5 ^ 8 := by rw [← pow_add]
    rw [this, h8]; decide
  have h32 : counterexA5 ^ 32 = counterexA5 ^ 16 * counterexA5 ^ 16 := by rw [← pow_add]
  rw [h32, h16]
  decide

/-- Explicit inverse identity `(counterexA5 ^ 32 - counterexA5) * counterexA5Pow32SubInv = 1`. -/
theorem counterexA5_pow32_sub_mul_inv :
    (counterexA5 ^ 32 - counterexA5) * counterexA5Pow32SubInv = 1 := by
  rw [counterexA5_pow32_sub_eq]
  decide

/-- **Concrete Refutation of Published `Lemma 4.1` at `d = 5, K = ZMod 2`:**
`det(A_5^{32} - A_5) = 1 ≠ 0` and `rank(A_5^{32} - A_5) = 5` (INVERTIBLE!). -/
theorem refutation_lemma_4_1_d5_f2 :
    (counterexA5 ^ 32 - counterexA5).det = 1 ∧
    (counterexA5 ^ 32 - counterexA5).rank = 5 ∧
    (ncEval 1 5 (binomPoly (ZMod 2) 32) (fun _ => counterexA5)).det ≠ 0 := by
  have hmul : (counterexA5 ^ 32 - counterexA5).det * counterexA5Pow32SubInv.det = 1 := by
    rw [← Matrix.det_mul, counterexA5_pow32_sub_mul_inv, Matrix.det_one]
  have hdet1 : (counterexA5 ^ 32 - counterexA5).det = 1 := by
    rcases zmod2_cases (counterexA5 ^ 32 - counterexA5).det with h | h
    · rw [h, zero_mul] at hmul; exact absurd hmul (by decide)
    · exact h
  have hrank : (counterexA5 ^ 32 - counterexA5).rank = 5 := by
    have h := (matrix_rank_eq_card_iff_det_ne_zero (counterexA5 ^ 32 - counterexA5)).mpr
      (by rw [hdet1]; exact one_ne_zero)
    simp only [Fintype.card_fin] at h
    exact h
  refine ⟨hdet1, hrank, ?_⟩
  rw [ncEval_binomPoly, hdet1]
  exact one_ne_zero

/-- **Concrete Refutation of Published `Theorem 1.4` at `d = 5, K = ZMod 2, s = 32, n = 33`:**
for `X = {D_{32, 1}(x, y) | x, y ∈ ZMod 2} ⊆ Mat_{33, 33}(ZMod 2)`:
1. `rank(D_{32, 1}(I_5, A_5)) = 165 = 5 * 33`,
2. `rk(X^{5, 5}) = 165 = 5 * 33` (a multiple of `5`!), so `SatisfiesRegularityAt X 5` HOLDS,
   directly refuting the published claim `5 ∤ rk(X^{5, 5})`! -/
theorem refutation_theorem_1_4_d5_f2 :
    let D := padLinMat (higmanBinomMat (ZMod 2) 32) 1
    let X := subspaceOfLinMat D
    (linMatEval D (Fin.cons 1 (fun _ => counterexA5))).rank = 165 ∧
    subspaceBlowupRank X 5 5 = 165 ∧
    SatisfiesRegularityAt X 5 := by
  intro D X
  have hrank_eval : (linMatEval D (Fin.cons 1 (fun _ => counterexA5))).rank = 165 := by
    rw [rank_pad_higmanBinomMat_eval_one (by decide), refutation_lemma_4_1_d5_f2.2.1]
  have hle : linMatBlowupRank D 5 5 ≤ 165 := by
    rw [linMatBlowupRank_le_iff]
    intro A
    simpa [Fintype.card_prod, Fintype.card_fin] using matrix_rank_le_card_rows (linMatEval D A)
  have hge := rank_linMatEval_le_linMatBlowupRank D (Fin.cons 1 (fun _ => counterexA5))
  have hbl : subspaceBlowupRank X 5 5 = 165 := by
    rw [← linMatBlowupRank_eq_subspaceBlowupRank]
    omega
  refine ⟨hrank_eval, hbl, ?_⟩
  unfold SatisfiesRegularityAt
  rw [hbl]
  exact ⟨33, rfl⟩

/-- **Contrast with Repaired `M(5) = 10` (`s = 2^{10} = 1024, n = 1025`):**
on the exact same matrix `counterexA5`, `det(A_5^{1024} - A_5) = 0`, and at `n = 1025` the
repaired subspace `X_{1024, 1}` genuinely violates regularity at `d = 5`. -/
theorem repaired_d5_f2_contrast :
    (counterexA5 ^ 1024 - counterexA5).det = 0 ∧
    ¬ SatisfiesRegularityAt
        (subspaceOfLinMat (padLinMat (higmanBinomMat (ZMod 2) 1024) 1)) 5 := by
  have hcard : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hM5 : partitionLcm 5 = 10 := by decide
  have hsing : ∀ A : Fin 1 → Matrix (Fin 5) (Fin 5) (ZMod 2),
      (ncEval 1 5 (binomPoly (ZMod 2) 1024) A).det = 0 := by
    intro A
    rw [ncEval_binomPoly]
    have h := det_pow_card_pow_partitionLcm_sub_eq_zero (K := ZMod 2) (d := 5) (by decide) (A 0)
    simpa [hcard, hM5] using h
  have hdet : (counterexA5 ^ 1024 - counterexA5).det = 0 := by
    have h := hsing (fun _ => counterexA5)
    simpa [ncEval_binomPoly] using h
  have hcor := corollary_3_3_freeAlgebra (K := ZMod 2) (d := 5) (r := 1) (by decide) (by decide)
    (higmanBinomMat (ZMod 2) 1024) (binomPoly (ZMod 2) 1024)
    (higmanBinomMat_isHigmanLinearization (by decide))
    hsing (ncEval_binomPoly_ne_zero (by decide) (by decide))
  exact ⟨hdet, hcor.2.2⟩

-- Elementary number theory lemma: `(x - 1) ∣ (x^m - 1)` for all `x, m : ℕ`.
private theorem nat_sub_one_dvd_pow_sub_one (x m : ℕ) : (x - 1) ∣ (x ^ m - 1) := by
  rcases x with _ | x'
  · cases m <;> simp
  · induction m with
    | zero => simp
    | succ k ih =>
        have h1 : 1 ≤ (x' + 1) ^ k := Nat.one_le_pow k (x' + 1) (Nat.succ_pos x')
        have hid : (x' + 1) ^ (k + 1) - 1 =
            (x' + 1) * ((x' + 1) ^ k - 1) + x' := by
          have hexp : (x' + 1) ^ (k + 1) = (x' + 1) * (x' + 1) ^ k := by rw [pow_succ']
          have hmul : (x' + 1) * ((x' + 1) ^ k - 1) + (x' + 1) = (x' + 1) * (x' + 1) ^ k := by
            calc (x' + 1) * ((x' + 1) ^ k - 1) + (x' + 1)
                = (x' + 1) * (((x' + 1) ^ k - 1) + 1) := by ring
              _ = (x' + 1) * (x' + 1) ^ k := by rw [Nat.sub_add_cancel h1]
          omega
        have hsub : x' + 1 - 1 = x' := Nat.add_sub_cancel x' 1
        rw [hid, hsub]
        exact dvd_add (dvd_mul_of_dvd_right (by simpa [hsub] using ih) _) (dvd_refl x')

/-- Elementary divisibility characterization for `q ≥ 2` and `a ≥ 1`:
`(q^a - 1) ∣ (q^d - 1) ↔ a ∣ d`. -/
theorem pow_sub_one_dvd_pow_sub_one_iff {q a d : ℕ} (hq : 2 ≤ q) (ha : 1 ≤ a) :
    (q ^ a - 1) ∣ (q ^ d - 1) ↔ a ∣ d := by
  constructor
  · intro hdvd
    let r := d % a
    let t := d / a
    have hdiv : a * t + r = d := Nat.div_add_mod d a
    have hr_lt : r < a := Nat.mod_lt d (by omega)
    have hqa_ge2 : 2 ≤ q ^ a := by
      calc 2 ≤ q := hq
        _ = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ a := Nat.pow_le_pow_right (by omega) ha
    have hqr_pos : 1 ≤ q ^ r := Nat.one_le_pow r q (by omega)
    have hqat_pos : 1 ≤ q ^ (a * t) := Nat.one_le_pow (a * t) q (by omega)
    have hdecomp : q ^ d - 1 = q ^ r * (q ^ (a * t) - 1) + (q ^ r - 1) := by
      have hpow : q ^ d = q ^ r * q ^ (a * t) := by
        rw [← pow_add, add_comm, hdiv]
      have hmul : q ^ r * (q ^ (a * t) - 1) + q ^ r = q ^ r * q ^ (a * t) := by
        calc q ^ r * (q ^ (a * t) - 1) + q ^ r
            = q ^ r * ((q ^ (a * t) - 1) + 1) := by ring
          _ = q ^ r * q ^ (a * t) := by rw [Nat.sub_add_cancel hqat_pos]
      omega
    have hdvd1 : (q ^ a - 1) ∣ q ^ r * (q ^ (a * t) - 1) := by
      have h0 : (q ^ a - 1) ∣ ((q ^ a) ^ t - 1) := nat_sub_one_dvd_pow_sub_one (q ^ a) t
      rw [← pow_mul] at h0
      exact dvd_mul_of_dvd_right h0 (q ^ r)
    have hdvd_rem : (q ^ a - 1) ∣ (q ^ r - 1) := by
      rw [hdecomp] at hdvd
      exact (Nat.dvd_add_right hdvd1).mp hdvd
    have hlt : q ^ r - 1 < q ^ a - 1 := by
      have hpow_lt : q ^ r < q ^ a := Nat.pow_lt_pow_right (by omega) hr_lt
      omega
    have hrem0 : q ^ r - 1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_rem hlt
    have hqr1 : q ^ r = 1 := by omega
    have hr0 : r = 0 := by
      by_contra hr_ne
      have : 2 ≤ q ^ r := by
        calc 2 ≤ q := hq
          _ = q ^ 1 := (pow_one q).symm
          _ ≤ q ^ r := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    exact Nat.dvd_of_mod_eq_zero hr0
  · rintro ⟨t, rfl⟩
    rw [pow_mul]
    exact nat_sub_one_dvd_pow_sub_one (q ^ a) t

-- Helper: for any finite field `K` (`q = |K|`) and any `a ≥ 1` not dividing `d`,
-- there exists an `a × a` matrix `M` over `K` with `M^(q^d) - M` invertible.
private theorem exists_matrix_pow_sub_unit_of_not_dvd {K : Type*} [Field K] [Fintype K]
    {a d : ℕ} (ha : 1 ≤ a) (hnd : ¬ (a ∣ d)) :
    ∃ M : Matrix (Fin a) (Fin a) K, IsUnit (M ^ ((Fintype.card K) ^ d) - M).det := by
  classical
  obtain ⟨p, hp⟩ := CharP.exists K
  have : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  have : NeZero a := ⟨by omega⟩
  let L := FiniteField.Extension K p a
  have hfin : Module.finrank K L = a := FiniteField.finrank_extension K p a
  have hnatCard : Nat.card L = (Nat.card K) ^ a := FiniteField.natCard_extension K p a
  let _ : Fintype L := Fintype.ofFinite L
  have hcardL : Fintype.card L = (Fintype.card K) ^ a := by
    rw [← Nat.card_eq_fintype_card, hnatCard, Nat.card_eq_fintype_card]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Lˣ)
  have hord : orderOf g = (Fintype.card K) ^ a - 1 := by
    have h1 : orderOf g = Nat.card Lˣ := orderOf_eq_card_of_forall_mem_zpowers hg
    rw [h1, Nat.card_eq_fintype_card, Fintype.card_units, hcardL]
  let ζ : L := (g : L)
  have hq2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hqd_pos : 1 ≤ (Fintype.card K) ^ d := Nat.one_le_pow d _ (by omega)
  have hne : ζ ^ ((Fintype.card K) ^ d) - ζ ≠ 0 := by
    intro h0
    have heq : ζ ^ ((Fintype.card K) ^ d) = ζ := sub_eq_zero.mp h0
    have hmul : ζ * ζ ^ ((Fintype.card K) ^ d - 1) = ζ * 1 := by
      rw [← pow_succ', Nat.sub_add_cancel hqd_pos, heq, mul_one]
    have hpow1_L : ζ ^ ((Fintype.card K) ^ d - 1) = 1 :=
      mul_left_cancel₀ g.ne_zero hmul
    have hpow1_u : g ^ ((Fintype.card K) ^ d - 1) = 1 := by
      apply Units.ext
      simpa [ζ] using hpow1_L
    have hdvd : orderOf g ∣ ((Fintype.card K) ^ d - 1) := orderOf_dvd_of_pow_eq_one hpow1_u
    rw [hord] at hdvd
    exact hnd ((pow_sub_one_dvd_pow_sub_one_iff hq2 ha).mp hdvd)
  let b : Module.Basis (Fin a) K L := (Module.finBasis K L).reindex (finCongr hfin)
  let φ : L →ₐ[K] Matrix (Fin a) (Fin a) K :=
    (LinearMap.toMatrixAlgEquiv b).toAlgHom.comp (Algebra.lmul K L)
  refine ⟨φ ζ, ?_⟩
  have heq : (φ ζ) ^ ((Fintype.card K) ^ d) - φ ζ = φ (ζ ^ ((Fintype.card K) ^ d) - ζ) := by
    rw [map_sub, map_pow]
  rw [heq]
  have hu : IsUnit (φ (ζ ^ ((Fintype.card K) ^ d) - ζ)) :=
    (isUnit_iff_ne_zero.mpr hne).map φ
  exact (Matrix.isUnit_iff_isUnit_det _).mp hu

-- Helper: powers of block-diagonal matrices `fromBlocks M₁ 0 0 M₂`.
private theorem fromBlocks_diag_pow {R : Type*} [CommRing R] {a b : ℕ}
    (M₁ : Matrix (Fin a) (Fin a) R) (M₂ : Matrix (Fin b) (Fin b) R) (k : ℕ) :
    (Matrix.fromBlocks M₁ 0 0 M₂) ^ k = Matrix.fromBlocks (M₁ ^ k) 0 0 (M₂ ^ k) := by
  induction k with
  | zero =>
      simp [Matrix.fromBlocks_one]
  | succ n ih =>
      rw [pow_succ, ih, Matrix.fromBlocks_multiply]
      simp [pow_succ]

/-- **Universal Nuclear Refutation of Published `Lemma 4.1` Across ALL Finite Fields `K` and
ALL `d ∈ {5} ∪ {d ≥ 7}`:**
For EVERY finite field `K` (`q = |K|`) and EVERY `d ∈ {5} ∪ {d ≥ 7}`, there exists a matrix
`A ∈ Mat_{d,d}(K)` such that `A^{q^d} - A` is **INVERTIBLE** (`IsUnit (A^{q^d} - A).det`),
refuting published `Lemma 4.1` everywhere outside `{2, 3, 4, 6}`. -/
theorem refutation_published_lemma_4_1_all_fields {K : Type*} [Field K] [Fintype K] {d : ℕ}
    (hd : d = 5 ∨ 7 ≤ d) :
    ∃ A : Matrix (Fin d) (Fin d) K, IsUnit (A ^ ((Fintype.card K) ^ d) - A).det := by
  obtain ⟨a, b, ha, hb, hab, hna, hnb⟩ := exists_nondividing_two_part_partition hd
  obtain ⟨Ma, hMa⟩ := exists_matrix_pow_sub_unit_of_not_dvd (K := K) (d := d) (by omega) hna
  obtain ⟨Mb, hMb⟩ := exists_matrix_pow_sub_unit_of_not_dvd (K := K) (d := d) (by omega) hnb
  let e : Fin a ⊕ Fin b ≃ Fin d := finSumFinEquiv.trans (finCongr hab)
  let B : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) K := Matrix.fromBlocks Ma 0 0 Mb
  let A : Matrix (Fin d) (Fin d) K := Matrix.reindex e e B
  refine ⟨A, ?_⟩
  have hre_pow : ∀ k : ℕ, A ^ k = Matrix.reindex e e (B ^ k) := by
    intro k
    induction k with
    | zero =>
        ext i j
        simp [Matrix.reindex_apply, Matrix.one_apply]
    | succ n ih =>
        rw [pow_succ, pow_succ, ih]
        exact Matrix.reindexLinearEquiv_mul K K e e e (B ^ n) B
  have hre_sub : A ^ ((Fintype.card K) ^ d) - A =
      Matrix.reindex e e (B ^ ((Fintype.card K) ^ d) - B) := by
    rw [hre_pow]
    ext i j
    simp [A, Matrix.reindex_apply, Matrix.submatrix_apply]
  have hBsub : B ^ ((Fintype.card K) ^ d) - B =
      Matrix.fromBlocks (Ma ^ ((Fintype.card K) ^ d) - Ma) 0 0
        (Mb ^ ((Fintype.card K) ^ d) - Mb) := by
    rw [fromBlocks_diag_pow]
    ext x y
    cases x <;> cases y <;> simp [B]
  rw [hre_sub, Matrix.det_reindex_self, hBsub, Matrix.det_fromBlocks_zero₂₁]
  exact hMa.mul hMb

/-- **Universal Nuclear Refutation of Published `Theorem 1.4` Across ALL Finite Fields `K` and
ALL `d ∈ {5} ∪ {d ≥ 7}`:**
For EVERY finite field `K`, EVERY `d ∈ {5} ∪ {d ≥ 7}`, and EVERY `n ≥ |K|^d + 1`, the published
construction `X = {D_{|K|^d, n - |K|^d}(x, y)}` achieves FULL blow-up rank `d * n` and therefore
SATISFIES `d ∣ rk(X^{d,d})`, refuting published `Theorem 1.4` for every `d ∉ {2, 3, 4, 6}`. -/
theorem refutation_published_theorem_1_4_all_fields {K : Type*} [Field K] [Fintype K] {d n : ℕ}
    (hd : d = 5 ∨ 7 ≤ d) (hn : (Fintype.card K) ^ d + 1 ≤ n) :
    let s := (Fintype.card K) ^ d
    let r := n - s
    let X := subspaceOfLinMat (padLinMat (higmanBinomMat K s) r)
    subspaceBlowupRank X d d = d * n ∧ SatisfiesRegularityAt X d := by
  intro s r X
  have hs : 2 ≤ s := two_le_card_pow (by omega)
  have hsr : s + r = n := by omega
  obtain ⟨A, hA⟩ := refutation_published_lemma_4_1_all_fields (K := K) hd
  have hArank : (A ^ s - A).rank = d := by
    have h := (matrix_rank_eq_card_iff_det_ne_zero (A ^ s - A)).mpr hA.ne_zero
    simp only [Fintype.card_fin] at h
    exact h
  have heval : (linMatEval (padLinMat (higmanBinomMat K s) r)
      (Fin.cons 1 (fun _ => A))).rank = d * n := by
    rw [rank_pad_higmanBinomMat_eval_one hs, hArank, hsr]
    have hsub : n = (n - 1) + 1 := by omega
    calc d * (n - 1) + d = d * ((n - 1) + 1) := by ring
      _ = d * n := by rw [← hsub]
  have hle : linMatBlowupRank (padLinMat (higmanBinomMat K s) r) d d ≤ d * n := by
    rw [linMatBlowupRank_le_iff]
    intro B
    have hb := matrix_rank_le_card_rows (linMatEval (padLinMat (higmanBinomMat K s) r) B)
    simp only [Fintype.card_prod, Fintype.card_fin, hsr] at hb
    rw [Nat.mul_comm] at hb
    exact hb
  have hge := rank_linMatEval_le_linMatBlowupRank (padLinMat (higmanBinomMat K s) r)
    (Fin.cons 1 (fun _ => A))
  have hbl : subspaceBlowupRank X d d = d * n := by
    rw [← linMatBlowupRank_eq_subspaceBlowupRank]
    omega
  refine ⟨hbl, ?_⟩
  unfold SatisfiesRegularityAt
  rw [hbl]
  exact dvd_mul_right d n

/-- **Complete `{2, 3, 4, 6}` Equivalence for Published `Lemma 4.1`:**
For EVERY finite field `K` and EVERY `d ≥ 2`, `T_1^{|K|^d} - T_1` is everywhere singular on
`Mat_{d,d}(K)` **if and only if** `d ∈ {2, 3, 4, 6}`. -/
theorem published_lemma_4_1_iff {K : Type*} [Field K] [Fintype K] {d : ℕ} (hd : 2 ≤ d) :
    (∀ A : Matrix (Fin d) (Fin d) K, (A ^ ((Fintype.card K) ^ d) - A).det = 0) ↔
      (d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6) := by
  constructor
  · intro hall
    by_contra hnot
    have hbad : d = 5 ∨ 7 ≤ d := by omega
    obtain ⟨A, hA⟩ := refutation_published_lemma_4_1_all_fields (K := K) hbad
    exact hA.ne_zero (hall A)
  · intro h A
    have hMd : partitionLcm d = d := (partitionLcm_eq_self_iff hd).mpr h
    have hdet := det_pow_card_pow_partitionLcm_sub_eq_zero hd A
    rwa [hMd] at hdet

/-- **Complete `{2, 3, 4, 6}` Equivalence for Published `Theorem 1.4`:**
For EVERY finite field `K`, EVERY `d ≥ 2`, and EVERY `n ≥ |K|^d + 1`, the published
`2`-dimensional subspace `X = {D_{|K|^d, n - |K|^d}(x, y)}` violates regularity at dimension `d`
**if and only if** `d ∈ {2, 3, 4, 6}`. -/
theorem published_theorem_1_4_iff {K : Type*} [Field K] [Fintype K] {d n : ℕ}
    (hd : 2 ≤ d) (hn : (Fintype.card K) ^ d + 1 ≤ n) :
    ¬ SatisfiesRegularityAt
        (subspaceOfLinMat (padLinMat (higmanBinomMat K ((Fintype.card K) ^ d))
          (n - (Fintype.card K) ^ d))) d ↔
      (d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6) := by
  constructor
  · intro hnotreg
    by_contra hnot
    have hbad : d = 5 ∨ 7 ≤ d := by omega
    exact hnotreg (refutation_published_theorem_1_4_all_fields (K := K) hbad hn).2
  · intro h
    exact (published_theorem_1_4_holds_for_2_3_4_6 (K := K) h hn).2.2.2.2

/-! ## Section 3: Inline Zero-Black-Box `Remark 4.3` (`[A, B]^2 + [A, B]` over `Mat_{2,2}(ZMod 2)`) -/

/-- The non-commutative polynomial `[T_1, T_2]^2 + [T_1, T_2] ∈ K⟨T_1, T_2⟩` (Remark 4.3). -/
noncomputable def commutatorSqAddPoly (K : Type*) [CommRing K] : FreeAlgebra K (Fin 2) :=
  let c := FreeAlgebra.ι K 0 * FreeAlgebra.ι K 1 - FreeAlgebra.ι K 1 * FreeAlgebra.ι K 0
  c ^ 2 + c

/-- Matrix commutator-quadratic expression `f(A, B) = [A, B]^2 + [A, B]` where `[A, B] = AB - BA`. -/
def commutatorSqAdd {R : Type*} [Ring R] {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) R) : Matrix (Fin d) (Fin d) R :=
  (A * B - B * A) ^ 2 + (A * B - B * A)

/-- Evaluation of `commutatorSqAddPoly K` agrees with `commutatorSqAdd`. -/
@[simp]
theorem ncEval_commutatorSqAddPoly {K : Type*} [CommRing K] {d : ℕ}
    (A : Fin 2 → Matrix (Fin d) (Fin d) K) :
    ncEval 2 d (commutatorSqAddPoly K) A = commutatorSqAdd (A 0) (A 1) := by
  unfold commutatorSqAddPoly commutatorSqAdd
  have hmap : ncEval 2 d ((FreeAlgebra.ι K 0 * FreeAlgebra.ι K 1 -
      FreeAlgebra.ι K 1 * FreeAlgebra.ι K 0) ^ 2 +
      (FreeAlgebra.ι K 0 * FreeAlgebra.ι K 1 - FreeAlgebra.ι K 1 * FreeAlgebra.ι K 0)) =
      ((ncEval 2 d (FreeAlgebra.ι K 0) * ncEval 2 d (FreeAlgebra.ι K 1) -
        ncEval 2 d (FreeAlgebra.ι K 1) * ncEval 2 d (FreeAlgebra.ι K 0)) ^ 2 +
      (ncEval 2 d (FreeAlgebra.ι K 0) * ncEval 2 d (FreeAlgebra.ι K 1) -
        ncEval 2 d (FreeAlgebra.ι K 1) * ncEval 2 d (FreeAlgebra.ι K 0))) := by
    simp only [map_add, map_pow, map_sub, map_mul]
  have happ := congrFun hmap A
  simp only [Pi.add_apply, Pi.pow_apply, Pi.sub_apply, Pi.mul_apply, ncEval_ι] at happ
  exact happ

/-- Every commutator `A * B - B * A` over any commutative ring has trace `0`. -/
theorem trace_commutator_eq_zero {R : Type*} [CommRing R] {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) R) :
    (A * B - B * A).trace = 0 := by
  rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

/-- Over `ZMod 2`, any `2 × 2` trace-`0` matrix `C` satisfies `det(C^2 + C) = 0`, because
`det(C^2 + C) = det(C) * det(C + 1) = det(C) * (det(C) + tr(C) + 1) = det(C) * (det(C) + 1) = 0`. -/
theorem det_sq_add_eq_zero_of_trace_zero_f2 (C : Matrix (Fin 2) (Fin 2) (ZMod 2))
    (htr : C.trace = 0) :
    (C ^ 2 + C).det = 0 := by
  have hfac : C ^ 2 + C = C * (C + 1) := by
    rw [sq, mul_add, mul_one]
  have hdet_add : (C + 1).det = C.det + C.trace + 1 := by
    rw [Matrix.det_fin_two, Matrix.det_fin_two, Matrix.trace_fin_two]
    simp only [Matrix.add_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), add_zero]
    ring
  rw [hfac, Matrix.det_mul, hdet_add, htr, add_zero]
  rcases zmod2_cases C.det with h | h
  · simp [h]
  · rw [h]; decide

/-- **Inline Zero-Black-Box `Remark 4.3` Singularity Theorem:**
For EVERY pair `(A, B) ∈ Mat_{2,2}(ZMod 2)^2`, `det([A, B]^2 + [A, B]) = 0`. -/
theorem commutatorSqAdd_det_eq_zero_f2 (A B : Matrix (Fin 2) (Fin 2) (ZMod 2)) :
    (commutatorSqAdd A B).det = 0 :=
  det_sq_add_eq_zero_of_trace_zero_f2 (A * B - B * A) (trace_commutator_eq_zero A B)

/-- Explicit nonzero witness for `[A, B]^2 + [A, B]` on `Mat_{2,2}(ZMod 2)`:
for `A = E_{00}` and `B = E_{01}`, `[A, B]^2 + [A, B] = E_{01} ≠ 0`. -/
theorem commutatorSqAdd_nonzero_witness_f2 :
    let A : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![1, 0; 0, 0]
    let B : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![0, 1; 0, 0]
    commutatorSqAdd A B = !![0, 1; 0, 0] ∧ commutatorSqAdd A B ≠ 0 := by
  refine ⟨by decide, by decide⟩

-- Symbolic Bool-to-`ZMod 2` homomorphism for instant exact counting over all `256` pairs.
private def boolToF2 (b : Bool) : ZMod 2 :=
  if b then 1 else 0

private theorem boolToF2_xor (a b : Bool) : boolToF2 (xor a b) = boolToF2 a + boolToF2 b := by
  cases a <;> cases b <;> decide

private theorem boolToF2_and (a b : Bool) : boolToF2 (a && b) = boolToF2 a * boolToF2 b := by
  cases a <;> cases b <;> decide

private theorem boolToF2_eq_zero_iff (b : Bool) : boolToF2 b = 0 ↔ b = false := by
  cases b <;> decide

private def bitsToMat2F2 (b00 b01 b10 b11 : Bool) : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => boolToF2 b00
    | 0, 1 => boolToF2 b01
    | 1, 0 => boolToF2 b10
    | _, _ => boolToF2 b11

private def f2ToBool (x : ZMod 2) : Bool :=
  decide (x = 1)

private theorem boolToF2_f2ToBool (x : ZMod 2) : boolToF2 (f2ToBool x) = x := by
  rcases zmod2_cases x with rfl | rfl <;> decide

private theorem f2ToBool_boolToF2 (b : Bool) : f2ToBool (boolToF2 b) = b := by
  cases b <;> decide

private abbrev Bool4 : Type := Bool × Bool × Bool × Bool

private def bool4ToMat2F2 (b : Bool4) : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  bitsToMat2F2 b.1 b.2.1 b.2.2.1 b.2.2.2

private def mat2F2ToBool4 (M : Matrix (Fin 2) (Fin 2) (ZMod 2)) : Bool4 :=
  (f2ToBool (M 0 0), f2ToBool (M 0 1), f2ToBool (M 1 0), f2ToBool (M 1 1))

private def equivBool4Mat2F2 : Bool4 ≃ Matrix (Fin 2) (Fin 2) (ZMod 2) where
  toFun := bool4ToMat2F2
  invFun := mat2F2ToBool4
  left_inv := fun ⟨b00, b01, b10, b11⟩ => by
    simp [bool4ToMat2F2, mat2F2ToBool4, bitsToMat2F2, f2ToBool_boolToF2]
  right_inv M := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [bool4ToMat2F2, mat2F2ToBool4, bitsToMat2F2, boolToF2_f2ToBool]

private def commSqAddNeZeroBool (a00 a01 a10 a11 b00 b01 b10 b11 : Bool) : Bool :=
  let c00 := xor (a01 && b10) (b01 && a10)
  let c01 := xor (xor (a00 && b01) (a01 && b11)) (xor (b00 && a01) (b01 && a11))
  let c10 := xor (xor (a10 && b00) (a11 && b10)) (xor (b10 && a00) (b11 && a10))
  let c11 := xor (a10 && b01) (b10 && a01)
  let s00 := xor (xor (c00 && c00) (c01 && c10)) c00
  let s01 := xor (xor (c00 && c01) (c01 && c11)) c01
  let s10 := xor (xor (c10 && c00) (c11 && c10)) c10
  let s11 := xor (xor (c10 && c01) (c11 && c11)) c11
  s00 || s01 || s10 || s11

private def commSqAddNeZeroBool4 (x y : Bool4) : Bool :=
  commSqAddNeZeroBool x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2

private theorem commSqAdd_bits_eq (a00 a01 a10 a11 b00 b01 b10 b11 : Bool) :
    let c00 := xor (a01 && b10) (b01 && a10)
    let c01 := xor (xor (a00 && b01) (a01 && b11)) (xor (b00 && a01) (b01 && a11))
    let c10 := xor (xor (a10 && b00) (a11 && b10)) (xor (b10 && a00) (b11 && a10))
    let c11 := xor (a10 && b01) (b10 && a01)
    let s00 := xor (xor (c00 && c00) (c01 && c10)) c00
    let s01 := xor (xor (c00 && c01) (c01 && c11)) c01
    let s10 := xor (xor (c10 && c00) (c11 && c10)) c10
    let s11 := xor (xor (c10 && c01) (c11 && c11)) c11
    commutatorSqAdd (bitsToMat2F2 a00 a01 a10 a11) (bitsToMat2F2 b00 b01 b10 b11) =
      bitsToMat2F2 s00 s01 s10 s11 := by
  intro c00 c01 c10 c11 s00 s01 s10 s11
  have hcomm :
      bitsToMat2F2 a00 a01 a10 a11 * bitsToMat2F2 b00 b01 b10 b11 -
        bitsToMat2F2 b00 b01 b10 b11 * bitsToMat2F2 a00 a01 a10 a11 =
      bitsToMat2F2 c00 c01 c10 c11 := by
    have hadd : ∀ u : ZMod 2, u + u = 0 := fun u => by fin_cases u <;> decide
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, bitsToMat2F2,
        Matrix.of_apply, Fin.val_zero, Fin.val_one,
        c00, c01, c10, c11, boolToF2_xor, boolToF2_and, zmod2_sub_eq_add]
    · have : boolToF2 a00 * boolToF2 b00 + boolToF2 a01 * boolToF2 b10 +
          (boolToF2 b00 * boolToF2 a00 + boolToF2 b01 * boolToF2 a10) =
          (boolToF2 a00 * boolToF2 b00 + boolToF2 a00 * boolToF2 b00) +
          (boolToF2 a01 * boolToF2 b10 + boolToF2 b01 * boolToF2 a10) := by ring
      rw [this, hadd, zero_add]
    · have : boolToF2 a10 * boolToF2 b01 + boolToF2 a11 * boolToF2 b11 +
          (boolToF2 b10 * boolToF2 a01 + boolToF2 b11 * boolToF2 a11) =
          (boolToF2 a11 * boolToF2 b11 + boolToF2 a11 * boolToF2 b11) +
          (boolToF2 a10 * boolToF2 b01 + boolToF2 b10 * boolToF2 a01) := by ring
      rw [this, hadd, zero_add]
  unfold commutatorSqAdd
  rw [hcomm, sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, bitsToMat2F2,
      Matrix.of_apply, Fin.val_zero, Fin.val_one,
      s00, s01, s10, s11, boolToF2_xor, boolToF2_and]

private theorem commSqAddNeZeroBool4_iff (x y : Bool4) :
    commSqAddNeZeroBool4 x y = true ↔
      commutatorSqAdd (bool4ToMat2F2 x) (bool4ToMat2F2 y) ≠ 0 := by
  unfold commSqAddNeZeroBool4 bool4ToMat2F2 commSqAddNeZeroBool
  rw [commSqAdd_bits_eq]
  have hzero : ∀ s00 s01 s10 s11 : Bool,
      (s00 || s01 || s10 || s11) = true ↔ bitsToMat2F2 s00 s01 s10 s11 ≠ 0 := by
    intro s00 s01 s10 s11
    constructor
    · intro hor h0
      have h00 : boolToF2 s00 = 0 := by simpa [bitsToMat2F2] using congrFun (congrFun h0 0) 0
      have h01 : boolToF2 s01 = 0 := by simpa [bitsToMat2F2] using congrFun (congrFun h0 0) 1
      have h10 : boolToF2 s10 = 0 := by simpa [bitsToMat2F2] using congrFun (congrFun h0 1) 0
      have h11 : boolToF2 s11 = 0 := by simpa [bitsToMat2F2] using congrFun (congrFun h0 1) 1
      rw [boolToF2_eq_zero_iff] at h00 h01 h10 h11
      simp [h00, h01, h10, h11] at hor
    · intro hne
      by_contra hfalse
      have h00 : s00 = false := by cases s00 <;> simp_all
      have h01 : s01 = false := by cases s01 <;> simp_all
      have h10 : s10 = false := by cases s10 <;> simp_all
      have h11 : s11 = false := by cases s11 <;> simp_all
      apply hne
      ext i j
      fin_cases i <;> fin_cases j <;> simp [bitsToMat2F2, boolToF2, h00, h01, h10, h11]
  exact hzero _ _ _ _

private theorem sum_bool4_eq (f : Bool4 → ℕ) :
    (∑ x : Bool4, f x) =
      (f (false, false, false, false) + f (false, false, false, true) +
       f (false, false, true, false) + f (false, false, true, true)) +
      (f (false, true, false, false) + f (false, true, false, true) +
       f (false, true, true, false) + f (false, true, true, true)) +
      (f (true, false, false, false) + f (true, false, false, true) +
       f (true, false, true, false) + f (true, false, true, true)) +
      (f (true, true, false, false) + f (true, true, false, true) +
       f (true, true, true, false) + f (true, true, true, true)) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  ring

private def countBool4Row (x : Bool4) : ℕ :=
  (if commSqAddNeZeroBool4 x (false, false, false, false) then 1 else 0) +
  (if commSqAddNeZeroBool4 x (false, false, false, true) then 1 else 0) +
  (if commSqAddNeZeroBool4 x (false, false, true, false) then 1 else 0) +
  (if commSqAddNeZeroBool4 x (false, false, true, true) then 1 else 0) +
  ((if commSqAddNeZeroBool4 x (false, true, false, false) then 1 else 0) +
   (if commSqAddNeZeroBool4 x (false, true, false, true) then 1 else 0) +
   (if commSqAddNeZeroBool4 x (false, true, true, false) then 1 else 0) +
   (if commSqAddNeZeroBool4 x (false, true, true, true) then 1 else 0)) +
  ((if commSqAddNeZeroBool4 x (true, false, false, false) then 1 else 0) +
   (if commSqAddNeZeroBool4 x (true, false, false, true) then 1 else 0) +
   (if commSqAddNeZeroBool4 x (true, false, true, false) then 1 else 0) +
   (if commSqAddNeZeroBool4 x (true, false, true, true) then 1 else 0)) +
  ((if commSqAddNeZeroBool4 x (true, true, false, false) then 1 else 0) +
   (if commSqAddNeZeroBool4 x (true, true, false, true) then 1 else 0) +
   (if commSqAddNeZeroBool4 x (true, true, true, false) then 1 else 0) +
   (if commSqAddNeZeroBool4 x (true, true, true, true) then 1 else 0))

/-- **Exact Nonzero Witness Count for `Remark 4.3`:**
Among all `256` pairs `(A, B) ∈ Mat_{2,2}(ZMod 2)^2`, **exactly `144`** satisfy
`[A, B]^2 + [A, B] ≠ 0`. -/
theorem commutatorSqAdd_nonzero_count_f2 :
    (Finset.univ.filter fun p : Matrix (Fin 2) (Fin 2) (ZMod 2) × Matrix (Fin 2) (Fin 2) (ZMod 2) =>
      commutatorSqAdd p.1 p.2 ≠ 0).card = 144 := by
  let e := Equiv.prodCongr equivBool4Mat2F2 equivBool4Mat2F2
  rw [Finset.card_filter, ← e.sum_comp
    (fun p : Matrix (Fin 2) (Fin 2) (ZMod 2) × Matrix (Fin 2) (Fin 2) (ZMod 2) =>
      if commutatorSqAdd p.1 p.2 ≠ 0 then (1 : ℕ) else 0)]
  have hterm : ∀ p : Bool4 × Bool4,
      (if commutatorSqAdd (e p).1 (e p).2 ≠ 0 then (1 : ℕ) else 0) =
        if commSqAddNeZeroBool4 p.1 p.2 = true then 1 else 0 := by
    intro p
    have hiff : commutatorSqAdd (e p).1 (e p).2 ≠ 0 ↔ commSqAddNeZeroBool4 p.1 p.2 = true :=
      (commSqAddNeZeroBool4_iff p.1 p.2).symm
    by_cases hb : commSqAddNeZeroBool4 p.1 p.2 = true
    · simp [hb, hiff.mpr hb]
    · have hnot : ¬ (commutatorSqAdd (e p).1 (e p).2 ≠ 0) := fun h => hb (hiff.mp h)
      simp [hb, hnot]
  simp_rw [hterm]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ x : Bool4,
      (∑ y : Bool4, if commSqAddNeZeroBool4 x y = true then 1 else 0) = countBool4Row x := by
    intro x
    rw [sum_bool4_eq]
    rfl
  simp_rw [hinner]
  rw [sum_bool4_eq]
  decide

/-- The `6 × 6` core Higman linear matrix `L_f(d, a, b)` underlying Remark 4.3 (index `0 = d`,
index `1 = a`, index `2 = b`):
`[[M, M], [M, E_{22}]]` where `M = !![0, d, a; -d, 0, b; a, b, 0]` and `E_{22} = diag(0, 0, d)`. -/
def remark43Higman (R : Type*) [Ring R] : LinMat R 3 6 6
  | ⟨0, _⟩ => Matrix.of fun i j =>
      match i.val, j.val with
      | 0, 1 | 0, 4 | 3, 1 | 5, 5 => 1
      | 1, 0 | 1, 3 | 4, 0 => -1
      | _, _ => 0
  | ⟨1, _⟩ => Matrix.of fun i j =>
      match i.val, j.val with
      | 0, 2 | 0, 5 | 2, 0 | 2, 3 | 3, 2 | 5, 0 => 1
      | _, _ => 0
  | ⟨2, _⟩ => Matrix.of fun i j =>
      match i.val, j.val with
      | 1, 2 | 1, 5 | 2, 1 | 2, 4 | 4, 2 | 5, 1 => 1
      | _, _ => 0

/-- **Repaired `Remark 4.3` `7 × 7` Linear Matrix (dropping phantom parameter `c`):**
`remark43LinMat R := padLinMat (remark43Higman R) 1` in the `3` parameters `(d, a, b)`. -/
def remark43LinMat (R : Type*) [Ring R] : LinMat R 3 7 7 :=
  padLinMat (remark43Higman R) 1

/-- Explicit `7 × 7` matrix displayed in Remark 4.3 evaluated at `(d, a, b)` (with the unused
phantom parameter `c` removed). -/
def remark43Matrix {R : Type*} [Ring R] (d a b : R) : Matrix (Fin 7) (Fin 7) R :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 1 | 0, 4 | 3, 1 | 5, 5 | 6, 6 => d
    | 1, 0 | 1, 3 | 4, 0 => -d
    | 0, 2 | 0, 5 | 2, 0 | 2, 3 | 3, 2 | 5, 0 => a
    | 1, 2 | 1, 5 | 2, 1 | 2, 4 | 4, 2 | 5, 1 => b
    | _, _ => 0

/-- Exact entrywise match of `linMatScalarEval (remark43LinMat R) ![d, a, b]` with the `7 × 7`
matrix `remark43Matrix d a b` displayed in Remark 4.3. -/
theorem remark43LinMat_scalarEval_eq {R : Type*} [Ring R] (d a b : R) :
    linMatScalarEval (remark43LinMat R) ![d, a, b] = remark43Matrix d a b := by
  ext i j
  simp only [linMatScalarEval, Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, remark43LinMat, padLinMat, remark43Higman, remark43Matrix, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  fin_cases i <;> fin_cases j <;> simp

-- Index equivalence splitting `Fin 6` into two `Fin 3` halves for fast `2 × 2` block algebra.
private def fin6EquivSum3 : Fin 6 ≃ Fin 3 ⊕ Fin 3 where
  toFun i := if h : i.val < 3 then Sum.inl ⟨i.val, h⟩ else Sum.inr ⟨i.val - 3, by omega⟩
  invFun
    | Sum.inl k => ⟨k.val, by omega⟩
    | Sum.inr k => ⟨k.val + 3, by omega⟩
  left_inv i := by
    ext
    by_cases h : i.val < 3
    · simp [h]
    · simp [h]; omega
  right_inv x := by
    cases x with
    | inl k => simp [k.isLt]
    | inr k =>
      have hk : ¬ k.val + 3 < 3 := by omega
      simp [hk]

-- Lifts a `2 × 2` block matrix of `3 × 3` matrices over `Mat_d(R)` to `Mat_{6d}(R)`.
private def liftBlock6 {R : Type*} {d : ℕ}
    (M : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) (Matrix (Fin d) (Fin d) R)) :
    Matrix (Fin 6 × Fin d) (Fin 6 × Fin d) R :=
  Matrix.of fun p q => M (fin6EquivSum3 p.1) (fin6EquivSum3 q.1) p.2 q.2

private theorem liftBlock6_one {R : Type*} [Ring R] {d : ℕ} :
    liftBlock6 (1 : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) (Matrix (Fin d) (Fin d) R)) = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases hij : i = j
  · subst hij; simp [liftBlock6, Matrix.one_apply]
  · simp [liftBlock6, Matrix.one_apply, hij]

private theorem liftBlock6_mul {R : Type*} [Ring R] {d : ℕ}
    (M N : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) (Matrix (Fin d) (Fin d) R)) :
    liftBlock6 (M * N) = liftBlock6 M * liftBlock6 N := by
  ext ⟨i, a⟩ ⟨k, c⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [liftBlock6, Matrix.of_apply, Matrix.mul_apply, Matrix.sum_apply]
  exact (Equiv.sum_comp fin6EquivSum3
    (fun x => ∑ y, M (fin6EquivSum3 i) x a y * N x (fin6EquivSum3 k) y c)).symm

private theorem liftBlock6_isUnit {R : Type*} [Ring R] {d : ℕ}
    {M : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) (Matrix (Fin d) (Fin d) R)}
    (hM : IsUnit M) : IsUnit (liftBlock6 M) := by
  obtain ⟨u, rfl⟩ := hM
  refine ⟨⟨liftBlock6 u.val, liftBlock6 u.inv, ?_, ?_⟩, rfl⟩
  · rw [← liftBlock6_mul, u.val_inv, liftBlock6_one]
  · rw [← liftBlock6_mul, u.inv_val, liftBlock6_one]

private def diag3 {S : Type*} [Zero S] (x y z : S) : Matrix (Fin 3) (Fin 3) S :=
  Matrix.diagonal ![x, y, z]

private theorem diag3_mul {S : Type*} [Semiring S] (a₁ a₂ a₃ b₁ b₂ b₃ : S) :
    diag3 a₁ a₂ a₃ * diag3 b₁ b₂ b₃ = diag3 (a₁ * b₁) (a₂ * b₂) (a₃ * b₃) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag3]

private theorem diag3_add {S : Type*} [AddZeroClass S] (a₁ a₂ a₃ b₁ b₂ b₃ : S) :
    diag3 a₁ a₂ a₃ + diag3 b₁ b₂ b₃ = diag3 (a₁ + b₁) (a₂ + b₂) (a₃ + b₃) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag3]

private theorem diag3_one {S : Type*} [Zero S] [One S] :
    diag3 (1 : S) 1 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag3]

private theorem diag3_zero {S : Type*} [Zero S] :
    diag3 (0 : S) 0 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag3]

private def rem43M3 {S : Type*} [Ring S] (A B : S) : Matrix (Fin 3) (Fin 3) S :=
  !![0, 1, A; -1, 0, B; A, B, 0]

private def rem43E3 {S : Type*} [Ring S] : Matrix (Fin 3) (Fin 3) S :=
  diag3 0 0 1

private def rem43P3 {S : Type*} [Ring S] (A B : S) : Matrix (Fin 3) (Fin 3) S :=
  !![0, -1, 0; 1, 0, 0; -B, A, 1]

private def rem43P3Inv {S : Type*} [Ring S] (A B : S) : Matrix (Fin 3) (Fin 3) S :=
  !![0, 1, 0; -1, 0, 0; A, B, 1]

private def rem43Q3 {S : Type*} [Ring S] (A B : S) : Matrix (Fin 3) (Fin 3) S :=
  !![1, 0, B; 0, 1, -A; 0, 0, 1]

private def rem43Q3Inv {S : Type*} [Ring S] (A B : S) : Matrix (Fin 3) (Fin 3) S :=
  !![1, 0, -B; 0, 1, A; 0, 0, 1]

private theorem rem43P3_mul_inv {S : Type*} [Ring S] (A B : S) :
    rem43P3 A B * rem43P3Inv A B = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rem43P3, rem43P3Inv, Matrix.mul_apply, Fin.sum_univ_three]

private theorem rem43P3Inv_mul {S : Type*} [Ring S] (A B : S) :
    rem43P3Inv A B * rem43P3 A B = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rem43P3, rem43P3Inv, Matrix.mul_apply, Fin.sum_univ_three]

private theorem rem43Q3_mul_inv {S : Type*} [Ring S] (A B : S) :
    rem43Q3 A B * rem43Q3Inv A B = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rem43Q3, rem43Q3Inv, Matrix.mul_apply, Fin.sum_univ_three]

private theorem rem43Q3Inv_mul {S : Type*} [Ring S] (A B : S) :
    rem43Q3Inv A B * rem43Q3 A B = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rem43Q3, rem43Q3Inv, Matrix.mul_apply, Fin.sum_univ_three]

private theorem rem43P3_mul_M3_mul_Q3 {S : Type*} [Ring S] (A B : S) :
    rem43P3 A B * rem43M3 A B * rem43Q3 A B = diag3 1 1 (A * B - B * A) := by
  have hL : rem43P3 A B * rem43M3 A B = !![1, 0, -B; 0, 1, A; 0, 0, A * B - B * A] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rem43P3, rem43M3, Matrix.mul_apply, Fin.sum_univ_three, sub_eq_add_neg, add_comm]
  rw [hL]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rem43Q3, diag3, Matrix.mul_apply, Fin.sum_univ_three]

private theorem rem43P3_mul_E3_mul_Q3 {S : Type*} [Ring S] (A B : S) :
    rem43P3 A B * rem43E3 * rem43Q3 A B = rem43E3 := by
  have hL : rem43P3 A B * rem43E3 = rem43E3 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rem43P3, rem43E3, diag3, Matrix.mul_apply, Fin.sum_univ_three]
  rw [hL]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rem43E3, rem43Q3, diag3, Matrix.mul_apply, Fin.sum_univ_three]

private def rem43P3Blk {S : Type*} [Ring S] (A B : S) :
    Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) S :=
  Matrix.fromBlocks (rem43P3 A B) 0 0 (rem43P3 A B)

private def rem43Q3Blk {S : Type*} [Ring S] (A B : S) :
    Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) S :=
  Matrix.fromBlocks (rem43Q3 A B) 0 0 (rem43Q3 A B)

private theorem rem43P3Blk_isUnit {S : Type*} [Ring S] (A B : S) :
    IsUnit (rem43P3Blk A B) := by
  refine ⟨⟨rem43P3Blk A B, Matrix.fromBlocks (rem43P3Inv A B) 0 0 (rem43P3Inv A B), ?_, ?_⟩, rfl⟩
  · simp [rem43P3Blk, Matrix.fromBlocks_multiply, rem43P3_mul_inv, Matrix.fromBlocks_one]
  · simp [rem43P3Blk, Matrix.fromBlocks_multiply, rem43P3Inv_mul, Matrix.fromBlocks_one]

private theorem rem43Q3Blk_isUnit {S : Type*} [Ring S] (A B : S) :
    IsUnit (rem43Q3Blk A B) := by
  refine ⟨⟨rem43Q3Blk A B, Matrix.fromBlocks (rem43Q3Inv A B) 0 0 (rem43Q3Inv A B), ?_, ?_⟩, rfl⟩
  · simp [rem43Q3Blk, Matrix.fromBlocks_multiply, rem43Q3_mul_inv, Matrix.fromBlocks_one]
  · simp [rem43Q3Blk, Matrix.fromBlocks_multiply, rem43Q3Inv_mul, Matrix.fromBlocks_one]

private def rem43PMidBlk {S : Type*} [Ring S] (C : S) :
    Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) S :=
  Matrix.fromBlocks 0 1 1 (diag3 (-1) (-1) (-C))

private def rem43PMidBlkInv {S : Type*} [Ring S] (C : S) :
    Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) S :=
  Matrix.fromBlocks (diag3 1 1 C) 1 1 0

private def rem43QMidBlk {S : Type*} [Ring S] (C : S) :
    Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) S :=
  Matrix.fromBlocks (diag3 1 1 0) (diag3 0 0 1) (diag3 0 0 1) (diag3 1 1 (-C))

private def rem43QMidBlkInv {S : Type*} [Ring S] (C : S) :
    Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) S :=
  Matrix.fromBlocks (diag3 1 1 C) (diag3 0 0 1) (diag3 0 0 1) (diag3 1 1 0)

private theorem rem43PMidBlk_isUnit {S : Type*} [Ring S] (C : S) :
    IsUnit (rem43PMidBlk C) := by
  refine ⟨⟨rem43PMidBlk C, rem43PMidBlkInv C, ?_, ?_⟩, rfl⟩
  · simp [rem43PMidBlk, rem43PMidBlkInv, Matrix.fromBlocks_multiply,
      diag3_add, diag3_zero, Matrix.fromBlocks_one]
  · simp [rem43PMidBlk, rem43PMidBlkInv, Matrix.fromBlocks_multiply,
      diag3_add, diag3_zero, Matrix.fromBlocks_one]

private theorem rem43QMidBlk_isUnit {S : Type*} [Ring S] (C : S) :
    IsUnit (rem43QMidBlk C) := by
  refine ⟨⟨rem43QMidBlk C, rem43QMidBlkInv C, ?_, ?_⟩, rfl⟩
  · simp [rem43QMidBlk, rem43QMidBlkInv, Matrix.fromBlocks_multiply,
      diag3_mul, diag3_add, diag3_one, diag3_zero, Matrix.fromBlocks_one]
  · simp [rem43QMidBlk, rem43QMidBlkInv, Matrix.fromBlocks_multiply,
      diag3_mul, diag3_add, diag3_one, diag3_zero, Matrix.fromBlocks_one]

private theorem rem43_blk_step1 {S : Type*} [Ring S] (A B : S) :
    rem43P3Blk A B *
        Matrix.fromBlocks (rem43M3 A B) (rem43M3 A B) (rem43M3 A B) rem43E3 *
        rem43Q3Blk A B =
      Matrix.fromBlocks (diag3 1 1 (A * B - B * A)) (diag3 1 1 (A * B - B * A))
        (diag3 1 1 (A * B - B * A)) rem43E3 := by
  simp [rem43P3Blk, rem43Q3Blk, Matrix.fromBlocks_multiply,
    rem43P3_mul_M3_mul_Q3, rem43P3_mul_E3_mul_Q3]

private theorem rem43_blk_step2 {S : Type*} [Ring S] (C : S) :
    rem43PMidBlk C *
        Matrix.fromBlocks (diag3 1 1 C) (diag3 1 1 C) (diag3 1 1 C) rem43E3 *
        rem43QMidBlk C =
      Matrix.fromBlocks 1 0 0 (diag3 1 1 (C - C ^ 2)) := by
  have h1 : rem43PMidBlk C *
      Matrix.fromBlocks (diag3 1 1 C) (diag3 1 1 C) (diag3 1 1 C) rem43E3 =
      Matrix.fromBlocks (diag3 1 1 C) (diag3 0 0 1)
        (diag3 0 0 (C - C ^ 2)) (diag3 1 1 0) := by
    simp [rem43PMidBlk, rem43E3, Matrix.fromBlocks_multiply, diag3_mul, diag3_add,
      sq, sub_eq_add_neg]
  rw [h1]
  simp [rem43QMidBlk, Matrix.fromBlocks_multiply, diag3_mul, diag3_add, diag3_one, diag3_zero]

private theorem fin6EquivSum3_symm_inl_val (x : Fin 3) :
    (fin6EquivSum3.symm (Sum.inl x)).val = x.val := rfl

private theorem fin6EquivSum3_symm_inr_val (x : Fin 3) :
    (fin6EquivSum3.symm (Sum.inr x)).val = x.val + 3 := rfl

private theorem remark43Higman_eval_eq_liftBlock {R : Type*} [Ring R] {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) R) :
    linMatEval (remark43Higman R) (Fin.cons 1 ![A, B]) =
      liftBlock6 (Matrix.fromBlocks (rem43M3 A B) (rem43M3 A B) (rem43M3 A B) rem43E3) := by
  have h0 : (Fin.cons (1 : Matrix (Fin d) (Fin d) R) ![A, B] : Fin 3 → _) 0 = 1 := by simp
  have h1 : (Fin.cons (1 : Matrix (Fin d) (Fin d) R) ![A, B] : Fin 3 → _) 1 = A := by simp
  have h2 : (Fin.cons (1 : Matrix (Fin d) (Fin d) R) ![A, B] : Fin 3 → _) 2 = B := by simp
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [linMatEval, Fin.sum_univ_three, Matrix.add_apply, Matrix.kroneckerMap_apply,
    h0, h1, h2, liftBlock6, Matrix.of_apply]
  obtain ⟨x, rfl⟩ := fin6EquivSum3.symm.surjective i
  obtain ⟨y, rfl⟩ := fin6EquivSum3.symm.surjective j
  simp only [Equiv.apply_symm_apply]
  rcases x with x | x <;> rcases y with y | y
  · simp only [Matrix.fromBlocks_apply₁₁, remark43Higman, Matrix.of_apply,
      fin6EquivSum3_symm_inl_val, rem43M3]
    fin_cases x <;> fin_cases y <;>
      simp only [zero_mul, one_mul, neg_mul, zero_add, add_zero] <;> rfl
  · simp only [Matrix.fromBlocks_apply₁₂, remark43Higman, Matrix.of_apply,
      fin6EquivSum3_symm_inl_val, fin6EquivSum3_symm_inr_val, rem43M3]
    fin_cases x <;> fin_cases y <;>
      simp only [zero_mul, one_mul, neg_mul, zero_add, add_zero] <;> rfl
  · simp only [Matrix.fromBlocks_apply₂₁, remark43Higman, Matrix.of_apply,
      fin6EquivSum3_symm_inl_val, fin6EquivSum3_symm_inr_val, rem43M3]
    fin_cases x <;> fin_cases y <;>
      simp only [zero_mul, one_mul, neg_mul, zero_add, add_zero] <;> rfl
  · simp only [Matrix.fromBlocks_apply₂₂, remark43Higman, Matrix.of_apply,
      fin6EquivSum3_symm_inr_val, rem43E3, diag3]
    fin_cases x <;> fin_cases y <;>
      simp only [Matrix.diagonal_apply, Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceIte,
        zero_mul, one_mul, zero_add, add_zero] <;> rfl

private theorem liftBlock6_normalForm {R : Type*} [Ring R] {d : ℕ}
    (X : Matrix (Fin d) (Fin d) R) :
    liftBlock6 (Matrix.fromBlocks (1 : Matrix (Fin 3) (Fin 3) (Matrix (Fin d) (Fin d) R))
      0 0 (diag3 1 1 X)) = higmanNormalForm 6 d X := by
  ext ⟨i, a⟩ ⟨j, b⟩
  obtain ⟨x, rfl⟩ := fin6EquivSum3.symm.surjective i
  obtain ⟨y, rfl⟩ := fin6EquivSum3.symm.surjective j
  simp only [liftBlock6, Matrix.of_apply, Equiv.apply_symm_apply, higmanNormalForm]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte]
    rcases x with x | x
    · simp only [Matrix.fromBlocks_apply₁₁, Matrix.one_apply_eq, fin6EquivSum3_symm_inl_val]
      have hne : ¬ x.val + 1 = 6 := by omega
      simp only [hne, ↓reduceIte]
    · simp only [Matrix.fromBlocks_apply₂₂, diag3, Matrix.diagonal_apply_eq,
        fin6EquivSum3_symm_inr_val]
      fin_cases x <;>
        simp only [Nat.reduceEqDiff, ↓reduceIte] <;> rfl
  · have hne : fin6EquivSum3.symm x ≠ fin6EquivSum3.symm y :=
      fun h => hxy (fin6EquivSum3.symm.injective h)
    simp only [hne, ↓reduceIte]
    rcases x with x | x <;> rcases y with y | y
    · have hne' : x ≠ y := fun h => hxy (congrArg Sum.inl h)
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.one_apply_ne hne', Matrix.zero_apply]
    · simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    · have hne' : x ≠ y := fun h => hxy (congrArg Sum.inr h)
      simp only [Matrix.fromBlocks_apply₂₂, diag3, Matrix.diagonal_apply_ne _ hne',
        Matrix.zero_apply]

/-- **Universal Ring-Theoretic Higman Linearization Theorem for `Remark 4.3`:**
Over EVERY ring `R` and EVERY blow-up dimension `d`, `remark43Higman R` is a `6 × 6` Higman
linearization of `(A, B) ↦ [A, B] - [A, B]^2` (which equals `[A, B]^2 + [A, B]` over `ZMod 2`). -/
theorem remark43Higman_isHigmanLinearizationAt {R : Type*} [Ring R] (d : ℕ) :
    IsHigmanLinearizationAt (remark43Higman R)
      (fun M : Fin 2 → Matrix (Fin d) (Fin d) R =>
        (M 0 * M 1 - M 1 * M 0) - (M 0 * M 1 - M 1 * M 0) ^ 2) := by
  intro M
  let A := M 0
  let B := M 1
  let C := A * B - B * A
  have hM : M = ![A, B] := by
    funext i; fin_cases i <;> rfl
  refine ⟨liftBlock6 (rem43PMidBlk C * rem43P3Blk A B),
    liftBlock6 (rem43Q3Blk A B * rem43QMidBlk C),
    liftBlock6_isUnit ((rem43PMidBlk_isUnit C).mul (rem43P3Blk_isUnit A B)),
    liftBlock6_isUnit ((rem43Q3Blk_isUnit A B).mul (rem43QMidBlk_isUnit C)), ?_⟩
  rw [hM, remark43Higman_eval_eq_liftBlock, ← liftBlock6_mul, ← liftBlock6_mul]
  have hprod :
      rem43PMidBlk C * rem43P3Blk A B *
          Matrix.fromBlocks (rem43M3 A B) (rem43M3 A B) (rem43M3 A B) rem43E3 *
          (rem43Q3Blk A B * rem43QMidBlk C) =
        Matrix.fromBlocks 1 0 0 (diag3 1 1 (C - C ^ 2)) := by
    calc rem43PMidBlk C * rem43P3Blk A B *
            Matrix.fromBlocks (rem43M3 A B) (rem43M3 A B) (rem43M3 A B) rem43E3 *
            (rem43Q3Blk A B * rem43QMidBlk C)
        = rem43PMidBlk C *
            (rem43P3Blk A B *
              Matrix.fromBlocks (rem43M3 A B) (rem43M3 A B) (rem43M3 A B) rem43E3 *
              rem43Q3Blk A B) * rem43QMidBlk C := by simp only [Matrix.mul_assoc]
      _ = rem43PMidBlk C *
            Matrix.fromBlocks (diag3 1 1 C) (diag3 1 1 C) (diag3 1 1 C) rem43E3 *
            rem43QMidBlk C := by rw [rem43_blk_step1]
      _ = Matrix.fromBlocks 1 0 0 (diag3 1 1 (C - C ^ 2)) := rem43_blk_step2 C
  rw [hprod, liftBlock6_normalForm]
  rfl

/-- Over `ZMod 2`, `remark43Higman (ZMod 2)` is a universal Higman linearization of
`commutatorSqAddPoly (ZMod 2)` (`[T_1, T_2]^2 + [T_1, T_2]`). -/
theorem remark43Higman_isHigmanLinearization_f2 :
    IsHigmanLinearization (remark43Higman (ZMod 2)) (commutatorSqAddPoly (ZMod 2)) := by
  intro d M
  have h := remark43Higman_isHigmanLinearizationAt (R := ZMod 2) d M
  dsimp only at h ⊢
  have heq : (M 0 * M 1 - M 1 * M 0) - (M 0 * M 1 - M 1 * M 0) ^ 2 =
      ncEval 2 d (commutatorSqAddPoly (ZMod 2)) M := by
    rw [ncEval_commutatorSqAddPoly]
    unfold commutatorSqAdd
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, zmod2_sub_eq_add, add_comm]
  rwa [heq] at h

/-- The repaired `3`-parameter `7 × 7` space `subspaceOfLinMat (remark43LinMat (ZMod 2))` has
exact dimension `3` over `ZMod 2` (confirming that the phantom variable `c` in the paper is
unused). -/
theorem remark43_finrank_eq_three :
    Module.finrank (ZMod 2) (subspaceOfLinMat (remark43LinMat (ZMod 2))) = 3 := by
  let D := remark43LinMat (ZMod 2)
  let f : (Fin 3 → ZMod 2) →ₗ[ZMod 2] subspaceOfLinMat D :=
    { toFun := fun v => ⟨linMatScalarEval D v, (mem_subspaceOfLinMat_iff D _).mpr ⟨v, rfl⟩⟩
      map_add' := fun u v => by
        apply Subtype.ext
        simp [linMatScalarEval, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        apply Subtype.ext
        simp [linMatScalarEval, mul_smul, Finset.smul_sum] }
  have hsurj : Function.Surjective f := by
    rintro ⟨M, hM⟩
    obtain ⟨v, rfl⟩ := (mem_subspaceOfLinMat_iff D M).mp hM
    exact ⟨v, rfl⟩
  have hinj : Function.Injective f := by
    intro u v huv
    have hmat : linMatScalarEval D u = linMatScalarEval D v := congrArg Subtype.val huv
    have hu : u = ![u 0, u 1, u 2] := by funext i; fin_cases i <;> rfl
    have hv : v = ![v 0, v 1, v 2] := by funext i; fin_cases i <;> rfl
    rw [hu, hv, remark43LinMat_scalarEval_eq, remark43LinMat_scalarEval_eq] at hmat
    have h0 : u 0 = v 0 := by simpa [remark43Matrix] using congrFun (congrFun hmat 0) 1
    have h1 : u 1 = v 1 := by simpa [remark43Matrix] using congrFun (congrFun hmat 0) 2
    have h2 : u 2 = v 2 := by simpa [remark43Matrix] using congrFun (congrFun hmat 1) 2
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  let e := LinearEquiv.ofBijective f ⟨hinj, hsurj⟩
  rw [← e.finrank_eq, Module.finrank_pi, Fintype.card_fin]

/-- **Complete Inline Zero-Black-Box `Remark 4.3` Theorem:**
For the repaired `3`-parameter `7 × 7` space `X := subspaceOfLinMat (remark43LinMat (ZMod 2))`:
1. `Module.finrank (ZMod 2) X = 3`,
2. `rk(X^{2,2}) = 13` (uniquely forced by `12 < rk(X^{2,2}) < 14` via Corollary 3.3!), and
3. `¬ SatisfiesRegularityAt X 2` (`2 ∤ 13`). -/
theorem remark43_complete_f2 :
    let X := subspaceOfLinMat (remark43LinMat (ZMod 2))
    Module.finrank (ZMod 2) X = 3 ∧
    subspaceBlowupRank X 2 2 = 13 ∧
    ¬ SatisfiesRegularityAt X 2 := by
  intro X
  have hsing : ∀ A : Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod 2),
      (ncEval 2 2 (commutatorSqAddPoly (ZMod 2)) A).det = 0 := by
    intro A
    rw [ncEval_commutatorSqAddPoly]
    exact commutatorSqAdd_det_eq_zero_f2 (A 0) (A 1)
  have hnz : ncEval 2 2 (commutatorSqAddPoly (ZMod 2)) ≠ 0 := by
    intro h0
    have hval := congrFun h0 ![!![1, 0; 0, 0], !![0, 1; 0, 0]]
    rw [ncEval_commutatorSqAddPoly] at hval
    exact commutatorSqAdd_nonzero_witness_f2.2 hval
  have hcor := corollary_3_3_freeAlgebra (K := ZMod 2) (d := 2) (r := 1) (by decide) (by decide)
    (remark43Higman (ZMod 2)) (commutatorSqAddPoly (ZMod 2))
    remark43Higman_isHigmanLinearization_f2 hsing hnz
  have h13 : subspaceBlowupRank X 2 2 = 13 := by
    have hlo : 12 < subspaceBlowupRank X 2 2 := hcor.1
    have hhi : subspaceBlowupRank X 2 2 < 14 := hcor.2.1
    omega
  exact ⟨remark43_finrank_eq_three, h13, hcor.2.2⟩

end PNP.DM20RefutationAndF2CommutatorCore
