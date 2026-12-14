/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Rubei24InlineLowerRankCore
import PNP.Rubei24AffineRankRangeTheorem
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Alternating Matrix Rank-Range Bounds (`Theorem 12`) and Row-Echelon Bounds (`Prop. 17`, `Theorem 13`)

This module completes the formalization of Elena Rubei, *Affine subspaces of matrices with rank in
a range*, *The Electronic Journal of Linear Algebra*, Vol. 40 (2024),
`doi:10.13001/ela.2024.8817` (`arXiv:2405.04694`), with full formal refutations and repairs:

1. **Alternating Sharpness, Repaired Piecewise `Theorem 12`, and Refutations (`Section 1`):**
   - `exists_alt_sharp_lower_rank_subspace`: over EVERY field `K` (including `char(K) = 2`), for
     all even `s ≤ n`, constructs an explicit alternating affine subspace `S` with `HasMinRank S s`,
     `stdAltBlock K n m ∈ S` for every `s ≤ 2m ≤ n`, and exact dimension
     `n * (n - 1) / 2 - s^2 / 4`.
   - `theorem12_repaired_piecewise`: repairs Rubei's published `Theorem 12` over ANY field `K`
     with `|K| ≥ r + 2` (dropping the unnecessary `char(K) ≠ 2` hypothesis via symplectic
     hyperbolic polarization):
     - for `n = r + 1`: sharp exact bound `r * (r + 1) / 2 - s^2 / 4`
       (`theorem12_exact_at_n_eq_r_add_one`);
     - for `n = r` or `n ≥ r + 2`: `(n - 1) * (r / 2) - s^2 / 4`
       (`theorem12_upper_bound_ne_succ`, exact at `n = r` via `theorem12_exact_at_n_eq_r`).
   - Formal refutations of Rubei's unguarded printed `Theorem 12` at `n = r + 1` over every field:
     `theorem12_refutation_n3_s2_r2` (`dim = 2 > 1`),
     `theorem12_refutation_n5_s4_r4` (`dim = 6 > 4`),
     `theorem12_refutation_n3_s0_r2` (`dim = 3 > 2`), plus `theorem12_eq5_diag_degeneracy`
     documenting the `i = j` degeneracy of Eq. `(5)`.
2. **Row-Echelon Form, `Proposition 17`, and `GF(2)` Sharpness (`Section 2`):**
   - Formalizes `IsRowEchelon`, right-addition column elimination `colClearMat` (unit upper
     triangular, preserving `IsRowEchelon`, exact leading pivots, and lower rows), `rowSupportZ`
     (fixing the `1..n` -> `1..m` index typo), and `proposition17_row_echelon_common_pivots`.
   - `proposition17_gf2_sharpness_witness`: explicit `2 × 4` constant-rank-`2` row-echelon affine
     subspace over `ZMod 2` (`|K| = 2 < r + 1 = 3`) with `j_0 = 0, j_1 = 2` where no single matrix
     simultaneously attains both minimal pivots.
3. **Repaired `Theorem 13` (`Section 3`):**
   - `theorem13_const_rank_exact`: for `s = r ≤ min m n` and `|K| ≥ r + 1`, exact dimension
     `r * n - r * (r + 1) / 2`.
   - `theorem13_strict_range_upper_bound`: for `s < r ≤ min m n` and `|K| ≥ r + 1`, upper bound
     `r * n - r * (r + 1) / 2 + 1`.
   - `theorem13_strict_range_repaired_lower_bound`: for `s < r ≤ min m n` over EVERY field `K`,
     repaired diagonal-copy construction `M i j = if i ≤ j then v (j - i) else 0` (`s ≤ i < r`)
     attaining `IsRowEchelon`, `InAffRankRange S s r`, and exact dimension
     `s * n - s * (s + 1) / 2 + (n - s)`, together with `theorem13_printed_L716_collision_witness`
     documenting the boundary collision in the printed indexing.
-/

set_option autoImplicit false

namespace PNP.Rubei24AntisymAndEchelonRankBounds

open scoped BigOperators Matrix
open PNP.Rubei24InlineLowerRankCore
open PNP.Rubei24AffineRankRangeTheorem
open PNP.LandsbergExactMatMulRankCore (rank_ge_of_invertible_submatrix)

/-! ## Section 1: Alternating Sharpness, Repaired `Theorem 12`, and Refutations -/

private theorem card_alt_killed {n k : Nat} (hk2 : 2 * k ≤ n) :
    ((Finset.univ.filter fun p : Fin n × Fin n => p.1.val < p.2.val).filter fun p =>
      p.1.val < 2 * k ∧ p.2.val < 2 * k ∧
      ((p.1.val % 2 = 1 ∧ p.2.val % 2 = 1) ∨
       (p.1.val % 2 = 0 ∧ p.2.val % 2 = 1 ∧ p.2.val / 2 ≤ p.1.val / 2) ∨
       (p.1.val % 2 = 1 ∧ p.2.val % 2 = 0 ∧ p.1.val / 2 ≤ p.2.val / 2))).card = k * k := by
  let g : Fin k × Fin k → Fin n × Fin n := fun p =>
    if p.1.val < p.2.val then
      (⟨2 * p.1.val + 1, by omega⟩, ⟨2 * p.2.val + 1, by omega⟩)
    else if p.1.val = p.2.val then
      (⟨2 * p.1.val, by omega⟩, ⟨2 * p.1.val + 1, by omega⟩)
    else
      (⟨2 * p.2.val + 1, by omega⟩, ⟨2 * p.1.val, by omega⟩)
  rw [show k * k = (Finset.univ : Finset (Fin k × Fin k)).card by simp]
  symm
  refine Finset.card_nbij g ?_ ?_ ?_
  · intro ⟨a, b⟩ _
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, g]
    split_ifs with hlt heq
    · dsimp only; refine ⟨by omega, by omega, by omega, Or.inl ⟨by omega, by omega⟩⟩
    · dsimp only
      refine ⟨by omega, by omega, by omega, Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)⟩
    · dsimp only
      refine ⟨by omega, by omega, by omega, Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)⟩
  · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
    have h1 : (g (a₁, b₁)).1.val = (g (a₂, b₂)).1.val :=
      congrArg (fun x : Fin n × Fin n => x.1.val) h
    have h2 : (g (a₁, b₁)).2.val = (g (a₂, b₂)).2.val :=
      congrArg (fun x : Fin n × Fin n => x.2.val) h
    have hf1 : ∀ a b : Fin k, (g (a, b)).1.val =
        if a.val < b.val then 2 * a.val + 1
        else if a.val = b.val then 2 * a.val
        else 2 * b.val + 1 := by
      intro a b; dsimp only [g]; split_ifs <;> rfl
    have hf2 : ∀ a b : Fin k, (g (a, b)).2.val =
        if a.val < b.val then 2 * b.val + 1
        else if a.val = b.val then 2 * a.val + 1
        else 2 * a.val := by
      intro a b; dsimp only [g]; split_ifs <;> rfl
    rw [hf1, hf1] at h1
    rw [hf2, hf2] at h2
    have ha : a₁.val = a₂.val := by split_ifs at h1 h2 <;> omega
    have hb : b₁.val = b₂.val := by split_ifs at h1 h2 <;> omega
    exact Prod.ext (Fin.ext ha) (Fin.ext hb)
  · intro ⟨i, j⟩ h
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at h
    rcases h with ⟨hlt, hi, hj, hcases⟩
    rcases hcases with ⟨hp, hq⟩ | ⟨hp, hq, hle⟩ | ⟨hp, hq, hle⟩
    · refine ⟨(⟨i.val / 2, by omega⟩, ⟨j.val / 2, by omega⟩),
        Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
      have hlt' : i.val / 2 < j.val / 2 := by omega
      dsimp only [g]; simp only [hlt', ↓reduceIte]
      exact Prod.ext (Fin.ext (show 2 * (i.val / 2) + 1 = i.val by omega))
        (Fin.ext (show 2 * (j.val / 2) + 1 = j.val by omega))
    · refine ⟨(⟨i.val / 2, by omega⟩, ⟨i.val / 2, by omega⟩),
        Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
      dsimp only [g]; simp only [lt_irrefl, ↓reduceIte]
      exact Prod.ext (Fin.ext (show 2 * (i.val / 2) = i.val by omega))
        (Fin.ext (show 2 * (i.val / 2) + 1 = j.val by omega))
    · refine ⟨(⟨j.val / 2, by omega⟩, ⟨i.val / 2, by omega⟩),
        Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
      have hnotlt : ¬ (j.val / 2 < i.val / 2) := by omega
      have hne : j.val / 2 ≠ i.val / 2 := by omega
      dsimp only [g]; simp only [hnotlt, hne, ↓reduceIte]
      exact Prod.ext (Fin.ext (show 2 * (i.val / 2) + 1 = i.val by omega))
        (Fin.ext (show 2 * (j.val / 2) = j.val by omega))

/-- **Unified Alternating Sharp Lower-Rank Construction (`exists_alt_sharp_lower_rank_subspace`):**
For every field `K` (including `char(K) = 2`), `n : Nat`, and even `s ≤ n`, constructs an
alternating affine subspace `S : AffMatSubspace K n n` with `HasMinRank S s`, containing
`stdAltBlock K n m` for every `s ≤ 2 * m ≤ n`, of exact dimension
`n * (n - 1) / 2 - s * s / 4`. -/
theorem exists_alt_sharp_lower_rank_subspace (K : Type*) [Field K] {n s : Nat}
    (hs_even : Even s) (hsn : s ≤ n) :
    ∃ S : AffMatSubspace K n n,
      (∀ M, S.mem M → IsAlternating M) ∧
      HasMinRank S s ∧
      (∀ m : Nat, s ≤ 2 * m → 2 * m ≤ n → S.mem (stdAltBlock K n m)) ∧
      S.dim = n * (n - 1) / 2 - s * s / 4 := by
  classical
  obtain ⟨k, rfl⟩ := hs_even
  have hk2 : 2 * k ≤ n := by omega
  have hs_eq : k + k = 2 * k := by omega
  rw [hs_eq]
  -- Direction subspace: alternating matrices whose top-left `2k × 2k` block has `0` in `(O, O)`
  -- and `0` in `(E, O)` on/below the block diagonal (`j / 2 ≤ i / 2`).
  let dirSub : Submodule K (Matrix (Fin n) (Fin n) K) :=
    { carrier := { C | IsAlternating C ∧
        (∀ i j : Fin n, i.val < 2 * k → j.val < 2 * k →
          i.val % 2 = 1 → j.val % 2 = 1 → C i j = 0) ∧
        (∀ i j : Fin n, i.val < 2 * k → j.val < 2 * k →
          i.val % 2 = 0 → j.val % 2 = 1 → j.val / 2 ≤ i.val / 2 → C i j = 0) }
      zero_mem' := ⟨⟨fun _ => rfl, fun _ _ => by simp⟩,
        fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩
      add_mem' := fun hA hB =>
        ⟨(altSubmodule K n).add_mem hA.1 hB.1,
         fun i j hi hj hp hq => by simp [hA.2.1 i j hi hj hp hq, hB.2.1 i j hi hj hp hq],
         fun i j hi hj hp hq hle => by
           simp [hA.2.2 i j hi hj hp hq hle, hB.2.2 i j hi hj hp hq hle]⟩
      smul_mem' := fun c _ hA =>
        ⟨(altSubmodule K n).smul_mem c hA.1,
         fun i j hi hj hp hq => by simp [hA.2.1 i j hi hj hp hq],
         fun i j hi hj hp hq hle => by simp [hA.2.2 i j hi hj hp hq hle]⟩ }
  let S : AffMatSubspace K n n := ⟨stdAltBlock K n k, dirSub⟩
  have hbase_alt : IsAlternating (stdAltBlock K n k) := isAlternating_stdAltBlock K n k
  have hSalt : ∀ M, S.mem M → IsAlternating M := by
    intro M hM
    have hEq : M = stdAltBlock K n k + (M - stdAltBlock K n k) := by abel
    rw [hEq]
    exact (altSubmodule K n).add_mem hbase_alt hM.1
  -- Every `M ∈ S` has top-left `2k × 2k` block with trivial kernel, hence `2 * k ≤ M.rank`.
  have hge : RankGe S (2 * k) := by
    intro M hM
    let C := M - stdAltBlock K n k
    have hC : C ∈ dirSub := hM
    have hEq : M = stdAltBlock K n k + C := by simp [C]
    let inc : Fin (2 * k) → Fin n := fun i => ⟨i.val, lt_of_lt_of_le i.isLt hk2⟩
    let subM : Matrix (Fin (2 * k)) (Fin (2 * k)) K := M.submatrix inc inc
    have hker : LinearMap.ker subM.mulVecLin = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro x hx
      have hmv : ∀ r : Fin (2 * k), ∑ j : Fin (2 * k), subM r j * x j = 0 := fun r =>
        congrFun hx r
      -- Helper for entries of `subM`.
      have hsub_eq : ∀ a b : Fin (2 * k), subM a b = stdSymplectic K k a b + C (inc a) (inc b) := by
        intro a b
        dsimp only [subM]
        rw [Matrix.submatrix_apply, hEq]
        simp [inc, stdAltBlock, stdSymplectic, a.isLt, b.isLt]
      -- Step A: `x (2 * p) = 0` for all `p < k` by strong induction on `p`.
      have heven : ∀ p : Nat, (hp : p < k) → x ⟨2 * p, by omega⟩ = 0 := by
        intro p
        induction p using Nat.strongRecOn with
        | ind p ih =>
            intro hp
            have hrow := hmv ⟨2 * p + 1, by omega⟩
            have hsingle : ∑ j : Fin (2 * k), subM ⟨2 * p + 1, by omega⟩ j * x j =
                subM ⟨2 * p + 1, by omega⟩ ⟨2 * p, by omega⟩ * x ⟨2 * p, by omega⟩ := by
              refine Finset.sum_eq_single (⟨2 * p, by omega⟩ : Fin (2 * k)) ?_
                (fun h => absurd (Finset.mem_univ _) h)
              intro j _ hne
              by_cases hjodd : j.val % 2 = 1
              · have hJ0 : stdSymplectic K k ⟨2 * p + 1, by omega⟩ j = 0 := by
                  simp only [stdSymplectic, Matrix.of_apply]
                  split_ifs
                  · omega
                  · omega
                  · rfl
                  · rfl
                have hC0 : C (inc ⟨2 * p + 1, by omega⟩) (inc j) = 0 :=
                  hC.2.1 _ _ (by dsimp [inc]; omega) j.isLt (by dsimp [inc]; omega) hjodd
                rw [hsub_eq, hJ0, hC0, add_zero, zero_mul]
              · have hjeven : j.val % 2 = 0 := by omega
                let q := j.val / 2
                have hjval : j.val = 2 * q := by omega
                have hqp : q ≠ p := fun h => hne (Fin.ext (show j.val = 2 * p by omega))
                by_cases hlt : q < p
                · have hjEq : j = ⟨2 * q, by omega⟩ := Fin.ext hjval
                  rw [hjEq, ih q hlt (by omega), mul_zero]
                · have hgt : p < q := by omega
                  have hJ0 : stdSymplectic K k ⟨2 * p + 1, by omega⟩ j = 0 := by
                    have hdiv : ¬ ((2 * p + 1) / 2 = j.val / 2) := by omega
                    simp only [stdSymplectic, Matrix.of_apply]
                    exact ite_eq_right_iff.mpr (fun h => absurd h hdiv)
                  have hC0 : C (inc ⟨2 * p + 1, by omega⟩) (inc j) = 0 := by
                    rw [hC.1.2]
                    have h0 := hC.2.2 (inc j) (inc ⟨2 * p + 1, by omega⟩)
                      j.isLt (by dsimp [inc]; omega) hjeven (by dsimp [inc]; omega)
                      (by dsimp [inc]; omega)
                    rw [h0, neg_zero]
                  rw [hsub_eq, hJ0, hC0, add_zero, zero_mul]
            rw [hsingle, hsub_eq] at hrow
            have hJval : stdSymplectic K k ⟨2 * p + 1, by omega⟩ ⟨2 * p, by omega⟩ = -1 := by
              have h1 : (2 * p + 1) / 2 = (2 * p) / 2 := by omega
              have h2 : ¬ ((2 * p + 1) % 2 = 0 ∧ (2 * p) % 2 = 1) := by omega
              have h3 : (2 * p + 1) % 2 = 1 ∧ (2 * p) % 2 = 0 := by omega
              change (if (2 * p + 1) / 2 = (2 * p) / 2 then
                if (2 * p + 1) % 2 = 0 ∧ (2 * p) % 2 = 1 then (1 : K)
                else if (2 * p + 1) % 2 = 1 ∧ (2 * p) % 2 = 0 then -1 else 0 else 0) = -1
              simp only [h1, ↓reduceIte]
              simp only [h2, ↓reduceIte]
              simp only [h3, and_self, ↓reduceIte]
            have hCval : C (inc ⟨2 * p + 1, by omega⟩) (inc ⟨2 * p, by omega⟩) = 0 := by
              rw [hC.1.2]
              have h0 := hC.2.2 (inc ⟨2 * p, by omega⟩) (inc ⟨2 * p + 1, by omega⟩)
                (by dsimp [inc]; omega) (by dsimp [inc]; omega)
                (by dsimp [inc]; omega) (by dsimp [inc]; omega) (by dsimp [inc]; omega)
              rw [h0, neg_zero]
            rw [hJval, hCval, add_zero, neg_one_mul, neg_eq_zero] at hrow
            exact hrow
      -- Step B: `x (2 * (k - 1 - p) + 1) = 0` for all `p < k` by strong induction on `p`.
      have hodd : ∀ p : Nat, (hp : p < k) → x ⟨2 * (k - 1 - p) + 1, by omega⟩ = 0 := by
        intro p
        induction p using Nat.strongRecOn with
        | ind p ih =>
            intro hp
            let q := k - 1 - p
            have hqk : q < k := by omega
            have hrow := hmv ⟨2 * q, by omega⟩
            have hsingle : ∑ j : Fin (2 * k), subM ⟨2 * q, by omega⟩ j * x j =
                subM ⟨2 * q, by omega⟩ ⟨2 * q + 1, by omega⟩ * x ⟨2 * q + 1, by omega⟩ := by
              refine Finset.sum_eq_single (⟨2 * q + 1, by omega⟩ : Fin (2 * k)) ?_
                (fun h => absurd (Finset.mem_univ _) h)
              intro j _ hne
              by_cases hjeven : j.val % 2 = 0
              · have hjEq : j = ⟨2 * (j.val / 2), by omega⟩ :=
                  Fin.ext (show j.val = 2 * (j.val / 2) by omega)
                rw [hjEq, heven (j.val / 2) (by omega), mul_zero]
              · have hjodd : j.val % 2 = 1 := by omega
                let t := j.val / 2
                have hjval : j.val = 2 * t + 1 := by omega
                have htq : t ≠ q := fun h => hne (Fin.ext (show j.val = 2 * q + 1 by omega))
                by_cases hlt : t < q
                · have hJ0 : stdSymplectic K k ⟨2 * q, by omega⟩ j = 0 := by
                    have hdiv : ¬ ((2 * q) / 2 = j.val / 2) := by omega
                    simp only [stdSymplectic, Matrix.of_apply]
                    exact ite_eq_right_iff.mpr (fun h => absurd h hdiv)
                  have hC0 : C (inc ⟨2 * q, by omega⟩) (inc j) = 0 :=
                    hC.2.2 _ _ (by dsimp [inc]; omega) j.isLt (by dsimp [inc]; omega) hjodd
                      (by dsimp [inc]; omega)
                  rw [hsub_eq, hJ0, hC0, add_zero, zero_mul]
                · have hgt : q < t := by omega
                  have ht_lt : t < k := by omega
                  let p' := k - 1 - t
                  have hp'lt : p' < p := by omega
                  have hjEq : j = ⟨2 * (k - 1 - p') + 1, by omega⟩ :=
                    Fin.ext (show j.val = 2 * (k - 1 - p') + 1 by omega)
                  rw [hjEq, ih p' hp'lt (by omega), mul_zero]
            rw [hsingle, hsub_eq] at hrow
            have hJval : stdSymplectic K k ⟨2 * q, by omega⟩ ⟨2 * q + 1, by omega⟩ = 1 := by
              have h1 : (2 * q) / 2 = (2 * q + 1) / 2 := by omega
              have h2 : (2 * q) % 2 = 0 ∧ (2 * q + 1) % 2 = 1 := by omega
              change (if (2 * q) / 2 = (2 * q + 1) / 2 then
                if (2 * q) % 2 = 0 ∧ (2 * q + 1) % 2 = 1 then (1 : K)
                else if (2 * q) % 2 = 1 ∧ (2 * q + 1) % 2 = 0 then -1 else 0 else 0) = 1
              simp only [h1, ↓reduceIte]
              simp only [h2, and_self, ↓reduceIte]
            have hCval : C (inc ⟨2 * q, by omega⟩) (inc ⟨2 * q + 1, by omega⟩) = 0 :=
              hC.2.2 _ _ (by dsimp [inc]; omega) (by dsimp [inc]; omega)
                (by dsimp [inc]; omega) (by dsimp [inc]; omega) (by dsimp [inc]; omega)
            rw [hJval, hCval, add_zero, one_mul] at hrow
            exact hrow
      ext j
      by_cases hjeven : j.val % 2 = 0
      · have hjEq : j = ⟨2 * (j.val / 2), by omega⟩ := Fin.ext (show j.val = 2 * (j.val / 2) by omega)
        rw [hjEq]; exact heven (j.val / 2) (by omega)
      · let t := j.val / 2
        have ht : t < k := by omega
        have hjEq : j = ⟨2 * (k - 1 - (k - 1 - t)) + 1, by omega⟩ :=
          Fin.ext (show j.val = 2 * (k - 1 - (k - 1 - t)) + 1 by omega)
        rw [hjEq]; exact hodd (k - 1 - t) (by omega)
    have hsub_rank : subM.rank = 2 * k := by
      have hnr := LinearMap.finrank_range_add_finrank_ker subM.mulVecLin
      rw [hker, finrank_bot, add_zero, Module.finrank_pi, Fintype.card_fin] at hnr
      exact hnr
    calc 2 * k = subM.rank := hsub_rank.symm
      _ ≤ M.rank := Matrix.rank_submatrix_le M inc inc
  have hmin : HasMinRank S (2 * k) :=
    ⟨hge, stdAltBlock K n k, S.base_mem, rank_stdAltBlock hk2⟩
  -- Every `stdAltBlock K n m` with `2 * k ≤ 2 * m ≤ n` belongs to `S` (diff vanishes on `< 2k`).
  have hstd_mem : ∀ m : Nat, 2 * k ≤ 2 * m → 2 * m ≤ n → S.mem (stdAltBlock K n m) := by
    intro m hkm hmn
    refine ⟨(altSubmodule K n).sub_mem (isAlternating_stdAltBlock K n m) hbase_alt,
      fun i j hi hj _ _ => ?_, fun i j hi hj _ _ _ => ?_⟩
    · have him : i.val < 2 * m := by omega
      have hjm : j.val < 2 * m := by omega
      simp [S, stdAltBlock, hi, hj, him, hjm]
    · have him : i.val < 2 * m := by omega
      have hjm : j.val < 2 * m := by omega
      simp [S, stdAltBlock, hi, hj, him, hjm]
  -- Exact dimension via upper-triangular coordinate bijection `Free = Upper \ Killed`.
  have hdim : S.dim = n * (n - 1) / 2 - (2 * k) * (2 * k) / 4 := by
    let Upper : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1.val < p.2.val
    let Killed : Finset (Fin n × Fin n) := Upper.filter fun p =>
      p.1.val < 2 * k ∧ p.2.val < 2 * k ∧
      ((p.1.val % 2 = 1 ∧ p.2.val % 2 = 1) ∨
       (p.1.val % 2 = 0 ∧ p.2.val % 2 = 1 ∧ p.2.val / 2 ≤ p.1.val / 2) ∨
       (p.1.val % 2 = 1 ∧ p.2.val % 2 = 0 ∧ p.1.val / 2 ≤ p.2.val / 2))
    let Free : Finset (Fin n × Fin n) := Upper \ Killed
    let Idx := { p : Fin n × Fin n // p ∈ Free }
    have hKilled_sub : Killed ⊆ Upper := Finset.filter_subset _ _
    have hFree_mem : ∀ i j : Fin n, (i, j) ∈ Free ↔
        i.val < j.val ∧ ¬ (i.val < 2 * k ∧ j.val < 2 * k ∧
          ((i.val % 2 = 1 ∧ j.val % 2 = 1) ∨
           (i.val % 2 = 0 ∧ j.val % 2 = 1 ∧ j.val / 2 ≤ i.val / 2) ∨
           (i.val % 2 = 1 ∧ j.val % 2 = 0 ∧ i.val / 2 ≤ j.val / 2))) := by
      intro i j
      simp only [Free, Upper, Killed, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
        true_and]
      tauto
    let e : dirSub ≃ₗ[K] (Idx → K) :=
      { toFun := fun C p => C.1 p.1.1 p.1.2
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun f =>
          ⟨Matrix.of fun i j =>
            if h1 : (i, j) ∈ Free then f ⟨(i, j), h1⟩
            else if h2 : (j, i) ∈ Free then -(f ⟨(j, i), h2⟩)
            else 0,
           ⟨⟨fun i => by
              have hnot : (i, i) ∉ Free := fun h => lt_irrefl i.val ((hFree_mem i i).mp h).1
              simp [hnot],
            fun i j => by
              by_cases h1 : (i, j) ∈ Free
              · have hnot : (j, i) ∉ Free := fun h =>
                  lt_asymm ((hFree_mem i j).mp h1).1 ((hFree_mem j i).mp h).1
                simp [h1, hnot]
              · by_cases h2 : (j, i) ∈ Free
                · simp [h1, h2]
                · simp [h1, h2]⟩,
            fun i j hi hj hp hq => by
              have h1 : (i, j) ∉ Free := fun h =>
                ((hFree_mem i j).mp h).2 ⟨hi, hj, Or.inl ⟨hp, hq⟩⟩
              have h2 : (j, i) ∉ Free := fun h =>
                ((hFree_mem j i).mp h).2 ⟨hj, hi, Or.inl ⟨hq, hp⟩⟩
              simp [h1, h2],
            fun i j hi hj hp hq hle => by
              have h1 : (i, j) ∉ Free := fun h =>
                ((hFree_mem i j).mp h).2 ⟨hi, hj, Or.inr (Or.inl ⟨hp, hq, hle⟩)⟩
              have h2 : (j, i) ∉ Free := fun h =>
                ((hFree_mem j i).mp h).2 ⟨hj, hi, Or.inr (Or.inr ⟨hq, hp, hle⟩)⟩
              simp [h1, h2]⟩⟩
        left_inv := fun ⟨C, hC⟩ => by
          apply Subtype.ext; ext i j
          by_cases h1 : (i, j) ∈ Free
          · simp [h1]
          · by_cases h2 : (j, i) ∈ Free
            · simp only [Matrix.of_apply, h1, h2, ↓reduceDIte]
              exact (hC.1.2 i j).symm
            · simp only [Matrix.of_apply, h1, h2, ↓reduceDIte]
              by_cases hij : i.val = j.val
              · have hfeq : i = j := Fin.ext hij
                subst hfeq; exact (hC.1.1 i).symm
              · by_cases hlt : i.val < j.val
                · have hk : i.val < 2 * k ∧ j.val < 2 * k ∧
                      ((i.val % 2 = 1 ∧ j.val % 2 = 1) ∨
                       (i.val % 2 = 0 ∧ j.val % 2 = 1 ∧ j.val / 2 ≤ i.val / 2) ∨
                       (i.val % 2 = 1 ∧ j.val % 2 = 0 ∧ i.val / 2 ≤ j.val / 2)) := by
                    by_contra hnot; exact h1 ((hFree_mem i j).mpr ⟨hlt, hnot⟩)
                  rcases hk.2.2 with ⟨hp, hq⟩ | ⟨hp, hq, hle⟩ | ⟨hp, hq, hle⟩
                  · exact (hC.2.1 i j hk.1 hk.2.1 hp hq).symm
                  · exact (hC.2.2 i j hk.1 hk.2.1 hp hq hle).symm
                  · rw [hC.1.2 i j, hC.2.2 j i hk.2.1 hk.1 hq hp hle, neg_zero]
                · have hgt : j.val < i.val := by omega
                  have hk : j.val < 2 * k ∧ i.val < 2 * k ∧
                      ((j.val % 2 = 1 ∧ i.val % 2 = 1) ∨
                       (j.val % 2 = 0 ∧ i.val % 2 = 1 ∧ i.val / 2 ≤ j.val / 2) ∨
                       (j.val % 2 = 1 ∧ i.val % 2 = 0 ∧ j.val / 2 ≤ i.val / 2)) := by
                    by_contra hnot; exact h2 ((hFree_mem j i).mpr ⟨hgt, hnot⟩)
                  rcases hk.2.2 with ⟨hp, hq⟩ | ⟨hp, hq, hle⟩ | ⟨hp, hq, hle⟩
                  · exact (hC.2.1 i j hk.2.1 hk.1 hq hp).symm
                  · rw [hC.1.2 i j, hC.2.2 j i hk.1 hk.2.1 hp hq hle, neg_zero]
                  · exact (hC.2.2 i j hk.2.1 hk.1 hq hp hle).symm
        right_inv := fun f => by
          funext ⟨⟨i, j⟩, h⟩; simp [h] }
    change Module.finrank K dirSub = _
    rw [LinearEquiv.finrank_eq e, Module.finrank_pi, Fintype.card_subtype]
    have hcard_eq : (Finset.univ.filter fun x : Fin n × Fin n => x ∈ Free).card = Free.card := by
      congr 1; ext x; simp
    rw [hcard_eq, Finset.card_sdiff_of_subset hKilled_sub]
    -- `Upper.card = n * (n - 1) / 2` via `finrank_altSubmodule` (same counting bijection!).
    have hUpper_card : Upper.card = n * (n - 1) / 2 := by
      let eAlt : altSubmodule K n ≃ₗ[K] ({ p : Fin n × Fin n // p ∈ Upper } → K) :=
        { toFun := fun C p => C.1 p.1.1 p.1.2
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun f =>
            ⟨Matrix.of fun i j =>
              if h1 : (i, j) ∈ Upper then f ⟨(i, j), h1⟩
              else if h2 : (j, i) ∈ Upper then -(f ⟨(j, i), h2⟩)
              else 0,
             ⟨fun i => by
                have hnot : (i, i) ∉ Upper := by simp [Upper]
                simp [hnot],
              fun i j => by
                by_cases h1 : (i, j) ∈ Upper
                · have hnot : (j, i) ∉ Upper := by
                    simp only [Upper, Finset.mem_filter, Finset.mem_univ, true_and] at h1 ⊢; omega
                  simp [h1, hnot]
                · by_cases h2 : (j, i) ∈ Upper
                  · simp [h1, h2]
                  · simp [h1, h2]⟩⟩
          left_inv := fun ⟨C, hC⟩ => by
            apply Subtype.ext; ext i j
            by_cases h1 : (i, j) ∈ Upper
            · simp [h1]
            · by_cases h2 : (j, i) ∈ Upper
              · simp only [Matrix.of_apply, h1, h2, ↓reduceDIte]
                exact (hC.2 i j).symm
              · simp only [Matrix.of_apply, h1, h2, ↓reduceDIte]
                simp only [Upper, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
                have hfeq : i = j := Fin.ext (by omega)
                subst hfeq; exact (hC.1 i).symm
          right_inv := fun f => by funext ⟨⟨i, j⟩, h⟩; simp [h] }
      have h1 := LinearEquiv.finrank_eq eAlt
      rw [finrank_altSubmodule, Module.finrank_pi, Fintype.card_subtype] at h1
      have h2 : (Finset.univ.filter fun x : Fin n × Fin n => x ∈ Upper).card = Upper.card := by
        congr 1; ext x; simp
      rw [h2] at h1
      exact h1.symm
    -- `Killed.card = k * k` via the explicit parity-partitioned bijection `Fin k × Fin k ≃ Killed`.
    have hKilled_card : Killed.card = k * k := card_alt_killed hk2
    have hdiv4 : (2 * k) * (2 * k) / 4 = k * k := by
      have h1 : (2 * k) * (2 * k) = 4 * (k * k) := by ring
      rw [h1, Nat.mul_div_cancel_left _ (by decide)]
    rw [hUpper_card, hKilled_card, hdiv4]
  exact ⟨S, hSalt, hmin, hstd_mem, hdim⟩

/-- **Symplectic Hyperbolic Isotropic Bound (`finrank_le_of_symplectic_isotropic`):**
In **EVERY** characteristic (including `char(K) = 2`), any subspace
`W ≤ (Fin (2 * k) → K) × (Fin (2 * k) → K)` satisfying `u ⬝ᵥ (J_{2k} *ᵥ v) = 0` for all
`(u, v) ∈ W` has dimension at most `2 * k`. -/
theorem finrank_le_of_symplectic_isotropic {K : Type*} [Field K] {k : Nat}
    (W : Submodule K ((Fin (2 * k) → K) × (Fin (2 * k) → K)))
    (hiso : ∀ p ∈ W, p.1 ⬝ᵥ ((stdSymplectic K k).mulVec p.2) = 0) :
    Module.finrank K W ≤ 2 * k := by
  let J := stdSymplectic K k
  have hJneg : J * (-J) = 1 := stdSymplectic_mul_neg_self K k
  have hnegJ : (-J) * J = 1 := by
    have h1 := stdSymplectic_mul_neg_self K k
    rw [Matrix.mul_neg] at h1
    rw [Matrix.neg_mul]
    exact h1
  let φ : ((Fin (2 * k) → K) × (Fin (2 * k) → K)) ≃ₗ[K]
      ((Fin (2 * k) → K) × (Fin (2 * k) → K)) :=
    { toFun := fun p => (p.1, J.mulVec p.2)
      map_add' := fun p q => by simp [Matrix.mulVec_add]
      map_smul' := fun c p => by simp [Matrix.mulVec_smul]
      invFun := fun p => (p.1, (-J).mulVec p.2)
      left_inv := fun ⟨u, v⟩ => by
        simp [Matrix.mulVec_mulVec, hnegJ]
      right_inv := fun ⟨u, v⟩ => by
        simp [Matrix.mulVec_mulVec, hJneg] }
  rw [← LinearEquiv.finrank_map_eq φ W]
  apply finrank_le_of_dotProduct_isotropic
  rintro _ ⟨p, hp, rfl⟩
  exact hiso p hp

/-- **Upper Bound of `Theorem 12` Outside `n = r + 1` (`theorem12_upper_bound_ne_succ`):**
For every field `K` with `|K| ≥ r + 2` (arbitrary characteristic, including `char(K) = 2`),
even `s ≤ r ≤ n` with `n = r ∨ r + 2 ≤ n`, and every alternating affine subspace
`S : AffMatSubspace K n n` with `RankGe S s` and `RankLe S r`:
`S.dim ≤ (n - 1) * (r / 2) - s * s / 4`. -/
theorem theorem12_upper_bound_ne_succ {K : Type*} [Field K] {n s r : Nat}
    (hs_even : Even s) (hr_even : Even r) (_hsr : s ≤ r) (_hrn : r ≤ n)
    (hne : n = r ∨ r + 2 ≤ n)
    (hK : HasAtLeastCard K (r + 2))
    {S : AffMatSubspace K n n}
    (hSalt : ∀ M, S.mem M → IsAlternating M)
    (hge : RankGe S s) (hle : RankLe S r) :
    S.dim ≤ (n - 1) * (r / 2) - s * s / 4 := by
  classical
  rcases hne with rfl | hge2
  · -- Case `n = r` (even): immediate from inline `Theorem 10`!
    have hK' : HasAtLeastCard K (if Even n then n - 1 else n - 2) := by
      simp only [hr_even, ↓reduceIte]; exact hasAtLeastCard_mono hK (by omega)
    have h10 := theorem10_alt_lower_rank_bound hs_even _hsr hK' hSalt hge
    obtain ⟨m, rfl⟩ := hr_even
    have hhalf : (m + m) / 2 = m := by omega
    have htri : (m + m) * (m + m - 1) / 2 = (m + m - 1) * m := by
      have h1 : (m + m) * (m + m - 1) = 2 * ((m + m - 1) * m) := by ring
      rw [h1, Nat.mul_div_cancel_left _ (by decide)]
    rw [hhalf, ← htri]
    exact h10
  · -- Case `n ≥ r + 2`: rebase at a max-rank matrix `G` of even rank `r' = 2 * k' ≤ r`.
    obtain ⟨r', hmax⟩ := exists_hasMaxRank S
    obtain ⟨hle', G, hG_mem, hG_rank⟩ := hmax
    have hr'r : r' ≤ r := hG_rank ▸ hle G hG_mem
    have hsr' : s ≤ r' := hG_rank ▸ hge G hG_mem
    have hr'n : r' ≤ n := by omega
    have hG_alt : IsAlternating G := hSalt G hG_mem
    obtain ⟨k', H, hk'_le, hH_det, hH_eq⟩ := exists_congruent_stdAltBlock n G hG_alt
    have hHT_det : Hᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
    have hr'_eq : r' = 2 * k' := by
      rw [← hG_rank, ← rank_mul_right_of_det_ne_zero G hH_det,
        ← rank_mul_left_of_det_ne_zero hHT_det, ← Matrix.mul_assoc, hH_eq, rank_stdAltBlock hk'_le]
    have hKr' : HasAtLeastCard K (2 * k' + 2) := hasAtLeastCard_mono hK (by omega)
    let S1 : AffMatSubspace K n n := (S.rebase G).mapLR hHT_det hH_det
    have hdim1 : S1.dim = S.dim := (S.rebase G).dim_mapLR hHT_det hH_det
    have hbase1 : S1.base = stdAltBlock K n k' := hH_eq
    have hS1_dir_alt : S1.dir ≤ altSubmodule K n := by
      rintro _ ⟨X, hX, rfl⟩
      have hX_alt : IsAlternating X := by
        have h1 : IsAlternating (G + X) :=
          hSalt (G + X) ((S.mem_rebase_iff hG_mem (G + X)).mp (by simpa [AffMatSubspace.mem,
            AffMatSubspace.rebase] using hX))
        have h2 : X = (G + X) - G := by abel
        rw [h2]; exact (altSubmodule K n).sub_mem h1 hG_alt
      exact hX_alt.congruence H
    have hge1 : RankGe S1 s := by
      apply AffMatSubspace.rankGe_mapLR hHT_det hH_det
      intro M hM; exact hge M ((S.mem_rebase_iff hG_mem M).mp hM)
    have hle1 : RankLe S1 (2 * k') := by
      rw [← hr'_eq]
      apply AffMatSubspace.rankLe_mapLR hHT_det hH_det
      intro M hM; exact hle' M ((S.mem_rebase_iff hG_mem M).mp hM)
    -- Step 1: Every `X ∈ S1.dir` vanishes on the bottom-right `(i ≥ 2k', j ≥ 2k')` block.
    have hV_sub_P : ∀ X ∈ S1.dir, ∀ (i j : Fin n),
        2 * k' ≤ i.val → 2 * k' ≤ j.val → X i j = 0 := by
      intro X hX i j hi hj
      let rowIdx : Fin (2 * k' + 1) → Fin n := fun t =>
        Fin.cases i (fun t' => ⟨t'.val, lt_of_lt_of_le t'.isLt hk'_le⟩) t
      let colIdx : Fin (2 * k' + 1) → Fin n := fun t =>
        Fin.cases j (fun t' => ⟨t'.val, lt_of_lt_of_le t'.isLt hk'_le⟩) t
      let A : Matrix (Fin (2 * k')) (Fin (2 * k')) K := Matrix.of fun a b =>
        X ⟨a.val, lt_of_lt_of_le a.isLt hk'_le⟩ ⟨b.val, lt_of_lt_of_le b.isLt hk'_le⟩
      let u : Fin (2 * k') → K := fun b => X i ⟨b.val, lt_of_lt_of_le b.isLt hk'_le⟩
      let v : Fin (2 * k') → K := fun a => X ⟨a.val, lt_of_lt_of_le a.isLt hk'_le⟩ j
      apply border_linear_corner_eq_zero hKr' (C₀ := stdSymplectic K k')
        (A := A) (u := u) (v := v) (by rw [det_stdSymplectic]; exact one_ne_zero)
      intro t
      have hmem : S1.mem (S1.base + t • X) := S1.add_mem (S1.dir.smul_mem t hX)
      have hrank_le : (S1.base + t • X).rank ≤ 2 * k' := hle1 _ hmem
      have hsub : (S1.base + t • X).submatrix rowIdx colIdx =
          borderMat 0 0 0 (stdSymplectic K k') + t • borderMat (X i j) u v A := by
        ext a b
        rw [hbase1]
        refine Fin.cases ?_ ?_ a
        · refine Fin.cases ?_ ?_ b
          · have hnot : ¬ (i.val < 2 * k' ∧ j.val < 2 * k' ∧ i.val / 2 = j.val / 2) := by omega
            simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
              rowIdx, colIdx, Fin.cases_zero, stdAltBlock, Matrix.of_apply, borderMat]
            rw [ite_eq_right_iff.mpr (fun h => absurd h hnot)]
          · intro b'
            have hnot : ¬ (i.val < 2 * k' ∧ b'.val < 2 * k' ∧ i.val / 2 = b'.val / 2) := by omega
            simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
              rowIdx, colIdx, Fin.cases_zero, Fin.cases_succ, stdAltBlock, Matrix.of_apply,
              borderMat, Pi.zero_apply, u]
            rw [ite_eq_right_iff.mpr (fun h => absurd h hnot)]
        · intro a'
          refine Fin.cases ?_ ?_ b
          · have hnot : ¬ (a'.val < 2 * k' ∧ j.val < 2 * k' ∧ a'.val / 2 = j.val / 2) := by omega
            simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
              rowIdx, colIdx, Fin.cases_zero, Fin.cases_succ, stdAltBlock, Matrix.of_apply,
              borderMat, Pi.zero_apply, v]
            rw [ite_eq_right_iff.mpr (fun h => absurd h hnot)]
          · intro b'
            simp [rowIdx, colIdx, borderMat, stdAltBlock, stdSymplectic, a'.isLt, b'.isLt, A]
      rw [← hsub]
      by_contra hdet
      have hge_r1 := rank_ge_of_invertible_submatrix rowIdx colIdx hdet
      omega
    -- Step 2: Project onto the off-block `B` columns (`d = n - 2 * k' ≥ 2`).
    let d := n - 2 * k'
    have hd_ge2 : 2 ≤ d := by omega
    let π : Matrix (Fin n) (Fin n) K →ₗ[K] (Fin d → (Fin (2 * k') → K)) :=
      { toFun := fun X t a =>
          X ⟨a.val, lt_of_lt_of_le a.isLt hk'_le⟩ ⟨2 * k' + t.val, by omega⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    -- Symplectic isotropy on every pair `(t₁, t₂) : Fin d × Fin d`!
    have hV_iso : ∀ X ∈ S1.dir, ∀ (t₁ t₂ : Fin d),
        (π X t₁) ⬝ᵥ ((stdSymplectic K k').mulVec (π X t₂)) = 0 := by
      intro X hX t₁ t₂
      have hXa : IsAlternating X := hS1_dir_alt hX
      let rowIdx : Fin (2 * k' + 1) → Fin n := fun k =>
        Fin.cases ⟨2 * k' + t₁.val, by omega⟩ (fun k' => ⟨k'.val, lt_of_lt_of_le k'.isLt hk'_le⟩) k
      let colIdx : Fin (2 * k' + 1) → Fin n := fun k =>
        Fin.cases ⟨2 * k' + t₂.val, by omega⟩ (fun k' => ⟨k'.val, lt_of_lt_of_le k'.isLt hk'_le⟩) k
      let A : Matrix (Fin (2 * k')) (Fin (2 * k')) K := Matrix.of fun a b =>
        X ⟨a.val, lt_of_lt_of_le a.isLt hk'_le⟩ ⟨b.val, lt_of_lt_of_le b.isLt hk'_le⟩
      let u : Fin (2 * k') → K := fun b =>
        X ⟨2 * k' + t₁.val, by omega⟩ ⟨b.val, lt_of_lt_of_le b.isLt hk'_le⟩
      let v : Fin (2 * k') → K := fun a =>
        X ⟨a.val, lt_of_lt_of_le a.isLt hk'_le⟩ ⟨2 * k' + t₂.val, by omega⟩
      have hcorner : X ⟨2 * k' + t₁.val, by omega⟩ ⟨2 * k' + t₂.val, by omega⟩ = 0 :=
        hV_sub_P X hX ⟨2 * k' + t₁.val, by omega⟩ ⟨2 * k' + t₂.val, by omega⟩
          (Nat.le_add_right (2 * k') t₁.val) (Nat.le_add_right (2 * k') t₂.val)
      have hq := border_linear_quadratic_eq_zero hKr' (C₀ := stdSymplectic K k')
        (A := A) (u := u) (v := v) (fun t => by
          have hmem : S1.mem (S1.base + t • X) := S1.add_mem (S1.dir.smul_mem t hX)
          have hrank_le : (S1.base + t • X).rank ≤ 2 * k' := hle1 _ hmem
          have hsub : (S1.base + t • X).submatrix rowIdx colIdx =
              borderMat 0 0 0 (stdSymplectic K k') + t • borderMat 0 u v A := by
            ext a b
            rw [hbase1]
            refine Fin.cases ?_ ?_ a
            · refine Fin.cases ?_ ?_ b
              · have hnot : ¬ (2 * k' + t₁.val < 2 * k' ∧ 2 * k' + t₂.val < 2 * k' ∧
                    (2 * k' + t₁.val) / 2 = (2 * k' + t₂.val) / 2) := by omega
                simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
                  rowIdx, colIdx, Fin.cases_zero, stdAltBlock, Matrix.of_apply, borderMat, hcorner]
                rw [ite_eq_right_iff.mpr (fun h => absurd h hnot)]
              · intro b'
                have hnot : ¬ (2 * k' + t₁.val < 2 * k' ∧ b'.val < 2 * k' ∧
                    (2 * k' + t₁.val) / 2 = b'.val / 2) := by omega
                simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
                  rowIdx, colIdx, Fin.cases_zero, Fin.cases_succ, stdAltBlock, Matrix.of_apply,
                  borderMat, Pi.zero_apply, u]
                rw [ite_eq_right_iff.mpr (fun h => absurd h hnot)]
            · intro a'
              refine Fin.cases ?_ ?_ b
              · have hnot : ¬ (a'.val < 2 * k' ∧ 2 * k' + t₂.val < 2 * k' ∧
                    a'.val / 2 = (2 * k' + t₂.val) / 2) := by omega
                simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
                  rowIdx, colIdx, Fin.cases_zero, Fin.cases_succ, stdAltBlock, Matrix.of_apply,
                  borderMat, Pi.zero_apply, v]
                rw [ite_eq_right_iff.mpr (fun h => absurd h hnot)]
              · intro b'
                simp [rowIdx, colIdx, borderMat, stdAltBlock, stdSymplectic, a'.isLt, b'.isLt, A]
          rw [← hsub]
          by_contra hdet
          have hge_r1 := rank_ge_of_invertible_submatrix rowIdx colIdx hdet
          omega)
      have hu_eq : u = -(π X t₁) := by
        ext b
        exact hXa.2 ⟨2 * k' + t₁.val, by omega⟩ ⟨b.val, lt_of_lt_of_le b.isLt hk'_le⟩
      have hv_eq : v = π X t₂ := rfl
      rw [hu_eq, hv_eq, adjugate_stdSymplectic, Matrix.neg_mulVec, neg_dotProduct,
        dotProduct_neg, neg_neg] at hq
      exact hq
    -- Step 3: Bound `dim(S1.dir.map π) ≤ d * k'` via pairwise partition (even `d`) or
    -- `lemma15_rubei_shearer_product` (odd `d ≥ 3`).
    let Wπ : Submodule K (Fin d → (Fin (2 * k') → K)) := S1.dir.map π
    have hpair_le : ∀ (φ : (Fin d → (Fin (2 * k') → K)) →ₗ[K]
          (Fin (2 * k') → K) × (Fin (2 * k') → K)) (t₁ t₂ : Fin d),
        (∀ f, φ f = (f t₁, f t₂)) →
        Module.finrank K (Wπ.map φ) ≤ 2 * k' := by
      intro φ t₁ t₂ hφ
      apply finrank_le_of_symplectic_isotropic
      rintro _ ⟨_, ⟨X, hX, rfl⟩, rfl⟩
      rw [hφ]
      exact hV_iso X hX t₁ t₂
    have hπ_le : Module.finrank K Wπ ≤ d * k' := by
      by_cases hdeven : Even d
      · obtain ⟨q, hqd⟩ := hdeven
        let ePair : (Fin d → (Fin (2 * k') → K)) ≃ₗ[K]
            (Fin q → (Fin (2 * k') → K) × (Fin (2 * k') → K)) :=
          { toFun := fun f p => (f ⟨2 * p.val, by omega⟩, f ⟨2 * p.val + 1, by omega⟩)
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            invFun := fun g t =>
              if ht : t.val % 2 = 0 then (g ⟨t.val / 2, by omega⟩).1
              else (g ⟨t.val / 2, by omega⟩).2
            left_inv := fun f => by
              funext t
              by_cases ht : t.val % 2 = 0
              · simp only [ht, ↓reduceDIte]
                have hEq : (⟨2 * (t.val / 2), by omega⟩ : Fin d) = t :=
                  Fin.ext (show 2 * (t.val / 2) = t.val by omega)
                rw [hEq]
              · simp only [ht, ↓reduceDIte]
                have hEq : (⟨2 * (t.val / 2) + 1, by omega⟩ : Fin d) = t :=
                  Fin.ext (show 2 * (t.val / 2) + 1 = t.val by omega)
                rw [hEq]
            right_inv := fun g => by
              funext p
              have h0 : (2 * p.val) % 2 = 0 := by omega
              have h1 : ¬ ((2 * p.val + 1) % 2 = 0) := by omega
              have hd0 : (⟨(2 * p.val) / 2, by omega⟩ : Fin q) = p :=
                Fin.ext (show (2 * p.val) / 2 = p.val by omega)
              have hd1 : (⟨(2 * p.val + 1) / 2, by omega⟩ : Fin q) = p :=
                Fin.ext (show (2 * p.val + 1) / 2 = p.val by omega)
              exact Prod.ext (by simp only [h0, ↓reduceDIte, hd0])
                (by simp only [h1, ↓reduceDIte, hd1]) }
        rw [← LinearEquiv.finrank_map_eq ePair Wπ]
        calc Module.finrank K (Wπ.map ePair.toLinearMap)
            ≤ ∑ p : Fin q, Module.finrank K
                ((Wπ.map ePair.toLinearMap).map (LinearMap.proj p)) :=
              finrank_le_sum_proj _
          _ ≤ ∑ _p : Fin q, 2 * k' := by
              refine Finset.sum_le_sum fun p _ => ?_
              rw [← Submodule.map_comp]
              exact hpair_le _ ⟨2 * p.val, by omega⟩ ⟨2 * p.val + 1, by omega⟩ (fun _ => rfl)
          _ = q * (2 * k') := by simp
          _ = d * k' := by rw [hqd]; ring
      · -- `d` is odd and `d ≥ 2`, so `d = 3 + 2 * q`! Apply `lemma15_rubei_shearer_product`!
        obtain ⟨q, hqd⟩ : ∃ q, d = 3 + 2 * q := by
          obtain ⟨t, ht⟩ : Odd d := Nat.not_even_iff_odd.mp hdeven
          exact ⟨t - 1, by omega⟩
        let V := Fin (2 * k') → K
        let eOdd : (Fin d → V) ≃ₗ[K] ((V × V × V) × (Fin q → V × V)) :=
          { toFun := fun f =>
              ((f ⟨0, by omega⟩, f ⟨1, by omega⟩, f ⟨2, by omega⟩),
               fun p => (f ⟨3 + 2 * p.val, by omega⟩, f ⟨3 + 2 * p.val + 1, by omega⟩))
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            invFun := fun g t =>
              if h0 : t.val = 0 then g.1.1
              else if h1 : t.val = 1 then g.1.2.1
              else if h2 : t.val = 2 then g.1.2.2
              else if hp : (t.val - 3) % 2 = 0 then (g.2 ⟨(t.val - 3) / 2, by omega⟩).1
              else (g.2 ⟨(t.val - 3) / 2, by omega⟩).2
            left_inv := fun f => by
              funext t
              by_cases h0 : t.val = 0
              · simp only [h0, ↓reduceDIte]
                have hEq : (⟨0, by omega⟩ : Fin d) = t := Fin.ext (show 0 = t.val by omega)
                rw [hEq]
              · by_cases h1 : t.val = 1
                · simp only [h0, ↓reduceDIte]
                  simp only [h1, ↓reduceDIte]
                  have hEq : (⟨1, by omega⟩ : Fin d) = t := Fin.ext (show 1 = t.val by omega)
                  rw [hEq]
                · by_cases h2 : t.val = 2
                  · simp only [h0, h1, ↓reduceDIte]
                    simp only [h2, ↓reduceDIte]
                    have hEq : (⟨2, by omega⟩ : Fin d) = t := Fin.ext (show 2 = t.val by omega)
                    rw [hEq]
                  · by_cases hp : (t.val - 3) % 2 = 0
                    · simp only [h0, h1, h2, hp, ↓reduceDIte]
                      have hEq : (⟨3 + 2 * ((t.val - 3) / 2), by omega⟩ : Fin d) = t :=
                        Fin.ext (show 3 + 2 * ((t.val - 3) / 2) = t.val by omega)
                      rw [hEq]
                    · simp only [h0, h1, h2, hp, ↓reduceDIte]
                      have hEq : (⟨3 + 2 * ((t.val - 3) / 2) + 1, by omega⟩ : Fin d) = t :=
                        Fin.ext (show 3 + 2 * ((t.val - 3) / 2) + 1 = t.val by omega)
                      rw [hEq]
            right_inv := fun ⟨⟨x0, x1, x2⟩, rest⟩ => by
              refine Prod.ext (Prod.ext rfl (Prod.ext rfl rfl)) ?_
              funext p
              have hne0a : 3 + 2 * p.val ≠ 0 := by omega
              have hne1a : 3 + 2 * p.val ≠ 1 := by omega
              have hne2a : 3 + 2 * p.val ≠ 2 := by omega
              have hpa : (3 + 2 * p.val - 3) % 2 = 0 := by omega
              have hda : (⟨(3 + 2 * p.val - 3) / 2, by omega⟩ : Fin q) = p :=
                Fin.ext (show (3 + 2 * p.val - 3) / 2 = p.val by omega)
              have hne0b : 3 + 2 * p.val + 1 ≠ 0 := by omega
              have hne1b : 3 + 2 * p.val + 1 ≠ 1 := by omega
              have hne2b : 3 + 2 * p.val + 1 ≠ 2 := by omega
              have hpb : ¬ ((3 + 2 * p.val + 1 - 3) % 2 = 0) := by omega
              have hdb : (⟨(3 + 2 * p.val + 1 - 3) / 2, by omega⟩ : Fin q) = p :=
                Fin.ext (show (3 + 2 * p.val + 1 - 3) / 2 = p.val by omega)
              exact Prod.ext
                (by simp only [hne0a, hne1a, hne2a, hpa, ↓reduceDIte, hda])
                (by simp only [hne0b, hne1b, hne2b, hpb, ↓reduceDIte, hdb]) }
        rw [← LinearEquiv.finrank_map_eq eOdd Wπ]
        have hlem15 := lemma15_rubei_shearer_product k' (fun _ : Fin q => 2 * k')
          (Wπ.map eOdd.toLinearMap)
          (by rw [← Submodule.map_comp]; exact hpair_le _ ⟨0, by omega⟩ ⟨1, by omega⟩ (fun _ => rfl))
          (by rw [← Submodule.map_comp]; exact hpair_le _ ⟨1, by omega⟩ ⟨2, by omega⟩ (fun _ => rfl))
          (by rw [← Submodule.map_comp]; exact hpair_le _ ⟨0, by omega⟩ ⟨2, by omega⟩ (fun _ => rfl))
          (fun p => by
            rw [← Submodule.map_comp]
            exact hpair_le _ ⟨3 + 2 * p.val, by omega⟩ ⟨3 + 2 * p.val + 1, by omega⟩ (fun _ => rfl))
        calc Module.finrank K (Wπ.map eOdd.toLinearMap)
            ≤ 3 * k' + ∑ _p : Fin q, 2 * k' := hlem15
          _ = 3 * k' + q * (2 * k') := by simp
          _ = d * k' := by rw [hqd]; ring
    -- Step 4: Bound `ker(π|_{S1.dir}) = S1.dir ∩ W_tl` via inline `Theorem 10`!
    let W_ker : Submodule K (Matrix (Fin n) (Fin n) K) := S1.dir ⊓ LinearMap.ker π
    have hnr_S1 : Module.finrank K Wπ + Module.finrank K W_ker = S1.dim := by
      have h := LinearMap.finrank_range_add_finrank_ker (π.comp S1.dir.subtype)
      have hr : LinearMap.range (π.comp S1.dir.subtype) = Wπ := by
        ext x; simp [Wπ, LinearMap.mem_range, Submodule.mem_map]
      have hk : Module.finrank K (LinearMap.ker (π.comp S1.dir.subtype)) =
          Module.finrank K W_ker := by
        let ek : LinearMap.ker (π.comp S1.dir.subtype) ≃ₗ[K] W_ker :=
          { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        exact LinearEquiv.finrank_eq ek
      rw [hr, hk] at h; exact h
    let ι := topLeftEmbed K (m := n) (n := n) (t := 2 * k')
    have hι_inj : Function.Injective ι := topLeftEmbed_injective hk'_le hk'_le
    let U : Submodule K (Matrix (Fin (2 * k')) (Fin (2 * k')) K) := W_ker.comap ι
    have hWker_eq : W_ker = U.map ι := by
      ext X
      constructor
      · intro ⟨hXdir, hXker⟩
        have hXa : IsAlternating X := hS1_dir_alt hXdir
        let A : Matrix (Fin (2 * k')) (Fin (2 * k')) K := Matrix.of fun a b =>
          X ⟨a.val, lt_of_lt_of_le a.isLt hk'_le⟩ ⟨b.val, lt_of_lt_of_le b.isLt hk'_le⟩
        have hιA : ι A = X := by
          ext i j
          by_cases hi : i.val < 2 * k'
          · by_cases hj : j.val < 2 * k'
            · simp [ι, topLeftEmbed, A, hi, hj]
            · simp only [ι, topLeftEmbed, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
                hi, hj, ↓reduceDIte]
              have h2 : X ⟨i.val, lt_of_lt_of_le hi hk'_le⟩
                  ⟨2 * k' + (j.val - 2 * k'), by omega⟩ = 0 :=
                congrFun (congrFun hXker ⟨j.val - 2 * k', by omega⟩) ⟨i.val, hi⟩
              have hEqi : (⟨i.val, lt_of_lt_of_le hi hk'_le⟩ : Fin n) = i := Fin.ext rfl
              have hEqj : (⟨2 * k' + (j.val - 2 * k'), by omega⟩ : Fin n) = j :=
                Fin.ext (Nat.add_sub_of_le (le_of_not_gt hj))
              rw [hEqi, hEqj] at h2
              exact h2.symm
          · simp only [ι, topLeftEmbed, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
              hi, ↓reduceDIte]
            by_cases hj : j.val < 2 * k'
            · have h2 : X ⟨j.val, lt_of_lt_of_le hj hk'_le⟩
                  ⟨2 * k' + (i.val - 2 * k'), by omega⟩ = 0 :=
                congrFun (congrFun hXker ⟨i.val - 2 * k', by omega⟩) ⟨j.val, hj⟩
              have hEqj : (⟨j.val, lt_of_lt_of_le hj hk'_le⟩ : Fin n) = j := Fin.ext rfl
              have hEqi : (⟨2 * k' + (i.val - 2 * k'), by omega⟩ : Fin n) = i :=
                Fin.ext (Nat.add_sub_of_le (le_of_not_gt hi))
              rw [hEqj, hEqi] at h2
              rw [hXa.2 i j, h2, neg_zero]
            · exact (hV_sub_P X hXdir i j (by omega) (by omega)).symm
        refine ⟨A, ?_, hιA⟩
        change ι A ∈ W_ker
        rw [hιA]
        exact ⟨hXdir, hXker⟩
      · rintro ⟨A, hA, rfl⟩; exact hA
    have hWker_dim : Module.finrank K W_ker = Module.finrank K U := by
      rw [hWker_eq]; exact finrank_map_of_injective ι hι_inj U
    let SU : AffMatSubspace K (2 * k') (2 * k') := ⟨stdSymplectic K k', U⟩
    have hSU_alt : ∀ M, SU.mem M → IsAlternating M := by
      intro M hM
      let A := M - stdSymplectic K k'
      have hA : A ∈ U := hM
      have hιA_alt : IsAlternating (ι A) := hS1_dir_alt hA.1
      have hA_alt : IsAlternating A :=
        ⟨fun i => by
            have h := hιA_alt.1 ⟨i.val, lt_of_lt_of_le i.isLt hk'_le⟩
            simpa [ι, topLeftEmbed, i.isLt] using h,
         fun i j => by
            have h := hιA_alt.2 ⟨i.val, lt_of_lt_of_le i.isLt hk'_le⟩
              ⟨j.val, lt_of_lt_of_le j.isLt hk'_le⟩
            simpa [ι, topLeftEmbed, i.isLt, j.isLt] using h⟩
      have hEq : M = stdSymplectic K k' + A := by simp [A]
      rw [hEq]
      exact (altSubmodule K (2 * k')).add_mem (isAlternating_stdSymplectic K k') hA_alt
    have hSU_ge : RankGe SU s := by
      intro M hM
      let A := M - stdSymplectic K k'
      have hA : A ∈ U := hM
      have hmem : S1.mem (S1.base + ι A) := S1.add_mem hA.1
      have hEq : S1.base + ι A = ι M := by
        ext i j
        rw [hbase1]
        by_cases hi : i.val < 2 * k' <;> by_cases hj : j.val < 2 * k'
        · simp only [Matrix.add_apply, stdAltBlock, Matrix.of_apply, ι, topLeftEmbed,
            LinearMap.coe_mk, AddHom.coe_mk, hi, hj, ↓reduceDIte, A, Matrix.sub_apply,
            stdSymplectic]
          simp only [true_and]; ring
        · simp [stdAltBlock, ι, topLeftEmbed, hi, hj]
        · simp [stdAltBlock, ι, topLeftEmbed, hi]
        · simp [stdAltBlock, ι, topLeftEmbed, hi]
      have hge_ι := hge1 _ hmem
      rw [hEq] at hge_ι
      exact hge_ι.trans (rank_topLeftEmbed_le M)
    have hK_2k' : HasAtLeastCard K (if Even (2 * k') then 2 * k' - 1 else 2 * k' - 2) := by
      have hev : Even (2 * k') := ⟨k', by omega⟩
      simp only [hev, ↓reduceIte]
      exact hasAtLeastCard_mono hK (by omega)
    have hU_dim : Module.finrank K U ≤ (2 * k') * (2 * k' - 1) / 2 - s * s / 4 :=
      theorem10_alt_lower_rank_bound hs_even (by omega) hK_2k' hSU_alt hSU_ge
    -- Combine `d * k' + ((2k')(2k' - 1)/2 - s^2/4) = (n - 1) * k' - s^2/4 ≤ (n - 1) * (r / 2) - s^2/4`.
    have htri_eq : (2 * k') * (2 * k' - 1) / 2 = (2 * k' - 1) * k' := by
      have h1 : (2 * k') * (2 * k' - 1) = 2 * ((2 * k' - 1) * k') := by ring
      rw [h1, Nat.mul_div_cancel_left _ (by decide)]
    have hs4_le : s * s / 4 ≤ (2 * k' - 1) * k' := by
      obtain ⟨l, rfl⟩ := hs_even
      have hl : l ≤ k' := by omega
      have h4 : (l + l) * (l + l) / 4 = l * l := by
        have h1 : (l + l) * (l + l) = 4 * (l * l) := by ring
        rw [h1, Nat.mul_div_cancel_left _ (by decide)]
      rw [h4]
      cases k' with
      | zero =>
          have hl0 : l = 0 := by omega
          rw [hl0]
      | succ q =>
          have h1 : l * l ≤ (q + 1) * (q + 1) := Nat.mul_le_mul hl hl
          have h2 : (q + 1) * (q + 1) ≤ (2 * (q + 1) - 1) * (q + 1) :=
            Nat.mul_le_mul_right _ (by omega)
          exact h1.trans h2
    have hsum_k' : d * k' + (2 * k' - 1) * k' = (n - 1) * k' := by
      cases k' with
      | zero => simp
      | succ q =>
          have h1 : d + (2 * (q + 1) - 1) = n - 1 := by dsimp [d]; omega
          rw [← Nat.add_mul, h1]
    have hk'_le_r : k' ≤ r / 2 := by omega
    have hmono : (n - 1) * k' ≤ (n - 1) * (r / 2) := Nat.mul_le_mul_left _ hk'_le_r
    rw [htri_eq] at hU_dim
    omega

/-- **Repaired Piecewise `Theorem 12` (`theorem12_repaired_piecewise`, Arbitrary Char):**
For EVERY field `K` with `|K| ≥ r + 2` (including `char(K) = 2`), even `s ≤ r ≤ n`, and every
alternating affine subspace `S : AffMatSubspace K n n` with `RankGe S s` and `RankLe S r`:
- at `n = r + 1`: `S.dim ≤ r * (r + 1) / 2 - s * s / 4` (sharp!),
- at `n = r` or `n ≥ r + 2`: `S.dim ≤ (n - 1) * (r / 2) - s * s / 4`. -/
theorem theorem12_repaired_piecewise {K : Type*} [Field K] {n s r : Nat}
    (hs_even : Even s) (hr_even : Even r) (hsr : s ≤ r) (hrn : r ≤ n)
    (hK : HasAtLeastCard K (r + 2))
    {S : AffMatSubspace K n n}
    (hSalt : ∀ M, S.mem M → IsAlternating M)
    (hge : RankGe S s) (hle : RankLe S r) :
    S.dim ≤ if n = r + 1 then r * (r + 1) / 2 - s * s / 4
            else (n - 1) * (r / 2) - s * s / 4 := by
  by_cases hsucc : n = r + 1
  · simp only [hsucc, ↓reduceIte]
    subst hsucc
    have hodd : ¬ Even (r + 1) := by
      obtain ⟨m, rfl⟩ := hr_even
      rintro ⟨t, ht⟩; omega
    have hK' : HasAtLeastCard K (if Even (r + 1) then (r + 1) - 1 else (r + 1) - 2) := by
      simp only [hodd, ↓reduceIte]; exact hasAtLeastCard_mono hK (by omega)
    have h10 := theorem10_alt_lower_rank_bound hs_even (by omega) hK' hSalt hge
    simpa [Nat.mul_comm] using h10
  · simp only [hsucc, ↓reduceIte]
    have hne : n = r ∨ r + 2 ≤ n := by omega
    exact theorem12_upper_bound_ne_succ hs_even hr_even hsr hrn hne hK hSalt hge hle

/-- **Exact Sharpness of Repaired `Theorem 12` at `n = r + 1` (Arbitrary Characteristic):**
For every field `K` with `|K| ≥ r + 2` (including `char(K) = 2`) and even `s ≤ r`, the exact
maximal dimension of an alternating affine subspace of `(r + 1) × (r + 1)` matrices with rank
range `[s, r]` is `r * (r + 1) / 2 - s * s / 4` (exceeding Rubei's published formula by `r / 2`). -/
theorem theorem12_exact_at_n_eq_r_add_one (K : Type*) [Field K] {s r : Nat}
    (hs_even : Even s) (hr_even : Even r) (hsr : s ≤ r) (hK : HasAtLeastCard K (r + 2)) :
    (∀ S : AffMatSubspace K (r + 1) (r + 1),
        (∀ M, S.mem M → IsAlternating M) → RankGe S s → RankLe S r →
        S.dim ≤ r * (r + 1) / 2 - s * s / 4) ∧
    (∃ S : AffMatSubspace K (r + 1) (r + 1),
        (∀ M, S.mem M → IsAlternating M) ∧ InAffRankRange S s r ∧
        S.dim = r * (r + 1) / 2 - s * s / 4) := by
  refine ⟨fun S hSalt hge hle => by
      simpa using theorem12_repaired_piecewise hs_even hr_even hsr (Nat.le_succ r) hK hSalt hge hle,
    ?_⟩
  obtain ⟨m, rfl⟩ := hr_even
  obtain ⟨S, hSalt, hmin, hstd, hdim⟩ :=
    exists_alt_sharp_lower_rank_subspace K (n := m + m + 1) hs_even (by omega)
  have hle : RankLe S (m + m) := by
    intro M hM
    obtain ⟨t, ht⟩ := IsAlternating.even_rank (hSalt M hM)
    have hle_n : M.rank ≤ m + m + 1 := Matrix.rank_le_width M
    omega
  have hmax : HasMaxRank S (m + m) :=
    ⟨hle, stdAltBlock K (m + m + 1) m, hstd m (by omega) (by omega),
     by rw [rank_stdAltBlock (by omega)]; omega⟩
  refine ⟨S, hSalt, ⟨hmin, hmax⟩, ?_⟩
  rw [hdim]
  have hcomm : (m + m + 1) * (m + m + 1 - 1) / 2 = (m + m) * (m + m + 1) / 2 := by
    simp [Nat.mul_comm]
  rw [hcomm]

/-- **Exact Sharpness of `Theorem 12` at `n = r` (Arbitrary Characteristic):**
For every field `K` with `|K| ≥ r + 2` (including `char(K) = 2`) and even `s ≤ r`, the exact
maximal dimension at `n = r` is `(r - 1) * (r / 2) - s * s / 4`. -/
theorem theorem12_exact_at_n_eq_r (K : Type*) [Field K] {s r : Nat}
    (hs_even : Even s) (hr_even : Even r) (hsr : s ≤ r) (hK : HasAtLeastCard K (r + 2)) :
    (∀ S : AffMatSubspace K r r,
        (∀ M, S.mem M → IsAlternating M) → RankGe S s → RankLe S r →
        S.dim ≤ (r - 1) * (r / 2) - s * s / 4) ∧
    (∃ S : AffMatSubspace K r r,
        (∀ M, S.mem M → IsAlternating M) ∧ InAffRankRange S s r ∧
        S.dim = (r - 1) * (r / 2) - s * s / 4) := by
  refine ⟨fun S hSalt hge hle =>
      theorem12_upper_bound_ne_succ hs_even hr_even hsr le_rfl (Or.inl rfl) hK hSalt hge hle, ?_⟩
  obtain ⟨S, hSalt, hmin, hstd, hdim⟩ := exists_alt_sharp_lower_rank_subspace K hs_even hsr
  obtain ⟨m, rfl⟩ := hr_even
  have hmax : HasMaxRank S (m + m) :=
    ⟨fun M _ => Matrix.rank_le_width M, stdAltBlock K (m + m) m,
     hstd m (by omega) (by omega), by rw [rank_stdAltBlock (by omega)]; omega⟩
  refine ⟨S, hSalt, ⟨hmin, hmax⟩, ?_⟩
  rw [hdim]
  have h1 : (m + m) * (m + m - 1) / 2 = (m + m - 1) * ((m + m) / 2) := by
    have hhalf : (m + m) / 2 = m := by omega
    have hmul : (m + m) * (m + m - 1) = 2 * ((m + m - 1) * m) := by ring
    rw [hhalf, hmul, Nat.mul_div_cancel_left _ (by decide)]
  rw [h1]

/-- **Formal Refutation 1 of Published `Theorem 12` (`n = 3, s = 2, r = 2`):**
Over EVERY field `K`, there exists a `2`-dimensional alternating affine subspace of `3 × 3`
matrices with constant rank `2`, strictly exceeding the printed bound
`(3 - 1) * (2 / 2) - 2^2 / 4 = 1`. -/
theorem theorem12_refutation_n3_s2_r2 (K : Type*) [Field K] :
    ∃ S : AffMatSubspace K 3 3,
      (∀ M, S.mem M → IsAlternating M) ∧
      InAffRankRange S 2 2 ∧
      S.dim = 2 ∧
      (3 - 1) * (2 / 2) - 2 * 2 / 4 < S.dim := by
  obtain ⟨S, hSalt, hmin, hstd, hdim⟩ :=
    exists_alt_sharp_lower_rank_subspace K (n := 3) (s := 2) ⟨1, rfl⟩ (by omega)
  have hle : RankLe S 2 := by
    intro M hM
    obtain ⟨t, ht⟩ := IsAlternating.even_rank (hSalt M hM)
    have h3 : M.rank ≤ 3 := Matrix.rank_le_width M
    omega
  have hmax : HasMaxRank S 2 :=
    ⟨hle, stdAltBlock K 3 1, hstd 1 (by omega) (by omega), rank_stdAltBlock (by omega)⟩
  refine ⟨S, hSalt, ⟨hmin, hmax⟩, by norm_num at hdim; exact hdim, ?_⟩
  norm_num at hdim; omega

/-- **Formal Refutation 2 of Published `Theorem 12` (`n = 5, s = 4, r = 4`):**
Over EVERY field `K`, there exists a `6`-dimensional alternating affine subspace of `5 × 5`
matrices with constant rank `4`, strictly exceeding the printed bound
`(5 - 1) * (4 / 2) - 4^2 / 4 = 4`. -/
theorem theorem12_refutation_n5_s4_r4 (K : Type*) [Field K] :
    ∃ S : AffMatSubspace K 5 5,
      (∀ M, S.mem M → IsAlternating M) ∧
      InAffRankRange S 4 4 ∧
      S.dim = 6 ∧
      (5 - 1) * (4 / 2) - 4 * 4 / 4 < S.dim := by
  obtain ⟨S, hSalt, hmin, hstd, hdim⟩ :=
    exists_alt_sharp_lower_rank_subspace K (n := 5) (s := 4) ⟨2, rfl⟩ (by omega)
  have hle : RankLe S 4 := by
    intro M hM
    obtain ⟨t, ht⟩ := IsAlternating.even_rank (hSalt M hM)
    have h5 : M.rank ≤ 5 := Matrix.rank_le_width M
    omega
  have hmax : HasMaxRank S 4 :=
    ⟨hle, stdAltBlock K 5 2, hstd 2 (by omega) (by omega), rank_stdAltBlock (by omega)⟩
  refine ⟨S, hSalt, ⟨hmin, hmax⟩, by norm_num at hdim; exact hdim, ?_⟩
  norm_num at hdim; omega

/-- **Formal Refutation 3 of Published `Theorem 12` (`n = 3, s = 0, r = 2`):**
Over EVERY field `K`, the entire `3`-dimensional space of `3 × 3` alternating matrices has rank
range `[0, 2]`, strictly exceeding the printed bound `(3 - 1) * (2 / 2) - 0 = 2`. -/
theorem theorem12_refutation_n3_s0_r2 (K : Type*) [Field K] :
    ∃ S : AffMatSubspace K 3 3,
      (∀ M, S.mem M → IsAlternating M) ∧
      InAffRankRange S 0 2 ∧
      S.dim = 3 ∧
      (3 - 1) * (2 / 2) - 0 * 0 / 4 < S.dim := by
  obtain ⟨S, hSalt, hmin, hstd, hdim⟩ :=
    exists_alt_sharp_lower_rank_subspace K (n := 3) (s := 0) ⟨0, rfl⟩ (by omega)
  have hle : RankLe S 2 := by
    intro M hM
    obtain ⟨t, ht⟩ := IsAlternating.even_rank (hSalt M hM)
    have h3 : M.rank ≤ 3 := Matrix.rank_le_width M
    omega
  have hmax : HasMaxRank S 2 :=
    ⟨hle, stdAltBlock K 3 1, hstd 1 (by omega) (by omega), rank_stdAltBlock (by omega)⟩
  refine ⟨S, hSalt, ⟨hmin, hmax⟩, by norm_num at hdim; exact hdim, ?_⟩
  norm_num at hdim; omega

/-- **Degeneracy of Eq. `(5)` at `i = j` (`theorem12_eq5_diag_degeneracy`):**
Because `stdSymplectic K k` is alternating, `u ⬝ᵥ (J_{2k} *ᵥ u) = 0` holds identically for EVERY
`u ∈ K^{2k}`. Consequently, the diagonal `i = j` quadratic form vanishes identically on the full
`(2 * k)`-dimensional space `⊤ : Submodule K (Fin (2 * k) → K)` and cannot bound column dimension
by `k`, explaining both why `i ≠ j` is required in Eq. `(5)` and why `n = r + 1` (`d = 1`) fails. -/
theorem theorem12_eq5_diag_degeneracy (K : Type*) [Field K] (k : Nat) :
    (∀ u : Fin (2 * k) → K, u ⬝ᵥ ((stdSymplectic K k).mulVec u) = 0) ∧
    (∃ W : Submodule K (Fin (2 * k) → K),
      (∀ u ∈ W, u ⬝ᵥ ((stdSymplectic K k).mulVec u) = 0) ∧
      Module.finrank K W = 2 * k) := by
  have h0 : ∀ u : Fin (2 * k) → K, u ⬝ᵥ ((stdSymplectic K k).mulVec u) = 0 := fun u =>
    (isAlternating_stdSymplectic K k).dotProduct_mulVec_self u
  refine ⟨h0, ⊤, fun u _ => h0 u, ?_⟩
  rw [finrank_top, Module.finrank_pi, Fintype.card_fin]

/-! ## Section 2: Row-Echelon Form, `Proposition 17`, and `GF(2)` Sharpness -/

/-- Row `i` of `A` is identically zero. -/
def IsZeroRow {K : Type*} [Zero K] {m n : Nat} (A : Matrix (Fin m) (Fin n) K) (i : Fin m) : Prop :=
  ∀ j : Fin n, A i j = 0

/-- Column `j` is the leading (first nonzero) pivot column of row `i` in `A`. -/
def IsRowPivot {K : Type*} [Zero K] {m n : Nat} (A : Matrix (Fin m) (Fin n) K)
    (i : Fin m) (j : Fin n) : Prop :=
  A i j ≠ 0 ∧ ∀ k : Fin n, k < j → A i k = 0

/-- **Row-Echelon Form (`IsRowEchelon`):**
1. All zero rows appear below all nonzero rows (`i₁ < i₂ → IsZeroRow A i₁ → IsZeroRow A i₂`);
2. The leading nonzero entry of every row lies strictly to the right of every earlier row's
   leading nonzero entry (equivalently, if `IsRowPivot A i₁ j₁`, then every lower row `i₂ > i₁`
   vanishes in all columns `j₂ ≤ j₁`). -/
def IsRowEchelon {K : Type*} [Zero K] {m n : Nat} (A : Matrix (Fin m) (Fin n) K) : Prop :=
  (∀ i₁ i₂ : Fin m, i₁ < i₂ → IsZeroRow A i₁ → IsZeroRow A i₂) ∧
  (∀ i₁ i₂ : Fin m, i₁ < i₂ → ∀ j₁ : Fin n, IsRowPivot A i₁ j₁ →
    ∀ j₂ : Fin n, j₂ ≤ j₁ → A i₂ j₂ = 0)

/-- Every nonzero row of a finite matrix admits a unique minimal leading pivot column. -/
theorem exists_isRowPivot_of_not_isZeroRow {K : Type*} [Zero K] {m n : Nat}
    {A : Matrix (Fin m) (Fin n) K} {i : Fin m} (hnz : ¬ IsZeroRow A i) :
    ∃ j : Fin n, IsRowPivot A i j := by
  classical
  have hne : (Finset.univ.filter fun j : Fin n => A i j ≠ 0).Nonempty := by
    by_contra hemp
    apply hnz
    intro j
    by_contra hj
    exact hemp ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  let j₀ := (Finset.univ.filter fun j : Fin n => A i j ≠ 0).min' hne
  have hj₀_mem := Finset.min'_mem _ hne
  refine ⟨j₀, (Finset.mem_filter.mp hj₀_mem).2, fun k hk => ?_⟩
  by_contra hknz
  have hk_mem : k ∈ Finset.univ.filter fun j : Fin n => A i j ≠ 0 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hknz⟩
  exact not_le_of_gt hk (Finset.min'_le _ _ hk_mem)

/-- In a row-echelon matrix, if row `i` is nonzero, then every earlier row `i' ≤ i` is nonzero,
and `i.val + 1 ≤ A.rank`. -/
theorem IsRowEchelon.rank_ge_of_not_isZeroRow {K : Type*} [Field K] {m n : Nat}
    {A : Matrix (Fin m) (Fin n) K} (hech : IsRowEchelon A)
    {i₀ : Fin m} (hnz : ¬ IsZeroRow A i₀) :
    i₀.val + 1 ≤ A.rank := by
  classical
  have hnz_le : ∀ a : Fin (i₀.val + 1), ¬ IsZeroRow A ⟨a.val, by omega⟩ := by
    intro a hz
    by_cases hlt : a.val < i₀.val
    · exact hnz (hech.1 ⟨a.val, by omega⟩ i₀ hlt hz)
    · have heq : (⟨a.val, by omega⟩ : Fin m) = i₀ := Fin.ext (show a.val = i₀.val by omega)
      exact hnz (heq ▸ hz)
  have hex : ∀ a : Fin (i₀.val + 1), ∃ j : Fin n, IsRowPivot A ⟨a.val, by omega⟩ j := fun a =>
    exists_isRowPivot_of_not_isZeroRow (hnz_le a)
  choose colIdx hcolIdx using hex
  let rowIdx : Fin (i₀.val + 1) → Fin m := fun a => ⟨a.val, by omega⟩
  apply rank_ge_of_invertible_submatrix rowIdx colIdx
  have hut : (A.submatrix rowIdx colIdx).IsUpperTriangular := by
    intro a b hab
    have hlt : rowIdx b < rowIdx a := hab
    exact hech.2 (rowIdx b) (rowIdx a) hlt (colIdx b) (hcolIdx b) (colIdx b) le_rfl
  rw [Matrix.det_of_isUpperTriangular hut]
  exact Finset.prod_ne_zero_iff.mpr fun a _ => (hcolIdx a).1

/-- If all rows `i ≥ r` of `A` are zero, then `A.rank ≤ r`. -/
theorem rank_le_of_zero_rows_ge {K : Type*} [Field K] {m n r : Nat}
    {A : Matrix (Fin m) (Fin n) K} (hrm : r ≤ m)
    (hzero : ∀ i : Fin m, r ≤ i.val → IsZeroRow A i) :
    A.rank ≤ r := by
  let f : Fin r → (Fin m → K) := fun k =>
    Pi.single (⟨k.val, lt_of_lt_of_le k.isLt hrm⟩ : Fin m) (1 : K)
  let T : Submodule K (Fin m → K) := Submodule.span K (Set.range f)
  have hle_T : LinearMap.range A.mulVecLin ≤ T := by
    rintro y ⟨x, rfl⟩
    have hsum : A.mulVec x =
        ∑ k : Fin r, (A.mulVec x ⟨k.val, lt_of_lt_of_le k.isLt hrm⟩) • f k := by
      ext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, f]
      by_cases hi : i.val < r
      · rw [Finset.sum_eq_single (⟨i.val, hi⟩ : Fin r)]
        · simp
        · intro k _ hk
          have hne : (⟨k.val, lt_of_lt_of_le k.isLt hrm⟩ : Fin m) ≠ i := fun h =>
            hk (Fin.ext (by simpa using congrArg Fin.val h))
          simp [Pi.single_eq_of_ne' hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_zero]
        · simp only [Matrix.mulVec, dotProduct]
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [hzero i (by omega) j, zero_mul]
        · intro k _
          have hne : (⟨k.val, lt_of_lt_of_le k.isLt hrm⟩ : Fin m) ≠ i := fun h =>
            hi (h ▸ k.isLt)
          simp [Pi.single_eq_of_ne' hne]
    rw [Matrix.mulVecLin_apply, hsum]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  calc A.rank ≤ Module.finrank K T := Submodule.finrank_mono hle_T
    _ ≤ Fintype.card (Fin r) := finrank_span_range_le_card f
    _ = r := Fintype.card_fin r

/-- One-shot unit upper-triangular column-clearing matrix `colClearMat p c`:
adds `c j` times column `p` to every strictly later column `j > p` (`det = 1`). -/
def colClearMat {K : Type*} [Ring K] {n : Nat} (p : Fin n) (c : Fin n → K) :
    Matrix (Fin n) (Fin n) K :=
  Matrix.of fun a b =>
    if a = b then 1
    else if a = p ∧ p < b then c b
    else 0

/-- `colClearMat p c` is unit upper-triangular, hence has determinant `1 ≠ 0`. -/
theorem det_colClearMat {K : Type*} [CommRing K] {n : Nat} (p : Fin n) (c : Fin n → K) :
    (colClearMat p c).det = 1 := by
  have hut : (colClearMat p c).IsUpperTriangular := by
    intro a b hab
    have hne : a ≠ b := ne_of_gt hab
    have hnot : ¬ (a = p ∧ p < b) := fun h => lt_asymm hab (h.1 ▸ h.2)
    simp [colClearMat, hne, hnot]
  rw [Matrix.det_of_isUpperTriangular hut]
  exact Finset.prod_eq_one fun i _ => by simp [colClearMat]

/-- Explicit entry formula for `A * colClearMat p c`. -/
theorem mul_colClearMat_apply {K : Type*} [CommRing K] {m n : Nat}
    (A : Matrix (Fin m) (Fin n) K) (p : Fin n) (c : Fin n → K) (i : Fin m) (j : Fin n) :
    (A * colClearMat p c) i j = A i j + if p < j then A i p * c j else 0 := by
  rw [Matrix.mul_apply]
  by_cases hpj : p < j
  · have hne : p ≠ j := ne_of_lt hpj
    have hsum : ∑ k : Fin n, A i k * colClearMat p c k j =
        A i j * colClearMat p c j j + A i p * colClearMat p c p j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      congr 1
      rw [Finset.sum_eq_single p]
      · intro k hk hkp
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        simp [colClearMat, hkj, hkp]
      · intro hnot
        exact absurd (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩) hnot
    rw [hsum]
    simp [colClearMat, hpj, hne]
  · rw [Finset.sum_eq_single j]
    · simp [colClearMat, hpj]
    · intro k _ hkj
      have hnot : ¬ (k = p ∧ p < j) := fun h => hpj h.2
      simp [colClearMat, hkj, hnot]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Right-multiplication by `colClearMat p c` preserves `IsZeroRow`, `IsRowPivot`, and
`IsRowEchelon` on EVERY row-echelon matrix `A`! -/
theorem IsRowEchelon.mul_colClearMat {K : Type*} [CommRing K] {m n : Nat}
    {A : Matrix (Fin m) (Fin n) K} (hech : IsRowEchelon A) (p : Fin n) (c : Fin n → K) :
    IsRowEchelon (A * colClearMat p c) ∧
    (∀ i : Fin m, IsZeroRow (A * colClearMat p c) i ↔ IsZeroRow A i) ∧
    (∀ i : Fin m, ∀ j : Fin n, IsRowPivot (A * colClearMat p c) i j ↔ IsRowPivot A i j) := by
  have hz_iff : ∀ i : Fin m, IsZeroRow (A * colClearMat p c) i ↔ IsZeroRow A i := by
    intro i
    constructor
    · intro hz
      by_contra hnz
      obtain ⟨j₀, hj₀⟩ := exists_isRowPivot_of_not_isZeroRow hnz
      have h0 := hz j₀
      rw [mul_colClearMat_apply] at h0
      by_cases hpj : p < j₀
      · simp only [hpj, ↓reduceIte, hj₀.2 p hpj, zero_mul, add_zero] at h0
        exact hj₀.1 h0
      · simp only [hpj, ↓reduceIte, add_zero] at h0
        exact hj₀.1 h0
    · intro hz j
      rw [mul_colClearMat_apply, hz j, hz p]
      simp
  have hpiv_iff : ∀ i : Fin m, ∀ j : Fin n,
      IsRowPivot (A * colClearMat p c) i j ↔ IsRowPivot A i j := by
    intro i j
    constructor
    · intro ⟨hnz, hprev⟩
      have hprevA_nat : ∀ t : Nat, (ht : t < n) → t < j.val → A i ⟨t, ht⟩ = 0 := by
        intro t
        induction t using Nat.strongRecOn with
        | ind t ih =>
            intro ht htj
            have h0 := hprev ⟨t, ht⟩ htj
            rw [mul_colClearMat_apply] at h0
            by_cases hpk : p < (⟨t, ht⟩ : Fin n)
            · have hp_lt : p.val < t := hpk
              have hp0 : A i p = 0 := by
                have h := ih p.val hp_lt p.isLt (lt_trans hp_lt htj)
                simpa using h
              simp only [hpk, ↓reduceIte, hp0, zero_mul, add_zero] at h0
              exact h0
            · simp only [hpk, ↓reduceIte, add_zero] at h0
              exact h0
      have hprevA : ∀ k : Fin n, k < j → A i k = 0 := fun k hkj => hprevA_nat k.val k.isLt hkj
      refine ⟨?_, hprevA⟩
      rw [mul_colClearMat_apply] at hnz
      by_cases hpj : p < j
      · simp only [hpj, ↓reduceIte, hprevA p hpj, zero_mul, add_zero] at hnz; exact hnz
      · simp only [hpj, ↓reduceIte, add_zero] at hnz; exact hnz
    · intro ⟨hnz, hprev⟩
      refine ⟨?_, fun k hkj => ?_⟩
      · rw [mul_colClearMat_apply]
        by_cases hpj : p < j
        · simp only [hpj, ↓reduceIte, hprev p hpj, zero_mul, add_zero]; exact hnz
        · simp only [hpj, ↓reduceIte, add_zero]; exact hnz
      · rw [mul_colClearMat_apply, hprev k hkj]
        by_cases hpk : p < k
        · simp only [hpk, ↓reduceIte, hprev p (hpk.trans hkj), zero_mul, add_zero]
        · simp only [hpk, ↓reduceIte, add_zero]
  refine ⟨⟨fun i₁ i₂ hlt hz₁ => (hz_iff i₂).mpr (hech.1 i₁ i₂ hlt ((hz_iff i₁).mp hz₁)),
    fun i₁ i₂ hlt j₁ hpiv j₂ hle => ?_⟩, hz_iff, hpiv_iff⟩
  have hpivA := (hpiv_iff i₁ j₁).mp hpiv
  rw [mul_colClearMat_apply, hech.2 i₁ i₂ hlt j₁ hpivA j₂ hle]
  by_cases hpj : p < j₂
  · simp only [hpj, ↓reduceIte, hech.2 i₁ i₂ hlt j₁ hpivA p (le_of_lt (lt_of_lt_of_le hpj hle)),
      zero_mul, add_zero]
  · simp only [hpj, ↓reduceIte, add_zero]

/-- Row support `Z(S, i) := { j : Fin n | ∃ A ∈ S, A i j ≠ 0 }` for `i : Fin m`
(repairing the printed `i = 1, ..., n` typo to `i : Fin m`). -/
def rowSupportZ {K : Type*} [Field K] {m n : Nat}
    (S : AffMatSubspace K m n) (i : Fin m) : Set (Fin n) :=
  { j : Fin n | ∃ A : Matrix (Fin m) (Fin n) K, S.mem A ∧ A i j ≠ 0 }

/-- Active row set `P := { i : Fin m | Z(S, i).Nonempty }`. -/
def activeRowSet {K : Type*} [Field K] {m n : Nat} (S : AffMatSubspace K m n) : Set (Fin m) :=
  { i : Fin m | (rowSupportZ S i).Nonempty }

/-- Minimal pivot column `j_i := min Z(S, i)` for an active row `i ∈ P`. -/
noncomputable def minPivotCol {K : Type*} [Field K] {m n : Nat}
    (S : AffMatSubspace K m n) (i : Fin m) (hi : i ∈ activeRowSet S) : Fin n := by
  classical
  have hfin : (Finset.univ.filter fun j : Fin n => j ∈ rowSupportZ S i).Nonempty := by
    obtain ⟨j, hj⟩ := hi
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  exact (Finset.univ.filter fun j : Fin n => j ∈ rowSupportZ S i).min' hfin

/-- `minPivotCol S i hi` belongs to `rowSupportZ S i` and is `≤` every element of `rowSupportZ S i`. -/
theorem minPivotCol_spec {K : Type*} [Field K] {m n : Nat}
    (S : AffMatSubspace K m n) (i : Fin m) (hi : i ∈ activeRowSet S) :
    minPivotCol S i hi ∈ rowSupportZ S i ∧
    ∀ A : Matrix (Fin m) (Fin n) K, S.mem A → ∀ j : Fin n, j < minPivotCol S i hi → A i j = 0 := by
  classical
  have hfin : (Finset.univ.filter fun j : Fin n => j ∈ rowSupportZ S i).Nonempty := by
    obtain ⟨j, hj⟩ := hi
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  have hmem : minPivotCol S i hi ∈ rowSupportZ S i :=
    (Finset.mem_filter.mp (Finset.min'_mem _ hfin)).2
  refine ⟨hmem, fun A hA j hlt => ?_⟩
  by_contra hnz
  have hj_mem : j ∈ Finset.univ.filter fun c : Fin n => c ∈ rowSupportZ S i :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨A, hA, hnz⟩⟩
  exact not_le_of_gt hlt (Finset.min'_le _ _ hj_mem)

/-- **Rubei's `Proposition 17` (`proposition17_row_echelon_common_pivots`):**
Let `S : AffMatSubspace K m n` consist entirely of row-echelon matrices with `HasMaxRank S r`.
1. `activeRowSet S = { i : Fin m | i.val < r }` (unconditional over every field `K`!).
2. If `|K| ≥ r + 1`, there exists `H ∈ S` simultaneously realizing every minimal pivot
   `H i (minPivotCol S i hi) ≠ 0` for all `i ∈ activeRowSet S` (which forces strictly increasing
   pivots `j_0 < j_1 < ... < j_{r-1}`). -/
theorem proposition17_row_echelon_common_pivots {K : Type*} [Field K] {m n r : Nat}
    {S : AffMatSubspace K m n}
    (hech : ∀ A, S.mem A → IsRowEchelon A)
    (hmax : HasMaxRank S r) :
    (∀ i : Fin m, i ∈ activeRowSet S ↔ i.val < r) ∧
    (HasAtLeastCard K (r + 1) →
      ∃ H : Matrix (Fin m) (Fin n) K, S.mem H ∧
        ∀ (i : Fin m) (hi : i ∈ activeRowSet S), H i (minPivotCol S i hi) ≠ 0) := by
  classical
  obtain ⟨hle, G, hG_mem, hG_rank⟩ := hmax
  have hrm : r ≤ m := hG_rank ▸ Matrix.rank_le_height G
  -- Part 1: `i ∈ activeRowSet S ↔ i.val < r`.
  have hP : ∀ i : Fin m, i ∈ activeRowSet S ↔ i.val < r := by
    intro i
    constructor
    · rintro ⟨j, A, hA, hnz⟩
      have hge := (hech A hA).rank_ge_of_not_isZeroRow (fun hz => hnz (hz j))
      have hler := hle A hA
      omega
    · intro hir
      have hGnz : ¬ IsZeroRow G i := by
        intro hz
        have hzero : ∀ i' : Fin m, i.val ≤ i'.val → IsZeroRow G i' := by
          intro i' hi'
          by_cases hlt : i.val < i'.val
          · exact (hech G hG_mem).1 i i' hlt hz
          · have heq : i = i' := Fin.ext (by omega)
            exact heq ▸ hz
        have hle_i : G.rank ≤ i.val := rank_le_of_zero_rows_ge (le_of_lt i.isLt) hzero
        omega
      obtain ⟨j, hj⟩ := exists_isRowPivot_of_not_isZeroRow hGnz
      exact ⟨j, G, hG_mem, hj.1⟩
  refine ⟨hP, fun hK => ?_⟩
  -- Part 2: Induction on `k ≤ r`: find `A ∈ S` with `A i (j_i) ≠ 0` for all `i.val < k`.
  have hind : ∀ k : Nat, k ≤ r →
      ∃ A : Matrix (Fin m) (Fin n) K, S.mem A ∧
        ∀ (i : Fin m) (hi : i ∈ activeRowSet S), i.val < k → A i (minPivotCol S i hi) ≠ 0 := by
    intro k
    induction k with
    | zero =>
        intro _
        exact ⟨S.base, S.base_mem, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ k ih =>
        intro hkr
        obtain ⟨A, hA_mem, hA_piv⟩ := ih (by omega)
        let ik : Fin m := ⟨k, by omega⟩
        have hik_mem : ik ∈ activeRowSet S := (hP ik).mpr (by dsimp [ik]; omega)
        let jk := minPivotCol S ik hik_mem
        by_cases hAk : A ik jk ≠ 0
        · refine ⟨A, hA_mem, fun i hi hik => ?_⟩
          by_cases hlt : i.val < k
          · exact hA_piv i hi hlt
          · have heq : i = ik := Fin.ext (by dsimp [ik]; omega)
            subst heq; exact hAk
        · push Not at hAk
          obtain ⟨A', hA'_mem, hA'_nz⟩ := (minPivotCol_spec S ik hik_mem).1
          -- Build the finite set of at most `k + 1 ≤ r` forbidden scalars `Bad ⊆ K`.
          let badVal : Fin k → K := fun t =>
            let it : Fin m := ⟨t.val, by omega⟩
            have hit : it ∈ activeRowSet S := (hP it).mpr (by dsimp [it]; omega)
            let jt := minPivotCol S it hit
            if A it jt = A' it jt then 1 else -(A' it jt) * (A it jt - A' it jt)⁻¹
          let Bad : Finset K := insert (1 : K) (Finset.univ.image badVal)
          have hBad_card : Bad.card ≤ r := by
            calc Bad.card ≤ (Finset.univ.image badVal).card + 1 := Finset.card_insert_le _ _
              _ ≤ (Finset.univ : Finset (Fin k)).card + 1 :=
                  Nat.add_le_add_right Finset.card_image_le 1
              _ = k + 1 := by simp
              _ ≤ r := hkr
          obtain ⟨lam, hlam_not⟩ := exists_notMem_of_hasAtLeastCard hK Bad (by omega)
          have hlam_ne1 : lam ≠ 1 := fun h => hlam_not (h ▸ Finset.mem_insert_self 1 _)
          let B : Matrix (Fin m) (Fin n) K := lam • A + (1 - lam) • A'
          have hB_mem : S.mem B := by
            have hA_d : A - S.base ∈ S.dir := hA_mem
            have hA'_d : A' - S.base ∈ S.dir := hA'_mem
            have hEq : B - S.base = lam • (A - S.base) + (1 - lam) • (A' - S.base) := by
              ext i j; simp only [B, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
                smul_eq_mul]; ring
            change B - S.base ∈ S.dir
            rw [hEq]
            exact S.dir.add_mem (S.dir.smul_mem lam hA_d) (S.dir.smul_mem (1 - lam) hA'_d)
          refine ⟨B, hB_mem, fun i hi hik => ?_⟩
          by_cases hlt : i.val < k
          · let t : Fin k := ⟨i.val, hlt⟩
            have hit_eq : (⟨t.val, by omega⟩ : Fin m) = i := Fin.ext rfl
            have hA_nz : A i (minPivotCol S i hi) ≠ 0 := hA_piv i hi hlt
            have hne_bad : lam ≠ badVal t := fun h =>
              hlam_not (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, h.symm⟩))
            simp only [B, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
            by_cases heqA : A i (minPivotCol S i hi) = A' i (minPivotCol S i hi)
            · rw [← heqA]
              have hcalc : lam * A i (minPivotCol S i hi) + (1 - lam) * A i (minPivotCol S i hi) =
                  A i (minPivotCol S i hi) := by ring
              rw [hcalc]; exact hA_nz
            · intro h0
              have hdiff : A i (minPivotCol S i hi) - A' i (minPivotCol S i hi) ≠ 0 :=
                sub_ne_zero.mpr heqA
              have hlam_eq : lam =
                  -(A' i (minPivotCol S i hi)) * (A i (minPivotCol S i hi) - A' i (minPivotCol S i hi))⁻¹ := by
                have h1 : lam * (A i (minPivotCol S i hi) - A' i (minPivotCol S i hi)) =
                    -(A' i (minPivotCol S i hi)) := by
                  linear_combination h0
                calc lam = lam * ((A i (minPivotCol S i hi) - A' i (minPivotCol S i hi)) *
                        (A i (minPivotCol S i hi) - A' i (minPivotCol S i hi))⁻¹) := by
                      rw [mul_inv_cancel₀ hdiff, mul_one]
                  _ = (lam * (A i (minPivotCol S i hi) - A' i (minPivotCol S i hi))) *
                        (A i (minPivotCol S i hi) - A' i (minPivotCol S i hi))⁻¹ := by ring
                  _ = _ := by rw [h1]
              have hbad_eq : badVal t =
                  -(A' i (minPivotCol S i hi)) * (A i (minPivotCol S i hi) - A' i (minPivotCol S i hi))⁻¹ := by
                dsimp only [badVal]
                have hgen : ∀ (x : Fin m) (hx : x ∈ activeRowSet S), x = i →
                    (if A x (minPivotCol S x hx) = A' x (minPivotCol S x hx) then (1 : K)
                     else -(A' x (minPivotCol S x hx)) *
                       (A x (minPivotCol S x hx) - A' x (minPivotCol S x hx))⁻¹) =
                    -(A' i (minPivotCol S i hi)) *
                      (A i (minPivotCol S i hi) - A' i (minPivotCol S i hi))⁻¹ := by
                  rintro _ _ rfl
                  simp only [heqA, ↓reduceIte]
                exact hgen ⟨t.val, by omega⟩ _ hit_eq
              exact hne_bad (hlam_eq.trans hbad_eq.symm)
          · have heq : i = ik := Fin.ext (by dsimp [ik]; omega)
            subst heq
            simp only [B, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
            change lam * A ik jk + (1 - lam) * A' ik jk ≠ 0
            rw [hAk, mul_zero, zero_add]
            exact mul_ne_zero (sub_ne_zero.mpr hlam_ne1.symm) hA'_nz
  obtain ⟨H, hH_mem, hH_piv⟩ := hind r le_rfl
  exact ⟨H, hH_mem, fun i hi => hH_piv i hi ((hP i).mp hi)⟩

/-- **Sharp `GF(2)` Counterexample to `Proposition 17` Without `|K| ≥ r + 1`:**
Over `ZMod 2` (`|K| = 2 < r + 1 = 3`), the `2 × 4` row-echelon affine subspace
`S = { !![a, 1, 0, 0; 0, 0, 1 - a, 1] | a : ZMod 2 }` has constant rank `r = 2`,
minimal pivots `j_0 = 0` and `j_1 = 2`, yet NO matrix `H ∈ S` has both `H 0 0 ≠ 0` and
`H 1 2 ≠ 0`. -/
theorem proposition17_gf2_sharpness_witness :
    ∃ S : AffMatSubspace (ZMod 2) 2 4,
      (∀ A, S.mem A → IsRowEchelon A) ∧
      HasMaxRank S 2 ∧
      (∀ i : Fin 2, i ∈ activeRowSet S) ∧
      (∀ H, S.mem H → ¬ (H 0 0 ≠ 0 ∧ H 1 2 ≠ 0)) ∧
      (∃ A₀, S.mem A₀ ∧ A₀ 0 0 ≠ 0) ∧
      (∃ A₁, S.mem A₁ ∧ A₁ 1 2 ≠ 0) := by
  let baseM : Matrix (Fin 2) (Fin 4) (ZMod 2) := !![0, 1, 0, 0; 0, 0, 1, 1]
  let dirM : Matrix (Fin 2) (Fin 4) (ZMod 2) := !![1, 0, 0, 0; 0, 0, 1, 0]
  let S : AffMatSubspace (ZMod 2) 2 4 := ⟨baseM, Submodule.span (ZMod 2) {dirM}⟩
  have hmem_iff : ∀ A, S.mem A ↔ A = baseM ∨ A = baseM + dirM := by
    intro A
    change A - baseM ∈ Submodule.span (ZMod 2) {dirM} ↔ _
    rw [Submodule.mem_span_singleton]
    constructor
    · rintro ⟨a, ha⟩
      have ha2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      rcases ha2 a with rfl | rfl
      · left; rw [zero_smul] at ha; exact sub_eq_zero.mp ha.symm
      · right; rw [one_smul] at ha; rw [ha]; abel
    · rintro (rfl | rfl)
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
  have hech_base : IsRowEchelon baseM := by
    refine ⟨fun i₁ i₂ hlt hz => ?_, fun i₁ i₂ hlt j₁ hpiv j₂ hle => ?_⟩
    · fin_cases i₁ <;> fin_cases i₂
      · exact absurd hlt (lt_irrefl _)
      · exact absurd (hz 1) (by decide)
      · exact absurd hlt (by decide)
      · exact absurd hlt (lt_irrefl _)
    · fin_cases i₁ <;> fin_cases i₂
      · exact absurd hlt (lt_irrefl _)
      · have hj1 : j₁ = 1 := by
          fin_cases j₁
          · exact absurd hpiv.1 (by decide)
          · rfl
          · exact absurd (hpiv.2 1 (by decide)) (by decide)
          · exact absurd (hpiv.2 1 (by decide)) (by decide)
        subst hj1
        fin_cases j₂ <;> first | rfl | exact absurd hle (by decide)
      · exact absurd hlt (by decide)
      · exact absurd hlt (lt_irrefl _)
  have hech_sum : IsRowEchelon (baseM + dirM) := by
    refine ⟨fun i₁ i₂ hlt hz => ?_, fun i₁ i₂ hlt j₁ hpiv j₂ hle => ?_⟩
    · fin_cases i₁ <;> fin_cases i₂
      · exact absurd hlt (lt_irrefl _)
      · exact absurd (hz 0) (by decide)
      · exact absurd hlt (by decide)
      · exact absurd hlt (lt_irrefl _)
    · fin_cases i₁ <;> fin_cases i₂
      · exact absurd hlt (lt_irrefl _)
      · have hj1 : j₁ = 0 := by
          fin_cases j₁
          · rfl
          · exact absurd (hpiv.2 0 (by decide)) (by decide)
          · exact absurd (hpiv.2 0 (by decide)) (by decide)
          · exact absurd (hpiv.2 0 (by decide)) (by decide)
        subst hj1
        fin_cases j₂ <;> first | (change (baseM + dirM) 1 0 = 0; decide) | exact absurd hle (by decide)
      · exact absurd hlt (by decide)
      · exact absurd hlt (lt_irrefl _)
  have hbase_rank : baseM.rank = 2 := by
    apply le_antisymm (Matrix.rank_le_height baseM)
    apply rank_ge_of_invertible_submatrix ![0, 1] ![1, 2]
    rw [Matrix.det_fin_two]; decide
  refine ⟨S, fun A hA => by rcases (hmem_iff A).mp hA with rfl | rfl <;> assumption,
    ⟨fun A _ => Matrix.rank_le_height A, baseM, (hmem_iff _).mpr (Or.inl rfl), hbase_rank⟩,
    fun i => by
      fin_cases i
      · exact ⟨1, baseM, (hmem_iff _).mpr (Or.inl rfl), by decide⟩
      · exact ⟨2, baseM, (hmem_iff _).mpr (Or.inl rfl), by decide⟩,
    fun H hH ⟨h00, h12⟩ => by
      rcases (hmem_iff H).mp hH with rfl | rfl
      · exact h00 rfl
      · exact h12 (by decide),
    ⟨baseM + dirM, (hmem_iff _).mpr (Or.inr rfl), by decide⟩,
    ⟨baseM, (hmem_iff _).mpr (Or.inl rfl), by decide⟩⟩

/-! ## Section 3: Repaired `Theorem 13` (Row-Echelon Rank-Range Bounds) -/

/-- **Bottom-to-Top Pivot Clearing (`exists_colElim_pivot_only`):**
Given a row-echelon affine subspace `S` with `HasMaxRank S r` and `H ∈ S` attaining every minimal
pivot `j_i` (`i < r`), constructs an invertible `n × n` column-transformation matrix `Q`
(`Q.det = 1`) such that `S' = S.mapLR 1 Q` remains row-echelon, preserves `activeRowSet` and
`minPivotCol`, and `H' = H * Q ∈ S'` is supported SOLELY on `{(i, j_i) | i < r}`! -/
theorem exists_colElim_pivot_only {K : Type*} [Field K] {m n r : Nat}
    {S : AffMatSubspace K m n}
    (hech : ∀ A, S.mem A → IsRowEchelon A)
    (hmax : HasMaxRank S r)
    {H : Matrix (Fin m) (Fin n) K} (hH_mem : S.mem H)
    (hH_piv : ∀ (i : Fin m) (hi : i ∈ activeRowSet S), H i (minPivotCol S i hi) ≠ 0) :
    ∃ (Q : Matrix (Fin n) (Fin n) K),
      Q.det = 1 ∧
      (∀ A, S.mem A → IsRowEchelon (A * Q)) ∧
      (∀ i : Fin m, ∀ hi : i ∈ activeRowSet S, ∀ j : Fin n,
        j < minPivotCol S i hi → ∀ A, S.mem A → (A * Q) i j = 0) ∧
      (∀ i : Fin m, r ≤ i.val → ∀ A, S.mem A → IsZeroRow (A * Q) i) ∧
      (∀ i : Fin m, ∀ hi : i ∈ activeRowSet S, (H * Q) i (minPivotCol S i hi) ≠ 0) ∧
      (∀ i : Fin m, ∀ hi : i ∈ activeRowSet S, ∀ j : Fin n,
        j ≠ minPivotCol S i hi → (H * Q) i j = 0) := by
  classical
  have hP := (proposition17_row_echelon_common_pivots hech hmax).1
  have hrm : r ≤ m := by
    obtain ⟨_, G, _, hGr⟩ := hmax; exact hGr ▸ Matrix.rank_le_height G
  -- Induct on `t ≤ r`: clear rows `r - t, ..., r - 1` from bottom to top!
  have hind : ∀ t : Nat, t ≤ r →
      ∃ Q : Matrix (Fin n) (Fin n) K,
        Q.det = 1 ∧
        (∀ A, S.mem A → IsRowEchelon (A * Q)) ∧
        (∀ i : Fin m, ∀ hi : i ∈ activeRowSet S, ∀ j : Fin n,
          j < minPivotCol S i hi → ∀ A, S.mem A → (A * Q) i j = 0) ∧
        (∀ i : Fin m, r ≤ i.val → ∀ A, S.mem A → IsZeroRow (A * Q) i) ∧
        (∀ i : Fin m, ∀ hi : i ∈ activeRowSet S, (H * Q) i (minPivotCol S i hi) ≠ 0) ∧
        (∀ i : Fin m, ∀ hi : i ∈ activeRowSet S, r - t ≤ i.val → ∀ j : Fin n,
          j ≠ minPivotCol S i hi → (H * Q) i j = 0) := by
    intro t
    induction t with
    | zero =>
        intro _
        refine ⟨1, Matrix.det_one, fun A hA => by simpa using hech A hA,
          fun i hi j hlt A hA => by simpa using (minPivotCol_spec S i hi).2 A hA j hlt,
          fun i hir A hA j => by
            simp only [Matrix.mul_one]
            by_contra hnz
            have hmem : i ∈ activeRowSet S := ⟨j, A, hA, hnz⟩
            have hlt := (hP i).mp hmem
            omega,
          fun i hi => by simpa using hH_piv i hi,
          fun i hi hge _ _ => by have hlt := (hP i).mp hi; omega⟩
    | succ t ih =>
        intro htr
        obtain ⟨Q, hQdet, hQech, hQlt, hQz, hQpiv, hQclr⟩ := ih (by omega)
        let i₀ : Fin m := ⟨r - (t + 1), by omega⟩
        have hi₀ : i₀ ∈ activeRowSet S := (hP i₀).mpr (by dsimp [i₀]; omega)
        let p := minPivotCol S i₀ hi₀
        let HQ := H * Q
        have hHQ_p : HQ i₀ p ≠ 0 := hQpiv i₀ hi₀
        let c : Fin n → K := fun j => -(HQ i₀ j) * (HQ i₀ p)⁻¹
        let Q1 : Matrix (Fin n) (Fin n) K := colClearMat p c
        refine ⟨Q * Q1, by rw [Matrix.det_mul, hQdet, det_colClearMat, mul_one], ?_, ?_, ?_, ?_, ?_⟩
        · intro A hA
          rw [← Matrix.mul_assoc]
          exact ((hQech A hA).mul_colClearMat p c).1
        · intro i hi j hlt A hA
          rw [← Matrix.mul_assoc, mul_colClearMat_apply, hQlt i hi j hlt A hA]
          by_cases hpj : p < j
          · simp only [hpj, ↓reduceIte, hQlt i hi p (hpj.trans hlt) A hA, zero_mul, add_zero]
          · simp only [hpj, ↓reduceIte, add_zero]
        · intro i hir A hA
          rw [← Matrix.mul_assoc]
          exact (((hQech A hA).mul_colClearMat p c).2.1 i).mpr (hQz i hir A hA)
        · intro i hi
          rw [← Matrix.mul_assoc, mul_colClearMat_apply]
          by_cases hpj : p < minPivotCol S i hi
          · simp only [hpj, ↓reduceIte, hQlt i hi p hpj H hH_mem, zero_mul, add_zero]
            exact hQpiv i hi
          · simp only [hpj, ↓reduceIte, add_zero]; exact hQpiv i hi
        · intro i hi hge j hjne
          rw [← Matrix.mul_assoc, mul_colClearMat_apply]
          by_cases heq : i = i₀
          · subst heq
            by_cases hlt : j < p
            · rw [hQlt i₀ hi j hlt H hH_mem]
              have hnot : ¬ (p < j) := not_lt.mpr (le_of_lt hlt)
              simp only [hnot, ↓reduceIte, add_zero]
            · have hpj : p < j := lt_of_le_of_ne (le_of_not_gt hlt) hjne.symm
              simp only [hpj, ↓reduceIte]
              change HQ i₀ j + HQ i₀ p * (-(HQ i₀ j) * (HQ i₀ p)⁻¹) = 0
              calc HQ i₀ j + HQ i₀ p * (-(HQ i₀ j) * (HQ i₀ p)⁻¹)
                  = HQ i₀ j - HQ i₀ j * (HQ i₀ p * (HQ i₀ p)⁻¹) := by ring
                _ = HQ i₀ j - HQ i₀ j * 1 := by rw [mul_inv_cancel₀ hHQ_p]
                _ = 0 := by ring
          · have hgt : r - t ≤ i.val := by
              have hne_v : i.val ≠ r - (t + 1) := fun h => heq (Fin.ext h)
              omega
            have h0j : (H * Q) i j = 0 := hQclr i hi hgt j hjne
            -- Row `i > i₀` vanishes in column `p` because `HQ` is row echelon with pivot `(i₀, p)`!
            have hi_gt : i₀ < i := by change i₀.val < i.val; dsimp [i₀]; omega
            have hpiv_i₀ : IsRowPivot (H * Q) i₀ p :=
              ⟨hQpiv i₀ hi₀, fun k hk => hQlt i₀ hi₀ k hk H hH_mem⟩
            have h0p : (H * Q) i p = 0 := (hQech H hH_mem).2 i₀ i hi_gt p hpiv_i₀ p le_rfl
            rw [h0j, h0p]; simp
  obtain ⟨Q, hQdet, hQech, hQlt, hQz, hQpiv, hQclr⟩ := hind r le_rfl
  exact ⟨Q, hQdet, hQech, hQlt, hQz, hQpiv, fun i hi j hjne => hQclr i hi (by omega) j hjne⟩

/-- **Upper Bound of `Theorem 13` (`s = r`, Constant-Rank Row-Echelon):**
For `r ≤ min m n`, `|K| ≥ r + 1`, and any row-echelon affine subspace `S : AffMatSubspace K m n`
of constant rank `r`, `S.dim ≤ r * n - r * (r + 1) / 2`. -/
theorem theorem13_const_rank_upper_bound {K : Type*} [Field K] {m n r : Nat}
    (hrm : r ≤ m) (hrn : r ≤ n) (hK : HasAtLeastCard K (r + 1))
    {S : AffMatSubspace K m n}
    (hech : ∀ A, S.mem A → IsRowEchelon A)
    (hconst : ∀ A, S.mem A → A.rank = r) :
    S.dim ≤ r * n - r * (r + 1) / 2 := by
  classical
  have hmax : HasMaxRank S r :=
    ⟨fun A hA => (hconst A hA).le, S.base, S.base_mem, hconst S.base S.base_mem⟩
  obtain ⟨hP, hprop17⟩ := proposition17_row_echelon_common_pivots hech hmax
  obtain ⟨H, hH_mem, hH_piv⟩ := hprop17 hK
  obtain ⟨Q, hQdet, hQech, hQlt, hQz, hQpiv, hQclr⟩ :=
    exists_colElim_pivot_only hech hmax hH_mem hH_piv
  have hQne : Q.det ≠ 0 := by rw [hQdet]; exact one_ne_zero
  have h1ne : (1 : Matrix (Fin m) (Fin m) K).det ≠ 0 := by rw [Matrix.det_one]; exact one_ne_zero
  let S1 : AffMatSubspace K m n := (S.rebase H).mapLR h1ne hQne
  have hdim1 : S1.dim = S.dim := (S.rebase H).dim_mapLR h1ne hQne
  have hbase1 : S1.base = H * Q := by simp [S1, AffMatSubspace.mapLR, AffMatSubspace.rebase]
  have hS1_mem : ∀ A, S1.mem A → ∃ B, S.mem B ∧ A = B * Q := by
    intro A hA
    obtain ⟨X, hX, hEq⟩ := hA
    refine ⟨H + X, (S.mem_rebase_iff hH_mem (H + X)).mp
      (by simpa [AffMatSubspace.mem, AffMatSubspace.rebase] using hX), ?_⟩
    have hEq' : (1 : Matrix (Fin m) (Fin m) K) * X * Q = A - S1.base := hEq
    have h1 : A = S1.base + (1 : Matrix (Fin m) (Fin m) K) * X * Q := by rw [hEq']; abel
    rw [h1, hbase1, Matrix.one_mul, ← Matrix.add_mul]
  let piv : Fin r → Fin n := fun i =>
    minPivotCol S ⟨i.val, lt_of_lt_of_le i.isLt hrm⟩ ((hP _).mpr i.isLt)
  -- Strictly increasing pivots `i₁ < i₂ → piv i₁ < piv i₂`, hence `i.val ≤ (piv i).val`.
  have hpiv_mono : ∀ i₁ i₂ : Fin r, i₁ < i₂ → piv i₁ < piv i₂ := by
    intro i₁ i₂ hlt
    let r₁ : Fin m := ⟨i₁.val, lt_of_lt_of_le i₁.isLt hrm⟩
    let r₂ : Fin m := ⟨i₂.val, lt_of_lt_of_le i₂.isLt hrm⟩
    have hp₁ : IsRowPivot (H * Q) r₁ (piv i₁) :=
      ⟨hQpiv r₁ ((hP r₁).mpr i₁.isLt), fun k hk => hQlt r₁ ((hP r₁).mpr i₁.isLt) k hk H hH_mem⟩
    by_contra hnot
    have hle : piv i₂ ≤ piv i₁ := le_of_not_gt hnot
    have h0 := (hQech H hH_mem).2 r₁ r₂ hlt (piv i₁) hp₁ (piv i₂) hle
    exact hQpiv r₂ ((hP r₂).mpr i₂.isLt) h0
  have hpiv_ge_nat : ∀ k : Nat, (hk : k < r) → k ≤ (piv ⟨k, hk⟩).val := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        have hlt : (piv ⟨k, by omega⟩).val < (piv ⟨k + 1, hk⟩).val :=
          hpiv_mono ⟨k, by omega⟩ ⟨k + 1, hk⟩ (by show k < k + 1; omega)
        omega
  have hpiv_ge : ∀ i : Fin r, i.val ≤ (piv i).val := fun i => hpiv_ge_nat i.val i.isLt
  -- Ambient space `W` of matrices vanishing on rows `≥ r` and on `(i < r, j < piv i)`.
  let W : Submodule K (Matrix (Fin m) (Fin n) K) :=
    { carrier := { A | (∀ i : Fin m, r ≤ i.val → ∀ j : Fin n, A i j = 0) ∧
        (∀ (i : Fin r) (j : Fin n), j < piv i → A ⟨i.val, lt_of_lt_of_le i.isLt hrm⟩ j = 0) }
      zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
      add_mem' := fun hA hB => ⟨fun i hi j => by simp [hA.1 i hi j, hB.1 i hi j],
        fun i j hj => by simp [hA.2 i j hj, hB.2 i j hj]⟩
      smul_mem' := fun c _ hA => ⟨fun i hi j => by simp [hA.1 i hi j],
        fun i j hj => by simp [hA.2 i j hj]⟩ }
  -- Pivot diagonal space `D = { A | supported on (i, piv i) for i : Fin r }`, `dim D = r`.
  let eD : (Fin r → K) →ₗ[K] Matrix (Fin m) (Fin n) K :=
    { toFun := fun v => Matrix.of fun i j =>
        if hi : i.val < r then if j = piv ⟨i.val, hi⟩ then v ⟨i.val, hi⟩ else 0 else 0
      map_add' := fun u v => by
        ext i j; by_cases hi : i.val < r
        · by_cases hj : j = piv ⟨i.val, hi⟩ <;> simp [hi, hj]
        · simp [hi]
      map_smul' := fun c v => by
        ext i j; by_cases hi : i.val < r
        · by_cases hj : j = piv ⟨i.val, hi⟩ <;> simp [hi, hj]
        · simp [hi] }
  let D : Submodule K (Matrix (Fin m) (Fin n) K) := LinearMap.range eD
  have heD_inj : Function.Injective eD := by
    intro u v h
    ext i
    have h1 := congrFun (congrFun h ⟨i.val, lt_of_lt_of_le i.isLt hrm⟩) (piv i)
    simpa [eD, i.isLt] using h1
  have hD_dim : Module.finrank K D = r := by
    have hnr := LinearMap.finrank_range_add_finrank_ker eD
    rw [LinearMap.ker_eq_bot.mpr heD_inj, finrank_bot, add_zero, Module.finrank_pi,
      Fintype.card_fin] at hnr
    exact hnr
  -- Both `S1.dir ≤ W` and `D ≤ W`!
  have hS1_le_W : S1.dir ≤ W := by
    intro X hX
    obtain ⟨B, hB_mem, hEq⟩ := hS1_mem (S1.base + X) (S1.add_mem hX)
    have hXeq : X = B * Q - H * Q := by rw [← hEq, hbase1]; abel
    rw [hXeq]
    refine ⟨fun i hir j => by simp [hQz i hir B hB_mem j, hQz i hir H hH_mem j],
      fun i j hj => by
        simp [hQlt ⟨i.val, lt_of_lt_of_le i.isLt hrm⟩ ((hP _).mpr i.isLt) j hj B hB_mem,
              hQlt ⟨i.val, lt_of_lt_of_le i.isLt hrm⟩ ((hP _).mpr i.isLt) j hj H hH_mem]⟩
  have hD_le_W : D ≤ W := by
    rintro _ ⟨v, rfl⟩
    refine ⟨fun i hir j => by
        have hnot : ¬ (i.val < r) := by omega
        simp [eD, hnot],
      fun i j hj => by
        have hne : j ≠ piv i := ne_of_lt hj
        simp [eD, i.isLt, hne]⟩
  -- `S1.dir ⊓ D = ⊥`: killing any nonzero pivot entry of `H * Q` drops rank below `r`!
  have hdisj : S1.dir ⊓ D = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro X ⟨hX_dir, ⟨v, rfl⟩⟩
    by_contra hne
    have hv_ne : ∃ i₀ : Fin r, v i₀ ≠ 0 := by
      by_contra hall; push Not at hall
      apply hne; ext i j
      change (if hi : i.val < r then if j = piv ⟨i.val, hi⟩ then v ⟨i.val, hi⟩ else 0 else 0) = 0
      split_ifs
      · exact hall _
      · rfl
      · rfl
    obtain ⟨i₀, hi₀_ne⟩ := hv_ne
    let r₀ : Fin m := ⟨i₀.val, lt_of_lt_of_le i₀.isLt hrm⟩
    let c : K := -((H * Q) r₀ (piv i₀)) * (v i₀)⁻¹
    have hmem : S1.mem (S1.base + c • eD v) := S1.add_mem (S1.dir.smul_mem c hX_dir)
    obtain ⟨B, hB_mem, hBeq⟩ := hS1_mem _ hmem
    -- In `B * Q`, row `r₀` is identically zero AND rows `≥ r` are identically zero -> `rank < r`!
    have hBQ_rank : (B * Q).rank = r := by
      rw [rank_mul_right_of_det_ne_zero B hQne, hconst B hB_mem]
    have hrow0 : IsZeroRow (B * Q) r₀ := by
      intro j
      rw [← hBeq, hbase1, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      by_cases hj : j = piv i₀
      · subst hj
        have heDv : eD v r₀ (piv i₀) = v i₀ := by simp [eD, i₀.isLt, r₀]
        rw [heDv]
        dsimp only [c]
        calc (H * Q) r₀ (piv i₀) + -((H * Q) r₀ (piv i₀)) * (v i₀)⁻¹ * v i₀
            = (H * Q) r₀ (piv i₀) - (H * Q) r₀ (piv i₀) * ((v i₀)⁻¹ * v i₀) := by ring
          _ = (H * Q) r₀ (piv i₀) - (H * Q) r₀ (piv i₀) * 1 := by rw [inv_mul_cancel₀ hi₀_ne]
          _ = 0 := by ring
      · have h0H : (H * Q) r₀ j = 0 := hQclr r₀ ((hP r₀).mpr i₀.isLt) j hj
        have h0e : eD v r₀ j = 0 := by simp [eD, i₀.isLt, r₀, hj]
        rw [h0H, h0e, mul_zero, add_zero]
    -- Since `B * Q` is row echelon and row `r₀` (`r₀ < r`) is zero, ALL rows `≥ r₀` are zero!
    have hzero_ge : ∀ i : Fin m, r₀.val ≤ i.val → IsZeroRow (B * Q) i := by
      intro i hi
      by_cases hlt : r₀.val < i.val
      · exact (hQech B hB_mem).1 r₀ i hlt hrow0
      · have heq : r₀ = i := Fin.ext (by omega)
        exact heq ▸ hrow0
    have hle_r0 : (B * Q).rank ≤ r₀.val := rank_le_of_zero_rows_ge (le_of_lt r₀.isLt) hzero_ge
    have hlt_r : r₀.val < r := i₀.isLt
    omega
  -- Bound `dim W ≤ r * n - r * (r - 1) / 2` via coordinate bijection with `WFree`.
  have hW_dim : Module.finrank K W ≤ r * n - r * (r - 1) / 2 := by
    let WFree : Finset (Fin r × Fin n) := Finset.univ.filter fun p => piv p.1 ≤ p.2
    let eW : W ≃ₗ[K] ({ p : Fin r × Fin n // p ∈ WFree } → K) :=
      { toFun := fun A p => A.1 ⟨p.1.1.val, lt_of_lt_of_le p.1.1.isLt hrm⟩ p.1.2
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun f =>
          ⟨Matrix.of fun i j =>
            if hi : i.val < r then
              let i' : Fin r := ⟨i.val, hi⟩
              if hj : (i', j) ∈ WFree then f ⟨(i', j), hj⟩ else 0
            else 0,
           ⟨fun i hir j => by
              have hnot : ¬ (i.val < r) := by omega
              simp [hnot],
            fun i j hj => by
              have hnot : (i, j) ∉ WFree := by simp [WFree]; exact hj
              simp [i.isLt, hnot]⟩⟩
        left_inv := fun ⟨A, hA⟩ => by
          apply Subtype.ext; ext i j
          by_cases hi : i.val < r
          · let i' : Fin r := ⟨i.val, hi⟩
            by_cases hj : (i', j) ∈ WFree
            · simp [hi, i', hj]
            · dsimp only [i'] at hj
              simp only [Matrix.of_apply, hi, hj, ↓reduceDIte]
              have hlt : j < piv i' := by
                simp only [WFree, Finset.mem_filter, Finset.mem_univ, true_and] at hj
                exact lt_of_not_ge hj
              exact (hA.2 i' j hlt).symm
          · simp only [Matrix.of_apply, hi, ↓reduceDIte]
            exact (hA.1 i (by omega) j).symm
        right_inv := fun f => by
          funext ⟨⟨i, j⟩, h⟩; simp [i.isLt, h] }
    rw [LinearEquiv.finrank_eq eW, Module.finrank_pi, Fintype.card_subtype]
    have hcard_eq : (Finset.univ.filter fun x : Fin r × Fin n => x ∈ WFree).card = WFree.card := by
      congr 1; ext x; simp
    rw [hcard_eq]
    let UpperR : Finset (Fin r × Fin n) := Finset.univ.filter fun p => p.1.val ≤ p.2.val
    have hsub : WFree ⊆ UpperR := by
      intro ⟨i, j⟩ h
      simp only [WFree, UpperR, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
      exact (hpiv_ge i).trans h
    have hUpperR_card : UpperR.card = r * n - r * (r - 1) / 2 := by
      let BelowR : Finset (Fin r × Fin n) := Finset.univ.filter fun p => p.2.val < p.1.val
      have hdisjU : Disjoint UpperR BelowR := Finset.disjoint_left.mpr fun p h1 h2 => by
        simp only [UpperR, BelowR, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
      have hunion : UpperR ∪ BelowR = Finset.univ := by
        ext p; simp only [UpperR, BelowR, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]; omega
      have htot : UpperR.card + BelowR.card = r * n := by
        rw [← Finset.card_union_of_disjoint hdisjU, hunion]; simp
      have hBelow_card : BelowR.card = r * (r - 1) / 2 := by
        have hbi : BelowR = (Finset.univ : Finset (Fin r)).biUnion (fun i =>
            (Finset.univ.filter fun j : Fin n => j.val < i.val).image fun j => (i, j)) := by
          ext ⟨i, j⟩
          simp only [BelowR, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
            Finset.mem_image]
          constructor
          · intro hlt; exact ⟨i, j, hlt, rfl⟩
          · rintro ⟨i', j', hlt, hEq⟩
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq; exact hlt
        rw [hbi, Finset.card_biUnion]
        · have hsum : ∑ i : Fin r, ((Finset.univ.filter fun j : Fin n => j.val < i.val).image
              fun j => (i, j)).card = ∑ i : Fin r, i.val := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)]
            have him : (Finset.univ.filter fun j : Fin n => j.val < i.val).image Fin.val =
                Finset.range i.val := by
              ext k
              simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_range]
              constructor
              · rintro ⟨j, hj, rfl⟩; exact hj
              · intro hk
                have hi_lt : i.val < r := i.isLt
                exact ⟨⟨k, by omega⟩, hk, rfl⟩
            rw [← Finset.card_image_of_injective _ Fin.val_injective, him, Finset.card_range]
          rw [hsum, Fin.sum_univ_eq_sum_range (fun k => k) r, Finset.sum_range_id]
        · intro i₁ _ i₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
          obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hp2
          exact hne (Prod.mk.inj hEq).1.symm
      omega
    exact (Finset.card_le_card hsub).trans hUpperR_card.le
  -- Grassmann: `dim S1 + dim D = dim(S1 ⊔ D) ≤ dim W ≤ r * n - r * (r - 1) / 2`.
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq S1.dir D
  rw [hdisj, finrank_bot, add_zero, hD_dim] at hgrass
  have hsup_le : Module.finrank K (↥(S1.dir ⊔ D)) ≤ Module.finrank K W :=
    Submodule.finrank_mono (sup_le hS1_le_W hD_le_W)
  have htri : r * (r - 1) / 2 + r = r * (r + 1) / 2 := by
    have he1 : 2 * (r * (r - 1) / 2) = r * (r - 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_pred_self r).two_dvd
    have he2 : 2 * (r * (r + 1) / 2) = r * (r + 1) :=
      Nat.mul_div_cancel' (by simpa [mul_comm] using (Nat.even_mul_pred_self (r + 1)).two_dvd)
    have hmul : r * (r - 1) + 2 * r = r * (r + 1) := by
      cases r with
      | zero => simp
      | succ q => simp only [Nat.add_sub_cancel]; ring
    omega
  have hdim_S1 : S1.dim ≤ r * n - r * (r + 1) / 2 := by
    change Module.finrank K S1.dir ≤ _
    omega
  omega

/-- **Exact Sharpness of `Theorem 13` at `s = r` (`theorem13_const_rank_exact`):**
For every field `K` with `|K| ≥ r + 1` and `r ≤ min m n`, the maximal dimension of a row-echelon
affine subspace of constant rank `r` is exactly `r * n - r * (r + 1) / 2`. -/
theorem theorem13_const_rank_exact (K : Type*) [Field K] {m n r : Nat}
    (hrm : r ≤ m) (hrn : r ≤ n) (hK : HasAtLeastCard K (r + 1)) :
    (∀ S : AffMatSubspace K m n,
        (∀ A, S.mem A → IsRowEchelon A) → (∀ A, S.mem A → A.rank = r) →
        S.dim ≤ r * n - r * (r + 1) / 2) ∧
    (∃ S : AffMatSubspace K m n,
        (∀ A, S.mem A → IsRowEchelon A) ∧ (∀ A, S.mem A → A.rank = r) ∧
        S.dim = r * n - r * (r + 1) / 2) := by
  refine ⟨fun S hech hconst => theorem13_const_rank_upper_bound hrm hrn hK hech hconst, ?_⟩
  -- The attaining construction of `Theorem 11` (`s = r`) is ALREADY strictly upper-triangular
  -- with `1`s on the top-left `r × r` diagonal and `0`s below row `r`, hence `IsRowEchelon`!
  classical
  let dirSub : Submodule K (Matrix (Fin m) (Fin n) K) :=
    { carrier := { C | (∀ i : Fin m, r ≤ i.val → ∀ j : Fin n, C i j = 0) ∧
        (∀ i : Fin m, i.val < r → ∀ j : Fin n, j.val ≤ i.val → C i j = 0) }
      zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
      add_mem' := fun hA hB => ⟨fun i hi j => by simp [hA.1 i hi j, hB.1 i hi j],
        fun i hi j hj => by simp [hA.2 i hi j hj, hB.2 i hi j hj]⟩
      smul_mem' := fun c _ hA => ⟨fun i hi j => by simp [hA.1 i hi j],
        fun i hi j hj => by simp [hA.2 i hi j hj]⟩ }
  let S : AffMatSubspace K m n := ⟨stdRankBlock K m n r, dirSub⟩
  have hM_piv : ∀ A, S.mem A →
      (∀ i : Fin m, (hi : i.val < r) → IsRowPivot A i ⟨i.val, lt_of_lt_of_le hi hrn⟩) ∧
      (∀ i : Fin m, r ≤ i.val → IsZeroRow A i) := by
    intro A hA
    have hEq : A = stdRankBlock K m n r + (A - stdRankBlock K m n r) := by abel
    refine ⟨fun i hi => ⟨?_, fun k hk => ?_⟩, fun i hir j => ?_⟩
    · rw [hEq, Matrix.add_apply, hA.2 i hi ⟨i.val, lt_of_lt_of_le hi hrn⟩ le_rfl, add_zero]
      simp [stdRankBlock, hi]
    · rw [hEq, Matrix.add_apply, hA.2 i hi k (le_of_lt hk), add_zero]
      have hne : i.val ≠ k.val := ne_of_gt hk
      simp [stdRankBlock, hne]
    · rw [hEq, Matrix.add_apply, hA.1 i hir j, add_zero]
      have hnot : ¬ (i.val = j.val ∧ i.val < r) := by omega
      simp [stdRankBlock, hnot]
  have hech : ∀ A, S.mem A → IsRowEchelon A := by
    intro A hA
    obtain ⟨hpiv, hzero⟩ := hM_piv A hA
    refine ⟨fun i₁ i₂ hlt hz₁ => ?_, fun i₁ i₂ hlt j₁ hpiv₁ j₂ hle => ?_⟩
    · have hir₁ : r ≤ i₁.val := by
        by_contra hlt'
        exact (hpiv i₁ (lt_of_not_ge hlt')).1 (hz₁ _)
      exact hzero i₂ (by omega)
    · by_cases hi₂ : i₂.val < r
      · have hi₁ : i₁.val < r := lt_trans hlt hi₂
        have hj₁_eq : j₁ = ⟨i₁.val, lt_of_lt_of_le hi₁ hrn⟩ := by
          have h1 := hpiv i₁ hi₁
          by_contra hne
          rcases lt_or_gt_of_ne hne with h | h
          · exact hpiv₁.1 (h1.2 j₁ h)
          · exact h1.1 (hpiv₁.2 _ h)
        subst hj₁_eq
        exact (hpiv i₂ hi₂).2 j₂ (lt_of_le_of_lt hle hlt)
      · exact hzero i₂ (le_of_not_gt hi₂) j₂
  have hconst : ∀ A, S.mem A → A.rank = r := by
    intro A hA
    obtain ⟨hpiv, hzero⟩ := hM_piv A hA
    apply le_antisymm (rank_le_of_zero_rows_ge hrm hzero)
    by_cases hr0 : r = 0
    · omega
    · have hnz : ¬ IsZeroRow A ⟨r - 1, by omega⟩ := fun hz =>
        (hpiv ⟨r - 1, by omega⟩ (show r - 1 < r by omega)).1 (hz _)
      have hge := (hech A hA).rank_ge_of_not_isZeroRow hnz
      change r - 1 + 1 ≤ A.rank at hge
      omega
  -- Exact dimension count `r * n - r * (r + 1) / 2`.
  let Free : Finset (Fin r × Fin n) := Finset.univ.filter fun p => p.1.val < p.2.val
  let e : dirSub ≃ₗ[K] ({ p : Fin r × Fin n // p ∈ Free } → K) :=
    { toFun := fun C p => C.1 ⟨p.1.1.val, lt_of_lt_of_le p.1.1.isLt hrm⟩ p.1.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f =>
        ⟨Matrix.of fun i j =>
          if hi : i.val < r then
            let i' : Fin r := ⟨i.val, hi⟩
            if hj : (i', j) ∈ Free then f ⟨(i', j), hj⟩ else 0
          else 0,
         ⟨fun i hir j => by
            have hnot : ¬ (i.val < r) := by omega
            simp [hnot],
          fun i hi j hj => by
            have hnot : (⟨i.val, hi⟩, j) ∉ Free := by simp [Free]; omega
            simp [hi, hnot]⟩⟩
      left_inv := fun ⟨C, hC⟩ => by
        apply Subtype.ext; ext i j
        by_cases hi : i.val < r
        · let i' : Fin r := ⟨i.val, hi⟩
          by_cases hj : (i', j) ∈ Free
          · simp [hi, i', hj]
          · dsimp only [i'] at hj
            simp only [Matrix.of_apply, hi, hj, ↓reduceDIte]
            simp only [Free, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact (hC.2 i hi j (le_of_not_gt hj)).symm
        · simp only [Matrix.of_apply, hi, ↓reduceDIte]
          exact (hC.1 i (by omega) j).symm
      right_inv := fun f => by funext ⟨⟨i, j⟩, h⟩; simp [i.isLt, h] }
  refine ⟨S, hech, hconst, ?_⟩
  change Module.finrank K dirSub = _
  rw [LinearEquiv.finrank_eq e, Module.finrank_pi, Fintype.card_subtype]
  have hcard_eq : (Finset.univ.filter fun x : Fin r × Fin n => x ∈ Free).card = Free.card := by
    congr 1; ext x; simp
  rw [hcard_eq]
  let LeR : Finset (Fin r × Fin n) := Finset.univ.filter fun p => p.2.val ≤ p.1.val
  have hdisj : Disjoint Free LeR := Finset.disjoint_left.mpr fun p h1 h2 => by
    simp only [Free, LeR, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have hunion : Free ∪ LeR = Finset.univ := by
    ext p; simp only [Free, LeR, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]; omega
  have htot : Free.card + LeR.card = r * n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]; simp
  have hLeR_card : LeR.card = r * (r + 1) / 2 := by
    have hbi : LeR = (Finset.univ : Finset (Fin r)).biUnion (fun i =>
        (Finset.univ.filter fun j : Fin n => j.val ≤ i.val).image fun j => (i, j)) := by
      ext ⟨i, j⟩
      simp only [LeR, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_image]
      constructor
      · intro hle; exact ⟨i, j, hle, rfl⟩
      · rintro ⟨i', j', hle, hEq⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq; exact hle
    rw [hbi, Finset.card_biUnion]
    · have hsum : ∑ i : Fin r, ((Finset.univ.filter fun j : Fin n => j.val ≤ i.val).image
          fun j => (i, j)).card = ∑ i : Fin r, (i.val + 1) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)]
        have him : (Finset.univ.filter fun j : Fin n => j.val ≤ i.val).image Fin.val =
            Finset.range (i.val + 1) := by
          ext k
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_range]
          constructor
          · rintro ⟨j, hj, rfl⟩; omega
          · intro hk
            have hi_lt : i.val < r := i.isLt
            exact ⟨⟨k, by omega⟩, Nat.le_of_lt_succ hk, rfl⟩
        rw [← Finset.card_image_of_injective _ Fin.val_injective, him, Finset.card_range]
      rw [hsum, Fin.sum_univ_eq_sum_range (fun k => k + 1) r, Finset.sum_add_distrib,
        Finset.sum_range_id, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
      have he1 : 2 * (r * (r - 1) / 2) = r * (r - 1) :=
        Nat.mul_div_cancel' (Nat.even_mul_pred_self r).two_dvd
      have he2 : 2 * (r * (r + 1) / 2) = r * (r + 1) :=
        Nat.mul_div_cancel' (by simpa [mul_comm] using (Nat.even_mul_pred_self (r + 1)).two_dvd)
      have hmul : r * (r - 1) + 2 * r = r * (r + 1) := by
        cases r with
        | zero => simp
        | succ q => simp only [Nat.add_sub_cancel]; ring
      omega
    · intro i₁ _ i₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
      obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hp2
      exact hne (Prod.mk.inj hEq).1.symm
  omega

/-- **Upper Bound of `Theorem 13` (`s < r`, Strict-Range Row-Echelon):**
For `s < r ≤ min m n`, `|K| ≥ r + 1`, and any row-echelon affine subspace `S` with `HasMaxRank S r`
(in particular `InAffRankRange S s r`), `S.dim ≤ r * n - r * (r + 1) / 2 + 1`. -/
theorem theorem13_strict_range_upper_bound {K : Type*} [Field K] {m n s r : Nat}
    (hsr : s < r) (hrm : r ≤ m) (hrn : r ≤ n) (hK : HasAtLeastCard K (r + 1))
    {S : AffMatSubspace K m n}
    (hech : ∀ A, S.mem A → IsRowEchelon A)
    (hmax : HasMaxRank S r) :
    S.dim ≤ r * n - r * (r + 1) / 2 + 1 := by
  classical
  have hr_pos : 1 ≤ r := by omega
  obtain ⟨hP, hprop17⟩ := proposition17_row_echelon_common_pivots hech hmax
  obtain ⟨H, hH_mem, hH_piv⟩ := hprop17 hK
  obtain ⟨Q, hQdet, hQech, hQlt, hQz, hQpiv, hQclr⟩ :=
    exists_colElim_pivot_only hech hmax hH_mem hH_piv
  have hQne : Q.det ≠ 0 := by rw [hQdet]; exact one_ne_zero
  have h1ne : (1 : Matrix (Fin m) (Fin m) K).det ≠ 0 := by rw [Matrix.det_one]; exact one_ne_zero
  let S1 : AffMatSubspace K m n := (S.rebase H).mapLR h1ne hQne
  have hdim1 : S1.dim = S.dim := (S.rebase H).dim_mapLR h1ne hQne
  have hbase1 : S1.base = H * Q := by simp [S1, AffMatSubspace.mapLR, AffMatSubspace.rebase]
  have hS1_mem : ∀ A, S1.mem A → ∃ B, S.mem B ∧ A = B * Q := by
    intro A hA
    obtain ⟨X, hX, hEq⟩ := hA
    refine ⟨H + X, (S.mem_rebase_iff hH_mem (H + X)).mp
      (by simpa [AffMatSubspace.mem, AffMatSubspace.rebase] using hX), ?_⟩
    have hEq' : (1 : Matrix (Fin m) (Fin m) K) * X * Q = A - S1.base := hEq
    have h1 : A = S1.base + (1 : Matrix (Fin m) (Fin m) K) * X * Q := by rw [hEq']; abel
    rw [h1, hbase1, Matrix.one_mul, ← Matrix.add_mul]
  let piv : Fin r → Fin n := fun i =>
    minPivotCol S ⟨i.val, lt_of_lt_of_le i.isLt hrm⟩ ((hP _).mpr i.isLt)
  have hpiv_mono : ∀ i₁ i₂ : Fin r, i₁ < i₂ → piv i₁ < piv i₂ := by
    intro i₁ i₂ hlt
    let r₁ : Fin m := ⟨i₁.val, lt_of_lt_of_le i₁.isLt hrm⟩
    let r₂ : Fin m := ⟨i₂.val, lt_of_lt_of_le i₂.isLt hrm⟩
    have hp₁ : IsRowPivot (H * Q) r₁ (piv i₁) :=
      ⟨hQpiv r₁ ((hP r₁).mpr i₁.isLt), fun k hk => hQlt r₁ ((hP r₁).mpr i₁.isLt) k hk H hH_mem⟩
    by_contra hnot
    have hle : piv i₂ ≤ piv i₁ := le_of_not_gt hnot
    have h0 := (hQech H hH_mem).2 r₁ r₂ hlt (piv i₁) hp₁ (piv i₂) hle
    exact hQpiv r₂ ((hP r₂).mpr i₂.isLt) h0
  have hpiv_ge_nat : ∀ k : Nat, (hk : k < r) → k ≤ (piv ⟨k, hk⟩).val := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        have hlt : (piv ⟨k, by omega⟩).val < (piv ⟨k + 1, hk⟩).val :=
          hpiv_mono ⟨k, by omega⟩ ⟨k + 1, hk⟩ (by show k < k + 1; omega)
        omega
  have hpiv_ge : ∀ i : Fin r, i.val ≤ (piv i).val := fun i => hpiv_ge_nat i.val i.isLt
  let W : Submodule K (Matrix (Fin m) (Fin n) K) :=
    { carrier := { A | (∀ i : Fin m, r ≤ i.val → ∀ j : Fin n, A i j = 0) ∧
        (∀ (i : Fin r) (j : Fin n), j < piv i → A ⟨i.val, lt_of_lt_of_le i.isLt hrm⟩ j = 0) }
      zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
      add_mem' := fun hA hB => ⟨fun i hi j => by simp [hA.1 i hi j, hB.1 i hi j],
        fun i j hj => by simp [hA.2 i j hj, hB.2 i j hj]⟩
      smul_mem' := fun c _ hA => ⟨fun i hi j => by simp [hA.1 i hi j],
        fun i j hj => by simp [hA.2 i j hj]⟩ }
  -- `U = span { E_{i, piv i} | i < r - 1 }`, of exact dimension `r - 1`!
  let eU : (Fin (r - 1) → K) →ₗ[K] Matrix (Fin m) (Fin n) K :=
    { toFun := fun v => Matrix.of fun i j =>
        if hi : i.val < r - 1 then
          if j = piv ⟨i.val, by omega⟩ then v ⟨i.val, hi⟩ else 0
        else 0
      map_add' := fun u v => by
        ext i j; by_cases hi : i.val < r - 1
        · by_cases hj : j = piv ⟨i.val, by omega⟩ <;> simp [hi, hj]
        · simp [hi]
      map_smul' := fun c v => by
        ext i j; by_cases hi : i.val < r - 1
        · by_cases hj : j = piv ⟨i.val, by omega⟩ <;> simp [hi, hj]
        · simp [hi] }
  let U : Submodule K (Matrix (Fin m) (Fin n) K) := LinearMap.range eU
  have heU_inj : Function.Injective eU := by
    intro u v h
    ext i
    have h1 := congrFun (congrFun h ⟨i.val, by omega⟩) (piv ⟨i.val, by omega⟩)
    simpa [eU, i.isLt] using h1
  have hU_dim : Module.finrank K U = r - 1 := by
    have hnr := LinearMap.finrank_range_add_finrank_ker eU
    rw [LinearMap.ker_eq_bot.mpr heU_inj, finrank_bot, add_zero, Module.finrank_pi,
      Fintype.card_fin] at hnr
    exact hnr
  have hS1_le_W : S1.dir ≤ W := by
    intro X hX
    obtain ⟨B, hB_mem, hEq⟩ := hS1_mem (S1.base + X) (S1.add_mem hX)
    have hXeq : X = B * Q - H * Q := by rw [← hEq, hbase1]; abel
    rw [hXeq]
    refine ⟨fun i hir j => by simp [hQz i hir B hB_mem j, hQz i hir H hH_mem j],
      fun i j hj => by
        simp [hQlt ⟨i.val, lt_of_lt_of_le i.isLt hrm⟩ ((hP _).mpr i.isLt) j hj B hB_mem,
              hQlt ⟨i.val, lt_of_lt_of_le i.isLt hrm⟩ ((hP _).mpr i.isLt) j hj H hH_mem]⟩
  have hU_le_W : U ≤ W := by
    rintro _ ⟨v, rfl⟩
    refine ⟨fun i hir j => by
        have hnot : ¬ (i.val < r - 1) := by omega
        simp [eU, hnot],
      fun i j hj => by
        by_cases hi : i.val < r - 1
        · have hne : j ≠ piv i := ne_of_lt hj
          have hfeq : (⟨i.val, by omega⟩ : Fin r) = i := Fin.ext rfl
          simp [eU, hi, hfeq, hne]
        · simp [eU, hi]⟩
  -- `S1.dir ⊓ U = ⊥`: killing pivot `i₀ < r - 1` makes row `i₀` zero while row `r - 1` stays
  -- nonzero (contradicting `IsRowEchelon` Clause 1!).
  have hdisj : S1.dir ⊓ U = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro X ⟨hX_dir, ⟨v, rfl⟩⟩
    by_contra hne
    have hv_ne : ∃ i₀ : Fin (r - 1), v i₀ ≠ 0 := by
      by_contra hall; push Not at hall
      apply hne; ext i j
      change (if hi : i.val < r - 1 then
        if j = piv ⟨i.val, by omega⟩ then v ⟨i.val, hi⟩ else 0 else 0) = 0
      split_ifs
      · exact hall _
      · rfl
      · rfl
    obtain ⟨i₀, hi₀_ne⟩ := hv_ne
    let r₀ : Fin m := ⟨i₀.val, by omega⟩
    let rl : Fin m := ⟨r - 1, by omega⟩
    let p₀ := piv ⟨i₀.val, by omega⟩
    let pl := piv ⟨r - 1, by omega⟩
    let c : K := -((H * Q) r₀ p₀) * (v i₀)⁻¹
    have hmem : S1.mem (S1.base + c • eU v) := S1.add_mem (S1.dir.smul_mem c hX_dir)
    obtain ⟨B, hB_mem, hBeq⟩ := hS1_mem _ hmem
    have hrow0 : IsZeroRow (B * Q) r₀ := by
      intro j
      rw [← hBeq, hbase1, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      by_cases hj : j = p₀
      · subst hj
        have heUv : eU v r₀ p₀ = v i₀ := by simp [eU, i₀.isLt, r₀, p₀]
        rw [heUv]
        dsimp only [c]
        calc (H * Q) r₀ p₀ + -((H * Q) r₀ p₀) * (v i₀)⁻¹ * v i₀
            = (H * Q) r₀ p₀ - (H * Q) r₀ p₀ * ((v i₀)⁻¹ * v i₀) := by ring
          _ = (H * Q) r₀ p₀ - (H * Q) r₀ p₀ * 1 := by rw [inv_mul_cancel₀ hi₀_ne]
          _ = 0 := by ring
      · have h0H : (H * Q) r₀ j = 0 := hQclr r₀ ((hP r₀).mpr (by dsimp [r₀]; omega)) j hj
        have h0e : eU v r₀ j = 0 := by simp [eU, i₀.isLt, r₀, p₀, hj]
        rw [h0H, h0e, mul_zero, add_zero]
    have hlast_nz : (B * Q) rl pl ≠ 0 := by
      rw [← hBeq, hbase1, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      have hnot : ¬ (rl.val < r - 1) := by dsimp [rl]; omega
      have h0e : eU v rl pl = 0 := by simp [eU, hnot]
      rw [h0e, mul_zero, add_zero]
      exact hQpiv rl ((hP rl).mpr (by dsimp [rl]; omega))
    have hlt_r : r₀ < rl := by change r₀.val < rl.val; dsimp [r₀, rl]; omega
    exact hlast_nz ((hQech B hB_mem).1 r₀ rl hlt_r hrow0 pl)
  -- Same bound `dim W ≤ r * n - r * (r - 1) / 2`!
  have hW_dim : Module.finrank K W ≤ r * n - r * (r - 1) / 2 := by
    let WFree : Finset (Fin r × Fin n) := Finset.univ.filter fun p => piv p.1 ≤ p.2
    let eW : W ≃ₗ[K] ({ p : Fin r × Fin n // p ∈ WFree } → K) :=
      { toFun := fun A p => A.1 ⟨p.1.1.val, lt_of_lt_of_le p.1.1.isLt hrm⟩ p.1.2
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun f =>
          ⟨Matrix.of fun i j =>
            if hi : i.val < r then
              let i' : Fin r := ⟨i.val, hi⟩
              if hj : (i', j) ∈ WFree then f ⟨(i', j), hj⟩ else 0
            else 0,
           ⟨fun i hir j => by
              have hnot : ¬ (i.val < r) := by omega
              simp [hnot],
            fun i j hj => by
              have hnot : (i, j) ∉ WFree := by simp [WFree]; exact hj
              simp [i.isLt, hnot]⟩⟩
        left_inv := fun ⟨A, hA⟩ => by
          apply Subtype.ext; ext i j
          by_cases hi : i.val < r
          · let i' : Fin r := ⟨i.val, hi⟩
            by_cases hj : (i', j) ∈ WFree
            · simp [hi, i', hj]
            · dsimp only [i'] at hj
              simp only [Matrix.of_apply, hi, hj, ↓reduceDIte]
              have hlt : j < piv i' := by
                simp only [WFree, Finset.mem_filter, Finset.mem_univ, true_and] at hj
                exact lt_of_not_ge hj
              exact (hA.2 i' j hlt).symm
          · simp only [Matrix.of_apply, hi, ↓reduceDIte]
            exact (hA.1 i (by omega) j).symm
        right_inv := fun f => by funext ⟨⟨i, j⟩, h⟩; simp [i.isLt, h] }
    rw [LinearEquiv.finrank_eq eW, Module.finrank_pi, Fintype.card_subtype]
    have hcard_eq : (Finset.univ.filter fun x : Fin r × Fin n => x ∈ WFree).card = WFree.card := by
      congr 1; ext x; simp
    rw [hcard_eq]
    let UpperR : Finset (Fin r × Fin n) := Finset.univ.filter fun p => p.1.val ≤ p.2.val
    have hsub : WFree ⊆ UpperR := by
      intro ⟨i, j⟩ h
      simp only [WFree, UpperR, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
      exact (hpiv_ge i).trans h
    have hUpperR_card : UpperR.card = r * n - r * (r - 1) / 2 := by
      let BelowR : Finset (Fin r × Fin n) := Finset.univ.filter fun p => p.2.val < p.1.val
      have hdisjU : Disjoint UpperR BelowR := Finset.disjoint_left.mpr fun p h1 h2 => by
        simp only [UpperR, BelowR, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
      have hunion : UpperR ∪ BelowR = Finset.univ := by
        ext p; simp only [UpperR, BelowR, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]; omega
      have htot : UpperR.card + BelowR.card = r * n := by
        rw [← Finset.card_union_of_disjoint hdisjU, hunion]; simp
      have hBelow_card : BelowR.card = r * (r - 1) / 2 := by
        have hbi : BelowR = (Finset.univ : Finset (Fin r)).biUnion (fun i =>
            (Finset.univ.filter fun j : Fin n => j.val < i.val).image fun j => (i, j)) := by
          ext ⟨i, j⟩
          simp only [BelowR, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
            Finset.mem_image]
          constructor
          · intro hlt; exact ⟨i, j, hlt, rfl⟩
          · rintro ⟨i', j', hlt, hEq⟩
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq; exact hlt
        rw [hbi, Finset.card_biUnion]
        · have hsum : ∑ i : Fin r, ((Finset.univ.filter fun j : Fin n => j.val < i.val).image
              fun j => (i, j)).card = ∑ i : Fin r, i.val := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)]
            have him : (Finset.univ.filter fun j : Fin n => j.val < i.val).image Fin.val =
                Finset.range i.val := by
              ext k
              simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_range]
              constructor
              · rintro ⟨j, hj, rfl⟩; exact hj
              · intro hk
                have hi_lt : i.val < r := i.isLt
                exact ⟨⟨k, by omega⟩, hk, rfl⟩
            rw [← Finset.card_image_of_injective _ Fin.val_injective, him, Finset.card_range]
          rw [hsum, Fin.sum_univ_eq_sum_range (fun k => k) r, Finset.sum_range_id]
        · intro i₁ _ i₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
          obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hp2
          exact hne (Prod.mk.inj hEq).1.symm
      omega
    exact (Finset.card_le_card hsub).trans hUpperR_card.le
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq S1.dir U
  rw [hdisj, finrank_bot, add_zero, hU_dim] at hgrass
  have hsup_le : Module.finrank K (↥(S1.dir ⊔ U)) ≤ Module.finrank K W :=
    Submodule.finrank_mono (sup_le hS1_le_W hU_le_W)
  have htri : r * (r - 1) / 2 + r = r * (r + 1) / 2 := by
    have he1 : 2 * (r * (r - 1) / 2) = r * (r - 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_pred_self r).two_dvd
    have he2 : 2 * (r * (r + 1) / 2) = r * (r + 1) :=
      Nat.mul_div_cancel' (by simpa [mul_comm] using (Nat.even_mul_pred_self (r + 1)).two_dvd)
    have hmul : r * (r - 1) + 2 * r = r * (r + 1) := by
      cases r with
      | zero => simp
      | succ q => simp only [Nat.add_sub_cancel]; ring
    omega
  have htri_le : r * (r + 1) / 2 ≤ r * n := by
    have h1 : r * (r + 1) / 2 ≤ r * r := by
      cases r with
      | zero => simp
      | succ q =>
          have h2 : (q + 1) * (q + 1 + 1) ≤ 2 * ((q + 1) * (q + 1)) := by nlinarith
          omega
    exact h1.trans (Nat.mul_le_mul_left r hrn)
  have hdim_S1 : S1.dim ≤ r * n - r * (r + 1) / 2 + 1 := by
    change Module.finrank K S1.dir ≤ _
    omega
  omega

/-- **Repaired Lower Bound of `Theorem 13` (`s < r`, Arbitrary Field `K`):**
For EVERY field `K` and `s < r ≤ min m n`, the repaired diagonal-copy construction
`M i j = if i ≤ j then v (j - i) else 0` for `s ≤ i < r` (`v : Fin (n - s) → K`) yields an affine
subspace `S : AffMatSubspace K m n` of row-echelon matrices with `InAffRankRange S s r` and exact
dimension `s * n - s * (s + 1) / 2 + (n - s)` (repairing the boundary collision in Rubei's printed
diagonal equations). -/
theorem theorem13_strict_range_repaired_lower_bound (K : Type*) [Field K] {m n s r : Nat}
    (hsr : s < r) (hrm : r ≤ m) (hrn : r ≤ n) :
    ∃ S : AffMatSubspace K m n,
      (∀ A, S.mem A → IsRowEchelon A) ∧
      InAffRankRange S s r ∧
      S.dim = s * n - s * (s + 1) / 2 + (n - s) := by
  classical
  have hsm : s ≤ m := le_of_lt (lt_of_lt_of_le hsr hrm)
  have hsn : s ≤ n := le_of_lt (lt_of_lt_of_le hsr hrn)
  let TopFree : Finset (Fin s × Fin n) := Finset.univ.filter fun p => p.1.val < p.2.val
  let TopIdx := { p : Fin s × Fin n // p ∈ TopFree }
  let param : (TopIdx → K) × (Fin (n - s) → K) →ₗ[K] Matrix (Fin m) (Fin n) K :=
    { toFun := fun pv => Matrix.of fun i j =>
        if his : i.val < s then
          if hj : (⟨i.val, his⟩, j) ∈ TopFree then pv.1 ⟨(⟨i.val, his⟩, j), hj⟩ else 0
        else if hir : i.val < r then
          if hij : i.val ≤ j.val then pv.2 ⟨j.val - i.val, by omega⟩ else 0
        else 0
      map_add' := fun a b => by
        ext i j; by_cases his : i.val < s
        · by_cases hj : (⟨i.val, his⟩, j) ∈ TopFree <;> simp [his, hj]
        · by_cases hir : i.val < r
          · by_cases hij : i.val ≤ j.val <;> simp [his, hir, hij]
          · simp [his, hir]
      map_smul' := fun c a => by
        ext i j; by_cases his : i.val < s
        · by_cases hj : (⟨i.val, his⟩, j) ∈ TopFree <;> simp [his, hj]
        · by_cases hir : i.val < r
          · by_cases hij : i.val ≤ j.val <;> simp [his, hir, hij]
          · simp [his, hir] }
  have hparam_inj : Function.Injective param := by
    intro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h
    refine Prod.ext ?_ ?_
    · funext ⟨⟨i, j⟩, hij⟩
      have h1 := congrFun (congrFun h ⟨i.val, lt_of_lt_of_le i.isLt hsm⟩) j
      simpa [param, i.isLt, hij] using h1
    · funext d
      have h1 := congrFun (congrFun h ⟨s, by omega⟩) ⟨s + d.val, by omega⟩
      have hnot : ¬ (s < s) := lt_irrefl s
      have hle : s ≤ s + d.val := Nat.le_add_right s d.val
      have hsub : (⟨s + d.val - s, by omega⟩ : Fin (n - s)) = d :=
        Fin.ext (Nat.add_sub_cancel_left s d.val)
      simpa [param, hnot, hsr, hle, hsub] using h1
  let S : AffMatSubspace K m n := ⟨stdRankBlock K m n s, LinearMap.range param⟩
  -- Helper describing every entry of `A = stdRankBlock K m n s + param (u, v)`.
  have hA_top : ∀ (u : TopIdx → K) (v : Fin (n - s) → K) (i : Fin m) (hi : i.val < s),
      IsRowPivot (stdRankBlock K m n s + param (u, v)) i
        ⟨i.val, lt_of_lt_of_le hi hsn⟩ := by
    intro u v i hi
    refine ⟨?_, fun k hk => ?_⟩
    · have hnot : (⟨i.val, hi⟩, (⟨i.val, lt_of_lt_of_le hi hsn⟩ : Fin n)) ∉ TopFree := by
        simp [TopFree]
      simp [stdRankBlock, param, hi, hnot]
    · have hnot : (⟨i.val, hi⟩, k) ∉ TopFree := by
        simp only [TopFree, Finset.mem_filter, Finset.mem_univ, true_and]
        exact not_lt.mpr (le_of_lt hk)
      have hne : i.val ≠ k.val := ne_of_gt hk
      simp [stdRankBlock, param, hi, hnot, hne]
  have hA_bot : ∀ (u : TopIdx → K) (v : Fin (n - s) → K) (i : Fin m),
      r ≤ i.val → IsZeroRow (stdRankBlock K m n s + param (u, v)) i := by
    intro u v i hir j
    have hns : ¬ (i.val < s) := by omega
    have hnr : ¬ (i.val < r) := by omega
    simp [stdRankBlock, param, hns, hnr]
  have hA_mid : ∀ (u : TopIdx → K) (v : Fin (n - s) → K) (i : Fin m) (j : Fin n)
      (his : s ≤ i.val) (_hir : i.val < r),
      (stdRankBlock K m n s + param (u, v)) i j =
        if _hij : i.val ≤ j.val then v ⟨j.val - i.val, by omega⟩ else 0 := by
    intro u v i j his hir
    have hns : ¬ (i.val < s) := by omega
    simp only [Matrix.add_apply, stdRankBlock, Matrix.of_apply, param, LinearMap.coe_mk,
      AddHom.coe_mk, hns, hir, ↓reduceDIte, and_false, ↓reduceIte, zero_add]
  -- Every matrix in `S` is in row-echelon form!
  have hech : ∀ A, S.mem A → IsRowEchelon A := by
    intro A hA
    obtain ⟨⟨u, v⟩, hv⟩ := hA
    have hEq : A = stdRankBlock K m n s + param (u, v) := by rw [hv]; abel
    rw [hEq]
    by_cases hv0 : v = 0
    · -- When `v = 0`, rows `≥ s` are all zero!
      have hzs : ∀ i : Fin m, s ≤ i.val → IsZeroRow (stdRankBlock K m n s + param (u, v)) i := by
        intro i his j
        by_cases hir : i.val < r
        · rw [hA_mid u v i j his hir, hv0]; simp
        · exact hA_bot u v i (le_of_not_gt hir) j
      refine ⟨fun i₁ i₂ hlt hz₁ => ?_, fun i₁ i₂ hlt j₁ hpiv₁ j₂ hle => ?_⟩
      · have his : s ≤ i₁.val := by
          by_contra hlt'
          exact (hA_top u v i₁ (lt_of_not_ge hlt')).1 (hz₁ _)
        exact hzs i₂ (by omega)
      · by_cases hi₂ : i₂.val < s
        · have hi₁ : i₁.val < s := lt_trans hlt hi₂
          have hj₁ : j₁ = ⟨i₁.val, lt_of_lt_of_le hi₁ hsn⟩ := by
            have h1 := hA_top u v i₁ hi₁
            by_contra hne
            rcases lt_or_gt_of_ne hne with h | h
            · exact hpiv₁.1 (h1.2 j₁ h)
            · exact h1.1 (hpiv₁.2 _ h)
          subst hj₁
          exact (hA_top u v i₂ hi₂).2 j₂ (lt_of_le_of_lt hle hlt)
        · exact hzs i₂ (le_of_not_gt hi₂) j₂
    · -- When `v ≠ 0`, let `d₀` be the minimal index with `v d₀ ≠ 0`!
      have hne_d : (Finset.univ.filter fun d : Fin (n - s) => v d ≠ 0).Nonempty := by
        by_contra hemp
        apply hv0; ext d
        by_contra hd; exact hemp ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩⟩
      let d₀ := (Finset.univ.filter fun d : Fin (n - s) => v d ≠ 0).min' hne_d
      have hd₀_nz : v d₀ ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem _ hne_d)).2
      have hd₀_min : ∀ d : Fin (n - s), d < d₀ → v d = 0 := fun d hd => by
        by_contra hnz
        exact not_le_of_gt hd (Finset.min'_le (Finset.univ.filter fun x : Fin (n - s) => v x ≠ 0)
          d (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩))
      -- Characterize zero rows & pivots in the middle band `s ≤ i < r`!
      have hmid_piv : ∀ i : Fin m, s ≤ i.val → i.val < r →
          (hbound : i.val + d₀.val < n) →
          IsRowPivot (stdRankBlock K m n s + param (u, v)) i ⟨i.val + d₀.val, hbound⟩ := by
        intro i his hir hbound
        refine ⟨?_, fun k hk => ?_⟩
        · rw [hA_mid u v i ⟨i.val + d₀.val, hbound⟩ his hir]
          have hle : i.val ≤ i.val + d₀.val := Nat.le_add_right i.val d₀.val
          have hsub : (⟨i.val + d₀.val - i.val, by omega⟩ : Fin (n - s)) = d₀ :=
            Fin.ext (Nat.add_sub_cancel_left i.val d₀.val)
          simp only [hle, ↓reduceDIte, hsub]
          exact hd₀_nz
        · rw [hA_mid u v i k his hir]
          by_cases hik : i.val ≤ k.val
          · simp only [hik, ↓reduceDIte]
            apply hd₀_min
            change k.val - i.val < d₀.val
            change k.val < i.val + d₀.val at hk
            omega
          · simp only [hik, ↓reduceDIte]
      have hmid_zero : ∀ i : Fin m, s ≤ i.val → i.val < r → n ≤ i.val + d₀.val →
          IsZeroRow (stdRankBlock K m n s + param (u, v)) i := by
        intro i his hir hge j
        rw [hA_mid u v i j his hir]
        by_cases hij : i.val ≤ j.val
        · simp only [hij, ↓reduceDIte]
          apply hd₀_min
          change j.val - i.val < d₀.val
          omega
        · simp only [hij, ↓reduceDIte]
      refine ⟨fun i₁ i₂ hlt hz₁ => ?_, fun i₁ i₂ hlt j₁ hpiv₁ j₂ hle => ?_⟩
      · by_cases hi₂r : r ≤ i₂.val
        · exact hA_bot u v i₂ hi₂r
        · have hi₂_lt : i₂.val < r := lt_of_not_ge hi₂r
          have hi₁_ge_s : s ≤ i₁.val := by
            by_contra hlt'
            exact (hA_top u v i₁ (lt_of_not_ge hlt')).1 (hz₁ _)
          have hi₁_ge_n : n ≤ i₁.val + d₀.val := by
            by_contra hlt'
            exact (hmid_piv i₁ hi₁_ge_s (lt_trans hlt hi₂_lt) (lt_of_not_ge hlt')).1 (hz₁ _)
          exact hmid_zero i₂ (by omega) hi₂_lt (by omega)
      · by_cases hi₂r : r ≤ i₂.val
        · exact hA_bot u v i₂ hi₂r j₂
        · have hi₂_lt : i₂.val < r := lt_of_not_ge hi₂r
          by_cases hi₂s : i₂.val < s
          · have hi₁s : i₁.val < s := lt_trans hlt hi₂s
            have hj₁ : j₁ = ⟨i₁.val, lt_of_lt_of_le hi₁s hsn⟩ := by
              have h1 := hA_top u v i₁ hi₁s
              by_contra hne
              rcases lt_or_gt_of_ne hne with h | h
              · exact hpiv₁.1 (h1.2 j₁ h)
              · exact h1.1 (hpiv₁.2 _ h)
            subst hj₁
            exact (hA_top u v i₂ hi₂s).2 j₂ (lt_of_le_of_lt hle hlt)
          · have hi₂_ge_s : s ≤ i₂.val := le_of_not_gt hi₂s
            by_cases hbound₂ : i₂.val + d₀.val < n
            · -- Determine `j₁.val` in both cases `i₁ < s` and `s ≤ i₁ < r`, then `j₂ ≤ j₁ < i₂ + d₀`!
              have hj₁_lt : j₁.val < i₂.val + d₀.val := by
                by_cases hi₁s : i₁.val < s
                · have hj₁ : j₁ = ⟨i₁.val, lt_of_lt_of_le hi₁s hsn⟩ := by
                    have h1 := hA_top u v i₁ hi₁s
                    by_contra hne
                    rcases lt_or_gt_of_ne hne with h | h
                    · exact hpiv₁.1 (h1.2 j₁ h)
                    · exact h1.1 (hpiv₁.2 _ h)
                  subst hj₁; change i₁.val < i₂.val + d₀.val; omega
                · have hi₁_ge_s : s ≤ i₁.val := le_of_not_gt hi₁s
                  have hbound₁ : i₁.val + d₀.val < n := by omega
                  have hj₁ : j₁ = ⟨i₁.val + d₀.val, hbound₁⟩ := by
                    have h1 := hmid_piv i₁ hi₁_ge_s (lt_trans hlt hi₂_lt) hbound₁
                    by_contra hne
                    rcases lt_or_gt_of_ne hne with h | h
                    · exact hpiv₁.1 (h1.2 j₁ h)
                    · exact h1.1 (hpiv₁.2 _ h)
                  subst hj₁; change i₁.val + d₀.val < i₂.val + d₀.val; omega
              exact (hmid_piv i₂ hi₂_ge_s hi₂_lt hbound₂).2 j₂ (lt_of_le_of_lt hle hj₁_lt)
            · exact hmid_zero i₂ hi₂_ge_s hi₂_lt (le_of_not_gt hbound₂) j₂
  -- `InAffRankRange S s r`: rank always in `[s, r]`, `s` attained at `base`, `r` at `v = e_0`!
  have hge : RankGe S s := by
    intro A hA
    have hA_mem : S.mem A := hA
    obtain ⟨⟨u, v⟩, hv⟩ := hA
    have hEq : A = stdRankBlock K m n s + param (u, v) := by rw [hv]; abel
    by_cases hs0 : s = 0
    · omega
    · have hnz : ¬ IsZeroRow A ⟨s - 1, by omega⟩ := fun hz => by
        rw [hEq] at hz
        exact (hA_top u v ⟨s - 1, by omega⟩ (show s - 1 < s by omega)).1 (hz _)
      have hge_s := (hech A hA_mem).rank_ge_of_not_isZeroRow hnz
      change s - 1 + 1 ≤ A.rank at hge_s
      omega
  have hle : RankLe S r := by
    intro A hA
    obtain ⟨⟨u, v⟩, hv⟩ := hA
    have hEq : A = stdRankBlock K m n s + param (u, v) := by rw [hv]; abel
    rw [hEq]
    exact rank_le_of_zero_rows_ge hrm (hA_bot u v)
  let v₀ : Fin (n - s) → K := Pi.single ⟨0, by omega⟩ 1
  let A_max : Matrix (Fin m) (Fin n) K := stdRankBlock K m n s + param (0, v₀)
  have hA_max_mem : S.mem A_max := ⟨(0, v₀), by simp [S, A_max]⟩
  have hA_max_rank : A_max.rank = r := by
    apply le_antisymm (hle A_max hA_max_mem)
    have hnz : ¬ IsZeroRow A_max ⟨r - 1, by omega⟩ := by
      intro hz
      have h0 := hz ⟨r - 1, by omega⟩
      dsimp only [A_max] at h0
      rw [hA_mid 0 v₀ ⟨r - 1, by omega⟩ ⟨r - 1, by omega⟩
        (show s ≤ r - 1 by omega) (show r - 1 < r by omega)] at h0
      have hle' : r - 1 ≤ r - 1 := le_rfl
      have hsub : (⟨r - 1 - (r - 1), by omega⟩ : Fin (n - s)) = ⟨0, by omega⟩ :=
        Fin.ext (Nat.sub_self _)
      simp only [hle', ↓reduceDIte, hsub, v₀, Pi.single_eq_same] at h0
      exact one_ne_zero h0
    have hge_r := (hech A_max hA_max_mem).rank_ge_of_not_isZeroRow hnz
    have hsub1 : r - 1 + 1 = r := by omega
    simpa [hsub1] using hge_r
  -- Exact dimension: `TopFree.card + (n - s) = s * n - s * (s + 1) / 2 + (n - s)`.
  have hdim : S.dim = s * n - s * (s + 1) / 2 + (n - s) := by
    have hnr := LinearMap.finrank_range_add_finrank_ker param
    rw [LinearMap.ker_eq_bot.mpr hparam_inj, finrank_bot, add_zero, Module.finrank_prod,
      Module.finrank_pi, Module.finrank_pi, Fintype.card_subtype, Fintype.card_fin] at hnr
    change Module.finrank K (LinearMap.range param) = _
    rw [hnr]
    congr 1
    have hcard_eq : (Finset.univ.filter fun x : Fin s × Fin n => x ∈ TopFree).card = TopFree.card := by
      congr 1; ext x; simp
    rw [hcard_eq]
    let LeS : Finset (Fin s × Fin n) := Finset.univ.filter fun p => p.2.val ≤ p.1.val
    have hdisj : Disjoint TopFree LeS := Finset.disjoint_left.mpr fun p h1 h2 => by
      simp only [TopFree, LeS, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    have hunion : TopFree ∪ LeS = Finset.univ := by
      ext p; simp only [TopFree, LeS, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]; omega
    have htot : TopFree.card + LeS.card = s * n := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]; simp
    have hLeS_card : LeS.card = s * (s + 1) / 2 := by
      have hbi : LeS = (Finset.univ : Finset (Fin s)).biUnion (fun i =>
          (Finset.univ.filter fun j : Fin n => j.val ≤ i.val).image fun j => (i, j)) := by
        ext ⟨i, j⟩
        simp only [LeS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_image]
        constructor
        · intro hle; exact ⟨i, j, hle, rfl⟩
        · rintro ⟨i', j', hle, hEq⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq; exact hle
      rw [hbi, Finset.card_biUnion]
      · have hsum : ∑ i : Fin s, ((Finset.univ.filter fun j : Fin n => j.val ≤ i.val).image
            fun j => (i, j)).card = ∑ i : Fin s, (i.val + 1) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)]
          have him : (Finset.univ.filter fun j : Fin n => j.val ≤ i.val).image Fin.val =
              Finset.range (i.val + 1) := by
            ext k
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_range]
            constructor
            · rintro ⟨j, hj, rfl⟩; omega
            · intro hk
              have hi_lt : i.val < s := i.isLt
              exact ⟨⟨k, by omega⟩, Nat.le_of_lt_succ hk, rfl⟩
          rw [← Finset.card_image_of_injective _ Fin.val_injective, him, Finset.card_range]
        rw [hsum, Fin.sum_univ_eq_sum_range (fun k => k + 1) s, Finset.sum_add_distrib,
          Finset.sum_range_id, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
        have he1 : 2 * (s * (s - 1) / 2) = s * (s - 1) :=
          Nat.mul_div_cancel' (Nat.even_mul_pred_self s).two_dvd
        have he2 : 2 * (s * (s + 1) / 2) = s * (s + 1) :=
          Nat.mul_div_cancel' (by simpa [mul_comm] using (Nat.even_mul_pred_self (s + 1)).two_dvd)
        have hmul : s * (s - 1) + 2 * s = s * (s + 1) := by
          cases s with
          | zero => simp
          | succ q => simp only [Nat.add_sub_cancel]; ring
        omega
      · intro i₁ _ i₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
        obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hp2
        exact hne (Prod.mk.inj hEq).1.symm
    omega
  exact ⟨S, hech, ⟨⟨hge, stdRankBlock K m n s, S.base_mem, rank_stdRankBlock hsm hsn⟩,
    ⟨hle, A_max, hA_max_mem, hA_max_rank⟩⟩, hdim⟩

/-- **Formal Witness of the Published `Theorem 13` Diagonal-Indexing Collision:**
In Rubei's printed equation `A_{s+1, j} = ... = A_{s+1+r-s, j+r-s}` for `j = s+1, ..., n-1`:
1. The final row index `(s + 1) + (r - s) = r + 1` collides with the zero-row constraint
   `A_{r+1, *} = 0`, collapsing the diagonal to zero whenever `r + 1 ≤ m` and `j + r - s ≤ n`;
2. At `j = n - 1` and `s + 2 ≤ r`, the column index `j + (r - s) = n - 1 + (r - s) ≥ n + 1 > n`
   exceeds the matrix width `n` (and `j = n` is omitted). -/
theorem theorem13_printed_L716_collision_witness {s r n : Nat} (hsr : s < r) :
    (s + 1) + (r - s) = r + 1 ∧
    (s + 2 ≤ r → n < (n - 1) + (r - s) ∨ n = 0) := by
  constructor
  · omega
  · intro h2; omega

end PNP.Rubei24AntisymAndEchelonRankBounds
