/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Johnson Scheme `J(n, k)` & Intersection Matrices

This module develops the combinatorial-spectral half of Alexander A. Razborov, *"Quantum
communication complexity of symmetric predicates"*, *Izvestiya: Mathematics* 67(1):145–159
(2003), `doi:10.1070/im2003v067n01abeh000422`: the Johnson association scheme `J(n, k)` on
`k`-subsets of `[n]` and its intersection matrices `(A_t)_{S, T} = [|S ∩ T| = t]`.

## Contents

1. **Basic structure (Section 1).** `|J(n, k)| = C(n, k)` (`card_kSet`), symmetry
   (`interMat_transpose`), `A_k = I` (`interMat_self`), `A_t = 0` for `t > k`, and the
   partition of unity `∑_{t ≤ k} A_t = J` (`sum_interMat`).
2. **Counting (Section 2).** The Vandermonde-type count `card_filter_inter`, exact row/column
   sums `r_t = C(k, t) C(n - k, k - t)` (`interMat_rowSum`), the `V₀` eigenvector
   `interMat_mulVec_one`, and the Frobenius identity `‖A_t‖_F² = C(n, k) r_t`.
3. **Spectral norms (Section 3).** The Schur test `interMat_bilinear` (`‖A_t‖_op ≤ r_t`, with
   equality attained on `𝟙`), and the bound `combo_bilinear` for signed witnesses
   `W = ∑_t c_t A_t`.
4. **Bose–Mesner commutativity (Section 4).** `interMat_comm`: `A_s A_t = A_t A_s`, via an
   explicit permutation exchanging any two equal-size sets (`exists_perm_swap`).
5. **First eigenspace (Section 5).** Exact action of `A_t` on indicator vectors
   (`mulVec_memVec`), the double-counting identity `pq_identity`, the `V₁` eigenvectors
   `interMat_mulVec_V1` with eigenvalue `λ₁(A_t) = p_t - q_t`, and the sharp Kneser ratio
   `kneser_V1_ratio`: `(n - k) · |λ₁(A₀)| = k · λ₀(A₀)`.

## Scope Notes

- Only the eigenspaces `V₀` and `V₁` are constructed explicitly; the full decomposition
  `ℝ^X = V₀ ⊕ ⋯ ⊕ V_k` with Eberlein/Hahn eigenvalues `λ_j(A_t)` for `j ≥ 2` is not formalized.
-/

set_option autoImplicit false

noncomputable section

namespace PNP.Razborov03JohnsonSchemeCore

open scoped BigOperators Matrix
open Finset

/-! ## Section 1: `k`-Subsets & Intersection Matrices `A_t` -/

/-- Vertex set of the Johnson scheme `J(n, k)`: the `k`-element subsets of `Fin n`. -/
abbrev KSet (n k : ℕ) : Type := {S : Finset (Fin n) // S.card = k}

/-- `|J(n, k)| = C(n, k)`. -/
theorem card_kSet (n k : ℕ) : Fintype.card (KSet n k) = n.choose k := by
  rw [Fintype.card_finset_len, Fintype.card_fin]

/-- The intersection matrix `(A_t)_{S, T} = [|S ∩ T| = t]` of the Johnson scheme. -/
def interMat (n k t : ℕ) : Matrix (KSet n k) (KSet n k) ℝ :=
  fun S T => if (S.1 ∩ T.1).card = t then 1 else 0

/-- `A_t` is symmetric. -/
theorem interMat_transpose (n k t : ℕ) : (interMat n k t)ᵀ = interMat n k t := by
  ext S T
  simp only [Matrix.transpose_apply, interMat, Finset.inter_comm]

/-- `A_t` is `0/1`-valued, so `A_t(S, T)² = A_t(S, T)`. -/
theorem interMat_sq (n k t : ℕ) (S T : KSet n k) :
    interMat n k t S T * interMat n k t S T = interMat n k t S T := by
  unfold interMat
  split_ifs <;> norm_num

/-- `A_t` has nonnegative entries. -/
theorem interMat_nonneg (n k t : ℕ) (S T : KSet n k) : 0 ≤ interMat n k t S T := by
  unfold interMat
  split_ifs <;> norm_num

/-- `|S ∩ T| ≤ k` for `k`-sets. -/
theorem card_inter_le (n k : ℕ) (S T : KSet n k) : (S.1 ∩ T.1).card ≤ k :=
  (Finset.card_le_card Finset.inter_subset_left).trans_eq S.2

/-- `A_t = 0` for `t > k`. -/
theorem interMat_eq_zero_of_lt {n k t : ℕ} (h : k < t) : interMat n k t = 0 := by
  ext S T
  have := card_inter_le n k S T
  have hne : (S.1 ∩ T.1).card ≠ t := by omega
  simp only [interMat, Matrix.zero_apply, hne, ↓reduceIte]

/-- `A_k = I`: two `k`-sets meet in `k` points iff they are equal. -/
theorem interMat_self (n k : ℕ) : interMat n k k = 1 := by
  ext S T
  simp only [interMat, Matrix.one_apply]
  by_cases hST : S = T
  · subst hST
    simp [S.2]
  · have hne : (S.1 ∩ T.1).card ≠ k := by
      intro hc
      apply hST
      have h1 : S.1 ∩ T.1 = S.1 :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hc, S.2])
      have h2 : S.1 ∩ T.1 = T.1 :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hc, T.2])
      exact Subtype.ext (h1.symm.trans h2)
    simp only [hST, hne, ↓reduceIte]

/-- Partition of unity: `∑_{t=0}^{k} A_t = J` (the all-ones matrix). -/
theorem sum_interMat (n k : ℕ) :
    ∑ t ∈ Finset.range (k + 1), interMat n k t = Matrix.of fun _ _ => 1 := by
  ext S T
  rw [Matrix.sum_apply]
  simp only [interMat, Matrix.of_apply]
  rw [Finset.sum_ite_eq]
  have := card_inter_le n k S T
  have hm : (S.1 ∩ T.1).card ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
  simp only [hm, ↓reduceIte]

/-! ## Section 2: Exact Counting, Row Sums, & Frobenius Norms -/

section Counting

variable {n : ℕ}

/-- **Vandermonde-type count.** For `S ⊆ Ω` and `t ≤ k`, the number of `k`-subsets `T ⊆ Ω`
with `|S ∩ T| = t` is `C(|S|, t) · C(|Ω| - |S|, k - t)`. -/
theorem card_filter_inter (Ω S : Finset (Fin n)) (hS : S ⊆ Ω) {k t : ℕ} (ht : t ≤ k) :
    ((Ω.powersetCard k).filter fun T => (S ∩ T).card = t).card =
      S.card.choose t * (Ω.card - S.card).choose (k - t) := by
  rw [← Finset.card_powersetCard t S, ← Finset.card_sdiff_of_subset hS,
    ← Finset.card_powersetCard (k - t) (Ω \ S), ← Finset.card_product]
  refine Finset.card_bij' (fun T _ => (S ∩ T, T \ S)) (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hT
    obtain ⟨⟨hTΩ, hTk⟩, hTt⟩ := hT
    simp only [Finset.mem_product, Finset.mem_powersetCard]
    refine ⟨⟨Finset.inter_subset_left, hTt⟩, ⟨?_, ?_⟩⟩
    · intro x hx
      rw [Finset.mem_sdiff] at hx ⊢
      exact ⟨hTΩ hx.1, hx.2⟩
    · have h := Finset.card_sdiff_add_card_inter T S
      rw [Finset.inter_comm] at h
      omega
  · rintro ⟨A, B⟩ hAB
    simp only [Finset.mem_product, Finset.mem_powersetCard] at hAB
    obtain ⟨⟨hAS, hAt⟩, ⟨hBΩ, hBk⟩⟩ := hAB
    have hB' : ∀ x, x ∈ B → x ∉ S := fun x hx => (Finset.mem_sdiff.mp (hBΩ hx)).2
    have hdisj : Disjoint A B :=
      Finset.disjoint_left.mpr fun x hxA hxB => hB' x hxB (hAS hxA)
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.union_subset (hAS.trans hS) (hBΩ.trans Finset.sdiff_subset), ?_⟩, ?_⟩
    · rw [Finset.card_union_of_disjoint hdisj]
      omega
    · have hSA : S ∩ (A ∪ B) = A := by
        ext x
        have h1 := @hAS x
        have h2 := hB' x
        simp only [Finset.mem_inter, Finset.mem_union]
        tauto
      rw [hSA, hAt]
  · intro T _
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  · rintro ⟨A, B⟩ hAB
    simp only [Finset.mem_product, Finset.mem_powersetCard] at hAB
    obtain ⟨⟨hAS, _⟩, ⟨hBΩ, _⟩⟩ := hAB
    have hB' : ∀ x, x ∈ B → x ∉ S := fun x hx => (Finset.mem_sdiff.mp (hBΩ hx)).2
    refine Prod.ext ?_ ?_
    · ext x
      have h1 := @hAS x
      have h2 := hB' x
      simp only [Finset.mem_inter, Finset.mem_union]
      tauto
    · ext x
      have h1 := @hAS x
      have h2 := hB' x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      tauto

/-- Sums over `J(n, k)` are sums over `powersetCard k univ`. -/
theorem sum_kSet_eq (k : ℕ) (f : Finset (Fin n) → ℝ) :
    ∑ T : KSet n k, f T.1 = ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k, f T :=
  (Finset.sum_subtype _ (fun T => by simp [Finset.mem_powersetCard]) f).symm

/-- Row sum `r_t = C(k, t) · C(n - k, k - t)` of the intersection matrix `A_t` (the valency of
the `t`-th relation of the Johnson scheme, and the eigenvalue of `A_t` on `V₀`). -/
def rowSum (n k t : ℕ) : ℕ := k.choose t * (n - k).choose (k - t)

/-- `rowSum n k t = 0` for `t > k`. -/
theorem rowSum_eq_zero_of_lt {n k t : ℕ} (h : k < t) : rowSum n k t = 0 := by
  simp [rowSum, Nat.choose_eq_zero_of_lt h]

/-- **Exact row sums:** `∑_T A_t(S, T) = C(k, t) · C(n - k, k - t)`. -/
theorem interMat_rowSum (k t : ℕ) (S : KSet n k) :
    ∑ T, interMat n k t S T = (rowSum n k t : ℝ) := by
  rcases le_or_gt t k with ht | ht
  · simp only [interMat]
    rw [sum_kSet_eq k (fun T => if (S.1 ∩ T).card = t then (1 : ℝ) else 0),
      Finset.sum_boole, card_filter_inter Finset.univ S.1 (Finset.subset_univ _) ht, S.2,
      Finset.card_univ, Fintype.card_fin]
    simp [rowSum]
  · rw [interMat_eq_zero_of_lt ht, rowSum_eq_zero_of_lt ht]
    simp

/-- **Exact column sums** (by symmetry). -/
theorem interMat_colSum (k t : ℕ) (T : KSet n k) :
    ∑ S, interMat n k t S T = (rowSum n k t : ℝ) := by
  rw [← interMat_rowSum k t T]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [interMat, Finset.inter_comm]

/-- The all-ones vector is an eigenvector: `A_t 𝟙 = r_t 𝟙` (eigenvalue of `A_t` on `V₀`). -/
theorem interMat_mulVec_one (k t : ℕ) :
    interMat n k t *ᵥ (fun _ => 1) = fun _ => (rowSum n k t : ℝ) := by
  funext S
  simp only [Matrix.mulVec, dotProduct, mul_one]
  exact interMat_rowSum k t S

/-- **Exact Frobenius norm:** `‖A_t‖_F² = C(n, k) · C(k, t) · C(n - k, k - t)`. -/
theorem interMat_frobenius_sq (k t : ℕ) :
    ∑ S, ∑ T, (interMat n k t S T) ^ 2 = (n.choose k : ℝ) * rowSum n k t := by
  simp only [sq, interMat_sq, interMat_rowSum, Finset.sum_const, Finset.card_univ, card_kSet,
    nsmul_eq_mul]

end Counting

/-! ## Section 3: Exact Spectral (Operator) Norm of `A_t` via the Schur Test -/

section Spectral

variable {n : ℕ}

/-- **Schur test for `A_t`:** `|uᵀ A_t v| ≤ r_t ‖u‖ ‖v‖`. Together with
`interMat_mulVec_one` this shows `‖A_t‖_op = r_t = C(k, t) · C(n - k, k - t)` exactly. -/
theorem interMat_bilinear (k t : ℕ) (u v : KSet n k → ℝ) :
    |u ⬝ᵥ (interMat n k t *ᵥ v)| ≤
      (rowSum n k t : ℝ) * Real.sqrt (u ⬝ᵥ u) * Real.sqrt (v ⬝ᵥ v) := by
  have hr0 : (0 : ℝ) ≤ rowSum n k t := Nat.cast_nonneg _
  have hexp : u ⬝ᵥ (interMat n k t *ᵥ v) =
      ∑ p : KSet n k × KSet n k, u p.1 * interMat n k t p.1 p.2 * v p.2 := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => by ring
  rw [hexp]
  have hU : ∑ p : KSet n k × KSet n k, (interMat n k t p.1 p.2 * |u p.1|) ^ 2 =
      (rowSum n k t : ℝ) * (u ⬝ᵥ u) := by
    rw [Fintype.sum_prod_type, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    have h : ∀ T, (interMat n k t S T * |u S|) ^ 2 = interMat n k t S T * (u S * u S) :=
      fun T => by rw [mul_pow, sq_abs, sq (interMat n k t S T), interMat_sq, sq]
    simp only [h]
    rw [← Finset.sum_mul, interMat_rowSum]
  have hV : ∑ p : KSet n k × KSet n k, (interMat n k t p.1 p.2 * |v p.2|) ^ 2 =
      (rowSum n k t : ℝ) * (v ⬝ᵥ v) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    have h : ∀ S, (interMat n k t S T * |v T|) ^ 2 = interMat n k t S T * (v T * v T) :=
      fun S => by rw [mul_pow, sq_abs, sq (interMat n k t S T), interMat_sq, sq]
    simp only [h]
    rw [← Finset.sum_mul, interMat_colSum]
  calc |∑ p : KSet n k × KSet n k, u p.1 * interMat n k t p.1 p.2 * v p.2|
      ≤ ∑ p : KSet n k × KSet n k, |u p.1 * interMat n k t p.1 p.2 * v p.2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ p : KSet n k × KSet n k,
          (interMat n k t p.1 p.2 * |u p.1|) * (interMat n k t p.1 p.2 * |v p.2|) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (interMat_nonneg n k t p.1 p.2),
          show interMat n k t p.1 p.2 * |u p.1| * (interMat n k t p.1 p.2 * |v p.2|) =
            (interMat n k t p.1 p.2 * interMat n k t p.1 p.2) * (|u p.1| * |v p.2|) by ring,
          interMat_sq]
        ring
    _ ≤ Real.sqrt (∑ p : KSet n k × KSet n k, (interMat n k t p.1 p.2 * |u p.1|) ^ 2) *
          Real.sqrt (∑ p : KSet n k × KSet n k, (interMat n k t p.1 p.2 * |v p.2|) ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = Real.sqrt ((rowSum n k t : ℝ) * (u ⬝ᵥ u)) *
          Real.sqrt ((rowSum n k t : ℝ) * (v ⬝ᵥ v)) := by rw [hU, hV]
    _ = (rowSum n k t : ℝ) * Real.sqrt (u ⬝ᵥ u) * Real.sqrt (v ⬝ᵥ v) := by
        rw [Real.sqrt_mul hr0, Real.sqrt_mul hr0,
          show Real.sqrt (rowSum n k t : ℝ) * Real.sqrt (u ⬝ᵥ u) *
              (Real.sqrt (rowSum n k t : ℝ) * Real.sqrt (v ⬝ᵥ v)) =
            (Real.sqrt (rowSum n k t : ℝ) * Real.sqrt (rowSum n k t : ℝ)) *
              Real.sqrt (u ⬝ᵥ u) * Real.sqrt (v ⬝ᵥ v) by ring,
          Real.mul_self_sqrt hr0]

/-- **Signed witness bound:** any real combination `W = ∑_{t ≤ k} c_t A_t` of intersection
matrices satisfies `|uᵀ W v| ≤ (∑_t |c_t| r_t) ‖u‖ ‖v‖`. -/
theorem combo_bilinear (k : ℕ) (c : ℕ → ℝ) (u v : KSet n k → ℝ) :
    |u ⬝ᵥ ((∑ t ∈ Finset.range (k + 1), c t • interMat n k t) *ᵥ v)| ≤
      (∑ t ∈ Finset.range (k + 1), |c t| * rowSum n k t) *
        Real.sqrt (u ⬝ᵥ u) * Real.sqrt (v ⬝ᵥ v) := by
  rw [Matrix.sum_mulVec, dotProduct_sum, Finset.sum_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, abs_mul]
  have h := mul_le_mul_of_nonneg_left (interMat_bilinear k t u v) (abs_nonneg (c t))
  linarith

end Spectral

/-! ## Section 4: Bose–Mesner Commutativity via Swapping Permutations -/

section BoseMesner

variable {n k : ℕ}

/-- Action of a permutation of `Fin n` on `k`-sets. -/
def permK (σ : Equiv.Perm (Fin n)) : KSet n k ≃ KSet n k where
  toFun S := ⟨S.1.map σ.toEmbedding, by rw [Finset.card_map, S.2]⟩
  invFun S := ⟨S.1.map σ.symm.toEmbedding, by rw [Finset.card_map, S.2]⟩
  left_inv S := Subtype.ext (by simp [Finset.map_map])
  right_inv S := Subtype.ext (by simp [Finset.map_map])

/-- Permutations preserve intersection sizes. -/
theorem card_map_inter (σ : Equiv.Perm (Fin n)) (A B : Finset (Fin n)) :
    (A.map σ.toEmbedding ∩ B.map σ.toEmbedding).card = (A ∩ B).card := by
  rw [← Finset.map_inter, Finset.card_map]

/-- Any two equal-size subsets are exchanged by some permutation: `σ S = T` and `σ T = S`. -/
theorem exists_perm_swap (S T : Finset (Fin n)) (h : S.card = T.card) :
    ∃ σ : Equiv.Perm (Fin n), S.map σ.toEmbedding = T ∧ T.map σ.toEmbedding = S := by
  classical
  set D1 := S \ T with hD1
  set D2 := T \ S with hD2
  have hcard : Fintype.card D1 = Fintype.card D2 := by
    simp only [Fintype.card_coe, hD1, hD2]
    exact Finset.card_sdiff_eq_card_sdiff_iff.mpr h
  let e : D1 ≃ D2 := Fintype.equivOfCardEq hcard
  have hD12 : ∀ x, x ∈ D1 → x ∉ D2 := fun x h1 h2 => by
    simp only [hD1, hD2, Finset.mem_sdiff] at h1 h2
    exact h1.2 h2.1
  let f : Fin n → Fin n := fun x =>
    if hx : x ∈ D1 then (e ⟨x, hx⟩ : Fin n) else if hx' : x ∈ D2 then (e.symm ⟨x, hx'⟩ : Fin n)
    else x
  have hf1 : ∀ x (hx : x ∈ D1), f x = e ⟨x, hx⟩ := fun x hx => by simp [f, hx]
  have hf2 : ∀ x (hx : x ∈ D2), f x = e.symm ⟨x, hx⟩ := fun x hx => by
    simp [f, hx, hD12 x |>.mt (not_not.mpr hx)]
  have hf3 : ∀ x, x ∉ D1 → x ∉ D2 → f x = x := fun x h1 h2 => by simp [f, h1, h2]
  have hinv : Function.Involutive f := by
    intro x
    by_cases h1 : x ∈ D1
    · rw [hf1 x h1, hf2 _ (e ⟨x, h1⟩).2]
      simp
    · by_cases h2 : x ∈ D2
      · rw [hf2 x h2, hf1 _ (e.symm ⟨x, h2⟩).2]
        simp
      · rw [hf3 x h1 h2, hf3 x h1 h2]
  let σ : Equiv.Perm (Fin n) := hinv.toPerm f
  have hσ : ∀ x, σ x = f x := fun _ => rfl
  have hST : S.map σ.toEmbedding ⊆ T := by
    intro y hy
    obtain ⟨x, hxS, rfl⟩ := Finset.mem_map.mp hy
    simp only [Equiv.toEmbedding_apply, hσ]
    by_cases hxT : x ∈ T
    · have h1 : x ∉ D1 := by simp [hD1, hxT]
      have h2 : x ∉ D2 := by simp [hD2, hxS]
      rw [hf3 x h1 h2]
      exact hxT
    · have h1 : x ∈ D1 := by simp [hD1, hxS, hxT]
      rw [hf1 x h1]
      exact (Finset.mem_sdiff.mp (e ⟨x, h1⟩).2).1
  have hTS : T.map σ.toEmbedding ⊆ S := by
    intro y hy
    obtain ⟨x, hxT, rfl⟩ := Finset.mem_map.mp hy
    simp only [Equiv.toEmbedding_apply, hσ]
    by_cases hxS : x ∈ S
    · have h1 : x ∉ D1 := by simp [hD1, hxT]
      have h2 : x ∉ D2 := by simp [hD2, hxS]
      rw [hf3 x h1 h2]
      exact hxS
    · have h2 : x ∈ D2 := by simp [hD2, hxS, hxT]
      rw [hf2 x h2]
      exact (Finset.mem_sdiff.mp (e.symm ⟨x, h2⟩).2).1
  refine ⟨σ, Finset.eq_of_subset_of_card_le hST ?_, Finset.eq_of_subset_of_card_le hTS ?_⟩
  · rw [Finset.card_map, h]
  · rw [Finset.card_map, h]

/-- **Bose–Mesner commutativity:** `A_s A_t = A_t A_s` for all `s, t`. -/
theorem interMat_comm (s t : ℕ) :
    interMat n k s * interMat n k t = interMat n k t * interMat n k s := by
  ext S T
  obtain ⟨σ, hσS, hσT⟩ := exists_perm_swap S.1 T.1 (by rw [S.2, T.2])
  simp only [Matrix.mul_apply]
  rw [← Equiv.sum_comp (permK (k := k) σ)]
  refine Finset.sum_congr rfl fun U _ => ?_
  have h1 : (S.1 ∩ ((permK σ) U).1).card = (T.1 ∩ U.1).card := by
    show (S.1 ∩ U.1.map σ.toEmbedding).card = _
    rw [← hσT, card_map_inter]
  have h2 : (((permK σ) U).1 ∩ T.1).card = (U.1 ∩ S.1).card := by
    show (U.1.map σ.toEmbedding ∩ T.1).card = _
    rw [← hσS, card_map_inter]
  simp only [interMat, h1, h2]
  rw [Finset.inter_comm T.1 U.1, Finset.inter_comm U.1 S.1, mul_comm]

end BoseMesner

/-! ## Section 5: The First Eigenspace `V₁` & the `A₀` Spectral Ratio -/

section FirstEigenspace

variable {n : ℕ}

/-- Fixing an element `i ∈ T`: `T ↦ T \ {i}` is a bijection onto `(k)`-subsets of `Ω \ {i}`. -/
theorem card_filter_mem (Ω S : Finset (Fin n)) {i : Fin n} (hi : i ∈ Ω) (k t : ℕ) :
    ((Ω.powersetCard (k + 1)).filter fun T => (S ∩ T).card = t ∧ i ∈ T).card =
      (((Ω.erase i).powersetCard k).filter fun T => (S ∩ insert i T).card = t).card := by
  refine Finset.card_bij' (fun T _ => T.erase i) (fun T _ => insert i T) ?_ ?_ ?_ ?_
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hT ⊢
    obtain ⟨⟨hTΩ, hTk⟩, hTt, hiT⟩ := hT
    refine ⟨⟨Finset.erase_subset_erase i hTΩ, ?_⟩, ?_⟩
    · rw [Finset.card_erase_of_mem hiT, hTk]
      rfl
    · rw [Finset.insert_erase hiT]
      exact hTt
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hT ⊢
    obtain ⟨⟨hTΩ, hTk⟩, hTt⟩ := hT
    have hiT : i ∉ T := fun h => (Finset.mem_erase.mp (hTΩ h)).1 rfl
    refine ⟨⟨Finset.insert_subset hi (hTΩ.trans (Finset.erase_subset i Ω)), ?_⟩, hTt,
      Finset.mem_insert_self i T⟩
    rw [Finset.card_insert_of_notMem hiT, hTk]
  · intro T hT
    simp only [Finset.mem_filter] at hT
    exact Finset.insert_erase hT.2.2
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hT
    exact Finset.erase_insert fun h => (Finset.mem_erase.mp (hT.1.1 h)).1 rfl

/-- Indicator vector `g_i(S) = [i ∈ S]`; the vectors `g_i - (k/n) 𝟙` span `V₁`. -/
def memVec {k : ℕ} (i : Fin n) : KSet n k → ℝ := fun S => if i ∈ S.1 then 1 else 0

/-- Value of `A_t g_i` at `S` when `i ∈ S` (for `k = k' + 1`):
`[t ≥ 1] · C(k', t - 1) · C(n - 1 - k', k' - (t - 1))`. -/
def pCount (n k' t : ℕ) : ℕ :=
  if t = 0 then 0 else k'.choose (t - 1) * (n - 1 - k').choose (k' - (t - 1))

/-- Value of `A_t g_i` at `S` when `i ∉ S` (for `k = k' + 1`):
`[t ≤ k'] · C(k' + 1, t) · C(n - 1 - (k' + 1), k' - t)`. -/
def qCount (n k' t : ℕ) : ℕ :=
  if t ≤ k' then (k' + 1).choose t * (n - 1 - (k' + 1)).choose (k' - t) else 0

/-- `A_t g_i` as a count of `k`-sets. -/
theorem mulVec_memVec_eq_card {k : ℕ} (t : ℕ) (i : Fin n) (S : KSet n k) :
    (interMat n k t *ᵥ memVec i) S =
      (((Finset.univ.powersetCard k).filter fun T => (S.1 ∩ T).card = t ∧ i ∈ T).card : ℝ) := by
  simp only [Matrix.mulVec, dotProduct, interMat, memVec, ite_mul, one_mul, zero_mul]
  rw [sum_kSet_eq k (fun T => if (S.1 ∩ T).card = t then (if i ∈ T then (1 : ℝ) else 0)
    else 0)]
  rw [← Finset.sum_boole]
  refine Finset.sum_congr rfl fun T _ => ?_
  by_cases h1 : (S.1 ∩ T).card = t <;> by_cases h2 : i ∈ T <;> simp [h1, h2]

/-- **Exact action of `A_t` on indicator vectors:** `(A_t g_i)(S) = p_t` if `i ∈ S` and `q_t`
otherwise, with `p_t = pCount n k' t`, `q_t = qCount n k' t` independent of `S` and `i`. -/
theorem mulVec_memVec (k' t : ℕ) (i : Fin n) (S : KSet n (k' + 1)) :
    (interMat n (k' + 1) t *ᵥ memVec i) S =
      if i ∈ S.1 then (pCount n k' t : ℝ) else (qCount n k' t : ℝ) := by
  rw [mulVec_memVec_eq_card, card_filter_mem Finset.univ S.1 (Finset.mem_univ i) k' t]
  have hcu : (Finset.univ.erase i).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have hTi : ∀ T ∈ (Finset.univ.erase i).powersetCard k', i ∉ T := fun T hT h =>
    (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hT).1 h)).1 rfl
  have hTk : ∀ T ∈ (Finset.univ.erase i).powersetCard k', T.card = k' := fun T hT =>
    (Finset.mem_powersetCard.mp hT).2
  by_cases hiS : i ∈ S.1
  · simp only [hiS, ↓reduceIte]
    have hcong : ((Finset.univ.erase i).powersetCard k').filter
        (fun T => (S.1 ∩ insert i T).card = t) =
        ((Finset.univ.erase i).powersetCard k').filter
          (fun T => (S.1.erase i ∩ T).card + 1 = t) := by
      refine Finset.filter_congr fun T hT => ?_
      have hiT := hTi T hT
      have h1 : S.1 ∩ insert i T = insert i (S.1.erase i ∩ T) := by
        rw [Finset.inter_insert_of_mem hiS]
        congr 1
        ext x
        simp only [Finset.mem_inter, Finset.mem_erase]
        constructor
        · rintro ⟨hx, hxT⟩
          exact ⟨⟨fun h => hiT (h ▸ hxT), hx⟩, hxT⟩
        · rintro ⟨⟨_, hx⟩, hxT⟩
          exact ⟨hx, hxT⟩
      have h2 : i ∉ S.1.erase i ∩ T := fun h =>
        (Finset.mem_erase.mp (Finset.mem_inter.mp h).1).1 rfl
      rw [h1, Finset.card_insert_of_notMem h2]
    rw [hcong]
    unfold pCount
    rcases t with _ | t'
    · rw [Finset.filter_false_of_mem fun T _ => by omega]
      simp
    · simp only [Nat.add_right_cancel_iff, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rcases le_or_gt t' k' with ht | ht
      · rw [card_filter_inter (Finset.univ.erase i) (S.1.erase i)
          (Finset.erase_subset_erase i (Finset.subset_univ _)) ht, hcu,
          Finset.card_erase_of_mem hiS, S.2]
        have : n - 1 - (k' + 1 - 1) = n - 1 - k' := by omega
        rw [this]
        push_cast
        rfl
      · rw [Finset.filter_false_of_mem fun T hT => ?_]
        · simp [Nat.choose_eq_zero_of_lt ht]
        · have := Finset.card_le_card (Finset.inter_subset_right (s₁ := S.1.erase i) (s₂ := T))
          rw [hTk T hT] at this
          omega
  · simp only [hiS, ↓reduceIte]
    have hcong : ((Finset.univ.erase i).powersetCard k').filter
        (fun T => (S.1 ∩ insert i T).card = t) =
        ((Finset.univ.erase i).powersetCard k').filter (fun T => (S.1 ∩ T).card = t) := by
      refine Finset.filter_congr fun T _ => ?_
      rw [Finset.inter_insert_of_notMem hiS]
    rw [hcong]
    unfold qCount
    have hSsub : S.1 ⊆ Finset.univ.erase i := fun x hx =>
      Finset.mem_erase.mpr ⟨fun h => hiS (h ▸ hx), Finset.mem_univ x⟩
    rcases le_or_gt t k' with ht | ht
    · rw [card_filter_inter (Finset.univ.erase i) S.1 hSsub ht, hcu, S.2]
      simp [ht]
    · rw [Finset.filter_false_of_mem fun T hT => ?_]
      · have : ¬ t ≤ k' := by omega
        simp [this]
      · have := Finset.card_le_card (Finset.inter_subset_right (s₁ := S.1) (s₂ := T))
        rw [hTk T hT] at this
        omega

/-- **Double-counting identity:** `k · p_t + (n - k) · q_t = k · r_t` (for `k = k' + 1 ≤ n`). -/
theorem pq_identity {k' : ℕ} (hk : k' + 1 ≤ n) (t : ℕ) :
    ((k' + 1 : ℕ) : ℝ) * pCount n k' t + ((n - (k' + 1) : ℕ) : ℝ) * qCount n k' t =
      ((k' + 1 : ℕ) : ℝ) * rowSum n (k' + 1) t := by
  obtain ⟨S0, -, hS0⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
    (n := k' + 1) (by rw [Finset.card_univ, Fintype.card_fin]; exact hk)
  let S : KSet n (k' + 1) := ⟨S0, hS0⟩
  have h1 : ∑ i : Fin n, (interMat n (k' + 1) t *ᵥ memVec i) S =
      ((k' + 1 : ℕ) : ℝ) * rowSum n (k' + 1) t := by
    simp only [Matrix.mulVec, dotProduct, memVec, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_comm]
    have h2 : ∀ T : KSet n (k' + 1),
        ∑ i : Fin n, (if i ∈ T.1 then interMat n (k' + 1) t S T else 0) =
          ((k' + 1 : ℕ) : ℝ) * interMat n (k' + 1) t S T := by
      intro T
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 1
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter, T.2]
    simp only [h2]
    rw [← Finset.mul_sum, interMat_rowSum]
  have h3 : ∑ i : Fin n, (interMat n (k' + 1) t *ᵥ memVec i) S =
      ((k' + 1 : ℕ) : ℝ) * pCount n k' t + ((n - (k' + 1) : ℕ) : ℝ) * qCount n k' t := by
    simp only [mulVec_memVec]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hc1 : (Finset.univ.filter fun i : Fin n => i ∈ S.1).card = k' + 1 := by
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter, S.2]
    have hc2 : (Finset.univ.filter fun i : Fin n => i ∉ S.1).card = n - (k' + 1) := by
      rw [Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, S.2]
    rw [hc1, hc2]
  rw [← h3, h1]

/-- **`V₁` eigenvectors.** For `k = k' + 1 ≤ n`, each `h_i = g_i - (k/n) 𝟙` is an eigenvector of
every `A_t` with eigenvalue `λ₁(A_t) = p_t - q_t`. -/
theorem interMat_mulVec_V1 {k' : ℕ} (hk : k' + 1 ≤ n) (t : ℕ) (i : Fin n) :
    interMat n (k' + 1) t *ᵥ (fun S => memVec i S - ((k' + 1 : ℕ) : ℝ) / n) =
      fun S => ((pCount n k' t : ℝ) - qCount n k' t) *
        (memVec i S - ((k' + 1 : ℕ) : ℝ) / n) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hid := pq_identity hk t
  have hsub : ((n - (k' + 1) : ℕ) : ℝ) = n - ((k' + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hk]
  rw [hsub] at hid
  funext S
  have hconst : (interMat n (k' + 1) t *ᵥ fun _ => ((k' + 1 : ℕ) : ℝ) / n) S =
      ((k' + 1 : ℕ) : ℝ) / n * rowSum n (k' + 1) t := by
    have h := congrFun (interMat_mulVec_one (n := n) (k' + 1) t) S
    rw [show (fun _ : KSet n (k' + 1) => ((k' + 1 : ℕ) : ℝ) / n) =
      (((k' + 1 : ℕ) : ℝ) / n) • (fun _ => (1 : ℝ)) from by funext; simp,
      Matrix.mulVec_smul, Pi.smul_apply, h, smul_eq_mul]
  rw [show (fun S => memVec i S - ((k' + 1 : ℕ) : ℝ) / n) =
    (memVec i - fun _ => ((k' + 1 : ℕ) : ℝ) / n) from rfl, Matrix.mulVec_sub, Pi.sub_apply,
    mulVec_memVec]
  rw [hconst]
  simp only [memVec]
  split_ifs
  · field_simp
    linarith
  · field_simp
    linarith

/-- `λ₁(A₀) = -C(n - k - 1, k - 1)`: on `V₁` the disjointness (Kneser) matrix `A₀` acts by
`-q₀`, since `p₀ = 0` and `q₀ = C(n - k - 1, k - 1)` (for `k = k' + 1`). -/
theorem pCount_zero (n k' : ℕ) : pCount n k' 0 = 0 := by simp [pCount]

/-- `q₀ = C(n - k - 1, k - 1)` for `k = k' + 1`. -/
theorem qCount_zero (n k' : ℕ) : qCount n k' 0 = (n - 1 - (k' + 1)).choose k' := by
  simp [qCount]

/-- `λ₀(A₀) = r₀ = C(n - k, k)`. -/
theorem rowSum_zero (n k : ℕ) : rowSum n k 0 = (n - k).choose k := by simp [rowSum]

/-- **Razborov's sharp `A₀` spectral ratio on `V₀ ⊕ V₁`:**
`(n - k) · |λ₁(A₀)| = k · λ₀(A₀)`, i.e. `|λ₁(A₀)| / λ₀(A₀) = k / (n - k)`
(for `k = k' + 1`); e.g. `1/3` at `k = n/4`. -/
theorem kneser_V1_ratio (n k' : ℕ) :
    (n - (k' + 1)) * qCount n k' 0 = (k' + 1) * rowSum n (k' + 1) 0 := by
  rw [qCount_zero, rowSum_zero]
  rcases Nat.eq_zero_or_pos (n - (k' + 1)) with h0 | hpos
  · rw [h0, zero_mul, Nat.choose_eq_zero_of_lt (by omega), mul_zero]
  · obtain ⟨m', hm'⟩ : ∃ m', n - (k' + 1) = m' + 1 := ⟨n - (k' + 1) - 1, by omega⟩
    have hm'' : n - 1 - (k' + 1) = m' := by omega
    rw [hm', hm'', Nat.add_one_mul_choose_eq, mul_comm]

end FirstEigenspace

end PNP.Razborov03JohnsonSchemeCore

end
