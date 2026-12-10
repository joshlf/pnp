/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PNP.AFTExplicitOrderThreeTensorRank
import PNP.CJZ18TensorDegenerationAndDeborderingCore
import PNP.HK71BilinearTensorRankCore

/-!
# CJZ '18 Strict Non-Multiplicativity of Tensor Rank Under the Outer Tensor Product

This module formalizes Section 3 (Propositions 13, 14, and 17) of:

- **Matthias Christandl, Asger Kjærulff Jensen, & Jeroen Zuiddam**, *"Tensor rank is not
  multiplicative under the tensor product"*, *Linear Algebra and its Applications* 543 (2018),
  pp. 125–139, `https://doi.org/10.1016/j.laa.2017.12.020`, preprint `arXiv:1705.09379v4`,
  `https://doi.org/10.48550/arXiv.1705.09379`.

Every rank lower bound (`R(W_k) = k`, `R(Str_q^k) = 2q`) and every border-rank degeneration
(`R_{k-1}(W_k) ≤ 2`, `R_1(Str_q^k) ≤ q + 1`) is proved inline and characteristic-free over **every**
field (including `𝔽₂`), with zero external black-boxes.

## Main Formalized Results

1. **`W_k` Tensor Family & Proposition 13 (`Section 1`):**
   - Defines `wTensorD F k : TensorD F k (fun _ => Fin 2)` (sum of all weight-1 binary basis
     tensors) and proves exact rank `orderDTensorRank (wTensorD F k) = k` for all `1 ≤ k` over
     **every** field `F` via an inlined characteristic-free leg-0 shear substitution induction.
   - Constructs the explicit rank-2, error-degree-`(k - 1)` degeneration
     `HasBorderRankDegErrD (wTensorD F k) 2 1 (k - 1)` over every commutative ring `F`.
   - Proves **CJZ '18 Proposition 13**: for every `k ≥ 3` over any infinite field,
     `∃ n ≥ 1, R(W_k^{\otimes n}) < R(W_k)^n`, together with the explicit finite-field witnesses
     `R(W_3^{\otimes 7}) ≤ 1920 < 2187 = R(W_3)^7` and
     `R(W_8 \otimes W_8) ≤ 60 < 64 = R(W_8)^2` whenever `|F| ≥ 16` (plus Kronecker consequence).
2. **Explicit 8-Term Witness for `W_3 \otimes W_3` — Proposition 14 (`Section 2`):**
   - Proves **CJZ '18 Proposition 14 (`cjz18_prop_14`):** over **every** field `F` with
     `(2 : F) ≠ 0` and `∃ s : F, s ^ 2 = 2`,
     `R(W_3 \otimes W_3) ≤ 8 < 9 = R(W_3)^2` (and hence `R(W_3 ⊠ W_3) ≤ 8 < 9`).
   - Instantiates constructively over both the explicit quadratic field `RatSqrt2` (`ℚ(√2)`) and
     the finite prime field `ZMod 7` (`𝔽₇`, where `3^2 = 2`).
3. **Strassen Tensor Family `Str_q^k` & Proposition 17 (`Section 3`):**
   - Defines `strassenTensorD F k q hk : TensorD F k (fun _ => Fin (q + 1))` (`k ≥ 3, q ≥ 1`) and
     proves exact rank `orderDTensorRank (strassenTensorD F k q hk) = 2 * q` over **every** field
     `F` via `AFTExplicitOrderThreeTensorRank.iterative_leftSlice_reduction`.
   - Constructs the explicit rank-`(q + 1)`, error-degree-`1` degeneration
     `HasBorderRankDegErrD (strassenTensorD F k q hk) (q + 1) 1 1`.
   - Proves **CJZ '18 Proposition 17 (`cjz18_prop_17`):** for all `k ≥ 3`, `q ≥ 7`, and every field
     with `|F| ≥ 4`, `R(Str_q^k \otimes Str_q^k) ≤ 3 (q + 1)^2 < 4 q^2 = R(Str_q^k)^2`,
     specializing at `q = 7` to `192 < 196` (including over `ZMod 5`) and recording the sharp
     threshold `q ≥ 7` (`4 q^2 ≤ 3 (q + 1)^2` for `1 ≤ q ≤ 6`).
-/

set_option autoImplicit false

namespace PNP.CJZ18TensorRankNonMultiplicativity

open scoped BigOperators Matrix
open PNP.AFTExplicitOrderThreeTensorRank
open PNP.CJZ18TensorDegenerationAndDeborderingCore
open PNP.HK71BilinearTensorRankCore

/-! ## Section 1: `W_k` Tensor Family, Exact Rank `R(W_k) = k`, & Proposition 13 -/

/-- Hamming weight of a binary multi-index `x : Fin k → Fin 2` (number of coordinates equal to `1`). -/
def binWeight {k : Nat} (x : Fin k → Fin 2) : Nat :=
  (Finset.univ.filter (fun i : Fin k => x i = 1)).card

/-- Helper: `binWeight (Fin.cons a y)` splits as `(if a = 1 then 1 else 0) + binWeight y`. -/
private theorem binWeight_cons {k : Nat} (a : Fin 2) (y : Fin k → Fin 2) :
    binWeight (Fin.cons a y) = (if a = 1 then 1 else 0) + binWeight y := by
  unfold binWeight
  rw [Finset.card_filter, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [← Finset.card_filter]

/-- Helper: every element of `Fin 2` is `0` or `1`. -/
private theorem fin2_eq_zero_or_one (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Helper: `binWeight x = 0` iff every coordinate of `x` is `0`. -/
private theorem binWeight_eq_zero_iff {k : Nat} (x : Fin k → Fin 2) :
    binWeight x = 0 ↔ ∀ i : Fin k, x i = 0 := by
  unfold binWeight
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h i
    have hne : x i ≠ 1 := h (Finset.mem_univ i)
    rcases fin2_eq_zero_or_one (x i) with hxi | hxi
    · exact hxi
    · exact absurd hxi hne
  · intro h i _
    rw [h i]; decide

/-- Helper: flipping coordinate `j₀` from `0` to `1` increases `binWeight` by `1`. -/
private theorem binWeight_update_one {k : Nat} (y : Fin k → Fin 2) (j₀ : Fin k) (hy : y j₀ = 0) :
    binWeight (Function.update y j₀ 1) = binWeight y + 1 := by
  unfold binWeight
  have hsub : Finset.univ.filter (fun i : Fin k => Function.update y j₀ 1 i = 1) =
      insert j₀ (Finset.univ.filter (fun i : Fin k => y i = 1)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hi : i = j₀
    · subst hi; simp [hy]
    · simp [hi]
  have hnot : j₀ ∉ Finset.univ.filter (fun i : Fin k => y i = 1) := by
    simp [hy]
  rw [hsub, Finset.card_insert_of_notMem hnot]

/-- **The `W_k` Tensor (`wTensorD F k`):**
`W_k = ∑_{type(i) = (k - 1, 1)} b_{i_1} ⊗ ⋯ ⊗ b_{i_k} ∈ (F^2)^{\otimes k}`, where `0 : Fin 2`
corresponds to `b_1` and `1 : Fin 2` corresponds to `b_2`. -/
def wTensorD (F : Type*) [Zero F] [One F] (k : Nat) : TensorD F k (fun _ => Fin 2) :=
  fun x => if binWeight x = 1 then 1 else 0

/-- All-ones basis tensor `b_2^{\otimes k}` in `(F^2)^{\otimes k}`. -/
def allOneTensorD (F : Type*) [Zero F] [One F] (k : Nat) : TensorD F k (fun _ => Fin 2) :=
  fun x => if ∀ i : Fin k, x i = 1 then 1 else 0

/-- `allOneTensorD F k` has tensor rank `≤ 1`. -/
theorem hasTensorDDecomp_allOneTensorD (F : Type*) [CommSemiring F] (k : Nat) :
    HasTensorDDecomp (allOneTensorD F k) 1 := by
  refine ⟨⟨fun _ => 1, fun _ _ a => if a = 1 then 1 else 0, fun x => ?_⟩⟩
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_mul, allOneTensorD]
  by_cases hx : ∀ i : Fin k, x i = 1
  · simp [hx]
  · simp only [hx, ↓reduceIte]
    push Not at hx
    obtain ⟨i₀, hi₀⟩ := hx
    exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])).symm

/-- Upper bound `orderDTensorRank (wTensorD F k) ≤ k` over every commutative semiring `F`. -/
theorem orderDTensorRank_wTensorD_le (F : Type*) [CommSemiring F] (k : Nat) :
    orderDTensorRank (wTensorD F k) ≤ k := by
  rw [orderDTensorRank_le_iff]
  refine ⟨⟨fun _ => 1, fun m j a => if a = (if j = m then 1 else 0) then 1 else 0, fun x => ?_⟩⟩
  simp only [one_mul, wTensorD]
  by_cases hw : binWeight x = 1
  · simp only [hw, ↓reduceIte]
    obtain ⟨m₀, hm₀⟩ := Finset.card_eq_one.mp hw
    have hm₀_eq : ∀ j : Fin k, x j = if j = m₀ then 1 else 0 := by
      intro j
      by_cases hj : j = m₀
      · subst hj
        have hmem : j ∈ Finset.univ.filter (fun i : Fin k => x i = 1) := by
          rw [hm₀]; exact Finset.mem_singleton_self j
        simpa using (Finset.mem_filter.mp hmem).2
      · have hnot : j ∉ Finset.univ.filter (fun i : Fin k => x i = 1) := by
          rw [hm₀]; simp [hj]
        have hne : x j ≠ 1 := by simpa using hnot
        rcases fin2_eq_zero_or_one (x j) with hxj | hxj
        · simp [hj, hxj]
        · exact absurd hxj hne
    rw [Finset.sum_eq_single m₀]
    · exact (Finset.prod_eq_one fun j _ => by simp [hm₀_eq j]).symm
    · intro m _ hne
      refine Finset.prod_eq_zero (Finset.mem_univ m) ?_
      simp [hm₀_eq m, hne]
    · intro h; exact absurd (Finset.mem_univ m₀) h
  · simp only [hw, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun m _ => ?_
    by_contra hprod_ne
    have hall : ∀ j : Fin k, x j = if j = m then 1 else 0 := by
      intro j
      by_contra hne
      exact hprod_ne (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hne]))
    have hfilt : Finset.univ.filter (fun i : Fin k => x i = 1) = {m} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hall j]
      by_cases hj : j = m <;> simp [hj]
    exact hw (by unfold binWeight; rw [hfilt, Finset.card_singleton])

/-- **Characteristic-Free Exact Rank of `W_k` (`orderDTensorRank_wTensorD_eq`, `[CJZ18-E3]`):**
Over **every** field `F` (including `𝔽₂`), `orderDTensorRank (wTensorD F k) = k` for all `1 ≤ k`.
Proved by induction on `k` via the invertible leg-0 shear `b_2 ↦ b_2 - λ b_1`, requiring zero
division by `k` or `k - 1`. -/
theorem orderDTensorRank_wTensorD_eq (F : Type*) [Field F] :
    ∀ {k : Nat}, 1 ≤ k → orderDTensorRank (wTensorD F k) = k
  | 0, hk => by omega
  | 1, _ => by
      apply le_antisymm (orderDTensorRank_wTensorD_le F 1)
      rw [le_orderDTensorRank_iff]
      intro r hr
      cases r with
      | zero =>
          obtain ⟨D⟩ := hr
          have h1 := D.decomp (fun _ => 1)
          have hw1 : wTensorD F 1 (fun _ => 1) = 1 := by
            simp [wTensorD, binWeight]
          rw [hw1] at h1
          simp only [Finset.univ_eq_empty, Finset.sum_empty] at h1
          exact absurd h1 one_ne_zero
      | succ r' => omega
  | k + 2, _ => by
      apply le_antisymm (orderDTensorRank_wTensorD_le F (k + 2))
      rw [le_orderDTensorRank_iff]
      intro r hr
      obtain ⟨D⟩ := hr
      let x₀ : Fin (k + 2) → Fin 2 := Fin.cons 1 (fun _ => 0)
      have hx₀_val : wTensorD F (k + 2) x₀ = 1 := by
        have hw : binWeight x₀ = 1 := by
          rw [binWeight_cons]
          have hz : binWeight (fun _ : Fin (k + 1) => (0 : Fin 2)) = 0 :=
            (binWeight_eq_zero_iff _).mpr fun _ => rfl
          simp [hz]
        simp [wTensorD, hw]
      have hex : ∃ t₀ : Fin r, D.coeff t₀ * D.factors t₀ 0 1 ≠ 0 := by
        by_contra hall
        push Not at hall
        have h0 := D.decomp x₀
        rw [hx₀_val] at h0
        have hsum0 : (∑ t : Fin r, D.coeff t * ∏ j : Fin (k + 2), D.factors t j (x₀ j)) = 0 := by
          refine Finset.sum_eq_zero fun t _ => ?_
          rw [Fin.prod_univ_succ]
          simp only [x₀, Fin.cons_zero]
          rw [← mul_assoc, hall t, zero_mul]
        rw [hsum0] at h0
        exact one_ne_zero h0
      obtain ⟨t₀, ht₀⟩ := hex
      cases r with
      | zero => exact t₀.elim0
      | succ r' =>
          have hfac1 : D.factors t₀ 0 1 ≠ 0 := fun h => ht₀ (by simp [h])
          let lam : F := -(D.factors t₀ 0 0) * (D.factors t₀ 0 1)⁻¹
          let T' : TensorD F (k + 1) (fun _ => Fin 2) :=
            fun y => wTensorD F (k + 2) (Fin.cons 0 y) + lam * wTensorD F (k + 2) (Fin.cons 1 y)
          have hT'_decomp : HasTensorDDecomp T' r' := by
            refine ⟨⟨fun s =>
              D.coeff (t₀.succAbove s) *
                (D.factors (t₀.succAbove s) 0 0 + lam * D.factors (t₀.succAbove s) 0 1),
              fun s j => D.factors (t₀.succAbove s) j.succ,
              fun y => ?_⟩⟩
            simp only [T']
            rw [D.decomp (Fin.cons 0 y), D.decomp (Fin.cons 1 y), Finset.mul_sum,
              ← Finset.sum_add_distrib, Fin.sum_univ_succAbove _ t₀]
            have hkill : D.factors t₀ 0 0 + lam * D.factors t₀ 0 1 = 0 := by
              simp only [lam, mul_assoc, inv_mul_cancel₀ hfac1, mul_one, add_neg_cancel]
            have hterm0 :
                D.coeff t₀ * (∏ j : Fin (k + 2),
                    D.factors t₀ j (Fin.cons (α := fun _ => Fin 2) 0 y j)) +
                  lam * (D.coeff t₀ * ∏ j : Fin (k + 2),
                    D.factors t₀ j (Fin.cons (α := fun _ => Fin 2) 1 y j)) = 0 := by
              rw [Fin.prod_univ_succ (n := k + 1), Fin.prod_univ_succ (n := k + 1)]
              simp only [Fin.cons_zero, Fin.cons_succ]
              calc D.coeff t₀ * (D.factors t₀ 0 0 * ∏ x : Fin (k + 1), D.factors t₀ x.succ (y x)) +
                    lam * (D.coeff t₀ * (D.factors t₀ 0 1 * ∏ x : Fin (k + 1), D.factors t₀ x.succ (y x)))
                  = D.coeff t₀ * (D.factors t₀ 0 0 + lam * D.factors t₀ 0 1) *
                      ∏ x : Fin (k + 1), D.factors t₀ x.succ (y x) := by ring
                _ = 0 := by rw [hkill, mul_zero, zero_mul]
            rw [hterm0, zero_add]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Fin.prod_univ_succ (n := k + 1), Fin.prod_univ_succ (n := k + 1)]
            simp only [Fin.cons_zero, Fin.cons_succ]
            ring
          have hT'_val : ∀ y : Fin (k + 1) → Fin 2,
              T' y = wTensorD F (k + 1) y + if binWeight y = 0 then lam else 0 := by
            intro y
            simp only [T', wTensorD, binWeight_cons]
            have h01 : (0 : Fin 2) ≠ 1 := by decide
            simp only [h01, ↓reduceIte, zero_add, add_eq_left]
            by_cases hw : binWeight y = 0
            · simp [hw]
            · simp [hw]
          -- Invertible leg-0 shear eliminating `lam * b_1^{\otimes (k+1)}` over every field `F`:
          let A : ∀ j : Fin (k + 1), Fin 2 → Fin 2 → F := fun j y x =>
            if j = 0 then
              if y = 0 then (if x = 0 then 1 else -lam) else (if x = 1 then 1 else 0)
            else if y = x then 1 else 0
          have hres : TensorRestrictsTo T' (wTensorD F (k + 1)) := by
            refine ⟨A, ?_⟩
            funext y
            simp only [applyLinearMapsD]
            have hprod_zero_ne : ∀ x : Fin (k + 1) → Fin 2,
                (∃ j : Fin (k + 1), j ≠ 0 ∧ y j ≠ x j) →
                (∏ j : Fin (k + 1), A j (y j) (x j)) = 0 := by
              intro x ⟨j, hj0, hne⟩
              exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [A, hj0, hne])
            let y0 : Fin (k + 1) → Fin 2 := Function.update y 0 0
            let y1 : Fin (k + 1) → Fin 2 := Function.update y 0 1
            have hy01 : y0 ≠ y1 := by
              intro h
              have := congrFun h 0
              simp [y0, y1] at this
            have hsum_two :
                (∑ x : Fin (k + 1) → Fin 2, (∏ j : Fin (k + 1), A j (y j) (x j)) * T' x) =
                (∏ j : Fin (k + 1), A j (y j) (y0 j)) * T' y0 +
                (∏ j : Fin (k + 1), A j (y j) (y1 j)) * T' y1 := by
              rw [← Finset.sum_subset (s₁ := {y0, y1}) (Finset.subset_univ _)]
              · rw [Finset.sum_pair hy01]
              · intro x _ hxnot
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxnot
                have hdiff : ∃ j : Fin (k + 1), j ≠ 0 ∧ y j ≠ x j := by
                  by_contra hall
                  push Not at hall
                  rcases fin2_eq_zero_or_one (x 0) with hx0 | hx0
                  · apply hxnot.1
                    funext j
                    by_cases hj : j = 0
                    · subst hj; simp [y0, hx0]
                    · simp [y0, hj, hall j hj]
                  · apply hxnot.2
                    funext j
                    by_cases hj : j = 0
                    · subst hj; simp [y1, hx0]
                    · simp [y1, hj, hall j hj]
                rw [hprod_zero_ne x hdiff, zero_mul]
            rw [hsum_two]
            have hrest0 : (∏ j : Fin k, A j.succ (y j.succ) (y0 j.succ)) = 1 :=
              Finset.prod_eq_one fun j _ => by simp [A, y0]
            have hrest1 : (∏ j : Fin k, A j.succ (y j.succ) (y1 j.succ)) = 1 :=
              Finset.prod_eq_one fun j _ => by simp [A, y1]
            rw [Fin.prod_univ_succ, Fin.prod_univ_succ, hrest0, hrest1, mul_one, mul_one]
            rcases fin2_eq_zero_or_one (y 0) with hy0 | hy0
            · have hy_eq : Function.update y 0 0 = y := by
                funext j
                by_cases hj : j = 0
                · subst hj; simp [hy0]
                · simp [hj]
              simp only [A, hy0, y0, y1, Function.update_self, ↓reduceIte, one_mul]
              have h01 : (1 : Fin 2) ≠ 0 := by decide
              simp only [h01, ↓reduceIte]
              rw [hy_eq, hT'_val y, hT'_val (Function.update y 0 1)]
              have hw1 : binWeight (Function.update y 0 1) = binWeight y + 1 :=
                binWeight_update_one y 0 hy0
              have hw1_ne0 : binWeight y + 1 ≠ 0 := by omega
              simp only [wTensorD, hw1, hw1_ne0, ↓reduceIte, add_zero]
              by_cases hw : binWeight y = 0
              · simp [hw]
              · simp [hw]
            · have hy_eq : Function.update y 0 1 = y := by
                funext j
                by_cases hj : j = 0
                · subst hj; simp [hy0]
                · simp [hj]
              simp only [A, hy0, y0, y1, Function.update_self, ↓reduceIte]
              have h10 : (1 : Fin 2) ≠ 0 := by decide
              have h01 : (0 : Fin 2) ≠ 1 := by decide
              simp only [h10, h01, ↓reduceIte, zero_mul, zero_add, one_mul]
              rw [hy_eq, hT'_val y]
              have hw_ne0 : binWeight y ≠ 0 := by
                intro hz
                have := (binWeight_eq_zero_iff y).mp hz 0
                rw [hy0] at this; exact h10 this
              simp [hw_ne0]
          have hWk_rank : orderDTensorRank (wTensorD F (k + 1)) ≤ r' :=
            (orderDTensorRank_le_of_restricts hres).trans ((orderDTensorRank_le_iff T').mpr hT'_decomp)
          have hIH := orderDTensorRank_wTensorD_eq F (k := k + 1) (by omega)
          omega

/-- **Explicit Rank-2, Error-Degree-`(k - 1)` Degeneration of `W_k` (`wTensorD_hasBorderRankDegErr`):**
Over **every** commutative ring `F` and `1 ≤ k`,
`(b_1 + ε b_2)^{\otimes k} - b_1^{\otimes k} = ε W_k + ε^2 (⋯) + ⋯ + ε^k b_2^{\otimes k}`,
witnessing `HasBorderRankDegErrD (wTensorD F k) 2 1 (k - 1)` (`R^{k-1}(W_k) ≤ 2`). -/
theorem wTensorD_hasBorderRankDegErr (F : Type*) [CommRing F] {k : Nat} (hk : 1 ≤ k) :
    HasBorderRankDegErrD (wTensorD F k) 2 1 (k - 1) := by
  rw [hasBorderRankDegErrD_iff]
  let lastJ : Fin k := ⟨k - 1, by omega⟩
  let A : ∀ j : Fin k, Fin 2 → Fin 2 → Polynomial F := fun j y i =>
    if i = 0 then (if y = 0 then 1 else Polynomial.X)
    else (if y = 0 then (if j = lastJ then -1 else 1) else 0)
  let q : TensorD (Polynomial F) k (fun _ => Fin 2) :=
    fun y => if binWeight y = 0 then 0 else Polynomial.X ^ (binWeight y - 1)
  refine ⟨A, q, ?_, ?_, ?_⟩
  · intro y m hm
    simp only [q]
    split_ifs with hw
    · exact Polynomial.coeff_zero m
    · rw [Polynomial.coeff_X_pow]
      have hle : binWeight y ≤ k := by
        unfold binWeight
        exact (Finset.card_filter_le _ _).trans (by simp)
      have hne : m ≠ binWeight y - 1 := by omega
      simp [hne]
  · intro y
    simp only [q, wTensorD]
    by_cases hw0 : binWeight y = 0
    · simp [hw0]
    · simp only [hw0, ↓reduceIte, Polynomial.coeff_X_pow]
      by_cases hw1 : binWeight y = 1
      · simp [hw1]
      · have hne : 0 ≠ binWeight y - 1 := by omega
        simp [hw1, hne]
  · intro y
    rw [Fin.sum_univ_two]
    have hterm0 : (∏ j : Fin k, A j (y j) 0) = Polynomial.X ^ binWeight y := by
      have hfilt : (∏ j : Fin k, A j (y j) 0) =
          ∏ j : Fin k, if y j = 1 then (Polynomial.X : Polynomial F) else 1 := by
        refine Finset.prod_congr rfl fun j _ => ?_
        simp only [A, ↓reduceIte]
        rcases fin2_eq_zero_or_one (y j) with hyj | hyj <;> simp [hyj]
      rw [hfilt, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      rfl
    have hterm1 : (∏ j : Fin k, A j (y j) 1) = if binWeight y = 0 then -1 else 0 := by
      by_cases hw0 : binWeight y = 0
      · simp only [hw0, ↓reduceIte]
        have hall0 := (binWeight_eq_zero_iff y).mp hw0
        rw [← Finset.mul_prod_erase Finset.univ (fun j => A j (y j) 1) (Finset.mem_univ lastJ)]
        have hlast : A lastJ (y lastJ) 1 = -1 := by simp [A, hall0 lastJ]
        have hrest : (∏ j ∈ Finset.univ.erase lastJ, A j (y j) 1) = 1 :=
          Finset.prod_eq_one fun j hj => by simp [A, hall0 j, (Finset.mem_erase.mp hj).1]
        rw [hlast, hrest, mul_one]
      · simp only [hw0, ↓reduceIte]
        have hex1 : ∃ j : Fin k, y j = 1 := by
          by_contra hall
          push Not at hall
          apply hw0
          exact (binWeight_eq_zero_iff y).mpr fun j => by
            rcases fin2_eq_zero_or_one (y j) with hyj | hyj
            · exact hyj
            · exact absurd hyj (hall j)
        obtain ⟨j₁, hj₁⟩ := hex1
        exact Finset.prod_eq_zero (Finset.mem_univ j₁) (by simp [A, hj₁])
    rw [hterm0, hterm1]
    simp only [q, pow_one]
    by_cases hw0 : binWeight y = 0
    · simp [hw0]
    · simp only [hw0, ↓reduceIte, add_zero]
      rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hw0)]

/-- Error-degree border rank upper bound `borderRankErrD (wTensorD F k) (k - 1) ≤ 2` and
`borderRankD (wTensorD F k) ≤ 2` for `1 ≤ k`. -/
theorem borderRank_wTensorD_le_two (F : Type*) [CommRing F] {k : Nat} (hk : 1 ≤ k) :
    borderRankErrD (wTensorD F k) (k - 1) ≤ 2 ∧ borderRankD (wTensorD F k) ≤ 2 :=
  ⟨(borderRankErrD_le_iff hk _).mpr ⟨1, wTensorD_hasBorderRankDegErr F hk⟩,
   (borderRankD_le_iff hk _).mpr ⟨1, k - 1, wTensorD_hasBorderRankDegErr F hk⟩⟩

/-- **CJZ '18 Proposition 13 (General Power Bound & Infinite-Field Strict Non-Multiplicativity):**
For any `k ≥ 3`:
1. Over any field `F` with `n * (k - 1) + 1` distinct nonzero elements (`1 ≤ n`),
   `R(W_k^{\otimes n}) ≤ (n * (k - 1) + 1) * 2^n`.
2. Over any infinite field `[Infinite F]`, there exists `n ≥ 1` with
   `R(W_k^{\otimes n}) < R(W_k)^n = k^n`. -/
theorem cjz18_prop_13_power_bound (F : Type*) [Field F] {k n : Nat} (hk : 3 ≤ k) (hn : 1 ≤ n)
    (hF : HasDistinctNonzeroPoints F (n * (k - 1) + 1)) :
    orderDTensorRank (outerPowD (wTensorD F k) n) ≤ (n * (k - 1) + 1) * 2 ^ n :=
  cjz18_cor_11_part1_of_witness (by omega) hn (wTensorD_hasBorderRankDegErr F (by omega)) hF

/-- Infinite-field strict non-multiplicativity for every `W_k` (`k ≥ 3`, CJZ '18 Proposition 13). -/
theorem cjz18_prop_13 (F : Type*) [Field F] [Infinite F] {k : Nat} (hk : 3 ≤ k) :
    ∃ n : Nat, 1 ≤ n ∧
      orderDTensorRank (outerPowD (wTensorD F k) n) < (orderDTensorRank (wTensorD F k)) ^ n := by
  have hlt : borderRankD (wTensorD F k) < orderDTensorRank (wTensorD F k) := by
    rw [orderDTensorRank_wTensorD_eq F (by omega)]
    exact lt_of_le_of_lt (borderRank_wTensorD_le_two F (by omega)).2 (by omega)
  exact cjz18_cor_12_part3 (by omega) hlt

/-- **CJZ '18 Proposition 13 Concrete Witness 1 (`W_3^{\otimes 7}: 1920 < 2187`):**
Over every field `F` with `15` distinct nonzero elements (i.e., `|F| ≥ 16`, or any `[Infinite F]`),
`R(W_3^{\otimes 7}) ≤ 1920 < 2187 = R(W_3)^7`. -/
theorem cjz18_prop_13_w3_pow7 (F : Type*) [Field F] (hF : HasDistinctNonzeroPoints F 15) :
    orderDTensorRank (outerPowD (wTensorD F 3) 7) ≤ 1920 ∧
    1920 < 2187 ∧
    (orderDTensorRank (wTensorD F 3)) ^ 7 = 2187 ∧
    orderDTensorRank (outerPowD (wTensorD F 3) 7) < (orderDTensorRank (wTensorD F 3)) ^ 7 := by
  have hub : orderDTensorRank (outerPowD (wTensorD F 3) 7) ≤ 1920 := by
    simpa using cjz18_prop_13_power_bound F (k := 3) (n := 7) (by decide) (by decide) hF
  have hr : (orderDTensorRank (wTensorD F 3)) ^ 7 = 2187 := by
    rw [orderDTensorRank_wTensorD_eq F (by decide)]; norm_num
  exact ⟨hub, by decide, hr, by omega⟩

/-- **CJZ '18 Proposition 13 Concrete Witness 2 (`W_8 \otimes W_8: 60 < 64`):**
Over every field `F` with `15` distinct nonzero elements (i.e., `|F| ≥ 16`, or any `[Infinite F]`),
`R(W_8 \otimes W_8) ≤ 60 < 64 = R(W_8) * R(W_8)` (and hence `R(W_8 ⊠ W_8) ≤ 60 < 64`). -/
theorem cjz18_prop_13_w8_sq (F : Type*) [Field F] (hF : HasDistinctNonzeroPoints F 15) :
    orderDTensorRank (outerTensorD (wTensorD F 8) (wTensorD F 8)) ≤ 60 ∧
    60 < 64 ∧
    orderDTensorRank (wTensorD F 8) * orderDTensorRank (wTensorD F 8) = 64 ∧
    orderDTensorRank (outerTensorD (wTensorD F 8) (wTensorD F 8)) <
      orderDTensorRank (wTensorD F 8) * orderDTensorRank (wTensorD F 8) ∧
    orderDTensorRank (kronTensorD (wTensorD F 8) (wTensorD F 8)) ≤ 60 := by
  have hub : orderDTensorRank (outerTensorD (wTensorD F 8) (wTensorD F 8)) ≤ 60 := by
    simpa using cjz18_cor_11_square (by decide : 1 ≤ 8)
      (wTensorD_hasBorderRankDegErr F (k := 8) (by decide)) hF
  have hr : orderDTensorRank (wTensorD F 8) * orderDTensorRank (wTensorD F 8) = 64 := by
    rw [orderDTensorRank_wTensorD_eq F (by decide)]
  have hkron : orderDTensorRank (kronTensorD (wTensorD F 8) (wTensorD F 8)) ≤ 60 :=
    (orderDTensorRank_kron_le_outer _ _).trans hub
  exact ⟨hub, by decide, hr, by omega, hkron⟩

/-! ## Section 2: Proposition 14 (`R(W_3 ⊗ W_3) ≤ 8 < 9`) Over `ℚ(√2)` and `𝔽₇` -/

/-- Helper rank-2 identity from CJZ '18 Proposition 14: whenever `(2 : F) ≠ 0` and `r ≠ 0`,
`W_3 + r^2 · b_2^{\otimes 3} = (2 r)^{-1} ((b_1 + r b_2)^{\otimes 3} - (b_1 - r b_2)^{\otimes 3})`
has tensor rank at most `2`. -/
theorem w3_add_sq_allOne_rank_le_two {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {r : F} (hr : r ≠ 0) :
    HasTensorDDecomp (fun x => wTensorD F 3 x + r ^ 2 * allOneTensorD F 3 x) 2 := by
  let c : F := (2 * r)⁻¹
  refine ⟨⟨fun i => if i = 0 then c else -c,
    fun i _ a => if i = 0 then (if a = 0 then 1 else r) else (if a = 0 then 1 else -r),
    fun x => ?_⟩⟩
  rw [Fin.sum_univ_two]
  simp only [↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff]
  rw [Fin.prod_univ_three, Fin.prod_univ_three]
  have h2r : (2 : F) * r ≠ 0 := mul_ne_zero h2 hr
  have hwt : binWeight x = (if x 0 = 1 then 1 else 0) +
      ((if x 1 = 1 then 1 else 0) + (if x 2 = 1 then 1 else 0)) := by
    unfold binWeight
    rw [Finset.card_filter, Fin.sum_univ_three]
    omega
  have hall : (∀ i : Fin 3, x i = 1) ↔ x 0 = 1 ∧ x 1 = 1 ∧ x 2 = 1 :=
    ⟨fun h => ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2'⟩ i => by fin_cases i <;> assumption⟩
  simp only [wTensorD, allOneTensorD, hwt, hall]
  rcases fin2_eq_zero_or_one (x 0) with h0 | h0 <;>
    rcases fin2_eq_zero_or_one (x 1) with h1 | h1 <;>
    rcases fin2_eq_zero_or_one (x 2) with h2' | h2' <;>
    simp [h0, h1, h2', c] <;> field_simp [h2r] <;> ring

/-- **CJZ '18 Proposition 14 (`cjz18_prop_14`):**
Over **every** field `F` with `(2 : F) ≠ 0` and `∃ s : F, s ^ 2 = 2`,
`R(W_3 \otimes W_3) ≤ 8 < 9 = R(W_3) * R(W_3)` (and hence `R(W_3 ⊠ W_3) ≤ 8 < 9`). -/
theorem cjz18_prop_14 {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (hs : ∃ s : F, s ^ 2 = 2) :
    orderDTensorRank (outerTensorD (wTensorD F 3) (wTensorD F 3)) ≤ 8 ∧
    8 < 9 ∧
    orderDTensorRank (wTensorD F 3) = 3 ∧
    orderDTensorRank (outerTensorD (wTensorD F 3) (wTensorD F 3)) <
      orderDTensorRank (wTensorD F 3) * orderDTensorRank (wTensorD F 3) ∧
    orderDTensorRank (kronTensorD (wTensorD F 3) (wTensorD F 3)) ≤ 8 := by
  obtain ⟨s, hs2⟩ := hs
  have hs0 : s ≠ 0 := fun h => h2 (by rw [← hs2, h]; norm_num)
  let E : TensorD F 3 (fun _ => Fin 2) := allOneTensorD F 3
  let A : TensorD F 3 (fun _ => Fin 2) := fun x => wTensorD F 3 x + 1 ^ 2 * E x
  let B : TensorD F 3 (fun _ => Fin 2) := fun x => wTensorD F 3 x + (s⁻¹) ^ 2 * E x
  have hA : HasTensorDDecomp A 2 := w3_add_sq_allOne_rank_le_two h2 one_ne_zero
  have hB : HasTensorDDecomp B 2 := w3_add_sq_allOne_rank_le_two h2 (inv_ne_zero hs0)
  have hE : HasTensorDDecomp E 1 := hasTensorDDecomp_allOneTensorD F 3
  have hs_inv_sq : (s⁻¹) ^ 2 = (2 : F)⁻¹ := by
    rw [inv_pow, hs2]
  have hident : outerTensorD (wTensorD F 3) (wTensorD F 3) =
      fun x => outerTensorD A A x +
        (((-1 : F) * outerTensorD B E x) + ((-1 : F) * outerTensorD E B x)) := by
    funext x
    simp only [outerTensorD, A, B, hs_inv_sq, one_pow, one_mul]
    have hhalf : (1 : F) - (2 : F)⁻¹ - (2 : F)⁻¹ = 0 := by field_simp [h2]; ring
    calc wTensorD F 3 (splitLeft x) * wTensorD F 3 (splitRight x)
        = wTensorD F 3 (splitLeft x) * wTensorD F 3 (splitRight x) +
            ((1 : F) - (2 : F)⁻¹ - (2 : F)⁻¹) * (E (splitLeft x) * E (splitRight x)) := by
          rw [hhalf, zero_mul, add_zero]
      _ = (wTensorD F 3 (splitLeft x) + E (splitLeft x)) *
            (wTensorD F 3 (splitRight x) + E (splitRight x)) +
          ((-1 : F) * ((wTensorD F 3 (splitLeft x) + (2 : F)⁻¹ * E (splitLeft x)) * E (splitRight x)) +
           (-1 : F) * (E (splitLeft x) * (wTensorD F 3 (splitRight x) + (2 : F)⁻¹ * E (splitRight x)))) := by
          ring
  have hub : orderDTensorRank (outerTensorD (wTensorD F 3) (wTensorD F 3)) ≤ 8 := by
    rw [hident]
    have h1 := orderDTensorRank_add_le (outerTensorD A A)
      (fun x => (-1 : F) * outerTensorD B E x + (-1 : F) * outerTensorD E B x)
    have h2' := orderDTensorRank_add_le
      (fun x => (-1 : F) * outerTensorD B E x) (fun x => (-1 : F) * outerTensorD E B x)
    have hAA : orderDTensorRank (outerTensorD A A) ≤ 4 :=
      (orderDTensorRank_le_iff _).mpr (hasTensorDDecomp_outer hA hA)
    have hBE : orderDTensorRank (fun x => (-1 : F) * outerTensorD B E x) ≤ 2 :=
      (orderDTensorRank_smul_le (-1 : F) (outerTensorD B E)).trans
        ((orderDTensorRank_le_iff _).mpr (hasTensorDDecomp_outer hB hE))
    have hEB : orderDTensorRank (fun x => (-1 : F) * outerTensorD E B x) ≤ 2 :=
      (orderDTensorRank_smul_le (-1 : F) (outerTensorD E B)).trans
        ((orderDTensorRank_le_iff _).mpr (hasTensorDDecomp_outer hE hB))
    omega
  have hr : orderDTensorRank (wTensorD F 3) = 3 := orderDTensorRank_wTensorD_eq F (by decide)
  have hkron : orderDTensorRank (kronTensorD (wTensorD F 3) (wTensorD F 3)) ≤ 8 :=
    (orderDTensorRank_kron_le_outer _ _).trans hub
  exact ⟨hub, by decide, hr, by rw [hr]; omega, hkron⟩

/-- Explicit quadratic field `ℚ(√2)`: elements `re + im * √2` with `re, im : ℚ`. -/
@[ext]
structure RatSqrt2 where
  -- Rational component `a` of `a + b√2`.
  re : ℚ
  -- Radical component `b` of `a + b√2`.
  im : ℚ
  deriving DecidableEq

namespace RatSqrt2

/-- Zero element `0 : ℚ(√2)`. -/
instance : Zero RatSqrt2 := ⟨⟨0, 0⟩⟩

/-- Unit element `1 : ℚ(√2)`. -/
instance : One RatSqrt2 := ⟨⟨1, 0⟩⟩

/-- Canonical square root of `2` in `RatSqrt2`: `√2 = 0 + 1·√2`. -/
def sqrt2 : RatSqrt2 := ⟨0, 1⟩

/-- Addition in `RatSqrt2`. -/
instance : Add RatSqrt2 := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩

/-- Negation in `RatSqrt2`. -/
instance : Neg RatSqrt2 := ⟨fun x => ⟨-x.re, -x.im⟩⟩

/-- Subtraction in `RatSqrt2`. -/
instance : Sub RatSqrt2 := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩

/-- Multiplication in `RatSqrt2`: `(a + b√2)(c + d√2) = (ac + 2bd) + (ad + bc)√2`. -/
instance : Mul RatSqrt2 :=
  ⟨fun x y => ⟨x.re * y.re + 2 * x.im * y.im, x.re * y.im + x.im * y.re⟩⟩

/-- Field norm `N(a + b√2) = a^2 - 2 b^2` in `ℚ`. -/
def normSq (x : RatSqrt2) : ℚ := x.re ^ 2 - 2 * x.im ^ 2

/-- Rational part of `0 : RatSqrt2`. -/
@[simp] theorem zero_re : (0 : RatSqrt2).re = 0 := rfl

/-- Radical part of `0 : RatSqrt2`. -/
@[simp] theorem zero_im : (0 : RatSqrt2).im = 0 := rfl

/-- Rational part of `1 : RatSqrt2`. -/
@[simp] theorem one_re : (1 : RatSqrt2).re = 1 := rfl

/-- Radical part of `1 : RatSqrt2`. -/
@[simp] theorem one_im : (1 : RatSqrt2).im = 0 := rfl

/-- Rational part of `sqrt2`. -/
@[simp] theorem sqrt2_re : sqrt2.re = 0 := rfl

/-- Radical part of `sqrt2`. -/
@[simp] theorem sqrt2_im : sqrt2.im = 1 := rfl

/-- Rational part of addition in `RatSqrt2`. -/
@[simp] theorem add_re (x y : RatSqrt2) : (x + y).re = x.re + y.re := rfl

/-- Radical part of addition in `RatSqrt2`. -/
@[simp] theorem add_im (x y : RatSqrt2) : (x + y).im = x.im + y.im := rfl

/-- Rational part of negation in `RatSqrt2`. -/
@[simp] theorem neg_re (x : RatSqrt2) : (-x).re = -x.re := rfl

/-- Radical part of negation in `RatSqrt2`. -/
@[simp] theorem neg_im (x : RatSqrt2) : (-x).im = -x.im := rfl

/-- Rational part of subtraction in `RatSqrt2`. -/
@[simp] theorem sub_re (x y : RatSqrt2) : (x - y).re = x.re - y.re := rfl

/-- Radical part of subtraction in `RatSqrt2`. -/
@[simp] theorem sub_im (x y : RatSqrt2) : (x - y).im = x.im - y.im := rfl

/-- Rational part of multiplication in `RatSqrt2`. -/
@[simp] theorem mul_re (x y : RatSqrt2) : (x * y).re = x.re * y.re + 2 * x.im * y.im := rfl

/-- Radical part of multiplication in `RatSqrt2`. -/
@[simp] theorem mul_im (x y : RatSqrt2) : (x * y).im = x.re * y.im + x.im * y.re := rfl

/-- Natural-number scalar multiplication on `RatSqrt2`. -/
instance : SMul ℕ RatSqrt2 := ⟨fun n x => ⟨(n : ℚ) * x.re, (n : ℚ) * x.im⟩⟩

/-- Integer scalar multiplication on `RatSqrt2`. -/
instance : SMul ℤ RatSqrt2 := ⟨fun n x => ⟨(n : ℚ) * x.re, (n : ℚ) * x.im⟩⟩

private theorem nsmul_re' (n : ℕ) (x : RatSqrt2) : (n • x).re = (n : ℚ) * x.re := rfl
private theorem nsmul_im' (n : ℕ) (x : RatSqrt2) : (n • x).im = (n : ℚ) * x.im := rfl
private theorem zsmul_re' (n : ℤ) (x : RatSqrt2) : (n • x).re = (n : ℚ) * x.re := rfl
private theorem zsmul_im' (n : ℤ) (x : RatSqrt2) : (n • x).im = (n : ℚ) * x.im := rfl

/-- Commutative ring structure on `RatSqrt2`. -/
instance : CommRing RatSqrt2 where
  add := (· + ·)
  add_assoc := fun x y z => by ext <;> simp <;> ring
  zero := 0
  zero_add := fun x => by ext <;> simp
  add_zero := fun x => by ext <;> simp
  nsmul := (· • ·)
  nsmul_zero := fun x => by ext <;> simp [nsmul_re', nsmul_im']
  nsmul_succ := fun n x => by
    ext
    · simp only [nsmul_re', add_re]; push_cast; ring
    · simp only [nsmul_im', add_im]; push_cast; ring
  neg := (- ·)
  sub := (· - ·)
  sub_eq_add_neg := fun x y => by ext <;> simp <;> ring
  zsmul := (· • ·)
  zsmul_zero' := fun x => by ext <;> simp [zsmul_re', zsmul_im']
  zsmul_succ' := fun n x => by
    ext
    · simp only [zsmul_re', add_re]; push_cast; ring
    · simp only [zsmul_im', add_im]; push_cast; ring
  zsmul_neg' := fun n x => by
    ext
    · simp only [zsmul_re', neg_re]; push_cast; ring
    · simp only [zsmul_im', neg_im]; push_cast; ring
  neg_add_cancel := fun x => by ext <;> simp
  add_comm := fun x y => by ext <;> simp <;> ring
  mul := (· * ·)
  left_distrib := fun x y z => by ext <;> simp <;> ring
  right_distrib := fun x y z => by ext <;> simp <;> ring
  zero_mul := fun x => by ext <;> simp
  mul_zero := fun x => by ext <;> simp
  mul_assoc := fun x y z => by ext <;> simp <;> ring
  one := 1
  one_mul := fun x => by ext <;> simp
  mul_one := fun x => by ext <;> simp
  natCast := fun n => ⟨(n : ℚ), 0⟩
  natCast_zero := by ext <;> simp
  natCast_succ := fun n => by
    ext
    · change ((n + 1 : ℕ) : ℚ) = (n : ℚ) + 1; push_cast; ring
    · change (0 : ℚ) = 0 + 0; ring
  intCast := fun n => ⟨(n : ℚ), 0⟩
  intCast_ofNat := fun _ => by ext <;> rfl
  intCast_negSucc := fun n => by
    ext
    · change ((Int.negSucc n : ℤ) : ℚ) = -((n + 1 : ℕ) : ℚ); push_cast; ring
    · change (0 : ℚ) = -0; ring
  mul_comm := fun x y => by ext <;> simp <;> ring

/-- Rational part of a natural-number cast into `RatSqrt2`. -/
@[simp] theorem natCast_re (n : ℕ) : ((n : RatSqrt2)).re = (n : ℚ) := rfl

/-- Radical part of a natural-number cast into `RatSqrt2`. -/
@[simp] theorem natCast_im (n : ℕ) : ((n : RatSqrt2)).im = 0 := rfl

/-- Rational part of an integer cast into `RatSqrt2`. -/
@[simp] theorem intCast_re (n : ℤ) : ((n : RatSqrt2)).re = (n : ℚ) := rfl

/-- Radical part of an integer cast into `RatSqrt2`. -/
@[simp] theorem intCast_im (n : ℤ) : ((n : RatSqrt2)).im = 0 := rfl

/-- Infinite-descent proof that `u^2 = 2 * v^2` has only the trivial natural-number solution. -/
private theorem nat_sq_eq_two_mul_sq_zero {u v : ℕ} (h : u ^ 2 = 2 * v ^ 2) : u = 0 ∧ v = 0 := by
  induction u using Nat.strong_induction_on generalizing v with
  | h u ih =>
      by_cases hu : u = 0
      · subst hu
        have hv : v ^ 2 = 0 := by omega
        exact ⟨rfl, eq_zero_of_pow_eq_zero hv⟩
      · have hp2 : Nat.Prime 2 := by decide
        have h2u : 2 ∣ u := hp2.dvd_of_dvd_pow ⟨v ^ 2, h⟩
        obtain ⟨u', rfl⟩ := h2u
        have h2v_eq : v ^ 2 = 2 * u' ^ 2 := by
          have h4 : 4 * u' ^ 2 = 2 * v ^ 2 := by linarith [show (2 * u') ^ 2 = 4 * u' ^ 2 by ring]
          omega
        have h2v : 2 ∣ v := hp2.dvd_of_dvd_pow ⟨u' ^ 2, h2v_eq⟩
        obtain ⟨v', rfl⟩ := h2v
        have hlt : u' < 2 * u' := by omega
        have hnext : u' ^ 2 = 2 * v' ^ 2 := by
          have h4 : 4 * v' ^ 2 = 2 * u' ^ 2 := by
            linarith [show (2 * v') ^ 2 = 4 * v' ^ 2 by ring]
          omega
        obtain ⟨hu', hv'⟩ := ih u' hlt hnext
        exact ⟨by omega, by omega⟩

/-- The field norm `x.re ^ 2 - 2 * x.im ^ 2` vanishes iff `x = 0`. -/
theorem normSq_eq_zero_iff (x : RatSqrt2) : x.normSq = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hsq : x.re ^ 2 = 2 * x.im ^ 2 := sub_eq_zero.mp h
    have hden : (x.re.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.re.den_nz
    have hden2 : (x.im.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.im.den_nz
    have hnum_eq : (x.re.num * (x.im.den : ℤ)) ^ 2 = 2 * (x.im.num * (x.re.den : ℤ)) ^ 2 := by
      have hq : ((x.re.num * (x.im.den : ℤ) : ℤ) : ℚ) ^ 2 =
          2 * ((x.im.num * (x.re.den : ℤ) : ℤ) : ℚ) ^ 2 := by
        have hre : x.re = (x.re.num : ℚ) / (x.re.den : ℚ) := (Rat.num_div_den x.re).symm
        have him : x.im = (x.im.num : ℚ) / (x.im.den : ℚ) := (Rat.num_div_den x.im).symm
        push_cast
        rw [hre, him] at hsq
        field_simp [hden, hden2] at hsq
        linarith
      exact_mod_cast hq
    have hnat : (x.re.num * (x.im.den : ℤ)).natAbs ^ 2 =
        2 * (x.im.num * (x.re.den : ℤ)).natAbs ^ 2 := by
      have hz : (((x.re.num * (x.im.den : ℤ)).natAbs : ℤ) ^ 2) =
          2 * (((x.im.num * (x.re.den : ℤ)).natAbs : ℤ) ^ 2) := by
        simp only [Int.natAbs_sq]; exact hnum_eq
      exact_mod_cast hz
    obtain ⟨h1, h2⟩ := nat_sq_eq_two_mul_sq_zero hnat
    have hre0 : x.re = 0 :=
      Rat.num_eq_zero.mp ((mul_eq_zero.mp (Int.natAbs_eq_zero.mp h1)).resolve_right
        (by exact_mod_cast x.im.den_nz))
    have him0 : x.im = 0 :=
      Rat.num_eq_zero.mp ((mul_eq_zero.mp (Int.natAbs_eq_zero.mp h2)).resolve_right
        (by exact_mod_cast x.re.den_nz))
    ext <;> simp [hre0, him0]
  · rintro rfl; simp [normSq]

/-- Multiplicative inverse in `RatSqrt2`. -/
instance : Inv RatSqrt2 :=
  ⟨fun x => if x = 0 then 0 else ⟨x.re / x.normSq, -x.im / x.normSq⟩⟩

private theorem inv_re' (x : RatSqrt2) : (x⁻¹).re = if x = 0 then 0 else x.re / x.normSq := by
  change (if x = 0 then (0 : RatSqrt2) else ⟨x.re / x.normSq, -x.im / x.normSq⟩).re = _
  split_ifs <;> rfl

private theorem inv_im' (x : RatSqrt2) : (x⁻¹).im = if x = 0 then 0 else -x.im / x.normSq := by
  change (if x = 0 then (0 : RatSqrt2) else ⟨x.re / x.normSq, -x.im / x.normSq⟩).im = _
  split_ifs <;> rfl

/-- Field structure on `RatSqrt2` (`ℚ(√2)`). -/
instance : Field RatSqrt2 where
  inv := Inv.inv
  exists_pair_ne := ⟨0, 1, by decide⟩
  mul_inv_cancel := fun x hx => by
    have hnorm : x.normSq ≠ 0 := mt x.normSq_eq_zero_iff.mp hx
    ext
    · rw [mul_re, inv_re', inv_im']
      split_ifs
      · contradiction
      · dsimp [normSq] at hnorm ⊢; field_simp [hnorm]; ring
    · rw [mul_im, inv_re', inv_im']
      split_ifs
      · contradiction
      · dsimp [normSq] at hnorm ⊢; field_simp [hnorm]; ring
  inv_zero := by change (if (0 : RatSqrt2) = 0 then 0 else _) = 0; simp
  nnqsmul := _
  qsmul := _
  ratCast := fun q => ⟨q, 0⟩
  ratCast_def := fun q => by
    have hden_ne : ((q.den : ℕ) : RatSqrt2) ≠ 0 := fun h =>
      (Nat.cast_ne_zero.mpr q.den_nz) (congrArg RatSqrt2.re h)
    have hden_q : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    change (⟨q, 0⟩ : RatSqrt2) = (q.num : RatSqrt2) * (((q.den : ℕ) : RatSqrt2)⁻¹)
    ext
    · rw [mul_re, inv_re', inv_im']
      split_ifs
      · contradiction
      · simp only [normSq, natCast_re, natCast_im, intCast_re, intCast_im, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero, neg_zero,
          zero_div, add_zero]
        field_simp [hden_q]
        exact Rat.mul_den_eq_num q
    · rw [mul_im, inv_re', inv_im']
      split_ifs <;> simp
  nnratCast := fun q => ⟨(q : ℚ), 0⟩
  nnratCast_def := fun q => by
    have hden_ne : ((q.den : ℕ) : RatSqrt2) ≠ 0 := fun h =>
      (Nat.cast_ne_zero.mpr q.den_ne_zero) (congrArg RatSqrt2.re h)
    have hden_q : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
    change (⟨(q : ℚ), 0⟩ : RatSqrt2) = (q.num : RatSqrt2) * (((q.den : ℕ) : RatSqrt2)⁻¹)
    ext
    · rw [mul_re, inv_re', inv_im']
      split_ifs
      · contradiction
      · simp only [normSq, natCast_re, natCast_im, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, mul_zero, sub_zero, neg_zero, zero_div, add_zero]
        field_simp [hden_q]
        have hm := Rat.mul_den_eq_num (q : ℚ)
        simpa only [NNRat.num_coe, NNRat.den_coe, Int.cast_natCast] using hm
    · rw [mul_im, inv_re', inv_im']
      split_ifs <;> simp

/-- Fundamental algebraic relation `sqrt2 ^ 2 = 2` in `RatSqrt2`. -/
theorem sqrt2_sq : sqrt2 ^ 2 = (2 : RatSqrt2) := by
  rw [sq]
  have h2 : (2 : RatSqrt2) = ⟨2, 0⟩ := by
    calc (2 : RatSqrt2) = 1 + 1 := by ring
      _ = ⟨2, 0⟩ := by
        ext
        · simp; norm_num
        · simp
  rw [h2]
  ext <;> simp

/-- `(2 : RatSqrt2) ≠ 0`. -/
theorem two_ne_zero : (2 : RatSqrt2) ≠ 0 := by
  intro h
  have h2 : (2 : RatSqrt2) = ⟨2, 0⟩ := by
    calc (2 : RatSqrt2) = 1 + 1 := by ring
      _ = ⟨2, 0⟩ := by
        ext
        · simp; norm_num
        · simp
  rw [h2] at h
  have hre := congrArg RatSqrt2.re h
  norm_num at hre

end RatSqrt2

/-- **CJZ '18 Proposition 14 Constructive Instantiation Over `ℚ(√2)` (`cjz18_prop_14_ratSqrt2`):**
`R(W_3 \otimes W_3) ≤ 8 < 9 = R(W_3)^2` over `RatSqrt2`. -/
theorem cjz18_prop_14_ratSqrt2 :
    orderDTensorRank (outerTensorD (wTensorD RatSqrt2 3) (wTensorD RatSqrt2 3)) ≤ 8 ∧
    8 < 9 ∧
    orderDTensorRank (wTensorD RatSqrt2 3) = 3 ∧
    orderDTensorRank (outerTensorD (wTensorD RatSqrt2 3) (wTensorD RatSqrt2 3)) <
      orderDTensorRank (wTensorD RatSqrt2 3) * orderDTensorRank (wTensorD RatSqrt2 3) ∧
    orderDTensorRank (kronTensorD (wTensorD RatSqrt2 3) (wTensorD RatSqrt2 3)) ≤ 8 :=
  cjz18_prop_14 RatSqrt2.two_ne_zero ⟨RatSqrt2.sqrt2, RatSqrt2.sqrt2_sq⟩

/-- **CJZ '18 Proposition 14 Constructive Instantiation Over `𝔽₇ = ZMod 7` (`cjz18_prop_14_zmod7`):**
Using `3^2 = 2` in `ZMod 7`, proves `R(W_3 \otimes W_3) ≤ 8 < 9 = R(W_3)^2` over the finite field
of order `7`. -/
theorem cjz18_prop_14_zmod7 :
    orderDTensorRank (outerTensorD (wTensorD (ZMod 7) 3) (wTensorD (ZMod 7) 3)) ≤ 8 ∧
    8 < 9 ∧
    orderDTensorRank (wTensorD (ZMod 7) 3) = 3 ∧
    orderDTensorRank (outerTensorD (wTensorD (ZMod 7) 3) (wTensorD (ZMod 7) 3)) <
      orderDTensorRank (wTensorD (ZMod 7) 3) * orderDTensorRank (wTensorD (ZMod 7) 3) ∧
    orderDTensorRank (kronTensorD (wTensorD (ZMod 7) 3) (wTensorD (ZMod 7) 3)) ≤ 8 := by
  have h2 : (2 : ZMod 7) ≠ 0 := by decide
  have h3 : (3 : ZMod 7) ^ 2 = 2 := by decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact cjz18_prop_14 h2 ⟨(3 : ZMod 7), h3⟩

/-! ## Section 3: Strassen Tensor Family `Str_q^k`, Exact Rank `2q`, & Proposition 17 -/

/-- **Strassen Tensor `Str_q^k ∈ (F^{q+1})^{\otimes k}` (`strassenTensorD`):**
For `3 ≤ k` and `q : Nat`,
`Str_q^k = ∑_{i=1}^q (b_i ⊗ b_i ⊗ b_0 + b_0 ⊗ b_i ⊗ b_i) ⊗ b_0^{\otimes (k - 3)}`,
where `0 : Fin (q + 1)` corresponds to `b_1` and `i.succ` corresponds to `b_{i + 2}`. -/
def strassenTensorD (F : Type*) [CommSemiring F] (k q : Nat) (hk : 3 ≤ k) :
    TensorD F k (fun _ => Fin (q + 1)) :=
  fun x =>
    if (∀ j : Fin k, 3 ≤ j.1 → x j = 0) then
      (if x ⟨0, by omega⟩ ≠ 0 ∧ x ⟨0, by omega⟩ = x ⟨1, by omega⟩ ∧ x ⟨2, by omega⟩ = 0
        then (1 : F) else 0) +
      (if x ⟨0, by omega⟩ = 0 ∧ x ⟨1, by omega⟩ ≠ 0 ∧ x ⟨1, by omega⟩ = x ⟨2, by omega⟩
        then (1 : F) else 0)
    else 0

/-- 3-tensor core of Strassen's tensor `Str_q^3 : Tensor3 F (q + 1) (q + 1) (q + 1)`. -/
def strassenTensor3 (F : Type*) [CommSemiring F] (q : Nat) :
    Tensor3 F (q + 1) (q + 1) (q + 1) :=
  fun i j k =>
    (if i ≠ 0 ∧ i = j ∧ k = 0 then (1 : F) else 0) +
    (if i = 0 ∧ j ≠ 0 ∧ j = k then (1 : F) else 0)

/-- Upper bound `orderDTensorRank (strassenTensorD F k q hk) ≤ 2 * q` over every commutative
semiring `F`. -/
theorem orderDTensorRank_strassenTensorD_le (F : Type*) [CommSemiring F] {k : Nat} (hk : 3 ≤ k)
    (q : Nat) :
    orderDTensorRank (strassenTensorD F k q hk) ≤ 2 * q := by
  rw [orderDTensorRank_le_iff]
  let e : Fin q ⊕ Fin q ≃ Fin (2 * q) :=
    (Equiv.sumCongr (Equiv.refl (Fin q)) (Equiv.refl (Fin q))).trans
      (finSumFinEquiv.trans (finCongr (by ring)))
  let vecA : Fin q → ∀ j : Fin k, Fin (q + 1) → F := fun i j a =>
    if j.1 = 0 ∨ j.1 = 1 then (if a = i.succ then 1 else 0) else (if a = 0 then 1 else 0)
  let vecB : Fin q → ∀ j : Fin k, Fin (q + 1) → F := fun i j a =>
    if j.1 = 1 ∨ j.1 = 2 then (if a = i.succ then 1 else 0) else (if a = 0 then 1 else 0)
  refine ⟨⟨fun _ => 1, fun t => Sum.elim vecA vecB (e.symm t), fun x => ?_⟩⟩
  simp only [one_mul]
  rw [Equiv.sum_comp e.symm (fun s : Fin q ⊕ Fin q => ∏ j : Fin k, Sum.elim vecA vecB s j (x j)),
    Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  have hA : (∑ i : Fin q, ∏ j : Fin k, vecA i j (x j)) =
      if (∀ j : Fin k, 3 ≤ j.1 → x j = 0) then
        if x ⟨0, by omega⟩ ≠ 0 ∧ x ⟨0, by omega⟩ = x ⟨1, by omega⟩ ∧ x ⟨2, by omega⟩ = 0
          then (1 : F) else 0
      else 0 := by
    by_cases hcond : (∀ j : Fin k, 3 ≤ j.1 → x j = 0) ∧
        x ⟨0, by omega⟩ ≠ 0 ∧ x ⟨0, by omega⟩ = x ⟨1, by omega⟩ ∧ x ⟨2, by omega⟩ = 0
    · obtain ⟨htail, h0ne, h01, h20⟩ := hcond
      have hR : (if (∀ j : Fin k, 3 ≤ j.1 → x j = 0) then
            if x ⟨0, by omega⟩ ≠ 0 ∧ x ⟨0, by omega⟩ = x ⟨1, by omega⟩ ∧ x ⟨2, by omega⟩ = 0
              then (1 : F) else 0
          else 0) = 1 := by
        simp only [eq_true htail, eq_true h0ne, eq_true h01, eq_true h20, and_self, ↓reduceIte]
      rw [hR]
      have hx0_pos : 0 < (x ⟨0, by omega⟩).1 :=
        Nat.pos_of_ne_zero fun hz => h0ne (Fin.ext hz)
      let i₀ : Fin q := ⟨(x ⟨0, by omega⟩).1 - 1, by have := (x ⟨0, by omega⟩).2; omega⟩
      have hi₀_succ : i₀.succ = x ⟨0, by omega⟩ := Fin.ext (by simp [i₀]; omega)
      rw [Finset.sum_eq_single i₀]
      · refine Finset.prod_eq_one fun j _ => ?_
        simp only [vecA]
        by_cases hj : j.1 = 0 ∨ j.1 = 1
        · simp only [hj, ↓reduceIte]
          rcases hj with hj0 | hj1
          · have : j = ⟨0, by omega⟩ := Fin.ext hj0
            simp [this, hi₀_succ]
          · have : j = ⟨1, by omega⟩ := Fin.ext hj1
            simp [this, hi₀_succ, h01]
        · simp only [hj, ↓reduceIte]
          by_cases hj2 : j.1 = 2
          · have : j = ⟨2, by omega⟩ := Fin.ext hj2
            simp [this, h20]
          · simp [htail j (by omega)]
      · intro i _ hne
        refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin k)) ?_
        have hne' : x ⟨0, by omega⟩ ≠ i.succ := fun h => hne (Fin.succ_injective _ (h.symm.trans hi₀_succ.symm))
        simp [vecA, hne']
      · intro h; exact absurd (Finset.mem_univ i₀) h
    · have hR : (if (∀ j : Fin k, 3 ≤ j.1 → x j = 0) then
          if x ⟨0, by omega⟩ ≠ 0 ∧ x ⟨0, by omega⟩ = x ⟨1, by omega⟩ ∧ x ⟨2, by omega⟩ = 0
            then (1 : F) else 0
        else 0) = 0 := by
        split_ifs with ht hc
        · exact absurd ⟨ht, hc⟩ hcond
        · rfl
        · rfl
      rw [hR]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_contra hnz
      have hall : ∀ j : Fin k, (if j.1 = 0 ∨ j.1 = 1 then x j = i.succ else x j = 0) := by
        intro j
        by_contra hbad
        apply hnz
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        simp only [vecA]
        split_ifs at hbad ⊢ <;> simp_all
      apply hcond
      refine ⟨fun j hj => by simpa [show ¬ (j.1 = 0 ∨ j.1 = 1) by omega] using hall j,
        ?_, ?_, ?_⟩
      · have h0 := hall ⟨0, by omega⟩; simp at h0; rw [h0]; exact Fin.succ_ne_zero i
      · have h0 := hall ⟨0, by omega⟩; have h1 := hall ⟨1, by omega⟩; simp at h0 h1; rw [h0, h1]
      · have h2 := hall ⟨2, by omega⟩; simp at h2; exact h2
  have hB : (∑ i : Fin q, ∏ j : Fin k, vecB i j (x j)) =
      if (∀ j : Fin k, 3 ≤ j.1 → x j = 0) then
        if x ⟨0, by omega⟩ = 0 ∧ x ⟨1, by omega⟩ ≠ 0 ∧ x ⟨1, by omega⟩ = x ⟨2, by omega⟩
          then (1 : F) else 0
      else 0 := by
    by_cases hcond : (∀ j : Fin k, 3 ≤ j.1 → x j = 0) ∧
        x ⟨0, by omega⟩ = 0 ∧ x ⟨1, by omega⟩ ≠ 0 ∧ x ⟨1, by omega⟩ = x ⟨2, by omega⟩
    · obtain ⟨htail, h00, h1ne, h12⟩ := hcond
      have hR : (if (∀ j : Fin k, 3 ≤ j.1 → x j = 0) then
            if x ⟨0, by omega⟩ = 0 ∧ x ⟨1, by omega⟩ ≠ 0 ∧ x ⟨1, by omega⟩ = x ⟨2, by omega⟩
              then (1 : F) else 0
          else 0) = 1 := by
        simp only [eq_true htail, eq_true h00, eq_true h1ne, eq_true h12, and_self, ↓reduceIte]
      rw [hR]
      have hx1_pos : 0 < (x ⟨1, by omega⟩).1 :=
        Nat.pos_of_ne_zero fun hz => h1ne (Fin.ext hz)
      let i₀ : Fin q := ⟨(x ⟨1, by omega⟩).1 - 1, by have := (x ⟨1, by omega⟩).2; omega⟩
      have hi₀_succ : i₀.succ = x ⟨1, by omega⟩ := Fin.ext (by simp [i₀]; omega)
      rw [Finset.sum_eq_single i₀]
      · refine Finset.prod_eq_one fun j _ => ?_
        simp only [vecB]
        by_cases hj : j.1 = 1 ∨ j.1 = 2
        · simp only [hj, ↓reduceIte]
          rcases hj with hj1 | hj2
          · have : j = ⟨1, by omega⟩ := Fin.ext hj1
            simp [this, hi₀_succ]
          · have : j = ⟨2, by omega⟩ := Fin.ext hj2
            simp [this, hi₀_succ, h12]
        · simp only [hj, ↓reduceIte]
          by_cases hj0 : j.1 = 0
          · have : j = ⟨0, by omega⟩ := Fin.ext hj0
            simp [this, h00]
          · simp [htail j (by omega)]
      · intro i _ hne
        refine Finset.prod_eq_zero (Finset.mem_univ (⟨1, by omega⟩ : Fin k)) ?_
        have hne' : x ⟨1, by omega⟩ ≠ i.succ := fun h => hne (Fin.succ_injective _ (h.symm.trans hi₀_succ.symm))
        simp [vecB, hne']
      · intro h; exact absurd (Finset.mem_univ i₀) h
    · have hR : (if (∀ j : Fin k, 3 ≤ j.1 → x j = 0) then
          if x ⟨0, by omega⟩ = 0 ∧ x ⟨1, by omega⟩ ≠ 0 ∧ x ⟨1, by omega⟩ = x ⟨2, by omega⟩
            then (1 : F) else 0
        else 0) = 0 := by
        split_ifs with ht hc
        · exact absurd ⟨ht, hc⟩ hcond
        · rfl
        · rfl
      rw [hR]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_contra hnz
      have hall : ∀ j : Fin k, (if j.1 = 1 ∨ j.1 = 2 then x j = i.succ else x j = 0) := by
        intro j
        by_contra hbad
        apply hnz
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        simp only [vecB]
        split_ifs at hbad ⊢ <;> simp_all
      apply hcond
      refine ⟨fun j hj => by simpa [show ¬ (j.1 = 1 ∨ j.1 = 2) by omega] using hall j,
        ?_, ?_, ?_⟩
      · have h0 := hall ⟨0, by omega⟩; simp at h0; exact h0
      · have h1 := hall ⟨1, by omega⟩; simp at h1; rw [h1]; exact Fin.succ_ne_zero i
      · have h1 := hall ⟨1, by omega⟩; have h2 := hall ⟨2, by omega⟩; simp at h1 h2; rw [h1, h2]
  rw [hA, hB]
  unfold strassenTensorD
  split_ifs <;> simp

/-- Helper: rank of a single matrix `M` is bounded by any `HasMatrixFamilyRank (fun _ : Fin 1 => M) r`. -/
private theorem matrix_rank_le_of_hasMatrixFamilyRank_one {F : Type*} [Field F] {m n r : Nat}
    (M : Matrix (Fin m) (Fin n) F) (h : HasMatrixFamilyRank (fun _ : Fin 1 => M) r) :
    M.rank ≤ r := by
  rw [hasMatrixFamilyRank_iff] at h
  obtain ⟨u, v, c, hc⟩ := h
  have hM := hc 0
  have hfac : ∀ t : Fin r, (c 0 t • rankOneMat (u t) (v t)).rank ≤ 1 := by
    intro t
    refine (PNP.EGOWSubadditiveRankMeasureCore.rank_smul_le_univ (c 0 t) _).trans ?_
    let L : (Fin n → F) →ₗ[F] (Fin m → F) := (rankOneMat (u t) (v t)).mulVecLin
    let lift : F →ₗ[F] (Fin m → F) :=
      { toFun := fun s => s • u t
        map_add' := fun s₁ s₂ => add_smul s₁ s₂ (u t)
        map_smul' := fun r s => by simp [mul_smul] }
    have hle : LinearMap.range L ≤ LinearMap.range lift := by
      rintro y ⟨x, rfl⟩
      refine ⟨∑ j : Fin n, v t j * x j, ?_⟩
      ext i
      simp only [lift, LinearMap.coe_mk, AddHom.coe_mk, L, Matrix.mulVecLin_apply, Matrix.mulVec,
        dotProduct, rankOneMat, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    calc (rankOneMat (u t) (v t)).rank
        ≤ Module.finrank F (LinearMap.range lift) := Submodule.finrank_mono hle
      _ ≤ Module.finrank F F := LinearMap.finrank_range_le lift
      _ = 1 := Module.finrank_self F
  rw [hM]
  have hsum_le : ∀ (s : Finset (Fin r)),
      (∑ t ∈ s, c 0 t • rankOneMat (u t) (v t)).rank ≤ s.card := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
        have hadd := (PNP.EGOWSubadditiveRankMeasureCore.rank_add_le_univ _ _).trans
          (Nat.add_le_add (hfac a) ih)
        omega
  simpa using hsum_le Finset.univ

/-- **Characteristic-Free Exact Rank of `Str_q^3` (`bilinearRank_strassenTensor3_eq`, `[CJZ18-E3]`):**
Over **every** field `F` (including `𝔽₂`), `2 * q ≤ bilinearRank (strassenTensor3 F q)`. -/
theorem two_mul_le_bilinearRank_strassenTensor3 (F : Type*) [Field F] (q : Nat) :
    2 * q ≤ bilinearRank (strassenTensor3 F q) := by
  rw [le_bilinearRank_iff]
  intro r hr
  let S : Fin (q + 1) → Matrix (Fin (q + 1)) (Fin (q + 1)) F :=
    fun idx =>
      if h : idx.1 < q then
        fun j k => strassenTensor3 F q ⟨idx.1 + 1, by omega⟩ j k
      else
        fun j k => strassenTensor3 F q 0 j k
  -- Reindex mode 0 by putting slices `1..q` first and slice `0` at index `q`:
  let σ : Fin (q + 1) ≃ Fin (q + 1) :=
    { toFun := fun idx => if h : idx.1 < q then ⟨idx.1 + 1, by omega⟩ else 0
      invFun := fun i => if h : i.1 = 0 then ⟨q, Nat.lt_succ_self q⟩ else ⟨i.1 - 1, by omega⟩
      left_inv := fun idx => by
        by_cases h : idx.1 < q
        · simp [h]
        · have hq : idx.1 = q := by omega
          simp [Fin.ext_iff, hq]
      right_inv := fun i => by
        by_cases h : i.1 = 0
        · simp [h, Fin.ext_iff]
        · have hlt : i.1 - 1 < q := by omega
          simp [h, hlt, Fin.ext_iff]; omega }
  have hS_rank : HasMatrixFamilyRank S r := by
    obtain ⟨D⟩ := hr
    refine ⟨⟨fun t idx => D.left t (σ idx), D.mid, D.right, fun idx j k => ?_⟩⟩
    have hD := D.decomp (σ idx) j k
    change strassenTensor3 F q (σ idx) j k = _ at hD
    have hS_eq : S idx j k = strassenTensor3 F q (σ idx) j k := by
      by_cases h : idx.1 < q <;> simp [S, σ, h]
    rw [hS_eq, hD]
  have hli : LinearIndependent F (fun i : Fin q => S (Fin.castAdd 1 i)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hentry := congrFun (congrFun hg i.succ) 0
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hentry
    rw [Finset.sum_eq_single i] at hentry
    · have hval : S (Fin.castAdd 1 i) i.succ 0 = 1 := by
        have hi_eq : (⟨i.1 + 1, by omega⟩ : Fin (q + 1)) = i.succ := Fin.ext rfl
        simp only [S, Fin.val_castAdd, i.2, ↓reduceDIte, hi_eq, strassenTensor3,
          Fin.succ_ne_zero, not_false_eq_true, and_self, ↓reduceIte, ne_eq, not_true_eq_false,
          false_and, add_zero]
      rw [hval, mul_one] at hentry
      exact hentry
    · intro i' _ hne
      have hval : S (Fin.castAdd 1 i') i.succ 0 = 0 := by
        have hne_succ : (⟨i'.1 + 1, by omega⟩ : Fin (q + 1)) ≠ i.succ := fun h =>
          hne (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
        simp [S, strassenTensor3, i'.2, hne_succ]
      rw [hval, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  obtain ⟨hq_le, C, hres⟩ := iterative_leftSlice_reduction q 1 r S hli hS_rank
  let M : Matrix (Fin (q + 1)) (Fin (q + 1)) F :=
    S (Fin.natAdd q 0) + ∑ i : Fin q, C i 0 • S (Fin.castAdd 1 i)
  have hres' : HasMatrixFamilyRank (fun _ : Fin 1 => M) (r - q) := by
    have hfun : (fun j : Fin 1 => S (Fin.natAdd q j) + ∑ i : Fin q, C i j • S (Fin.castAdd 1 i)) =
        (fun _ : Fin 1 => M) := by
      funext j; fin_cases j; rfl
    rwa [hfun] at hres
  have hM_rank : M.rank ≤ r - q := matrix_rank_le_of_hasMatrixFamilyRank_one M hres'
  have hsub : M.submatrix Fin.succ Fin.succ = (1 : Matrix (Fin q) (Fin q) F) := by
    ext j k
    simp only [Matrix.submatrix_apply, M, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply]
    have hsum0 : (∑ i : Fin q, C i 0 * S (Fin.castAdd 1 i) j.succ k.succ) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hk0 : k.succ ≠ 0 := Fin.succ_ne_zero k
      have hval : S (Fin.castAdd 1 i) j.succ k.succ = 0 := by
        simp [S, strassenTensor3, i.2, hk0]
      rw [hval, mul_zero]
    rw [hsum0, add_zero]
    have hS0 : S (Fin.natAdd q 0) j.succ k.succ = if j = k then 1 else 0 := by
      have hnq : ¬ (Fin.natAdd q (0 : Fin 1)).1 < q := by simp
      simp only [S, hnq, ↓reduceDIte, strassenTensor3, ne_eq, not_true_eq_false, false_and,
        ↓reduceIte, zero_add, true_and, Fin.succ_ne_zero, not_false_eq_true, Fin.succ_inj]
    exact hS0
  have hq_le_M : q ≤ M.rank := by
    have h1 : (1 : Matrix (Fin q) (Fin q) F).rank = q := by
      rw [Matrix.rank_one, Fintype.card_fin]
    calc q = (1 : Matrix (Fin q) (Fin q) F).rank := h1.symm
      _ = (M.submatrix Fin.succ Fin.succ).rank := by rw [hsub]
      _ ≤ M.rank := Matrix.rank_submatrix_le M Fin.succ Fin.succ
  omega

/-- **Characteristic-Free Exact Rank of `Str_q^k` (`orderDTensorRank_strassenTensorD_eq`, `[CJZ18-E3]`):**
Over **every** field `F` (including `𝔽₂`), every `k ≥ 3`, and every `q : Nat`,
`orderDTensorRank (strassenTensorD F k q hk) = 2 * q`. -/
theorem orderDTensorRank_strassenTensorD_eq (F : Type*) [Field F] {k : Nat} (hk : 3 ≤ k) (q : Nat) :
    orderDTensorRank (strassenTensorD F k q hk) = 2 * q := by
  apply le_antisymm (orderDTensorRank_strassenTensorD_le F hk q)
  rw [le_orderDTensorRank_iff]
  intro r hr
  -- Restrict legs `3..k-1` to `b_0` (`0`) to obtain a rank-`r` bilinear decomposition of `Str_q^3`:
  obtain ⟨D⟩ := hr
  have h3 : HasBilinearDecomp (strassenTensor3 F q) r := by
    refine ⟨⟨fun t i =>
        D.coeff t * D.factors t ⟨0, by omega⟩ i *
          ∏ j ∈ Finset.univ.filter (fun j : Fin k => 3 ≤ j.1), D.factors t j 0,
      fun t j => D.factors t ⟨1, by omega⟩ j,
      fun t k' => D.factors t ⟨2, by omega⟩ k',
      fun i j k' => ?_⟩⟩
    let x : Fin k → Fin (q + 1) := fun m =>
      if m.1 = 0 then i else if m.1 = 1 then j else if m.1 = 2 then k' else 0
    have hx := D.decomp x
    have hval : strassenTensorD F k q hk x = strassenTensor3 F q i j k' := by
      have htail : ∀ m : Fin k, 3 ≤ m.1 → x m = 0 := fun m hm => by
        simp [x, show m.1 ≠ 0 by omega, show m.1 ≠ 1 by omega, show m.1 ≠ 2 by omega]
      unfold strassenTensorD strassenTensor3
      simp only [eq_true htail, ↓reduceIte]
      simp [x]
    rw [hval] at hx
    rw [hx]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hpart : (∏ m : Fin k, D.factors t m (x m)) =
        D.factors t ⟨0, by omega⟩ i * D.factors t ⟨1, by omega⟩ j * D.factors t ⟨2, by omega⟩ k' *
          ∏ m ∈ Finset.univ.filter (fun m : Fin k => 3 ≤ m.1), D.factors t m 0 := by
      rw [← Finset.prod_filter_mul_prod_filter_not (s := Finset.univ) (p := fun m : Fin k => 3 ≤ m.1)]
      rw [mul_comm]
      congr 1
      · have hS : Finset.univ.filter (fun m : Fin k => ¬ 3 ≤ m.1) =
            {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} := by
          ext m
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff]
          omega
        rw [hS, Finset.prod_insert (by simp [Fin.ext_iff]),
          Finset.prod_insert (by simp [Fin.ext_iff]), Finset.prod_singleton]
        simp [x, mul_assoc]
      · refine Finset.prod_congr rfl fun m hm => ?_
        have h3m : 3 ≤ m.1 := (Finset.mem_filter.mp hm).2
        simp [x, show m.1 ≠ 0 by omega, show m.1 ≠ 1 by omega, show m.1 ≠ 2 by omega]
    rw [hpart]
    ring
  exact (two_mul_le_bilinearRank_strassenTensor3 F q).trans ((bilinearRank_le_iff _).mpr h3)

/-- **Explicit Rank-`(q + 1)`, Error-Degree-`1` Degeneration of `Str_q^k` (`strassenTensorD_hasBorderRankDegErr`):**
Over **every** commutative ring `F`, `3 ≤ k`, and `q : Nat`:
`∑_{i=1}^q (b_0 + ε b_i) ⊗ b_i ⊗ (b_0 + ε b_i) ⊗ b_0^{⊗(k-3)} - b_0 ⊗ (∑_{i=1}^q b_i) ⊗ b_0^{⊗(k-2)}
  = ε Str_q^k + ε^2 ∑_{i=1}^q b_i ⊗ b_i ⊗ b_i ⊗ b_0^{⊗(k-3)}`,
witnessing `HasBorderRankDegErrD (strassenTensorD F k q hk) (q + 1) 1 1` (`R^1(Str_q^k) ≤ q + 1`). -/
theorem strassenTensorD_hasBorderRankDegErr (F : Type*) [CommRing F] {k : Nat} (hk : 3 ≤ k)
    (q : Nat) :
    HasBorderRankDegErrD (strassenTensorD F k q hk) (q + 1) 1 1 := by
  rw [hasBorderRankDegErrD_iff]
  let A : ∀ j : Fin k, Fin (q + 1) → Fin (q + 1) → Polynomial F := fun j y t =>
    if t = 0 then
      if j.1 = 0 then (if y = 0 then -1 else 0)
      else if j.1 = 1 then (if y ≠ 0 then 1 else 0)
      else (if y = 0 then 1 else 0)
    else
      if j.1 = 0 ∨ j.1 = 2 then (if y = 0 then 1 else if y = t then Polynomial.X else 0)
      else if j.1 = 1 then (if y = t then 1 else 0)
      else (if y = 0 then 1 else 0)
  let diag3 : TensorD F k (fun _ => Fin (q + 1)) := fun y =>
    if (∀ j : Fin k, 3 ≤ j.1 → y j = 0) ∧
        y ⟨0, by omega⟩ ≠ 0 ∧ y ⟨0, by omega⟩ = y ⟨1, by omega⟩ ∧
        y ⟨1, by omega⟩ = y ⟨2, by omega⟩
      then 1 else 0
  let qPoly : TensorD (Polynomial F) k (fun _ => Fin (q + 1)) :=
    fun y => Polynomial.C (strassenTensorD F k q hk y) + Polynomial.X * Polynomial.C (diag3 y)
  refine ⟨A, qPoly, ?_, ?_, ?_⟩
  · intro y m hm
    cases m with
    | zero => omega
    | succ m' =>
        have hm'0 : m' ≠ 0 := by omega
        simp [qPoly, Polynomial.coeff_C, hm'0]
  · intro y
    simp [qPoly]
  · intro y
    rw [Fin.sum_univ_succ]
    by_cases htail : ∀ j : Fin k, 3 ≤ j.1 → y j = 0
    · have hsplit : ∀ t : Fin (q + 1),
          (∏ j : Fin k, A j (y j) t) =
            A ⟨0, by omega⟩ (y ⟨0, by omega⟩) t *
            A ⟨1, by omega⟩ (y ⟨1, by omega⟩) t *
            A ⟨2, by omega⟩ (y ⟨2, by omega⟩) t := by
        intro t
        rw [← Finset.prod_filter_mul_prod_filter_not (s := Finset.univ)
          (p := fun j : Fin k => 3 ≤ j.1)]
        have htail_one : (∏ j ∈ Finset.univ.filter (fun j : Fin k => 3 ≤ j.1), A j (y j) t) = 1 := by
          refine Finset.prod_eq_one fun j hj => ?_
          have hj3 : 3 ≤ j.1 := (Finset.mem_filter.mp hj).2
          have hy0 : y j = 0 := htail j hj3
          simp only [A, hy0, show j.1 ≠ 0 by omega, show j.1 ≠ 1 by omega, show j.1 ≠ 2 by omega,
            or_self, ↓reduceIte]
          split_ifs <;> rfl
        have hfront : Finset.univ.filter (fun j : Fin k => ¬ 3 ≤ j.1) =
            {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff]
          omega
        rw [htail_one, one_mul, hfront, Finset.prod_insert (by simp [Fin.ext_iff]),
          Finset.prod_insert (by simp [Fin.ext_iff]), Finset.prod_singleton, mul_assoc]
      rw [hsplit 0]
      simp_rw [hsplit]
      set y0 := y ⟨0, by omega⟩
      set y1 := y ⟨1, by omega⟩
      set y2 := y ⟨2, by omega⟩
      have hterm0 :
          A ⟨0, by omega⟩ y0 0 * A ⟨1, by omega⟩ y1 0 * A ⟨2, by omega⟩ y2 0 =
          if y0 = 0 ∧ y1 ≠ 0 ∧ y2 = 0 then (-1 : Polynomial F) else 0 := by
        simp only [A, ↓reduceIte, Nat.one_ne_zero, OfNat.ofNat_ne_zero,
          show (2 : Nat) ≠ 1 by decide]
        by_cases h0 : y0 = 0 <;> by_cases h1 : y1 = 0 <;> by_cases h2 : y2 = 0 <;>
          simp [h0, h1, h2]
      have hsum_succ :
          (∑ i : Fin q, A ⟨0, by omega⟩ y0 i.succ * A ⟨1, by omega⟩ y1 i.succ *
            A ⟨2, by omega⟩ y2 i.succ) =
          if y1 = 0 then 0
          else (if y0 = 0 then 1 else if y0 = y1 then Polynomial.X else 0) *
               (if y2 = 0 then 1 else if y2 = y1 then Polynomial.X else 0) := by
        by_cases hy1 : y1 = 0
        · simp only [hy1, ↓reduceIte]
          refine Finset.sum_eq_zero fun i _ => ?_
          have hne : (0 : Fin (q + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
          simp [A, hne]
        · simp only [hy1, ↓reduceIte]
          have hy1_pos : 0 < y1.1 := Nat.pos_of_ne_zero fun hz => hy1 (Fin.ext hz)
          let i₀ : Fin q := ⟨y1.1 - 1, by omega⟩
          have hi₀ : i₀.succ = y1 := Fin.ext (by simp [i₀]; omega)
          rw [Finset.sum_eq_single i₀]
          · simp only [A, hi₀, hy1, ↓reduceIte, true_or, or_true,
              show (1 : Nat) ≠ 0 by decide, show (1 : Nat) ≠ 2 by decide, or_self, mul_one]
          · intro i _ hne
            have hne' : y1 ≠ i.succ := fun h => hne (Fin.succ_injective _ (h.symm.trans hi₀.symm))
            simp [A, Fin.succ_ne_zero, hne']
          · intro h; exact absurd (Finset.mem_univ i₀) h
      rw [hterm0, hsum_succ]
      have hstr : strassenTensorD F k q hk y =
          (if y0 ≠ 0 ∧ y0 = y1 ∧ y2 = 0 then (1 : F) else 0) +
          (if y0 = 0 ∧ y1 ≠ 0 ∧ y1 = y2 then (1 : F) else 0) := by
        unfold strassenTensorD
        simp only [eq_true htail, ↓reduceIte]
        rfl
      have hdiag : diag3 y = if y0 ≠ 0 ∧ y0 = y1 ∧ y1 = y2 then (1 : F) else 0 := by
        simp only [diag3, eq_true htail, true_and, y0, y1, y2]
      simp only [qPoly, hstr, hdiag, pow_one]
      by_cases h1 : y1 = 0
      · by_cases h0 : y0 = 0 <;> by_cases h2 : y2 = 0 <;> simp [h0, h1, h2]
      · by_cases h0 : y0 = 0
        · by_cases h2 : y2 = 0
          · simp [h0, h1, h2]
          · by_cases h21 : y2 = y1
            · simp [h0, h1, h21]
            · have h12 : y1 ≠ y2 := fun h => h21 h.symm
              simp [h0, h1, h2, h21, h12]
        · by_cases h01 : y0 = y1
          · by_cases h2 : y2 = 0
            · simp [h1, h01, h2]
            · by_cases h21 : y2 = y1
              · simp [h1, h01, h21]
              · have h12 : y1 ≠ y2 := fun h => h21 h.symm
                simp [h1, h01, h2, h21, h12]
          · by_cases h2 : y2 = 0 <;> by_cases h21 : y2 = y1 <;> simp [h0, h1, h01, h2, h21]
    · push Not at htail
      obtain ⟨j₃, hj₃, hy₃⟩ := htail
      have hterm : ∀ t : Fin (q + 1), (∏ j : Fin k, A j (y j) t) = 0 := by
        intro t
        refine Finset.prod_eq_zero (Finset.mem_univ j₃) ?_
        simp only [A, hy₃, show j₃.1 ≠ 0 by omega, show j₃.1 ≠ 1 by omega, show j₃.1 ≠ 2 by omega,
          or_self, ↓reduceIte]
        split_ifs <;> rfl
      rw [hterm 0]
      simp_rw [hterm]
      have hnot : ¬ (∀ j : Fin k, 3 ≤ j.1 → y j = 0) := fun h => hy₃ (h j₃ hj₃)
      simp [qPoly, strassenTensorD, diag3, hnot]

/-- Error-degree-1 border-rank upper bound for `Str_q^k`: `R^1(Str_q^k) ≤ q + 1`. -/
theorem borderRank_strassenTensorD_le (F : Type*) [CommRing F] {k : Nat} (hk : 3 ≤ k) (q : Nat) :
    borderRankErrD (strassenTensorD F k q hk) 1 ≤ q + 1 ∧
    borderRankD (strassenTensorD F k q hk) ≤ q + 1 :=
  ⟨(borderRankErrD_le_iff (by omega) _).mpr ⟨1, strassenTensorD_hasBorderRankDegErr F hk q⟩,
   (borderRankD_le_iff (by omega) _).mpr ⟨1, 1, strassenTensorD_hasBorderRankDegErr F hk q⟩⟩

/-- General outer-power upper bound for `Str_q^k` (`CJZ '18 Proposition 17` proof):
for `3 ≤ k`, `1 ≤ n`, and `|F| ≥ n + 2`,
`R((Str_q^k)^{\otimes n}) ≤ (n + 1) * (q + 1) ^ n`. -/
theorem cjz18_prop_17_power_bound (F : Type*) [Field F] {k n : Nat} (hk : 3 ≤ k) (hn : 1 ≤ n)
    (q : Nat) (hF : HasDistinctNonzeroPoints F (n + 1)) :
    orderDTensorRank (outerPowD (strassenTensorD F k q hk) n) ≤ (n + 1) * (q + 1) ^ n := by
  simpa using cjz18_cor_11_part1_of_witness (by omega) hn
    (strassenTensorD_hasBorderRankDegErr F hk q) (by simpa using hF)

/-- **CJZ '18 Proposition 17 (`cjz18_prop_17`):**
For every `k ≥ 3`, every `q ≥ 7`, and every field `F` containing `3` distinct nonzero elements
(i.e., `|F| ≥ 4`, or any `[Infinite F]`):
`R(Str_q^k \otimes Str_q^k) ≤ 3 (q + 1)^2 < 4 q^2 = R(Str_q^k) * R(Str_q^k)`
(and hence `R(Str_q^k ⊠ Str_q^k) ≤ 3 (q + 1)^2 < 4 q^2`). -/
theorem cjz18_prop_17 (F : Type*) [Field F] {k q : Nat} (hk : 3 ≤ k) (hq : 7 ≤ q)
    (hF : HasDistinctNonzeroPoints F 3) :
    orderDTensorRank (outerTensorD (strassenTensorD F k q hk) (strassenTensorD F k q hk)) ≤
      3 * (q + 1) ^ 2 ∧
    3 * (q + 1) ^ 2 < 4 * q ^ 2 ∧
    orderDTensorRank (strassenTensorD F k q hk) * orderDTensorRank (strassenTensorD F k q hk) =
      4 * q ^ 2 ∧
    orderDTensorRank (outerTensorD (strassenTensorD F k q hk) (strassenTensorD F k q hk)) <
      orderDTensorRank (strassenTensorD F k q hk) * orderDTensorRank (strassenTensorD F k q hk) ∧
    orderDTensorRank (kronTensorD (strassenTensorD F k q hk) (strassenTensorD F k q hk)) ≤
      3 * (q + 1) ^ 2 := by
  have hub :
      orderDTensorRank (outerTensorD (strassenTensorD F k q hk) (strassenTensorD F k q hk)) ≤
        3 * (q + 1) ^ 2 := by
    simpa using cjz18_cor_11_square (by omega) (strassenTensorD_hasBorderRankDegErr F hk q) hF
  have hstrict : 3 * (q + 1) ^ 2 < 4 * q ^ 2 := by nlinarith
  have hr :
      orderDTensorRank (strassenTensorD F k q hk) * orderDTensorRank (strassenTensorD F k q hk) =
        4 * q ^ 2 := by
    rw [orderDTensorRank_strassenTensorD_eq F hk q]; ring
  have hkron :
      orderDTensorRank (kronTensorD (strassenTensorD F k q hk) (strassenTensorD F k q hk)) ≤
        3 * (q + 1) ^ 2 :=
    (orderDTensorRank_kron_le_outer _ _).trans hub
  exact ⟨hub, hstrict, hr, by omega, hkron⟩

/-- Concrete `q = 7` finite-field specialization (`192 < 196`) over `𝔽₅ = ZMod 5` (`|𝔽₅| = 5 ≥ 4`). -/
theorem cjz18_prop_17_q7_zmod5 :
    orderDTensorRank
        (outerTensorD (strassenTensorD (ZMod 5) 3 7 (by decide))
          (strassenTensorD (ZMod 5) 3 7 (by decide))) ≤ 192 ∧
    192 < 196 ∧
    orderDTensorRank (strassenTensorD (ZMod 5) 3 7 (by decide)) *
      orderDTensorRank (strassenTensorD (ZMod 5) 3 7 (by decide)) = 196 ∧
    orderDTensorRank
        (outerTensorD (strassenTensorD (ZMod 5) 3 7 (by decide))
          (strassenTensorD (ZMod 5) 3 7 (by decide))) <
      orderDTensorRank (strassenTensorD (ZMod 5) 3 7 (by decide)) *
        orderDTensorRank (strassenTensorD (ZMod 5) 3 7 (by decide)) ∧
    orderDTensorRank
        (kronTensorD (strassenTensorD (ZMod 5) 3 7 (by decide))
          (strassenTensorD (ZMod 5) 3 7 (by decide))) ≤ 192 := by
  have hcard : 3 + 1 ≤ Fintype.card (ZMod 5) := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hF : HasDistinctNonzeroPoints (ZMod 5) 3 :=
    hasDistinctNonzeroPoints_of_card 3 (Or.inr ⟨inferInstance, hcard⟩)
  have h17 := cjz18_prop_17 (ZMod 5) (k := 3) (q := 7) (by decide) (by decide) hF
  exact ⟨by simpa using h17.1, by decide, by simpa using h17.2.2.1, h17.2.2.2.1,
    by simpa using h17.2.2.2.2⟩

/-- Sharpness of the `q ≥ 7` threshold in Proposition 17: for every `1 ≤ q ≤ 6`,
`4 * q ^ 2 ≤ 3 * (q + 1) ^ 2`. -/
theorem cjz18_prop_17_threshold_sharp {q : Nat} (hq1 : 1 ≤ q) (hq6 : q ≤ 6) :
    4 * q ^ 2 ≤ 3 * (q + 1) ^ 2 := by
  interval_cases q <;> decide

end PNP.CJZ18TensorRankNonMultiplicativity
