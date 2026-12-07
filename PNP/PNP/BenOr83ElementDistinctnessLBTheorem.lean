/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import PNP.BenOr83AlgebraicCompTreeCore
import PNP.BenOr83MilnorThomBettiCore

/-!
# Ben-Or (1983) `Ω(n log n)` Element Distinctness and `Ω(n²)` Knapsack Lower Bounds

This module proves the flagship lower bounds and matching upper-bound sharpness theorems of
Michael Ben-Or, *Lower bounds for algebraic computation trees*, *Proceedings of the Fifteenth
Annual ACM Symposium on Theory of Computing (STOC '83)*, pp. 80–86 (1983),
`doi:10.1145/800061.808735`.

## Main contents

1. **Logarithmic Component Lower Bounds (Ben-Or Theorems 1 & 8):**
   - **Unconditional linear decision trees (`linearADT_depth_ge_logb3`,
     `linearBinADT_depth_ge_logb2`):** `h ≥ log₃(max(#β₀(W), #β₀(Wᶜ)))` (zero topological
     assumptions).
   - **Full algebraic computation trees (`act_divFree_depth_ge`, `act_general_depth_ge`):** under
     `MilnorThomRealBound 2`, `h ≥ (log₂(max(#β₀(W), #β₀(Wᶜ))) - 2n) / 4` (division-free) and
     `h ≥ (log₂(max(#β₀(W), #β₀(Wᶜ))) - 2n) / 6` (with division).
2. **Unconditional IVT Path-Connected Component Counts in `ℝ^n`:**
   - **Element Distinctness (`ED_n`):** `#β₀(ED_n) ≥ n!` (`hasAtLeastComponents_elementDistinctness`).
   - **Set Disjointness (`DISJ_n`):** `#β₀(DISJ_n) ≥ n!` (`hasAtLeastComponents_setDisjointness`).
   - **Fixed-Set Equality (`SETEQ_n`):** `#β₀(SETEQ_n) ≥ n!`
     (`hasAtLeastComponents_fixedSetEquality`).
   - **`ε`-Separated / Closest Pair (`CP_{n,ε}`):** `#β₀(CP_{n,ε}) ≥ n!`
     (`hasAtLeastComponents_closestPairFar`).
   - **Hypercube Membership (`{0, 1}^n`):** `#β₀({0, 1}^n) ≥ 2^n` (`hasAtLeastComponents_hypercube`).
   - **Knapsack / Subset-Sum (`KNAPSACK_n`):** `#β₀(ℝ^n \ KNAPSACK_n) ≥ 2^((n / 2)^2)`
     (`hasAtLeastComponents_knapsack_compl`), yielding the Dobkin–Lipton / Ben-Or `Ω(n²)` lower
     bound.
3. **Matching `O(n log n)` Merge-Sort `ACT` Upper Bound (`edUpperBoundACT`):**
   - Explicit division-free `ACT ℝ n` deciding `ED_n` in depth `≤ 2 * n * (Nat.log 2 n + 1)`.
4. **Non-Vacuity and Complement-Component Contrast:**
   - Concrete `n = 3` witness (`#β₀(ED_3) ≥ 6`) and proof that `ED_nᶜ` is star-convex at `0`
     (`#β₀(ED_nᶜ) ≤ 1` for `n ≥ 2`) yet still requires `Ω(n log n)` `ACT` depth because its
     complement `ED_n` has `≥ n!` path-connected components.
-/

set_option linter.unusedSectionVars false

namespace PNP.BenOr83ElementDistinctnessLBTheorem

open PNP.BenOr83AlgebraicCompTreeCore
open PNP.BenOr83MilnorThomBettiCore

/-! ## Section 1: Logarithmic Component Lower Bounds (Ben-Or Theorems 1 and 8) -/

section LogarithmicBounds

/-- Helper: natural-number exponential bound `N ≤ b ^ k` converts to `Real.logb b N ≤ k` for
`1 < b` and `1 ≤ N`. -/
theorem logb_le_of_nat_le_pow {b N k : ℕ} (hb : 1 < b) (hN : 1 ≤ N) (hle : N ≤ b ^ k) :
    Real.logb (b : ℝ) (N : ℝ) ≤ (k : ℝ) := by
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hleR : (N : ℝ) ≤ ((b : ℝ) ^ k) := by exact_mod_cast hle
  calc
    Real.logb (b : ℝ) (N : ℝ) ≤ Real.logb (b : ℝ) ((b : ℝ) ^ k) :=
      Real.logb_le_logb_of_le hb1 hNpos hleR
    _ = (k : ℝ) * Real.logb (b : ℝ) (b : ℝ) := Real.logb_pow (b : ℝ) (b : ℝ) k
    _ = (k : ℝ) := by
      rw [Real.logb_self_eq_one hb1, mul_one]

/-- Helper: `3 ^ m ≤ 2 ^ (2 * m)` for every `m : ℕ`. -/
theorem three_pow_le_two_pow_two_mul (m : ℕ) : 3 ^ m ≤ 2 ^ (2 * m) := by
  calc
    3 ^ m ≤ 4 ^ m := Nat.pow_le_pow_left (by omega) m
    _ = (2 ^ 2) ^ m := by norm_num
    _ = 2 ^ (2 * m) := by rw [← Nat.pow_mul]

/-- **Unconditional Linear `ADT` Lower Bound (Acceptance Set):** if a linear `ADT` decides `W`
with `#β₀(W) ≥ N` (`N ≥ 1`), then `log₃(N) ≤ T.depth`. -/
theorem linearADT_depth_ge_logb3 {n N : ℕ} (hN : 1 ≤ N) (T : ADT ℝ n) (hlin : T.IsLinear)
    (hcomp : HasAtLeastComponents T.acceptSet N) :
    Real.logb 3 (N : ℝ) ≤ (T.depth : ℝ) := by
  have hpow : N ≤ 3 ^ T.depth :=
    hasAtLeastComponents_le_componentBound hcomp (linearADT_componentBound T hlin)
  simpa using logb_le_of_nat_le_pow (b := 3) (by omega) hN hpow

/-- **Unconditional Linear `ADT` Lower Bound (Complement):** if a linear `ADT` decides `W` with
`#β₀(Wᶜ) ≥ N` (`N ≥ 1`), then `log₃(N) ≤ T.depth`. -/
theorem linearADT_depth_ge_logb3_compl {n N : ℕ} (hN : 1 ≤ N) (T : ADT ℝ n) (hlin : T.IsLinear)
    (hcomp : HasAtLeastComponents T.acceptSetᶜ N) :
    Real.logb 3 (N : ℝ) ≤ (T.depth : ℝ) := by
  have hpow : N ≤ 3 ^ T.depth :=
    hasAtLeastComponents_le_componentBound hcomp (linearADT_compl_componentBound T hlin)
  simpa using logb_le_of_nat_le_pow (b := 3) (by omega) hN hpow

/-- **Unconditional Binary Linear `BinADT` Lower Bound:** if a binary linear decision tree decides
`W` with `#β₀(W) ≥ N` (`N ≥ 1`), then `log₂(N) ≤ T.depth`. -/
theorem linearBinADT_depth_ge_logb2 {n N : ℕ} (hN : 1 ≤ N) (T : BinADT ℝ n)
    (hlin : T.toADT.IsLinear) (hcomp : HasAtLeastComponents T.acceptSet N) :
    Real.logb 2 (N : ℝ) ≤ (T.depth : ℝ) := by
  have hpow : N ≤ 2 ^ T.depth :=
    hasAtLeastComponents_le_componentBound hcomp (linearBinADT_componentBound T hlin)
  simpa using logb_le_of_nat_le_pow (b := 2) (by omega) hN hpow

/-- **Ben-Or (1983) Theorem 8 (Division-Free `ACT`, Base 3):** under `MilnorThomRealBound 2`, any
division-free `ACT` deciding `W` (or `Wᶜ`) with `≥ N` path-connected components (`n, N ≥ 1`) has
depth `h ≥ (log₃(N) - n) / 2`. -/
theorem act_divFree_depth_ge_logb3 (hMT : MilnorThomRealBound 2) {n N : ℕ} (hn : 1 ≤ n)
    (hN : 1 ≤ N) (T : ACT ℝ n) (hdf : T.IsDivFree)
    (hcomp : HasAtLeastComponents T.acceptSet N ∨ HasAtLeastComponents T.acceptSetᶜ N) :
    (Real.logb 3 (N : ℝ) - (n : ℝ)) / 2 ≤ (T.depth : ℝ) := by
  have hpow : N ≤ 3 ^ (n + 2 * T.depth) := by
    rcases hcomp with hW | hWc
    · exact hasAtLeastComponents_le_componentBound hW (act_divFree_componentBound hMT hn T hdf)
    · exact hasAtLeastComponents_le_componentBound hWc
        (act_divFree_compl_componentBound hMT hn T hdf)
  have hlog : Real.logb 3 (N : ℝ) ≤ ((n + 2 * T.depth : ℕ) : ℝ) := by
    simpa using logb_le_of_nat_le_pow (b := 3) (by omega) hN hpow
  push_cast at hlog
  linarith

/-- **Ben-Or (1983) Theorem 8 (Division-Free `ACT`, Base 2 Explicit Constants `c₁ = 2, c₂ = 4`):**
under `MilnorThomRealBound 2`, `h ≥ (log₂(N) - 2n) / 4`. -/
theorem act_divFree_depth_ge_logb2 (hMT : MilnorThomRealBound 2) {n N : ℕ} (hn : 1 ≤ n)
    (hN : 1 ≤ N) (T : ACT ℝ n) (hdf : T.IsDivFree)
    (hcomp : HasAtLeastComponents T.acceptSet N ∨ HasAtLeastComponents T.acceptSetᶜ N) :
    (Real.logb 2 (N : ℝ) - 2 * (n : ℝ)) / 4 ≤ (T.depth : ℝ) := by
  have hpow3 : N ≤ 3 ^ (n + 2 * T.depth) := by
    rcases hcomp with hW | hWc
    · exact hasAtLeastComponents_le_componentBound hW (act_divFree_componentBound hMT hn T hdf)
    · exact hasAtLeastComponents_le_componentBound hWc
        (act_divFree_compl_componentBound hMT hn T hdf)
  have hpow2 : N ≤ 2 ^ (2 * (n + 2 * T.depth)) :=
    le_trans hpow3 (three_pow_le_two_pow_two_mul _)
  have hlog : Real.logb 2 (N : ℝ) ≤ ((2 * (n + 2 * T.depth) : ℕ) : ℝ) := by
    simpa using logb_le_of_nat_le_pow (b := 2) (by omega) hN hpow2
  push_cast at hlog
  linarith

/-- **Ben-Or (1983) Theorem 8 (General `ACT` with Division, Base 3):** under
`MilnorThomRealBound 2`, any well-defined `ACT` deciding `W` (or `Wᶜ`) with `≥ N` path-connected
components (`n, N ≥ 1`) has depth `h ≥ (log₃(N) - n) / 3`. -/
theorem act_general_depth_ge_logb3 (hMT : MilnorThomRealBound 2) {n N : ℕ} (hn : 1 ≤ n)
    (hN : 1 ≤ N) (T : ACT ℝ n) (hwd : T.WellDefined)
    (hcomp : HasAtLeastComponents T.acceptSet N ∨ HasAtLeastComponents T.acceptSetᶜ N) :
    (Real.logb 3 (N : ℝ) - (n : ℝ)) / 3 ≤ (T.depth : ℝ) := by
  have hpow : N ≤ 3 ^ (n + 3 * T.depth) := by
    rcases hcomp with hW | hWc
    · exact hasAtLeastComponents_le_componentBound hW (act_general_componentBound hMT hn T hwd)
    · exact hasAtLeastComponents_le_componentBound hWc
        (act_general_compl_componentBound hMT hn T hwd)
  have hlog : Real.logb 3 (N : ℝ) ≤ ((n + 3 * T.depth : ℕ) : ℝ) := by
    simpa using logb_le_of_nat_le_pow (b := 3) (by omega) hN hpow
  push_cast at hlog
  linarith

/-- **Ben-Or (1983) Theorem 8 (General `ACT` with Division, Base 2 Explicit Constants
`c₁ = 2, c₂ = 6`):** under `MilnorThomRealBound 2`, `h ≥ (log₂(N) - 2n) / 6`. -/
theorem act_general_depth_ge_logb2 (hMT : MilnorThomRealBound 2) {n N : ℕ} (hn : 1 ≤ n)
    (hN : 1 ≤ N) (T : ACT ℝ n) (hwd : T.WellDefined)
    (hcomp : HasAtLeastComponents T.acceptSet N ∨ HasAtLeastComponents T.acceptSetᶜ N) :
    (Real.logb 2 (N : ℝ) - 2 * (n : ℝ)) / 6 ≤ (T.depth : ℝ) := by
  have hpow3 : N ≤ 3 ^ (n + 3 * T.depth) := by
    rcases hcomp with hW | hWc
    · exact hasAtLeastComponents_le_componentBound hW (act_general_componentBound hMT hn T hwd)
    · exact hasAtLeastComponents_le_componentBound hWc
        (act_general_compl_componentBound hMT hn T hwd)
  have hpow2 : N ≤ 2 ^ (2 * (n + 3 * T.depth)) :=
    le_trans hpow3 (three_pow_le_two_pow_two_mul _)
  have hlog : Real.logb 2 (N : ℝ) ≤ ((2 * (n + 3 * T.depth) : ℕ) : ℝ) := by
    simpa using logb_le_of_nat_le_pow (b := 2) (by omega) hN hpow2
  push_cast at hlog
  linarith

/-- **Ben-Or Combined Max-Component Form (Theorem 8):** for any well-defined `ACT`, if
`#β₀(W) ≥ N₁` and `#β₀(Wᶜ) ≥ N₂`, then `h ≥ (log₂(max N₁ N₂) - 2n) / 6`. -/
theorem act_general_depth_ge_max (hMT : MilnorThomRealBound 2) {n N₁ N₂ : ℕ} (hn : 1 ≤ n)
    (hN : 1 ≤ max N₁ N₂) (T : ACT ℝ n) (hwd : T.WellDefined)
    (h1 : HasAtLeastComponents T.acceptSet N₁) (h2 : HasAtLeastComponents T.acceptSetᶜ N₂) :
    (Real.logb 2 ((max N₁ N₂ : ℕ) : ℝ) - 2 * (n : ℝ)) / 6 ≤ (T.depth : ℝ) := by
  rcases le_total N₁ N₂ with hle | hle
  · rw [max_eq_right hle] at hN ⊢
    exact act_general_depth_ge_logb2 hMT hn hN T hwd (Or.inr h2)
  · rw [max_eq_left hle] at hN ⊢
    exact act_general_depth_ge_logb2 hMT hn hN T hwd (Or.inl h1)

end LogarithmicBounds

/-! ## Section 2: Combinatorial Helpers (`(n/2)^(n/2) ≤ n!`, Permutations, Binary Expansion) -/

section CombinatorialHelpers

/-- Elementary factorial lower bound: `(n / 2) ^ (n / 2) ≤ n!` for every `n : ℕ`. -/
theorem half_pow_half_le_factorial (n : ℕ) : (n / 2) ^ (n / 2) ≤ Nat.factorial n := by
  set k := n / 2
  have h2k : k + k ≤ n := by omega
  have hprod : ∀ m : ℕ, k ^ m ≤ ∏ i ∈ Finset.range m, (k + i + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, Finset.prod_range_succ]
      exact Nat.mul_le_mul ih (by omega)
  have hfact_eq : ∀ m : ℕ, (∏ i ∈ Finset.range m, (i + 1)) = Nat.factorial m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, ih, Nat.factorial_succ, Nat.mul_comm]
  have hsplit : (∏ i ∈ Finset.range (k + k), (i + 1)) =
      (∏ i ∈ Finset.range k, (i + 1)) * (∏ i ∈ Finset.range k, (k + i + 1)) := by
    rw [Finset.prod_range_add]
  have h1 : 1 ≤ Nat.factorial k := Nat.factorial_pos k
  calc
    k ^ k ≤ ∏ i ∈ Finset.range k, (k + i + 1) := hprod k
    _ ≤ Nat.factorial k * (∏ i ∈ Finset.range k, (k + i + 1)) := Nat.le_mul_of_pos_left _ h1
    _ = (∏ i ∈ Finset.range k, (i + 1)) * (∏ i ∈ Finset.range k, (k + i + 1)) := by
      rw [hfact_eq k]
    _ = ∏ i ∈ Finset.range (k + k), (i + 1) := hsplit.symm
    _ = Nat.factorial (k + k) := hfact_eq (k + k)
    _ ≤ Nat.factorial n := Nat.factorial_le h2k

/-- Logarithmic factorial lower bound: `(n / 2) * log_b (n / 2) ≤ log_b (n!)` for `b > 1` and
`n ≥ 2`. -/
theorem half_mul_logb_le_logb_factorial {b n : ℕ} (hb : 1 < b) (hn : 2 ≤ n) :
    ((n / 2 : ℕ) : ℝ) * Real.logb (b : ℝ) ((n / 2 : ℕ) : ℝ) ≤
      Real.logb (b : ℝ) ((Nat.factorial n : ℕ) : ℝ) := by
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hkpos : (0 : ℝ) < ((n / 2 : ℕ) : ℝ) := by
    have : 0 < n / 2 := by omega
    exact_mod_cast this
  have hpowpos : (0 : ℝ) < ((n / 2 : ℕ) : ℝ) ^ (n / 2) := pow_pos hkpos _
  have hle : ((n / 2 : ℕ) : ℝ) ^ (n / 2) ≤ ((Nat.factorial n : ℕ) : ℝ) := by
    exact_mod_cast half_pow_half_le_factorial n
  rw [← Real.logb_pow]
  exact Real.logb_le_logb_of_le hb1 hpowpos hle

/-- Any strictly monotone endomorphism of `Fin n` is the identity. -/
private theorem eq_id_of_strictMono_fin {n : ℕ} {f : Fin n → Fin n} (hf : StrictMono f) :
    ∀ i : Fin n, f i = i := by
  have hge : ∀ (k : ℕ) (hk : k < n), k ≤ (f ⟨k, hk⟩).val := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have hk' : k < n := Nat.lt_of_succ_lt hk
      have h1 := ih hk'
      have hlt : f ⟨k, hk'⟩ < f ⟨k + 1, hk⟩ := hf (Nat.lt_succ_self k)
      change (f ⟨k, hk'⟩).val < (f ⟨k + 1, hk⟩).val at hlt
      omega
  have hle : ∀ (d : ℕ) (i : Fin n), n - 1 - i.val = d → (f i).val ≤ i.val := by
    intro d
    induction d with
    | zero =>
      intro i hi
      have hhi : i.val = n - 1 := by omega
      have hlt := (f i).isLt
      omega
    | succ d ih =>
      intro i hi
      have hisucc : i.val + 1 < n := by omega
      have hj : (f ⟨i.val + 1, hisucc⟩).val ≤ i.val + 1 :=
        ih ⟨i.val + 1, hisucc⟩ (by dsimp; omega)
      have hlt : f i < f ⟨i.val + 1, hisucc⟩ := hf (Nat.lt_succ_self i.val)
      change (f i).val < (f ⟨i.val + 1, hisucc⟩).val at hlt
      omega
  intro i
  ext
  have h1 : i.val ≤ (f i).val := by
    simpa using hge i.val i.isLt
  have h2 := hle (n - 1 - i.val) i rfl
  omega

/-- Any two distinct permutations `σ ≠ τ` of `Fin n` have an inversion pair `(i, j)` with
`(σ i).val < (σ j).val` and `(τ j).val < (τ i).val`. -/
theorem exists_inversion_of_perm_ne {n : ℕ} {σ τ : Equiv.Perm (Fin n)} (hne : σ ≠ τ) :
    ∃ i j : Fin n, (σ i).val < (σ j).val ∧ (τ j).val < (τ i).val := by
  by_contra hno
  push Not at hno
  have hmono : StrictMono (fun k : Fin n => τ (σ.symm k)) := by
    intro a b hab
    let i := σ.symm a
    let j := σ.symm b
    have hσlt : (σ i).val < (σ j).val := by
      simpa [i, j] using hab
    have hτle : (τ i).val ≤ (τ j).val := hno i j hσlt
    have hτne : τ i ≠ τ j := by
      intro hEq
      have hij : i = j := τ.injective hEq
      have hab' : a = b := by
        calc
          a = σ i := (σ.apply_symm_apply a).symm
          _ = σ j := congrArg σ hij
          _ = b := σ.apply_symm_apply b
      exact ne_of_lt hab hab'
    exact lt_of_le_of_ne hτle hτne
  have hid := eq_id_of_strictMono_fin hmono
  apply hne
  exact Equiv.ext fun i => by
    have := hid (σ i)
    simpa using this.symm

/-- Geometric sum identity on `Fin k`: `(∑ i : Fin k, 2 ^ i.val) + 1 = 2 ^ k`. -/
theorem sum_two_pow_fin (k : ℕ) : (∑ i : Fin k, 2 ^ i.val) + 1 = 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, pow_succ]
    omega

/-- Binary expansion identity on `Fin k`: every `m < 2 ^ k` equals the sum of `2 ^ i` over its
set bits `Nat.testBit m i`. -/
theorem sum_two_pow_testBit :
    ∀ (k m : ℕ), m < 2 ^ k →
      (∑ i ∈ Finset.univ.filter (fun i : Fin k => Nat.testBit m i.val), 2 ^ i.val) = m
  | 0, m, hm => by
    have hm0 : m = 0 := by simpa using hm
    subst hm0
    simp
  | k + 1, m, hm => by
    have hdivLt : m / 2 < 2 ^ k := by
      rw [pow_succ] at hm
      omega
    have ih := sum_two_pow_testBit k (m / 2) hdivLt
    rw [Finset.sum_filter, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ', Nat.testBit_zero,
      Nat.testBit_succ]
    have hmul :
        (∑ x : Fin k, if Nat.testBit (m / 2) x.val then 2 * 2 ^ x.val else 0) =
          2 * ∑ x : Fin k, if Nat.testBit (m / 2) x.val then 2 ^ x.val else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      split_ifs <;> ring
    rw [hmul, ← Finset.sum_filter, ih]
    have hmod : (if decide (m % 2 = 1) = true then 1 else 0) = m % 2 := by
      by_cases h1 : m % 2 = 1
      · simp [h1]
      · have h0 : m % 2 = 0 := by omega
        simp [h0]
    rw [hmod]
    omega

end CombinatorialHelpers

/-! ## Section 3: Unconditional Path-Connected Component Counts via IVT -/

section ComponentCounts

/-- **Element Distinctness** in `ℝ^n`: `ED_n = {x ∈ ℝ^n | ∀ i ≠ j, x i ≠ x j}`. -/
def elementDistinctnessSet (n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∀ i j : Fin n, i ≠ j → x i ≠ x j}

/-- Canonical permutation chamber witness `x_i = (σ i).val` for `ElementDistinctness`. -/
def permWitness {n : ℕ} (σ : Equiv.Perm (Fin n)) : Fin n → ℝ :=
  fun i => ((σ i).val : ℝ)

/-- **Unconditional `ElementDistinctness` Component Bound (`#β₀(ED_n) ≥ n!`):** the `n!`
permutation chambers are pairwise path-separated inside `ED_n` via the Intermediate Value Theorem.
-/
theorem hasAtLeastComponents_elementDistinctness (n : ℕ) :
    HasAtLeastComponents (elementDistinctnessSet n) (Nat.factorial n) := by
  have hcard : Fintype.card (Equiv.Perm (Fin n)) = Nat.factorial n := by
    rw [Fintype.card_perm, Fintype.card_fin]
  rw [← hcard]
  apply hasAtLeastComponents_of_witnesses permWitness
  · intro σ i j hij hEq
    have hval : (σ i).val = (σ j).val := Nat.cast_injective hEq
    exact hij (σ.injective (Fin.ext hval))
  · intro σ τ hne
    obtain ⟨i, j, hσlt, hτlt⟩ := exists_inversion_of_perm_ne hne
    have hij : i ≠ j := by
      intro hEq
      subst hEq
      exact lt_irrefl _ hσlt
    let f : (Fin n → ℝ) → ℝ := fun x => x i - x j
    have hfCont : Continuous f := (continuous_apply i).sub (continuous_apply j)
    have hfNe : ∀ z ∈ elementDistinctnessSet n, f z ≠ 0 := by
      intro z hz h0
      exact hz i j hij (sub_eq_zero.mp h0)
    have hσNeg : f (permWitness σ) < 0 := by
      have hlt : ((σ i).val : ℝ) < ((σ j).val : ℝ) := Nat.cast_lt.mpr hσlt
      dsimp only [f, permWitness]
      linarith
    have hτPos : 0 < f (permWitness τ) := by
      have hlt : ((τ j).val : ℝ) < ((τ i).val : ℝ) := Nat.cast_lt.mpr hτlt
      dsimp only [f, permWitness]
      linarith
    exact not_joinedIn_of_continuous_ne_zero hfCont hfNe hσNeg hτPos

/-- **Set Disjointness** in `ℝ^{2n}`: `DISJ_n = {(x, y) ∈ ℝ^{2n} | ∀ i j, x i ≠ y j}`. -/
def setDisjointnessSet (n : ℕ) : Set (Fin (n + n) → ℝ) :=
  {z | ∀ i j : Fin n, z (Fin.castAdd n i) ≠ z (Fin.natAdd n j)}

/-- Canonical permutation witness for `SetDisjointness`: `x_i = 2 * (σ i).val`,
`y_j = 2 * j.val + 1`. -/
def disjWitness {n : ℕ} (σ : Equiv.Perm (Fin n)) : Fin (n + n) → ℝ :=
  fun k =>
    if hk : k.val < n then (2 * (σ ⟨k.val, hk⟩).val : ℝ)
    else (2 * (k.val - n) + 1 : ℝ)

/-- **Unconditional `SetDisjointness` Component Bound (`#β₀(DISJ_n) ≥ n!`):** proved via IVT on
`x_i - y_j`. -/
theorem hasAtLeastComponents_setDisjointness (n : ℕ) :
    HasAtLeastComponents (setDisjointnessSet n) (Nat.factorial n) := by
  have hcard : Fintype.card (Equiv.Perm (Fin n)) = Nat.factorial n := by
    rw [Fintype.card_perm, Fintype.card_fin]
  rw [← hcard]
  apply hasAtLeastComponents_of_witnesses disjWitness
  · intro σ i j hEq
    have hx : disjWitness σ (Fin.castAdd n i) = (2 * (σ i).val : ℝ) := by
      simp [disjWitness, i.isLt]
    have hy : disjWitness σ (Fin.natAdd n j) = (2 * j.val + 1 : ℝ) := by
      simp [disjWitness]
    rw [hx, hy] at hEq
    have hnat : 2 * (σ i).val = 2 * j.val + 1 := by exact_mod_cast hEq
    omega
  · intro σ τ hne
    have hex : ∃ i : Fin n, σ i ≠ τ i := by
      by_contra hall
      push Not at hall
      apply hne
      ext i
      exact congrArg Fin.val (hall i)
    obtain ⟨i, hi⟩ := hex
    have hvalNe : (σ i).val ≠ (τ i).val := fun h => hi (Fin.ext h)
    have hsepDir : ∀ (α β : Equiv.Perm (Fin n)), (α i).val < (β i).val →
        ¬ JoinedIn (setDisjointnessSet n) (disjWitness α) (disjWitness β) := by
      intro α β hlt
      let j : Fin n := α i
      let f : (Fin (n + n) → ℝ) → ℝ := fun z => z (Fin.castAdd n i) - z (Fin.natAdd n j)
      have hfCont : Continuous f :=
        (continuous_apply (Fin.castAdd n i)).sub (continuous_apply (Fin.natAdd n j))
      have hfNe : ∀ z ∈ setDisjointnessSet n, f z ≠ 0 := by
        intro z hz h0
        exact hz i j (sub_eq_zero.mp h0)
      have hαNeg : f (disjWitness α) < 0 := by
        have hx : disjWitness α (Fin.castAdd n i) = (2 * (α i).val : ℝ) := by
          simp [disjWitness, i.isLt]
        have hy : disjWitness α (Fin.natAdd n j) = (2 * (α i).val + 1 : ℝ) := by
          simp [disjWitness, j]
        dsimp only [f]
        rw [hx, hy]
        linarith
      have hβPos : 0 < f (disjWitness β) := by
        have hx : disjWitness β (Fin.castAdd n i) = (2 * (β i).val : ℝ) := by
          simp [disjWitness, i.isLt]
        have hy : disjWitness β (Fin.natAdd n j) = (2 * (α i).val + 1 : ℝ) := by
          simp [disjWitness, j]
        have hstep : ((α i).val : ℝ) + 1 ≤ ((β i).val : ℝ) := by exact_mod_cast hlt
        dsimp only [f]
        rw [hx, hy]
        linarith
      exact not_joinedIn_of_continuous_ne_zero hfCont hfNe hαNeg hβPos
    rcases lt_or_gt_of_ne hvalNe with hlt | hgt
    · exact hsepDir σ τ hlt
    · intro hjoin
      exact hsepDir τ σ hgt hjoin.symm

/-- **Fixed-Set Equality** in `ℝ^n`: membership in the permutation orbit of `{0, …, n - 1}`. -/
def fixedSetEqualitySet (n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∃ σ : Equiv.Perm (Fin n), x = permWitness σ}

/-- **Unconditional Fixed-Set Equality Component Bound (`#β₀(SETEQ_n) ≥ n!`):** every two
distinct permutations are separated by a half-integer coordinate hyperplane. -/
theorem hasAtLeastComponents_fixedSetEquality (n : ℕ) :
    HasAtLeastComponents (fixedSetEqualitySet n) (Nat.factorial n) := by
  have hcard : Fintype.card (Equiv.Perm (Fin n)) = Nat.factorial n := by
    rw [Fintype.card_perm, Fintype.card_fin]
  rw [← hcard]
  apply hasAtLeastComponents_of_witnesses permWitness
  · intro σ
    exact ⟨σ, rfl⟩
  · intro σ τ hne
    have hex : ∃ i : Fin n, σ i ≠ τ i := by
      by_contra hall
      push Not at hall
      apply hne
      ext i
      exact congrArg Fin.val (hall i)
    obtain ⟨i, hi⟩ := hex
    have hvalNe : (σ i).val ≠ (τ i).val := fun h => hi (Fin.ext h)
    have hsepDir : ∀ (α β : Equiv.Perm (Fin n)), (α i).val < (β i).val →
        ¬ JoinedIn (fixedSetEqualitySet n) (permWitness α) (permWitness β) := by
      intro α β hlt
      let f : (Fin n → ℝ) → ℝ := fun z => z i - (((α i).val : ℝ) + (1 / 2 : ℝ))
      have hfCont : Continuous f := (continuous_apply i).sub continuous_const
      have hfNe : ∀ z ∈ fixedSetEqualitySet n, f z ≠ 0 := by
        rintro z ⟨γ, rfl⟩ h0
        dsimp only [f, permWitness] at h0
        have h2 : (2 * (γ i).val : ℝ) = (2 * (α i).val + 1 : ℝ) := by linarith
        have hnat : 2 * (γ i).val = 2 * (α i).val + 1 := by exact_mod_cast h2
        omega
      have hαNeg : f (permWitness α) < 0 := by
        dsimp only [f, permWitness]
        linarith
      have hβPos : 0 < f (permWitness β) := by
        have hstep : ((α i).val : ℝ) + 1 ≤ ((β i).val : ℝ) := by exact_mod_cast hlt
        dsimp only [f, permWitness]
        linarith
      exact not_joinedIn_of_continuous_ne_zero hfCont hfNe hαNeg hβPos
    rcases lt_or_gt_of_ne hvalNe with hlt | hgt
    · exact hsepDir σ τ hlt
    · intro hjoin
      exact hsepDir τ σ hgt hjoin.symm

/-- **`ε`-Separated / Closest Pair** in `ℝ^n`: `{x ∈ ℝ^n | ∀ i ≠ j, ε < |x i - x j|}`. -/
def closestPairFarSet (n : ℕ) (ε : ℝ) : Set (Fin n → ℝ) :=
  {x | ∀ i j : Fin n, i ≠ j → ε < |x i - x j|}

/-- **Unconditional Closest Pair Component Bound (`#β₀(CP_{n,ε}) ≥ n!` for `ε ≥ 0`):** rescaling
the permutation witnesses by `ε + 1` separates all `n!` chambers. -/
theorem hasAtLeastComponents_closestPairFar (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    HasAtLeastComponents (closestPairFarSet n ε) (Nat.factorial n) := by
  have hcard : Fintype.card (Equiv.Perm (Fin n)) = Nat.factorial n := by
    rw [Fintype.card_perm, Fintype.card_fin]
  rw [← hcard]
  let w : Equiv.Perm (Fin n) → (Fin n → ℝ) := fun σ i => (ε + 1) * ((σ i).val : ℝ)
  apply hasAtLeastComponents_of_witnesses w
  · intro σ i j hij
    have hne : (σ i).val ≠ (σ j).val := fun h => hij (σ.injective (Fin.ext h))
    have hgap : (1 : ℝ) ≤ |((σ i).val : ℝ) - ((σ j).val : ℝ)| := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : ((σ i).val : ℝ) + 1 ≤ ((σ j).val : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]
        linarith
      · have h1 : ((σ j).val : ℝ) + 1 ≤ ((σ i).val : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]
        linarith
    have hfac : |w σ i - w σ j| = (ε + 1) * |((σ i).val : ℝ) - ((σ j).val : ℝ)| := by
      dsimp only [w]
      rw [← mul_sub, abs_mul, abs_of_pos (by linarith)]
    rw [hfac]
    nlinarith
  · intro σ τ hne
    obtain ⟨i, j, hσlt, hτlt⟩ := exists_inversion_of_perm_ne hne
    have hij : i ≠ j := by
      intro hEq
      subst hEq
      exact lt_irrefl _ hσlt
    let f : (Fin n → ℝ) → ℝ := fun x => x i - x j
    have hfCont : Continuous f := (continuous_apply i).sub (continuous_apply j)
    have hfNe : ∀ z ∈ closestPairFarSet n ε, f z ≠ 0 := by
      intro z hz h0
      have hgt := hz i j hij
      change z i - z j = 0 at h0
      rw [h0, abs_zero] at hgt
      linarith
    have hσNeg : f (w σ) < 0 := by
      have hlt : ((σ i).val : ℝ) < ((σ j).val : ℝ) := Nat.cast_lt.mpr hσlt
      dsimp only [f, w]
      nlinarith
    have hτPos : 0 < f (w τ) := by
      have hlt : ((τ j).val : ℝ) < ((τ i).val : ℝ) := Nat.cast_lt.mpr hτlt
      dsimp only [f, w]
      nlinarith
    exact not_joinedIn_of_continuous_ne_zero hfCont hfNe hσNeg hτPos

/-- **Hypercube Membership** `{0, 1}^n ⊆ ℝ^n`. -/
def hypercubeSet (n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∀ i : Fin n, x i = 0 ∨ x i = 1}

/-- **Unconditional Hypercube Component Bound (`#β₀({0, 1}^n) ≥ 2^n`):** the `2^n` vertices are
pairwise separated by coordinate hyperplanes `x_i = 1 / 2`. -/
theorem hasAtLeastComponents_hypercube (n : ℕ) :
    HasAtLeastComponents (hypercubeSet n) (2 ^ n) := by
  have hcard : Fintype.card (Fin n → Bool) = 2 ^ n := by
    simp
  rw [← hcard]
  let w : (Fin n → Bool) → (Fin n → ℝ) := fun b i => if b i then 1 else 0
  apply hasAtLeastComponents_of_witnesses w
  · intro b i
    cases hb : b i <;> simp [w, hb]
  · intro b₁ b₂ hne
    have hex : ∃ i : Fin n, b₁ i ≠ b₂ i := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    obtain ⟨i, hi⟩ := hex
    let f : (Fin n → ℝ) → ℝ := fun x => x i - (1 / 2 : ℝ)
    have hfCont : Continuous f := (continuous_apply i).sub continuous_const
    have hfNe : ∀ z ∈ hypercubeSet n, f z ≠ 0 := by
      intro z hz h0
      rcases hz i with hzi | hzi <;> dsimp only [f] at h0 <;> linarith
    cases hb1 : b₁ i <;> cases hb2 : b₂ i
    · exact absurd (hb1.trans hb2.symm) hi
    · exact not_joinedIn_of_continuous_ne_zero hfCont hfNe
        (by dsimp [f, w]; rw [hb1]; norm_num) (by dsimp [f, w]; rw [hb2]; norm_num)
    · intro hjoin
      exact not_joinedIn_of_continuous_ne_zero hfCont hfNe
        (by dsimp [f, w]; rw [hb2]; norm_num) (by dsimp [f, w]; rw [hb1]; norm_num) hjoin.symm
    · exact absurd (hb1.trans hb2.symm) hi

/-- **Knapsack / Subset-Sum** in `ℝ^n`: `KNAPSACK_n = {x ∈ ℝ^n | ∃ S, ∑ i ∈ S, x i = 1}`. -/
def knapsackSet (n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∃ S : Finset (Fin n), ∑ i ∈ S, x i = 1}

/-- Witness point in `ℝ^n \ KNAPSACK_n` indexed by `a : Fin (n / 2) → Fin (2 ^ (n / 2))`:
the first `k = n / 2` coordinates encode powers of two `2^i / M` (`M = 4 * 2^k`) and the next `k`
coordinates encode `1 - (a_j + 1/2) / M`. -/
noncomputable def knapsackWitness (n : ℕ) (a : Fin (n / 2) → Fin (2 ^ (n / 2))) : Fin n → ℝ :=
  let k := n / 2
  let M : ℝ := 4 * ((2 ^ k : ℕ) : ℝ)
  fun t =>
    if h1 : t.val < k then ((2 ^ t.val : ℕ) : ℝ) / M
    else if h2 : t.val < k + k then
      1 - (((a ⟨t.val - k, by omega⟩).val : ℝ) + (1 / 2 : ℝ)) / M
    else 0

/-- **Unconditional Dobkin–Lipton / Ben-Or Knapsack Complement Component Bound
(`#β₀(ℝ^n \ KNAPSACK_n) ≥ 2 ^ ((n / 2) ^ 2)`):** proves `2 ^ (Ω(n²))` pairwise path-separated
chambers in the complement of `KNAPSACK_n` using only elementary binary representations and IVT.
-/
theorem hasAtLeastComponents_knapsack_compl (n : ℕ) :
    HasAtLeastComponents (knapsackSet n)ᶜ (2 ^ ((n / 2) ^ 2)) := by
  set k := n / 2
  have h2k : k + k ≤ n := by omega
  let M : ℝ := 4 * ((2 ^ k : ℕ) : ℝ)
  have h2kPos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  have hMPos : 0 < M := by positivity
  have hcard : Fintype.card (Fin k → Fin (2 ^ k)) = 2 ^ (k ^ 2) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul, sq]
  rw [← hcard]
  apply hasAtLeastComponents_of_witnesses (knapsackWitness n)
  · intro a hmem
    obtain ⟨T, hTsum⟩ := hmem
    let Tx : Finset (Fin k) := Finset.univ.filter fun i => (⟨i.val, by omega⟩ : Fin n) ∈ T
    let Ty : Finset (Fin k) := Finset.univ.filter fun j => (⟨k + j.val, by omega⟩ : Fin n) ∈ T
    have hsplitSum : (∑ t ∈ T, knapsackWitness n a t) =
        ((∑ i ∈ Tx, 2 ^ i.val : ℕ) : ℝ) / M +
          ∑ j ∈ Ty, (1 - (((a j).val : ℝ) + (1 / 2 : ℝ)) / M) := by
      let fx : Fin k → Fin n := fun i => ⟨i.val, by omega⟩
      let fy : Fin k → Fin n := fun j => ⟨k + j.val, by omega⟩
      have hfxInj : Function.Injective fx := fun i₁ i₂ h =>
        Fin.ext (by simpa [fx] using congrArg Fin.val h)
      have hfyInj : Function.Injective fy := fun j₁ j₂ h => by
        have hval := congrArg Fin.val h
        dsimp [fy] at hval
        exact Fin.ext (by omega)
      let Sx : Finset (Fin n) := Tx.image fx
      let Sy : Finset (Fin n) := Ty.image fy
      have hdisj : Disjoint Sx Sy := by
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ht1
        obtain ⟨j, -, hEq⟩ := Finset.mem_image.mp ht2
        have hval := congrArg Fin.val hEq
        dsimp [fx, fy] at hval
        omega
      have hsub : Sx ∪ Sy ⊆ T := by
        intro t ht
        rcases Finset.mem_union.mp ht with h1 | h2
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h1
          exact (Finset.mem_filter.mp hi).2
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h2
          exact (Finset.mem_filter.mp hj).2
      have hrestZero : ∀ t ∈ T, t ∉ Sx ∪ Sy → knapsackWitness n a t = 0 := by
        intro t ht hnot
        by_cases h1 : t.val < k
        · exfalso
          apply hnot
          refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨t.val, h1⟩, ?_, Fin.ext rfl⟩)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
        · by_cases h2 : t.val < k + k
          · exfalso
            apply hnot
            refine Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨⟨t.val - k, by omega⟩, ?_, Fin.ext (by dsimp [fy]; omega)⟩)
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            convert ht using 1
            ext
            dsimp
            omega
          · simp [knapsackWitness, k, h1, h2]
      rw [← Finset.sum_subset hsub hrestZero, Finset.sum_union hdisj]
      rw [Finset.sum_image (fun i₁ _ i₂ _ h => hfxInj h),
        Finset.sum_image (fun j₁ _ j₂ _ h => hfyInj h)]
      congr 1
      · rw [Nat.cast_sum, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i _
        simp [knapsackWitness, fx, k, M, i.isLt]
      · apply Finset.sum_congr rfl
        intro j _
        have hge : ¬ k + j.val < k := by omega
        have hlt : k + j.val < k + k := by omega
        simp only [knapsackWitness, fy, k, M, hge, hlt, ↓reduceDIte, Nat.add_sub_cancel_left]
    rw [hsplitSum] at hTsum
    set sx : ℕ := ∑ i ∈ Tx, 2 ^ i.val
    have hsxLt : sx < 2 ^ k := by
      have hle : sx ≤ ∑ i : Fin k, 2 ^ i.val :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      have hgeom := sum_two_pow_fin k
      omega
    have hsxR : (sx : ℝ) / M < (1 / 4 : ℝ) := by
      rw [div_lt_iff₀ hMPos]
      have hltR : (sx : ℝ) < ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast hsxLt
      dsimp only [M]
      linarith
    have hsxNonneg : 0 ≤ (sx : ℝ) / M := div_nonneg (Nat.cast_nonneg sx) (le_of_lt hMPos)
    have htermGt : ∀ j : Fin k, (3 / 4 : ℝ) < 1 - (((a j).val : ℝ) + (1 / 2 : ℝ)) / M := by
      intro j
      have haj : (a j).val + 1 ≤ 2 ^ k := (a j).isLt
      have hajR : ((a j).val : ℝ) + (1 / 2 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by
        have h1 : ((a j).val : ℝ) + 1 ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast haj
        linarith
      have hdiv : (((a j).val : ℝ) + (1 / 2 : ℝ)) / M < (1 / 4 : ℝ) := by
        rw [div_lt_iff₀ hMPos]
        dsimp only [M]
        linarith
      linarith
    by_cases hcard0 : Ty.card = 0
    · have hTyEmpty : Ty = ∅ := Finset.card_eq_zero.mp hcard0
      rw [hTyEmpty, Finset.sum_empty, add_zero] at hTsum
      linarith
    · by_cases hcard1 : Ty.card = 1
      · obtain ⟨j, hTyEq⟩ := Finset.card_eq_one.mp hcard1
        rw [hTyEq, Finset.sum_singleton] at hTsum
        have hdiff0 : ((sx : ℝ) - (((a j).val : ℝ) + (1 / 2 : ℝ))) / M = 0 := by
          have : (sx : ℝ) / M - (((a j).val : ℝ) + (1 / 2 : ℝ)) / M = 0 := by linarith
          rwa [sub_div]
        have hnum0 : (sx : ℝ) - (((a j).val : ℝ) + (1 / 2 : ℝ)) = 0 :=
          (div_eq_zero_iff.mp hdiff0).resolve_right (ne_of_gt hMPos)
        have h2 : (2 * sx : ℝ) = (2 * (a j).val + 1 : ℝ) := by linarith
        have hnat : 2 * sx = 2 * (a j).val + 1 := by exact_mod_cast h2
        omega
      · have hcard2 : 2 ≤ Ty.card := by omega
        have hsumTy : (Ty.card : ℝ) * (3 / 4 : ℝ) ≤
            ∑ j ∈ Ty, (1 - (((a j).val : ℝ) + (1 / 2 : ℝ)) / M) := by
          calc
            (Ty.card : ℝ) * (3 / 4 : ℝ) = ∑ _j ∈ Ty, (3 / 4 : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ j ∈ Ty, (1 - (((a j).val : ℝ) + (1 / 2 : ℝ)) / M) :=
              Finset.sum_le_sum fun j _ => le_of_lt (htermGt j)
        have hcard2R : (2 : ℝ) ≤ (Ty.card : ℝ) := by exact_mod_cast hcard2
        linarith
  · intro a b hne
    have hex : ∃ j : Fin k, a j ≠ b j := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    obtain ⟨j, hj⟩ := hex
    have hvalNe : (a j).val ≠ (b j).val := fun h => hj (Fin.ext h)
    have hsepDir : ∀ (α β : Fin k → Fin (2 ^ k)), (α j).val < (β j).val →
        ¬ JoinedIn (knapsackSet n)ᶜ (knapsackWitness n β) (knapsackWitness n α) := by
      intro α β hlt
      let Sx : Finset (Fin k) :=
        Finset.univ.filter fun i : Fin k => Nat.testBit (β j).val i.val
      let fx : Fin k → Fin n := fun i => ⟨i.val, by omega⟩
      have hfxInj : Function.Injective fx := fun i₁ i₂ h =>
        Fin.ext (by simpa [fx] using congrArg Fin.val h)
      let yIdx : Fin n := ⟨k + j.val, by omega⟩
      have hyNotMem : yIdx ∉ Sx.image fx := by
        intro hmem
        obtain ⟨i, -, hEq⟩ := Finset.mem_image.mp hmem
        have hval := congrArg Fin.val hEq
        dsimp [fx, yIdx] at hval
        omega
      let T : Finset (Fin n) := insert yIdx (Sx.image fx)
      let F : (Fin n → ℝ) → ℝ := fun z => (∑ t ∈ T, z t) - 1
      have hFCont : Continuous F :=
        (continuous_finsetSum T fun t _ => continuous_apply t).sub continuous_const
      have hFNe : ∀ z ∈ (knapsackSet n)ᶜ, F z ≠ 0 := by
        intro z hz h0
        exact hz ⟨T, sub_eq_zero.mp h0⟩
      have hsumBin : (∑ i ∈ Sx, 2 ^ i.val) = (β j).val :=
        sum_two_pow_testBit k (β j).val (β j).isLt
      have hEval : ∀ γ : Fin k → Fin (2 ^ k),
          F (knapsackWitness n γ) = (((β j).val : ℝ) - ((γ j).val : ℝ) - (1 / 2 : ℝ)) / M := by
        intro γ
        dsimp only [F, T]
        rw [Finset.sum_insert hyNotMem, Finset.sum_image (fun i₁ _ i₂ _ h => hfxInj h)]
        have hyVal : knapsackWitness n γ yIdx =
            1 - (((γ j).val : ℝ) + (1 / 2 : ℝ)) / M := by
          have hge : ¬ k + j.val < k := by omega
          have hlt2 : k + j.val < k + k := by omega
          simp only [knapsackWitness, yIdx, k, M, hge, hlt2, ↓reduceDIte, Nat.add_sub_cancel_left]
        have hxSum : (∑ i ∈ Sx, knapsackWitness n γ (fx i)) = ((β j).val : ℝ) / M := by
          have h1 : (∑ i ∈ Sx, knapsackWitness n γ (fx i)) =
              ∑ i ∈ Sx, ((2 ^ i.val : ℕ) : ℝ) / M := by
            apply Finset.sum_congr rfl
            intro i _
            simp [knapsackWitness, fx, k, M, i.isLt]
          rw [h1, ← Finset.sum_div, ← Nat.cast_sum, hsumBin]
        rw [hyVal, hxSum]
        ring
      have hβNeg : F (knapsackWitness n β) < 0 := by
        rw [hEval β]
        have hnum : (((β j).val : ℝ) - ((β j).val : ℝ) - (1 / 2 : ℝ)) < 0 := by linarith
        exact div_neg_of_neg_of_pos hnum hMPos
      have hαPos : 0 < F (knapsackWitness n α) := by
        rw [hEval α]
        have hstep : ((α j).val : ℝ) + 1 ≤ ((β j).val : ℝ) := by exact_mod_cast hlt
        have hnum : 0 < (((β j).val : ℝ) - ((α j).val : ℝ) - (1 / 2 : ℝ)) := by linarith
        exact div_pos hnum hMPos
      exact not_joinedIn_of_continuous_ne_zero hFCont hFNe hβNeg hαPos
    rcases lt_or_gt_of_ne hvalNe with hlt | hgt
    · intro hjoin
      exact hsepDir a b hlt hjoin.symm
    · exact hsepDir b a hgt

end ComponentCounts

/-! ## Section 4: Flagship `Ω(n log n)` and `Ω(n²)` Lower Bounds -/

section FlagshipLowerBounds

/-- **Unconditional Linear Decision Tree `Ω(n log n)` Lower Bound for Element Distinctness:**
for `n ≥ 2`, any linear `ADT` deciding `ED_n` has depth `≥ (n / 2) * log₃(n / 2)`. -/
theorem elementDistinctness_linearADT_lb {n : ℕ} (hn : 2 ≤ n) (T : ADT ℝ n) (hlin : T.IsLinear)
    (hdec : T.acceptSet = elementDistinctnessSet n) :
    ((n / 2 : ℕ) : ℝ) * Real.logb 3 ((n / 2 : ℕ) : ℝ) ≤ (T.depth : ℝ) := by
  have hcomp : HasAtLeastComponents T.acceptSet (Nat.factorial n) :=
    hdec ▸ hasAtLeastComponents_elementDistinctness n
  calc
    ((n / 2 : ℕ) : ℝ) * Real.logb 3 ((n / 2 : ℕ) : ℝ)
        ≤ Real.logb 3 ((Nat.factorial n : ℕ) : ℝ) :=
      half_mul_logb_le_logb_factorial (b := 3) (by omega) hn
    _ ≤ (T.depth : ℝ) := linearADT_depth_ge_logb3 (Nat.factorial_pos n) T hlin hcomp

/-- **Ben-Or (1983) `Ω(n log n)` Division-Free `ACT` Lower Bound for Element Distinctness:**
under `MilnorThomRealBound 2`, for `n ≥ 2`, any division-free `ACT` deciding `ED_n` has depth
`≥ ((n / 2) * log₂(n / 2) - 2n) / 4`. -/
theorem elementDistinctness_act_divFree_lb (hMT : MilnorThomRealBound 2) {n : ℕ} (hn : 2 ≤ n)
    (T : ACT ℝ n) (hdf : T.IsDivFree) (hdec : T.acceptSet = elementDistinctnessSet n) :
    (((n / 2 : ℕ) : ℝ) * Real.logb 2 ((n / 2 : ℕ) : ℝ) - 2 * (n : ℝ)) / 4 ≤ (T.depth : ℝ) := by
  have hcomp : HasAtLeastComponents T.acceptSet (Nat.factorial n) :=
    hdec ▸ hasAtLeastComponents_elementDistinctness n
  have h1 := half_mul_logb_le_logb_factorial (b := 2) (by omega) hn
  have h2 := act_divFree_depth_ge_logb2 hMT (by omega) (Nat.factorial_pos n) T hdf (Or.inl hcomp)
  linarith

/-- **Ben-Or (1983) `Ω(n log n)` General `ACT` Lower Bound for Element Distinctness:**
under `MilnorThomRealBound 2`, for `n ≥ 2`, any well-defined `ACT` (with `+`, `-`, `*`, `/`)
deciding `ED_n` has depth `≥ ((n / 2) * log₂(n / 2) - 2n) / 6`. -/
theorem elementDistinctness_act_general_lb (hMT : MilnorThomRealBound 2) {n : ℕ} (hn : 2 ≤ n)
    (T : ACT ℝ n) (hwd : T.WellDefined) (hdec : T.acceptSet = elementDistinctnessSet n) :
    (((n / 2 : ℕ) : ℝ) * Real.logb 2 ((n / 2 : ℕ) : ℝ) - 2 * (n : ℝ)) / 6 ≤ (T.depth : ℝ) := by
  have hcomp : HasAtLeastComponents T.acceptSet (Nat.factorial n) :=
    hdec ▸ hasAtLeastComponents_elementDistinctness n
  have h1 := half_mul_logb_le_logb_factorial (b := 2) (by omega) hn
  have h2 := act_general_depth_ge_logb2 hMT (by omega) (Nat.factorial_pos n) T hwd (Or.inl hcomp)
  linarith

/-- **Unconditional Linear Decision Tree `Ω(n log n)` Lower Bound for Set Disjointness:**
for `n ≥ 2`, any linear `ADT` deciding `DISJ_n` on `ℝ^{2n}` has depth `≥ (n / 2) * log₃(n / 2)`.
-/
theorem setDisjointness_linearADT_lb {n : ℕ} (hn : 2 ≤ n) (T : ADT ℝ (n + n)) (hlin : T.IsLinear)
    (hdec : T.acceptSet = setDisjointnessSet n) :
    ((n / 2 : ℕ) : ℝ) * Real.logb 3 ((n / 2 : ℕ) : ℝ) ≤ (T.depth : ℝ) := by
  have hcomp : HasAtLeastComponents T.acceptSet (Nat.factorial n) :=
    hdec ▸ hasAtLeastComponents_setDisjointness n
  calc
    ((n / 2 : ℕ) : ℝ) * Real.logb 3 ((n / 2 : ℕ) : ℝ)
        ≤ Real.logb 3 ((Nat.factorial n : ℕ) : ℝ) :=
      half_mul_logb_le_logb_factorial (b := 3) (by omega) hn
    _ ≤ (T.depth : ℝ) := linearADT_depth_ge_logb3 (Nat.factorial_pos n) T hlin hcomp

/-- **Ben-Or (1983) `Ω(n log n)` General `ACT` Lower Bound for Set Disjointness:** under
`MilnorThomRealBound 2`, for `n ≥ 2`, any well-defined `ACT` deciding `DISJ_n` on `ℝ^{2n}` has
depth `≥ ((n / 2) * log₂(n / 2) - 4n) / 6`. -/
theorem setDisjointness_act_general_lb (hMT : MilnorThomRealBound 2) {n : ℕ} (hn : 2 ≤ n)
    (T : ACT ℝ (n + n)) (hwd : T.WellDefined) (hdec : T.acceptSet = setDisjointnessSet n) :
    (((n / 2 : ℕ) : ℝ) * Real.logb 2 ((n / 2 : ℕ) : ℝ) - 4 * (n : ℝ)) / 6 ≤ (T.depth : ℝ) := by
  have hcomp : HasAtLeastComponents T.acceptSet (Nat.factorial n) :=
    hdec ▸ hasAtLeastComponents_setDisjointness n
  have h1 := half_mul_logb_le_logb_factorial (b := 2) (by omega) hn
  have h2 := act_general_depth_ge_logb2 hMT (by omega) (Nat.factorial_pos n) T hwd (Or.inl hcomp)
  push_cast at h2
  linarith

/-- **Ben-Or (1983) `Ω(n log n)` General `ACT` Lower Bound for Fixed-Set Equality:** under
`MilnorThomRealBound 2`, for `n ≥ 2`, `h ≥ ((n / 2) * log₂(n / 2) - 2n) / 6`. -/
theorem fixedSetEquality_act_general_lb (hMT : MilnorThomRealBound 2) {n : ℕ} (hn : 2 ≤ n)
    (T : ACT ℝ n) (hwd : T.WellDefined) (hdec : T.acceptSet = fixedSetEqualitySet n) :
    (((n / 2 : ℕ) : ℝ) * Real.logb 2 ((n / 2 : ℕ) : ℝ) - 2 * (n : ℝ)) / 6 ≤ (T.depth : ℝ) := by
  have hcomp : HasAtLeastComponents T.acceptSet (Nat.factorial n) :=
    hdec ▸ hasAtLeastComponents_fixedSetEquality n
  have h1 := half_mul_logb_le_logb_factorial (b := 2) (by omega) hn
  have h2 := act_general_depth_ge_logb2 hMT (by omega) (Nat.factorial_pos n) T hwd (Or.inl hcomp)
  linarith

/-- **Ben-Or (1983) `Ω(n log n)` General `ACT` Lower Bound for Closest Pair (`ε ≥ 0`):** under
`MilnorThomRealBound 2`, for `n ≥ 2`, `h ≥ ((n / 2) * log₂(n / 2) - 2n) / 6`. -/
theorem closestPair_act_general_lb (hMT : MilnorThomRealBound 2) {n : ℕ} (hn : 2 ≤ n)
    {ε : ℝ} (hε : 0 ≤ ε) (T : ACT ℝ n) (hwd : T.WellDefined)
    (hdec : T.acceptSet = closestPairFarSet n ε) :
    (((n / 2 : ℕ) : ℝ) * Real.logb 2 ((n / 2 : ℕ) : ℝ) - 2 * (n : ℝ)) / 6 ≤ (T.depth : ℝ) := by
  have hcomp : HasAtLeastComponents T.acceptSet (Nat.factorial n) :=
    hdec ▸ hasAtLeastComponents_closestPairFar n hε
  have h1 := half_mul_logb_le_logb_factorial (b := 2) (by omega) hn
  have h2 := act_general_depth_ge_logb2 hMT (by omega) (Nat.factorial_pos n) T hwd (Or.inl hcomp)
  linarith

/-- **Unconditional Linear Decision Tree `Ω(n)` Lower Bound for `{0, 1}^n` Membership:**
`n * log₃(2) ≤ T.depth`. -/
theorem hypercube_linearADT_lb {n : ℕ} (T : ADT ℝ n) (hlin : T.IsLinear)
    (hdec : T.acceptSet = hypercubeSet n) :
    (n : ℝ) * Real.logb 3 2 ≤ (T.depth : ℝ) := by
  have hcomp : HasAtLeastComponents T.acceptSet (2 ^ n) :=
    hdec ▸ hasAtLeastComponents_hypercube n
  have h1 := linearADT_depth_ge_logb3 (Nat.one_le_two_pow) T hlin hcomp
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow] at h1
  exact h1

/-- **Unconditional Linear Decision Tree `Ω(n²)` Lower Bound for Knapsack (Dobkin–Lipton 1978 /
Ben-Or 1983):** `((n / 2)^2) * log₃(2) ≤ T.depth`. -/
theorem knapsack_linearADT_lb {n : ℕ} (T : ADT ℝ n) (hlin : T.IsLinear)
    (hdec : T.acceptSet = knapsackSet n) :
    (((n / 2) ^ 2 : ℕ) : ℝ) * Real.logb 3 2 ≤ (T.depth : ℝ) := by
  have hcomp : HasAtLeastComponents T.acceptSetᶜ (2 ^ ((n / 2) ^ 2)) :=
    hdec ▸ hasAtLeastComponents_knapsack_compl n
  have h1 := linearADT_depth_ge_logb3_compl (Nat.one_le_two_pow) T hlin hcomp
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow] at h1
  exact h1

/-- **Ben-Or (1983) `Ω(n²)` Division-Free `ACT` Lower Bound for Knapsack:** under
`MilnorThomRealBound 2`, for `n ≥ 1`, `(((n / 2)^2 : ℝ) - 2n) / 4 ≤ T.depth`. -/
theorem knapsack_act_divFree_lb (hMT : MilnorThomRealBound 2) {n : ℕ} (hn : 1 ≤ n)
    (T : ACT ℝ n) (hdf : T.IsDivFree) (hdec : T.acceptSet = knapsackSet n) :
    ((((n / 2) ^ 2 : ℕ) : ℝ) - 2 * (n : ℝ)) / 4 ≤ (T.depth : ℝ) := by
  have hcomp : HasAtLeastComponents T.acceptSetᶜ (2 ^ ((n / 2) ^ 2)) :=
    hdec ▸ hasAtLeastComponents_knapsack_compl n
  have h1 := act_divFree_depth_ge_logb2 hMT hn Nat.one_le_two_pow T hdf (Or.inr hcomp)
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num),
    mul_one] at h1
  exact h1

/-- **Ben-Or (1983) `Ω(n²)` General `ACT` Lower Bound for Knapsack:** under
`MilnorThomRealBound 2`, for `n ≥ 1`, `(((n / 2)^2 : ℝ) - 2n) / 6 ≤ T.depth`. -/
theorem knapsack_act_general_lb (hMT : MilnorThomRealBound 2) {n : ℕ} (hn : 1 ≤ n)
    (T : ACT ℝ n) (hwd : T.WellDefined) (hdec : T.acceptSet = knapsackSet n) :
    ((((n / 2) ^ 2 : ℕ) : ℝ) - 2 * (n : ℝ)) / 6 ≤ (T.depth : ℝ) := by
  have hcomp : HasAtLeastComponents T.acceptSetᶜ (2 ^ ((n / 2) ^ 2)) :=
    hdec ▸ hasAtLeastComponents_knapsack_compl n
  have h1 := act_general_depth_ge_logb2 hMT hn Nat.one_le_two_pow T hwd (Or.inr hcomp)
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num),
    mul_one] at h1
  exact h1

end FlagshipLowerBounds

/-! ## Section 5: Matching `O(n log n)` Merge-Sort `ACT` Upper Bound for Element Distinctness -/

section MatchingUpperBound

/-- Compare input registers `i` and `j` (`n ≤ m`) inside an `ACT` using one subtraction and one
three-way sign branch (depth overhead `2`, division-free). -/
def ACT.cmpInput {K : Type*} {n m : ℕ} (h : n ≤ m) (i j : Fin n)
    (lt eq gt : ACT K (m + 1)) : ACT K m :=
  .compute .sub (.var (i.castLE h)) (.var (j.castLE h))
    (.branch ⟨m, Nat.lt_succ_self m⟩ lt eq gt)

/-- Uniform `ACT` builder polymorphic over the current register count `m ≥ n`. -/
abbrev ACTCont (n : ℕ) := ∀ {m : ℕ}, n ≤ m → ACT ℝ m

/-- Uniform continuation taking a sorted list of input indices to an `ACT` over any `m ≥ n`
registers. -/
abbrev SortCont (n : ℕ) := List (Fin n) → ACTCont n

/-- Depth of `ACT.cmpInput`. -/
theorem ACT.depth_cmpInput {K : Type*} {n m : ℕ} (h : n ≤ m) (i j : Fin n)
    (lt eq gt : ACT K (m + 1)) :
    (ACT.cmpInput h i j lt eq gt).depth = 2 + max lt.depth (max eq.depth gt.depth) := by
  simp [ACT.cmpInput, ACT.depth]
  omega

/-- `ACT.cmpInput` is division-free whenever all three branches are division-free. -/
theorem ACT.isDivFree_cmpInput {K : Type*} {n m : ℕ} (h : n ≤ m) (i j : Fin n)
    {lt eq gt : ACT K (m + 1)} (hlt : lt.IsDivFree) (heq : eq.IsDivFree) (hgt : gt.IsDivFree) :
    (ACT.cmpInput h i j lt eq gt).IsDivFree :=
  ⟨by decide, hlt, heq, hgt⟩

/-- Evaluating `ACT.cmpInput` branches on `v (i.castLE h)` versus `v (j.castLE h)` and preserves
the `n`-element input prefix `projLE`. -/
theorem ACT.eval_cmpInput {n m : ℕ} (h : n ≤ m) (i j : Fin n)
    (lt eq gt : ACT ℝ (m + 1)) (v : Fin m → ℝ) :
    let z := v (i.castLE h) - v (j.castLE h)
    (ACT.cmpInput h i j lt eq gt).eval v =
      if v (i.castLE h) < v (j.castLE h) then lt.eval (Fin.snoc v z)
      else if v (i.castLE h) = v (j.castLE h) then eq.eval (Fin.snoc v z)
      else gt.eval (Fin.snoc v z) := by
  dsimp only [ACT.cmpInput, ACT.eval, BinOp.apply, Operand.eval]
  have hlast :
      Fin.snoc (α := fun _ => ℝ) v (v (i.castLE h) - v (j.castLE h)) ⟨m, Nat.lt_succ_self m⟩ =
      v (i.castLE h) - v (j.castLE h) := by
    simp [Fin.snoc]
  simp only [hlast, sub_lt_zero, sub_eq_zero]

/-- Merge two sorted index lists inside an `ACT`, aborting with `.leaf false` as soon as an
equality is detected. -/
def mergeED {n : ℕ} :
    List (Fin n) → List (Fin n) → List (Fin n) → SortCont n → ∀ {m : ℕ}, n ≤ m → ACT ℝ m
  | [], ys, acc, cont, _, h => cont (acc.reverse ++ ys) h
  | xs, [], acc, cont, _, h => cont (acc.reverse ++ xs) h
  | a :: xs, b :: ys, acc, cont, _, h =>
    ACT.cmpInput h a b
      (mergeED xs (b :: ys) (a :: acc) cont (Nat.le_succ_of_le h))
      (.leaf false)
      (mergeED (a :: xs) ys (b :: acc) cont (Nat.le_succ_of_le h))
termination_by xs ys => xs.length + ys.length

/-- `mergeED` adds at most `2 * (xs.length + ys.length)` to the continuation depth (for any
continuation bounded on outputs of length `acc.length + xs.length + ys.length`). -/
theorem depth_mergeED_le {n : ℕ} :
    ∀ (xs ys acc : List (Fin n)) (cont : SortCont n) (D : ℕ),
      (∀ l, l.length = acc.length + xs.length + ys.length →
        ∀ m (h : n ≤ m), (cont l h).depth ≤ D) →
      ∀ {m : ℕ} (h : n ≤ m), (mergeED xs ys acc cont h).depth ≤ 2 * (xs.length + ys.length) + D
  | [], ys, acc, cont, D, hD, _, h => by
    simp only [mergeED, List.length_nil, zero_add]
    have hlen : (acc.reverse ++ ys).length = acc.length + 0 + ys.length := by simp
    exact le_trans (hD _ hlen _ h) (Nat.le_add_left _ _)
  | a :: xs', [], acc, cont, D, hD, _, h => by
    simp only [mergeED, List.length_nil, add_zero]
    have hlen : (acc.reverse ++ (a :: xs')).length = acc.length + (a :: xs').length + 0 := by simp
    exact le_trans (hD _ hlen _ h) (Nat.le_add_left _ _)
  | a :: xs', b :: ys', acc, cont, D, hD, m, h => by
    simp only [mergeED, ACT.depth_cmpInput]
    have hD1 : ∀ l, l.length = (a :: acc).length + xs'.length + (b :: ys').length →
        ∀ m₁ (h₁ : n ≤ m₁), (cont l h₁).depth ≤ D := fun l hl =>
      hD l (by simp only [List.length_cons] at hl ⊢; omega)
    have hD2 : ∀ l, l.length = (b :: acc).length + (a :: xs').length + ys'.length →
        ∀ m₁ (h₁ : n ≤ m₁), (cont l h₁).depth ≤ D := fun l hl =>
      hD l (by simp only [List.length_cons] at hl ⊢; omega)
    have h1 := depth_mergeED_le xs' (b :: ys') (a :: acc) cont D hD1 (Nat.le_succ_of_le h)
    have h2 := depth_mergeED_le (a :: xs') ys' (b :: acc) cont D hD2 (Nat.le_succ_of_le h)
    have hleaf : (ACT.leaf (K := ℝ) (m := m + 1) false).depth = 0 := rfl
    simp only [List.length_cons] at h1 h2 ⊢
    omega
termination_by xs ys => xs.length + ys.length

/-- `mergeED` preserves division-freeness. -/
theorem isDivFree_mergeED {n : ℕ} :
    ∀ (xs ys acc : List (Fin n)) (cont : SortCont n),
      (∀ l m (h : n ≤ m), (cont l h).IsDivFree) →
      ∀ {m : ℕ} (h : n ≤ m), (mergeED xs ys acc cont h).IsDivFree
  | [], ys, acc, cont, hcont, _, h => by
    simp only [mergeED]
    exact hcont _ _ h
  | a :: xs', [], acc, cont, hcont, _, h => by
    simp only [mergeED]
    exact hcont _ _ h
  | a :: xs', b :: ys', acc, cont, hcont, _, h => by
    simp only [mergeED]
    exact ACT.isDivFree_cmpInput h a b
      (isDivFree_mergeED xs' (b :: ys') (a :: acc) cont hcont (Nat.le_succ_of_le h))
      (show (ACT.leaf false).IsDivFree from trivial)
      (isDivFree_mergeED (a :: xs') ys' (b :: acc) cont hcont (Nat.le_succ_of_le h))
termination_by xs ys => xs.length + ys.length

/-- Helper: `projLE` is invariant under `Fin.snoc`. -/
private theorem projLE_snoc {n m : ℕ} (h : n ≤ m) (v : Fin m → ℝ) (z : ℝ) :
    projLE (Nat.le_succ_of_le h) (Fin.snoc v z) = projLE h v := by
  ext i
  simp only [projLE, Fin.castLE, Fin.snoc]
  have hlt : i.val < m := lt_of_lt_of_le i.isLt h
  simp [hlt]

/-- Exact functional specification of `mergeED`:
1. If `xs` and `ys` are strictly increasing wrt `x` and share a value `x a = x b`, `mergeED`
   returns `false`.
2. If `xs` and `ys` are strictly increasing and share no values (and `acc.reverse` is strictly
   increasing and below all of `xs ++ ys`), `mergeED` invokes `cont` on a strictly increasing
   permutation of `acc.reverse ++ xs ++ ys` with unchanged input prefix `x`. -/
theorem eval_mergeED_spec {n : ℕ} (x : Fin n → ℝ) :
    ∀ (xs ys acc : List (Fin n)) (cont : SortCont n),
      (xs.Pairwise fun i j => x i < x j) →
      (ys.Pairwise fun i j => x i < x j) →
      (acc.reverse.Pairwise fun i j => x i < x j) →
      (∀ u ∈ acc, ∀ w ∈ xs ++ ys, x u < x w) →
      ∀ {m : ℕ} (h : n ≤ m) (v : Fin m → ℝ), projLE h v = x →
        ((∃ a ∈ xs, ∃ b ∈ ys, x a = x b) → (mergeED xs ys acc cont h).eval v = false) ∧
        ((∀ a ∈ xs, ∀ b ∈ ys, x a ≠ x b) →
          ∃ merged : List (Fin n),
            merged.Perm (acc.reverse ++ xs ++ ys) ∧
            (merged.Pairwise fun i j => x i < x j) ∧
            ∃ (m' : ℕ) (h' : n ≤ m') (v' : Fin m' → ℝ),
              projLE h' v' = x ∧ (mergeED xs ys acc cont h).eval v = (cont merged h').eval v')
  | [], ys, acc, cont, _, hys, hacc, haccLt, m, h, v, hv => by
    constructor
    · rintro ⟨a, ha, _⟩
      simp at ha
    · intro _
      refine ⟨acc.reverse ++ ys, by simp, ?_, m, h, v, hv, by simp only [mergeED]⟩
      rw [List.pairwise_append]
      exact ⟨hacc, hys, fun u hu w hw => haccLt u (List.mem_reverse.mp hu) w hw⟩
  | a :: xs', [], acc, cont, hxs, _, hacc, haccLt, m, h, v, hv => by
    constructor
    · rintro ⟨_, _, b, hb, _⟩
      simp at hb
    · intro _
      refine ⟨acc.reverse ++ (a :: xs'), by simp, ?_, m, h, v, hv, by simp only [mergeED]⟩
      rw [List.pairwise_append]
      refine ⟨hacc, hxs, fun u hu w hw => ?_⟩
      exact haccLt u (List.mem_reverse.mp hu) w (List.mem_append_left _ hw)
  | a :: xs', b :: ys', acc, cont, hxs, hys, hacc, haccLt, m, h, v, hv => by
    have haEq : v (a.castLE h) = x a := congrFun hv a
    have hbEq : v (b.castLE h) = x b := congrFun hv b
    have hxs' : (∀ u ∈ xs', x a < x u) ∧ xs'.Pairwise fun i j => x i < x j :=
      List.pairwise_cons.mp hxs
    have hys' : (∀ w ∈ ys', x b < x w) ∧ ys'.Pairwise fun i j => x i < x j :=
      List.pairwise_cons.mp hys
    have hev := ACT.eval_cmpInput h a b
      (mergeED xs' (b :: ys') (a :: acc) cont (Nat.le_succ_of_le h))
      (.leaf false)
      (mergeED (a :: xs') ys' (b :: acc) cont (Nat.le_succ_of_le h)) v
    simp only [mergeED]
    rw [hev, haEq, hbEq]
    set v1 : Fin (m + 1) → ℝ := Fin.snoc v (x a - x b)
    have hv1 : projLE (Nat.le_succ_of_le h) v1 = x := by
      rw [projLE_snoc h, hv]
    by_cases hlt : x a < x b
    · simp only [hlt, ↓reduceIte]
      have hacc1 : (a :: acc).reverse.Pairwise fun i j => x i < x j := by
        rw [List.reverse_cons, List.pairwise_append]
        exact ⟨hacc, List.pairwise_singleton _ _, fun u hu w hw => by
          rw [List.mem_singleton.mp hw]
          exact haccLt u (List.mem_reverse.mp hu) a (List.mem_append_left _ List.mem_cons_self)⟩
      have haccLt1 : ∀ u ∈ a :: acc, ∀ w ∈ xs' ++ (b :: ys'), x u < x w := by
        intro u hu w hw
        rcases List.mem_cons.mp hu with rfl | hu'
        · rcases List.mem_append.mp hw with hw1 | hw2
          · exact hxs'.1 w hw1
          · rcases List.mem_cons.mp hw2 with rfl | hw2'
            · exact hlt
            · exact lt_trans hlt (hys'.1 w hw2')
        · rcases List.mem_append.mp hw with hw1 | hw2
          · exact haccLt u hu' w (List.mem_append_left _ (List.mem_cons_of_mem _ hw1))
          · exact haccLt u hu' w (List.mem_append_right _ hw2)
      have ih := eval_mergeED_spec x xs' (b :: ys') (a :: acc) cont hxs'.2 hys hacc1 haccLt1
        (Nat.le_succ_of_le h) v1 hv1
      constructor
      · rintro ⟨u, hu, w, hw, hEq⟩
        apply ih.1
        rcases List.mem_cons.mp hu with rfl | hu'
        · exfalso
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact ne_of_lt hlt hEq
          · exact ne_of_lt (lt_trans hlt (hys'.1 w hw')) hEq
        · exact ⟨u, hu', w, hw, hEq⟩
      · intro hdisj
        obtain ⟨merged, hperm, hpw, m', h', v', hv', heval⟩ :=
          ih.2 fun u hu w hw => hdisj u (List.mem_cons_of_mem _ hu) w hw
        refine ⟨merged, ?_, hpw, m', h', v', hv', heval⟩
        simpa [List.reverse_cons, List.append_assoc] using hperm
    · by_cases heq : x a = x b
      · simp only [hlt, ↓reduceIte]
        simp only [heq, ↓reduceIte]
        constructor
        · intro _
          rfl
        · intro hdisj
          exact absurd heq (hdisj a List.mem_cons_self b List.mem_cons_self)
      · have hgt : x b < x a := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
        simp only [hlt, ↓reduceIte]
        simp only [heq, ↓reduceIte]
        have hacc1 : (b :: acc).reverse.Pairwise fun i j => x i < x j := by
          rw [List.reverse_cons, List.pairwise_append]
          exact ⟨hacc, List.pairwise_singleton _ _, fun u hu w hw => by
            rw [List.mem_singleton.mp hw]
            exact haccLt u (List.mem_reverse.mp hu) b (List.mem_append_right _ List.mem_cons_self)⟩
        have haccLt1 : ∀ u ∈ b :: acc, ∀ w ∈ (a :: xs') ++ ys', x u < x w := by
          intro u hu w hw
          rcases List.mem_cons.mp hu with rfl | hu'
          · rcases List.mem_append.mp hw with hw1 | hw2
            · rcases List.mem_cons.mp hw1 with rfl | hw1'
              · exact hgt
              · exact lt_trans hgt (hxs'.1 w hw1')
            · exact hys'.1 w hw2
          · rcases List.mem_append.mp hw with hw1 | hw2
            · exact haccLt u hu' w (List.mem_append_left _ hw1)
            · exact haccLt u hu' w (List.mem_append_right _ (List.mem_cons_of_mem _ hw2))
        have ih := eval_mergeED_spec x (a :: xs') ys' (b :: acc) cont hxs hys'.2 hacc1 haccLt1
          (Nat.le_succ_of_le h) v1 hv1
        constructor
        · rintro ⟨u, hu, w, hw, hEq⟩
          apply ih.1
          rcases List.mem_cons.mp hw with rfl | hw'
          · exfalso
            rcases List.mem_cons.mp hu with rfl | hu'
            · exact heq hEq
            · exact ne_of_gt (lt_trans hgt (hxs'.1 u hu')) hEq
          · exact ⟨u, hu, w, hw', hEq⟩
        · intro hdisj
          obtain ⟨merged, hperm, hpw, m', h', v', hv', heval⟩ :=
            ih.2 fun u hu w hw => hdisj u hu w (List.mem_cons_of_mem _ hw)
          refine ⟨merged, ?_, hpw, m', h', v', hv', heval⟩
          have hswap : ((b :: acc).reverse ++ (a :: xs') ++ ys').Perm
              (acc.reverse ++ (a :: xs') ++ (b :: ys')) := by
            rw [List.reverse_cons, List.append_assoc, List.append_assoc, List.append_assoc]
            apply List.Perm.append_left
            have h1 : ([b] ++ ((a :: xs') ++ ys')).Perm ((a :: xs') ++ ([b] ++ ys')) := by
              rw [← List.append_assoc, ← List.append_assoc]
              exact List.Perm.append_right ys' List.perm_append_comm
            simpa using h1
          exact hperm.trans hswap
termination_by xs ys => xs.length + ys.length

/-- Top-down merge-sort `ACT` builder with recursion fuel `k` (sufficient whenever
`ls.length ≤ 2 ^ k`). -/
def mergeSortEDAux {n : ℕ} : ℕ → List (Fin n) → SortCont n → ACTCont n
  | 0, ls, cont => cont ls
  | k + 1, ls, cont =>
    if ls.length ≤ 1 then cont ls
    else
      let mid := ls.length / 2
      let left := ls.take mid
      let right := ls.drop mid
      mergeSortEDAux k left fun lSorted =>
        mergeSortEDAux k right fun rSorted =>
          mergeED lSorted rSorted [] cont

/-- `mergeSortEDAux` preserves division-freeness. -/
theorem isDivFree_mergeSortEDAux {n : ℕ} :
    ∀ (k : ℕ) (ls : List (Fin n)) (cont : SortCont n),
      (∀ l m (h : n ≤ m), (cont l h).IsDivFree) →
      ∀ {m : ℕ} (h : n ≤ m), (mergeSortEDAux k ls cont h).IsDivFree
  | 0, ls, cont, hcont, _, h => hcont ls _ h
  | k + 1, ls, cont, hcont, _, h => by
    unfold mergeSortEDAux
    split_ifs
    · exact hcont ls _ h
    · apply isDivFree_mergeSortEDAux k (ls.take (ls.length / 2))
      intro lSorted m₁ h₁
      apply isDivFree_mergeSortEDAux k (ls.drop (ls.length / 2))
      intro rSorted m₂ h₂
      exact isDivFree_mergeED lSorted rSorted [] cont hcont h₂

/-- `mergeSortEDAux` adds at most `2 * k * ls.length` to the continuation depth whenever
`ls.length ≤ 2 ^ k`. -/
theorem depth_mergeSortEDAux_le {n : ℕ} :
    ∀ (k : ℕ) (ls : List (Fin n)) (cont : SortCont n) (D : ℕ),
      (∀ l, l.length = ls.length → ∀ m (h : n ≤ m), (cont l h).depth ≤ D) →
      ls.length ≤ 2 ^ k →
      ∀ {m : ℕ} (h : n ≤ m), (mergeSortEDAux k ls cont h).depth ≤ 2 * k * ls.length + D
  | 0, ls, cont, D, hD, _, _, h => by
    simpa [mergeSortEDAux] using hD ls rfl _ h
  | k + 1, ls, cont, D, hD, hlen, _, h => by
    unfold mergeSortEDAux
    split_ifs with h1
    · exact le_trans (hD ls rfl _ h) (Nat.le_add_left _ _)
    · set mid := ls.length / 2
      set left := ls.take mid
      set right := ls.drop mid
      have hleftLen : left.length = mid := by
        simp [left, mid]
        omega
      have hrightLen : right.length = ls.length - mid := by
        simp [right, mid]
      have hleftPow : left.length ≤ 2 ^ k := by
        rw [pow_succ] at hlen
        omega
      have hrightPow : right.length ≤ 2 ^ k := by
        rw [pow_succ] at hlen
        omega
      have hsumLen : left.length + right.length = ls.length := by omega
      have hcontOuter : ∀ lSorted, lSorted.length = left.length →
          ∀ m₁ (h₁ : n ≤ m₁),
            (mergeSortEDAux k right (fun rSorted => mergeED lSorted rSorted [] cont) h₁).depth ≤
              2 * k * right.length + (2 * ls.length + D) := by
        intro lSorted hlLen m₁ h₁
        apply depth_mergeSortEDAux_le k right _ (2 * ls.length + D) _ hrightPow h₁
        intro rSorted hrLen m₂ h₂
        have hDmerge : ∀ l, l.length = ([] : List (Fin n)).length + lSorted.length + rSorted.length →
            ∀ m₃ (h₃ : n ≤ m₃), (cont l h₃).depth ≤ D := fun l hl =>
          hD l (by simp only [List.length_nil, zero_add] at hl; omega)
        have hmerge := depth_mergeED_le lSorted rSorted [] cont D hDmerge h₂
        omega
      have htot := depth_mergeSortEDAux_le k left _ (2 * k * right.length + (2 * ls.length + D))
        hcontOuter hleftPow h
      have halg : 2 * k * left.length + (2 * k * right.length + (2 * ls.length + D)) =
          2 * (k + 1) * ls.length + D := by
        calc
          2 * k * left.length + (2 * k * right.length + (2 * ls.length + D))
              = 2 * k * (left.length + right.length) + 2 * ls.length + D := by ring
          _ = 2 * k * ls.length + 2 * ls.length + D := by rw [hsumLen]
          _ = 2 * (k + 1) * ls.length + D := by ring
      rw [← halg]
      exact htot

/-- Exact functional specification of `mergeSortEDAux`: assuming `ls.length ≤ 2 ^ k` and
`ls.Nodup`,
1. if `ls` contains two distinct indices `a ≠ b` with `x a = x b`, `mergeSortEDAux` returns
   `false`;
2. if all indices in `ls` have pairwise distinct `x`-values, `mergeSortEDAux` invokes `cont` on
   a strictly `x`-increasing permutation of `ls` with unchanged input prefix `x`. -/
theorem eval_mergeSortEDAux_spec {n : ℕ} (x : Fin n → ℝ) :
    ∀ (k : ℕ) (ls : List (Fin n)) (cont : SortCont n),
      ls.length ≤ 2 ^ k → ls.Nodup →
      ∀ {m : ℕ} (h : n ≤ m) (v : Fin m → ℝ), projLE h v = x →
        ((∃ a ∈ ls, ∃ b ∈ ls, a ≠ b ∧ x a = x b) → (mergeSortEDAux k ls cont h).eval v = false) ∧
        ((∀ a ∈ ls, ∀ b ∈ ls, a ≠ b → x a ≠ x b) →
          ∃ sorted : List (Fin n),
            sorted.Perm ls ∧
            (sorted.Pairwise fun i j => x i < x j) ∧
            ∃ (m' : ℕ) (h' : n ≤ m') (v' : Fin m' → ℝ),
              projLE h' v' = x ∧ (mergeSortEDAux k ls cont h).eval v = (cont sorted h').eval v')
  | 0, ls, cont, hlen, hnd, m, h, v, hv => by
    have hle1 : ls.length ≤ 1 := by simpa using hlen
    cases ls with
    | nil =>
      constructor
      · rintro ⟨a, ha, _⟩; simp at ha
      · intro _
        exact ⟨[], List.Perm.refl _, List.Pairwise.nil, m, h, v, hv, rfl⟩
    | cons a rest =>
      have hrest : rest = [] := by
        simp only [List.length_cons] at hle1
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst hrest
      constructor
      · rintro ⟨u, hu, w, hw, hne, _⟩
        simp only [List.mem_singleton] at hu hw
        exact False.elim (hne (hu.trans hw.symm))
      · intro _
        exact ⟨[a], List.Perm.refl _, List.pairwise_singleton _ _, m, h, v, hv, rfl⟩
  | k + 1, ls, cont, hlen, hnd, m, h, v, hv => by
    unfold mergeSortEDAux
    by_cases hle1 : ls.length ≤ 1
    · simp only [hle1, ↓reduceIte]
      cases ls with
      | nil =>
        constructor
        · rintro ⟨a, ha, _⟩; simp at ha
        · intro _
          exact ⟨[], List.Perm.refl _, List.Pairwise.nil, m, h, v, hv, rfl⟩
      | cons a rest =>
        have hrest : rest = [] := by
          simp only [List.length_cons] at hle1
          exact List.eq_nil_of_length_eq_zero (by omega)
        subst hrest
        constructor
        · rintro ⟨u, hu, w, hw, hne, _⟩
          simp only [List.mem_singleton] at hu hw
          exact False.elim (hne (hu.trans hw.symm))
        · intro _
          exact ⟨[a], List.Perm.refl _, List.pairwise_singleton _ _, m, h, v, hv, rfl⟩
    · simp only [hle1, ↓reduceIte]
      set mid := ls.length / 2
      set left := ls.take mid
      set right := ls.drop mid
      have hsplit : left ++ right = ls := List.take_append_drop mid ls
      have hndApp : (left ++ right).Nodup := hsplit.symm ▸ hnd
      have hndParts := List.nodup_append.mp hndApp
      have hndL : left.Nodup := hndParts.1
      have hndR : right.Nodup := hndParts.2.1
      have hdisjLR : ∀ a ∈ left, ∀ b ∈ right, a ≠ b := hndParts.2.2
      have hleftPow : left.length ≤ 2 ^ k := by
        rw [pow_succ] at hlen
        simp only [left, mid, List.length_take]
        omega
      have hrightPow : right.length ≤ 2 ^ k := by
        rw [pow_succ] at hlen
        simp only [right, mid, List.length_drop]
        omega
      have hihL := eval_mergeSortEDAux_spec x k left
        (fun lSorted => mergeSortEDAux k right fun rSorted => mergeED lSorted rSorted [] cont)
        hleftPow hndL h v hv
      constructor
      · rintro ⟨a, ha, b, hb, hab, hEq⟩
        by_cases hLdup : ∃ u ∈ left, ∃ w ∈ left, u ≠ w ∧ x u = x w
        · exact hihL.1 hLdup
        · push Not at hLdup
          obtain ⟨lSorted, hlPerm, hlPw, m₁, h₁, v₁, hv₁, hevL⟩ := hihL.2 hLdup
          rw [hevL]
          have hihR := eval_mergeSortEDAux_spec x k right
            (fun rSorted => mergeED lSorted rSorted [] cont) hrightPow hndR h₁ v₁ hv₁
          by_cases hRdup : ∃ u ∈ right, ∃ w ∈ right, u ≠ w ∧ x u = x w
          · exact hihR.1 hRdup
          · push Not at hRdup
            obtain ⟨rSorted, hrPerm, hrPw, m₂, h₂, v₂, hv₂, hevR⟩ := hihR.2 hRdup
            rw [hevR]
            have hmerge := eval_mergeED_spec x lSorted rSorted [] cont hlPw hrPw
              List.Pairwise.nil (fun _ hu => by simp at hu) h₂ v₂ hv₂
            apply hmerge.1
            have ha' : a ∈ left ++ right := hsplit.symm ▸ ha
            have hb' : b ∈ left ++ right := hsplit.symm ▸ hb
            rcases List.mem_append.mp ha' with haL | haR <;>
              rcases List.mem_append.mp hb' with hbL | hbR
            · exact absurd hEq (hLdup a haL b hbL hab)
            · exact ⟨a, hlPerm.mem_iff.mpr haL, b, hrPerm.mem_iff.mpr hbR, hEq⟩
            · exact ⟨b, hlPerm.mem_iff.mpr hbL, a, hrPerm.mem_iff.mpr haR, hEq.symm⟩
            · exact absurd hEq (hRdup a haR b hbR hab)
      · intro hdist
        have hdistL : ∀ u ∈ left, ∀ w ∈ left, u ≠ w → x u ≠ x w := fun u hu w hw =>
          hdist u (hsplit ▸ List.mem_append_left _ hu) w (hsplit ▸ List.mem_append_left _ hw)
        have hdistR : ∀ u ∈ right, ∀ w ∈ right, u ≠ w → x u ≠ x w := fun u hu w hw =>
          hdist u (hsplit ▸ List.mem_append_right _ hu) w (hsplit ▸ List.mem_append_right _ hw)
        obtain ⟨lSorted, hlPerm, hlPw, m₁, h₁, v₁, hv₁, hevL⟩ := hihL.2 hdistL
        have hihR := eval_mergeSortEDAux_spec x k right
          (fun rSorted => mergeED lSorted rSorted [] cont) hrightPow hndR h₁ v₁ hv₁
        obtain ⟨rSorted, hrPerm, hrPw, m₂, h₂, v₂, hv₂, hevR⟩ := hihR.2 hdistR
        have hmerge := eval_mergeED_spec x lSorted rSorted [] cont hlPw hrPw
          List.Pairwise.nil (fun _ hu => by simp at hu) h₂ v₂ hv₂
        have hdisjVal : ∀ u ∈ lSorted, ∀ w ∈ rSorted, x u ≠ x w := by
          intro u hu w hw
          have huL : u ∈ left := hlPerm.mem_iff.mp hu
          have hwR : w ∈ right := hrPerm.mem_iff.mp hw
          exact hdist u (hsplit ▸ List.mem_append_left _ huL)
            w (hsplit ▸ List.mem_append_right _ hwR) (hdisjLR u huL w hwR)
        obtain ⟨merged, hmPerm, hmPw, m₃, h₃, v₃, hv₃, hevM⟩ := hmerge.2 hdisjVal
        refine ⟨merged, ?_, hmPw, m₃, h₃, v₃, hv₃, by rw [hevL, hevR, hevM]⟩
        simp only [List.reverse_nil, List.nil_append] at hmPerm
        exact hmPerm.trans ((hlPerm.append hrPerm).trans (by rw [hsplit]))

/-- **Explicit `O(n log n)` Division-Free Merge-Sort `ACT` for Element Distinctness:**
sorts `List.finRange n` via `mergeSortEDAux (Nat.log 2 n + 1)` and accepts iff no duplicate
comparison hits `= 0`. -/
def edUpperBoundACT (n : ℕ) : ACT ℝ n :=
  mergeSortEDAux (Nat.log 2 n + 1) (List.finRange n) (fun _ {_} _ => .leaf true) le_rfl

/-- `edUpperBoundACT n` is division-free (and therefore well-defined everywhere on `ℝ^n`). -/
theorem edUpperBoundACT_isDivFree (n : ℕ) : (edUpperBoundACT n).IsDivFree :=
  isDivFree_mergeSortEDAux _ _ (fun _ {_} _ => .leaf true) (fun _ _ _ => trivial) le_rfl

/-- **Matching `O(n log n)` Depth Upper Bound for Element Distinctness:**
`(edUpperBoundACT n).depth ≤ 2 * (Nat.log 2 n + 1) * n`. -/
theorem edUpperBoundACT_depth_le (n : ℕ) :
    (edUpperBoundACT n).depth ≤ 2 * (Nat.log 2 n + 1) * n := by
  have hlen : (List.finRange n).length ≤ 2 ^ (Nat.log 2 n + 1) := by
    rw [List.length_finRange]
    exact le_of_lt (Nat.lt_pow_succ_log_self (by omega) n)
  have h := depth_mergeSortEDAux_le (Nat.log 2 n + 1) (List.finRange n)
    (fun _ {_} _ => .leaf true) 0 (fun _ _ _ _ => le_rfl) hlen le_rfl
  simpa [edUpperBoundACT] using h

/-- **Exact Correctness of `edUpperBoundACT`:** `(edUpperBoundACT n).acceptSet = ED_n`. -/
theorem edUpperBoundACT_acceptSet (n : ℕ) :
    (edUpperBoundACT n).acceptSet = elementDistinctnessSet n := by
  ext x
  have hlen : (List.finRange n).length ≤ 2 ^ (Nat.log 2 n + 1) := by
    rw [List.length_finRange]
    exact le_of_lt (Nat.lt_pow_succ_log_self (by omega) n)
  have hspec := eval_mergeSortEDAux_spec x (Nat.log 2 n + 1) (List.finRange n)
    (fun _ {_} _ => .leaf true) hlen (List.nodup_finRange n) le_rfl x (by ext i; rfl)
  change (edUpperBoundACT n).eval x = true ↔ ∀ i j : Fin n, i ≠ j → x i ≠ x j
  unfold edUpperBoundACT
  constructor
  · intro hev i j hij hEq
    have hfalse := hspec.1 ⟨i, List.mem_finRange i, j, List.mem_finRange j, hij, hEq⟩
    rw [hfalse] at hev
    exact Bool.false_ne_true hev
  · intro hdist
    obtain ⟨_, _, _, _, _, _, _, hev⟩ := hspec.2 fun i _ j _ hij => hdist i j hij
    simpa [ACT.eval] using hev

end MatchingUpperBound

/-! ## Section 6: Concrete Non-Vacuity (`n = 3`) and Complement-Component Contrast -/

section NonVacuityAndContrast

/-- **Concrete Non-Vacuity (`n = 3`):** `elementDistinctnessSet 3` has at least `3! = 6`
path-connected components. -/
theorem elementDistinctness_three_components :
    HasAtLeastComponents (elementDistinctnessSet 3) 6 := by
  simpa [Nat.factorial] using hasAtLeastComponents_elementDistinctness 3

/-- **Concrete Depth Separation (`n = 3`):** no linear `ADT` of depth `≤ 1` can decide
`elementDistinctnessSet 3` (`6 > 3^1`). -/
theorem elementDistinctness_three_linearADT_depth_ge_two (T : ADT ℝ 3) (hlin : T.IsLinear)
    (hdec : T.acceptSet = elementDistinctnessSet 3) : 2 ≤ T.depth := by
  have hle : 6 ≤ 3 ^ T.depth :=
    hasAtLeastComponents_le_componentBound
      (hdec ▸ elementDistinctness_three_components)
      (linearADT_componentBound T hlin)
  by_contra hlt
  have hd : T.depth ≤ 1 := by omega
  have hpow : 3 ^ T.depth ≤ 3 ^ 1 := Nat.pow_le_pow_right (by omega) hd
  omega

/-- **Complement-Component Contrast (`#β₀(ED_nᶜ) = 1` for `n ≥ 2`):** the complement
`ED_nᶜ = {x ∈ ℝ^n | ∃ i ≠ j, x i = x j}` is star-convex at `0`, hence path-connected
(`ComponentBound (elementDistinctnessSet n)ᶜ 1`), even though `ED_n` itself has `≥ n!`
components! -/
theorem elementDistinctness_compl_componentBound_one {n : ℕ} (hn : 2 ≤ n) :
    ComponentBound (elementDistinctnessSet n)ᶜ 1 := by
  have hzero : (0 : Fin n → ℝ) ∈ (elementDistinctnessSet n)ᶜ := by
    intro hmem
    have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
      intro hEq
      have := congrArg Fin.val hEq
      dsimp at this
      omega
    exact hmem _ _ h01 rfl
  have hstar : StarConvex ℝ (0 : Fin n → ℝ) (elementDistinctnessSet n)ᶜ := by
    intro x hx a b ha hb hab hmem
    apply hx
    intro i j hij hEq
    have hne := hmem i j hij
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_zero, zero_add] at hne
    exact hne (congrArg (b * ·) hEq)
  exact componentBound_of_starConvex hstar hzero

/-- **Sharpness Summary for `ED_nᶜ`:** even though `#β₀(ED_nᶜ) ≤ 1`, any well-defined `ACT`
deciding `ED_nᶜ` still requires `Ω(n log n)` depth (under `MilnorThomRealBound 2`) because
Ben-Or's theorem applies to the complement `(ED_nᶜ)ᶜ = ED_n`. -/
theorem elementDistinctness_compl_act_lb (hMT : MilnorThomRealBound 2) {n : ℕ} (hn : 2 ≤ n)
    (T : ACT ℝ n) (hwd : T.WellDefined) (hdec : T.acceptSet = (elementDistinctnessSet n)ᶜ) :
    (((n / 2 : ℕ) : ℝ) * Real.logb 2 ((n / 2 : ℕ) : ℝ) - 2 * (n : ℝ)) / 6 ≤ (T.depth : ℝ) := by
  have hcomp : HasAtLeastComponents T.acceptSetᶜ (Nat.factorial n) := by
    rw [hdec, compl_compl]
    exact hasAtLeastComponents_elementDistinctness n
  have h1 := half_mul_logb_le_logb_factorial (b := 2) (by omega) hn
  have h2 := act_general_depth_ge_logb2 hMT (by omega) (Nat.factorial_pos n) T hwd (Or.inr hcomp)
  linarith

end NonVacuityAndContrast

end PNP.BenOr83ElementDistinctnessLBTheorem
