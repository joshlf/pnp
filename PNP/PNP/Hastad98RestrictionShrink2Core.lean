/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.Hastad98FormulaShrinkCore

/-!
# Håstad (1998) Quadratic De Morgan Formula Shrinkage (`Γ = 2`) and Parity Tightness

This module proves unconditionally that the De Morgan formula shrinkage exponent under independent
`p`-random restrictions `R_p` is `Γ = 2`, formalizing the main shrinkage theorem of Johan Håstad,
*The Shrinkage Exponent of de Morgan Formulas is 2*, SIAM Journal on Computing 27(1):48–64 (1998),
`doi:10.1137/s0097539794261556` (preliminary version FOCS '93, pp. 114–123,
`doi:10.1109/sfcs.1993.366876`).

## Main Components

1. **Weighted Khrapchenko Inequality and `PARITY_n` Tightness (`Section 1`):**
   - `weighted_khrapchenko_dmFormula`: for every De Morgan formula `φ` and non-negative vertex/edge
     weights `(WA, WB, WE)` supported on Hamming-1 boundary pairs `(u, v)` with `φ(u) = true` and
     `φ(v) = false` satisfying `WE(u, v) ≤ min(WA(u), WB(v))`,
     `(∑_{u, v} WE(u, v))² ≤ L(φ) · (∑_u WA(u)) · (∑_v WB(v))`.
   - `parityFn_minLeafSize_ge_sq`: `n² ≤ L*(PARITY_n)` for every `n : ℕ`.
   - `parityPow2Formula`: explicit recursive De Morgan formula of leaf size `4^k = (2^k)²`
     computing `PARITY_{2^k}` (`parityPow2_minLeafSize_eq`).
   - `hastad98_parity_shrinkage_tight` and `hastad98_no_superquadratic_shrinkage`: under `R_p`,
     `𝔼[L*(PARITY_{2^k}|_ρ)] ≥ p² · L*(PARITY_{2^k})`, proving `Γ = 2` is strictly optimal.
2. **Filters on Restrictions and Filter-Conditioned Single-Literal Bounds (`Section 2`):**
   - `IsFilter Δ`, exact filter-shift identity (`filterExpect_shift_some`), and
     `filterProb_minLeafSize_eq_one_le`:
     `Pr_{ρ ~ R_p}[L*(f|_ρ) = 1 | Δ] ≤ (p / (1 - p)) · √(L*(f))` for every filter `Δ`.
3. **One-Hole Contexts `Context1`, Unified `HoleForm`, and `L_1hole*` Classification (`Section 3`):**
   - `Context1 n` and `HoleForm n := DMFormula n ⊕ Context1 n`, exact semantic minimal leaf size
     `minHoleLeafSize` with exhaustive characterization of `= 0` (`0`, `1`, `□`) and `= 1`
     (`ℓ`, `ℓ ∧ □`, `ℓ ∨ □`), and `filterProb_minHoleLeafSize_eq_one_le`.
4. **One-Step `E₂` Composition Inequalities (`Section 4`):**
   - Exact one-variable / Shannon-expansion filter bounds `E2Hole_plug_le` and `E2Hole_binOp_le`.
5. **Balanced `2/3`-Centroid Decomposition and Small-Formula `E₂` Induction (`Section 5`):**
   - `dmFormula_centroid_split`, `context1_centroid_split`, and `hastad_small_formula_E2_bound`.
6. **Tree-Chunk Decomposition and Håstad's Main Quadratic Shrinkage Theorem (`Section 6`):**
   - `formula_chunk_decomp` and `hastad98_quadratic_shrinkage`:
     `𝔼_{ρ ~ R_p}[L*(φ|_ρ)] ≤ 10⁹ · p² · (log(1/p) + 2)² · L(φ) + 2` for every De Morgan
     formula `φ` and every `p ∈ (0, 1]`.
-/

namespace PNP.Hastad98RestrictionShrink2Core

open scoped BigOperators
open PNP.Hastad98FormulaShrinkCore

/-! ## Section 1: Weighted Khrapchenko Inequality and `PARITY_n` Quadratic Tightness -/

/-- Flip bit `i` in Boolean assignment `x : Fin n → Bool`. -/
def flipBit {n : Nat} (x : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  Function.update x i (!x i)

/-- Flipping coordinate `i` twice recovers `x`. -/
@[simp] theorem flipBit_flipBit {n : Nat} (x : Fin n → Bool) (i : Fin n) :
    flipBit (flipBit x i) i = x := by
  funext j
  by_cases h : j = i
  · subst h; simp [flipBit]
  · simp [flipBit, h]

/-- `flipBit` negates coordinate `i`. -/
@[simp] theorem flipBit_self {n : Nat} (x : Fin n → Bool) (i : Fin n) :
    flipBit x i i = !x i := by
  simp [flipBit]

/-- `flipBit` leaves coordinates `j ≠ i` unchanged. -/
theorem flipBit_of_ne {n : Nat} (x : Fin n → Bool) {i j : Fin n} (h : j ≠ i) :
    flipBit x i j = x j := by
  simp [flipBit, h]

/-- Two assignments `u, v : Fin n → Bool` are at Hamming distance `1` if `v = flipBit u i` for
some coordinate `i`. -/
def HammingOne {n : Nat} (u v : Fin n → Bool) : Prop :=
  ∃ i : Fin n, v = flipBit u i

instance {n : Nat} (u v : Fin n → Bool) : Decidable (HammingOne u v) := by
  unfold HammingOne; infer_instance

/-- If `HammingOne u v` and `u i ≠ v i`, then `v = flipBit u i`. -/
theorem hammingOne_eq_flipBit_of_ne {n : Nat} {u v : Fin n → Bool} (h : HammingOne u v)
    {i : Fin n} (hne : u i ≠ v i) : v = flipBit u i := by
  rcases h with ⟨j, rfl⟩
  by_cases hij : j = i
  · subst hij; rfl
  · exfalso
    exact hne (by simp [flipBit, Ne.symm hij])

/-- Symmetry of `HammingOne`. -/
theorem hammingOne_symm {n : Nat} {u v : Fin n → Bool} (h : HammingOne u v) :
    HammingOne v u := by
  rcases h with ⟨i, rfl⟩
  exact ⟨i, (flipBit_flipBit u i).symm⟩

/-- Elementary 2-term Cauchy-Schwarz inequality used in the inductive step of Khrapchenko's bound:
if `e₁² ≤ L₁ A B₁` and `e₂² ≤ L₂ A B₂` with all quantities non-negative, then
`(e₁ + e₂)² ≤ (L₁ + L₂) A (B₁ + B₂)`. -/
theorem khrapchenko_cs_step {e₁ e₂ L₁ L₂ A B₁ B₂ : ℝ}
    (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hA : 0 ≤ A) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (h1 : e₁ ^ 2 ≤ L₁ * A * B₁) (h2 : e₂ ^ 2 ≤ L₂ * A * B₂) :
    (e₁ + e₂) ^ 2 ≤ (L₁ + L₂) * A * (B₁ + B₂) := by
  have hprod : (2 * e₁ * e₂) ^ 2 ≤ (L₁ * A * B₂ + L₂ * A * B₁) ^ 2 := by
    have h4 : 4 * (e₁ ^ 2 * e₂ ^ 2) ≤ 4 * ((L₁ * A * B₁) * (L₂ * A * B₂)) := by
      have hm := mul_le_mul h1 h2 (sq_nonneg e₂) (by positivity)
      linarith
    have hamgm : 4 * ((L₁ * A * B₁) * (L₂ * A * B₂)) ≤ (L₁ * A * B₂ + L₂ * A * B₁) ^ 2 := by
      nlinarith [sq_nonneg (L₁ * A * B₂ - L₂ * A * B₁)]
    have hsq : (2 * e₁ * e₂) ^ 2 = 4 * (e₁ ^ 2 * e₂ ^ 2) := by ring
    linarith
  have hcross : 2 * e₁ * e₂ ≤ L₁ * A * B₂ + L₂ * A * B₁ := by
    have hnn1 : 0 ≤ 2 * e₁ * e₂ := by positivity
    have hnn2 : 0 ≤ L₁ * A * B₂ + L₂ * A * B₁ := by positivity
    nlinarith
  nlinarith

/-- **Weighted Khrapchenko Theorem on De Morgan Formulas:**
For every De Morgan formula `φ : DMFormula n`, non-negative vertex weights `WA, WB` and
non-negative edge weights `WE` supported on Hamming-1 boundary pairs `(u, v)` with
`φ.eval u = true`, `φ.eval v = false`, and `WE u v ≤ min (WA u) (WB v)`,
`(∑ u, ∑ v, WE u v)² ≤ φ.leafSize · (∑ u, WA u) · (∑ v, WB v)`. -/
theorem weighted_khrapchenko_dmFormula {n : Nat} (φ : DMFormula n)
    (WA WB : (Fin n → Bool) → ℝ) (WE : (Fin n → Bool) → (Fin n → Bool) → ℝ)
    (hWA : ∀ u, 0 ≤ WA u) (hWB : ∀ v, 0 ≤ WB v) (hWE : ∀ u v, 0 ≤ WE u v)
    (hsupp : ∀ u v, WE u v ≠ 0 → φ.eval u = true ∧ φ.eval v = false ∧ HammingOne u v)
    (hboundA : ∀ u v, WE u v ≤ WA u) (hboundB : ∀ u v, WE u v ≤ WB v) :
    (∑ u : Fin n → Bool, ∑ v : Fin n → Bool, WE u v) ^ 2 ≤
      (φ.leafSize : ℝ) * (∑ u : Fin n → Bool, WA u) * (∑ v : Fin n → Bool, WB v) := by
  induction φ generalizing WA WB WE with
  | const b =>
      have hzero : (∑ u : Fin n → Bool, ∑ v : Fin n → Bool, WE u v) = 0 := by
        apply Finset.sum_eq_zero; intro u _
        apply Finset.sum_eq_zero; intro v _
        by_contra hne
        obtain ⟨hu, hv, _⟩ := hsupp u v hne
        simp only [DMFormula.eval] at hu hv
        rw [hu] at hv; cases hv
      rw [hzero]
      simp [DMFormula.leafSize]
  | lit i pos =>
      have hA_le : (∑ u : Fin n → Bool, ∑ v : Fin n → Bool, WE u v) ≤
          ∑ u : Fin n → Bool, WA u := by
        apply Finset.sum_le_sum
        intro u _
        have hsingle : (∑ v : Fin n → Bool, WE u v) = WE u (flipBit u i) := by
          rw [Finset.sum_eq_single (flipBit u i)]
          · intro v _ hne
            by_contra hnz
            obtain ⟨hu, hv, hH⟩ := hsupp u v hnz
            have hui : u i ≠ v i := by
              simp only [DMFormula.eval] at hu hv
              cases pos <;> simp at hu hv <;> simp [hu, hv]
            exact hne (hammingOne_eq_flipBit_of_ne hH hui)
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsingle]
        exact hboundA u (flipBit u i)
      have hB_le : (∑ u : Fin n → Bool, ∑ v : Fin n → Bool, WE u v) ≤
          ∑ v : Fin n → Bool, WB v := by
        rw [Finset.sum_comm]
        apply Finset.sum_le_sum
        intro v _
        have hsingle : (∑ u : Fin n → Bool, WE u v) = WE (flipBit v i) v := by
          rw [Finset.sum_eq_single (flipBit v i)]
          · intro u _ hne
            by_contra hnz
            obtain ⟨hu, hv, hH⟩ := hsupp u v hnz
            have hvi : v i ≠ u i := by
              simp only [DMFormula.eval] at hu hv
              cases pos <;> simp at hu hv <;> simp [hu, hv]
            exact hne (hammingOne_eq_flipBit_of_ne (hammingOne_symm hH) hvi)
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsingle]
        exact hboundB (flipBit v i) v
      have hE_nn : 0 ≤ ∑ u : Fin n → Bool, ∑ v : Fin n → Bool, WE u v :=
        Finset.sum_nonneg (fun u _ => Finset.sum_nonneg (fun v _ => hWE u v))
      have hA_nn : 0 ≤ ∑ u : Fin n → Bool, WA u := Finset.sum_nonneg (fun u _ => hWA u)
      simp only [DMFormula.leafSize, Nat.cast_one, one_mul, sq]
      exact mul_le_mul hA_le hB_le hE_nn hA_nn
  | and a b iha ihb =>
      let WB₁ : (Fin n → Bool) → ℝ := fun v => if a.eval v = false then WB v else 0
      let WB₂ : (Fin n → Bool) → ℝ := fun v => if a.eval v = true then WB v else 0
      let WE₁ : (Fin n → Bool) → (Fin n → Bool) → ℝ := fun u v => if a.eval v = false then WE u v else 0
      let WE₂ : (Fin n → Bool) → (Fin n → Bool) → ℝ := fun u v => if a.eval v = true then WE u v else 0
      have h1 := iha WA WB₁ WE₁ hWA
        (fun v => by dsimp only [WB₁]; split_ifs <;> [exact hWB v; rfl])
        (fun u v => by dsimp only [WE₁]; split_ifs <;> [exact hWE u v; rfl])
        (fun u v hne => by
          dsimp only [WE₁] at hne; split_ifs at hne with hav
          · obtain ⟨hu, _, hH⟩ := hsupp u v hne
            simp only [DMFormula.eval, Bool.and_eq_true] at hu; exact ⟨hu.1, hav, hH⟩
          · exact absurd rfl hne)
        (fun u v => by dsimp only [WE₁]; split_ifs <;> [exact hboundA u v; exact hWA u])
        (fun u v => by dsimp only [WE₁, WB₁]; split_ifs <;> [exact hboundB u v; rfl])
      have h2 := ihb WA WB₂ WE₂ hWA
        (fun v => by dsimp only [WB₂]; split_ifs <;> [exact hWB v; rfl])
        (fun u v => by dsimp only [WE₂]; split_ifs <;> [exact hWE u v; rfl])
        (fun u v hne => by
          dsimp only [WE₂] at hne; split_ifs at hne with hav
          · obtain ⟨hu, hv, hH⟩ := hsupp u v hne
            simp only [DMFormula.eval, Bool.and_eq_true, Bool.and_eq_false_iff] at hu hv
            exact ⟨hu.2, hv.resolve_left (by rw [hav]; decide), hH⟩
          · exact absurd rfl hne)
        (fun u v => by dsimp only [WE₂]; split_ifs <;> [exact hboundA u v; exact hWA u])
        (fun u v => by dsimp only [WE₂, WB₂]; split_ifs <;> [exact hboundB u v; rfl])
      have hB_sum : (∑ v, WB v) = (∑ v, WB₁ v) + (∑ v, WB₂ v) := by
        rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro v _
        dsimp only [WB₁, WB₂]; cases a.eval v <;> simp
      have hE_sum : (∑ u, ∑ v, WE u v) = (∑ u, ∑ v, WE₁ u v) + (∑ u, ∑ v, WE₂ u v) := by
        rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro u _
        rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro v _
        dsimp only [WE₁, WE₂]; cases a.eval v <;> simp
      rw [hB_sum, hE_sum]; simp only [DMFormula.leafSize, Nat.cast_add]
      exact khrapchenko_cs_step
        (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => by
          dsimp only [WE₁]; split_ifs <;> [exact hWE u v; rfl])
        (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => by
          dsimp only [WE₂]; split_ifs <;> [exact hWE u v; rfl])
        (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Finset.sum_nonneg fun u _ => hWA u)
        (Finset.sum_nonneg fun v _ => by dsimp only [WB₁]; split_ifs <;> [exact hWB v; rfl])
        (Finset.sum_nonneg fun v _ => by dsimp only [WB₂]; split_ifs <;> [exact hWB v; rfl]) h1 h2
  | or a b iha ihb =>
      let WA₁ : (Fin n → Bool) → ℝ := fun u => if a.eval u = true then WA u else 0
      let WA₂ : (Fin n → Bool) → ℝ := fun u => if a.eval u = false then WA u else 0
      let WE₁ : (Fin n → Bool) → (Fin n → Bool) → ℝ := fun u v => if a.eval u = true then WE u v else 0
      let WE₂ : (Fin n → Bool) → (Fin n → Bool) → ℝ := fun u v => if a.eval u = false then WE u v else 0
      have h1 := iha WA₁ WB WE₁
        (fun u => by dsimp only [WA₁]; split_ifs <;> [exact hWA u; rfl]) hWB
        (fun u v => by dsimp only [WE₁]; split_ifs <;> [exact hWE u v; rfl])
        (fun u v hne => by
          dsimp only [WE₁] at hne; split_ifs at hne with hau
          · obtain ⟨_, hv, hH⟩ := hsupp u v hne
            simp only [DMFormula.eval, Bool.or_eq_false_iff] at hv; exact ⟨hau, hv.1, hH⟩
          · exact absurd rfl hne)
        (fun u v => by dsimp only [WE₁, WA₁]; split_ifs <;> [exact hboundA u v; rfl])
        (fun u v => by dsimp only [WE₁]; split_ifs <;> [exact hboundB u v; exact hWB v])
      have h2 := ihb WA₂ WB WE₂
        (fun u => by dsimp only [WA₂]; split_ifs <;> [exact hWA u; rfl]) hWB
        (fun u v => by dsimp only [WE₂]; split_ifs <;> [exact hWE u v; rfl])
        (fun u v hne => by
          dsimp only [WE₂] at hne; split_ifs at hne with hau
          · obtain ⟨hu, hv, hH⟩ := hsupp u v hne
            simp only [DMFormula.eval, Bool.or_eq_true, Bool.or_eq_false_iff] at hu hv
            exact ⟨hu.resolve_left (by rw [hau]; decide), hv.2, hH⟩
          · exact absurd rfl hne)
        (fun u v => by dsimp only [WE₂, WA₂]; split_ifs <;> [exact hboundA u v; rfl])
        (fun u v => by dsimp only [WE₂]; split_ifs <;> [exact hboundB u v; exact hWB v])
      have hA_sum : (∑ u, WA u) = (∑ u, WA₁ u) + (∑ u, WA₂ u) := by
        rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro u _
        dsimp only [WA₁, WA₂]; cases a.eval u <;> simp
      have hE_sum : (∑ u, ∑ v, WE u v) = (∑ u, ∑ v, WE₁ u v) + (∑ u, ∑ v, WE₂ u v) := by
        rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro u _
        rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro v _
        dsimp only [WE₁, WE₂]; cases a.eval u <;> simp
      rw [hA_sum, hE_sum]; simp only [DMFormula.leafSize, Nat.cast_add]
      have h1' : (∑ u, ∑ v, WE₁ u v) ^ 2 ≤ (a.leafSize : ℝ) * (∑ v, WB v) * (∑ u, WA₁ u) := by linarith
      have h2' : (∑ u, ∑ v, WE₂ u v) ^ 2 ≤ (b.leafSize : ℝ) * (∑ v, WB v) * (∑ u, WA₂ u) := by linarith
      have hcs := khrapchenko_cs_step
        (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => by
          dsimp only [WE₁]; split_ifs <;> [exact hWE u v; rfl])
        (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => by
          dsimp only [WE₂]; split_ifs <;> [exact hWE u v; rfl])
        (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Finset.sum_nonneg fun v _ => hWB v)
        (Finset.sum_nonneg fun u _ => by dsimp only [WA₁]; split_ifs <;> [exact hWA u; rfl])
        (Finset.sum_nonneg fun u _ => by dsimp only [WA₂]; split_ifs <;> [exact hWA u; rfl]) h1' h2'
      linarith

/-- **Khrapchenko's Quadratic Lower Bound for `PARITY_n`:**
Every De Morgan formula computing `parityFn n` has leaf size at least `n²`. -/
theorem parityFn_minLeafSize_ge_sq (n : Nat) :
    n ^ 2 ≤ minLeafSize (parityFn n) := by
  by_cases hn : n = 0
  · subst hn; simp
  obtain ⟨φ, hφ, hsz, _⟩ := exists_minimal_dmFormula (parityFn n)
  let WA : (Fin n → Bool) → ℝ := fun u => if parityFn n u = true then 1 else 0
  let WB : (Fin n → Bool) → ℝ := fun v => if parityFn n v = false then 1 else 0
  let WE : (Fin n → Bool) → (Fin n → Bool) → ℝ := fun u v =>
    if parityFn n u = true ∧ parityFn n v = false ∧ HammingOne u v then 1 else 0
  have hk := weighted_khrapchenko_dmFormula φ WA WB WE
    (fun u => by dsimp only [WA]; split_ifs <;> norm_num)
    (fun v => by dsimp only [WB]; split_ifs <;> norm_num)
    (fun u v => by dsimp only [WE]; split_ifs <;> norm_num)
    (fun u v hne => by
      dsimp only [WE] at hne
      split_ifs at hne with h
      · exact ⟨by rw [hφ]; exact h.1, by rw [hφ]; exact h.2.1, h.2.2⟩
      · exact absurd rfl hne)
    (fun u v => by
      dsimp only [WE, WA]; split_ifs with h1 h2
      · norm_num
      · exact absurd h1.1 h2
      · norm_num
      · norm_num)
    (fun u v => by
      dsimp only [WE, WB]; split_ifs with h1 h2
      · norm_num
      · exact absurd h1.2.1 h2
      · norm_num
      · norm_num)
  have hsumA_eq_sumB : (∑ u : Fin n → Bool, WA u) = ∑ v : Fin n → Bool, WB v := by
    let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    refine Fintype.sum_equiv (Equiv.mk (fun u => flipBit u i₀) (fun u => flipBit u i₀)
      (fun u => flipBit_flipBit u i₀) (fun u => flipBit_flipBit u i₀)) _ _ ?_
    intro u
    dsimp only [WA, WB, Equiv.coe_fn_mk]
    have hfl : parityFn n (flipBit u i₀) = !parityFn n u := by
      unfold flipBit; exact parityFn_update_not u i₀
    rw [hfl]
    cases parityFn n u <;> simp
  have hsumA_pos : (0 : ℝ) < ∑ u : Fin n → Bool, WA u := by
    have htot : (∑ u : Fin n → Bool, WA u) + (∑ v : Fin n → Bool, WB v) =
        ((2 ^ n : Nat) : ℝ) := by
      rw [← Finset.sum_add_distrib]
      have h1 : ∀ u : Fin n → Bool, WA u + WB u = 1 := by
        intro u; dsimp only [WA, WB]; cases parityFn n u <;> norm_num
      simp [h1]
    have h2pos : (0 : ℝ) < ((2 ^ n : Nat) : ℝ) := by positivity
    linarith
  have hsumE : (∑ u : Fin n → Bool, ∑ v : Fin n → Bool, WE u v) =
      (n : ℝ) * (∑ u : Fin n → Bool, WA u) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    by_cases hu : parityFn n u = true
    · simp only [WA, hu, ↓reduceIte, mul_one]
      have hsub : (∑ v : Fin n → Bool, WE u v) =
          ∑ v ∈ (Finset.univ : Finset (Fin n)).image (fun i => flipBit u i), (1 : ℝ) := by
        trans (∑ v ∈ (Finset.univ : Finset (Fin n)).image (fun i => flipBit u i), WE u v)
        · symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro v _ hnot
          dsimp only [WE]
          have hnot_h : ¬(parityFn n u = true ∧ parityFn n v = false ∧ HammingOne u v) := by
            rintro ⟨_, _, i, rfl⟩
            exact hnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
          simp only [hnot_h, ↓reduceIte]
        · apply Finset.sum_congr rfl
          intro v hv
          rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
          have hfl : parityFn n (flipBit u i) = false := by
            unfold flipBit; rw [parityFn_update_not, hu]; rfl
          simp [WE, hu, hfl, HammingOne]
      rw [hsub, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_image_of_injective]
      · simp
      · intro i j heq
        by_contra hne
        have h1 := congrFun heq i
        simp only [flipBit_self, flipBit_of_ne u hne] at h1
        cases h : u i <;> rw [h] at h1 <;> cases h1
    · simp [WA, hu]
      apply Finset.sum_eq_zero
      intro v _; simp [WE, hu]
  rw [hsumE, ← hsumA_eq_sumB, hsz] at hk
  have hsq_pos : 0 < (∑ u : Fin n → Bool, WA u) ^ 2 := pow_pos hsumA_pos 2
  have hle_real : ((n : ℝ) ^ 2) ≤ (minLeafSize (parityFn n) : ℝ) := by
    nlinarith
  exact_mod_cast hle_real

/-- Helper embedding variables of a formula via an index map `f : Fin m → Fin n`. -/
def reindexDM {m n : Nat} (f : Fin m → Fin n) : DMFormula m → DMFormula n
  | .const b => .const b
  | .lit i pos => .lit (f i) pos
  | .and a b => .and (reindexDM f a) (reindexDM f b)
  | .or a b => .or (reindexDM f a) (reindexDM f b)

/-- `reindexDM` composes evaluation with `f`. -/
@[simp] theorem eval_reindexDM {m n : Nat} (f : Fin m → Fin n) (φ : DMFormula m)
    (x : Fin n → Bool) :
    (reindexDM f φ).eval x = φ.eval (fun i => x (f i)) := by
  induction φ with
  | const _ => rfl
  | lit _ pos => cases pos <;> rfl
  | and _ _ iha ihb => simp [reindexDM, DMFormula.eval, iha, ihb]
  | or _ _ iha ihb => simp [reindexDM, DMFormula.eval, iha, ihb]

/-- `reindexDM` preserves `leafSize`. -/
@[simp] theorem leafSize_reindexDM {m n : Nat} (f : Fin m → Fin n) (φ : DMFormula m) :
    (reindexDM f φ).leafSize = φ.leafSize := by
  induction φ with
  | const _ => rfl
  | lit _ _ => rfl
  | and _ _ iha ihb => simp [reindexDM, DMFormula.leafSize, iha, ihb]
  | or _ _ iha ihb => simp [reindexDM, DMFormula.leafSize, iha, ihb]

/-- Recursive De Morgan formula computing `parityFn (2 ^ k)` with exact leaf size `4 ^ k = (2 ^ k)²`. -/
def parityPow2Formula : (k : Nat) → DMFormula (2 ^ k)
  | 0 => .lit ⟨0, by norm_num⟩ true
  | k + 1 =>
      let leftIdx : Fin (2 ^ k) → Fin (2 ^ (k + 1)) := fun i =>
        ⟨i.val, by have := i.isLt; rw [pow_succ]; omega⟩
      let rightIdx : Fin (2 ^ k) → Fin (2 ^ (k + 1)) := fun i =>
        ⟨2 ^ k + i.val, by have := i.isLt; rw [pow_succ]; omega⟩
      let L := reindexDM leftIdx (parityPow2Formula k)
      let R := reindexDM rightIdx (parityPow2Formula k)
      .or (.and L R.negForm) (.and L.negForm R)

/-- `parityPow2Formula k` has leaf size exactly `4 ^ k = (2 ^ k)²`. -/
theorem leafSize_parityPow2Formula (k : Nat) :
    (parityPow2Formula k).leafSize = (2 ^ k) ^ 2 := by
  induction k with
  | zero => decide
  | succ k' ih =>
      simp only [parityPow2Formula, DMFormula.leafSize, DMFormula.leafSize_negForm,
        leafSize_reindexDM, ih, pow_succ]
      ring

private theorem parityFn_split {a b : Nat} (x : Fin (a + b) → Bool) :
    parityFn (a + b) x =
      xor (parityFn a (fun i => x ⟨i.val, by omega⟩))
          (parityFn b (fun j => x ⟨a + j.val, by omega⟩)) := by
  unfold parityFn
  have hrange : List.finRange (a + b) =
      (List.finRange a).map (fun i => ⟨i.val, by omega⟩) ++
      (List.finRange b).map (fun j => ⟨a + j.val, by omega⟩) := by
    apply List.ext_getElem
    · simp
    · intro idx h1 h2
      simp only [List.getElem_finRange, List.getElem_append, List.length_map,
        List.length_finRange, List.getElem_map]
      split_ifs with hlt
      · rfl
      · ext; dsimp; omega
  have hshift : ∀ (l : List (Fin (a + b))) (init : Bool),
      l.foldl (fun acc i => xor acc (x i)) init =
        xor init (l.foldl (fun acc i => xor acc (x i)) false) := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons c t ih =>
        intro init
        simp only [List.foldl_cons, Bool.false_xor]
        rw [ih (xor init (x c)), ih (x c), Bool.xor_assoc]
  rw [hrange, List.foldl_append, hshift, List.foldl_map, List.foldl_map]

/-- `parityPow2Formula k` computes `parityFn (2 ^ k)`. -/
theorem eval_parityPow2Formula (k : Nat) (x : Fin (2 ^ k) → Bool) :
    (parityPow2Formula k).eval x = parityFn (2 ^ k) x := by
  induction k with
  | zero =>
      have hr : List.finRange 1 = [⟨0, by decide⟩] := rfl
      simp [parityPow2Formula, DMFormula.eval, parityFn, hr]
  | succ k' ih =>
      have hcast : 2 ^ (k' + 1) = 2 ^ k' + 2 ^ k' := by rw [pow_succ]; ring
      let x' : Fin (2 ^ k' + 2 ^ k') → Bool := fun i => x ⟨i.val, by omega⟩
      have hpar : parityFn (2 ^ (k' + 1)) x =
          xor (parityFn (2 ^ k') (fun i => x ⟨i.val, by have := i.isLt; rw [pow_succ]; omega⟩))
              (parityFn (2 ^ k') (fun i => x ⟨2 ^ k' + i.val, by have := i.isLt; rw [pow_succ]; omega⟩)) := by
        have heq : parityFn (2 ^ (k' + 1)) x = parityFn (2 ^ k' + 2 ^ k') x' := by
          unfold parityFn
          have hr : (List.finRange (2 ^ (k' + 1))).map (fun i => x i) =
              (List.finRange (2 ^ k' + 2 ^ k')).map (fun i => x' i) := by
            apply List.ext_getElem
            · simp [hcast]
            · intro idx h1 h2; simp [x']
          have hfm : ∀ {α : Type} (l : List α) (g : α → Bool),
              l.foldl (fun acc i => xor acc (g i)) false = (l.map g).foldl xor false := by
            intro α l g; rw [List.foldl_map]
          rw [hfm (List.finRange _) (fun i => x i), hfm (List.finRange _) (fun i => x' i), hr]
        rw [heq, parityFn_split x']
      simp only [parityPow2Formula, DMFormula.eval, DMFormula.eval_negForm,
        eval_reindexDM, ih, hpar]
      cases parityFn (2 ^ k') (fun i => x ⟨i.val, _⟩) <;>
        cases parityFn (2 ^ k') (fun i => x ⟨2 ^ k' + i.val, _⟩) <;> rfl

/-- Exact minimal De Morgan leaf size of `PARITY_{2^k}` is `(2 ^ k)²`. -/
theorem parityPow2_minLeafSize_eq (k : Nat) :
    minLeafSize (parityFn (2 ^ k)) = (2 ^ k) ^ 2 := by
  apply Nat.le_antisymm
  · calc minLeafSize (parityFn (2 ^ k))
        ≤ (parityPow2Formula k).leafSize := minLeafSize_le_leafSize (eval_parityPow2Formula k)
      _ = (2 ^ k) ^ 2 := leafSize_parityPow2Formula k
  · exact parityFn_minLeafSize_ge_sq (2 ^ k)

/-- Restricting `parityFn n` by any restriction `ρ` retains minimal leaf size at least
`(aliveCount ρ)²`. -/
theorem minLeafSize_restrictEval_parityFn_ge {n : Nat} (ρ : Restriction n) :
    (aliveCount ρ) ^ 2 ≤ minLeafSize (restrictEval (parityFn n) ρ) := by
  let S := aliveSet ρ
  let k := S.card
  let e : Fin k ≃ {i : Fin n // i ∈ S} := (Fintype.equivFinOfCardEq (by simp [k])).symm
  -- Embed `y : Fin k → Bool` into `x : Fin n → Bool` on the alive coordinates.
  let embed : (Fin k → Bool) → (Fin n → Bool) := fun y i =>
    if hi : i ∈ S then y (e.symm ⟨i, hi⟩) else false
  let base : Fin n → Bool := fun i => (ρ i).getD false
  let flip : Bool := parityFn n base
  have heval_embed : ∀ y : Fin k → Bool,
      restrictEval (parityFn n) ρ (embed y) = xor flip (parityFn k y) := by
    intro y
    -- Prove by induction on the number of `true` entries in `y`.
    have hstep : ∀ (t : Finset (Fin k)) (y : Fin k → Bool),
        (∀ j, y j = true → j ∈ t) →
        restrictEval (parityFn n) ρ (embed y) = xor flip (parityFn k y) := by
      intro t
      induction t using Finset.induction_on with
      | empty =>
          intro y hy
          have hy0 : y = fun _ => false := by
            funext j; cases h : y j with
            | false => rfl
            | true => exact absurd (hy j h) (Finset.notMem_empty j)
          subst hy0
          have hfill : fillRestr ρ (embed (fun _ => false)) = base := by
            funext i
            dsimp only [fillRestr, embed, base]
            by_cases hi : i ∈ S
            · have hnone : ρ i = none := (Finset.mem_filter.mp hi).2
              simp [hi, hnone]
            · simp [hi]
          have hpar0 : parityFn k (fun _ => false) = false := by
            unfold parityFn
            have : ∀ (l : List (Fin k)), l.foldl (fun acc _ => xor acc false) false = false := by
              intro l; induction l with
              | nil => rfl
              | cons _ t' iht => exact iht
            exact this _
          simp only [restrictEval, hfill, hpar0, Bool.xor_false, flip]
      | insert a s ha ih =>
          intro y hy
          by_cases hya : y a = false
          · apply ih y
            intro j hj
            rcases Finset.mem_insert.mp (hy j hj) with rfl | hjs
            · rw [hya] at hj; cases hj
            · exact hjs
          · have hyat : y a = true := by cases h : y a <;> [exact absurd h hya; rfl]
            let y' : Fin k → Bool := Function.update y a false
            have hy' : ∀ j, y' j = true → j ∈ s := by
              intro j hj
              by_cases hja : j = a
              · subst hja; simp [y'] at hj
              · simp only [y', Function.update_of_ne hja] at hj
                exact (Finset.mem_insert.mp (hy j hj)).resolve_left hja
            have hih := ih y' hy'
            have hfill_upd : fillRestr ρ (embed y) =
                flipBit (fillRestr ρ (embed y')) (e a).val := by
              funext i
              by_cases hi : i = (e a).val
              · subst hi
                have hmem : (e a).val ∈ S := (e a).property
                have hnone : ρ (e a).val = none := (Finset.mem_filter.mp hmem).2
                simp [fillRestr, hnone, flipBit, embed, hmem, y', hyat]
              · simp only [flipBit_of_ne _ hi, fillRestr, embed]
                by_cases hmem : i ∈ S
                · simp only [hmem, ↓reduceDIte, y']
                  have hne : e.symm ⟨i, hmem⟩ ≠ a := by
                    intro heq
                    apply hi
                    have := congrArg (fun z => (e z).val) heq
                    simpa using this
                  simp [Function.update_of_ne hne]
                · simp [hmem]
            have hy_eq : y = flipBit y' a := by
              funext j
              by_cases hja : j = a
              · subst hja; simp [flipBit, y', hyat]
              · simp [flipBit, y', hja]
            simp only [restrictEval] at hih ⊢
            rw [hfill_upd, hy_eq]
            unfold flipBit
            rw [parityFn_update_not, hih, parityFn_update_not]
            cases flip <;> cases parityFn k y' <;> rfl
    exact hstep Finset.univ y (fun _ _ => Finset.mem_univ _)
  obtain ⟨φ, hφ, hsz, _⟩ := exists_minimal_dmFormula (restrictEval (parityFn n) ρ)
  let pull : DMFormula n → DMFormula k :=
    DMFormula.rec
      (fun b => .const b)
      (fun i pos =>
        if hi : i ∈ S then .lit (e.symm ⟨i, hi⟩) pos else .const (!pos))
      (fun _ _ a b => .and a b)
      (fun _ _ a b => .or a b)
  have hpull_sz : ∀ ψ : DMFormula n, (pull ψ).leafSize ≤ ψ.leafSize := by
    intro ψ
    induction ψ with
    | const _ => exact Nat.le_refl 0
    | lit i pos =>
        simp only [pull, DMFormula.leafSize]
        split_ifs <;> simp [DMFormula.leafSize]
    | and a b iha ihb =>
        change (pull a).leafSize + (pull b).leafSize ≤ a.leafSize + b.leafSize
        omega
    | or a b iha ihb =>
        change (pull a).leafSize + (pull b).leafSize ≤ a.leafSize + b.leafSize
        omega
  have hpull_eval : ∀ (ψ : DMFormula n) (y : Fin k → Bool), (pull ψ).eval y = ψ.eval (embed y) := by
    intro ψ y
    induction ψ with
    | const _ => rfl
    | lit i pos =>
        simp only [pull, embed]
        by_cases hi : i ∈ S
        · simp only [hi, ↓reduceDIte, DMFormula.eval]
        · simp only [hi, ↓reduceDIte, DMFormula.eval]
          cases pos <;> rfl
    | and a b iha ihb =>
        change ((pull a).eval y && (pull b).eval y) = _
        simp only [DMFormula.eval, iha, ihb]
    | or a b iha ihb =>
        change ((pull a).eval y || (pull b).eval y) = _
        simp only [DMFormula.eval, iha, ihb]
  have hpar_le : minLeafSize (parityFn k) ≤ (pull φ).leafSize := by
    cases hfl : flip
    · exact minLeafSize_le_leafSize (fun y => by
        rw [hpull_eval, hφ, heval_embed, hfl, Bool.false_xor])
    · rw [← minLeafSize_not]
      exact minLeafSize_le_leafSize (fun y => by
        rw [hpull_eval, hφ, heval_embed, hfl, Bool.true_xor])
  calc (aliveCount ρ) ^ 2
      = k ^ 2 := rfl
    _ ≤ minLeafSize (parityFn k) := parityFn_minLeafSize_ge_sq k
    _ ≤ (pull φ).leafSize := hpar_le
    _ ≤ φ.leafSize := hpull_sz φ
    _ = minLeafSize (restrictEval (parityFn n) ρ) := hsz

/-- **Matching `PARITY_n` Quadratic Shrinkage Tightness:**
Under `R_p` (`p ∈ [0, 1]`), `𝔼[L*(PARITY_n|_ρ)] ≥ p² · n² + p (1 - p) n ≥ p² · n²`, and for
`n = 2^k` this equals `p² · L*(PARITY_{2^k})`, showing `Γ = 2` cannot be beaten. -/
theorem hastad98_parity_shrinkage_tight (n : Nat) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p ^ 2 * (n : ℝ) ^ 2 + (n : ℝ) * p * (1 - p) ≤
      restrExpect p (fun ρ => (minLeafSize (restrictEval (parityFn n) ρ) : ℝ)) := by
  calc p ^ 2 * (n : ℝ) ^ 2 + (n : ℝ) * p * (1 - p)
      = (n : ℝ) ^ 2 * p ^ 2 + (n : ℝ) * p * (1 - p) := by ring
    _ = restrExpect p (fun ρ : Restriction n => ((aliveCount ρ : ℝ) ^ 2)) :=
        (restrExpect_aliveCount_sq p).symm
    _ ≤ restrExpect p (fun ρ => (minLeafSize (restrictEval (parityFn n) ρ) : ℝ)) := by
        apply restrExpect_mono hp0 hp1
        intro ρ
        exact_mod_cast minLeafSize_restrictEval_parityFn_ge ρ

/-- Power-of-two exact witness: `𝔼_{R_p}[L*(PARITY_{2^k}|_ρ)] ≥ p² · L*(PARITY_{2^k})`. -/
theorem hastad98_parityPow2_shrinkage_tight (k : Nat) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p ^ 2 * (minLeafSize (parityFn (2 ^ k)) : ℝ) ≤
      restrExpect p (fun ρ => (minLeafSize (restrictEval (parityFn (2 ^ k)) ρ) : ℝ)) := by
  have h1 := hastad98_parity_shrinkage_tight (2 ^ k) hp0 hp1
  have h2 : (minLeafSize (parityFn (2 ^ k)) : ℝ) = ((2 ^ k : Nat) : ℝ) ^ 2 := by
    exact_mod_cast parityPow2_minLeafSize_eq k
  rw [h2]
  have hnn : 0 ≤ ((2 ^ k : Nat) : ℝ) * p * (1 - p) := by
    have : 0 ≤ 1 - p := by linarith
    positivity
  linarith

/-- **Strict Optimality of Shrinkage Exponent `Γ = 2`:**
No super-quadratic shrinkage bound `𝔼_{R_p}[L*(φ|_ρ)] ≤ C · p^(2 + ε) · L(φ) + C₀` can hold
uniformly over all `n`, `φ`, and `p ∈ (0, 1]`, for any `ε > 0`, `C ≥ 0`, `C₀ ≥ 0`. -/
theorem hastad98_no_superquadratic_shrinkage {ε C C₀ : ℝ} (hε : 0 < ε) (_hC : 0 ≤ C) (_hC₀ : 0 ≤ C₀) :
    ∃ (k : Nat) (p : ℝ), 0 < p ∧ p ≤ 1 ∧
      C * p ^ ((2 : ℝ) + ε) * ((parityPow2Formula k).leafSize : ℝ) + C₀ <
        restrExpect p (fun ρ => (minLeafSize (restrictEval (parityPow2Formula k).eval ρ) : ℝ)) := by
  -- Helper: for any `a > 1` and `B`, there exists `m : Nat` with `B < a ^ m`.
  have hex_pow : ∀ {a B : ℝ}, 1 < a → ∃ m : Nat, B < a ^ m := by
    intro a B ha
    have hlog : 0 < Real.log a := Real.log_pos ha
    obtain ⟨m, hm⟩ := exists_nat_gt (max B 1 / Real.log a)
    refine ⟨m, ?_⟩
    have h1 : Real.log a * (m : ℝ) ≤ a ^ m - 1 := by
      have ha_pos : 0 < a := by linarith
      have h2 := Real.add_one_le_exp ((m : ℝ) * Real.log a)
      have hexp : Real.exp ((m : ℝ) * Real.log a) = a ^ m := by
        rw [mul_comm, ← Real.rpow_def_of_pos ha_pos, Real.rpow_natCast]
      linarith
    have h3 : max B 1 < (m : ℝ) * Real.log a := (div_lt_iff₀ hlog).mp hm
    have hB : B ≤ max B 1 := le_max_left B 1
    linarith
  obtain ⟨m, hm⟩ : ∃ m : Nat, (2 : ℝ) * C + 1 < ((2 : ℝ) ^ ε) ^ m :=
    hex_pow (Real.one_lt_rpow (by norm_num) hε)
  let p : ℝ := ((2 : ℝ) ^ m)⁻¹
  have hp_pos : 0 < p := by dsimp only [p]; positivity
  have hp_le : p ≤ 1 := by
    dsimp only [p]
    rw [inv_le_one₀ (by positivity)]
    exact one_le_pow₀ (by norm_num)
  have hp_eps : C * p ^ ε ≤ 1 / 2 := by
    have hpe : p ^ ε = (((2 : ℝ) ^ ε) ^ m)⁻¹ := by
      dsimp only [p]
      rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
    rw [hpe]
    have hpos : 0 < ((2 : ℝ) ^ ε) ^ m := by positivity
    rw [← div_eq_mul_inv, div_le_iff₀ hpos]
    linarith
  obtain ⟨k, hk⟩ : ∃ k : Nat, (2 * (C₀ + 1)) / (p ^ 2) < ((2 : ℝ) ^ 2) ^ k :=
    hex_pow (by norm_num : (1 : ℝ) < (2 : ℝ) ^ 2)
  refine ⟨k, p, hp_pos, hp_le, ?_⟩
  have htight := hastad98_parityPow2_shrinkage_tight k (le_of_lt hp_pos) hp_le
  have hcongr : restrExpect p (fun ρ => (minLeafSize (restrictEval (parityPow2Formula k).eval ρ) : ℝ)) =
      restrExpect p (fun ρ => (minLeafSize (restrictEval (parityFn (2 ^ k)) ρ) : ℝ)) := by
    unfold restrExpect
    apply Finset.sum_congr rfl
    intro ρ _
    congr 1
    exact congrArg (Nat.cast : Nat → ℝ)
      (minLeafSize_congr (fun x => eval_parityPow2Formula k (fillRestr ρ x)))
  rw [hcongr]
  have hsz : ((parityPow2Formula k).leafSize : ℝ) = ((2 : ℝ) ^ 2) ^ k := by
    rw [leafSize_parityPow2Formula]
    push_cast; rw [← pow_mul, ← pow_mul, mul_comm]
  have hmin : (minLeafSize (parityFn (2 ^ k)) : ℝ) = ((2 : ℝ) ^ 2) ^ k := by
    rw [parityPow2_minLeafSize_eq]
    push_cast; rw [← pow_mul, ← pow_mul, mul_comm]
  have hpow_add : p ^ ((2 : ℝ) + ε) = p ^ 2 * p ^ ε := by
    rw [Real.rpow_add hp_pos, Real.rpow_two]
  have hbig : C₀ < (1 / 2) * (p ^ 2 * ((2 : ℝ) ^ 2) ^ k) := by
    have hk' : 2 * (C₀ + 1) < p ^ 2 * ((2 : ℝ) ^ 2) ^ k := by
      have htmp := (div_lt_iff₀ (pow_pos hp_pos 2)).mp hk
      rw [mul_comm (((2 : ℝ) ^ 2) ^ k) (p ^ 2)] at htmp
      exact htmp
    calc C₀ < (2 * (C₀ + 1)) / 2 := by linarith
      _ < (p ^ 2 * ((2 : ℝ) ^ 2) ^ k) / 2 := div_lt_div_of_pos_right hk' (by norm_num)
      _ = (1 / 2) * (p ^ 2 * ((2 : ℝ) ^ 2) ^ k) := by ring
  rw [hsz, hpow_add]
  rw [hmin] at htight
  have hmul : C * (p ^ 2 * p ^ ε) * ((2 : ℝ) ^ 2) ^ k =
      (C * p ^ ε) * (p ^ 2 * ((2 : ℝ) ^ 2) ^ k) := by ring
  rw [hmul]
  have h1 : (C * p ^ ε) * (p ^ 2 * ((2 : ℝ) ^ 2) ^ k) ≤
      (1 / 2) * (p ^ 2 * ((2 : ℝ) ^ 2) ^ k) :=
    mul_le_mul_of_nonneg_right hp_eps (by positivity)
  calc (C * p ^ ε) * (p ^ 2 * ((2 : ℝ) ^ 2) ^ k) + C₀
      < (1 / 2) * (p ^ 2 * ((2 : ℝ) ^ 2) ^ k) + (1 / 2) * (p ^ 2 * ((2 : ℝ) ^ 2) ^ k) :=
        add_lt_add_of_le_of_lt h1 hbig
    _ = p ^ 2 * ((2 : ℝ) ^ 2) ^ k := by ring
    _ ≤ restrExpect p (fun ρ => (minLeafSize (restrictEval (parityFn (2 ^ k)) ρ) : ℝ)) := htight

/-! ## Section 2: Filters on Restrictions and Filter-Conditioned Single-Literal Bound -/

/-- A predicate `Δ` on restrictions is a **filter** (Håstad 1998) if it is closed under
assigning any free (`none`) variable to either Boolean constant. -/
def IsFilter {n : Nat} (Δ : Restriction n → Prop) : Prop :=
  ∀ (ρ : Restriction n) (i : Fin n) (b : Bool),
    Δ ρ → ρ i = none → Δ (Function.update ρ i (some b))

/-- The universal filter containing all restrictions. -/
theorem isFilter_univ {n : Nat} : IsFilter (fun _ : Restriction n => True) :=
  fun _ _ _ _ _ => trivial

/-- Intersection of two filters is a filter. -/
theorem isFilter_and {n : Nat} {Δ₁ Δ₂ : Restriction n → Prop}
    (h₁ : IsFilter Δ₁) (h₂ : IsFilter Δ₂) :
    IsFilter (fun ρ => Δ₁ ρ ∧ Δ₂ ρ) :=
  fun ρ i b hρ hnone => ⟨h₁ ρ i b hρ.1 hnone, h₂ ρ i b hρ.2 hnone⟩

/-- Total `R_p`-weight of a subset `Δ ⊆ Restriction n`. -/
noncomputable def filterWeight {n : Nat} (p : ℝ) (Δ : Restriction n → Prop)
    [DecidablePred Δ] : ℝ :=
  ∑ ρ : Restriction n, if Δ ρ then restrWeight p ρ else 0

/-- Conditional expectation of `X` given `Δ` under `R_p`. -/
noncomputable def filterExpect {n : Nat} (p : ℝ) (Δ : Restriction n → Prop)
    [DecidablePred Δ] (X : Restriction n → ℝ) : ℝ :=
  (∑ ρ : Restriction n, if Δ ρ then restrWeight p ρ * X ρ else 0) / filterWeight p Δ

/-- Conditional probability of `E` given `Δ` under `R_p`. -/
noncomputable def filterProb {n : Nat} (p : ℝ) (Δ : Restriction n → Prop)
    [DecidablePred Δ] (E : Restriction n → Prop) [DecidablePred E] : ℝ :=
  (∑ ρ : Restriction n, if Δ ρ ∧ E ρ then restrWeight p ρ else 0) / filterWeight p Δ

/-- On the universal filter, `filterWeight` equals `1`. -/
theorem filterWeight_univ {n : Nat} (p : ℝ) :
    filterWeight p (fun _ : Restriction n => True) = 1 := by
  simp [filterWeight, sum_restrWeight]

/-- On the universal filter, `filterExpect` equals `restrExpect`. -/
theorem filterExpect_univ {n : Nat} (p : ℝ) (X : Restriction n → ℝ) :
    filterExpect p (fun _ : Restriction n => True) X = restrExpect p X := by
  simp [filterExpect, filterWeight_univ, restrExpect]

/-- `filterWeight p Δ ≥ 0` for `p ∈ [0, 1]`. -/
theorem filterWeight_nonneg {n : Nat} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (Δ : Restriction n → Prop) [DecidablePred Δ] : 0 ≤ filterWeight p Δ := by
  apply Finset.sum_nonneg
  intro ρ _; split_ifs
  · exact restrWeight_nonneg hp0 hp1 ρ
  · rfl

/-- `filterExpect` is monotone under pointwise inequalities on `Δ`. -/
theorem filterExpect_mono {n : Nat} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {Δ : Restriction n → Prop} [DecidablePred Δ] {X Y : Restriction n → ℝ}
    (h : ∀ ρ, Δ ρ → X ρ ≤ Y ρ) :
    filterExpect p Δ X ≤ filterExpect p Δ Y := by
  unfold filterExpect
  apply div_le_div_of_nonneg_right _ (filterWeight_nonneg hp0 hp1 Δ)
  apply Finset.sum_le_sum
  intro ρ _; split_ifs with hΔ
  · exact mul_le_mul_of_nonneg_left (h ρ hΔ) (restrWeight_nonneg hp0 hp1 ρ)
  · rfl

/-- Linearity of `filterExpect` under addition. -/
theorem filterExpect_add {n : Nat} (p : ℝ) (Δ : Restriction n → Prop) [DecidablePred Δ]
    (X Y : Restriction n → ℝ) :
    filterExpect p Δ (fun ρ => X ρ + Y ρ) = filterExpect p Δ X + filterExpect p Δ Y := by
  unfold filterExpect
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1; apply Finset.sum_congr rfl
  intro ρ _; split_ifs <;> ring

/-- **Exact Filter-Shift Identity:**
Suppose `A ⊆ Restriction n` satisfies `∀ ρ, A ρ → ρ i = none` and is closed under fixing any
other free coordinate `j ≠ i`. Letting `Δ' σ := σ i = some b ∧ A (Function.update σ i none)`,
1. `Δ'` is a filter,
2. `∑_{ρ ∈ A} w(ρ) · X(ρ[i := b]) = (2p / (1 - p)) · ∑_{σ ∈ Δ'} w(σ) · X(σ)`,
3. If `filterWeight p Δ' > 0`, `∑_{ρ ∈ A} w(ρ) · X(ρ[i := b]) = filterWeight p A · filterExpect p Δ' X`. -/
theorem filterShift_isFilter {n : Nat} {A : Restriction n → Prop} (i : Fin n) (b : Bool)
    (hclosed : ∀ (ρ : Restriction n) (j : Fin n) (c : Bool),
      A ρ → j ≠ i → ρ j = none → A (Function.update ρ j (some c))) :
    IsFilter (fun σ : Restriction n => σ i = some b ∧ A (Function.update σ i none)) := by
  intro σ j c ⟨hσi, hA⟩ hnone
  have hji : j ≠ i := by
    intro heq; subst heq; rw [hσi] at hnone; cases hnone
  refine ⟨by rw [Function.update_of_ne hji.symm, hσi], ?_⟩
  have hcomm : Function.update (Function.update σ j (some c)) i none =
      Function.update (Function.update σ i none) j (some c) := by
    funext k
    by_cases hki : k = i
    · subst hki; simp [hji.symm]
    · by_cases hkj : k = j
      · subst hkj; simp [hji]
      · simp [hki, hkj]
  rw [hcomm]
  exact hclosed _ j c hA hji (by rw [Function.update_of_ne hji, hnone])

/-- Exact weight-shift sum identity for fixing free coordinate `i` to `some b`. -/
theorem sum_shift_some {n : Nat} {p : ℝ} (hp1 : p ≠ 1) {A : Restriction n → Prop} [DecidablePred A]
    (i : Fin n) (b : Bool) (hnone : ∀ ρ, A ρ → ρ i = none) (X : Restriction n → ℝ) :
    (∑ ρ : Restriction n, if A ρ then restrWeight p ρ * X (Function.update ρ i (some b)) else 0) =
      (2 * p / (1 - p)) *
        ∑ σ : Restriction n,
          if σ i = some b ∧ A (Function.update σ i none) then restrWeight p σ * X σ else 0 := by
  have hne : 1 - p ≠ 0 := sub_ne_zero.mpr hp1.symm
  rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_bij (fun ρ _ => Function.update ρ i (some b)) ?_ ?_ ?_ ?_
  · intro ρ hρ
    have hA : A ρ := (Finset.mem_filter.mp hρ).2
    have hupd : Function.update (Function.update ρ i (some b)) i none = ρ := by
      funext j
      by_cases hji : j = i
      · subst hji; simp [hnone ρ hA]
      · simp [hji]
    simp [hupd, hA]
  · intro ρ₁ hρ₁ ρ₂ hρ₂ heq
    have hA₁ : A ρ₁ := (Finset.mem_filter.mp hρ₁).2
    have hA₂ : A ρ₂ := (Finset.mem_filter.mp hρ₂).2
    funext j
    by_cases hji : j = i
    · subst hji; rw [hnone ρ₁ hA₁, hnone ρ₂ hA₂]
    · have := congrFun heq j
      simpa [hji] using this
  · intro σ hσ
    obtain ⟨hσi, hA⟩ := (Finset.mem_filter.mp hσ).2
    refine ⟨Function.update σ i none, by simp [hA], ?_⟩
    funext j
    by_cases hji : j = i
    · subst hji; simp [hσi]
    · simp [hji]
  · intro ρ hρ
    have hA : A ρ := (Finset.mem_filter.mp hρ).2
    have hw := restrWeight_update_some_of_none p ρ i (hnone ρ hA) b
    have hw' : restrWeight p ρ = (2 * p / (1 - p)) * restrWeight p (Function.update ρ i (some b)) := by
      field_simp [hne]; linarith
    rw [hw']; ring

/-- Conditional-expectation form of the filter-shift identity: when `X ≥ 0` and `filterExpect p Δ' X ≤ B`,
`∑_{ρ ∈ A} w(ρ) · X(ρ[i := b]) ≤ filterWeight p A · B`. -/
theorem sum_shift_some_le {n : Nat} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {A : Restriction n → Prop} [DecidablePred A] (i : Fin n) (b : Bool)
    (hnone : ∀ ρ, A ρ → ρ i = none) (X : Restriction n → ℝ) {B : ℝ}
    (hB : ∀ [DecidablePred (fun σ : Restriction n => σ i = some b ∧ A (Function.update σ i none))],
      0 < filterWeight p (fun σ => σ i = some b ∧ A (Function.update σ i none)) →
      filterExpect p (fun σ => σ i = some b ∧ A (Function.update σ i none)) X ≤ B) :
    (∑ ρ : Restriction n, if A ρ then restrWeight p ρ * X (Function.update ρ i (some b)) else 0) ≤
      filterWeight p A * B := by
  let Δ' : Restriction n → Prop := fun σ => σ i = some b ∧ A (Function.update σ i none)
  have hshiftX := sum_shift_some (ne_of_lt hp1) i b hnone X
  have hshift1 := sum_shift_some (ne_of_lt hp1) i b hnone (fun _ => 1)
  simp only [mul_one] at hshift1
  have h2p_pos : 0 < 2 * p / (1 - p) := div_pos (by linarith) (by linarith)
  by_cases hpos : 0 < filterWeight p Δ'
  · have hle := hB hpos
    unfold filterExpect at hle
    have hnum : (∑ σ : Restriction n, if Δ' σ then restrWeight p σ * X σ else 0) ≤
        B * filterWeight p Δ' := (div_le_iff₀ hpos).mp hle
    have hA_eq : filterWeight p A = (2 * p / (1 - p)) * filterWeight p Δ' := by
      unfold filterWeight; exact hshift1
    rw [hshiftX, hA_eq]
    have hcalc : (2 * p / (1 - p)) *
        (∑ σ : Restriction n, if Δ' σ then restrWeight p σ * X σ else 0) ≤
        (2 * p / (1 - p)) * filterWeight p Δ' * B := by
      calc (2 * p / (1 - p)) * (∑ σ : Restriction n, if Δ' σ then restrWeight p σ * X σ else 0)
          ≤ (2 * p / (1 - p)) * (B * filterWeight p Δ') :=
            mul_le_mul_of_nonneg_left hnum (le_of_lt h2p_pos)
        _ = (2 * p / (1 - p)) * filterWeight p Δ' * B := by ring
    exact hcalc
  · have hzero : filterWeight p Δ' = 0 :=
      le_antisymm (not_lt.mp hpos) (filterWeight_nonneg (le_of_lt hp0) (le_of_lt hp1) Δ')
    have hno_σ : ∀ σ : Restriction n, ¬Δ' σ := by
      intro σ hσ
      have hge : restrWeight p σ ≤ filterWeight p Δ' := by
        unfold filterWeight
        calc restrWeight p σ
            = (if Δ' σ then restrWeight p σ else 0) := by simp [hσ]
          _ ≤ ∑ τ : Restriction n, if Δ' τ then restrWeight p τ else 0 :=
              Finset.single_le_sum (f := fun τ : Restriction n => if Δ' τ then restrWeight p τ else 0)
                (fun τ _ => by split_ifs <;> [exact restrWeight_nonneg (le_of_lt hp0) (le_of_lt hp1) τ; rfl])
                (Finset.mem_univ σ)
      linarith [restrWeight_pos hp0 hp1 σ]
    have hsum0 : (∑ σ : Restriction n, if Δ' σ then restrWeight p σ * X σ else 0) = 0 := by
      apply Finset.sum_eq_zero; intro σ _; simp [hno_σ σ]
    have hA0 : filterWeight p A = 0 := by
      change (∑ ρ : Restriction n, if A ρ then restrWeight p ρ else 0) = 0
      rw [hshift1]
      change (2 * p / (1 - p)) * filterWeight p Δ' = 0
      rw [hzero, mul_zero]
    rw [hshiftX, hsum0, hA0]; simp

/-- Compatibility predicate between a restriction `ρ` and a total assignment `x`: `x` agrees with
every fixed coordinate of `ρ`. -/
def Compat {n : Nat} (ρ : Restriction n) (x : Fin n → Bool) : Prop :=
  ∀ i : Fin n, ∀ b : Bool, ρ i = some b → x i = b

instance {n : Nat} (ρ : Restriction n) (x : Fin n → Bool) : Decidable (Compat ρ x) := by
  unfold Compat; infer_instance

/-- `Compat ρ x` iff `fillRestr ρ x = x`. -/
theorem compat_iff_fillRestr_eq {n : Nat} (ρ : Restriction n) (x : Fin n → Bool) :
    Compat ρ x ↔ fillRestr ρ x = x := by
  constructor
  · intro h
    funext i
    cases hri : ρ i with
    | none => simp [fillRestr, hri]
    | some b => simp [fillRestr, hri, h i b hri]
  · intro h i b hri
    have := congrFun h i
    simpa [fillRestr, hri] using this.symm

/-- The number of total Boolean assignments `x : Fin n → Bool` compatible with `ρ` is
`2 ^ (aliveCount ρ)`. -/
theorem card_compat {n : Nat} (ρ : Restriction n) :
    (Finset.univ.filter (fun x : Fin n → Bool => Compat ρ x)).card = 2 ^ (aliveCount ρ) := by
  let S := aliveSet ρ
  let e : {x : Fin n → Bool // Compat ρ x} ≃ ({i : Fin n // i ∈ S} → Bool) :=
    { toFun := fun ⟨x, _⟩ ⟨i, _⟩ => x i
      invFun := fun g =>
        ⟨fun i => if hi : i ∈ S then g ⟨i, hi⟩ else (ρ i).getD false, by
          intro i b hri
          have hnot : i ∉ S := by simp [S, aliveSet, hri]
          simp [hnot, hri]⟩
      left_inv := fun ⟨x, hx⟩ => by
        apply Subtype.ext; funext i
        by_cases hi : i ∈ S
        · simp [hi]
        · simp only [hi, ↓reduceDIte]
          cases hri : ρ i with
          | none => exact absurd (by simp [S, aliveSet, hri]) hi
          | some b => simp [hx i b hri]
      right_inv := fun g => by
        funext ⟨i, hi⟩; simp [hi] }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_coe]
  rfl

/-- **Filter-Conditioned Single-Literal Probability Bound (via Weighted Khrapchenko):**
For every Boolean function `f : (Fin n → Bool) → Bool`, every `p ∈ (0, 1)`, and every filter
`Δ ⊆ Restriction n` with `0 < filterWeight p Δ`,
`Pr_{ρ ~ R_p}[L*(f|_ρ) = 1 | Δ] ≤ (p / (1 - p)) · √(L*(f))`. -/
theorem filterProb_minLeafSize_eq_one_le {n : Nat} (f : (Fin n → Bool) → Bool)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {Δ : Restriction n → Prop} [DecidablePred Δ]
    (hΔ : IsFilter Δ) (hpos : 0 < filterWeight p Δ) :
    filterProb p Δ (fun ρ => minLeafSize (restrictEval f ρ) = 1) ≤
      (p / (1 - p)) * Real.sqrt (minLeafSize f : ℝ) := by
  classical
  obtain ⟨φ, hφ, hsz, _⟩ := exists_minimal_dmFormula f
  let Aset : Restriction n → Prop := fun σ => Δ σ ∧ ∀ x, restrictEval f σ x = true
  let Bset : Restriction n → Prop := fun τ => Δ τ ∧ ∀ x, restrictEval f τ x = false
  let S1 : Restriction n → Prop := fun ρ => Δ ρ ∧ minLeafSize (restrictEval f ρ) = 1
  -- Total-assignment completion weights for `Aset`, `Bset`, and single-literal edges `S1`.
  let WA : (Fin n → Bool) → ℝ := fun u =>
    ∑ σ : Restriction n, if Aset σ ∧ Compat σ u then
      restrWeight p σ / ((2 : ℝ) ^ (aliveCount σ)) else 0
  let WB : (Fin n → Bool) → ℝ := fun v =>
    ∑ τ : Restriction n, if Bset τ ∧ Compat τ v then
      restrWeight p τ / ((2 : ℝ) ^ (aliveCount τ)) else 0
  let IsLit (ρ : Restriction n) (i : Fin n) (pos : Bool) : Prop :=
    ∀ x, restrictEval f ρ x = (if pos then x i else !x i)
  let WE : (Fin n → Bool) → (Fin n → Bool) → ℝ := fun u v =>
    ∑ ρ : Restriction n,
      if S1 ρ ∧ ∃ i : Fin n, v = flipBit u i ∧ IsLit ρ i (u i) ∧
          Compat (Function.update ρ i (some (u i))) u
      then ((1 - p) / (2 * p)) * restrWeight p ρ / ((2 : ℝ) ^ (aliveCount ρ - 1)) else 0
  -- Helper: if `IsLit ρ i pos`, then `ρ i = none` and updating `i` to `pos` / `!pos` gives constants.
  have hlit_none : ∀ {ρ i pos}, IsLit ρ i pos → ρ i = none := by
    intro ρ i pos hlit
    cases hri : ρ i with
    | none => rfl
    | some b =>
        exfalso
        have h3 := hlit (Function.update (fun _ => false) i false)
        have h4 := hlit (Function.update (fun _ => false) i true)
        have hf : fillRestr ρ (Function.update (fun _ => false) i false) =
            fillRestr ρ (Function.update (fun _ => false) i true) := by
          funext j
          by_cases hji : j = i
          · subst hji; simp [fillRestr, hri]
          · simp [fillRestr, hji]
        simp only [restrictEval] at h3 h4
        rw [hf] at h3
        rw [h3] at h4
        cases pos <;> simp at h4
  have hlit_true : ∀ {ρ i pos}, IsLit ρ i pos →
      ∀ x, restrictEval f (Function.update ρ i (some pos)) x = true := by
    intro ρ i pos hlit x
    rw [restrictEval_update_some f ρ i (hlit_none hlit) pos x, hlit]
    cases pos <;> simp
  have hlit_false : ∀ {ρ i pos}, IsLit ρ i pos →
      ∀ x, restrictEval f (Function.update ρ i (some (!pos))) x = false := by
    intro ρ i pos hlit x
    rw [restrictEval_update_some f ρ i (hlit_none hlit) (!pos) x, hlit]
    cases pos <;> simp
  have hlit_unique : ∀ {ρ i₁ i₂ pos₁ pos₂}, IsLit ρ i₁ pos₁ → IsLit ρ i₂ pos₂ →
      i₁ = i₂ ∧ pos₁ = pos₂ := by
    intro ρ i₁ i₂ pos₁ pos₂ h1 h2
    have hi : i₁ = i₂ := by
      by_contra hne
      have ha := (h1 (fun _ => false)).symm.trans (h2 (fun _ => false))
      have hb := (h1 (Function.update (fun _ => false) i₁ true)).symm.trans
        (h2 (Function.update (fun _ => false) i₁ true))
      simp only [Function.update_self, Function.update_of_ne (Ne.symm hne)] at hb
      cases pos₁ <;> cases pos₂ <;> simp at ha hb
    subst hi
    have hp : pos₁ = pos₂ := by
      have ha := (h1 (fun _ => true)).symm.trans (h2 (fun _ => true))
      cases pos₁ <;> cases pos₂ <;> simp at ha <;> rfl
    exact ⟨rfl, hp⟩
  have halive_upd : ∀ (ρ : Restriction n) (i : Fin n) (b : Bool), ρ i = none →
      aliveCount (Function.update ρ i (some b)) = aliveCount ρ - 1 := by
    intro ρ i b hri
    have hset : aliveSet (Function.update ρ i (some b)) = (aliveSet ρ).erase i := by
      ext j
      simp only [aliveSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
    unfold aliveCount
    rw [hset, Finset.card_erase_of_mem (by simp [aliveSet, hri])]
  -- Check WA, WB, WE properties for `weighted_khrapchenko_dmFormula`.
  have hWA_nn : ∀ u, 0 ≤ WA u := fun u => Finset.sum_nonneg (fun σ _ => by
    split_ifs <;> [exact div_nonneg (restrWeight_nonneg (le_of_lt hp0) (le_of_lt hp1) σ) (by positivity); rfl])
  have hWB_nn : ∀ v, 0 ≤ WB v := fun v => Finset.sum_nonneg (fun τ _ => by
    split_ifs <;> [exact div_nonneg (restrWeight_nonneg (le_of_lt hp0) (le_of_lt hp1) τ) (by positivity); rfl])
  have hWE_nn : ∀ u v, 0 ≤ WE u v := fun u v => Finset.sum_nonneg (fun ρ _ => by
    split_ifs
    · have h1mp : 0 ≤ 1 - p := by linarith
      exact div_nonneg (mul_nonneg (div_nonneg h1mp (by positivity))
        (restrWeight_nonneg (le_of_lt hp0) (le_of_lt hp1) ρ)) (by positivity)
    · rfl)
  have hsupp : ∀ u v, WE u v ≠ 0 → φ.eval u = true ∧ φ.eval v = false ∧ HammingOne u v := by
    intro u v hne
    have hex : ∃ ρ : Restriction n, S1 ρ ∧ ∃ i : Fin n, v = flipBit u i ∧ IsLit ρ i (u i) ∧
        Compat (Function.update ρ i (some (u i))) u := by
      by_contra hall; push Not at hall
      apply hne; apply Finset.sum_eq_zero; intro ρ _
      have hnot_h : ¬(S1 ρ ∧ ∃ i : Fin n, v = flipBit u i ∧ IsLit ρ i (u i) ∧
          Compat (Function.update ρ i (some (u i))) u) := by
        rintro ⟨hS, i, hv, hl, hc⟩; exact hall ρ hS i hv hl hc
      simp only [hnot_h, ↓reduceIte]
    rcases hex with ⟨ρ, _, i, rfl, hlit, hcomp⟩
    have hnone := hlit_none hlit
    have hu : f u = true := by
      have h1 := hlit_true hlit u
      rw [restrictEval, (compat_iff_fillRestr_eq _ _).mp hcomp] at h1
      exact h1
    have hcomp_v : Compat (Function.update ρ i (some (!u i))) (flipBit u i) := by
      intro j c hj
      by_cases hji : j = i
      · subst hji; simp only [Function.update_self, Option.some.injEq] at hj; simp [hj]
      · simp only [Function.update_of_ne hji] at hj
        rw [flipBit_of_ne u hji]
        exact hcomp j c (by rw [Function.update_of_ne hji]; exact hj)
    have hv : f (flipBit u i) = false := by
      have h1 := hlit_false hlit (flipBit u i)
      rw [restrictEval, (compat_iff_fillRestr_eq _ _).mp hcomp_v] at h1
      exact h1
    exact ⟨by rw [hφ]; exact hu, by rw [hφ]; exact hv, ⟨i, rfl⟩⟩
  -- Unified edge-to-vertex weight bound for `Aset` (`flipFlag = false`) and `Bset` (`flipFlag = true`).
  have hbound_side : ∀ (u v : Fin n → Bool) (isB : Bool)
      (Target : Restriction n → Prop) [DecidablePred Target] (w : Fin n → Bool),
      (∀ (ρ : Restriction n) (i₀ : Fin n), S1 ρ → IsLit ρ i₀ (u i₀) →
        Compat (Function.update ρ i₀ (some (u i₀))) u →
        v = flipBit u i₀ →
        Target (Function.update ρ i₀ (some (if isB then !u i₀ else u i₀))) ∧
        Compat (Function.update ρ i₀ (some (if isB then !u i₀ else u i₀))) w) →
      WE u v ≤ ∑ σ : Restriction n, if Target σ ∧ Compat σ w then
        restrWeight p σ / ((2 : ℝ) ^ (aliveCount σ)) else 0 := by
    intro u v isB Target _ w hmap
    by_cases hH : HammingOne u v
    · rcases hH with ⟨i₀, rfl⟩
      let T : Finset (Restriction n) := Finset.univ.filter
        (fun ρ => S1 ρ ∧ IsLit ρ i₀ (u i₀) ∧ Compat (Function.update ρ i₀ (some (u i₀))) u)
      let b0 : Bool := if isB then !u i₀ else u i₀
      let fMap : Restriction n → Restriction n := fun ρ => Function.update ρ i₀ (some b0)
      have hWE_eq : WE u (flipBit u i₀) =
          ∑ ρ ∈ T, restrWeight p (fMap ρ) / ((2 : ℝ) ^ (aliveCount (fMap ρ))) := by
        dsimp only [WE]; rw [← Finset.sum_filter]
        have hflt : Finset.univ.filter (fun ρ => S1 ρ ∧ ∃ i : Fin n, flipBit u i₀ = flipBit u i ∧
            IsLit ρ i (u i) ∧ Compat (Function.update ρ i (some (u i))) u) = T := by
          ext ρ; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hS, i, heq, hl, hc⟩
            have hi : i = i₀ := by
              by_contra hne
              have := congrFun heq i₀
              simp only [flipBit_self, flipBit_of_ne u (Ne.symm hne)] at this
              cases hu0 : u i₀ <;> rw [hu0] at this <;> cases this
            subst hi; exact ⟨hS, hl, hc⟩
          · rintro ⟨hS, hl, hc⟩; exact ⟨hS, i₀, rfl, hl, hc⟩
        rw [hflt]; apply Finset.sum_congr rfl; intro ρ hρ
        have hnone := hlit_none (Finset.mem_filter.mp hρ).2.2.1
        dsimp only [fMap]; rw [halive_upd ρ i₀ b0 hnone]
        have hw := restrWeight_update_some_of_none p ρ i₀ hnone b0
        have hEq : ((1 - p) / (2 * p)) * restrWeight p ρ =
            restrWeight p (Function.update ρ i₀ (some b0)) := by
          field_simp [ne_of_gt hp0]; linarith
        rw [hEq]
      have hinjOn : Set.InjOn fMap (↑T : Set (Restriction n)) := by
        intro ρ₁ hρ₁ ρ₂ hρ₂ heq
        have h1 := hlit_none (Finset.mem_filter.mp hρ₁).2.2.1
        have h2 := hlit_none (Finset.mem_filter.mp hρ₂).2.2.1
        funext j; by_cases hji : j = i₀
        · subst hji; rw [h1, h2]
        · have := congrFun heq j; simpa [fMap, hji] using this
      have hsub : T.image fMap ⊆ Finset.univ.filter (fun σ => Target σ ∧ Compat σ w) := by
        intro σ hσ; rcases Finset.mem_image.mp hσ with ⟨ρ, hρ, rfl⟩
        obtain ⟨hS, hlit, hcomp⟩ := (Finset.mem_filter.mp hρ).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, fMap, b0]
        exact hmap ρ i₀ hS hlit hcomp rfl
      rw [hWE_eq, ← Finset.sum_image (f := fun σ => restrWeight p σ / ((2 : ℝ) ^ (aliveCount σ))) hinjOn,
        ← Finset.sum_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun σ _ _ =>
        div_nonneg (restrWeight_nonneg (le_of_lt hp0) (le_of_lt hp1) σ) (by positivity))
    · have h0 : WE u v = 0 := by
        apply Finset.sum_eq_zero; intro ρ _
        have hnot : ¬(S1 ρ ∧ ∃ i : Fin n, v = flipBit u i ∧ IsLit ρ i (u i) ∧
            Compat (Function.update ρ i (some (u i))) u) := by
          rintro ⟨_, i, rfl, _, _⟩; exact hH ⟨i, rfl⟩
        simp only [hnot, ↓reduceIte]
      rw [h0]
      exact Finset.sum_nonneg (fun σ _ => by
        split_ifs <;> [exact div_nonneg (restrWeight_nonneg (le_of_lt hp0) (le_of_lt hp1) σ) (by positivity); rfl])
  have hboundA : ∀ u v, WE u v ≤ WA u := fun u v =>
    hbound_side u v false Aset u (fun ρ i₀ hS hlit hcomp _ =>
      ⟨⟨hΔ ρ i₀ (u i₀) hS.1 (hlit_none hlit), hlit_true hlit⟩, hcomp⟩)
  have hboundB : ∀ u v, WE u v ≤ WB v := fun u v =>
    hbound_side u v true Bset v (fun ρ i₀ hS hlit hcomp hv => by
      subst hv
      refine ⟨⟨hΔ ρ i₀ (!u i₀) hS.1 (hlit_none hlit), hlit_false hlit⟩, ?_⟩
      intro j c hj; by_cases hji : j = i₀
      · subst hji; simp only [Function.update_self, Option.some.injEq, ↓reduceIte] at hj; simp [hj]
      · simp only [Function.update_of_ne hji] at hj
        rw [flipBit_of_ne u hji]
        exact hcomp j c (by rw [Function.update_of_ne hji]; exact hj))
  have hk := weighted_khrapchenko_dmFormula φ WA WB WE hWA_nn hWB_nn hWE_nn hsupp hboundA hboundB
  -- Compute exact sums `∑ WA = filterWeight p Aset`, `∑ WB = filterWeight p Bset`, and `∑ WE`.
  have hsum_side : ∀ (S : Restriction n → Prop) [DecidablePred S],
      (∑ u : Fin n → Bool, ∑ σ : Restriction n,
        if S σ ∧ Compat σ u then restrWeight p σ / ((2 : ℝ) ^ (aliveCount σ)) else 0) =
      filterWeight p S := by
    intro S _; unfold filterWeight; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro σ _
    by_cases hS : S σ
    · simp only [hS, true_and, ↓reduceIte]
      rw [← Finset.sum_filter, Finset.sum_const, card_compat σ, nsmul_eq_mul]
      have hpow : (2 : ℝ) ^ (aliveCount σ) ≠ 0 := by positivity
      push_cast; field_simp [hpow]
    · simp [hS]
  have hsumA : (∑ u : Fin n → Bool, WA u) = filterWeight p Aset := hsum_side Aset
  have hsumB : (∑ v : Fin n → Bool, WB v) = filterWeight p Bset := hsum_side Bset
  have hsumE : (∑ u : Fin n → Bool, ∑ v : Fin n → Bool, WE u v) =
      ((1 - p) / (2 * p)) * filterWeight p S1 := by
    dsimp only [WE, filterWeight]; rw [Finset.mul_sum]
    trans (∑ ρ : Restriction n, ∑ u : Fin n → Bool, ∑ v : Fin n → Bool,
      if S1 ρ ∧ ∃ i : Fin n, v = flipBit u i ∧ IsLit ρ i (u i) ∧
          Compat (Function.update ρ i (some (u i))) u
      then ((1 - p) / (2 * p)) * restrWeight p ρ / ((2 : ℝ) ^ (aliveCount ρ - 1)) else 0)
    · trans (∑ u : Fin n → Bool, ∑ ρ : Restriction n, ∑ v : Fin n → Bool,
        if S1 ρ ∧ ∃ i : Fin n, v = flipBit u i ∧ IsLit ρ i (u i) ∧
            Compat (Function.update ρ i (some (u i))) u
        then ((1 - p) / (2 * p)) * restrWeight p ρ / ((2 : ℝ) ^ (aliveCount ρ - 1)) else 0)
      · apply Finset.sum_congr rfl; intro u _; exact Finset.sum_comm
      · exact Finset.sum_comm
    · apply Finset.sum_congr rfl; intro ρ _
      by_cases hS : S1 ρ
      · simp only [hS, true_and, ↓reduceIte]
        obtain ⟨i₀, pos₀, hlit₀⟩ := (minLeafSize_eq_one_iff (restrictEval f ρ)).mp hS.2
        have hnone₀ := hlit_none hlit₀
        have hinner : ∀ u : Fin n → Bool,
            (∑ v : Fin n → Bool,
              if ∃ i : Fin n, v = flipBit u i ∧ IsLit ρ i (u i) ∧
                  Compat (Function.update ρ i (some (u i))) u
              then ((1 - p) / (2 * p)) * restrWeight p ρ / ((2 : ℝ) ^ (aliveCount ρ - 1)) else 0) =
            (if Compat (Function.update ρ i₀ (some pos₀)) u
             then ((1 - p) / (2 * p)) * restrWeight p ρ / ((2 : ℝ) ^ (aliveCount ρ - 1)) else 0) := by
          intro u; by_cases hc : Compat (Function.update ρ i₀ (some pos₀)) u
          · have hui₀ : u i₀ = pos₀ := hc i₀ pos₀ (Function.update_self i₀ (some pos₀) ρ)
            simp only [hc, ↓reduceIte]; rw [Finset.sum_eq_single (flipBit u i₀)]
            · have hex : ∃ i, flipBit u i₀ = flipBit u i ∧ IsLit ρ i (u i) ∧
                  Compat (Function.update ρ i (some (u i))) u := ⟨i₀, rfl, hui₀ ▸ hlit₀, hui₀ ▸ hc⟩
              simp only [hex, ↓reduceIte]
            · intro v _ hne
              have hnot : ¬∃ i, v = flipBit u i ∧ IsLit ρ i (u i) ∧
                  Compat (Function.update ρ i (some (u i))) u := by
                rintro ⟨i, rfl, hli, _⟩; obtain ⟨rfl, _⟩ := hlit_unique hlit₀ hli; exact hne rfl
              simp only [hnot, ↓reduceIte]
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp only [hc, ↓reduceIte]; apply Finset.sum_eq_zero; intro v _
            have hnot : ¬∃ i, v = flipBit u i ∧ IsLit ρ i (u i) ∧
                Compat (Function.update ρ i (some (u i))) u := by
              rintro ⟨i, rfl, hli, hcu⟩; obtain ⟨rfl, hpos⟩ := hlit_unique hlit₀ hli; exact hc (hpos ▸ hcu)
            simp only [hnot, ↓reduceIte]
        simp_rw [hinner]
        rw [← Finset.sum_filter, Finset.sum_const, card_compat, halive_upd ρ i₀ pos₀ hnone₀, nsmul_eq_mul]
        have hpow : (2 : ℝ) ^ (aliveCount ρ - 1) ≠ 0 := by positivity
        push_cast; field_simp [hpow]
      · simp [hS]
  rw [hsumA, hsumB, hsumE, hsz] at hk
  have hAB_le : filterWeight p Aset + filterWeight p Bset ≤ filterWeight p Δ := by
    dsimp only [filterWeight]; rw [← Finset.sum_add_distrib]; apply Finset.sum_le_sum; intro ρ _
    by_cases hΔρ : Δ ρ
    · simp only [hΔρ, ↓reduceIte]
      by_cases hA : Aset ρ
      · have hnotB : ¬Bset ρ := fun hB => by
          have := (hA.2 (fun _ => false)).symm.trans (hB.2 (fun _ => false)); cases this
        simp [hA, hnotB]
      · by_cases hB : Bset ρ <;> simp [hA, hB, restrWeight_nonneg (le_of_lt hp0) (le_of_lt hp1) ρ]
    · have hnotA : ¬Aset ρ := fun h => hΔρ h.1; have hnotB : ¬Bset ρ := fun h => hΔρ h.1
      simp [hΔρ, hnotA, hnotB]
  have hAB_prod : filterWeight p Aset * filterWeight p Bset ≤ (filterWeight p Δ) ^ 2 / 4 := by
    nlinarith [sq_nonneg (filterWeight p Aset - filterWeight p Bset),
      filterWeight_nonneg (le_of_lt hp0) (le_of_lt hp1) Aset,
      filterWeight_nonneg (le_of_lt hp0) (le_of_lt hp1) Bset]
  have hsq_bound : (((1 - p) / (2 * p)) * filterWeight p S1) ^ 2 ≤
      (Real.sqrt (minLeafSize f : ℝ) * filterWeight p Δ / 2) ^ 2 := by
    have hL_nn : (0 : ℝ) ≤ (minLeafSize f : ℝ) := Nat.cast_nonneg _
    have hrhs_eq : (minLeafSize f : ℝ) * ((filterWeight p Δ) ^ 2 / 4) =
        (Real.sqrt (minLeafSize f : ℝ) * filterWeight p Δ / 2) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt hL_nn]; ring
    nlinarith
  have hlhs_nn : 0 ≤ ((1 - p) / (2 * p)) * filterWeight p S1 :=
    mul_nonneg (div_nonneg (by linarith) (by positivity)) (filterWeight_nonneg (le_of_lt hp0) (le_of_lt hp1) S1)
  have hrhs_nn : 0 ≤ Real.sqrt (minLeafSize f : ℝ) * filterWeight p Δ / 2 :=
    div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (le_of_lt hpos)) (by norm_num)
  have hlin : ((1 - p) / (2 * p)) * filterWeight p S1 ≤
      Real.sqrt (minLeafSize f : ℝ) * filterWeight p Δ / 2 := by nlinarith
  unfold filterProb
  change filterWeight p S1 / filterWeight p Δ ≤ (p / (1 - p)) * Real.sqrt (minLeafSize f : ℝ)
  rw [div_le_iff₀ hpos]
  have h1mp_pos : 0 < 1 - p := by linarith
  have hmul := mul_le_mul_of_nonneg_left hlin (show 0 ≤ 2 * p / (1 - p) by positivity)
  have hcancel : (2 * p / (1 - p)) * (((1 - p) / (2 * p)) * filterWeight p S1) = filterWeight p S1 := by
    field_simp [ne_of_gt hp0, ne_of_gt h1mp_pos]
  have hcancel2 : (2 * p / (1 - p)) * (Real.sqrt (minLeafSize f : ℝ) * filterWeight p Δ / 2) =
      (p / (1 - p)) * Real.sqrt (minLeafSize f : ℝ) * filterWeight p Δ := by
    field_simp [ne_of_gt h1mp_pos]
  linarith

/-! ## Section 3: One-Hole Contexts `Context1`, Unified `HoleForm`, and `L_1hole*` Classification -/

/-- A De Morgan formula with exactly one positive hole `□`. -/
inductive Context1 (n : Nat) : Type where
  | hole : Context1 n
  | andL (c : Context1 n) (r : DMFormula n) : Context1 n
  | andR (l : DMFormula n) (c : Context1 n) : Context1 n
  | orL (c : Context1 n) (r : DMFormula n) : Context1 n
  | orR (l : DMFormula n) (c : Context1 n) : Context1 n
  deriving DecidableEq, Repr

/-- Plug a 0-hole De Morgan formula `ψ` into a 1-hole context `C`. -/
def Context1.plug {n : Nat} : Context1 n → DMFormula n → DMFormula n
  | .hole, ψ => ψ
  | .andL c r, ψ => .and (c.plug ψ) r
  | .andR l c, ψ => .and l (c.plug ψ)
  | .orL c r, ψ => .or (c.plug ψ) r
  | .orR l c, ψ => .or l (c.plug ψ)

/-- Compose two 1-hole contexts: `(C₁.comp C₂)[ψ] = C₁[C₂[ψ]]`. -/
def Context1.comp {n : Nat} : Context1 n → Context1 n → Context1 n
  | .hole, c₂ => c₂
  | .andL c r, c₂ => .andL (c.comp c₂) r
  | .andR l c, c₂ => .andR l (c.comp c₂)
  | .orL c r, c₂ => .orL (c.comp c₂) r
  | .orR l c, c₂ => .orR l (c.comp c₂)

/-- Number of variable literal leaves in `C` (excluding the hole `□`). -/
def Context1.leafSize {n : Nat} : Context1 n → Nat
  | .hole => 0
  | .andL c r => c.leafSize + r.leafSize
  | .andR l c => l.leafSize + c.leafSize
  | .orL c r => c.leafSize + r.leafSize
  | .orR l c => l.leafSize + c.leafSize

/-- Evaluate a 1-hole context on assignment `x : Fin n → Bool` and hole bit `z : Bool`. -/
def Context1.eval {n : Nat} : Context1 n → (Fin n → Bool) → Bool → Bool
  | .hole, _, z => z
  | .andL c r, x, z => c.eval x z && r.eval x
  | .andR l c, x, z => l.eval x && c.eval x z
  | .orL c r, x, z => c.eval x z || r.eval x
  | .orR l c, x, z => l.eval x || c.eval x z

/-- Plugging `ψ` adds leaf sizes additively. -/
@[simp] theorem Context1.leafSize_plug {n : Nat} (C : Context1 n) (ψ : DMFormula n) :
    (C.plug ψ).leafSize = C.leafSize + ψ.leafSize := by
  induction C with
  | hole => simp [plug, leafSize]
  | andL _ _ ih => simp [plug, leafSize, DMFormula.leafSize, ih]; omega
  | andR _ _ ih => simp [plug, leafSize, DMFormula.leafSize, ih]; omega
  | orL _ _ ih => simp [plug, leafSize, DMFormula.leafSize, ih]; omega
  | orR _ _ ih => simp [plug, leafSize, DMFormula.leafSize, ih]; omega

/-- Composing two contexts adds leaf sizes additively. -/
@[simp] theorem Context1.leafSize_comp {n : Nat} (C₁ C₂ : Context1 n) :
    (C₁.comp C₂).leafSize = C₁.leafSize + C₂.leafSize := by
  induction C₁ with
  | hole => simp [comp, leafSize]
  | andL _ _ ih => simp [comp, leafSize, ih]; omega
  | andR _ _ ih => simp [comp, leafSize, ih]; omega
  | orL _ _ ih => simp [comp, leafSize, ih]; omega
  | orR _ _ ih => simp [comp, leafSize, ih]; omega

/-- Associativity of `comp` and `plug`. -/
@[simp] theorem Context1.plug_comp {n : Nat} (C₁ C₂ : Context1 n) (ψ : DMFormula n) :
    (C₁.comp C₂).plug ψ = C₁.plug (C₂.plug ψ) := by
  induction C₁ with
  | hole => rfl
  | andL _ _ ih => simp [comp, plug, ih]
  | andR _ _ ih => simp [comp, plug, ih]
  | orL _ _ ih => simp [comp, plug, ih]
  | orR _ _ ih => simp [comp, plug, ih]

/-- Evaluating `C.plug ψ` equals evaluating `C` at `ψ.eval x`. -/
@[simp] theorem Context1.eval_plug {n : Nat} (C : Context1 n) (ψ : DMFormula n)
    (x : Fin n → Bool) :
    (C.plug ψ).eval x = C.eval x (ψ.eval x) := by
  induction C with
  | hole => rfl
  | andL c r ih => simp [plug, eval, DMFormula.eval, ih]
  | andR l c ih => simp [plug, eval, DMFormula.eval, ih]
  | orL c r ih => simp [plug, eval, DMFormula.eval, ih]
  | orR l c ih => simp [plug, eval, DMFormula.eval, ih]

/-- Evaluating `C₁.comp C₂` composes `eval`. -/
@[simp] theorem Context1.eval_comp {n : Nat} (C₁ C₂ : Context1 n) (x : Fin n → Bool) (z : Bool) :
    (C₁.comp C₂).eval x z = C₁.eval x (C₂.eval x z) := by
  induction C₁ with
  | hole => rfl
  | andL c r ih => simp [comp, eval, ih]
  | andR l c ih => simp [comp, eval, ih]
  | orL c r ih => simp [comp, eval, ih]
  | orR l c ih => simp [comp, eval, ih]

/-- Every 1-hole De Morgan context is monotone in the hole bit `z`. -/
theorem Context1.eval_mono_z {n : Nat} (C : Context1 n) (x : Fin n → Bool) :
    C.eval x false = true → C.eval x true = true := by
  induction C with
  | hole => intro h; cases h
  | andL c r ih =>
      simp only [eval, Bool.and_eq_true]
      exact fun ⟨h1, h2⟩ => ⟨ih h1, h2⟩
  | andR l c ih =>
      simp only [eval, Bool.and_eq_true]
      exact fun ⟨h1, h2⟩ => ⟨h1, ih h2⟩
  | orL c r ih =>
      simp only [eval, Bool.or_eq_true]
      exact fun h => h.elim (fun h1 => Or.inl (ih h1)) Or.inr
  | orR l c ih =>
      simp only [eval, Bool.or_eq_true]
      exact fun h => h.elim Or.inl (fun h2 => Or.inr (ih h2))

/-- Affine-monotone expansion: `C[ψ] ≡ C[0] ∨ (C[1] ∧ ψ)`. -/
theorem Context1.eval_plug_eq_or_and {n : Nat} (C : Context1 n) (ψ : DMFormula n)
    (x : Fin n → Bool) :
    (C.plug ψ).eval x =
      ((C.plug (.const false)).eval x || ((C.plug (.const true)).eval x && ψ.eval x)) := by
  simp only [eval_plug, DMFormula.eval]
  cases ψ.eval x
  · simp
  · cases h0 : C.eval x false
    · simp
    · simp [C.eval_mono_z x h0]

/-- Consequence for `minLeafSize`: plugging `ψ` into `C` satisfies
`L*(C[ψ]|_ρ) ≤ L*(C[0]|_ρ) + L*(C[1]|_ρ) + L*(ψ|_ρ)`. -/
theorem minLeafSize_context1_plug_le {n : Nat} (C : Context1 n) (ψ : DMFormula n)
    (ρ : Restriction n) :
    minLeafSize (restrictEval (C.plug ψ).eval ρ) ≤
      minLeafSize (restrictEval (C.plug (.const false)).eval ρ) +
      minLeafSize (restrictEval (C.plug (.const true)).eval ρ) +
      minLeafSize (restrictEval ψ.eval ρ) := by
  have heq : ∀ x, restrictEval (C.plug ψ).eval ρ x =
      (restrictEval (C.plug (.const false)).eval ρ x ||
        (restrictEval (C.plug (.const true)).eval ρ x && restrictEval ψ.eval ρ x)) :=
    fun x => C.eval_plug_eq_or_and ψ (fillRestr ρ x)
  rw [minLeafSize_congr heq]
  have h1 := minLeafSize_or_le (restrictEval (C.plug (.const false)).eval ρ)
    (fun x => restrictEval (C.plug (.const true)).eval ρ x && restrictEval ψ.eval ρ x)
  have h2 := minLeafSize_and_le (restrictEval (C.plug (.const true)).eval ρ)
    (restrictEval ψ.eval ρ)
  omega

/-- Unified type of De Morgan formulas with **at most one** positive hole `□`:
`.inl φ` is a 0-hole formula, `.inr C` is a 1-hole context. -/
inductive HoleForm (n : Nat) : Type where
  | inl (φ : DMFormula n) : HoleForm n
  | inr (C : Context1 n) : HoleForm n
  deriving DecidableEq, Repr

/-- Evaluate a `HoleForm` on `(x, z)`. -/
def HoleForm.eval {n : Nat} : HoleForm n → (Fin n → Bool) → Bool → Bool
  | .inl φ, x, _ => φ.eval x
  | .inr C, x, z => C.eval x z

/-- Leaf size of a `HoleForm` (counting only variable literal leaves). -/
def HoleForm.leafSize {n : Nat} : HoleForm n → Nat
  | .inl φ => φ.leafSize
  | .inr C => C.leafSize

/-- Plug `false` into the hole (if any) to get a 0-hole `DMFormula n` of the same leaf size. -/
def HoleForm.eval0 {n : Nat} : HoleForm n → DMFormula n
  | .inl φ => φ
  | .inr C => C.plug (.const false)

/-- Plug `true` into the hole (if any) to get a 0-hole `DMFormula n` of the same leaf size. -/
def HoleForm.eval1 {n : Nat} : HoleForm n → DMFormula n
  | .inl φ => φ
  | .inr C => C.plug (.const true)

/-- `eval0` has the same leaf size as `h`. -/
@[simp] theorem HoleForm.leafSize_eval0 {n : Nat} (h : HoleForm n) :
    h.eval0.leafSize = h.leafSize := by
  cases h <;> simp [eval0, leafSize, DMFormula.leafSize]

/-- `eval1` has the same leaf size as `h`. -/
@[simp] theorem HoleForm.leafSize_eval1 {n : Nat} (h : HoleForm n) :
    h.eval1.leafSize = h.leafSize := by
  cases h <;> simp [eval1, leafSize, DMFormula.leafSize]

/-- `eval0` evaluates `h` at `z = false`. -/
@[simp] theorem HoleForm.eval_eval0 {n : Nat} (h : HoleForm n) (x : Fin n → Bool) :
    h.eval0.eval x = h.eval x false := by
  cases h <;> simp [eval0, eval, DMFormula.eval]

/-- `eval1` evaluates `h` at `z = true`. -/
@[simp] theorem HoleForm.eval_eval1 {n : Nat} (h : HoleForm n) (x : Fin n → Bool) :
    h.eval1.eval x = h.eval x true := by
  cases h <;> simp [eval1, eval, DMFormula.eval]

/-- Monotonicity of a `HoleForm` function in the hole bit `z`. -/
def IsMonoZ {n : Nat} (g : (Fin n → Bool) → Bool → Bool) : Prop :=
  ∀ x : Fin n → Bool, g x false = true → g x true = true

instance {n : Nat} (g : (Fin n → Bool) → Bool → Bool) : Decidable (IsMonoZ g) := by
  unfold IsMonoZ; infer_instance

/-- Every `HoleForm` evaluates to a `z`-monotone function. -/
theorem HoleForm.isMonoZ {n : Nat} (h : HoleForm n) : IsMonoZ h.eval := by
  cases h with
  | inl φ => intro x hx; exact hx
  | inr C => exact C.eval_mono_z

/-- Restriction of a `HoleForm` function `g : (Fin n → Bool) → Bool → Bool` by `ρ`. -/
def restrictHole {n : Nat} (g : (Fin n → Bool) → Bool → Bool) (ρ : Restriction n) :
    (Fin n → Bool) → Bool → Bool :=
  fun x z => g (fillRestr ρ x) z

/-- `restrictHole` preserves `IsMonoZ`. -/
theorem isMonoZ_restrictHole {n : Nat} {g : (Fin n → Bool) → Bool → Bool} (hg : IsMonoZ g)
    (ρ : Restriction n) : IsMonoZ (restrictHole g ρ) :=
  fun x hx => hg (fillRestr ρ x) hx

/-- Every `z`-monotone function `g : (Fin n → Bool) → Bool → Bool` is computable by some
`HoleForm n`. -/
theorem exists_holeForm_eval {n : Nat} {g : (Fin n → Bool) → Bool → Bool} (hg : IsMonoZ g) :
    ∃ h : HoleForm n, ∀ x z, h.eval x z = g x z := by
  obtain ⟨φ₀, hφ₀⟩ := exists_dmFormula_eval (fun x => g x false)
  obtain ⟨φ₁, hφ₁⟩ := exists_dmFormula_eval (fun x => g x true)
  refine ⟨.inr (.orR φ₀ (.andR φ₁ .hole)), fun x z => ?_⟩
  simp only [HoleForm.eval, Context1.eval, hφ₀, hφ₁]
  cases z
  · simp
  · cases h0 : g x false
    · simp
    · simp [hg x h0]

/-- Semantic minimal `HoleForm` leaf size `L_1hole*(g)` of any `z`-monotone function
`g : (Fin n → Bool) → Bool → Bool` (returns `0` on non-monotone inputs by convention). -/
noncomputable def minHoleLeafSize {n : Nat} (g : (Fin n → Bool) → Bool → Bool) : Nat :=
  if hg : IsMonoZ g then
    @Nat.find (fun s => ∃ h : HoleForm n, (∀ x z, h.eval x z = g x z) ∧ h.leafSize ≤ s)
      (Classical.decPred _)
      (let ⟨h, hh⟩ := exists_holeForm_eval hg; ⟨h.leafSize, h, hh, Nat.le_refl _⟩)
  else 0

/-- Every `HoleForm` computing `g` has leaf size at least `minHoleLeafSize g`. -/
theorem minHoleLeafSize_le {n : Nat} {g : (Fin n → Bool) → Bool → Bool} {h : HoleForm n}
    (heval : ∀ x z, h.eval x z = g x z) : minHoleLeafSize g ≤ h.leafSize := by
  have hg : IsMonoZ g := fun x hx => by
    rw [← heval x true]; exact h.isMonoZ x (by rwa [heval])
  simp only [minHoleLeafSize, hg, ↓reduceDIte]
  exact @Nat.find_min' (fun s => ∃ h' : HoleForm n, (∀ x z, h'.eval x z = g x z) ∧ h'.leafSize ≤ s)
    (Classical.decPred _) _ _ ⟨h, heval, Nat.le_refl _⟩

/-- Every `z`-monotone function `g` is realized by a `HoleForm` of leaf size `minHoleLeafSize g`. -/
theorem exists_minimal_holeForm {n : Nat} {g : (Fin n → Bool) → Bool → Bool} (hg : IsMonoZ g) :
    ∃ h : HoleForm n, (∀ x z, h.eval x z = g x z) ∧ h.leafSize = minHoleLeafSize g := by
  have hspec := @Nat.find_spec
    (fun s => ∃ h : HoleForm n, (∀ x z, h.eval x z = g x z) ∧ h.leafSize ≤ s)
    (Classical.decPred _)
    (let ⟨h, hh⟩ := exists_holeForm_eval hg; ⟨h.leafSize, h, hh, Nat.le_refl _⟩)
  obtain ⟨h, hh, hle⟩ := hspec
  refine ⟨h, hh, Nat.le_antisymm ?_ (minHoleLeafSize_le hh)⟩
  simpa [minHoleLeafSize, hg] using hle

/-- Extensionality of `minHoleLeafSize`. -/
theorem minHoleLeafSize_congr {n : Nat} {g₁ g₂ : (Fin n → Bool) → Bool → Bool}
    (h : ∀ x z, g₁ x z = g₂ x z) : minHoleLeafSize g₁ = minHoleLeafSize g₂ := by
  have heq : g₁ = g₂ := funext (fun x => funext (h x))
  subst heq; rfl

/-- On `z`-independent functions `fun x _ => f x`, `minHoleLeafSize` equals `minLeafSize f`. -/
theorem minHoleLeafSize_constZ {n : Nat} (f : (Fin n → Bool) → Bool) :
    minHoleLeafSize (fun x _ => f x) = minLeafSize f := by
  apply Nat.le_antisymm
  · obtain ⟨φ, hφ, hsz, _⟩ := exists_minimal_dmFormula f
    calc minHoleLeafSize (fun x _ => f x)
        ≤ (HoleForm.inl φ).leafSize := minHoleLeafSize_le (fun x _ => hφ x)
      _ = minLeafSize f := hsz
  · have hg : IsMonoZ (fun x _ => f x) := fun _ hx => hx
    obtain ⟨h, hh, hsz⟩ := exists_minimal_holeForm hg
    calc minLeafSize f
        ≤ h.eval0.leafSize := minLeafSize_le_leafSize (fun x => by rw [HoleForm.eval_eval0, hh])
      _ = h.leafSize := HoleForm.leafSize_eval0 h
      _ = minHoleLeafSize (fun x _ => f x) := hsz

/-- For any `z`-monotone `g`, both `g · false` and `g · true` have `minLeafSize ≤ minHoleLeafSize g`. -/
theorem minLeafSize_eval0_le_minHoleLeafSize {n : Nat} {g : (Fin n → Bool) → Bool → Bool}
    (hg : IsMonoZ g) : minLeafSize (fun x => g x false) ≤ minHoleLeafSize g := by
  obtain ⟨h, hh, hsz⟩ := exists_minimal_holeForm hg
  calc minLeafSize (fun x => g x false)
      ≤ h.eval0.leafSize := minLeafSize_le_leafSize (fun x => by rw [HoleForm.eval_eval0, hh])
    _ = minHoleLeafSize g := by rw [HoleForm.leafSize_eval0, hsz]

/-- For any `z`-monotone `g`, `minLeafSize (fun x => g x true) ≤ minHoleLeafSize g`. -/
theorem minLeafSize_eval1_le_minHoleLeafSize {n : Nat} {g : (Fin n → Bool) → Bool → Bool}
    (hg : IsMonoZ g) : minLeafSize (fun x => g x true) ≤ minHoleLeafSize g := by
  obtain ⟨h, hh, hsz⟩ := exists_minimal_holeForm hg
  calc minLeafSize (fun x => g x true)
      ≤ h.eval1.leafSize := minLeafSize_le_leafSize (fun x => by rw [HoleForm.eval_eval1, hh])
    _ = minHoleLeafSize g := by rw [HoleForm.leafSize_eval1, hsz]

/-- Every `DMFormula` of leaf size `0` is semantically constant. -/
theorem dmFormula_eval_const_of_leafSize_zero {n : Nat} (φ : DMFormula n) (h0 : φ.leafSize = 0) :
    ∃ b : Bool, ∀ x, φ.eval x = b := by
  induction φ with
  | const b => exact ⟨b, fun _ => rfl⟩
  | lit _ _ => simp [DMFormula.leafSize] at h0
  | and a b iha ihb =>
      simp only [DMFormula.leafSize] at h0
      obtain ⟨ba, ha⟩ := iha (by omega)
      obtain ⟨bb, hb⟩ := ihb (by omega)
      exact ⟨ba && bb, fun x => by simp [DMFormula.eval, ha, hb]⟩
  | or a b iha ihb =>
      simp only [DMFormula.leafSize] at h0
      obtain ⟨ba, ha⟩ := iha (by omega)
      obtain ⟨bb, hb⟩ := ihb (by omega)
      exact ⟨ba || bb, fun x => by simp [DMFormula.eval, ha, hb]⟩

/-- Every `Context1` of leaf size `0` computes `false`, `true`, or `z`. -/
theorem context1_eval_of_leafSize_zero {n : Nat} (C : Context1 n) (h0 : C.leafSize = 0) :
    (∀ x z, C.eval x z = false) ∨ (∀ x z, C.eval x z = true) ∨ (∀ x z, C.eval x z = z) := by
  have hAnd : ∀ {f : (Fin n → Bool) → Bool → Bool} {b : Bool},
      ((∀ x z, f x z = false) ∨ (∀ x z, f x z = true) ∨ (∀ x z, f x z = z)) →
      (∀ x z, (f x z && b) = false) ∨ (∀ x z, (f x z && b) = true) ∨ (∀ x z, (f x z && b) = z) := by
    rintro f b (hf | hf | hf) <;> cases b <;> simp [hf]
  have hOr : ∀ {f : (Fin n → Bool) → Bool → Bool} {b : Bool},
      ((∀ x z, f x z = false) ∨ (∀ x z, f x z = true) ∨ (∀ x z, f x z = z)) →
      (∀ x z, (f x z || b) = false) ∨ (∀ x z, (f x z || b) = true) ∨ (∀ x z, (f x z || b) = z) := by
    rintro f b (hf | hf | hf) <;> cases b <;> simp [hf]
  induction C with
  | hole => exact Or.inr (Or.inr fun _ _ => rfl)
  | andL c r ih =>
      simp only [Context1.leafSize] at h0
      obtain ⟨br, hr⟩ := dmFormula_eval_const_of_leafSize_zero r (by omega)
      simpa [Context1.eval, hr] using hAnd (b := br) (ih (by omega))
  | andR l c ih =>
      simp only [Context1.leafSize] at h0
      obtain ⟨bl, hl⟩ := dmFormula_eval_const_of_leafSize_zero l (by omega)
      simpa [Context1.eval, hl, Bool.and_comm] using hAnd (b := bl) (ih (by omega))
  | orL c r ih =>
      simp only [Context1.leafSize] at h0
      obtain ⟨br, hr⟩ := dmFormula_eval_const_of_leafSize_zero r (by omega)
      simpa [Context1.eval, hr] using hOr (b := br) (ih (by omega))
  | orR l c ih =>
      simp only [Context1.leafSize] at h0
      obtain ⟨bl, hl⟩ := dmFormula_eval_const_of_leafSize_zero l (by omega)
      simpa [Context1.eval, hl, Bool.or_comm] using hOr (b := bl) (ih (by omega))

/-- Exact characterization of `minHoleLeafSize g = 0`: `g` is `false`, `true`, or `z`. -/
theorem minHoleLeafSize_eq_zero_iff {n : Nat} {g : (Fin n → Bool) → Bool → Bool} (hg : IsMonoZ g) :
    minHoleLeafSize g = 0 ↔
      (∀ x z, g x z = false) ∨ (∀ x z, g x z = true) ∨ (∀ x z, g x z = z) := by
  constructor
  · intro h0
    obtain ⟨h, hh, hsz⟩ := exists_minimal_holeForm hg
    rw [h0] at hsz
    cases h with
    | inl φ =>
        obtain ⟨b, hb⟩ := dmFormula_eval_const_of_leafSize_zero φ hsz
        cases b
        · exact Or.inl (fun x z => by rw [← hh x z]; exact hb x)
        · exact Or.inr (Or.inl (fun x z => by rw [← hh x z]; exact hb x))
    | inr C =>
        rcases context1_eval_of_leafSize_zero C hsz with hc | hc | hc
        · exact Or.inl (fun x z => by rw [← hh x z]; exact hc x z)
        · exact Or.inr (Or.inl (fun x z => by rw [← hh x z]; exact hc x z))
        · exact Or.inr (Or.inr (fun x z => by rw [← hh x z]; exact hc x z))
  · rintro (h | h | h)
    · exact Nat.eq_zero_of_le_zero (minHoleLeafSize_le (h := .inl (.const false)) (fun x z => (h x z).symm))
    · exact Nat.eq_zero_of_le_zero (minHoleLeafSize_le (h := .inl (.const true)) (fun x z => (h x z).symm))
    · exact Nat.eq_zero_of_le_zero (minHoleLeafSize_le (h := .inr .hole) (fun x z => (h x z).symm))

/-- A `DMFormula` of leaf size `1` depends only on a single variable `i`. -/
theorem dmFormula_depends_one_of_leafSize_one {n : Nat} (φ : DMFormula n) (h1 : φ.leafSize = 1) :
    ∃ i : Fin n, ∀ x y : Fin n → Bool, x i = y i → φ.eval x = φ.eval y := by
  induction φ with
  | const _ => simp [DMFormula.leafSize] at h1
  | lit i pos => exact ⟨i, fun x y hxy => by simp [DMFormula.eval, hxy]⟩
  | and a b iha ihb =>
      simp only [DMFormula.leafSize] at h1
      by_cases ha : a.leafSize = 0
      · obtain ⟨ba, hba⟩ := dmFormula_eval_const_of_leafSize_zero a ha
        obtain ⟨i, hi⟩ := ihb (by omega)
        exact ⟨i, fun x y hxy => by simp [DMFormula.eval, hba, hi x y hxy]⟩
      · obtain ⟨bb, hbb⟩ := dmFormula_eval_const_of_leafSize_zero b (by omega)
        obtain ⟨i, hi⟩ := iha (by omega)
        exact ⟨i, fun x y hxy => by simp [DMFormula.eval, hbb, hi x y hxy]⟩
  | or a b iha ihb =>
      simp only [DMFormula.leafSize] at h1
      by_cases ha : a.leafSize = 0
      · obtain ⟨ba, hba⟩ := dmFormula_eval_const_of_leafSize_zero a ha
        obtain ⟨i, hi⟩ := ihb (by omega)
        exact ⟨i, fun x y hxy => by simp [DMFormula.eval, hba, hi x y hxy]⟩
      · obtain ⟨bb, hbb⟩ := dmFormula_eval_const_of_leafSize_zero b (by omega)
        obtain ⟨i, hi⟩ := iha (by omega)
        exact ⟨i, fun x y hxy => by simp [DMFormula.eval, hbb, hi x y hxy]⟩

/-- A `Context1` of leaf size `1` depends only on a single variable `i` (plus `z`). -/
theorem context1_depends_one_of_leafSize_one {n : Nat} (C : Context1 n) (h1 : C.leafSize = 1) :
    ∃ i : Fin n, ∀ x y : Fin n → Bool, x i = y i → ∀ z, C.eval x z = C.eval y z := by
  have hstep : ∀ (op : Bool → Bool → Bool) (c : Context1 n) (r : DMFormula n),
      c.leafSize + r.leafSize = 1 →
      (c.leafSize = 1 → ∃ i, ∀ x y, x i = y i → ∀ z, c.eval x z = c.eval y z) →
      ∃ i, ∀ x y, x i = y i → ∀ z, op (c.eval x z) (r.eval x) = op (c.eval y z) (r.eval y) := by
    intro op c r hsum ihc
    by_cases hc : c.leafSize = 0
    · obtain ⟨i, hi⟩ := dmFormula_depends_one_of_leafSize_one r (by omega)
      rcases context1_eval_of_leafSize_zero c hc with h0 | h0 | h0 <;>
        exact ⟨i, fun x y hxy z => by rw [h0 x z, h0 y z, hi x y hxy]⟩
    · obtain ⟨br, hbr⟩ := dmFormula_eval_const_of_leafSize_zero r (by omega)
      obtain ⟨i, hi⟩ := ihc (by omega)
      exact ⟨i, fun x y hxy z => by rw [hbr x, hbr y, hi x y hxy z]⟩
  induction C with
  | hole => simp [Context1.leafSize] at h1
  | andL c r ih => exact hstep (· && ·) c r h1 ih
  | andR l c ih => exact hstep (fun a b => b && a) c l (by simp [Context1.leafSize] at h1; omega) ih
  | orL c r ih => exact hstep (· || ·) c r h1 ih
  | orR l c ih => exact hstep (fun a b => b || a) c l (by simp [Context1.leafSize] at h1; omega) ih

/-- The 3 canonical shapes of a `z`-monotone function of `minHoleLeafSize = 1`. -/
inductive HoleLitShape : Type where
  | pureLit : HoleLitShape
  | andHole : HoleLitShape
  | orHole : HoleLitShape
  deriving DecidableEq, Repr

instance : Fintype HoleLitShape where
  elems := {.pureLit, .andHole, .orHole}
  complete := fun s => by cases s <;> decide

/-- Boolean evaluation of a 1-leaf shape `(s, i, pos)` on `(x, z)`. -/
def evalHoleLitShape {n : Nat} (s : HoleLitShape) (i : Fin n) (pos : Bool)
    (x : Fin n → Bool) (z : Bool) : Bool :=
  let u := if pos then x i else !x i
  match s with
  | .pureLit => u
  | .andHole => u && z
  | .orHole => u || z

/-- Every 1-leaf shape has `minHoleLeafSize ≤ 1`. -/
theorem minHoleLeafSize_evalHoleLitShape_le {n : Nat} (s : HoleLitShape) (i : Fin n) (pos : Bool) :
    minHoleLeafSize (evalHoleLitShape s i pos) ≤ 1 := by
  cases s with
  | pureLit =>
      exact minHoleLeafSize_le (h := .inl (.lit i pos)) (fun x z => rfl)
  | andHole =>
      exact minHoleLeafSize_le (h := .inr (.andR (.lit i pos) .hole)) (fun x z => rfl)
  | orHole =>
      exact minHoleLeafSize_le (h := .inr (.orR (.lit i pos) .hole)) (fun x z => rfl)

/-- **Exhaustive Classification of `minHoleLeafSize g = 1`:**
A `z`-monotone function `g` satisfies `minHoleLeafSize g = 1` iff there exist unique
`(s, i, pos)` such that `g = evalHoleLitShape s i pos`. -/
theorem minHoleLeafSize_eq_one_iff {n : Nat} {g : (Fin n → Bool) → Bool → Bool} (hg : IsMonoZ g) :
    minHoleLeafSize g = 1 ↔
      ∃ (s : HoleLitShape) (i : Fin n) (pos : Bool),
        ∀ x z, g x z = evalHoleLitShape s i pos x z := by
  constructor
  · intro h1
    obtain ⟨h, hh, hsz⟩ := exists_minimal_holeForm hg
    rw [h1] at hsz
    have hdep : ∃ i : Fin n, ∀ x y : Fin n → Bool, x i = y i → ∀ z, g x z = g y z := by
      cases h with
      | inl φ =>
          obtain ⟨i, hi⟩ := dmFormula_depends_one_of_leafSize_one φ hsz
          exact ⟨i, fun x y hxy z => by rw [← hh x z, ← hh y z]; exact hi x y hxy⟩
      | inr C =>
          obtain ⟨i, hi⟩ := context1_depends_one_of_leafSize_one C hsz
          exact ⟨i, fun x y hxy z => by rw [← hh x z, ← hh y z]; exact hi x y hxy z⟩
    obtain ⟨i, hi⟩ := hdep
    let x0 : Fin n → Bool := fun _ => false
    let x1 : Fin n → Bool := fun _ => true
    have hval : ∀ x z, g x z = if x i then g x1 z else g x0 z := by
      intro x z
      cases hxi : x i
      · simp [hi x x0 (by simp [x0, hxi]) z]
      · simp [hi x x1 (by simp [x1, hxi]) z]
    have hm0 := hg x0
    have hm1 := hg x1
    have hne0 : minHoleLeafSize g ≠ 0 := by omega
    cases ha : g x0 false <;> cases hb : g x0 true <;>
      cases hc : g x1 false <;> cases hd : g x1 true
    all_goals try (exfalso; rw [ha, hb] at hm0; exact Bool.noConfusion (hm0 rfl))
    all_goals try (exfalso; rw [hc, hd] at hm1; exact Bool.noConfusion (hm1 rfl))
    · -- (F,F) / (F,F): constant false
      exfalso; apply hne0; rw [minHoleLeafSize_eq_zero_iff hg]
      exact Or.inl (fun x z => by rw [hval x z]; cases x i <;> cases z <;> simp [ha, hb, hc, hd])
    · -- (F,F) / (F,T): x_i ∧ z
      exact ⟨.andHole, i, true, fun x z => by
        rw [hval x z]; cases hx : x i <;> cases z <;> simp [evalHoleLitShape, hx, ha, hb, hc, hd]⟩
    · -- (F,F) / (T,T): x_i
      exact ⟨.pureLit, i, true, fun x z => by
        rw [hval x z]; cases hx : x i <;> cases z <;> simp [evalHoleLitShape, hx, ha, hb, hc, hd]⟩
    · -- (F,T) / (F,F): ¬x_i ∧ z
      exact ⟨.andHole, i, false, fun x z => by
        rw [hval x z]; cases hx : x i <;> cases z <;> simp [evalHoleLitShape, hx, ha, hb, hc, hd]⟩
    · -- (F,T) / (F,T): z
      exfalso; apply hne0; rw [minHoleLeafSize_eq_zero_iff hg]
      exact Or.inr (Or.inr (fun x z => by rw [hval x z]; cases x i <;> cases z <;> simp [ha, hb, hc, hd]))
    · -- (F,T) / (T,T): x_i ∨ z
      exact ⟨.orHole, i, true, fun x z => by
        rw [hval x z]; cases hx : x i <;> cases z <;> simp [evalHoleLitShape, hx, ha, hb, hc, hd]⟩
    · -- (T,T) / (F,F): ¬x_i
      exact ⟨.pureLit, i, false, fun x z => by
        rw [hval x z]; cases hx : x i <;> cases z <;> simp [evalHoleLitShape, hx, ha, hb, hc, hd]⟩
    · -- (T,T) / (F,T): ¬x_i ∨ z
      exact ⟨.orHole, i, false, fun x z => by
        rw [hval x z]; cases hx : x i <;> cases z <;> simp [evalHoleLitShape, hx, ha, hb, hc, hd]⟩
    · -- (T,T) / (T,T): constant true
      exfalso; apply hne0; rw [minHoleLeafSize_eq_zero_iff hg]
      exact Or.inr (Or.inl (fun x z => by rw [hval x z]; cases x i <;> cases z <;> simp [ha, hb, hc, hd]))
  · rintro ⟨s, i, pos, h⟩
    have hle : minHoleLeafSize g ≤ 1 := by
      rw [minHoleLeafSize_congr h]; exact minHoleLeafSize_evalHoleLitShape_le s i pos
    have hne : minHoleLeafSize g ≠ 0 := by
      intro h0
      rcases (minHoleLeafSize_eq_zero_iff hg).mp h0 with hz | hz | hz
      · have h1 := (hz (fun _ => false) true).symm.trans (h (fun _ => false) true)
        have h2 := (hz (fun _ => true) true).symm.trans (h (fun _ => true) true)
        cases s <;> cases pos <;> simp [evalHoleLitShape] at h1 h2
      · have h1 := (hz (fun _ => false) false).symm.trans (h (fun _ => false) false)
        have h2 := (hz (fun _ => true) false).symm.trans (h (fun _ => true) false)
        cases s <;> cases pos <;> simp [evalHoleLitShape] at h1 h2
      · have h1 := (hz (fun _ => false) false).symm.trans (h (fun _ => false) false)
        have h2 := (hz (fun _ => true) false).symm.trans (h (fun _ => true) false)
        have h3 := (hz (fun _ => false) true).symm.trans (h (fun _ => false) true)
        have h4 := (hz (fun _ => true) true).symm.trans (h (fun _ => true) true)
        cases s <;> cases pos <;> simp [evalHoleLitShape] at h1 h2 h3 h4
    omega

/-- Uniqueness of the 1-leaf shape `(s, i, pos)`. -/
theorem evalHoleLitShape_unique {n : Nat} {s₁ s₂ : HoleLitShape} {i₁ i₂ : Fin n} {p₁ p₂ : Bool}
    (h : ∀ x z, evalHoleLitShape s₁ i₁ p₁ x z = evalHoleLitShape s₂ i₂ p₂ x z) :
    s₁ = s₂ ∧ i₁ = i₂ ∧ p₁ = p₂ := by
  have hi : i₁ = i₂ := by
    by_contra hne
    have h1 := h (fun _ => false) false
    have h2 := h (Function.update (fun _ => false) i₁ true) false
    have h3 := h (fun _ => false) true
    have h4 := h (Function.update (fun _ => false) i₁ true) true
    simp only [evalHoleLitShape, Function.update_self, Function.update_of_ne (Ne.symm hne)] at h1 h2 h3 h4
    cases s₁ <;> cases s₂ <;> cases p₁ <;> cases p₂ <;> simp at h1 h2 h3 h4
  subst hi
  have hf := h (fun _ => false) false
  have ht := h (fun _ => true) false
  have hf1 := h (fun _ => false) true
  have ht1 := h (fun _ => true) true
  cases s₁ <;> cases s₂ <;> cases p₁ <;> cases p₂ <;>
    simp [evalHoleLitShape] at hf ht hf1 ht1 <;> exact ⟨rfl, rfl, rfl⟩

/-- **Filter-Conditioned Single-Leaf Probability Bound for `HoleForm`:**
For every `h : HoleForm n`, `p ∈ (0, 1)`, and non-empty filter `Δ`,
`Pr_{ρ ~ R_p}[minHoleLeafSize (restrictHole h.eval ρ) = 1 | Δ] ≤ 2 · (p / (1 - p)) · √(h.leafSize)`. -/
theorem filterProb_minHoleLeafSize_eq_one_le {n : Nat} (h : HoleForm n)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {Δ : Restriction n → Prop} [DecidablePred Δ]
    (hΔ : IsFilter Δ) (hpos : 0 < filterWeight p Δ) :
    filterProb p Δ (fun ρ => minHoleLeafSize (restrictHole h.eval ρ) = 1) ≤
      2 * (p / (1 - p)) * Real.sqrt (h.leafSize : ℝ) := by
  classical
  -- If `minHoleLeafSize (restrictHole h.eval ρ) = 1`, then either `L*(h.eval0|_ρ) = 1`
  -- (shapes `.pureLit` and `.orHole`) OR `L*(h.eval1|_ρ) = 1` (shape `.andHole`).
  have hsub : ∀ ρ : Restriction n, minHoleLeafSize (restrictHole h.eval ρ) = 1 →
      minLeafSize (restrictEval h.eval0.eval ρ) = 1 ∨
      minLeafSize (restrictEval h.eval1.eval ρ) = 1 := by
    intro ρ h1
    obtain ⟨s, i, pos, hs⟩ := (minHoleLeafSize_eq_one_iff (isMonoZ_restrictHole h.isMonoZ ρ)).mp h1
    cases s with
    | pureLit =>
        left
        rw [minLeafSize_eq_one_iff]
        refine ⟨i, pos, fun x => ?_⟩
        have := hs x false
        simpa [restrictEval, restrictHole, HoleForm.eval_eval0, evalHoleLitShape] using this
    | orHole =>
        left
        rw [minLeafSize_eq_one_iff]
        refine ⟨i, pos, fun x => ?_⟩
        have := hs x false
        simpa [restrictEval, restrictHole, HoleForm.eval_eval0, evalHoleLitShape] using this
    | andHole =>
        right
        rw [minLeafSize_eq_one_iff]
        refine ⟨i, pos, fun x => ?_⟩
        have := hs x true
        simpa [restrictEval, restrictHole, HoleForm.eval_eval1, evalHoleLitShape] using this
  have hle_sum :
      filterProb p Δ (fun ρ => minHoleLeafSize (restrictHole h.eval ρ) = 1) ≤
      filterProb p Δ (fun ρ => minLeafSize (restrictEval h.eval0.eval ρ) = 1) +
      filterProb p Δ (fun ρ => minLeafSize (restrictEval h.eval1.eval ρ) = 1) := by
    unfold filterProb
    rw [← add_div, ← Finset.sum_add_distrib]
    apply div_le_div_of_nonneg_right _ (le_of_lt hpos)
    apply Finset.sum_le_sum
    intro ρ _
    have hw := restrWeight_nonneg (le_of_lt hp0) (le_of_lt hp1) ρ
    by_cases h1 : Δ ρ ∧ minHoleLeafSize (restrictHole h.eval ρ) = 1
    · simp only [h1]
      rcases hsub ρ h1.2 with ha | hb
      · simp only [ha, and_self, ↓reduceIte]; split_ifs <;> linarith
      · simp only [hb, and_self, ↓reduceIte]; split_ifs <;> linarith
    · simp only [h1, ↓reduceIte]; split_ifs <;> linarith
  have hb0 := filterProb_minLeafSize_eq_one_le h.eval0.eval hp0 hp1 hΔ hpos
  have hb1 := filterProb_minLeafSize_eq_one_le h.eval1.eval hp0 hp1 hΔ hpos
  have hl0 : (minLeafSize h.eval0.eval : ℝ) ≤ (h.leafSize : ℝ) := by
    have : minLeafSize h.eval0.eval ≤ h.eval0.leafSize := minLeafSize_le_leafSize (fun _ => rfl)
    rw [HoleForm.leafSize_eval0] at this; exact_mod_cast this
  have hl1 : (minLeafSize h.eval1.eval : ℝ) ≤ (h.leafSize : ℝ) := by
    have : minLeafSize h.eval1.eval ≤ h.eval1.leafSize := minLeafSize_le_leafSize (fun _ => rfl)
    rw [HoleForm.leafSize_eval1] at this; exact_mod_cast this
  have hq_nn : 0 ≤ p / (1 - p) := div_nonneg (le_of_lt hp0) (by linarith)
  have hs0 : Real.sqrt (minLeafSize h.eval0.eval : ℝ) ≤ Real.sqrt (h.leafSize : ℝ) :=
    Real.sqrt_le_sqrt hl0
  have hs1 : Real.sqrt (minLeafSize h.eval1.eval : ℝ) ≤ Real.sqrt (h.leafSize : ℝ) :=
    Real.sqrt_le_sqrt hl1
  nlinarith

/-! ## Section 4: One-Step `E₂` Composition Inequality -/

/-- Plug a `HoleForm` into a 1-hole context `C`: yields a 0-hole formula if `h` has 0 holes,
or a composed 1-hole context if `h` has 1 hole. -/
def HoleForm.plugC {n : Nat} (C : Context1 n) : HoleForm n → HoleForm n
  | .inl φ => .inl (C.plug φ)
  | .inr C' => .inr (C.comp C')

/-- Evaluating `plugC C h` composes `C.eval` and `h.eval`. -/
@[simp] theorem HoleForm.eval_plugC {n : Nat} (C : Context1 n) (h : HoleForm n)
    (x : Fin n → Bool) (z : Bool) :
    (HoleForm.plugC C h).eval x z = C.eval x (h.eval x z) := by
  cases h <;> simp [plugC, eval]

/-- `plugC C h` adds leaf sizes additively. -/
@[simp] theorem HoleForm.leafSize_plugC {n : Nat} (C : Context1 n) (h : HoleForm n) :
    (HoleForm.plugC C h).leafSize = C.leafSize + h.leafSize := by
  cases h <;> simp [plugC, leafSize]

/-- Truncated leaf-size score `e2Term k := if 2 ≤ k then k else 0`, matching Håstad's `E₂`
potential that drops constant (`0`) and single-literal (`1`) outcomes. -/
def e2Term (k : Nat) : ℝ :=
  if 2 ≤ k then (k : ℝ) else 0

/-- `e2Term k ≥ 0`. -/
theorem e2Term_nonneg (k : Nat) : 0 ≤ e2Term k := by
  unfold e2Term; split_ifs <;> positivity

/-- `e2Term` is monotone in `k`. -/
theorem e2Term_mono {a b : Nat} (hab : a ≤ b) : e2Term a ≤ e2Term b := by
  unfold e2Term
  split_ifs with ha hb
  · exact_mod_cast hab
  · omega
  · positivity
  · rfl

/-- `e2Term 0 = 0`. -/
@[simp] theorem e2Term_zero : e2Term 0 = 0 := by unfold e2Term; simp

/-- `e2Term 1 = 0`. -/
@[simp] theorem e2Term_one : e2Term 1 = 0 := by unfold e2Term; simp

/-- `e2Term k ≤ k`. -/
theorem e2Term_le_cast (k : Nat) : e2Term k ≤ (k : ℝ) := by
  unfold e2Term; split_ifs <;> [exact le_rfl; positivity]

/-- Conditional `E₂` expectation of a `HoleForm` function `g` given filter `Δ` under `R_p`. -/
noncomputable def E2Hole {n : Nat} (p : ℝ) (Δ : Restriction n → Prop) [DecidablePred Δ]
    (g : (Fin n → Bool) → Bool → Bool) : ℝ :=
  filterExpect p Δ (fun ρ => e2Term (minHoleLeafSize (restrictHole g ρ)))

/-- `E2Hole` is non-negative for `p ∈ [0, 1]`. -/
theorem E2Hole_nonneg {n : Nat} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (Δ : Restriction n → Prop) [DecidablePred Δ] (g : (Fin n → Bool) → Bool → Bool) :
    0 ≤ E2Hole p Δ g := by
  unfold E2Hole filterExpect
  exact div_nonneg (Finset.sum_nonneg (fun ρ _ => by
    split_ifs <;> [exact mul_nonneg (restrWeight_nonneg hp0 hp1 ρ) (e2Term_nonneg _); rfl]))
    (filterWeight_nonneg hp0 hp1 Δ)

/-- Extensionality of `E2Hole`. -/
theorem E2Hole_congr {n : Nat} (p : ℝ) (Δ : Restriction n → Prop) [DecidablePred Δ]
    {g₁ g₂ : (Fin n → Bool) → Bool → Bool} (h : ∀ x z, g₁ x z = g₂ x z) :
    E2Hole p Δ g₁ = E2Hole p Δ g₂ := by
  have heq : g₁ = g₂ := funext (fun x => funext (h x))
  subst heq; rfl

/-- Wrapping a 0-hole formula `φ` into `Context1.andR φ .hole` never increases `minHoleLeafSize`
under any restriction, hence never increases `E2Hole`. -/
theorem E2Hole_andR_hole_le {n : Nat} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (Δ : Restriction n → Prop) [DecidablePred Δ] (φ : DMFormula n) :
    E2Hole p Δ (Context1.andR φ .hole).eval ≤ E2Hole p Δ (HoleForm.inl φ).eval := by
  unfold E2Hole
  apply filterExpect_mono hp0 hp1
  intro ρ _
  apply e2Term_mono
  obtain ⟨ψ, hψ, hsz, _⟩ := exists_minimal_dmFormula (restrictEval φ.eval ρ)
  have hle : minHoleLeafSize (restrictHole (Context1.andR φ .hole).eval ρ) ≤
      (HoleForm.inr (.andR ψ .hole)).leafSize :=
    minHoleLeafSize_le (fun x z => by
      simp only [HoleForm.eval, Context1.eval, restrictHole, hψ]
      rfl)
  have heq : minHoleLeafSize (restrictHole (HoleForm.inl φ).eval ρ) =
      minLeafSize (restrictEval φ.eval ρ) := minHoleLeafSize_constZ (restrictEval φ.eval ρ)
  rw [heq, ← hsz]
  simpa [HoleForm.leafSize, Context1.leafSize] using hle

/-- Wrapping a 0-hole formula `φ` into `Context1.orR φ .hole` never increases `E2Hole`. -/
theorem E2Hole_orR_hole_le {n : Nat} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (Δ : Restriction n → Prop) [DecidablePred Δ] (φ : DMFormula n) :
    E2Hole p Δ (Context1.orR φ .hole).eval ≤ E2Hole p Δ (HoleForm.inl φ).eval := by
  unfold E2Hole
  apply filterExpect_mono hp0 hp1
  intro ρ _
  apply e2Term_mono
  obtain ⟨ψ, hψ, hsz, _⟩ := exists_minimal_dmFormula (restrictEval φ.eval ρ)
  have hle : minHoleLeafSize (restrictHole (Context1.orR φ .hole).eval ρ) ≤
      (HoleForm.inr (.orR ψ .hole)).leafSize :=
    minHoleLeafSize_le (fun x z => by
      simp only [HoleForm.eval, Context1.eval, restrictHole, hψ]
      rfl)
  have heq : minHoleLeafSize (restrictHole (HoleForm.inl φ).eval ρ) =
      minLeafSize (restrictEval φ.eval ρ) := minHoleLeafSize_constZ (restrictEval φ.eval ρ)
  rw [heq, ← hsz]
  simpa [HoleForm.leafSize, Context1.leafSize] using hle

/-- If `restrictHole g ρ` equals `evalHoleLitShape s i pos`, then coordinate `i` must be alive
(`ρ i = none`). -/
theorem evalHoleLitShape_none {n : Nat} {g : (Fin n → Bool) → Bool → Bool} {ρ : Restriction n}
    {s : HoleLitShape} {i : Fin n} {pos : Bool}
    (h : ∀ x z, restrictHole g ρ x z = evalHoleLitShape s i pos x z) :
    ρ i = none := by
  cases hri : ρ i with
  | none => rfl
  | some b =>
      exfalso
      let x0 : Fin n → Bool := Function.update (fun _ => false) i false
      let x1 : Fin n → Bool := Function.update (fun _ => false) i true
      have hfill : fillRestr ρ x0 = fillRestr ρ x1 := by
        funext j
        by_cases hji : j = i
        · subst hji; simp [fillRestr, hri]
        · simp [fillRestr, x0, x1, hji]
      let z0 : Bool := match s with | .andHole => true | _ => false
      have h0 := h x0 z0
      have h1 := h x1 z0
      simp only [restrictHole] at h0 h1
      rw [hfill] at h0
      rw [h0] at h1
      cases s <;> cases pos <;> simp [evalHoleLitShape, x0, x1, z0] at h1

/-- Fixing any other free coordinate `j ≠ i` preserves `restrictHole g ρ = evalHoleLitShape s i pos`. -/
theorem evalHoleLitShape_preserved_of_ne {n : Nat} {g : (Fin n → Bool) → Bool → Bool}
    {ρ : Restriction n} {s : HoleLitShape} {i j : Fin n} {pos c : Bool}
    (h : ∀ x z, restrictHole g ρ x z = evalHoleLitShape s i pos x z)
    (hne : j ≠ i) (hnone : ρ j = none) :
    ∀ x z, restrictHole g (Function.update ρ j (some c)) x z = evalHoleLitShape s i pos x z := by
  intro x z
  have hfill : fillRestr (Function.update ρ j (some c)) x = fillRestr ρ (Function.update x j c) := by
    funext k
    by_cases hkj : k = j
    · subst hkj; simp [fillRestr, hnone]
    · simp [fillRestr, hkj]
  simp only [restrictHole]
  rw [hfill]
  have h1 := h (Function.update x j c) z
  simp only [restrictHole] at h1
  rw [h1]
  simp [evalHoleLitShape, Function.update_of_ne hne.symm]

/-- Subadditivity of `minHoleLeafSize` under `plugC`:
`L_1hole*(C[h]|_ρ) ≤ L_1hole*(C|_ρ) + L_1hole*(h|_ρ)`. -/
theorem minHoleLeafSize_plugC_le {n : Nat} (C : Context1 n) (h : HoleForm n) (ρ : Restriction n) :
    minHoleLeafSize (restrictHole (HoleForm.plugC C h).eval ρ) ≤
      minHoleLeafSize (restrictHole C.eval ρ) + minHoleLeafSize (restrictHole h.eval ρ) := by
  obtain ⟨hA, hhA, hszA⟩ := exists_minimal_holeForm (isMonoZ_restrictHole C.eval_mono_z ρ)
  obtain ⟨hB, hhB, hszB⟩ := exists_minimal_holeForm (isMonoZ_restrictHole h.isMonoZ ρ)
  cases hA with
  | inl φA =>
      have hle : minHoleLeafSize (restrictHole (HoleForm.plugC C h).eval ρ) ≤
          (HoleForm.inl φA).leafSize :=
        minHoleLeafSize_le (fun x z => by
          rw [restrictHole, HoleForm.eval_plugC]
          exact hhA x (h.eval (fillRestr ρ x) z))
      rw [← hszA]; exact Nat.le_trans hle (Nat.le_add_right _ _)
  | inr CA =>
      have hle : minHoleLeafSize (restrictHole (HoleForm.plugC C h).eval ρ) ≤
          (HoleForm.plugC CA hB).leafSize :=
        minHoleLeafSize_le (fun x z => by
          rw [HoleForm.eval_plugC, restrictHole, HoleForm.eval_plugC]
          have h1 : hB.eval x z = h.eval (fillRestr ρ x) z := hhB x z
          have h2 : CA.eval x (h.eval (fillRestr ρ x) z) = C.eval (fillRestr ρ x) (h.eval (fillRestr ρ x) z) :=
            hhA x (h.eval (fillRestr ρ x) z)
          rw [h1, h2])
      simp only [HoleForm.leafSize] at hszA
      rw [HoleForm.leafSize_plugC, hszA, hszB] at hle
      exact hle

/-- Case-A/B pointwise bound: whenever `L_1hole*(C|_ρ) = 0` or `L_1hole*(h|_ρ) = 0`,
`e2Term (L_1hole*(C[h]|_ρ)) ≤ e2Term (L_1hole*(C|_ρ)) + e2Term (L_1hole*(h|_ρ))`. -/
private theorem e2Term_plugC_of_zero {n : Nat} (C : Context1 n) (h : HoleForm n) (ρ : Restriction n)
    (hz : minHoleLeafSize (restrictHole C.eval ρ) = 0 ∨
          minHoleLeafSize (restrictHole h.eval ρ) = 0) :
    e2Term (minHoleLeafSize (restrictHole (HoleForm.plugC C h).eval ρ)) ≤
      e2Term (minHoleLeafSize (restrictHole C.eval ρ)) +
      e2Term (minHoleLeafSize (restrictHole h.eval ρ)) := by
  have hle := minHoleLeafSize_plugC_le C h ρ
  rcases hz with hA0 | hB0
  · rw [hA0, zero_add] at hle
    rw [hA0, e2Term_zero, zero_add]
    exact e2Term_mono hle
  · rw [hB0, add_zero] at hle
    rw [hB0, e2Term_zero, add_zero]
    exact e2Term_mono hle

/-- Case-D pointwise bound when `C|_ρ = evalHoleLitShape s i pos`. -/
private theorem e2Term_plugC_of_outer_lit {n : Nat} (C : Context1 n) (h : HoleForm n)
    (ρ : Restriction n) (s : HoleLitShape) (i : Fin n) (pos : Bool)
    (hC : ∀ x z, restrictHole C.eval ρ x z = evalHoleLitShape s i pos x z) :
    e2Term (minHoleLeafSize (restrictHole (HoleForm.plugC C h).eval ρ)) ≤
      match s with
      | .pureLit => 0
      | .andHole =>
          let b' := minHoleLeafSize (restrictHole h.eval (Function.update ρ i (some pos)))
          2 * (if b' = 1 then (1 : ℝ) else 0) + (3 / 2) * e2Term b'
      | .orHole =>
          let b' := minHoleLeafSize (restrictHole h.eval (Function.update ρ i (some (!pos))))
          2 * (if b' = 1 then (1 : ℝ) else 0) + (3 / 2) * e2Term b' := by
  have hnone := evalHoleLitShape_none hC
  have hstep_num : ∀ {c b' : Nat}, c ≤ 1 + b' →
      e2Term c ≤ 2 * (if b' = 1 then (1 : ℝ) else 0) + (3 / 2) * e2Term b' := by
    intro c b' hcb
    by_cases hb0 : b' = 0
    · subst hb0
      have hc1 : c ≤ 1 := by omega
      have h0 : e2Term c = 0 := by unfold e2Term; split_ifs <;> [omega; rfl]
      rw [h0]; simp
    · by_cases hb1 : b' = 1
      · subst hb1
        have hc2 : c ≤ 2 := by omega
        calc e2Term c ≤ (c : ℝ) := e2Term_le_cast c
          _ ≤ 2 := by exact_mod_cast hc2
          _ = 2 * (if (1 : Nat) = 1 then (1 : ℝ) else 0) + (3 / 2) * e2Term 1 := by simp
      · have hb2 : 2 ≤ b' := by omega
        have he2 : e2Term b' = (b' : ℝ) := by unfold e2Term; simp [hb2]
        have hcbR : (c : ℝ) ≤ 1 + (b' : ℝ) := by exact_mod_cast hcb
        have hb2R : (2 : ℝ) ≤ (b' : ℝ) := by exact_mod_cast hb2
        calc e2Term c ≤ (c : ℝ) := e2Term_le_cast c
          _ ≤ 1 + (b' : ℝ) := hcbR
          _ ≤ (3 / 2) * (b' : ℝ) := by linarith
          _ = 2 * (if b' = 1 then (1 : ℝ) else 0) + (3 / 2) * e2Term b' := by
              simp [hb1, he2]
  -- Shared proof for `.andHole` (`isOr = false`, fix `pos`) and `.orHole` (`isOr = true`, fix `!pos`).
  have hbranch : ∀ (isOr : Bool),
      (∀ x z, restrictHole (HoleForm.plugC C h).eval ρ x z =
        let u := if pos then x i else !x i
        if isOr then (u || restrictHole h.eval ρ x z) else (u && restrictHole h.eval ρ x z)) →
      let b' := minHoleLeafSize (restrictHole h.eval (Function.update ρ i (some (if isOr then !pos else pos))))
      e2Term (minHoleLeafSize (restrictHole (HoleForm.plugC C h).eval ρ)) ≤
        2 * (if b' = 1 then (1 : ℝ) else 0) + (3 / 2) * e2Term b' := by
    intro isOr hrel
    let d : Bool := if isOr then !pos else pos
    let ρ' := Function.update ρ i (some d)
    obtain ⟨hB, hhB, hszB⟩ := exists_minimal_holeForm (isMonoZ_restrictHole h.isMonoZ ρ')
    let wrap : Context1 n := if isOr then .orR (.lit i pos) .hole else .andR (.lit i pos) .hole
    have hle : minHoleLeafSize (restrictHole (HoleForm.plugC C h).eval ρ) ≤
        1 + minHoleLeafSize (restrictHole h.eval ρ') := by
      rw [← hszB]
      have hle' : minHoleLeafSize (restrictHole (HoleForm.plugC C h).eval ρ) ≤
          (HoleForm.plugC wrap hB).leafSize :=
        minHoleLeafSize_le (fun x z => by
          rw [HoleForm.eval_plugC, hhB x z, hrel x z]
          have hfill : x i = d → fillRestr ρ' x = fillRestr ρ x := fun hxi => by
            funext j; by_cases hji : j = i
            · subst hji; simp [ρ', fillRestr, hnone, hxi]
            · simp [ρ', fillRestr, hji]
          by_cases hxi : x i = d
          · cases isOr <;> simp [wrap, Context1.eval, DMFormula.eval, restrictHole, hfill hxi]
          · cases isOr <;> cases pos <;> cases hx : x i <;> simp_all [wrap, d, Context1.eval, DMFormula.eval])
      have hwsz : wrap.leafSize = 1 := by cases isOr <;> rfl
      rw [HoleForm.leafSize_plugC, hwsz] at hle'; exact hle'
    exact hstep_num hle
  cases s with
  | pureLit =>
      have hle : minHoleLeafSize (restrictHole (HoleForm.plugC C h).eval ρ) ≤ 1 := by
        have heq : ∀ x z, restrictHole (HoleForm.plugC C h).eval ρ x z =
            evalHoleLitShape .pureLit i pos x z := fun x z => by
          simpa [restrictHole, HoleForm.eval_plugC, evalHoleLitShape] using
            hC x (h.eval (fillRestr ρ x) z)
        rw [minHoleLeafSize_congr heq]
        exact minHoleLeafSize_evalHoleLitShape_le .pureLit i pos
      have h0 : e2Term (minHoleLeafSize (restrictHole (HoleForm.plugC C h).eval ρ)) = 0 := by
        unfold e2Term; split_ifs <;> [omega; rfl]
      rw [h0]
  | andHole =>
      exact hbranch false (fun x z => by
        simpa [restrictHole, HoleForm.eval_plugC, evalHoleLitShape] using hC x (h.eval (fillRestr ρ x) z))
  | orHole =>
      exact hbranch true (fun x z => by
        simpa [restrictHole, HoleForm.eval_plugC, evalHoleLitShape] using hC x (h.eval (fillRestr ρ x) z))

/-- Case-E pointwise bound when `h|_ρ = evalHoleLitShape s i pos`: Shannon expansion on `x_i`
keeps the hole `□` single-occurrence in all three shapes `{pureLit, andHole, orHole}`. -/
private theorem e2Term_plugC_of_inner_lit {n : Nat} (C : Context1 n) (h : HoleForm n)
    (ρ : Restriction n) (s : HoleLitShape) (i : Fin n) (pos : Bool)
    (hh : ∀ x z, restrictHole h.eval ρ x z = evalHoleLitShape s i pos x z) :
    let ρ₁ := Function.update ρ i (some pos)
    let ρ₀ := Function.update ρ i (some (!pos))
    let a₁ := minHoleLeafSize (restrictHole C.eval ρ₁)
    let a₀ := minHoleLeafSize (restrictHole C.eval ρ₀)
    e2Term (minHoleLeafSize (restrictHole (HoleForm.plugC C h).eval ρ)) ≤
      (3 * (if a₁ = 1 then (1 : ℝ) else 0) + 2 * e2Term a₁) +
      (3 * (if a₀ = 1 then (1 : ℝ) else 0) + 2 * e2Term a₀) := by
  have hnone := evalHoleLitShape_none hh
  let ρ₁ := Function.update ρ i (some pos)
  let ρ₀ := Function.update ρ i (some (!pos))
  let a₁ := minHoleLeafSize (restrictHole C.eval ρ₁)
  let a₀ := minHoleLeafSize (restrictHole C.eval ρ₀)
  let g₁ : (Fin n → Bool) → Bool → Bool := fun x z =>
    restrictHole C.eval ρ₁ x (match s with | .andHole => z | _ => true)
  let g₀ : (Fin n → Bool) → Bool → Bool := fun x z =>
    restrictHole C.eval ρ₀ x (match s with | .orHole => z | _ => false)
  have hshannon : ∀ x z, restrictHole (HoleForm.plugC C h).eval ρ x z =
      if (if pos then x i else !x i) then g₁ x z else g₀ x z := by
    intro x z
    simp only [restrictHole, HoleForm.eval_plugC]
    have hh' := hh x z
    simp only [restrictHole] at hh'
    rw [hh']
    by_cases hlit : (if pos then x i else !x i) = true
    · have hxi : x i = pos := by cases pos <;> cases h' : x i <;> simp_all
      have hfill : fillRestr ρ x = fillRestr ρ₁ x := by
        funext j
        by_cases hji : j = i
        · subst hji; simp [ρ₁, fillRestr, hnone, hxi]
        · simp [ρ₁, fillRestr, hji]
      simp only [hlit, ↓reduceIte, g₁, restrictHole, hfill, evalHoleLitShape]
      cases s <;> simp
    · have hlitF : (if pos then x i else !x i) = false :=
        Bool.eq_false_iff.mpr hlit
      have hxi : x i = !pos := by cases pos <;> cases h' : x i <;> simp_all
      have hfill : fillRestr ρ x = fillRestr ρ₀ x := by
        funext j
        by_cases hji : j = i
        · subst hji; simp [ρ₀, fillRestr, hnone, hxi]
        · simp [ρ₀, fillRestr, hji]
      simp only [hlitF, Bool.false_eq_true, ↓reduceIte, g₀, restrictHole, hfill, evalHoleLitShape]
      cases s <;> simp
  -- Subcase 1: both `a₁ = 0` and `a₀ = 0` ⇒ `minHoleLeafSize ≤ 1` ⇒ `e2Term = 0`.
  by_cases hz : a₁ = 0 ∧ a₀ = 0
  · have hg1_tri : (∀ x z, g₁ x z = false) ∨ (∀ x z, g₁ x z = true) ∨ (∀ x z, g₁ x z = z) := by
      rcases (minHoleLeafSize_eq_zero_iff (isMonoZ_restrictHole C.eval_mono_z ρ₁)).mp hz.1 with
        hC1 | hC1 | hC1
      · exact Or.inl (fun x z => hC1 x _)
      · exact Or.inr (Or.inl (fun x z => hC1 x _))
      · cases s <;> [exact Or.inr (Or.inl (fun x z => hC1 x true));
                     exact Or.inr (Or.inr (fun x z => hC1 x z));
                     exact Or.inr (Or.inl (fun x z => hC1 x true))]
    have hg0_tri : (∀ x z, g₀ x z = false) ∨ (∀ x z, g₀ x z = true) ∨ (∀ x z, g₀ x z = z) := by
      rcases (minHoleLeafSize_eq_zero_iff (isMonoZ_restrictHole C.eval_mono_z ρ₀)).mp hz.2 with
        hC0 | hC0 | hC0
      · exact Or.inl (fun x z => hC0 x _)
      · exact Or.inr (Or.inl (fun x z => hC0 x _))
      · cases s <;> [exact Or.inl (fun x z => hC0 x false);
                     exact Or.inl (fun x z => hC0 x false);
                     exact Or.inr (Or.inr (fun x z => hC0 x z))]
    have hle1 : minHoleLeafSize (restrictHole (HoleForm.plugC C h).eval ρ) ≤ 1 := by
      rcases hg1_tri with h1 | h1 | h1 <;> rcases hg0_tri with h0 | h0 | h0
      · exact Nat.le_trans (minHoleLeafSize_le (h := .inl (.const false)) (fun x z => by
          rw [hshannon x z, h1, h0]; simp [HoleForm.eval, DMFormula.eval])) (Nat.zero_le 1)
      · exact minHoleLeafSize_le (h := .inl (.lit i (!pos))) (fun x z => by
          rw [hshannon x z, h1, h0]
          cases pos <;> cases hx : x i <;> simp [HoleForm.eval, DMFormula.eval, hx])
      · exact minHoleLeafSize_le (h := .inr (.andR (.lit i (!pos)) .hole)) (fun x z => by
          rw [hshannon x z, h1, h0]
          cases pos <;> cases hx : x i <;> simp [HoleForm.eval, Context1.eval, DMFormula.eval, hx])
      · exact minHoleLeafSize_le (h := .inl (.lit i pos)) (fun x z => by
          rw [hshannon x z, h1, h0]
          cases pos <;> cases hx : x i <;> simp [HoleForm.eval, DMFormula.eval, hx])
      · exact Nat.le_trans (minHoleLeafSize_le (h := .inl (.const true)) (fun x z => by
          rw [hshannon x z, h1, h0]; simp [HoleForm.eval, DMFormula.eval])) (Nat.zero_le 1)
      · exact minHoleLeafSize_le (h := .inr (.orR (.lit i pos) .hole)) (fun x z => by
          rw [hshannon x z, h1, h0]
          cases pos <;> cases hx : x i <;> simp [HoleForm.eval, Context1.eval, DMFormula.eval, hx])
      · exact minHoleLeafSize_le (h := .inr (.andR (.lit i pos) .hole)) (fun x z => by
          rw [hshannon x z, h1, h0]
          cases pos <;> cases hx : x i <;> simp [HoleForm.eval, Context1.eval, DMFormula.eval, hx])
      · exact minHoleLeafSize_le (h := .inr (.orR (.lit i (!pos)) .hole)) (fun x z => by
          rw [hshannon x z, h1, h0]
          cases pos <;> cases hx : x i <;> simp [HoleForm.eval, Context1.eval, DMFormula.eval, hx])
      · exact Nat.le_trans (minHoleLeafSize_le (h := .inr .hole) (fun x z => by
          rw [hshannon x z, h1, h0]; simp [HoleForm.eval, Context1.eval])) (Nat.zero_le 1)
    have h0 : e2Term (minHoleLeafSize (restrictHole (HoleForm.plugC C h).eval ρ)) = 0 := by
      unfold e2Term; split_ifs <;> [omega; rfl]
    dsimp only
    rw [h0]
    have hnn1 : 0 ≤ 3 * (if a₁ = 1 then (1 : ℝ) else 0) + 2 * e2Term a₁ := by
      have := e2Term_nonneg a₁; split_ifs <;> linarith
    have hnn0 : 0 ≤ 3 * (if a₀ = 1 then (1 : ℝ) else 0) + 2 * e2Term a₀ := by
      have := e2Term_nonneg a₀; split_ifs <;> linarith
    linarith
  · -- Subcase 2: `a₁ + a₀ ≥ 1` ⇒ `minHoleLeafSize ≤ 2 + a₁ + a₀`.
    have hsum_pos : 1 ≤ a₁ + a₀ := by omega
    have hle2 : minHoleLeafSize (restrictHole (HoleForm.plugC C h).eval ρ) ≤ 2 + a₁ + a₀ := by
      -- Combine one `HoleForm` branch `hA` (`posA`) and one 0-hole branch `φB` (`!posA`).
      have hcomb : ∀ (posA : Bool) (hA : HoleForm n) (φB : DMFormula n),
          (∀ x z, restrictHole (HoleForm.plugC C h).eval ρ x z =
            if (if posA then x i else !x i) then hA.eval x z else φB.eval x) →
          minHoleLeafSize (restrictHole (HoleForm.plugC C h).eval ρ) ≤
            2 + hA.leafSize + φB.leafSize := by
        intro posA hA φB hev
        cases hA with
        | inl φA =>
            let w : HoleForm n := .inl (.or (.and (.lit i posA) φA) (.and (.lit i (!posA)) φB))
            have hw : minHoleLeafSize (restrictHole (HoleForm.plugC C h).eval ρ) ≤ w.leafSize :=
              minHoleLeafSize_le (fun x z => by
                rw [hev x z]; simp only [w, HoleForm.eval, DMFormula.eval]
                cases posA <;> cases x i <;> simp)
            simp only [w, HoleForm.leafSize, DMFormula.leafSize] at hw ⊢; omega
        | inr CA =>
            let w : HoleForm n := .inr (.orL (.andR (.lit i posA) CA) (.and (.lit i (!posA)) φB))
            have hw : minHoleLeafSize (restrictHole (HoleForm.plugC C h).eval ρ) ≤ w.leafSize :=
              minHoleLeafSize_le (fun x z => by
                rw [hev x z]; simp only [w, HoleForm.eval, Context1.eval, DMFormula.eval]
                cases posA <;> cases x i <;> simp)
            simp only [w, HoleForm.leafSize, Context1.leafSize, DMFormula.leafSize] at hw ⊢; omega
      cases s with
      | pureLit =>
          obtain ⟨φ₁, hφ₁, hsz₁, _⟩ := exists_minimal_dmFormula (fun x => restrictHole C.eval ρ₁ x true)
          obtain ⟨φ₀, hφ₀, hsz₀, _⟩ := exists_minimal_dmFormula (fun x => restrictHole C.eval ρ₀ x false)
          have h1le : φ₁.leafSize ≤ a₁ := by
            rw [hsz₁]; exact minLeafSize_eval1_le_minHoleLeafSize (isMonoZ_restrictHole C.eval_mono_z ρ₁)
          have h0le : φ₀.leafSize ≤ a₀ := by
            rw [hsz₀]; exact minLeafSize_eval0_le_minHoleLeafSize (isMonoZ_restrictHole C.eval_mono_z ρ₀)
          have hc := hcomb pos (.inl φ₁) φ₀ (fun x z => by
            rw [hshannon x z]; simp only [HoleForm.eval, g₁, g₀, hφ₁, hφ₀])
          simp only [HoleForm.leafSize] at hc; omega
      | andHole =>
          obtain ⟨h₁, hh₁, hsz₁⟩ := exists_minimal_holeForm (isMonoZ_restrictHole C.eval_mono_z ρ₁)
          obtain ⟨φ₀, hφ₀, hsz₀, _⟩ := exists_minimal_dmFormula (fun x => restrictHole C.eval ρ₀ x false)
          have h0le : φ₀.leafSize ≤ a₀ := by
            rw [hsz₀]; exact minLeafSize_eval0_le_minHoleLeafSize (isMonoZ_restrictHole C.eval_mono_z ρ₀)
          have hc := hcomb pos h₁ φ₀ (fun x z => by
            rw [hshannon x z]; simp only [g₁, g₀, hh₁ x z, hφ₀])
          omega
      | orHole =>
          obtain ⟨φ₁, hφ₁, hsz₁, _⟩ := exists_minimal_dmFormula (fun x => restrictHole C.eval ρ₁ x true)
          obtain ⟨h₀, hh₀, hsz₀⟩ := exists_minimal_holeForm (isMonoZ_restrictHole C.eval_mono_z ρ₀)
          have h1le : φ₁.leafSize ≤ a₁ := by
            rw [hsz₁]; exact minLeafSize_eval1_le_minHoleLeafSize (isMonoZ_restrictHole C.eval_mono_z ρ₁)
          have hc := hcomb (!pos) h₀ φ₁ (fun x z => by
            rw [hshannon x z]; simp only [g₁, g₀, hh₀ x z, hφ₁]
            cases pos <;> cases x i <;> simp)
          omega
    have hnat : 2 + a₁ + a₀ ≤
        (3 * (if a₁ = 1 then 1 else 0) + 2 * (if 2 ≤ a₁ then a₁ else 0)) +
        (3 * (if a₀ = 1 then 1 else 0) + 2 * (if 2 ≤ a₀ then a₀ else 0)) := by
      split_ifs <;> omega
    have hreal : ((2 + a₁ + a₀ : Nat) : ℝ) ≤
        (3 * (if a₁ = 1 then (1 : ℝ) else 0) + 2 * e2Term a₁) +
        (3 * (if a₀ = 1 then (1 : ℝ) else 0) + 2 * e2Term a₀) := by
      unfold e2Term
      split_ifs at hnat ⊢ <;> exact_mod_cast hnat
    dsimp only
    exact le_trans (e2Term_le_cast _) (le_trans (by exact_mod_cast hle2) hreal)

/-- Partitioning a weighted sum over `{ρ | Δ ρ ∧ minHoleLeafSize (restrictHole g ρ) = 1}` across
the disjoint 1-leaf shapes `(s, i, pos)`. -/
private theorem sum_holeLitShape_partition {n : Nat} (g : (Fin n → Bool) → Bool → Bool)
    (hg : IsMonoZ g) (Δ : Restriction n → Prop) [DecidablePred Δ] (f : Restriction n → ℝ) :
    (∑ ρ : Restriction n,
      if Δ ρ ∧ minHoleLeafSize (restrictHole g ρ) = 1 then f ρ else 0) =
    ∑ k : HoleLitShape × Fin n × Bool,
      ∑ ρ : Restriction n,
        if Δ ρ ∧ ∀ x z, restrictHole g ρ x z = evalHoleLitShape k.1 k.2.1 k.2.2 x z
        then f ρ else 0 := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ρ _
  by_cases h1 : Δ ρ ∧ minHoleLeafSize (restrictHole g ρ) = 1
  · obtain ⟨s₀, i₀, pos₀, hlit₀⟩ :=
      (minHoleLeafSize_eq_one_iff (isMonoZ_restrictHole hg ρ)).mp h1.2
    simp only [h1, and_self, ↓reduceIte]
    symm
    rw [Finset.sum_eq_single (s₀, i₀, pos₀)]
    · have hk : Δ ρ ∧ ∀ x z, restrictHole g ρ x z = evalHoleLitShape s₀ i₀ pos₀ x z := ⟨h1.1, hlit₀⟩
      simp [hk]
    · rintro ⟨s, i, pos⟩ _ hne
      have hnot : ¬(Δ ρ ∧ ∀ x z, restrictHole g ρ x z = evalHoleLitShape s i pos x z) := by
        rintro ⟨_, hlit⟩
        obtain ⟨rfl, rfl, rfl⟩ :=
          evalHoleLitShape_unique (fun x z => (hlit x z).symm.trans (hlit₀ x z))
        exact hne rfl
      split_ifs with h
      · exact absurd ⟨h1.1, h.2⟩ hnot
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [h1, ↓reduceIte]
    symm; apply Finset.sum_eq_zero; rintro ⟨s, i, pos⟩ _
    have hnot : ¬(Δ ρ ∧ ∀ x z, restrictHole g ρ x z = evalHoleLitShape s i pos x z) := by
      rintro ⟨hΔρ, hlit⟩
      exact h1 ⟨hΔρ, (minHoleLeafSize_eq_one_iff (isMonoZ_restrictHole hg ρ)).mpr
        ⟨s, i, pos, hlit⟩⟩
    split_ifs with h
    · exact absurd h hnot
    · rfl

/-- **One-Step `E₂` Composition Inequality (`plugC`):**
Suppose `C : Context1 n` (`L₁ = C.leafSize`), `h : HoleForm n` (`L₂ = h.leafSize`), `p ∈ (0, 1)`,
`q := p / (1 - p)`, and `α ≥ 0` satisfies `2 · α · q · √(L₁ + L₂) ≤ 1`. If `E2Hole` of both `C`
and `h` is bounded by `α · q² · L₁` and `α · q² · L₂` across every non-empty filter, then for
every non-empty filter `Δ`:
`E2Hole p Δ (HoleForm.plugC C h).eval ≤ (α + 20) · q² · (L₁ + L₂)`. -/
theorem E2Hole_plugC_le {n : Nat} (C : Context1 n) (h : HoleForm n)
    {p α : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hα : 0 ≤ α)
    (hsmall : 2 * α * (p / (1 - p)) * Real.sqrt ((C.leafSize + h.leafSize : Nat) : ℝ) ≤ 1)
    (hC_ih : ∀ (Δ' : Restriction n → Prop) [DecidablePred Δ'],
      IsFilter Δ' → 0 < filterWeight p Δ' →
      E2Hole p Δ' C.eval ≤ α * (p / (1 - p)) ^ 2 * (C.leafSize : ℝ))
    (hh_ih : ∀ (Δ' : Restriction n → Prop) [DecidablePred Δ'],
      IsFilter Δ' → 0 < filterWeight p Δ' →
      E2Hole p Δ' h.eval ≤ α * (p / (1 - p)) ^ 2 * (h.leafSize : ℝ))
    {Δ : Restriction n → Prop} [DecidablePred Δ] (hΔ : IsFilter Δ) (hpos : 0 < filterWeight p Δ) :
    E2Hole p Δ (HoleForm.plugC C h).eval ≤
      (α + 20) * (p / (1 - p)) ^ 2 * ((C.leafSize + h.leafSize : Nat) : ℝ) := by
  classical
  set q : ℝ := p / (1 - p)
  have hq_nn : 0 ≤ q := div_nonneg (le_of_lt hp0) (by linarith)
  set L₁ : ℝ := (C.leafSize : ℝ)
  set L₂ : ℝ := (h.leafSize : ℝ)
  let a : Restriction n → Nat := fun ρ => minHoleLeafSize (restrictHole C.eval ρ)
  let b : Restriction n → Nat := fun ρ => minHoleLeafSize (restrictHole h.eval ρ)
  let c : Restriction n → Nat := fun ρ => minHoleLeafSize (restrictHole (HoleForm.plugC C h).eval ρ)
  -- Helper: linear combination of `filterProb (L=1)` and `E2Hole`.
  have hlin_comb : ∀ (g : (Fin n → Bool) → Bool → Bool) (Δ' : Restriction n → Prop)
      [DecidablePred Δ'] (c₁ c₂ : ℝ),
      filterExpect p Δ' (fun σ =>
        c₁ * (if minHoleLeafSize (restrictHole g σ) = 1 then (1 : ℝ) else 0) +
        c₂ * e2Term (minHoleLeafSize (restrictHole g σ))) =
      c₁ * filterProb p Δ' (fun σ => minHoleLeafSize (restrictHole g σ) = 1) +
      c₂ * E2Hole p Δ' g := by
    intro g Δ' _ c₁ c₂
    unfold E2Hole filterExpect filterProb
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    congr 1; apply Finset.sum_congr rfl; intro σ _
    by_cases hσ : Δ' σ
    · simp only [hσ, true_and, ↓reduceIte]; split_ifs <;> ring
    · simp [hσ]
  -- Pointwise 5-case partition bound.
  have hpw : ∀ ρ : Restriction n,
      e2Term (c ρ) ≤ e2Term (a ρ) + e2Term (b ρ) +
        (if a ρ = 1 then e2Term (c ρ) else 0) +
        (if b ρ = 1 then e2Term (c ρ) else 0) := by
    intro ρ
    have hna := e2Term_nonneg (a ρ); have hnb := e2Term_nonneg (b ρ); have hnc := e2Term_nonneg (c ρ)
    have hnnA : 0 ≤ (if a ρ = 1 then e2Term (c ρ) else 0) := by split_ifs <;> [exact hnc; rfl]
    have hnnB : 0 ≤ (if b ρ = 1 then e2Term (c ρ) else 0) := by split_ifs <;> [exact hnc; rfl]
    by_cases ha0 : a ρ = 0
    · linarith [e2Term_plugC_of_zero C h ρ (Or.inl ha0)]
    · by_cases hb0 : b ρ = 0
      · linarith [e2Term_plugC_of_zero C h ρ (Or.inr hb0)]
      · by_cases ha1 : a ρ = 1
        · simp only [ha1, ↓reduceIte, e2Term_one]; linarith
        · by_cases hb1 : b ρ = 1
          · simp only [ha1, hb1, ↓reduceIte, e2Term_one]; linarith
          · have ha2 : 2 ≤ a ρ := by omega
            have hb2 : 2 ≤ b ρ := by omega
            have hleR : (c ρ : ℝ) ≤ (a ρ : ℝ) + (b ρ : ℝ) := by
              exact_mod_cast minHoleLeafSize_plugC_le C h ρ
            have hea : e2Term (a ρ) = (a ρ : ℝ) := by unfold e2Term; simp [ha2]
            have heb : e2Term (b ρ) = (b ρ : ℝ) := by unfold e2Term; simp [hb2]
            linarith [e2Term_le_cast (c ρ)]
  -- Case D (`a ρ = 1`): exact filter-shift on `h`.
  let BD : ℝ := 4 * q * Real.sqrt L₂ + (3 / 2) * α * q ^ 2 * L₂
  have hBD_nn : 0 ≤ BD := by dsimp only [BD]; positivity
  have hsumD : (∑ ρ : Restriction n,
      if Δ ρ ∧ a ρ = 1 then restrWeight p ρ * e2Term (c ρ) else 0) ≤
      filterWeight p (fun ρ => Δ ρ ∧ a ρ = 1) * BD := by
    let A : HoleLitShape × Fin n × Bool → Restriction n → Prop := fun k ρ =>
      Δ ρ ∧ ∀ x z, restrictHole C.eval ρ x z = evalHoleLitShape k.1 k.2.1 k.2.2 x z
    rw [sum_holeLitShape_partition C.eval C.eval_mono_z Δ (fun ρ => restrWeight p ρ * e2Term (c ρ))]
    have hwtD : (∑ k : HoleLitShape × Fin n × Bool, filterWeight p (A k)) =
        filterWeight p (fun ρ => Δ ρ ∧ a ρ = 1) :=
      (sum_holeLitShape_partition C.eval C.eval_mono_z Δ (fun ρ => restrWeight p ρ)).symm
    rw [← hwtD, Finset.sum_mul]
    apply Finset.sum_le_sum; rintro ⟨s, i, pos⟩ _
    have hnone : ∀ ρ, A (s, i, pos) ρ → ρ i = none := fun ρ hA => evalHoleLitShape_none hA.2
    have hclosed : ∀ (ρ : Restriction n) (j : Fin n) (d : Bool),
        A (s, i, pos) ρ → j ≠ i → ρ j = none → A (s, i, pos) (Function.update ρ j (some d)) :=
      fun ρ j d ⟨hΔρ, hlit⟩ hji hj =>
        ⟨hΔ ρ j d hΔρ hj, evalHoleLitShape_preserved_of_ne hlit hji hj⟩
    let X : Restriction n → ℝ := fun σ =>
      2 * (if b σ = 1 then (1 : ℝ) else 0) + (3 / 2) * e2Term (b σ)
    have hbranchD : ∀ d : Bool,
        (∑ ρ : Restriction n, if A (s, i, pos) ρ then
            restrWeight p ρ * X (Function.update ρ i (some d)) else 0) ≤
          filterWeight p (A (s, i, pos)) * BD := by
      intro d
      refine sum_shift_some_le hp0 hp1 i d hnone X ?_
      intro _ hpos'
      have hF' := filterShift_isFilter i d hclosed
      have h1 := filterProb_minHoleLeafSize_eq_one_le h hp0 hp1 hF' hpos'
      have h2 := hh_ih _ hF' hpos'
      rw [hlin_comb h.eval _ 2 (3 / 2)]
      dsimp only [BD]; nlinarith
    cases s with
    | pureLit =>
        have h0 : (∑ ρ : Restriction n,
            if A (.pureLit, i, pos) ρ then restrWeight p ρ * e2Term (c ρ) else 0) ≤ 0 := by
          apply Finset.sum_nonpos; intro ρ _
          split_ifs with hA
          · exact mul_nonpos_of_nonneg_of_nonpos (restrWeight_nonneg (le_of_lt hp0) (le_of_lt hp1) ρ)
              (e2Term_plugC_of_outer_lit C h ρ .pureLit i pos hA.2)
          · rfl
        exact le_trans h0 (mul_nonneg (filterWeight_nonneg (le_of_lt hp0) (le_of_lt hp1) _) hBD_nn)
    | andHole =>
        refine le_trans (Finset.sum_le_sum (fun ρ _ => ?_)) (hbranchD pos)
        split_ifs with hA
        · exact mul_le_mul_of_nonneg_left (e2Term_plugC_of_outer_lit C h ρ .andHole i pos hA.2)
            (restrWeight_nonneg (le_of_lt hp0) (le_of_lt hp1) ρ)
        · rfl
    | orHole =>
        refine le_trans (Finset.sum_le_sum (fun ρ _ => ?_)) (hbranchD (!pos))
        split_ifs with hA
        · exact mul_le_mul_of_nonneg_left (e2Term_plugC_of_outer_lit C h ρ .orHole i pos hA.2)
            (restrWeight_nonneg (le_of_lt hp0) (le_of_lt hp1) ρ)
        · rfl
  -- Case E (`b ρ = 1`): two exact filter-shifts on `C`.
  let BE : ℝ := 12 * q * Real.sqrt L₁ + 4 * α * q ^ 2 * L₁
  have hsumE : (∑ ρ : Restriction n,
      if Δ ρ ∧ b ρ = 1 then restrWeight p ρ * e2Term (c ρ) else 0) ≤
      filterWeight p (fun ρ => Δ ρ ∧ b ρ = 1) * BE := by
    let B : HoleLitShape × Fin n × Bool → Restriction n → Prop := fun k ρ =>
      Δ ρ ∧ ∀ x z, restrictHole h.eval ρ x z = evalHoleLitShape k.1 k.2.1 k.2.2 x z
    rw [sum_holeLitShape_partition h.eval h.isMonoZ Δ (fun ρ => restrWeight p ρ * e2Term (c ρ))]
    have hwtE : (∑ k : HoleLitShape × Fin n × Bool, filterWeight p (B k)) =
        filterWeight p (fun ρ => Δ ρ ∧ b ρ = 1) :=
      (sum_holeLitShape_partition h.eval h.isMonoZ Δ (fun ρ => restrWeight p ρ)).symm
    rw [← hwtE, Finset.sum_mul]
    apply Finset.sum_le_sum; rintro ⟨s, i, pos⟩ _
    have hnone : ∀ ρ, B (s, i, pos) ρ → ρ i = none := fun ρ hB => evalHoleLitShape_none hB.2
    have hclosed : ∀ (ρ : Restriction n) (j : Fin n) (d : Bool),
        B (s, i, pos) ρ → j ≠ i → ρ j = none → B (s, i, pos) (Function.update ρ j (some d)) :=
      fun ρ j d ⟨hΔρ, hlit⟩ hji hj =>
        ⟨hΔ ρ j d hΔρ hj, evalHoleLitShape_preserved_of_ne hlit hji hj⟩
    let Y : Restriction n → ℝ := fun σ =>
      3 * (if a σ = 1 then (1 : ℝ) else 0) + 2 * e2Term (a σ)
    have hpwB : (∑ ρ : Restriction n, if B (s, i, pos) ρ then restrWeight p ρ * e2Term (c ρ) else 0) ≤
        (∑ ρ : Restriction n, if B (s, i, pos) ρ then
            restrWeight p ρ * Y (Function.update ρ i (some pos)) else 0) +
        (∑ ρ : Restriction n, if B (s, i, pos) ρ then
            restrWeight p ρ * Y (Function.update ρ i (some (!pos))) else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro ρ _
      split_ifs with hB
      · have hle := e2Term_plugC_of_inner_lit C h ρ s i pos hB.2
        have hmul := mul_le_mul_of_nonneg_left hle (restrWeight_nonneg (le_of_lt hp0) (le_of_lt hp1) ρ)
        dsimp only [Y]; linarith
      · linarith
    have hbranchE : ∀ d : Bool,
        (∑ ρ : Restriction n, if B (s, i, pos) ρ then
            restrWeight p ρ * Y (Function.update ρ i (some d)) else 0) ≤
          filterWeight p (B (s, i, pos)) * (6 * q * Real.sqrt L₁ + 2 * α * q ^ 2 * L₁) := by
      intro d
      refine sum_shift_some_le hp0 hp1 i d hnone Y ?_
      intro _ hpos'
      have hF' := filterShift_isFilter i d hclosed
      have h1 := filterProb_minHoleLeafSize_eq_one_le (.inr C) hp0 hp1 hF' hpos'
      have h2 := hC_ih _ hF' hpos'
      rw [hlin_comb C.eval _ 3 2]
      have h1' : filterProb p (fun σ => σ i = some d ∧ B (s, i, pos) (Function.update σ i none))
          (fun σ => minHoleLeafSize (restrictHole C.eval σ) = 1) ≤ 2 * q * Real.sqrt L₁ := h1
      linarith
    have hb1 := hbranchE pos
    have hb0 := hbranchE (!pos)
    dsimp only [BE]; linarith
  -- Combine Cases A–C + Case D + Case E and divide by `filterWeight p Δ`.
  have hE2_split : E2Hole p Δ (HoleForm.plugC C h).eval ≤
      E2Hole p Δ C.eval + E2Hole p Δ h.eval +
      filterProb p Δ (fun ρ => a ρ = 1) * BD +
      filterProb p Δ (fun ρ => b ρ = 1) * BE := by
    have hpw_sum :
        (∑ ρ : Restriction n, if Δ ρ then restrWeight p ρ * e2Term (c ρ) else 0) ≤
        (∑ ρ : Restriction n, if Δ ρ then restrWeight p ρ * e2Term (a ρ) else 0) +
        (∑ ρ : Restriction n, if Δ ρ then restrWeight p ρ * e2Term (b ρ) else 0) +
        (∑ ρ : Restriction n, if Δ ρ ∧ a ρ = 1 then restrWeight p ρ * e2Term (c ρ) else 0) +
        (∑ ρ : Restriction n, if Δ ρ ∧ b ρ = 1 then restrWeight p ρ * e2Term (c ρ) else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro ρ _
      have hw := restrWeight_nonneg (le_of_lt hp0) (le_of_lt hp1) ρ
      by_cases hΔρ : Δ ρ
      · have hm := mul_le_mul_of_nonneg_left (hpw ρ) hw
        by_cases ha1 : a ρ = 1 <;> by_cases hb1 : b ρ = 1 <;>
          simp only [hΔρ, ha1, hb1, and_self, and_false, ↓reduceIte] at hm ⊢ <;> linarith
      · simp [hΔρ]
    have hnum_le :
        (∑ ρ : Restriction n, if Δ ρ then restrWeight p ρ * e2Term (c ρ) else 0) ≤
        (∑ ρ : Restriction n, if Δ ρ then restrWeight p ρ * e2Term (a ρ) else 0) +
        (∑ ρ : Restriction n, if Δ ρ then restrWeight p ρ * e2Term (b ρ) else 0) +
        filterWeight p (fun ρ => Δ ρ ∧ a ρ = 1) * BD +
        filterWeight p (fun ρ => Δ ρ ∧ b ρ = 1) * BE := by linarith
    unfold E2Hole filterExpect filterProb
    have hdiv := div_le_div_of_nonneg_right hnum_le (le_of_lt hpos)
    have hrhs_eq :
        ((∑ ρ : Restriction n, if Δ ρ then restrWeight p ρ * e2Term (a ρ) else 0) +
         (∑ ρ : Restriction n, if Δ ρ then restrWeight p ρ * e2Term (b ρ) else 0) +
         filterWeight p (fun ρ => Δ ρ ∧ a ρ = 1) * BD +
         filterWeight p (fun ρ => Δ ρ ∧ b ρ = 1) * BE) / filterWeight p Δ =
        (∑ ρ : Restriction n, if Δ ρ then restrWeight p ρ * e2Term (a ρ) else 0) / filterWeight p Δ +
        (∑ ρ : Restriction n, if Δ ρ then restrWeight p ρ * e2Term (b ρ) else 0) / filterWeight p Δ +
        (filterWeight p (fun ρ => Δ ρ ∧ a ρ = 1) / filterWeight p Δ) * BD +
        (filterWeight p (fun ρ => Δ ρ ∧ b ρ = 1) / filterWeight p Δ) * BE := by ring
    have hcomb := hdiv.trans_eq hrhs_eq
    simpa only [filterWeight, a, b, c] using hcomb
  have hP1 : filterProb p Δ (fun ρ => a ρ = 1) ≤ 2 * q * Real.sqrt L₁ :=
    filterProb_minHoleLeafSize_eq_one_le (.inr C) hp0 hp1 hΔ hpos
  have hP2 : filterProb p Δ (fun ρ => b ρ = 1) ≤ 2 * q * Real.sqrt L₂ :=
    filterProb_minHoleLeafSize_eq_one_le h hp0 hp1 hΔ hpos
  have hEA := hC_ih Δ hΔ hpos
  have hEB := hh_ih Δ hΔ hpos
  have hBE_nn : 0 ≤ BE := by dsimp only [BE]; positivity
  have hD_prod : filterProb p Δ (fun ρ => a ρ = 1) * BD ≤ (2 * q * Real.sqrt L₁) * BD :=
    mul_le_mul_of_nonneg_right hP1 hBD_nn
  have hE_prod : filterProb p Δ (fun ρ => b ρ = 1) * BE ≤ (2 * q * Real.sqrt L₂) * BE :=
    mul_le_mul_of_nonneg_right hP2 hBE_nn
  have hL1_nn : 0 ≤ L₁ := Nat.cast_nonneg _
  have hL2_nn : 0 ≤ L₂ := Nat.cast_nonneg _
  have hamgm : 2 * (Real.sqrt L₁ * Real.sqrt L₂) ≤ L₁ + L₂ := by
    nlinarith [sq_nonneg (Real.sqrt L₁ - Real.sqrt L₂), Real.sq_sqrt hL1_nn, Real.sq_sqrt hL2_nn]
  have hs1_le : Real.sqrt L₁ ≤ Real.sqrt (L₁ + L₂) := Real.sqrt_le_sqrt (by linarith)
  have hs2_le : Real.sqrt L₂ ≤ Real.sqrt (L₁ + L₂) := Real.sqrt_le_sqrt (by linarith)
  have hsmall' : 2 * α * q * Real.sqrt (L₁ + L₂) ≤ 1 := by
    simpa [L₁, L₂, q, Nat.cast_add] using hsmall
  have hqL1 : 3 * α * (q * Real.sqrt L₁) ≤ 4 := by
    have : 2 * α * q * Real.sqrt L₁ ≤ 2 * α * q * Real.sqrt (L₁ + L₂) :=
      mul_le_mul_of_nonneg_left hs1_le (by positivity)
    linarith
  have hqL2 : 8 * α * (q * Real.sqrt L₂) ≤ 4 := by
    have : 2 * α * q * Real.sqrt L₂ ≤ 2 * α * q * Real.sqrt (L₁ + L₂) :=
      mul_le_mul_of_nonneg_left hs2_le (by positivity)
    linarith
  have htermD : (2 * q * Real.sqrt L₁) * BD ≤ 8 * q ^ 2 * (Real.sqrt L₁ * Real.sqrt L₂) + 4 * q ^ 2 * L₂ := by
    dsimp only [BD]
    have h1 : 3 * α * (q * Real.sqrt L₁) * (q ^ 2 * L₂) ≤ 4 * (q ^ 2 * L₂) :=
      mul_le_mul_of_nonneg_right hqL1 (by positivity)
    linarith
  have htermE : (2 * q * Real.sqrt L₂) * BE ≤ 24 * q ^ 2 * (Real.sqrt L₁ * Real.sqrt L₂) + 4 * q ^ 2 * L₁ := by
    dsimp only [BE]
    have h1 : 8 * α * (q * Real.sqrt L₂) * (q ^ 2 * L₁) ≤ 4 * (q ^ 2 * L₁) :=
      mul_le_mul_of_nonneg_right hqL2 (by positivity)
    linarith
  have hcross : 32 * q ^ 2 * (Real.sqrt L₁ * Real.sqrt L₂) ≤ 16 * q ^ 2 * (L₁ + L₂) := by
    have := mul_le_mul_of_nonneg_left hamgm (show 0 ≤ 16 * q ^ 2 by positivity)
    linarith
  have hcast_sum : ((C.leafSize + h.leafSize : Nat) : ℝ) = L₁ + L₂ := by
    simp [L₁, L₂, Nat.cast_add]
  rw [hcast_sum]; linarith

/-! ## Section 5: Balanced `2/3`-Centroid Decomposition and Small-Formula `E₂` Induction -/

/-- Recursive `2/3`-centroid recursion depth: `centDepth 0 = 0`, `centDepth 1 = 0`, and
`centDepth L = centDepth (2 * L / 3) + 1` for `L ≥ 2`. -/
def centDepth : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 =>
      have : 2 * (n + 2) / 3 < n + 2 := by omega
      centDepth (2 * (n + 2) / 3) + 1

/-- Unfolding equation for `centDepth` when `2 ≤ L`. -/
theorem centDepth_of_ge_two {L : Nat} (hL : 2 ≤ L) :
    centDepth L = centDepth (2 * L / 3) + 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hL
  rw [centDepth]

/-- `centDepth` is monotone. -/
theorem centDepth_mono : ∀ {a b : Nat}, a ≤ b → centDepth a ≤ centDepth b := by
  intro a b
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
      intro hab
      by_cases ha : a ≤ 1
      · have h0 : centDepth a = 0 := by
          match a, ha with
          | 0, _ => simp [centDepth]
          | 1, _ => simp [centDepth]
        rw [h0]; exact Nat.zero_le _
      · have ha2 : 2 ≤ a := by omega
        have hb2 : 2 ≤ b := by omega
        rw [centDepth_of_ge_two ha2, centDepth_of_ge_two hb2]
        have hstep : 2 * a / 3 ≤ 2 * b / 3 := by omega
        have hlt : 2 * b / 3 < b := by omega
        exact Nat.add_le_add_right (ih (2 * b / 3) hlt hstep) 1

/-- Logarithmic upper bound: `centDepth M ≤ 2 * Nat.log 2 M + 2` for every `M : Nat`. -/
theorem centDepth_le_log (M : Nat) : centDepth M ≤ 2 * Nat.log 2 M + 2 := by
  induction M using Nat.strong_induction_on with
  | h M ih =>
      by_cases hM : M ≤ 2
      · match M, hM with
        | 0, _ => simp [centDepth]
        | 1, _ => simp [centDepth]
        | 2, _ =>
            rw [centDepth_of_ge_two (by omega)]
            simp [centDepth]
      · have hM2 : 2 ≤ M := by omega
        have hM1 : 2 ≤ 2 * M / 3 := by omega
        rw [centDepth_of_ge_two hM2, centDepth_of_ge_two hM1]
        have hhalf : 2 * (2 * M / 3) / 3 ≤ M / 2 := by omega
        have hlt : M / 2 < M := by omega
        have hmono := centDepth_mono hhalf
        have hrec := ih (M / 2) hlt
        have hlog : Nat.log 2 (M / 2) + 1 = Nat.log 2 M := by
          have := Nat.log_div_base 2 M
          have hlog_pos : 1 ≤ Nat.log 2 M := Nat.le_log_of_pow_le (by decide) (by omega)
          omega
        omega

/-- **Balanced `2/3`-Centroid Split for `DMFormula`:**
Every constant-free `φ : DMFormula n` with `2 ≤ φ.leafSize` splits as `φ = C.plug u` with
`3 * C.leafSize ≤ 2 * φ.leafSize` and `3 * u.leafSize ≤ 2 * φ.leafSize`. -/
theorem dmFormula_centroid_split {n : Nat} (φ : DMFormula n) (hcf : φ.ConstFree)
    (h2 : 2 ≤ φ.leafSize) :
    ∃ (C : Context1 n) (u : DMFormula n),
      C.plug u = φ ∧ 3 * C.leafSize ≤ 2 * φ.leafSize ∧ 3 * u.leafSize ≤ 2 * φ.leafSize := by
  let L := φ.leafSize
  have hwalk : ∀ (u : DMFormula n) (C : Context1 n),
      u.ConstFree → C.plug u = φ → 3 * C.leafSize ≤ 2 * L →
      ∃ (C' : Context1 n) (u' : DMFormula n),
        C'.plug u' = φ ∧ 3 * C'.leafSize ≤ 2 * L ∧ 3 * u'.leafSize ≤ 2 * L := by
    intro u
    induction u with
    | const _ => intro _ hcf_u; exact False.elim hcf_u
    | lit i pos =>
        intro C _ hplug hC
        exact ⟨C, .lit i pos, hplug, hC, by simp [DMFormula.leafSize]; omega⟩
    | and a b iha ihb =>
        intro C hcf_ab hplug hC
        by_cases hu : 3 * (DMFormula.and a b).leafSize ≤ 2 * L
        · exact ⟨C, .and a b, hplug, hC, hu⟩
        · have htot : C.leafSize + a.leafSize + b.leafSize = L := by
            have := congrArg DMFormula.leafSize hplug
            simp only [Context1.leafSize_plug, DMFormula.leafSize] at this
            omega
          by_cases hab : b.leafSize ≤ a.leafSize
          · apply iha (C.comp (.andL .hole b)) hcf_ab.1
            · simpa [Context1.plug_comp, Context1.plug] using hplug
            · simp only [Context1.leafSize_comp, Context1.leafSize]
              simp only [DMFormula.leafSize] at hu; omega
          · apply ihb (C.comp (.andR a .hole)) hcf_ab.2
            · simpa [Context1.plug_comp, Context1.plug] using hplug
            · simp only [Context1.leafSize_comp, Context1.leafSize]
              simp only [DMFormula.leafSize] at hu; omega
    | or a b iha ihb =>
        intro C hcf_ab hplug hC
        by_cases hu : 3 * (DMFormula.or a b).leafSize ≤ 2 * L
        · exact ⟨C, .or a b, hplug, hC, hu⟩
        · have htot : C.leafSize + a.leafSize + b.leafSize = L := by
            have := congrArg DMFormula.leafSize hplug
            simp only [Context1.leafSize_plug, DMFormula.leafSize] at this
            omega
          by_cases hab : b.leafSize ≤ a.leafSize
          · apply iha (C.comp (.orL .hole b)) hcf_ab.1
            · simpa [Context1.plug_comp, Context1.plug] using hplug
            · simp only [Context1.leafSize_comp, Context1.leafSize]
              simp only [DMFormula.leafSize] at hu; omega
          · apply ihb (C.comp (.orR a .hole)) hcf_ab.2
            · simpa [Context1.plug_comp, Context1.plug] using hplug
            · simp only [Context1.leafSize_comp, Context1.leafSize]
              simp only [DMFormula.leafSize] at hu; omega
  exact hwalk φ .hole hcf rfl (by simp [Context1.leafSize])

/-- **Balanced `2/3`-Centroid Spine Split for `Context1`:**
Every 1-hole context `C` with `2 ≤ C.leafSize` splits either:
1. Into `C = top.comp bot` with both `top, bot` having `3 * leafSize ≤ 2 * C.leafSize`, OR
2. Into `top : Context1 n`, `isOr : Bool`, `off : DMFormula n`, `bot : Context1 n` such that
   `C.eval = (top.comp (opR off bot)).eval`, `top.leafSize + off.leafSize + bot.leafSize = C.leafSize`,
   `3 * top.leafSize ≤ 2 * C.leafSize`, and `3 * bot.leafSize ≤ 2 * C.leafSize`. -/
theorem context1_centroid_split {n : Nat} (C : Context1 n) (h2 : 2 ≤ C.leafSize) :
    (∃ top bot : Context1 n,
      (∀ x z, C.eval x z = (top.comp bot).eval x z) ∧
      top.leafSize + bot.leafSize = C.leafSize ∧
      3 * top.leafSize ≤ 2 * C.leafSize ∧ 3 * bot.leafSize ≤ 2 * C.leafSize) ∨
    (∃ (top : Context1 n) (isOr : Bool) (off : DMFormula n) (bot : Context1 n),
      (∀ x z, C.eval x z =
        (top.comp (if isOr then .orR off bot else .andR off bot)).eval x z) ∧
      top.leafSize + off.leafSize + bot.leafSize = C.leafSize ∧
      3 * top.leafSize ≤ 2 * C.leafSize ∧ 3 * bot.leafSize ≤ 2 * C.leafSize) := by
  let L := C.leafSize
  let Res : Prop :=
    (∃ t b : Context1 n,
      (∀ x z, C.eval x z = (t.comp b).eval x z) ∧
      t.leafSize + b.leafSize = L ∧ 3 * t.leafSize ≤ 2 * L ∧ 3 * b.leafSize ≤ 2 * L) ∨
    (∃ (t : Context1 n) (isOr : Bool) (off : DMFormula n) (b : Context1 n),
      (∀ x z, C.eval x z =
        (t.comp (if isOr then .orR off b else .andR off b)).eval x z) ∧
      t.leafSize + off.leafSize + b.leafSize = L ∧
      3 * t.leafSize ≤ 2 * L ∧ 3 * b.leafSize ≤ 2 * L)
  have hwalk : ∀ (cur top : Context1 n),
      (∀ x z, C.eval x z = (top.comp cur).eval x z) →
      top.leafSize + cur.leafSize = L →
      3 * top.leafSize ≤ 2 * L → Res := by
    intro cur
    have hstep_branch : ∀ (cur' c : Context1 n) (off : DMFormula n) (isOr : Bool)
        (mkStep : Context1 n) (top : Context1 n),
        (∀ x z, C.eval x z = (top.comp cur').eval x z) →
        top.leafSize + cur'.leafSize = L →
        3 * top.leafSize ≤ 2 * L →
        cur'.leafSize = c.leafSize + off.leafSize →
        mkStep.leafSize = off.leafSize →
        (∀ x z, cur'.eval x z = (if isOr then (off.eval x || c.eval x z) else (off.eval x && c.eval x z))) →
        (∀ x z, (mkStep.comp c).eval x z = cur'.eval x z) →
        (∀ t : Context1 n, (∀ x z, C.eval x z = (t.comp c).eval x z) →
          t.leafSize + c.leafSize = L → 3 * t.leafSize ≤ 2 * L → Res) →
        Res := by
      intro cur' c off isOr mkStep top hev hsz htop hcsz hmsz hcur_ev hmk_ev ihc
      by_cases hcur : 3 * cur'.leafSize ≤ 2 * L
      · exact Or.inl ⟨top, cur', hev, hsz, htop, hcur⟩
      · by_cases hstep : 3 * (top.leafSize + off.leafSize) ≤ 2 * L
        · apply ihc (top.comp mkStep)
          · intro x z
            rw [hev x z, Context1.eval_comp, Context1.eval_comp, Context1.eval_comp]
            have h1 := hmk_ev x z
            rw [Context1.eval_comp] at h1
            rw [h1]
          · simp only [Context1.leafSize_comp, hmsz]; omega
          · simp only [Context1.leafSize_comp, hmsz]; exact hstep
        · refine Or.inr ⟨top, isOr, off, c, ?_, by omega, htop, by omega⟩
          intro x z; rw [hev x z, Context1.eval_comp, Context1.eval_comp, hcur_ev]
          cases isOr <;> simp [Context1.eval]
    induction cur with
    | hole =>
        intro top hev hsz htop
        exact Or.inl ⟨top, .hole, hev, hsz, htop, by simp [Context1.leafSize]⟩
    | andL c r ih =>
        intro top hev hsz htop
        exact hstep_branch (.andL c r) c r false (.andL .hole r) top hev hsz htop
          rfl (by simp [Context1.leafSize])
          (fun x z => by simp [Context1.eval, Bool.and_comm])
          (fun x z => by simp [Context1.eval]) ih
    | andR l c ih =>
        intro top hev hsz htop
        exact hstep_branch (.andR l c) c l false (.andR l .hole) top hev hsz htop
          (by simp [Context1.leafSize]; omega) (by simp [Context1.leafSize])
          (fun x z => rfl) (fun x z => by simp [Context1.eval]) ih
    | orL c r ih =>
        intro top hev hsz htop
        exact hstep_branch (.orL c r) c r true (.orL .hole r) top hev hsz htop
          rfl (by simp [Context1.leafSize])
          (fun x z => by simp [Context1.eval, Bool.or_comm])
          (fun x z => by simp [Context1.eval]) ih
    | orR l c ih =>
        intro top hev hsz htop
        exact hstep_branch (.orR l c) c l true (.orR l .hole) top hev hsz htop
          (by simp [Context1.leafSize]; omega) (by simp [Context1.leafSize])
          (fun x z => rfl) (fun x z => by simp [Context1.eval]) ih
  exact hwalk C .hole (fun _ _ => rfl) (by simp [Context1.leafSize, L]) (by simp [Context1.leafSize])

/-- Syntactic restriction of a 1-hole context by `ρ`. -/
def restrictContext1 {n : Nat} : Context1 n → Restriction n → Context1 n
  | .hole, _ => .hole
  | .andL c r, ρ => .andL (restrictContext1 c ρ) (restrictForm r ρ)
  | .andR l c, ρ => .andR (restrictForm l ρ) (restrictContext1 c ρ)
  | .orL c r, ρ => .orL (restrictContext1 c ρ) (restrictForm r ρ)
  | .orR l c, ρ => .orR (restrictForm l ρ) (restrictContext1 c ρ)

/-- `restrictContext1` computes `restrictHole`. -/
theorem eval_restrictContext1 {n : Nat} (C : Context1 n) (ρ : Restriction n)
    (x : Fin n → Bool) (z : Bool) :
    (restrictContext1 C ρ).eval x z = restrictHole C.eval ρ x z := by
  induction C with
  | hole => rfl
  | andL c r ih => simp [restrictContext1, Context1.eval, restrictHole, ih, eval_restrictForm, restrictEval]
  | andR l c ih => simp [restrictContext1, Context1.eval, restrictHole, ih, eval_restrictForm, restrictEval]
  | orL c r ih => simp [restrictContext1, Context1.eval, restrictHole, ih, eval_restrictForm, restrictEval]
  | orR l c ih => simp [restrictContext1, Context1.eval, restrictHole, ih, eval_restrictForm, restrictEval]

/-- `restrictContext1` never increases `leafSize`. -/
theorem leafSize_restrictContext1_le {n : Nat} (C : Context1 n) (ρ : Restriction n) :
    (restrictContext1 C ρ).leafSize ≤ C.leafSize := by
  induction C with
  | hole => exact Nat.le_refl 0
  | andL c r ih =>
      simp only [restrictContext1, Context1.leafSize]
      exact Nat.add_le_add ih (leafSize_restrictForm_le r ρ)
  | andR l c ih =>
      simp only [restrictContext1, Context1.leafSize]
      exact Nat.add_le_add (leafSize_restrictForm_le l ρ) ih
  | orL c r ih =>
      simp only [restrictContext1, Context1.leafSize]
      exact Nat.add_le_add ih (leafSize_restrictForm_le r ρ)
  | orR l c ih =>
      simp only [restrictContext1, Context1.leafSize]
      exact Nat.add_le_add (leafSize_restrictForm_le l ρ) ih

/-- **Small-Formula `E₂` Induction Bound:**
If `120 · (centDepth M + 1) · (p / (1 - p)) · √M ≤ 1` (`p ∈ (0, 1)`), then for EVERY
`h : HoleForm n` with `h.leafSize ≤ M` and EVERY non-empty filter `Δ`:
`E2Hole p Δ h.eval ≤ 60 · (centDepth h.leafSize + 1) · (p / (1 - p))² · h.leafSize`. -/
theorem hastad_small_formula_E2_bound {n M : Nat} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hM : 120 * ((centDepth M : ℝ) + 1) * (p / (1 - p)) * Real.sqrt (M : ℝ) ≤ 1) :
    ∀ (L : Nat), L ≤ M → ∀ (h : HoleForm n), h.leafSize = L →
      ∀ (Δ : Restriction n → Prop) [DecidablePred Δ], IsFilter Δ → 0 < filterWeight p Δ →
      E2Hole p Δ h.eval ≤
        60 * ((centDepth L : ℝ) + 1) * (p / (1 - p)) ^ 2 * (L : ℝ) := by
  intro L
  induction L using Nat.strong_induction_on with
  | h L ih =>
      intro hLM h hsz Δ _ hΔ hpos
      set q : ℝ := p / (1 - p)
      have hq_nn : 0 ≤ q := div_nonneg (le_of_lt hp0) (by linarith)
      by_cases hL1 : L ≤ 1
      · have h0 : E2Hole p Δ h.eval = 0 := by
          unfold E2Hole filterExpect
          have hnum : (∑ ρ : Restriction n,
              if Δ ρ then restrWeight p ρ * e2Term (minHoleLeafSize (restrictHole h.eval ρ)) else 0) = 0 := by
            apply Finset.sum_eq_zero; intro ρ _
            split_ifs
            · have hle : minHoleLeafSize (restrictHole h.eval ρ) ≤ 1 := by
                have h1 : minHoleLeafSize (restrictHole h.eval ρ) ≤ h.leafSize := by
                  cases h with
                  | inl φ =>
                      have hcz : minHoleLeafSize (restrictHole (HoleForm.inl φ).eval ρ) =
                          minLeafSize (restrictEval φ.eval ρ) :=
                        minHoleLeafSize_constZ (restrictEval φ.eval ρ)
                      rw [hcz]
                      exact Nat.le_trans
                        (minLeafSize_le_leafSize (fun x => eval_restrictForm φ ρ x))
                        (leafSize_restrictForm_le φ ρ)
                  | inr C =>
                      exact Nat.le_trans
                        (minHoleLeafSize_le (h := .inr (restrictContext1 C ρ))
                          (eval_restrictContext1 C ρ))
                        (leafSize_restrictContext1_le C ρ)
                omega
              have he2 : e2Term (minHoleLeafSize (restrictHole h.eval ρ)) = 0 := by
                unfold e2Term; split_ifs <;> [omega; rfl]
              rw [he2, mul_zero]
            · rfl
          rw [hnum, zero_div]
        rw [h0]; positivity
      · have hL2 : 2 ≤ L := by omega
        have hD_eq : centDepth L = centDepth (2 * L / 3) + 1 := centDepth_of_ge_two hL2
        have hD_le_M : (centDepth L : ℝ) ≤ (centDepth M : ℝ) := by
          exact_mod_cast centDepth_mono hLM
        set α : ℝ := 60 * ((centDepth (2 * L / 3) : ℝ) + 1)
        have hα_eq : α = 60 * (centDepth L : ℝ) := by
          dsimp only [α]; rw [hD_eq]; push_cast; ring
        have hα_nn : 0 ≤ α := by dsimp only [α]; positivity
        have hih_small : ∀ (h' : HoleForm n), h'.leafSize ≤ 2 * L / 3 →
            ∀ (Δ' : Restriction n → Prop) [DecidablePred Δ'],
            IsFilter Δ' → 0 < filterWeight p Δ' →
            E2Hole p Δ' h'.eval ≤ α * q ^ 2 * (h'.leafSize : ℝ) := by
          intro h' hh' Δ' _ hΔ' hpos'
          have hlt : h'.leafSize < L := by omega
          have hstep := ih h'.leafSize hlt (by omega) h' rfl Δ' hΔ' hpos'
          have hcm : (centDepth h'.leafSize : ℝ) ≤ (centDepth (2 * L / 3) : ℝ) := by
            exact_mod_cast centDepth_mono hh'
          have hcoef : 60 * ((centDepth h'.leafSize : ℝ) + 1) ≤ α := by
            dsimp only [α]; linarith
          calc E2Hole p Δ' h'.eval
              ≤ 60 * ((centDepth h'.leafSize : ℝ) + 1) * q ^ 2 * (h'.leafSize : ℝ) := hstep
            _ ≤ α * q ^ 2 * (h'.leafSize : ℝ) := by
                apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
                exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg q)
        have hsmall_step : ∀ {c : ℝ} {K : Nat}, c ≤ 40 → K ≤ M →
            2 * (α + c) * q * Real.sqrt (K : ℝ) ≤ 1 := by
          intro c K hc hKM
          have h1 : 2 * (α + c) ≤ 120 * ((centDepth M : ℝ) + 1) := by
            rw [hα_eq]; linarith
          have h2 : Real.sqrt (K : ℝ) ≤ Real.sqrt (M : ℝ) :=
            Real.sqrt_le_sqrt (by exact_mod_cast hKM)
          calc 2 * (α + c) * q * Real.sqrt (K : ℝ)
              ≤ (120 * ((centDepth M : ℝ) + 1)) * q * Real.sqrt (M : ℝ) := by
                have h3 : 2 * (α + c) * q ≤ 120 * ((centDepth M : ℝ) + 1) * q :=
                  mul_le_mul_of_nonneg_right h1 hq_nn
                exact mul_le_mul h3 h2 (Real.sqrt_nonneg _) (by positivity)
            _ ≤ 1 := hM
        have hdm_bound : ∀ (ψ : DMFormula n), ψ.leafSize ≤ L →
            ∀ (Δ' : Restriction n → Prop) [DecidablePred Δ'],
            IsFilter Δ' → 0 < filterWeight p Δ' →
            E2Hole p Δ' (HoleForm.inl ψ).eval ≤ (α + 20) * q ^ 2 * (ψ.leafSize : ℝ) := by
          intro ψ hψL Δ' _ hΔ' hpos'
          let ψ' := ψ.simplifyConst
          have hev : ∀ x z, (HoleForm.inl ψ).eval x z = (HoleForm.inl ψ').eval x z := fun x _ => by
            simp [HoleForm.eval, ψ']
          rw [E2Hole_congr p Δ' hev]
          have hψ'_le : ψ'.leafSize ≤ ψ.leafSize := DMFormula.leafSize_simplifyConst_le ψ
          by_cases hsmallψ : ψ'.leafSize ≤ 2 * L / 3
          · have h1 := hih_small (.inl ψ') hsmallψ Δ' hΔ' hpos'
            have hleR : (ψ'.leafSize : ℝ) ≤ (ψ.leafSize : ℝ) := by exact_mod_cast hψ'_le
            have h2 : α * q ^ 2 * (ψ'.leafSize : ℝ) ≤ (α + 20) * q ^ 2 * (ψ.leafSize : ℝ) :=
              mul_le_mul (by nlinarith [sq_nonneg q]) hleR (Nat.cast_nonneg _) (by positivity)
            exact le_trans h1 h2
          · have h2ψ : 2 ≤ ψ'.leafSize := by omega
            have hcfψ : ψ'.ConstFree := by
              rcases DMFormula.simplifyConst_const_or_constFree ψ with ⟨b, hb⟩ | hcf
              · have : ψ'.leafSize = 0 := by simp [ψ', hb, DMFormula.leafSize]
                omega
              · exact hcf
            obtain ⟨C', u', hplug, hC'le, hu'le⟩ := dmFormula_centroid_split ψ' hcfψ h2ψ
            have hsum_sz : C'.leafSize + u'.leafSize = ψ'.leafSize := by
              have := congrArg DMFormula.leafSize hplug
              simpa [Context1.leafSize_plug] using this
            have hplug_ev : ∀ x z, (HoleForm.inl ψ').eval x z =
                (HoleForm.plugC C' (.inl u')).eval x z := fun x _ => by
              simp [HoleForm.eval, HoleForm.plugC, hplug]
            rw [E2Hole_congr p Δ' hplug_ev]
            have hsm0 : 2 * α * q * Real.sqrt ((C'.leafSize + (HoleForm.inl u').leafSize : Nat) : ℝ) ≤ 1 := by
              simpa [HoleForm.leafSize, add_zero] using
                hsmall_step (c := 0) (K := C'.leafSize + u'.leafSize) (by norm_num) (by omega)
            have hstep := E2Hole_plugC_le C' (.inl u') hp0 hp1 hα_nn hsm0
              (fun Δ'' _ hΔ'' hpos'' =>
                hih_small (.inr C') (by simp [HoleForm.leafSize]; omega) Δ'' hΔ'' hpos'')
              (fun Δ'' _ hΔ'' hpos'' =>
                hih_small (.inl u') (by simp [HoleForm.leafSize]; omega) Δ'' hΔ'' hpos'')
              hΔ' hpos'
            have hleR : ((C'.leafSize + (HoleForm.inl u').leafSize : Nat) : ℝ) ≤ (ψ.leafSize : ℝ) := by
              simp only [HoleForm.leafSize]
              exact_mod_cast (by omega : C'.leafSize + u'.leafSize ≤ ψ.leafSize)
            exact le_trans hstep (mul_le_mul_of_nonneg_left hleR (by positivity))
        cases h with
        | inl φ =>
            simp only [HoleForm.leafSize] at hsz
            have h1 := hdm_bound φ (le_of_eq hsz) Δ hΔ hpos
            have hsz' : (φ.leafSize : ℝ) = (L : ℝ) := by exact_mod_cast hsz
            rw [hsz'] at h1
            have hcoef : α + 20 ≤ 60 * ((centDepth L : ℝ) + 1) := by rw [hα_eq]; linarith
            calc E2Hole p Δ (HoleForm.inl φ).eval
                ≤ (α + 20) * q ^ 2 * (L : ℝ) := h1
              _ ≤ 60 * ((centDepth L : ℝ) + 1) * q ^ 2 * (L : ℝ) := by
                  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
                  exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg q)
        | inr C =>
            simp only [HoleForm.leafSize] at hsz
            have hC2 : 2 ≤ C.leafSize := by omega
            rcases context1_centroid_split C hC2 with
              ⟨top, bot, hev, hsum, htop, hbot⟩ | ⟨top, isOr, off, bot, hev, hsum, htop, hbot⟩
            · have hev' : ∀ x z, (HoleForm.inr C).eval x z = (HoleForm.plugC top (.inr bot)).eval x z :=
                fun x z => by simpa [HoleForm.eval, HoleForm.plugC] using hev x z
              rw [E2Hole_congr p Δ hev']
              have hsm0 : 2 * α * q * Real.sqrt ((top.leafSize + (HoleForm.inr bot).leafSize : Nat) : ℝ) ≤ 1 := by
                simpa [HoleForm.leafSize, add_zero] using
                  hsmall_step (c := 0) (K := top.leafSize + bot.leafSize) (by norm_num) (by omega)
              have hstep := E2Hole_plugC_le top (.inr bot) hp0 hp1 hα_nn hsm0
                (fun Δ' _ hΔ' hpos' =>
                  hih_small (.inr top) (by simp [HoleForm.leafSize]; omega) Δ' hΔ' hpos')
                (fun Δ' _ hΔ' hpos' =>
                  hih_small (.inr bot) (by simp [HoleForm.leafSize]; omega) Δ' hΔ' hpos')
                hΔ hpos
              have hsumR : ((top.leafSize + (HoleForm.inr bot).leafSize : Nat) : ℝ) = (L : ℝ) := by
                simp only [HoleForm.leafSize]; exact_mod_cast (hsum.trans hsz)
              rw [hsumR] at hstep
              have hcoef : α + 20 ≤ 60 * ((centDepth L : ℝ) + 1) := by rw [hα_eq]; linarith
              calc E2Hole p Δ (HoleForm.plugC top (.inr bot)).eval
                  ≤ (α + 20) * q ^ 2 * (L : ℝ) := hstep
                _ ≤ 60 * ((centDepth L : ℝ) + 1) * q ^ 2 * (L : ℝ) := by
                    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
                    exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg q)
            · let opHole : Context1 n := if isOr then .orR off .hole else .andR off .hole
              let inner : Context1 n := if isOr then .orR off bot else .andR off bot
              have hop_sz : opHole.leafSize = off.leafSize := by
                cases isOr <;> simp [opHole, Context1.leafSize]
              have hinner_sz : inner.leafSize = off.leafSize + bot.leafSize := by
                cases isOr <;> simp [inner, Context1.leafSize]
              have hinner_eq : ∀ x z, inner.eval x z = (HoleForm.plugC opHole (.inr bot)).eval x z := by
                intro x z; rw [HoleForm.eval_plugC]; cases isOr <;> simp [inner, opHole, HoleForm.eval, Context1.eval]
              have hop_bound : ∀ (Δ' : Restriction n → Prop) [DecidablePred Δ'],
                  IsFilter Δ' → 0 < filterWeight p Δ' →
                  E2Hole p Δ' opHole.eval ≤ (α + 20) * q ^ 2 * (opHole.leafSize : ℝ) := by
                intro Δ' _ hΔ' hpos'
                rw [hop_sz]
                have hdm := hdm_bound off (by omega) Δ' hΔ' hpos'
                cases isOr
                · exact le_trans (E2Hole_andR_hole_le (le_of_lt hp0) (le_of_lt hp1) Δ' off) hdm
                · exact le_trans (E2Hole_orR_hole_le (le_of_lt hp0) (le_of_lt hp1) Δ' off) hdm
              have hinner_bound : ∀ (Δ' : Restriction n → Prop) [DecidablePred Δ'],
                  IsFilter Δ' → 0 < filterWeight p Δ' →
                  E2Hole p Δ' inner.eval ≤ (α + 40) * q ^ 2 * (inner.leafSize : ℝ) := by
                intro Δ' _ hΔ' hpos'
                rw [E2Hole_congr p Δ' hinner_eq]
                have hstep := E2Hole_plugC_le opHole (.inr bot) hp0 hp1 (by linarith)
                  (by simpa [HoleForm.leafSize] using
                    hsmall_step (c := 20) (K := opHole.leafSize + bot.leafSize) (by norm_num) (by omega))
                  hop_bound
                  (fun Δ'' _ hΔ'' hpos'' => by
                    have h1 := hih_small (.inr bot) (by simp [HoleForm.leafSize]; omega) Δ'' hΔ'' hpos''
                    have h2 : α * q ^ 2 * (bot.leafSize : ℝ) ≤ (α + 20) * q ^ 2 * (bot.leafSize : ℝ) := by
                      nlinarith [sq_nonneg q, Nat.cast_nonneg (α := ℝ) bot.leafSize]
                    exact le_trans h1 h2)
                  hΔ' hpos'
                have hsz1 : ((opHole.leafSize + (HoleForm.inr bot).leafSize : Nat) : ℝ) = (inner.leafSize : ℝ) := by
                  simp only [HoleForm.leafSize]
                  exact_mod_cast (by omega : opHole.leafSize + bot.leafSize = inner.leafSize)
                rw [hsz1] at hstep
                have hcoef : (α + 20 + 20) * q ^ 2 * (inner.leafSize : ℝ) =
                    (α + 40) * q ^ 2 * (inner.leafSize : ℝ) := by ring
                linarith
              have hev' : ∀ x z, (HoleForm.inr C).eval x z = (HoleForm.plugC top (.inr inner)).eval x z :=
                fun x z => by simpa [HoleForm.eval, HoleForm.plugC, inner] using hev x z
              rw [E2Hole_congr p Δ hev']
              have hfinal := E2Hole_plugC_le top (.inr inner) hp0 hp1 (by linarith)
                (by simpa [HoleForm.leafSize] using
                  hsmall_step (c := 40) (K := top.leafSize + inner.leafSize) (by norm_num) (by omega))
                (fun Δ' _ hΔ' hpos' => by
                  have h1 := hih_small (.inr top) (by simp [HoleForm.leafSize]; omega) Δ' hΔ' hpos'
                  have h2 : α * q ^ 2 * (top.leafSize : ℝ) ≤ (α + 40) * q ^ 2 * (top.leafSize : ℝ) := by
                    nlinarith [sq_nonneg q, Nat.cast_nonneg (α := ℝ) top.leafSize]
                  exact le_trans h1 h2)
                hinner_bound
                hΔ hpos
              have hsz2 : ((top.leafSize + (HoleForm.inr inner).leafSize : Nat) : ℝ) = (L : ℝ) := by
                simp only [HoleForm.leafSize]
                exact_mod_cast (by omega : top.leafSize + inner.leafSize = L)
              rw [hsz2] at hfinal
              have hcoef : (α + 40 + 20) * q ^ 2 * (L : ℝ) =
                  60 * ((centDepth L : ℝ) + 1) * q ^ 2 * (L : ℝ) := by rw [hα_eq]; ring
              linarith

/-- Corollary for small formulas: if `ψ.leafSize ≤ M` and
`120 · (centDepth M + 1) · (p / (1 - p)) · √M ≤ 1`, then `𝔼_{R_p}[L*(ψ|_ρ)] ≤ 1`. -/
theorem hastad_small_formula_expect_le {n M : Nat} (ψ : DMFormula n) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hψ : ψ.leafSize ≤ M)
    (hM : 120 * ((centDepth M : ℝ) + 1) * (p / (1 - p)) * Real.sqrt (M : ℝ) ≤ 1) :
    restrExpect p (fun ρ => (minLeafSize (restrictEval ψ.eval ρ) : ℝ)) ≤ 1 := by
  classical
  set q : ℝ := p / (1 - p)
  have hq_nn : 0 ≤ q := div_nonneg (le_of_lt hp0) (by linarith)
  have hpw : ∀ ρ : Restriction n,
      (minLeafSize (restrictEval ψ.eval ρ) : ℝ) ≤
        (if minLeafSize (restrictEval ψ.eval ρ) = 1 then (1 : ℝ) else 0) +
        e2Term (minHoleLeafSize (restrictHole (HoleForm.inl ψ).eval ρ)) := by
    intro ρ
    have heq : minHoleLeafSize (restrictHole (HoleForm.inl ψ).eval ρ) =
        minLeafSize (restrictEval ψ.eval ρ) := minHoleLeafSize_constZ (restrictEval ψ.eval ρ)
    rw [heq]
    set k := minLeafSize (restrictEval ψ.eval ρ)
    unfold e2Term
    by_cases hk0 : k = 0
    · simp [hk0]
    · by_cases hk1 : k = 1
      · simp [hk1]
      · have hk2 : 2 ≤ k := by omega
        simp [hk1, hk2]
  have hle1 : restrExpect p (fun ρ => (minLeafSize (restrictEval ψ.eval ρ) : ℝ)) ≤
      filterProb p (fun _ => True) (fun ρ => minLeafSize (restrictEval ψ.eval ρ) = 1) +
      E2Hole p (fun _ => True) (HoleForm.inl ψ).eval := by
    rw [← filterExpect_univ]
    have hm := filterExpect_mono (le_of_lt hp0) (le_of_lt hp1) (Δ := fun _ => True)
      (fun ρ _ => hpw ρ)
    rw [filterExpect_add] at hm
    have hprob : filterExpect p (fun _ : Restriction n => True)
        (fun ρ => if minLeafSize (restrictEval ψ.eval ρ) = 1 then (1 : ℝ) else 0) =
        filterProb p (fun _ => True) (fun ρ => minLeafSize (restrictEval ψ.eval ρ) = 1) := by
      unfold filterExpect filterProb
      congr 1; apply Finset.sum_congr rfl; intro ρ _
      by_cases h1 : minLeafSize (restrictEval ψ.eval ρ) = 1 <;> simp [h1]
    simpa [E2Hole, hprob] using hm
  have hP := filterProb_minLeafSize_eq_one_le ψ.eval hp0 hp1 isFilter_univ (by rw [filterWeight_univ]; norm_num)
  have hE := hastad_small_formula_E2_bound hp0 hp1 hM ψ.leafSize hψ (.inl ψ) rfl
    (fun _ => True) isFilter_univ (by rw [filterWeight_univ]; norm_num)
  have hL_le_M : (minLeafSize ψ.eval : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast Nat.le_trans (minLeafSize_le_leafSize (fun _ => rfl)) hψ
  have hψ_le_M : (ψ.leafSize : ℝ) ≤ (M : ℝ) := by exact_mod_cast hψ
  have hD_le : (centDepth ψ.leafSize : ℝ) ≤ (centDepth M : ℝ) := by
    exact_mod_cast centDepth_mono hψ
  have hqM : q * Real.sqrt (M : ℝ) ≤ 1 / 120 := by
    have hD1 : (1 : ℝ) ≤ (centDepth M : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (centDepth M)]
    have h1 : 120 * (q * Real.sqrt (M : ℝ)) ≤ 120 * ((centDepth M : ℝ) + 1) * q * Real.sqrt (M : ℝ) := by
      nlinarith [mul_nonneg hq_nn (Real.sqrt_nonneg (M : ℝ))]
    linarith
  have hP' : filterProb p (fun _ => True) (fun ρ => minLeafSize (restrictEval ψ.eval ρ) = 1) ≤ 1 / 120 := by
    have hs : Real.sqrt (minLeafSize ψ.eval : ℝ) ≤ Real.sqrt (M : ℝ) := Real.sqrt_le_sqrt hL_le_M
    have hmul : q * Real.sqrt (minLeafSize ψ.eval : ℝ) ≤ q * Real.sqrt (M : ℝ) :=
      mul_le_mul_of_nonneg_left hs hq_nn
    linarith
  have hE' : E2Hole p (fun _ => True) (HoleForm.inl ψ).eval ≤ 1 / 2 := by
    have h1 : 60 * ((centDepth ψ.leafSize : ℝ) + 1) * q ^ 2 * (ψ.leafSize : ℝ) ≤
        60 * ((centDepth M : ℝ) + 1) * q ^ 2 * (M : ℝ) := by
      have ha : 60 * ((centDepth ψ.leafSize : ℝ) + 1) * q ^ 2 ≤
          60 * ((centDepth M : ℝ) + 1) * q ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg q); linarith
      exact mul_le_mul ha hψ_le_M (Nat.cast_nonneg _) (by positivity)
    have hsqM : (M : ℝ) = (Real.sqrt (M : ℝ)) ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg M)).symm
    have hfac : 60 * ((centDepth M : ℝ) + 1) * q ^ 2 * (M : ℝ) =
        (1 / 2) * (120 * ((centDepth M : ℝ) + 1) * q * Real.sqrt (M : ℝ)) * (q * Real.sqrt (M : ℝ)) := by
      conv_lhs => rw [hsqM]
      ring
    have hprod : (1 / 2) * (120 * ((centDepth M : ℝ) + 1) * q * Real.sqrt (M : ℝ)) *
        (q * Real.sqrt (M : ℝ)) ≤ (1 / 2) * 1 * (1 / 120) := by
      have ha : 0 ≤ 120 * ((centDepth M : ℝ) + 1) * q * Real.sqrt (M : ℝ) := by positivity
      have hb : 0 ≤ q * Real.sqrt (M : ℝ) := mul_nonneg hq_nn (Real.sqrt_nonneg _)
      nlinarith
    linarith
  linarith

/-! ## Section 6: Tree-Chunk Decomposition and Håstad's Main Quadratic Shrinkage Theorem -/

/-- **Tree-Chunk Decomposition Lemma:**
For every De Morgan formula `φ : DMFormula n` and chunk threshold `M ≥ 2`, there exists a list
`pieces : List (DMFormula n)` such that:
1. Every chunk has `ψ.leafSize ≤ M`,
2. For every restriction `ρ`, `L*(φ|_ρ) ≤ ∑_{ψ ∈ pieces} L*(ψ|_ρ)`,
3. `M · pieces.length ≤ 8 · φ.leafSize + M`. -/
theorem formula_chunk_decomp {n : Nat} (φ : DMFormula n) {M : Nat} (hM : 2 ≤ M) :
    ∃ pieces : List (DMFormula n),
      (∀ ψ ∈ pieces, ψ.leafSize ≤ M) ∧
      (∀ ρ : Restriction n,
        minLeafSize (restrictEval φ.eval ρ) ≤
          (pieces.map (fun ψ => minLeafSize (restrictEval ψ.eval ρ))).sum) ∧
      M * pieces.length ≤ 8 * φ.leafSize + M := by
  let Inv (C : Context1 n) (cur : DMFormula n) : Prop :=
    ∃ pieces : List (DMFormula n),
      (∀ ψ ∈ pieces, ψ.leafSize ≤ M) ∧
      (∀ ρ : Restriction n,
        minLeafSize (restrictEval (C.plug cur).eval ρ) ≤
          (pieces.map (fun ψ => minLeafSize (restrictEval ψ.eval ρ))).sum) ∧
      (if C.leafSize + cur.leafSize ≤ M then pieces.length ≤ 1
       else M * pieces.length + 2 * M ≤ 8 * (C.leafSize + cur.leafSize))
  -- Shared binary-gate step for both `.and` and `.or`.
  have hbin : ∀ (isOr : Bool) (a b : DMFormula n),
      (∀ C : Context1 n, C.leafSize ≤ M → Inv C a) →
      (∀ C : Context1 n, C.leafSize ≤ M → Inv C b) →
      ∀ C : Context1 n, C.leafSize ≤ M → Inv C (if isOr then .or a b else .and a b) := by
    intro isOr a b iha ihb C hC
    let cur : DMFormula n := if isOr then .or a b else .and a b
    have hcur_sz : cur.leafSize = a.leafSize + b.leafSize := by
      cases isOr <;> rfl
    have hcur_sub : ∀ ρ : Restriction n,
        minLeafSize (restrictEval cur.eval ρ) ≤
          minLeafSize (restrictEval a.eval ρ) + minLeafSize (restrictEval b.eval ρ) := by
      intro ρ; cases isOr
      · exact minLeafSize_and_le (restrictEval a.eval ρ) (restrictEval b.eval ρ)
      · exact minLeafSize_or_le (restrictEval a.eval ρ) (restrictEval b.eval ρ)
    let mkL : DMFormula n → Context1 n := fun r => if isOr then .orL .hole r else .andL .hole r
    let mkR : DMFormula n → Context1 n := fun l => if isOr then .orR l .hole else .andR l .hole
    have hmkL_sz : ∀ r, (mkL r).leafSize = r.leafSize := fun r => by
      cases isOr <;> simp [mkL, Context1.leafSize]
    have hmkR_sz : ∀ l, (mkR l).leafSize = l.leafSize := fun l => by
      cases isOr <;> simp [mkR, Context1.leafSize]
    have hmkL_plug : (C.comp (mkL b)).plug a = C.plug cur := by
      cases isOr <;> simp [mkL, cur, Context1.plug]
    have hmkR_plug : (C.comp (mkR a)).plug b = C.plug cur := by
      cases isOr <;> simp [mkR, cur, Context1.plug]
    -- Helper: lift a single heavy child `x` (`M < x.leafSize`) and light sibling `y` (`y.leafSize ≤ M`).
    have hheavy_one : ∀ (x y : DMFormula n) (mkS : DMFormula n → Context1 n),
        (∀ C', C'.leafSize ≤ M → Inv C' x) →
        M < x.leafSize → y.leafSize ≤ M →
        x.leafSize + y.leafSize = cur.leafSize →
        (mkS y).leafSize = y.leafSize →
        (C.comp (mkS y)).plug x = C.plug cur →
        (∀ ρ, minLeafSize (restrictEval cur.eval ρ) ≤
          minLeafSize (restrictEval x.eval ρ) + minLeafSize (restrictEval y.eval ρ)) →
        ¬(C.leafSize + cur.leafSize ≤ M) →
        Inv C cur := by
      intro x y mkS ihx hxM hyM hxy hmk_sz hmk_plug hxy_sub hnsum
      by_cases hCy : C.leafSize + y.leafSize ≤ M
      · obtain ⟨p, hp_sz, hp_ev, hp_len⟩ := ihx (C.comp (mkS y))
          (by rw [Context1.leafSize_comp, hmk_sz]; exact hCy)
        simp only [Context1.leafSize_comp, hmk_sz] at hp_len
        have hne : ¬(C.leafSize + y.leafSize + x.leafSize ≤ M) := by omega
        simp only [hne, ↓reduceIte] at hp_len
        refine ⟨p, hp_sz, fun ρ => by have := hp_ev ρ; rwa [hmk_plug] at this, ?_⟩
        simp only [hnsum, ↓reduceIte]; omega
      · obtain ⟨px, hpx_sz, hpx_ev, hpx_len⟩ := ihx .hole (by simp [Context1.leafSize])
        simp only [Context1.leafSize, zero_add] at hpx_len
        have hnx : ¬(x.leafSize ≤ M) := by omega
        simp only [hnx, ↓reduceIte] at hpx_len
        refine ⟨[C.plug (.const false), C.plug (.const true), y] ++ px, ?_, ?_, ?_⟩
        · intro ψ hψ
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hψ
          rcases hψ with (rfl | rfl | rfl) | h
          · simpa [Context1.leafSize_plug, DMFormula.leafSize] using hC
          · simpa [Context1.leafSize_plug, DMFormula.leafSize] using hC
          · exact hyM
          · exact hpx_sz ψ h
        · intro ρ
          simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append,
            List.sum_cons, List.sum_nil, add_zero]
          have h1 := minLeafSize_context1_plug_le C cur ρ
          have h2 := hxy_sub ρ; have h3 := hpx_ev ρ; simp only [Context1.plug] at h3; omega
        · simp only [hnsum, ↓reduceIte, List.length_append, List.length_cons, List.length_nil]
          rw [show (0 + 1 + 1 + 1 + px.length) = 3 + px.length by omega]
          have hexp : M * (3 + px.length) + 2 * M = 3 * M + (M * px.length + 2 * M) := by ring
          omega
    change Inv C cur
    by_cases hsum : C.leafSize + cur.leafSize ≤ M
    · refine ⟨[C.plug cur], ?_, fun _ => by simp, by simp [hsum]⟩
      intro ψ hψ; simp only [List.mem_singleton] at hψ; subst hψ
      simpa [Context1.leafSize_plug] using hsum
    · by_cases hcurM : cur.leafSize ≤ M
      · refine ⟨[C.plug (.const false), C.plug (.const true), cur], ?_, ?_, ?_⟩
        · intro ψ hψ
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
          rcases hψ with rfl | rfl | rfl
          · simpa [Context1.leafSize_plug, DMFormula.leafSize] using hC
          · simpa [Context1.leafSize_plug, DMFormula.leafSize] using hC
          · exact hcurM
        · intro ρ; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          have := minLeafSize_context1_plug_le C cur ρ; omega
        · simp only [hsum, ↓reduceIte, List.length_cons, List.length_nil]
          rw [show (0 + 1 + 1 + 1 : Nat) = 3 by decide]
          have : M * 3 + 2 * M = 5 * M := by ring
          omega
      · by_cases haM : M < a.leafSize
        · by_cases hbM : M < b.leafSize
          · obtain ⟨pa, hpa_sz, hpa_ev, hpa_len⟩ := iha .hole (by simp [Context1.leafSize])
            obtain ⟨pb, hpb_sz, hpb_ev, hpb_len⟩ := ihb .hole (by simp [Context1.leafSize])
            simp only [Context1.leafSize, zero_add] at hpa_len hpb_len
            have hna : ¬(a.leafSize ≤ M) := by omega
            have hnb : ¬(b.leafSize ≤ M) := by omega
            simp only [hna, ↓reduceIte] at hpa_len
            simp only [hnb, ↓reduceIte] at hpb_len
            refine ⟨[C.plug (.const false), C.plug (.const true)] ++ pa ++ pb, ?_, ?_, ?_⟩
            · intro ψ hψ
              simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hψ
              rcases hψ with ((rfl | rfl) | h) | h
              · simpa [Context1.leafSize_plug, DMFormula.leafSize] using hC
              · simpa [Context1.leafSize_plug, DMFormula.leafSize] using hC
              · exact hpa_sz ψ h
              · exact hpb_sz ψ h
            · intro ρ
              simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append,
                List.sum_cons, List.sum_nil, add_zero]
              have h1 := minLeafSize_context1_plug_le C cur ρ; have h2 := hcur_sub ρ
              have h3 := hpa_ev ρ; have h4 := hpb_ev ρ; simp only [Context1.plug] at h3 h4; omega
            · simp only [hsum, ↓reduceIte, List.length_append, List.length_cons, List.length_nil]
              rw [show (0 + 1 + 1 + pa.length + pb.length) = 2 + pa.length + pb.length by omega]
              have hexp : M * (2 + pa.length + pb.length) + 2 * M =
                  (M * pa.length + 2 * M) + (M * pb.length + 2 * M) := by ring
              omega
          · exact hheavy_one a b mkL iha haM (by omega) hcur_sz.symm (hmkL_sz b) hmkL_plug hcur_sub hsum
        · by_cases hbM : M < b.leafSize
          · exact hheavy_one b a mkR ihb hbM (by omega) (by omega) (hmkR_sz a) hmkR_plug
              (fun ρ => by have := hcur_sub ρ; omega) hsum
          · refine ⟨[C.plug (.const false), C.plug (.const true), a, b], ?_, ?_, ?_⟩
            · intro ψ hψ
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
              rcases hψ with rfl | rfl | rfl | rfl
              · simpa [Context1.leafSize_plug, DMFormula.leafSize] using hC
              · simpa [Context1.leafSize_plug, DMFormula.leafSize] using hC
              · omega
              · omega
            · intro ρ; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
              have h1 := minLeafSize_context1_plug_le C cur ρ; have h2 := hcur_sub ρ; omega
            · simp only [hsum, ↓reduceIte, List.length_cons, List.length_nil]
              rw [show (0 + 1 + 1 + 1 + 1 : Nat) = 4 by decide]
              have hexp : M * 4 + 2 * M = 6 * M := by ring
              omega
  have hwalk : ∀ (cur : DMFormula n) (C : Context1 n), C.leafSize ≤ M → Inv C cur := by
    intro cur
    induction cur with
    | const b =>
        intro C hC
        refine ⟨[C.plug (.const b)], fun ψ hψ => ?_, fun _ => by simp, by simp [DMFormula.leafSize, hC]⟩
        simp only [List.mem_singleton] at hψ; subst hψ
        simpa [Context1.leafSize_plug, DMFormula.leafSize] using hC
    | lit i pos =>
        intro C hC
        by_cases hsum : C.leafSize + 1 ≤ M
        · refine ⟨[C.plug (.lit i pos)], fun ψ hψ => ?_, fun _ => by simp, by simp [DMFormula.leafSize, hsum]⟩
          simp only [List.mem_singleton] at hψ; subst hψ
          simpa [Context1.leafSize_plug, DMFormula.leafSize] using hsum
        · refine ⟨[C.plug (.const false), C.plug (.const true), .lit i pos], ?_, ?_, ?_⟩
          · intro ψ hψ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
            rcases hψ with rfl | rfl | rfl <;>
              simp [Context1.leafSize_plug, DMFormula.leafSize] <;> omega
          · intro ρ; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
            have := minLeafSize_context1_plug_le C (.lit i pos) ρ; omega
          · simp only [DMFormula.leafSize, hsum, ↓reduceIte, List.length_cons, List.length_nil]
            rw [show (0 + 1 + 1 + 1 : Nat) = 3 by decide]
            have : M * 3 + 2 * M = 5 * M := by ring
            omega
    | and a b iha ihb => exact hbin false a b iha ihb
    | or a b iha ihb => exact hbin true a b iha ihb
  obtain ⟨pieces, hsz, hev, hlen⟩ := hwalk φ .hole (by simp [Context1.leafSize])
  refine ⟨pieces, hsz, fun ρ => by simpa [Context1.plug] using hev ρ, ?_⟩
  simp only [Context1.leafSize, zero_add] at hlen
  split_ifs at hlen
  · calc M * pieces.length ≤ M * 1 := Nat.mul_le_mul_left M hlen
      _ ≤ 8 * φ.leafSize + M := by omega
  · omega

/-- **Håstad (1998) Quadratic De Morgan Formula Shrinkage Theorem (`Γ = 2`):**
For every De Morgan formula `φ : DMFormula n` and every `p ∈ (0, 1]`,
`𝔼_{ρ ~ R_p}[L*(φ|_ρ)] ≤ 10⁹ · p² · (log(1/p) + 2)² · L(φ) + 2`. -/
theorem hastad98_quadratic_shrinkage {n : Nat} (φ : DMFormula n) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) :
    restrExpect p (fun ρ => (minLeafSize (restrictEval φ.eval ρ) : ℝ)) ≤
      (10 ^ 9 : ℝ) * p ^ 2 * (Real.log (1 / p) + 2) ^ 2 * (φ.leafSize : ℝ) + 2 := by
  set B : ℝ := Real.log (1 / p) + 2
  have hlog_nn : 0 ≤ Real.log (1 / p) := Real.log_nonneg ((one_le_div hp0).mpr hp1)
  have hB_ge2 : (2 : ℝ) ≤ B := by dsimp only [B]; linarith
  have htriv : restrExpect p (fun ρ => (minLeafSize (restrictEval φ.eval ρ) : ℝ)) ≤ (φ.leafSize : ℝ) := by
    calc restrExpect p (fun ρ => (minLeafSize (restrictEval φ.eval ρ) : ℝ))
        ≤ restrExpect p (fun _ => (φ.leafSize : ℝ)) := restrExpect_mono (le_of_lt hp0) hp1 (fun ρ => by
          exact_mod_cast Nat.le_trans (minLeafSize_le_leafSize (fun x => eval_restrictForm φ ρ x))
            (leafSize_restrictForm_le φ ρ))
      _ = (φ.leafSize : ℝ) := by unfold restrExpect; rw [← Finset.sum_mul, sum_restrWeight, one_mul]
  by_cases hp_half : p ≤ 1 / 2
  · have hp_lt1 : p < 1 := by linarith
    set X : ℝ := 1 / ((4 * 10 ^ 7 : ℝ) * p ^ 2 * B ^ 2)
    have hX_pos : 0 < X := by dsimp only [X]; positivity
    set M : Nat := Nat.floor X
    by_cases hM2 : M < 2
    · have hX_lt2 : X < 2 := by
        have h1 := Nat.lt_floor_add_one X
        have h2 : (M : ℝ) ≤ 1 := by exact_mod_cast (by omega : M ≤ 1)
        linarith
      have hcoef : (1 : ℝ) ≤ (10 ^ 9 : ℝ) * p ^ 2 * B ^ 2 := by
        dsimp only [X] at hX_lt2
        rw [div_lt_iff₀ (by positivity)] at hX_lt2; linarith
      have := mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg (α := ℝ) φ.leafSize); linarith
    · have hM_ge2 : 2 ≤ M := by omega
      have hM_le_X : (M : ℝ) ≤ X := Nat.floor_le (le_of_lt hX_pos)
      have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      have hq_le : p / (1 - p) ≤ 2 * p := by rw [div_le_iff₀ (by linarith)]; nlinarith
      have hM_le_inv_sq : (M : ℝ) ≤ (1 / p) ^ 2 := by
        have hden : (4 * 10 ^ 7 : ℝ) * B ^ 2 ≥ 1 := by nlinarith
        calc (M : ℝ) ≤ X := hM_le_X
          _ = (1 / p) ^ 2 / ((4 * 10 ^ 7 : ℝ) * B ^ 2) := by dsimp only [X]; field_simp [ne_of_gt hp0]
          _ ≤ (1 / p) ^ 2 / 1 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
          _ = (1 / p) ^ 2 := div_one _
      have hlogM : Real.log (M : ℝ) ≤ 2 * Real.log (1 / p) := by
        calc Real.log (M : ℝ) ≤ Real.log ((1 / p) ^ 2) := Real.log_le_log hM_pos hM_le_inv_sq
          _ = 2 * Real.log (1 / p) := by rw [Real.log_pow]; norm_num
      have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
        rw [Real.log_inv] at h; linarith
      have hnatlog : (Nat.log 2 M : ℝ) ≤ 4 * Real.log (1 / p) := by
        have hpow : (2 : ℝ) ^ Nat.log 2 M ≤ (M : ℝ) := by
          exact_mod_cast Nat.pow_log_le_self 2 (by omega)
        have hlg := Real.log_le_log (by positivity) hpow
        rw [Real.log_pow] at hlg; nlinarith
      have hcent_le : (centDepth M : ℝ) + 1 ≤ 8 * B := by
        have hc : (centDepth M : ℝ) ≤ 2 * (Nat.log 2 M : ℝ) + 2 := by exact_mod_cast centDepth_le_log M
        dsimp only [B]; linarith
      have hsqrt_le : Real.sqrt (M : ℝ) ≤ 1 / (6000 * p * B) := by
        have hsq : (M : ℝ) ≤ (1 / (6000 * p * B)) ^ 2 := by
          have h1 : (6000 * p * B) ^ 2 ≤ (4 * 10 ^ 7 : ℝ) * p ^ 2 * B ^ 2 := by
            have hnn : 0 ≤ p ^ 2 * B ^ 2 := by positivity
            calc (6000 * p * B) ^ 2 = 36000000 * (p ^ 2 * B ^ 2) := by ring
              _ ≤ (4 * 10 ^ 7 : ℝ) * (p ^ 2 * B ^ 2) :=
                mul_le_mul_of_nonneg_right (by norm_num) hnn
              _ = (4 * 10 ^ 7 : ℝ) * p ^ 2 * B ^ 2 := by ring
          calc (M : ℝ) ≤ X := hM_le_X
            _ ≤ 1 / (6000 * p * B) ^ 2 := div_le_div_of_nonneg_left (by norm_num) (by positivity) h1
            _ = (1 / (6000 * p * B)) ^ 2 := by rw [div_pow, one_pow]
        calc Real.sqrt (M : ℝ) ≤ Real.sqrt ((1 / (6000 * p * B)) ^ 2) := Real.sqrt_le_sqrt hsq
          _ = 1 / (6000 * p * B) := Real.sqrt_sq (by positivity)
      have hcond : 120 * ((centDepth M : ℝ) + 1) * (p / (1 - p)) * Real.sqrt (M : ℝ) ≤ 1 := by
        have h1 : 120 * ((centDepth M : ℝ) + 1) * (p / (1 - p)) ≤ 120 * (8 * B) * (2 * p) :=
          mul_le_mul (by linarith) hq_le (div_nonneg (le_of_lt hp0) (by linarith)) (by positivity)
        have h2 := mul_le_mul h1 hsqrt_le (Real.sqrt_nonneg _) (by positivity)
        have h3 : (120 * (8 * B) * (2 * p)) * (1 / (6000 * p * B)) = 1920 / 6000 := by
          field_simp [ne_of_gt hp0, (by linarith : B ≠ 0)]; ring
        linarith
      obtain ⟨pieces, hpsz, hpev, hplen⟩ := formula_chunk_decomp φ hM_ge2
      have hsum_exp : ∀ l : List (DMFormula n), (∀ ψ ∈ l, ψ.leafSize ≤ M) →
          restrExpect p (fun ρ => ((l.map (fun ψ => minLeafSize (restrictEval ψ.eval ρ))).sum : ℝ)) ≤
            (l.length : ℝ) := by
        intro l; induction l with
        | nil => intro _; simp [restrExpect]
        | cons ψ t iht =>
            intro hmem
            have hhead := hastad_small_formula_expect_le ψ hp0 hp_lt1 (hmem ψ (List.mem_cons_self ..)) hcond
            have htail := iht (fun ψ' hψ' => hmem ψ' (List.mem_cons_of_mem _ hψ'))
            have hsplit : restrExpect p (fun ρ =>
                (((ψ :: t).map (fun ψ' => minLeafSize (restrictEval ψ'.eval ρ))).sum : ℝ)) =
                restrExpect p (fun ρ => (minLeafSize (restrictEval ψ.eval ρ) : ℝ)) +
                restrExpect p (fun ρ => ((t.map (fun ψ' => minLeafSize (restrictEval ψ'.eval ρ))).sum : ℝ)) := by
              unfold restrExpect; rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro ρ _
              simp only [List.map_cons, List.sum_cons, Nat.cast_add]; ring
            rw [hsplit]; simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; linarith
      have hexp_le_len : restrExpect p (fun ρ => (minLeafSize (restrictEval φ.eval ρ) : ℝ)) ≤
          (pieces.length : ℝ) :=
        le_trans (restrExpect_mono (le_of_lt hp0) hp1 (fun ρ => by exact_mod_cast hpev ρ))
          (hsum_exp pieces hpsz)
      have hX_le_2M : X ≤ 2 * (M : ℝ) := by
        have h1 := Nat.lt_floor_add_one X
        have h2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge2
        linarith
      have hlen_real : (pieces.length : ℝ) ≤ 8 * (φ.leafSize : ℝ) / (M : ℝ) + 1 := by
        have h1 : (M : ℝ) * (pieces.length : ℝ) ≤ 8 * (φ.leafSize : ℝ) + (M : ℝ) := by exact_mod_cast hplen
        have h2 : (pieces.length : ℝ) ≤ (8 * (φ.leafSize : ℝ) + (M : ℝ)) / (M : ℝ) :=
          (le_div_iff₀ hM_pos).mpr (by linarith)
        have h3 : (8 * (φ.leafSize : ℝ) + (M : ℝ)) / (M : ℝ) = 8 * (φ.leafSize : ℝ) / (M : ℝ) + 1 := by
          field_simp [ne_of_gt hM_pos]
        linarith
      have hinvM : 8 / (M : ℝ) ≤ (10 ^ 9 : ℝ) * p ^ 2 * B ^ 2 := by
        have h1 : 1 / (M : ℝ) ≤ 2 / X := by rw [div_le_div_iff₀ hM_pos hX_pos]; linarith
        have h2 : 2 / X = (8 * 10 ^ 7 : ℝ) * p ^ 2 * B ^ 2 := by
          dsimp only [X]; field_simp [ne_of_gt hp0, (by linarith : B ≠ 0)]; ring
        have hnn : 0 ≤ p ^ 2 * B ^ 2 := by positivity
        have h3 : 8 / (M : ℝ) = 8 * (1 / (M : ℝ)) := by ring
        linarith
      have hfinal : 8 * (φ.leafSize : ℝ) / (M : ℝ) ≤
          (10 ^ 9 : ℝ) * p ^ 2 * B ^ 2 * (φ.leafSize : ℝ) := by
        have := mul_le_mul_of_nonneg_right hinvM (Nat.cast_nonneg (α := ℝ) φ.leafSize)
        have heq : 8 / (M : ℝ) * (φ.leafSize : ℝ) = 8 * (φ.leafSize : ℝ) / (M : ℝ) := by ring
        linarith
      linarith
  · have hp_gt : 1 / 2 < p := not_le.mp hp_half
    have hp2 : (1 / 4 : ℝ) < p ^ 2 := by nlinarith
    have hB2 : (4 : ℝ) ≤ B ^ 2 := by nlinarith
    have hpB : (1 : ℝ) ≤ p ^ 2 * B ^ 2 := by nlinarith
    have hcoef : (1 : ℝ) ≤ (10 ^ 9 : ℝ) * p ^ 2 * B ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg (α := ℝ) φ.leafSize); linarith

/-- Minimal-leaf-size formulation of Håstad's quadratic shrinkage theorem:
for every Boolean function `f : (Fin n → Bool) → Bool` and every `p ∈ (0, 1]`,
`𝔼_{ρ ~ R_p}[L*(f|_ρ)] ≤ 10⁹ · p² · (log(1/p) + 2)² · L*(f) + 2`. -/
theorem hastad98_quadratic_shrinkage_minLeafSize {n : Nat} (f : (Fin n → Bool) → Bool)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    restrExpect p (fun ρ => (minLeafSize (restrictEval f ρ) : ℝ)) ≤
      (10 ^ 9 : ℝ) * p ^ 2 * (Real.log (1 / p) + 2) ^ 2 * (minLeafSize f : ℝ) + 2 := by
  obtain ⟨φ, hφ, hsz, _⟩ := exists_minimal_dmFormula f
  have h1 := hastad98_quadratic_shrinkage φ hp0 hp1
  rw [hsz] at h1
  have hcongr : restrExpect p (fun ρ => (minLeafSize (restrictEval f ρ) : ℝ)) =
      restrExpect p (fun ρ => (minLeafSize (restrictEval φ.eval ρ) : ℝ)) := by
    unfold restrExpect
    apply Finset.sum_congr rfl; intro ρ _
    congr 1
    exact congrArg (Nat.cast : Nat → ℝ) (minLeafSize_congr (fun x => (hφ (fillRestr ρ x)).symm))
  rw [hcongr]
  exact h1

end PNP.Hastad98RestrictionShrink2Core
