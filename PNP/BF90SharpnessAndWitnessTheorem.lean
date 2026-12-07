/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BF90UniversalHidingAndRandomSelfRedCore
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Beaver–Feigenbaum (1990): Sharpness Thresholds and Executable `decide` Witnesses

This module proves that every quantitative threshold in Beaver and Feigenbaum (1990, *STACS '90*,
LNCS 415, pp. 37–48, `doi:10.1007/3-540-52282-4_30`) is exact and cannot be weakened, and
exhibits kernel-checked `decide` witnesses over `ZMod 5` and `ZMod 7`.

## Main Components

1. **Sharpness of `k = d + 1` oracles (Section 1).** Proves `bf90_d_points_underdetermined` and
   `bf90_d_oracles_cannot_reconstruct_at_zero`: for any `d` nonzero evaluation points
   `α : Fin d → ZMod p`, the two degree-`≤ d` polynomials `0` and `∏_{j=1}^d (X - α_j)` agree on
   all `d` points yet differ at `0`, so no deterministic `d`-oracle decoder can recover `P(0)`.
2. **Sharpness of the prime-field lower bound `p > d + 1` (Section 2).** Proves
   `bf90_small_field_insufficient`: `ZMod p` contains exactly `p - 1` nonzero elements, so any
   scheme using `k` distinct nonzero evaluation points requires `k < p` (in particular `p ≥ d + 2`
   for `d + 1` oracles and `p ≥ d * t + 2` for `t`-private degree-`d` hiding).
3. **Sharpness of non-communication and `t`-collusion threshold (Section 3).** Proves
   `bf90_two_colluding_oracles_recover_x` (`x = (α₂ q₁ - α₁ q₂) / (α₂ - α₁)`),
   `bf90_random_line_fails_2_privacy`, and the general `(t + 1)`-collusion recovery theorem
   `bf90_degree_t_curve_t_plus_1_collusion_recovers_x`: `t + 1` colluding oracles on a degree-`t`
   curve deterministically recover `x` via Lagrange interpolation at `0`, so `t`-privacy fails
   at coalition size `t + 1`.
4. **Sharpness of the `2 * e` fault-tolerance oversampling threshold (Section 4).** Proves
   `bf90_fault_tolerance_2e_sharp`: with `k = d + 2 * e` oracles (`e ≥ 1`), two distinct
   degree-`≤ d` polynomials with different values at `0` can both lie within Hamming distance `e`
   of the same corrupted oracle response vector `y`.
5. **Kernel-checked `decide` witnesses (Section 5).** Five concrete executable `by decide`
   theorems over `ZMod 5` and `ZMod 7`:
   - `bf90_witness_and2_zmod5_reconstruction` (exact `AND₂` 3-oracle reconstruction across all
     `(x, r) ∈ {0, 1}² × (ZMod 5)²`),
   - `bf90_witness_and2_zmod5_1_privacy` (exact `1`-privacy count `= 1` across `r ∈ (ZMod 5)²`
     for every `x`, every oracle `j ∈ {0, 1, 2}`, and every target query `q`),
   - `bf90_witness_two_colluding_zmod5` (exact `2`-oracle collusion recovery over `ZMod 5`),
   - `bf90_witness_deg2_ambiguity_zmod5` (exact `d = 2` degree-`2` ambiguity at `0` over `ZMod 5`),
   - `bf90_witness_fault_tolerant_zmod7` (exact `d = 1, e = 1, k = 4` unique decoding over `ZMod 7`).
-/

namespace PNP.BF90SharpnessAndWitnessTheorem

open Finset
open PNP.BF90MultioracleAndLagrangeCore
open PNP.BF90UniversalHidingAndRandomSelfRedCore

/-! ## Section 1: Sharpness of `k = d + 1` Oracles (`d` Oracles Are Underdetermined) -/

/-- The canonical monic vanishing polynomial `∏_{j < d} (X - α_j)` over `ZMod p`. -/
noncomputable def vanishingPoly {p d : ℕ} (α : Fin d → ZMod p) : Polynomial (ZMod p) :=
  ∏ j : Fin d, (Polynomial.X - Polynomial.C (α j))

/-- `vanishingPoly α` has degree at most `d`. -/
theorem vanishingPoly_natDegree_le {p d : ℕ} (α : Fin d → ZMod p) :
    (vanishingPoly α).natDegree ≤ d := by
  unfold vanishingPoly
  calc (∏ j : Fin d, (Polynomial.X - Polynomial.C (α j))).natDegree
      ≤ ∑ j : Fin d, (Polynomial.X - Polynomial.C (α j)).natDegree :=
        Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _j : Fin d, 1 := by
        apply Finset.sum_le_sum
        intro j _
        exact (Polynomial.natDegree_sub_le _ _).trans
          (max_le Polynomial.natDegree_X_le (by simp))
    _ = d := by simp

/-- `vanishingPoly α` vanishes at every node `α j`. -/
theorem vanishingPoly_eval_node {p d : ℕ} (α : Fin d → ZMod p) (j : Fin d) :
    (vanishingPoly α).eval (α j) = 0 := by
  unfold vanishingPoly
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)

/-- When every `α j` is nonzero over a prime field `ZMod p`, `(vanishingPoly α).eval 0 ≠ 0`. -/
theorem vanishingPoly_eval_zero_ne_zero {p d : ℕ} [Fact p.Prime]
    (α : Fin d → ZMod p) (hnz : ∀ j : Fin d, α j ≠ 0) :
    (vanishingPoly α).eval 0 ≠ 0 := by
  unfold vanishingPoly
  rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
  intro j _
  simpa using neg_ne_zero.mpr (hnz j)

/-- **Sharpness Contrast 1 (`bf90_d_points_underdetermined`):**
For every `d : ℕ`, prime `p`, and ANY `d` nonzero evaluation points `α : Fin d → ZMod p`, there
exist two distinct polynomials `P₀ = 0` and `P₁ = ∏_{j < d} (X - α_j)` of degree `≤ d` that agree
identically on all `d` query points `α_0, ..., α_{d-1}` yet disagree at `0`. -/
theorem bf90_d_points_underdetermined {p d : ℕ} [Fact p.Prime]
    (α : Fin d → ZMod p) (hnz : ∀ j : Fin d, α j ≠ 0) :
    ∃ P₀ P₁ : Polynomial (ZMod p),
      P₀.natDegree ≤ d ∧
      P₁.natDegree ≤ d ∧
      (∀ j : Fin d, P₀.eval (α j) = P₁.eval (α j)) ∧
      P₀.eval 0 ≠ P₁.eval 0 := by
  refine ⟨0, vanishingPoly α, by simp, vanishingPoly_natDegree_le α, ?_, ?_⟩
  · intro j
    simp [vanishingPoly_eval_node α j]
  · simp only [Polynomial.eval_zero]
    exact (vanishingPoly_eval_zero_ne_zero α hnz).symm

/-- **Impossibility of `d`-Oracle Deterministic Reconstruction at `0`
(`bf90_d_oracles_cannot_reconstruct_at_zero`):**
No deterministic function `R : (Fin d → ZMod p) → ZMod p` can reconstruct `P.eval 0` from the `d`
evaluations `(P.eval (α 0), ..., P.eval (α (d - 1)))` for all degree-`≤ d` polynomials `P`. -/
theorem bf90_d_oracles_cannot_reconstruct_at_zero {p d : ℕ} [Fact p.Prime]
    (α : Fin d → ZMod p) (hnz : ∀ j : Fin d, α j ≠ 0)
    (R : (Fin d → ZMod p) → ZMod p) :
    ¬ (∀ P : Polynomial (ZMod p), P.natDegree ≤ d → R (fun j => P.eval (α j)) = P.eval 0) := by
  intro hR
  obtain ⟨P₀, P₁, hP₀, hP₁, heq, hne⟩ := bf90_d_points_underdetermined α hnz
  have hfn : (fun j => P₀.eval (α j)) = (fun j => P₁.eval (α j)) := funext heq
  have h0 := hR P₀ hP₀
  have h1 := hR P₁ hP₁
  rw [hfn] at h0
  exact hne (h0.symm.trans h1)

/-! ## Section 2: Sharpness of the Prime-Field Size Lower Bound `p > d + 1` -/

/-- The set of nonzero elements of `ZMod p` (for `p ≥ 1`) has exact cardinality `p - 1`. -/
theorem card_nonzero_zmod {p : ℕ} [NeZero p] :
    (Finset.univ.filter (fun a : ZMod p => a ≠ 0)).card = p - 1 := by
  have hfeq : Finset.univ.filter (fun a : ZMod p => a ≠ 0) = Finset.univ.erase (0 : ZMod p) := by
    ext a
    simp [Finset.mem_erase]
  rw [hfeq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]

/-- Any injective family `α : Fin k → ZMod p` of nonzero elements forces `k < p`. -/
theorem card_nonzero_injective_lt {p k : ℕ} [NeZero p]
    (α : Fin k → ZMod p) (hinj : Function.Injective α) (hnz : ∀ j : Fin k, α j ≠ 0) :
    k < p := by
  have hsub : Finset.univ.image α ⊆ Finset.univ.filter (fun a : ZMod p => a ≠ 0) := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz j⟩
  have hcard_img : (Finset.univ.image α).card = k := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hle : k ≤ p - 1 := by
    rw [← hcard_img, ← card_nonzero_zmod (p := p)]
    exact Finset.card_le_card hsub
  have hp_pos : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  omega

/-- **Sharpness Contrast 2 (`bf90_small_field_insufficient`):**
Over `ZMod p` (`[Fact p.Prime]`), if `p ≤ d + 1`, there does NOT exist an injective family of
`d + 1` nonzero evaluation points `α : Fin (d + 1) → ZMod p`. Hence the Beaver–Feigenbaum field
size condition `p > d + 1` (`p ≥ d + 2`) is exact. -/
theorem bf90_small_field_insufficient {p d : ℕ} [Fact p.Prime] (hp : p ≤ d + 1) :
    ¬ ∃ α : Fin (d + 1) → ZMod p, Function.Injective α ∧ ∀ j : Fin (d + 1), α j ≠ 0 := by
  rintro ⟨α, hinj, hnz⟩
  have hlt := card_nonzero_injective_lt α hinj hnz
  omega

/-- **General `t`-Private Field-Size Sharpness (`bf90_small_field_insufficient_t_private`):**
For `k = d * t + 1` distinct nonzero evaluation points over `ZMod p`, `p > d * t + 1` is necessary:
no such family exists when `p ≤ d * t + 1`. -/
theorem bf90_small_field_insufficient_t_private {p d t : ℕ} [Fact p.Prime]
    (hp : p ≤ d * t + 1) :
    ¬ ∃ α : Fin (d * t + 1) → ZMod p, Function.Injective α ∧ ∀ j, α j ≠ 0 := by
  rintro ⟨α, hinj, hnz⟩
  have hlt := card_nonzero_injective_lt α hinj hnz
  omega

/-! ## Section 3: Sharpness of Non-Communication & Collusion Threshold (`2` vs. `t + 1`) -/

/-- Explicit linear recovery formula for `x` from two distinct points `(α₁, q₁)` and `(α₂, q₂)`
on a random line `q_j = x + α_j • r`. -/
def recoverXFromTwoOracles {p n : ℕ} (α₁ α₂ : ZMod p)
    (q₁ q₂ : Fin n → ZMod p) : Fin n → ZMod p :=
  fun i => (α₂ * q₁ i - α₁ * q₂ i) * zmodInv p (α₂ - α₁)

/-- Explicit linear recovery formula for the random slope `r` from two distinct points `(α₁, q₁)`
and `(α₂, q₂)` on `q_j = x + α_j • r`. -/
def recoverRFromTwoOracles {p n : ℕ} (α₁ α₂ : ZMod p)
    (q₁ q₂ : Fin n → ZMod p) : Fin n → ZMod p :=
  fun i => (q₁ i - q₂ i) * zmodInv p (α₁ - α₂)

/-- **Sharpness Contrast 3 (`bf90_two_colluding_oracles_recover_x`):**
Given `q₁ = x + α₁ • r` and `q₂ = x + α₂ • r` at ANY two distinct scalars `α₁ ≠ α₂` in `ZMod p`,
two colluding oracles deterministically solve for BOTH the hidden instance `x` and the secret
slope `r`, leaking `100%` of `x`. -/
theorem bf90_two_colluding_oracles_recover_x {p n : ℕ} [Fact p.Prime]
    (x r : Fin n → ZMod p) {α₁ α₂ : ZMod p} (hne : α₁ ≠ α₂) :
    recoverXFromTwoOracles α₁ α₂ (lineEval x r α₁) (lineEval x r α₂) = x ∧
    recoverRFromTwoOracles α₁ α₂ (lineEval x r α₁) (lineEval x r α₂) = r := by
  have h21 : α₂ - α₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  have h12 : α₁ - α₂ ≠ 0 := sub_ne_zero.mpr hne
  constructor
  · ext i
    simp only [recoverXFromTwoOracles, lineEval, zmodInv_eq_inv]
    have hnum : α₂ * (x i + α₁ * r i) - α₁ * (x i + α₂ * r i) = x i * (α₂ - α₁) := by ring
    rw [hnum, mul_assoc, mul_inv_cancel₀ h21, mul_one]
  · ext i
    simp only [recoverRFromTwoOracles, lineEval, zmodInv_eq_inv]
    have hnum : (x i + α₁ * r i) - (x i + α₂ * r i) = r i * (α₁ - α₂) := by ring
    rw [hnum, mul_assoc, mul_inv_cancel₀ h12, mul_one]

/-- **Random-Line Universal Scheme Fails `2`-Privacy (`bf90_random_line_fails_2_privacy`):**
Whenever `n ≥ 1` and `p > n + 1`, the universal `(n + 1)`-oracle scheme `bf90UniversalScheme hp f`
is NOT `2`-private: any `2` colluding oracles completely distinguish `x₀ = false` from `x₁ = true`.
-/
theorem bf90_random_line_fails_2_privacy {p n : ℕ} [Fact p.Prime]
    (hn : 1 ≤ n) (hp : n + 1 < p) (f : (Fin n → Bool) → Bool) :
    ¬ (bf90UniversalScheme hp f).IsTPrivate 2 := by
  intro hpriv
  let ι : Fin 2 → Fin (n + 1) := fun m => ⟨m.val, by omega⟩
  have hι_inj : Function.Injective ι := fun a b h =>
    Fin.ext (congrArg (fun k : Fin (n + 1) => k.val) h)
  let x₀ : Fin n → Bool := fun _ => false
  let x₁ : Fin n → Bool := fun _ => true
  let r₀ : Fin n → ZMod p := fun _ => 0
  let q : Fin 2 → (Fin n → ZMod p) :=
    fun m => lineEval (boolVecToZMod p n x₀) r₀ (canonicalAlpha p (n + 1) (ι m))
  have hcnt :
      (Finset.univ.filter (fun r : Fin n → ZMod p =>
        (fun m : Fin 2 =>
          lineEval (boolVecToZMod p n x₀) r (canonicalAlpha p (n + 1) (ι m))) = q)).card =
      (Finset.univ.filter (fun r : Fin n → ZMod p =>
        (fun m : Fin 2 =>
          lineEval (boolVecToZMod p n x₁) r (canonicalAlpha p (n + 1) (ι m))) = q)).card :=
    hpriv x₀ x₁ ι hι_inj q
  have hpos :
      0 < (Finset.univ.filter (fun r : Fin n → ZMod p =>
        (fun m : Fin 2 =>
          lineEval (boolVecToZMod p n x₀) r (canonicalAlpha p (n + 1) (ι m))) = q)).card :=
    Finset.card_pos.mpr ⟨r₀, by simp [q]⟩
  have hpos1 :
      0 < (Finset.univ.filter (fun r : Fin n → ZMod p =>
        (fun m : Fin 2 =>
          lineEval (boolVecToZMod p n x₁) r (canonicalAlpha p (n + 1) (ι m))) = q)).card :=
    hcnt ▸ hpos
  obtain ⟨r₁, hr₁⟩ := Finset.card_pos.mp hpos1
  have hr₁_eq :
      (fun m : Fin 2 =>
        lineEval (boolVecToZMod p n x₁) r₁ (canonicalAlpha p (n + 1) (ι m))) = q :=
    (Finset.mem_filter.mp hr₁).2
  have hα_ne : canonicalAlpha p (n + 1) (ι 0) ≠ canonicalAlpha p (n + 1) (ι 1) := by
    intro h
    have := hι_inj (canonicalAlpha_injective hp h)
    exact Fin.zero_ne_one this
  have hrec0 := (bf90_two_colluding_oracles_recover_x (boolVecToZMod p n x₀) r₀ hα_ne).1
  have hrec1 := (bf90_two_colluding_oracles_recover_x (boolVecToZMod p n x₁) r₁ hα_ne).1
  have hq0 : lineEval (boolVecToZMod p n x₁) r₁ (canonicalAlpha p (n + 1) (ι 0)) =
      lineEval (boolVecToZMod p n x₀) r₀ (canonicalAlpha p (n + 1) (ι 0)) := congrFun hr₁_eq 0
  have hq1 : lineEval (boolVecToZMod p n x₁) r₁ (canonicalAlpha p (n + 1) (ι 1)) =
      lineEval (boolVecToZMod p n x₀) r₀ (canonicalAlpha p (n + 1) (ι 1)) := congrFun hr₁_eq 1
  rw [hq0, hq1] at hrec1
  have hx_eq : boolVecToZMod p n x₀ = boolVecToZMod p n x₁ := hrec0.symm.trans hrec1
  have h01 : (0 : ZMod p) = 1 := by
    have h := congrFun hx_eq ⟨0, by omega⟩
    simp [boolVecToZMod, boolToZMod, x₀, x₁] at h
  exact zero_ne_one h01

/-- **General `(t + 1)`-Oracle Collusion Recovery on a Degree-`t` Curve
(`bf90_degree_t_curve_t_plus_1_collusion_recovers_x`):**
Given any `t + 1` distinct evaluation points `β : Fin (t + 1) → ZMod p`, `t + 1` colluding oracles
receiving `(curveEval x r (β 0), ..., curveEval x r (β t))` deterministically recover `x`
coordinatewise via Lagrange interpolation at `0`. -/
theorem bf90_degree_t_curve_t_plus_1_collusion_recovers_x {p n t : ℕ} [Fact p.Prime]
    (x : Fin n → ZMod p) (r : Fin t → (Fin n → ZMod p))
    (β : Fin (t + 1) → ZMod p) (hinj : Function.Injective β) :
    ∀ i : Fin n,
      ∑ j : Fin (t + 1), lagrangeZeroCoeff β j * curveEval x r (β j) i = x i := by
  intro i
  let Q := coordCurvePoly (x i) (fun s => r s i)
  have hlag := bf90_lagrange_zero_interp β hinj Q (coordCurvePoly_natDegree_le _ _)
  have hev_j : ∀ j : Fin (t + 1), Q.eval (β j) = curveEval x r (β j) i := fun j =>
    coordCurvePoly_eval (x i) (fun s => r s i) (β j)
  have hev_0 : Q.eval 0 = x i := coordCurvePoly_eval_zero (x i) (fun s => r s i)
  simpa [hev_j, hev_0] using hlag

/-- **Degree-`t` Curve Scheme Fails `(t + 1)`-Privacy (`bf90_degree_t_curve_fails_t_plus_1_privacy`):**
Whenever `n ≥ 1`, `d ≥ 1`, and `d * t + 1 < p`, the `(d * t + 1)`-oracle degree-`t` scheme
`bf90DegreeDTPrivateScheme` is NOT `(t + 1)`-private: any `t + 1` colluding oracles recover `x`
completely via `bf90_degree_t_curve_t_plus_1_collusion_recovers_x`. -/
theorem bf90_degree_t_curve_fails_t_plus_1_privacy {p n d t : ℕ} [Fact p.Prime]
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hp : d * t + 1 < p)
    (P : MvPolynomial (Fin n) (ZMod p)) (hdeg : P.totalDegree ≤ d) :
    ¬ (bf90DegreeDTPrivateScheme hp P hdeg).IsTPrivate (t + 1) := by
  intro hpriv
  have htle : t + 1 ≤ d * t + 1 := Nat.add_le_add_right (Nat.le_mul_of_pos_left t hd) 1
  let ι : Fin (t + 1) → Fin (d * t + 1) := fun m => ⟨m.val, by omega⟩
  have hι_inj : Function.Injective ι := fun a b h =>
    Fin.ext (congrArg (fun k : Fin (d * t + 1) => k.val) h)
  let x₀ : Fin n → ZMod p := fun _ => 0
  let x₁ : Fin n → ZMod p := fun _ => 1
  let r₀ : Fin t → (Fin n → ZMod p) := fun _ _ => 0
  let q : Fin (t + 1) → (Fin n → ZMod p) :=
    fun m => curveEval x₀ r₀ (canonicalAlpha p (d * t + 1) (ι m))
  have hcnt :
      (Finset.univ.filter (fun r : Fin t → (Fin n → ZMod p) =>
        (fun m : Fin (t + 1) =>
          curveEval x₀ r (canonicalAlpha p (d * t + 1) (ι m))) = q)).card =
      (Finset.univ.filter (fun r : Fin t → (Fin n → ZMod p) =>
        (fun m : Fin (t + 1) =>
          curveEval x₁ r (canonicalAlpha p (d * t + 1) (ι m))) = q)).card :=
    hpriv x₀ x₁ ι hι_inj q
  have hpos :
      0 < (Finset.univ.filter (fun r : Fin t → (Fin n → ZMod p) =>
        (fun m : Fin (t + 1) =>
          curveEval x₀ r (canonicalAlpha p (d * t + 1) (ι m))) = q)).card :=
    Finset.card_pos.mpr ⟨r₀, by simp [q]⟩
  have hpos1 :
      0 < (Finset.univ.filter (fun r : Fin t → (Fin n → ZMod p) =>
        (fun m : Fin (t + 1) =>
          curveEval x₁ r (canonicalAlpha p (d * t + 1) (ι m))) = q)).card :=
    hcnt ▸ hpos
  obtain ⟨r₁, hr₁⟩ := Finset.card_pos.mp hpos1
  have hr₁_eq :
      (fun m : Fin (t + 1) =>
        curveEval x₁ r₁ (canonicalAlpha p (d * t + 1) (ι m))) = q :=
    (Finset.mem_filter.mp hr₁).2
  let β : Fin (t + 1) → ZMod p := fun m => canonicalAlpha p (d * t + 1) (ι m)
  have hβ_inj : Function.Injective β := (canonicalAlpha_injective hp).comp hι_inj
  have hrec0 := bf90_degree_t_curve_t_plus_1_collusion_recovers_x x₀ r₀ β hβ_inj ⟨0, by omega⟩
  have hrec1 := bf90_degree_t_curve_t_plus_1_collusion_recovers_x x₁ r₁ β hβ_inj ⟨0, by omega⟩
  have hsum_eq :
      (∑ j : Fin (t + 1), lagrangeZeroCoeff β j * curveEval x₁ r₁ (β j) ⟨0, by omega⟩) =
      (∑ j : Fin (t + 1), lagrangeZeroCoeff β j * curveEval x₀ r₀ (β j) ⟨0, by omega⟩) := by
    apply Finset.sum_congr rfl
    intro j _
    have hq_j : curveEval x₁ r₁ (β j) = curveEval x₀ r₀ (β j) := congrFun hr₁_eq j
    rw [hq_j]
  have h01 : (0 : ZMod p) = 1 := by
    have h := hrec0.symm.trans (hsum_eq.symm.trans hrec1)
    simp [x₀, x₁] at h
  exact zero_ne_one h01

/-! ## Section 4: Sharpness of the `2 * e` Fault-Tolerance Threshold (`d + 2 * e` Fails Uniqueness) -/

/-- **Sharpness Contrast 4 (`bf90_fault_tolerance_2e_sharp`):**
With `k = d + 2 * e` distinct nonzero evaluation points (`e ≥ 1`), `e` adversarial corruptions DO
NOT permit unique decoding of `P(0)`: there exist two degree-`≤ d` polynomials `P₀, P₁` with
`P₀.eval 0 ≠ P₁.eval 0` and a single observed answer vector `y` that differs from `P₀` in at most
`e` coordinates AND differs from `P₁` in at most `e` coordinates! Hence `k = d + 1 + 2 * e` is
tight to the exact single oracle. -/
theorem bf90_fault_tolerance_2e_sharp {p d e : ℕ} [Fact p.Prime]
    (α : Fin (d + 2 * e) → ZMod p) (hnz : ∀ j, α j ≠ 0) :
    ∃ (P₀ P₁ : Polynomial (ZMod p)) (y : Fin (d + 2 * e) → ZMod p),
      P₀.natDegree ≤ d ∧
      P₁.natDegree ≤ d ∧
      P₀.eval 0 ≠ P₁.eval 0 ∧
      polyErrorCount α P₀ y ≤ e ∧
      polyErrorCount α P₁ y ≤ e := by
  let α_d : Fin d → ZMod p := fun j => α ⟨j.val, by omega⟩
  have hαd_nz : ∀ j : Fin d, α_d j ≠ 0 := fun j => hnz ⟨j.val, by omega⟩
  let P₀ : Polynomial (ZMod p) := 0
  let P₁ : Polynomial (ZMod p) := vanishingPoly α_d
  let y : Fin (d + 2 * e) → ZMod p := fun j =>
    if j.val < d + e then 0 else P₁.eval (α j)
  refine ⟨P₀, P₁, y, by simp [P₀], vanishingPoly_natDegree_le α_d, ?_, ?_, ?_⟩
  · simp only [P₀, Polynomial.eval_zero]
    exact (vanishingPoly_eval_zero_ne_zero α_d hαd_nz).symm
  · -- `P₀ = 0` can only disagree with `y` on the last `e` indices (`d + e ≤ j.val`).
    unfold polyErrorCount
    have hsub :
        Finset.univ.filter (fun j : Fin (d + 2 * e) => P₀.eval (α j) ≠ y j) ⊆
        Finset.univ.filter (fun j : Fin (d + 2 * e) => d + e ≤ j.val) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_contra hlt
      have hlt' : j.val < d + e := by omega
      apply hj
      simp [P₀, y, hlt']
    have hcard : (Finset.univ.filter (fun j : Fin (d + 2 * e) => d + e ≤ j.val)).card ≤ e := by
      let f : Fin e → Fin (d + 2 * e) := fun m => ⟨d + e + m.val, by omega⟩
      have hsub2 :
          Finset.univ.filter (fun j : Fin (d + 2 * e) => d + e ≤ j.val) ⊆ Finset.univ.image f := by
        intro j hj
        have hge : d + e ≤ j.val := (Finset.mem_filter.mp hj).2
        refine Finset.mem_image.mpr ⟨⟨j.val - (d + e), by omega⟩, Finset.mem_univ _, ?_⟩
        exact Fin.ext (show d + e + (j.val - (d + e)) = j.val by omega)
      calc (Finset.univ.filter (fun j : Fin (d + 2 * e) => d + e ≤ j.val)).card
          ≤ (Finset.univ.image f).card := Finset.card_le_card hsub2
        _ ≤ (Finset.univ : Finset (Fin e)).card := Finset.card_image_le
        _ = e := by simp
    exact (Finset.card_le_card hsub).trans hcard
  · -- `P₁` vanishes on `j.val < d` and matches `y` on `d + e ≤ j.val`, so it can only disagree
    -- on the middle `e` indices (`d ≤ j.val < d + e`).
    unfold polyErrorCount
    have hsub :
        Finset.univ.filter (fun j : Fin (d + 2 * e) => P₁.eval (α j) ≠ y j) ⊆
        Finset.univ.filter (fun j : Fin (d + 2 * e) => d ≤ j.val ∧ j.val < d + e) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_cases h1 : j.val < d
      · exfalso
        have hlt : j.val < d + e := by omega
        have hαeq : α j = α_d ⟨j.val, h1⟩ := rfl
        have hP10 : P₁.eval (α j) = 0 := by
          rw [hαeq]
          exact vanishingPoly_eval_node α_d ⟨j.val, h1⟩
        apply hj
        simp [y, hlt, hP10]
      · by_cases h2 : j.val < d + e
        · exact ⟨by omega, h2⟩
        · exfalso
          apply hj
          simp [y, h2]
    have hcard :
        (Finset.univ.filter (fun j : Fin (d + 2 * e) => d ≤ j.val ∧ j.val < d + e)).card ≤ e := by
      let f : Fin e → Fin (d + 2 * e) := fun m => ⟨d + m.val, by omega⟩
      have hsub2 :
          Finset.univ.filter (fun j : Fin (d + 2 * e) => d ≤ j.val ∧ j.val < d + e) ⊆
          Finset.univ.image f := by
        intro j hj
        obtain ⟨hge, hlt⟩ := (Finset.mem_filter.mp hj).2
        refine Finset.mem_image.mpr ⟨⟨j.val - d, by omega⟩, Finset.mem_univ _, ?_⟩
        exact Fin.ext (show d + (j.val - d) = j.val by omega)
      calc (Finset.univ.filter (fun j : Fin (d + 2 * e) => d ≤ j.val ∧ j.val < d + e)).card
          ≤ (Finset.univ.image f).card := Finset.card_le_card hsub2
        _ ≤ (Finset.univ : Finset (Fin e)).card := Finset.card_image_le
        _ = e := by simp
    exact (Finset.card_le_card hsub).trans hcard

/-! ## Section 5: Executable Kernel-Checked `decide` Witnesses -/

/-- The 2-bit Boolean conjunction `AND₂ : (Fin 2 → Bool) → Bool`. -/
def and2Bool (x : Fin 2 → Bool) : Bool := x 0 && x 1

/-- Explicit pair-to-vector helper for fast kernel evaluation over `(ZMod 5)²`. -/
def vec2 {p : ℕ} (a b : ZMod p) : Fin 2 → ZMod p := fun i => if i.val = 0 then a else b

/-- Explicit 2-bit Boolean vector helper for fast kernel evaluation. -/
def bvec2 (a b : Bool) : Fin 2 → Bool := fun i => if i.val = 0 then a else b

/-- **Witness 0 (Exact Lagrange Weights Over `ZMod 5`):**
For `α = (1, 2, 3)` in `ZMod 5`, the exact Lagrange weights at `0` are `(3, 2, 1)`. -/
theorem bf90_witness_zmod5_lagrange_weights :
    lagrangeZeroCoeff (canonicalAlpha 5 3) 0 = 3 ∧
    lagrangeZeroCoeff (canonicalAlpha 5 3) 1 = 2 ∧
    lagrangeZeroCoeff (canonicalAlpha 5 3) 2 = 1 := by
  decide

/-- **Witness 1 (Exact `AND₂` 3-Oracle Reconstruction Over `ZMod 5` — `decide`):**
Exhaustively verifies over ALL `4 × 25 = 100` pairs `(x, r) ∈ {0, 1}² × (ZMod 5)²` that the
universal `3`-oracle Lagrange reconstruction over `ZMod 5` recovers `AND₂(x)` with zero error. -/
theorem bf90_witness_and2_zmod5_reconstruction :
    ∀ (b₀ b₁ : Bool) (r₀ r₁ : ZMod 5),
      ∑ j : Fin 3,
        lagrangeZeroCoeff (canonicalAlpha 5 3) j *
          evalBoolFnExtension and2Bool
            (lineEval (boolVecToZMod 5 2 (bvec2 b₀ b₁)) (vec2 r₀ r₁) (canonicalAlpha 5 3 j)) =
        boolToZMod 5 (and2Bool (bvec2 b₀ b₁)) := by
  decide

/-- **Witness 2 (Exact `1`-Privacy Uniformity Count Over `ZMod 5` — `decide`):**
Exhaustively verifies across ALL `x ∈ {0, 1}²`, ALL oracles `j ∈ {0, 1, 2}`, and ALL target
queries `q ∈ (ZMod 5)²` that exactly `1` slope `(r₀, r₁) ∈ (ZMod 5)²` maps to `q` at oracle `j`.
-/
theorem bf90_witness_and2_zmod5_1_privacy :
    ∀ (b₀ b₁ : Bool) (j : Fin 3) (q₀ q₁ : ZMod 5),
      (Finset.univ.filter (fun r : ZMod 5 × ZMod 5 =>
        let α := canonicalAlpha 5 3 j
        boolToZMod 5 b₀ + α * r.1 = q₀ ∧ boolToZMod 5 b₁ + α * r.2 = q₁)).card = 1 := by
  decide

/-- **Witness 3 (Exact `2`-Oracle Collusion Recovery Over `ZMod 5` — `decide`):**
Exhaustively verifies across ALL `x, r ∈ (ZMod 5)²` and ALL distinct oracle pairs `j₁ ≠ j₂` in
`Fin 3` that two colluding oracles recover `x` deterministically via
`(α₂ * q₁ - α₁ * q₂) * (α₂ - α₁)⁻¹ = x`. -/
theorem bf90_witness_two_colluding_zmod5 :
    ∀ (x₀ x₁ r₀ r₁ : ZMod 5) (j₁ j₂ : Fin 3),
      j₁ ≠ j₂ →
        let α₁ := canonicalAlpha 5 3 j₁
        let α₂ := canonicalAlpha 5 3 j₂
        let q₁ := lineEval (vec2 x₀ x₁) (vec2 r₀ r₁) α₁
        let q₂ := lineEval (vec2 x₀ x₁) (vec2 r₀ r₁) α₂
        recoverXFromTwoOracles α₁ α₂ q₁ q₂ 0 = x₀ ∧
        recoverXFromTwoOracles α₁ α₂ q₁ q₂ 1 = x₁ := by
  decide

/-- **Witness 4 (Exact `d = 2` Degree-`2` Ambiguity Over `ZMod 5` — `decide`):**
Exhibits `P₀ = [0]` and `P₁ = [2, 2, 1]` (`(X - 1)(X - 2) = X² + 2X + 2` in `ZMod 5`) with
`degPoly ≤ 2`, agreeing on BOTH query points `1` and `2`, yet differing at `0` (`0 ≠ 2`). -/
theorem bf90_witness_deg2_ambiguity_zmod5 :
    let P₀ : PolyF 5 := [0]
    let P₁ : PolyF 5 := [2, 2, 1]
    degPoly P₀ ≤ 2 ∧
    degPoly P₁ ≤ 2 ∧
    evalPoly P₀ 1 = evalPoly P₁ 1 ∧
    evalPoly P₀ 2 = evalPoly P₁ 2 ∧
    evalPoly P₀ 0 = 0 ∧
    evalPoly P₁ 0 = 2 ∧
    evalPoly P₀ 0 ≠ evalPoly P₁ 0 := by
  decide

/-- **Witness 5 (Exact `d = 1, e = 1, k = 4` Fault-Tolerant Unique Decoding Over `ZMod 7` —
`decide`):**
For the linear polynomial `P(z) = 3 + 2z` over `ZMod 7`, the honest answers at `α = (1, 2, 3, 4)`
are `(5, 0, 2, 4)`. When oracle `2` is corrupted from `2` to `6`, `bf90FaultTolerantDecode`
recovers `3 = P(0)`, and `(3, 2)` is verified across all `49` degree-`≤ 1` polynomials over
`ZMod 7` to be the UNIQUE degree-`≤ 1` polynomial agreeing on at least `3 = d + 1 + e` points. -/
theorem bf90_witness_fault_tolerant_zmod7 :
    let α := canonicalAlpha 7 4
    let y : Fin 4 → ZMod 7 := fun j =>
      match j.val with
      | 0 => 5
      | 1 => 0
      | 2 => 6
      | _ => 4
    bf90FaultTolerantDecode (p := 7) (d := 1) (e := 1) α y = 3 ∧
    (∀ a b : ZMod 7,
      3 ≤ (Finset.univ.filter (fun j : Fin 4 => a + b * α j = y j)).card →
      a = 3 ∧ b = 2) := by
  decide

end PNP.BF90SharpnessAndWitnessTheorem
