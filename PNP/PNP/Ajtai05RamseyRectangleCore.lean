/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Ajtai05BooleanBPCore
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Ajtai's Embedded-Rectangle Extraction & Bilinear Discrepancy Core

This module establishes the combinatorial rectangle-extraction engine and bilinear non-constancy
machinery of Miklós Ajtai (*A Non-linear Time Lower Bound for Boolean Branching Programs*,
*Theory of Computing* 1(1):149–176, 2005, `doi:10.4086/toc.2005.v001a008`):

1. **Elementary Pure-`Nat` Binomial & Subset Counting Bounds (`Section 1`):**
   - `succ_pow_le_four_mul_pow`: `(R + 1) ^ R ≤ 4 * R ^ R` for all `R : Nat`.
   - `sum_choose_le_pow_two` and `choose_le_pow_two`: pure-`Nat` binary-entropy-free tail-binomial
     upper bounds `∑ j ≤ b, C(A, j) ≤ 2 ^ (r * b + 2 * (A / 2 ^ r + 1))`.
   - `card_powerset_card_le`: subset-family cardinality bound for subsets of size `≤ b`.
2. **BRS Bilinear Non-Constancy over $\mathbb{F}_2$ (`Section 2`):**
   - `ajtai05_bilinear_nonconstant` (Ajtai 2005, Lemma 3.11 / Borodin–Razborov–Smolensky 1993):
     for any `m × m` matrix `B` over `ZMod 2` of rank `≥ r` and subsets `X, Y ⊆ (Fin m → ZMod 2)`
     with `|X| ≥ 2 ^ m₁`, `|Y| ≥ 2 ^ m₂`, and `m₁ + m₂ + r > 2 * m`, the bilinear form
     `x ↦ y ↦ (B *ᵥ x) ⬝ᵥ y` is not constant on `X × Y`.
3. **Unconditional Degree-Stratified Embedded-Rectangle Extraction (`Section 3`):**
   - Exact finite-coloring counting (`c : Fin M → Fin q`) and pure-integer Chebyshev concentration
     (`chebyshev_core_lower_bound`) for degree-`d` cores.
   - Backward-recursive degree stratification (`ajtai05_exists_stratified_degree`) and joint
     averaging over interval colorings and inputs (`ajtai05_embedded_rectangle_extraction`): every
     linear-time (`T ≤ k * n`) small-size (`S ≤ 2 ^ (n / ajtai05SizeExpDiv k)`) deterministic
     Boolean branching program admits a dense strictly ordered monochromatic embedded rectangle
     `(W₁, W₂, base, Y₁, Y₂)` whose density beats the Hankel rank lower bound.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace PNP.Ajtai05RamseyRectangleCore

open scoped BigOperators
open PNP.Ajtai05BooleanBPCore

/-! ## Section 1: Pure-`Nat` Binomial & Subset Counting Bounds -/

/-- `2 ^ (j - 1) ≤ j!` for all `j ≥ 1`. -/
theorem pow_two_pred_le_factorial : ∀ j : Nat, 1 ≤ j → 2 ^ (j - 1) ≤ j.factorial
  | 0, h => by omega
  | 1, _ => by simp
  | j + 2, _ => by
      have ih := pow_two_pred_le_factorial (j + 1) (by omega)
      simp only [Nat.factorial_succ]
      calc
        2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
        _ ≤ (j + 2) * (j + 1).factorial :=
          Nat.mul_le_mul (by omega) (by simpa using ih)

/-- `Nat.choose n j * j! ≤ n ^ j` for all `n, j : Nat`. -/
theorem choose_mul_factorial_le_pow (n j : Nat) :
    Nat.choose n j * j.factorial ≤ n ^ j := by
  rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.descFactorial_le_pow n j

/-- Sum of powers of 2: `∑ i ∈ range R, 2 ^ (i + 1) ≤ 2 * 2 ^ R`. -/
private theorem sum_pow_two_succ_le (R : Nat) :
    (∑ i ∈ Finset.range R, 2 ^ (i + 1)) ≤ 2 * 2 ^ R := by
  induction R with
  | zero => simp
  | succ R ih =>
      rw [Finset.sum_range_succ, Nat.pow_succ]
      omega

/-- Elementary pure-`Nat` bound `(R + 1) ^ R ≤ 3 * R ^ R` for every `R : Nat`. -/
theorem succ_pow_le_three_mul_pow (R : Nat) :
    (R + 1) ^ R ≤ 3 * R ^ R := by
  have hpos : 0 < 2 ^ R := Nat.pos_of_ne_zero (by positivity)
  suffices hmul : (R + 1) ^ R * 2 ^ R ≤ 3 * R ^ R * 2 ^ R from
    Nat.le_of_mul_le_mul_right hmul hpos
  have hbin : (R + 1) ^ R = ∑ j ∈ Finset.range (R + 1), R ^ (R - j) * Nat.choose R j := by
    have h := add_pow 1 R R
    rw [add_comm 1 R] at h
    simpa [one_pow] using h
  rw [hbin, Finset.sum_mul, Finset.sum_range_succ']
  simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.mul_one]
  have htail :
      (∑ j ∈ Finset.range R, R ^ (R - (j + 1)) * Nat.choose R (j + 1) * 2 ^ R) ≤
        2 * R ^ R * 2 ^ R := by
    have hterm : ∀ j ∈ Finset.range R,
        R ^ (R - (j + 1)) * Nat.choose R (j + 1) * 2 ^ R ≤ R ^ R * 2 ^ (R - j) := by
      intro j hj
      have hjlt : j < R := Finset.mem_range.mp hj
      have hpow : 2 ^ R = 2 ^ j * 2 ^ (R - j) := by
        rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hjlt)]
      have hfac : 2 ^ j ≤ (j + 1).factorial := by
        simpa using pow_two_pred_le_factorial (j + 1) (by omega)
      have hch : Nat.choose R (j + 1) * 2 ^ j ≤ R ^ (j + 1) :=
        (Nat.mul_le_mul_left _ hfac).trans (choose_mul_factorial_le_pow R (j + 1))
      have hRsplit : R ^ (R - (j + 1)) * R ^ (j + 1) = R ^ R := by
        rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.succ_le_of_lt hjlt)]
      calc
        R ^ (R - (j + 1)) * Nat.choose R (j + 1) * 2 ^ R
            = R ^ (R - (j + 1)) * (Nat.choose R (j + 1) * 2 ^ j) * 2 ^ (R - j) := by
              rw [hpow]; ring
        _ ≤ R ^ (R - (j + 1)) * R ^ (j + 1) * 2 ^ (R - j) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hch)
        _ = R ^ R * 2 ^ (R - j) := by rw [hRsplit]
    have hsum_pow : (∑ j ∈ Finset.range R, 2 ^ (R - j)) ≤ 2 * 2 ^ R := by
      have hbij : (∑ j ∈ Finset.range R, 2 ^ (R - j)) = ∑ i ∈ Finset.range R, 2 ^ (i + 1) := by
        refine Finset.sum_nbij (fun j => R - 1 - j) ?_ ?_ ?_ ?_
        · intro j hj
          have := Finset.mem_range.mp hj
          exact Finset.mem_range.mpr (by omega)
        · intro j₁ hj₁ j₂ hj₂ heq
          have h1 := Finset.mem_range.mp hj₁
          have h2 := Finset.mem_range.mp hj₂
          dsimp only at heq
          omega
        · intro i hi
          have hi' := Finset.mem_range.mp hi
          exact ⟨R - 1 - i, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
        · intro j hj
          have hj' := Finset.mem_range.mp hj
          congr 1
          omega
      rw [hbij]
      exact sum_pow_two_succ_le R
    calc
      ∑ j ∈ Finset.range R, R ^ (R - (j + 1)) * Nat.choose R (j + 1) * 2 ^ R
          ≤ ∑ j ∈ Finset.range R, R ^ R * 2 ^ (R - j) := Finset.sum_le_sum hterm
      _ = R ^ R * ∑ j ∈ Finset.range R, 2 ^ (R - j) := (Finset.mul_sum _ _ _).symm
      _ ≤ R ^ R * (2 * 2 ^ R) := Nat.mul_le_mul_left _ hsum_pow
      _ = 2 * R ^ R * 2 ^ R := by ring
  have h3 : 3 * R ^ R * 2 ^ R = R ^ R * 2 ^ R + 2 * R ^ R * 2 ^ R := by ring
  omega

/-- Elementary pure-`Nat` bound `(R + 1) ^ R ≤ 4 * R ^ R` for every `R : Nat`. -/
theorem succ_pow_le_four_mul_pow (R : Nat) :
    (R + 1) ^ R ≤ 4 * R ^ R :=
  (succ_pow_le_three_mul_pow R).trans (by omega)

/-- Pure-`Nat` tail-binomial inequality:
`(∑ j ≤ b, Nat.choose A j) * R ^ (A - b) ≤ (R + 1) ^ A` for `b ≤ A` and `1 ≤ R`. -/
theorem sum_choose_mul_pow_le {A b R : Nat} (hb : b ≤ A) (hR : 1 ≤ R) :
    (∑ j ∈ Finset.range (b + 1), Nat.choose A j) * R ^ (A - b) ≤ (R + 1) ^ A := by
  have hbin : (R + 1) ^ A = ∑ j ∈ Finset.range (A + 1), R ^ (A - j) * Nat.choose A j := by
    have h := add_pow 1 R A
    rw [add_comm 1 R] at h
    simpa [one_pow] using h
  rw [hbin, Finset.sum_mul]
  have hsub : Finset.range (b + 1) ⊆ Finset.range (A + 1) :=
    Finset.range_mono (Nat.succ_le_succ hb)
  calc
    ∑ j ∈ Finset.range (b + 1), Nat.choose A j * R ^ (A - b)
        ≤ ∑ j ∈ Finset.range (b + 1), R ^ (A - j) * Nat.choose A j := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjle : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [Nat.mul_comm]
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hR (by omega))
    _ ≤ ∑ j ∈ Finset.range (A + 1), R ^ (A - j) * Nat.choose A j :=
          Finset.sum_le_sum_of_subset hsub

/-- Pure-`Nat` binary-entropy-free tail-binomial upper bound:
for any `b ≤ A` and any shift `r : Nat`,
`∑ j ∈ Finset.range (b + 1), Nat.choose A j ≤ 2 ^ (r * b + 2 * (A / 2 ^ r + 1))`. -/
theorem sum_choose_le_pow_two {A b : Nat} (hb : b ≤ A) (r : Nat) :
    (∑ j ∈ Finset.range (b + 1), Nat.choose A j) ≤ 2 ^ (r * b + 2 * (A / 2 ^ r + 1)) := by
  set R := 2 ^ r
  have hR : 1 ≤ R := Nat.one_le_pow r 2 (by omega)
  set m := A / R + 1
  have hAmR : A ≤ m * R := by
    have hlt : A < (A / R + 1) * R := by
      have hdiv := Nat.div_add_mod A R
      have hmod := Nat.mod_lt A (by omega : 0 < R)
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
      omega
    exact Nat.le_of_lt hlt
  have h1 := sum_choose_mul_pow_le hb hR
  have hpow_pos : 0 < R ^ (m * R) := Nat.pow_pos (by omega)
  suffices hmul :
      (∑ j ∈ Finset.range (b + 1), Nat.choose A j) * R ^ (m * R) ≤
        2 ^ (r * b + 2 * m) * R ^ (m * R) from
    Nat.le_of_mul_le_mul_right hmul hpow_pos
  have hexp1 : R ^ (m * R) = R ^ (A - b) * R ^ (m * R - A) * R ^ b := by
    rw [← Nat.pow_add, ← Nat.pow_add]
    congr 1
    omega
  have hstep1 :
      (∑ j ∈ Finset.range (b + 1), Nat.choose A j) * R ^ (A - b) * R ^ (m * R - A) ≤
        (R + 1) ^ (m * R) := by
    calc
      (∑ j ∈ Finset.range (b + 1), Nat.choose A j) * R ^ (A - b) * R ^ (m * R - A)
          ≤ (R + 1) ^ A * R ^ (m * R - A) := Nat.mul_le_mul_right _ h1
      _ ≤ (R + 1) ^ A * (R + 1) ^ (m * R - A) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ R) _)
      _ = (R + 1) ^ (m * R) := by
            rw [← Nat.pow_add, Nat.add_sub_cancel' hAmR]
  have hstep2 : (R + 1) ^ (m * R) ≤ 4 ^ m * R ^ (m * R) := by
    calc
      (R + 1) ^ (m * R) = ((R + 1) ^ R) ^ m := by rw [Nat.mul_comm, Nat.pow_mul]
      _ ≤ (4 * R ^ R) ^ m := Nat.pow_le_pow_left (succ_pow_le_four_mul_pow R) m
      _ = 4 ^ m * (R ^ R) ^ m := Nat.mul_pow _ _ _
      _ = 4 ^ m * R ^ (m * R) := by rw [← Nat.pow_mul, Nat.mul_comm R m]
  have h2eq : 2 ^ (r * b + 2 * m) = 4 ^ m * R ^ b := by
    have h4 : (4 : Nat) ^ m = 2 ^ (2 * m) := by
      rw [show (4 : Nat) = 2 ^ 2 by rfl, ← Nat.pow_mul]
    have hRb : R ^ b = 2 ^ (r * b) := by
      dsimp [R]
      rw [← Nat.pow_mul]
    rw [h4, hRb, Nat.pow_add, Nat.mul_comm]
  calc
    (∑ j ∈ Finset.range (b + 1), Nat.choose A j) * R ^ (m * R)
        = (∑ j ∈ Finset.range (b + 1), Nat.choose A j) * R ^ (A - b) * R ^ (m * R - A) * R ^ b := by
          rw [hexp1]; ring
    _ ≤ (R + 1) ^ (m * R) * R ^ b := Nat.mul_le_mul_right _ hstep1
    _ ≤ (4 ^ m * R ^ (m * R)) * R ^ b := Nat.mul_le_mul_right _ hstep2
    _ = (4 ^ m * R ^ b) * R ^ (m * R) := by ring
    _ = 2 ^ (r * b + 2 * m) * R ^ (m * R) := by rw [← h2eq]

/-- Pure-`Nat` single binomial coefficient bound:
`Nat.choose A b ≤ 2 ^ (r * b + 2 * (A / 2 ^ r + 1))` for `b ≤ A` and any `r : Nat`. -/
theorem choose_le_pow_two {A b : Nat} (hb : b ≤ A) (r : Nat) :
    Nat.choose A b ≤ 2 ^ (r * b + 2 * (A / 2 ^ r + 1)) := by
  have hle : Nat.choose A b ≤ ∑ j ∈ Finset.range (b + 1), Nat.choose A j := by
    rw [Finset.sum_range_succ]
    omega
  exact hle.trans (sum_choose_le_pow_two hb r)

/-- Cardinality of the family of subsets of `S` of size `≤ b` is bounded by
`∑ j ∈ Finset.range (b + 1), Nat.choose S.card j`. -/
theorem card_powerset_filter_card_le {α : Type*} [DecidableEq α] (S : Finset α) (b : Nat) :
    (S.powerset.filter (fun T => T.card ≤ b)).card ≤
      ∑ j ∈ Finset.range (b + 1), Nat.choose S.card j := by
  have hsub : S.powerset.filter (fun T => T.card ≤ b) ⊆
      (Finset.range (b + 1)).biUnion (fun j => S.powersetCard j) := by
    intro T hT
    obtain ⟨hTp, hTle⟩ := Finset.mem_filter.mp hT
    exact Finset.mem_biUnion.mpr ⟨T.card, Finset.mem_range.mpr (Nat.lt_succ_of_le hTle),
      Finset.mem_powersetCard.mpr ⟨Finset.mem_powerset.mp hTp, rfl⟩⟩
  calc
    (S.powerset.filter (fun T => T.card ≤ b)).card
        ≤ ((Finset.range (b + 1)).biUnion (fun j => S.powersetCard j)).card :=
          Finset.card_le_card hsub
    _ ≤ ∑ j ∈ Finset.range (b + 1), (S.powersetCard j).card := Finset.card_biUnion_le
    _ = ∑ j ∈ Finset.range (b + 1), Nat.choose S.card j := by
          refine Finset.sum_congr rfl fun j _ => Finset.card_powersetCard j S

/-- Explicit power-of-two upper bound on the number of subsets of `S` of size `≤ b`
(for `b ≤ S.card` and any shift `r : Nat`). -/
theorem card_powerset_card_le {α : Type*} [DecidableEq α] (S : Finset α) {b : Nat}
    (hb : b ≤ S.card) (r : Nat) :
    (S.powerset.filter (fun T => T.card ≤ b)).card ≤
      2 ^ (r * b + 2 * (S.card / 2 ^ r + 1)) :=
  (card_powerset_filter_card_le S b).trans (sum_choose_le_pow_two hb r)

/-- Elementary exponential growth: `r ^ 3 ≤ 2 ^ r` for every `r ≥ 10`. -/
theorem cube_le_pow_two : ∀ r : Nat, 10 ≤ r → r ^ 3 ≤ 2 ^ r
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, h => by omega
  | 5, h => by omega
  | 6, h => by omega
  | 7, h => by omega
  | 8, h => by omega
  | 9, h => by omega
  | 10, _ => by decide
  | r + 11, _ => by
      have ih := cube_le_pow_two (r + 10) (by omega)
      have hstep : (r + 11) ^ 3 ≤ 2 * (r + 10) ^ 3 := by
        have h1 : (r + 11) ^ 3 = r * r * r + 33 * (r * r) + 363 * r + 1331 := by ring
        have h2 : 2 * (r + 10) ^ 3 = 2 * (r * r * r) + 60 * (r * r) + 600 * r + 2000 := by ring
        have h3 : 0 ≤ r * r * r := Nat.zero_le _
        have h4 : 0 ≤ r * r := Nat.zero_le _
        omega
      calc
        (r + 11) ^ 3 ≤ 2 * (r + 10) ^ 3 := hstep
        _ ≤ 2 * 2 ^ (r + 10) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (r + 11) := by
          symm
          rw [show r + 11 = (r + 10) + 1 by omega, Nat.pow_succ, Nat.mul_comm]

/-- Elementary linear-vs-exponential bound: `t ≤ 2 ^ (t / 10)` for `t ≥ 100`. -/
theorem self_le_pow_two_div_ten (t : Nat) (ht : 100 ≤ t) : t ≤ 2 ^ (t / 10) := by
  have h10 : 10 ≤ t / 10 := by omega
  have hcube := cube_le_pow_two (t / 10) h10
  have hlin : t ≤ (t / 10) ^ 3 := by
    set q := t / 10
    have hmod : t < (q + 1) * 10 := by omega
    have hq2 : 100 ≤ q * q := Nat.mul_le_mul h10 h10
    have hq3 : 100 * q ≤ q * q * q := Nat.mul_le_mul_right q hq2
    have hpow3 : q ^ 3 = q * q * q := by ring
    omega
  exact hlin.trans hcube

/-! ## Section 2: BRS Bilinear Non-Constancy & Random $\mathbb{F}_2$ Hankel Matrix Rigidity -/

/-- Cardinality of a finite-dimensional subspace over `ZMod 2` equals `2 ^ finrank`. -/
private theorem card_submodule_zmod2 {m : Nat} (H : Submodule (ZMod 2) (Fin m → ZMod 2))
    [Fintype H] :
    Fintype.card H = 2 ^ Module.finrank (ZMod 2) H := by
  have h1 := Fintype.card_congr (Module.finBasis (ZMod 2) H).equivFun.toEquiv
  simpa [Fintype.card_fun, Fintype.card_fin, ZMod.card] using h1

/-- If a finset `X ⊆ (Fin m → ZMod 2)` has cardinality `≥ 2 ^ d`, then its linear span has
`ZMod 2`-dimension `≥ d`. -/
theorem finrank_span_ge_of_card_ge {m d : Nat} {X : Finset (Fin m → ZMod 2)}
    (hX : 2 ^ d ≤ X.card) :
    d ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (X : Set (Fin m → ZMod 2))) := by
  classical
  set H := Submodule.span (ZMod 2) (X : Set (Fin m → ZMod 2))
  have hle : X.card ≤ Fintype.card H := by
    let f : X → H := fun ⟨x, hx⟩ => ⟨x, Submodule.subset_span (Finset.mem_coe.mpr hx)⟩
    have hinj : Function.Injective f := by
      intro a b hab
      exact Subtype.ext (congrArg (fun z : H => z.1) hab)
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective f hinj
  have hcard : Fintype.card H = 2 ^ Module.finrank (ZMod 2) H := card_submodule_zmod2 H
  have hpow : 2 ^ d ≤ 2 ^ Module.finrank (ZMod 2) H := by omega
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hpow

/-- Orthogonality dimension bound over `ZMod 2`: if `U, V ≤ (Fin m → ZMod 2)` satisfy
`u ⬝ᵥ v = 0` for all `u ∈ U, v ∈ V`, then `finrank U + finrank V ≤ m`. -/
theorem finrank_add_le_of_orthogonal {m : Nat}
    (U V : Submodule (ZMod 2) (Fin m → ZMod 2))
    (horth : ∀ u ∈ U, ∀ v ∈ V, dotProduct u v = 0) :
    Module.finrank (ZMod 2) U + Module.finrank (ZMod 2) V ≤ m := by
  classical
  let φ : (Fin m → ZMod 2) →ₗ[ZMod 2] Module.Dual (ZMod 2) U :=
    { toFun := fun v =>
        { toFun := fun u => dotProduct u.1 v
          map_add' := fun u₁ u₂ => by simp [add_dotProduct]
          map_smul' := fun c u => by simp [smul_dotProduct] }
      map_add' := fun v₁ v₂ => by
        ext u; simp [dotProduct_add]
      map_smul' := fun c v => by
        ext u; simp [dotProduct_smul] }
  have hsurj : Function.Surjective φ := by
    intro f
    obtain ⟨U', hU'⟩ := Submodule.exists_isCompl U
    let g : (Fin m → ZMod 2) →ₗ[ZMod 2] ZMod 2 := f.comp (U.projectionOnto U' hU')
    let v : Fin m → ZMod 2 := fun i => g (Pi.single i 1)
    refine ⟨v, ?_⟩
    ext u
    have hdot : dotProduct u.1 v = g u.1 := by
      have hexp : u.1 = ∑ i : Fin m, u.1 i • Pi.single i (1 : ZMod 2) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hexp]
      rw [map_sum]
      simp only [map_smul, smul_eq_mul]
      rfl
    change dotProduct u.1 v = f u
    rw [hdot]
    change f (U.projectionOnto U' hU' u.1) = f u
    have hproj : U.projectionOnto U' hU' u.1 = u :=
      Submodule.projectionOnto_apply_left hU' u
    rw [hproj]
  have hVker : V ≤ LinearMap.ker φ := by
    intro v hv
    rw [LinearMap.mem_ker]
    ext u
    exact horth u.1 u.2 v hv
  have hVle : Module.finrank (ZMod 2) V ≤ Module.finrank (ZMod 2) (LinearMap.ker φ) :=
    Submodule.finrank_mono hVker
  have hrk := LinearMap.finrank_range_add_finrank_ker φ
  have hdom : Module.finrank (ZMod 2) (Fin m → ZMod 2) = m := by
    simp
  have hrange : Module.finrank (ZMod 2) (LinearMap.range φ) = Module.finrank (ZMod 2) U := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top]
    exact Subspace.dual_finrank_eq
  omega

/-- **Borodin–Razborov–Smolensky Bilinear Non-Constancy Lemma (Ajtai 2005, Lemma 3.11):**
Let `B : Matrix (Fin m) (Fin m) (ZMod 2)` have rank `≥ r`, and let `X, Y ⊆ (Fin m → ZMod 2)`
satisfy `|X| ≥ 2 ^ m₁`, `|Y| ≥ 2 ^ m₂`, and `m₁ + m₂ + r > 2 * m`. Then the bilinear form
`(B *ᵥ x) ⬝ᵥ y` is not constant on `X × Y`. -/
theorem ajtai05_bilinear_nonconstant {m m₁ m₂ r : Nat}
    (B : Matrix (Fin m) (Fin m) (ZMod 2))
    (hr : r ≤ B.rank)
    (X Y : Finset (Fin m → ZMod 2))
    (hX : 2 ^ m₁ ≤ X.card) (hY : 2 ^ m₂ ≤ Y.card)
    (hdim : 2 * m < m₁ + m₂ + r) :
    ¬ ∃ c : ZMod 2, ∀ x ∈ X, ∀ y ∈ Y, dotProduct (B.mulVec x) y = c := by
  classical
  rintro ⟨c, hconst⟩
  have hXpos : 0 < X.card := lt_of_lt_of_le (Nat.pos_of_ne_zero (by positivity)) hX
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp hXpos
  let X' : Finset (Fin m → ZMod 2) := X.image (fun x => x - x₀)
  have hX'card : X'.card = X.card := by
    refine Finset.card_image_of_injective X ?_
    intro a b hab
    exact sub_left_inj.mp hab
  have hzero : ∀ x ∈ X', ∀ y ∈ Y, dotProduct (B.mulVec x) y = 0 := by
    intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    rw [Matrix.mulVec_sub, sub_dotProduct, hconst a ha y hy, hconst x₀ hx₀ y hy, sub_self]
  set H := Submodule.span (ZMod 2) (X' : Set (Fin m → ZMod 2))
  set G := Submodule.span (ZMod 2) (Y : Set (Fin m → ZMod 2))
  have hHdim : m₁ ≤ Module.finrank (ZMod 2) H := finrank_span_ge_of_card_ge (by omega)
  have hGdim : m₂ ≤ Module.finrank (ZMod 2) G := finrank_span_ge_of_card_ge hY
  set BH := H.map B.mulVecLin
  have horth : ∀ u ∈ BH, ∀ v ∈ G, dotProduct u v = 0 := by
    intro u hu v hv
    obtain ⟨h, hh, rfl⟩ := Submodule.mem_map.mp hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · intro y hy
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hh
      · intro x hx
        exact hzero x (Finset.mem_coe.mp hx) y (Finset.mem_coe.mp hy)
      · simp
      · intro a b _ _ ha hb
        rw [map_add, add_dotProduct, ha, hb, add_zero]
      · intro s a _ ha
        rw [map_smul, smul_dotProduct, ha, smul_zero]
    · simp
    · intro a b _ _ ha hb
      rw [dotProduct_add, ha, hb, add_zero]
    · intro s a _ ha
      rw [dotProduct_smul, ha, smul_zero]
  have horth_dim : Module.finrank (ZMod 2) BH + Module.finrank (ZMod 2) G ≤ m :=
    finrank_add_le_of_orthogonal BH G horth
  have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker B.mulVecLin) + B.rank = m := by
    have h1 := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    have hdom : Module.finrank (ZMod 2) (Fin m → ZMod 2) = m := by
      simp
    have hrk : B.rank = Module.finrank (ZMod 2) (LinearMap.range B.mulVecLin) := rfl
    omega
  have hmap_ker : Module.finrank (ZMod 2) BH +
      Module.finrank (ZMod 2) (LinearMap.ker (B.mulVecLin.domRestrict H)) =
      Module.finrank (ZMod 2) H := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (B.mulVecLin.domRestrict H)
    have hrg : LinearMap.range (B.mulVecLin.domRestrict H) = BH := by
      ext u
      simp [BH, Submodule.mem_map]
    rw [hrg] at h1
    exact h1
  have hker_le : Module.finrank (ZMod 2) (LinearMap.ker (B.mulVecLin.domRestrict H)) ≤
      Module.finrank (ZMod 2) (LinearMap.ker B.mulVecLin) := by
    let ι : LinearMap.ker (B.mulVecLin.domRestrict H) →ₗ[ZMod 2] LinearMap.ker B.mulVecLin :=
      { toFun := fun v => ⟨v.1.1, by
          have hv := LinearMap.mem_ker.mp v.2
          exact LinearMap.mem_ker.mpr hv⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective ι := by
      intro a b hab
      exact Subtype.ext (Subtype.ext (congrArg (fun z : LinearMap.ker B.mulVecLin => z.1) hab))
    exact LinearMap.finrank_le_finrank_of_injective hinj
  omega

/-! ## Section 3: Unconditional Degree-Stratified Embedded-Rectangle Extraction -/

/-- Set of epoch indices receiving color `val : Fin Q` under `c : Fin M → Fin Q`. -/
def colorClass {M Q : Nat} (c : Fin M → Fin Q) (val : Fin Q) : Finset (Fin M) :=
  Finset.univ.filter (fun m => c m = val)

/-- Distinct color classes are disjoint. -/
theorem colorClass_disjoint {M Q : Nat} (c : Fin M → Fin Q) {v₁ v₂ : Fin Q} (hne : v₁ ≠ v₂) :
    Disjoint (colorClass c v₁) (colorClass c v₂) := by
  rw [Finset.disjoint_left]
  intro m hm1 hm2
  have h1 := (Finset.mem_filter.mp hm1).2
  have h2 := (Finset.mem_filter.mp hm2).2
  exact hne (h1.symm.trans h2)

/-- Exact count of colorings `c : Fin M → Fin Q` taking constant value `val` on `A : Finset (Fin M)`. -/
theorem card_colorings_const_on {M Q : Nat} (A : Finset (Fin M)) (val : Fin Q) :
    ((Finset.univ : Finset (Fin M → Fin Q)).filter (fun c => ∀ m ∈ A, c m = val)).card =
      Q ^ (M - A.card) := by
  classical
  let compA := {m : Fin M // m ∉ A}
  let f : (compA → Fin Q) → (Fin M → Fin Q) := fun g m =>
    if hm : m ∈ A then val else g ⟨m, hm⟩
  have hinj : Function.Injective f := by
    intro g₁ g₂ h
    funext ⟨m, hm⟩
    have := congrFun h m
    simpa [f, hm] using this
  have himg : (Finset.univ : Finset (compA → Fin Q)).image f =
      (Finset.univ : Finset (Fin M → Fin Q)).filter (fun c => ∀ m ∈ A, c m = val) := by
    ext c
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨g, rfl⟩ m hm
      simp [f, hm]
    · intro hc
      refine ⟨fun m => c m.1, ?_⟩
      funext m
      by_cases hm : m ∈ A
      · simp [f, hm, hc m hm]
      · simp [f, hm]
  rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin]
  have hcomp : Fintype.card compA = M - A.card := by
    have := Fintype.card_subtype_compl (fun m : Fin M => m ∈ A)
    simp [compA, this]
  rw [hcomp]

/-- Exact count of colorings `c : Fin M → Fin Q` mapping every `m ∈ A` into `{v₁, v₂}`
(with `v₁ ≠ v₂`). -/
theorem card_colorings_in_two_on {M Q : Nat} (A : Finset (Fin M)) {v₁ v₂ : Fin Q} (hne : v₁ ≠ v₂) :
    ((Finset.univ : Finset (Fin M → Fin Q)).filter
        (fun c => ∀ m ∈ A, c m = v₁ ∨ c m = v₂)).card =
      2 ^ A.card * Q ^ (M - A.card) := by
  classical
  let compA := {m : Fin M // m ∉ A}
  let f : (A → Bool) × (compA → Fin Q) → (Fin M → Fin Q) := fun p m =>
    if hm : m ∈ A then (if p.1 ⟨m, hm⟩ then v₁ else v₂) else p.2 ⟨m, hm⟩
  have hinj : Function.Injective f := by
    intro p₁ p₂ h
    apply Prod.ext
    · funext ⟨m, hm⟩
      have hm_eq := congrFun h m
      simp only [f, hm, ↓reduceDIte] at hm_eq
      cases hb1 : p₁.1 ⟨m, hm⟩ <;> cases hb2 : p₂.1 ⟨m, hm⟩
      · rfl
      · simp [hb1, hb2] at hm_eq; exact absurd hm_eq.symm hne
      · simp [hb1, hb2] at hm_eq; exact absurd hm_eq hne
      · rfl
    · funext ⟨m, hm⟩
      have hm_eq := congrFun h m
      simpa [f, hm] using hm_eq
  have himg : (Finset.univ : Finset ((A → Bool) × (compA → Fin Q))).image f =
      (Finset.univ : Finset (Fin M → Fin Q)).filter (fun c => ∀ m ∈ A, c m = v₁ ∨ c m = v₂) := by
    ext c
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨p, rfl⟩ m hm
      simp only [f, hm, ↓reduceDIte]
      cases p.1 ⟨m, hm⟩ <;> simp
    · intro hc
      refine ⟨(fun m => decide (c m.1 = v₁), fun m => c m.1), ?_⟩
      funext m
      by_cases hm : m ∈ A
      · simp only [f, hm, ↓reduceDIte]
        rcases hc m hm with h1 | h2
        · simp [h1]
        · have hne2 : v₂ ≠ v₁ := hne.symm
          simp [h2, hne2]
      · simp [f, hm]
  rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Fintype.card_fin]
  have hcomp : Fintype.card compA = M - A.card := by
    have := Fintype.card_subtype_compl (fun m : Fin M => m ∈ A)
    simp [compA, this]
  rw [hcomp]

/-- Exact sum of `|register B M L (colorClass c val) x|` over all `c : Fin M → Fin Q`
is bounded by `(M * L) * Q ^ (M - 1)`. -/
theorem sum_register_card_colorings {n M L Q : Nat} (B : BoolBP n) (x : Input n)
    (hM : 1 ≤ M) (val : Fin Q) :
    (∑ c : Fin M → Fin Q, (register B M L (colorClass c val) x).card) * Q ≤
      (M * L) * Q ^ M := by
  classical
  have hstep : ∀ c : Fin M → Fin Q,
      (register B M L (colorClass c val) x).card ≤
        ∑ m ∈ colorClass c val, (intervalVars B M L x m).card := fun c =>
    Finset.card_biUnion_le
  have hle1 : (∑ c : Fin M → Fin Q, (register B M L (colorClass c val) x).card) ≤
      ∑ c : Fin M → Fin Q, ∑ m : Fin M,
        if c m = val then (intervalVars B M L x m).card else 0 := by
    refine Finset.sum_le_sum fun c _ => (hstep c).trans ?_
    rw [colorClass, Finset.sum_filter]
  rw [Finset.sum_comm] at hle1
  have hinner : ∀ m : Fin M,
      (∑ c : Fin M → Fin Q, if c m = val then (intervalVars B M L x m).card else 0) =
        (intervalVars B M L x m).card * Q ^ (M - 1) := by
    intro m
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    congr 1
    have hfilt : (Finset.univ : Finset (Fin M → Fin Q)).filter (fun c => c m = val) =
        (Finset.univ : Finset (Fin M → Fin Q)).filter (fun c => ∀ m' ∈ ({m} : Finset (Fin M)), c m' = val) := by
      ext c; simp
    rw [hfilt, card_colorings_const_on, Finset.card_singleton]
  have hsum_eq : (∑ m : Fin M, ∑ c : Fin M → Fin Q,
      if c m = val then (intervalVars B M L x m).card else 0) =
      (∑ m : Fin M, (intervalVars B M L x m).card) * Q ^ (M - 1) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ => hinner m
  have hvar_sum : (∑ m : Fin M, (intervalVars B M L x m).card) ≤ M * L := by
    calc
      ∑ m : Fin M, (intervalVars B M L x m).card ≤ ∑ _m : Fin M, L :=
        Finset.sum_le_sum fun m _ => intervalVars_card_le B M L x m
      _ = M * L := by simp
  have hpow : Q ^ (M - 1) * Q = Q ^ M := by
    rw [← Nat.pow_succ]
    congr 1
    omega
  calc
    (∑ c : Fin M → Fin Q, (register B M L (colorClass c val) x).card) * Q
        ≤ ((∑ m : Fin M, (intervalVars B M L x m).card) * Q ^ (M - 1)) * Q :=
          Nat.mul_le_mul_right Q (hle1.trans hsum_eq.le)
    _ = (∑ m : Fin M, (intervalVars B M L x m).card) * (Q ^ (M - 1) * Q) := by ring
    _ = (∑ m : Fin M, (intervalVars B M L x m).card) * Q ^ M := by rw [hpow]
    _ ≤ (M * L) * Q ^ M := Nat.mul_le_mul_right _ hvar_sum

/-- Variables of degree `≥ d + 1` whose queried intervals lie entirely inside `F₁ ∪ F₂`
and cross both `F₁` and `F₂`. -/
def highDegBridge {n M : Nat} (B : BoolBP n) (L : Nat) (F₁ F₂ : Finset (Fin M)) (d : Nat)
    (x : Input n) : Finset (Fin n) :=
  (cross B M L F₁ F₂ x).filter (fun v => d + 1 ≤ varDegree B M L x v)

/-- Sum of `|highDegBridge B L (colorClass c v₁) (colorClass c v₂) d x|` over all colorings
`c : Fin M → Fin Q` (`2 ≤ Q`, `d + 1 ≤ M`). -/
theorem sum_highDegBridge_colorings {n M L Q d : Nat} (B : BoolBP n)
    (hL : 0 < L) (hlen : B.length = M * L) (hvis : B.IsVisible)
    (hQ : 2 ≤ Q) (hdM : d + 1 ≤ M) (x : Input n) {v₁ v₂ : Fin Q} (hne : v₁ ≠ v₂) :
    (∑ c : Fin M → Fin Q,
        (highDegBridge B L (colorClass c v₁) (colorClass c v₂) d x).card) * Q ^ (d + 1) ≤
      n * 2 ^ (d + 1) * Q ^ M := by
  classical
  have hsub : ∀ c : Fin M → Fin Q,
      highDegBridge B L (colorClass c v₁) (colorClass c v₂) d x ⊆
        (Finset.univ : Finset (Fin n)).filter (fun v =>
          d + 1 ≤ varDegree B M L x v ∧
          ∀ m ∈ varIntervals B M L x v, c m = v₁ ∨ c m = v₂) := by
    intro c v hv
    obtain ⟨hcr, hdeg⟩ := Finset.mem_filter.mp hv
    have hdisj := colorClass_disjoint c hne
    have hsubU := ((mem_cross_iff_varIntervals B M L _ _ hdisj x v).mp hcr).1
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, hdeg, fun m hm => ?_⟩
    rcases Finset.mem_union.mp (hsubU hm) with h1 | h2
    · exact Or.inl (Finset.mem_filter.mp h1).2
    · exact Or.inr (Finset.mem_filter.mp h2).2
  have hstep1 :
      (∑ c : Fin M → Fin Q, (highDegBridge B L (colorClass c v₁) (colorClass c v₂) d x).card) ≤
      ∑ v ∈ (Finset.univ : Finset (Fin n)).filter (fun v => d + 1 ≤ varDegree B M L x v),
        ((Finset.univ : Finset (Fin M → Fin Q)).filter
          (fun c => ∀ m ∈ varIntervals B M L x v, c m = v₁ ∨ c m = v₂)).card := by
    have h1 : (∑ c : Fin M → Fin Q,
        (highDegBridge B L (colorClass c v₁) (colorClass c v₂) d x).card) ≤
        ∑ c : Fin M → Fin Q, ∑ v : Fin n,
          if d + 1 ≤ varDegree B M L x v ∧
              ∀ m ∈ varIntervals B M L x v, c m = v₁ ∨ c m = v₂ then 1 else 0 := by
      refine Finset.sum_le_sum fun c _ => (Finset.card_le_card (hsub c)).trans ?_
      rw [Finset.card_filter]
    refine h1.trans ?_
    rw [Finset.sum_comm]
    refine le_of_eq ?_
    calc
      ∑ v : Fin n, ∑ c : Fin M → Fin Q,
          (if d + 1 ≤ varDegree B M L x v ∧
              ∀ m ∈ varIntervals B M L x v, c m = v₁ ∨ c m = v₂ then 1 else 0)
          = ∑ v ∈ (Finset.univ : Finset (Fin n)).filter (fun v => d + 1 ≤ varDegree B M L x v),
              ∑ c : Fin M → Fin Q,
                (if ∀ m ∈ varIntervals B M L x v, c m = v₁ ∨ c m = v₂ then 1 else 0) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun v _ => ?_
            by_cases hd : d + 1 ≤ varDegree B M L x v
            · simp [hd]
            · simp [hd]
      _ = ∑ v ∈ (Finset.univ : Finset (Fin n)).filter (fun v => d + 1 ≤ varDegree B M L x v),
            ((Finset.univ : Finset (Fin M → Fin Q)).filter
              (fun c => ∀ m ∈ varIntervals B M L x v, c m = v₁ ∨ c m = v₂)).card := by
            refine Finset.sum_congr rfl fun v _ => by rw [Finset.card_filter]
  have hterm : ∀ v ∈ (Finset.univ : Finset (Fin n)).filter (fun v => d + 1 ≤ varDegree B M L x v),
      ((Finset.univ : Finset (Fin M → Fin Q)).filter
        (fun c => ∀ m ∈ varIntervals B M L x v, c m = v₁ ∨ c m = v₂)).card * Q ^ (d + 1) ≤
        2 ^ (d + 1) * Q ^ M := by
    intro v hv
    have hdeg : d + 1 ≤ (varIntervals B M L x v).card := (Finset.mem_filter.mp hv).2
    have hleM : (varIntervals B M L x v).card ≤ M := by
      exact (Finset.card_le_univ _).trans (by simp)
    rw [card_colorings_in_two_on _ hne]
    set deg := (varIntervals B M L x v).card
    have h2split : 2 ^ deg = 2 ^ (d + 1) * 2 ^ (deg - (d + 1)) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' hdeg]
    have h2leQ : 2 ^ (deg - (d + 1)) ≤ Q ^ (deg - (d + 1)) := Nat.pow_le_pow_left hQ _
    have hQsplit : Q ^ (deg - (d + 1)) * Q ^ (M - deg) * Q ^ (d + 1) = Q ^ M := by
      rw [← Nat.pow_add, ← Nat.pow_add]
      congr 1
      omega
    calc
      2 ^ deg * Q ^ (M - deg) * Q ^ (d + 1)
          = 2 ^ (d + 1) * (2 ^ (deg - (d + 1)) * Q ^ (M - deg) * Q ^ (d + 1)) := by
            rw [h2split]; ring
      _ ≤ 2 ^ (d + 1) * (Q ^ (deg - (d + 1)) * Q ^ (M - deg) * Q ^ (d + 1)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2leQ))
      _ = 2 ^ (d + 1) * Q ^ M := by rw [hQsplit]
  have hcard_le : ((Finset.univ : Finset (Fin n)).filter (fun v => d + 1 ≤ varDegree B M L x v)).card ≤ n :=
    (Finset.card_filter_le _ _).trans (by simp)
  have _ := hL
  have _ := hlen
  have _ := hvis
  have _ := hdM
  calc
    (∑ c : Fin M → Fin Q,
        (highDegBridge B L (colorClass c v₁) (colorClass c v₂) d x).card) * Q ^ (d + 1)
        ≤ (∑ v ∈ (Finset.univ : Finset (Fin n)).filter (fun v => d + 1 ≤ varDegree B M L x v),
            ((Finset.univ : Finset (Fin M → Fin Q)).filter
              (fun c => ∀ m ∈ varIntervals B M L x v, c m = v₁ ∨ c m = v₂)).card) * Q ^ (d + 1) :=
          Nat.mul_le_mul_right _ hstep1
    _ = ∑ v ∈ (Finset.univ : Finset (Fin n)).filter (fun v => d + 1 ≤ varDegree B M L x v),
          ((Finset.univ : Finset (Fin M → Fin Q)).filter
            (fun c => ∀ m ∈ varIntervals B M L x v, c m = v₁ ∨ c m = v₂)).card * Q ^ (d + 1) :=
          Finset.sum_mul _ _ _
    _ ≤ ∑ _v ∈ (Finset.univ : Finset (Fin n)).filter (fun v => d + 1 ≤ varDegree B M L x v),
          2 ^ (d + 1) * Q ^ M := Finset.sum_le_sum hterm
    _ = ((Finset.univ : Finset (Fin n)).filter (fun v => d + 1 ≤ varDegree B M L x v)).card *
          (2 ^ (d + 1) * Q ^ M) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ n * (2 ^ (d + 1) * Q ^ M) := Nat.mul_le_mul_right _ hcard_le
    _ = n * 2 ^ (d + 1) * Q ^ M := by ring

/-- Degree-`d` variables on input `x`. -/
def degVars {n M L : Nat} (B : BoolBP n) (d : Nat) (x : Input n) : Finset (Fin n) :=
  Finset.univ.filter (fun v => varDegree B M L x v = d)

/-- **Pure-Integer Chebyshev Concentration for Degree-`d` Cores:**
For fixed `x` and `S = degVars B d x`, the number of colorings `c : Fin M → Fin Q` whose
degree-`d` core `(S.filter (fun v => v ∈ core B M L (colorClass c val) x)).card` drops below
`S.card / (2 * Q ^ d)` satisfies `Bad.card * S.card ≤ 4 * d * L * Q ^ d * Q ^ M`. -/
theorem chebyshev_core_lower_bound {n M L Q d : Nat} (B : BoolBP n)
    (hL : 0 < L) (hlen : B.length = M * L) (hvis : B.IsVisible)
    (hQ : 1 ≤ Q) (hdM : 2 * d ≤ M) (x : Input n) (val : Fin Q) :
    let S := degVars (M := M) (L := L) B d x
    let X := fun c : Fin M → Fin Q => (S.filter (fun v => v ∈ core B M L (colorClass c val) x)).card
    ((Finset.univ : Finset (Fin M → Fin Q)).filter (fun c => 2 * Q ^ d * X c < S.card)).card *
        S.card ≤
      4 * d * L * Q ^ d * Q ^ M := by
  classical
  intro S X
  set Bad := (Finset.univ : Finset (Fin M → Fin Q)).filter (fun c => 2 * Q ^ d * X c < S.card)
  by_cases hS0 : S.card = 0
  · rw [hS0, Nat.mul_zero]; exact Nat.zero_le _
  have hSpos : 0 < S.card := Nat.pos_of_ne_zero hS0
  have hmem_core : ∀ c : Fin M → Fin Q, ∀ v : Fin n,
      v ∈ core B M L (colorClass c val) x ↔ ∀ m ∈ varIntervals B M L x v, c m = val := by
    intro c v
    rw [mem_core_iff_varIntervals_subset B M L hL hlen hvis (colorClass c val) x v]
    constructor
    · intro hsub m hm
      exact (Finset.mem_filter.mp (hsub hm)).2
    · intro hall m hm
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ m, hall m hm⟩
  -- First moment: `Q ^ d * ∑ c, X c = S.card * Q ^ M`.
  have hfirst : Q ^ d * (∑ c : Fin M → Fin Q, X c) = S.card * Q ^ M := by
    have hsum1 : (∑ c : Fin M → Fin Q, X c) =
        ∑ v ∈ S, ((Finset.univ : Finset (Fin M → Fin Q)).filter
          (fun c => ∀ m ∈ varIntervals B M L x v, c m = val)).card := by
      have hrew : ∀ c : Fin M → Fin Q, X c =
          ∑ v ∈ S, if ∀ m ∈ varIntervals B M L x v, c m = val then 1 else 0 := fun c => by
        dsimp only [X]
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun v _ => by simp [hmem_core]
      simp_rw [hrew]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => by rw [Finset.card_filter]
    rw [hsum1, Finset.mul_sum]
    have hterm : ∀ v ∈ S, Q ^ d * ((Finset.univ : Finset (Fin M → Fin Q)).filter
        (fun c => ∀ m ∈ varIntervals B M L x v, c m = val)).card = Q ^ M := by
      intro v hv
      have hdeg : (varIntervals B M L x v).card = d := (Finset.mem_filter.mp hv).2
      rw [card_colorings_const_on, hdeg, ← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  -- Second moment: `Q ^ (2 * d) * ∑ c, (X c)^2 ≤ (S.card^2 + S.card * d * L * Q^d) * Q^M`.
  have hsecond : Q ^ (2 * d) * (∑ c : Fin M → Fin Q, X c * X c) ≤
      (S.card * S.card + S.card * d * L * Q ^ d) * Q ^ M := by
    have hsum2 : (∑ c : Fin M → Fin Q, X c * X c) =
        ∑ v ∈ S, ∑ w ∈ S, ((Finset.univ : Finset (Fin M → Fin Q)).filter
          (fun c => ∀ m ∈ varIntervals B M L x v ∪ varIntervals B M L x w, c m = val)).card := by
      have hrew : ∀ c : Fin M → Fin Q, X c * X c =
          ∑ v ∈ S, ∑ w ∈ S,
            if ∀ m ∈ varIntervals B M L x v ∪ varIntervals B M L x w, c m = val then 1 else 0 := by
        intro c
        have hXc : X c = ∑ v ∈ S, if ∀ m ∈ varIntervals B M L x v, c m = val then 1 else 0 := by
          dsimp only [X]
          rw [Finset.card_filter]
          refine Finset.sum_congr rfl fun v _ => by simp [hmem_core]
        rw [hXc, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
        by_cases hv : ∀ m ∈ varIntervals B M L x v, c m = val
        · by_cases hw : ∀ m ∈ varIntervals B M L x w, c m = val
          · have hvw : ∀ m ∈ varIntervals B M L x v ∪ varIntervals B M L x w, c m = val := by
              intro m hm
              rcases Finset.mem_union.mp hm with h1 | h2
              · exact hv m h1
              · exact hw m h2
            rw [ite_eq_left_iff.mpr (fun h => absurd hv h),
              ite_eq_left_iff.mpr (fun h => absurd hw h),
              ite_eq_left_iff.mpr (fun h => absurd hvw h)]
            rfl
          · have hvw : ¬ ∀ m ∈ varIntervals B M L x v ∪ varIntervals B M L x w, c m = val :=
              fun h => hw (fun m hm => h m (Finset.mem_union_right _ hm))
            simp only [hw, hvw, ↓reduceIte, mul_zero]
        · have hvw : ¬ ∀ m ∈ varIntervals B M L x v ∪ varIntervals B M L x w, c m = val :=
            fun h => hv (fun m hm => h m (Finset.mem_union_left _ hm))
          simp only [hv, hvw, ↓reduceIte, zero_mul]
      simp_rw [hrew]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => by rw [Finset.card_filter]
    rw [hsum2, Finset.mul_sum]
    have hinner_v : ∀ v ∈ S,
        Q ^ (2 * d) * (∑ w ∈ S, ((Finset.univ : Finset (Fin M → Fin Q)).filter
          (fun c => ∀ m ∈ varIntervals B M L x v ∪ varIntervals B M L x w, c m = val)).card) ≤
          (S.card + d * L * Q ^ d) * Q ^ M := by
      intro v hv
      have hdv : (varIntervals B M L x v).card = d := (Finset.mem_filter.mp hv).2
      rw [Finset.mul_sum]
      let ov := S.filter (fun w => ¬ Disjoint (varIntervals B M L x v) (varIntervals B M L x w))
      have hov_card : ov.card ≤ d * L := by
        have hsub : ov ⊆ (varIntervals B M L x v).biUnion (fun m => intervalVars B M L x m) := by
          intro w hw
          have hnd := (Finset.mem_filter.mp hw).2
          rw [Finset.not_disjoint_iff] at hnd
          obtain ⟨m, hmv, hmw⟩ := hnd
          exact Finset.mem_biUnion.mpr ⟨m, hmv, (mem_varIntervals_iff B M L x w m).mp hmw⟩
        calc
          ov.card ≤ ((varIntervals B M L x v).biUnion (fun m => intervalVars B M L x m)).card :=
            Finset.card_le_card hsub
          _ ≤ ∑ m ∈ varIntervals B M L x v, (intervalVars B M L x m).card := Finset.card_biUnion_le
          _ ≤ ∑ _m ∈ varIntervals B M L x v, L :=
            Finset.sum_le_sum fun m _ => intervalVars_card_le B M L x m
          _ = d * L := by rw [Finset.sum_const, smul_eq_mul, hdv]
      have hterm_w : ∀ w ∈ S,
          Q ^ (2 * d) * ((Finset.univ : Finset (Fin M → Fin Q)).filter
            (fun c => ∀ m ∈ varIntervals B M L x v ∪ varIntervals B M L x w, c m = val)).card ≤
          Q ^ M + (if w ∈ ov then Q ^ d * Q ^ M else 0) := by
        intro w hw
        have hdw : (varIntervals B M L x w).card = d := (Finset.mem_filter.mp hw).2
        rw [card_colorings_const_on]
        by_cases hdisj : Disjoint (varIntervals B M L x v) (varIntervals B M L x w)
        · have hunion : (varIntervals B M L x v ∪ varIntervals B M L x w).card = 2 * d := by
            rw [Finset.card_union_of_disjoint hdisj, hdv, hdw]; omega
          rw [hunion, ← Nat.pow_add, Nat.add_sub_cancel' hdM]
          exact Nat.le_add_right _ _
        · have hwov : w ∈ ov := Finset.mem_filter.mpr ⟨hw, hdisj⟩
          have hunion_ge : d ≤ (varIntervals B M L x v ∪ varIntervals B M L x w).card := by
            rw [← hdv]
            exact Finset.card_le_card Finset.subset_union_left
          have hpow_le : Q ^ (M - (varIntervals B M L x v ∪ varIntervals B M L x w).card) ≤
              Q ^ (M - d) := Nat.pow_le_pow_right hQ (by omega)
          have h2d : Q ^ (2 * d) * Q ^ (M - d) = Q ^ d * Q ^ M := by
            rw [← Nat.pow_add, ← Nat.pow_add]
            congr 1
            omega
          simp only [hwov, ↓reduceIte]
          calc
            Q ^ (2 * d) * Q ^ (M - (varIntervals B M L x v ∪ varIntervals B M L x w).card)
                ≤ Q ^ (2 * d) * Q ^ (M - d) := Nat.mul_le_mul_left _ hpow_le
            _ = Q ^ d * Q ^ M := h2d
            _ ≤ Q ^ M + Q ^ d * Q ^ M := Nat.le_add_left _ _
      calc
        ∑ w ∈ S, Q ^ (2 * d) * ((Finset.univ : Finset (Fin M → Fin Q)).filter
            (fun c => ∀ m ∈ varIntervals B M L x v ∪ varIntervals B M L x w, c m = val)).card
            ≤ ∑ w ∈ S, (Q ^ M + if w ∈ ov then Q ^ d * Q ^ M else 0) := Finset.sum_le_sum hterm_w
        _ = (∑ _w ∈ S, Q ^ M) + ∑ w ∈ S, if w ∈ ov then Q ^ d * Q ^ M else 0 := Finset.sum_add_distrib
        _ = S.card * Q ^ M + ov.card * (Q ^ d * Q ^ M) := by
              rw [Finset.sum_const, smul_eq_mul, ← Finset.sum_filter]
              have hfilt : S.filter (fun w => w ∈ ov) = ov := by
                ext w
                simp only [Finset.mem_filter, ov, and_self_left]
              rw [hfilt, Finset.sum_const, smul_eq_mul]
        _ ≤ S.card * Q ^ M + (d * L) * (Q ^ d * Q ^ M) :=
              Nat.add_le_add_left (Nat.mul_le_mul_right _ hov_card) _
        _ = (S.card + d * L * Q ^ d) * Q ^ M := by ring
    calc
      ∑ v ∈ S, Q ^ (2 * d) * (∑ w ∈ S, ((Finset.univ : Finset (Fin M → Fin Q)).filter
          (fun c => ∀ m ∈ varIntervals B M L x v ∪ varIntervals B M L x w, c m = val)).card)
          ≤ ∑ _v ∈ S, (S.card + d * L * Q ^ d) * Q ^ M := Finset.sum_le_sum hinner_v
      _ = S.card * ((S.card + d * L * Q ^ d) * Q ^ M) := by rw [Finset.sum_const, smul_eq_mul]
      _ = (S.card * S.card + S.card * d * L * Q ^ d) * Q ^ M := by ring
  -- Pure-`Int` variance expansion and Chebyshev bound.
  have hvar_int :
      (∑ c : Fin M → Fin Q, ((Q ^ d : Int) * (X c : Int) - (S.card : Int)) ^ 2) ≤
        (S.card : Int) * (d : Int) * (L : Int) * (Q ^ d : Int) * (Q ^ M : Int) := by
    have hexpand :
        (∑ c : Fin M → Fin Q, ((Q ^ d : Int) * (X c : Int) - (S.card : Int)) ^ 2) =
        (Q ^ (2 * d) : Int) * (∑ c : Fin M → Fin Q, (X c : Int) * (X c : Int)) -
          2 * (S.card : Int) * ((Q ^ d : Int) * (∑ c : Fin M → Fin Q, (X c : Int))) +
          (S.card : Int) * (S.card : Int) * (Q ^ M : Int) := by
      have hterm : ∀ c : Fin M → Fin Q,
          ((Q ^ d : Int) * (X c : Int) - (S.card : Int)) ^ 2 =
          (Q ^ (2 * d) : Int) * ((X c : Int) * (X c : Int)) -
            2 * (S.card : Int) * ((Q ^ d : Int) * (X c : Int)) +
            (S.card : Int) * (S.card : Int) := fun c => by
        have hq2d : (Q ^ (2 * d) : Int) = (Q ^ d : Int) * (Q ^ d : Int) := by
          rw [two_mul, pow_add]
        rw [hq2d]; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow]
      ring
    have hfirst_int : (Q ^ d : Int) * (∑ c : Fin M → Fin Q, (X c : Int)) =
        (S.card : Int) * (Q ^ M : Int) := by
      exact_mod_cast hfirst
    have hsecond_int : (Q ^ (2 * d) : Int) * (∑ c : Fin M → Fin Q, (X c : Int) * (X c : Int)) ≤
        ((S.card : Int) * (S.card : Int) + (S.card : Int) * (d : Int) * (L : Int) * (Q ^ d : Int)) *
          (Q ^ M : Int) := by
      exact_mod_cast hsecond
    rw [hexpand, hfirst_int]
    linarith
  have hbad_int : (Bad.card : Int) * ((S.card : Int) * (S.card : Int)) ≤
      4 * ((S.card : Int) * (d : Int) * (L : Int) * (Q ^ d : Int) * (Q ^ M : Int)) := by
    have h1 : (Bad.card : Int) * ((S.card : Int) * (S.card : Int)) ≤
        ∑ c ∈ Bad, 4 * ((Q ^ d : Int) * (X c : Int) - (S.card : Int)) ^ 2 := by
      have hconst : (Bad.card : Int) * ((S.card : Int) * (S.card : Int)) =
          ∑ _c ∈ Bad, (S.card : Int) * (S.card : Int) := by
        simp [Finset.sum_const]
      rw [hconst]
      refine Finset.sum_le_sum fun c hc => ?_
      have hlt : 2 * Q ^ d * X c < S.card := (Finset.mem_filter.mp hc).2
      have hlt_int : 2 * (Q ^ d : Int) * (X c : Int) < (S.card : Int) := by exact_mod_cast hlt
      nlinarith
    have h2 : (∑ c ∈ Bad, 4 * ((Q ^ d : Int) * (X c : Int) - (S.card : Int)) ^ 2) ≤
        ∑ c : Fin M → Fin Q, 4 * ((Q ^ d : Int) * (X c : Int) - (S.card : Int)) ^ 2 := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Bad) ?_
      intro c _ _
      positivity
    have h3 : (∑ c : Fin M → Fin Q, 4 * ((Q ^ d : Int) * (X c : Int) - (S.card : Int)) ^ 2) =
        4 * ∑ c : Fin M → Fin Q, ((Q ^ d : Int) * (X c : Int) - (S.card : Int)) ^ 2 :=
      (Finset.mul_sum _ _ _).symm
    exact (h1.trans h2).trans (by rw [h3]; linarith)
  have hbad_nat : Bad.card * (S.card * S.card) ≤ (4 * d * L * Q ^ d * Q ^ M) * S.card := by
    have hbad_int' : ((Bad.card * (S.card * S.card) : Nat) : Int) ≤
        (((4 * d * L * Q ^ d * Q ^ M) * S.card : Nat) : Int) := by
      push_cast
      linarith
    exact_mod_cast hbad_int'
  have hmul : (Bad.card * S.card) * S.card ≤ (4 * d * L * Q ^ d * Q ^ M) * S.card := by
    rw [Nat.mul_assoc]; exact hbad_nat
  exact Nat.le_of_mul_le_mul_right hmul hSpos

/-- Maximum low-degree threshold `D(k) = 2 * (k + 2)` for a length-`k * n` Boolean BP. -/
def ajtai05D (k : Nat) : Nat := 2 * (k + 2)

/-- Backward-recursive degree-stratification density exponent `a(D, idx)` (`idx = D - d`). -/
def ajtai05StratA (D : Nat) : Nat → Nat
  | 0 => D + 4
  | idx + 1 =>
      let a := ajtai05StratA D idx
      let b := 3 * a + 6 * D + 200
      2 * a + (D + 1) * b + D + 20

/-- Backward-recursive coloring-alphabet exponent `b(D, idx) = 3 * a(D, idx) + 6 * D + 200`. -/
def ajtai05StratB (D idx : Nat) : Nat :=
  3 * ajtai05StratA D idx + 6 * D + 200

/-- Maximum density exponent across all degree strata `d ∈ {1, ..., D(k)}`. -/
def ajtai05MaxA (k : Nat) : Nat := ajtai05StratA (ajtai05D k) (ajtai05D k)

/-- Maximum coloring-alphabet exponent across all degree strata `d ∈ {1, ..., D(k)}`. -/
def ajtai05MaxB (k : Nat) : Nat := ajtai05StratB (ajtai05D k) (ajtai05D k)

/-- Number of time epochs `M(k)` used in Ajtai's degree-stratified rectangle extraction. -/
def ajtai05Epochs (k : Nat) : Nat :=
  256 * ajtai05D k * (k + 2) * 2 ^ (ajtai05MaxA k + 2 + ajtai05D k * ajtai05MaxB k)

/-- Explicit size-exponent denominator `C(k)` in Ajtai's linear-time exponential size lower bound:
any length-`k * n` Boolean BP of size `≤ 2 ^ (n / ajtai05SizeExpDiv k)` admits a dense ordered
monochromatic embedded rectangle. -/
def ajtai05SizeExpDiv (k : Nat) : Nat :=
  let D := ajtai05D k
  let Rmax := ajtai05MaxA k + D * ajtai05MaxB k + 25
  2 ^ 20 * (ajtai05Epochs k + 1) * Rmax ^ 2 * 2 ^ (ajtai05MaxA k + D * ajtai05MaxB k + 6)

/-- Explicit minimum input length `N₀(k)` for Ajtai's linear-time embedded-rectangle extraction. -/
def ajtai05MinN (k : Nat) : Nat :=
  1024 * ajtai05SizeExpDiv k * ajtai05SizeExpDiv k

/-- Monotonicity of `ajtai05StratA D` in `idx`. -/
theorem ajtai05StratA_mono (D : Nat) : ∀ {i j : Nat}, i ≤ j → ajtai05StratA D i ≤ ajtai05StratA D j := by
  intro i j hij
  induction hij with
  | refl => exact le_rfl
  | @step m _ ih =>
      refine ih.trans ?_
      change ajtai05StratA D m ≤
        2 * ajtai05StratA D m + (D + 1) * (3 * ajtai05StratA D m + 6 * D + 200) + D + 20
      omega

/-- Monotonicity of `ajtai05StratB D` in `idx`. -/
theorem ajtai05StratB_mono (D : Nat) {i j : Nat} (hij : i ≤ j) :
    ajtai05StratB D i ≤ ajtai05StratB D j := by
  unfold ajtai05StratB
  have := ajtai05StratA_mono D hij
  omega

/-- Every stratum exponent satisfies `D + 4 ≤ ajtai05StratA D idx`. -/
theorem ajtai05StratA_ge (D idx : Nat) : D + 4 ≤ ajtai05StratA D idx :=
  ajtai05StratA_mono D (Nat.zero_le idx)

/-- **Stratified Degree Selection Lemma:**
For any visible `BoolBP n` of length `M * L ≤ (k + 2) * n` and any nonempty `G : Finset (Input n)`,
there exists a smallest degree `d ∈ {1, ..., D}` (`D = 2 * (k + 2)`) whose total `degVars` mass
across `G` is at least `G.card * n / 2 ^ (ajtai05StratA D (D - d))`, while every smaller degree
`1 ≤ j < d` has strictly less than `G.card * n / 2 ^ (ajtai05StratA D (D - j))`. -/
theorem ajtai05_exists_stratified_degree {n k M L : Nat} (B : BoolBP n)
    (hL : 0 < L) (hlen : B.length = M * L) (hvis : B.IsVisible)
    (hML : M * L ≤ (k + 2) * n)
    (G : Finset (Input n)) (hG : 0 < G.card) (hn : 1 ≤ n) :
    let D := ajtai05D k
    ∃ d : Nat, 1 ≤ d ∧ d ≤ D ∧
      G.card * n ≤ 2 ^ (ajtai05StratA D (D - d)) *
        (∑ x ∈ G, (degVars (M := M) (L := L) B d x).card) ∧
      ∀ j : Nat, 1 ≤ j → j < d →
        2 ^ (ajtai05StratA D (D - j)) *
          (∑ x ∈ G, (degVars (M := M) (L := L) B j x).card) < G.card * n := by
  classical
  intro D
  have hlow_x : ∀ x : Input n,
      n ≤ 2 * ∑ d ∈ Finset.Icc 1 D, (degVars (M := M) (L := L) B d x).card := by
    intro x
    let low := (Finset.univ : Finset (Fin n)).filter (fun v => varDegree B M L x v ≤ D)
    let hi := (Finset.univ : Finset (Fin n)).filter (fun v => D < varDegree B M L x v)
    have hdisj : Disjoint low hi := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      have h1 := (Finset.mem_filter.mp hv1).2
      have h2 := (Finset.mem_filter.mp hv2).2
      omega
    have hunion : low ∪ hi = Finset.univ := by
      ext v
      simp only [Finset.mem_union, Finset.mem_univ, iff_true, low, hi, Finset.mem_filter, true_and]
      omega
    have hpart : low.card + hi.card = n := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have hhi_bound : (D + 1) * hi.card ≤ M * L := by
      calc
        (D + 1) * hi.card = ∑ _v ∈ hi, (D + 1) := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
        _ ≤ ∑ v ∈ hi, varDegree B M L x v :=
              Finset.sum_le_sum fun v hv => (Finset.mem_filter.mp hv).2
        _ ≤ ∑ v : Fin n, varDegree B M L x v :=
              Finset.sum_le_sum_of_subset (Finset.subset_univ hi)
        _ ≤ M * L := sum_varDegree_le B M L x
    have hD_eq : D = 2 * (k + 2) := rfl
    have hhi_half : 2 * hi.card ≤ n := by
      have : (2 * (k + 2) + 1) * hi.card ≤ (k + 2) * n := by
        rw [← hD_eq]; exact hhi_bound.trans hML
      have hk2 : 0 < k + 2 := by omega
      have hmul : (k + 2) * (2 * hi.card) ≤ (k + 2) * n := by
        have : (k + 2) * (2 * hi.card) ≤ (2 * (k + 2) + 1) * hi.card := by nlinarith
        exact this.trans ‹_›
      exact Nat.le_of_mul_le_mul_left hmul hk2
    have hlow_eq : low.card = ∑ d ∈ Finset.Icc 1 D, (degVars (M := M) (L := L) B d x).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext v
        simp only [Finset.mem_biUnion, Finset.mem_Icc, degVars, low, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · intro hle
          have hpos := varDegree_pos_of_visible B M L hL hlen hvis x v
          exact ⟨varDegree B M L x v, ⟨hpos, hle⟩, rfl⟩
        · rintro ⟨d, ⟨_, hd⟩, heq⟩
          omega
      · intro d₁ _ d₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        exact hne ((Finset.mem_filter.mp hv1).2.symm.trans (Finset.mem_filter.mp hv2).2)
    omega
  -- Prove at least one `d ∈ Icc 1 D` meets the threshold.
  have hex : ∃ d ∈ Finset.Icc 1 D,
      G.card * n ≤ 2 ^ (ajtai05StratA D (D - d)) *
        (∑ x ∈ G, (degVars (M := M) (L := L) B d x).card) := by
    by_contra hnone
    push Not at hnone
    have hsum_low : G.card * n ≤
        2 * ∑ d ∈ Finset.Icc 1 D, ∑ x ∈ G, (degVars (M := M) (L := L) B d x).card := by
      rw [Finset.sum_comm]
      calc
        G.card * n = ∑ _x ∈ G, n := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ x ∈ G, 2 * ∑ d ∈ Finset.Icc 1 D, (degVars (M := M) (L := L) B d x).card :=
              Finset.sum_le_sum fun x _ => hlow_x x
        _ = 2 * ∑ x ∈ G, ∑ d ∈ Finset.Icc 1 D, (degVars (M := M) (L := L) B d x).card :=
              (Finset.mul_sum _ _ _).symm
    have hmul_sum : 2 ^ (D + 4) * (∑ d ∈ Finset.Icc 1 D,
        ∑ x ∈ G, (degVars (M := M) (L := L) B d x).card) < D * (G.card * n) := by
      rw [Finset.mul_sum]
      have hne_Icc : (Finset.Icc 1 D).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by dsimp [D, ajtai05D]; omega⟩⟩
      calc
        ∑ d ∈ Finset.Icc 1 D, 2 ^ (D + 4) * (∑ x ∈ G, (degVars (M := M) (L := L) B d x).card)
            < ∑ _d ∈ Finset.Icc 1 D, G.card * n := by
              refine Finset.sum_lt_sum_of_nonempty hne_Icc fun d hd => ?_
              have hge := ajtai05StratA_ge D (D - d)
              have hpow := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hge
              exact (Nat.mul_le_mul_right _ hpow).trans_lt (hnone d hd)
        _ = (Finset.Icc 1 D).card * (G.card * n) := by rw [Finset.sum_const, smul_eq_mul]
        _ = D * (G.card * n) := by simp
    have h2D : 2 * D < 2 ^ (D + 4) := by
      have hlt : D < 2 ^ D := Nat.lt_two_pow_self
      have hpow : 2 ^ (D + 4) = 16 * 2 ^ D := by rw [Nat.pow_add]; ring
      omega
    have hgn_pos : 0 < G.card * n := Nat.mul_pos hG hn
    have hcontra : 2 ^ (D + 4) * (G.card * n) < 2 ^ (D + 4) * (G.card * n) := by
      calc
        2 ^ (D + 4) * (G.card * n)
            ≤ 2 ^ (D + 4) * (2 * ∑ d ∈ Finset.Icc 1 D,
                ∑ x ∈ G, (degVars (M := M) (L := L) B d x).card) :=
              Nat.mul_le_mul_left _ hsum_low
        _ = 2 * (2 ^ (D + 4) * ∑ d ∈ Finset.Icc 1 D,
                ∑ x ∈ G, (degVars (M := M) (L := L) B d x).card) := by ring
        _ < 2 * (D * (G.card * n)) := Nat.mul_lt_mul_of_pos_left hmul_sum (by omega)
        _ = (2 * D) * (G.card * n) := by ring
        _ < 2 ^ (D + 4) * (G.card * n) := Nat.mul_lt_mul_of_pos_right h2D hgn_pos
    exact lt_irrefl _ hcontra
  -- Pick the minimal `d` in `Finset.Icc 1 D` meeting the threshold.
  let goodD := (Finset.Icc 1 D).filter (fun d =>
    G.card * n ≤ 2 ^ (ajtai05StratA D (D - d)) *
      (∑ x ∈ G, (degVars (M := M) (L := L) B d x).card))
  have hgood_ne : goodD.Nonempty := by
    obtain ⟨d, hd, hcond⟩ := hex
    exact ⟨d, Finset.mem_filter.mpr ⟨hd, hcond⟩⟩
  obtain ⟨d, hd_mem, hd_min⟩ := Finset.exists_min_image goodD id hgood_ne
  obtain ⟨hd_Icc, hd_cond⟩ := Finset.mem_filter.mp hd_mem
  obtain ⟨hd1, hdD⟩ := Finset.mem_Icc.mp hd_Icc
  refine ⟨d, hd1, hdD, hd_cond, fun j hj1 hjd => ?_⟩
  by_contra hge
  push Not at hge
  have hj_mem : j ∈ goodD := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, by omega⟩, hge⟩
  have hle := hd_min j hj_mem
  dsimp only [id] at hle
  omega

/-- Pure-`Nat` Markov inequality: `B * |{a ∈ S | B < f a}| ≤ ∑ a ∈ S, f a`. -/
private theorem markov_gt_nat {α : Type*} (S : Finset α) (f : α → Nat) (B : Nat) :
    B * (S.filter (fun a => B < f a)).card ≤ ∑ a ∈ S, f a := by
  calc
    B * (S.filter (fun a => B < f a)).card
        = ∑ _a ∈ S.filter (fun a => B < f a), B := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    _ ≤ ∑ a ∈ S.filter (fun a => B < f a), f a :=
          Finset.sum_le_sum fun a ha => Nat.le_of_lt (Finset.mem_filter.mp ha).2
    _ ≤ ∑ a ∈ S, f a := Finset.sum_le_sum_of_subset (Finset.filter_subset _ S)

/-- **Median-Split Ordered Half-Subsets Lemma:**
Given disjoint finsets `V₁, V₂ : Finset (Fin n)` each of size `≥ 2 * q` (`1 ≤ q`), there exist
`q`-element subsets `W₁, W₂` (either `W₁ ⊆ V₁, W₂ ⊆ V₂` or `W₁ ⊆ V₂, W₂ ⊆ V₁`) with every element
of `W₁` strictly smaller than every element of `W₂`. -/
theorem exists_ordered_half_subsets {n q : Nat} (hq : 1 ≤ q)
    {V₁ V₂ : Finset (Fin n)} (hdisj : Disjoint V₁ V₂)
    (hV₁ : 2 * q ≤ V₁.card) (hV₂ : 2 * q ≤ V₂.card) :
    (∃ W₁ ⊆ V₁, ∃ W₂ ⊆ V₂, W₁.card = q ∧ W₂.card = q ∧ ∀ i ∈ W₁, ∀ j ∈ W₂, i < j) ∨
    (∃ W₁ ⊆ V₂, ∃ W₂ ⊆ V₁, W₁.card = q ∧ W₂.card = q ∧ ∀ i ∈ W₁, ∀ j ∈ W₂, i < j) := by
  let e₁ : Fin V₁.card ↪o Fin n := V₁.orderEmbOfFin rfl
  let e₂ : Fin V₂.card ↪o Fin n := V₂.orderEmbOfFin rfl
  let a : Fin n := e₁ ⟨q - 1, by omega⟩
  let b : Fin n := e₂ ⟨q - 1, by omega⟩
  have ha : a ∈ V₁ := Finset.orderEmbOfFin_mem V₁ rfl _
  have hb : b ∈ V₂ := Finset.orderEmbOfFin_mem V₂ rfl _
  have hne : a ≠ b := fun heq => Finset.disjoint_left.mp hdisj ha (heq ▸ hb)
  have hmk : ∀ (A B : Finset (Fin n)) (hA : 2 * q ≤ A.card) (hB : 2 * q ≤ B.card),
      (A.orderEmbOfFin rfl) ⟨q - 1, by omega⟩ < (B.orderEmbOfFin rfl) ⟨q - 1, by omega⟩ →
      ∃ W₁ ⊆ A, ∃ W₂ ⊆ B, W₁.card = q ∧ W₂.card = q ∧ ∀ i ∈ W₁, ∀ j ∈ W₂, i < j := by
    intro A B hA hB hlt
    let fA : Fin q → Fin n := fun j => (A.orderEmbOfFin rfl) ⟨j.val, by omega⟩
    let fB : Fin q → Fin n := fun j => (B.orderEmbOfFin rfl) ⟨q - 1 + j.val, by omega⟩
    have hfA_inj : Function.Injective fA := fun j₁ j₂ heq => by
      have h1 := (A.orderEmbOfFin rfl).injective heq
      exact Fin.ext (by simpa using congrArg Fin.val h1)
    have hfB_inj : Function.Injective fB := fun j₁ j₂ heq => by
      have h1 := (B.orderEmbOfFin rfl).injective heq
      exact Fin.ext (by have := congrArg Fin.val h1; dsimp at this; omega)
    let W₁ := (Finset.univ : Finset (Fin q)).image fA
    let W₂ := (Finset.univ : Finset (Fin q)).image fB
    refine ⟨W₁, ?_, W₂, ?_, ?_, ?_, ?_⟩
    · intro x hx; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.orderEmbOfFin_mem A rfl _
    · intro x hx; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.orderEmbOfFin_mem B rfl _
    · rw [Finset.card_image_of_injective _ hfA_inj]; simp
    · rw [Finset.card_image_of_injective _ hfB_inj]; simp
    · intro i hi j hj
      obtain ⟨i', _, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨j', _, rfl⟩ := Finset.mem_image.mp hj
      have h1 : fA i' ≤ (A.orderEmbOfFin rfl) ⟨q - 1, by omega⟩ :=
        (A.orderEmbOfFin rfl).monotone (Fin.mk_le_mk.mpr (by have := i'.isLt; omega))
      have h2 : (B.orderEmbOfFin rfl) ⟨q - 1, by omega⟩ ≤ fB j' :=
        (B.orderEmbOfFin rfl).monotone (Fin.mk_le_mk.mpr (by omega))
      exact lt_of_le_of_lt h1 (lt_of_lt_of_le hlt h2)
  rcases lt_or_gt_of_ne hne with hab | hba
  · exact Or.inl (hmk V₁ V₂ hV₁ hV₂ hab)
  · exact Or.inr (hmk V₂ V₁ hV₂ hV₁ hba)

/-- **Subcube Slice Pigeonhole Lemma:**
Given `W ⊆ V` (`W.card = q`) and a family `H : Finset (Input n)` of inputs that all agree with
`x` outside `V`, there exists a fixed assignment `ζ : (V \ W) → Bool` whose fiber
`Y = {η : W → Bool | override (override x (V \ W) ζ) W η ∈ H}` satisfies
`H.card ≤ Y.card * 2 ^ (V.card - q)`. -/
theorem slice_pigeonhole {n q : Nat} {V W : Finset (Fin n)} (hWV : W ⊆ V) (hWq : W.card = q)
    (x : Input n) (H : Finset (Input n))
    (hH_agree : ∀ z ∈ H, ∀ v : Fin n, v ∉ V → z v = x v) :
    ∃ ζ : (V \ W : Finset (Fin n)) → Bool,
      let Y := (Finset.univ : Finset (W → Bool)).filter
        (fun η => override (override x (V \ W) ζ) W η ∈ H)
      H.card ≤ Y.card * 2 ^ (V.card - q) := by
  classical
  let slice : ((V \ W : Finset (Fin n)) → Bool) → Finset (W → Bool) := fun ζ =>
    (Finset.univ : Finset (W → Bool)).filter (fun η => override (override x (V \ W) ζ) W η ∈ H)
  let pairMap : Input n → ((V \ W : Finset (Fin n)) → Bool) × (W → Bool) := fun z =>
    (fun v => z v.1, fun w => z w.1)
  have hinj : Set.InjOn pairMap (H : Set (Input n)) := by
    intro z₁ hz₁ z₂ hz₂ heq
    funext v
    by_cases hvW : v ∈ W
    · exact congrFun (Prod.mk.inj heq).2 ⟨v, hvW⟩
    · by_cases hvV : v ∈ V
      · exact congrFun (Prod.mk.inj heq).1 ⟨v, Finset.mem_sdiff.mpr ⟨hvV, hvW⟩⟩
      · exact (hH_agree z₁ (Finset.mem_coe.mp hz₁) v hvV).trans
          (hH_agree z₂ (Finset.mem_coe.mp hz₂) v hvV).symm
  have himg_sub : H.image pairMap ⊆
      (Finset.univ : Finset ((V \ W : Finset (Fin n)) → Bool)).biUnion
        (fun ζ => (slice ζ).image (fun η => (ζ, η))) := by
    intro p hp
    obtain ⟨z, hzH, rfl⟩ := Finset.mem_image.mp hp
    refine Finset.mem_biUnion.mpr ⟨fun v => z v.1, Finset.mem_univ _, ?_⟩
    refine Finset.mem_image.mpr ⟨fun w => z w.1, ?_, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hrec : override (override x (V \ W) (fun v => z v.1)) W (fun w => z w.1) = z := by
      funext v
      by_cases hvW : v ∈ W
      · simp [hvW]
      · by_cases hvV : v ∈ V
        · have hvsd : v ∈ V \ W := Finset.mem_sdiff.mpr ⟨hvV, hvW⟩
          simp [hvW, hvsd]
        · have hvsd : v ∉ V \ W := fun h => hvV (Finset.mem_sdiff.mp h).1
          simp [hvW, hvsd, hH_agree z hzH v hvV]
    rw [hrec]
    exact hzH
  have hne : (Finset.univ : Finset ((V \ W : Finset (Fin n)) → Bool)).Nonempty :=
    ⟨fun _ => false, Finset.mem_univ _⟩
  obtain ⟨ζ₀, _, hζ₀_max⟩ := Finset.exists_max_image _ (fun ζ => (slice ζ).card) hne
  refine ⟨ζ₀, ?_⟩
  have hsd_card : (V \ W).card = V.card - q := by
    rw [Finset.card_sdiff_of_subset hWV, hWq]
  have hcard_univ : (Finset.univ : Finset ((V \ W : Finset (Fin n)) → Bool)).card =
      2 ^ (V.card - q) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hsd_card]
  calc
    H.card = (H.image pairMap).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ ((Finset.univ : Finset ((V \ W : Finset (Fin n)) → Bool)).biUnion
          (fun ζ => (slice ζ).image (fun η => (ζ, η)))).card := Finset.card_le_card himg_sub
    _ ≤ ∑ ζ : (V \ W : Finset (Fin n)) → Bool, ((slice ζ).image (fun η => (ζ, η))).card :=
          Finset.card_biUnion_le
    _ ≤ ∑ ζ : (V \ W : Finset (Fin n)) → Bool, (slice ζ).card :=
          Finset.sum_le_sum fun ζ _ => Finset.card_image_le
    _ ≤ ∑ _ζ : (V \ W : Finset (Fin n)) → Bool, (slice ζ₀).card :=
          Finset.sum_le_sum fun ζ _ => hζ₀_max ζ (Finset.mem_univ ζ)
    _ = (Finset.univ : Finset ((V \ W : Finset (Fin n)) → Bool)).card * (slice ζ₀).card := by
          rw [Finset.sum_const, smul_eq_mul]
    _ = (slice ζ₀).card * 2 ^ (V.card - q) := by rw [hcard_univ, Nat.mul_comm]

/-- Low-degree variables strictly below stratum `d` on input `x`. -/
def lowDegVars {n M L : Nat} (B : BoolBP n) (d : Nat) (x : Input n) : Finset (Fin n) :=
  Finset.univ.filter (fun v => varDegree B M L x v < d)

/-- Helper: `2 ^ 34 * (a + D * b + 25) ^ 3 * D * 2 ^ (a + D + 1) ≤ 2 ^ b`
for `b = 3 * a + 6 * D + 200` and `1 ≤ D`. -/
private theorem stratB_dominates_poly {D a : Nat} (hD : 1 ≤ D) :
    let b := 3 * a + 6 * D + 200
    2 ^ 34 * (a + D * b + 25) ^ 3 * D * 2 ^ (a + D + 1) ≤ 2 ^ b := by
  intro b
  have hlin8 : a + D * b + 25 ≤ 8 * D * (a + D + 100) := by
    have haD : a ≤ D * a := Nat.le_mul_of_pos_left a hD
    have h1 : D * b = 3 * (D * a) + 6 * (D * D) + 200 * D := by dsimp [b]; ring
    have h2 : 8 * D * (a + D + 100) = 8 * (D * a) + 8 * (D * D) + 800 * D := by ring
    omega
  have hcube_aD : (a + D + 100) ^ 3 ≤ 2 ^ (a + D + 100) :=
    cube_le_pow_two (a + D + 100) (by omega)
  have hD_pow : D ≤ 2 ^ D := Nat.le_of_lt Nat.lt_two_pow_self
  have hD4_pow : D ^ 4 ≤ 2 ^ (4 * D) := by
    calc
      D ^ 4 ≤ (2 ^ D) ^ 4 := Nat.pow_le_pow_left hD_pow 4
      _ = 2 ^ (4 * D) := by rw [← Nat.pow_mul, Nat.mul_comm]
  have hcube_lin : (a + D * b + 25) ^ 3 * D ≤ 2 ^ 9 * 2 ^ (4 * D) * 2 ^ (a + D + 100) := by
    calc
      (a + D * b + 25) ^ 3 * D
          ≤ (8 * D * (a + D + 100)) ^ 3 * D :=
            Nat.mul_le_mul_right D (Nat.pow_le_pow_left hlin8 3)
      _ = 2 ^ 9 * D ^ 4 * (a + D + 100) ^ 3 := by ring
      _ ≤ 2 ^ 9 * 2 ^ (4 * D) * 2 ^ (a + D + 100) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hD4_pow) hcube_aD
  calc
    2 ^ 34 * (a + D * b + 25) ^ 3 * D * 2 ^ (a + D + 1)
        = 2 ^ 34 * ((a + D * b + 25) ^ 3 * D) * 2 ^ (a + D + 1) := by ring
    _ ≤ 2 ^ 34 * (2 ^ 9 * 2 ^ (4 * D) * 2 ^ (a + D + 100)) * 2 ^ (a + D + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcube_lin)
    _ = 2 ^ (34 + 9 + 4 * D + (a + D + 100) + (a + D + 1)) := by
          rw [Nat.pow_add, Nat.pow_add, Nat.pow_add, Nat.pow_add]; ring
    _ ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) (by dsimp [b]; omega)

/-- Helper: `a ≤ 2 ^ u` implies `2 ^ (q - δ) ≤ Y` from exact multiplication `Y * K * U ≥ H * 2 ^ q`. -/
private theorem card_ge_pow_sub_of_mul_ge {Y q δ A B : Nat}
    (h1 : B * 2 ^ q ≤ Y * A) (h2 : A ≤ B * 2 ^ δ) (hB : 0 < B) :
    2 ^ (q - δ) ≤ Y := by
  by_cases hq : δ ≤ q
  · have hmul : (B * 2 ^ δ) * 2 ^ (q - δ) ≤ (B * 2 ^ δ) * Y := by
      calc
        (B * 2 ^ δ) * 2 ^ (q - δ)
            = B * (2 ^ δ * 2 ^ (q - δ)) := by ring
        _ = B * 2 ^ q := by rw [← Nat.pow_add, Nat.add_sub_cancel' hq]
        _ ≤ Y * A := h1
        _ ≤ Y * (B * 2 ^ δ) := Nat.mul_le_mul_left Y h2
        _ = (B * 2 ^ δ) * Y := Nat.mul_comm _ _
    exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos hB (Nat.pow_pos (by omega)))
  · have h0 : q - δ = 0 := Nat.sub_eq_zero_of_le (by omega)
    rw [h0, Nat.pow_zero]
    by_contra hY0
    have hYz : Y = 0 := by omega
    rw [hYz, Nat.zero_mul] at h1
    have hpos : 0 < B * 2 ^ q := Nat.mul_pos hB (Nat.pow_pos (by omega))
    omega

/-- Good-coloring predicate for Ajtai's degree-stratified epoch partition: both chosen
color classes carry large degree-`d` cores, bounded registers, bounded high-degree bridges,
and the input `x` has bounded low-degree variable count. -/
private def isGoodColoring {n M Q : Nat} (B' : BoolBP n) (L d D k a aPrev : Nat)
    (v₀ v₁ : Fin Q) (c : Fin M → Fin Q) (x : Input n) : Prop :=
  n ≤ 2 * Q ^ d * 2 ^ (a + 1) *
      ((degVars (M := M) (L := L) B' d x).filter
        (fun v => v ∈ core B' M L (colorClass c v₀) x)).card ∧
  n ≤ 2 * Q ^ d * 2 ^ (a + 1) *
      ((degVars (M := M) (L := L) B' d x).filter
        (fun v => v ∈ core B' M L (colorClass c v₁) x)).card ∧
  (register B' M L (colorClass c v₀) x).card * Q ≤ 100 * (k + 2) * n ∧
  (register B' M L (colorClass c v₁) x).card * Q ≤ 100 * (k + 2) * n ∧
  (highDegBridge B' L (colorClass c v₀) (colorClass c v₁) d x).card * Q ^ (d + 1) ≤
      100 * n * 2 ^ (d + 1) ∧
  2 ^ aPrev * (lowDegVars (M := M) (L := L) B' d x).card ≤ 100 * D * 2 ^ (a + 1) * n

open Classical in
/-- Joint averaging over colorings `c : Fin M → Fin Q` and inputs `x ∈ G₁` yields a single
coloring `c₀` that is simultaneously good for at least half of `G₁`. -/
private theorem exists_good_coloring_subset {n M Q : Nat}
    (B' : BoolBP n) (L d D k a aPrev : Nat)
    (v₀ v₁ : Fin Q) (hv01 : v₀ ≠ v₁)
    (hn_pos : 1 ≤ n) (hM_pos : 1 ≤ M) (hL_pos : 1 ≤ L)
    (hQ_ge2 : 2 ≤ Q) (hd1 : 1 ≤ d) (h2d_le_M : 2 * d ≤ M)
    (hD_pos : 1 ≤ D) (hML_le : M * L ≤ (k + 2) * n)
    (hB'_len : B'.length = M * L) (hB'_vis : B'.IsVisible)
    (G₁ : Finset (Input n))
    (hG₁_deg : ∀ x ∈ G₁, n ≤ 2 ^ (a + 1) * (degVars (M := M) (L := L) B' d x).card)
    (hcheb_cap : 100 * d * L * Q ^ d * 2 ^ (a + 1) ≤ n)
    (hlow_sum : 2 ^ aPrev * (∑ x ∈ G₁, (lowDegVars (M := M) (L := L) B' d x).card) ≤
      D * 2 ^ (a + 1) * G₁.card * n) :
    ∃ c₀ : Fin M → Fin Q,
      G₁.card ≤ 2 * (G₁.filter (fun x => isGoodColoring B' L d D k a aPrev v₀ v₁ c₀ x)).card := by
  classical
  let isGood := isGoodColoring (M := M) B' L d D k a aPrev v₀ v₁
  let badPairCount := ∑ c : Fin M → Fin Q, (G₁.filter (fun x => ¬ isGood c x)).card
  have hbad_tot : 100 * badPairCount ≤ 12 * G₁.card * Q ^ M := by
    have hswap : badPairCount =
        ∑ x ∈ G₁, ((Finset.univ : Finset (Fin M → Fin Q)).filter (fun c => ¬ isGood c x)).card := by
      dsimp only [badPairCount]
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
    rw [hswap]
    let badLow := G₁.filter (fun x =>
      100 * D * 2 ^ (a + 1) * n < 2 ^ aPrev * (lowDegVars (M := M) (L := L) B' d x).card)
    have hbadLow : 100 * badLow.card ≤ G₁.card := by
      have hm := markov_gt_nat G₁ (fun x => 2 ^ aPrev * (lowDegVars (M := M) (L := L) B' d x).card)
        (100 * D * 2 ^ (a + 1) * n)
      have hsum_eq : (∑ x ∈ G₁, 2 ^ aPrev * (lowDegVars (M := M) (L := L) B' d x).card) =
          2 ^ aPrev * ∑ x ∈ G₁, (lowDegVars (M := M) (L := L) B' d x).card :=
        (Finset.mul_sum _ _ _).symm
      rw [hsum_eq] at hm
      have hpos_f : 0 < D * 2 ^ (a + 1) * n := by positivity
      have hle : (100 * badLow.card) * (D * 2 ^ (a + 1) * n) ≤ G₁.card * (D * 2 ^ (a + 1) * n) := by
        calc
          (100 * badLow.card) * (D * 2 ^ (a + 1) * n)
              = (100 * D * 2 ^ (a + 1) * n) * badLow.card := by ring
          _ ≤ 2 ^ aPrev * ∑ x ∈ G₁, (lowDegVars (M := M) (L := L) B' d x).card := hm
          _ ≤ D * 2 ^ (a + 1) * G₁.card * n := hlow_sum
          _ = G₁.card * (D * 2 ^ (a + 1) * n) := by ring
      exact Nat.le_of_mul_le_mul_right hle hpos_f
    have hper_x : ∀ x ∈ G₁,
        100 * ((Finset.univ : Finset (Fin M → Fin Q)).filter (fun c => ¬ isGood c x)).card ≤
          11 * Q ^ M + if x ∈ badLow then 100 * Q ^ M else 0 := by
      intro x hx
      have hSx : n ≤ 2 ^ (a + 1) * (degVars (M := M) (L := L) B' d x).card := hG₁_deg x hx
      have hch_v : ∀ val : Fin Q,
          100 * ((Finset.univ : Finset (Fin M → Fin Q)).filter (fun c =>
            ¬ (n ≤ 2 * Q ^ d * 2 ^ (a + 1) *
              ((degVars (M := M) (L := L) B' d x).filter
                (fun v => v ∈ core B' M L (colorClass c val) x)).card))).card ≤ 4 * Q ^ M := by
        intro val
        have hsub : (Finset.univ : Finset (Fin M → Fin Q)).filter (fun c =>
            ¬ (n ≤ 2 * Q ^ d * 2 ^ (a + 1) *
              ((degVars (M := M) (L := L) B' d x).filter
                (fun v => v ∈ core B' M L (colorClass c val) x)).card)) ⊆
            (Finset.univ : Finset (Fin M → Fin Q)).filter (fun c =>
              2 * Q ^ d * ((degVars (M := M) (L := L) B' d x).filter
                (fun v => v ∈ core B' M L (colorClass c val) x)).card <
              (degVars (M := M) (L := L) B' d x).card) := by
          intro c hc
          have hnot := (Finset.mem_filter.mp hc).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ c, ?_⟩
          by_contra hge
          push Not at hge
          apply hnot
          calc
            n ≤ 2 ^ (a + 1) * (degVars (M := M) (L := L) B' d x).card := hSx
            _ ≤ 2 ^ (a + 1) * (2 * Q ^ d * ((degVars (M := M) (L := L) B' d x).filter
                  (fun v => v ∈ core B' M L (colorClass c val) x)).card) :=
                Nat.mul_le_mul_left _ hge
            _ = 2 * Q ^ d * 2 ^ (a + 1) * ((degVars (M := M) (L := L) B' d x).filter
                  (fun v => v ∈ core B' M L (colorClass c val) x)).card := by ring
        have hcheb := chebyshev_core_lower_bound B' hL_pos hB'_len hB'_vis (by omega) h2d_le_M x val
        dsimp only at hcheb
        have hmul : (100 * ((Finset.univ : Finset (Fin M → Fin Q)).filter (fun c =>
            2 * Q ^ d * ((degVars (M := M) (L := L) B' d x).filter
              (fun v => v ∈ core B' M L (colorClass c val) x)).card <
            (degVars (M := M) (L := L) B' d x).card)).card) * n ≤ (4 * Q ^ M) * n := by
          calc
            (100 * ((Finset.univ : Finset (Fin M → Fin Q)).filter _).card) * n
                ≤ (100 * ((Finset.univ : Finset (Fin M → Fin Q)).filter _).card) *
                    (2 ^ (a + 1) * (degVars (M := M) (L := L) B' d x).card) :=
                  Nat.mul_le_mul_left _ hSx
            _ = 100 * 2 ^ (a + 1) * (((Finset.univ : Finset (Fin M → Fin Q)).filter _).card *
                  (degVars (M := M) (L := L) B' d x).card) := by ring
            _ ≤ 100 * 2 ^ (a + 1) * (4 * d * L * Q ^ d * Q ^ M) := Nat.mul_le_mul_left _ hcheb
            _ = 4 * Q ^ M * (100 * d * L * Q ^ d * 2 ^ (a + 1)) := by ring
            _ ≤ 4 * Q ^ M * n := Nat.mul_le_mul_left _ hcheb_cap
        exact (Nat.mul_le_mul_left 100 (Finset.card_le_card hsub)).trans
          (Nat.le_of_mul_le_mul_right hmul hn_pos)
      have hreg_v : ∀ val : Fin Q,
          100 * ((Finset.univ : Finset (Fin M → Fin Q)).filter (fun c =>
            ¬ ((register B' M L (colorClass c val) x).card * Q ≤ 100 * (k + 2) * n))).card ≤ Q ^ M := by
        intro val
        have hm := markov_gt_nat (Finset.univ : Finset (Fin M → Fin Q))
          (fun c => (register B' M L (colorClass c val) x).card * Q) (100 * (k + 2) * n)
        rw [← Finset.sum_mul] at hm
        have hsum := sum_register_card_colorings (L := L) B' x hM_pos val
        have hpos_kn : 0 < (k + 2) * n := by positivity
        have hmul : (100 * ((Finset.univ : Finset (Fin M → Fin Q)).filter (fun c =>
            100 * (k + 2) * n < (register B' M L (colorClass c val) x).card * Q)).card) * ((k + 2) * n) ≤
            Q ^ M * ((k + 2) * n) := by
          calc
            (100 * ((Finset.univ : Finset (Fin M → Fin Q)).filter _).card) * ((k + 2) * n)
                = (100 * (k + 2) * n) * ((Finset.univ : Finset (Fin M → Fin Q)).filter _).card := by ring
            _ ≤ (∑ c : Fin M → Fin Q, (register B' M L (colorClass c val) x).card) * Q := hm
            _ ≤ (M * L) * Q ^ M := hsum
            _ ≤ ((k + 2) * n) * Q ^ M := Nat.mul_le_mul_right _ hML_le
            _ = Q ^ M * ((k + 2) * n) := Nat.mul_comm _ _
        have hfilt_eq : (Finset.univ : Finset (Fin M → Fin Q)).filter (fun c =>
            ¬ ((register B' M L (colorClass c val) x).card * Q ≤ 100 * (k + 2) * n)) =
            (Finset.univ : Finset (Fin M → Fin Q)).filter (fun c =>
              100 * (k + 2) * n < (register B' M L (colorClass c val) x).card * Q) := by
          ext c; simp
        rw [hfilt_eq]
        exact Nat.le_of_mul_le_mul_right hmul hpos_kn
      have hbr :
          100 * ((Finset.univ : Finset (Fin M → Fin Q)).filter (fun c =>
            ¬ ((highDegBridge B' L (colorClass c v₀) (colorClass c v₁) d x).card * Q ^ (d + 1) ≤
              100 * n * 2 ^ (d + 1)))).card ≤ Q ^ M := by
        have hm := markov_gt_nat (Finset.univ : Finset (Fin M → Fin Q))
          (fun c => (highDegBridge B' L (colorClass c v₀) (colorClass c v₁) d x).card * Q ^ (d + 1))
          (100 * n * 2 ^ (d + 1))
        rw [← Finset.sum_mul] at hm
        have hsum := sum_highDegBridge_colorings (d := d) B' hL_pos hB'_len hB'_vis hQ_ge2 (by omega) x hv01
        have hpos_n2 : 0 < n * 2 ^ (d + 1) := by positivity
        have hmul : (100 * ((Finset.univ : Finset (Fin M → Fin Q)).filter (fun c =>
            100 * n * 2 ^ (d + 1) <
              (highDegBridge B' L (colorClass c v₀) (colorClass c v₁) d x).card * Q ^ (d + 1))).card) *
            (n * 2 ^ (d + 1)) ≤ Q ^ M * (n * 2 ^ (d + 1)) := by
          calc
            (100 * ((Finset.univ : Finset (Fin M → Fin Q)).filter _).card) * (n * 2 ^ (d + 1))
                = (100 * n * 2 ^ (d + 1)) * ((Finset.univ : Finset (Fin M → Fin Q)).filter _).card := by ring
            _ ≤ (∑ c : Fin M → Fin Q,
                  (highDegBridge B' L (colorClass c v₀) (colorClass c v₁) d x).card) * Q ^ (d + 1) := hm
            _ ≤ n * 2 ^ (d + 1) * Q ^ M := hsum
            _ = Q ^ M * (n * 2 ^ (d + 1)) := Nat.mul_comm _ _
        have hfilt_eq : (Finset.univ : Finset (Fin M → Fin Q)).filter (fun c =>
            ¬ ((highDegBridge B' L (colorClass c v₀) (colorClass c v₁) d x).card * Q ^ (d + 1) ≤
              100 * n * 2 ^ (d + 1))) =
            (Finset.univ : Finset (Fin M → Fin Q)).filter (fun c =>
              100 * n * 2 ^ (d + 1) <
                (highDegBridge B' L (colorClass c v₀) (colorClass c v₁) d x).card * Q ^ (d + 1)) := by
          ext c; simp
        rw [hfilt_eq]
        exact Nat.le_of_mul_le_mul_right hmul hpos_n2
      by_cases hxlow : x ∈ badLow
      · simp only [hxlow, ↓reduceIte]
        have hle_univ : ((Finset.univ : Finset (Fin M → Fin Q)).filter (fun c => ¬ isGood c x)).card ≤
            Q ^ M :=
          (Finset.card_filter_le _ _).trans (by simp [Fintype.card_fin])
        omega
      · simp only [hxlow, ↓reduceIte, Nat.add_zero]
        have hlow_ok : 2 ^ aPrev * (lowDegVars (M := M) (L := L) B' d x).card ≤
            100 * D * 2 ^ (a + 1) * n := by
          by_contra hlt
          push Not at hlt
          exact hxlow (Finset.mem_filter.mpr ⟨hx, hlt⟩)
        let S1 := (Finset.univ : Finset (Fin M → Fin Q)).filter (fun c =>
          ¬ (n ≤ 2 * Q ^ d * 2 ^ (a + 1) *
            ((degVars (M := M) (L := L) B' d x).filter (fun v => v ∈ core B' M L (colorClass c v₀) x)).card))
        let S2 := (Finset.univ : Finset (Fin M → Fin Q)).filter (fun c =>
          ¬ (n ≤ 2 * Q ^ d * 2 ^ (a + 1) *
            ((degVars (M := M) (L := L) B' d x).filter (fun v => v ∈ core B' M L (colorClass c v₁) x)).card))
        let S3 := (Finset.univ : Finset (Fin M → Fin Q)).filter (fun c =>
          ¬ ((register B' M L (colorClass c v₀) x).card * Q ≤ 100 * (k + 2) * n))
        let S4 := (Finset.univ : Finset (Fin M → Fin Q)).filter (fun c =>
          ¬ ((register B' M L (colorClass c v₁) x).card * Q ≤ 100 * (k + 2) * n))
        let S5 := (Finset.univ : Finset (Fin M → Fin Q)).filter (fun c =>
          ¬ ((highDegBridge B' L (colorClass c v₀) (colorClass c v₁) d x).card * Q ^ (d + 1) ≤
            100 * n * 2 ^ (d + 1)))
        have hcov : (Finset.univ : Finset (Fin M → Fin Q)).filter (fun c => ¬ isGood c x) ⊆
            S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5 := by
          intro c hc
          have hng := (Finset.mem_filter.mp hc).2
          by_contra hnot
          simp only [Finset.mem_union, S1, S2, S3, S4, S5, Finset.mem_filter, Finset.mem_univ,
            true_and, not_or, not_not] at hnot
          exact hng ⟨hnot.1.1.1.1, hnot.1.1.1.2, hnot.1.1.2, hnot.1.2, hnot.2, hlow_ok⟩
        have hcard_u : ((Finset.univ : Finset (Fin M → Fin Q)).filter (fun c => ¬ isGood c x)).card ≤
            S1.card + S2.card + S3.card + S4.card + S5.card := by
          have h0 := Finset.card_le_card hcov
          have h1 := Finset.card_union_le (S1 ∪ S2 ∪ S3 ∪ S4) S5
          have h2 := Finset.card_union_le (S1 ∪ S2 ∪ S3) S4
          have h3 := Finset.card_union_le (S1 ∪ S2) S3
          have h4 := Finset.card_union_le S1 S2
          omega
        have hc1 : 100 * S1.card ≤ 4 * Q ^ M := hch_v v₀
        have hc2 : 100 * S2.card ≤ 4 * Q ^ M := hch_v v₁
        have hc3 : 100 * S3.card ≤ Q ^ M := hreg_v v₀
        have hc4 : 100 * S4.card ≤ Q ^ M := hreg_v v₁
        have hc5 : 100 * S5.card ≤ Q ^ M := hbr
        omega
    rw [Finset.mul_sum]
    calc
      ∑ x ∈ G₁, 100 * ((Finset.univ : Finset (Fin M → Fin Q)).filter (fun c => ¬ isGood c x)).card
          ≤ ∑ x ∈ G₁, (11 * Q ^ M + if x ∈ badLow then 100 * Q ^ M else 0) :=
            Finset.sum_le_sum hper_x
      _ = (∑ _x ∈ G₁, 11 * Q ^ M) + ∑ x ∈ G₁, if x ∈ badLow then 100 * Q ^ M else 0 :=
            Finset.sum_add_distrib
      _ = G₁.card * (11 * Q ^ M) + badLow.card * (100 * Q ^ M) := by
            rw [Finset.sum_const, smul_eq_mul, ← Finset.sum_filter]
            have hf : G₁.filter (fun x => x ∈ badLow) = badLow := by
              ext x; simp [badLow]
            rw [hf, Finset.sum_const, smul_eq_mul]
      _ = 11 * G₁.card * Q ^ M + (100 * badLow.card) * Q ^ M := by ring
      _ ≤ 11 * G₁.card * Q ^ M + G₁.card * Q ^ M :=
            Nat.add_le_add_left (Nat.mul_le_mul_right _ hbadLow) _
      _ = 12 * G₁.card * Q ^ M := by ring
  have hne_c : (Finset.univ : Finset (Fin M → Fin Q)).Nonempty :=
    ⟨fun _ => v₀, Finset.mem_univ _⟩
  obtain ⟨c₀, _, hc₀_min⟩ := Finset.exists_min_image _
    (fun c : Fin M → Fin Q => (G₁.filter (fun x => ¬ isGood c x)).card) hne_c
  have hmin_le : Q ^ M * (G₁.filter (fun x => ¬ isGood c₀ x)).card ≤ badPairCount := by
    calc
      Q ^ M * (G₁.filter (fun x => ¬ isGood c₀ x)).card
          = ∑ _c : Fin M → Fin Q, (G₁.filter (fun x => ¬ isGood c₀ x)).card := by
            rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fun,
              Fintype.card_fin, Fintype.card_fin]
      _ ≤ ∑ c : Fin M → Fin Q, (G₁.filter (fun x => ¬ isGood c x)).card :=
            Finset.sum_le_sum fun c _ => hc₀_min c (Finset.mem_univ c)
  have hbad_c0 : 2 * (G₁.filter (fun x => ¬ isGood c₀ x)).card ≤ G₁.card := by
    have hQpos : 0 < Q ^ M := Nat.pow_pos (by omega)
    have hmul : (100 * (G₁.filter (fun x => ¬ isGood c₀ x)).card) * Q ^ M ≤
        (12 * G₁.card) * Q ^ M := by
      calc
        (100 * (G₁.filter (fun x => ¬ isGood c₀ x)).card) * Q ^ M
            = 100 * (Q ^ M * (G₁.filter (fun x => ¬ isGood c₀ x)).card) := by ring
        _ ≤ 100 * badPairCount := Nat.mul_le_mul_left 100 hmin_le
        _ ≤ 12 * G₁.card * Q ^ M := hbad_tot
    have hle100 := Nat.le_of_mul_le_mul_right hmul hQpos
    omega
  have hpart_c0 : (G₁.filter (fun x => isGood c₀ x)).card +
      (G₁.filter (fun x => ¬ isGood c₀ x)).card = G₁.card := by
    have hd : Disjoint (G₁.filter (fun x => isGood c₀ x)) (G₁.filter (fun x => ¬ isGood c₀ x)) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hu : G₁.filter (fun x => isGood c₀ x) ∪ G₁.filter (fun x => ¬ isGood c₀ x) = G₁ := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx; by_cases h : isGood c₀ x
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, h⟩
    rw [← Finset.card_union_of_disjoint hd, hu]
  refine ⟨c₀, ?_⟩
  have hgood_c0 : G₁.card ≤ 2 * (G₁.filter (fun x => isGood c₀ x)).card := by omega
  convert hgood_c0

/-- Pure-arithmetic deficit-exponent bound showing that the total multiplicative loss
`3 * 2^K_exp * (4 * 2^(a+1) * sz^(M+1))` across trace classes and `R_i`-subpartitions
is bounded by `2 ^ (q / R_den)`. -/
private theorem ajtai05_loss_bound_aux
    {k n M D d a aPrev b_exp maxA maxB Q r_scale r_out r_sh q R_den C bB bL Umax K_exp sz : Nat}
    (hD_eq : D = ajtai05D k) (hD_pos : 1 ≤ D) (hdD : d ≤ D)
    (ha_le_max : a ≤ maxA) (hb_le_max : b_exp ≤ maxB)
    (hb_eq : b_exp = 3 * a + 6 * D + 200)
    (haPrev_eq : aPrev = 2 * a + (D + 1) * b_exp + D + 20)
    (hQ_eq : Q = 2 ^ b_exp) (hQ_pos : 1 ≤ Q)
    (hr_scale_eq : r_scale = a + d * b_exp + 5)
    (hr_out_eq : r_out = r_scale + 1)
    (hr_sh_eq : r_sh = a + d * b_exp)
    (hq_eq : q = n / 2 ^ r_scale) (_hq_pos : 1 ≤ q)
    (hR_den_eq : R_den = 65536 * (r_out + 16) ^ 2)
    (hC_eq : C = 2 ^ 20 * (M + 1) * (maxA + D * maxB + 25) ^ 2 * 2 ^ (maxA + D * maxB + 6))
    (hC_pos : 1 ≤ C) (hn_ge_C : 1024 * C * C ≤ n)
    (hn_le_q : n ≤ q * 2 ^ (r_scale + 1))
    (hbB_eq : bB = 100 * n * 2 ^ (d + 1) / Q ^ (d + 1))
    (hbL_eq : bL = 100 * D * 2 ^ (a + 1) * n / 2 ^ aPrev)
    (hUmax_eq : Umax = 100 * (k + 2) * n / Q)
    (hK_exp_eq : K_exp = r_sh * bB + 2 * (Umax / 2 ^ r_sh + 1) +
      2 * (r_sh * bL + 2 * (Umax / 2 ^ r_sh + 1)))
    (hsz_le : sz ≤ 2 ^ (2 * (n / C) + 1)) :
    3 * 2 ^ K_exp * (4 * 2 ^ (a + 1) * sz ^ (M + 1)) ≤ 2 ^ (q / R_den) := by
  have hR_den_pos : 0 < R_den := by rw [hR_den_eq]; positivity
  have hK_le : K_exp ≤ q / (2 * R_den) := by
    have hq_big : 2 ^ 16 * R_den ≤ q := by
      have hR_le : r_out + 16 ≤ maxA + D * maxB + 25 := by
        have : d * b_exp ≤ D * maxB := Nat.mul_le_mul hdD hb_le_max
        omega
      have h1 : 2 ^ 16 * R_den * 2 ^ r_scale ≤ n := by
        have h2 : 2 ^ 16 * R_den * 2 ^ r_scale ≤ 1024 * C * C := by
          have hRC : R_den * 2 ^ r_scale ≤ C := by
            rw [hC_eq, hR_den_eq]
            have hsq : (r_out + 16) ^ 2 ≤ (maxA + D * maxB + 25) ^ 2 := Nat.pow_le_pow_left hR_le 2
            have hp : 2 ^ r_scale ≤ 2 ^ (maxA + D * maxB + 6) :=
              Nat.pow_le_pow_right (by omega) (by
                have : d * b_exp ≤ D * maxB := Nat.mul_le_mul hdD hb_le_max
                omega)
            have h32 : 65536 ≤ 2 ^ 20 * (M + 1) := by omega
            exact Nat.mul_le_mul (Nat.mul_le_mul h32 hsq) hp
          have h64 : 2 ^ 16 ≤ 1024 * C := by
            have hC64 : 64 ≤ C := by
              rw [hC_eq]
              have h1 : 64 ≤ 2 ^ 20 * (M + 1) := by omega
              have h2 : 1 ≤ (maxA + D * maxB + 25) ^ 2 := Nat.one_le_pow _ _ (by omega)
              have h3 : 1 ≤ 2 ^ (maxA + D * maxB + 6) := Nat.one_le_pow _ 2 (by omega)
              have h4 : 64 = 64 * 1 * 1 := by ring
              rw [h4]
              exact Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
            omega
          have hmul1 : 2 ^ 16 * R_den * 2 ^ r_scale = 2 ^ 16 * (R_den * 2 ^ r_scale) := by ring
          have hmul2 : (1024 * C) * C = 1024 * C * C := by ring
          rw [hmul1, ← hmul2]
          exact Nat.mul_le_mul h64 hRC
        exact h2.trans hn_ge_C
      rw [hq_eq]
      exact (Nat.le_div_iff_mul_le (Nat.pow_pos (by omega))).mpr h1
    have hdom := stratB_dominates_poly (D := D) (a := a) hD_pos
    have hdom' : 2 ^ 34 * (a + D * b_exp + 25) ^ 3 * D * 2 ^ (a + D + 1) ≤ Q := by
      rw [hQ_eq, hb_eq]; exact hdom
    have hbB_Q_tight : bB * Q ≤ 100 * 2 ^ (a + d + 7) * q := by
      have hQd1 : Q ^ (d + 1) = Q * Q ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
      have h1 : bB * Q ^ (d + 1) ≤ 100 * n * 2 ^ (d + 1) := by rw [hbB_eq]; exact Nat.div_mul_le_self _ _
      have hQd_eq : Q ^ d = 2 ^ (d * b_exp) := by rw [hQ_eq, ← Nat.pow_mul, Nat.mul_comm]
      have h2r : 2 ^ (r_scale + 1) = 2 ^ (a + 6) * Q ^ d := by
        rw [hQd_eq, ← Nat.pow_add]; congr 1; omega
      have h2 : (bB * Q) * Q ^ d ≤ (100 * 2 ^ (a + d + 7) * q) * Q ^ d := by
        have he : a + 6 + (d + 1) = a + d + 7 := by omega
        calc
          (bB * Q) * Q ^ d = bB * Q ^ (d + 1) := by rw [hQd1]; ring
          _ ≤ 100 * n * 2 ^ (d + 1) := h1
          _ ≤ 100 * (q * 2 ^ (r_scale + 1)) * 2 ^ (d + 1) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 100 hn_le_q)
          _ = 100 * (2 ^ (a + 6) * 2 ^ (d + 1)) * q * Q ^ d := by rw [h2r]; ring
          _ = (100 * 2 ^ (a + d + 7) * q) * Q ^ d := by
              rw [← Nat.pow_add, he]
      exact Nat.le_of_mul_le_mul_right h2 (Nat.pow_pos (by omega : 0 < Q))
    have hbL_Q_tight : bL * Q ≤ q := by
      have h1 : bL * 2 ^ aPrev ≤ 100 * D * 2 ^ (a + 1) * n := by rw [hbL_eq]; exact Nat.div_mul_le_self _ _
      have h2aP : 100 * D * 2 ^ (a + 1) * 2 ^ (r_scale + 1) * Q ≤ 2 ^ aPrev := by
        have hD_pow : D ≤ 2 ^ D := Nat.le_of_lt Nat.lt_two_pow_self
        have h100 : 100 ≤ 2 ^ 7 := by decide
        rw [hQ_eq]
        calc
          100 * D * 2 ^ (a + 1) * 2 ^ (r_scale + 1) * 2 ^ b_exp
              ≤ 2 ^ 7 * 2 ^ D * 2 ^ (a + 1) * 2 ^ (r_scale + 1) * 2 ^ b_exp :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
                  (Nat.mul_le_mul_right _ (Nat.mul_le_mul h100 hD_pow)))
          _ = 2 ^ (7 + D + (a + 1) + (r_scale + 1) + b_exp) := by
                rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
          _ ≤ 2 ^ aPrev := Nat.pow_le_pow_right (by omega) (by
                have : (d + 1) * b_exp ≤ (D + 1) * b_exp := Nat.mul_le_mul_right b_exp (by omega)
                have : d * b_exp + b_exp = (d + 1) * b_exp := by ring
                omega)
      have hmul : (bL * Q) * (100 * D * 2 ^ (a + 1) * 2 ^ (r_scale + 1)) ≤
          q * (100 * D * 2 ^ (a + 1) * 2 ^ (r_scale + 1)) := by
        calc
          (bL * Q) * (100 * D * 2 ^ (a + 1) * 2 ^ (r_scale + 1))
              = bL * (100 * D * 2 ^ (a + 1) * 2 ^ (r_scale + 1) * Q) := by ring
          _ ≤ bL * 2 ^ aPrev := Nat.mul_le_mul_left bL h2aP
          _ ≤ 100 * D * 2 ^ (a + 1) * n := h1
          _ ≤ 100 * D * 2 ^ (a + 1) * (q * 2 ^ (r_scale + 1)) := Nat.mul_le_mul_left _ hn_le_q
          _ = q * (100 * D * 2 ^ (a + 1) * 2 ^ (r_scale + 1)) := by ring
      exact Nat.le_of_mul_le_mul_right hmul (by positivity)
    have hUdiv_Q : (Umax / 2 ^ r_sh) * Q ≤ 6400 * (k + 2) * q := by
      have h1 : (Umax / 2 ^ r_sh) * 2 ^ r_sh ≤ Umax := Nat.div_mul_le_self _ _
      have h2 : Umax * Q ≤ 100 * (k + 2) * n := by rw [hUmax_eq]; exact Nat.div_mul_le_self _ _
      have h2r : 2 ^ (r_scale + 1) = 64 * 2 ^ r_sh := by
        have : r_scale + 1 = 6 + r_sh := by omega
        rw [this, Nat.pow_add]
      have hmul : ((Umax / 2 ^ r_sh) * Q) * 2 ^ r_sh ≤ (6400 * (k + 2) * q) * 2 ^ r_sh := by
        calc
          ((Umax / 2 ^ r_sh) * Q) * 2 ^ r_sh = ((Umax / 2 ^ r_sh) * 2 ^ r_sh) * Q := by ring
          _ ≤ Umax * Q := Nat.mul_le_mul_right Q h1
          _ ≤ 100 * (k + 2) * n := h2
          _ ≤ 100 * (k + 2) * (q * 2 ^ (r_scale + 1)) := Nat.mul_le_mul_left _ hn_le_q
          _ = (6400 * (k + 2) * q) * 2 ^ r_sh := by rw [h2r]; ring
      exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (by omega))
    have hK_Q : K_exp * Q ≤ (100 * r_sh * 2 ^ (a + d + 7) + 2 * r_sh + 38400 * (k + 2)) * q + 6 * Q := by
      have hrew : K_exp * Q = r_sh * (bB * Q) + 2 * r_sh * (bL * Q) + 6 * ((Umax / 2 ^ r_sh) * Q) + 6 * Q := by
        rw [hK_exp_eq]; ring
      rw [hrew]
      have h1 := Nat.mul_le_mul_left r_sh hbB_Q_tight
      have h2 := Nat.mul_le_mul_left (2 * r_sh) hbL_Q_tight
      have h3 := Nat.mul_le_mul_left 6 hUdiv_Q
      calc
        r_sh * (bB * Q) + 2 * r_sh * (bL * Q) + 6 * ((Umax / 2 ^ r_sh) * Q) + 6 * Q
            ≤ r_sh * (100 * 2 ^ (a + d + 7) * q) + 2 * r_sh * q + 6 * (6400 * (k + 2) * q) + 6 * Q := by
              omega
        _ = (100 * r_sh * 2 ^ (a + d + 7) + 2 * r_sh + 38400 * (k + 2)) * q + 6 * Q := by ring
    have hcoeff_lt : (100 * r_sh * 2 ^ (a + d + 7) + 2 * r_sh + 38400 * (k + 2)) * (4 * R_den) ≤ Q := by
      have hrsh_le : r_sh ≤ a + D * b_exp + 25 := by
        have : d * b_exp ≤ D * b_exp := Nat.mul_le_mul_right b_exp hdD
        omega
      have hrout_le : r_out + 16 ≤ a + D * b_exp + 25 := by
        have : d * b_exp ≤ D * b_exp := Nat.mul_le_mul_right b_exp hdD
        omega
      have h2d : 2 ^ (a + d + 7) ≤ 64 * 2 ^ (a + D + 1) := by
        have : a + d + 7 ≤ 6 + (a + D + 1) := by omega
        calc
          2 ^ (a + d + 7) ≤ 2 ^ (6 + (a + D + 1)) := Nat.pow_le_pow_right (by omega) this
          _ = 64 * 2 ^ (a + D + 1) := by rw [Nat.pow_add]
      have hkD : k + 2 ≤ D := by rw [hD_eq]; dsimp [ajtai05D]; omega
      have h1 : 100 * r_sh * 2 ^ (a + d + 7) + 2 * r_sh + 38400 * (k + 2) ≤
          65536 * (a + D * b_exp + 25) * D * 2 ^ (a + D + 1) := by
        set P := (a + D * b_exp + 25) * D * 2 ^ (a + D + 1)
        have hA : 100 * r_sh * 2 ^ (a + d + 7) ≤ 6400 * P := by
          calc
            100 * r_sh * 2 ^ (a + d + 7)
                ≤ 100 * (a + D * b_exp + 25) * (64 * 2 ^ (a + D + 1)) :=
                  Nat.mul_le_mul (Nat.mul_le_mul_left 100 hrsh_le) h2d
            _ = 6400 * (a + D * b_exp + 25) * 1 * 2 ^ (a + D + 1) := by ring
            _ ≤ 6400 * (a + D * b_exp + 25) * D * 2 ^ (a + D + 1) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hD_pos)
            _ = 6400 * P := by dsimp [P]; ring
        have hB : 2 * r_sh + 38400 * (k + 2) ≤ 40000 * P := by
          have h1p : 1 ≤ 2 ^ (a + D + 1) := Nat.one_le_pow _ 2 (by omega)
          have h2p : 1 ≤ a + D * b_exp + 25 := by omega
          have hB1 : 2 * r_sh ≤ 2 * ((a + D * b_exp + 25) * D) := by
            calc
              2 * r_sh ≤ 2 * (a + D * b_exp + 25) := Nat.mul_le_mul_left 2 hrsh_le
              _ = 2 * ((a + D * b_exp + 25) * 1) := by rw [Nat.mul_one]
              _ ≤ 2 * ((a + D * b_exp + 25) * D) :=
                  Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hD_pos)
          have hB2 : 38400 * (k + 2) ≤ 38400 * ((a + D * b_exp + 25) * D) := by
            calc
              38400 * (k + 2) ≤ 38400 * (1 * D) := by rw [Nat.one_mul]; exact Nat.mul_le_mul_left _ hkD
              _ ≤ 38400 * ((a + D * b_exp + 25) * D) :=
                  Nat.mul_le_mul_left 38400 (Nat.mul_le_mul_right D h2p)
          calc
            2 * r_sh + 38400 * (k + 2)
                ≤ 2 * ((a + D * b_exp + 25) * D) + 38400 * ((a + D * b_exp + 25) * D) :=
                  Nat.add_le_add hB1 hB2
            _ = 38402 * ((a + D * b_exp + 25) * D) * 1 := by ring
            _ ≤ 40000 * ((a + D * b_exp + 25) * D) * 2 ^ (a + D + 1) :=
                  Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) h1p
            _ = 40000 * P := by dsimp [P]; ring
        calc
          100 * r_sh * 2 ^ (a + d + 7) + 2 * r_sh + 38400 * (k + 2)
              = 100 * r_sh * 2 ^ (a + d + 7) + (2 * r_sh + 38400 * (k + 2)) := Nat.add_assoc _ _ _
          _ ≤ 6400 * P + 40000 * P := Nat.add_le_add hA hB
          _ = 46400 * P := by ring
          _ ≤ 65536 * P := Nat.mul_le_mul_right P (Nat.le_add_right 46400 19136)
          _ = 65536 * (a + D * b_exp + 25) * D * 2 ^ (a + D + 1) := by dsimp [P]; ring
      have h4R : 4 * R_den ≤ 2 ^ 18 * (a + D * b_exp + 25) ^ 2 := by
        rw [hR_den_eq]
        have hsq : (r_out + 16) ^ 2 ≤ (a + D * b_exp + 25) ^ 2 := Nat.pow_le_pow_left hrout_le 2
        calc
          4 * (65536 * (r_out + 16) ^ 2) = 2 ^ 18 * (r_out + 16) ^ 2 := by ring
          _ ≤ 2 ^ 18 * (a + D * b_exp + 25) ^ 2 := Nat.mul_le_mul_left _ hsq
      calc
        (100 * r_sh * 2 ^ (a + d + 7) + 2 * r_sh + 38400 * (k + 2)) * (4 * R_den)
            ≤ (65536 * (a + D * b_exp + 25) * D * 2 ^ (a + D + 1)) *
                (2 ^ 18 * (a + D * b_exp + 25) ^ 2) := Nat.mul_le_mul h1 h4R
        _ = 2 ^ 34 * (a + D * b_exp + 25) ^ 3 * D * 2 ^ (a + D + 1) := by ring
        _ ≤ Q := hdom'
    have hK_mul : K_exp * (2 * R_den) * Q ≤ q * Q := by
      have h1 : (K_exp * Q) * (4 * R_den) ≤ (q + 24 * R_den) * Q := by
        calc
          (K_exp * Q) * (4 * R_den)
              ≤ ((100 * r_sh * 2 ^ (a + d + 7) + 2 * r_sh + 38400 * (k + 2)) * q + 6 * Q) * (4 * R_den) :=
                Nat.mul_le_mul_right _ hK_Q
          _ = ((100 * r_sh * 2 ^ (a + d + 7) + 2 * r_sh + 38400 * (k + 2)) * (4 * R_den)) * q +
                (24 * R_den) * Q := by ring
          _ ≤ Q * q + (24 * R_den) * Q := Nat.add_le_add_right (Nat.mul_le_mul_right q hcoeff_lt) _
          _ = (q + 24 * R_den) * Q := by ring
      have h2 : q + 24 * R_den ≤ 2 * q := by omega
      have h3 : (K_exp * (2 * R_den) * Q) * 2 ≤ (q * Q) * 2 := by
        calc
          (K_exp * (2 * R_den) * Q) * 2 = (K_exp * Q) * (4 * R_den) := by ring
          _ ≤ (q + 24 * R_den) * Q := h1
          _ ≤ (2 * q) * Q := Nat.mul_le_mul_right Q h2
          _ = (q * Q) * 2 := by ring
      exact Nat.le_of_mul_le_mul_right h3 (by omega)
    exact (Nat.le_div_iff_mul_le (by positivity)).mpr
      (Nat.le_of_mul_le_mul_right hK_mul (by omega))
  have hrest_le : (M + 1) * (2 * (n / C) + 1) + a + 10 ≤ q / (2 * R_den) := by
    have hR_le : r_out + 16 ≤ maxA + D * maxB + 25 := by
      have : d * b_exp ≤ D * maxB := Nat.mul_le_mul hdD hb_le_max
      omega
    have hC_ge : 8 * (M + 1) * (2 * R_den) * 2 ^ (r_scale + 1) ≤ C := by
      rw [hC_eq, hR_den_eq]
      have hsq : (r_out + 16) ^ 2 ≤ (maxA + D * maxB + 25) ^ 2 := Nat.pow_le_pow_left hR_le 2
      have hp : 2 ^ (r_scale + 1) ≤ 2 ^ (maxA + D * maxB + 6) :=
        Nat.pow_le_pow_right (by omega) (by
          have : d * b_exp ≤ D * maxB := Nat.mul_le_mul hdD hb_le_max
          omega)
      have hcoef : 8 * (2 * 65536) ≤ 2 ^ 20 := by decide
      calc
        8 * (M + 1) * (2 * (65536 * (r_out + 16) ^ 2)) * 2 ^ (r_scale + 1)
            = (8 * (2 * 65536)) * (M + 1) * (r_out + 16) ^ 2 * 2 ^ (r_scale + 1) := by ring
        _ ≤ 2 ^ 20 * (M + 1) * (maxA + D * maxB + 25) ^ 2 * 2 ^ (maxA + D * maxB + 6) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right (M + 1) hcoef) hsq) hp
    have hnC_ge : 1024 * C ≤ n / C := (Nat.le_div_iff_mul_le (by omega)).mpr hn_ge_C
    have ha10_le : a + 10 ≤ (M + 1) * (n / C) := by
      have ha_le_C : a + 10 ≤ C := by
        have : a + 10 ≤ maxA + D * maxB + 25 := by omega
        have hR2 : maxA + D * maxB + 25 ≤ (maxA + D * maxB + 25) ^ 2 := by
          rw [sq]; exact Nat.le_mul_self _
        rw [hC_eq]
        have h1 : 1 ≤ 2 ^ 20 * (M + 1) := Nat.succ_le_of_lt (by positivity)
        have h2 : 1 ≤ 2 ^ (maxA + D * maxB + 6) := Nat.one_le_pow _ 2 (by omega)
        calc
          a + 10 ≤ 1 * (maxA + D * maxB + 25) ^ 2 * 1 := by omega
          _ ≤ (2 ^ 20 * (M + 1)) * (maxA + D * maxB + 25) ^ 2 * 2 ^ (maxA + D * maxB + 6) :=
              Nat.mul_le_mul (Nat.mul_le_mul h1 le_rfl) h2
      have h1 : C ≤ (M + 1) * (n / C) := by
        calc C ≤ 1 * (n / C) := by omega
        _ ≤ (M + 1) * (n / C) := Nat.mul_le_mul_right _ (by omega)
      exact ha_le_C.trans h1
    have htot_le : (M + 1) * (2 * (n / C) + 1) + a + 10 ≤ 4 * (M + 1) * (n / C) := by
      have : (M + 1) * 1 ≤ (M + 1) * (n / C) := Nat.mul_le_mul_left _ (by omega)
      calc
        (M + 1) * (2 * (n / C) + 1) + a + 10
            = 2 * ((M + 1) * (n / C)) + (M + 1) * 1 + (a + 10) := by ring
        _ ≤ 2 * ((M + 1) * (n / C)) + (M + 1) * (n / C) + (M + 1) * (n / C) := by omega
        _ = 4 * (M + 1) * (n / C) := by ring
    have h4_le : 4 * (M + 1) * (n / C) * (2 * R_den) ≤ q := by
      have hmul : (4 * (M + 1) * (n / C) * (2 * R_den)) * (2 ^ (r_scale + 1) * 2) ≤
          q * (2 ^ (r_scale + 1) * 2) := by
        calc
          (4 * (M + 1) * (n / C) * (2 * R_den)) * (2 ^ (r_scale + 1) * 2)
              = (n / C) * (8 * (M + 1) * (2 * R_den) * 2 ^ (r_scale + 1)) := by ring
          _ ≤ (n / C) * C := Nat.mul_le_mul_left _ hC_ge
          _ ≤ n := Nat.div_mul_le_self n C
          _ ≤ q * 2 ^ (r_scale + 1) := hn_le_q
          _ ≤ q * (2 ^ (r_scale + 1) * 2) :=
              Nat.mul_le_mul_left q (Nat.le_mul_of_pos_right _ (by omega))
      exact Nat.le_of_mul_le_mul_right hmul (by positivity)
    exact (Nat.le_div_iff_mul_le (by positivity)).mpr
      ((Nat.mul_le_mul_right (2 * R_den) htot_le).trans h4_le)
  have hsum_div : q / (2 * R_den) + q / (2 * R_den) ≤ q / R_den := by
    have h1 : (q / (2 * R_den) + q / (2 * R_den)) * R_den = (q / (2 * R_den)) * (2 * R_den) := by ring
    exact (Nat.le_div_iff_mul_le (by positivity)).mpr (h1.le.trans (Nat.div_mul_le_self q (2 * R_den)))
  have hsz_pow : sz ^ (M + 1) ≤ 2 ^ ((M + 1) * (2 * (n / C) + 1)) := by
    calc
      sz ^ (M + 1) ≤ (2 ^ (2 * (n / C) + 1)) ^ (M + 1) := Nat.pow_le_pow_left hsz_le _
      _ = 2 ^ ((M + 1) * (2 * (n / C) + 1)) := by rw [← Nat.pow_mul, Nat.mul_comm]
  calc
    3 * 2 ^ K_exp * (4 * 2 ^ (a + 1) * sz ^ (M + 1))
        ≤ 2 ^ 2 * 2 ^ K_exp * (2 ^ 2 * 2 ^ (a + 1) * 2 ^ ((M + 1) * (2 * (n / C) + 1))) := by
          refine Nat.mul_le_mul (Nat.mul_le_mul (by decide) le_rfl)
            (Nat.mul_le_mul (Nat.mul_le_mul (by decide) le_rfl) hsz_pow)
    _ = 2 ^ (K_exp + ((M + 1) * (2 * (n / C) + 1) + a + 5)) := by
          have h5 : 2 ^ 2 * 2 ^ K_exp * (2 ^ 2 * 2 ^ (a + 1) * 2 ^ ((M + 1) * (2 * (n / C) + 1))) =
              2 ^ K_exp * 2 ^ ((M + 1) * (2 * (n / C) + 1)) * 2 ^ (a + 1) * 2 ^ 4 := by ring
          rw [h5, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
          congr 1; ring
    _ ≤ 2 ^ (q / R_den) := Nat.pow_le_pow_right (by omega) (by omega)

/-- Assemble a monochromatic, strictly ordered `EmbeddedRect n` from two compatible
`R_i`-fiber slices `Ha, Hb` and ordered subsets `Wa ⊆ Va`, `Wb ⊆ Vb`. -/
private theorem build_ordered_embedded_rect {n M L q K a R_den : Nat}
    (B B' : BoolBP n) (b : Bool) (xbar : Input n) (H : Finset (Input n))
    (hB'_eval : ∀ x, B'.eval x = B.eval x)
    (hB'_len : B'.length = M * L)
    (hxbar_eval : B'.eval xbar = b)
    (hH_pos : 0 < H.card)
    (hH_card_lb : 2 ^ n ≤ H.card * (4 * 2 ^ (a + 1) * B'.size ^ (M + 1)))
    (hloss_bound : 3 * K * (4 * 2 ^ (a + 1) * B'.size ^ (M + 1)) ≤ 2 ^ (q / R_den))
    (Fa Fb : Finset (Fin M)) (Va Vb Wa Wb : Finset (Fin n)) (Ha Hb : Finset (Input n))
    (hWa : Wa ⊆ Va) (hWb : Wb ⊆ Vb) (hWac : Wa.card = q) (hWbc : Wb.card = q)
    (hord : ∀ i ∈ Wa, ∀ j ∈ Wb, i < j)
    (hVac : Va ⊆ core B' M L Fa xbar) (hVbc : Vb ⊆ core B' M L Fb xbar)
    (hVdisj : Disjoint Va Vb)
    (hda : H.card * 2 ^ (core B' M L Fa xbar).card ≤ 3 * K * 2 ^ n * Ha.card)
    (hdb : H.card * 2 ^ (core B' M L Fb xbar).card ≤ 3 * K * 2 ^ n * Hb.card)
    (hpa : ∀ y ∈ Ha, checkpoints B' M L y = checkpoints B' M L xbar ∧
      (∀ v : Fin n, v ∉ Va → y v = xbar v) ∧ Disjoint Vb (register B' M L Fa y))
    (hpb : ∀ y ∈ Hb, checkpoints B' M L y = checkpoints B' M L xbar ∧
      (∀ v : Fin n, v ∉ Vb → y v = xbar v) ∧ Disjoint Va (register B' M L Fb y)) :
    ∃ rect : EmbeddedRect n,
      rect.IsMonochromatic B.eval b ∧ rect.IsOrdered ∧
      rect.W₁.card = q ∧ rect.W₂.card = q ∧
      2 ^ (q - q / R_den) ≤ rect.Y₁.card ∧ 2 ^ (q - q / R_den) ≤ rect.Y₂.card := by
  classical
  obtain ⟨ζa, hζa⟩ := slice_pigeonhole hWa hWac xbar Ha (fun z hz => (hpa z hz).2.1)
  obtain ⟨ζb, hζb⟩ := slice_pigeonhole hWb hWbc xbar Hb (fun z hz => (hpb z hz).2.1)
  dsimp only at hζa hζb
  set Ya := (Finset.univ : Finset (Wa → Bool)).filter
    (fun η => override (override xbar (Va \ Wa) ζa) Wa η ∈ Ha)
  set Yb := (Finset.univ : Finset (Wb → Bool)).filter
    (fun η => override (override xbar (Vb \ Wb) ζb) Wb η ∈ Hb)
  let xbase : Input n := override (override xbar (Va \ Wa) ζa) (Vb \ Wb) ζb
  let rect : EmbeddedRect n :=
    { W₁ := Wa
      W₂ := Wb
      disj := hVdisj.mono hWa hWb
      base := xbase
      Y₁ := Ya
      Y₂ := Yb }
  refine ⟨rect, ?_, hord, hWac, hWbc, ?_, ?_⟩
  · intro ηa hηa ηb hηb
    rw [← hB'_eval, ← hxbar_eval]
    set xa := override (override xbar (Va \ Wa) ζa) Wa ηa
    set xb := override (override xbar (Vb \ Wb) ζb) Wb ηb
    have hxa_Ha : xa ∈ Ha := (Finset.mem_filter.mp hηa).2
    have hxb_Hb : xb ∈ Hb := (Finset.mem_filter.mp hηb).2
    have hxa_eq : xa = override xbar Va (fun v => xa v.1) := by
      funext v
      by_cases hv : v ∈ Va
      · simp [hv]
      · simp [hv, (hpa xa hxa_Ha).2.1 v hv]
    have hxb_eq : xb = override xbar Vb (fun v => xb v.1) := by
      funext v
      by_cases hv : v ∈ Vb
      · simp [hv]
      · simp [hv, (hpb xb hxb_Hb).2.1 v hv]
    have hpt_eq : rect.evalPoint ηa ηb =
        override (override xbar Va (fun v => xa v.1)) Vb (fun v => xb v.1) := by
      funext v
      by_cases hvWb : v ∈ Wb
      · have hvVb : v ∈ Vb := hWb hvWb
        have hvWa : v ∉ Wa := Finset.disjoint_right.mp rect.disj hvWb
        simp [rect, EmbeddedRect.evalPoint, hvWb, hvVb, xb]
      · by_cases hvVb : v ∈ Vb
        · have hvVbs : v ∈ Vb \ Wb := Finset.mem_sdiff.mpr ⟨hvVb, hvWb⟩
          have hvWa : v ∉ Wa := fun h => Finset.disjoint_left.mp hVdisj (hWa h) hvVb
          simp [rect, EmbeddedRect.evalPoint, xbase, hvWb, hvVb, hvVbs, hvWa, xb]
        · by_cases hvWa : v ∈ Wa
          · have hvVa : v ∈ Va := hWa hvWa
            simp [rect, EmbeddedRect.evalPoint, hvWb, hvVb, hvWa, hvVa, xa]
          · by_cases hvVa : v ∈ Va
            · have hvVas : v ∈ Va \ Wa := Finset.mem_sdiff.mpr ⟨hvVa, hvWa⟩
              have hvVbs : v ∉ Vb \ Wb := fun h => hvVb (Finset.mem_sdiff.mp h).1
              simp [rect, EmbeddedRect.evalPoint, xbase, hvWb, hvVb, hvWa, hvVa, hvVas, hvVbs, xa]
            · have hvVas : v ∉ Va \ Wa := fun h => hvVa (Finset.mem_sdiff.mp h).1
              have hvVbs : v ∉ Vb \ Wb := fun h => hvVb (Finset.mem_sdiff.mp h).1
              simp [rect, EmbeddedRect.evalPoint, xbase, hvWb, hvVb, hvWa, hvVa, hvVas, hvVbs]
    rw [hpt_eq]
    exact (simultaneous_substitution_eval_eq B' M L hB'_len hVac hVbc
      (fun v => xa v.1) (fun v => xb v.1)
      (by rw [← hxa_eq]; exact (hpa xa hxa_Ha).1)
      (by rw [← hxb_eq]; exact (hpb xb hxb_Hb).1)
      (by rw [← hxa_eq]; exact (hpa xa hxa_Ha).2.2)
      (by rw [← hxb_eq]; exact (hpb xb hxb_Hb).2.2)).2
  · have hVa_le : Va.card ≤ (core B' M L Fa xbar).card := Finset.card_le_card hVac
    have hq_le_Va : q ≤ Va.card := hWac ▸ Finset.card_le_card hWa
    have hmul1 : H.card * 2 ^ q ≤ Ya.card * (3 * K * 2 ^ n) := by
      have h1 : (H.card * 2 ^ q) * 2 ^ (Va.card - q) ≤ (Ya.card * (3 * K * 2 ^ n)) * 2 ^ (Va.card - q) := by
        calc
          (H.card * 2 ^ q) * 2 ^ (Va.card - q)
              = H.card * 2 ^ Va.card := by rw [Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_cancel' hq_le_Va]
          _ ≤ H.card * 2 ^ (core B' M L Fa xbar).card :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hVa_le)
          _ ≤ 3 * K * 2 ^ n * Ha.card := hda
          _ ≤ 3 * K * 2 ^ n * (Ya.card * 2 ^ (Va.card - q)) := Nat.mul_le_mul_left _ hζa
          _ = (Ya.card * (3 * K * 2 ^ n)) * 2 ^ (Va.card - q) := by ring
      exact Nat.le_of_mul_le_mul_right h1 (Nat.pow_pos (by omega))
    have hmul2 : 3 * K * 2 ^ n ≤ H.card * 2 ^ (q / R_den) := by
      calc
        3 * K * 2 ^ n ≤ 3 * K * (H.card * (4 * 2 ^ (a + 1) * B'.size ^ (M + 1))) :=
            Nat.mul_le_mul_left _ hH_card_lb
        _ = H.card * (3 * K * (4 * 2 ^ (a + 1) * B'.size ^ (M + 1))) := by ring
        _ ≤ H.card * 2 ^ (q / R_den) := Nat.mul_le_mul_left _ hloss_bound
    exact card_ge_pow_sub_of_mul_ge hmul1 hmul2 hH_pos
  · have hVb_le : Vb.card ≤ (core B' M L Fb xbar).card := Finset.card_le_card hVbc
    have hq_le_Vb : q ≤ Vb.card := hWbc ▸ Finset.card_le_card hWb
    have hmul1 : H.card * 2 ^ q ≤ Yb.card * (3 * K * 2 ^ n) := by
      have h1 : (H.card * 2 ^ q) * 2 ^ (Vb.card - q) ≤ (Yb.card * (3 * K * 2 ^ n)) * 2 ^ (Vb.card - q) := by
        calc
          (H.card * 2 ^ q) * 2 ^ (Vb.card - q)
              = H.card * 2 ^ Vb.card := by rw [Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_cancel' hq_le_Vb]
          _ ≤ H.card * 2 ^ (core B' M L Fb xbar).card :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hVb_le)
          _ ≤ 3 * K * 2 ^ n * Hb.card := hdb
          _ ≤ 3 * K * 2 ^ n * (Yb.card * 2 ^ (Vb.card - q)) := Nat.mul_le_mul_left _ hζb
          _ = (Yb.card * (3 * K * 2 ^ n)) * 2 ^ (Vb.card - q) := by ring
      exact Nat.le_of_mul_le_mul_right h1 (Nat.pow_pos (by omega))
    have hmul2 : 3 * K * 2 ^ n ≤ H.card * 2 ^ (q / R_den) := by
      calc
        3 * K * 2 ^ n ≤ 3 * K * (H.card * (4 * 2 ^ (a + 1) * B'.size ^ (M + 1))) :=
            Nat.mul_le_mul_left _ hH_card_lb
        _ = H.card * (3 * K * (4 * 2 ^ (a + 1) * B'.size ^ (M + 1))) := by ring
        _ ≤ H.card * 2 ^ (q / R_den) := Nat.mul_le_mul_left _ hloss_bound
    exact card_ge_pow_sub_of_mul_ge hmul1 hmul2 hH_pos

/-- **Ajtai's Unconditional Degree-Stratified Embedded-Rectangle Extraction Theorem
(Ajtai 2005, Lemma 3.5 / Section 5):**
For every `k ≥ 1`, every input length `n ≥ ajtai05MinN k`, and every deterministic Boolean
branching program `B : BoolBP n` of length `B.length ≤ k * n` and size
`B.size ≤ 2 ^ (n / ajtai05SizeExpDiv k)`, there exist a monochromatic, strictly ordered
`EmbeddedRect n` (`W₁ < W₂` of equal cardinality `q`), an output bit `b`, and a scale parameter
`r_scale ≥ 1` with `n ≤ q * 2 ^ r_scale` whose density `|Y₁|, |Y₂| ≥ 2 ^ (q - q / (65536 * (r_scale + 16)^2))`
strictly beats the `ZMod 2`-rank lower bound `q / (8192 * (r_scale + 16)^2)` of the rigid Hankel
matrix. -/
theorem ajtai05_embedded_rectangle_extraction {n k : Nat} (hk : 1 ≤ k)
    (hn : ajtai05MinN k ≤ n)
    (B : BoolBP n) (hlen : B.length ≤ k * n)
    (hsize : B.size ≤ 2 ^ (n / ajtai05SizeExpDiv k)) :
    ∃ (rect : EmbeddedRect n) (b : Bool) (r_scale q : Nat),
      rect.IsMonochromatic B.eval b ∧
      rect.IsOrdered ∧
      rect.W₁.card = q ∧
      rect.W₂.card = q ∧
      1 ≤ r_scale ∧
      n ≤ q * 2 ^ r_scale ∧
      16 ≤ q / (8192 * (r_scale + 16) ^ 2) ∧
      2 ^ (q - q / (65536 * (r_scale + 16) ^ 2)) ≤ rect.Y₁.card ∧
      2 ^ (q - q / (65536 * (r_scale + 16) ^ 2)) ≤ rect.Y₂.card := by
  classical
  -- Step 1: Set up global constants `D, M, L, C, T_target` and normalize `B`.
  set D := ajtai05D k
  set maxA := ajtai05MaxA k
  set maxB := ajtai05MaxB k
  set M := ajtai05Epochs k
  set C := ajtai05SizeExpDiv k
  have hD_ge : 6 ≤ D := by dsimp [D, ajtai05D]; omega
  have hM_eq : M = 256 * D * (k + 2) * 2 ^ (maxA + 2 + D * maxB) := rfl
  have hM_pos : 1 ≤ M := by
    rw [hM_eq]
    have h1 : 1 ≤ 2 ^ (maxA + 2 + D * maxB) := Nat.one_le_pow _ 2 (by omega)
    have h2 : 1 ≤ 256 * D * (k + 2) := by
      have : 1 ≤ D := by omega
      have : 1 ≤ k + 2 := by omega
      nlinarith
    exact Nat.mul_pos h2 h1
  have hC_ge_M : 2 ^ 20 * (M + 1) ≤ C := by
    dsimp [C, ajtai05SizeExpDiv]
    have hR : 1 ≤ (maxA + D * maxB + 25) ^ 2 := Nat.one_le_pow 2 _ (by omega)
    have hP : 1 ≤ 2 ^ (maxA + D * maxB + 6) := Nat.one_le_pow _ 2 (by omega)
    calc
      2 ^ 20 * (M + 1) = 2 ^ 20 * (M + 1) * 1 * 1 := by ring
      _ ≤ 2 ^ 20 * (M + 1) * (maxA + D * maxB + 25) ^ 2 * 2 ^ (maxA + D * maxB + 6) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hR) hP
  have hC_ge_100 : 100 ≤ C := by omega
  have hn_ge_C : 1024 * C * C ≤ n := hn
  have hn_pos : 0 < n := by
    have : 1024 * 100 * 100 ≤ n :=
      (Nat.mul_le_mul (Nat.mul_le_mul_left 1024 hC_ge_100) hC_ge_100).trans hn_ge_C
    omega
  have hM_le_n : M ≤ n := by
    have : C ≤ n := by
      calc
        C = 1 * 1 * C := by ring
        _ ≤ 1024 * C * C := Nat.mul_le_mul_right C (by omega)
        _ ≤ n := hn_ge_C
    omega
  -- Choose `L = ((k + 1) * n + M - 1) / M` so `n + B.length ≤ M * L ≤ (k + 2) * n`.
  set L := ((k + 1) * n + M - 1) / M
  have hML_ge : n + B.length ≤ M * L := by
    have h1 : n + B.length ≤ (k + 1) * n := by
      have : (k + 1) * n = n + k * n := by ring
      omega
    have h2 : (k + 1) * n ≤ M * L := by
      have hdiv := Nat.div_add_mod ((k + 1) * n + M - 1) M
      have hmod := Nat.mod_lt ((k + 1) * n + M - 1) hM_pos
      have hML_def : M * L = M * (((k + 1) * n + M - 1) / M) := rfl
      omega
    exact h1.trans h2
  have hL_pos : 0 < L := by
    by_contra hL0
    have hLz : L = 0 := Nat.eq_zero_of_not_pos hL0
    rw [hLz, Nat.mul_zero] at hML_ge
    omega
  have hML_le : M * L ≤ (k + 2) * n := by
    have h1 : M * L ≤ (k + 1) * n + M - 1 := by
      rw [Nat.mul_comm]
      exact Nat.div_mul_le_self _ M
    have h2 : (k + 1) * n + M ≤ (k + 2) * n := by
      have : (k + 2) * n = (k + 1) * n + n := by ring
      omega
    omega
  let B' : BoolBP n := B.normalizeBoolBP hn_pos (M * L) hML_ge
  have hB'_eval : ∀ x, B'.eval x = B.eval x := fun x => B.normalizeBoolBP_eval hn_pos (M * L) hML_ge x
  have hB'_vis : B'.IsVisible := B.normalizeBoolBP_isVisible hn_pos (M * L) hML_ge
  have hB'_len : B'.length = M * L := B.normalizeBoolBP_length hn_pos (M * L) hML_ge
  -- Bound `B'.size ≤ 2 ^ (2 * (n / C) + 1)`.
  have hB'_size : B'.size ≤ 2 ^ (2 * (n / C) + 1) := by
    set u := n / C
    have hu_ge_C : 1024 * C ≤ u := by
      exact (Nat.le_div_iff_mul_le (by omega : 0 < C)).mpr hn_ge_C
    have hu_ge_100 : 100 ≤ u := by omega
    have hn_lt_u : n < (u + 1) * C := by
      have hdiv := Nat.div_add_mod n C
      have hmod := Nat.mod_lt n (by omega : 0 < C)
      have hrew : (u + 1) * C = C * (n / C) + C := by dsimp [u]; ring
      omega
    have hk2_le_C : k + 2 ≤ C := by
      have hkD : k + 2 ≤ D := by dsimp [D, ajtai05D]; omega
      have hDM : D ≤ M := by
        rw [hM_eq]
        have h1 : 1 ≤ 2 ^ (maxA + 2 + D * maxB) := Nat.one_le_pow _ 2 (by omega)
        have h2 : 1 ≤ 256 * (k + 2) := by omega
        calc
          D = D * 1 * 1 := by ring
          _ ≤ D * (256 * (k + 2)) * 2 ^ (maxA + 2 + D * maxB) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left D h2) h1
          _ = 256 * D * (k + 2) * 2 ^ (maxA + 2 + D * maxB) := by ring
      omega
    have hML1_le : M * L + 1 ≤ 2 ^ u := by
      have h1 : M * L + 1 ≤ (k + 2) * n + 1 := by omega
      have h2 : (k + 2) * n + 1 ≤ u * ((u + 1) * u) + 1 := by
        have hC_le_u : C ≤ u := by omega
        have hn_le_u : n ≤ (u + 1) * u :=
          (Nat.le_of_lt hn_lt_u).trans (Nat.mul_le_mul_left (u + 1) hC_le_u)
        exact Nat.add_le_add_right (Nat.mul_le_mul (hk2_le_C.trans hC_le_u) hn_le_u) 1
      have hu2 : 10 ≤ u / 2 := by omega
      have hcube := cube_le_pow_two (u / 2) hu2
      have h3 : u * ((u + 1) * u) + 1 ≤ 16 * (u / 2) ^ 3 := by
        set v := u / 2
        have huv : u ≤ 2 * v + 1 := by omega
        have hv : 50 ≤ v := by omega
        have hpow3 : v ^ 3 = v * v * v := by ring
        have h4 : u * ((u + 1) * u) + 1 ≤ (2 * v + 1) * ((2 * v + 2) * (2 * v + 1)) + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul huv (Nat.mul_le_mul (by omega) huv)) 1
        have h5 : (2 * v + 1) * ((2 * v + 2) * (2 * v + 1)) + 1 =
            8 * (v * v * v) + 16 * (v * v) + 10 * v + 3 := by ring
        have h6 : 16 * (v * v) + 10 * v + 3 ≤ 8 * (v * v * v) := by
          have hv2 : 50 * v ≤ v * v := Nat.mul_le_mul_right v hv
          have hv3 : 50 * (v * v) ≤ v * v * v := by
            calc
              50 * (v * v) = (50 * v) * v := by ring
              _ ≤ (v * v) * v := Nat.mul_le_mul_right v hv2
          nlinarith
        omega
      calc
        M * L + 1 ≤ 16 * (u / 2) ^ 3 := h1.trans (h2.trans h3)
        _ ≤ 2 ^ 4 * 2 ^ (u / 2) := Nat.mul_le_mul_left 16 hcube
        _ = 2 ^ (4 + u / 2) := (Nat.pow_add 2 4 (u / 2)).symm
        _ ≤ 2 ^ u := Nat.pow_le_pow_right (by omega) (by omega)
    have hn_le_2u : n ≤ 2 ^ u := (by omega : n ≤ M * L + 1).trans hML1_le
    rw [B.normalizeBoolBP_size hn_pos (M * L) hML_ge]
    calc
      (M * L + 1) * (n + B.size)
          ≤ 2 ^ u * (2 ^ u + 2 ^ u) :=
            Nat.mul_le_mul hML1_le (Nat.add_le_add hn_le_2u hsize)
      _ = 2 ^ (2 * u + 1) := by
            rw [Nat.pow_succ, two_mul, Nat.pow_add]; ring
  -- Step 2: Pick majority output bit `b` (`G ⊆ univ`, `2 * G.card ≥ 2 ^ n`).
  let G0 := (Finset.univ : Finset (Input n)).filter (fun x => B'.eval x = false)
  let G1 := (Finset.univ : Finset (Input n)).filter (fun x => B'.eval x = true)
  have hGpart : G0.card + G1.card = 2 ^ n := by
    have hd : Disjoint G0 G1 := by
      rw [Finset.disjoint_left]
      intro x hx0 hx1
      have h0 := (Finset.mem_filter.mp hx0).2
      have h1 := (Finset.mem_filter.mp hx1).2
      rw [h0] at h1; exact Bool.false_ne_true h1
    have hu : G0 ∪ G1 = Finset.univ := by
      ext x; simp only [Finset.mem_union, Finset.mem_univ, iff_true, G0, G1, Finset.mem_filter, true_and]
      cases B'.eval x <;> simp
    rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have hmaj : ∃ b : Bool, 2 ^ n ≤ 2 * ((Finset.univ : Finset (Input n)).filter (fun x => B'.eval x = b)).card := by
    by_cases hcmp : G0.card ≥ G1.card
    · exact ⟨false, by change 2 ^ n ≤ 2 * G0.card; omega⟩
    · exact ⟨true, by change 2 ^ n ≤ 2 * G1.card; omega⟩
  obtain ⟨b, hb_maj⟩ := hmaj
  set G := (Finset.univ : Finset (Input n)).filter (fun x => B'.eval x = b)
  have hG_pos : 0 < G.card := by
    have : 0 < 2 ^ n := Nat.pow_pos (by omega)
    omega
  -- Step 3: Degree stratification via `ajtai05_exists_stratified_degree`.
  obtain ⟨d, hd1, hdD, hd_heavy, hd_small⟩ :=
    ajtai05_exists_stratified_degree B' hL_pos hB'_len hB'_vis hML_le G hG_pos hn_pos
  set idx := D - d
  set a := ajtai05StratA D idx
  set b_exp := ajtai05StratB D idx
  set Q := 2 ^ b_exp
  set aPrev := ajtai05StratA D (idx + 1)
  have ha_le_max : a ≤ maxA := ajtai05StratA_mono D (by omega)
  have hb_le_max : b_exp ≤ maxB := ajtai05StratB_mono D (by omega)
  have hQ_ge2 : 2 ≤ Q := by
    have : 1 ≤ b_exp := by dsimp [b_exp, ajtai05StratB]; omega
    exact (show 2 = 2 ^ 1 by rfl).le.trans (Nat.pow_le_pow_right (by omega) this)
  have h2d_le_M : 2 * d ≤ M := by
    rw [hM_eq]
    have h1 : 1 ≤ 2 ^ (maxA + 2 + D * maxB) := Nat.one_le_pow _ 2 (by omega)
    have h2 : 2 * d ≤ 256 * D * (k + 2) := by
      have h2d : 2 * d ≤ 256 * D := by omega
      exact h2d.trans (Nat.le_mul_of_pos_right _ (by omega))
    exact h2.trans (Nat.le_mul_of_pos_right _ h1)
  -- Step 4: Pass to `G₁ := {x ∈ G | n ≤ 2^(a+1) * |degVars B' d x|}` (`2^(a+1) * G₁.card ≥ G.card`).
  set G₁ := G.filter (fun x => n ≤ 2 ^ (a + 1) * (degVars (M := M) (L := L) B' d x).card)
  have hG₁_card : G.card ≤ 2 ^ (a + 1) * G₁.card := by
    let Glo := G.filter (fun x => 2 ^ (a + 1) * (degVars (M := M) (L := L) B' d x).card < n)
    have hsplit : (∑ x ∈ G, (degVars (M := M) (L := L) B' d x).card) =
        (∑ x ∈ Glo, (degVars (M := M) (L := L) B' d x).card) +
        (∑ x ∈ G₁, (degVars (M := M) (L := L) B' d x).card) := by
      have hd : Disjoint Glo G₁ := by
        rw [Finset.disjoint_left]
        intro x h1 h2
        have := (Finset.mem_filter.mp h1).2
        have := (Finset.mem_filter.mp h2).2
        omega
      have hu : Glo ∪ G₁ = G := by
        ext x
        simp only [Finset.mem_union, Glo, G₁, Finset.mem_filter]
        constructor
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
        · intro hx; by_cases h : n ≤ 2 ^ (a + 1) * (degVars (M := M) (L := L) B' d x).card
          · exact Or.inr ⟨hx, h⟩
          · exact Or.inl ⟨hx, by omega⟩
      rw [← Finset.sum_union hd, hu]
    have hlo_sum : 2 ^ (a + 1) * (∑ x ∈ Glo, (degVars (M := M) (L := L) B' d x).card) ≤ G.card * n := by
      rw [Finset.mul_sum]
      calc
        ∑ x ∈ Glo, 2 ^ (a + 1) * (degVars (M := M) (L := L) B' d x).card
            ≤ ∑ _x ∈ Glo, n := Finset.sum_le_sum fun x hx => Nat.le_of_lt (Finset.mem_filter.mp hx).2
        _ = Glo.card * n := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ G.card * n := Nat.mul_le_mul_right n (Finset.card_filter_le _ _)
    have hhi_sum : (∑ x ∈ G₁, (degVars (M := M) (L := L) B' d x).card) ≤ G₁.card * n := by
      calc
        ∑ x ∈ G₁, (degVars (M := M) (L := L) B' d x).card
            ≤ ∑ _x ∈ G₁, n := Finset.sum_le_sum fun x _ => (Finset.card_filter_le _ _).trans (by simp)
        _ = G₁.card * n := by rw [Finset.sum_const, smul_eq_mul]
    have h2a1 : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [Nat.pow_succ, Nat.mul_comm]
    have hmul_n : G.card * n ≤ (2 ^ (a + 1) * G₁.card) * n := by
      have htot : 2 * (G.card * n) ≤ 2 ^ (a + 1) * (∑ x ∈ G, (degVars (M := M) (L := L) B' d x).card) := by
        rw [h2a1, Nat.mul_assoc]
        exact Nat.mul_le_mul_left 2 hd_heavy
      rw [hsplit, Nat.mul_add] at htot
      have hhi2 : 2 ^ (a + 1) * (∑ x ∈ G₁, (degVars (M := M) (L := L) B' d x).card) ≤
          (2 ^ (a + 1) * G₁.card) * n := by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ hhi_sum
      omega
    exact Nat.le_of_mul_le_mul_right hmul_n hn_pos
  have hG₁_pos : 0 < G₁.card := by
    by_contra h0
    have hz : G₁.card = 0 := by omega
    rw [hz, Nat.mul_zero] at hG₁_card
    omega
  -- Step 5: Joint averaging over colorings `c : Fin M → Fin Q` and `x ∈ G₁`.
  let v₀ : Fin Q := ⟨0, by omega⟩
  let v₁ : Fin Q := ⟨1, by omega⟩
  have hv01 : v₀ ≠ v₁ := fun h => by have := congrArg Fin.val h; simp [v₀, v₁] at this
  have hcheb_cap : 100 * d * L * Q ^ d * 2 ^ (a + 1) ≤ n := by
    have hQd : Q ^ d ≤ 2 ^ (D * maxB) := by
      dsimp [Q]
      rw [← Nat.pow_mul, Nat.mul_comm]
      exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul hdD hb_le_max)
    have h2a : 2 ^ (a + 1) ≤ 2 ^ (maxA + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have hmul_M : (100 * d * L * Q ^ d * 2 ^ (a + 1)) * M ≤ n * M := by
      have hfactor : 100 * d * (k + 2) * Q ^ d * 2 ^ (a + 1) ≤ M := by
        rw [hM_eq]
        have hpow : Q ^ d * 2 ^ (a + 1) ≤ 2 ^ (maxA + 2 + D * maxB) := by
          calc
            Q ^ d * 2 ^ (a + 1) ≤ 2 ^ (D * maxB) * 2 ^ (maxA + 2) := Nat.mul_le_mul hQd h2a
            _ = 2 ^ (maxA + 2) * 2 ^ (D * maxB) := Nat.mul_comm _ _
            _ = 2 ^ (maxA + 2 + D * maxB) := (Nat.pow_add 2 _ _).symm
        have hd_le : 100 * d * (k + 2) ≤ 256 * D * (k + 2) :=
          Nat.mul_le_mul_right (k + 2) (Nat.mul_le_mul (by omega) hdD)
        calc
          100 * d * (k + 2) * Q ^ d * 2 ^ (a + 1)
              = (100 * d * (k + 2)) * (Q ^ d * 2 ^ (a + 1)) := by ring
          _ ≤ (256 * D * (k + 2)) * 2 ^ (maxA + 2 + D * maxB) := Nat.mul_le_mul hd_le hpow
      calc
        (100 * d * L * Q ^ d * 2 ^ (a + 1)) * M
            = (100 * d * Q ^ d * 2 ^ (a + 1)) * (M * L) := by ring
        _ ≤ (100 * d * Q ^ d * 2 ^ (a + 1)) * ((k + 2) * n) := Nat.mul_le_mul_left _ hML_le
        _ = (100 * d * (k + 2) * Q ^ d * 2 ^ (a + 1)) * n := by ring
        _ ≤ M * n := Nat.mul_le_mul_right n hfactor
        _ = n * M := Nat.mul_comm M n
    exact Nat.le_of_mul_le_mul_right hmul_M hM_pos
  -- Low-degree average bound across `G₁`:
  have hlow_sum : 2 ^ aPrev * (∑ x ∈ G₁, (lowDegVars (M := M) (L := L) B' d x).card) ≤
      D * 2 ^ (a + 1) * G₁.card * n := by
    have hlow_x : ∀ x : Input n, (lowDegVars (M := M) (L := L) B' d x).card =
        ∑ j ∈ Finset.Ico 1 d, (degVars (M := M) (L := L) B' j x).card := by
      intro x
      rw [← Finset.card_biUnion]
      · congr 1
        ext v
        simp only [Finset.mem_biUnion, Finset.mem_Ico, lowDegVars, degVars, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · intro hlt
          exact ⟨varDegree B' M L x v, ⟨varDegree_pos_of_visible B' M L hL_pos hB'_len hB'_vis x v, hlt⟩, rfl⟩
        · rintro ⟨j, ⟨_, hjd⟩, heq⟩; omega
      · intro j₁ _ j₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        exact hne ((Finset.mem_filter.mp hv1).2.symm.trans (Finset.mem_filter.mp hv2).2)
    have hG_sum : 2 ^ aPrev * (∑ x ∈ G, (lowDegVars (M := M) (L := L) B' d x).card) ≤ D * (G.card * n) := by
      simp_rw [hlow_x]
      rw [Finset.sum_comm, Finset.mul_sum]
      calc
        ∑ j ∈ Finset.Ico 1 d, 2 ^ aPrev * ∑ x ∈ G, (degVars (M := M) (L := L) B' j x).card
            ≤ ∑ _j ∈ Finset.Ico 1 d, G.card * n := by
              refine Finset.sum_le_sum fun j hj => ?_
              obtain ⟨hj1, hjd⟩ := Finset.mem_Ico.mp hj
              have hmono : aPrev ≤ ajtai05StratA D (D - j) :=
                ajtai05StratA_mono D (by omega)
              have hpow : 2 ^ aPrev ≤ 2 ^ (ajtai05StratA D (D - j)) :=
                Nat.pow_le_pow_right (by omega) hmono
              exact (Nat.mul_le_mul_right _ hpow).trans (Nat.le_of_lt (hd_small j hj1 hjd))
        _ = (Finset.Ico 1 d).card * (G.card * n) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ D * (G.card * n) := by
              refine Nat.mul_le_mul_right _ ?_
              simp only [Nat.card_Ico]; omega
    calc
      2 ^ aPrev * ∑ x ∈ G₁, (lowDegVars (M := M) (L := L) B' d x).card
          ≤ 2 ^ aPrev * ∑ x ∈ G, (lowDegVars (M := M) (L := L) B' d x).card :=
            Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset (Finset.filter_subset _ G))
      _ ≤ D * (G.card * n) := hG_sum
      _ ≤ D * ((2 ^ (a + 1) * G₁.card) * n) :=
            Nat.mul_le_mul_left D (Nat.mul_le_mul_right n hG₁_card)
      _ = D * 2 ^ (a + 1) * G₁.card * n := by ring
  let isGood := isGoodColoring (M := M) B' L d D k a aPrev v₀ v₁
  have hex_c : ∃ c₀ : Fin M → Fin Q, G₁.card ≤ 2 * (G₁.filter (fun x => isGood c₀ x)).card :=
    exists_good_coloring_subset B' L d D k a aPrev v₀ v₁ hv01 hn_pos hM_pos hL_pos hQ_ge2 hd1
      h2d_le_M (by omega) hML_le hB'_len hB'_vis G₁ (fun x hx => (Finset.mem_filter.mp hx).2)
      hcheb_cap hlow_sum
  obtain ⟨c₀, hc₀_card⟩ := hex_c
  set F₁ := colorClass c₀ v₀
  set F₂ := colorClass c₀ v₁
  have hF_disj : Disjoint F₁ F₂ := colorClass_disjoint c₀ hv01
  set G₃ := G₁.filter (fun x => isGood c₀ x)
  have hG₃_pos : 0 < G₃.card := by omega
  -- Step 6: Trace-class pigeonhole on `G₃` yielding `H ⊆ G₃` with fixed checkpoints `σ`.
  obtain ⟨σ, hσ_card⟩ := traceClass_pigeonhole B' M L G₃
  set H := G₃.filter (fun x => checkpoints B' M L x = σ)
  have hH_pos : 0 < H.card := by
    by_contra h0
    have hz : H.card = 0 := by omega
    rw [hz, Nat.zero_mul] at hσ_card
    omega
  have hH_card_lb : 2 ^ n ≤ H.card * (4 * 2 ^ (a + 1) * B'.size ^ (M + 1)) := by
    calc
      2 ^ n ≤ 2 * G.card := hb_maj
      _ ≤ 2 * (2 ^ (a + 1) * G₁.card) := Nat.mul_le_mul_left 2 hG₁_card
      _ ≤ 2 * (2 ^ (a + 1) * (2 * G₃.card)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hc₀_card)
      _ = 4 * 2 ^ (a + 1) * G₃.card := by ring
      _ ≤ 4 * 2 ^ (a + 1) * (H.card * B'.size ^ (M + 1)) := Nat.mul_le_mul_left _ hσ_card
      _ = H.card * (4 * 2 ^ (a + 1) * B'.size ^ (M + 1)) := by ring
  -- Step 7: Define the `R₁` and `R₂` subpartitions on `H` and apply `subpartition_density_bound` (t=3).
  set Umax := 100 * (k + 2) * n / Q
  set bB := 100 * n * 2 ^ (d + 1) / Q ^ (d + 1)
  set bL := 100 * D * 2 ^ (a + 1) * n / 2 ^ aPrev
  set r_sh := a + d * b_exp
  set K_exp := r_sh * bB + 2 * (Umax / 2 ^ r_sh + 1) +
    2 * (r_sh * bL + 2 * (Umax / 2 ^ r_sh + 1))
  set K := 2 ^ K_exp
  let mkKey1 : Finset (Fin M) → Input n → Finset (Fin n) × Input n := fun F x =>
    (core B' M L F x, fun v => if v ∈ core B' M L F x then false else x v)
  let mkKey2 : Finset (Fin M) → Input n → Finset (Fin n) × Finset (Fin n) × Finset (Fin n) :=
    fun F x =>
      let Lset := core B' M L F x ∩ lowDegVars (M := M) (L := L) B' d x
      (highDegBridge B' L F₁ F₂ d x, Lset, Lset.filter (fun v => x v = true))
  let mkW : Finset (Fin n) × Input n → Finset (Input n) := fun key =>
    Finset.univ.filter (fun z => ∀ v : Fin n, v ∉ key.1 → z v = key.2 v)
  have hstem_iff : ∀ (F : Finset (Fin M)) (x y : Input n),
      mkKey1 F x = mkKey1 F y ↔ stemEq B' M L F x y := by
    intro F x y
    constructor
    · intro h
      have hc : core B' M L F x = core B' M L F y := (Prod.mk.inj h).1
      have hfn := (Prod.mk.inj h).2
      refine ⟨hc, fun v hv => ?_⟩
      have hv' := congrFun hfn v
      have hny : v ∉ core B' M L F y := hc ▸ hv
      simpa [hv, hny] using hv'
    · rintro ⟨hc, hag⟩
      apply Prod.ext hc
      funext v
      by_cases hv : v ∈ core B' M L F x
      · have hvy : v ∈ core B' M L F y := hc ▸ hv
        dsimp only [mkKey1]
        simp [hv, hvy]
      · have hny : v ∉ core B' M L F y := hc ▸ hv
        dsimp only [mkKey1]
        simp [hv, hny, hag v hv]
  have hW_eq_stem : ∀ (F : Finset (Fin M)) (x : Input n),
      mkW (mkKey1 F x) = stemSubcube B' M L F x := by
    intro F x
    ext z
    simp only [mkW, mkKey1, stemSubcube, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h v hv; simpa [hv] using h v hv
    · intro h v hv; simpa [hv] using h v hv
  have hW_disj_side : ∀ (F : Finset (Fin M)) (x y : Input n),
      x ∈ H → y ∈ H → mkKey1 F x ≠ mkKey1 F y → Disjoint (mkW (mkKey1 F x)) (mkW (mkKey1 F y)) := by
    intro F x y hx hy hne
    rw [hW_eq_stem, hW_eq_stem]
    have hcp : checkpoints B' M L x = checkpoints B' M L y :=
      (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
    exact stem_subcubes_disjoint B' M L hL_pos hB'_len hB'_vis F hcp
      (fun hs => hne ((hstem_iff F x y).mpr hs))
  -- Helper bounding `((H.filter (mkKey1 F · = b1)).image (mkKey2 F)).card ≤ K`.
  have hK_bound : ∀ (F Fopp : Finset (Fin M)),
      Disjoint F Fopp →
      (F = F₁ ∧ Fopp = F₂ ∨ F = F₂ ∧ Fopp = F₁) →
      ∀ b₁ ∈ H.image (mkKey1 F),
        ((H.filter (fun x => mkKey1 F x = b₁)).image (mkKey2 F)).card ≤ K := by
    intro F Fopp hdisj_FF hFF b₁ hb₁
    obtain ⟨x₀, hx₀H, rfl⟩ := Finset.mem_image.mp hb₁
    have hx₀_good : isGood c₀ x₀ := (Finset.mem_filter.mp (Finset.mem_filter.mp hx₀H).1).2
    have hreg_opp_le : (register B' M L Fopp x₀).card ≤ Umax := by
      have h1 : (register B' M L Fopp x₀).card * Q ≤ 100 * (k + 2) * n := by
        rcases hFF with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact hx₀_good.2.2.2.1
        · exact hx₀_good.2.2.1
      exact (Nat.le_div_iff_mul_le (by omega)).mpr h1
    have hcore_le : (core B' M L F x₀).card ≤ Umax := by
      have hsub : core B' M L F x₀ ⊆ register B' M L F x₀ := Finset.sdiff_subset
      have h1 : (register B' M L F x₀).card * Q ≤ 100 * (k + 2) * n := by
        rcases hFF with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hx₀_good.2.2.1
        · exact hx₀_good.2.2.2.1
      exact (Finset.card_le_card hsub).trans ((Nat.le_div_iff_mul_le (by omega)).mpr h1)
    let P_B := (register B' M L Fopp x₀).powerset.filter (fun T => T.card ≤ bB)
    let P_L := (core B' M L F x₀).powerset.filter (fun T => T.card ≤ bL)
    have himg_sub : (H.filter (fun y => mkKey1 F y = mkKey1 F x₀)).image (mkKey2 F) ⊆
        P_B ×ˢ (P_L ×ˢ P_L) := by
      intro p hp
      obtain ⟨y, hyF, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hyH, hyk1⟩ := Finset.mem_filter.mp hyF
      have hy_good : isGood c₀ y := (Finset.mem_filter.mp (Finset.mem_filter.mp hyH).1).2
      have hstem : stemEq B' M L F x₀ y := (hstem_iff F x₀ y).mp hyk1.symm
      have hcp : checkpoints B' M L x₀ = checkpoints B' M L y :=
        (Finset.mem_filter.mp hx₀H).2.trans (Finset.mem_filter.mp hyH).2.symm
      have hcompat : ∀ w : Fin n, w ∉ core B' M L F x₀ → w ∉ core B' M L F y → x₀ w = y w :=
        fun w hnx _ => hstem.2 w hnx
      have hout := (stem_incompatible_of_checkpoints_eq B' M L hL_pos hB'_len hB'_vis F hcp hcompat).1
      -- Show `highDegBridge B' L F₁ F₂ d y ⊆ register B' M L Fopp x₀` and size `≤ bB`.
      have hBy_sub : highDegBridge B' L F₁ F₂ d y ⊆ register B' M L Fopp x₀ := by
        intro v hv
        have hcr : v ∈ cross B' M L F₁ F₂ y := (Finset.mem_filter.mp hv).1
        have hv_reg_y : v ∈ register B' M L Fopp y := by
          rcases hFF with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact (Finset.mem_inter.mp (Finset.mem_sdiff.mp hcr).1).2
          · exact (Finset.mem_inter.mp (Finset.mem_sdiff.mp hcr).1).1
        obtain ⟨m, hmOpp, hvm⟩ := (mem_register_iff B' M L Fopp y v).mp hv_reg_y
        have hmNotF : m ∉ F := Finset.disjoint_right.mp hdisj_FF hmOpp
        rw [← (hout m hmNotF).2] at hvm
        exact (mem_register_iff B' M L Fopp x₀ v).mpr ⟨m, hmOpp, hvm⟩
      have hBy_card : (highDegBridge B' L F₁ F₂ d y).card ≤ bB :=
        (Nat.le_div_iff_mul_le (Nat.pow_pos (by omega))).mpr hy_good.2.2.2.2.1
      have hLy_sub : core B' M L F y ∩ lowDegVars (M := M) (L := L) B' d y ⊆ core B' M L F x₀ := by
        rw [← hstem.1]
        exact Finset.inter_subset_left
      have hLy_card : (core B' M L F y ∩ lowDegVars (M := M) (L := L) B' d y).card ≤ bL := by
        have h1 : (core B' M L F y ∩ lowDegVars (M := M) (L := L) B' d y).card ≤
            (lowDegVars (M := M) (L := L) B' d y).card :=
          Finset.card_le_card Finset.inter_subset_right
        have h2 : (lowDegVars (M := M) (L := L) B' d y).card ≤ bL :=
          (Nat.le_div_iff_mul_le (Nat.pow_pos (by omega))).mpr
            (by rw [Nat.mul_comm]; exact hy_good.2.2.2.2.2)
        exact h1.trans h2
      have hLyt_sub : (core B' M L F y ∩ lowDegVars (M := M) (L := L) B' d y).filter
          (fun v => y v = true) ⊆ core B' M L F x₀ :=
        (Finset.filter_subset _ _).trans hLy_sub
      have hLyt_card : ((core B' M L F y ∩ lowDegVars (M := M) (L := L) B' d y).filter
          (fun v => y v = true)).card ≤ bL :=
        (Finset.card_filter_le _ _).trans hLy_card
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hBy_sub, hBy_card⟩,
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hLy_sub, hLy_card⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hLyt_sub, hLyt_card⟩⟩⟩
    have hpow_card : ∀ (S : Finset (Fin n)) (b_sz : Nat), S.card ≤ Umax →
        (S.powerset.filter (fun T => T.card ≤ b_sz)).card ≤
          2 ^ (r_sh * b_sz + 2 * (Umax / 2 ^ r_sh + 1)) := by
      intro S b_sz hSU
      by_cases hb : b_sz ≤ S.card
      · refine (card_powerset_card_le S hb r_sh).trans (Nat.pow_le_pow_right (by omega) ?_)
        have hdiv := Nat.div_le_div_right (c := 2 ^ r_sh) hSU
        omega
      · have hle_all : (S.powerset.filter (fun T => T.card ≤ b_sz)).card ≤ 2 ^ S.card := by
          calc
            (S.powerset.filter (fun T => T.card ≤ b_sz)).card ≤ S.powerset.card :=
              Finset.card_filter_le _ _
            _ = 2 ^ S.card := Finset.card_powerset S
        refine hle_all.trans (Nat.pow_le_pow_right (by omega) ?_)
        have hb_pos : 1 ≤ b_exp := by dsimp [b_exp, ajtai05StratB]; omega
        have hdb_pos : 1 ≤ d * b_exp := Nat.mul_pos hd1 hb_pos
        have hr1 : 1 ≤ r_sh := by dsimp [r_sh]; omega
        have : S.card ≤ r_sh * b_sz := by
          calc
            S.card ≤ b_sz := by omega
            _ = 1 * b_sz := (Nat.one_mul _).symm
            _ ≤ r_sh * b_sz := Nat.mul_le_mul_right b_sz hr1
        omega
    have hPB := hpow_card (register B' M L Fopp x₀) bB hreg_opp_le
    have hPL := hpow_card (core B' M L F x₀) bL hcore_le
    calc
      ((H.filter (fun y => mkKey1 F y = mkKey1 F x₀)).image (mkKey2 F)).card
          ≤ (P_B ×ˢ (P_L ×ˢ P_L)).card := Finset.card_le_card himg_sub
      _ = P_B.card * (P_L.card * P_L.card) := by rw [Finset.card_product, Finset.card_product]
      _ ≤ 2 ^ (r_sh * bB + 2 * (Umax / 2 ^ r_sh + 1)) *
            (2 ^ (r_sh * bL + 2 * (Umax / 2 ^ r_sh + 1)) *
             2 ^ (r_sh * bL + 2 * (Umax / 2 ^ r_sh + 1))) :=
          Nat.mul_le_mul hPB (Nat.mul_le_mul hPL hPL)
      _ = K := by
          dsimp [K, K_exp]
          rw [← Nat.pow_add, ← Nat.pow_add]
          congr 1; ring
  -- Apply `subpartition_density_bound` with `t = 3` to BOTH sides `F₁` and `F₂`.
  have hsub1 := (subpartition_density_bound H (Finset.univ : Finset (Input n))
    (mkKey1 F₁) (mkKey2 F₁) mkW K 3
    (fun _ _ => Finset.subset_univ _)
    (fun x hx y hy hne => hW_disj_side F₁ x y hx hy hne)
    (hK_bound F₁ F₂ hF_disj (Or.inl ⟨rfl, rfl⟩))).1
  have hsub2 := (subpartition_density_bound H (Finset.univ : Finset (Input n))
    (mkKey1 F₂) (mkKey2 F₂) mkW K 3
    (fun _ _ => Finset.subset_univ _)
    (fun x hx y hy hne => hW_disj_side F₂ x y hx hy hne)
    (hK_bound F₂ F₁ hF_disj.symm (Or.inr ⟨rfl, rfl⟩))).1
  set Bad1 := H.filter (fun x =>
    3 * K * (Finset.univ : Finset (Input n)).card *
      (H.filter (fun y => mkKey1 F₁ y = mkKey1 F₁ x ∧ mkKey2 F₁ y = mkKey2 F₁ x)).card <
    H.card * (mkW (mkKey1 F₁ x)).card)
  set Bad2 := H.filter (fun x =>
    3 * K * (Finset.univ : Finset (Input n)).card *
      (H.filter (fun y => mkKey1 F₂ y = mkKey1 F₂ x ∧ mkKey2 F₂ y = mkKey2 F₂ x)).card <
    H.card * (mkW (mkKey1 F₂ x)).card)
  have hex_xbar : ∃ xbar ∈ H, xbar ∉ Bad1 ∧ xbar ∉ Bad2 := by
    by_contra hall
    push Not at hall
    have hcov : H ⊆ Bad1 ∪ Bad2 := fun x hx => by
      by_cases h1 : x ∈ Bad1
      · exact Finset.mem_union_left _ h1
      · exact Finset.mem_union_right _ (hall x hx h1)
    have hle := (Finset.card_le_card hcov).trans (Finset.card_union_le Bad1 Bad2)
    omega
  obtain ⟨xbar, hxbar_H, hxbar_ok1, hxbar_ok2⟩ := hex_xbar
  have hxbar_good : isGood c₀ xbar := (Finset.mem_filter.mp (Finset.mem_filter.mp hxbar_H).1).2
  have hxbar_eval : B'.eval xbar = b :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp
      (Finset.mem_filter.mp hxbar_H).1).1).1).2
  have hdens1 : H.card * 2 ^ (core B' M L F₁ xbar).card ≤
      3 * K * 2 ^ n * (H.filter (fun y => mkKey1 F₁ y = mkKey1 F₁ xbar ∧ mkKey2 F₁ y = mkKey2 F₁ xbar)).card := by
    have hnot : ¬ (3 * K * (Finset.univ : Finset (Input n)).card *
        (H.filter (fun y => mkKey1 F₁ y = mkKey1 F₁ xbar ∧ mkKey2 F₁ y = mkKey2 F₁ xbar)).card <
        H.card * (mkW (mkKey1 F₁ xbar)).card) := fun hlt =>
      hxbar_ok1 (Finset.mem_filter.mpr ⟨hxbar_H, hlt⟩)
    rw [hW_eq_stem, stemSubcube_card, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin] at hnot
    omega
  have hdens2 : H.card * 2 ^ (core B' M L F₂ xbar).card ≤
      3 * K * 2 ^ n * (H.filter (fun y => mkKey1 F₂ y = mkKey1 F₂ xbar ∧ mkKey2 F₂ y = mkKey2 F₂ xbar)).card := by
    have hnot : ¬ (3 * K * (Finset.univ : Finset (Input n)).card *
        (H.filter (fun y => mkKey1 F₂ y = mkKey1 F₂ xbar ∧ mkKey2 F₂ y = mkKey2 F₂ xbar)).card <
        H.card * (mkW (mkKey1 F₂ xbar)).card) := fun hlt =>
      hxbar_ok2 (Finset.mem_filter.mpr ⟨hxbar_H, hlt⟩)
    rw [hW_eq_stem, stemSubcube_card, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin] at hnot
    omega
  -- Step 8: Define `V₁ = core F₁ xbar \ L₁(xbar)` and `V₂ = core F₂ xbar \ L₂(xbar)`,
  -- prove their size lower bound `≥ 2 * q`, and prove `R_i`-classes yield cross-disjointness.
  set L₁ := core B' M L F₁ xbar ∩ lowDegVars (M := M) (L := L) B' d xbar
  set L₂ := core B' M L F₂ xbar ∩ lowDegVars (M := M) (L := L) B' d xbar
  set V₁ := core B' M L F₁ xbar \ L₁
  set V₂ := core B' M L F₂ xbar \ L₂
  have hV_disj : Disjoint V₁ V₂ :=
    (core_disjoint_of_disjoint B' M L hF_disj xbar).mono Finset.sdiff_subset Finset.sdiff_subset
  set r_scale := a + d * b_exp + 5
  set q := n / (2 ^ r_scale)
  have hq_ge : 1 ≤ q := by
    have h2r_le_C : 2 ^ r_scale ≤ C := by
      dsimp [C, ajtai05SizeExpDiv]
      have h1 : 2 ^ r_scale ≤ 2 ^ (maxA + D * maxB + 6) :=
        Nat.pow_le_pow_right (by omega) (by
          have : d * b_exp ≤ D * maxB := Nat.mul_le_mul hdD hb_le_max
          omega)
      have h2 : 1 ≤ 2 ^ 20 * (M + 1) * (maxA + D * maxB + 25) ^ 2 :=
        Nat.succ_le_of_lt (Nat.mul_pos
          (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.succ_pos _))
          (Nat.pow_pos (by omega)))
      calc
        2 ^ r_scale = 1 * 2 ^ r_scale := (Nat.one_mul _).symm
        _ ≤ (2 ^ 20 * (M + 1) * (maxA + D * maxB + 25) ^ 2) * 2 ^ (maxA + D * maxB + 6) :=
            Nat.mul_le_mul h2 h1
    have hle_n : 2 ^ r_scale ≤ n := h2r_le_C.trans (by
      have : C ≤ 1024 * C * C := by
        calc C = 1 * 1 * C := by ring
        _ ≤ 1024 * C * C := Nat.mul_le_mul_right C (by omega)
      exact this.trans hn_ge_C)
    exact (Nat.le_div_iff_mul_le (Nat.pow_pos (by omega))).mpr (by simpa using hle_n)
  -- Since `q = n / 2 ^ r_scale`, we have `n < (q + 1) * 2 ^ r_scale ≤ q * 2 ^ (r_scale + 1)`.
  have hn_le_q : n ≤ q * 2 ^ (r_scale + 1) := by
    have hdiv := Nat.div_add_mod n (2 ^ r_scale)
    have hmod : n % 2 ^ r_scale < 2 ^ r_scale := Nat.mod_lt n (Nat.pow_pos (by omega : 0 < 2))
    have h2 : 2 ^ (r_scale + 1) = 2 * 2 ^ r_scale := by rw [Nat.pow_succ, Nat.mul_comm]
    have hq1 : n < (q + 1) * 2 ^ r_scale := by
      have : (q + 1) * 2 ^ r_scale = 2 ^ r_scale * (n / 2 ^ r_scale) + 2 ^ r_scale := by
        dsimp [q]; ring
      omega
    have hq2 : (q + 1) * 2 ^ r_scale ≤ q * 2 ^ (r_scale + 1) := by
      rw [h2]; have : q + 1 ≤ 2 * q := by omega
      calc
        (q + 1) * 2 ^ r_scale ≤ (2 * q) * 2 ^ r_scale := Nat.mul_le_mul_right _ this
        _ = q * (2 * 2 ^ r_scale) := by ring
    exact (Nat.le_of_lt hq1).trans hq2
  -- Prove `2 * q ≤ V₁.card` and `2 * q ≤ V₂.card`.
  have hL_small : (lowDegVars (M := M) (L := L) B' d xbar).card ≤ q := by
    have h1 := hxbar_good.2.2.2.2.2
    have hpow_ge : 100 * D * 2 ^ (a + 1) * 2 ^ r_scale ≤ 2 ^ aPrev := by
      have hD_pow : D ≤ 2 ^ D := Nat.le_of_lt Nat.lt_two_pow_self
      have h100 : 100 ≤ 2 ^ 7 := by decide
      have haP : aPrev = 2 * a + (D + 1) * b_exp + D + 20 := by
        dsimp [aPrev, a, b_exp, ajtai05StratA, ajtai05StratB]
      calc
        100 * D * 2 ^ (a + 1) * 2 ^ r_scale
            ≤ 2 ^ 7 * 2 ^ D * 2 ^ (a + 1) * 2 ^ r_scale :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul h100 hD_pow))
        _ = 2 ^ (7 + D + (a + 1) + r_scale) := by
              rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
        _ ≤ 2 ^ aPrev := Nat.pow_le_pow_right (by omega) (by
              have hdb1 : d * b_exp ≤ D * b_exp := Nat.mul_le_mul_right b_exp hdD
              have hdb2 : D * b_exp ≤ (D + 1) * b_exp := Nat.mul_le_mul_right b_exp (by omega)
              omega)
    have hmul : (lowDegVars (M := M) (L := L) B' d xbar).card * 2 ^ r_scale ≤ n := by
      have hpos_f : 0 < 100 * D * 2 ^ (a + 1) := by positivity
      have h2 : ((lowDegVars (M := M) (L := L) B' d xbar).card * 2 ^ r_scale) *
          (100 * D * 2 ^ (a + 1)) ≤ n * (100 * D * 2 ^ (a + 1)) := by
        calc
          ((lowDegVars (M := M) (L := L) B' d xbar).card * 2 ^ r_scale) * (100 * D * 2 ^ (a + 1))
              = (lowDegVars (M := M) (L := L) B' d xbar).card * (100 * D * 2 ^ (a + 1) * 2 ^ r_scale) := by ring
          _ ≤ (lowDegVars (M := M) (L := L) B' d xbar).card * 2 ^ aPrev := Nat.mul_le_mul_left _ hpow_ge
          _ = 2 ^ aPrev * (lowDegVars (M := M) (L := L) B' d xbar).card := Nat.mul_comm _ _
          _ ≤ 100 * D * 2 ^ (a + 1) * n := h1
          _ = n * (100 * D * 2 ^ (a + 1)) := by ring
      exact Nat.le_of_mul_le_mul_right h2 hpos_f
    exact (Nat.le_div_iff_mul_le (Nat.pow_pos (by omega))).mpr hmul
  have hcore_ge_3q : ∀ (F : Finset (Fin M)),
      n ≤ 2 * Q ^ d * 2 ^ (a + 1) *
        ((degVars (M := M) (L := L) B' d xbar).filter (fun v => v ∈ core B' M L F xbar)).card →
      3 * q ≤ (core B' M L F xbar).card := by
    intro F hF
    have hsub_c : (degVars (M := M) (L := L) B' d xbar).filter (fun v => v ∈ core B' M L F xbar) ⊆
        core B' M L F xbar := fun v hv => (Finset.mem_filter.mp hv).2
    have hQd_eq : Q ^ d = 2 ^ (d * b_exp) := by
      dsimp [Q]; rw [← Nat.pow_mul, Nat.mul_comm]
    have h2r : 2 ^ r_scale = 8 * (2 * Q ^ d * 2 ^ (a + 1)) := by
      rw [hQd_eq]
      have : r_scale = 4 + d * b_exp + (a + 1) := by dsimp [r_scale]; omega
      rw [this, Nat.pow_add, Nat.pow_add]
      ring
    have hmul : (3 * q) * (2 * Q ^ d * 2 ^ (a + 1)) ≤
        (core B' M L F xbar).card * (2 * Q ^ d * 2 ^ (a + 1)) := by
      calc
        (3 * q) * (2 * Q ^ d * 2 ^ (a + 1))
            ≤ (8 * q) * (2 * Q ^ d * 2 ^ (a + 1)) :=
              Nat.mul_le_mul_right _ (by omega)
        _ = q * 2 ^ r_scale := by rw [h2r]; ring
        _ ≤ n := Nat.div_mul_le_self n (2 ^ r_scale)
        _ ≤ 2 * Q ^ d * 2 ^ (a + 1) *
              ((degVars (M := M) (L := L) B' d xbar).filter (fun v => v ∈ core B' M L F xbar)).card := hF
        _ ≤ 2 * Q ^ d * 2 ^ (a + 1) * (core B' M L F xbar).card :=
              Nat.mul_le_mul_left _ (Finset.card_le_card hsub_c)
        _ = (core B' M L F xbar).card * (2 * Q ^ d * 2 ^ (a + 1)) := Nat.mul_comm _ _
    exact Nat.le_of_mul_le_mul_right hmul (by positivity)
  have hV₁_ge : 2 * q ≤ V₁.card := by
    have hc := hcore_ge_3q F₁ hxbar_good.1
    have hL1 : L₁.card ≤ q := (Finset.card_le_card Finset.inter_subset_right).trans hL_small
    have hsd : V₁.card = (core B' M L F₁ xbar).card - L₁.card :=
      Finset.card_sdiff_of_subset Finset.inter_subset_left
    omega
  have hV₂_ge : 2 * q ≤ V₂.card := by
    have hc := hcore_ge_3q F₂ hxbar_good.2.1
    have hL2 : L₂.card ≤ q := (Finset.card_le_card Finset.inter_subset_right).trans hL_small
    have hsd : V₂.card = (core B' M L F₂ xbar).card - L₂.card :=
      Finset.card_sdiff_of_subset Finset.inter_subset_left
    omega
  -- Prove `R₁` and `R₂` fiber elements agree with `xbar` outside `V₁`/`V₂` AND avoid `V₂`/`V₁`.
  set H₁ := H.filter (fun y => mkKey1 F₁ y = mkKey1 F₁ xbar ∧ mkKey2 F₁ y = mkKey2 F₁ xbar)
  set H₂ := H.filter (fun y => mkKey1 F₂ y = mkKey1 F₂ xbar ∧ mkKey2 F₂ y = mkKey2 F₂ xbar)
  have hH₁_props : ∀ y ∈ H₁,
      checkpoints B' M L y = checkpoints B' M L xbar ∧
      (∀ v : Fin n, v ∉ V₁ → y v = xbar v) ∧
      Disjoint V₂ (register B' M L F₁ y) := by
    intro y hy
    obtain ⟨hyH, hyk1, hyk2⟩ := Finset.mem_filter.mp hy
    have hcp : checkpoints B' M L y = checkpoints B' M L xbar :=
      (Finset.mem_filter.mp hyH).2.trans (Finset.mem_filter.mp hxbar_H).2.symm
    have hstem : stemEq B' M L F₁ xbar y := (hstem_iff F₁ xbar y).mp hyk1.symm
    have hBr : highDegBridge B' L F₁ F₂ d y = highDegBridge B' L F₁ F₂ d xbar := (Prod.mk.inj hyk2).1
    have hL_eq : core B' M L F₁ y ∩ lowDegVars (M := M) (L := L) B' d y = L₁ :=
      (Prod.mk.inj (Prod.mk.inj hyk2).2).1
    have hLt_eq : (core B' M L F₁ y ∩ lowDegVars (M := M) (L := L) B' d y).filter (fun v => y v = true) =
        L₁.filter (fun v => xbar v = true) := (Prod.mk.inj (Prod.mk.inj hyk2).2).2
    refine ⟨hcp, ?_, ?_⟩
    · intro v hv
      by_cases hvc : v ∈ core B' M L F₁ xbar
      · have hvL : v ∈ L₁ := by
          by_contra hnot; exact hv (Finset.mem_sdiff.mpr ⟨hvc, hnot⟩)
        have hiff : y v = true ↔ xbar v = true := by
          have h1 : v ∈ L₁.filter (fun w => xbar w = true) ↔ xbar v = true := by
            simp [hvL]
          have h2 : v ∈ (core B' M L F₁ y ∩ lowDegVars (M := M) (L := L) B' d y).filter
              (fun w => y w = true) ↔ y v = true := by
            rw [hL_eq]; simp [hvL]
          rw [← h1, ← h2, hLt_eq]
        cases hyb : y v <;> cases hxb : xbar v <;> simp_all
      · exact (hstem.2 v hvc).symm
    · rw [Finset.disjoint_left]
      intro v hvV₂ hvreg
      have hvc2 : v ∈ core B' M L F₂ xbar := (Finset.mem_sdiff.mp hvV₂).1
      have hnotL2 : v ∉ L₂ := (Finset.mem_sdiff.mp hvV₂).2
      have hdeg_ge : d ≤ varDegree B' M L xbar v := by
        by_contra hlt
        push Not at hlt
        exact hnotL2 (Finset.mem_inter.mpr ⟨hvc2, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hlt⟩⟩)
      have ⟨hcr, hinc⟩ := degree_strict_inc_of_core_hit B' M L hL_pos hB'_len hB'_vis
        hF_disj hcp.symm hstem hvc2 hvreg
      have hvBy : v ∈ highDegBridge B' L F₁ F₂ d y :=
        Finset.mem_filter.mpr ⟨hcr, by omega⟩
      rw [hBr] at hvBy
      exact Finset.disjoint_left.mp (cross_disjoint_core_right B' M L hF_disj xbar)
        (Finset.mem_filter.mp hvBy).1 hvc2
  have hH₂_props : ∀ y ∈ H₂,
      checkpoints B' M L y = checkpoints B' M L xbar ∧
      (∀ v : Fin n, v ∉ V₂ → y v = xbar v) ∧
      Disjoint V₁ (register B' M L F₂ y) := by
    intro y hy
    obtain ⟨hyH, hyk1, hyk2⟩ := Finset.mem_filter.mp hy
    have hcp : checkpoints B' M L y = checkpoints B' M L xbar :=
      (Finset.mem_filter.mp hyH).2.trans (Finset.mem_filter.mp hxbar_H).2.symm
    have hstem : stemEq B' M L F₂ xbar y := (hstem_iff F₂ xbar y).mp hyk1.symm
    have hBr : highDegBridge B' L F₁ F₂ d y = highDegBridge B' L F₁ F₂ d xbar := (Prod.mk.inj hyk2).1
    have hL_eq : core B' M L F₂ y ∩ lowDegVars (M := M) (L := L) B' d y = L₂ :=
      (Prod.mk.inj (Prod.mk.inj hyk2).2).1
    have hLt_eq : (core B' M L F₂ y ∩ lowDegVars (M := M) (L := L) B' d y).filter (fun v => y v = true) =
        L₂.filter (fun v => xbar v = true) := (Prod.mk.inj (Prod.mk.inj hyk2).2).2
    refine ⟨hcp, ?_, ?_⟩
    · intro v hv
      by_cases hvc : v ∈ core B' M L F₂ xbar
      · have hvL : v ∈ L₂ := by
          by_contra hnot; exact hv (Finset.mem_sdiff.mpr ⟨hvc, hnot⟩)
        have hiff : y v = true ↔ xbar v = true := by
          have h1 : v ∈ L₂.filter (fun w => xbar w = true) ↔ xbar v = true := by
            simp [hvL]
          have h2 : v ∈ (core B' M L F₂ y ∩ lowDegVars (M := M) (L := L) B' d y).filter
              (fun w => y w = true) ↔ y v = true := by
            rw [hL_eq]; simp [hvL]
          rw [← h1, ← h2, hLt_eq]
        cases hyb : y v <;> cases hxb : xbar v <;> simp_all
      · exact (hstem.2 v hvc).symm
    · rw [Finset.disjoint_left]
      intro v hvV₁ hvreg
      have hvc1 : v ∈ core B' M L F₁ xbar := (Finset.mem_sdiff.mp hvV₁).1
      have hnotL1 : v ∉ L₁ := (Finset.mem_sdiff.mp hvV₁).2
      have hdeg_ge : d ≤ varDegree B' M L xbar v := by
        by_contra hlt
        push Not at hlt
        exact hnotL1 (Finset.mem_inter.mpr ⟨hvc1, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hlt⟩⟩)
      have ⟨hcr, hinc⟩ := degree_strict_inc_of_core_hit B' M L hL_pos hB'_len hB'_vis
        hF_disj.symm hcp.symm hstem hvc1 hvreg
      have hcr12 : v ∈ cross B' M L F₁ F₂ y := by
        rw [mem_cross_iff_varIntervals B' M L F₁ F₂ hF_disj y v]
        rw [mem_cross_iff_varIntervals B' M L F₂ F₁ hF_disj.symm y v] at hcr
        refine ⟨by rw [Finset.union_comm]; exact hcr.1, hcr.2.2, hcr.2.1⟩
      have hvBy : v ∈ highDegBridge B' L F₁ F₂ d y :=
        Finset.mem_filter.mpr ⟨hcr12, by omega⟩
      rw [hBr] at hvBy
      exact Finset.disjoint_left.mp (cross_disjoint_core_left B' M L hF_disj xbar)
        (Finset.mem_filter.mp hvBy).1 hvc1
  -- Step 9: Compute the deficit exponent `δ` and verify `δ ≤ q / (65536 * (r_scale + 1 + 16) ^ 2)`.
  set r_out := r_scale + 1
  have hr_out_ge : 1 ≤ r_out := by omega
  set R_den := 65536 * (r_out + 16) ^ 2
  have hq_rank_ge : 16 ≤ q / (8192 * (r_out + 16) ^ 2) := by
    have hR_le : r_out + 16 ≤ maxA + D * maxB + 25 := by
      have : d * b_exp ≤ D * maxB := Nat.mul_le_mul hdD hb_le_max
      dsimp [r_out, r_scale]; omega
    have h1 : 16 * (8192 * (r_out + 16) ^ 2) * 2 ^ r_scale ≤ n := by
      have h2 : 16 * (8192 * (r_out + 16) ^ 2) * 2 ^ r_scale ≤ C := by
        dsimp [C, ajtai05SizeExpDiv]
        have hsq : (r_out + 16) ^ 2 ≤ (maxA + D * maxB + 25) ^ 2 := Nat.pow_le_pow_left hR_le 2
        have hp : 2 ^ r_scale ≤ 2 ^ (maxA + D * maxB + 6) :=
          Nat.pow_le_pow_right (by omega) (by
            have : d * b_exp ≤ D * maxB := Nat.mul_le_mul hdD hb_le_max
            dsimp [r_scale]; omega)
        have h16 : 16 * 8192 ≤ 2 ^ 20 * (M + 1) := by
          have h20 : 16 * 8192 ≤ 2 ^ 20 := by
            have h10 : 2 ^ 10 = 1024 := rfl
            rw [show (20 : Nat) = 10 + 10 from rfl, Nat.pow_add, h10]
            omega
          exact h20.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
        calc
          16 * (8192 * (r_out + 16) ^ 2) * 2 ^ r_scale
              = (16 * 8192) * (r_out + 16) ^ 2 * 2 ^ r_scale := by ring
          _ ≤ (2 ^ 20 * (M + 1)) * (maxA + D * maxB + 25) ^ 2 * 2 ^ (maxA + D * maxB + 6) :=
              Nat.mul_le_mul (Nat.mul_le_mul h16 hsq) hp
      have hCn : C ≤ n := by
        calc C = 1 * 1 * C := by ring
        _ ≤ 1024 * C * C := Nat.mul_le_mul_right C (by omega)
        _ ≤ n := hn_ge_C
      exact h2.trans hCn
    have h2 : 16 * (8192 * (r_out + 16) ^ 2) ≤ q :=
      (Nat.le_div_iff_mul_le (Nat.pow_pos (by omega))).mpr h1
    exact (Nat.le_div_iff_mul_le (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))).mpr h2
  -- Total multiplicative loss factor `3 * K * (4 * 2^(a+1) * B'.size^(M+1))` is `≤ 2 ^ (q / R_den)`.
  have hloss_bound : 3 * K * (4 * 2 ^ (a + 1) * B'.size ^ (M + 1)) ≤ 2 ^ (q / R_den) :=
    ajtai05_loss_bound_aux (k := k) (n := n) (M := M) (D := D) (d := d) (a := a) (aPrev := aPrev)
      (b_exp := b_exp) (maxA := maxA) (maxB := maxB) (Q := Q) (r_scale := r_scale) (r_out := r_out)
      (r_sh := r_sh) (q := q) (R_den := R_den) (C := C) (bB := bB) (bL := bL) (Umax := Umax)
      (K_exp := K_exp) (sz := B'.size) rfl (by omega) hdD ha_le_max hb_le_max rfl
      (by dsimp [aPrev, a, b_exp, ajtai05StratA, ajtai05StratB]) rfl (by omega) rfl rfl rfl rfl
      hq_ge rfl rfl (by omega) hn_ge_C hn_le_q rfl rfl rfl rfl hB'_size
  -- Step 10: Median-split `V₁, V₂` into ordered equal-size `W₁ < W₂` of cardinality `q`,
  -- slice `H₁, H₂` via `slice_pigeonhole`, and assemble the monochromatic `EmbeddedRect n`!
  rcases exists_ordered_half_subsets hq_ge hV_disj hV₁_ge hV₂_ge with
    ⟨W₁, hW₁, W₂, hW₂, hW₁c, hW₂c, hord⟩ | ⟨W₁, hW₁, W₂, hW₂, hW₁c, hW₂c, hord⟩
  · obtain ⟨rect, hmono, hord', h1, h2, hd1', hd2'⟩ :=
      build_ordered_embedded_rect B B' b xbar H hB'_eval hB'_len hxbar_eval hH_pos hH_card_lb
        hloss_bound F₁ F₂ V₁ V₂ W₁ W₂ H₁ H₂ hW₁ hW₂ hW₁c hW₂c hord
        Finset.sdiff_subset Finset.sdiff_subset hV_disj hdens1 hdens2 hH₁_props hH₂_props
    exact ⟨rect, b, r_out, q, hmono, hord', h1, h2, hr_out_ge, hn_le_q, hq_rank_ge, hd1', hd2'⟩
  · obtain ⟨rect, hmono, hord', h1, h2, hd1', hd2'⟩ :=
      build_ordered_embedded_rect B B' b xbar H hB'_eval hB'_len hxbar_eval hH_pos hH_card_lb
        hloss_bound F₂ F₁ V₂ V₁ W₁ W₂ H₂ H₁ hW₁ hW₂ hW₁c hW₂c hord
        Finset.sdiff_subset Finset.sdiff_subset hV_disj.symm hdens2 hdens1 hH₂_props hH₁_props
    exact ⟨rect, b, r_out, q, hmono, hord', h1, h2, hr_out_ge, hn_le_q, hq_rank_ge, hd1', hd2'⟩

end PNP.Ajtai05RamseyRectangleCore
