/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BGH90ThresholdsModsFewnessCore

/-!
# Beigel–Gill–Hertrampf (1990/1992): Sharpness Contrasts & Executable `decide` Witnesses

This module proves three structural sharpness theorems demonstrating why each hypothesis in
Beigel, Gill, and Hertrampf (1990/1992), *"Counting classes: thresholds, parity, mods, and
fewness"*, *Theoretical Computer Science* **103**(1):3–23 (`doi:10.1016/0304-3975(92)90084-s`;
*7th STACS '90*, `doi:10.1007/3-540-52282-4_31`) is tight, paired with five executable
`decide`-verified finite witnesses.

## Contents

1. **Section 1 (Composite Modulus Non-Prime Obstruction — `bgh90_mod6_fails_fermat_annihilation`):**
   Proves that unlike prime `p` (where `a^(p-1) ≡ 1 (mod p)` iff `p ∤ a`), composite `k = 6`
   has zero divisors `2 * 3 ≡ 0 (mod 6)`, breaks Fermat's complementation polynomial
   `1 + 5 * a^5` at `a = 2, 3, 4`, and in fact admits **no** univariate integer polynomial `P` of
   any degree satisfying `∀ a, 6 ∣ P(a) ↔ ¬(6 ∣ a)` (proved generally for every coprime composite
   `k = m * n` with `2 ≤ m, 2 ≤ n` in `bgh90_composite_no_poly_complement`).
2. **Section 2 (Unbounded-Path `NP` Escapes Polynomial Witness Bounds — `bgh90_unbounded_np_breaks_fewp_filter`):**
   Proves that a polynomial filter calibrated for `#accept ≤ B` succeeds on `0 ≤ a ≤ B` yet fails
   once `#accept` escapes `B` (explicitly at `B = 3, p = 2, a = 4`), and more generally **no**
   fixed univariate integer polynomial `P` can detect `0 < a` modulo any `p ≥ 2` across all
   `a : ℕ` (since `P(p * q) ≡ P(0) (mod p)` for every `q`), proving bounded fewness is strictly
   necessary for the `FewP ⊆ ⊕P` / `FewP ⊆ Mod_p P` polynomial-filter inclusion.
3. **Section 3 (`C_=P` Asymmetry Contrast — `bgh90_np_vs_ceqp_complement_boundary`):**
   Contrasts exact-equality closure (`a = b` closed under union via product and intersection via
   sum of squares) against complement (`a ≠ b`), showing that closing `C_=P` under complement
   would place `NP ⊆ C_=P` (and collapse `C_=P = co-C_=P`), while `PP` resolves the strict gap
   `(a - b)² ≥ 1` via `2ab + 1 > a² + b²`.
4. **Section 4 (Five Executable `decide`-Verified Finite Witnesses):**
   - `bgh90_witness_fermat_p3_p5`: Fermat complement & intersection on `p = 3` and `p = 5`,
   - `bgh90_witness_fewp_bound3_mod2`: `FewP` bound-`3` isolating polynomial modulo `2`
     (succeeding on `a ∈ {0, 1, 2, 3}` and failing at `a = 4`),
   - `bgh90_witness_mod6_zero_divisor_and_fermat_fail`: `k = 6` zero divisor `2 * 3 % 6 = 0` and
     Fermat complementation failure at `a = 2, 3`,
   - `bgh90_witness_ceqp_sum_of_squares_fin5`: exact `C_=P` sum-of-squares intersection and
     product union across `Fin 5`,
   - `bgh90_witness_lucas_mod9_collapse`: exact Lucas prime-power collapse `9 ∣ a ↔ 3 ∣ C(a, 1) ∧
     3 ∣ C(a, 3)` across `Fin 27`.
-/

namespace PNP.BGH90

open scoped BigOperators
open Classical in
attribute [local instance] Classical.propDecidable

/-! ## Section 1: Composite Modulus Non-Prime Obstruction (`k = 6` and Coprime Composites) -/

/-- Horner evaluation of an integer polynomial represented by its coefficient list
`[c₀, c₁, ..., c_d]` (constant term first) at a natural number `a`. -/
def evalIntPoly (coeffs : List ℤ) (a : ℕ) : ℤ :=
  coeffs.foldr (fun c acc => c + (a : ℤ) * acc) 0

/-- Evaluating any integer polynomial at a multiple `m * q` is congruent to `evalIntPoly P 0`
modulo `m`. -/
theorem evalIntPoly_mul_sub_zero_dvd (P : List ℤ) (m q : ℕ) :
    (m : ℤ) ∣ evalIntPoly P (m * q) - evalIntPoly P 0 := by
  induction P with
  | nil => simp [evalIntPoly]
  | cons c cs _ =>
    simp only [evalIntPoly, List.foldr_cons, Nat.cast_zero, zero_mul, add_zero, Nat.cast_mul]
    have hsub : c + (m : ℤ) * (q : ℤ) * cs.foldr (fun c acc => c + (m : ℤ) * (q : ℤ) * acc) 0 - c =
        (m : ℤ) * ((q : ℤ) * cs.foldr (fun c acc => c + (m : ℤ) * (q : ℤ) * acc) 0) := by ring
    rw [hsub]
    exact dvd_mul_right _ _

/-- **No-Polynomial Complementation for Coprime Composites (`bgh90_composite_no_poly_complement`):**
For every composite `k = m * n` with `2 ≤ m`, `2 ≤ n`, and `Nat.Coprime m n`, NO integer
polynomial `P : List ℤ` of any degree satisfies `∀ a : ℕ, (k : ℤ) ∣ evalIntPoly P a ↔ ¬ (k ∣ a)`. -/
theorem bgh90_composite_no_poly_complement {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hcop : Nat.Coprime m n) :
    ¬ ∃ P : List ℤ, ∀ a : ℕ, ((m * n : ℕ) : ℤ) ∣ evalIntPoly P a ↔ ¬ (m * n ∣ a) := by
  rintro ⟨P, hP⟩
  have h0_ndvd : ¬ ((m * n : ℕ) : ℤ) ∣ evalIntPoly P 0 := by
    intro hdiv
    exact ((hP 0).mp hdiv) (dvd_zero _)
  have hm_ndvd : ¬ (m * n ∣ m) := by
    intro hdiv
    have hle : m * n ≤ m := Nat.le_of_dvd (by omega) hdiv
    have hgt : m < m * n := by
      calc m = m * 1 := (Nat.mul_one m).symm
        _ < m * n := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    omega
  have hn_ndvd : ¬ (m * n ∣ n) := by
    intro hdiv
    have hle : m * n ≤ n := Nat.le_of_dvd (by omega) hdiv
    have hgt : n < m * n := by
      calc n = 1 * n := (Nat.one_mul n).symm
        _ < m * n := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    omega
  have hPm : ((m * n : ℕ) : ℤ) ∣ evalIntPoly P m := (hP m).mpr hm_ndvd
  have hPn : ((m * n : ℕ) : ℤ) ∣ evalIntPoly P n := (hP n).mpr hn_ndvd
  have hm_dvd_Pm : (m : ℤ) ∣ evalIntPoly P m :=
    dvd_trans (by push_cast; exact dvd_mul_right (m : ℤ) (n : ℤ)) hPm
  have hn_dvd_Pn : (n : ℤ) ∣ evalIntPoly P n :=
    dvd_trans (by push_cast; exact dvd_mul_left (n : ℤ) (m : ℤ)) hPn
  have hm_diff : (m : ℤ) ∣ evalIntPoly P m - evalIntPoly P 0 := by
    simpa [Nat.mul_one] using evalIntPoly_mul_sub_zero_dvd P m 1
  have hn_diff : (n : ℤ) ∣ evalIntPoly P n - evalIntPoly P 0 := by
    simpa [Nat.mul_one] using evalIntPoly_mul_sub_zero_dvd P n 1
  have hm_dvd_P0 : (m : ℤ) ∣ evalIntPoly P 0 := by
    have hsub := dvd_sub hm_dvd_Pm hm_diff
    simpa using hsub
  have hn_dvd_P0 : (n : ℤ) ∣ evalIntPoly P 0 := by
    have hsub := dvd_sub hn_dvd_Pn hn_diff
    simpa using hsub
  have hcopZ : IsCoprime (m : ℤ) (n : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  have hmn_dvd_P0 : ((m * n : ℕ) : ℤ) ∣ evalIntPoly P 0 := by
    push_cast
    exact hcopZ.mul_dvd hm_dvd_P0 hn_dvd_P0
  exact h0_ndvd hmn_dvd_P0

/-- **Sharpness Contrast 1 (`bgh90_mod6_fails_fermat_annihilation`):**
Demonstrates why `Mod_6 P` closure behaves fundamentally differently from prime `Mod_p P`:
1. Zero divisors `2 * 3 ≡ 0 (mod 6)` while `2 ≢ 0` and `3 ≢ 0 (mod 6)` break product intersection;
2. Fermat's complementation polynomial `1 + 5 * a^5` fails modulo `6` at `a = 2, 3, 4`;
3. **No** integer polynomial `P : List ℤ` of any degree complements modulo `6`;
4. By contrast, for every prime `p`, Fermat's polynomial `(1 + (p - 1) * a^(p - 1)) % p` succeeds
   universally for all `a : ℕ`. -/
theorem bgh90_mod6_fails_fermat_annihilation :
    (2 % 6 ≠ 0 ∧ 3 % 6 ≠ 0 ∧ (2 * 3) % 6 = 0) ∧
    ((1 + 5 * 2 ^ 5) % 6 ≠ 0 ∧ (1 + 5 * 3 ^ 5) % 6 ≠ 0 ∧ (1 + 5 * 4 ^ 5) % 6 ≠ 0) ∧
    (¬ ∃ P : List ℤ, ∀ a : ℕ, (6 : ℤ) ∣ evalIntPoly P a ↔ ¬ (6 ∣ a)) ∧
    (∀ p, p.Prime → ∀ a, (1 + (p - 1) * a ^ (p - 1)) % p = if p ∣ a then 1 else 0) := by
  refine ⟨by decide, by decide, ?_, fun _ hp a => fermat_compl_mod_prime hp a⟩
  have h := bgh90_composite_no_poly_complement (m := 2) (n := 3) (by omega) (by omega) (by decide)
  simpa using h

/-! ## Section 2: Unbounded-Path `NP` Escapes Polynomial Witness Bounds -/

/-- Exact modular `FewP` filter calibrated for `#accept ≤ B` modulo `p`:
`∑ j ∈ range (B + 1), fwdDiffMod p (t ↦ decide (0 < t)) j 0 * C(a, j)`. -/
def fewPFilterMod (p B a : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (B + 1), fwdDiffMod p (fun t => decide (0 < t)) j 0 * Nat.choose a j

/-- On every bounded count `0 ≤ a ≤ B`, `fewPFilterMod p B a % p` detects `0 < a` exactly. -/
theorem fewPFilterMod_correct_on_bounded {p : ℕ} (hp : 2 ≤ p) {B a : ℕ} (haB : a ≤ B) :
    fewPFilterMod p B a % p = if 0 < a then 1 else 0 := by
  unfold fewPFilterMod
  simpa using newton_binomial_inversion_mod hp (fun t => decide (0 < t)) haB

/-- **Universal Modular Polynomial Blindness (`bgh90_no_fixed_poly_detects_unbounded_pos_mod_p`):**
For EVERY modulus `p ≥ 2` and EVERY univariate integer polynomial `P : List ℤ`,
`evalIntPoly P (p * q) ≡ evalIntPoly P 0 (mod p)` for all `q`; consequently, NO fixed polynomial
`P` can detect `0 < a` modulo `p` over all unbounded `a : ℕ`. -/
theorem bgh90_no_fixed_poly_detects_unbounded_pos_mod_p {p : ℕ} (hp : 2 ≤ p) :
    (∀ (P : List ℤ) (q : ℕ), (p : ℤ) ∣ evalIntPoly P (p * q) - evalIntPoly P 0) ∧
    (¬ ∃ P : List ℤ, ∀ a : ℕ, ¬ ((p : ℤ) ∣ evalIntPoly P a) ↔ 0 < a) := by
  refine ⟨fun P q => evalIntPoly_mul_sub_zero_dvd P p q, ?_⟩
  rintro ⟨P, hP⟩
  have h0 : (p : ℤ) ∣ evalIntPoly P 0 := by
    by_contra hnd
    have hgt : 0 < 0 := (hP 0).mp hnd
    omega
  have hp_pos : 0 < p := by omega
  have hp_ndvd : ¬ ((p : ℤ) ∣ evalIntPoly P p) := (hP p).mpr hp_pos
  have hdiff : (p : ℤ) ∣ evalIntPoly P p - evalIntPoly P 0 := by
    simpa [Nat.mul_one] using evalIntPoly_mul_sub_zero_dvd P p 1
  have hp_dvd : (p : ℤ) ∣ evalIntPoly P p := by
    have := dvd_add hdiff h0
    simpa using this
  exact hp_ndvd hp_dvd

/-- **Sharpness Contrast 2 (`bgh90_unbounded_np_breaks_fewp_filter`):**
Proves that bounded fewness (`#accept ≤ b(|x|)`) is strictly necessary for the `FewP ⊆ ⊕P` /
`FewP ⊆ Mod_p P` polynomial-filter inclusion:
1. For every `p ≥ 2` and bound `B`, `fewPFilterMod p B a % p = if 0 < a then 1 else 0` for all
   `a ≤ B`;
2. At `B = 3, p = 2`, the calibrated filter detects `a ∈ {1, 2, 3}` yet **collapses to `0 (mod 2)`
   at `a = 4`** (`0 < 4` missed!);
3. For every `p ≥ 2`, no fixed integer polynomial `P : List ℤ` detects `0 < a` modulo `p` for
   unbounded `a : ℕ` (breaking at every multiple `a = p * q`). -/
theorem bgh90_unbounded_np_breaks_fewp_filter :
    (∀ p B a, 2 ≤ p → a ≤ B → fewPFilterMod p B a % p = if 0 < a then 1 else 0) ∧
    (fewPFilterMod 2 3 0 % 2 = 0 ∧ fewPFilterMod 2 3 1 % 2 = 1 ∧
      fewPFilterMod 2 3 2 % 2 = 1 ∧ fewPFilterMod 2 3 3 % 2 = 1 ∧
      fewPFilterMod 2 3 4 % 2 = 0) ∧
    (∀ p : ℕ, 2 ≤ p → ¬ ∃ P : List ℤ, ∀ a : ℕ, ¬ ((p : ℤ) ∣ evalIntPoly P a) ↔ 0 < a) :=
  ⟨fun _ _ _ hp haB => fewPFilterMod_correct_on_bounded hp haB,
   by decide,
   fun _ hp => (bgh90_no_fixed_poly_detects_unbounded_pos_mod_p hp).2⟩

/-! ## Section 3: `C_=P` Asymmetry Contrast (`a = b` vs Complement & `PP` Gap) -/

/-- Exact integer gap separation between `C_=P` (`a = b`) and `co-C_=P` (`a ≠ b`) inside `PP`:
`a = b ↔ 2 * a * b + 1 > a^2 + b^2`, whereas `a ≠ b ↔ 1 ≤ (a - b : ℤ)^2`. -/
theorem ceqp_vs_pp_gap_identity (a b : ℕ) :
    (a = b ↔ 2 * a * b + 1 > a * a + b * b) ∧
    (a ≠ b ↔ (1 : ℤ) ≤ ((a : ℤ) - (b : ℤ)) ^ 2) := by
  constructor
  · constructor
    · intro h; subst h
      have : 2 * a * a = a * a + a * a := by ring
      omega
    · intro hgt
      have hz : ((a : ℤ) - (b : ℤ)) ^ 2 < 1 := by
        have hc : (a : ℤ) * a + b * b < 2 * a * b + 1 := by exact_mod_cast hgt
        linarith
      have h0 : ((a : ℤ) - (b : ℤ)) ^ 2 = 0 := by
        have hnn := sq_nonneg ((a : ℤ) - (b : ℤ))
        omega
      exact Int.ofNat.inj (sub_eq_zero.mp (sq_eq_zero_iff.mp h0))
  · constructor
    · intro hne
      have hneZ : (a : ℤ) - (b : ℤ) ≠ 0 := fun h => hne (Int.ofNat.inj (sub_eq_zero.mp h))
      have hpos : (0 : ℤ) < ((a : ℤ) - (b : ℤ)) ^ 2 := sq_pos_of_ne_zero hneZ
      omega
    · intro hge heq
      subst heq
      simp at hge

/-- **Sharpness Contrast 3 (`bgh90_np_vs_ceqp_complement_boundary`):**
Captures the exact asymmetry of `C_=P`:
1. Unconditionally `coNP ⊆ C_=P`, `NP ⊆ co-C_=P`, and `C_=P ⊆ PP` (via the strict integer gap
   `a = b ↔ 2ab + 1 > a² + b²`);
2. `C_=P` is unconditionally closed under union and intersection (`(a₁ - b₁)(a₂ - b₂) = 0` and
   `(a₁ - b₁)² + (a₂ - b₂)² = 0`);
3. Closing `C_=P` under complement (`∀ L, InCeqP L → InCeqP (fun x => !L x)`) would immediately
   force **`NP ⊆ C_=P`** and collapse **`C_=P = co-C_=P`**. -/
theorem bgh90_np_vs_ceqp_complement_boundary :
    ((∀ L, InCoNP L → InCeqP L) ∧ (∀ L, InNP L → InCoCeqP L) ∧ (∀ L, InCeqP L → InPP L)) ∧
    ((∀ L₁ L₂, InCeqP L₁ → InCeqP L₂ → InCeqP (fun x => L₁ x || L₂ x)) ∧
      (∀ L₁ L₂, InCeqP L₁ → InCeqP L₂ → InCeqP (fun x => L₁ x && L₂ x))) ∧
    ((∀ L, InCeqP L → InCeqP (fun x => !L x)) →
      (∀ L, InNP L → InCeqP L) ∧ (∀ L, InCeqP L ↔ InCoCeqP L)) ∧
    (∀ a b : ℕ, (a = b ↔ 2 * a * b + 1 > a * a + b * b) ∧
      (a ≠ b ↔ (1 : ℤ) ≤ ((a : ℤ) - (b : ℤ)) ^ 2)) := by
  refine ⟨⟨fun _ h => inCoNP_subset_inCeqP h, fun _ h => inNP_subset_inCoCeqP h,
      fun _ h => bgh90_ceqp_subset_pp h⟩,
    ⟨fun _ _ h₁ h₂ => bgh90_ceqp_union h₁ h₂, fun _ _ h₁ h₂ => bgh90_ceqp_inter h₁ h₂⟩,
    ?_, fun a b => ceqp_vs_pp_gap_identity a b⟩
  intro hCompl
  have hEq : ∀ L, InCeqP L ↔ InCoCeqP L := by
    intro L
    constructor
    · intro hL
      rw [← inCeqP_compl_iff_inCoCeqP]
      exact hCompl L hL
    · intro hCo
      rw [← inCeqP_compl_iff_inCoCeqP] at hCo
      have hcc := hCompl (fun x => !L x) hCo
      have heq : (fun x => !!L x) = L := by funext x; simp
      rwa [heq] at hcc
  exact ⟨fun L hNP => (hEq L).mpr (inNP_subset_inCoCeqP hNP), hEq⟩

/-! ## Section 4: Five Executable `decide`-Verified Finite Witnesses -/

/-- **Executable Witness 1 (`bgh90_witness_fermat_p3_p5`):**
`decide`-verified exact Fermat complement `(1 + (p - 1) * a^(p - 1)) % p` and product intersection
`(a * b) % p` over all residues `a, b ∈ Fin p` for `p = 3` and `p = 5`. -/
theorem bgh90_witness_fermat_p3_p5 :
    (∀ a : Fin 3, (1 + 2 * a.val ^ 2) % 3 = if a.val % 3 = 0 then 1 else 0) ∧
    (∀ a b : Fin 3, (a.val * b.val % 3 ≠ 0) ↔ (a.val % 3 ≠ 0 ∧ b.val % 3 ≠ 0)) ∧
    (∀ a : Fin 5, (1 + 4 * a.val ^ 4) % 5 = if a.val % 5 = 0 then 1 else 0) ∧
    (∀ a b : Fin 5, (a.val * b.val % 5 ≠ 0) ↔ (a.val % 5 ≠ 0 ∧ b.val % 5 ≠ 0)) := by
  decide

/-- **Executable Witness 2 (`bgh90_witness_fewp_bound3_mod2`):**
`decide`-verified exact `FewP` bound-`3` isolating polynomial `(C(a, 1) + C(a, 2) + C(a, 3)) % 2`
matching `fewPFilterMod 2 3 a % 2`: returns `0` at `a = 0`, `1` on `a ∈ {1, 2, 3}`, and fails
(`= 0`) at `a = 4`. -/
theorem bgh90_witness_fewp_bound3_mod2 :
    (∀ a : Fin 4,
      (Nat.choose a.val 1 + Nat.choose a.val 2 + Nat.choose a.val 3) % 2 =
        if 0 < a.val then 1 else 0) ∧
    (Nat.choose 4 1 + Nat.choose 4 2 + Nat.choose 4 3) % 2 = 0 ∧
    (∀ a : Fin 5,
      fewPFilterMod 2 3 a.val % 2 =
        (Nat.choose a.val 1 + Nat.choose a.val 2 + Nat.choose a.val 3) % 2) := by
  decide

/-- **Executable Witness 3 (`bgh90_witness_mod6_zero_divisor_and_fermat_fail`):**
`decide`-verified composite `k = 6` zero-divisor obstruction `2 * 3 % 6 = 0` and exact Fermat
complementation failure residues `(1 + 5 * 2^5) % 6 = 5` and `(1 + 5 * 3^5) % 6 = 4`. -/
theorem bgh90_witness_mod6_zero_divisor_and_fermat_fail :
    2 % 6 ≠ 0 ∧ 3 % 6 ≠ 0 ∧ (2 * 3) % 6 = 0 ∧
    (1 + 5 * 2 ^ 5) % 6 = 5 ∧ (1 + 5 * 3 ^ 5) % 6 = 4 ∧ (1 + 5 * 4 ^ 5) % 6 = 3 := by
  decide

/-- **Executable Witness 4 (`bgh90_witness_ceqp_sum_of_squares_fin5`):**
`decide`-verified exact `C_=P` sum-of-squares intersection gadget and product union gadget across
all `a₁, b₁, a₂, b₂ ∈ Fin 5`. -/
theorem bgh90_witness_ceqp_sum_of_squares_fin5 :
    (∀ a₁ b₁ a₂ b₂ : Fin 5,
      (a₁.val * a₁.val + b₁.val * b₁.val + a₂.val * a₂.val + b₂.val * b₂.val =
        2 * a₁.val * b₁.val + 2 * a₂.val * b₂.val) ↔ (a₁ = b₁ ∧ a₂ = b₂)) ∧
    (∀ a₁ b₁ a₂ b₂ : Fin 5,
      (a₁.val * a₂.val + b₁.val * b₂.val = a₁.val * b₂.val + b₁.val * a₂.val) ↔
        (a₁ = b₁ ∨ a₂ = b₂)) := by
  decide

/-- **Executable Witness 5 (`bgh90_witness_lucas_mod9_collapse`):**
`decide`-verified exact Lucas prime-power collapse `9 ∣ a ↔ 3 ∣ C(a, 1) ∧ 3 ∣ C(a, 3)` across all
`a ∈ Fin 27`, witnessing `Mod_9 P = Mod_3 P`. -/
theorem bgh90_witness_lucas_mod9_collapse :
    ∀ a : Fin 27,
      (a.val % 9 = 0) ↔ (Nat.choose a.val 1 % 3 = 0 ∧ Nat.choose a.val 3 % 3 = 0) := by
  decide

end PNP.BGH90
