/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Dvir09MultiplicityKakeyaCore
import PNP.NisanZuckermanExtractorCore
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kakeya Upper-Bound Sharpness, Curve-Lifting Mergers, & Min-Entropy Bounds (`Dvir09KakeyaMergerExtractorTheorem`)

This module establishes the asymptotic tightness of the Dvir–Kopparty–Saraf–Sudan `(q / 2)^n`
lower bound via an explicit quadratic-residue Kakeya construction over odd-characteristic finite
fields, proves the Dvir–Wigderson polynomial curve-merger condensing theorem bridging finite-field
Kakeya methods to `PNP.NisanZuckermanExtractorCore`, and summarizes the generalized `r`-point
Kakeya (Besicovitch) lower bounds:

1. **Quadratic-Residue Kakeya Upper Bound & Tightness (`Section 1`):**
   - Over any finite field `F` of odd characteristic (`ringChar F ≠ 2`), proves exact counting of
     squares (`card_squares_odd_char : (squaresFinset F).card = (Fintype.card F + 1) / 2`) via the
     `2`-to-`1` squaring map on `F \ {0}`.
   - Explicitly constructs `dkssOddKakeyaSet F n ⊆ F^(n + 1)` as the disjoint union of the
     quadratic-residue cylinder `{x | x 0 ≠ 0 ∧ ∀ j, IsSquare (x j.succ + (x 0)^2)}` and the
     hyperplane `{x | x 0 = 0}`.
   - Proves `dkssOddKakeyaSet_isKakeya` (`IsKakeyaSet (dkssOddKakeyaSet F n)`), exact closed-form
     cardinality `card_dkssOddKakeyaSet` (`(q - 1) * ((q + 1) / 2)^n + q^n`), the rational bound
     `kakeya_upper_bound_half_pow` (`≤ 2 * ((q + 1) / 2)^(n + 1) + q^n`), and the two-sided
     tightness sandwich `dkss_kakeya_tight_sandwich` comparing `(q / 2)^(n + 1)` with
     `2 * ((q + 1) / 2)^(n + 1) + q^n`.

2. **Dvir–Wigderson Curve Mergers, Smooth Min-Entropy, & LHL Extraction (`Section 2`):**
   - Constructs Lagrange basis polynomials `lagrangeBasisPoly α j` (`deg ≤ k - 1`) for any
     distinct evaluation nodes `α : Fin k ↪ F`, the polynomial curve `curvePoly`, and the
     **Dvir–Wigderson curve merger** `curveMerger α x t : Fin n → F` (seed length `log₂ q`,
     passing through every block `curveMerger α x (α i) = x i` and specializing to an affine line
     when `k = 2`).
   - Proves the **Dvir–Wigderson Small-Set Condensing Bound** (`dvir_wigderson_curve_merger_small_set`
     and `dvir_wigderson_curve_merger_small_set_unif`): for any `k`-block correlated source where
     some unknown coordinate `i₀` is uniform on `F^n` (or has `HasMaxProb D_in pMax`) and all other
     blocks are arbitrary functions `f j` of block `i₀`, every set `S ⊆ F^n` of size
     `< Nat.choose (n + d) n` receives probability at most `(d * k : ℚ) / q` (respectively
     `d * q^(n - 1) * pMax + d * (k - 1) / q`) under `curveMerger`.
   - Proves the general finite **Smooth-Min-Entropy Clamping Lemma**
     (`exists_close_hasMaxProb_of_small_set_prob`), yielding the **Dvir–Wigderson Curve-Merger
     Min-Entropy Condenser (`dvir_kakeya_curve_min_entropy`)** (`((d * k : ℚ) / q)`-close in
     `tvDist` to a distribution with `HasMaxProb ≤ 1 / C(n + d, n)`) and end-to-end composition
     with `PNP.NisanZuckermanExtractorCore.almostTwoUniversal_lhl`
     (`dvir_wigderson_merger_lhl_extractor`).

3. **Generalized `r`-Point Kakeya / Besicovitch Lower Bounds (`Section 3`):**
   - Unites Dvir's `Nat.choose (n + r - 1) n` bound, the DKSS `(r * q / (r + q))^n` bound, and the
     explicit `(r / 2)^n` bound (`r^n ≤ 2^n * K.card` for `1 ≤ r ≤ q`) in `dvir09_k_point_kakeya_lb`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.Dvir09KakeyaMergerExtractorTheorem

open scoped BigOperators Polynomial
open PNP.SchwartzZippelPIT
open PNP.Dvir09FiniteFieldKakeyaCore
open PNP.Dvir09MultiplicityKakeyaCore
open PNP.NisanZuckermanExtractorCore

/-! ## Section 1: Explicit Quadratic-Residue Kakeya Construction & Exact Sharpness -/

section OddCharSharpness

/-- The `Finset` of squares `{x : F | IsSquare x}` in a finite field `F`. -/
noncomputable def squaresFinset (F : Type) [Field F] [Fintype F] : Finset F := by
  classical
  exact Finset.univ.filter fun x : F => IsSquare x

/-- Membership in `squaresFinset F` is equivalent to `IsSquare x`. -/
@[simp] theorem mem_squaresFinset {F : Type} [Field F] [Fintype F] {x : F} :
    x ∈ squaresFinset F ↔ IsSquare x := by
  classical
  simp [squaresFinset]

/-- In a field of odd characteristic (`ringChar F ≠ 2`), `2 ≠ 0` in `F`. -/
theorem two_ne_zero_of_ringChar_ne_two {F : Type} [Field F] (hF : ringChar F ≠ 2) :
    (2 : F) ≠ 0 := by
  intro h2
  have hdvd : ringChar F ∣ 2 := (ringChar.spec F 2).mp (by simpa using h2)
  have hne1 : ringChar F ≠ 1 := by
    intro h1
    have h10 : (1 : F) = 0 := by
      have := (ringChar.spec F 1).mpr (by rw [h1])
      simp at this
    exact one_ne_zero h10
  have hle : ringChar F ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  have h0 : ringChar F ≠ 0 := by
    intro h0
    rw [h0] at hdvd
    exact absurd (Nat.eq_zero_of_zero_dvd hdvd) (by decide)
  omega

/-- For any finite field `F` of odd characteristic (`ringChar F ≠ 2`), the number of squares in `F`
satisfies `2 * (squaresFinset F).card = Fintype.card F + 1`. -/
theorem two_mul_card_squares_odd_char {F : Type} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) :
    2 * (squaresFinset F).card = Fintype.card F + 1 := by
  classical
  have h2ne : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two hF
  let nzSq : Finset F := (squaresFinset F).erase 0
  let nzF : Finset F := Finset.univ.erase 0
  have h0mem : (0 : F) ∈ squaresFinset F := by
    rw [mem_squaresFinset]; exact ⟨0, by ring⟩
  have hcard_sq : (squaresFinset F).card = nzSq.card + 1 :=
    (Finset.card_erase_add_one h0mem).symm
  have hcard_nzF : nzF.card + 1 = Fintype.card F := by
    simpa [nzF] using Finset.card_erase_add_one (Finset.mem_univ (0 : F))
  have hmaps : ∀ x ∈ nzF, x * x ∈ nzSq := by
    intro x hx
    have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
    rw [Finset.mem_erase, mem_squaresFinset]
    exact ⟨mul_ne_zero hx0 hx0, ⟨x, rfl⟩⟩
  have hfiber : ∀ y ∈ nzSq, (nzF.filter fun x => x * x = y).card = 2 := by
    intro y hy
    rw [Finset.mem_erase, mem_squaresFinset] at hy
    obtain ⟨hy0, ⟨r, hr⟩⟩ := hy
    have hr0 : r ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hr; exact hy0 hr
    have hr_ne_neg : r ≠ -r := by
      intro heq
      have h2r : (2 : F) * r = 0 := by
        calc (2 : F) * r = r + r := two_mul r
          _ = r + (-r) := by rw [← heq]
          _ = 0 := add_neg_cancel r
      exact (mul_ne_zero h2ne hr0) h2r
    have heq_set : (nzF.filter fun x => x * x = y) = {r, -r} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
        Finset.mem_singleton, nzF]
      constructor
      · rintro ⟨_, hxx⟩
        have hdiff : (x - r) * (x + r) = 0 := by
          calc (x - r) * (x + r) = x * x - r * r := by ring
            _ = y - y := by rw [hxx, ← hr]
            _ = 0 := sub_self y
        rcases mul_eq_zero.mp hdiff with h1 | h2
        · left; exact sub_eq_zero.mp h1
        · right; exact eq_neg_of_add_eq_zero_left h2
      · rintro (rfl | rfl)
        · exact ⟨hr0, hr.symm⟩
        · exact ⟨neg_ne_zero.mpr hr0, by rw [neg_mul_neg]; exact hr.symm⟩
    rw [heq_set, Finset.card_pair hr_ne_neg]
  have hcount : nzF.card = 2 * nzSq.card := by
    have hsum := Finset.card_eq_sum_card_fiberwise (f := fun x : F => x * x) hmaps
    rw [hsum]
    calc ∑ y ∈ nzSq, (nzF.filter fun x => x * x = y).card
        = ∑ _y ∈ nzSq, 2 := Finset.sum_congr rfl hfiber
      _ = nzSq.card * 2 := by simp [Finset.sum_const, smul_eq_mul]
      _ = 2 * nzSq.card := Nat.mul_comm _ _
  omega

/-- Exact cardinality of `squaresFinset F` in odd characteristic: `(Fintype.card F + 1) / 2`. -/
theorem card_squares_odd_char {F : Type} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) :
    (squaresFinset F).card = (Fintype.card F + 1) / 2 := by
  have h := two_mul_card_squares_odd_char hF
  omega

/-- The quadratic-residue cylinder `dkssCylinder F n ⊆ F^(n+1)` consisting of all points
`x : Fin (n + 1) → F` with `x 0 ≠ 0` and `IsSquare (x j.succ + (x 0) ^ 2)` for every `j : Fin n`. -/
noncomputable def dkssCylinder (F : Type) [Field F] [Fintype F] (n : Nat) :
    Finset (Fin (n + 1) → F) := by
  classical
  exact Finset.univ.filter fun x : Fin (n + 1) → F =>
    x 0 ≠ 0 ∧ ∀ j : Fin n, IsSquare (x j.succ + (x 0) ^ 2)

/-- Membership characterization for `dkssCylinder F n`. -/
@[simp] theorem mem_dkssCylinder {F : Type} [Field F] [Fintype F] {n : Nat}
    {x : Fin (n + 1) → F} :
    x ∈ dkssCylinder F n ↔ x 0 ≠ 0 ∧ ∀ j : Fin n, IsSquare (x j.succ + (x 0) ^ 2) := by
  classical
  simp [dkssCylinder]

/-- Exact cardinality of `dkssCylinder F n`:
`(Fintype.card F - 1) * ((squaresFinset F).card) ^ n`. -/
theorem card_dkssCylinder {F : Type} [Field F] [Fintype F] (n : Nat) :
    (dkssCylinder F n).card = (Fintype.card F - 1) * (squaresFinset F).card ^ n := by
  classical
  let nzF : Finset F := Finset.univ.erase 0
  let sqGrid : Finset (Fin n → F) := Fintype.piFinset fun _ : Fin n => squaresFinset F
  let φ : (F × (Fin n → F)) → (Fin (n + 1) → F) :=
    fun p => Fin.cons p.1 (fun j => p.2 j - p.1 ^ 2)
  have hbij : (dkssCylinder F n) = (nzF ×ˢ sqGrid).image φ := by
    ext x
    simp only [mem_dkssCylinder, Finset.mem_image, Finset.mem_product, Finset.mem_erase,
      Finset.mem_univ, and_true, Fintype.mem_piFinset, mem_squaresFinset, nzF, sqGrid, φ]
    constructor
    · rintro ⟨hx0, hsq⟩
      refine ⟨(x 0, fun j => x j.succ + (x 0) ^ 2), ⟨hx0, hsq⟩, ?_⟩
      funext i
      refine Fin.cases ?_ ?_ i
      · simp
      · intro j; simp
    · rintro ⟨⟨x0, y⟩, ⟨hx0, hy⟩, rfl⟩
      refine ⟨by simpa using hx0, fun j => ?_⟩
      simpa using hy j
  have hinj : Function.Injective φ := by
    intro p₁ p₂ h
    have h0 : p₁.1 = p₂.1 := by
      have := congrFun h 0
      simpa [φ] using this
    have ht : p₁.2 = p₂.2 := by
      funext j
      have := congrFun h j.succ
      simp only [φ, Fin.cons_succ, h0] at this
      exact sub_left_inj.mp this
    exact Prod.ext h0 ht
  rw [hbij, Finset.card_image_of_injective _ hinj, Finset.card_product]
  have hnz : nzF.card = Fintype.card F - 1 := by
    have h := Finset.card_erase_add_one (Finset.mem_univ (0 : F))
    rw [Finset.card_univ] at h
    dsimp only [nzF]; omega
  have hgrid : sqGrid.card = (squaresFinset F).card ^ n := by
    simp only [sqGrid, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hnz, hgrid]

/-- The coordinate hyperplane `{x : Fin (n + 1) → F | x 0 = 0}` in `F^(n + 1)`. -/
noncomputable def zeroHyperplane (F : Type) [Field F] [Fintype F] (n : Nat) :
    Finset (Fin (n + 1) → F) := by
  classical
  exact Finset.univ.filter fun x : Fin (n + 1) → F => x 0 = 0

/-- Membership characterization for `zeroHyperplane F n`. -/
@[simp] theorem mem_zeroHyperplane {F : Type} [Field F] [Fintype F] {n : Nat}
    {x : Fin (n + 1) → F} :
    x ∈ zeroHyperplane F n ↔ x 0 = 0 := by
  classical
  simp [zeroHyperplane]

/-- Exact cardinality of `zeroHyperplane F n`: `(Fintype.card F) ^ n`. -/
theorem card_zeroHyperplane {F : Type} [Field F] [Fintype F] (n : Nat) :
    (zeroHyperplane F n).card = (Fintype.card F) ^ n := by
  classical
  have hbij : zeroHyperplane F n = (Finset.univ : Finset (Fin n → F)).image (Fin.cons 0) := by
    ext x
    simp only [mem_zeroHyperplane, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hx0
      refine ⟨Fin.tail x, ?_⟩
      funext i
      refine Fin.cases ?_ ?_ i
      · simp [hx0]
      · intro j; simp [Fin.tail]
    · rintro ⟨y, rfl⟩; simp
  have hinj : Function.Injective (fun y : Fin n → F => @Fin.cons n (fun _ => F) (0 : F) y) := by
    intro y₁ y₂ h
    funext j
    have := congrFun h j.succ
    simpa using this
  rw [hbij, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin]

/-- Explicit **DKSS Odd-Characteristic Kakeya Set** `dkssOddKakeyaSet F n ⊆ F^(n + 1)`:
the disjoint union of `dkssCylinder F n` and `zeroHyperplane F n`. -/
noncomputable def dkssOddKakeyaSet (F : Type) [Field F] [Fintype F] (n : Nat) :
    Finset (Fin (n + 1) → F) := by
  classical
  exact dkssCylinder F n ∪ zeroHyperplane F n

/-- `dkssCylinder F n` and `zeroHyperplane F n` are disjoint. -/
theorem disjoint_dkssCylinder_zeroHyperplane (F : Type) [Field F] [Fintype F] (n : Nat) :
    Disjoint (dkssCylinder F n) (zeroHyperplane F n) := by
  rw [Finset.disjoint_left]
  intro x h1 h2
  exact (mem_dkssCylinder.mp h1).1 (mem_zeroHyperplane.mp h2)

/-- **Explicit Odd-Characteristic Construction Is a Kakeya Set (`dkssOddKakeyaSet_isKakeya`):**
For every finite field `F` of odd characteristic (`ringChar F ≠ 2`) and every `n : Nat`,
`dkssOddKakeyaSet F n` is a Kakeya set in `F^(n + 1)`. -/
theorem dkssOddKakeyaSet_isKakeya {F : Type} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) (n : Nat) :
    IsKakeyaSet (dkssOddKakeyaSet F n) := by
  classical
  have h2ne : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two hF
  intro v _hv
  by_cases hv0 : v 0 = 0
  · refine ⟨0, fun t => ?_⟩
    simp only [dkssOddKakeyaSet, Finset.mem_union, mem_zeroHyperplane]
    right
    simp [hv0]
  · let a : Fin (n + 1) → F :=
      Fin.cons 0 (fun j : Fin n => (v j.succ / (2 * v 0)) ^ 2)
    refine ⟨a, fun t => ?_⟩
    simp only [dkssOddKakeyaSet, Finset.mem_union, mem_dkssCylinder, mem_zeroHyperplane]
    by_cases ht : t = 0
    · right
      simp [a, ht]
    · left
      have h0_ne : (a + t • v) 0 ≠ 0 := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, a, Fin.cons_zero, zero_add]
        exact mul_ne_zero ht hv0
      refine ⟨h0_ne, fun j => ?_⟩
      refine ⟨t * v 0 + v j.succ / (2 * v 0), ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, a, Fin.cons_zero, Fin.cons_succ,
        zero_add]
      have h2v0 : (2 : F) * v 0 ≠ 0 := mul_ne_zero h2ne hv0
      field_simp [h2v0]
      ring

/-- **Exact Closed-Form Cardinality of `dkssOddKakeyaSet F n` (`card_dkssOddKakeyaSet`):**
`(dkssOddKakeyaSet F n).card = (q - 1) * ((q + 1) / 2) ^ n + q ^ n` for every odd-characteristic
finite field `F` of size `q := Fintype.card F`. -/
theorem card_dkssOddKakeyaSet {F : Type} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) (n : Nat) :
    (dkssOddKakeyaSet F n).card =
      (Fintype.card F - 1) * ((Fintype.card F + 1) / 2) ^ n + (Fintype.card F) ^ n := by
  classical
  unfold dkssOddKakeyaSet
  rw [Finset.card_union_of_disjoint (disjoint_dkssCylinder_zeroHyperplane F n),
    card_dkssCylinder, card_zeroHyperplane, card_squares_odd_char hF]

/-- **Sharpness Upper Bound (`kakeya_upper_bound_half_pow`):**
Over every odd-characteristic finite field `F` of size `q := Fintype.card F` and every dimension
`n + 1 ≥ 1`, there exists an explicit Kakeya set `K ⊆ F^(n + 1)` (`dkssOddKakeyaSet F n`) of size
at most `2 * ((q + 1) / 2)^(n + 1) + q^n = 2^{-n} * q^(n + 1) + O_n(q^n)`. -/
theorem kakeya_upper_bound_half_pow {F : Type} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) (n : Nat) :
    IsKakeyaSet (dkssOddKakeyaSet F n) ∧
      ((dkssOddKakeyaSet F n).card : ℚ) ≤
        2 * (((Fintype.card F : ℚ) + 1) / 2) ^ (n + 1) + (Fintype.card F : ℚ) ^ n := by
  refine ⟨dkssOddKakeyaSet_isKakeya hF n, ?_⟩
  rw [card_dkssOddKakeyaSet hF n]
  have h2sq := two_mul_card_squares_odd_char hF
  have hdiv_cast : (((Fintype.card F + 1) / 2 : Nat) : ℚ) = ((Fintype.card F : ℚ) + 1) / 2 := by
    have h2eq : 2 * ((Fintype.card F + 1) / 2) = Fintype.card F + 1 := by
      have hcard := card_squares_odd_char hF
      omega
    have hq : (2 : ℚ) * (((Fintype.card F + 1) / 2 : Nat) : ℚ) = (Fintype.card F : ℚ) + 1 := by
      exact_mod_cast h2eq
    linarith
  have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
  have hsub_cast : ((Fintype.card F - 1 : Nat) : ℚ) = (Fintype.card F : ℚ) - 1 :=
    Nat.cast_sub hq1
  push_cast
  rw [hsub_cast, hdiv_cast, pow_succ]
  have hnonneg : (0 : ℚ) ≤ (((Fintype.card F : ℚ) + 1) / 2) ^ n := by positivity
  nlinarith

/-- **Two-Sided DKSS Tightness Sandwich (`dkss_kakeya_tight_sandwich`):**
For every odd-characteristic finite field `F` (`q := Fintype.card F`) and every `n : Nat`:
1. Every Kakeya set `K ⊆ F^(n + 1)` satisfies `((q : ℚ) / 2) ^ (n + 1) ≤ (K.card : ℚ)`.
2. The explicit Kakeya set `K₀ := dkssOddKakeyaSet F n` satisfies
   `(K₀.card : ℚ) ≤ 2 * (((q : ℚ) + 1) / 2) ^ (n + 1) + (q : ℚ) ^ n`.
Thus the exponential base `q / 2` in the DKSS multiplicity lower bound is asymptotically exact up
to the leading factor of `2` (matching the DKSS upper bound `2^{-n} q^{n+1} + O(q^n)`). -/
theorem dkss_kakeya_tight_sandwich {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (n : Nat) :
    (∀ K : Finset (Fin (n + 1) → F), IsKakeyaSet K →
      ((Fintype.card F : ℚ) / 2) ^ (n + 1) ≤ (K.card : ℚ)) ∧
    (∃ K₀ : Finset (Fin (n + 1) → F), IsKakeyaSet K₀ ∧
      ((Fintype.card F : ℚ) / 2) ^ (n + 1) ≤ (K₀.card : ℚ) ∧
      (K₀.card : ℚ) ≤
        2 * (((Fintype.card F : ℚ) + 1) / 2) ^ (n + 1) + (Fintype.card F : ℚ) ^ n) := by
  refine ⟨fun K hK => dkss_kakeya_half_pow_rat (Nat.succ_pos n) hK, ?_⟩
  obtain ⟨hK0, hUB⟩ := kakeya_upper_bound_half_pow hF n
  exact ⟨dkssOddKakeyaSet F n, hK0, dkss_kakeya_half_pow_rat (Nat.succ_pos n) hK0, hUB⟩

end OddCharSharpness

/-! ## Section 2: Dvir–Wigderson Curve Mergers & Smooth Min-Entropy Condenser -/

section CurveMergerCondenser

/-- The `j`-th Lagrange interpolation basis polynomial `L_j(t)` associated with distinct
evaluation points `α : Fin k ↪ F`. -/
noncomputable def lagrangeBasisPoly {F : Type} [Field F] {k : Nat}
    (α : Fin k ↪ F) (j : Fin k) : Polynomial F :=
  ∏ i ∈ Finset.univ.erase j,
    Polynomial.C ((α j - α i)⁻¹) * (Polynomial.X - Polynomial.C (α i))

/-- Evaluating `lagrangeBasisPoly α j` at its own node `α j` yields `1`. -/
theorem lagrangeBasisPoly_eval_self {F : Type} [Field F] {k : Nat}
    (α : Fin k ↪ F) (j : Fin k) :
    (lagrangeBasisPoly α j).eval (α j) = 1 := by
  unfold lagrangeBasisPoly
  rw [Polynomial.eval_prod]
  refine Finset.prod_eq_one fun i hi => ?_
  have hne : i ≠ j := (Finset.mem_erase.mp hi).1
  have hsub_ne : α j - α i ≠ 0 := sub_ne_zero.mpr (fun h => hne (α.injective h).symm)
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
  exact inv_mul_cancel₀ hsub_ne

/-- Evaluating `lagrangeBasisPoly α j` at any other node `α i` (`i ≠ j`) yields `0`. -/
theorem lagrangeBasisPoly_eval_ne {F : Type} [Field F] {k : Nat}
    (α : Fin k ↪ F) {i j : Fin k} (hij : i ≠ j) :
    (lagrangeBasisPoly α j).eval (α i) = 0 := by
  unfold lagrangeBasisPoly
  rw [Polynomial.eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩) ?_
  simp

/-- Degree bound for `lagrangeBasisPoly α j`: `(lagrangeBasisPoly α j).natDegree ≤ k - 1`. -/
theorem lagrangeBasisPoly_natDegree_le {F : Type} [Field F] {k : Nat}
    (α : Fin k ↪ F) (j : Fin k) :
    (lagrangeBasisPoly α j).natDegree ≤ k - 1 := by
  unfold lagrangeBasisPoly
  have hprod :
      (∏ i ∈ Finset.univ.erase j,
          Polynomial.C ((α j - α i)⁻¹) * (Polynomial.X - Polynomial.C (α i))).natDegree ≤
        ∑ _i ∈ Finset.univ.erase j, 1 := by
    have hgen : ∀ (s : Finset (Fin k)) (f : Fin k → Polynomial F),
        (∀ i ∈ s, (f i).natDegree ≤ 1) → (∏ i ∈ s, f i).natDegree ≤ ∑ _i ∈ s, 1 := by
      intro s f hf
      classical
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha]
          have h1 := hf a (Finset.mem_insert_self a s)
          have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          exact le_trans Polynomial.natDegree_mul_le (Nat.add_le_add h1 h2)
    refine hgen _ _ fun i _ => ?_
    exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp [Polynomial.natDegree_X_sub_C])
  have hsum : ∑ _i ∈ Finset.univ.erase j, 1 = k - 1 := by
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ j),
      Finset.card_univ, Fintype.card_fin]
  rwa [hsum] at hprod

/-- The `r`-th coordinate polynomial of the degree-`(k - 1)` interpolation curve through
`x : Fin k → Fin n → F` at distinct nodes `α : Fin k ↪ F`. -/
noncomputable def curvePoly {F : Type} [Field F] {k n : Nat}
    (α : Fin k ↪ F) (x : Fin k → Fin n → F) (r : Fin n) : Polynomial F :=
  ∑ j : Fin k, Polynomial.C (x j r) * lagrangeBasisPoly α j

/-- Degree bound for every coordinate polynomial `curvePoly α x r`. -/
theorem curvePoly_natDegree_le {F : Type} [Field F] {k n : Nat}
    (α : Fin k ↪ F) (x : Fin k → Fin n → F) (r : Fin n) :
    (curvePoly α x r).natDegree ≤ k - 1 := by
  unfold curvePoly
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  exact le_trans (Polynomial.natDegree_C_mul_le _ _) (lagrangeBasisPoly_natDegree_le α j)

/-- **Dvir–Wigderson Curve Merger (`curveMerger`):**
Given `k` input vectors `x : Fin k → Fin n → F` and a single field-element seed `t : F`,
outputs the point `C_x(t) ∈ F^n` on the degree-`(k - 1)` curve passing through `x 0, ..., x (k-1)`
at `α 0, ..., α (k - 1)`. -/
noncomputable def curveMerger {F : Type} [Field F] {k n : Nat}
    (α : Fin k ↪ F) (x : Fin k → Fin n → F) (t : F) : Fin n → F :=
  fun r => (curvePoly α x r).eval t

/-- At each evaluation node `α i`, `curveMerger α x (α i)` recovers the `i`-th input block `x i`. -/
theorem curveMerger_eval_node {F : Type} [Field F] {k n : Nat}
    (α : Fin k ↪ F) (x : Fin k → Fin n → F) (i : Fin k) :
    curveMerger α x (α i) = x i := by
  funext r
  simp only [curveMerger, curvePoly, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C]
  rw [Finset.sum_eq_single i]
  · rw [lagrangeBasisPoly_eval_self, mul_one]
  · intro j _ hji
    rw [lagrangeBasisPoly_eval_ne α (Ne.symm hji), mul_zero]
  · intro hnot; exact absurd (Finset.mem_univ i) hnot

/-- For `k = 2` with nodes `α 0 = 0`, `α 1 = 1`, `curveMerger` reduces verbatim to the affine line
`x 0 + t • (x 1 - x 0)`. -/
theorem curveMerger_two_eq_affine_line {F : Type} [Field F] {n : Nat}
    (α : Fin 2 ↪ F) (h0 : α 0 = 0) (h1 : α 1 = 1) (x : Fin 2 → Fin n → F) (t : F) :
    curveMerger α x t = x 0 + t • (x 1 - x 0) := by
  funext r
  simp only [curveMerger, curvePoly, Fin.sum_univ_two, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, lagrangeBasisPoly, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  have he0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have he1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  rw [he0, he1]
  simp only [Finset.prod_singleton, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_X, h0, h1, zero_sub, sub_zero, inv_neg, inv_one, one_mul, neg_mul]
  ring

/-- Composition `P(C(t)) : Polynomial R` of a multivariate polynomial `P` with a polynomial curve
`C : Fin n → Polynomial R`. -/
noncomputable def curveRestrict {R : Type} [CommRing R] {n : Nat}
    (P : MvPolynomial (Fin n) R) (C : Fin n → Polynomial R) : Polynomial R :=
  MvPolynomial.eval₂ Polynomial.C C P

/-- `curveRestrict · C` as a ring homomorphism `MvPolynomial (Fin n) R →+* Polynomial R`. -/
noncomputable def curveRestrictHom {R : Type} [CommRing R] {n : Nat}
    (C : Fin n → Polynomial R) : MvPolynomial (Fin n) R →+* Polynomial R :=
  MvPolynomial.eval₂Hom Polynomial.C C

/-- Evaluating `curveRestrict P C` at `t` equals evaluating `P` at `(C ·).eval t`. -/
theorem curveRestrict_eval {R : Type} [CommRing R] {n : Nat}
    (P : MvPolynomial (Fin n) R) (C : Fin n → Polynomial R) (t : R) :
    (curveRestrict P C).eval t = MvPolynomial.eval (fun r => (C r).eval t) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [curveRestrict]
  | add p q ihp ihq =>
      change (curveRestrictHom C (p + q)).eval t = MvPolynomial.eval _ (p + q)
      rw [map_add, Polynomial.eval_add, map_add]
      exact congrArg₂ (· + ·) ihp ihq
  | mul_X p i ihp =>
      change (curveRestrictHom C (p * MvPolynomial.X i)).eval t = MvPolynomial.eval _ (p * MvPolynomial.X i)
      rw [map_mul, Polynomial.eval_mul, map_mul]
      have hX : (curveRestrictHom C (MvPolynomial.X i)).eval t = (C i).eval t := by
        simp [curveRestrictHom]
      rw [hX, MvPolynomial.eval_X]
      exact congrArg (· * (C i).eval t) ihp

/-- Degree bound for `curveRestrict P C`: if every coordinate polynomial `C r` has degree `≤ degC`,
then `(curveRestrict P C).natDegree ≤ P.totalDegree * degC`. -/
theorem curveRestrict_natDegree_le {R : Type} [CommRing R] {n degC : Nat}
    (P : MvPolynomial (Fin n) R) (C : Fin n → Polynomial R)
    (hC : ∀ r : Fin n, (C r).natDegree ≤ degC) :
    (curveRestrict P C).natDegree ≤ P.totalDegree * degC := by
  have hprod_deg : ∀ (s : Finset (Fin n)) (f : Fin n → Polynomial R) (deg : Fin n → Nat),
      (∀ r ∈ s, (f r).natDegree ≤ deg r) →
        (∏ r ∈ s, f r).natDegree ≤ ∑ r ∈ s, deg r := by
    intro s f deg hf
    classical
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        exact le_trans Polynomial.natDegree_mul_le
          (Nat.add_le_add (hf a (Finset.mem_insert_self a s))
            (ih (fun r hr => hf r (Finset.mem_insert_of_mem hr))))
  conv_lhs => rw [P.as_sum]
  change (curveRestrictHom C (∑ m ∈ P.support, MvPolynomial.monomial m (P.coeff m))).natDegree ≤
    P.totalDegree * degC
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  have hmon : curveRestrictHom C (MvPolynomial.monomial m (P.coeff m)) =
      Polynomial.C (P.coeff m) * ∏ r : Fin n, (C r) ^ (m r) := by
    simp only [curveRestrictHom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial]
    congr 1
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rw [hmon]
  have hm_le : m.degree ≤ P.totalDegree := by
    rw [MvPolynomial.totalDegree]
    exact Finset.le_sup (f := fun s : Fin n →₀ Nat => s.sum fun _ e => e) hm
  have h1 : (∏ r : Fin n, (C r) ^ (m r)).natDegree ≤ ∑ r : Fin n, m r * degC := by
    refine hprod_deg Finset.univ (fun r => (C r) ^ (m r)) (fun r => m r * degC) fun r _ => ?_
    exact le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left (m r) (hC r))
  have h2 : ∑ r : Fin n, m r * degC = m.degree * degC := by
    rw [← Finset.sum_mul, finsupp_degree_eq_sum]
  exact le_trans (Polynomial.natDegree_C_mul_le _ _)
    (le_trans h1 (by rw [h2]; exact Nat.mul_le_mul_right degC hm_le))

/-- Pushforward distribution of the Dvir–Wigderson curve merger on a `k`-block correlated source
`v ↦ (f 0 v, ..., f (k - 1) v)` driven by `D_in : Dist (Fin n → F)` and independent uniform field
seed `t ~ unifDist F`. -/
noncomputable def curveMergerDist {F : Type} [Field F] [Fintype F] [DecidableEq F] {k n : Nat}
    (α : Fin k ↪ F) (f : Fin k → (Fin n → F) → (Fin n → F))
    (D_in : Dist (Fin n → F)) : Dist (Fin n → F) :=
  mapDist (fun vt : (Fin n → F) × F => curveMerger α (fun j => f j vt.1) vt.2)
    (prodDist D_in (unifDist F))

/-- **Dvir–Wigderson Curve-Merger Small-Set Probability Bound (`dvir_wigderson_curve_merger_small_set`):**
Suppose `f : Fin k → (Fin n → F) → (Fin n → F)` satisfies `f i₀ = id` for some unknown index
`i₀ : Fin k`, and `D_in` satisfies `HasMaxProb D_in pMax` (`0 ≤ pMax`). Then for every target set
`S ⊆ F^n` of cardinality `S.card < Nat.choose (n + d) n`, the merged distribution lands in `S`
with probability at most `d * q^(n - 1) * pMax + (d * (k - 1)) / q` (`q := Fintype.card F`). -/
theorem dvir_wigderson_curve_merger_small_set {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {k n d : Nat} (α : Fin k ↪ F) (i₀ : Fin k)
    (f : Fin k → (Fin n → F) → (Fin n → F)) (hf : ∀ v : Fin n → F, f i₀ v = v)
    (D_in : Dist (Fin n → F)) {pMax : ℚ} (hp0 : 0 ≤ pMax) (hmax : HasMaxProb D_in pMax)
    (S : Finset (Fin n → F)) (hS : S.card < Nat.choose (n + d) n) :
    ∑ y ∈ S, (curveMergerDist α f D_in).p y ≤
      (d : ℚ) * (Fintype.card F : ℚ) ^ (n - 1) * pMax +
        ((d * (k - 1) : Nat) : ℚ) / (Fintype.card F : ℚ) := by
  classical
  let q := Fintype.card F
  have hq_pos : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  -- Step 1: Interpolate a nonzero polynomial `P` of total degree `≤ d` vanishing on `S`.
  obtain ⟨P, hPne, hPdeg, hPvan⟩ := exists_nonzero_poly_vanishing_on S hS
  -- Step 2: Rewrite `∑ y ∈ S, (curveMergerDist α f D_in).p y` as an expectation over `(v, t)`.
  have hsum_eq :
      ∑ y ∈ S, (curveMergerDist α f D_in).p y =
        ∑ v : Fin n → F, D_in.p v *
          (((Finset.univ.filter fun t : F => curveMerger α (fun j => f j v) t ∈ S).card : ℚ) /
            (q : ℚ)) := by
    unfold curveMergerDist mapDist
    rw [Finset.sum_comm]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hswap :
        ∑ y ∈ S, ∑ t : F,
            (if curveMerger α (fun j => f j (v, t).1) (v, t).2 = y then
              (prodDist D_in (unifDist F)).p (v, t) else 0) =
          ∑ t : F, ∑ y ∈ S,
            (if curveMerger α (fun j => f j v) t = y then D_in.p v * (q : ℚ)⁻¹ else 0) := by
      rw [Finset.sum_comm]
      rfl
    have hinner :
        ∑ t : F, ∑ y ∈ S, (if curveMerger α (fun j => f j v) t = y then D_in.p v * (q : ℚ)⁻¹ else 0) =
          ∑ t : F, (if curveMerger α (fun j => f j v) t ∈ S then D_in.p v * (q : ℚ)⁻¹ else 0) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases hmem : curveMerger α (fun j => f j v) t ∈ S
      · simp only [hmem, ↓reduceIte]
        rw [Finset.sum_eq_single (curveMerger α (fun j => f j v) t)]
        · simp
        · intro y _ hy; simp [Ne.symm hy]
        · intro hnot; exact absurd hmem hnot
      · simp only [hmem, ↓reduceIte]
        refine Finset.sum_eq_zero fun y hy => ?_
        have hne : curveMerger α (fun j => f j v) t ≠ y := fun h => hmem (h ▸ hy)
        simp [hne]
    rw [Finset.sum_comm]
    rw [hswap, hinner]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hsum_eq]
  -- Step 3: Split `v : Fin n → F` into `bad := {v | eval v P = 0}` and `good := {v | eval v P ≠ 0}`.
  let bad : Finset (Fin n → F) := Finset.univ.filter fun v => MvPolynomial.eval v P = 0
  let good : Finset (Fin n → F) := Finset.univ.filter fun v => MvPolynomial.eval v P ≠ 0
  have hsplit :
      (∑ v : Fin n → F, D_in.p v *
        (((Finset.univ.filter fun t : F => curveMerger α (fun j => f j v) t ∈ S).card : ℚ) / (q : ℚ))) =
      (∑ v ∈ bad, D_in.p v *
        (((Finset.univ.filter fun t : F => curveMerger α (fun j => f j v) t ∈ S).card : ℚ) / (q : ℚ))) +
      (∑ v ∈ good, D_in.p v *
        (((Finset.univ.filter fun t : F => curveMerger α (fun j => f j v) t ∈ S).card : ℚ) / (q : ℚ))) := by
    have := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin n → F)))
      (p := fun v => MvPolynomial.eval v P = 0)
      (f := fun v => D_in.p v *
        (((Finset.univ.filter fun t : F => curveMerger α (fun j => f j v) t ∈ S).card : ℚ) / (q : ℚ)))
    exact this.symm
  rw [hsplit]
  -- Step 4: Bound `bad` via Schwartz–Zippel (`bad.card ≤ d * q^(n - 1)`).
  have hbad_card : bad.card ≤ d * q ^ (n - 1) := by
    have hbad_eq : bad = gridZeros P (Finset.univ : Finset F) := by
      ext v; simp [bad, mem_gridZeros]
    rw [hbad_eq]
    simpa [q] using schwartz_zippel_deg_bound hPne hPdeg (Finset.univ : Finset F)
  have hbad_bound :
      ∑ v ∈ bad, D_in.p v *
        (((Finset.univ.filter fun t : F => curveMerger α (fun j => f j v) t ∈ S).card : ℚ) / (q : ℚ)) ≤
        (d : ℚ) * (q : ℚ) ^ (n - 1) * pMax := by
    calc ∑ v ∈ bad, D_in.p v *
            (((Finset.univ.filter fun t : F => curveMerger α (fun j => f j v) t ∈ S).card : ℚ) / (q : ℚ))
        ≤ ∑ _v ∈ bad, pMax := by
            refine Finset.sum_le_sum fun v _ => ?_
            have hfrac_le :
                ((Finset.univ.filter fun t : F => curveMerger α (fun j => f j v) t ∈ S).card : ℚ) / (q : ℚ) ≤ 1 := by
              rw [div_le_one hq_pos]
              have hc : (Finset.univ.filter fun t : F => curveMerger α (fun j => f j v) t ∈ S).card ≤ q := by
                simpa [q] using Finset.card_filter_le (Finset.univ : Finset F) _
              exact_mod_cast hc
            calc D_in.p v *
                  (((Finset.univ.filter fun t : F => curveMerger α (fun j => f j v) t ∈ S).card : ℚ) / (q : ℚ))
                ≤ D_in.p v * 1 := mul_le_mul_of_nonneg_left hfrac_le (D_in.nonneg v)
              _ = D_in.p v := mul_one _
              _ ≤ pMax := hmax v
      _ = (bad.card : ℚ) * pMax := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((d * q ^ (n - 1) : Nat) : ℚ) * pMax :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hbad_card) hp0
      _ = (d : ℚ) * (q : ℚ) ^ (n - 1) * pMax := by push_cast; rfl
  -- Step 5: Bound `good`: for each `v ∈ good`, `g_v := curveRestrict P (curvePoly α (f · v))` is nonzero
  -- (evaluating to `P(v) ≠ 0` at `α i₀`) of degree `≤ d * (k - 1)`, so at most `d * (k - 1)` seeds hit `S`.
  have hgood_bound :
      ∑ v ∈ good, D_in.p v *
        (((Finset.univ.filter fun t : F => curveMerger α (fun j => f j v) t ∈ S).card : ℚ) / (q : ℚ)) ≤
        ((d * (k - 1) : Nat) : ℚ) / (q : ℚ) := by
    have hpt : ∀ v ∈ good,
        (Finset.univ.filter fun t : F => curveMerger α (fun j => f j v) t ∈ S).card ≤ d * (k - 1) := by
      intro v hv
      have hv_nz : MvPolynomial.eval v P ≠ 0 := (Finset.mem_filter.mp hv).2
      let C : Fin n → Polynomial F := curvePoly α (fun j => f j v)
      let g : Polynomial F := curveRestrict P C
      have hg_ne : g ≠ 0 := by
        intro h0
        have hev : g.eval (α i₀) = 0 := by rw [h0, Polynomial.eval_zero]
        rw [curveRestrict_eval] at hev
        have hnode : (fun r => (C r).eval (α i₀)) = v := by
          have := curveMerger_eval_node α (fun j => f j v) i₀
          rw [hf v] at this
          exact this
        rw [hnode] at hev
        exact hv_nz hev
      have hg_deg : g.natDegree ≤ d * (k - 1) :=
        le_trans (curveRestrict_natDegree_le P C (curvePoly_natDegree_le α _))
          (Nat.mul_le_mul_right (k - 1) hPdeg)
      have hsub : (Finset.univ.filter fun t : F => curveMerger α (fun j => f j v) t ∈ S) ⊆
          Finset.univ.filter fun t : F => g.eval t = 0 := by
        intro t ht
        rw [Finset.mem_filter] at ht ⊢
        refine ⟨Finset.mem_univ t, ?_⟩
        dsimp only [g]
        rw [curveRestrict_eval]
        exact hPvan (curveMerger α (fun j => f j v) t) ht.2
      exact le_trans (Finset.card_le_card hsub)
        (le_trans (card_filter_poly_eval_zero_le g hg_ne Finset.univ) hg_deg)
    calc ∑ v ∈ good, D_in.p v *
            (((Finset.univ.filter fun t : F => curveMerger α (fun j => f j v) t ∈ S).card : ℚ) / (q : ℚ))
        ≤ ∑ v ∈ good, D_in.p v * (((d * (k - 1) : Nat) : ℚ) / (q : ℚ)) := by
            refine Finset.sum_le_sum fun v hv => ?_
            refine mul_le_mul_of_nonneg_left ?_ (D_in.nonneg v)
            exact div_le_div_of_nonneg_right (by exact_mod_cast hpt v hv) (le_of_lt hq_pos)
      _ = (∑ v ∈ good, D_in.p v) * (((d * (k - 1) : Nat) : ℚ) / (q : ℚ)) :=
            (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * (((d * (k - 1) : Nat) : ℚ) / (q : ℚ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            calc ∑ v ∈ good, D_in.p v
                ≤ ∑ v : Fin n → F, D_in.p v :=
                    Finset.sum_le_univ_sum_of_nonneg D_in.nonneg
              _ = 1 := D_in.sum_one
      _ = ((d * (k - 1) : Nat) : ℚ) / (q : ℚ) := one_mul _
  exact add_le_add hbad_bound hgood_bound

/-- **Uniform-Source Specialization (`dvir_wigderson_curve_merger_small_set_unif`):**
When the unknown good block `i₀` is uniform on `F^n` (`n ≥ 1`, `k ≥ 1`), any target set `S ⊆ F^n`
of cardinality `< Nat.choose (n + d) n` receives probability at most `(d * k : ℚ) / Fintype.card F`
under `curveMergerDist α f (unifDist (Fin n → F))`. -/
theorem dvir_wigderson_curve_merger_small_set_unif {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {k n d : Nat} (hn : 0 < n) (hk : 1 ≤ k) (α : Fin k ↪ F) (i₀ : Fin k)
    (f : Fin k → (Fin n → F) → (Fin n → F)) (hf : ∀ v : Fin n → F, f i₀ v = v)
    (S : Finset (Fin n → F)) (hS : S.card < Nat.choose (n + d) n) :
    ∑ y ∈ S, (curveMergerDist α f (unifDist (Fin n → F))).p y ≤
      ((d * k : Nat) : ℚ) / (Fintype.card F : ℚ) := by
  let q := Fintype.card F
  have hq_pos : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  have hq_ne : (q : ℚ) ≠ 0 := ne_of_gt hq_pos
  have hcard_fn : (Fintype.card (Fin n → F) : ℚ) = (q : ℚ) ^ n := by
    rw [Fintype.card_fun, Fintype.card_fin]; push_cast; rfl
  have hmax : HasMaxProb (unifDist (Fin n → F)) ((q : ℚ) ^ n)⁻¹ := by
    intro v; rw [unifDist_apply, hcard_fn]
  have hb := dvir_wigderson_curve_merger_small_set α i₀ f hf (unifDist (Fin n → F))
    (by positivity) hmax S hS
  have hpow : (q : ℚ) ^ n = (q : ℚ) * (q : ℚ) ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ n' => simp [pow_succ, mul_comm]
  have hqn1_ne : (q : ℚ) ^ (n - 1) ≠ 0 := pow_ne_zero _ hq_ne
  have hsimp :
      (d : ℚ) * (q : ℚ) ^ (n - 1) * ((q : ℚ) ^ n)⁻¹ +
        ((d * (k - 1) : Nat) : ℚ) / (q : ℚ) =
      ((d * k : Nat) : ℚ) / (q : ℚ) := by
    have hk_eq : d + d * (k - 1) = d * k := by
      calc d + d * (k - 1) = d * (1 + (k - 1)) := by ring
        _ = d * k := by congr 1; omega
    have hk_cast : (d : ℚ) + ((d * (k - 1) : Nat) : ℚ) = ((d * k : Nat) : ℚ) := by
      exact_mod_cast hk_eq
    rw [hpow, mul_inv]
    field_simp [hq_ne, hqn1_ne]
    linarith
  exact le_trans hb (le_of_eq hsimp)

/-- **Finite Smooth-Min-Entropy Clamping Lemma (`exists_close_hasMaxProb_of_small_set_prob`):**
Let `D : Dist α` be a finite `ℚ`-distribution on `[Fintype α]` and `1 ≤ M ≤ Fintype.card α`.
If every subset `S : Finset α` with `S.card < M` has probability `∑ x ∈ S, D.p x ≤ ε` (`0 ≤ ε`),
then there exists a distribution `D' : Dist α` satisfying both `HasMaxProb D' (1 / M)` and
`tvDist D D' ≤ ε`. -/
theorem exists_close_hasMaxProb_of_small_set_prob {α : Type} [Fintype α] [DecidableEq α]
    (D : Dist α) {M : Nat} (hM1 : 1 ≤ M) (hMcard : M ≤ Fintype.card α)
    {ε : ℚ} (hε : 0 ≤ ε)
    (hsmall : ∀ S : Finset α, S.card < M → ∑ x ∈ S, D.p x ≤ ε) :
    ∃ D' : Dist α, HasMaxProb D' ((1 : ℚ) / (M : ℚ)) ∧ tvDist D D' ≤ ε := by
  have hMpos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM1
  have hMne : (M : ℚ) ≠ 0 := ne_of_gt hMpos
  let p0 : ℚ := (1 : ℚ) / (M : ℚ)
  let H : Finset α := Finset.univ.filter fun x : α => p0 < D.p x
  -- Show `H.card < M`, because otherwise `∑ x ∈ H, D.p x > H.card * (1 / M) ≥ 1`.
  have hH_lt : H.card < M := by
    by_contra hge
    have hMle : M ≤ H.card := Nat.le_of_not_lt hge
    have hHne : H.Nonempty := Finset.card_pos.mp (Nat.lt_of_lt_of_le hM1 hMle)
    have hgt : ∑ _x ∈ H, p0 < ∑ x ∈ H, D.p x :=
      Finset.sum_lt_sum_of_nonempty hHne fun x hx => (Finset.mem_filter.mp hx).2
    have hsum_p0 : (1 : ℚ) ≤ ∑ _x ∈ H, p0 := by
      simp only [Finset.sum_const, nsmul_eq_mul, p0]
      have hMleQ : (M : ℚ) ≤ (H.card : ℚ) := by exact_mod_cast hMle
      calc (1 : ℚ) = (M : ℚ) * ((1 : ℚ) / (M : ℚ)) := by field_simp [hMne]
        _ ≤ (H.card : ℚ) * ((1 : ℚ) / (M : ℚ)) :=
              mul_le_mul_of_nonneg_right hMleQ (by positivity)
    have hsum_le : ∑ x ∈ H, D.p x ≤ 1 := by
      calc ∑ x ∈ H, D.p x ≤ ∑ x : α, D.p x := Finset.sum_le_univ_sum_of_nonneg D.nonneg
        _ = 1 := D.sum_one
    linarith
  have hH_mass : ∑ x ∈ H, D.p x ≤ ε := hsmall H hH_lt
  let δ : ℚ := ∑ x ∈ H, (D.p x - p0)
  let R : ℚ := ∑ x ∈ Hᶜ, (p0 - D.p x)
  have hδ_nn : 0 ≤ δ :=
    Finset.sum_nonneg fun x hx => le_of_lt (sub_pos.mpr (Finset.mem_filter.mp hx).2)
  have hδ_le_H : δ ≤ ∑ x ∈ H, D.p x := by
    refine Finset.sum_le_sum fun x _ => ?_
    have hp0_nn : 0 ≤ p0 := by positivity
    linarith
  have hR_nn : 0 ≤ R := by
    refine Finset.sum_nonneg fun x hx => ?_
    have hnot : ¬ p0 < D.p x := by
      intro hlt
      exact (Finset.mem_compl.mp hx) (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hlt⟩)
    linarith
  have hδ_le_R : δ ≤ R := by
    have htot : R - δ = (Fintype.card α : ℚ) * p0 - 1 := by
      have hsplit := Finset.sum_add_sum_compl H (fun x : α => p0 - D.p x)
      have hH_neg : ∑ x ∈ H, (p0 - D.p x) = -δ := by
        dsimp only [δ]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ => by ring
      have hall : ∑ x : α, (p0 - D.p x) = (Fintype.card α : ℚ) * p0 - 1 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, D.sum_one]
      dsimp only [R]
      linarith
    have hcard_ge : (1 : ℚ) ≤ (Fintype.card α : ℚ) * p0 := by
      have hMQ : (M : ℚ) ≤ (Fintype.card α : ℚ) := by exact_mod_cast hMcard
      dsimp only [p0]
      calc (1 : ℚ) = (M : ℚ) * ((1 : ℚ) / (M : ℚ)) := by field_simp [hMne]
        _ ≤ (Fintype.card α : ℚ) * ((1 : ℚ) / (M : ℚ)) :=
              mul_le_mul_of_nonneg_right hMQ (by positivity)
    linarith
  by_cases hR0 : R = 0
  · -- Then `δ = 0`, so `H = ∅` and `D` itself already satisfies `HasMaxProb D p0`!
    have hδ0 : δ = 0 := le_antisymm (hR0 ▸ hδ_le_R) hδ_nn
    refine ⟨D, ?_, by rw [tvDist_self]; exact hε⟩
    intro x
    by_contra hgt
    have hxH : x ∈ H := Finset.mem_filter.mpr ⟨Finset.mem_univ x, lt_of_not_ge hgt⟩
    have hpos : 0 < D.p x - p0 := sub_pos.mpr (lt_of_not_ge hgt)
    have hle : D.p x - p0 ≤ δ :=
      Finset.single_le_sum (fun y hy => le_of_lt (sub_pos.mpr (Finset.mem_filter.mp hy).2)) hxH
    linarith
  · have hRpos : 0 < R := lt_of_le_of_ne hR_nn (Ne.symm hR0)
    let ρ : ℚ := δ / R
    have hρ_nn : 0 ≤ ρ := div_nonneg hδ_nn (le_of_lt hRpos)
    have hρ_le1 : ρ ≤ 1 := (div_le_one hRpos).mpr hδ_le_R
    let D' : Dist α := {
      p := fun x => if x ∈ H then p0 else D.p x + ρ * (p0 - D.p x)
      nonneg := fun x => by
        by_cases hx : x ∈ H
        · simp only [hx, ↓reduceIte]; positivity
        · simp only [hx, ↓reduceIte]
          have hnot : ¬ p0 < D.p x := fun hlt => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hlt⟩)
          have hsub_nn : 0 ≤ p0 - D.p x := by linarith
          exact add_nonneg (D.nonneg x) (mul_nonneg hρ_nn hsub_nn)
      sum_one := by
        rw [← Finset.sum_add_sum_compl H]
        have h1 : ∑ x ∈ H, (if x ∈ H then p0 else D.p x + ρ * (p0 - D.p x)) =
            (∑ x ∈ H, D.p x) - δ := by
          have hEq : ∑ x ∈ H, (if x ∈ H then p0 else D.p x + ρ * (p0 - D.p x)) = ∑ _x ∈ H, p0 :=
            Finset.sum_congr rfl fun x hx => by simp [hx]
          rw [hEq]
          dsimp only [δ]
          rw [Finset.sum_sub_distrib]
          ring
        have h2 : ∑ x ∈ Hᶜ, (if x ∈ H then p0 else D.p x + ρ * (p0 - D.p x)) =
            (∑ x ∈ Hᶜ, D.p x) + δ := by
          have hEq : ∑ x ∈ Hᶜ, (if x ∈ H then p0 else D.p x + ρ * (p0 - D.p x)) =
              ∑ x ∈ Hᶜ, (D.p x + ρ * (p0 - D.p x)) :=
            Finset.sum_congr rfl fun x hx => by
              have hnot : x ∉ H := Finset.mem_compl.mp hx
              simp [hnot]
          rw [hEq, Finset.sum_add_distrib, ← Finset.mul_sum]
          have hρR : ρ * R = δ := div_mul_cancel₀ δ hR0
          change (∑ x ∈ Hᶜ, D.p x) + ρ * R = (∑ x ∈ Hᶜ, D.p x) + δ
          rw [hρR]
        rw [h1, h2]
        have htot := Finset.sum_add_sum_compl H D.p
        linarith [D.sum_one]
    }
    refine ⟨D', ?_, ?_⟩
    · intro x
      dsimp only [D']
      by_cases hx : x ∈ H
      · simp only [hx, ↓reduceIte]; exact le_rfl
      · simp only [hx, ↓reduceIte]
        have hnot : ¬ p0 < D.p x := fun hlt => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hlt⟩)
        have hsub_nn : 0 ≤ p0 - D.p x := by linarith
        have hmul : ρ * (p0 - D.p x) ≤ 1 * (p0 - D.p x) :=
          mul_le_mul_of_nonneg_right hρ_le1 hsub_nn
        linarith
    · -- Compute `l1Dist D D' = 2 * δ`, hence `tvDist D D' = δ ≤ ε`.
      unfold tvDist l1Dist
      rw [← Finset.sum_add_sum_compl H]
      have hl1_H : ∑ x ∈ H, |D.p x - D'.p x| = δ := by
        dsimp only [δ, D']
        refine Finset.sum_congr rfl fun x hx => ?_
        simp only [hx, ↓reduceIte]
        have hpos : 0 ≤ D.p x - p0 := le_of_lt (sub_pos.mpr (Finset.mem_filter.mp hx).2)
        exact abs_of_nonneg hpos
      have hl1_Hc : ∑ x ∈ Hᶜ, |D.p x - D'.p x| = δ := by
        have hEq : ∑ x ∈ Hᶜ, |D.p x - D'.p x| = ∑ x ∈ Hᶜ, ρ * (p0 - D.p x) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hnot : x ∉ H := Finset.mem_compl.mp hx
          have hle : D.p x ≤ p0 := not_lt.mp fun hlt => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hlt⟩)
          have hnn : 0 ≤ ρ * (p0 - D.p x) := mul_nonneg hρ_nn (by linarith)
          dsimp only [D']
          simp only [hnot, ↓reduceIte]
          rw [show D.p x - (D.p x + ρ * (p0 - D.p x)) = -(ρ * (p0 - D.p x)) by ring,
            abs_neg, abs_of_nonneg hnn]
        rw [hEq, ← Finset.mul_sum]
        exact div_mul_cancel₀ δ hR0
      rw [hl1_H, hl1_Hc]
      linarith

/-- **Dvir–Wigderson Curve-Merger Min-Entropy Condenser (`dvir_kakeya_curve_min_entropy`):**
For any finite field `F` of size `q := Fintype.card F`, dimensions `n ≥ 1`, `k ≥ 1`, degree
parameter `d < q`, distinct nodes `α : Fin k ↪ F`, unknown uniform block `i₀ : Fin k`, and
arbitrary block-correlation functions `f : Fin k → (Fin n → F) → (Fin n → F)` with `f i₀ = id`,
the curve-merger output distribution `curveMergerDist α f (unifDist (Fin n → F))` is
`((d * k : ℚ) / q)`-close in total-variation distance to a distribution `D'` with
`HasMaxProb D' (1 / Nat.choose (n + d) n)` (seed length a single field element `t ∈ F`). -/
theorem dvir_kakeya_curve_min_entropy {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {k n d : Nat} (hn : 0 < n) (hk : 1 ≤ k) (hdq : d < Fintype.card F)
    (α : Fin k ↪ F) (i₀ : Fin k)
    (f : Fin k → (Fin n → F) → (Fin n → F)) (hf : ∀ v : Fin n → F, f i₀ v = v) :
    ∃ D' : Dist (Fin n → F),
      HasMaxProb D' ((1 : ℚ) / (Nat.choose (n + d) n : ℚ)) ∧
      tvDist (curveMergerDist α f (unifDist (Fin n → F))) D' ≤
        ((d * k : Nat) : ℚ) / (Fintype.card F : ℚ) := by
  have hM1 : 1 ≤ Nat.choose (n + d) n := Nat.choose_pos (Nat.le_add_right n d)
  have hMcard : Nat.choose (n + d) n ≤ Fintype.card (Fin n → F) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact le_trans (choose_add_le_pow n d) (Nat.pow_le_pow_left hdq n)
  exact exists_close_hasMaxProb_of_small_set_prob
    (curveMergerDist α f (unifDist (Fin n → F))) hM1 hMcard (by positivity)
    (fun S hS => dvir_wigderson_curve_merger_small_set_unif hn hk α i₀ f hf S hS)

/-- **End-to-End Curve Merger + Leftover Hash Lemma Extractor (`dvir_wigderson_merger_lhl_extractor`):**
Composing the Dvir–Wigderson curve merger (`curveMergerDist`) with any `δ`-almost `2`-universal
hash family `H : σ → (Fin n → F) → γ` from `PNP.NisanZuckermanExtractorCore` yields an explicit
seeded extractor whose output `(S, H S (M(X; T)))` is `((d * k : ℚ) / q + ε)`-close to uniform
whenever `|γ| / C(n + d, n) + δ ≤ 4 * ε ^ 2`. -/
theorem dvir_wigderson_merger_lhl_extractor {F σ γ : Type} [Field F] [Fintype F] [DecidableEq F]
    [Fintype σ] [Nonempty σ] [DecidableEq σ] [Fintype γ] [Nonempty γ] [DecidableEq γ]
    {k n d : Nat} (hn : 0 < n) (hk : 1 ≤ k) (hdq : d < Fintype.card F)
    (α : Fin k ↪ F) (i₀ : Fin k)
    (f : Fin k → (Fin n → F) → (Fin n → F)) (hf : ∀ v : Fin n → F, f i₀ v = v)
    (H : σ → (Fin n → F) → γ) {δ ε : ℚ} (hU : IsAlmostTwoUniversal H δ) (hε : 0 ≤ ε)
    (hparam : (Fintype.card γ : ℚ) * ((1 : ℚ) / (Nat.choose (n + d) n : ℚ)) + δ ≤ 4 * ε ^ 2) :
    tvDist (lhlJointDist H (curveMergerDist α f (unifDist (Fin n → F)))) (unifDist (σ × γ)) ≤
      ((d * k : Nat) : ℚ) / (Fintype.card F : ℚ) + ε := by
  obtain ⟨D', hmax', htv'⟩ := dvir_kakeya_curve_min_entropy hn hk hdq α i₀ f hf
  have hcol' : colProb D' ≤ (1 : ℚ) / (Nat.choose (n + d) n : ℚ) := colProb_le_maxProb D' hmax'
  have hlhl' : tvDist (lhlJointDist H D') (unifDist (σ × γ)) ≤ ε := by
    refine almostTwoUniversal_lhl H hU D' hε ?_
    have hmul := mul_le_mul_of_nonneg_left hcol' (Nat.cast_nonneg (Fintype.card γ))
    linarith
  have hdp :
      tvDist (lhlJointDist H (curveMergerDist α f (unifDist (Fin n → F)))) (lhlJointDist H D') ≤
        tvDist (curveMergerDist α f (unifDist (Fin n → F))) D' := by
    unfold lhlJointDist
    calc tvDist (mapDist (fun sx : σ × (Fin n → F) => (sx.1, H sx.1 sx.2))
            (prodDist (unifDist σ) (curveMergerDist α f (unifDist (Fin n → F)))))
          (mapDist (fun sx : σ × (Fin n → F) => (sx.1, H sx.1 sx.2))
            (prodDist (unifDist σ) D'))
        ≤ tvDist (prodDist (unifDist σ) (curveMergerDist α f (unifDist (Fin n → F))))
            (prodDist (unifDist σ) D') := tvDist_mapDist_le _ _ _
      _ ≤ tvDist (unifDist σ) (unifDist σ) +
            tvDist (curveMergerDist α f (unifDist (Fin n → F))) D' := tvDist_prodDist_le _ _ _ _
      _ = tvDist (curveMergerDist α f (unifDist (Fin n → F))) D' := by rw [tvDist_self, zero_add]
  exact le_trans (tvDist_triangle _ (lhlJointDist H D') _) (add_le_add (le_trans hdp htv') hlhl')

end CurveMergerCondenser

/-! ## Section 3: Generalized `r`-Point Kakeya / Besicovitch Lower Bounds -/

section RPointKakeyaSynthesis

/-- For any `r`-point Kakeya set `K ⊆ F^n` with `0 < n` and `1 ≤ r ≤ Fintype.card F`, the DKSS
multiplicity bound yields `r ^ n ≤ 2 ^ n * K.card` (i.e., `|K| ≥ (r / 2)^n`), removing the `n!`
denominator from Dvir's `r^n / n!` bound for every `r ≤ q`. -/
theorem dkss_r_point_kakeya_half_r_pow {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n r : Nat} (hn : 0 < n) (hr1 : 1 ≤ r) (hrq : r ≤ Fintype.card F)
    {K : Finset (Fin n → F)} (hK : IsRPointKakeyaSet r K) :
    r ^ n ≤ 2 ^ n * K.card := by
  let q := Fintype.card F
  have h := dkss_r_point_kakeya_pow_nat hn hr1 hK
  have hrq_sum : r + q ≤ 2 * q := by omega
  have h1 : (r + q) ^ n ≤ 2 ^ n * q ^ n := by
    calc (r + q) ^ n ≤ (2 * q) ^ n := Nat.pow_le_pow_left hrq_sum n
      _ = 2 ^ n * q ^ n := Nat.mul_pow 2 q n
  have h2 : r ^ n * q ^ n ≤ (2 ^ n * K.card) * q ^ n := by
    calc r ^ n * q ^ n = (r * q) ^ n := (Nat.mul_pow r q n).symm
      _ ≤ K.card * (r + q) ^ n := h
      _ ≤ K.card * (2 ^ n * q ^ n) := Nat.mul_le_mul_left K.card h1
      _ = (2 ^ n * K.card) * q ^ n := by ring
  exact Nat.le_of_mul_le_mul_right h2 (Nat.pow_pos Fintype.card_pos)

/-- **Unified `r`-Point Kakeya / Besicovitch Lower Bound (`dvir09_k_point_kakeya_lb`):**
For every finite field `F` of size `q := Fintype.card F`, dimension `n ≥ 1`, point count
`1 ≤ r ≤ q`, and `r`-point Kakeya set `K ⊆ F^n`, all three unconditional lower bounds hold
simultaneously:
1. Dvir's binomial interpolation bound: `Nat.choose (n + r - 1) n ≤ K.card`,
2. DKSS's sharp multiplicity bound: `(r * q) ^ n ≤ K.card * (r + q) ^ n`, and
3. DKSS's `(r / 2)^n` bound: `r ^ n ≤ 2 ^ n * K.card`. -/
theorem dvir09_k_point_kakeya_lb {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n r : Nat} (hn : 0 < n) (hr1 : 1 ≤ r) (hrq : r ≤ Fintype.card F)
    {K : Finset (Fin n → F)} (hK : IsRPointKakeyaSet r K) :
    Nat.choose (n + r - 1) n ≤ K.card ∧
    (r * Fintype.card F) ^ n ≤ K.card * (r + Fintype.card F) ^ n ∧
    r ^ n ≤ 2 ^ n * K.card :=
  ⟨dvir09_r_point_kakeya_lower_bound hn hr1 hrq hK,
   dkss_r_point_kakeya_pow_nat hn hr1 hK,
   dkss_r_point_kakeya_half_r_pow hn hr1 hrq hK⟩

end RPointKakeyaSynthesis

end PNP.Dvir09KakeyaMergerExtractorTheorem
