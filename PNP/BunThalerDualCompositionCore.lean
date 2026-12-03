/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ConicalJuntaAndNonnegRankCore
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Boolean Fourier Approximate Degree, Exact LP Duality, and Dual Block Composition

This module develops the foundational Boolean Fourier duality and dual block-composition
framework of Špalek (2008), Lee (2009), Sherstov (2013), and Bun–Thaler (*ICALP 2013* /
*Information and Computation* 2015) over any linearly ordered field `F` (in particular
both `ℚ` and `ℝ`):

1. **Boolean `±1` Fourier Basis & Multilinear Degree (`boolPM`, `fourierChar`, `HasDegreeLe`):**
   - Defines `boolPM F : Bool → F` (`false ↦ -1`, `true ↦ +1`) and the Walsh–Fourier
     characters `fourierChar F S x = ∏ i ∈ S, boolPM F (x i)` over `Assignment n := Fin n → Bool`.
   - Proves the exact Fourier inversion formula (`fourier_expansion`), bridges list sums
     over `allAssignments n` with `Finset.univ` sums (`listSum_allAssignments_eq_sum`), and
     defines `ApproxDegLe`, `ApproxDegGt`, `approxDeg`, and `PureHighDeg`.
2. **Exact Weak & Strong LP Duality (`approxDegGt_iff_exists_dual`) and `ℚ ↔ ℝ` Transfer:**
   - Proves weak duality (`exists_dual_implies_approxDegGt`) via a direct triangle
     inequality bound.
   - Reduces `ApproxDegLe F f ε d` to cone membership `InCone F W b` and applies
     `ConicalJuntaAndNonnegRankCore.farkas_cone_dichotomy` to establish exact LP strong
     duality (`approxDegGt_iff_exists_dual`) for every `ε ≥ 0`, along with rational-to-real
     equivalence (`approxDegLe_rat_iff_real`, `approxDeg_rat_eq_real`).
3. **Dual Block Composition (`dualBlockCompose`) & One-Sided `AND` Error Control:**
   - Defines `(ψ_f ★ ψ_g)(X) = 2^m · ψ_f(sgn ∘ ψ_g ∘ X) · ∏_i |ψ_g(X_i)|` via
     `blockEquiv m n : (Fin m → Assignment n) ≃ Assignment (m * n)`.
   - Proves exact `L₁`-norm preservation (`dualBlockCompose_l1Norm_eq`), multiplicative pure
     high degree (`dualBlockCompose_pureHighDeg`), the general `m`-block correlation bound
     (`dualBlockCompose_corr_general`), and the `m`-independent one-sided `AND` correlation
     bound (`dualBlockCompose_one_sided_and_corr`) when `ψ_g` has zero false positives.

## References

- Mark Bun and Justin Thaler (2015), *Dual lower bounds for approximate degree and
  Markov–Bernstein inequalities*, *Information and Computation* 243:2–25,
  `doi:10.1016/j.ic.2014.12.003` (*ICALP 2013*, LNCS 7965, pp. 303–314,
  `doi:10.1007/978-3-642-39206-1_26`).
- Alexander A. Sherstov (2013), *Approximating the AND-OR tree*, *Theory of Computing*
  9(20):653–663.
- Robert Špalek (2008), *A note on polynomials representing Boolean functions*, *ICALP 2008*.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BunThalerDualCompositionCore

open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.MonotoneKWAndRazborovBarrier (allAssignments)
open PNP.ConicalJuntaAndNonnegRankCore (listSum listSum_nil listSum_cons listSum_append
  listSum_congr listSum_add listSum_mul_left listSum_mul_right listSum_smul listSum_le_listSum
  listSum_nonneg listSum_eq_zero listSum_ringHom_map mem_allAssignments_cube
  allAssignments_nodup_cube allAssignments_length_cube assignmentFinEquiv vecDot vecDot_add_left
  vecDot_smul_left InCone listSum_inCone farkas_cone_dichotomy dotAssign l1NormAssign
  dotAssign_eq_vecDot)

/-! ## Section 1: Boolean `±1` Characters, Inner Products, & Fourier Expansion -/

/-- Converts a Boolean bit to its `±1` value in `F`: `false ↦ -1`, `true ↦ 1`. -/
def boolPM (F : Type) [One F] [Neg F] (b : Bool) : F :=
  if b then 1 else -1

/-- `boolPM F true = 1`. -/
@[simp] theorem boolPM_true (F : Type) [One F] [Neg F] : boolPM F true = 1 := rfl

/-- `boolPM F false = -1`. -/
@[simp] theorem boolPM_false (F : Type) [One F] [Neg F] : boolPM F false = -1 := rfl

/-- Squaring `boolPM F b` always gives `1` in any ring. -/
@[simp] theorem boolPM_sq {F : Type} [Ring F] (b : Bool) : boolPM F b * boolPM F b = 1 := by
  cases b <;> simp

/-- Negating a Boolean bit negates `boolPM`. -/
@[simp] theorem boolPM_not {F : Type} [Ring F] (b : Bool) :
    boolPM F (!b) = -boolPM F b := by
  cases b <;> simp

/-- Absolute value of `boolPM F b` is `1` in any strict ordered ring. -/
@[simp] theorem abs_boolPM {F : Type} [Ring F] [LinearOrder F] [IsStrictOrderedRing F]
    (b : Bool) : |boolPM F b| = 1 := by
  cases b <;> simp

/-- `boolPM` is preserved by any ring homomorphism `φ : R →+* S`. -/
@[simp] theorem map_boolPM {R S : Type} [Ring R] [Ring S] (φ : R →+* S) (b : Bool) :
    φ (boolPM R b) = boolPM S b := by
  cases b <;> simp

/-- Multilinear Walsh–Fourier character `χ_S(x) = ∏_{i ∈ S} boolPM F (x i)` over `Assignment n`. -/
def fourierChar (F : Type) [CommRing F] {n : Nat} (S : Finset (Fin n)) (x : Assignment n) : F :=
  ∏ i ∈ S, boolPM F (x i)

/-- The empty subset defines the constant-`1` character. -/
@[simp] theorem fourierChar_empty (F : Type) [CommRing F] {n : Nat} (x : Assignment n) :
    fourierChar F (∅ : Finset (Fin n)) x = 1 := by
  simp [fourierChar]

/-- Every Walsh–Fourier character squares to `1`. -/
@[simp] theorem fourierChar_sq (F : Type) [CommRing F] {n : Nat}
    (S : Finset (Fin n)) (x : Assignment n) :
    fourierChar F S x * fourierChar F S x = 1 := by
  simp [fourierChar, ← Finset.prod_mul_distrib]

/-- Ring homomorphisms commute with `fourierChar`. -/
@[simp] theorem map_fourierChar {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    {n : Nat} (T : Finset (Fin n)) (x : Assignment n) :
    φ (fourierChar R T x) = fourierChar S T x := by
  simp [fourierChar, map_prod]

/-- Signed inner product `⟨ψ, h⟩ = ∑ x : Assignment n, ψ x * h x`. -/
def dotFun {n : Nat} {F : Type} [CommSemiring F] (ψ h : Assignment n → F) : F :=
  ∑ x : Assignment n, ψ x * h x

/-- Boolean correlation `⟨ψ, boolPM ∘ f⟩ = ∑ x : Assignment n, ψ x * boolPM F (f x)`. -/
def dotPM {n : Nat} {F : Type} [CommRing F] (ψ : Assignment n → F) (f : Assignment n → Bool) : F :=
  dotFun ψ (fun x => boolPM F (f x))

/-- `L₁` norm `‖ψ‖₁ = ∑ x : Assignment n, |ψ x|`. -/
def l1Norm {n : Nat} {F : Type} [Ring F] [LinearOrder F] (ψ : Assignment n → F) : F :=
  ∑ x : Assignment n, |ψ x|

/-- Bridges `ConicalJuntaAndNonnegRankCore.listSum (allAssignments n)` to `∑ x : Assignment n`. -/
theorem listSum_allAssignments_eq_sum {n : Nat} {F : Type} [AddCommMonoid F]
    (g : Assignment n → F) :
    listSum (allAssignments n) g = ∑ x : Assignment n, g x := by
  have hnd : (allAssignments n).Nodup := allAssignments_nodup_cube n
  have hmem : ∀ x : Assignment n, x ∈ allAssignments n := mem_allAssignments_cube
  have hto : (allAssignments n).toFinset = (Finset.univ : Finset (Assignment n)) := by
    ext x
    simp [hmem x]
  have hfold : ∀ (l : List (Assignment n)), l.Nodup → listSum l g = ∑ x ∈ l.toFinset, g x := by
    intro l hl
    induction l with
    | nil => simp [listSum_nil]
    | cons a as ih =>
        obtain ⟨ha, has⟩ := List.nodup_cons.mp hl
        have ha' : a ∉ as.toFinset := by simpa using ha
        simp only [listSum_cons, List.toFinset_cons]
        rw [Finset.sum_insert ha', ih has]
  rw [hfold _ hnd, hto]

/-- `dotFun` agrees identically with `ConicalJuntaAndNonnegRankCore.dotAssign`. -/
theorem dotFun_eq_dotAssign {n : Nat} {F : Type} [CommSemiring F]
    (ψ h : Assignment n → F) :
    dotFun ψ h = dotAssign ψ h := by
  dsimp only [dotFun, dotAssign]
  rw [listSum_allAssignments_eq_sum]

/-- `l1Norm` agrees identically with `ConicalJuntaAndNonnegRankCore.l1NormAssign`. -/
theorem l1Norm_eq_l1NormAssign {n : Nat} {F : Type} [Ring F] [LinearOrder F]
    (ψ : Assignment n → F) :
    l1Norm ψ = l1NormAssign ψ := by
  dsimp only [l1Norm, l1NormAssign]
  rw [listSum_allAssignments_eq_sum]

/-- Symmetry of `dotFun`. -/
theorem dotFun_comm {n : Nat} {F : Type} [CommSemiring F] (u v : Assignment n → F) :
    dotFun u v = dotFun v u := by
  dsimp only [dotFun]
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

/-- Left linearity of `dotFun` under scalar multiplication. -/
theorem dotFun_smul_left {n : Nat} {F : Type} [CommSemiring F] (c : F)
    (u v : Assignment n → F) :
    dotFun (c • u) v = c * dotFun u v := by
  dsimp only [dotFun]
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

/-- Right linearity of `dotFun` under addition. -/
theorem dotFun_add_right {n : Nat} {F : Type} [CommSemiring F] (ψ u v : Assignment n → F) :
    dotFun ψ (u + v) = dotFun ψ u + dotFun ψ v := by
  dsimp only [dotFun]
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Right linearity of `dotFun` under scalar multiplication. -/
theorem dotFun_smul_right {n : Nat} {F : Type} [CommSemiring F] (c : F)
    (ψ u : Assignment n → F) :
    dotFun ψ (c • u) = c * dotFun ψ u := by
  dsimp only [dotFun]
  simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum]

/-- Left additivity of `dotFun`. -/
theorem dotFun_add_left {n : Nat} {F : Type} [CommSemiring F] (u v w : Assignment n → F) :
    dotFun (u + v) w = dotFun u w + dotFun v w := by
  rw [dotFun_comm, dotFun_add_right, dotFun_comm w u, dotFun_comm w v]

/-- Left subtraction of `dotFun`. -/
theorem dotFun_sub_left {n : Nat} {F : Type} [CommRing F] (u v w : Assignment n → F) :
    dotFun (u - v) w = dotFun u w - dotFun v w := by
  dsimp only [dotFun]
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- Right subtraction of `dotFun`. -/
theorem dotFun_sub_right {n : Nat} {F : Type} [CommRing F] (ψ u v : Assignment n → F) :
    dotFun ψ (u - v) = dotFun ψ u - dotFun ψ v := by
  dsimp only [dotFun]
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- `l1Norm` is always nonnegative. -/
theorem l1Norm_nonneg {n : Nat} {F : Type} [Ring F] [LinearOrder F] [IsStrictOrderedRing F]
    (ψ : Assignment n → F) : 0 ≤ l1Norm ψ :=
  Finset.sum_nonneg fun x _ => abs_nonneg (ψ x)

/-- Scaling `ψ` by `c ≥ 0` scales `l1Norm ψ` by `c`. -/
theorem l1Norm_smul_of_nonneg {n : Nat} {F : Type} [CommRing F] [LinearOrder F]
    [IsStrictOrderedRing F] {c : F} (hc : 0 ≤ c) (ψ : Assignment n → F) :
    l1Norm (c • ψ) = c * l1Norm ψ := by
  dsimp only [l1Norm]
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc, ← Finset.mul_sum]

/-- Negating `ψ` preserves `l1Norm ψ`. -/
@[simp] theorem l1Norm_neg {n : Nat} {F : Type} [Ring F] [LinearOrder F]
    (ψ : Assignment n → F) : l1Norm (-ψ) = l1Norm ψ := by
  dsimp only [l1Norm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [abs_neg]

/-- If `l1Norm ψ = 0`, then `ψ` is identically zero. -/
theorem eq_zero_of_l1Norm_eq_zero {n : Nat} {F : Type} [Ring F] [LinearOrder F]
    [IsStrictOrderedRing F] {ψ : Assignment n → F} (h : l1Norm ψ = 0) : ψ = 0 := by
  ext x
  have hmem : |ψ x| ≤ ∑ y : Assignment n, |ψ y| :=
    Finset.single_le_sum (fun y _ => abs_nonneg (ψ y)) (Finset.mem_univ x)
  dsimp only [l1Norm] at h
  rw [h] at hmem
  exact abs_nonpos_iff.mp hmem

/-- Fourier character orthogonality over `S : Finset (Fin n)`:
`∑_{S} χ_S(y) χ_S(x) = 2^n` if `y = x` and `0` otherwise. -/
theorem sum_fourierChar_mul_eq_ite {n : Nat} {F : Type} [CommRing F]
    (y x : Assignment n) :
    (∑ S : Finset (Fin n), fourierChar F S y * fourierChar F S x) =
      if y = x then (2 : F) ^ n else 0 := by
  have hprod : (∑ S : Finset (Fin n), fourierChar F S y * fourierChar F S x) =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
        ∏ i ∈ S, (boolPM F (y i) * boolPM F (x i)) := by
    have hpow : (Finset.univ : Finset (Fin n)).powerset =
        (Finset.univ : Finset (Finset (Fin n))) := by
      ext S; simp
    rw [hpow]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp [fourierChar, ← Finset.prod_mul_distrib]
  rw [hprod, ← Finset.prod_one_add]
  by_cases hyx : y = x
  · subst hyx
    simp only [↓reduceIte]
    have hterm : ∀ i : Fin n, 1 + boolPM F (y i) * boolPM F (y i) = (2 : F) := fun i => by
      rw [boolPM_sq]
      ring
    simp [hterm, one_add_one_eq_two]
  · simp only [hyx, ↓reduceIte]
    have hex : ∃ i : Fin n, y i ≠ x i := by
      by_contra hne
      push Not at hne
      exact hyx (funext hne)
    obtain ⟨i₀, hi₀⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    cases hyi : y i₀ <;> cases hxi : x i₀ <;> simp_all

/-- Fourier coefficient `f̂(S) = (2^n)⁻¹ * ∑ x, f x * χ_S(x)`. -/
def fourierCoeff (F : Type) [Field F] {n : Nat}
    (f : Assignment n → F) (S : Finset (Fin n)) : F :=
  ((2 : F) ^ n)⁻¹ * dotFun f (fourierChar F S)

/-- Exact Boolean Fourier inversion formula:
`f x = ∑ S : Finset (Fin n), fourierCoeff F f S * fourierChar F S x`. -/
theorem fourier_expansion {n : Nat} {F : Type} [Field F] [CharZero F]
    (f : Assignment n → F) (x : Assignment n) :
    f x = ∑ S : Finset (Fin n), fourierCoeff F f S * fourierChar F S x := by
  dsimp only [fourierCoeff, dotFun]
  have hswap : (∑ S : Finset (Fin n),
      (((2 : F) ^ n)⁻¹ * ∑ y : Assignment n, f y * fourierChar F S y) *
      fourierChar F S x) =
      ((2 : F) ^ n)⁻¹ * ∑ y : Assignment n,
        f y * (∑ S : Finset (Fin n), fourierChar F S y * fourierChar F S x) := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    ring
  rw [hswap]
  have hsum : (∑ y : Assignment n, f y * ∑ S : Finset (Fin n),
      fourierChar F S y * fourierChar F S x) = f x * (2 : F) ^ n := by
    have hcongr : ∀ y ∈ (Finset.univ : Finset (Assignment n)),
        f y * (∑ S : Finset (Fin n), fourierChar F S y * fourierChar F S x) =
          if y = x then f x * (2 : F) ^ n else 0 := fun y _ => by
      rw [sum_fourierChar_mul_eq_ite]
      split_ifs with h
      · subst h; ring
      · ring
    rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq']
    simp
  rw [hsum]
  have h2n : (2 : F) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  field_simp [h2n]

/-! ## Section 2: Degree-`d` Polynomials, Approximate Degree, & Pure High Degree -/

/-- A function `p : Assignment n → F` has multilinear Fourier degree at most `d` if it lies in
the linear span of characters `{ fourierChar F S | S.card ≤ d }`. -/
def HasDegreeLe (F : Type) [CommRing F] {n : Nat} (d : Nat) (p : Assignment n → F) : Prop :=
  ∃ c : Finset (Fin n) → F, ∀ x : Assignment n,
    p x = ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ d),
      c S * fourierChar F S x

/-- Every `fourierChar F S` with `S.card ≤ d` has degree at most `d`. -/
theorem hasDegreeLe_fourierChar {F : Type} [CommRing F] {n d : Nat}
    {S : Finset (Fin n)} (hS : S.card ≤ d) :
    HasDegreeLe F d (fourierChar F S) := by
  refine ⟨fun T => if T = S then 1 else 0, fun x => ?_⟩
  have hmem : S ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card ≤ d) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩
  have hcongr : ∀ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card ≤ d),
      (if T = S then (1 : F) else 0) * fourierChar F T x =
        if T = S then fourierChar F S x else 0 := fun T _ => by
    split_ifs with h
    · subst h; simp
    · simp
  rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq']
  simp [hmem]

/-- The zero function has degree at most `d` for any `d`. -/
theorem hasDegreeLe_zero (F : Type) [CommRing F] {n : Nat} (d : Nat) :
    HasDegreeLe F d (0 : Assignment n → F) := by
  refine ⟨fun _ => 0, fun x => ?_⟩
  simp

/-- `HasDegreeLe` is closed under addition. -/
theorem hasDegreeLe_add {F : Type} [CommRing F] {n d : Nat} {p q : Assignment n → F}
    (hp : HasDegreeLe F d p) (hq : HasDegreeLe F d q) :
    HasDegreeLe F d (p + q) := by
  obtain ⟨cp, hcp⟩ := hp
  obtain ⟨cq, hcq⟩ := hq
  refine ⟨fun S => cp S + cq S, fun x => ?_⟩
  simp only [Pi.add_apply, hcp x, hcq x, add_mul, Finset.sum_add_distrib]

/-- `HasDegreeLe` is closed under scalar multiplication. -/
theorem hasDegreeLe_smul {F : Type} [CommRing F] {n d : Nat} (a : F) {p : Assignment n → F}
    (hp : HasDegreeLe F d p) :
    HasDegreeLe F d (a • p) := by
  obtain ⟨cp, hcp⟩ := hp
  refine ⟨fun S => a * cp S, fun x => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, hcp x, Finset.mul_sum, mul_assoc]

/-- `HasDegreeLe` is closed under subtraction. -/
theorem hasDegreeLe_sub {F : Type} [CommRing F] {n d : Nat} {p q : Assignment n → F}
    (hp : HasDegreeLe F d p) (hq : HasDegreeLe F d q) :
    HasDegreeLe F d (p - q) := by
  obtain ⟨cp, hcp⟩ := hp
  obtain ⟨cq, hcq⟩ := hq
  refine ⟨fun S => cp S - cq S, fun x => ?_⟩
  simp only [Pi.sub_apply, hcp x, hcq x, sub_mul, Finset.sum_sub_distrib]

/-- `HasDegreeLe` is monotone in `d`. -/
theorem hasDegreeLe_mono {F : Type} [CommRing F] {n d₁ d₂ : Nat} (hle : d₁ ≤ d₂)
    {p : Assignment n → F} (hp : HasDegreeLe F d₁ p) :
    HasDegreeLe F d₂ p := by
  obtain ⟨c, hc⟩ := hp
  refine ⟨fun S => if S.card ≤ d₁ then c S else 0, fun x => ?_⟩
  rw [hc x]
  symm
  have hsub : Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ d₁) ⊆
      Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ d₂) := by
    intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    omega
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun S hS => ?_
    have hSd : S.card ≤ d₁ := (Finset.mem_filter.mp hS).2
    simp [hSd]
  · intro S _ hnot
    have hnot' : ¬ S.card ≤ d₁ := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ S, h⟩)
    simp [hnot']

/-- Every function `g : Assignment n → F` has degree at most `n` (via Fourier expansion). -/
theorem hasDegreeLe_n {F : Type} [Field F] [CharZero F] {n : Nat} (g : Assignment n → F) :
    HasDegreeLe F n g := by
  refine ⟨fourierCoeff F g, fun x => ?_⟩
  have hfilt : Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ n) = Finset.univ := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact le_trans (Finset.card_le_univ S) (by simp)
  rw [hfilt]
  exact fourier_expansion g x

/-- Predicate asserting `deg_ε(f) ≤ d`: some polynomial of degree `≤ d` approximates
`boolPM F ∘ f` pointwise within `ε`. -/
def ApproxDegLe (F : Type) [CommRing F] [LinearOrder F] {n : Nat}
    (f : Assignment n → Bool) (ε : F) (d : Nat) : Prop :=
  ∃ p : Assignment n → F, HasDegreeLe F d p ∧ ∀ x : Assignment n, |p x - boolPM F (f x)| ≤ ε

/-- Predicate asserting `deg_ε(f) > d`. -/
def ApproxDegGt (F : Type) [CommRing F] [LinearOrder F] {n : Nat}
    (f : Assignment n → Bool) (ε : F) (d : Nat) : Prop :=
  ¬ ApproxDegLe F f ε d

/-- Approximate degree `deg_ε(f)` over `F`, defined as the least `d` with `ApproxDegLe F f ε d`. -/
noncomputable def approxDeg (F : Type) [CommRing F] [LinearOrder F] {n : Nat}
    (f : Assignment n → Bool) (ε : F) : Nat :=
  sInf { d : Nat | ApproxDegLe F f ε d }

/-- Every `n`-variable Boolean function satisfies `ApproxDegLe F f ε n` for all `ε ≥ 0`. -/
theorem approxDegLe_n {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {n : Nat} (f : Assignment n → Bool) {ε : F} (hε : 0 ≤ ε) :
    ApproxDegLe F f ε n := by
  refine ⟨fun x => boolPM F (f x), hasDegreeLe_n (fun x => boolPM F (f x)), fun x => ?_⟩
  simpa using hε

/-- Monotonicity of `ApproxDegLe` in the degree `d`. -/
theorem approxDegLe_mono_deg {F : Type} [CommRing F] [LinearOrder F] {n d₁ d₂ : Nat}
    (hd : d₁ ≤ d₂) {f : Assignment n → Bool} {ε : F}
    (h : ApproxDegLe F f ε d₁) : ApproxDegLe F f ε d₂ := by
  obtain ⟨p, hp, hbound⟩ := h
  exact ⟨p, hasDegreeLe_mono hd hp, hbound⟩

/-- Monotonicity of `ApproxDegLe` in the error parameter `ε`. -/
theorem approxDegLe_mono_eps {F : Type} [CommRing F] [LinearOrder F] {n d : Nat}
    {f : Assignment n → Bool} {ε₁ ε₂ : F} (hε : ε₁ ≤ ε₂)
    (h : ApproxDegLe F f ε₁ d) : ApproxDegLe F f ε₂ d := by
  obtain ⟨p, hp, hbound⟩ := h
  exact ⟨p, hp, fun x => le_trans (hbound x) hε⟩

/-- `approxDeg F f ε ≤ d` follows from `ApproxDegLe F f ε d`. -/
theorem approxDeg_le {F : Type} [CommRing F] [LinearOrder F] {n d : Nat}
    {f : Assignment n → Bool} {ε : F} (h : ApproxDegLe F f ε d) :
    approxDeg F f ε ≤ d :=
  Nat.sInf_le h

/-- `D ≤ approxDeg F f ε` whenever `ApproxDegLe F f ε n` holds (e.g., `ε ≥ 0`) and every
`d < D` satisfies `ApproxDegGt F f ε d`. -/
theorem le_approxDeg_of_forall_gt {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {n D : Nat} {f : Assignment n → Bool} {ε : F} (hε : 0 ≤ ε)
    (hgt : ∀ d : Nat, d < D → ApproxDegGt F f ε d) :
    D ≤ approxDeg F f ε := by
  have hne : { d : Nat | ApproxDegLe F f ε d }.Nonempty := ⟨n, approxDegLe_n f hε⟩
  by_contra hlt
  have hmem : approxDeg F f ε ∈ { d : Nat | ApproxDegLe F f ε d } := Nat.sInf_mem hne
  exact hgt (approxDeg F f ε) (Nat.not_le.mp hlt) hmem

/-- **Pure High Degree (`PureHighDeg F ψ D`):** `ψ` is orthogonal to every multilinear
character `fourierChar F S` with `S.card < D`. -/
def PureHighDeg (F : Type) [CommRing F] {n : Nat} (ψ : Assignment n → F) (D : Nat) : Prop :=
  ∀ S : Finset (Fin n), S.card < D → dotFun ψ (fourierChar F S) = 0

/-- Pure high degree `≥ D` implies orthogonality to every polynomial of degree `< D`. -/
theorem pureHighDeg_dot_poly_eq_zero {F : Type} [CommRing F] {n D d : Nat}
    {ψ p : Assignment n → F} (hψ : PureHighDeg F ψ D) (hd : d < D) (hp : HasDegreeLe F d p) :
    dotFun ψ p = 0 := by
  obtain ⟨c, hc⟩ := hp
  have hp_eq : p = fun x => ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ d),
      c S * fourierChar F S x := funext hc
  rw [hp_eq]
  dsimp only [dotFun]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun S hS => ?_
  have hScard : S.card < D := lt_of_le_of_lt (Finset.mem_filter.mp hS).2 hd
  have hortho := hψ S hScard
  have hrew : (∑ x : Assignment n, ψ x * (c S * fourierChar F S x)) =
      c S * dotFun ψ (fourierChar F S) := by
    dsimp only [dotFun]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [hrew, hortho, mul_zero]

/-- Any `ψ` with `PureHighDeg F ψ D` for `1 ≤ D` is balanced (`∑ x, ψ x = 0`). -/
theorem pureHighDeg_sum_eq_zero {F : Type} [CommRing F] {n D : Nat}
    {ψ : Assignment n → F} (hD : 1 ≤ D) (hψ : PureHighDeg F ψ D) :
    (∑ x : Assignment n, ψ x) = 0 := by
  have h0 := hψ ∅ (by simp only [Finset.card_empty]; omega)
  simpa [dotFun, fourierChar_empty] using h0

/-- Pure high degree is closed under scalar multiplication. -/
theorem pureHighDeg_smul {F : Type} [CommRing F] {n D : Nat} (c : F)
    {ψ : Assignment n → F} (hψ : PureHighDeg F ψ D) :
    PureHighDeg F (c • ψ) D := fun S hS => by
  rw [dotFun_smul_left, hψ S hS, mul_zero]

/-- Pure high degree is closed under negation. -/
theorem pureHighDeg_neg {F : Type} [CommRing F] {n D : Nat}
    {ψ : Assignment n → F} (hψ : PureHighDeg F ψ D) :
    PureHighDeg F (-ψ) D := fun S hS => by
  dsimp only [dotFun]
  simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  have := hψ S hS
  dsimp only [dotFun] at this
  rw [this, neg_zero]

/-- A dual witness certifying `approxDeg F f ε ≥ D`: pure high degree `≥ D`, unit `L₁` norm,
and correlation strictly exceeding `ε`. -/
def IsDualWitness (F : Type) [CommRing F] [LinearOrder F] {n : Nat}
    (ψ : Assignment n → F) (f : Assignment n → Bool) (D : Nat) (ε : F) : Prop :=
  PureHighDeg F ψ D ∧ l1Norm ψ = 1 ∧ ε < dotPM ψ f

/-! ## Section 3: Weak & Strong LP Duality and `ℚ ↔ ℝ` Equivalence -/

/-- **Weak LP Duality (`exists_dual_implies_approxDegGt`):**
any dual witness `ψ` with `PureHighDeg F ψ D`, `l1Norm ψ = 1`, and `ε < dotPM ψ f` blocks
every degree-`≤ d` `ε`-approximation whenever `d < D`. -/
theorem exists_dual_implies_approxDegGt {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {n D d : Nat} {f : Assignment n → Bool} {ε : F}
    {ψ : Assignment n → F} (hd : d < D) (hw : IsDualWitness F ψ f D ε) :
    ApproxDegGt F f ε d := by
  intro ⟨p, hp, hbound⟩
  obtain ⟨hdeg, hl1, hcorr⟩ := hw
  have hzero : dotFun ψ p = 0 := pureHighDeg_dot_poly_eq_zero hdeg hd hp
  have hdiff : dotPM ψ f = dotFun ψ (fun x => boolPM F (f x) - p x) := by
    dsimp only [dotPM, dotFun] at hzero ⊢
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [hzero, sub_zero]
  have hle : dotFun ψ (fun x => boolPM F (f x) - p x) ≤ ε * l1Norm ψ := by
    dsimp only [dotFun, l1Norm]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have hpx : |boolPM F (f x) - p x| ≤ ε := by
      rw [abs_sub_comm]
      exact hbound x
    calc ψ x * (boolPM F (f x) - p x)
        ≤ |ψ x * (boolPM F (f x) - p x)| := le_abs_self _
      _ = |ψ x| * |boolPM F (f x) - p x| := abs_mul _ _
      _ ≤ |ψ x| * ε := mul_le_mul_of_nonneg_left hpx (abs_nonneg _)
      _ = ε * |ψ x| := mul_comm _ _
  rw [hl1, mul_one] at hle
  linarith

/-- Any dual witness of pure high degree `D` and correlation `> ε` implies `D ≤ approxDeg F f ε`
whenever `0 ≤ ε`. -/
theorem le_approxDeg_of_dual {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {n D : Nat} {f : Assignment n → Bool} {ε : F} (hε : 0 ≤ ε)
    {ψ : Assignment n → F} (hw : IsDualWitness F ψ f D ε) :
    D ≤ approxDeg F f ε :=
  le_approxDeg_of_forall_gt hε fun _ hd => exists_dual_implies_approxDegGt hd hw

private def lpDim (n : Nat) : Nat :=
  (allAssignments n).length + (allAssignments n).length + 1

private noncomputable def packLP {n : Nat} {F : Type} (u v : Assignment n → F) (c : F) :
    Fin (lpDim n) → F :=
  fun idx =>
    if h1 : idx.val < (allAssignments n).length then
      u ((assignmentFinEquiv n).symm ⟨idx.val, h1⟩)
    else if h2 : idx.val < (allAssignments n).length + (allAssignments n).length then
      v ((assignmentFinEquiv n).symm ⟨idx.val - (allAssignments n).length, by omega⟩)
    else
      c

private noncomputable def unpackTop {n : Nat} {F : Type} (φ : Fin (lpDim n) → F) :
    Assignment n → F :=
  fun z => φ ⟨(assignmentFinEquiv n z).val, by
    have hlt := (assignmentFinEquiv n z).isLt
    dsimp only [lpDim]
    omega⟩

private noncomputable def unpackBot {n : Nat} {F : Type} (φ : Fin (lpDim n) → F) :
    Assignment n → F :=
  fun z => φ ⟨(allAssignments n).length + (assignmentFinEquiv n z).val, by
    have hlt := (assignmentFinEquiv n z).isLt
    dsimp only [lpDim]
    omega⟩

private def unpackCap {n : Nat} {F : Type} (φ : Fin (lpDim n) → F) : F :=
  φ ⟨(allAssignments n).length + (allAssignments n).length, by
    dsimp only [lpDim]
    omega⟩

private theorem packLP_unpack {n : Nat} {F : Type} (φ : Fin (lpDim n) → F) :
    packLP (unpackTop φ) (unpackBot φ) (unpackCap φ) = φ := by
  ext idx
  dsimp only [packLP, unpackTop, unpackBot, unpackCap]
  by_cases h1 : idx.val < (allAssignments n).length
  · simp only [h1, ↓reduceDIte]
    have hfin : (⟨idx.val, h1⟩ : Fin (allAssignments n).length) =
        assignmentFinEquiv n ((assignmentFinEquiv n).symm ⟨idx.val, h1⟩) :=
      ((assignmentFinEquiv n).apply_symm_apply _).symm
    congr 1
    exact Fin.ext (congrArg Fin.val hfin).symm
  · by_cases h2 : idx.val < (allAssignments n).length + (allAssignments n).length
    · simp only [h1, ↓reduceDIte, h2]
      have hfin : (⟨idx.val - (allAssignments n).length, by omega⟩ :
          Fin (allAssignments n).length) =
          assignmentFinEquiv n
            ((assignmentFinEquiv n).symm ⟨idx.val - (allAssignments n).length, by omega⟩) :=
        ((assignmentFinEquiv n).apply_symm_apply _).symm
      congr 1
      apply Fin.ext
      have := congrArg Fin.val hfin
      dsimp only at this ⊢
      omega
    · simp only [h1, ↓reduceDIte, h2]
      have hlt := idx.isLt
      dsimp only [lpDim] at hlt
      have heq : idx.val = (allAssignments n).length + (allAssignments n).length := by omega
      exact congrArg φ (Fin.ext heq.symm)

private theorem vecDot_packLP {n : Nat} {F : Type} [CommSemiring F]
    (u₁ v₁ u₂ v₂ : Assignment n → F) (c₁ c₂ : F) :
    vecDot (packLP u₁ v₁ c₁) (packLP u₂ v₂ c₂) =
      dotFun u₁ u₂ + dotFun v₁ v₂ + c₁ * c₂ := by
  dsimp only [vecDot, lpDim]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_add]
  have htop : (∑ i : Fin (allAssignments n).length,
      packLP u₁ v₁ c₁ ((Fin.castAdd (allAssignments n).length i).castSucc) *
      packLP u₂ v₂ c₂ ((Fin.castAdd (allAssignments n).length i).castSucc)) =
      dotFun u₁ u₂ := by
    rw [dotFun_eq_dotAssign, dotAssign_eq_vecDot]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [packLP]
    simp only [Fin.val_castSucc, Fin.val_castAdd, i.isLt, ↓reduceDIte]
    rw [mul_comm]
  have hbot : (∑ i : Fin (allAssignments n).length,
      packLP u₁ v₁ c₁ ((Fin.natAdd (allAssignments n).length i).castSucc) *
      packLP u₂ v₂ c₂ ((Fin.natAdd (allAssignments n).length i).castSucc)) =
      dotFun v₁ v₂ := by
    rw [dotFun_eq_dotAssign, dotAssign_eq_vecDot]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hnot : ¬ ((allAssignments n).length + i.val < (allAssignments n).length) := by omega
    have hlt2 : (allAssignments n).length + i.val <
        (allAssignments n).length + (allAssignments n).length := by omega
    dsimp only [packLP]
    simp only [Fin.val_castSucc, Fin.val_natAdd, hnot, ↓reduceDIte, hlt2]
    have hsub : (allAssignments n).length + i.val - (allAssignments n).length = i.val := by omega
    have hi_eq : (⟨(allAssignments n).length + i.val - (allAssignments n).length, by omega⟩ :
        Fin (allAssignments n).length) = i := Fin.ext hsub
    rw [hi_eq, mul_comm]
  have hcap : packLP u₁ v₁ c₁ (Fin.last ((allAssignments n).length + (allAssignments n).length)) *
      packLP u₂ v₂ c₂ (Fin.last ((allAssignments n).length + (allAssignments n).length)) =
      c₁ * c₂ := by
    have h1 : ¬ ((allAssignments n).length + (allAssignments n).length <
        (allAssignments n).length) := by omega
    have h2 : ¬ ((allAssignments n).length + (allAssignments n).length <
        (allAssignments n).length + (allAssignments n).length) := by omega
    dsimp only [packLP]
    simp [Fin.val_last, h1, h2]
  change (∑ i : Fin (allAssignments n).length,
      packLP u₁ v₁ c₁ ((Fin.castAdd (allAssignments n).length i).castSucc) *
      packLP u₂ v₂ c₂ ((Fin.castAdd (allAssignments n).length i).castSucc)) +
      (∑ i : Fin (allAssignments n).length,
      packLP u₁ v₁ c₁ ((Fin.natAdd (allAssignments n).length i).castSucc) *
      packLP u₂ v₂ c₂ ((Fin.natAdd (allAssignments n).length i).castSucc)) +
      packLP u₁ v₁ c₁ (Fin.last ((allAssignments n).length + (allAssignments n).length)) *
      packLP u₂ v₂ c₂ (Fin.last ((allAssignments n).length + (allAssignments n).length)) =
      dotFun u₁ u₂ + dotFun v₁ v₂ + c₁ * c₂
  rw [htop, hbot, hcap]

private theorem packLP_add {n : Nat} {F : Type} [Add F]
    (u₁ v₁ u₂ v₂ : Assignment n → F) (c₁ c₂ : F) :
    packLP u₁ v₁ c₁ + packLP u₂ v₂ c₂ = packLP (u₁ + u₂) (v₁ + v₂) (c₁ + c₂) := by
  ext idx
  dsimp only [packLP, Pi.add_apply]
  split_ifs <;> rfl

private theorem packLP_smul {n : Nat} {F : Type} [Mul F] (a : F)
    (u v : Assignment n → F) (c : F) :
    a • packLP u v c = packLP (a • u) (a • v) (a * c) := by
  ext idx
  dsimp only [packLP, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> rfl

private theorem packLP_zero {n : Nat} {F : Type} [Zero F] :
    (0 : Fin (lpDim n) → F) = packLP (0 : Assignment n → F) 0 0 := by
  ext idx
  dsimp only [packLP, Pi.zero_apply]
  split_ifs <;> rfl

private noncomputable def degLeSubsetList (n d : Nat) : List (Finset (Fin n)) :=
  (Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ d)).toList

private theorem mem_degLeSubsetList {n d : Nat} (S : Finset (Fin n)) :
    S ∈ degLeSubsetList n d ↔ S.card ≤ d := by
  simp [degLeSubsetList]

private def deltaAssign {n : Nat} (F : Type) [Zero F] [One F] (z : Assignment n) :
    Assignment n → F :=
  fun w => if w = z then 1 else 0

private theorem dotFun_delta_right {n : Nat} {F : Type} [CommSemiring F]
    (ψ : Assignment n → F) (z : Assignment n) :
    dotFun ψ (deltaAssign F z) = ψ z := by
  dsimp only [dotFun, deltaAssign]
  have hcongr : ∀ w ∈ (Finset.univ : Finset (Assignment n)),
      ψ w * (if w = z then (1 : F) else 0) = if w = z then ψ z else 0 := fun w _ => by
    split_ifs with h
    · subst h; simp
    · simp
  rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq']
  simp

private noncomputable def approxDegLPGens {n : Nat} (F : Type) [CommRing F] (ε : F) (d : Nat) :
    List (Fin (lpDim n) → F) :=
  (degLeSubsetList n d).map (fun S => packLP (fourierChar F S) (-fourierChar F S) 0) ++
  (degLeSubsetList n d).map (fun S => packLP (-fourierChar F S) (fourierChar F S) 0) ++
  (allAssignments n).map (fun z => packLP (deltaAssign F z) 0 0) ++
  (allAssignments n).map (fun z => packLP 0 (deltaAssign F z) 0) ++
  [packLP (fun _ => -ε) (fun _ => -ε) 1]

private theorem approxDegLP_inCone_iff {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {n d : Nat} (f : Assignment n → Bool) {ε : F} (_hε : 0 ≤ ε) :
    InCone F (approxDegLPGens F ε d)
        (packLP (fun z => boolPM F (f z)) (fun z => -boolPM F (f z)) 1) ↔
      ApproxDegLe F f ε d := by
  constructor
  · intro hin
    have hrep : ∀ v : Fin (lpDim n) → F, InCone F (approxDegLPGens F ε d) v →
        ∃ (p uTop uBot : Assignment n → F) (c : F),
          HasDegreeLe F d p ∧ (∀ z, 0 ≤ uTop z) ∧ (∀ z, 0 ≤ uBot z) ∧ 0 ≤ c ∧
          v = packLP (p + uTop - fun _ => c * ε) (-p + uBot - fun _ => c * ε) c := by
      intro v hv
      induction hv with
      | zero =>
          refine ⟨0, 0, 0, 0, hasDegreeLe_zero F d, fun _ => le_rfl, fun _ => le_rfl, le_rfl, ?_⟩
          rw [packLP_zero]
          refine congrArg₂ (fun x y => packLP x y 0) (by ext z; simp) (by ext z; simp)
      | add _ _ ihx ihy =>
          obtain ⟨p₁, ut₁, ub₁, c₁, hp₁, hut₁, hub₁, hc₁, rfl⟩ := ihx
          obtain ⟨p₂, ut₂, ub₂, c₂, hp₂, hut₂, hub₂, hc₂, rfl⟩ := ihy
          refine ⟨p₁ + p₂, ut₁ + ut₂, ub₁ + ub₂, c₁ + c₂, hasDegreeLe_add hp₁ hp₂,
            fun z => add_nonneg (hut₁ z) (hut₂ z), fun z => add_nonneg (hub₁ z) (hub₂ z),
            add_nonneg hc₁ hc₂, ?_⟩
          rw [packLP_add]
          refine congrArg₂ (fun x y => packLP x y (c₁ + c₂)) ?_ ?_ <;>
            · ext z; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]; ring
      | @smul_mem a w ha hw =>
          dsimp only [approxDegLPGens] at hw
          rcases List.mem_append.mp hw with hw1234 | hw5
          · rcases List.mem_append.mp hw1234 with hw123 | hw4
            · rcases List.mem_append.mp hw123 with hw12 | hw3
              · rcases List.mem_append.mp hw12 with hw1 | hw2
                · obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hw1
                  have hSd : S.card ≤ d := (mem_degLeSubsetList S).mp hS
                  refine ⟨a • fourierChar F S, 0, 0, 0,
                    hasDegreeLe_smul a (hasDegreeLe_fourierChar hSd),
                    fun _ => le_rfl, fun _ => le_rfl, le_rfl, ?_⟩
                  rw [packLP_smul]
                  congr 1
                  · ext z; simp
                  · ext z; simp
                  · simp
                · obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hw2
                  have hSd : S.card ≤ d := (mem_degLeSubsetList S).mp hS
                  refine ⟨(-a) • fourierChar F S, 0, 0, 0,
                    hasDegreeLe_smul (-a) (hasDegreeLe_fourierChar hSd),
                    fun _ => le_rfl, fun _ => le_rfl, le_rfl, ?_⟩
                  rw [packLP_smul]
                  congr 1
                  · ext z; simp
                  · ext z; simp
                  · simp
              · obtain ⟨z₀, _, rfl⟩ := List.mem_map.mp hw3
                refine ⟨0, a • deltaAssign F z₀, 0, 0, hasDegreeLe_zero F d,
                  fun z => by
                    dsimp only [Pi.smul_apply, smul_eq_mul, deltaAssign]
                    split_ifs <;> [exact mul_nonneg ha zero_le_one; simp],
                  fun _ => le_rfl, le_rfl, ?_⟩
                rw [packLP_smul]
                congr 1
                · ext z; simp
                · ext z; simp
                · simp
            · obtain ⟨z₀, _, rfl⟩ := List.mem_map.mp hw4
              refine ⟨0, 0, a • deltaAssign F z₀, 0, hasDegreeLe_zero F d,
                fun _ => le_rfl,
                fun z => by
                  dsimp only [Pi.smul_apply, smul_eq_mul, deltaAssign]
                  split_ifs <;> [exact mul_nonneg ha zero_le_one; simp],
                le_rfl, ?_⟩
              rw [packLP_smul]
              congr 1
              · ext z; simp
              · ext z; simp
              · simp
          · rcases List.mem_singleton.mp hw5 with rfl
            refine ⟨0, 0, 0, a, hasDegreeLe_zero F d, fun _ => le_rfl, fun _ => le_rfl, ha, ?_⟩
            rw [packLP_smul]
            congr 1
            · ext z; simp
            · ext z; simp
            · simp
    obtain ⟨p, uTop, uBot, c, hp, hut, hub, _, heq⟩ := hrep _ hin
    have hcap : (1 : F) = c := by
      have := congrFun heq ⟨(allAssignments n).length + (allAssignments n).length,
        by dsimp only [lpDim]; omega⟩
      dsimp only [packLP] at this
      have h1 : ¬ ((allAssignments n).length + (allAssignments n).length <
          (allAssignments n).length) := by omega
      have h2 : ¬ ((allAssignments n).length + (allAssignments n).length <
          (allAssignments n).length + (allAssignments n).length) := by omega
      simp only [h1, h2, ↓reduceDIte] at this
      exact this
    subst hcap
    refine ⟨p, hp, fun z => ?_⟩
    have htop := congrFun heq ⟨(assignmentFinEquiv n z).val, by
      have hlt := (assignmentFinEquiv n z).isLt; dsimp only [lpDim]; omega⟩
    have hbot := congrFun heq ⟨(allAssignments n).length + (assignmentFinEquiv n z).val, by
      have hlt := (assignmentFinEquiv n z).isLt; dsimp only [lpDim]; omega⟩
    have hltz : (assignmentFinEquiv n z).val < (allAssignments n).length :=
      (assignmentFinEquiv n z).isLt
    have hnotz : ¬ ((allAssignments n).length + (assignmentFinEquiv n z).val <
        (allAssignments n).length) := by omega
    have hlt2z : (allAssignments n).length + (assignmentFinEquiv n z).val <
        (allAssignments n).length + (allAssignments n).length := by omega
    dsimp only [packLP] at htop hbot
    simp only [hltz, ↓reduceDIte, hnotz, hlt2z] at htop hbot
    have hsym1 : (assignmentFinEquiv n).symm ⟨(assignmentFinEquiv n z).val, hltz⟩ = z :=
      (assignmentFinEquiv n).symm_apply_apply z
    have hsym2 : (assignmentFinEquiv n).symm
        ⟨(allAssignments n).length + (assignmentFinEquiv n z).val - (allAssignments n).length,
          by omega⟩ = z := by
      have hsub : (allAssignments n).length + (assignmentFinEquiv n z).val -
          (allAssignments n).length = (assignmentFinEquiv n z).val := by omega
      have hfin : (⟨(allAssignments n).length + (assignmentFinEquiv n z).val -
          (allAssignments n).length, by omega⟩ : Fin (allAssignments n).length) =
          assignmentFinEquiv n z := Fin.ext hsub
      rw [hfin]
      exact (assignmentFinEquiv n).symm_apply_apply z
    rw [hsym1] at htop
    rw [hsym2] at hbot
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, one_mul] at htop hbot
    have hut_z := hut z
    have hub_z := hub z
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  · rintro ⟨p, hp, hbound⟩
    obtain ⟨c, hc⟩ := hp
    let Slist := degLeSubsetList n d
    have hSnd : Slist.Nodup := Finset.nodup_toList _
    let posSum : Fin (lpDim n) → F :=
      listSum Slist fun S =>
        max (c S) 0 • packLP (fourierChar F S) (-fourierChar F S) 0
    let negSum : Fin (lpDim n) → F :=
      listSum Slist fun S =>
        max (-c S) 0 • packLP (-fourierChar F S) (fourierChar F S) 0
    let topSum : Fin (lpDim n) → F :=
      listSum (allAssignments n) fun z =>
        (ε - (p z - boolPM F (f z))) • packLP (deltaAssign F z) 0 0
    let botSum : Fin (lpDim n) → F :=
      listSum (allAssignments n) fun z =>
        (ε - (boolPM F (f z) - p z)) • packLP 0 (deltaAssign F z) 0
    let epsTerm : Fin (lpDim n) → F :=
      (1 : F) • packLP (fun _ => -ε) (fun _ => -ε) 1
    have hpos_in : InCone F (approxDegLPGens F ε d) posSum := by
      refine listSum_inCone _ Slist _ _ (fun S _ => le_max_right _ _) fun S hS => ?_
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_map.mpr ⟨S, hS, rfl⟩))))
    have hneg_in : InCone F (approxDegLPGens F ε d) negSum := by
      refine listSum_inCone _ Slist _ _ (fun S _ => le_max_right _ _) fun S hS => ?_
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_map.mpr ⟨S, hS, rfl⟩))))
    have htop_in : InCone F (approxDegLPGens F ε d) topSum := by
      refine listSum_inCone _ (allAssignments n) _ _ (fun z _ => ?_) fun z hz => ?_
      · have := (abs_sub_le_iff.mp (hbound z)).1; linarith
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr ⟨z, hz, rfl⟩)))
    have hbot_in : InCone F (approxDegLPGens F ε d) botSum := by
      refine listSum_inCone _ (allAssignments n) _ _ (fun z _ => ?_) fun z hz => ?_
      · have := (abs_sub_le_iff.mp (hbound z)).2; linarith
      · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨z, hz, rfl⟩))
    have heps_in : InCone F (approxDegLPGens F ε d) epsTerm :=
      InCone.smul_mem zero_le_one (List.mem_append_right _ List.mem_cons_self)
    have htotal : posSum + negSum + topSum + botSum + epsTerm =
        packLP (fun z => boolPM F (f z)) (fun z => -boolPM F (f z)) 1 := by
      have hcoord : ∀ idx : Fin (lpDim n),
          (posSum + negSum + topSum + botSum + epsTerm) idx =
            packLP (fun z => boolPM F (f z)) (fun z => -boolPM F (f z)) 1 idx := by
        have heval_listSum : ∀ {α : Type} (l : List α) (g : α → Fin (lpDim n) → F)
            (i : Fin (lpDim n)), (listSum l g) i = listSum l (fun a => g a i) := by
          intro α l g i
          induction l with
          | nil => simp [listSum_nil]
          | cons a as ih => simp [listSum_cons, ih]
        intro idx
        simp only [Pi.add_apply, posSum, negSum, topSum, botSum, epsTerm, heval_listSum]
        have hSfilt : Slist.toFinset =
            Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ d) := by
          ext S; simp [Slist, degLeSubsetList]
        have hlist_finset : ∀ (g : Finset (Fin n) → F),
            listSum Slist g = ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ d),
              g S := by
          intro g
          have hfold : ∀ (l : List (Finset (Fin n))), l.Nodup →
              listSum l g = ∑ S ∈ l.toFinset, g S := by
            intro l hl
            induction l with
            | nil => simp [listSum_nil]
            | cons a as ih =>
                obtain ⟨ha, has⟩ := List.nodup_cons.mp hl
                have ha' : a ∉ as.toFinset := by simpa using ha
                simp only [listSum_cons, List.toFinset_cons]
                rw [Finset.sum_insert ha', ih has]
          rw [hfold Slist hSnd, hSfilt]
        by_cases h1 : idx.val < (allAssignments n).length
        · let z := (assignmentFinEquiv n).symm ⟨idx.val, h1⟩
          have hz_eq : ∀ S : Finset (Fin n),
              ((max (c S) 0 • packLP (fourierChar F S) (-fourierChar F S) 0) idx) +
              ((max (-c S) 0 • packLP (-fourierChar F S) (fourierChar F S) 0) idx) =
              c S * fourierChar F S z := fun S => by
            dsimp only [Pi.smul_apply, smul_eq_mul, packLP, z]
            simp only [h1, ↓reduceDIte, Pi.neg_apply]
            have hsplit : max (c S) 0 - max (-c S) 0 = c S := by
              rcases le_total (c S) 0 with hle | hge
              · rw [max_eq_right hle, max_eq_left (neg_nonneg.mpr hle)]; ring
              · rw [max_eq_left hge, max_eq_right (neg_nonpos.mpr hge)]; ring
            calc max (c S) 0 * fourierChar F S ((assignmentFinEquiv n).symm ⟨idx.val, h1⟩) +
                  max (-c S) 0 * (-fourierChar F S ((assignmentFinEquiv n).symm ⟨idx.val, h1⟩))
                = (max (c S) 0 - max (-c S) 0) *
                    fourierChar F S ((assignmentFinEquiv n).symm ⟨idx.val, h1⟩) := by ring
              _ = c S * fourierChar F S ((assignmentFinEquiv n).symm ⟨idx.val, h1⟩) := by
                  rw [hsplit]
          have hpn : listSum Slist (fun S => (max (c S) 0 •
                packLP (fourierChar F S) (-fourierChar F S) 0) idx) +
              listSum Slist (fun S => (max (-c S) 0 •
                packLP (-fourierChar F S) (fourierChar F S) 0) idx) = p z := by
            rw [← listSum_add, listSum_congr (fun S _ => hz_eq S), hlist_finset, ← hc z]
          have htop_val : listSum (allAssignments n) (fun w =>
              ((ε - (p w - boolPM F (f w))) • packLP (deltaAssign F w) 0 0) idx) =
              ε - (p z - boolPM F (f z)) := by
            rw [listSum_allAssignments_eq_sum]
            have hcongr : ∀ w ∈ (Finset.univ : Finset (Assignment n)),
                ((ε - (p w - boolPM F (f w))) • packLP (deltaAssign F w) 0 0) idx =
                  if w = z then ε - (p z - boolPM F (f z)) else 0 := fun w _ => by
              dsimp only [Pi.smul_apply, smul_eq_mul, packLP, deltaAssign]
              simp only [h1, ↓reduceDIte]
              change (ε - (p w - boolPM F (f w))) * (if z = w then (1 : F) else 0) = _
              by_cases hwz : w = z
              · subst hwz; simp
              · simp [hwz, Ne.symm hwz]
            rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq']
            simp
          have hbot_val : listSum (allAssignments n) (fun w =>
              ((ε - (boolPM F (f w) - p w)) • packLP 0 (deltaAssign F w) 0) idx) = 0 := by
            apply listSum_eq_zero
            intro w _
            dsimp only [Pi.smul_apply, smul_eq_mul, packLP]
            simp [h1]
          have heps_val : ((1 : F) • packLP (fun _ => -ε) (fun _ => -ε) 1) idx = -ε := by
            dsimp only [Pi.smul_apply, smul_eq_mul, packLP]
            simp [h1]
          have htarget : packLP (fun w => boolPM F (f w)) (fun w => -boolPM F (f w)) 1 idx =
              boolPM F (f z) := by
            dsimp only [packLP, z]
            simp [h1]
          rw [htarget]
          linarith [hpn, htop_val, hbot_val, heps_val]
        · by_cases h2 : idx.val < (allAssignments n).length + (allAssignments n).length
          · let z := (assignmentFinEquiv n).symm ⟨idx.val - (allAssignments n).length, by omega⟩
            have hz_eq : ∀ S : Finset (Fin n),
                ((max (c S) 0 • packLP (fourierChar F S) (-fourierChar F S) 0) idx) +
                ((max (-c S) 0 • packLP (-fourierChar F S) (fourierChar F S) 0) idx) =
                -(c S * fourierChar F S z) := fun S => by
              dsimp only [Pi.smul_apply, smul_eq_mul, packLP, z]
              simp only [h1, ↓reduceDIte, h2, Pi.neg_apply]
              have hsplit : max (c S) 0 - max (-c S) 0 = c S := by
                rcases le_total (c S) 0 with hle | hge
                · rw [max_eq_right hle, max_eq_left (neg_nonneg.mpr hle)]; ring
                · rw [max_eq_left hge, max_eq_right (neg_nonpos.mpr hge)]; ring
              calc max (c S) 0 * (-fourierChar F S
                      ((assignmentFinEquiv n).symm ⟨idx.val - (allAssignments n).length, _⟩)) +
                    max (-c S) 0 * fourierChar F S
                      ((assignmentFinEquiv n).symm ⟨idx.val - (allAssignments n).length, _⟩)
                  = -(max (c S) 0 - max (-c S) 0) *
                      fourierChar F S
                        ((assignmentFinEquiv n).symm ⟨idx.val - (allAssignments n).length, _⟩) := by
                      ring
                _ = -(c S * fourierChar F S
                      ((assignmentFinEquiv n).symm ⟨idx.val - (allAssignments n).length, _⟩)) := by
                      rw [hsplit]; ring
            have hpn : listSum Slist (fun S => (max (c S) 0 •
                  packLP (fourierChar F S) (-fourierChar F S) 0) idx) +
                listSum Slist (fun S => (max (-c S) 0 •
                  packLP (-fourierChar F S) (fourierChar F S) 0) idx) = -p z := by
              rw [← listSum_add, listSum_congr (fun S _ => hz_eq S), hlist_finset,
                Finset.sum_neg_distrib, ← hc z]
            have htop_val : listSum (allAssignments n) (fun w =>
                ((ε - (p w - boolPM F (f w))) • packLP (deltaAssign F w) 0 0) idx) = 0 := by
              apply listSum_eq_zero
              intro w _
              dsimp only [Pi.smul_apply, smul_eq_mul, packLP]
              simp [h1, h2]
            have hbot_val : listSum (allAssignments n) (fun w =>
                ((ε - (boolPM F (f w) - p w)) • packLP 0 (deltaAssign F w) 0) idx) =
                ε - (boolPM F (f z) - p z) := by
              rw [listSum_allAssignments_eq_sum]
              have hcongr : ∀ w ∈ (Finset.univ : Finset (Assignment n)),
                  ((ε - (boolPM F (f w) - p w)) • packLP 0 (deltaAssign F w) 0) idx =
                    if w = z then ε - (boolPM F (f z) - p z) else 0 := fun w _ => by
                dsimp only [Pi.smul_apply, smul_eq_mul, packLP, deltaAssign]
                simp only [h1, ↓reduceDIte, h2]
                change (ε - (boolPM F (f w) - p w)) * (if z = w then (1 : F) else 0) = _
                by_cases hwz : w = z
                · subst hwz; simp
                · simp [hwz, Ne.symm hwz]
              rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq']
              simp
            have heps_val : ((1 : F) • packLP (fun _ => -ε) (fun _ => -ε) 1) idx = -ε := by
              dsimp only [Pi.smul_apply, smul_eq_mul, packLP]
              simp [h1, h2]
            have htarget : packLP (fun w => boolPM F (f w)) (fun w => -boolPM F (f w)) 1 idx =
                -boolPM F (f z) := by
              dsimp only [packLP, z]
              simp [h1, h2]
            rw [htarget]
            linarith [hpn, htop_val, hbot_val, heps_val]
          · have hpos0 : listSum Slist (fun S => (max (c S) 0 •
                packLP (fourierChar F S) (-fourierChar F S) 0) idx) = 0 := by
              apply listSum_eq_zero; intro S _; dsimp only [Pi.smul_apply, smul_eq_mul, packLP]
              simp [h1, h2]
            have hneg0 : listSum Slist (fun S => (max (-c S) 0 •
                packLP (-fourierChar F S) (fourierChar F S) 0) idx) = 0 := by
              apply listSum_eq_zero; intro S _; dsimp only [Pi.smul_apply, smul_eq_mul, packLP]
              simp [h1, h2]
            have htop0 : listSum (allAssignments n) (fun w =>
                ((ε - (p w - boolPM F (f w))) • packLP (deltaAssign F w) 0 0) idx) = 0 := by
              apply listSum_eq_zero; intro w _; dsimp only [Pi.smul_apply, smul_eq_mul, packLP]
              simp [h1, h2]
            have hbot0 : listSum (allAssignments n) (fun w =>
                ((ε - (boolPM F (f w) - p w)) • packLP 0 (deltaAssign F w) 0) idx) = 0 := by
              apply listSum_eq_zero; intro w _; dsimp only [Pi.smul_apply, smul_eq_mul, packLP]
              simp [h1, h2]
            have heps1 : ((1 : F) • packLP (fun _ => -ε) (fun _ => -ε) 1) idx = 1 := by
              dsimp only [Pi.smul_apply, smul_eq_mul, packLP]; simp [h1, h2]
            have htarget : packLP (fun w => boolPM F (f w)) (fun w => -boolPM F (f w)) 1 idx =
                1 := by
              dsimp only [packLP]; simp [h1, h2]
            rw [hpos0, hneg0, htop0, hbot0, heps1, htarget]
            ring
      exact funext hcoord
    rw [← htotal]
    exact (((hpos_in.add hneg_in).add htop_in).add hbot_in).add heps_in

/-- **Exact LP Strong Duality (`approxDegGt_iff_exists_dual`):**
for any linearly ordered field `F`, Boolean function `f : Assignment n → Bool`, degree `d`,
and error `ε ≥ 0`, `deg_ε(f) > d` holds if and only if there exists a dual witness `ψ` with
`PureHighDeg F ψ (d + 1)`, `l1Norm ψ = 1`, and `ε < dotPM ψ f`. -/
theorem approxDegGt_iff_exists_dual {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {n d : Nat} (f : Assignment n → Bool) {ε : F} (hε : 0 ≤ ε) :
    ApproxDegGt F f ε d ↔
      ∃ ψ : Assignment n → F, IsDualWitness F ψ f (d + 1) ε := by
  constructor
  · intro hgt
    have hnot : ¬ InCone F (approxDegLPGens F ε d)
        (packLP (fun z => boolPM F (f z)) (fun z => -boolPM F (f z)) 1) := by
      rwa [approxDegLP_inCone_iff f hε]
    rw [farkas_cone_dichotomy] at hnot
    push Not at hnot
    obtain ⟨φ, hW, hpos⟩ := hnot
    have hφ_eq : packLP (unpackTop φ) (unpackBot φ) (unpackCap φ) = φ := packLP_unpack φ
    rw [← hφ_eq] at hW hpos
    let u := unpackTop φ
    let v := unpackBot φ
    let γ := unpackCap φ
    let ψ₀ : Assignment n → F := u - v
    have hortho : PureHighDeg F ψ₀ (d + 1) := by
      intro S hS
      have hSd : S.card ≤ d := Nat.lt_succ_iff.mp hS
      have hSmem : S ∈ degLeSubsetList n d := (mem_degLeSubsetList S).mpr hSd
      have h1 := hW (packLP (fourierChar F S) (-fourierChar F S) 0)
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_map.mpr ⟨S, hSmem, rfl⟩)))))
      have h2 := hW (packLP (-fourierChar F S) (fourierChar F S) 0)
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_right _ (List.mem_map.mpr ⟨S, hSmem, rfl⟩)))))
      rw [vecDot_packLP, zero_mul, add_zero] at h1 h2
      have heq1 : dotFun (fourierChar F S) (unpackTop φ) +
          dotFun (-fourierChar F S) (unpackBot φ) = dotFun ψ₀ (fourierChar F S) := by
        dsimp only [dotFun, ψ₀, u, v, Pi.sub_apply, Pi.neg_apply]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => by ring
      have heq2 : dotFun (-fourierChar F S) (unpackTop φ) +
          dotFun (fourierChar F S) (unpackBot φ) = -dotFun ψ₀ (fourierChar F S) := by
        dsimp only [dotFun, ψ₀, u, v, Pi.sub_apply, Pi.neg_apply]
        rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [heq1] at h1
      rw [heq2] at h2
      linarith
    have hu_nonpos : ∀ z : Assignment n, u z ≤ 0 := fun z => by
      have hle := hW (packLP (deltaAssign F z) 0 0)
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr ⟨z, mem_allAssignments_cube z, rfl⟩))))
      rw [vecDot_packLP, zero_mul, add_zero] at hle
      have hdz : dotFun (deltaAssign F z) (unpackTop φ) = u z := by
        rw [dotFun_comm, dotFun_delta_right]
      have h0 : dotFun (0 : Assignment n → F) (unpackBot φ) = 0 := by simp [dotFun]
      linarith [hdz, h0]
    have hv_nonpos : ∀ z : Assignment n, v z ≤ 0 := fun z => by
      have hle := hW (packLP 0 (deltaAssign F z) 0)
        (List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr ⟨z, mem_allAssignments_cube z, rfl⟩)))
      rw [vecDot_packLP, zero_mul, add_zero] at hle
      have hdz : dotFun (deltaAssign F z) (unpackBot φ) = v z := by
        rw [dotFun_comm, dotFun_delta_right]
      have h0 : dotFun (0 : Assignment n → F) (unpackTop φ) = 0 := by simp [dotFun]
      linarith [hdz, h0]
    have hγ_le : γ ≤ -(ε * l1Norm ψ₀) := by
      have hle := hW (packLP (fun _ => -ε) (fun _ => -ε) 1)
        (List.mem_append_right _ List.mem_cons_self)
      rw [vecDot_packLP, one_mul] at hle
      have hsum_abs : l1Norm ψ₀ ≤ -(∑ z : Assignment n, (u z + v z)) := by
        dsimp only [l1Norm, ψ₀]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun z _ => ?_
        have huz := hu_nonpos z
        have hvz := hv_nonpos z
        have habs : |u z - v z| ≤ |u z| + |v z| := by
          simpa [sub_eq_add_neg, abs_neg] using abs_add_le (u z) (-v z)
        rw [abs_of_nonpos huz, abs_of_nonpos hvz] at habs
        change |u z - v z| ≤ -(u z + v z)
        linarith
      have hdot_uv : dotFun (fun _ => -ε) (unpackTop φ) + dotFun (fun _ => -ε) (unpackBot φ) =
          (-ε) * (∑ z : Assignment n, (u z + v z)) := by
        dsimp only [dotFun, u, v]
        simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
        ring
      rw [hdot_uv] at hle
      have hmul : ε * l1Norm ψ₀ ≤ ε * -(∑ z : Assignment n, (u z + v z)) :=
        mul_le_mul_of_nonneg_left hsum_abs hε
      change (-ε) * ∑ z : Assignment n, (u z + v z) + γ ≤ 0 at hle
      linarith
    have hcorr0 : ε * l1Norm ψ₀ < dotPM ψ₀ f := by
      rw [vecDot_packLP, one_mul] at hpos
      have hdot_b : dotFun (fun z => boolPM F (f z)) (unpackTop φ) +
          dotFun (fun z => -boolPM F (f z)) (unpackBot φ) = dotPM ψ₀ f := by
        dsimp only [dotFun, dotPM, ψ₀, u, v, Pi.sub_apply]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun z _ => by ring
      change 0 < dotFun (fun z => boolPM F (f z)) (unpackTop φ) +
          dotFun (fun z => -boolPM F (f z)) (unpackBot φ) + γ at hpos
      linarith
    have hl1_pos : 0 < l1Norm ψ₀ := by
      rcases lt_or_eq_of_le (l1Norm_nonneg ψ₀) with hpos_l1 | h0_l1
      · exact hpos_l1
      · exfalso
        have hψz : ψ₀ = 0 := eq_zero_of_l1Norm_eq_zero h0_l1.symm
        have hdot0 : dotPM ψ₀ f = 0 := by simp [dotPM, dotFun, hψz]
        rw [← h0_l1, mul_zero, hdot0] at hcorr0
        exact lt_irrefl 0 hcorr0
    have hl1_ne : l1Norm ψ₀ ≠ 0 := ne_of_gt hl1_pos
    let ψ : Assignment n → F := (l1Norm ψ₀)⁻¹ • ψ₀
    refine ⟨ψ, pureHighDeg_smul _ hortho, ?_, ?_⟩
    · rw [l1Norm_smul_of_nonneg (inv_nonneg.mpr (le_of_lt hl1_pos)), inv_mul_cancel₀ hl1_ne]
    · dsimp only [dotPM, ψ]
      rw [dotFun_smul_left]
      have hcorr_div : ε < (l1Norm ψ₀)⁻¹ * dotPM ψ₀ f := by
        rw [← div_eq_inv_mul, lt_div_iff₀ hl1_pos]
        exact hcorr0
      exact hcorr_div
  · rintro ⟨ψ, hw⟩
    exact exists_dual_implies_approxDegGt (Nat.lt_succ_self d) hw

private theorem ratCast_boolPM (b : Bool) : ((boolPM ℚ b : ℚ) : ℝ) = boolPM ℝ b := by
  cases b <;> simp

private theorem ratCast_fourierChar {n : Nat} (T : Finset (Fin n)) (x : Assignment n) :
    ((fourierChar ℚ T x : ℚ) : ℝ) = fourierChar ℝ T x := by
  simpa using map_fourierChar (Rat.castHom ℝ) T x

/-- Casting a rational dual witness `ψ : Assignment n → ℚ` to `ℝ` preserves `IsDualWitness`. -/
theorem isDualWitness_rat_cast_real {n D : Nat} {ψ : Assignment n → ℚ}
    {f : Assignment n → Bool} {ε : ℚ} (hw : IsDualWitness ℚ ψ f D ε) :
    IsDualWitness ℝ (fun x => (ψ x : ℝ)) f D (ε : ℝ) := by
  obtain ⟨hdeg, hl1, hcorr⟩ := hw
  refine ⟨fun S hS => ?_, ?_, ?_⟩
  · have h0 := hdeg S hS
    have hcast : dotFun (fun x => (ψ x : ℝ)) (fourierChar ℝ S) =
        ((dotFun ψ (fourierChar ℚ S) : ℚ) : ℝ) := by
      dsimp only [dotFun]
      rw [Rat.cast_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Rat.cast_mul, ratCast_fourierChar]
    rw [hcast, h0, Rat.cast_zero]
  · have hcast : l1Norm (fun x => (ψ x : ℝ)) = ((l1Norm ψ : ℚ) : ℝ) := by
      dsimp only [l1Norm]
      rw [Rat.cast_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [Rat.cast_abs]
    rw [hcast, hl1, Rat.cast_one]
  · have hcast : dotPM (fun x => (ψ x : ℝ)) f = ((dotPM ψ f : ℚ) : ℝ) := by
      dsimp only [dotPM, dotFun]
      rw [Rat.cast_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Rat.cast_mul, ratCast_boolPM]
    rw [hcast]
    exact Rat.cast_lt.mpr hcorr

/-- **Rational–Real Approximate-Degree Equivalence (`approxDegLe_rat_iff_real`):**
for any `f : Assignment n → Bool`, `ε : ℚ` with `0 ≤ ε`, and `d : Nat`, `deg_ε^ℚ(f) ≤ d` if
and only if `deg_ε^ℝ(f) ≤ d`. -/
theorem approxDegLe_rat_iff_real {n d : Nat} (f : Assignment n → Bool) {ε : ℚ} (hε : 0 ≤ ε) :
    ApproxDegLe ℚ f ε d ↔ ApproxDegLe ℝ f (ε : ℝ) d := by
  constructor
  · rintro ⟨p, ⟨c, hc⟩, hbound⟩
    refine ⟨fun x => (p x : ℝ), ⟨fun S => (c S : ℝ), fun x => ?_⟩, fun x => ?_⟩
    · dsimp only
      rw [hc x, Rat.cast_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Rat.cast_mul, ratCast_fourierChar]
    · have hcast : |(p x : ℝ) - boolPM ℝ (f x)| = ((|p x - boolPM ℚ (f x)| : ℚ) : ℝ) := by
        have hpm : boolPM ℝ (f x) = ((boolPM ℚ (f x) : ℚ) : ℝ) := by cases f x <;> simp
        rw [hpm, ← Rat.cast_sub, ← Rat.cast_abs]
      rw [hcast]
      exact Rat.cast_le.mpr (hbound x)
  · intro hℝ
    by_contra hQ
    have hgt : ApproxDegGt ℚ f ε d := hQ
    rw [approxDegGt_iff_exists_dual f hε] at hgt
    obtain ⟨ψ, hw⟩ := hgt
    exact exists_dual_implies_approxDegGt (Nat.lt_succ_self d)
      (isDualWitness_rat_cast_real hw) hℝ

/-- Equality of rational and real approximate degree `approxDeg ℚ f ε = approxDeg ℝ f (ε : ℝ)`
for all `0 ≤ ε`. -/
theorem approxDeg_rat_eq_real {n : Nat} (f : Assignment n → Bool) {ε : ℚ} (hε : 0 ≤ ε) :
    approxDeg ℚ f ε = approxDeg ℝ f (ε : ℝ) := by
  dsimp only [approxDeg]
  congr 1
  ext d
  exact approxDegLe_rat_iff_real f hε

/-! ## Section 4: Dual Block Composition (`dualBlockCompose`) -/

/-- Canonical equivalence `(Fin m → Assignment n) ≃ Assignment (m * n)` via `finProdFinEquiv`. -/
def blockEquiv (m n : Nat) : (Fin m → Assignment n) ≃ Assignment (m * n) where
  toFun X k := X (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  invFun x i j := x (finProdFinEquiv (i, j))
  left_inv X := by
    ext i j
    dsimp only
    rw [finProdFinEquiv.symm_apply_apply]
  right_inv x := by
    ext k
    dsimp only
    have hpair : ((finProdFinEquiv.symm k).1, (finProdFinEquiv.symm k).2) =
        finProdFinEquiv.symm k := rfl
    rw [hpair, finProdFinEquiv.apply_symm_apply]

/-- Evaluating `blockEquiv m n X` at `finProdFinEquiv (i, j)` recovers `X i j`. -/
@[simp] theorem blockEquiv_apply (m n : Nat) (X : Fin m → Assignment n) (i : Fin m) (j : Fin n) :
    blockEquiv m n X (finProdFinEquiv (i, j)) = X i j := by
  change X (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1
    (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2 = X i j
  rw [finProdFinEquiv.symm_apply_apply]

/-- Block composition `f ∘ g^m : Assignment (m * n) → Bool` of outer `f` with `m` copies of `g`. -/
def compBlock {m n : Nat} (f : Assignment m → Bool) (g : Assignment n → Bool) :
    Assignment (m * n) → Bool :=
  fun x => f (fun i => g (((blockEquiv m n).symm x) i))

/-- Sign predicate `sgn(r) ∈ {false, true}` mapping nonnegative values to `true` (`+1`) and
negative values to `false` (`-1`). -/
def sgnBool {F : Type} [Zero F] [LE F] [DecidableLE F] (r : F) : Bool :=
  decide (0 ≤ r)

/-- Key sign-magnitude factorization: `boolPM F (sgnBool r) * |r| = r` for every `r : F`. -/
theorem boolPM_sgnBool_mul_abs {F : Type} [CommRing F] [LinearOrder F] [IsStrictOrderedRing F]
    (r : F) : boolPM F (sgnBool r) * |r| = r := by
  by_cases hr : 0 ≤ r
  · have hs : sgnBool r = true := decide_eq_true hr
    rw [hs, boolPM_true, one_mul, abs_of_nonneg hr]
  · have hlt : r < 0 := lt_of_not_ge hr
    have hs : sgnBool r = false := decide_eq_false hr
    rw [hs, boolPM_false, abs_of_neg hlt]
    ring

/-- **Dual Block Composition (`ψ_f ★ ψ_g`):**
for `ψ_f : Assignment m → F` and `ψ_g : Assignment n → F`, defines
`(ψ_f ★ ψ_g)(x₁, ..., x_m) := 2^m · ψ_f(sgn(ψ_g(x₁)), ..., sgn(ψ_g(x_m))) · ∏_i |ψ_g(x_i)|`. -/
def dualBlockCompose {m n : Nat} {F : Type} [CommRing F] [LinearOrder F]
    (ψ_f : Assignment m → F) (ψ_g : Assignment n → F) : Assignment (m * n) → F :=
  fun x =>
    let X := (blockEquiv m n).symm x
    (2 : F) ^ m * ψ_f (fun i => sgnBool (ψ_g (X i))) * ∏ i : Fin m, |ψ_g (X i)|

private theorem sgnBool_balance {n : Nat} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {ψ_g : Assignment n → F}
    (hsum : (∑ x : Assignment n, ψ_g x) = 0) (hl1 : l1Norm ψ_g = 1) (b : Bool) :
    (∑ x : Assignment n, if sgnBool (ψ_g x) = b then |ψ_g x| else 0) = (2 : F)⁻¹ := by
  let P : F := ∑ x : Assignment n, if sgnBool (ψ_g x) = true then |ψ_g x| else 0
  let N : F := ∑ x : Assignment n, if sgnBool (ψ_g x) = false then |ψ_g x| else 0
  have hP_add_N : P + N = 1 := by
    dsimp only [P, N]
    rw [← Finset.sum_add_distrib]
    have hcongr : ∀ x ∈ (Finset.univ : Finset (Assignment n)),
        (if sgnBool (ψ_g x) = true then |ψ_g x| else 0) +
        (if sgnBool (ψ_g x) = false then |ψ_g x| else 0) = |ψ_g x| := fun x _ => by
      cases sgnBool (ψ_g x) <;> simp
    rw [Finset.sum_congr rfl hcongr]
    exact hl1
  have hP_sub_N : P - N = 0 := by
    dsimp only [P, N]
    rw [← Finset.sum_sub_distrib]
    have hcongr : ∀ x ∈ (Finset.univ : Finset (Assignment n)),
        (if sgnBool (ψ_g x) = true then |ψ_g x| else 0) -
        (if sgnBool (ψ_g x) = false then |ψ_g x| else 0) = ψ_g x := fun x _ => by
      by_cases hx : 0 ≤ ψ_g x
      · have hs : sgnBool (ψ_g x) = true := decide_eq_true hx
        simp [hs, abs_of_nonneg hx]
      · have hlt : ψ_g x < 0 := lt_of_not_ge hx
        have hs : sgnBool (ψ_g x) = false := decide_eq_false hx
        simp [hs, abs_of_neg hlt]
    rw [Finset.sum_congr rfl hcongr]
    exact hsum
  cases b with
  | true =>
      change P = (2 : F)⁻¹
      linarith [hP_add_N, hP_sub_N, show (2 : F) * (2 : F)⁻¹ = 1 by norm_num]
  | false =>
      change N = (2 : F)⁻¹
      linarith [hP_add_N, hP_sub_N, show (2 : F) * (2 : F)⁻¹ = 1 by norm_num]

private theorem sum_fiber_prod_abs {m n : Nat} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {ψ_g : Assignment n → F}
    (hsum : (∑ x : Assignment n, ψ_g x) = 0) (hl1 : l1Norm ψ_g = 1) (z : Assignment m) :
    (∑ X : Fin m → Assignment n,
      (if (fun i => sgnBool (ψ_g (X i))) = z then (∏ i : Fin m, |ψ_g (X i)|) else 0)) =
      ((2 : F) ^ m)⁻¹ := by
  have hcongr : ∀ X ∈ (Finset.univ : Finset (Fin m → Assignment n)),
      (if (fun i => sgnBool (ψ_g (X i))) = z then (∏ i : Fin m, |ψ_g (X i)|) else 0) =
      ∏ i : Fin m, (if sgnBool (ψ_g (X i)) = z i then |ψ_g (X i)| else 0) := fun X _ => by
    by_cases hXz : (fun i => sgnBool (ψ_g (X i))) = z
    · simp only [hXz, ↓reduceIte]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [congrFun hXz i]
    · simp only [hXz, ↓reduceIte]
      have hex : ∃ i : Fin m, sgnBool (ψ_g (X i)) ≠ z i := by
        by_contra hall
        push Not at hall
        exact hXz (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      simp [hi₀]
  rw [Finset.sum_congr rfl hcongr]
  rw [← Fintype.prod_sum (fun i (x : Assignment n) =>
    if sgnBool (ψ_g x) = z i then |ψ_g x| else 0)]
  have hfac : ∀ i : Fin m,
      (∑ x : Assignment n, if sgnBool (ψ_g x) = z i then |ψ_g x| else 0) = (2 : F)⁻¹ :=
    fun i => sgnBool_balance hsum hl1 (z i)
  simp [hfac, inv_pow]

/-- **Exact `L₁` Norm Preservation (`dualBlockCompose_l1Norm_eq`):**
whenever `∑ x, ψ_g x = 0` and `l1Norm ψ_g = 1`, `l1Norm (dualBlockCompose ψ_f ψ_g) = l1Norm ψ_f`. -/
theorem dualBlockCompose_l1Norm_eq {m n : Nat} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {ψ_f : Assignment m → F} {ψ_g : Assignment n → F}
    (hsum : (∑ x : Assignment n, ψ_g x) = 0) (hl1 : l1Norm ψ_g = 1) :
    l1Norm (dualBlockCompose ψ_f ψ_g) = l1Norm ψ_f := by
  dsimp only [l1Norm]
  rw [← (blockEquiv m n).sum_comp]
  have hrew : ∀ X ∈ (Finset.univ : Finset (Fin m → Assignment n)),
      |dualBlockCompose ψ_f ψ_g (blockEquiv m n X)| =
        (2 : F) ^ m * |ψ_f (fun i => sgnBool (ψ_g (X i)))| * ∏ i : Fin m, |ψ_g (X i)| := by
    intro X _
    dsimp only [dualBlockCompose]
    rw [(blockEquiv m n).symm_apply_apply X]
    have h2pos : (0 : F) ≤ (2 : F) ^ m := by positivity
    have hprod_nonneg : 0 ≤ ∏ i : Fin m, |ψ_g (X i)| :=
      Finset.prod_nonneg fun i _ => abs_nonneg _
    rw [abs_mul, abs_mul, abs_of_nonneg h2pos, abs_of_nonneg hprod_nonneg]
  rw [Finset.sum_congr rfl hrew]
  have hsplit : (∑ X : Fin m → Assignment n,
      (2 : F) ^ m * |ψ_f (fun i => sgnBool (ψ_g (X i)))| * ∏ i : Fin m, |ψ_g (X i)|) =
      ∑ z : Assignment m, (2 : F) ^ m * |ψ_f z| *
        ∑ X : Fin m → Assignment n,
          (if (fun i => sgnBool (ψ_g (X i))) = z then ∏ i : Fin m, |ψ_g (X i)| else 0) := by
    have h1 : ∀ X : Fin m → Assignment n,
        (2 : F) ^ m * |ψ_f (fun i => sgnBool (ψ_g (X i)))| * ∏ i : Fin m, |ψ_g (X i)| =
        ∑ z : Assignment m, (2 : F) ^ m * |ψ_f z| *
          (if (fun i => sgnBool (ψ_g (X i))) = z then ∏ i : Fin m, |ψ_g (X i)| else 0) := by
      intro X
      have hcongr : ∀ z ∈ (Finset.univ : Finset (Assignment m)),
          (2 : F) ^ m * |ψ_f z| *
            (if (fun i => sgnBool (ψ_g (X i))) = z then ∏ i : Fin m, |ψ_g (X i)| else 0) =
          if z = (fun i => sgnBool (ψ_g (X i))) then
            (2 : F) ^ m * |ψ_f (fun i => sgnBool (ψ_g (X i)))| * ∏ i : Fin m, |ψ_g (X i)|
          else 0 := fun z _ => by
        by_cases h : z = fun i => sgnBool (ψ_g (X i))
        · subst h; simp
        · have h' : ¬ ((fun i => sgnBool (ψ_g (X i))) = z) := fun hh => h hh.symm
          simp [h, h']
      rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq']
      simp
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => by rw [← Finset.mul_sum]
  rw [hsplit]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [sum_fiber_prod_abs hsum hl1 z]
  have h2m : (2 : F) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  field_simp [h2m]

private def sliceFinset {m n : Nat} (S : Finset (Fin (m * n))) (i : Fin m) : Finset (Fin n) :=
  Finset.univ.filter fun j => finProdFinEquiv (i, j) ∈ S

private theorem sum_card_sliceFinset {m n : Nat} (S : Finset (Fin (m * n))) :
    ∑ i : Fin m, (sliceFinset S i).card = S.card := by
  let emb : (i : Fin m) → Fin n ↪ Fin (m * n) := fun i =>
    ⟨fun j => finProdFinEquiv (i, j), fun j₁ j₂ h => (Prod.mk.inj (finProdFinEquiv.injective h)).2⟩
  have hbij : (Finset.univ : Finset (Fin m)).biUnion
      (fun i => (sliceFinset S i).map (emb i)) = S := by
    ext k
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_map, sliceFinset,
      Finset.mem_filter, true_and, emb, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨i, j, hj, rfl⟩
      exact hj
    · intro hk
      refine ⟨(finProdFinEquiv.symm k).1, (finProdFinEquiv.symm k).2, ?_, ?_⟩
      · rw [show ((finProdFinEquiv.symm k).1, (finProdFinEquiv.symm k).2) =
            finProdFinEquiv.symm k from rfl, finProdFinEquiv.apply_symm_apply]
        exact hk
      · change finProdFinEquiv ((finProdFinEquiv.symm k).1, (finProdFinEquiv.symm k).2) = k
        exact finProdFinEquiv.apply_symm_apply k
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin m))
      (fun i => (sliceFinset S i).map (emb i)) := by
    intro i₁ _ i₂ _ hne
    refine Finset.disjoint_left.mpr fun k hk₁ hk₂ => ?_
    simp only [Finset.mem_map, emb, Function.Embedding.coeFn_mk] at hk₁ hk₂
    obtain ⟨j₁, _, rfl⟩ := hk₁
    obtain ⟨j₂, _, heq⟩ := hk₂
    exact hne (Prod.mk.inj (finProdFinEquiv.injective heq)).1.symm
  conv_rhs => rw [← hbij]
  rw [Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun i _ => by rw [Finset.card_map]

private theorem fourierChar_blockEquiv {m n : Nat} {F : Type} [CommRing F]
    (S : Finset (Fin (m * n))) (X : Fin m → Assignment n) :
    fourierChar F S (blockEquiv m n X) =
      ∏ i : Fin m, fourierChar F (sliceFinset S i) (X i) := by
  dsimp only [fourierChar]
  have heq : (∏ k ∈ S, boolPM F (blockEquiv m n X k)) =
      ∏ p ∈ S.map finProdFinEquiv.symm.toEmbedding, boolPM F (X p.1 p.2) := by
    rw [Finset.prod_map]
    refine Finset.prod_congr rfl fun k _ => rfl
  rw [heq]
  let emb : (i : Fin m) → Fin n ↪ Fin m × Fin n := fun i =>
    ⟨fun j => (i, j), fun _ _ h => (Prod.mk.inj h).2⟩
  have hset : S.map finProdFinEquiv.symm.toEmbedding =
      (Finset.univ : Finset (Fin m)).biUnion (fun i => (sliceFinset S i).map (emb i)) := by
    ext p
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_biUnion, Finset.mem_univ,
      emb, Function.Embedding.coeFn_mk, sliceFinset, Finset.mem_filter, true_and]
    constructor
    · rintro ⟨k, hk, rfl⟩
      refine ⟨(finProdFinEquiv.symm k).1, (finProdFinEquiv.symm k).2, ?_, rfl⟩
      have hpair : ((finProdFinEquiv.symm k).1, (finProdFinEquiv.symm k).2) =
          finProdFinEquiv.symm k := rfl
      rw [hpair, finProdFinEquiv.apply_symm_apply]
      exact hk
    · rintro ⟨i, j, hj, rfl⟩
      exact ⟨finProdFinEquiv (i, j), hj, finProdFinEquiv.symm_apply_apply (i, j)⟩
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin m))
      (fun i => (sliceFinset S i).map (emb i)) := by
    intro i₁ _ i₂ _ hne
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => ?_
    simp only [Finset.mem_map, emb, Function.Embedding.coeFn_mk] at hp₁ hp₂
    obtain ⟨j₁, _, rfl⟩ := hp₁
    obtain ⟨j₂, _, heq'⟩ := hp₂
    exact hne (Prod.mk.inj heq').1.symm
  rw [hset, Finset.prod_biUnion hdisj]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.prod_map]
  rfl

/-- **Multiplicative Pure High Degree Theorem (`dualBlockCompose_pureHighDeg`):**
if `ψ_f` has pure high degree `≥ d₁` and `ψ_g` has pure high degree `≥ d₂`, then
`dualBlockCompose ψ_f ψ_g` has pure high degree `≥ d₁ * d₂`. -/
theorem dualBlockCompose_pureHighDeg {m n d₁ d₂ : Nat} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {ψ_f : Assignment m → F} {ψ_g : Assignment n → F}
    (hf : PureHighDeg F ψ_f d₁) (hg : PureHighDeg F ψ_g d₂) :
    PureHighDeg F (dualBlockCompose ψ_f ψ_g) (d₁ * d₂) := by
  intro S hS
  dsimp only [dotFun]
  rw [← (blockEquiv m n).sum_comp]
  have hzero_coeff : ∀ T : Finset (Fin m), T.card < d₁ → fourierCoeff F ψ_f T = 0 :=
    fun T hT => by simp [fourierCoeff, hf T hT]
  have hexp : ∀ z : Assignment m,
      ψ_f z = ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin m) => d₁ ≤ T.card),
        fourierCoeff F ψ_f T * fourierChar F T z := by
    intro z
    rw [fourier_expansion ψ_f z]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun T _ hT => ?_
    have hlt : T.card < d₁ := by
      by_contra hge
      exact hT (Finset.mem_filter.mpr ⟨Finset.mem_univ T, Nat.not_lt.mp hge⟩)
    rw [hzero_coeff T hlt, zero_mul]
  have hrew : ∀ X ∈ (Finset.univ : Finset (Fin m → Assignment n)),
      dualBlockCompose ψ_f ψ_g (blockEquiv m n X) * fourierChar F S (blockEquiv m n X) =
        (2 : F) ^ m * ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin m) => d₁ ≤ T.card),
          fourierCoeff F ψ_f T *
            ∏ i : Fin m, (if i ∈ T then ψ_g (X i) else |ψ_g (X i)|) *
              fourierChar F (sliceFinset S i) (X i) := by
    intro X _
    dsimp only [dualBlockCompose]
    rw [(blockEquiv m n).symm_apply_apply X, hexp (fun i => sgnBool (ψ_g (X i))),
      fourierChar_blockEquiv S X]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun T _ => ?_
    have hTprod : fourierChar F T (fun i => sgnBool (ψ_g (X i))) *
        (∏ i : Fin m, |ψ_g (X i)|) *
        (∏ i : Fin m, fourierChar F (sliceFinset S i) (X i)) =
        ∏ i : Fin m, (if i ∈ T then ψ_g (X i) else |ψ_g (X i)|) *
          fourierChar F (sliceFinset S i) (X i) := by
      have hcharT : fourierChar F T (fun i => sgnBool (ψ_g (X i))) =
          ∏ i : Fin m, (if i ∈ T then boolPM F (sgnBool (ψ_g (X i))) else 1) := by
        dsimp only [fourierChar]
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => i ∈ T)]
        have h1 : Finset.univ.filter (fun i => i ∈ T) = T := by ext i; simp
        have h2 : (∏ i ∈ Finset.univ.filter (fun i => i ∉ T),
            if i ∈ T then boolPM F (sgnBool (ψ_g (X i))) else (1 : F)) = 1 :=
          Finset.prod_eq_one fun i hi => by simp [(Finset.mem_filter.mp hi).2]
        have h1' : (∏ i ∈ Finset.univ.filter (fun i => i ∈ T),
            if i ∈ T then boolPM F (sgnBool (ψ_g (X i))) else (1 : F)) =
            ∏ i ∈ T, boolPM F (sgnBool (ψ_g (X i))) := by
          rw [h1]
          refine Finset.prod_congr rfl fun i hi => by simp [hi]
        rw [h1', h2, mul_one]
      rw [hcharT, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hiT : i ∈ T
      · simp only [hiT, ↓reduceIte]
        rw [boolPM_sgnBool_mul_abs]
      · simp [hiT]
    calc (2 : F) ^ m * (fourierCoeff F ψ_f T * fourierChar F T (fun i => sgnBool (ψ_g (X i)))) *
          (∏ i : Fin m, |ψ_g (X i)|) * (∏ i : Fin m, fourierChar F (sliceFinset S i) (X i))
        = (2 : F) ^ m * (fourierCoeff F ψ_f T *
            (fourierChar F T (fun i => sgnBool (ψ_g (X i))) *
              (∏ i : Fin m, |ψ_g (X i)|) *
              (∏ i : Fin m, fourierChar F (sliceFinset S i) (X i)))) := by ring
      _ = (2 : F) ^ m * (fourierCoeff F ψ_f T *
            ∏ i : Fin m, (if i ∈ T then ψ_g (X i) else |ψ_g (X i)|) *
              fourierChar F (sliceFinset S i) (X i)) := by rw [hTprod]
  rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum, Finset.sum_comm]
  have hkill : ∀ T ∈ Finset.univ.filter (fun T : Finset (Fin m) => d₁ ≤ T.card),
      (∑ X : Fin m → Assignment n,
        fourierCoeff F ψ_f T *
          ∏ i : Fin m, (if i ∈ T then ψ_g (X i) else |ψ_g (X i)|) *
            fourierChar F (sliceFinset S i) (X i)) = 0 := by
    intro T hT
    have hTd : d₁ ≤ T.card := (Finset.mem_filter.mp hT).2
    rw [← Finset.mul_sum]
    rw [← Fintype.prod_sum (fun i (x : Assignment n) =>
      (if i ∈ T then ψ_g x else |ψ_g x|) * fourierChar F (sliceFinset S i) x)]
    have hex_i : ∃ i ∈ T, (sliceFinset S i).card < d₂ := by
      by_contra hno
      push Not at hno
      have hsum_ge : d₁ * d₂ ≤ ∑ i : Fin m, (sliceFinset S i).card := by
        calc d₁ * d₂ ≤ T.card * d₂ := Nat.mul_le_mul_right d₂ hTd
          _ = ∑ _i ∈ T, d₂ := by simp
          _ ≤ ∑ i ∈ T, (sliceFinset S i).card := Finset.sum_le_sum fun i hi => hno i hi
          _ ≤ ∑ i : Fin m, (sliceFinset S i).card :=
              Finset.sum_le_sum_of_subset (Finset.subset_univ T)
      rw [sum_card_sliceFinset] at hsum_ge
      omega
    obtain ⟨i₀, hi₀T, hi₀lt⟩ := hex_i
    have hzero_fac : (∑ x : Assignment n,
        (if i₀ ∈ T then ψ_g x else |ψ_g x|) *
          fourierChar F (sliceFinset S i₀) x) = 0 := by
      simp only [hi₀T, ↓reduceIte]
      exact hg (sliceFinset S i₀) hi₀lt
    rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hzero_fac, mul_zero]
  rw [Finset.sum_eq_zero hkill, mul_zero]

/-- `L₁` error mass of `ψ_g` relative to Boolean target `g`:
`∑_{x : sgn(ψ_g x) ≠ g x} |ψ_g x|`. -/
def l1Err {n : Nat} {F : Type} [Ring F] [LinearOrder F]
    (ψ_g : Assignment n → F) (g : Assignment n → Bool) : F :=
  ∑ x : Assignment n, if sgnBool (ψ_g x) = g x then 0 else |ψ_g x|

/-- Exact identity relating inner correlation `dotPM ψ_g g` and `l1Err ψ_g g`:
`dotPM ψ_g g = l1Norm ψ_g - 2 * l1Err ψ_g g`. -/
theorem dotPM_eq_l1Norm_sub_two_l1Err {n : Nat} {F : Type} [CommRing F] [LinearOrder F]
    [IsStrictOrderedRing F] (ψ_g : Assignment n → F) (g : Assignment n → Bool) :
    dotPM ψ_g g = l1Norm ψ_g - 2 * l1Err ψ_g g := by
  dsimp only [dotPM, dotFun, l1Norm, l1Err]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hfac : ψ_g x = boolPM F (sgnBool (ψ_g x)) * |ψ_g x| := (boolPM_sgnBool_mul_abs (ψ_g x)).symm
  by_cases h : sgnBool (ψ_g x) = g x
  · simp only [h, ↓reduceIte, mul_zero, sub_zero]
    calc ψ_g x * boolPM F (g x)
        = (boolPM F (sgnBool (ψ_g x)) * |ψ_g x|) * boolPM F (g x) := by rw [← hfac]
      _ = (boolPM F (g x) * boolPM F (g x)) * |ψ_g x| := by rw [h]; ring
      _ = |ψ_g x| := by rw [boolPM_sq, one_mul]
  · simp only [h, ↓reduceIte]
    have hneq : boolPM F (sgnBool (ψ_g x)) * boolPM F (g x) = -1 := by
      cases hs : sgnBool (ψ_g x) <;> cases hg : g x
      · exact absurd (hs.trans hg.symm) h
      · simp
      · simp
      · exact absurd (hs.trans hg.symm) h
    calc ψ_g x * boolPM F (g x)
        = (boolPM F (sgnBool (ψ_g x)) * |ψ_g x|) * boolPM F (g x) := by rw [← hfac]
      _ = (boolPM F (sgnBool (ψ_g x)) * boolPM F (g x)) * |ψ_g x| := by ring
      _ = (-1) * |ψ_g x| := by rw [hneq]
      _ = |ψ_g x| - 2 * |ψ_g x| := by ring

private theorem dotPM_compBlock_sub_outer {m n : Nat} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (ψ_f : Assignment m → F) {ψ_g : Assignment n → F}
    (hsum : (∑ x : Assignment n, ψ_g x) = 0) (hl1 : l1Norm ψ_g = 1)
    (f : Assignment m → Bool) (g : Assignment n → Bool) :
    dotPM ψ_f f - dotPM (dualBlockCompose ψ_f ψ_g) (compBlock f g) =
      ∑ X : Fin m → Assignment n,
        (2 : F) ^ m * ψ_f (fun i => sgnBool (ψ_g (X i))) * (∏ i : Fin m, |ψ_g (X i)|) *
          (boolPM F (f (fun i => sgnBool (ψ_g (X i)))) -
            boolPM F (f (fun i => g (X i)))) := by
  have houter : dotPM ψ_f f =
      ∑ X : Fin m → Assignment n,
        (2 : F) ^ m * ψ_f (fun i => sgnBool (ψ_g (X i))) * (∏ i : Fin m, |ψ_g (X i)|) *
          boolPM F (f (fun i => sgnBool (ψ_g (X i)))) := by
    have hsplit : (∑ X : Fin m → Assignment n,
        (2 : F) ^ m * ψ_f (fun i => sgnBool (ψ_g (X i))) * (∏ i : Fin m, |ψ_g (X i)|) *
          boolPM F (f (fun i => sgnBool (ψ_g (X i))))) =
        ∑ z : Assignment m, (2 : F) ^ m * ψ_f z * boolPM F (f z) *
          ∑ X : Fin m → Assignment n,
            (if (fun i => sgnBool (ψ_g (X i))) = z then ∏ i : Fin m, |ψ_g (X i)| else 0) := by
      have h1 : ∀ X : Fin m → Assignment n,
          (2 : F) ^ m * ψ_f (fun i => sgnBool (ψ_g (X i))) * (∏ i : Fin m, |ψ_g (X i)|) *
            boolPM F (f (fun i => sgnBool (ψ_g (X i)))) =
          ∑ z : Assignment m, (2 : F) ^ m * ψ_f z * boolPM F (f z) *
            (if (fun i => sgnBool (ψ_g (X i))) = z then ∏ i : Fin m, |ψ_g (X i)| else 0) := by
        intro X
        have hcongr : ∀ z ∈ (Finset.univ : Finset (Assignment m)),
            (2 : F) ^ m * ψ_f z * boolPM F (f z) *
              (if (fun i => sgnBool (ψ_g (X i))) = z then ∏ i : Fin m, |ψ_g (X i)| else 0) =
            if z = (fun i => sgnBool (ψ_g (X i))) then
              (2 : F) ^ m * ψ_f (fun i => sgnBool (ψ_g (X i))) *
                (∏ i : Fin m, |ψ_g (X i)|) * boolPM F (f (fun i => sgnBool (ψ_g (X i))))
            else 0 := fun z _ => by
          by_cases h : z = fun i => sgnBool (ψ_g (X i))
          · subst h; simp only [↓reduceIte]; ring
          · have h' : ¬ ((fun i => sgnBool (ψ_g (X i))) = z) := fun hh => h hh.symm
            simp [h, h']
        rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq']
        simp
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => by rw [← Finset.mul_sum]
    rw [hsplit]
    dsimp only [dotPM, dotFun]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [sum_fiber_prod_abs hsum hl1 z]
    have h2m : (2 : F) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
    field_simp [h2m]
  have hinner : dotPM (dualBlockCompose ψ_f ψ_g) (compBlock f g) =
      ∑ X : Fin m → Assignment n,
        (2 : F) ^ m * ψ_f (fun i => sgnBool (ψ_g (X i))) * (∏ i : Fin m, |ψ_g (X i)|) *
          boolPM F (f (fun i => g (X i))) := by
    dsimp only [dotPM, dotFun]
    rw [← (blockEquiv m n).sum_comp]
    refine Finset.sum_congr rfl fun X _ => ?_
    dsimp only [dualBlockCompose, compBlock]
    rw [(blockEquiv m n).symm_apply_apply X]
  rw [houter, hinner, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun X _ => by ring

/-- **General `m`-Block Correlation Bound (`dualBlockCompose_corr_general`):**
under `∑ ψ_g = 0` and `l1Norm ψ_g = 1`,
`dotPM ψ_f f - 4 * m * l1Err ψ_g g * l1Norm ψ_f ≤ dotPM (dualBlockCompose ψ_f ψ_g) (compBlock f g)`. -/
theorem dualBlockCompose_corr_general {m n : Nat} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (ψ_f : Assignment m → F) {ψ_g : Assignment n → F}
    (hsum : (∑ x : Assignment n, ψ_g x) = 0) (hl1 : l1Norm ψ_g = 1)
    (f : Assignment m → Bool) (g : Assignment n → Bool) :
    dotPM ψ_f f - 4 * (m : F) * l1Err ψ_g g * l1Norm ψ_f ≤
      dotPM (dualBlockCompose ψ_f ψ_g) (compBlock f g) := by
  have hdiff := dotPM_compBlock_sub_outer ψ_f hsum hl1 f g
  have hbound_sum :
      (∑ X : Fin m → Assignment n,
        (2 : F) ^ m * ψ_f (fun i => sgnBool (ψ_g (X i))) * (∏ i : Fin m, |ψ_g (X i)|) *
          (boolPM F (f (fun i => sgnBool (ψ_g (X i)))) - boolPM F (f (fun i => g (X i))))) ≤
      ∑ X : Fin m → Assignment n,
        2 * (2 : F) ^ m * |ψ_f (fun i => sgnBool (ψ_g (X i)))| * (∏ i : Fin m, |ψ_g (X i)|) *
          ∑ i : Fin m, (if sgnBool (ψ_g (X i)) = g (X i) then (0 : F) else 1) := by
    refine Finset.sum_le_sum fun X _ => ?_
    have h2pos : (0 : F) ≤ (2 : F) ^ m := by positivity
    have hprod_nn : 0 ≤ ∏ i : Fin m, |ψ_g (X i)| :=
      Finset.prod_nonneg fun i _ => abs_nonneg _
    have hcoeff_le : (2 : F) ^ m * ψ_f (fun i => sgnBool (ψ_g (X i))) *
        (∏ i : Fin m, |ψ_g (X i)|) *
          (boolPM F (f (fun i => sgnBool (ψ_g (X i)))) - boolPM F (f (fun i => g (X i)))) ≤
        (2 : F) ^ m * |ψ_f (fun i => sgnBool (ψ_g (X i)))| * (∏ i : Fin m, |ψ_g (X i)|) *
          |boolPM F (f (fun i => sgnBool (ψ_g (X i)))) - boolPM F (f (fun i => g (X i)))| := by
      calc (2 : F) ^ m * ψ_f (fun i => sgnBool (ψ_g (X i))) * (∏ i : Fin m, |ψ_g (X i)|) *
            (boolPM F (f (fun i => sgnBool (ψ_g (X i)))) - boolPM F (f (fun i => g (X i))))
          ≤ |(2 : F) ^ m * ψ_f (fun i => sgnBool (ψ_g (X i))) * (∏ i : Fin m, |ψ_g (X i)|) *
              (boolPM F (f (fun i => sgnBool (ψ_g (X i)))) -
                boolPM F (f (fun i => g (X i))))| := le_abs_self _
        _ = (2 : F) ^ m * |ψ_f (fun i => sgnBool (ψ_g (X i)))| * (∏ i : Fin m, |ψ_g (X i)|) *
              |boolPM F (f (fun i => sgnBool (ψ_g (X i)))) -
                boolPM F (f (fun i => g (X i)))| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg h2pos, abs_of_nonneg hprod_nn]
    have hdiff_le : |boolPM F (f (fun i => sgnBool (ψ_g (X i)))) -
          boolPM F (f (fun i => g (X i)))| ≤
        2 * ∑ i : Fin m, (if sgnBool (ψ_g (X i)) = g (X i) then (0 : F) else 1) := by
      by_cases heq : (fun i => sgnBool (ψ_g (X i))) = (fun i => g (X i))
      · rw [heq, sub_self, abs_zero]
        exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num)
      · have hex : ∃ i : Fin m, sgnBool (ψ_g (X i)) ≠ g (X i) := by
          by_contra hall; push Not at hall; exact heq (funext hall)
        obtain ⟨i₀, hi₀⟩ := hex
        have h1le : (1 : F) ≤
            ∑ i : Fin m, (if sgnBool (ψ_g (X i)) = g (X i) then (0 : F) else 1) := by
          have hs := Finset.single_le_sum
            (f := fun i : Fin m => if sgnBool (ψ_g (X i)) = g (X i) then (0 : F) else 1)
            (fun i _ => by split_ifs <;> norm_num) (Finset.mem_univ i₀)
          simp only [hi₀, ↓reduceIte] at hs
          exact hs
        have h2le : |boolPM F (f (fun i => sgnBool (ψ_g (X i)))) -
            boolPM F (f (fun i => g (X i)))| ≤ (2 : F) := by
          cases f (fun i => sgnBool (ψ_g (X i))) <;> cases f (fun i => g (X i)) <;> norm_num
        linarith
    have hnn_pre : 0 ≤ (2 : F) ^ m * |ψ_f (fun i => sgnBool (ψ_g (X i)))| *
        (∏ i : Fin m, |ψ_g (X i)|) :=
      mul_nonneg (mul_nonneg h2pos (abs_nonneg _)) hprod_nn
    calc (2 : F) ^ m * ψ_f (fun i => sgnBool (ψ_g (X i))) * (∏ i : Fin m, |ψ_g (X i)|) *
          (boolPM F (f (fun i => sgnBool (ψ_g (X i)))) - boolPM F (f (fun i => g (X i))))
        ≤ (2 : F) ^ m * |ψ_f (fun i => sgnBool (ψ_g (X i)))| * (∏ i : Fin m, |ψ_g (X i)|) *
            |boolPM F (f (fun i => sgnBool (ψ_g (X i)))) -
              boolPM F (f (fun i => g (X i)))| := hcoeff_le
      _ ≤ (2 : F) ^ m * |ψ_f (fun i => sgnBool (ψ_g (X i)))| * (∏ i : Fin m, |ψ_g (X i)|) *
            (2 * ∑ i : Fin m, (if sgnBool (ψ_g (X i)) = g (X i) then (0 : F) else 1)) :=
          mul_le_mul_of_nonneg_left hdiff_le hnn_pre
      _ = 2 * (2 : F) ^ m * |ψ_f (fun i => sgnBool (ψ_g (X i)))| * (∏ i : Fin m, |ψ_g (X i)|) *
            ∑ i : Fin m, (if sgnBool (ψ_g (X i)) = g (X i) then (0 : F) else 1) := by ring
  have hsum_i : (∑ X : Fin m → Assignment n,
      2 * (2 : F) ^ m * |ψ_f (fun i => sgnBool (ψ_g (X i)))| * (∏ i : Fin m, |ψ_g (X i)|) *
        ∑ i : Fin m, (if sgnBool (ψ_g (X i)) = g (X i) then (0 : F) else 1)) =
      ∑ i : Fin m, ∑ z : Assignment m, 2 * (2 : F) ^ m * |ψ_f z| *
        ∑ X : Fin m → Assignment n,
          (if (fun j => sgnBool (ψ_g (X j))) = z then
            (∏ j : Fin m, |ψ_g (X j)|) *
              (if sgnBool (ψ_g (X i)) = g (X i) then (0 : F) else 1)
          else 0) := by
    have hrew1 : ∀ X : Fin m → Assignment n,
        2 * (2 : F) ^ m * |ψ_f (fun i => sgnBool (ψ_g (X i)))| * (∏ i : Fin m, |ψ_g (X i)|) *
          ∑ i : Fin m, (if sgnBool (ψ_g (X i)) = g (X i) then (0 : F) else 1) =
        ∑ i : Fin m, ∑ z : Assignment m, 2 * (2 : F) ^ m * |ψ_f z| *
          (if (fun j => sgnBool (ψ_g (X j))) = z then
            (∏ j : Fin m, |ψ_g (X j)|) *
              (if sgnBool (ψ_g (X i)) = g (X i) then (0 : F) else 1)
          else 0) := by
      intro X
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hcongr : ∀ z ∈ (Finset.univ : Finset (Assignment m)),
          2 * (2 : F) ^ m * |ψ_f z| *
            (if (fun j => sgnBool (ψ_g (X j))) = z then
              (∏ j : Fin m, |ψ_g (X j)|) *
                (if sgnBool (ψ_g (X i)) = g (X i) then (0 : F) else 1)
            else 0) =
          if z = (fun j => sgnBool (ψ_g (X j))) then
            2 * (2 : F) ^ m * |ψ_f (fun j => sgnBool (ψ_g (X j)))| *
              (∏ j : Fin m, |ψ_g (X j)|) *
                (if sgnBool (ψ_g (X i)) = g (X i) then (0 : F) else 1)
          else 0 := fun z _ => by
        by_cases h : z = fun j => sgnBool (ψ_g (X j))
        · subst h; simp only [↓reduceIte]; ring
        · have h' : ¬ ((fun j => sgnBool (ψ_g (X j))) = z) := fun hh => h hh.symm
          simp [h, h']
      rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq']
      simp
    simp_rw [hrew1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => by rw [← Finset.mul_sum]
  have hterm_le : ∀ (i : Fin m) (z : Assignment m),
      (∑ X : Fin m → Assignment n,
        if (fun j => sgnBool (ψ_g (X j))) = z then
          (∏ j : Fin m, |ψ_g (X j)|) *
            (if sgnBool (ψ_g (X i)) = g (X i) then (0 : F) else 1)
        else 0) ≤
      (2 : F) * ((2 : F) ^ m)⁻¹ * l1Err ψ_g g := by
    intro i z
    have hfact : ∀ X : Fin m → Assignment n,
        (if (fun j => sgnBool (ψ_g (X j))) = z then
          (∏ j : Fin m, |ψ_g (X j)|) *
            (if sgnBool (ψ_g (X i)) = g (X i) then (0 : F) else 1)
        else 0) =
        ∏ j : Fin m,
          (if j = i then
            (if sgnBool (ψ_g (X j)) = z j ∧ sgnBool (ψ_g (X j)) ≠ g (X j) then
              |ψ_g (X j)| else 0)
          else (if sgnBool (ψ_g (X j)) = z j then |ψ_g (X j)| else 0)) := by
      intro X
      by_cases hXz : (fun j => sgnBool (ψ_g (X j))) = z
      · simp only [hXz, ↓reduceIte]
        have hsplit : (∏ j : Fin m, |ψ_g (X j)|) *
            (if sgnBool (ψ_g (X i)) = g (X i) then (0 : F) else 1) =
            ∏ j : Fin m, (if j = i then
              (if sgnBool (ψ_g (X j)) = g (X j) then 0 else |ψ_g (X j)|)
            else |ψ_g (X j)|) := by
          rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i)]
          symm
          rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i)]
          have hrest : (∏ j ∈ Finset.univ.erase i,
              if j = i then (if sgnBool (ψ_g (X j)) = g (X j) then 0 else |ψ_g (X j)|)
              else |ψ_g (X j)|) =
              ∏ j ∈ Finset.univ.erase i, |ψ_g (X j)| := by
            refine Finset.prod_congr rfl fun j hj => ?_
            simp [(Finset.mem_erase.mp hj).1]
          rw [hrest]
          simp only [↓reduceIte]
          split_ifs <;> ring
        rw [hsplit]
        refine Finset.prod_congr rfl fun j _ => ?_
        have hjz := congrFun hXz j
        by_cases hji : j = i
        · subst hji
          simp only [↓reduceIte, hjz, true_and]
          by_cases hg : z j = g (X j) <;> simp [hg]
        · simp [hji, hjz]
      · simp only [hXz, ↓reduceIte]
        have hex : ∃ j : Fin m, sgnBool (ψ_g (X j)) ≠ z j := by
          by_contra hall; push Not at hall; exact hXz (funext hall)
        obtain ⟨j₀, hj₀⟩ := hex
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
        by_cases hji : j₀ = i
        · subst hji; simp [hj₀]
        · simp [hji, hj₀]
    rw [Finset.sum_congr rfl fun X _ => hfact X]
    rw [← Fintype.prod_sum (fun j (x : Assignment n) =>
      if j = i then
        (if sgnBool (ψ_g x) = z j ∧ sgnBool (ψ_g x) ≠ g x then |ψ_g x| else 0)
      else (if sgnBool (ψ_g x) = z j then |ψ_g x| else 0))]
    rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i)]
    have hother : (∏ j ∈ Finset.univ.erase i,
        ∑ x : Assignment n,
          if j = i then (if sgnBool (ψ_g x) = z j ∧ sgnBool (ψ_g x) ≠ g x then |ψ_g x| else 0)
          else (if sgnBool (ψ_g x) = z j then |ψ_g x| else 0)) =
        ∏ _j ∈ Finset.univ.erase i, (2 : F)⁻¹ := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      simp only [hne, ↓reduceIte]
      exact sgnBool_balance hsum hl1 (z j)
    rw [hother]
    have hcard : (Finset.univ.erase i : Finset (Fin m)).card = m - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    rw [Finset.prod_const, hcard]
    simp only [↓reduceIte]
    have hi_le : (∑ x : Assignment n,
        if sgnBool (ψ_g x) = z i ∧ sgnBool (ψ_g x) ≠ g x then |ψ_g x| else 0) ≤
        l1Err ψ_g g := by
      dsimp only [l1Err]
      refine Finset.sum_le_sum fun x _ => ?_
      split_ifs with h1 h2 h2
      · exact absurd h2 h1.2
      · exact le_rfl
      · exact le_rfl
      · exact abs_nonneg _
    have hm1 : 1 ≤ m := Fin.pos i
    have hpow_eq : (2 : F)⁻¹ ^ (m - 1) = (2 : F) * ((2 : F) ^ m)⁻¹ := by
      have h2ne : (2 : F) ≠ 0 := by norm_num
      have hmp : m = (m - 1) + 1 := by omega
      conv_rhs => rw [hmp, pow_succ, mul_inv]
      rw [inv_pow]
      field_simp [h2ne]
    have hpow_nn : (0 : F) ≤ (2 : F)⁻¹ ^ (m - 1) := by positivity
    calc (2 : F)⁻¹ ^ (m - 1) * (∑ x : Assignment n,
          if sgnBool (ψ_g x) = z i ∧ sgnBool (ψ_g x) ≠ g x then |ψ_g x| else 0)
        ≤ (2 : F)⁻¹ ^ (m - 1) * l1Err ψ_g g := mul_le_mul_of_nonneg_left hi_le hpow_nn
      _ = 2 * ((2 : F) ^ m)⁻¹ * l1Err ψ_g g := by rw [hpow_eq]
  have hfinal_le :
      (∑ i : Fin m, ∑ z : Assignment m, 2 * (2 : F) ^ m * |ψ_f z| *
        ∑ X : Fin m → Assignment n,
          (if (fun j => sgnBool (ψ_g (X j))) = z then
            (∏ j : Fin m, |ψ_g (X j)|) *
              (if sgnBool (ψ_g (X i)) = g (X i) then (0 : F) else 1)
          else 0)) ≤
      4 * (m : F) * l1Err ψ_g g * l1Norm ψ_f := by
    have hstep : ∀ i ∈ (Finset.univ : Finset (Fin m)),
        (∑ z : Assignment m, 2 * (2 : F) ^ m * |ψ_f z| *
          ∑ X : Fin m → Assignment n,
            (if (fun j => sgnBool (ψ_g (X j))) = z then
              (∏ j : Fin m, |ψ_g (X j)|) *
                (if sgnBool (ψ_g (X i)) = g (X i) then (0 : F) else 1)
            else 0)) ≤
        4 * l1Err ψ_g g * l1Norm ψ_f := fun i _ => by
      have h2m_ne : (2 : F) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
      have hz_le : ∀ z ∈ (Finset.univ : Finset (Assignment m)),
          2 * (2 : F) ^ m * |ψ_f z| *
            (∑ X : Fin m → Assignment n,
              if (fun j => sgnBool (ψ_g (X j))) = z then
                (∏ j : Fin m, |ψ_g (X j)|) *
                  (if sgnBool (ψ_g (X i)) = g (X i) then (0 : F) else 1)
              else 0) ≤
          4 * l1Err ψ_g g * |ψ_f z| := fun z _ => by
        have hnn : 0 ≤ 2 * (2 : F) ^ m * |ψ_f z| := by positivity
        calc 2 * (2 : F) ^ m * |ψ_f z| * _
            ≤ 2 * (2 : F) ^ m * |ψ_f z| * (2 * ((2 : F) ^ m)⁻¹ * l1Err ψ_g g) :=
              mul_le_mul_of_nonneg_left (hterm_le i z) hnn
          _ = 4 * l1Err ψ_g g * |ψ_f z| := by field_simp [h2m_ne]; ring
      calc (∑ z : Assignment m, _)
          ≤ ∑ z : Assignment m, 4 * l1Err ψ_g g * |ψ_f z| := Finset.sum_le_sum hz_le
        _ = 4 * l1Err ψ_g g * l1Norm ψ_f := by dsimp only [l1Norm]; rw [← Finset.mul_sum]
    calc (∑ i : Fin m, _)
        ≤ ∑ _i : Fin m, (4 * l1Err ψ_g g * l1Norm ψ_f) := Finset.sum_le_sum hstep
      _ = 4 * (m : F) * l1Err ψ_g g * l1Norm ψ_f := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  linarith [hdiff, hbound_sum, hsum_i, hfinal_le]

/-- Canonical `AND_m` Boolean function on `Assignment m`. -/
def andBool (m : Nat) : Assignment m → Bool :=
  fun z => (List.finRange m).all z

/-- Canonical `OR_n` Boolean function on `Assignment n`. -/
def orBool (n : Nat) : Assignment n → Bool :=
  fun x => (List.finRange n).any x

/-- `andBool m z = true` iff `z i = true` for every `i : Fin m`. -/
theorem andBool_eq_true_iff (m : Nat) (z : Assignment m) :
    andBool m z = true ↔ ∀ i : Fin m, z i = true := by
  simp [andBool]

/-- `orBool n x = true` iff `x i = true` for some `i : Fin n`. -/
theorem orBool_eq_true_iff (n : Nat) (x : Assignment n) :
    orBool n x = true ↔ ∃ i : Fin n, x i = true := by
  simp [orBool]

/-- `orBool n x = false` iff `x = fun _ => false`. -/
theorem orBool_eq_false_iff (n : Nat) (x : Assignment n) :
    orBool n x = false ↔ x = fun _ => false := by
  constructor
  · intro hx
    ext i
    have hnot : ¬ ∃ j : Fin n, x j = true := by
      intro hex
      rw [(orBool_eq_true_iff n x).mpr hex] at hx
      cases hx
    exact Bool.eq_false_iff.mpr fun h => hnot ⟨i, h⟩
  · rintro rfl
    by_contra hnt
    obtain ⟨i, hi⟩ := (orBool_eq_true_iff n _).mp (Bool.eq_true_of_not_eq_false hnt)
    cases hi

/-- **One-Sided Error `AND_m` Dual Block Composition (`dualBlockCompose_one_sided_and_corr`):**
if `ψ_g` is balanced (`∑ ψ_g = 0`, `l1Norm ψ_g = 1`) and has **zero false positives** for `g`
(`∀ x, sgnBool (ψ_g x) = true → g x = true`), then composing `ψ_f` with `ψ_g` on `AND_m ∘ g^m`
incurs loss at most `4 * l1Err ψ_g g * l1Norm ψ_f`, **completely independent of `m`**! -/
theorem dualBlockCompose_one_sided_and_corr {m n : Nat} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (ψ_f : Assignment m → F) {ψ_g : Assignment n → F}
    (hsum : (∑ x : Assignment n, ψ_g x) = 0) (hl1 : l1Norm ψ_g = 1)
    {g : Assignment n → Bool} (hfp : ∀ x : Assignment n, sgnBool (ψ_g x) = true → g x = true) :
    dotPM ψ_f (andBool m) - 4 * l1Err ψ_g g * l1Norm ψ_f ≤
      dotPM (dualBlockCompose ψ_f ψ_g) (compBlock (andBool m) g) := by
  have hdiff := dotPM_compBlock_sub_outer ψ_f hsum hl1 (andBool m) g
  have hsplit :
      (∑ X : Fin m → Assignment n,
        (2 : F) ^ m * ψ_f (fun i => sgnBool (ψ_g (X i))) * (∏ i : Fin m, |ψ_g (X i)|) *
          (boolPM F (andBool m (fun i => sgnBool (ψ_g (X i)))) -
            boolPM F (andBool m (fun i => g (X i))))) =
      ∑ z : Assignment m, (2 : F) ^ m * ψ_f z *
        ∑ X : Fin m → Assignment n,
          (if (fun i => sgnBool (ψ_g (X i))) = z then
            (∏ i : Fin m, |ψ_g (X i)|) *
              (boolPM F (andBool m z) - boolPM F (andBool m (fun i => g (X i))))
          else 0) := by
    have h1 : ∀ X : Fin m → Assignment n,
        (2 : F) ^ m * ψ_f (fun i => sgnBool (ψ_g (X i))) * (∏ i : Fin m, |ψ_g (X i)|) *
          (boolPM F (andBool m (fun i => sgnBool (ψ_g (X i)))) -
            boolPM F (andBool m (fun i => g (X i)))) =
        ∑ z : Assignment m, (2 : F) ^ m * ψ_f z *
          (if (fun i => sgnBool (ψ_g (X i))) = z then
            (∏ i : Fin m, |ψ_g (X i)|) *
              (boolPM F (andBool m z) - boolPM F (andBool m (fun i => g (X i))))
          else 0) := fun X => by
      have hcongr : ∀ z ∈ (Finset.univ : Finset (Assignment m)),
          (2 : F) ^ m * ψ_f z *
            (if (fun i => sgnBool (ψ_g (X i))) = z then
              (∏ i : Fin m, |ψ_g (X i)|) *
                (boolPM F (andBool m z) - boolPM F (andBool m (fun i => g (X i))))
            else 0) =
          if z = (fun i => sgnBool (ψ_g (X i))) then
            (2 : F) ^ m * ψ_f (fun i => sgnBool (ψ_g (X i))) * (∏ i : Fin m, |ψ_g (X i)|) *
              (boolPM F (andBool m (fun i => sgnBool (ψ_g (X i)))) -
                boolPM F (andBool m (fun i => g (X i))))
          else 0 := fun z _ => by
        by_cases h : z = fun i => sgnBool (ψ_g (X i))
        · subst h; simp only [↓reduceIte]; ring
        · have h' : ¬ ((fun i => sgnBool (ψ_g (X i))) = z) := fun hh => h hh.symm
          simp [h, h']
      rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq']
      simp
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => by rw [← Finset.mul_sum]
  have hfiber : ∀ z : Assignment m,
      (2 : F) ^ m * ψ_f z *
        (∑ X : Fin m → Assignment n,
          if (fun i => sgnBool (ψ_g (X i))) = z then
            (∏ i : Fin m, |ψ_g (X i)|) *
              (boolPM F (andBool m z) - boolPM F (andBool m (fun i => g (X i))))
          else 0) ≤
      4 * l1Err ψ_g g * |ψ_f z| := by
    intro z
    by_cases hz_all : z = fun _ => true
    · have hzero : (∑ X : Fin m → Assignment n,
          if (fun i => sgnBool (ψ_g (X i))) = z then
            (∏ i : Fin m, |ψ_g (X i)|) *
              (boolPM F (andBool m z) - boolPM F (andBool m (fun i => g (X i))))
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun X _ => ?_
        split_ifs with hXz
        · have hgz : andBool m (fun i => g (X i)) = true := by
            rw [andBool_eq_true_iff]
            intro i
            have hsi : sgnBool (ψ_g (X i)) = true := by rw [congrFun hXz i, hz_all]
            exact hfp (X i) hsi
          have hzz : andBool m z = true := by rw [hz_all, andBool_eq_true_iff]; intro _; rfl
          rw [hzz, hgz, sub_self, mul_zero]
        · rfl
      rw [hzero, mul_zero]
      have hl1_err_nn : 0 ≤ l1Err ψ_g g :=
        Finset.sum_nonneg fun x _ => by split_ifs <;> [exact le_rfl; exact abs_nonneg _]
      positivity
    · have hex_false : ∃ i₀ : Fin m, z i₀ = false := by
        by_contra hall
        push Not at hall
        exact hz_all (funext fun i => Bool.eq_true_of_not_eq_false (hall i))
      obtain ⟨i₀, hi₀⟩ := hex_false
      have hterm_abs : ∀ X : Fin m → Assignment n,
          |(if (fun i => sgnBool (ψ_g (X i))) = z then
            (∏ i : Fin m, |ψ_g (X i)|) *
              (boolPM F (andBool m z) - boolPM F (andBool m (fun i => g (X i))))
          else 0)| ≤
          if (fun i => sgnBool (ψ_g (X i))) = z then
            2 * ((∏ i : Fin m, |ψ_g (X i)|) *
              (if g (X i₀) = true then (1 : F) else 0))
          else 0 := fun X => by
        by_cases hXz : (fun i => sgnBool (ψ_g (X i))) = z
        · simp only [hXz, ↓reduceIte]
          have hzz : andBool m z = false := by
            by_contra hnt
            have ht := (andBool_eq_true_iff m z).mp (Bool.eq_true_of_not_eq_false hnt) i₀
            rw [hi₀] at ht
            cases ht
          by_cases hg_all : andBool m (fun i => g (X i)) = true
          · have hgi0 : g (X i₀) = true := (andBool_eq_true_iff m _).mp hg_all i₀
            simp only [hzz, hg_all, hgi0, ↓reduceIte]
            have hprod_nn : 0 ≤ ∏ i : Fin m, |ψ_g (X i)| :=
              Finset.prod_nonneg fun i _ => abs_nonneg _
            rw [abs_mul, abs_of_nonneg hprod_nn]
            norm_num
            linarith
          · have hgf : andBool m (fun i => g (X i)) = false :=
              Bool.eq_false_iff.mpr hg_all
            rw [hzz, hgf, sub_self, mul_zero, abs_zero]
            have hprod_nn : 0 ≤ ∏ i : Fin m, |ψ_g (X i)| :=
              Finset.prod_nonneg fun i _ => abs_nonneg _
            split_ifs <;> linarith
        · simp [hXz]
      have hprod_sum_le :
          |(∑ X : Fin m → Assignment n,
            if (fun i => sgnBool (ψ_g (X i))) = z then
              (∏ i : Fin m, |ψ_g (X i)|) *
                (boolPM F (andBool m z) - boolPM F (andBool m (fun i => g (X i))))
            else 0)| ≤
          2 * ∑ X : Fin m → Assignment n,
            (if (fun i => sgnBool (ψ_g (X i))) = z then
              (∏ i : Fin m, |ψ_g (X i)|) * (if g (X i₀) = true then (1 : F) else 0)
            else 0) := by
        calc |(∑ X : Fin m → Assignment n, _)|
            ≤ ∑ X : Fin m → Assignment n, |(if (fun i => sgnBool (ψ_g (X i))) = z then _ else 0)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ X : Fin m → Assignment n,
              if (fun i => sgnBool (ψ_g (X i))) = z then
                2 * ((∏ i : Fin m, |ψ_g (X i)|) * (if g (X i₀) = true then (1 : F) else 0))
              else 0 := Finset.sum_le_sum fun X _ => hterm_abs X
          _ = 2 * ∑ X : Fin m → Assignment n, _ := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun X _ => by split_ifs <;> ring
      have hfactor_sum :
          (∑ X : Fin m → Assignment n,
            if (fun i => sgnBool (ψ_g (X i))) = z then
              (∏ i : Fin m, |ψ_g (X i)|) * (if g (X i₀) = true then (1 : F) else 0)
            else 0) ≤
          2 * ((2 : F) ^ m)⁻¹ * l1Err ψ_g g := by
        have hrew : ∀ X : Fin m → Assignment n,
            (if (fun i => sgnBool (ψ_g (X i))) = z then
              (∏ i : Fin m, |ψ_g (X i)|) * (if g (X i₀) = true then (1 : F) else 0)
            else 0) =
            ∏ j : Fin m,
              (if j = i₀ then
                (if sgnBool (ψ_g (X j)) = false ∧ g (X j) = true then |ψ_g (X j)| else 0)
              else (if sgnBool (ψ_g (X j)) = z j then |ψ_g (X j)| else 0)) := fun X => by
          by_cases hXz : (fun i => sgnBool (ψ_g (X i))) = z
          · simp only [hXz, ↓reduceIte]
            have hsplit : (∏ i : Fin m, |ψ_g (X i)|) *
                (if g (X i₀) = true then (1 : F) else 0) =
                ∏ j : Fin m, (if j = i₀ then
                  (if g (X j) = true then |ψ_g (X j)| else 0)
                else |ψ_g (X j)|) := by
              rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i₀)]
              symm
              rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i₀)]
              have hrest : (∏ j ∈ Finset.univ.erase i₀,
                  if j = i₀ then (if g (X j) = true then |ψ_g (X j)| else 0)
                  else |ψ_g (X j)|) =
                  ∏ j ∈ Finset.univ.erase i₀, |ψ_g (X j)| := by
                refine Finset.prod_congr rfl fun j hj => ?_
                simp [(Finset.mem_erase.mp hj).1]
              rw [hrest]
              simp only [↓reduceIte]
              split_ifs <;> ring
            rw [hsplit]
            refine Finset.prod_congr rfl fun j _ => ?_
            have hjz := congrFun hXz j
            by_cases hji : j = i₀
            · subst hji; simp [hjz, hi₀]
            · simp [hji, hjz]
          · simp only [hXz, ↓reduceIte]
            have hex : ∃ j : Fin m, sgnBool (ψ_g (X j)) ≠ z j := by
              by_contra hall; push Not at hall; exact hXz (funext hall)
            obtain ⟨j₀, hj₀⟩ := hex
            symm
            refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
            by_cases hji : j₀ = i₀
            · subst hji; simp [hi₀] at hj₀; simp [hj₀]
            · simp [hji, hj₀]
        rw [Finset.sum_congr rfl fun X _ => hrew X]
        rw [← Fintype.prod_sum (fun j (x : Assignment n) =>
          if j = i₀ then
            (if sgnBool (ψ_g x) = false ∧ g x = true then |ψ_g x| else 0)
          else (if sgnBool (ψ_g x) = z j then |ψ_g x| else 0))]
        rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i₀)]
        have hother : (∏ j ∈ Finset.univ.erase i₀,
            ∑ x : Assignment n,
              if j = i₀ then
                (if sgnBool (ψ_g x) = false ∧ g x = true then |ψ_g x| else 0)
              else (if sgnBool (ψ_g x) = z j then |ψ_g x| else 0)) =
            ∏ _j ∈ Finset.univ.erase i₀, (2 : F)⁻¹ := by
          refine Finset.prod_congr rfl fun j hj => ?_
          have hne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
          simp only [hne, ↓reduceIte]
          exact sgnBool_balance hsum hl1 (z j)
        rw [hother]
        simp only [↓reduceIte]
        have hcard : (Finset.univ.erase i₀ : Finset (Fin m)).card = m - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
        rw [Finset.prod_const, hcard]
        have hi0_le : (∑ x : Assignment n,
            if sgnBool (ψ_g x) = false ∧ g x = true then |ψ_g x| else 0) ≤
            l1Err ψ_g g := by
          dsimp only [l1Err]
          refine Finset.sum_le_sum fun x _ => ?_
          split_ifs with h1 h2 h2
          · rw [h1.1, h1.2] at h2; cases h2
          · exact le_rfl
          · exact le_rfl
          · exact abs_nonneg _
        have hm1 : 1 ≤ m := Fin.pos i₀
        have hpow_eq : (2 : F)⁻¹ ^ (m - 1) = (2 : F) * ((2 : F) ^ m)⁻¹ := by
          have h2ne : (2 : F) ≠ 0 := by norm_num
          have hmp : m = (m - 1) + 1 := by omega
          conv_rhs => rw [hmp, pow_succ, mul_inv]
          rw [inv_pow]
          field_simp [h2ne]
        have hpow_nn : (0 : F) ≤ (2 : F)⁻¹ ^ (m - 1) := by positivity
        calc (2 : F)⁻¹ ^ (m - 1) * (∑ x : Assignment n,
              if sgnBool (ψ_g x) = false ∧ g x = true then |ψ_g x| else 0)
            ≤ (2 : F)⁻¹ ^ (m - 1) * l1Err ψ_g g := mul_le_mul_of_nonneg_left hi0_le hpow_nn
          _ = 2 * ((2 : F) ^ m)⁻¹ * l1Err ψ_g g := by rw [hpow_eq]
      have h2m_ne : (2 : F) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
      have h2m_nn : (0 : F) ≤ (2 : F) ^ m := by positivity
      calc (2 : F) ^ m * ψ_f z *
            (∑ X : Fin m → Assignment n, _)
          ≤ |(2 : F) ^ m * ψ_f z * (∑ X : Fin m → Assignment n, _)| := le_abs_self _
        _ = (2 : F) ^ m * |ψ_f z| * |(∑ X : Fin m → Assignment n, _)| := by
            rw [abs_mul, abs_mul, abs_of_nonneg h2m_nn]
        _ ≤ (2 : F) ^ m * |ψ_f z| * (2 * (2 * ((2 : F) ^ m)⁻¹ * l1Err ψ_g g)) := by
            refine mul_le_mul_of_nonneg_left (le_trans hprod_sum_le ?_) (by positivity)
            linarith [hfactor_sum]
        _ = 4 * l1Err ψ_g g * |ψ_f z| := by field_simp [h2m_ne]; ring
  have htotal_le :
      dotPM ψ_f (andBool m) - dotPM (dualBlockCompose ψ_f ψ_g) (compBlock (andBool m) g) ≤
        4 * l1Err ψ_g g * l1Norm ψ_f := by
    rw [hdiff, hsplit]
    calc (∑ z : Assignment m, _)
        ≤ ∑ z : Assignment m, 4 * l1Err ψ_g g * |ψ_f z| :=
          Finset.sum_le_sum fun z _ => hfiber z
      _ = 4 * l1Err ψ_g g * l1Norm ψ_f := by dsimp only [l1Norm]; rw [← Finset.mul_sum]
  linarith

end PNP.BunThalerDualCompositionCore
