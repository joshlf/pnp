/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Rat.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.Nisan91NonCommABPCore
import PNP.NonCommutativeFormulaAndABPCore

/-!
# Noncommutative Unique Factorization & Partial Derivatives (`AJR15`, Core 1)

This module mechanizes the algebraic factorization and partial-derivative core of
V. Arvind, Pushkar S. Joglekar, and Gaurav Rattan, *"On the Complexity of Noncommutative
Polynomial Factorization"*, *MFCS 2015* (`doi:10.1007/978-3-662-48054-0_4`) /
*Information and Computation* 262 (2018):252–263 (`doi:10.1016/j.ic.2018.05.009`;
`arXiv:1501.00671v1`, `doi:10.48550/arXiv.1501.00671`; ECCC `TR15-004`), over an arbitrary
field `[Field F]` (characteristic-free):

1. **Section 1 — Degree, Variable Support, Left/Right Partial Derivatives, and Substitution:**
   - Monomial support `ncMonSupport`, total degree `ncDeg` (`ncDeg (g * h) = ncDeg g + ncDeg h`,
     no zero divisors, and homogeneity of factors `isHomog_of_mul_isHomog`), variable support
     `ncVarSupport`, left/right partial derivatives `leftDeriv` / `rightDeriv` (with exact shift
     laws and commutativity `leftDeriv_rightDeriv_comm`), variable zero-substitution `substVarZero`,
     and the repaired `[AJR15-E2a]` identity-testing criterion
     `i ∉ ncVarSupport f ↔ f - substVarZero i f = 0` (with explicit falsification of the printed
     inverted test).
2. **Section 2 — Variable-Disjoint Unique Factorization (`Lemmas 2.3–2.5`, `Theorem 2.6`):**
   - Unique word splitting (`lemma2_3_varDisjoint_mul_coeff`), variable-support comparability
     (`lemma2_4_varDisjoint_chain`), repaired `[AJR15-E1]` uniqueness
     `lemma2_5_varDisjoint_unique_split` under explicit `hf : f ≠ 0` (plus the explicit `f = 0`
     counterexample over `ℚ, 𝔽_2, 𝔽_3, 𝔽_5`), `Theorem 2.6` existence and uniqueness up to
     nonzero scalars including the degree-`0` base case, and the canonical non-UFD witness
     `x y x + x = x (y x + 1) = (x y + 1) x`.
3. **Section 3 — Multilinear Unique Factorization (`Lemma 3.1`, `[AJR15-E4]`):**
   - Repaired prefix/suffix containment proof of `lemma3_1_multilinear_factor_varDisjoint`
     handling arbitrary inhomogeneous factors such as `g = x_1 + y z` (with concrete witnesses
     across `ℚ, 𝔽_2, 𝔽_3, 𝔽_5`), yielding `theorem3_1_multilinear_unique_factorization`.
-/

set_option autoImplicit false

namespace PNP.AJR15NoncommUniqueFactAndDerivCore

open scoped BigOperators
open PNP.Nisan91NonCommABPCore

/-! ## Section 1: Degree, Variable Support, Partial Derivatives, and Substitution -/

section BasicAlgebra

/-- Multiplicative identity `1 : NCPoly F n` coincides with `ncConst 1`. -/
theorem ncPoly_one_eq_ncConst {F : Type*} [Semiring F] {n : Nat} :
    (1 : NCPoly F n) = ncConst (1 : F) := by
  apply ncCoeff_ext; intro w
  change (MonoidAlgebra.single (1 : FreeMonoid (Fin n)) (1 : F)).coeff (FreeMonoid.ofList w) = _
  rw [MonoidAlgebra.coeff_single, ncCoeff_ncConst]
  by_cases hw : w = []
  · subst hw; simp
  · have hne : (1 : FreeMonoid (Fin n)) ≠ FreeMonoid.ofList w := fun h =>
      hw (by simpa using congrArg FreeMonoid.toList h.symm)
    simp [hw, hne]

/-- Word coefficient of `1 : NCPoly F n`. -/
@[simp] theorem ncCoeff_one {F : Type*} [Semiring F] {n : Nat} (w : List (Fin n)) :
    ncCoeff w (1 : NCPoly F n) = if w = [] then 1 else 0 := by rw [ncPoly_one_eq_ncConst, ncCoeff_ncConst]
/-- Finite set of words `w : List (Fin n)` with nonzero coefficient in `f : NCPoly F n`. -/
noncomputable def ncMonSupport {F : Type*} [Semiring F] {n : Nat} (f : NCPoly F n) :
    Finset (List (Fin n)) := by classical exact f.coeff.support.image FreeMonoid.toList
/-- A word `w` lies in `ncMonSupport f` iff its coefficient in `f` is nonzero. -/
theorem mem_ncMonSupport_iff {F : Type*} [Semiring F] {n : Nat} (w : List (Fin n)) (f : NCPoly F n) :
    w ∈ ncMonSupport f ↔ ncCoeff w f ≠ 0 := by
  classical
  simp only [ncMonSupport, Finset.mem_image, Finsupp.mem_support_iff, ncCoeff]
  exact ⟨by rintro ⟨m, hm, rfl⟩; simpa using hm, fun hw => ⟨FreeMonoid.ofList w, hw, rfl⟩⟩
/-- The monomial support of `0` is empty. -/
@[simp] theorem ncMonSupport_zero {F : Type*} [Semiring F] {n : Nat} :
    ncMonSupport (0 : NCPoly F n) = ∅ := by ext w; simp [mem_ncMonSupport_iff]
/-- `ncMonSupport f = ∅` iff `f = 0`. -/
theorem ncMonSupport_eq_empty_iff {F : Type*} [Semiring F] {n : Nat} (f : NCPoly F n) :
    ncMonSupport f = ∅ ↔ f = 0 := by
  refine ⟨fun h => ncCoeff_ext fun w => ?_, by rintro rfl; exact ncMonSupport_zero⟩
  by_contra hne; exact Finset.notMem_empty w (h ▸ (mem_ncMonSupport_iff w f).mpr hne)
/-- `ncMonSupport f` is nonempty iff `f ≠ 0`. -/
theorem ncMonSupport_nonempty_iff {F : Type*} [Semiring F] {n : Nat} (f : NCPoly F n) :
    (ncMonSupport f).Nonempty ↔ f ≠ 0 := by
  rw [Finset.nonempty_iff_ne_empty, ne_eq, ncMonSupport_eq_empty_iff]
/-- Every `f : NCPoly F n` is the finite sum of its nonzero monomial terms over `ncMonSupport f`. -/
theorem ncPoly_eq_sum_ncMonSupport {F : Type*} [Semiring F] {n : Nat} (f : NCPoly F n) :
    f = ∑ w ∈ ncMonSupport f, ncMonomial w (ncCoeff w f) := by
  apply ncCoeff_ext; intro u; rw [ncCoeff_sum]
  by_cases hu : u ∈ ncMonSupport f
  · rw [Finset.sum_eq_single u (fun w _ hwu => by simp [hwu]) (fun h => absurd hu h)]; simp
  · have hzero : ncCoeff u f = 0 := by by_contra hne; exact hu ((mem_ncMonSupport_iff u f).mpr hne)
    rw [hzero]; symm
    exact Finset.sum_eq_zero fun w hw => by have hwu : w ≠ u := fun h => hu (h ▸ hw); simp [hwu]
/-- Total degree of `f : NCPoly F n`, defined as the maximum word length in `ncMonSupport f`. -/
noncomputable def ncDeg {F : Type*} [Semiring F] {n : Nat} (f : NCPoly F n) : Nat :=
  (ncMonSupport f).sup List.length
/-- The degree of `0` is `0`. -/
@[simp] theorem ncDeg_zero {F : Type*} [Semiring F] {n : Nat} : ncDeg (0 : NCPoly F n) = 0 := by
  simp [ncDeg]
/-- Every word in `ncMonSupport f` has length at most `ncDeg f`. -/
theorem length_le_ncDeg {F : Type*} [Semiring F] {n : Nat} {f : NCPoly F n} {w : List (Fin n)}
    (hw : w ∈ ncMonSupport f) : w.length ≤ ncDeg f := Finset.le_sup (f := List.length) hw
/-- Any word strictly longer than `ncDeg f` has zero coefficient in `f`. -/
theorem ncCoeff_eq_zero_of_ncDeg_lt {F : Type*} [Semiring F] {n : Nat} {f : NCPoly F n}
    {w : List (Fin n)} (hlt : ncDeg f < w.length) : ncCoeff w f = 0 := by
  by_contra hne; have := length_le_ncDeg ((mem_ncMonSupport_iff w f).mpr hne); omega
/-- Every nonzero polynomial contains a monomial achieving `ncDeg f`. -/
theorem exists_max_deg_word {F : Type*} [Semiring F] {n : Nat} {f : NCPoly F n} (hf : f ≠ 0) :
    ∃ w ∈ ncMonSupport f, w.length = ncDeg f := by
  obtain ⟨w, hw, hmax⟩ :=
    Finset.exists_max_image (ncMonSupport f) List.length ((ncMonSupport_nonempty_iff f).mpr hf)
  exact ⟨w, hw, le_antisymm (length_le_ncDeg hw) (Finset.sup_le fun u hu => hmax u hu)⟩
/-- Every nonzero polynomial contains a monomial achieving minimum word length in its support. -/
theorem exists_min_deg_word {F : Type*} [Semiring F] {n : Nat} {f : NCPoly F n} (hf : f ≠ 0) :
    ∃ w ∈ ncMonSupport f, ∀ u ∈ ncMonSupport f, w.length ≤ u.length :=
  Finset.exists_min_image (ncMonSupport f) List.length ((ncMonSupport_nonempty_iff f).mpr hf)
/-- Degree of a single monomial `ncMonomial w c` (`c ≠ 0`) equals `w.length`. -/
theorem ncDeg_ncMonomial {F : Type*} [Semiring F] {n : Nat} (w : List (Fin n)) {c : F}
    (hc : c ≠ 0) : ncDeg (ncMonomial w c) = w.length := by
  have hsupp : ncMonSupport (ncMonomial w c) = {w} := by
    ext u; rw [mem_ncMonSupport_iff, ncCoeff_ncMonomial, Finset.mem_singleton]
    by_cases hwu : w = u
    · subst hwu; simp [hc]
    · simp [hwu, Ne.symm hwu]
  simp [ncDeg, hsupp]
/-- Degree of a constant polynomial is `0`. -/
@[simp] theorem ncDeg_ncConst {F : Type*} [Semiring F] {n : Nat} (c : F) :
    ncDeg (ncConst c : NCPoly F n) = 0 := by
  by_cases hc : c = 0
  · subst hc; rw [show (ncConst (0 : F) : NCPoly F n) = 0 from ncCoeff_ext fun w => by simp]; simp
  · simpa [ncConst] using ncDeg_ncMonomial ([] : List (Fin n)) hc
/-- Degree of a single variable `ncVar F i` is `1` over any nontrivial semiring. -/
@[simp] theorem ncDeg_ncVar {F : Type*} [Semiring F] [Nontrivial F] {n : Nat} (i : Fin n) :
    ncDeg (ncVar F i) = 1 := by simpa [ncVar] using ncDeg_ncMonomial [i] (one_ne_zero (α := F))
/-- Nonzero scalar multiplication preserves monomial support over a field. -/
theorem ncMonSupport_smul {F : Type*} [Field F] {n : Nat} {c : F} (hc : c ≠ 0) (f : NCPoly F n) :
    ncMonSupport (c • f) = ncMonSupport f := by ext w; simp [mem_ncMonSupport_iff, hc]
/-- Nonzero scalar multiplication preserves degree over a field. -/
theorem ncDeg_smul {F : Type*} [Field F] {n : Nat} {c : F} (hc : c ≠ 0) (f : NCPoly F n) :
    ncDeg (c • f) = ncDeg f := by simp [ncDeg, ncMonSupport_smul hc]

/-- Degree of a sum is at most the maximum of the summands' degrees. -/
theorem ncDeg_add_le {F : Type*} [Semiring F] {n : Nat} (f g : NCPoly F n) :
    ncDeg (f + g) ≤ max (ncDeg f) (ncDeg g) := by
  apply Finset.sup_le; intro w hw
  rw [mem_ncMonSupport_iff, ncCoeff_add] at hw
  by_cases h1 : ncCoeff w f = 0
  · have h2 : ncCoeff w g ≠ 0 := fun h2 => hw (by rw [h1, h2, add_zero])
    exact le_trans (length_le_ncDeg ((mem_ncMonSupport_iff w g).mpr h2)) (le_max_right _ _)
  · exact le_trans (length_le_ncDeg ((mem_ncMonSupport_iff w f).mpr h1)) (le_max_left _ _)

/-- Degree of a product is at most the sum of degrees. -/
theorem ncDeg_mul_le {F : Type*} [Semiring F] {n : Nat} (g h : NCPoly F n) :
    ncDeg (g * h) ≤ ncDeg g + ncDeg h := by
  apply Finset.sup_le; intro w hw
  rw [mem_ncMonSupport_iff, ncCoeff_mul] at hw
  by_contra hgt
  have hgt' : ncDeg g + ncDeg h < w.length := Nat.lt_of_not_ge hgt
  apply hw; apply Finset.sum_eq_zero; intro k _
  by_cases hk : ncDeg g < k.val
  · have hlen : ncDeg g < (w.take k.val).length := by
      have := k.isLt; rw [List.length_take]; omega
    rw [ncCoeff_eq_zero_of_ncDeg_lt hlen, zero_mul]
  · have hlen : ncDeg h < (w.drop k.val).length := by rw [List.length_drop]; omega
    rw [ncCoeff_eq_zero_of_ncDeg_lt hlen, mul_zero]

/-- If `u` achieves `ncDeg g` and `v` achieves `ncDeg h`, then
`ncCoeff (u ++ v) (g * h) = ncCoeff u g * ncCoeff v h`. -/
theorem ncCoeff_mul_max_deg {F : Type*} [Semiring F] {n : Nat}
    {g h : NCPoly F n} {u v : List (Fin n)}
    (hu : u.length = ncDeg g) (hv : v.length = ncDeg h) :
    ncCoeff (u ++ v) (g * h) = ncCoeff u g * ncCoeff v h := by
  rw [ncCoeff_mul]
  have huv_len : (u ++ v).length = u.length + v.length := List.length_append
  have hlt : u.length < (u ++ v).length + 1 := by omega
  rw [Finset.sum_eq_single ⟨u.length, hlt⟩]
  · simp
  · intro k _ hk
    have hkne : k.val ≠ u.length := fun heq => hk (Fin.ext heq)
    have hklt : k.val < (u ++ v).length + 1 := k.isLt
    by_cases hgt : u.length < k.val
    · have htake : ncDeg g < ((u ++ v).take k.val).length := by rw [List.length_take]; omega
      rw [ncCoeff_eq_zero_of_ncDeg_lt htake, zero_mul]
    · have hdrop : ncDeg h < ((u ++ v).drop k.val).length := by rw [List.length_drop]; omega
      rw [ncCoeff_eq_zero_of_ncDeg_lt hdrop, mul_zero]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- Over any field, `ncDeg (g * h) = ncDeg g + ncDeg h` for nonzero polynomials `g, h`. -/
theorem ncDeg_mul {F : Type*} [Field F] {n : Nat} {g h : NCPoly F n}
    (hg : g ≠ 0) (hh : h ≠ 0) : ncDeg (g * h) = ncDeg g + ncDeg h := by
  obtain ⟨u, hu_mem, hu_len⟩ := exists_max_deg_word hg
  obtain ⟨v, hv_mem, hv_len⟩ := exists_max_deg_word hh
  have huv_ne : ncCoeff (u ++ v) (g * h) ≠ 0 := by
    rw [ncCoeff_mul_max_deg hu_len hv_len]
    exact mul_ne_zero ((mem_ncMonSupport_iff u g).mp hu_mem) ((mem_ncMonSupport_iff v h).mp hv_mem)
  have hge := length_le_ncDeg ((mem_ncMonSupport_iff (u ++ v) (g * h)).mpr huv_ne)
  rw [List.length_append, hu_len, hv_len] at hge
  exact le_antisymm (ncDeg_mul_le g h) hge

/-- Over any field, `NCPoly F n` has no zero divisors: `g ≠ 0 → h ≠ 0 → g * h ≠ 0`. -/
theorem ncPoly_mul_ne_zero {F : Type*} [Field F] {n : Nat} {g h : NCPoly F n}
    (hg : g ≠ 0) (hh : h ≠ 0) : g * h ≠ 0 := by
  obtain ⟨u, hu_mem, hu_len⟩ := exists_max_deg_word hg
  obtain ⟨v, hv_mem, hv_len⟩ := exists_max_deg_word hh
  intro hzero
  have huv_ne : ncCoeff (u ++ v) (g * h) ≠ 0 := by
    rw [ncCoeff_mul_max_deg hu_len hv_len]
    exact mul_ne_zero ((mem_ncMonSupport_iff u g).mp hu_mem) ((mem_ncMonSupport_iff v h).mp hv_mem)
  rw [hzero, ncCoeff_zero] at huv_ne; exact huv_ne rfl

/-- Over a field, a nonzero polynomial has degree `0` iff it is a nonzero scalar constant. -/
theorem ncDeg_eq_zero_iff {F : Type*} [Field F] {n : Nat} {f : NCPoly F n}
    (hf : f ≠ 0) : ncDeg f = 0 ↔ ∃ c : F, c ≠ 0 ∧ f = ncConst c := by
  constructor
  · intro hdeg; refine ⟨ncCoeff [] f, ?_, ?_⟩
    · obtain ⟨w, hw_mem, hw_len⟩ := exists_max_deg_word hf
      have hnil : w = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil; exact (mem_ncMonSupport_iff [] f).mp hw_mem
    · apply ncCoeff_ext; intro w; rw [ncCoeff_ncConst]
      split_ifs with hw
      · subst hw; rfl
      · exact ncCoeff_eq_zero_of_ncDeg_lt (by have := List.length_pos_of_ne_nil hw; omega)
  · rintro ⟨c, _, rfl⟩; exact ncDeg_ncConst c

/-- Product of a list of nonzero polynomials is nonzero and has additive degree. -/
theorem ncPoly_listProd_ne_zero_and_deg {F : Type*} [Field F] {n : Nat}
    (fs : List (NCPoly F n)) (hne : ∀ g ∈ fs, g ≠ 0) :
    fs.prod ≠ 0 ∧ ncDeg fs.prod = (fs.map ncDeg).sum := by
  induction fs with
  | nil =>
    refine ⟨fun h1 => ?_, by simp [ncPoly_one_eq_ncConst]⟩
    have := congrArg (ncCoeff ([] : List (Fin n))) h1; simp at this
  | cons a tl ih =>
    have ha : a ≠ 0 := hne a List.mem_cons_self
    obtain ⟨htl_ne, htl_deg⟩ := ih (fun g hg => hne g (List.mem_cons_of_mem a hg))
    exact ⟨by rw [List.prod_cons]; exact ncPoly_mul_ne_zero ha htl_ne,
      by simp [ncDeg_mul ha htl_ne, htl_deg]⟩

/-- A nonzero homogeneous degree-`d` polynomial has `ncDeg f = d`. -/
theorem ncDeg_of_isHomog {F : Type*} [Semiring F] {n d : Nat} {f : NCPoly F n}
    (hf : IsHomogNCPoly d f) (hne : f ≠ 0) : ncDeg f = d := by
  obtain ⟨w, hw_mem, hw_len⟩ := exists_max_deg_word hne
  have := hf w ((mem_ncMonSupport_iff w f).mp hw_mem); omega

/-- Product of homogeneous polynomials of degrees `d₁` and `d₂` is homogeneous of degree `d₁ + d₂`. -/
theorem isHomogNCPoly_mul {F : Type*} [Semiring F] {n d₁ d₂ : Nat} {g h : NCPoly F n}
    (hg : IsHomogNCPoly d₁ g) (hh : IsHomogNCPoly d₂ h) : IsHomogNCPoly (d₁ + d₂) (g * h) := by
  intro w hw; rw [ncCoeff_mul] at hw; by_contra hne; apply hw; apply Finset.sum_eq_zero; intro k _
  by_cases h1 : (w.take k.val).length = d₁
  · have h2 : (w.drop k.val).length ≠ d₂ := by rw [List.length_take] at h1; rw [List.length_drop]; omega
    rw [show ncCoeff (w.drop k.val) h = 0 from by by_contra hnz; exact h2 (hh _ hnz), mul_zero]
  · rw [show ncCoeff (w.take k.val) g = 0 from by by_contra hnz; exact h1 (hg _ hnz), zero_mul]
/-- Scalar multiple of a homogeneous degree-`d` polynomial is homogeneous of degree `d`. -/
theorem isHomogNCPoly_smul {F : Type*} [Semiring F] {n d : Nat} (c : F) {f : NCPoly F n}
    (hf : IsHomogNCPoly d f) : IsHomogNCPoly d (c • f) := fun w hw =>
  hf w fun h => (ncCoeff_smul w c f ▸ hw) (by rw [h, mul_zero])
/-- Product of a list of homogeneous polynomials is homogeneous of the sum of their degrees. -/
theorem isHomogNCPoly_listProd {F : Type*} [Semiring F] {n : Nat}
    (L : List (NCPoly F n)) (hhom : ∀ g ∈ L, IsHomogNCPoly (ncDeg g) g) :
    IsHomogNCPoly (L.map ncDeg).sum L.prod := by
  induction L with
  | nil => intro w hw; simp at hw; simp [hw.1]
  | cons a tl ih =>
    simpa using isHomogNCPoly_mul (hhom a List.mem_cons_self)
      (ih fun g hg => hhom g (List.mem_cons_of_mem a hg))
/-- Over any field, every factor of a nonzero homogeneous polynomial is homogeneous. -/
theorem isHomog_of_mul_isHomog {F : Type*} [Field F] {n d : Nat} {g h : NCPoly F n}
    (hg : g ≠ 0) (hh : h ≠ 0) (hgh : IsHomogNCPoly d (g * h)) :
    IsHomogNCPoly (ncDeg g) g ∧ IsHomogNCPoly (ncDeg h) h := by
  obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := exists_min_deg_word hg
  obtain ⟨v₀, hv₀_mem, hv₀_min⟩ := exists_min_deg_word hh
  have huv_len : (u₀ ++ v₀).length = u₀.length + v₀.length := List.length_append
  have huv_coeff : ncCoeff (u₀ ++ v₀) (g * h) = ncCoeff u₀ g * ncCoeff v₀ h := by
    rw [ncCoeff_mul, Finset.sum_eq_single ⟨u₀.length, by omega⟩]
    · simp
    · intro k _ hk
      have hkne : k.val ≠ u₀.length := fun heq => hk (Fin.ext heq)
      by_cases hlt' : k.val < u₀.length
      · rw [show ncCoeff ((u₀ ++ v₀).take k.val) g = 0 from by
          by_contra hnz; have := hu₀_min _ ((mem_ncMonSupport_iff _ g).mpr hnz)
          rw [List.length_take] at this; omega, zero_mul]
      · rw [show ncCoeff ((u₀ ++ v₀).drop k.val) h = 0 from by
          by_contra hnz; have := hv₀_min _ ((mem_ncMonSupport_iff _ h).mpr hnz)
          rw [List.length_drop] at this; omega, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have huv_ne : ncCoeff (u₀ ++ v₀) (g * h) ≠ 0 := huv_coeff ▸
    mul_ne_zero ((mem_ncMonSupport_iff u₀ g).mp hu₀_mem) ((mem_ncMonSupport_iff v₀ h).mp hv₀_mem)
  have hmin_eq : u₀.length + v₀.length = d := huv_len ▸ hgh _ huv_ne
  have hmax_eq : ncDeg g + ncDeg h = d :=
    ncDeg_mul hg hh ▸ ncDeg_of_isHomog hgh (ncPoly_mul_ne_zero hg hh)
  have := length_le_ncDeg hu₀_mem; have := length_le_ncDeg hv₀_mem
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · have hm := (mem_ncMonSupport_iff w g).mpr hw
    have := hu₀_min w hm; have := length_le_ncDeg hm; omega
  · have hm := (mem_ncMonSupport_iff w h).mpr hw
    have := hv₀_min w hm; have := length_le_ncDeg hm; omega
/-- Finite set `Var(f)` of variables occurring in nonzero monomials of `f : NCPoly F n`. -/
noncomputable def ncVarSupport {F : Type*} [Semiring F] {n : Nat} (f : NCPoly F n) :
    Finset (Fin n) := (ncMonSupport f).biUnion List.toFinset
/-- A variable `i` lies in `ncVarSupport f` iff some nonzero monomial of `f` contains `i`. -/
theorem mem_ncVarSupport_iff {F : Type*} [Semiring F] {n : Nat} (i : Fin n) (f : NCPoly F n) :
    i ∈ ncVarSupport f ↔ ∃ w : List (Fin n), ncCoeff w f ≠ 0 ∧ i ∈ w := by
  simp only [ncVarSupport, Finset.mem_biUnion, mem_ncMonSupport_iff, List.mem_toFinset]
/-- The variable support of `0` is empty. -/
@[simp] theorem ncVarSupport_zero {F : Type*} [Semiring F] {n : Nat} :
    ncVarSupport (0 : NCPoly F n) = ∅ := by ext i; simp [mem_ncVarSupport_iff]
/-- Nonzero scalar multiplication preserves `ncVarSupport` over a field. -/
theorem ncVarSupport_smul {F : Type*} [Field F] {n : Nat} {c : F} (hc : c ≠ 0) (f : NCPoly F n) :
    ncVarSupport (c • f) = ncVarSupport f := by simp [ncVarSupport, ncMonSupport_smul hc]
/-- Variable support of a sum is contained in the union of the summands' variable supports. -/
theorem ncVarSupport_add_subset {F : Type*} [Semiring F] {n : Nat} (f g : NCPoly F n) :
    ncVarSupport (f + g) ⊆ ncVarSupport f ∪ ncVarSupport g := by
  intro i hi; rcases (mem_ncVarSupport_iff i _).mp hi with ⟨w, hw, hiw⟩
  rw [ncCoeff_add] at hw; rw [Finset.mem_union, mem_ncVarSupport_iff, mem_ncVarSupport_iff]
  by_cases hf : ncCoeff w f = 0
  · exact Or.inr ⟨w, fun hg => hw (by rw [hf, hg, add_zero]), hiw⟩
  · exact Or.inl ⟨w, hf, hiw⟩
/-- Variable support of a product `g * h` is contained in `ncVarSupport g ∪ ncVarSupport h`. -/
theorem ncVarSupport_mul_subset {F : Type*} [Semiring F] {n : Nat} (g h : NCPoly F n) :
    ncVarSupport (g * h) ⊆ ncVarSupport g ∪ ncVarSupport h := by
  intro i hi; rcases (mem_ncVarSupport_iff i _).mp hi with ⟨w, hw, hiw⟩; rw [ncCoeff_mul] at hw
  have hex : ∃ k : Fin (w.length + 1), ncCoeff (w.take k.val) g * ncCoeff (w.drop k.val) h ≠ 0 := by
    by_contra hall; exact hw (Finset.sum_eq_zero fun k _ => by by_contra hne; exact hall ⟨k, hne⟩)
  rcases hex with ⟨k, hk⟩
  rw [Finset.mem_union, mem_ncVarSupport_iff, mem_ncVarSupport_iff]
  rcases List.mem_append.mp ((List.take_append_drop k.val w).symm ▸ hiw) with hL | hR
  · exact Or.inl ⟨w.take k.val, fun hz => hk (by rw [hz, zero_mul]), hL⟩
  · exact Or.inr ⟨w.drop k.val, fun hz => hk (by rw [hz, mul_zero]), hR⟩
/-- Variable support of a list product is contained in the union of its factors' supports. -/
theorem ncVarSupport_listProd_subset {F : Type*} [Semiring F] {n : Nat}
    (fs : List (NCPoly F n)) (i : Fin n) (hi : i ∈ ncVarSupport fs.prod) :
    ∃ g ∈ fs, i ∈ ncVarSupport g := by
  induction fs with
  | nil =>
    exfalso; rcases (mem_ncVarSupport_iff i _).mp hi with ⟨w, hw, hiw⟩; simp at hw; simp [hw.1] at hiw
  | cons a tl ih =>
    rcases Finset.mem_union.mp (ncVarSupport_mul_subset a tl.prod hi) with ha | htl
    · exact ⟨a, List.mem_cons_self, ha⟩
    · obtain ⟨g, hg, hig⟩ := ih htl; exact ⟨g, List.mem_cons_of_mem a hg, hig⟩
/-- `ncVarSupport f = ∅` iff `ncDeg f = 0`. -/
theorem ncVarSupport_eq_empty_iff {F : Type*} [Semiring F] {n : Nat} (f : NCPoly F n) :
    ncVarSupport f = ∅ ↔ ncDeg f = 0 := by
  refine ⟨fun hempty => Nat.eq_zero_of_le_zero (Finset.sup_le fun w hw => ?_), fun hdeg => ?_⟩
  · cases w with
    | nil => simp
    | cons a tl =>
      exact (Finset.notMem_empty a (hempty ▸ (mem_ncVarSupport_iff a f).mpr
        ⟨a :: tl, (mem_ncMonSupport_iff _ f).mp hw, List.mem_cons_self⟩)).elim
  · ext i; simp only [Finset.notMem_empty, iff_false, mem_ncVarSupport_iff]
    rintro ⟨w, hw, hiw⟩; have := length_le_ncDeg ((mem_ncMonSupport_iff w f).mpr hw)
    rw [List.eq_nil_of_length_eq_zero (l := w) (by omega)] at hiw; simp at hiw
/-- `0 < ncDeg f` iff `(ncVarSupport f).Nonempty`. -/
theorem ncDeg_pos_iff_varSupport_nonempty {F : Type*} [Semiring F] {n : Nat} (f : NCPoly F n) :
    0 < ncDeg f ↔ (ncVarSupport f).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty, ne_eq, ncVarSupport_eq_empty_iff f]; omega
/-- Left partial derivative `∂^l_m f = ∑_{m w ∈ mon(f)} f(m w) · w` with respect to word `m`. -/
noncomputable def leftDeriv {F : Type*} [Semiring F] {n : Nat} (m : List (Fin n)) (f : NCPoly F n) :
    NCPoly F n := by
  classical exact ∑ w ∈ ncMonSupport f, if m <+: w then ncMonomial (w.drop m.length) (ncCoeff w f) else 0
/-- Right partial derivative `∂^r_m f = ∑_{w m ∈ mon(f)} f(w m) · w` with respect to word `m`. -/
noncomputable def rightDeriv {F : Type*} [Semiring F] {n : Nat} (m : List (Fin n)) (f : NCPoly F n) :
    NCPoly F n := by
  classical exact ∑ w ∈ ncMonSupport f, if m <:+ w then ncMonomial (w.take (w.length - m.length)) (ncCoeff w f) else 0
/-- Exact coefficient characterization of `leftDeriv`: `ncCoeff w (leftDeriv m f) = ncCoeff (m ++ w) f`. -/
@[simp] theorem ncCoeff_leftDeriv {F : Type*} [Semiring F] {n : Nat}
    (m w : List (Fin n)) (f : NCPoly F n) : ncCoeff w (leftDeriv m f) = ncCoeff (m ++ w) f := by
  classical
  simp only [leftDeriv, ncCoeff_sum]
  by_cases hmem : m ++ w ∈ ncMonSupport f
  · rw [Finset.sum_eq_single (m ++ w)]
    · simp
    · intro u _ hne; split_ifs with hp
      · rw [ncCoeff_ncMonomial]; simp [show u.drop m.length ≠ w from fun heq =>
          hne (by rcases hp with ⟨t, rfl⟩; simp at heq; rw [heq])]
      · simp
    · intro hnot; exact absurd hmem hnot
  · rw [show ncCoeff (m ++ w) f = 0 from by by_contra hne; exact hmem ((mem_ncMonSupport_iff _ f).mpr hne)]
    exact Finset.sum_eq_zero fun u _ => by
      split_ifs with hp
      · rw [ncCoeff_ncMonomial]; simp [show u.drop m.length ≠ w from fun heq =>
          hmem (by rcases hp with ⟨t, rfl⟩; simp at heq; rwa [← heq])]
      · simp
/-- Exact coefficient characterization of `rightDeriv`: `ncCoeff w (rightDeriv m f) = ncCoeff (w ++ m) f`. -/
@[simp] theorem ncCoeff_rightDeriv {F : Type*} [Semiring F] {n : Nat}
    (m w : List (Fin n)) (f : NCPoly F n) : ncCoeff w (rightDeriv m f) = ncCoeff (w ++ m) f := by
  classical
  simp only [rightDeriv, ncCoeff_sum]
  by_cases hmem : w ++ m ∈ ncMonSupport f
  · rw [Finset.sum_eq_single (w ++ m)]
    · simp
    · intro u _ hne; split_ifs with hs
      · rw [ncCoeff_ncMonomial]; simp [show u.take (u.length - m.length) ≠ w from fun heq =>
          hne (by rcases hs with ⟨t, rfl⟩; simp at heq; rw [heq])]
      · simp
    · intro hnot; exact absurd hmem hnot
  · rw [show ncCoeff (w ++ m) f = 0 from by by_contra hne; exact hmem ((mem_ncMonSupport_iff _ f).mpr hne)]
    exact Finset.sum_eq_zero fun u _ => by
      split_ifs with hs
      · rw [ncCoeff_ncMonomial]; simp [show u.take (u.length - m.length) ≠ w from fun heq =>
          hmem (by rcases hs with ⟨t, rfl⟩; simp at heq; rwa [← heq])]
      · simp

/-- Left partial derivative of `0` is `0`. -/
@[simp] theorem leftDeriv_zero {F : Type*} [Semiring F] {n : Nat} (m : List (Fin n)) :
    leftDeriv m (0 : NCPoly F n) = 0 := ncCoeff_ext fun _ => by simp
/-- Right partial derivative of `0` is `0`. -/
@[simp] theorem rightDeriv_zero {F : Type*} [Semiring F] {n : Nat} (m : List (Fin n)) :
    rightDeriv m (0 : NCPoly F n) = 0 := ncCoeff_ext fun _ => by simp
/-- Left partial derivative is additive. -/
theorem leftDeriv_add {F : Type*} [Semiring F] {n : Nat} (m : List (Fin n)) (f g : NCPoly F n) :
    leftDeriv m (f + g) = leftDeriv m f + leftDeriv m g := ncCoeff_ext fun _ => by simp
/-- Right partial derivative is additive. -/
theorem rightDeriv_add {F : Type*} [Semiring F] {n : Nat} (m : List (Fin n)) (f g : NCPoly F n) :
    rightDeriv m (f + g) = rightDeriv m f + rightDeriv m g := ncCoeff_ext fun _ => by simp
/-- Left partial derivative respects scalar multiplication. -/
theorem leftDeriv_smul {F : Type*} [Semiring F] {n : Nat} (m : List (Fin n)) (c : F) (f : NCPoly F n) :
    leftDeriv m (c • f) = c • leftDeriv m f := ncCoeff_ext fun _ => by simp
/-- Right partial derivative respects scalar multiplication. -/
theorem rightDeriv_smul {F : Type*} [Semiring F] {n : Nat} (m : List (Fin n)) (c : F) (f : NCPoly F n) :
    rightDeriv m (c • f) = c • rightDeriv m f := ncCoeff_ext fun _ => by simp
/-- Left partial derivative at the empty word is the identity. -/
@[simp] theorem leftDeriv_nil {F : Type*} [Semiring F] {n : Nat} (f : NCPoly F n) :
    leftDeriv ([] : List (Fin n)) f = f := ncCoeff_ext fun _ => by simp
/-- Right partial derivative at the empty word is the identity. -/
@[simp] theorem rightDeriv_nil {F : Type*} [Semiring F] {n : Nat} (f : NCPoly F n) :
    rightDeriv ([] : List (Fin n)) f = f := ncCoeff_ext fun _ => by simp
/-- Composition of left partial derivatives: `∂^l_{m₂} (∂^l_{m₁} f) = ∂^l_{m₁ ++ m₂} f`. -/
theorem leftDeriv_leftDeriv {F : Type*} [Semiring F] {n : Nat} (m₁ m₂ : List (Fin n)) (f : NCPoly F n) :
    leftDeriv m₂ (leftDeriv m₁ f) = leftDeriv (m₁ ++ m₂) f := ncCoeff_ext fun _ => by simp [List.append_assoc]
/-- Composition of right partial derivatives: `∂^r_{m₁} (∂^r_{m₂} f) = ∂^r_{m₁ ++ m₂} f`. -/
theorem rightDeriv_rightDeriv {F : Type*} [Semiring F] {n : Nat} (m₁ m₂ : List (Fin n)) (f : NCPoly F n) :
    rightDeriv m₁ (rightDeriv m₂ f) = rightDeriv (m₁ ++ m₂) f := ncCoeff_ext fun _ => by simp [List.append_assoc]
/-- Left and right partial derivatives commute: `∂^l_{m₁} (∂^r_{m₂} f) = ∂^r_{m₂} (∂^l_{m₁} f)`. -/
theorem leftDeriv_rightDeriv_comm {F : Type*} [Semiring F] {n : Nat} (m₁ m₂ : List (Fin n)) (f : NCPoly F n) :
    leftDeriv m₁ (rightDeriv m₂ f) = rightDeriv m₂ (leftDeriv m₁ f) := ncCoeff_ext fun _ => by simp [List.append_assoc]
/-- Left partial derivative does not enlarge variable support. -/
theorem ncVarSupport_leftDeriv_subset {F : Type*} [Semiring F] {n : Nat} (m : List (Fin n)) (f : NCPoly F n) :
    ncVarSupport (leftDeriv m f) ⊆ ncVarSupport f := fun i hi => by
  rcases (mem_ncVarSupport_iff i _).mp hi with ⟨w, hw, hiw⟩
  exact (mem_ncVarSupport_iff i f).mpr ⟨m ++ w, by simpa using hw, List.mem_append_right m hiw⟩
/-- Right partial derivative does not enlarge variable support. -/
theorem ncVarSupport_rightDeriv_subset {F : Type*} [Semiring F] {n : Nat} (m : List (Fin n)) (f : NCPoly F n) :
    ncVarSupport (rightDeriv m f) ⊆ ncVarSupport f := fun i hi => by
  rcases (mem_ncVarSupport_iff i _).mp hi with ⟨w, hw, hiw⟩
  exact (mem_ncVarSupport_iff i f).mpr ⟨w ++ m, by simpa using hw, List.mem_append_left m hiw⟩
/-- Left partial derivative of a homogeneous degree-`d` polynomial with respect to a word of
length `k ≤ d` is homogeneous of degree `d - k`. -/
theorem leftDeriv_isHomog {F : Type*} [Semiring F] {n d : Nat} (m : List (Fin n)) {f : NCPoly F n}
    (hf : IsHomogNCPoly d f) (hm : m.length ≤ d) : IsHomogNCPoly (d - m.length) (leftDeriv m f) := fun w hw => by
  have := hf (m ++ w) (by simpa using hw); rw [List.length_append] at this; omega
/-- Right partial derivative of a homogeneous degree-`d` polynomial with respect to a word of
length `k ≤ d` is homogeneous of degree `d - k`. -/
theorem rightDeriv_isHomog {F : Type*} [Semiring F] {n d : Nat} (m : List (Fin n)) {f : NCPoly F n}
    (hf : IsHomogNCPoly d f) (hm : m.length ≤ d) : IsHomogNCPoly (d - m.length) (rightDeriv m f) := fun w hw => by
  have := hf (w ++ m) (by simpa using hw); rw [List.length_append] at this; omega

/-- Substitute variable `x_i ↦ 0` in `f : NCPoly F n` while leaving all other variables fixed. -/
noncomputable def substVarZero {F : Type*} [Semiring F] {n : Nat}
    (i : Fin n) (f : NCPoly F n) : NCPoly F n := by
  classical
  exact ∑ w ∈ ncMonSupport f, if i ∈ w then 0 else ncMonomial w (ncCoeff w f)

/-- Exact coefficient characterization of `substVarZero`: kills precisely words containing `i`. -/
@[simp] theorem ncCoeff_substVarZero {F : Type*} [Semiring F] {n : Nat}
    (i : Fin n) (w : List (Fin n)) (f : NCPoly F n) :
    ncCoeff w (substVarZero i f) = if i ∈ w then 0 else ncCoeff w f := by
  classical
  simp only [substVarZero, ncCoeff_sum]
  by_cases hmem : w ∈ ncMonSupport f
  · rw [Finset.sum_eq_single w]
    · split_ifs <;> simp
    · intro u _ hne; split_ifs <;> simp [hne]
    · intro hnot; exact absurd hmem hnot
  · have hz : ncCoeff w f = 0 := by
      by_contra hne; exact hmem ((mem_ncMonSupport_iff w f).mpr hne)
    rw [hz, ite_self]
    exact Finset.sum_eq_zero fun u hu => by
      have hne : u ≠ w := fun h => hmem (h ▸ hu); split_ifs <;> simp [hne]

/-- **`[AJR15-E2a]` Repaired PIT Variable-Support Criterion (`not_mem_ncVarSupport_iff_substVarZero_eq`):**
`x_i ∉ Var(f)` if and only if `f` and `f|_{x_i = 0}` are **identical** (`f - substVarZero i f = 0`),
repairing the inverted wording ("not identical") in Theorems 2.7 and 2.10 of AJR '15. -/
theorem not_mem_ncVarSupport_iff_substVarZero_eq {F : Type*} [Ring F] {n : Nat}
    (i : Fin n) (f : NCPoly F n) :
    i ∉ ncVarSupport f ↔ f - substVarZero i f = 0 := by
  rw [sub_eq_zero, mem_ncVarSupport_iff]
  constructor
  · intro hnot; apply ncCoeff_ext; intro w; rw [ncCoeff_substVarZero]
    split_ifs with hiw
    · by_contra hne; exact hnot ⟨w, hne, hiw⟩
    · rfl
  · rintro heq ⟨w, hw, hiw⟩
    have hcoeff := congrArg (ncCoeff w) heq
    simp [hiw] at hcoeff
    exact hw hcoeff

/-- **`[AJR15-E2a]` Falsification Witness:** Over every field `F`, for `f = x_0` and variable `x_1`,
`x_1 ∉ Var(x_0)` holds while the printed inverted condition `f - f|_{x_1 = 0} ≠ 0` is false. -/
theorem ajr15_e2a_inverted_pit_falsification (F : Type*) [Field F] :
    let f : NCPoly F 2 := ncVar F ⟨0, by omega⟩
    let x1 : Fin 2 := ⟨1, by omega⟩
    x1 ∉ ncVarSupport f ∧ f - substVarZero x1 f = 0 ∧ ¬ (f - substVarZero x1 f ≠ 0) := by
  intro f x1
  have hnot : x1 ∉ ncVarSupport f := by
    rw [mem_ncVarSupport_iff]; rintro ⟨w, hw, hmem⟩
    rw [ncCoeff_ncVar] at hw
    split_ifs at hw with heq
    · subst heq; simp [x1] at hmem
    · exact hw rfl
  have hzero := (not_mem_ncVarSupport_iff_substVarZero_eq x1 f).mp hnot
  exact ⟨hnot, hzero, not_not.mpr hzero⟩

/-- Standard noncommutative factorization: `f = g * h` with `deg g > 0` and `deg h > 0`. -/
def IsNCFactorization {F : Type*} [Semiring F] {n : Nat} (f g h : NCPoly F n) : Prop :=
  f = g * h ∧ 0 < ncDeg g ∧ 0 < ncDeg h

/-- A polynomial `f : NCPoly F n` is irreducible if `deg f > 0` and it has no nontrivial
factorization `f = g * h`. -/
def IsNCIrreducible {F : Type*} [Semiring F] {n : Nat} (f : NCPoly F n) : Prop :=
  0 < ncDeg f ∧ ∀ g h : NCPoly F n, ¬ IsNCFactorization f g h

/-- Every degree-`1` noncommutative polynomial over a field is irreducible. -/
theorem isNCIrreducible_of_ncDeg_eq_one {F : Type*} [Field F] {n : Nat}
    {f : NCPoly F n} (hdeg : ncDeg f = 1) : IsNCIrreducible f := by
  refine ⟨by omega, fun g h ⟨hf, hg, hh⟩ => ?_⟩
  have hgne : g ≠ 0 := fun h0 => by subst h0; simp at hg
  have hhne : h ≠ 0 := fun h0 => by subst h0; simp at hh
  have hsum : ncDeg f = ncDeg g + ncDeg h := by rw [hf, ncDeg_mul hgne hhne]
  omega

/-- Variable-disjoint factorization (`Definition 2.1`): `f = g * h` with `deg g > 0`, `deg h > 0`,
and `Var(g) ∩ Var(h) = ∅`. -/
def IsVarDisjointFactorization {F : Type*} [Semiring F] {n : Nat} (f g h : NCPoly F n) : Prop :=
  IsNCFactorization f g h ∧ Disjoint (ncVarSupport g) (ncVarSupport h)

/-- A polynomial `f : NCPoly F n` is variable-disjoint irreducible (`Definition 2.1`). -/
def IsVarDisjointIrreducible {F : Type*} [Semiring F] {n : Nat} (f : NCPoly F n) : Prop :=
  0 < ncDeg f ∧ ∀ g h : NCPoly F n, ¬ IsVarDisjointFactorization f g h

/-- Every irreducible polynomial is variable-disjoint irreducible. -/
theorem IsNCIrreducible.toVarDisjoint {F : Type*} [Semiring F] {n : Nat}
    {f : NCPoly F n} (hf : IsNCIrreducible f) : IsVarDisjointIrreducible f :=
  ⟨hf.1, fun g h hvd => hf.2 g h hvd.1⟩

end BasicAlgebra

/-! ## Section 2: Variable-Disjoint Unique Factorization (`Lemmas 2.3–2.5`, `Theorem 2.6`) -/

section VarDisjointUniqueFactorization

/-- Unique word concatenation over disjoint alphabets `S` and `T`. -/
theorem disjoint_alphabet_append_eq {α : Type*} [DecidableEq α] {S T : Finset α}
    (hdisj : Disjoint S T) {u₁ u₂ v₁ v₂ : List α}
    (hu₁ : ∀ x ∈ u₁, x ∈ S) (hu₂ : ∀ x ∈ u₂, x ∈ S)
    (hv₁ : ∀ x ∈ v₁, x ∈ T) (hv₂ : ∀ x ∈ v₂, x ∈ T)
    (heq : u₁ ++ v₁ = u₂ ++ v₂) : u₁ = u₂ ∧ v₁ = v₂ := by
  have hlen_eq : u₁.length + v₁.length = u₂.length + v₂.length := by
    simpa [List.length_append] using congrArg List.length heq
  have hlen : u₁.length = u₂.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hget : (u₁ ++ v₁)[u₁.length]'(by simp; omega) = (u₂ ++ v₂)[u₁.length]'(by simp; omega) := by
        simp [heq]
      simp only [List.getElem_append_right (le_refl _), Nat.sub_self,
        List.getElem_append_left hlt] at hget
      exact Finset.disjoint_left.mp hdisj (hu₂ _ (List.getElem_mem hlt))
        (hget ▸ hv₁ _ (List.getElem_mem (by omega : 0 < v₁.length)))
    · have hget : (u₁ ++ v₁)[u₂.length]'(by simp; omega) = (u₂ ++ v₂)[u₂.length]'(by simp; omega) := by
        simp [heq]
      simp only [List.getElem_append_left hgt, List.getElem_append_right (le_refl _),
        Nat.sub_self] at hget
      exact Finset.disjoint_left.mp hdisj (hu₁ _ (List.getElem_mem hgt))
        (hget ▸ hv₂ _ (List.getElem_mem (by omega : 0 < v₂.length)))
  exact List.append_inj heq hlen

/-- **Lemma 2.3 (AJR '15, Coefficient Product for Variable-Disjoint Factors):**
If `Disjoint (ncVarSupport g) (ncVarSupport h)` and `u ∈ ncMonSupport g`, `v ∈ ncMonSupport h`,
then `ncCoeff (u ++ v) (g * h) = ncCoeff u g * ncCoeff v h`. -/
theorem lemma2_3_varDisjoint_mul_coeff {F : Type*} [Semiring F] {n : Nat}
    {g h : NCPoly F n} (hdisj : Disjoint (ncVarSupport g) (ncVarSupport h))
    {u v : List (Fin n)} (hu : u ∈ ncMonSupport g) (hv : v ∈ ncMonSupport h) :
    ncCoeff (u ++ v) (g * h) = ncCoeff u g * ncCoeff v h := by
  rw [ncCoeff_mul]
  have huv_len : (u ++ v).length = u.length + v.length := List.length_append
  have hlt : u.length < (u ++ v).length + 1 := by omega
  rw [Finset.sum_eq_single ⟨u.length, hlt⟩]
  · simp
  · intro k _ hk
    by_contra hne
    have h1 : ncCoeff ((u ++ v).take k.val) g ≠ 0 := fun hz => hne (by rw [hz, zero_mul])
    have h2 : ncCoeff ((u ++ v).drop k.val) h ≠ 0 := fun hz => hne (by rw [hz, mul_zero])
    have hpair := disjoint_alphabet_append_eq hdisj
      (fun x hx => (mem_ncVarSupport_iff x g).mpr ⟨u, (mem_ncMonSupport_iff u g).mp hu, hx⟩)
      (fun x hx => (mem_ncVarSupport_iff x g).mpr ⟨_, h1, hx⟩)
      (fun x hx => (mem_ncVarSupport_iff x h).mpr ⟨v, (mem_ncMonSupport_iff v h).mp hv, hx⟩)
      (fun x hx => (mem_ncVarSupport_iff x h).mpr ⟨_, h2, hx⟩)
      (List.take_append_drop k.val (u ++ v)).symm
    have hlen1 := congrArg List.length hpair.1
    rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt_succ k.isLt)] at hlen1
    exact hk (Fin.ext hlen1.symm)
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- **Lemma 2.3 (Monomial Support):** Over a field, `w ∈ ncMonSupport (g * h)` iff
`∃ u ∈ ncMonSupport g, ∃ v ∈ ncMonSupport h, w = u ++ v` for variable-disjoint `g, h`. -/
theorem lemma2_3_varDisjoint_monSupport {F : Type*} [Field F] {n : Nat}
    {g h : NCPoly F n} (hdisj : Disjoint (ncVarSupport g) (ncVarSupport h))
    (w : List (Fin n)) :
    w ∈ ncMonSupport (g * h) ↔
      ∃ u ∈ ncMonSupport g, ∃ v ∈ ncMonSupport h, w = u ++ v := by
  constructor
  · intro hw; rw [mem_ncMonSupport_iff, ncCoeff_mul] at hw
    have hex : ∃ k : Fin (w.length + 1),
        ncCoeff (w.take k.val) g * ncCoeff (w.drop k.val) h ≠ 0 := by
      by_contra hall
      exact hw (Finset.sum_eq_zero fun k _ => by by_contra hne; exact hall ⟨k, hne⟩)
    rcases hex with ⟨k, hk⟩
    exact ⟨w.take k.val, (mem_ncMonSupport_iff _ g).mpr fun hz => hk (by rw [hz, zero_mul]),
      w.drop k.val, (mem_ncMonSupport_iff _ h).mpr fun hz => hk (by rw [hz, mul_zero]),
      (List.take_append_drop k.val w).symm⟩
  · rintro ⟨u, hu, v, hv, rfl⟩
    rw [mem_ncMonSupport_iff, lemma2_3_varDisjoint_mul_coeff hdisj hu hv]
    exact mul_ne_zero ((mem_ncMonSupport_iff u g).mp hu) ((mem_ncMonSupport_iff v h).mp hv)

/-- **Lemma 2.3 (Variable Support Additivity):** For nonzero variable-disjoint `g, h` over a field,
`ncVarSupport (g * h) = ncVarSupport g ∪ ncVarSupport h`. -/
theorem lemma2_3_varDisjoint_varSupport {F : Type*} [Field F] {n : Nat}
    {g h : NCPoly F n} (hg : g ≠ 0) (hh : h ≠ 0)
    (hdisj : Disjoint (ncVarSupport g) (ncVarSupport h)) :
    ncVarSupport (g * h) = ncVarSupport g ∪ ncVarSupport h := by
  apply Finset.Subset.antisymm (ncVarSupport_mul_subset g h)
  intro i hi
  obtain ⟨u₀, hu₀⟩ := (ncMonSupport_nonempty_iff g).mpr hg
  obtain ⟨v₀, hv₀⟩ := (ncMonSupport_nonempty_iff h).mpr hh
  rw [Finset.mem_union, mem_ncVarSupport_iff, mem_ncVarSupport_iff] at hi
  rw [mem_ncVarSupport_iff]
  rcases hi with ⟨u, hu, hiu⟩ | ⟨v, hv, hiv⟩
  · exact ⟨u ++ v₀, (mem_ncMonSupport_iff _ _).mp
      ((lemma2_3_varDisjoint_monSupport hdisj _).mpr
        ⟨u, (mem_ncMonSupport_iff u g).mpr hu, v₀, hv₀, rfl⟩), List.mem_append_left v₀ hiu⟩
  · exact ⟨u₀ ++ v, (mem_ncMonSupport_iff _ _).mp
      ((lemma2_3_varDisjoint_monSupport hdisj _).mpr
        ⟨u₀, hu₀, v, (mem_ncMonSupport_iff v h).mpr hv, rfl⟩), List.mem_append_right u₀ hiv⟩

/-- Left partial derivative of a variable-disjoint product `g * h` at a max-degree monomial
`m ∈ mon(g)` recovers `(ncCoeff m g) • h`. -/
theorem leftDeriv_mul_of_varDisjoint_maxDeg {F : Type*} [Semiring F] {n : Nat}
    {g h : NCPoly F n} (hdisj : Disjoint (ncVarSupport g) (ncVarSupport h))
    {m : List (Fin n)} (hm_mem : m ∈ ncMonSupport g) (hm_deg : m.length = ncDeg g) :
    leftDeriv m (g * h) = ncCoeff m g • h := by
  apply ncCoeff_ext; intro w
  rw [ncCoeff_leftDeriv, ncCoeff_smul, ncCoeff_mul]
  have hmw_len : (m ++ w).length = m.length + w.length := List.length_append
  have hlt : m.length < (m ++ w).length + 1 := by omega
  rw [Finset.sum_eq_single ⟨m.length, hlt⟩]
  · simp
  · intro k _ hk
    have hkne : k.val ≠ m.length := fun heq => hk (Fin.ext heq)
    have hklt : k.val < (m ++ w).length + 1 := k.isLt
    by_cases hgt : m.length < k.val
    · have htake : ncDeg g < ((m ++ w).take k.val).length := by rw [List.length_take]; omega
      rw [ncCoeff_eq_zero_of_ncDeg_lt htake, zero_mul]
    · have hltm : k.val < m.length := by omega
      have hz : ncCoeff ((m ++ w).drop k.val) h = 0 := by
        by_contra hnz
        have hmem_drop : m[k.val] ∈ (m ++ w).drop k.val := by
          rw [List.mem_iff_getElem]
          exact ⟨0, by rw [List.length_drop]; omega, by simp [List.getElem_append_left hltm]⟩
        exact Finset.disjoint_left.mp hdisj
          ((mem_ncVarSupport_iff _ g).mpr ⟨m, (mem_ncMonSupport_iff m g).mp hm_mem, List.getElem_mem hltm⟩)
          ((mem_ncVarSupport_iff _ h).mpr ⟨_, hnz, hmem_drop⟩)
      rw [hz, mul_zero]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- Right partial derivative of a variable-disjoint product `g * h` at a max-degree monomial
`m ∈ mon(h)` recovers `(ncCoeff m h) • g`. -/
theorem rightDeriv_mul_of_varDisjoint_maxDeg {F : Type*} [CommSemiring F] {n : Nat}
    {g h : NCPoly F n} (hdisj : Disjoint (ncVarSupport g) (ncVarSupport h))
    {m : List (Fin n)} (hm_mem : m ∈ ncMonSupport h) (hm_deg : m.length = ncDeg h) :
    rightDeriv m (g * h) = ncCoeff m h • g := by
  apply ncCoeff_ext; intro w
  rw [ncCoeff_rightDeriv, ncCoeff_smul, ncCoeff_mul]
  have hwm_len : (w ++ m).length = w.length + m.length := List.length_append
  have hlt : w.length < (w ++ m).length + 1 := by omega
  rw [Finset.sum_eq_single ⟨w.length, hlt⟩]
  · simp [mul_comm]
  · intro k _ hk
    have hkne : k.val ≠ w.length := fun heq => hk (Fin.ext heq)
    have hklt : k.val < (w ++ m).length + 1 := k.isLt
    by_cases hltw : k.val < w.length
    · have hdrop : ncDeg h < ((w ++ m).drop k.val).length := by rw [List.length_drop]; omega
      rw [ncCoeff_eq_zero_of_ncDeg_lt hdrop, mul_zero]
    · have hpos : 0 < m.length := by omega
      have hz : ncCoeff ((w ++ m).take k.val) g = 0 := by
        by_contra hnz
        have hmem_take : m[0] ∈ (w ++ m).take k.val := by
          rw [List.mem_iff_getElem]
          exact ⟨w.length, by rw [List.length_take]; omega, by
            simp [List.getElem_append_right (le_refl w.length)]⟩
        exact Finset.disjoint_left.mp hdisj
          ((mem_ncVarSupport_iff _ g).mpr ⟨_, hnz, hmem_take⟩)
          ((mem_ncVarSupport_iff _ h).mpr ⟨m, (mem_ncMonSupport_iff m h).mp hm_mem, List.getElem_mem hpos⟩)
      rw [hz, zero_mul]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- If every variable of `m` is disjoint from `ncVarSupport g`, then `∂^r_m (g * h) = g * ∂^r_m h`. -/
theorem rightDeriv_mul_of_disjoint_left {F : Type*} [Semiring F] {n : Nat}
    (g h : NCPoly F n) {m : List (Fin n)} (hm : ∀ x ∈ m, x ∉ ncVarSupport g) :
    rightDeriv m (g * h) = g * rightDeriv m h := by
  apply ncCoeff_ext; intro w
  rw [ncCoeff_rightDeriv, ncCoeff_mul, ncCoeff_mul]
  have hwm_len : (w ++ m).length = w.length + m.length := List.length_append
  have hsplit : ∀ k : Fin ((w ++ m).length + 1),
      ncCoeff ((w ++ m).take k.val) g * ncCoeff ((w ++ m).drop k.val) h =
        if k.val ≤ w.length then
          ncCoeff (w.take k.val) g * ncCoeff (w.drop k.val ++ m) h
        else 0 := by
    intro k
    split_ifs with hle
    · rw [List.take_append_of_le_length hle, List.drop_append_of_le_length hle]
    · have hklt : k.val < (w ++ m).length + 1 := k.isLt
      have hpos : 0 < m.length := by omega
      have hz : ncCoeff ((w ++ m).take k.val) g = 0 := by
        by_contra hnz
        have hmem_take : m[0] ∈ (w ++ m).take k.val := by
          rw [List.mem_iff_getElem]
          exact ⟨w.length, by rw [List.length_take]; omega, by
            simp [List.getElem_append_right (le_refl w.length)]⟩
        exact hm m[0] (List.getElem_mem hpos) ((mem_ncVarSupport_iff _ g).mpr ⟨_, hnz, hmem_take⟩)
      rw [hz, zero_mul]
  simp_rw [hsplit]
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_nbij' (fun k : Fin (w.length + 1) => ⟨k.val, by omega⟩)
    (fun k => if h : k.val ≤ w.length then ⟨k.val, by omega⟩ else ⟨0, by omega⟩)
    (fun k _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ k.isLt⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun k _ => by simp [Nat.le_of_lt_succ k.isLt])
    (fun k hk => by have hle : k.val ≤ w.length := (Finset.mem_filter.mp hk).2; simp [hle])
    (fun k _ => by simp)

/-- **Lemma 2.4 (AJR '15, Chain Property of Variable-Disjoint Splits):**
If `f = g * h = u * v` (`f ≠ 0`) are two variable-disjoint factorizations of `f`, then either
`Var(g) ⊆ Var(u) ∧ Var(v) ⊆ Var(h)` or `Var(u) ⊆ Var(g) ∧ Var(h) ⊆ Var(v)`. -/
theorem lemma2_4_varDisjoint_chain {F : Type*} [Field F] {n : Nat}
    {f g h u v : NCPoly F n} (hf : f ≠ 0)
    (hgh : f = g * h) (huv : f = u * v)
    (hdisj_gh : Disjoint (ncVarSupport g) (ncVarSupport h))
    (hdisj_uv : Disjoint (ncVarSupport u) (ncVarSupport v)) :
    (ncVarSupport g ⊆ ncVarSupport u ∧ ncVarSupport v ⊆ ncVarSupport h) ∨
    (ncVarSupport u ⊆ ncVarSupport g ∧ ncVarSupport h ⊆ ncVarSupport v) := by
  have hg : g ≠ 0 := fun h0 => hf (by rw [hgh, h0, zero_mul])
  have hh : h ≠ 0 := fun h0 => hf (by rw [hgh, h0, mul_zero])
  have hu : u ≠ 0 := fun h0 => hf (by rw [huv, h0, zero_mul])
  have hv : v ≠ 0 := fun h0 => hf (by rw [huv, h0, mul_zero])
  have hvar_gh : ncVarSupport f = ncVarSupport g ∪ ncVarSupport h :=
    hgh ▸ lemma2_3_varDisjoint_varSupport hg hh hdisj_gh
  have hvar_uv : ncVarSupport f = ncVarSupport u ∪ ncVarSupport v :=
    huv ▸ lemma2_3_varDisjoint_varSupport hu hv hdisj_uv
  by_cases hsub : ncVarSupport g ⊆ ncVarSupport u
  · left
    refine ⟨hsub, fun x hx => ?_⟩
    have hxf : x ∈ ncVarSupport g ∪ ncVarSupport h := by
      rw [← hvar_gh, hvar_uv]; exact Finset.mem_union_right _ hx
    exact (Finset.mem_union.mp hxf).resolve_left fun hxg =>
      Finset.disjoint_right.mp hdisj_uv hx (hsub hxg)
  · right
    obtain ⟨x, hxg, hxu⟩ := Finset.not_subset.mp hsub
    have hu_sub_g : ncVarSupport u ⊆ ncVarSupport g := by
      intro y hyu; by_contra hyg
      have hyh : y ∈ ncVarSupport h := by
        have hyf : y ∈ ncVarSupport g ∪ ncVarSupport h := by
          rw [← hvar_gh, hvar_uv]; exact Finset.mem_union_left _ hyu
        exact (Finset.mem_union.mp hyf).resolve_left hyg
      obtain ⟨wg, hwg, hxwg⟩ := (mem_ncVarSupport_iff x g).mp hxg
      obtain ⟨wh, hwh, hywh⟩ := (mem_ncVarSupport_iff y h).mp hyh
      have hmem_f : wg ++ wh ∈ ncMonSupport (u * v) := by
        rw [← huv, hgh]
        exact (lemma2_3_varDisjoint_monSupport hdisj_gh _).mpr
          ⟨wg, (mem_ncMonSupport_iff wg g).mpr hwg, wh, (mem_ncMonSupport_iff wh h).mpr hwh, rfl⟩
      rcases (lemma2_3_varDisjoint_monSupport hdisj_uv _).mp hmem_f with ⟨wu, hwu, wv, hwv, hsplit⟩
      have hy_in_wu : y ∈ wu :=
        (List.mem_append.mp (hsplit ▸ List.mem_append_right wg hywh)).resolve_right fun hy_v =>
          Finset.disjoint_left.mp hdisj_uv hyu
            ((mem_ncVarSupport_iff y v).mpr ⟨wv, (mem_ncMonSupport_iff wv v).mp hwv, hy_v⟩)
      obtain ⟨ix, hix_lt, hix_eq⟩ := List.mem_iff_getElem.mp hxwg
      obtain ⟨iy, hiy_lt, hiy_eq⟩ := List.mem_iff_getElem.mp hy_in_wu
      have hwu_le_wg : wu.length ≤ wg.length := by
        by_contra hlt
        have hx_lt_wu : ix < wu.length := by omega
        have hget : (wg ++ wh)[ix]'(by simp; omega) = (wu ++ wv)[ix]'(by simp; omega) := by
          simp [hsplit]
        rw [List.getElem_append_left hix_lt, List.getElem_append_left hx_lt_wu, hix_eq] at hget
        exact hxu ((mem_ncVarSupport_iff x u).mpr
          ⟨wu, (mem_ncMonSupport_iff wu u).mp hwu, hget ▸ List.getElem_mem hx_lt_wu⟩)
      have hiy_lt_wg : iy < wg.length := by omega
      have hgety : (wg ++ wh)[iy]'(by simp; omega) = (wu ++ wv)[iy]'(by simp; omega) := by
        simp [hsplit]
      rw [List.getElem_append_left hiy_lt_wg, List.getElem_append_left hiy_lt, hiy_eq] at hgety
      exact hyg ((mem_ncVarSupport_iff y g).mpr ⟨wg, hwg, hgety ▸ List.getElem_mem hiy_lt_wg⟩)
    refine ⟨hu_sub_g, fun z hz => ?_⟩
    have hzf : z ∈ ncVarSupport u ∪ ncVarSupport v := by
      rw [← hvar_uv, hvar_gh]; exact Finset.mem_union_right _ hz
    exact (Finset.mem_union.mp hzf).resolve_left fun hzu =>
      Finset.disjoint_right.mp hdisj_gh hz (hu_sub_g hzu)

/-- **Lemma 2.5 (AJR '15, `[AJR15-E1]` Repaired with Explicit `hf : f ≠ 0`):**
If `f ≠ 0` has two variable-disjoint factorizations `f = g * h = u * v` with `Var(g) = Var(u)`,
then `g = α • u` and `h = β • v` for nonzero scalars `α, β : F` with `α * β = 1`. -/
theorem lemma2_5_varDisjoint_unique_split {F : Type*} [Field F] {n : Nat}
    {f g h u v : NCPoly F n} (hf : f ≠ 0)
    (hgh : f = g * h) (huv : f = u * v)
    (hdisj_gh : Disjoint (ncVarSupport g) (ncVarSupport h))
    (hdisj_uv : Disjoint (ncVarSupport u) (ncVarSupport v))
    (hvar_eq : ncVarSupport g = ncVarSupport u) :
    ∃ α β : F, α ≠ 0 ∧ β ≠ 0 ∧ α * β = 1 ∧ g = α • u ∧ h = β • v := by
  have hg : g ≠ 0 := fun h0 => hf (by rw [hgh, h0, zero_mul])
  have hh : h ≠ 0 := fun h0 => hf (by rw [hgh, h0, mul_zero])
  have hu : u ≠ 0 := fun h0 => hf (by rw [huv, h0, zero_mul])
  have hv : v ≠ 0 := fun h0 => hf (by rw [huv, h0, mul_zero])
  have hvar_hv : ncVarSupport h = ncVarSupport v := by
    have h1 := lemma2_3_varDisjoint_varSupport hg hh hdisj_gh
    have h2 := lemma2_3_varDisjoint_varSupport hu hv hdisj_uv
    rw [← hgh, huv] at h1; rw [h1] at h2
    ext x; constructor
    · intro hxh
      exact (Finset.mem_union.mp (h2 ▸ Finset.mem_union_right _ hxh)).resolve_left fun hxu =>
        Finset.disjoint_right.mp hdisj_gh hxh (hvar_eq ▸ hxu)
    · intro hxv
      exact (Finset.mem_union.mp (h2.symm ▸ Finset.mem_union_right _ hxv)).resolve_left fun hxg =>
        Finset.disjoint_right.mp hdisj_uv hxv (hvar_eq ▸ hxg)
  have hmon_sub : ∀ {a b c d : NCPoly F n}, a * b = c * d → b ≠ 0 →
      Disjoint (ncVarSupport a) (ncVarSupport b) → Disjoint (ncVarSupport c) (ncVarSupport d) →
      ncVarSupport a = ncVarSupport c → ncVarSupport b = ncVarSupport d →
      ncMonSupport a ⊆ ncMonSupport c := by
    intro a b c d habcd hb hda hdc hac hbd m hm
    obtain ⟨w₀, hw₀⟩ := (ncMonSupport_nonempty_iff b).mpr hb
    have hmem : m ++ w₀ ∈ ncMonSupport (c * d) :=
      habcd ▸ (lemma2_3_varDisjoint_monSupport hda _).mpr ⟨m, hm, w₀, hw₀, rfl⟩
    rcases (lemma2_3_varDisjoint_monSupport hdc _).mp hmem with ⟨m', hm', w', hw', hsplit⟩
    exact (disjoint_alphabet_append_eq hda
      (fun x hx => (mem_ncVarSupport_iff x a).mpr ⟨m, (mem_ncMonSupport_iff m a).mp hm, hx⟩)
      (fun x hx => hac.symm ▸ (mem_ncVarSupport_iff x c).mpr ⟨m', (mem_ncMonSupport_iff m' c).mp hm', hx⟩)
      (fun x hx => (mem_ncVarSupport_iff x b).mpr ⟨w₀, (mem_ncMonSupport_iff w₀ b).mp hw₀, hx⟩)
      (fun x hx => hbd.symm ▸ (mem_ncVarSupport_iff x d).mpr ⟨w', (mem_ncMonSupport_iff w' d).mp hw', hx⟩)
      hsplit).1 ▸ hm'
  have hmon_gu : ncMonSupport g = ncMonSupport u :=
    Finset.Subset.antisymm (hmon_sub (hgh.symm.trans huv) hh hdisj_gh hdisj_uv hvar_eq hvar_hv)
      (hmon_sub (huv.symm.trans hgh) hv hdisj_uv hdisj_gh hvar_eq.symm hvar_hv.symm)
  have hdeg_gu : ncDeg g = ncDeg u := by simp [ncDeg, hmon_gu]
  obtain ⟨m, hm_g, hm_deg⟩ := exists_max_deg_word hg
  have hm_u : m ∈ ncMonSupport u := hmon_gu ▸ hm_g
  have hderiv_l : ncCoeff m g • h = ncCoeff m u • v := by
    have h1 := leftDeriv_mul_of_varDisjoint_maxDeg hdisj_gh hm_g hm_deg
    have h2 := leftDeriv_mul_of_varDisjoint_maxDeg hdisj_uv hm_u (hdeg_gu ▸ hm_deg)
    rw [← hgh] at h1; rw [← huv] at h2; rw [← h1, h2]
  have hcg : ncCoeff m g ≠ 0 := (mem_ncMonSupport_iff m g).mp hm_g
  have hcu : ncCoeff m u ≠ 0 := (mem_ncMonSupport_iff m u).mp hm_u
  let β : F := (ncCoeff m g)⁻¹ * ncCoeff m u
  let α : F := (ncCoeff m u)⁻¹ * ncCoeff m g
  have hβ_ne : β ≠ 0 := mul_ne_zero (inv_ne_zero hcg) hcu
  have hα_ne : α ≠ 0 := mul_ne_zero (inv_ne_zero hcu) hcg
  have hαβ : α * β = 1 := by simp only [α, β]; field_simp
  have hh_eq : h = β • v := by
    have := congrArg ((ncCoeff m g)⁻¹ • ·) hderiv_l
    simpa [smul_smul, inv_mul_cancel₀ hcg, β] using this
  have hg_eq : g = α • u := by
    have hsub : (g - α • u) * (β • v) = 0 := by
      calc (g - α • u) * (β • v)
          = g * (β • v) - (α • u) * (β • v) := sub_mul _ _ _
        _ = g * h - (α * β) • (u * v) := by
            congr 1
            · rw [← hh_eq]
            · rw [smul_mul_assoc, mul_smul_comm, smul_smul]
        _ = f - (1 : F) • f := by rw [← hgh, ← huv, hαβ]
        _ = 0 := by simp
    by_contra hne
    exact ncPoly_mul_ne_zero (sub_ne_zero.mpr hne)
      (fun hbv => hv (by
        have := congrArg (β⁻¹ • ·) hbv
        simpa [smul_smul, inv_mul_cancel₀ hβ_ne] using this)) hsub
  exact ⟨α, β, hα_ne, hβ_ne, hαβ, hg_eq, hh_eq⟩

/-- **`[AJR15-E1]` Counterexample Witness (`lemma2_5_e1_zero_counterexample`):**
Without `f ≠ 0`, `Lemma 2.5` fails over every field `F`: `g = x_0, h = 0` and `u = x_0^2 + x_0, v = 0`
satisfy `g * h = 0 = u * v`, `Var(g) = Var(u) = {x_0}`, and disjointness, yet `g ≠ α • u` for all `α`. -/
theorem lemma2_5_e1_zero_counterexample (F : Type*) [Field F] :
    let x : NCPoly F 1 := ncVar F ⟨0, by omega⟩
    let g : NCPoly F 1 := x
    let u : NCPoly F 1 := x * x + x
    g * (0 : NCPoly F 1) = 0 ∧ u * (0 : NCPoly F 1) = 0 ∧
    Disjoint (ncVarSupport g) (ncVarSupport (0 : NCPoly F 1)) ∧
    Disjoint (ncVarSupport u) (ncVarSupport (0 : NCPoly F 1)) ∧
    ncVarSupport g = ncVarSupport u ∧ ∀ α : F, g ≠ α • u := by
  intro x g u
  have hx2 : x * x = ncMonomial [⟨0, by omega⟩, ⟨0, by omega⟩] (1 : F) := by
    simp [x, ncVar, ncMonomial_mul_ncMonomial]
  have hu_eq : u = ncMonomial [⟨0, by omega⟩, ⟨0, by omega⟩] (1 : F) + ncVar F ⟨0, by omega⟩ := by
    show x * x + x = _; rw [hx2]
  have hvar_g : ncVarSupport g = {⟨0, by omega⟩} := by
    ext i; rw [mem_ncVarSupport_iff, Finset.mem_singleton]
    exact ⟨fun _ => Fin.eq_zero i, by rintro rfl; exact ⟨[⟨0, by omega⟩], by simp [g, x], by simp⟩⟩
  have hvar_u : ncVarSupport u = {⟨0, by omega⟩} := by
    ext i; rw [mem_ncVarSupport_iff, Finset.mem_singleton]
    refine ⟨fun _ => Fin.eq_zero i, ?_⟩
    rintro rfl; refine ⟨[⟨0, by omega⟩], ?_, by simp⟩
    rw [hu_eq]; simp
  refine ⟨mul_zero g, mul_zero u, by simp, by simp, hvar_g.trans hvar_u.symm, fun α heq => ?_⟩
  have h1 := congrArg (ncCoeff [⟨0, by omega⟩, ⟨0, by omega⟩]) heq
  have h2 := congrArg (ncCoeff [⟨0, by omega⟩]) heq
  rw [hu_eq] at h1 h2
  simp only [g, x, ncCoeff_smul, ncCoeff_add, ncCoeff_ncMonomial, ncCoeff_ncVar] at h1 h2
  norm_num at h1 h2
  rw [← h1] at h2; exact one_ne_zero h2

/-- Valid variable-disjoint irreducible factorization of `f`: `f = c • fs.prod` with `c ≠ 0`,
every `g ∈ fs` variable-disjoint irreducible, and pairwise disjoint variable supports. -/
def IsVarDisjointIrredFactorList {F : Type*} [Semiring F] {n : Nat}
    (f : NCPoly F n) (c : F) (fs : List (NCPoly F n)) : Prop :=
  c ≠ 0 ∧ f = c • fs.prod ∧ (∀ g ∈ fs, IsVarDisjointIrreducible g) ∧
  fs.Pairwise (fun a b => Disjoint (ncVarSupport a) (ncVarSupport b))

/-- Every factor in a pairwise variable-disjoint list has variable support disjoint from the tail
product. -/
theorem disjoint_varSupport_listProd_of_pairwise {F : Type*} [Semiring F] {n : Nat}
    {a : NCPoly F n} {tl : List (NCPoly F n)}
    (h : ∀ b ∈ tl, Disjoint (ncVarSupport a) (ncVarSupport b)) :
    Disjoint (ncVarSupport a) (ncVarSupport tl.prod) := by
  rw [Finset.disjoint_left]; intro i hia hitl
  obtain ⟨b, hb, hib⟩ := ncVarSupport_listProd_subset tl i hitl
  exact Finset.disjoint_left.mp (h b hb) hia hib

/-- In a pairwise variable-disjoint list of nonzero polynomials over a field, each factor's
variable support is contained in the variable support of the list product. -/
theorem varSupport_subset_listProd_of_pairwise {F : Type*} [Field F] {n : Nat}
    (L : List (NCPoly F n)) (hne : ∀ x ∈ L, x ≠ 0)
    (hpw : L.Pairwise (fun x y => Disjoint (ncVarSupport x) (ncVarSupport y))) :
    ∀ x ∈ L, ncVarSupport x ⊆ ncVarSupport L.prod := by
  induction L with
  | nil => intro x hx; simp at hx
  | cons u tl ih =>
    intro x hx
    have hu_ne : u ≠ 0 := hne u List.mem_cons_self
    have htl_ne : tl.prod ≠ 0 :=
      (ncPoly_listProd_ne_zero_and_deg tl (fun y hy => hne y (List.mem_cons_of_mem u hy))).1
    have hd_u := disjoint_varSupport_listProd_of_pairwise (List.pairwise_cons.mp hpw).1
    rw [List.prod_cons, lemma2_3_varDisjoint_varSupport hu_ne htl_ne hd_u]
    rcases List.mem_cons.mp hx with rfl | hxtl
    · exact Finset.subset_union_left
    · exact Finset.Subset.trans
        (ih (fun y hy => hne y (List.mem_cons_of_mem u hy)) (List.pairwise_cons.mp hpw).2 x hxtl)
        Finset.subset_union_right

/-- **Theorem 2.6 (Existence, `[AJR15-E1]` including `d = 0` base case):**
Every nonzero `f : NCPoly F n` admits a variable-disjoint irreducible factorization `(c, fs)`. -/
theorem theorem2_6_exists_varDisjoint_factorization {F : Type*} [Field F] {n : Nat} :
    ∀ (d : Nat) (f : NCPoly F n), f ≠ 0 → ncDeg f = d →
      ∃ (c : F) (fs : List (NCPoly F n)), IsVarDisjointIrredFactorList f c fs := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro f hf hdeg
    rcases Nat.eq_zero_or_pos d with rfl | hpos
    · obtain ⟨c, hc, rfl⟩ := (ncDeg_eq_zero_iff hf).mp hdeg
      refine ⟨c, [], hc, ?_, by simp, List.Pairwise.nil⟩
      apply ncCoeff_ext; intro w; simp
    · by_cases hirr : IsVarDisjointIrreducible f
      · exact ⟨1, [f], one_ne_zero, by simp, by simp [hirr], by simp⟩
      · have hex : ∃ g h : NCPoly F n, IsVarDisjointFactorization f g h := by
          by_contra hall
          exact hirr ⟨by omega, fun g h hfac => hall ⟨g, h, hfac⟩⟩
        rcases hex with ⟨g, h, ⟨hfgh, hg_pos, hh_pos⟩, hdisj⟩
        have hg_ne : g ≠ 0 := fun h0 => by subst h0; simp at hg_pos
        have hh_ne : h ≠ 0 := fun h0 => by subst h0; simp at hh_pos
        have hsum : ncDeg g + ncDeg h = d := by rw [← ncDeg_mul hg_ne hh_ne, ← hfgh, hdeg]
        obtain ⟨c₁, fs₁, hc₁, hg_eq, hirr₁, hpw₁⟩ := ih (ncDeg g) (by omega) g hg_ne rfl
        obtain ⟨c₂, fs₂, hc₂, hh_eq, hirr₂, hpw₂⟩ := ih (ncDeg h) (by omega) h hh_ne rfl
        refine ⟨c₁ * c₂, fs₁ ++ fs₂, mul_ne_zero hc₁ hc₂, ?_, ?_, ?_⟩
        · rw [hfgh, hg_eq, hh_eq, List.prod_append, smul_mul_assoc, mul_smul_comm, smul_smul]
        · intro q hq
          rcases List.mem_append.mp hq with hq1 | hq2
          · exact hirr₁ q hq1
          · exact hirr₂ q hq2
        · rw [List.pairwise_append]
          refine ⟨hpw₁, hpw₂, fun a ha b hb => hdisj.mono ?_ ?_⟩
          · rw [hg_eq, ncVarSupport_smul hc₁]
            exact varSupport_subset_listProd_of_pairwise fs₁
              (fun x hx h0 => by have := (hirr₁ x hx).1; rw [h0] at this; simp at this) hpw₁ a ha
          · rw [hh_eq, ncVarSupport_smul hc₂]
            exact varSupport_subset_listProd_of_pairwise fs₂
              (fun x hx h0 => by have := (hirr₂ x hx).1; rw [h0] at this; simp at this) hpw₂ b hb

/-- Leftmost variable-disjoint irreducible factor has unique variable support. -/
theorem leftmost_varDisjoint_irred_same_varSupport {F : Type*} [Field F] {n : Nat}
    {f g₁ H₁ g₂ H₂ : NCPoly F n} (hf : f ≠ 0)
    (h1 : f = g₁ * H₁) (h2 : f = g₂ * H₂)
    (hd1 : Disjoint (ncVarSupport g₁) (ncVarSupport H₁))
    (hd2 : Disjoint (ncVarSupport g₂) (ncVarSupport H₂))
    (hirr1 : IsVarDisjointIrreducible g₁) (hirr2 : IsVarDisjointIrreducible g₂) :
    ncVarSupport g₁ = ncVarSupport g₂ := by
  have step : ∀ {a A b B : NCPoly F n},
      f = a * A → f = b * B →
      Disjoint (ncVarSupport a) (ncVarSupport A) → Disjoint (ncVarSupport b) (ncVarSupport B) →
      IsVarDisjointIrreducible a → IsVarDisjointIrreducible b →
      ncVarSupport a ⊆ ncVarSupport b → ncVarSupport B ⊆ ncVarSupport A →
      ncVarSupport a = ncVarSupport b := by
    intro a A b B haA hbB hda hdb hirra hirrb hsub_ab hsub_BA
    by_contra hne
    have hB_ne : B ≠ 0 := fun h0 => hf (by rw [hbB, h0, mul_zero])
    have ha_ne : a ≠ 0 := fun h0 => hf (by rw [haA, h0, zero_mul])
    obtain ⟨m, hm_mem, hm_deg⟩ := exists_max_deg_word hB_ne
    have hm_disj : ∀ x ∈ m, x ∉ ncVarSupport a := fun x hxm =>
      Finset.disjoint_right.mp hda (hsub_BA ((mem_ncVarSupport_iff x B).mpr
        ⟨m, (mem_ncMonSupport_iff m B).mp hm_mem, hxm⟩))
    have hder : ncCoeff m B • b = a * rightDeriv m A := by
      have hL := rightDeriv_mul_of_varDisjoint_maxDeg hdb hm_mem hm_deg
      have hR := rightDeriv_mul_of_disjoint_left a A hm_disj
      rw [← hbB] at hL; rw [← haA] at hR; rw [← hL, hR]
    have hcm : ncCoeff m B ≠ 0 := (mem_ncMonSupport_iff m B).mp hm_mem
    let q : NCPoly F n := (ncCoeff m B)⁻¹ • rightDeriv m A
    have hb_eq : b = a * q := by
      have := congrArg ((ncCoeff m B)⁻¹ • ·) hder
      simpa [q, smul_smul, inv_mul_cancel₀ hcm, mul_smul_comm] using this
    have hdisj_aq : Disjoint (ncVarSupport a) (ncVarSupport q) :=
      Finset.disjoint_of_subset_right
        (by rw [ncVarSupport_smul (inv_ne_zero hcm)]; exact ncVarSupport_rightDeriv_subset m A) hda
    have hq_ne : q ≠ 0 := fun h0 => by
      have := hirrb.1; rw [hb_eq, h0, mul_zero] at this; simp at this
    have hq_pos : 0 < ncDeg q := by
      by_contra hq0
      have hqv : ncVarSupport q = ∅ := (ncVarSupport_eq_empty_iff q).mpr (by omega)
      have hvb : ncVarSupport b = ncVarSupport a := by
        rw [hb_eq, lemma2_3_varDisjoint_varSupport ha_ne hq_ne hdisj_aq, hqv, Finset.union_empty]
      exact hne hvb.symm
    exact hirrb.2 a q ⟨⟨hb_eq, hirra.1, hq_pos⟩, hdisj_aq⟩
  rcases lemma2_4_varDisjoint_chain hf h1 h2 hd1 hd2 with ⟨h12, h21⟩ | ⟨h21, h12⟩
  · exact step h1 h2 hd1 hd2 hirr1 hirr2 h12 h21
  · exact (step h2 h1 hd2 hd1 hirr2 hirr1 h21 h12).symm

/-- **Theorem 2.6 (Uniqueness up to Nonzero Scalars, `[AJR15-E1]`):**
For every nonzero `f : NCPoly F n`, any two variable-disjoint irreducible factorizations
`(c₁, fs₁)` and `(c₂, fs₂)` have identical length and proportional factors in order. -/
theorem theorem2_6_unique_varDisjoint_factorization {F : Type*} [Field F] {n : Nat} :
    ∀ (fs₁ fs₂ : List (NCPoly F n)) (f : NCPoly F n) (c₁ c₂ : F),
      f ≠ 0 →
      IsVarDisjointIrredFactorList f c₁ fs₁ →
      IsVarDisjointIrredFactorList f c₂ fs₂ →
      ∃ hlen : fs₁.length = fs₂.length,
        ∀ (i : Nat) (hi : i < fs₁.length),
          ∃ α : F, α ≠ 0 ∧ fs₁[i] = α • fs₂[i]'(hlen ▸ hi) := by
  have hnil_contra : ∀ {f : NCPoly F n} {c₁ c₂ : F} {b : NCPoly F n} {tl : List (NCPoly F n)},
      IsVarDisjointIrredFactorList f c₁ [] → IsVarDisjointIrredFactorList f c₂ (b :: tl) → False := by
    intro f c₁ c₂ b tl ⟨hc₁, hf₁, _, _⟩ ⟨hc₂, hf₂, hirr, _⟩
    have hdeg0 : ncDeg f = 0 := by rw [hf₁, ncDeg_smul hc₁, List.prod_nil, ncPoly_one_eq_ncConst]; simp
    have hdeg2 := (ncPoly_listProd_ne_zero_and_deg (b :: tl) fun g hg h0 => by
      have := (hirr g hg).1; rw [h0] at this; simp at this).2
    rw [hf₂, ncDeg_smul hc₂, hdeg2] at hdeg0
    have := (hirr b List.mem_cons_self).1; simp at hdeg0; omega
  intro fs₁
  induction fs₁ with
  | nil =>
    intro fs₂ f c₁ c₂ _ h1 h2
    cases fs₂ with
    | nil => exact ⟨rfl, fun i hi => by simp at hi⟩
    | cons b tl₂ => exact (hnil_contra h1 h2).elim
  | cons a tl₁ ih =>
    intro fs₂ f c₁ c₂ hf h1_fl h2_fl
    cases fs₂ with
    | nil => exact (hnil_contra h2_fl h1_fl).elim
    | cons b tl₂ =>
      rcases h1_fl with ⟨hc₁, hf₁, hirr₁, hpw₁⟩
      rcases h2_fl with ⟨hc₂, hf₂, hirr₂, hpw₂⟩
      have h1 : f = a * (c₁ • tl₁.prod) := by rw [hf₁, List.prod_cons, mul_smul_comm]
      have h2 : f = b * (c₂ • tl₂.prod) := by rw [hf₂, List.prod_cons, mul_smul_comm]
      have hd1 : Disjoint (ncVarSupport a) (ncVarSupport (c₁ • tl₁.prod)) := by
        rw [ncVarSupport_smul hc₁]
        exact disjoint_varSupport_listProd_of_pairwise (List.pairwise_cons.mp hpw₁).1
      have hd2 : Disjoint (ncVarSupport b) (ncVarSupport (c₂ • tl₂.prod)) := by
        rw [ncVarSupport_smul hc₂]
        exact disjoint_varSupport_listProd_of_pairwise (List.pairwise_cons.mp hpw₂).1
      have hvar_eq := leftmost_varDisjoint_irred_same_varSupport hf h1 h2 hd1 hd2
        (hirr₁ a List.mem_cons_self) (hirr₂ b List.mem_cons_self)
      obtain ⟨α, β, hα_ne, hβ_ne, _, ha_eq, htail_eq⟩ :=
        lemma2_5_varDisjoint_unique_split hf h1 h2 hd1 hd2 hvar_eq
      have hrem_ne : c₁ • tl₁.prod ≠ 0 := fun h0 => hf (by rw [h1, h0, mul_zero])
      obtain ⟨hlen, hprop⟩ := ih tl₂ (c₁ • tl₁.prod) c₁ (β * c₂) hrem_ne
        ⟨hc₁, rfl, fun g hg => hirr₁ g (List.mem_cons_of_mem a hg), (List.pairwise_cons.mp hpw₁).2⟩
        ⟨mul_ne_zero hβ_ne hc₂, by rw [htail_eq, smul_smul],
          fun g hg => hirr₂ g (List.mem_cons_of_mem b hg), (List.pairwise_cons.mp hpw₂).2⟩
      refine ⟨by simp [hlen], fun i hi => ?_⟩
      cases i with
      | zero => exact ⟨α, hα_ne, by simpa using ha_eq⟩
      | succ j => simpa using hprop j (Nat.lt_of_succ_lt_succ hi)

/-- Over any field `F`, `x_a * x_b + 1` (`a ≠ b`) is irreducible in `NCPoly F 2`. -/
theorem ncPoly_xy_add_one_irreducible (F : Type*) [Field F] (a b : Fin 2) (hab : a ≠ b) :
    IsNCIrreducible (ncVar F a * ncVar F b + 1) := by
  set p : NCPoly F 2 := ncVar F a * ncVar F b + 1
  have hab_m : ncVar F a * ncVar F b = ncMonomial [a, b] (1 : F) := by
    simp [ncVar, ncMonomial_mul_ncMonomial]
  have hcoeff : ∀ w : List (Fin 2),
      ncCoeff w p = (if w = [a, b] then (1 : F) else 0) + (if w = [] then 1 else 0) := by
    intro w; simp only [p, hab_m, ncCoeff_add, ncCoeff_ncMonomial, ncCoeff_one]
    by_cases hw : w = [a, b]
    · subst hw; simp
    · simp [hw, Ne.symm hw]
  have hdeg : ncDeg p = 2 := by
    apply le_antisymm
    · apply Finset.sup_le; intro w hw; rw [mem_ncMonSupport_iff, hcoeff] at hw
      by_cases h1 : w = [a, b]
      · subst h1; simp
      · by_cases h2 : w = []
        · subst h2; simp
        · simp [h1, h2] at hw
    · have hne : ncCoeff [a, b] p ≠ 0 := by rw [hcoeff]; simp
      simpa using length_le_ncDeg ((mem_ncMonSupport_iff [a, b] p).mpr hne)
  refine ⟨by omega, fun g h ⟨hgh, hg_pos, hh_pos⟩ => ?_⟩
  have hg_ne : g ≠ 0 := fun h0 => by subst h0; simp at hg_pos
  have hh_ne : h ≠ 0 := fun h0 => by subst h0; simp at hh_pos
  have hsum := ncDeg_mul hg_ne hh_ne; rw [← hgh, hdeg] at hsum
  have hg1 : ncDeg g = 1 := by omega
  have hh1 : ncDeg h = 1 := by omega
  have hconst_ne : ncCoeff [] g * ncCoeff [] h ≠ 0 := by
    have : ncCoeff [] p = ncCoeff [] g * ncCoeff [] h := by rw [hgh, ncCoeff_mul]; simp
    rw [← this, hcoeff]; simp
  have hh0 : ncCoeff [] h ≠ 0 := fun hz => hconst_ne (by rw [hz, mul_zero])
  have hga : ncCoeff [a] g ≠ 0 := by
    have hc : ncCoeff [a, b] p = ncCoeff [a] g * ncCoeff [b] h := by
      rw [hgh]; exact ncCoeff_mul_max_deg (u := [a]) (v := [b]) (by rw [hg1]; rfl) (by rw [hh1]; rfl)
    rw [hcoeff] at hc; simp only [↓reduceIte, List.cons_ne_nil, add_zero] at hc
    intro hz; rw [hz, zero_mul] at hc; exact one_ne_zero hc
  have hha : ncCoeff [a] h ≠ 0 := by
    have hca : ncCoeff [a] p = ncCoeff [] g * ncCoeff [a] h + ncCoeff [a] g * ncCoeff [] h := by
      rw [hgh, ncCoeff_mul]
      change (∑ k : Fin 2, ncCoeff ([a].take k.val) g * ncCoeff ([a].drop k.val) h) = _
      rw [Fin.sum_univ_two]; simp
    have hpa : ncCoeff [a] p = 0 := by rw [hcoeff]; simp
    intro hz; rw [hpa, hz, mul_zero, zero_add] at hca; exact mul_ne_zero hga hh0 hca.symm
  have haa : ncCoeff [a, a] p = ncCoeff [a] g * ncCoeff [a] h := by
    rw [hgh]; exact ncCoeff_mul_max_deg (u := [a]) (v := [a]) (by rw [hg1]; rfl) (by rw [hh1]; rfl)
  have hne_ab : ([a, a] : List (Fin 2)) ≠ [a, b] := fun heq => by
    injection heq with _ h2; injection h2 with hab'; exact hab hab'
  rw [hcoeff] at haa; simp [hne_ab] at haa
  exact haa.elim hga hha

/-- **Canonical Non-UFD Witness (`ncPoly_xyx_add_x_non_ufd`, AJR '15 §1–2):**
Over every field `F`, `f = x y x + x` has two distinct irreducible factorizations
`x (y x + 1) = (x y + 1) x`, yet is **variable-disjoint irreducible**. -/
theorem ncPoly_xyx_add_x_non_ufd (F : Type*) [Field F] :
    let x : NCPoly F 2 := ncVar F ⟨0, by omega⟩
    let y : NCPoly F 2 := ncVar F ⟨1, by omega⟩
    let f : NCPoly F 2 := x * y * x + x
    f = x * (y * x + 1) ∧ f = (x * y + 1) * x ∧
    IsNCIrreducible x ∧ IsNCIrreducible (y * x + 1) ∧ IsNCIrreducible (x * y + 1) ∧
    (∀ α : F, y * x + 1 ≠ α • (x * y + 1)) ∧ IsVarDisjointIrreducible f := by
  intro x y f
  have hxyx : x * y * x = ncMonomial [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩] (1 : F) := by
    simp [x, y, ncVar, ncMonomial_mul_ncMonomial]
  have hf_eq : f = ncMonomial [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩] 1 + ncVar F ⟨0, by omega⟩ := by
    show x * y * x + x = _; rw [hxyx]
  have hnonprop : ∀ α : F, y * x + 1 ≠ α • (x * y + 1) := fun α heq => by
    have hcoeff := congrArg (ncCoeff [⟨1, by omega⟩, ⟨0, by omega⟩]) heq
    have hyx : y * x = ncMonomial [⟨1, by omega⟩, ⟨0, by omega⟩] (1 : F) := by
      simp [x, y, ncVar, ncMonomial_mul_ncMonomial]
    have hxy : x * y = ncMonomial [⟨0, by omega⟩, ⟨1, by omega⟩] (1 : F) := by
      simp [x, y, ncVar, ncMonomial_mul_ncMonomial]
    rw [hyx, hxy] at hcoeff
    simp only [ncCoeff_smul, ncCoeff_add, ncCoeff_ncMonomial, ncCoeff_one] at hcoeff
    norm_num at hcoeff
  have hf_deg : 0 < ncDeg f := by
    have hne : ncCoeff [⟨0, by omega⟩] f ≠ 0 := by rw [hf_eq]; simp
    have hle : 1 ≤ ncDeg f := by simpa using length_le_ncDeg ((mem_ncMonSupport_iff [⟨0, by omega⟩] f).mpr hne)
    omega
  refine ⟨by simp only [f, mul_add, mul_one, mul_assoc], by simp only [f, add_mul, one_mul],
    isNCIrreducible_of_ncDeg_eq_one (ncDeg_ncVar ⟨0, by omega⟩),
    ncPoly_xy_add_one_irreducible F ⟨1, by omega⟩ ⟨0, by omega⟩ (fun h => by cases h),
    ncPoly_xy_add_one_irreducible F ⟨0, by omega⟩ ⟨1, by omega⟩ (fun h => by cases h),
    hnonprop, ⟨hf_deg, fun g h ⟨⟨hfgh, hg_pos, hh_pos⟩, hdisj⟩ => ?_⟩⟩
  have h010 : [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩] ∈ ncMonSupport (g * h) := by
    rw [← hfgh, mem_ncMonSupport_iff, hf_eq]; simp
  rcases (lemma2_3_varDisjoint_monSupport hdisj _).mp h010 with ⟨u, hu, v, hv, hsplit⟩
  have hne_g := (ncDeg_pos_iff_varSupport_nonempty g).mp hg_pos
  have hne_h := (ncDeg_pos_iff_varSupport_nonempty h).mp hh_pos
  have hlen : u.length + v.length = 3 := by
    simpa [List.length_append] using (congrArg List.length hsplit).symm
  have hall_in : ∀ (p : NCPoly F 2), [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩] ∈ ncMonSupport p →
      ∀ i : Fin 2, i ∈ ncVarSupport p := fun p hp i => by
    fin_cases i
    · exact (mem_ncVarSupport_iff _ p).mpr ⟨_, (mem_ncMonSupport_iff _ p).mp hp, by simp⟩
    · exact (mem_ncVarSupport_iff _ p).mpr ⟨_, (mem_ncMonSupport_iff _ p).mp hp, by simp⟩
  rcases Nat.lt_or_eq_of_le (by omega : u.length ≤ 3) with hlt | h3
  · rcases Nat.eq_zero_or_pos u.length with h0 | hpos
    · have hu0 : u = [] := List.eq_nil_of_length_eq_zero h0
      subst hu0; simp at hsplit; subst hsplit
      rcases hne_g with ⟨i, hi⟩; exact Finset.disjoint_left.mp hdisj hi (hall_in h hv i)
    · have h0g : (⟨0, by omega⟩ : Fin 2) ∈ ncVarSupport g := by
        have hget : u[0]'hpos = ⟨0, by omega⟩ := by
          have := congrArg (fun l => l[0]?) hsplit
          rw [List.getElem?_append_left hpos, List.getElem?_eq_getElem hpos] at this
          simpa using this.symm
        exact (mem_ncVarSupport_iff _ g).mpr
          ⟨u, (mem_ncMonSupport_iff u g).mp hu, hget ▸ List.getElem_mem hpos⟩
      have hu2 : u.length ≤ 2 := by omega
      have hvpos : 0 < v.length := by omega
      have h0h : (⟨0, by omega⟩ : Fin 2) ∈ ncVarSupport h := by
        have hget : v[v.length - 1]'(by omega) = ⟨0, by omega⟩ := by
          have := congrArg (fun l => l[2]?) hsplit
          rw [List.getElem?_append_right hu2] at this
          have hidx : 2 - u.length = v.length - 1 := by omega
          rw [hidx, List.getElem?_eq_getElem (Nat.sub_lt hvpos Nat.one_pos)] at this
          simpa using this.symm
        exact (mem_ncVarSupport_iff _ h).mpr
          ⟨v, (mem_ncMonSupport_iff v h).mp hv, hget ▸ List.getElem_mem (Nat.sub_lt hvpos Nat.one_pos)⟩
      exact Finset.disjoint_left.mp hdisj h0g h0h
  · have hv0 : v = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hv0; simp at hsplit; subst hsplit
    rcases hne_h with ⟨i, hi⟩; exact Finset.disjoint_left.mp hdisj (hall_in g hu i) hi

end VarDisjointUniqueFactorization

/-! ## Section 3: Multilinear Unique Factorization (`Lemma 3.1`, `[AJR15-E4]`) -/

section MultilinearFactorization

/-- A polynomial `f : NCPoly F n` is multilinear if every variable occurs at most once in every
nonzero monomial of `f`. -/
def IsMultilinearNCPoly {F : Type*} [Semiring F] {n : Nat} (f : NCPoly F n) : Prop :=
  ∀ w ∈ ncMonSupport f, w.Nodup

/-- **Lemma 3.1 (AJR '15, `[AJR15-E4]` Repaired via Prefix/Suffix Containment):**
Every factorization `f = g * h` of a multilinear polynomial `f` is automatically variable-disjoint,
including for inhomogeneous factors such as `g = x_1 + y z`. -/
theorem lemma3_1_multilinear_factor_varDisjoint {F : Type*} [Field F] {n : Nat}
    {f g h : NCPoly F n} (hml : IsMultilinearNCPoly f) (hf : f = g * h) :
    Disjoint (ncVarSupport g) (ncVarSupport h) := by
  rw [Finset.disjoint_left]; intro x hxg hxh
  classical
  let Sg := (ncMonSupport g).filter (fun w => x ∈ w)
  let Sh := (ncMonSupport h).filter (fun w => x ∈ w)
  have hSg_ne : Sg.Nonempty := by
    obtain ⟨w, hw, hxw⟩ := (mem_ncVarSupport_iff x g).mp hxg
    exact ⟨w, Finset.mem_filter.mpr ⟨(mem_ncMonSupport_iff w g).mpr hw, hxw⟩⟩
  have hSh_ne : Sh.Nonempty := by
    obtain ⟨w, hw, hxw⟩ := (mem_ncVarSupport_iff x h).mp hxh
    exact ⟨w, Finset.mem_filter.mpr ⟨(mem_ncMonSupport_iff w h).mpr hw, hxw⟩⟩
  obtain ⟨m₁, hm₁_mem, hm₁_max⟩ := Finset.exists_max_image Sg List.length hSg_ne
  obtain ⟨m₂, hm₂_mem, hm₂_max⟩ := Finset.exists_max_image Sh List.length hSh_ne
  obtain ⟨hm₁_supp, hxm₁⟩ := Finset.mem_filter.mp hm₁_mem
  obtain ⟨hm₂_supp, hxm₂⟩ := Finset.mem_filter.mp hm₂_mem
  have hnot_nodup : ¬ (m₁ ++ m₂).Nodup := fun hnd =>
    (List.nodup_append.mp hnd).2.2 x hxm₁ x hxm₂ rfl
  have hcoeff_zero : ncCoeff (m₁ ++ m₂) (g * h) = 0 := by
    by_contra hne
    exact hnot_nodup (hml (m₁ ++ m₂) ((mem_ncMonSupport_iff _ f).mpr (by rwa [hf])))
  rw [ncCoeff_mul] at hcoeff_zero
  have hm_len : (m₁ ++ m₂).length = m₁.length + m₂.length := List.length_append
  have hlt : m₁.length < (m₁ ++ m₂).length + 1 := by omega
  rw [Finset.sum_eq_single ⟨m₁.length, hlt⟩] at hcoeff_zero
  · simp only [List.take_left, List.drop_left] at hcoeff_zero
    exact mul_ne_zero ((mem_ncMonSupport_iff m₁ g).mp hm₁_supp)
      ((mem_ncMonSupport_iff m₂ h).mp hm₂_supp) hcoeff_zero
  · intro k _ hk
    have hkne : k.val ≠ m₁.length := fun heq => hk (Fin.ext heq)
    have hklt : k.val < (m₁ ++ m₂).length + 1 := k.isLt
    by_cases hgt : m₁.length < k.val
    · have hz : ncCoeff ((m₁ ++ m₂).take k.val) g = 0 := by
        by_contra hnz
        have hpref : m₁ <+: (m₁ ++ m₂).take k.val :=
          ⟨m₂.take (k.val - m₁.length), by
            rw [List.take_append, List.take_of_length_le (le_of_lt hgt)]⟩
        have hle := hm₁_max _ (Finset.mem_filter.mpr
          ⟨(mem_ncMonSupport_iff _ g).mpr hnz, List.IsPrefix.subset hpref hxm₁⟩)
        rw [List.length_take] at hle; omega
      rw [hz, zero_mul]
    · have hz : ncCoeff ((m₁ ++ m₂).drop k.val) h = 0 := by
        by_contra hnz
        have hsuff : m₂ <:+ (m₁ ++ m₂).drop k.val :=
          ⟨m₁.drop k.val, by rw [List.drop_append_of_le_length (by omega)]⟩
        have hle := hm₂_max _ (Finset.mem_filter.mpr
          ⟨(mem_ncMonSupport_iff _ h).mpr hnz, List.IsSuffix.subset hsuff hxm₂⟩)
        rw [List.length_drop] at hle; omega
      rw [hz, mul_zero]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- **`[AJR15-E4]` Inhomogeneous Stress-Test Witness (`lemma3_1_e4_inhomogeneous_stress_witness`):**
For inhomogeneous `g = x_0 + x_1 x_2` (`deg(x_1 x_2) = 2 > deg(x_0) = 1`) and `h = x_0 + x_3`,
`g * h` fails multilinearity over every field `F` (`ncCoeff [0, 0] (g * h) = 1 ≠ 0`). -/
theorem lemma3_1_e4_inhomogeneous_stress_witness (F : Type*) [Field F] :
    let x0 : NCPoly F 4 := ncVar F ⟨0, by omega⟩
    let x1 : NCPoly F 4 := ncVar F ⟨1, by omega⟩
    let x2 : NCPoly F 4 := ncVar F ⟨2, by omega⟩
    let x3 : NCPoly F 4 := ncVar F ⟨3, by omega⟩
    let g : NCPoly F 4 := x0 + x1 * x2
    let h : NCPoly F 4 := x0 + x3
    ncDeg g = 2 ∧ ncCoeff [⟨0, by omega⟩, ⟨0, by omega⟩] (g * h) = 1 ∧
    ¬ IsMultilinearNCPoly (g * h) := by
  intro x0 x1 x2 x3 g h
  have hx12 : x1 * x2 = ncMonomial [⟨1, by omega⟩, ⟨2, by omega⟩] (1 : F) := by
    simp [x1, x2, ncVar, ncMonomial_mul_ncMonomial]
  have hg_eq : g = ncVar F ⟨0, by omega⟩ + ncMonomial [⟨1, by omega⟩, ⟨2, by omega⟩] 1 := by
    simp [g, hx12, x0]
  have hdeg_g : ncDeg g = 2 := by
    apply le_antisymm
    · apply Finset.sup_le; intro w hw; rw [mem_ncMonSupport_iff, hg_eq] at hw
      simp only [ncCoeff_add, ncCoeff_ncVar, ncCoeff_ncMonomial] at hw
      by_cases h1 : w = [⟨0, by omega⟩]
      · subst h1; simp
      · by_cases h2 : [⟨1, by omega⟩, ⟨2, by omega⟩] = w
        · subst h2; simp
        · simp only [h1, h2, ↓reduceIte, add_zero] at hw; exact absurd rfl hw
    · have hne : ncCoeff [⟨1, by omega⟩, ⟨2, by omega⟩] g ≠ 0 := by rw [hg_eq]; simp
      simpa using length_le_ncDeg ((mem_ncMonSupport_iff _ g).mpr hne)
  have h00 : ncCoeff [⟨0, by omega⟩, ⟨0, by omega⟩] (g * h) = 1 := by
    have h1 : x0 * x0 = ncMonomial [⟨0, by omega⟩, ⟨0, by omega⟩] (1 : F) := by
      simp [x0, ncVar, ncMonomial_mul_ncMonomial]
    have h2 : x0 * x3 = ncMonomial [⟨0, by omega⟩, ⟨3, by omega⟩] (1 : F) := by
      simp [x0, x3, ncVar, ncMonomial_mul_ncMonomial]
    have h3 : (x1 * x2) * x0 = ncMonomial [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨0, by omega⟩] (1 : F) := by
      rw [hx12]; simp [x0, ncVar, ncMonomial_mul_ncMonomial]
    have h4 : (x1 * x2) * x3 = ncMonomial [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩] (1 : F) := by
      rw [hx12]; simp [x3, ncVar, ncMonomial_mul_ncMonomial]
    have hexp : g * h =
        (ncMonomial [⟨0, by omega⟩, ⟨0, by omega⟩] 1 + ncMonomial [⟨0, by omega⟩, ⟨3, by omega⟩] 1) +
        (ncMonomial [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨0, by omega⟩] 1 +
         ncMonomial [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩] 1) := by
      show (x0 + x1 * x2) * (x0 + x3) = _
      rw [add_mul, mul_add, mul_add, h1, h2, h3, h4]
    rw [hexp]; simp
  refine ⟨hdeg_g, h00, fun hml => ?_⟩
  have hnd := hml [⟨0, by omega⟩, ⟨0, by omega⟩]
    ((mem_ncMonSupport_iff _ _).mpr (by rw [h00]; exact one_ne_zero))
  simp at hnd

/-- Every factor of a multilinear polynomial is multilinear. -/
theorem isMultilinear_of_mul {F : Type*} [Field F] {n : Nat} {g h : NCPoly F n}
    (hg : g ≠ 0) (hh : h ≠ 0) (hml : IsMultilinearNCPoly (g * h)) :
    IsMultilinearNCPoly g ∧ IsMultilinearNCPoly h := by
  have hdisj := lemma3_1_multilinear_factor_varDisjoint hml rfl
  obtain ⟨u₀, hu₀⟩ := (ncMonSupport_nonempty_iff g).mpr hg
  obtain ⟨v₀, hv₀⟩ := (ncMonSupport_nonempty_iff h).mpr hh
  exact ⟨fun u hu => (List.nodup_append.mp (hml _ ((lemma2_3_varDisjoint_monSupport hdisj _).mpr
      ⟨u, hu, v₀, hv₀, rfl⟩))).1,
    fun v hv => (List.nodup_append.mp (hml _ ((lemma2_3_varDisjoint_monSupport hdisj _).mpr
      ⟨u₀, hu₀, v, hv, rfl⟩))).2.1⟩

/-- For a multilinear polynomial, general irreducibility and variable-disjoint irreducibility
coincide. -/
theorem isNCIrreducible_iff_varDisjoint_of_multilinear {F : Type*} [Field F] {n : Nat}
    {f : NCPoly F n} (hml : IsMultilinearNCPoly f) :
    IsNCIrreducible f ↔ IsVarDisjointIrreducible f :=
  ⟨IsNCIrreducible.toVarDisjoint, fun ⟨hpos, hno⟩ =>
    ⟨hpos, fun g h hfac => hno g h ⟨hfac, lemma3_1_multilinear_factor_varDisjoint hml hfac.1⟩⟩⟩

/-- General irreducible factorization predicate: `f = c • fs.prod` with `c ≠ 0` and every `g ∈ fs`
irreducible (`IsNCIrreducible`). -/
def IsNCIrredFactorList {F : Type*} [Semiring F] {n : Nat}
    (f : NCPoly F n) (c : F) (fs : List (NCPoly F n)) : Prop :=
  c ≠ 0 ∧ f = c • fs.prod ∧ ∀ g ∈ fs, IsNCIrreducible g

/-- Every general irreducible factorization of a multilinear polynomial is automatically a
variable-disjoint irreducible factorization. -/
theorem isNCIrredFactorList_to_varDisjoint_of_multilinear {F : Type*} [Field F] {n : Nat} :
    ∀ (fs : List (NCPoly F n)) (f : NCPoly F n) (c : F),
      IsMultilinearNCPoly f → IsNCIrredFactorList f c fs →
      IsVarDisjointIrredFactorList f c fs := by
  intro fs
  induction fs with
  | nil => intro f c _ ⟨hc, hf, _⟩; exact ⟨hc, hf, by simp, List.Pairwise.nil⟩
  | cons a tl ih =>
    intro f c hml ⟨hc, hf, hirr⟩
    have ha_ne : a ≠ 0 := fun h0 => by have := (hirr a List.mem_cons_self).1; rw [h0] at this; simp at this
    have htl_ne : tl.prod ≠ 0 :=
      (ncPoly_listProd_ne_zero_and_deg tl (fun g hg h0 => by
        have := (hirr g (List.mem_cons_of_mem a hg)).1; rw [h0] at this; simp at this)).1
    have hml_prod : IsMultilinearNCPoly (a * tl.prod) := fun w hw =>
      hml w (by rw [hf, List.prod_cons, ncMonSupport_smul hc]; exact hw)
    have hdisj_head := lemma3_1_multilinear_factor_varDisjoint hml_prod rfl
    have hfl_tl := ih tl.prod 1 (isMultilinear_of_mul ha_ne htl_ne hml_prod).2
      ⟨one_ne_zero, by simp, fun g hg => hirr g (List.mem_cons_of_mem a hg)⟩
    have hpw_head : ∀ b ∈ tl, Disjoint (ncVarSupport a) (ncVarSupport b) := fun b hb =>
      Finset.disjoint_of_subset_right
        (varSupport_subset_listProd_of_pairwise tl
          (fun x hx h0 => by have := (hirr x (List.mem_cons_of_mem a hx)).1; rw [h0] at this; simp at this)
          hfl_tl.2.2.2 b hb) hdisj_head
    exact ⟨hc, hf, fun g hg => (hirr g hg).toVarDisjoint, List.pairwise_cons.mpr ⟨hpw_head, hfl_tl.2.2.2⟩⟩

/-- **Theorem 3.1 (Multilinear Unique Factorization, AJR '15 §3):**
Every nonzero multilinear polynomial `f : NCPoly F n` admits a unique (up to nonzero scalars)
factorization into irreducible noncommutative polynomials. -/
theorem theorem3_1_multilinear_unique_factorization {F : Type*} [Field F] {n : Nat}
    {f : NCPoly F n} (hf : f ≠ 0) (hml : IsMultilinearNCPoly f) :
    (∃ (c : F) (fs : List (NCPoly F n)), IsNCIrredFactorList f c fs) ∧
    (∀ (c₁ c₂ : F) (fs₁ fs₂ : List (NCPoly F n)),
      IsNCIrredFactorList f c₁ fs₁ → IsNCIrredFactorList f c₂ fs₂ →
      ∃ hlen : fs₁.length = fs₂.length,
        ∀ (i : Nat) (hi : i < fs₁.length),
          ∃ α : F, α ≠ 0 ∧ fs₁[i] = α • fs₂[i]'(hlen ▸ hi)) := by
  constructor
  · obtain ⟨c, fs, hc, hf_eq, hirr, _⟩ :=
      theorem2_6_exists_varDisjoint_factorization (ncDeg f) f hf rfl
    have hall : ∀ (L : List (NCPoly F n)), (∀ g ∈ L, IsVarDisjointIrreducible g) →
        IsMultilinearNCPoly L.prod → ∀ g ∈ L, IsNCIrreducible g := by
      intro L
      induction L with
      | nil => intro _ _ _ hg; simp at hg
      | cons a tl ihL =>
        intro hL_irr hL_ml g hg
        have ha_ne : a ≠ 0 := fun h0 => by have := (hL_irr a List.mem_cons_self).1; rw [h0] at this; simp at this
        have htl_ne : tl.prod ≠ 0 :=
          (ncPoly_listProd_ne_zero_and_deg tl (fun y hy h0 => by
            have := (hL_irr y (List.mem_cons_of_mem a hy)).1; rw [h0] at this; simp at this)).1
        obtain ⟨ha_ml, htl_ml⟩ := isMultilinear_of_mul ha_ne htl_ne (by simpa [List.prod_cons] using hL_ml)
        rcases List.mem_cons.mp hg with rfl | hgtl
        · exact (isNCIrreducible_iff_varDisjoint_of_multilinear ha_ml).mpr (hL_irr g List.mem_cons_self)
        · exact ihL (fun y hy => hL_irr y (List.mem_cons_of_mem a hy)) htl_ml g hgtl
    exact ⟨c, fs, hc, hf_eq, hall fs hirr fun w hw => hml w (by rw [hf_eq, ncMonSupport_smul hc]; exact hw)⟩
  · intro c₁ c₂ fs₁ fs₂ h1 h2
    exact theorem2_6_unique_varDisjoint_factorization fs₁ fs₂ f c₁ c₂ hf
      (isNCIrredFactorList_to_varDisjoint_of_multilinear fs₁ f c₁ hml h1)
      (isNCIrredFactorList_to_varDisjoint_of_multilinear fs₂ f c₂ hml h2)

/-- Concrete characteristic-free instantiation of `[AJR15-E1]`, `[AJR15-E2a]`, `[AJR15-E4]`
(`Lemma 3.1`), and non-UFD `x y x + x` across arbitrary fields and `ℚ, ZMod 2, ZMod 3, ZMod 5`. -/
theorem ajr15_core1_multi_field_witnesses :
    (∀ (F : Type) [Field F],
      (∀ α : F, ncVar F (n := 1) ⟨0, by omega⟩ ≠
        α • (ncVar F ⟨0, by omega⟩ * ncVar F ⟨0, by omega⟩ + ncVar F ⟨0, by omega⟩)) ∧
      ((⟨1, by omega⟩ : Fin 2) ∉ ncVarSupport (ncVar F (n := 2) ⟨0, by omega⟩) ∧
        ncVar F (n := 2) ⟨0, by omega⟩ -
          substVarZero ⟨1, by omega⟩ (ncVar F (n := 2) ⟨0, by omega⟩) = 0) ∧
      ¬ IsMultilinearNCPoly
        ((ncVar F (n := 4) ⟨0, by omega⟩ + ncVar F ⟨1, by omega⟩ * ncVar F ⟨2, by omega⟩) *
         (ncVar F (n := 4) ⟨0, by omega⟩ + ncVar F ⟨3, by omega⟩))) ∧
    (∀ α : ℚ, ncVar ℚ (n := 1) ⟨0, by omega⟩ ≠
      α • (ncVar ℚ ⟨0, by omega⟩ * ncVar ℚ ⟨0, by omega⟩ + ncVar ℚ ⟨0, by omega⟩)) ∧
    (∀ α : ZMod 2, ncVar (ZMod 2) (n := 1) ⟨0, by omega⟩ ≠
      α • (ncVar (ZMod 2) ⟨0, by omega⟩ * ncVar (ZMod 2) ⟨0, by omega⟩ +
        ncVar (ZMod 2) ⟨0, by omega⟩)) ∧
    (∀ α : ZMod 3, ncVar (ZMod 3) (n := 1) ⟨0, by omega⟩ ≠
      α • (ncVar (ZMod 3) ⟨0, by omega⟩ * ncVar (ZMod 3) ⟨0, by omega⟩ +
        ncVar (ZMod 3) ⟨0, by omega⟩)) ∧
    (∀ α : ZMod 5, ncVar (ZMod 5) (n := 1) ⟨0, by omega⟩ ≠
      α • (ncVar (ZMod 5) ⟨0, by omega⟩ * ncVar (ZMod 5) ⟨0, by omega⟩ +
        ncVar (ZMod 5) ⟨0, by omega⟩)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  exact ⟨fun F _ => ⟨(lemma2_5_e1_zero_counterexample F).2.2.2.2.2,
      ⟨(ajr15_e2a_inverted_pit_falsification F).1, (ajr15_e2a_inverted_pit_falsification F).2.1⟩,
      (lemma3_1_e4_inhomogeneous_stress_witness F).2.2⟩,
    (lemma2_5_e1_zero_counterexample ℚ).2.2.2.2.2,
    (lemma2_5_e1_zero_counterexample (ZMod 2)).2.2.2.2.2,
    (lemma2_5_e1_zero_counterexample (ZMod 3)).2.2.2.2.2,
    (lemma2_5_e1_zero_counterexample (ZMod 5)).2.2.2.2.2⟩

end MultilinearFactorization

end PNP.AJR15NoncommUniqueFactAndDerivCore
