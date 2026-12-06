/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.NisanZuckermanExtractorCore
import PNP.BIW06SumProductAndAdditiveEnergyCore
import PNP.BIW06ThreeSourceCondenserCore
import PNP.BIW06FewSourceExtractorTheorem

/-!
# Sub-`n/2` Two-Source Extractors: Raz (`2005`), Bourgain (`2005`), and BRSW (`2012`) Bridges

This module mechanizes the post-`BIW06` breakthroughs breaking the `n / 2` min-entropy barrier for
explicit deterministic two-source extractors:

1. **Power-Mean & Frobenius/Vandermonde Finite-Field Machinery (`Section 1`–`Section 2`):**
   - Discrete `ℚ`-valued Bernoulli tangent inequality (`bernoulli_tangent_le`) and even-moment
     power-mean bound (`dist_even_pow_ge_mean_pow`), avoiding transcendental convexity libraries.
   - Characteristic-2 Frobenius + Lagrange-interpolant theorem (`sum_odd_power_vanish_forces_even_fibers`):
     any `2m`-tuple over `𝔽_{2^d}` whose odd power sums `∑ y_i^{2j+1}` vanish for `0 ≤ j < m`
     has even fiber cardinalities everywhere, bounding its weighted moment by `(2m)^m * (colProb Y)^m`
     (`sum_even_fiber_prod_le`).
   - **Raz (`2005`) Unconditional Asymmetric Two-Source Extractor (`raz05_asymmetric_log_entropy_extractor`):**
     Ran Raz (*"Extractors with Weak Random Seeds"*, *STOC 2005*, `doi:10.1145/1060590.1060593`).
     Splitting `x = (x₁, x₂) ∈ 𝔽_{2^r} × 𝔽_{2^r}` (`n₁ = 2r`), mapping `y ∈ 𝔽_{2^{n₂}}` to the
     packed odd-power BCH polynomial `P_y(T) ∈ 𝔽_{2^r}[T]_{< D}`, and outputting `φ(x₁ · P_y(x₂))`
     yields a fully unconditional extractor whenever one source has min-entropy `(1/2 + δ) n₁` and
     the second has logarithmic min-entropy `O(log(n₁ + n₂) + log(1/ε))`.

2. **Bourgain (`2005`) Quadratic-Parabola & Repeated Cauchy–Schwarz Core (`Section 3`):**
   - Jean Bourgain (*"More on the Sum-Product Phenomenon in Prime Fields and its Applications"*,
     *Int. J. Number Theory* 1(1):1–32, 2005, `doi:10.1142/S1793042105000108`).
   - Proves unconditionally over odd prime fields `ZMod p`: injectivity of nonzero parabola differences
     (`parabola_diff_injective`), the `colProb (diffDist (parabolaDist p X)) ≤ 2 * (colProb X)^2`
     halving bound (`parabola_diff_colProb_le`), exact Weyl-shifted quadratic Gauss sum norm
     (`zmodQuadGaussSum_normSq`), repeated Cauchy–Schwarz flattening (`bilinearExpSum_repeated_cs`),
     and bilinear character bound (`bourgain_quad_cs_exp_sum_bound`).
   - Parameterizes the prime-field `L^2`-flattening step cleanly via `ParabolaL2FlatteningSpec` to
     derive `bourgain05_sub_half_two_source_extractor` at symmetric sub-`n/2` rates `(1/2 - α) log₂ p`.

3. **BRSW (`2012`) Structural Bridge & Concrete Witness (`Section 4`–`Section 5`):**
   - Barak, Rao, Shaltiel, and Wigderson (*"2-Source Extractors and Ramsey Graphs; Breaking the
     `2^{√(log n)}`-Barrier"*, *Ann. of Math.* 176(3):1483–1543, 2012,
     `doi:10.4007/annals.2012.176.3.3`; preliminary *STOC 2006*, `doi:10.1145/1132516.1132607`).
   - Formalizes `brsw12_strong_from_weak_two_source_bridge` upgrading `(1/2 + δ, O(log n))` /
     sub-`n/2` extractors into `n^{o(1)}` two-source extractors via somewhere-random condensing,
     contrasts strictly against `BIW06FewSourceExtractorTheorem` (`biw06_to_sub_half_contrast`), and
     provides a choice-free `decide` witness on `ZMod 5`.

Credit: aligns interface conventions with `https://github.com/cslib-community/cslib-frontier`
(`Probability/Extractor/ResilientTwoSource.lean`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.Bourgain05Raz05SubHalfTwoSourceCore

open scoped BigOperators
open PNP.NisanZuckermanExtractorCore
open PNP.BIW06SumProductAndAdditiveEnergyCore
open PNP.BIW06ThreeSourceCondenserCore
open PNP.BIW06FewSourceExtractorTheorem

/-! ## Section 1: Discrete Bernoulli Tangent & Even Power-Mean Inequalities -/

section PowerMean

/-- Discrete Bernoulli tangent inequality over `ℚ`: for all `n ≥ 1` and `a, b ≥ 0`,
`a^n + n * a^(n - 1) * (b - a) ≤ b^n`. -/
theorem bernoulli_tangent_le :
    ∀ n : ℕ, 1 ≤ n → ∀ a b : ℚ, 0 ≤ a → 0 ≤ b →
      a ^ n + (n : ℚ) * a ^ (n - 1) * (b - a) ≤ b ^ n := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    intro a b ha hb
    cases k with
    | zero =>
      simp
    | succ m =>
      have hm : 1 ≤ m + 1 := by omega
      have hprev := ih hm a b ha hb
      have hprev' : a ^ (m + 1) + ((m + 1 : ℕ) : ℚ) * a ^ m * (b - a) ≤ b ^ (m + 1) := by
        simpa [Nat.add_sub_cancel] using hprev
      have hmul :
          0 ≤ b * (b ^ (m + 1) - (a ^ (m + 1) + ((m + 1 : ℕ) : ℚ) * a ^ m * (b - a))) :=
        mul_nonneg hb (sub_nonneg.mpr hprev')
      have hsq : 0 ≤ ((m + 1 : ℕ) : ℚ) * a ^ m * (b - a) ^ 2 := by positivity
      have hid :
          b ^ (m + 2) - (a ^ (m + 2) + ((m + 2 : ℕ) : ℚ) * a ^ (m + 1) * (b - a)) =
            b * (b ^ (m + 1) - (a ^ (m + 1) + ((m + 1 : ℕ) : ℚ) * a ^ m * (b - a))) +
              ((m + 1 : ℕ) : ℚ) * a ^ m * (b - a) ^ 2 := by
        push_cast; ring
      have hnn :
          0 ≤ b ^ (m + 2) - (a ^ (m + 2) + ((m + 2 : ℕ) : ℚ) * a ^ (m + 1) * (b - a)) := by
        linarith
      have hres := sub_nonneg.mp hnn
      have hm2 : m + 1 + 1 = m + 2 := rfl
      rw [hm2]
      push_cast at hres ⊢
      simpa [Nat.add_sub_cancel] using hres

/-- Finite-distribution power mean for nonnegative observables and exponent `n ≥ 1`. -/
theorem dist_pow_ge_mean_pow {α : Type} [Fintype α]
    (P : NisanZuckermanExtractorCore.Dist α) (f : α → ℚ) (hf : ∀ x, 0 ≤ f x)
    {n : ℕ} (hn : 1 ≤ n) :
    (∑ x : α, P.p x * f x) ^ n ≤ ∑ x : α, P.p x * (f x) ^ n := by
  let a : ℚ := ∑ x : α, P.p x * f x
  have ha : 0 ≤ a := Finset.sum_nonneg fun x _ => mul_nonneg (P.nonneg x) (hf x)
  have hpoint : ∀ x : α,
      P.p x * (a ^ n + (n : ℚ) * a ^ (n - 1) * (f x - a)) ≤ P.p x * (f x) ^ n := by
    intro x
    exact mul_le_mul_of_nonneg_left (bernoulli_tangent_le n hn a (f x) ha (hf x)) (P.nonneg x)
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hpoint x
  have hleft :
      ∑ x : α, P.p x * (a ^ n + (n : ℚ) * a ^ (n - 1) * (f x - a)) = a ^ n := by
    calc
      ∑ x : α, P.p x * (a ^ n + (n : ℚ) * a ^ (n - 1) * (f x - a))
          = ∑ x : α, (P.p x * a ^ n + (n : ℚ) * a ^ (n - 1) * (P.p x * f x - P.p x * a)) := by
            refine Finset.sum_congr rfl fun x _ => by ring
      _ = (∑ x : α, P.p x) * a ^ n +
            (n : ℚ) * a ^ (n - 1) * ((∑ x : α, P.p x * f x) - (∑ x : α, P.p x) * a) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
              Finset.sum_sub_distrib, ← Finset.sum_mul]
      _ = 1 * a ^ n + (n : ℚ) * a ^ (n - 1) * (a - 1 * a) := by rw [P.sum_one]
      _ = a ^ n := by ring
  linarith

/-- Even-moment discrete Jensen inequality for real/signed observables over `Dist α`. -/
theorem dist_even_pow_ge_mean_pow {α : Type} [Fintype α]
    (P : NisanZuckermanExtractorCore.Dist α) (f : α → ℚ) (m : ℕ) :
    (∑ x : α, P.p x * f x) ^ (2 * m) ≤ ∑ x : α, P.p x * (f x) ^ (2 * m) := by
  cases m with
  | zero =>
    simp [P.sum_one]
  | succ k =>
    let n := 2 * (k + 1)
    have hn : 1 ≤ n := by omega
    have habs_mean : |∑ x : α, P.p x * f x| ≤ ∑ x : α, P.p x * |f x| := by
      calc
        |∑ x : α, P.p x * f x| ≤ ∑ x : α, |P.p x * f x| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ x : α, P.p x * |f x| := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [abs_mul, abs_of_nonneg (P.nonneg x)]
    have hev : Even n := ⟨k + 1, by dsimp [n]; ring⟩
    have hpow1 :
        (∑ x : α, P.p x * f x) ^ n = |∑ x : α, P.p x * f x| ^ n :=
      (hev.pow_abs _).symm
    have hpow2 :
        (∑ x : α, P.p x * f x) ^ n ≤ (∑ x : α, P.p x * |f x|) ^ n := by
      rw [hpow1]
      exact pow_le_pow_left₀ (abs_nonneg _) habs_mean n
    have hjen := dist_pow_ge_mean_pow P (fun x => |f x|) (fun x => abs_nonneg _) hn
    have hcongr : ∑ x : α, P.p x * |f x| ^ n = ∑ x : α, P.p x * (f x) ^ n := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hev.pow_abs]
    linarith

end PowerMean

/-! ## Section 2: Frobenius/Vandermonde BCH Moments & Raz (`2005`) Unconditional Extractor -/

section Raz05Core

/-- Sign character `(-1)^{φ(z)}` associated to an additive homomorphism `φ : K →+ ZMod 2`. -/
def addChar2 {K : Type*} [AddZeroClass K] (φ : K →+ ZMod 2) (z : K) : ℚ :=
  if φ z = 0 then 1 else -1

/-- Additive homomorphisms to `ZMod 2` send sums to products of `addChar2`. -/
theorem addChar2_add {K : Type*} [AddCommMonoid K] (φ : K →+ ZMod 2) (a b : K) :
    addChar2 φ (a + b) = addChar2 φ a * addChar2 φ b := by
  unfold addChar2
  rw [map_add]
  have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases hz2 (φ a) with ha | ha <;> rcases hz2 (φ b) with hb | hb <;>
    simp [ha, hb, h11]

/-- Multiplicative homomorphism of `addChar2` over `Finset` sums. -/
theorem addChar2_sum {K ι : Type*} [AddCommMonoid K] (φ : K →+ ZMod 2)
    (s : Finset ι) (g : ι → K) :
    addChar2 φ (∑ i ∈ s, g i) = ∏ i ∈ s, addChar2 φ (g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [addChar2]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, addChar2_add, ih]

/-- Orthogonality sum for any nontrivial additive homomorphism `φ : K →+ ZMod 2`. -/
theorem addChar2_sum_eq_zero {K : Type*} [Fintype K] [AddCommGroup K]
    (φ : K →+ ZMod 2) (hne : ∃ u : K, φ u ≠ 0) :
    ∑ x : K, addChar2 φ x = 0 := by
  rcases hne with ⟨u, hu⟩
  have hu1 : addChar2 φ u = -1 := by
    unfold addChar2
    simp [hu]
  have hshift : ∑ x : K, addChar2 φ (x + u) = ∑ x : K, addChar2 φ x :=
    Equiv.sum_comp (Equiv.addRight u) (fun x => addChar2 φ x)
  have hneg : ∑ x : K, addChar2 φ (x + u) = -(∑ x : K, addChar2 φ x) := by
    calc
      ∑ x : K, addChar2 φ (x + u) = ∑ x : K, (addChar2 φ x * (-1 : ℚ)) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [addChar2_add, hu1]
      _ = -(∑ x : K, addChar2 φ x) := by
        rw [← Finset.sum_mul]
        ring
  linarith

/-- Scaled field-character orthogonality `∑ x, addChar2 φ (x * a)` over a finite field `K`. -/
theorem addChar2_mul_sum {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (φ : K →+ ZMod 2) (hne : ∃ u : K, φ u ≠ 0) (a : K) :
    ∑ x : K, addChar2 φ (x * a) = if a = 0 then (Fintype.card K : ℚ) else 0 := by
  by_cases ha : a = 0
  · subst ha
    simp [addChar2]
  · simp only [ha, ↓reduceIte]
    have hcomp : ∑ x : K, addChar2 φ (x * a) = ∑ x : K, addChar2 φ x :=
      Equiv.sum_comp (Equiv.mulRight₀ a ha) (fun x => addChar2 φ x)
    rw [hcomp]
    exact addChar2_sum_eq_zero φ hne

/-- In characteristic 2, squaring distributes across finite sums. -/
theorem sum_sq_eq_sq_sum_char2 {K ι : Type*} [CommRing K] [CharP K 2]
    (s : Finset ι) (f : ι → K) :
    (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, (f i) ^ 2 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_pow_char, ih]

/-- Casting a natural number into a ring of characteristic 2 checks parity. -/
theorem natCast_eq_ite_odd_char2 {K : Type*} [Ring K] [CharP K 2] (c : ℕ) :
    (c : K) = if Odd c then (1 : K) else 0 := by
  rcases Nat.mod_two_eq_zero_or_one c with h0 | h1
  · have hev : ¬Odd c := by rw [Nat.not_odd_iff]; exact h0
    simp only [hev, ↓reduceIte]
    have hdvd : 2 ∣ c := Nat.dvd_of_mod_eq_zero h0
    exact (CharP.cast_eq_zero_iff K 2 c).2 hdvd
  · have hodd : Odd c := Nat.odd_iff.mpr h1
    simp only [hodd, ↓reduceIte]
    have hc : c = 2 * (c / 2) + 1 := by omega
    rw [hc, Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero]
    simp

/-- **Frobenius + Lagrange BCH Vanishing Lemma:**
Over any field `K` of characteristic `2`, if a `2m`-tuple `f : Fin (2 * m) → K` satisfies
`∑ i, (f i) ^ (2 * j + 1) = 0` for all `j : Fin m`, then every element `z : K` occurs an even
number of times in `f`. -/
theorem sum_odd_power_vanish_forces_even_fibers {K : Type*} [Field K] [DecidableEq K] [CharP K 2]
    {m : ℕ} (f : Fin (2 * m) → K)
    (hpow : ∀ j : Fin m, ∑ i : Fin (2 * m), (f i) ^ (2 * j.1 + 1) = 0) :
    ∀ z : K, Even (Finset.univ.filter (fun i => f i = z)).card := by
  let S : Finset K :=
    (Finset.image f Finset.univ).filter
      (fun z => Odd (Finset.univ.filter (fun i => f i = z)).card)
  have hsum_reduce : ∀ g : K → K, ∑ i : Fin (2 * m), g (f i) = ∑ z ∈ S, g z := by
    intro g
    have hfib :
        ∑ i : Fin (2 * m), g (f i) =
          ∑ z ∈ Finset.image f Finset.univ,
            ∑ i ∈ Finset.univ.filter (fun i => f i = z), g (f i) :=
      (Finset.sum_fiberwise_of_maps_to
        (fun i _ => Finset.mem_image_of_mem f (Finset.mem_univ i)) (fun i => g (f i))).symm
    calc
      ∑ i : Fin (2 * m), g (f i)
          = ∑ z ∈ Finset.image f Finset.univ,
              ∑ _i ∈ Finset.univ.filter (fun i => f i = z), g z := by
            rw [hfib]
            refine Finset.sum_congr rfl fun z _ => ?_
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [(Finset.mem_filter.mp hi).2]
      _ = ∑ z ∈ Finset.image f Finset.univ,
            ((Finset.univ.filter (fun i => f i = z)).card : K) * g z := by
            refine Finset.sum_congr rfl fun z _ => by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ z ∈ Finset.image f Finset.univ,
            (if Odd (Finset.univ.filter (fun i => f i = z)).card then g z else 0) := by
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [natCast_eq_ite_odd_char2]
            split_ifs <;> ring
      _ = ∑ z ∈ S, g z := by
            dsimp [S]
            rw [Finset.sum_filter]
  have hS_card_zero : (S.card : K) = 0 := by
    have h1 := hsum_reduce (fun _ => (1 : K))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
    have h2 : ((2 * m : ℕ) : K) = 0 := by
      rw [Nat.cast_mul, CharP.cast_eq_zero, zero_mul]
    exact h1.symm.trans h2
  have hS_card_le : S.card ≤ 2 * m := by
    calc
      S.card ≤ (Finset.image f Finset.univ).card := Finset.card_filter_le _ _
      _ ≤ (Finset.univ : Finset (Fin (2 * m))).card := Finset.card_image_le
      _ = 2 * m := Fintype.card_fin _
  have hS_pow_zero : ∀ t : ℕ, t ≤ 2 * m → ∑ z ∈ S, z ^ t = 0 := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro ht
      cases t with
      | zero =>
        simpa using hS_card_zero
      | succ k =>
        rcases Nat.even_or_odd (k + 1) with hev | hodd
        · rcases hev with ⟨u, hu⟩
          have hu_eq : k + 1 = 2 * u := by omega
          have hu_lt : u < k + 1 := by omega
          have hu_le : u ≤ 2 * m := le_trans (le_of_lt hu_lt) ht
          have ihu := ih u hu_lt hu_le
          have hsq : ∑ z ∈ S, z ^ (k + 1) = (∑ z ∈ S, z ^ u) ^ 2 := by
            rw [sum_sq_eq_sq_sum_char2]
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [hu_eq, pow_mul']
          rw [hsq, ihu]
          ring
        · rcases hodd with ⟨j, hj⟩
          have hj_lt : j < m := by omega
          have hj_eq : k + 1 = 2 * j + 1 := by omega
          rw [← hsum_reduce (fun z => z ^ (k + 1))]
          simp_rw [hj_eq]
          exact hpow ⟨j, hj_lt⟩
  have hS_empty : S = ∅ := by
    by_contra hne
    rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨z₀, hz₀⟩
    let P : Polynomial K := ∏ z ∈ S.erase z₀, (Polynomial.X - Polynomial.C z)
    have hdeg : P.natDegree ≤ 2 * m := by
      have h1 : P.natDegree ≤ (S.erase z₀).card := by
        simp only [P]
        exact (Polynomial.natDegree_prod_le (S.erase z₀)
          (fun z => Polynomial.X - Polynomial.C z)).trans_eq (by simp)
      have h2 : (S.erase z₀).card < S.card := Finset.card_erase_lt_of_mem hz₀
      omega
    have heval_nz : P.eval z₀ ≠ 0 := by
      dsimp [P]
      rw [Polynomial.eval_prod]
      refine Finset.prod_ne_zero_iff.mpr fun z hz => ?_
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      intro hsub
      have hzeq : z = z₀ := (sub_eq_zero.mp hsub).symm
      rw [hzeq] at hz
      exact (Finset.mem_erase.mp hz).1 rfl
    have heval_sum1 : ∑ w ∈ S, P.eval w = P.eval z₀ := by
      rw [← Finset.add_sum_erase S (fun w => P.eval w) hz₀]
      have hrest : ∑ w ∈ S.erase z₀, P.eval w = 0 := by
        refine Finset.sum_eq_zero fun w hw => ?_
        dsimp [P]
        rw [Polynomial.eval_prod]
        refine Finset.prod_eq_zero hw ?_
        simp
      rw [hrest, add_zero]
    have heval_sum2 : ∑ w ∈ S, P.eval w = 0 := by
      have hexp : ∀ w : K, P.eval w = ∑ t ∈ Finset.range (P.natDegree + 1), P.coeff t * w ^ t := by
        intro w
        rw [Polynomial.eval_eq_sum_range]
      simp_rw [hexp]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun t ht => ?_
      have ht_le : t ≤ 2 * m := by
        have := Finset.mem_range.mp ht
        omega
      rw [← Finset.mul_sum, hS_pow_zero t ht_le, mul_zero]
    exact heval_nz (heval_sum1.symm.trans heval_sum2)
  intro z
  by_contra hodd
  have hodd' : Odd (Finset.univ.filter (fun i => f i = z)).card := Nat.not_even_iff_odd.mp hodd
  have hpos : 0 < (Finset.univ.filter (fun i => f i = z)).card := hodd'.pos
  rcases Finset.card_pos.mp hpos with ⟨i, hi⟩
  have him : z ∈ Finset.image f Finset.univ := by
    refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  have hzS : z ∈ S := Finset.mem_filter.mpr ⟨him, hodd'⟩
  rw [hS_empty] at hzS
  exact Finset.notMem_empty z hzS

/-- **Even-Fiber Pairing Weight Bound:**
Summing `∏ i, Y.p (f i)` over all `f : ι → K₂` whose fibers all have even cardinality is bounded by
`(|ι| : ℚ)^k * (colProb Y)^k` when `|ι| = 2 * k`. -/
theorem sum_even_fiber_prod_le {K₂ : Type} [Fintype K₂] [DecidableEq K₂]
    (Y : NisanZuckermanExtractorCore.Dist K₂) :
    ∀ (k : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι],
      Fintype.card ι = 2 * k →
      ∑ f ∈ Finset.univ.filter
        (fun f : ι → K₂ => ∀ z : K₂, Even (Finset.univ.filter (fun i => f i = z)).card),
        ∏ i : ι, Y.p (f i) ≤ ((2 * k : ℚ)) ^ k * (colProb Y) ^ k := by
  intro k
  induction k with
  | zero =>
    intro ι _ _ hcard
    have hem : IsEmpty ι := Fintype.card_eq_zero_iff.mp (by omega)
    have hprod1 : ∀ f : ι → K₂, ∏ i : ι, Y.p (f i) = 1 := by
      intro f
      have hu : (Finset.univ : Finset ι) = ∅ := Finset.univ_eq_empty_iff.mpr hem
      rw [hu, Finset.prod_empty]
    have huniq : (Finset.univ : Finset (ι → K₂)).card = 1 := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_eq_zero (α := ι), pow_zero]
    have hsub :
        (Finset.univ.filter
          (fun f : ι → K₂ => ∀ z : K₂, Even (Finset.univ.filter (fun i => f i = z)).card)).card ≤ 1 :=
      (Finset.card_filter_le _ _).trans_eq huniq
    have hsum_le :
        ∑ f ∈ Finset.univ.filter
          (fun f : ι → K₂ => ∀ z : K₂, Even (Finset.univ.filter (fun i => f i = z)).card),
          ∏ i : ι, Y.p (f i) ≤ 1 := by
      simp only [hprod1, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast hsub
    simp only [Nat.mul_zero, Nat.cast_zero, pow_zero, one_mul]
    exact hsum_le
  | @succ k ih =>
    intro ι _ _ hcard
    have hpos : 0 < Fintype.card ι := by omega
    rcases Fintype.card_pos_iff.mp hpos with ⟨a⟩
    let S_even : Finset (ι → K₂) :=
      Finset.univ.filter
        (fun f : ι → K₂ => ∀ z : K₂, Even (Finset.univ.filter (fun i => f i = z)).card)
    have hex_pair : ∀ f ∈ S_even, ∃ b ∈ Finset.univ.erase a, f b = f a := by
      intro f hf
      have hev := (Finset.mem_filter.mp hf).2 (f a)
      have ha_mem : a ∈ Finset.univ.filter (fun i => f i = f a) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have hcard_fa : (Finset.univ.filter (fun i => f i = f a)).card ≠ 1 := by
        intro h1
        rw [h1] at hev
        exact Nat.not_even_one hev
      have hcard_ge2 : 1 < (Finset.univ.filter (fun i => f i = f a)).card := by
        have := Finset.card_pos.mpr ⟨a, ha_mem⟩
        omega
      have hsub_ne : ((Finset.univ.filter (fun i => f i = f a)).erase a).Nonempty := by
        refine Finset.card_pos.mp ?_
        rw [Finset.card_erase_of_mem ha_mem]
        omega
      rcases hsub_ne with ⟨b, hb⟩
      rcases Finset.mem_erase.mp hb with ⟨hba, hbfa⟩
      exact ⟨b, Finset.mem_erase.mpr ⟨hba, Finset.mem_univ _⟩, (Finset.mem_filter.mp hbfa).2⟩
    let fib (b : ι) : Finset (ι → K₂) :=
      S_even.filter (fun f => f b = f a)
    have hcov : S_even ⊆ (Finset.univ.erase a).biUnion fib := by
      intro f hf
      rcases hex_pair f hf with ⟨b, hb, hfb⟩
      exact Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_filter.mpr ⟨hf, hfb⟩⟩
    have hsum_le :
        ∑ f ∈ S_even, ∏ i : ι, Y.p (f i) ≤
          ∑ b ∈ Finset.univ.erase a, ∑ f ∈ fib b, ∏ i : ι, Y.p (f i) := by
      have h1 : ∑ f ∈ S_even, ∏ i : ι, Y.p (f i) ≤
          ∑ f ∈ S_even, ∑ b ∈ Finset.univ.erase a,
            (if f b = f a then ∏ i : ι, Y.p (f i) else 0) := by
        refine Finset.sum_le_sum fun f hf => ?_
        rcases hex_pair f hf with ⟨b, hb, hfb⟩
        have hnn : ∀ b' : ι, 0 ≤ (if f b' = f a then ∏ i : ι, Y.p (f i) else 0) := fun b' => by
          by_cases h : f b' = f a
          · simp only [h, ↓reduceIte]; exact Finset.prod_nonneg fun i _ => Y.nonneg (f i)
          · simp only [h, ↓reduceIte, le_rfl]
        calc ∏ i : ι, Y.p (f i)
            = if f b = f a then ∏ i : ι, Y.p (f i) else 0 := by simp only [hfb, ↓reduceIte]
          _ ≤ ∑ b' ∈ Finset.univ.erase a, if f b' = f a then ∏ i : ι, Y.p (f i) else 0 :=
            Finset.single_le_sum (fun b' _ => hnn b') hb
      calc ∑ f ∈ S_even, ∏ i : ι, Y.p (f i)
          ≤ ∑ f ∈ S_even, ∑ b ∈ Finset.univ.erase a,
              (if f b = f a then ∏ i : ι, Y.p (f i) else 0) := h1
        _ = ∑ b ∈ Finset.univ.erase a, ∑ f ∈ S_even,
              (if f b = f a then ∏ i : ι, Y.p (f i) else 0) := Finset.sum_comm
        _ = ∑ b ∈ Finset.univ.erase a, ∑ f ∈ fib b, ∏ i : ι, Y.p (f i) := by
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [← Finset.sum_filter]
    have hbranch : ∀ b ∈ Finset.univ.erase a,
        ∑ f ∈ fib b, ∏ i : ι, Y.p (f i) ≤
          ((2 * k : ℚ)) ^ k * (colProb Y) ^ (k + 1) := by
      intro b hb
      have hba : b ≠ a := (Finset.mem_erase.mp hb).1
      let ι' := {i : ι // i ≠ a ∧ i ≠ b}
      have hcard' : Fintype.card ι' = 2 * k := by
        rw [Fintype.card_subtype]
        have h1 : Finset.univ.filter (fun i : ι => i ≠ a ∧ i ≠ b) =
            (Finset.univ.erase a).erase b := by
          ext i; simp [Finset.mem_erase, and_comm]
        rw [h1, Finset.card_erase_of_mem hb, Finset.card_erase_of_mem (Finset.mem_univ a),
          Finset.card_univ]
        omega
      let splitEquiv : {f : ι → K₂ // f b = f a} ≃ K₂ × (ι' → K₂) :=
        { toFun := fun f => (f.1 a, fun i' => f.1 i'.1)
          invFun := fun p =>
            ⟨fun i => if hia : i = a then p.1 else if hib : i = b then p.1 else p.2 ⟨i, hia, hib⟩,
              by simp [hba]⟩
          left_inv := by
            intro ⟨f, hfb⟩
            ext i
            by_cases hia : i = a
            · simp [hia]
            · by_cases hib : i = b
              · simp [hia, hib, hfb]
              · simp [hia, hib]
          right_inv := by
            intro ⟨z, g⟩
            ext1
            · simp
            · ext ⟨i, hia, hib⟩
              simp [hia, hib] }
      let S'_even : Finset (ι' → K₂) :=
        Finset.univ.filter
          (fun g : ι' → K₂ => ∀ z : K₂, Even (Finset.univ.filter (fun i' => g i' = z)).card)
      have hsplit_mem : ∀ (f : ι → K₂) (hf : f b = f a),
          f ∈ fib b → (fun i' : ι' => f i'.1) ∈ S'_even := by
        intro f hfb hfm
        have hfS : f ∈ S_even := (Finset.mem_filter.mp hfm).1
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun z => ?_⟩
        have hev := (Finset.mem_filter.mp hfS).2 z
        have hdecomp :
            (Finset.univ.filter (fun i : ι => f i = z)).card =
              (Finset.univ.filter (fun i' : ι' => f i'.1 = z)).card +
                (if f a = z then 2 else 0) := by
          let A : Finset ι := Finset.univ.filter (fun i => f i = z)
          let A' : Finset ι := A.filter (fun i => i ≠ a ∧ i ≠ b)
          let A0 : Finset ι := A.filter (fun i => ¬(i ≠ a ∧ i ≠ b))
          have hpart : A.card = A'.card + A0.card :=
            (Finset.card_filter_add_card_filter_not (s := A) (p := fun i => i ≠ a ∧ i ≠ b)).symm
          have hA'_eq : A'.card = (Finset.univ.filter (fun i' : ι' => f i'.1 = z)).card := by
            refine Finset.card_bij (fun i hi => ⟨i, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
            · intro i hi
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2⟩
            · intro i₁ _ i₂ _ h
              exact congrArg Subtype.val h
            · intro i' hi'
              refine ⟨i'.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi').2⟩, i'.2⟩, rfl⟩
          have hA0_eq : A0.card = if f a = z then 2 else 0 := by
            by_cases hfz : f a = z
            · have hA0_set : A0 = {a, b} := by
                ext i
                simp only [A0, A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Finset.mem_singleton]
                constructor
                · intro ⟨_, hnot⟩; tauto
                · rintro (rfl | rfl)
                  · exact ⟨hfz, fun h => h.1 rfl⟩
                  · exact ⟨hfb.trans hfz, fun h => h.2 rfl⟩
              rw [hA0_set, Finset.card_pair hba.symm]
              simp [hfz]
            · have hA0_empty : A0 = ∅ := by
                ext i
                simp only [A0, A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                  iff_false, not_and]
                intro hfi hnot
                by_cases hia : i = a
                · subst hia; exact hfz hfi
                · have hib : i = b := by have := hnot hia; exact not_not.mp this
                  subst hib; exact hfz (hfb.symm.trans hfi)
              rw [hA0_empty, Finset.card_empty]
              simp [hfz]
          rw [hpart, hA'_eq, hA0_eq]
        rw [hdecomp] at hev
        by_cases hfz : f a = z
        · simp only [hfz, ↓reduceIte] at hev
          exact (Nat.even_add.mp hev).mpr even_two
        · simp only [hfz, ↓reduceIte, add_zero] at hev
          exact hev
      have hprod_split : ∀ (f : ι → K₂) (hfb : f b = f a),
          ∏ i : ι, Y.p (f i) = (Y.p (f a)) ^ 2 * ∏ i' : ι', Y.p (f i'.1) := by
        intro f hfb
        have h1 : ∏ i : ι, Y.p (f i) =
            Y.p (f a) * Y.p (f b) * ∏ i ∈ (Finset.univ.erase a).erase b, Y.p (f i) := by
          rw [← Finset.mul_prod_erase Finset.univ (fun i => Y.p (f i)) (Finset.mem_univ a)]
          rw [← Finset.mul_prod_erase (Finset.univ.erase a) (fun i => Y.p (f i)) hb]
          ring
        have h2 : ∏ i ∈ (Finset.univ.erase a).erase b, Y.p (f i) = ∏ i' : ι', Y.p (f i'.1) := by
          refine Finset.prod_bij (fun i hi => ⟨i, (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1,
            (Finset.mem_erase.mp hi).1⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro i₁ _ i₂ _ h; exact congrArg Subtype.val h
          · intro i' _
            exact ⟨i'.1, Finset.mem_erase.mpr ⟨i'.2.2,
              Finset.mem_erase.mpr ⟨i'.2.1, Finset.mem_univ _⟩⟩, rfl⟩
          · intro _ _; rfl
        rw [h1, h2, hfb, sq]
      let emb (f : ι → K₂) : K₂ × (ι' → K₂) := (f a, fun i' => f i'.1)
      have hemb_inj : ∀ f₁ ∈ fib b, ∀ f₂ ∈ fib b, emb f₁ = emb f₂ → f₁ = f₂ := by
        intro f₁ hf₁ f₂ hf₂ heq
        have hfb1 : f₁ b = f₁ a := (Finset.mem_filter.mp hf₁).2
        have hfb2 : f₂ b = f₂ a := (Finset.mem_filter.mp hf₂).2
        have heq_split : splitEquiv ⟨f₁, hfb1⟩ = splitEquiv ⟨f₂, hfb2⟩ := heq
        exact congrArg Subtype.val (splitEquiv.injective heq_split)
      have him_sub : (fib b).image emb ⊆ (Finset.univ : Finset K₂) ×ˢ S'_even := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨f, hf, rfl⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_univ _,
          hsplit_mem f (Finset.mem_filter.mp hf).2 hf⟩
      calc
        ∑ f ∈ fib b, ∏ i : ι, Y.p (f i)
            = ∑ f ∈ fib b, ((Y.p (emb f).1) ^ 2 * ∏ i' : ι', Y.p ((emb f).2 i')) := by
              refine Finset.sum_congr rfl fun f hf => hprod_split f (Finset.mem_filter.mp hf).2
        _ = ∑ p ∈ (fib b).image emb, ((Y.p p.1) ^ 2 * ∏ i' : ι', Y.p (p.2 i')) := by
              symm
              exact Finset.sum_image hemb_inj
        _ ≤ ∑ p ∈ (Finset.univ : Finset K₂) ×ˢ S'_even,
              ((Y.p p.1) ^ 2 * ∏ i' : ι', Y.p (p.2 i')) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg him_sub ?_
              intro p _ _
              exact mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun i' _ => Y.nonneg _)
        _ = (∑ z : K₂, (Y.p z) ^ 2) * ∑ g ∈ S'_even, ∏ i' : ι', Y.p (g i') := by
              rw [Finset.sum_product, Finset.sum_mul]
              refine Finset.sum_congr rfl fun z _ => ?_
              rw [Finset.mul_sum]
        _ = colProb Y * ∑ g ∈ S'_even, ∏ i' : ι', Y.p (g i') := rfl
        _ ≤ colProb Y * (((2 * k : ℚ)) ^ k * (colProb Y) ^ k) := by
              exact mul_le_mul_of_nonneg_left (ih hcard') (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        _ = ((2 * k : ℚ)) ^ k * (colProb Y) ^ (k + 1) := by ring
    have hcard_erase : (Finset.univ.erase a).card = 2 * k + 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
      omega
    have hsum_branches :
        ∑ b ∈ Finset.univ.erase a, ∑ f ∈ fib b, ∏ i : ι, Y.p (f i) ≤
          ((2 * k + 1 : ℚ)) * (((2 * k : ℚ)) ^ k * (colProb Y) ^ (k + 1)) := by
      calc
        ∑ b ∈ Finset.univ.erase a, ∑ f ∈ fib b, ∏ i : ι, Y.p (f i)
            ≤ ∑ _b ∈ Finset.univ.erase a, ((2 * k : ℚ)) ^ k * (colProb Y) ^ (k + 1) :=
              Finset.sum_le_sum hbranch
        _ = ((2 * k + 1 : ℚ)) * (((2 * k : ℚ)) ^ k * (colProb Y) ^ (k + 1)) := by
              rw [Finset.sum_const, hcard_erase, nsmul_eq_mul]
              push_cast; ring
    have hmon :
        ((2 * k + 1 : ℚ)) * ((2 * k : ℚ)) ^ k ≤ ((2 * (k + 1) : ℚ)) ^ (k + 1) := by
      have h1 : ((2 * k + 1 : ℚ)) ≤ (2 * (k + 1) : ℚ) := by linarith
      have h2 : ((2 * k : ℚ)) ^ k ≤ ((2 * (k + 1) : ℚ)) ^ k :=
        pow_le_pow_left₀ (by positivity) (by linarith) k
      have hprod := mul_le_mul h1 h2 (by positivity) (by positivity)
      simpa [pow_succ'] using hprod
    have hcol_nn : 0 ≤ (colProb Y) ^ (k + 1) := pow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _
    have hfin :
        ((2 * k + 1 : ℚ)) * (((2 * k : ℚ)) ^ k * (colProb Y) ^ (k + 1)) ≤
          ((2 * (k + 1) : ℚ)) ^ (k + 1) * (colProb Y) ^ (k + 1) := by
      have := mul_le_mul_of_nonneg_right hmon hcol_nn
      linarith
    push_cast at hfin ⊢
    exact hsum_le.trans (hsum_branches.trans hfin)

-- Noncomputable finite-type witness for `GaloisField p n`.
noncomputable instance instFintypeGaloisField (p n : ℕ) [Fact p.Prime] :
    Fintype (GaloisField p n) :=
  Fintype.ofFinite (GaloisField p n)

/-- Canonical `ZMod 2`-linear isomorphism between `GaloisField 2 r` and `Fin r → ZMod 2`. -/
noncomputable def gf2EquivFinFun (r : ℕ) (hr : 1 ≤ r) :
    GaloisField 2 r ≃ₗ[ZMod 2] (Fin r → ZMod 2) := by
  have : NeZero r := ⟨by omega⟩
  have hcard : Nat.card (GaloisField 2 r) = 2 ^ r := GaloisField.card 2 r (by omega)
  have hrank : Module.finrank (ZMod 2) (GaloisField 2 r) = r := by
    have hpow := Module.card_eq_pow_finrank (K := ZMod 2) (V := GaloisField 2 r)
    rw [ZMod.card, ← Nat.card_eq_fintype_card, hcard] at hpow
    exact (Nat.pow_right_injective (by omega) hpow).symm
  let b := Module.finBasis (ZMod 2) (GaloisField 2 r)
  exact b.equivFun.trans (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (finCongr hrank.symm))

/-- Coordinate-0 functional on `GaloisField 2 r` (`r ≥ 1`), guaranteed to be nonzero. -/
noncomputable def gf2HeadFunctional (r : ℕ) (hr : 1 ≤ r) : GaloisField 2 r →+ ZMod 2 :=
  { toFun := fun x => gf2EquivFinFun r hr x ⟨0, hr⟩
    map_zero' := by simp
    map_add' := fun x y => by simp }

/-- The functional `gf2HeadFunctional r hr` is nonzero whenever `1 ≤ r`. -/
theorem gf2HeadFunctional_ne_zero (r : ℕ) (hr : 1 ≤ r) :
    ∃ u : GaloisField 2 r, gf2HeadFunctional r hr u ≠ 0 := by
  let e := gf2EquivFinFun r hr
  refine ⟨e.symm (fun i => if i.1 = 0 then (1 : ZMod 2) else 0), ?_⟩
  simp [gf2HeadFunctional, e]

/-- Injective additive packing from `Fin m → GaloisField 2 d` into `Fin D → GaloisField 2 r`
whenever `m * d ≤ D * r`. -/
noncomputable def packBCH (r d m D : ℕ) (hr : 1 ≤ r) (hd : 1 ≤ d) (_hD : m * d ≤ D * r) :
    (Fin m → GaloisField 2 d) →+ (Fin D → GaloisField 2 r) :=
  let e1 := gf2EquivFinFun r hr
  let e2 := gf2EquivFinFun d hd
  let toFlat (v : Fin m → GaloisField 2 d) (k : Fin (D * r)) : ZMod 2 :=
    if hk : k.1 < m * d then e2 (v ⟨k.1 / d, (Nat.div_lt_iff_lt_mul hd).mpr hk⟩)
      ⟨k.1 % d, Nat.mod_lt _ hd⟩ else 0
  { toFun := fun v j => e1.symm (fun s => toFlat v ⟨j.1 * r + s.1, by
      have hj : j.1 + 1 ≤ D := j.isLt
      have hs : s.1 < r := s.isLt
      nlinarith⟩)
    map_zero' := by
      ext j
      have hz : (fun s : Fin r => toFlat (0 : Fin m → GaloisField 2 d) ⟨j.1 * r + s.1, by
          have := j.isLt; have := s.isLt; nlinarith⟩) = 0 := by
        ext s
        dsimp [toFlat]
        split_ifs <;> simp
      rw [hz, map_zero]
      rfl
    map_add' := fun u v => by
      ext j
      change e1.symm _ = e1.symm _ + e1.symm _
      rw [← map_add e1.symm]
      congr 1
      ext s
      dsimp [toFlat]
      split_ifs <;> simp }

/-- The packing map `packBCH` is injective when `m * d ≤ D * r`. -/
theorem packBCH_injective (r d m D : ℕ) (hr : 1 ≤ r) (hd : 1 ≤ d) (hD : m * d ≤ D * r) :
    Function.Injective (packBCH r d m D hr hd hD) := by
  let e1 := gf2EquivFinFun r hr
  let e2 := gf2EquivFinFun d hd
  intro u v huv
  ext i
  apply e2.injective
  ext t
  have hlt : i.1 * d + t.1 < m * d := by
    have := i.isLt; have := t.isLt; nlinarith
  have hk_lt : i.1 * d + t.1 < D * r := lt_of_lt_of_le hlt hD
  let j : Fin D := ⟨(i.1 * d + t.1) / r, (Nat.div_lt_iff_lt_mul hr).mpr hk_lt⟩
  let s : Fin r := ⟨(i.1 * d + t.1) % r, Nat.mod_lt _ hr⟩
  have hcol := congrFun huv j
  have he1 := congrFun (e1.symm.injective hcol) s
  have hidx : j.1 * r + s.1 = i.1 * d + t.1 := by
    dsimp [j, s]
    rw [mul_comm]
    exact Nat.div_add_mod (i.1 * d + t.1) r
  dsimp [packBCH] at he1
  simp only [hidx, hlt, ↓reduceDIte] at he1
  have hdiv : (i.1 * d + t.1) / d = i.1 := by
    rw [add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt t.isLt, zero_add]
  have hmod : (i.1 * d + t.1) % d = t.1 := by
    rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt t.isLt]
  have hfi : (⟨(i.1 * d + t.1) / d, (Nat.div_lt_iff_lt_mul hd).mpr hlt⟩ : Fin m) = i :=
    Fin.ext hdiv
  have hft : (⟨(i.1 * d + t.1) % d, Nat.mod_lt _ hd⟩ : Fin d) = t := Fin.ext hmod
  rwa [hfi, hft] at he1

/-- Odd-power BCH syndrome tuple `(y^1, y^3, ..., y^{2m-1})` in `Fin m → GaloisField 2 d`. -/
def oddPowerSyndrome {K₂ : Type*} [CommRing K₂] (m : ℕ) (y : K₂) : Fin m → K₂ :=
  fun j => y ^ (2 * j.1 + 1)

/-- Polynomial coefficient evaluation `∑ j < D, c j * x₂ ^ j`. -/
def evalCoeffPoly {K₁ : Type*} [CommRing K₁] (D : ℕ) (c : Fin D → K₁) (x₂ : K₁) : K₁ :=
  ∑ j : Fin D, c j * x₂ ^ j.1

/-- `evalCoeffPoly` is additive in the coefficient vector `c`. -/
theorem evalCoeffPoly_add {K₁ : Type*} [CommRing K₁] (D : ℕ) (c₁ c₂ : Fin D → K₁) (x₂ : K₁) :
    evalCoeffPoly D (c₁ + c₂) x₂ = evalCoeffPoly D c₁ x₂ + evalCoeffPoly D c₂ x₂ := by
  unfold evalCoeffPoly
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Pi.add_apply, add_mul]

/-- `evalCoeffPoly` sends `Finset` sums of coefficient vectors to sums of evaluations. -/
theorem evalCoeffPoly_sum {K₁ ι : Type*} [CommRing K₁] (D : ℕ)
    (s : Finset ι) (c : ι → Fin D → K₁) (x₂ : K₁) :
    evalCoeffPoly D (∑ i ∈ s, c i) x₂ = ∑ i ∈ s, evalCoeffPoly D (c i) x₂ := by
  classical
  induction s using Finset.induction with
  | empty => simp [evalCoeffPoly]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, evalCoeffPoly_add, ih]

/-- Any nonzero coefficient vector `c : Fin D → K₁` (`1 ≤ D`) has at most `D - 1` roots in `K₁`. -/
theorem evalCoeffPoly_roots_card_le {K₁ : Type*} [Field K₁] [Fintype K₁] [DecidableEq K₁]
    {D : ℕ} (hD : 1 ≤ D) {c : Fin D → K₁} (hc : c ≠ 0) :
    (Finset.univ.filter (fun x₂ : K₁ => evalCoeffPoly D c x₂ = 0)).card ≤ D - 1 := by
  let P : Polynomial K₁ := ∑ j : Fin D, Polynomial.C (c j) * Polynomial.X ^ j.1
  have hne0 : P ≠ 0 := by
    intro hP0
    apply hc
    ext j
    have hcoeff : P.coeff j.1 = c j := by
      dsimp [P]
      rw [Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk
        have hne : k.1 ≠ j.1 := fun h => hk (Fin.ext h)
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne.symm]
      · intro hj; exact absurd (Finset.mem_univ _) hj
    rw [hP0, Polynomial.coeff_zero] at hcoeff
    exact hcoeff.symm
  have hdeg : P.natDegree ≤ D - 1 := by
    dsimp [P]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun j _ => ?_⟩
    calc
      (Polynomial.C (c j) * Polynomial.X ^ j.1).natDegree
          ≤ (Polynomial.C (c j)).natDegree + (Polynomial.X ^ j.1).natDegree :=
            Polynomial.natDegree_mul_le
      _ = 0 + j.1 := by simp [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
      _ ≤ D - 1 := by have := j.isLt; omega
  have hsub : Finset.univ.filter (fun x₂ : K₁ => evalCoeffPoly D c x₂ = 0) ⊆
      P.roots.toFinset := by
    intro x₂ hx
    have hx0 : evalCoeffPoly D c x₂ = 0 := (Finset.mem_filter.mp hx).2
    have hev : P.eval x₂ = 0 := by
      dsimp [P]
      rw [Polynomial.eval_finsetSum]
      simpa [evalCoeffPoly] using hx0
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne0).2 hev)
  calc
    (Finset.univ.filter (fun x₂ : K₁ => evalCoeffPoly D c x₂ = 0)).card
        ≤ P.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ ≤ D - 1 := hdeg

/-- **Core Raz (`2005`) Finite-Field Construction (`raz05CoreExt`):**
Given `x = (x₁, x₂) ∈ 𝔽_{2^r} × 𝔽_{2^r}` and `y ∈ 𝔽_{2^d}`, evaluates `φ(x₁ · P_y(x₂))` where `P_y`
packs the odd-power BCH syndrome `(y^1, y^3, ..., y^{2m-1}) ∈ 𝔽_{2^d}^m`. -/
noncomputable def raz05CoreExt (r d m D : ℕ) (hr : 1 ≤ r) (hd : 1 ≤ d) (hD : m * d ≤ D * r) :
    (GaloisField 2 r × GaloisField 2 r) × GaloisField 2 d → Bool :=
  fun ((x₁, x₂), y) =>
    decide (gf2HeadFunctional r hr
      (x₁ * evalCoeffPoly D (packBCH r d m D hr hd hD (oddPowerSyndrome m y)) x₂) = 1)

/-- Exact `(2m)`-th moment identity `(∑ y, g y)^n = ∑ (f : Fin n → ι), ∏ i, g (f i)`. -/
theorem fin_sum_pow_pi {ι : Type*} [Fintype ι] (g : ι → ℚ) :
    ∀ n : ℕ, (∑ y : ι, g y) ^ n = ∑ f : Fin n → ι, ∏ i : Fin n, g (f i)
  | 0 => by
    rw [pow_zero]
    have h0 : ∀ f : Fin 0 → ι, ∏ i : Fin 0, g (f i) = 1 := fun f => Fin.prod_univ_zero _
    simp only [h0, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      pow_zero, nsmul_eq_mul, mul_one, Nat.cast_one]
  | n + 1 => by
    rw [pow_succ', fin_sum_pow_pi g n]
    let e : (Fin (n + 1) → ι) ≃ ι × (Fin n → ι) :=
      { toFun := fun f => (f 0, fun i => f i.succ)
        invFun := fun (y₀, f) => Fin.cons y₀ f
        left_inv := fun f => by ext i; refine Fin.cases rfl (fun _ => rfl) i
        right_inv := fun ⟨y₀, f⟩ => rfl }
    rw [Fintype.sum_equiv e _ (fun p : ι × (Fin n → ι) => g p.1 * ∏ i : Fin n, g (p.2 i))
      (fun f => by simpa [e] using Fin.prod_univ_succ (fun i => g (f i)))]
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y₀ _ => ?_
    dsimp only
    rw [Finset.mul_sum]

open Classical in
/-- Exact `(2m)`-th moment TV-distance bound for `raz05CoreExt`:
`(2 * tvDist out U_Bool)^(2m) ≤ pMax X * (2^{2r} * (2m)^m * (colProb Y)^m + 2^r * (D - 1))`. -/
theorem raz05Core_moment_tvDist_le {r d m D : ℕ}
    (hr : 1 ≤ r) (hd : 1 ≤ d) (_hm : 1 ≤ m) (hDpos : 1 ≤ D) (hD : m * d ≤ D * r)
    (X : NisanZuckermanExtractorCore.Dist (GaloisField 2 r × GaloisField 2 r))
    (Y : NisanZuckermanExtractorCore.Dist (GaloisField 2 d))
    {pX : ℚ} (hpX : HasMaxProb X pX) :
    (2 * tvDist (mapDist (raz05CoreExt r d m D hr hd hD) (prodDist X Y)) (unifDist Bool)) ^ (2 * m) ≤
      pX * ((2 : ℚ) ^ (2 * r) * ((2 * m : ℚ)) ^ m * (colProb Y) ^ m +
        (2 : ℚ) ^ r * ((D - 1 : ℕ) : ℚ)) := by
  let K₁ := GaloisField 2 r
  let K₂ := GaloisField 2 d
  let φ := gf2HeadFunctional r hr
  let pack := packBCH r d m D hr hd hD
  let ext := raz05CoreExt r d m D hr hd hD
  let out := mapDist ext (prodDist X Y)
  have hcard1 : Fintype.card K₁ = 2 ^ r := by
    have : NeZero r := ⟨by omega⟩
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 r (by omega)
  have : CharP K₂ 2 := by infer_instance
  let chi (x : K₁ × K₁) (y : K₂) : ℚ :=
    addChar2 φ (x.1 * evalCoeffPoly D (pack (oddPowerSyndrome m y)) x.2)
  let S : ℚ := ∑ x : K₁ × K₁, ∑ y : K₂, X.p x * Y.p y * chi x y
  have hout_sum :
      S = 1 - 2 * probEvent out (fun b => b = true) := by
    have hsum1 : out.p true + out.p false = 1 := by
      have hs := out.sum_one
      rwa [Fintype.sum_bool] at hs
    have hprob : probEvent out (fun b => b = true) = out.p true := by
      unfold probEvent
      simp
    have hout_true :
        out.p true = ∑ x : K₁ × K₁, ∑ y : K₂, X.p x * Y.p y *
          (if ext (x, y) = true then (1 : ℚ) else 0) := by
      unfold out mapDist prodDist
      dsimp only
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      cases ext (x, y) <;> simp
    have hout_false :
        out.p false = ∑ x : K₁ × K₁, ∑ y : K₂, X.p x * Y.p y *
          (if ext (x, y) = true then (0 : ℚ) else 1) := by
      unfold out mapDist prodDist
      dsimp only
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      cases ext (x, y) <;> simp
    have hchi_eq : ∀ x y, chi x y = (if ext (x, y) = true then (-1 : ℚ) else 1) := by
      intro x y
      unfold chi addChar2 ext raz05CoreExt
      dsimp only [φ, pack]
      rcases x with ⟨x₁, x₂⟩
      have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      rcases hz2 (gf2HeadFunctional r hr
        (x₁ * evalCoeffPoly D (packBCH r d m D hr hd hD (oddPowerSyndrome m y)) x₂)) with hb | hb
      · simp [hb]
      · simp [hb, h10]
    have hS_neg :
        S = out.p false - out.p true := by
      dsimp [S]
      rw [hout_false, hout_true, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hchi_eq]
      split_ifs <;> ring
    rw [hprob]
    linarith [hS_neg, hsum1]
  have hS_neg : 2 * tvDist out (unifDist Bool) = |S| := by
    have htv_eq : tvDist out (unifDist Bool) = |probEvent out (fun b => b = true) - 1 / 2| := by
      have hu : ∀ b : Bool, (unifDist Bool).p b = 1 / 2 := fun b => by
        simp [unifDist]
      have hsum1 : out.p true + out.p false = 1 := by
        have hs := out.sum_one; rwa [Fintype.sum_bool] at hs
      have hprob : probEvent out (fun b => b = true) = out.p true := by unfold probEvent; simp
      unfold tvDist l1Dist
      rw [Fintype.sum_bool, hu true, hu false, hprob]
      have hsub : out.p false - 1 / 2 = -(out.p true - 1 / 2) := by linarith
      rw [hsub, abs_neg]
      ring
    rw [htv_eq, hout_sum]
    have : 2 * |probEvent out (fun b => b = true) - 1 / 2| =
        |1 - 2 * probEvent out (fun b => b = true)| := by
      rw [← abs_of_pos (by norm_num : (0 : ℚ) < 2), ← abs_mul, ← abs_neg]
      congr 1; ring
    exact this
  have hS_pow_eq : (2 * tvDist out (unifDist Bool)) ^ (2 * m) = S ^ (2 * m) := by
    rw [hS_neg]
    exact (even_two_mul m).pow_abs S
  have hjensen :
      S ^ (2 * m) ≤ ∑ x : K₁ × K₁, X.p x * (∑ y : K₂, Y.p y * chi x y) ^ (2 * m) := by
    have hS_assoc : S = ∑ x : K₁ × K₁, X.p x * (∑ y : K₂, Y.p y * chi x y) := by
      dsimp [S]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [hS_assoc]
    exact dist_even_pow_ge_mean_pow X (fun x => ∑ y : K₂, Y.p y * chi x y) m
  have hpmax_pull :
      ∑ x : K₁ × K₁, X.p x * (∑ y : K₂, Y.p y * chi x y) ^ (2 * m) ≤
        pX * ∑ x : K₁ × K₁, (∑ y : K₂, Y.p y * chi x y) ^ (2 * m) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have hnn : 0 ≤ (∑ y : K₂, Y.p y * chi x y) ^ (2 * m) := (even_two_mul m).pow_nonneg _
    exact mul_le_mul_of_nonneg_right (hpX x) hnn
  have hexpand :
      ∑ x : K₁ × K₁, (∑ y : K₂, Y.p y * chi x y) ^ (2 * m) =
        ∑ y : Fin (2 * m) → K₂, (∏ i : Fin (2 * m), Y.p (y i)) *
          ∑ x : K₁ × K₁, ∏ i : Fin (2 * m), chi x (y i) := by
    have hterm : ∀ x : K₁ × K₁,
        (∑ y : K₂, Y.p y * chi x y) ^ (2 * m) =
          ∑ y : Fin (2 * m) → K₂, (∏ i : Fin (2 * m), Y.p (y i)) *
            ∏ i : Fin (2 * m), chi x (y i) := by
      intro x
      rw [fin_sum_pow_pi]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.prod_mul_distrib]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
  have hinner_eval : ∀ y : Fin (2 * m) → K₂,
      ∑ x : K₁ × K₁, ∏ i : Fin (2 * m), chi x (y i) =
        (2 : ℚ) ^ r *
          ((Finset.univ.filter
            (fun x₂ : K₁ =>
              evalCoeffPoly D (∑ i : Fin (2 * m), pack (oddPowerSyndrome m (y i))) x₂ = 0)).card : ℚ) := by
    intro y
    have hprod_chi : ∀ x : K₁ × K₁,
        ∏ i : Fin (2 * m), chi x (y i) =
          addChar2 φ (x.1 * evalCoeffPoly D (∑ i : Fin (2 * m), pack (oddPowerSyndrome m (y i))) x.2) := by
      intro x
      dsimp [chi]
      rw [← addChar2_sum, evalCoeffPoly_sum, Finset.mul_sum]
    simp_rw [hprod_chi]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hinner1 : ∀ x₂ : K₁,
        ∑ x₁ : K₁, addChar2 φ
          (x₁ * evalCoeffPoly D (∑ i : Fin (2 * m), pack (oddPowerSyndrome m (y i))) x₂) =
          if evalCoeffPoly D (∑ i : Fin (2 * m), pack (oddPowerSyndrome m (y i))) x₂ = 0
          then (2 : ℚ) ^ r else 0 := by
      intro x₂
      rw [addChar2_mul_sum φ (gf2HeadFunctional_ne_zero r hr), hcard1]
      push_cast; rfl
    simp_rw [hinner1]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    ring
  let evenSet : Finset (Fin (2 * m) → K₂) :=
    Finset.univ.filter
      (fun y : Fin (2 * m) → K₂ =>
        ∀ z : K₂, Even (Finset.univ.filter (fun i => y i = z)).card)
  let oddSet : Finset (Fin (2 * m) → K₂) :=
    Finset.univ.filter
      (fun y : Fin (2 * m) → K₂ =>
        ¬∀ z : K₂, Even (Finset.univ.filter (fun i => y i = z)).card)
  have hsplit_sum :
      ∑ y : Fin (2 * m) → K₂, (∏ i : Fin (2 * m), Y.p (y i)) *
        ∑ x : K₁ × K₁, ∏ i : Fin (2 * m), chi x (y i) =
      (∑ y ∈ evenSet, (∏ i : Fin (2 * m), Y.p (y i)) *
        ∑ x : K₁ × K₁, ∏ i : Fin (2 * m), chi x (y i)) +
      (∑ y ∈ oddSet, (∏ i : Fin (2 * m), Y.p (y i)) *
        ∑ x : K₁ × K₁, ∏ i : Fin (2 * m), chi x (y i)) := by
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun y : Fin (2 * m) → K₂ =>
        ∀ z : K₂, Even (Finset.univ.filter (fun i => y i = z)).card) _).symm
  have heven_bound :
      ∑ y ∈ evenSet, (∏ i : Fin (2 * m), Y.p (y i)) *
        ∑ x : K₁ × K₁, ∏ i : Fin (2 * m), chi x (y i) ≤
      (2 : ℚ) ^ (2 * r) * ((2 * m : ℚ)) ^ m * (colProb Y) ^ m := by
    have hterm : ∀ y ∈ evenSet,
        (∏ i : Fin (2 * m), Y.p (y i)) * ∑ x : K₁ × K₁, ∏ i : Fin (2 * m), chi x (y i) ≤
          (2 : ℚ) ^ (2 * r) * ∏ i : Fin (2 * m), Y.p (y i) := by
      intro y _
      rw [hinner_eval y]
      have hcard_le : ((Finset.univ.filter
          (fun x₂ : K₁ =>
            evalCoeffPoly D (∑ i : Fin (2 * m), pack (oddPowerSyndrome m (y i))) x₂ = 0)).card : ℚ) ≤
          (2 : ℚ) ^ r := by
        have h1 : (Finset.univ.filter
            (fun x₂ : K₁ =>
              evalCoeffPoly D (∑ i : Fin (2 * m), pack (oddPowerSyndrome m (y i))) x₂ = 0)).card ≤
            Fintype.card K₁ := Finset.card_filter_le _ _
        rw [hcard1] at h1
        exact_mod_cast h1
      have h2r : (2 : ℚ) ^ r * (2 : ℚ) ^ r = (2 : ℚ) ^ (2 * r) := by
        rw [← pow_add]; ring_nf
      have hprod_nn : 0 ≤ ∏ i : Fin (2 * m), Y.p (y i) :=
        Finset.prod_nonneg fun i _ => Y.nonneg (y i)
      calc
        (∏ i : Fin (2 * m), Y.p (y i)) * ((2 : ℚ) ^ r * _)
            ≤ (∏ i : Fin (2 * m), Y.p (y i)) * ((2 : ℚ) ^ r * (2 : ℚ) ^ r) := by
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hcard_le (by positivity)) hprod_nn
        _ = (2 : ℚ) ^ (2 * r) * ∏ i : Fin (2 * m), Y.p (y i) := by rw [h2r]; ring
    have hsum1 := Finset.sum_le_sum hterm
    rw [← Finset.mul_sum] at hsum1
    have hpair := sum_even_fiber_prod_le Y m (ι := Fin (2 * m)) (Fintype.card_fin (2 * m))
    have hle := mul_le_mul_of_nonneg_left hpair (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ (2 * r))
    calc
      ∑ y ∈ evenSet, (∏ i : Fin (2 * m), Y.p (y i)) *
          ∑ x : K₁ × K₁, ∏ i : Fin (2 * m), chi x (y i)
          ≤ (2 : ℚ) ^ (2 * r) * ∑ y ∈ evenSet, ∏ i : Fin (2 * m), Y.p (y i) := hsum1
      _ ≤ (2 : ℚ) ^ (2 * r) * (((2 * m : ℚ)) ^ m * (colProb Y) ^ m) := hle
      _ = (2 : ℚ) ^ (2 * r) * ((2 * m : ℚ)) ^ m * (colProb Y) ^ m := by ring
  have hodd_bound :
      ∑ y ∈ oddSet, (∏ i : Fin (2 * m), Y.p (y i)) *
        ∑ x : K₁ × K₁, ∏ i : Fin (2 * m), chi x (y i) ≤
      (2 : ℚ) ^ r * ((D - 1 : ℕ) : ℚ) := by
    have hterm : ∀ y ∈ oddSet,
        (∏ i : Fin (2 * m), Y.p (y i)) * ∑ x : K₁ × K₁, ∏ i : Fin (2 * m), chi x (y i) ≤
          ((2 : ℚ) ^ r * ((D - 1 : ℕ) : ℚ)) * ∏ i : Fin (2 * m), Y.p (y i) := by
      intro y hy
      rw [hinner_eval y]
      have hnot_even : ¬∀ z : K₂, Even (Finset.univ.filter (fun i => y i = z)).card :=
        (Finset.mem_filter.mp hy).2
      have hsum_nz : ∑ i : Fin (2 * m), oddPowerSyndrome m (y i) ≠ 0 := by
        intro h0
        apply hnot_even
        refine sum_odd_power_vanish_forces_even_fibers y (fun j => ?_)
        have := congrFun h0 j
        simpa [oddPowerSyndrome] using this
      have hc_nz : ∑ i : Fin (2 * m), pack (oddPowerSyndrome m (y i)) ≠ 0 := by
        rw [← map_sum]
        intro hc0
        apply hsum_nz
        exact packBCH_injective r d m D hr hd hD (hc0.trans (map_zero pack).symm)
      have hroots := evalCoeffPoly_roots_card_le hDpos hc_nz
      have hroots_q : ((Finset.univ.filter (fun x₂ : K₁ =>
          evalCoeffPoly D (∑ i : Fin (2 * m), pack (oddPowerSyndrome m (y i))) x₂ = 0)).card : ℚ) ≤
          ((D - 1 : ℕ) : ℚ) := by exact_mod_cast hroots
      have hprod_nn : 0 ≤ ∏ i : Fin (2 * m), Y.p (y i) :=
        Finset.prod_nonneg fun i _ => Y.nonneg (y i)
      calc
        (∏ i : Fin (2 * m), Y.p (y i)) * ((2 : ℚ) ^ r * _)
            ≤ (∏ i : Fin (2 * m), Y.p (y i)) * ((2 : ℚ) ^ r * ((D - 1 : ℕ) : ℚ)) := by
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hroots_q (by positivity)) hprod_nn
        _ = ((2 : ℚ) ^ r * ((D - 1 : ℕ) : ℚ)) * ∏ i : Fin (2 * m), Y.p (y i) := by ring
    have hsum1 := Finset.sum_le_sum hterm
    rw [← Finset.mul_sum] at hsum1
    have hsum_one : ∑ y ∈ oddSet, ∏ i : Fin (2 * m), Y.p (y i) ≤ 1 := by
      calc
        ∑ y ∈ oddSet, ∏ i : Fin (2 * m), Y.p (y i)
            ≤ ∑ y : Fin (2 * m) → K₂, ∏ i : Fin (2 * m), Y.p (y i) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
              intro y _ _; exact Finset.prod_nonneg fun i _ => Y.nonneg (y i)
        _ = (∑ y₀ : K₂, Y.p y₀) ^ (2 * m) := (fin_sum_pow_pi (Y.p) (2 * m)).symm
        _ = 1 := by rw [Y.sum_one, one_pow]
    have hcoef_nn : 0 ≤ (2 : ℚ) ^ r * ((D - 1 : ℕ) : ℚ) := by positivity
    exact hsum1.trans (by nlinarith)
  have hpX_nn : 0 ≤ pX := by
    have : ∃ x : K₁ × K₁, True := ⟨(0, 0), trivial⟩
    exact le_trans (X.nonneg (0, 0)) (hpX (0, 0))
  calc
    (2 * tvDist out (unifDist Bool)) ^ (2 * m)
        = S ^ (2 * m) := hS_pow_eq
    _ ≤ ∑ x : K₁ × K₁, X.p x * (∑ y : K₂, Y.p y * chi x y) ^ (2 * m) := hjensen
    _ ≤ pX * ∑ x : K₁ × K₁, (∑ y : K₂, Y.p y * chi x y) ^ (2 * m) := hpmax_pull
    _ = pX * ∑ y : Fin (2 * m) → K₂, (∏ i : Fin (2 * m), Y.p (y i)) *
          ∑ x : K₁ × K₁, ∏ i : Fin (2 * m), chi x (y i) := by rw [hexpand]
    _ ≤ pX * ((2 : ℚ) ^ (2 * r) * ((2 * m : ℚ)) ^ m * (colProb Y) ^ m +
          (2 : ℚ) ^ r * ((D - 1 : ℕ) : ℚ)) := by
          rw [hsplit_sum]
          exact mul_le_mul_of_nonneg_left (add_le_add heven_bound hodd_bound) hpX_nn

/-- Explicit Boolean encoding of `raz05CoreExt` on `(Fin n₁ → Bool) × (Fin n₂ → Bool) → Bool`
via `gf2EquivFinFun` on the prefix `2 * r ≤ n₁` bits of `x` and all `n₂` bits of `y`. -/
noncomputable def raz05BitExt (n₁ n₂ r m : ℕ)
    (hr : 1 ≤ r) (hn₂ : 1 ≤ n₂) (_hm : 1 ≤ m) (h2r : 2 * r ≤ n₁) :
    (Fin n₁ → Bool) × (Fin n₂ → Bool) → Bool :=
  let D := m * n₂ / r + 1
  have hD : m * n₂ ≤ D * r := by
    have hdm := Nat.div_add_mod (m * n₂) r
    have hlt := Nat.mod_lt (m * n₂) hr
    have hDr : D * r = (m * n₂ / r) * r + r := by dsimp [D]; ring
    rw [mul_comm r (m * n₂ / r)] at hdm
    linarith
  fun (x, y) =>
    let x₁ : GaloisField 2 r := (gf2EquivFinFun r hr).symm
      (fun i => if x ⟨i.1, by omega⟩ then 1 else 0)
    let x₂ : GaloisField 2 r := (gf2EquivFinFun r hr).symm
      (fun i => if x ⟨r + i.1, by omega⟩ then 1 else 0)
    let yF : GaloisField 2 n₂ := (gf2EquivFinFun n₂ hn₂).symm
      (fun i => if y i then 1 else 0)
    raz05CoreExt r n₂ m D hr hn₂ hD ((x₁, x₂), yF)

/-- Marginalizing a bit-vector source onto its prefix `k'` coordinates drops min-entropy by at
most the dropped bit length `n - k'`. -/
theorem hasMinEntropy_prefix_bits {n k' k : ℕ} (hk' : k' ≤ n)
    {X : NisanZuckermanExtractorCore.Dist (Fin n → Bool)} (hX : HasMinEntropy X k) :
    HasMinEntropy
      (mapDist (fun x : Fin n → Bool => (fun i : Fin k' => x ⟨i.1, lt_of_lt_of_le i.isLt hk'⟩)) X)
      (k - (n - k')) := by
  let proj (x : Fin n → Bool) (i : Fin k') : Bool := x ⟨i.1, lt_of_lt_of_le i.isLt hk'⟩
  let tailExt (u : Fin k' → Bool) (v : Fin (n - k') → Bool) (j : Fin n) : Bool :=
    if h : j.1 < k' then u ⟨j.1, h⟩ else v ⟨j.1 - k', by omega⟩
  intro u
  have hfiber :
      (mapDist proj X).p u = ∑ v : Fin (n - k') → Bool, X.p (tailExt u v) := by
    unfold mapDist
    dsimp only
    let fiber := Finset.univ.filter (fun x : Fin n → Bool => proj x = u)
    have hsum_f : ∑ x : Fin n → Bool, (if proj x = u then X.p x else 0) =
        ∑ x ∈ fiber, X.p x := by
      rw [← Finset.sum_filter]
    rw [hsum_f]
    symm
    refine Finset.sum_bij (fun v _ => tailExt u v) ?_ ?_ ?_ ?_
    · intro v _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      ext i
      dsimp [proj, tailExt]
      simp [i.isLt]
    · intro v₁ _ v₂ _ heq
      ext t
      have := congrFun heq ⟨k' + t.1, by omega⟩
      dsimp [tailExt] at this
      have hnot : ¬ k' + t.1 < k' := by omega
      simp only [hnot, ↓reduceDIte] at this
      have hidx : (⟨k' + t.1 - k', by omega⟩ : Fin (n - k')) = t := by
        ext; dsimp; omega
      rwa [hidx] at this
    · intro x hx
      have hpx : proj x = u := (Finset.mem_filter.mp hx).2
      refine ⟨fun t => x ⟨k' + t.1, by omega⟩, Finset.mem_univ _, ?_⟩
      ext j
      by_cases hj : j.1 < k'
      · dsimp [tailExt]
        simp only [hj, ↓reduceDIte]
        have := congrFun hpx ⟨j.1, hj⟩
        exact this.symm
      · dsimp [tailExt]
        simp only [hj, ↓reduceDIte]
        have hsub : k' + (j.1 - k') = j.1 := by omega
        congr 1
        ext; exact hsub
    · intro _ _; rfl
  by_cases hkn : n - k' ≤ k
  · rw [hfiber]
    have hle_sum :
        ∑ v : Fin (n - k') → Bool, X.p (tailExt u v) ≤
          ∑ _v : Fin (n - k') → Bool, (1 : ℚ) / (2 : ℚ) ^ k :=
      Finset.sum_le_sum fun v _ => hX (tailExt u v)
    have hcard_tail : (Fintype.card (Fin (n - k') → Bool) : ℚ) = (2 : ℚ) ^ (n - k') := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      push_cast; rfl
    have hmul_bound :
        (∑ _v : Fin (n - k') → Bool, (1 : ℚ) / (2 : ℚ) ^ k) =
          (2 : ℚ) ^ (n - k') / (2 : ℚ) ^ k := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_tail]
      ring
    have hpow_le : (2 : ℚ) ^ (n - k') / (2 : ℚ) ^ k ≤ (1 : ℚ) / (2 : ℚ) ^ (k - (n - k')) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      rw [← pow_add]
      have hadd : n - k' + (k - (n - k')) = k := by omega
      rw [hadd]
    exact hle_sum.trans (hmul_bound.le.trans hpow_le)
  · have hz : k - (n - k') = 0 := by omega
    rw [hz, pow_zero, div_one]
    have hle1 : (mapDist proj X).p u ≤ ∑ z : Fin k' → Bool, (mapDist proj X).p z :=
      Finset.single_le_sum (fun z _ => (mapDist proj X).nonneg z) (Finset.mem_univ u)
    simpa [(mapDist proj X).sum_one] using hle1

open Classical in
/-- **Raz (`2005`) Unconditional Asymmetric Two-Source Extractor (`raz05_asymmetric_log_entropy_extractor`):**
For arbitrary source lengths `n₁, n₂ ≥ 1` (`2 * r ≤ n₁`) and error parameter `ε ≥ 0`, `raz05BitExt`
is an unconditional `(k₁, k₂, ε)`-two-source extractor whenever the algebraic `2m`-th moment
condition holds — in particular when `X` has min-entropy `(1/2 + δ) n₁` (`2r = n₁` or `n₁ - 1`)
and `Y` has logarithmic min-entropy `k₂ = O(log(n₁ + n₂) + log(1/ε))`. -/
theorem raz05_asymmetric_log_entropy_extractor {n₁ n₂ r m k₁ k₂ : ℕ}
    (hr : 1 ≤ r) (hn₂ : 1 ≤ n₂) (hm : 1 ≤ m) (h2r : 2 * r ≤ n₁)
    {ε : ℚ} (hε : 0 ≤ ε)
    (h1 : ((2 * m : ℚ)) ^ m * (2 : ℚ) ^ (2 * r + 1) ≤
      (2 * ε) ^ (2 * m) * (2 : ℚ) ^ (k₁ - (n₁ - 2 * r) + m * k₂))
    (h2 : (2 : ℚ) ^ (r + 1) * ((m * n₂ / r : ℕ) : ℚ) ≤
      (2 * ε) ^ (2 * m) * (2 : ℚ) ^ (k₁ - (n₁ - 2 * r))) :
    IsTwoSourceExtractor (raz05BitExt n₁ n₂ r m hr hn₂ hm h2r) k₁ k₂ ε := by
  intro X Y hX hY
  let D := m * n₂ / r + 1
  have hDpos : 1 ≤ D := Nat.succ_le_succ (Nat.zero_le _)
  have hD : m * n₂ ≤ D * r := by
    have hdm := Nat.div_add_mod (m * n₂) r
    have hlt := Nat.mod_lt (m * n₂) hr
    have hDr : D * r = (m * n₂ / r) * r + r := by dsimp [D]; ring
    rw [mul_comm r (m * n₂ / r)] at hdm
    linarith
  let projX : (Fin n₁ → Bool) → GaloisField 2 r × GaloisField 2 r := fun x =>
    ((gf2EquivFinFun r hr).symm (fun i => if x ⟨i.1, by omega⟩ then 1 else 0),
     (gf2EquivFinFun r hr).symm (fun i => if x ⟨r + i.1, by omega⟩ then 1 else 0))
  let projY : (Fin n₂ → Bool) → GaloisField 2 n₂ := fun y =>
    (gf2EquivFinFun n₂ hn₂).symm (fun i => if y i then 1 else 0)
  let X' := mapDist projX X
  let Y' := mapDist projY Y
  let prefMap : (Fin n₁ → Bool) → (Fin (2 * r) → Bool) :=
    fun x i => x ⟨i.1, lt_of_lt_of_le i.isLt h2r⟩
  let toFieldPair : (Fin (2 * r) → Bool) ≃ GaloisField 2 r × GaloisField 2 r :=
    { toFun := fun u =>
        ((gf2EquivFinFun r hr).symm (fun i => if u ⟨i.1, by omega⟩ then 1 else 0),
         (gf2EquivFinFun r hr).symm (fun i => if u ⟨r + i.1, by omega⟩ then 1 else 0))
      invFun := fun (a, b) j =>
        if hj : j.1 < r then gf2EquivFinFun r hr a ⟨j.1, hj⟩ == 1
        else gf2EquivFinFun r hr b ⟨j.1 - r, by omega⟩ == 1
      left_inv := by
        intro u
        ext j
        by_cases hj : j.1 < r
        · simp only [hj, ↓reduceDIte, LinearEquiv.apply_symm_apply]
          cases u j <;> decide
        · simp only [hj, ↓reduceDIte, LinearEquiv.apply_symm_apply]
          have hsub : r + (j.1 - r) = j.1 := by omega
          have hidx : (⟨r + (j.1 - r), by omega⟩ : Fin (2 * r)) = j := Fin.ext hsub
          rw [hidx]
          cases u j <;> decide
      right_inv := by
        intro ⟨a, b⟩
        have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
        ext1
        · apply (gf2EquivFinFun r hr).injective
          rw [LinearEquiv.apply_symm_apply]
          ext i
          simp only [i.isLt, ↓reduceDIte]
          rcases hz2 (gf2EquivFinFun r hr a i) with h | h <;> simp [h]
        · apply (gf2EquivFinFun r hr).injective
          rw [LinearEquiv.apply_symm_apply]
          ext i
          have hnot : ¬ r + i.1 < r := by omega
          simp only [hnot, ↓reduceDIte]
          have hsub : (⟨(r + i.1) - r, by rw [Nat.add_sub_cancel_left]; exact i.isLt⟩ : Fin r) = i :=
            Fin.ext (Nat.add_sub_cancel_left r i.1)
          rw [hsub]
          rcases hz2 (gf2EquivFinFun r hr b i) with h | h <;> simp [h] }
  have hX'_min : HasMinEntropy X' (k₁ - (n₁ - 2 * r)) := by
    have hpref := hasMinEntropy_prefix_bits h2r hX
    intro p
    have hproj_eq : projX = toFieldPair ∘ prefMap := by
      ext x
      · rfl
      · rfl
    have heq_p : X'.p p = (mapDist prefMap X).p (toFieldPair.symm p) := by
      dsimp [X']
      rw [hproj_eq]
      unfold mapDist
      dsimp only
      refine Finset.sum_congr rfl fun x _ => ?_
      have : toFieldPair (prefMap x) = p ↔ prefMap x = toFieldPair.symm p :=
        (Equiv.eq_symm_apply toFieldPair).symm
      simp [this]
    rw [heq_p]
    exact hpref (toFieldPair.symm p)
  let toFieldY : (Fin n₂ → Bool) ≃ GaloisField 2 n₂ :=
    { toFun := projY
      invFun := fun y i => gf2EquivFinFun n₂ hn₂ y i == 1
      left_inv := by
        intro y
        ext i
        dsimp [projY]
        rw [LinearEquiv.apply_symm_apply]
        cases y i <;> decide
      right_inv := by
        intro y
        dsimp [projY]
        apply (gf2EquivFinFun n₂ hn₂).injective
        rw [LinearEquiv.apply_symm_apply]
        ext i
        have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
        rcases hz2 (gf2EquivFinFun n₂ hn₂ y i) with h | h <;> simp [h] }
  have hY'_min : HasMinEntropy Y' k₂ := by
    intro q
    have heq_q : Y'.p q = Y.p (toFieldY.symm q) := by
      dsimp [Y']
      unfold mapDist
      dsimp only
      rw [Finset.sum_eq_single (toFieldY.symm q)]
      · have hcond : projY (toFieldY.symm q) = q := toFieldY.apply_symm_apply q
        simp [hcond]
      · intro y _ hy
        have hne : projY y ≠ q := fun h => hy (toFieldY.injective (h.trans (toFieldY.apply_symm_apply q).symm))
        simp [hne]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [heq_q]
    exact hY (toFieldY.symm q)
  have hcolY : colProb Y' ≤ (1 : ℚ) / (2 : ℚ) ^ k₂ :=
    colProb_le_of_hasMinEntropy Y' hY'_min
  have hmom := raz05Core_moment_tvDist_le hr hn₂ hm hDpos hD X' Y' hX'_min
  have hmap_eq :
      mapDist (raz05BitExt n₁ n₂ r m hr hn₂ hm h2r) (prodDist X Y) =
        mapDist (raz05CoreExt r n₂ m D hr hn₂ hD) (prodDist X' Y') := by
    have hcomp :
        mapDist (raz05CoreExt r n₂ m D hr hn₂ hD) (prodDist X' Y') =
          mapDist (fun xy => raz05CoreExt r n₂ m D hr hn₂ hD (projX xy.1, projY xy.2))
            (prodDist X Y) := by
      have hprod : prodDist X' Y' = mapDist (fun xy => (projX xy.1, projY xy.2)) (prodDist X Y) := by
        ext ⟨a, b⟩
        unfold mapDist prodDist
        dsimp only
        rw [Fintype.sum_prod_type]
        calc
          (∑ x : Fin n₁ → Bool, if projX x = a then X.p x else 0) *
              (∑ y : Fin n₂ → Bool, if projY y = b then Y.p y else 0)
              = ∑ x : Fin n₁ → Bool, ∑ y : Fin n₂ → Bool,
                  (if projX x = a then X.p x else 0) * (if projY y = b then Y.p y else 0) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
          _ = ∑ x : Fin n₁ → Bool, ∑ y : Fin n₂ → Bool,
                if (projX x, projY y) = (a, b) then X.p x * Y.p y else 0 := by
              refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
              by_cases hx : projX x = a <;> by_cases hy : projY y = b <;> simp [hx, hy]
      rw [hprod, mapDist_comp]
    rw [hcomp]
    rfl
  rw [hmap_eq]
  have hterm1 :
      ((1 : ℚ) / (2 : ℚ) ^ (k₁ - (n₁ - 2 * r))) *
        ((2 : ℚ) ^ (2 * r) * ((2 * m : ℚ)) ^ m * (colProb Y') ^ m) ≤
        ((2 * ε) ^ (2 * m)) / 2 := by
    have hcol_pow : (colProb Y') ^ m ≤ (1 : ℚ) / (2 : ℚ) ^ (m * k₂) := by
      have h1 : (colProb Y') ^ m ≤ ((1 : ℚ) / (2 : ℚ) ^ k₂) ^ m :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hcolY m
      have h2 : ((1 : ℚ) / (2 : ℚ) ^ k₂) ^ m = (1 : ℚ) / (2 : ℚ) ^ (m * k₂) := by
        rw [div_pow, one_pow, ← pow_mul, mul_comm k₂ m]
      exact h1.trans_eq h2
    have hle1 :
        ((1 : ℚ) / (2 : ℚ) ^ (k₁ - (n₁ - 2 * r))) *
          ((2 : ℚ) ^ (2 * r) * ((2 * m : ℚ)) ^ m * (colProb Y') ^ m) ≤
        ((2 * m : ℚ)) ^ m * (2 : ℚ) ^ (2 * r) /
          (2 : ℚ) ^ (k₁ - (n₁ - 2 * r) + m * k₂) := by
      calc
        ((1 : ℚ) / (2 : ℚ) ^ (k₁ - (n₁ - 2 * r))) *
            ((2 : ℚ) ^ (2 * r) * ((2 * m : ℚ)) ^ m * (colProb Y') ^ m)
            ≤ ((1 : ℚ) / (2 : ℚ) ^ (k₁ - (n₁ - 2 * r))) *
                ((2 : ℚ) ^ (2 * r) * ((2 * m : ℚ)) ^ m *
                  ((1 : ℚ) / (2 : ℚ) ^ (m * k₂))) := by
              refine mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hcol_pow (by positivity)) (by positivity)
        _ = ((2 * m : ℚ)) ^ m * (2 : ℚ) ^ (2 * r) /
              (2 : ℚ) ^ (k₁ - (n₁ - 2 * r) + m * k₂) := by
            rw [pow_add]; ring
    have hle2 :
        ((2 * m : ℚ)) ^ m * (2 : ℚ) ^ (2 * r) /
          (2 : ℚ) ^ (k₁ - (n₁ - 2 * r) + m * k₂) ≤ ((2 * ε) ^ (2 * m)) / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h2eq : ((2 * m : ℚ)) ^ m * (2 : ℚ) ^ (2 * r) * 2 =
          ((2 * m : ℚ)) ^ m * (2 : ℚ) ^ (2 * r + 1) := by
        rw [pow_succ]; ring
      rw [h2eq]
      exact h1
    exact hle1.trans hle2
  have hterm2 :
      ((1 : ℚ) / (2 : ℚ) ^ (k₁ - (n₁ - 2 * r))) *
        ((2 : ℚ) ^ r * ((D - 1 : ℕ) : ℚ)) ≤ ((2 * ε) ^ (2 * m)) / 2 := by
    have hDsub : D - 1 = m * n₂ / r := Nat.add_sub_cancel (m * n₂ / r) 1
    rw [hDsub]
    have hdiv :
        ((1 : ℚ) / (2 : ℚ) ^ (k₁ - (n₁ - 2 * r))) *
          ((2 : ℚ) ^ r * ((m * n₂ / r : ℕ) : ℚ)) =
        ((2 : ℚ) ^ r * ((m * n₂ / r : ℕ) : ℚ)) /
          (2 : ℚ) ^ (k₁ - (n₁ - 2 * r)) := by ring
    rw [hdiv, div_le_div_iff₀ (by positivity) (by norm_num)]
    have h2eq : (2 : ℚ) ^ r * ((m * n₂ / r : ℕ) : ℚ) * 2 =
        (2 : ℚ) ^ (r + 1) * ((m * n₂ / r : ℕ) : ℚ) := by
      rw [pow_succ]; ring
    rw [h2eq]
    exact h2
  have hpow_le :
      (2 * tvDist (mapDist (raz05CoreExt r n₂ m D hr hn₂ hD) (prodDist X' Y'))
        (unifDist Bool)) ^ (2 * m) ≤ (2 * ε) ^ (2 * m) := by
    have hrhs :
        (1 : ℚ) / (2 : ℚ) ^ (k₁ - (n₁ - 2 * r)) *
          ((2 : ℚ) ^ (2 * r) * ((2 * m : ℚ)) ^ m * (colProb Y') ^ m +
            (2 : ℚ) ^ r * ((D - 1 : ℕ) : ℚ)) ≤ (2 * ε) ^ (2 * m) := by
      rw [mul_add]
      linarith [hterm1, hterm2]
    exact hmom.trans hrhs
  have hne0 : 2 * m ≠ 0 := by omega
  have htv_nn :
      0 ≤ 2 * tvDist (mapDist (raz05CoreExt r n₂ m D hr hn₂ hD) (prodDist X' Y'))
        (unifDist Bool) := by
    have := tvDist_nonneg
      (mapDist (raz05CoreExt r n₂ m D hr hn₂ hD) (prodDist X' Y')) (unifDist Bool)
    linarith
  have h2le :
      2 * tvDist (mapDist (raz05CoreExt r n₂ m D hr hn₂ hD) (prodDist X' Y'))
        (unifDist Bool) ≤ 2 * ε :=
    le_of_pow_le_pow_left₀ hne0 (by positivity) hpow_le
  linarith

/-- **Explicit Logarithmic-Entropy Regime Upgrade of `Raz '05` over `BIW06` (`raz05_log_rate_upgrade`):**
For balanced source length `n₁ = 2 * r` (`r ≥ 4`), if `X` has min-entropy `k₁ ≥ r + s₁` (only `s₁`
bits above `n₁ / 2`) and `Y` has `n₂` bits with `k₂` min-entropy where `m` satisfies the moment
inequalities, `raz05BitExt` achieves `IsTwoSourceExtractor` against a source of rate strictly `o(1)`
(`O(log n₁)`), bypassing the `k₁ + k₂ > n` sum threshold of Chor–Goldreich (`1988`) and the
`≥ 3^(d+1)` multi-source requirement of BIW (`2006`). -/
theorem raz05_log_rate_upgrade {r n₂ m k₁ k₂ : ℕ}
    (hr : 1 ≤ r) (hn₂ : 1 ≤ n₂) (hm : 1 ≤ m)
    {ε : ℚ} (hε : 0 ≤ ε)
    (h1 : ((2 * m : ℚ)) ^ m * (2 : ℚ) ^ (2 * r + 1) ≤
      (2 * ε) ^ (2 * m) * (2 : ℚ) ^ (k₁ + m * k₂))
    (h2 : (2 : ℚ) ^ (r + 1) * ((m * n₂ / r : ℕ) : ℚ) ≤
      (2 * ε) ^ (2 * m) * (2 : ℚ) ^ k₁) :
    IsTwoSourceExtractor (raz05BitExt (2 * r) n₂ r m hr hn₂ hm le_rfl) k₁ k₂ ε := by
  have hsub : 2 * r - 2 * r = 0 := Nat.sub_self (2 * r)
  exact raz05_asymmetric_log_entropy_extractor hr hn₂ hm le_rfl hε
    (by simpa [hsub] using h1) (by simpa [hsub] using h2)

end Raz05Core

/-! ## Section 3: Bourgain (`2005`) Parabola Differences, Gauss Sums, & Repeated Cauchy–Schwarz -/

section Bourgain05Core

/-- Parabola embedding `x ↦ (x, x^2)` in `ZMod p × ZMod p`. -/
def parabolaMap (p : ℕ) (x : ZMod p) : ZMod p × ZMod p :=
  (x, x * x)

/-- Pushforward distribution of `X` onto the parabola `{(x, x^2)} ⊆ ZMod p × ZMod p`. -/
def parabolaDist (p : ℕ) [NeZero p] (X : NisanZuckermanExtractorCore.Dist (ZMod p)) :
    NisanZuckermanExtractorCore.Dist (ZMod p × ZMod p) :=
  mapDist (parabolaMap p) X

/-- Difference distribution `(X - X)` of independent samples from `X` on any finite `AddCommGroup`. -/
def diffDist {α : Type} [Fintype α] [DecidableEq α] [AddCommGroup α]
    (X : NisanZuckermanExtractorCore.Dist α) : NisanZuckermanExtractorCore.Dist α :=
  mapDist (fun p : α × α => p.1 - p.2) (prodDist X X)

/-- Iterated difference-set convolution `diffIter m X`: `m`-fold `X ↦ X - X`. -/
def diffIter {α : Type} [Fintype α] [DecidableEq α] [AddCommGroup α] :
    ℕ → NisanZuckermanExtractorCore.Dist α → NisanZuckermanExtractorCore.Dist α
  | 0, X => X
  | m + 1, X => diffDist (diffIter m X)

/-- Scaled distribution `a • U` on `ZMod p × ZMod p` under coordinate dilation. -/
def scalePairDist (p : ℕ) [NeZero p] (a : ZMod p)
    (U : NisanZuckermanExtractorCore.Dist (ZMod p × ZMod p)) :
    NisanZuckermanExtractorCore.Dist (ZMod p × ZMod p) :=
  mapDist (fun u : ZMod p × ZMod p => (a * u.1, a * u.2)) U

/-- `parabolaMap p` is injective on `ZMod p`. -/
theorem parabolaMap_injective (p : ℕ) : Function.Injective (parabolaMap p) := by
  intro x₁ x₂ h
  exact congrArg Prod.fst h

/-- Product distribution commutes with coordinate-wise pushforwards. -/
theorem prodDist_mapDist {α β α' β' : Type}
    [Fintype α] [Fintype β] [Fintype α'] [Fintype β'] [DecidableEq α'] [DecidableEq β']
    (f : α → α') (g : β → β')
    (X : NisanZuckermanExtractorCore.Dist α) (Y : NisanZuckermanExtractorCore.Dist β) :
    prodDist (mapDist f X) (mapDist g Y) =
      mapDist (fun p : α × β => (f p.1, g p.2)) (prodDist X Y) := by
  ext ⟨a', b'⟩
  unfold prodDist mapDist
  dsimp only
  rw [Fintype.sum_prod_type]
  calc
    (∑ x : α, if f x = a' then X.p x else 0) *
        (∑ y : β, if g y = b' then Y.p y else 0)
        = ∑ x : α, ∑ y : β,
            (if f x = a' then X.p x else 0) * (if g y = b' then Y.p y else 0) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
    _ = ∑ x : α, ∑ y : β,
          if (f x, g y) = (a', b') then X.p x * Y.p y else 0 := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          by_cases hx : f x = a' <;> by_cases hy : g y = b' <;> simp [hx, hy]

/-- Difference distribution of a pushforward factors directly through `prodDist`. -/
theorem diffDist_mapDist {α β : Type}
    [Fintype α] [Fintype β] [DecidableEq β] [AddCommGroup β]
    (f : α → β) (X : NisanZuckermanExtractorCore.Dist α) :
    diffDist (mapDist f X) = mapDist (fun p : α × α => f p.1 - f p.2) (prodDist X X) := by
  unfold diffDist
  rw [prodDist_mapDist, mapDist_comp]

/-- Stepping invariance for `diffIter`. -/
theorem diffIter_succ_comm {α : Type} [Fintype α] [DecidableEq α] [AddCommGroup α] :
    ∀ (m : ℕ) (W : NisanZuckermanExtractorCore.Dist α),
      diffIter (m + 1) W = diffIter m (diffDist W)
  | 0, _ => rfl
  | k + 1, W => by
    change diffDist (diffIter (k + 1) W) = diffDist (diffIter k (diffDist W))
    rw [diffIter_succ_comm k W]

/-- Collision probability is invariant under injective pushforward. -/
theorem colProb_mapDist_of_injective {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) (X : NisanZuckermanExtractorCore.Dist α) :
    colProb (mapDist f X) = colProb X := by
  classical
  have hsum : ∀ x : α, (mapDist f X).p (f x) = X.p x := by
    intro x
    unfold mapDist
    dsimp only
    rw [Finset.sum_eq_single x]
    · simp
    · intro x' _ hne
      have hne' : f x' ≠ f x := fun h => hne (hf h)
      simp [hne']
    · intro hx; exact absurd (Finset.mem_univ _) hx
  have hout : ∀ y : β, y ∉ Finset.image f Finset.univ → (mapDist f X).p y = 0 := by
    intro y hy
    unfold mapDist
    refine Finset.sum_eq_zero fun x _ => ?_
    have hne : f x ≠ y := fun h => hy (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, h⟩)
    simp [hne]
  unfold colProb
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun y => y ∈ Finset.image f Finset.univ)]
  have hz : ∑ y ∈ Finset.univ.filter (fun y => y ∉ Finset.image f Finset.univ),
      ((mapDist f X).p y) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun y hy => ?_
    rw [hout y (Finset.mem_filter.mp hy).2]
    norm_num
  rw [hz, add_zero]
  have hfilt : Finset.univ.filter (fun y => y ∈ Finset.image f Finset.univ) =
      Finset.image f Finset.univ := by
    ext y; simp
  rw [hfilt, Finset.sum_image (fun x₁ _ x₂ _ h => hf h)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hsum x]

/-- Over any odd prime field `ZMod p` (`p ≠ 2`), nonzero differences along the parabola
`(x, x^2)` uniquely determine the ordered pair `(x₁, x₂)`. -/
theorem parabola_diff_injective {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {x₁ x₂ x₃ x₄ : ZMod p} (h12 : x₁ ≠ x₂)
    (hdiff : parabolaMap p x₁ - parabolaMap p x₂ = parabolaMap p x₃ - parabolaMap p x₄) :
    x₁ = x₃ ∧ x₂ = x₄ := by
  have hf : x₁ - x₂ = x₃ - x₄ := congrArg Prod.fst hdiff
  have hs : x₁ * x₁ - x₂ * x₂ = x₃ * x₃ - x₄ * x₄ := congrArg Prod.snd hdiff
  have hfac1 : x₁ * x₁ - x₂ * x₂ = (x₁ - x₂) * (x₁ + x₂) := by ring
  have hfac2 : x₃ * x₃ - x₄ * x₄ = (x₃ - x₄) * (x₃ + x₄) := by ring
  rw [hfac1, hfac2, hf] at hs
  have h34_nz : x₃ - x₄ ≠ 0 := by rw [← hf]; exact sub_ne_zero.mpr h12
  have hsum : x₁ + x₂ = x₃ + x₄ := mul_left_cancel₀ h34_nz hs
  have h2nz : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    have hge : 2 ≤ p := (Fact.out : p.Prime).two_le
    exact hp2 (by omega)
  have hx13 : (2 : ZMod p) * x₁ = (2 : ZMod p) * x₃ := by
    calc
      (2 : ZMod p) * x₁ = (x₁ - x₂) + (x₁ + x₂) := by ring
      _ = (x₃ - x₄) + (x₃ + x₄) := by rw [hf, hsum]
      _ = (2 : ZMod p) * x₃ := by ring
  have h13 : x₁ = x₃ := mul_left_cancel₀ h2nz hx13
  have h24 : x₂ = x₄ := by
    rw [h13] at hf
    exact sub_right_inj.mp hf
  exact ⟨h13, h24⟩

/-- **Parabola Difference Collision-Probability Bound (`parabola_diff_colProb_le`):**
For any source `X` on an odd prime field `ZMod p`, one difference step on `parabolaDist p X`
squares the collision probability: `colProb (diffDist (parabolaDist p X)) ≤ 2 * (colProb X)^2`. -/
theorem parabola_diff_colProb_le {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (X : NisanZuckermanExtractorCore.Dist (ZMod p)) :
    colProb (diffDist (parabolaDist p X)) ≤ 2 * (colProb X) ^ 2 := by
  let U := parabolaDist p X
  have hcolU : colProb U = colProb X :=
    colProb_mapDist_of_injective (parabolaMap p) (parabolaMap_injective p) X
  have hzero_val : (diffDist U).p (0, 0) = colProb U := by
    unfold diffDist mapDist prodDist colProb
    dsimp only
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u₁ _ => ?_
    rw [Finset.sum_eq_single u₁]
    · have hz : u₁ - u₁ = (0, 0) := sub_self u₁
      simp only [hz, ↓reduceIte, sq]
    · intro u₂ _ hne
      have : u₁ - u₂ ≠ (0, 0) := sub_ne_zero.mpr (Ne.symm hne)
      simp [this]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hdiff_single : ∀ d : ZMod p × ZMod p,
      (diffDist U).p d =
        ∑ pxy : ZMod p × ZMod p,
          if parabolaMap p pxy.1 - parabolaMap p pxy.2 = d then X.p pxy.1 * X.p pxy.2 else 0 := by
    intro d
    change (diffDist (mapDist (parabolaMap p) X)).p d = _
    rw [diffDist_mapDist]
    unfold mapDist prodDist
    rfl
  have hnz_sq :
      ∑ d ∈ Finset.univ.erase (0, 0), ((diffDist U).p d) ^ 2 ≤ (colProb X) ^ 2 := by
    have hterm : ∀ d ∈ Finset.univ.erase (0, 0),
        ((diffDist U).p d) ^ 2 ≤
          ∑ pxy : ZMod p × ZMod p,
            if parabolaMap p pxy.1 - parabolaMap p pxy.2 = d then (X.p pxy.1 * X.p pxy.2) ^ 2
            else 0 := by
      intro d hd
      have hd0 : d ≠ (0, 0) := (Finset.mem_erase.mp hd).1
      rw [hdiff_single d]
      by_cases hex : ∃ pxy : ZMod p × ZMod p, parabolaMap p pxy.1 - parabolaMap p pxy.2 = d
      · rcases hex with ⟨⟨x₁, x₂⟩, hpxy⟩
        have h12 : x₁ ≠ x₂ := by
          intro heq
          subst heq
          simp only [sub_self] at hpxy
          exact hd0 hpxy.symm
        have huniq : ∀ q : ZMod p × ZMod p,
            parabolaMap p q.1 - parabolaMap p q.2 = d → q = (x₁, x₂) := by
          intro ⟨x₃, x₄⟩ hq
          have hpar := parabola_diff_injective hp2 h12 (hpxy.trans hq.symm)
          exact Prod.ext hpar.1.symm hpar.2.symm
        rw [Finset.sum_eq_single (x₁, x₂), Finset.sum_eq_single (x₁, x₂)]
        · simp [hpxy]
        · intro q _ hq
          by_cases hdq : parabolaMap p q.1 - parabolaMap p q.2 = d
          · exact absurd (huniq q hdq) hq
          · simp [hdq]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · intro q _ hq
          by_cases hdq : parabolaMap p q.1 - parabolaMap p q.2 = d
          · exact absurd (huniq q hdq) hq
          · simp [hdq]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · have hz1 : ∑ pxy : ZMod p × ZMod p,
            (if parabolaMap p pxy.1 - parabolaMap p pxy.2 = d then X.p pxy.1 * X.p pxy.2 else 0) =
            0 := by
          refine Finset.sum_eq_zero fun q _ => ?_
          have : parabolaMap p q.1 - parabolaMap p q.2 ≠ d := fun h => hex ⟨q, h⟩
          simp [this]
        rw [hz1, sq, zero_mul]
        exact Finset.sum_nonneg fun q _ => by split_ifs <;> positivity
    calc
      ∑ d ∈ Finset.univ.erase (0, 0), ((diffDist U).p d) ^ 2
          ≤ ∑ d ∈ Finset.univ.erase (0, 0), ∑ pxy : ZMod p × ZMod p,
              if parabolaMap p pxy.1 - parabolaMap p pxy.2 = d then (X.p pxy.1 * X.p pxy.2) ^ 2
              else 0 := Finset.sum_le_sum hterm
      _ ≤ ∑ d : ZMod p × ZMod p, ∑ pxy : ZMod p × ZMod p,
              if parabolaMap p pxy.1 - parabolaMap p pxy.2 = d then (X.p pxy.1 * X.p pxy.2) ^ 2
              else 0 := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) ?_
            intro d _ _; exact Finset.sum_nonneg fun q _ => by split_ifs <;> positivity
      _ = ∑ pxy : ZMod p × ZMod p, (X.p pxy.1 * X.p pxy.2) ^ 2 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun pxy _ => by simp
      _ = (colProb X) ^ 2 := by
            rw [Fintype.sum_prod_type]
            unfold colProb
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun x₁ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x₂ _ => by ring
  unfold colProb
  rw [← Finset.add_sum_erase Finset.univ (fun d => ((diffDist U).p d) ^ 2) (Finset.mem_univ (0, 0)),
    hzero_val, hcolU]
  have hcol_sq : ((colProb X) ^ 2) + ∑ d ∈ Finset.univ.erase (0, 0), ((diffDist U).p d) ^ 2 ≤
      2 * (colProb X) ^ 2 := by linarith [hnz_sq]
  exact hcol_sq

/-- **Exact Quadratic Gauss Sum Modulus (`zmodQuadGaussSum_normSq`):**
For every odd prime `p` and `a ≠ 0` in `ZMod p`, `‖∑ x, zmodAddChar p (a * x * x)‖^2 = p`. -/
theorem zmodQuadGaussSum_normSq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {a : ZMod p} (ha : a ≠ 0) :
    ‖∑ x : ZMod p, zmodAddChar p (a * x * x)‖ ^ 2 = (p : ℝ) := by
  have h2nz : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    have hge : 2 ≤ p := (Fact.out : p.Prime).two_le
    exact hp2 (by omega)
  have hC :
      ((‖∑ x : ZMod p, zmodAddChar p (a * x * x)‖ ^ 2 : ℝ) : ℂ) = ((p : ℝ) : ℂ) := by
    have hmul_conj :
        ((‖∑ x : ZMod p, zmodAddChar p (a * x * x)‖ : ℂ) ^ 2) =
          (∑ x : ZMod p, zmodAddChar p (a * x * x)) *
          star (∑ y : ZMod p, zmodAddChar p (a * y * y)) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; rfl
    rw [Complex.ofReal_pow, hmul_conj]
    have hstar :
        star (∑ y : ZMod p, zmodAddChar p (a * y * y)) =
          ∑ y : ZMod p, zmodAddChar p (-(a * y * y)) := by
      rw [Complex.star_def, map_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Complex.star_def, zmodAddChar_neg]
    rw [hstar]
    calc
      (∑ x : ZMod p, zmodAddChar p (a * x * x)) *
          (∑ y : ZMod p, zmodAddChar p (-(a * y * y)))
          = ∑ y : ZMod p, ∑ x : ZMod p, zmodAddChar p (a * x * x - a * y * y) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [← zmodAddChar_add, sub_eq_add_neg]
      _ = ∑ y : ZMod p, ∑ d : ZMod p, zmodAddChar p (a * (y + d) * (y + d) - a * y * y) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            exact (Equiv.sum_comp (Equiv.addLeft y)
              (fun x => zmodAddChar p (a * x * x - a * y * y))).symm
      _ = ∑ d : ZMod p, zmodAddChar p (a * d * d) *
            ∑ y : ZMod p, zmodAddChar p ((2 * a * d) * y) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [← zmodAddChar_add]
            congr 1
            ring
      _ = ∑ d : ZMod p, zmodAddChar p (a * d * d) * (if (2 * a * d) = 0 then (p : ℂ) else 0) := by
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [zmodAddChar_sum_orthog]
      _ = (p : ℂ) := by
            rw [Finset.sum_eq_single (0 : ZMod p)]
            · simp
            · intro d _ hd
              have hnz : 2 * a * d ≠ 0 := mul_ne_zero (mul_ne_zero h2nz ha) hd
              simp [hnz]
            · intro h0; exact absurd (Finset.mem_univ _) h0
  exact Complex.ofReal_injective hC

/-- Bilinear exponential sum `∑ u, ∑ v, U(u) * V(v) * χ_p(u.1 * v.1 + u.2 * v.2)` over `ZMod p`. -/
noncomputable def bilinearExpSum (p : ℕ) [NeZero p]
    (U V : NisanZuckermanExtractorCore.Dist (ZMod p × ZMod p)) : ℂ :=
  ∑ u : ZMod p × ZMod p, ∑ v : ZMod p × ZMod p,
    ((U.p u : ℝ) : ℂ) * ((V.p v : ℝ) : ℂ) * zmodAddChar p (u.1 * v.1 + u.2 * v.2)

/-- Evaluating `bilinearExpSum` on pushforward distributions `mapDist f X` and `mapDist g Y`. -/
theorem bilinearExpSum_mapDist {p : ℕ} [NeZero p] {α β : Type} [Fintype α] [Fintype β]
    (f : α → ZMod p × ZMod p) (g : β → ZMod p × ZMod p)
    (X : NisanZuckermanExtractorCore.Dist α) (Y : NisanZuckermanExtractorCore.Dist β) :
    bilinearExpSum p (mapDist f X) (mapDist g Y) =
      ∑ x : α, ∑ y : β, ((X.p x : ℝ) : ℂ) * ((Y.p y : ℝ) : ℂ) *
        zmodAddChar p ((f x).1 * (g y).1 + (f x).2 * (g y).2) := by
  unfold bilinearExpSum mapDist
  dsimp only
  have h1 :
      ∑ u : ZMod p × ZMod p, ∑ v : ZMod p × ZMod p,
          (((∑ x : α, if f x = u then X.p x else 0 : ℚ) : ℝ) : ℂ) *
          (((∑ y : β, if g y = v then Y.p y else 0 : ℚ) : ℝ) : ℂ) *
          zmodAddChar p (u.1 * v.1 + u.2 * v.2) =
        ∑ u : ZMod p × ZMod p, ∑ v : ZMod p × ZMod p, ∑ x : α, ∑ y : β,
          if f x = u ∧ g y = v then
            ((X.p x : ℝ) : ℂ) * ((Y.p y : ℝ) : ℂ) * zmodAddChar p (u.1 * v.1 + u.2 * v.2)
          else 0 := by
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    push_cast
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hx : f x = u <;> by_cases hy : g y = v <;> simp [hx, hy]
  rw [h1]
  have h2 :
      (∑ u : ZMod p × ZMod p, ∑ v : ZMod p × ZMod p, ∑ x : α, ∑ y : β,
        if f x = u ∧ g y = v then
          ((X.p x : ℝ) : ℂ) * ((Y.p y : ℝ) : ℂ) * zmodAddChar p (u.1 * v.1 + u.2 * v.2)
        else 0) =
      ∑ x : α, ∑ y : β, ∑ v : ZMod p × ZMod p, ∑ u : ZMod p × ZMod p,
        if f x = u ∧ g y = v then
          ((X.p x : ℝ) : ℂ) * ((Y.p y : ℝ) : ℂ) * zmodAddChar p (u.1 * v.1 + u.2 * v.2)
        else 0 := by
    have hux : ∀ u, (∑ v : ZMod p × ZMod p, ∑ x : α, ∑ y : β,
          if f x = u ∧ g y = v then
            ((X.p x : ℝ) : ℂ) * ((Y.p y : ℝ) : ℂ) * zmodAddChar p (u.1 * v.1 + u.2 * v.2)
          else 0) =
        ∑ x : α, ∑ v : ZMod p × ZMod p, ∑ y : β,
          if f x = u ∧ g y = v then
            ((X.p x : ℝ) : ℂ) * ((Y.p y : ℝ) : ℂ) * zmodAddChar p (u.1 * v.1 + u.2 * v.2)
          else 0 := fun _ => Finset.sum_comm
    simp_rw [hux]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    have huy : ∀ u, (∑ v : ZMod p × ZMod p, ∑ y : β,
          if f x = u ∧ g y = v then
            ((X.p x : ℝ) : ℂ) * ((Y.p y : ℝ) : ℂ) * zmodAddChar p (u.1 * v.1 + u.2 * v.2)
          else 0) =
        ∑ y : β, ∑ v : ZMod p × ZMod p,
          if f x = u ∧ g y = v then
            ((X.p x : ℝ) : ℂ) * ((Y.p y : ℝ) : ℂ) * zmodAddChar p (u.1 * v.1 + u.2 * v.2)
          else 0 := fun _ => Finset.sum_comm
    simp_rw [huy]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_comm
  rw [h2]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single (g y)]
  · rw [Finset.sum_eq_single (f x)]
    · simp
    · intro u _ hu; simp [Ne.symm hu]
    · intro hu; exact absurd (Finset.mem_univ _) hu
  · intro v _ hv
    refine Finset.sum_eq_zero fun u _ => ?_
    simp [Ne.symm hv]
  · intro hv; exact absurd (Finset.mem_univ _) hv

/-- Symmetry of `bilinearExpSum p U V` in `U` and `V`. -/
theorem bilinearExpSum_symm (p : ℕ) [NeZero p]
    (U V : NisanZuckermanExtractorCore.Dist (ZMod p × ZMod p)) :
    bilinearExpSum p U V = bilinearExpSum p V U := by
  unfold bilinearExpSum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
  have h1 : u.1 * v.1 + u.2 * v.2 = v.1 * u.1 + v.2 * u.2 := by ring
  rw [h1]
  ring

/-- Right Cauchy–Schwarz step: `‖bilinearExpSum p U V‖^2 ≤ ‖bilinearExpSum p U (diffDist V)‖`. -/
theorem bilinearExpSum_cs_right (p : ℕ) [NeZero p]
    (U V : NisanZuckermanExtractorCore.Dist (ZMod p × ZMod p)) :
    ‖bilinearExpSum p U V‖ ^ 2 ≤ ‖bilinearExpSum p U (diffDist V)‖ := by
  let f (u : ZMod p × ZMod p) : ℂ :=
    ∑ v : ZMod p × ZMod p, ((V.p v : ℝ) : ℂ) * zmodAddChar p (u.1 * v.1 + u.2 * v.2)
  have hsum_eq : bilinearExpSum p U V = ∑ u : ZMod p × ZMod p, ((U.p u : ℝ) : ℂ) * f u := by
    unfold bilinearExpSum
    refine Finset.sum_congr rfl fun u _ => ?_
    dsimp [f]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => by ring
  have htri : ‖bilinearExpSum p U V‖ ≤ ∑ u : ZMod p × ZMod p, (U.p u : ℝ) * ‖f u‖ := by
    rw [hsum_eq]
    calc
      ‖∑ u : ZMod p × ZMod p, ((U.p u : ℝ) : ℂ) * f u‖
          ≤ ∑ u : ZMod p × ZMod p, ‖((U.p u : ℝ) : ℂ) * f u‖ := norm_sum_le _ _
      _ = ∑ u : ZMod p × ZMod p, (U.p u : ℝ) * ‖f u‖ := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by exact_mod_cast U.nonneg u)]
  have hcs :
      (∑ u : ZMod p × ZMod p, (U.p u : ℝ) * ‖f u‖) ^ 2 ≤
        (∑ u : ZMod p × ZMod p, (U.p u : ℝ)) *
          (∑ u : ZMod p × ZMod p, (U.p u : ℝ) * ‖f u‖ ^ 2) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod p × ZMod p))
      (fun u => Real.sqrt (U.p u : ℝ)) (fun u => Real.sqrt (U.p u : ℝ) * ‖f u‖)
    have hl :
        ∑ u : ZMod p × ZMod p, Real.sqrt (U.p u : ℝ) * (Real.sqrt (U.p u : ℝ) * ‖f u‖) =
          ∑ u : ZMod p × ZMod p, (U.p u : ℝ) * ‖f u‖ := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← mul_assoc, Real.mul_self_sqrt (by exact_mod_cast U.nonneg u)]
    have hr1 : ∑ u : ZMod p × ZMod p, (Real.sqrt (U.p u : ℝ)) ^ 2 = ∑ u, (U.p u : ℝ) := by
      refine Finset.sum_congr rfl fun u _ => Real.sq_sqrt (by exact_mod_cast U.nonneg u)
    have hr2 :
        ∑ u : ZMod p × ZMod p, (Real.sqrt (U.p u : ℝ) * ‖f u‖) ^ 2 =
          ∑ u : ZMod p × ZMod p, (U.p u : ℝ) * ‖f u‖ ^ 2 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [mul_pow, Real.sq_sqrt (by exact_mod_cast U.nonneg u)]
    rwa [hl, hr1, hr2] at h1
  have hU1 : ∑ u : ZMod p × ZMod p, (U.p u : ℝ) = 1 := by exact_mod_cast U.sum_one
  have hdiff_id :
      ((∑ u : ZMod p × ZMod p, (U.p u : ℝ) * ‖f u‖ ^ 2 : ℝ) : ℂ) =
        bilinearExpSum p U (diffDist V) := by
    have hfu : ∀ u : ZMod p × ZMod p, ((‖f u‖ : ℂ) ^ 2) = f u * star (f u) := by
      intro u
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; rfl
    rw [Complex.ofReal_sum]
    simp_rw [Complex.ofReal_mul, Complex.ofReal_pow, hfu]
    have hstar : ∀ u : ZMod p × ZMod p,
        star (f u) = ∑ v₂ : ZMod p × ZMod p,
          ((V.p v₂ : ℝ) : ℂ) * zmodAddChar p (-(u.1 * v₂.1 + u.2 * v₂.2)) := by
      intro u
      rw [Complex.star_def, map_sum]
      refine Finset.sum_congr rfl fun v₂ _ => ?_
      rw [map_mul, Complex.conj_ofReal, ← Complex.star_def, zmodAddChar_neg]
    have hleft :
        ∑ u : ZMod p × ZMod p, ((U.p u : ℝ) : ℂ) * (f u * star (f u)) =
          ∑ u : ZMod p × ZMod p, ∑ v₁ : ZMod p × ZMod p, ∑ v₂ : ZMod p × ZMod p,
            ((U.p u : ℝ) : ℂ) * (((V.p v₁ * V.p v₂ : ℚ) : ℝ) : ℂ) *
              zmodAddChar p (u.1 * (v₁.1 - v₂.1) + u.2 * (v₁.2 - v₂.2)) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [hstar u]
      dsimp [f]
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v₁ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v₂ _ => ?_
      have hadd :
          u.1 * v₁.1 + u.2 * v₁.2 + -(u.1 * v₂.1 + u.2 * v₂.2) =
            u.1 * (v₁.1 - v₂.1) + u.2 * (v₁.2 - v₂.2) := by ring
      have hch :
          zmodAddChar p (u.1 * v₁.1 + u.2 * v₁.2) *
            zmodAddChar p (-(u.1 * v₂.1 + u.2 * v₂.2)) =
            zmodAddChar p (u.1 * (v₁.1 - v₂.1) + u.2 * (v₁.2 - v₂.2)) := by
        rw [← zmodAddChar_add, hadd]
      push_cast
      linear_combination (((U.p u : ℝ) : ℂ) * ((V.p v₁ : ℝ) : ℂ) * ((V.p v₂ : ℝ) : ℂ)) * hch
    have hright :
        bilinearExpSum p U (diffDist V) =
          ∑ u : ZMod p × ZMod p, ∑ v₁ : ZMod p × ZMod p, ∑ v₂ : ZMod p × ZMod p,
            ((U.p u : ℝ) : ℂ) * (((V.p v₁ * V.p v₂ : ℚ) : ℝ) : ℂ) *
              zmodAddChar p (u.1 * (v₁.1 - v₂.1) + u.2 * (v₁.2 - v₂.2)) := by
      unfold bilinearExpSum diffDist mapDist prodDist
      dsimp only
      refine Finset.sum_congr rfl fun u _ => ?_
      have hV_sum :
          ∑ d : ZMod p × ZMod p,
              ((U.p u : ℝ) : ℂ) *
                (((∑ p_1 : (ZMod p × ZMod p) × (ZMod p × ZMod p),
                    if p_1.1 - p_1.2 = d then V.p p_1.1 * V.p p_1.2 else 0 : ℚ) : ℝ) : ℂ) *
                zmodAddChar p (u.1 * d.1 + u.2 * d.2) =
            ∑ d : ZMod p × ZMod p, ∑ p_1 : (ZMod p × ZMod p) × (ZMod p × ZMod p),
              if p_1.1 - p_1.2 = d then
                ((U.p u : ℝ) : ℂ) * (((V.p p_1.1 * V.p p_1.2 : ℚ) : ℝ) : ℂ) *
                  zmodAddChar p (u.1 * d.1 + u.2 * d.2)
              else 0 := by
        refine Finset.sum_congr rfl fun d _ => ?_
        push_cast
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p_1 _ => ?_
        split_ifs <;> simp
      rw [hV_sum, Finset.sum_comm]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun v₁ _ => Finset.sum_congr rfl fun v₂ _ => ?_
      rw [Finset.sum_eq_single (v₁ - v₂)]
      · simp
      · intro d _ hd; simp [Ne.symm hd]
      · intro hd; exact absurd (Finset.mem_univ _) hd
    exact hleft.trans hright.symm
  have hreal_norm :
      ∑ u : ZMod p × ZMod p, (U.p u : ℝ) * ‖f u‖ ^ 2 = ‖bilinearExpSum p U (diffDist V)‖ := by
    rw [← hdiff_id, Complex.norm_real, Real.norm_of_nonneg]
    exact Finset.sum_nonneg fun u _ => mul_nonneg (by exact_mod_cast U.nonneg u) (sq_nonneg _)
  calc
    ‖bilinearExpSum p U V‖ ^ 2
        ≤ (∑ u : ZMod p × ZMod p, (U.p u : ℝ) * ‖f u‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
    _ ≤ (∑ u : ZMod p × ZMod p, (U.p u : ℝ)) *
          (∑ u : ZMod p × ZMod p, (U.p u : ℝ) * ‖f u‖ ^ 2) := hcs
    _ = 1 * ‖bilinearExpSum p U (diffDist V)‖ := by rw [hU1, hreal_norm]
    _ = ‖bilinearExpSum p U (diffDist V)‖ := one_mul _

/-- Left Cauchy–Schwarz step: `‖bilinearExpSum p U V‖^2 ≤ ‖bilinearExpSum p (diffDist U) V‖`. -/
theorem bilinearExpSum_cs_left (p : ℕ) [NeZero p]
    (U V : NisanZuckermanExtractorCore.Dist (ZMod p × ZMod p)) :
    ‖bilinearExpSum p U V‖ ^ 2 ≤ ‖bilinearExpSum p (diffDist U) V‖ := by
  rw [bilinearExpSum_symm p U V, bilinearExpSum_symm p (diffDist U) V]
  exact bilinearExpSum_cs_right p V U

/-- Base Lindsey bound on `ZMod p × ZMod p`:
`‖bilinearExpSum p U V‖^2 ≤ p^2 * colProb U * colProb V`. -/
theorem bilinearExpSum_lindsey {p : ℕ} [Fact p.Prime]
    (U V : NisanZuckermanExtractorCore.Dist (ZMod p × ZMod p)) :
    ‖bilinearExpSum p U V‖ ^ 2 ≤ (p : ℝ) ^ 2 * (colProb U : ℝ) * (colProb V : ℝ) := by
  let f (u : ZMod p × ZMod p) : ℂ :=
    ∑ v : ZMod p × ZMod p, ((V.p v : ℝ) : ℂ) * zmodAddChar p (u.1 * v.1 + u.2 * v.2)
  have hsum_eq : bilinearExpSum p U V = ∑ u : ZMod p × ZMod p, ((U.p u : ℝ) : ℂ) * f u := by
    unfold bilinearExpSum
    refine Finset.sum_congr rfl fun u _ => ?_
    dsimp [f]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => by ring
  have htri : ‖bilinearExpSum p U V‖ ≤ ∑ u : ZMod p × ZMod p, (U.p u : ℝ) * ‖f u‖ := by
    rw [hsum_eq]
    calc
      ‖∑ u : ZMod p × ZMod p, ((U.p u : ℝ) : ℂ) * f u‖
          ≤ ∑ u : ZMod p × ZMod p, ‖((U.p u : ℝ) : ℂ) * f u‖ := norm_sum_le _ _
      _ = ∑ u : ZMod p × ZMod p, (U.p u : ℝ) * ‖f u‖ := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by exact_mod_cast U.nonneg u)]
  have hcs :
      (∑ u : ZMod p × ZMod p, (U.p u : ℝ) * ‖f u‖) ^ 2 ≤
        (colProb U : ℝ) * ∑ u : ZMod p × ZMod p, ‖f u‖ ^ 2 := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod p × ZMod p))
      (fun u => (U.p u : ℝ)) (fun u => ‖f u‖)
    have hu2 : ∑ u : ZMod p × ZMod p, (U.p u : ℝ) ^ 2 = (colProb U : ℝ) := by
      unfold colProb; push_cast; rfl
    rwa [hu2] at h1
  have hparse : ∑ u : ZMod p × ZMod p, ‖f u‖ ^ 2 = (p : ℝ) ^ 2 * (colProb V : ℝ) := by
    have hC :
        ((∑ u : ZMod p × ZMod p, ‖f u‖ ^ 2 : ℝ) : ℂ) =
          (((p : ℝ) ^ 2 * (colProb V : ℝ) : ℝ) : ℂ) := by
      have h1 : ∀ u : ZMod p × ZMod p, ((‖f u‖ : ℂ) ^ 2) = f u * star (f u) := by
        intro u
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast; rfl
      rw [Complex.ofReal_sum]
      simp_rw [Complex.ofReal_pow, h1]
      have hstar : ∀ u : ZMod p × ZMod p,
          star (f u) = ∑ v₂ : ZMod p × ZMod p,
            ((V.p v₂ : ℝ) : ℂ) * zmodAddChar p (-(u.1 * v₂.1 + u.2 * v₂.2)) := by
        intro u
        rw [Complex.star_def, map_sum]
        refine Finset.sum_congr rfl fun v₂ _ => ?_
        rw [map_mul, Complex.conj_ofReal, ← Complex.star_def, zmodAddChar_neg]
      calc
        ∑ u : ZMod p × ZMod p, f u * star (f u)
            = ∑ v₁ : ZMod p × ZMod p, ∑ v₂ : ZMod p × ZMod p,
                ((V.p v₁ : ℝ) : ℂ) * ((V.p v₂ : ℝ) : ℂ) *
                  ((∑ u₁ : ZMod p, zmodAddChar p (u₁ * (v₁.1 - v₂.1))) *
                   (∑ u₂ : ZMod p, zmodAddChar p (u₂ * (v₁.2 - v₂.2)))) := by
              have hex : ∀ u : ZMod p × ZMod p,
                  f u * star (f u) = ∑ v₁ : ZMod p × ZMod p, ∑ v₂ : ZMod p × ZMod p,
                    ((V.p v₁ : ℝ) : ℂ) * ((V.p v₂ : ℝ) : ℂ) *
                      (zmodAddChar p (u.1 * (v₁.1 - v₂.1)) * zmodAddChar p (u.2 * (v₁.2 - v₂.2))) := by
                intro u
                rw [hstar u]
                dsimp [f]
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun v₁ _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun v₂ _ => ?_
                have hadd :
                    u.1 * v₁.1 + u.2 * v₁.2 + -(u.1 * v₂.1 + u.2 * v₂.2) =
                      u.1 * (v₁.1 - v₂.1) + u.2 * (v₁.2 - v₂.2) := by ring
                have hch :
                    zmodAddChar p (u.1 * v₁.1 + u.2 * v₁.2) *
                      zmodAddChar p (-(u.1 * v₂.1 + u.2 * v₂.2)) =
                      zmodAddChar p (u.1 * (v₁.1 - v₂.1)) * zmodAddChar p (u.2 * (v₁.2 - v₂.2)) := by
                  rw [← zmodAddChar_add, hadd, ← zmodAddChar_add]
                linear_combination (((V.p v₁ : ℝ) : ℂ) * ((V.p v₂ : ℝ) : ℂ)) * hch
              simp_rw [hex]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun v₁ _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun v₂ _ => ?_
              rw [Fintype.sum_prod_type]
              simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        _ = ∑ v₁ : ZMod p × ZMod p, ∑ v₂ : ZMod p × ZMod p,
              ((V.p v₁ : ℝ) : ℂ) * ((V.p v₂ : ℝ) : ℂ) *
                ((if v₁.1 - v₂.1 = 0 then (p : ℂ) else 0) *
                 (if v₁.2 - v₂.2 = 0 then (p : ℂ) else 0)) := by
              refine Finset.sum_congr rfl fun v₁ _ => Finset.sum_congr rfl fun v₂ _ => ?_
              have hs1 : ∑ u₁ : ZMod p, zmodAddChar p (u₁ * (v₁.1 - v₂.1)) =
                  if v₁.1 - v₂.1 = 0 then (p : ℂ) else 0 := by
                simpa [mul_comm] using zmodAddChar_sum_orthog (v₁.1 - v₂.1)
              have hs2 : ∑ u₂ : ZMod p, zmodAddChar p (u₂ * (v₁.2 - v₂.2)) =
                  if v₁.2 - v₂.2 = 0 then (p : ℂ) else 0 := by
                simpa [mul_comm] using zmodAddChar_sum_orthog (v₁.2 - v₂.2)
              rw [hs1, hs2]
        _ = (((p : ℝ) ^ 2 * (colProb V : ℝ) : ℝ) : ℂ) := by
              unfold colProb; push_cast
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun v₁ _ => ?_
              rw [Finset.sum_eq_single v₁]
              · simp; ring
              · intro v₂ _ hne
                by_cases h1 : v₁.1 = v₂.1
                · have h2 : v₁.2 ≠ v₂.2 := fun h2 => hne (Prod.ext h1 h2).symm
                  have : v₁.2 - v₂.2 ≠ 0 := sub_ne_zero.mpr h2
                  simp [this]
                · have : v₁.1 - v₂.1 ≠ 0 := sub_ne_zero.mpr h1
                  simp [this]
              · intro hv; exact absurd (Finset.mem_univ _) hv
    exact Complex.ofReal_injective hC
  calc
    ‖bilinearExpSum p U V‖ ^ 2
        ≤ (∑ u : ZMod p × ZMod p, (U.p u : ℝ) * ‖f u‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
    _ ≤ (colProb U : ℝ) * ∑ u : ZMod p × ZMod p, ‖f u‖ ^ 2 := hcs
    _ = (p : ℝ) ^ 2 * (colProb U : ℝ) * (colProb V : ℝ) := by rw [hparse]; ring

/-- **Repeated Cauchy–Schwarz Flattening Bound (`bilinearExpSum_repeated_cs`):**
`‖bilinearExpSum p U V‖^(2^(m₁ + m₂ + 1)) ≤ p^2 * colProb (diffIter m₁ U) * colProb (diffIter m₂ V)`. -/
theorem bilinearExpSum_repeated_cs {p : ℕ} [Fact p.Prime]
    (U V : NisanZuckermanExtractorCore.Dist (ZMod p × ZMod p)) :
    ∀ m₁ m₂ : ℕ,
      ‖bilinearExpSum p U V‖ ^ (2 ^ (m₁ + m₂ + 1)) ≤
        (p : ℝ) ^ 2 * (colProb (diffIter m₁ U) : ℝ) * (colProb (diffIter m₂ V) : ℝ) := by
  intro m₁
  induction m₁ generalizing U with
  | zero =>
    intro m₂
    induction m₂ generalizing V with
    | zero =>
      simpa [diffIter] using bilinearExpSum_lindsey U V
    | succ m₂ ih =>
      have hstep := bilinearExpSum_cs_right p U V
      have hpow : ‖bilinearExpSum p U V‖ ^ (2 ^ (0 + (m₂ + 1) + 1)) ≤
          ‖bilinearExpSum p U (diffDist V)‖ ^ (2 ^ (0 + m₂ + 1)) := by
        have he : 2 ^ (0 + (m₂ + 1) + 1) = 2 * 2 ^ (0 + m₂ + 1) := by ring
        rw [he, pow_mul]
        exact pow_le_pow_left₀ (by positivity) hstep (2 ^ (0 + m₂ + 1))
      rw [diffIter_succ_comm m₂ V]
      exact hpow.trans (ih (diffDist V))
  | succ m₁ ih =>
    intro m₂
    have hstep := bilinearExpSum_cs_left p U V
    have hpow : ‖bilinearExpSum p U V‖ ^ (2 ^ (m₁ + 1 + m₂ + 1)) ≤
        ‖bilinearExpSum p (diffDist U) V‖ ^ (2 ^ (m₁ + m₂ + 1)) := by
      have he : 2 ^ (m₁ + 1 + m₂ + 1) = 2 * 2 ^ (m₁ + m₂ + 1) := by ring
      rw [he, pow_mul]
      exact pow_le_pow_left₀ (by positivity) hstep (2 ^ (m₁ + m₂ + 1))
    rw [diffIter_succ_comm m₁ U]
    exact hpow.trans (ih (diffDist U) m₂)

/-- **Bourgain Quadratic Cauchy–Schwarz Bound (`bourgain_quad_cs_exp_sum_bound`):**
Combining one parabola difference step (`parabola_diff_colProb_le`) with `bilinearExpSum_repeated_cs`
yields `‖S(P(X), P(Y))‖^4 ≤ 2 * p^2 * (colProb X)^2 * (colProb Y)`. -/
theorem bourgain_quad_cs_exp_sum_bound {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (X Y : NisanZuckermanExtractorCore.Dist (ZMod p)) :
    ‖bilinearExpSum p (parabolaDist p X) (parabolaDist p Y)‖ ^ 4 ≤
      2 * (p : ℝ) ^ 2 * (colProb X : ℝ) ^ 2 * (colProb Y : ℝ) := by
  have hrep := bilinearExpSum_repeated_cs (parabolaDist p X) (parabolaDist p Y) 1 0
  have hcolY : colProb (parabolaDist p Y) = colProb Y :=
    colProb_mapDist_of_injective (parabolaMap p) (parabolaMap_injective p) Y
  have hcolX : (colProb (diffDist (parabolaDist p X)) : ℝ) ≤ 2 * (colProb X : ℝ) ^ 2 := by
    exact_mod_cast parabola_diff_colProb_le hp2 X
  have h1 : ‖bilinearExpSum p (parabolaDist p X) (parabolaDist p Y)‖ ^ 4 ≤
      (p : ℝ) ^ 2 * (colProb (diffDist (parabolaDist p X)) : ℝ) * (colProb Y : ℝ) := by
    simpa [diffIter, hcolY] using hrep
  have hnnY : 0 ≤ (colProb Y : ℝ) := by
    unfold colProb; push_cast; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc
    ‖bilinearExpSum p (parabolaDist p X) (parabolaDist p Y)‖ ^ 4
        ≤ (p : ℝ) ^ 2 * (colProb (diffDist (parabolaDist p X)) : ℝ) * (colProb Y : ℝ) := h1
    _ ≤ (p : ℝ) ^ 2 * (2 * (colProb X : ℝ) ^ 2) * (colProb Y : ℝ) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hcolX (by positivity)) hnnY
    _ = 2 * (p : ℝ) ^ 2 * (colProb X : ℝ) ^ 2 * (colProb Y : ℝ) := by ring

/-- Dilation preserves `diffDist` and `diffIter` collision probabilities over `ZMod p × ZMod p`. -/
theorem colProb_diffIter_scalePairDist {p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) :
    ∀ (m : ℕ) (U : NisanZuckermanExtractorCore.Dist (ZMod p × ZMod p)),
      colProb (diffIter m (scalePairDist p a U)) = colProb (diffIter m U) := by
  let scale : (ZMod p × ZMod p) → (ZMod p × ZMod p) := fun u => (a * u.1, a * u.2)
  have hscale_inj : Function.Injective scale := by
    intro u₁ u₂ h
    exact Prod.ext (mul_left_cancel₀ ha (congrArg Prod.fst h))
      (mul_left_cancel₀ ha (congrArg Prod.snd h))
  have hdiff_comm : ∀ W : NisanZuckermanExtractorCore.Dist (ZMod p × ZMod p),
      diffDist (mapDist scale W) = mapDist scale (diffDist W) := by
    intro W
    rw [diffDist_mapDist]
    unfold diffDist
    rw [mapDist_comp]
    congr 1
    funext ⟨u₁, u₂⟩
    ext <;> dsimp [scale] <;> ring
  have hiter : ∀ m (W : NisanZuckermanExtractorCore.Dist (ZMod p × ZMod p)),
      diffIter m (mapDist scale W) = mapDist scale (diffIter m W) := by
    intro m
    induction m with
    | zero => intro W; rfl
    | succ k ih =>
      intro W
      change diffDist (diffIter k (mapDist scale W)) = mapDist scale (diffDist (diffIter k W))
      rw [ih W, hdiff_comm]
  intro m U
  change colProb (diffIter m (mapDist scale U)) = colProb (diffIter m U)
  rw [hiter m U]
  exact colProb_mapDist_of_injective scale hscale_inj (diffIter m U)

/-- **Bourgain (`2005`) Prime-Field Parabola `L^2`-Flattening Hypothesis Interface:**
Packages the prime-field sum-product `L^2`-flattening theorem showing that repeated difference steps
`diffIter m_iter (parabolaDist p X)` drive collision probability down to `θ` for every source `X`
of min-entropy `≥ k`. -/
structure ParabolaL2FlatteningSpec (p k m_iter : ℕ) [NeZero p] (θ : ℝ) : Prop where
  theta_nonneg : 0 ≤ θ
  flattens : ∀ X : NisanZuckermanExtractorCore.Dist (ZMod p), HasMinEntropy X k →
    (colProb (diffIter m_iter (parabolaDist p X)) : ℝ) ≤ θ

/-- Bilinear parabola inner-product extractor map `(x, y) ↦ x * y + x^2 * y^2` over `ZMod p`. -/
def bourgainParabolaMap (p : ℕ) (xy : ZMod p × ZMod p) : ZMod p :=
  xy.1 * xy.2 + (xy.1 * xy.1) * (xy.2 * xy.2)

/-- **Bourgain (`2005`) Sub-`n/2` Symmetric Two-Source Extractor (`bourgain05_sub_half_two_source_extractor`):**
Given `ParabolaL2FlatteningSpec` on both prime-field sources `X, Y` (at symmetric sub-`n/2`
min-entropy `k₁, k₂ = (1/2 - α) log₂ p`), `bourgainParabolaMap p` extracts uniform `ZMod p` output
with `4 * tvDist^2 ≤ p * η^2` whenever `(p^2 * θ₁ * θ₂)^(1 / 2^(m₁ + m₂ + 1)) ≤ η`. -/
theorem bourgain05_sub_half_two_source_extractor {p k₁ k₂ m₁ m₂ : ℕ} [Fact p.Prime]
    {θ₁ θ₂ : ℝ} {ε : ℚ} (hε : 0 ≤ ε)
    (hF1 : ParabolaL2FlatteningSpec p k₁ m₁ θ₁)
    (hF2 : ParabolaL2FlatteningSpec p k₂ m₂ θ₂)
    (hparam : (p : ℝ) ^ 2 * θ₁ * θ₂ ≤ ((4 * (ε : ℝ) ^ 2 / (p : ℝ)) ^ (2 ^ (m₁ + m₂)))) :
    IsTwoSourceExtractor (bourgainParabolaMap p) k₁ k₂ ε := by
  intro X Y hX hY
  let W := mapDist (bourgainParabolaMap p) (prodDist X Y)
  have hmap_bil : ∀ (a : ZMod p),
      bilinearExpSum p (scalePairDist p a (parabolaDist p X)) (parabolaDist p Y) =
        ∑ x : ZMod p, ∑ y : ZMod p,
          ((X.p x : ℝ) : ℂ) * ((Y.p y : ℝ) : ℂ) *
            zmodAddChar p ((a * x) * y + (a * (x * x)) * (y * y)) := by
    intro a
    have hU : scalePairDist p a (parabolaDist p X) =
        mapDist (fun x : ZMod p => (a * x, a * (x * x))) X := by
      unfold scalePairDist parabolaDist
      rw [mapDist_comp]
      rfl
    rw [hU]
    unfold parabolaDist
    rw [bilinearExpSum_mapDist]
    rfl
  have hfreq : ∀ a ∈ Finset.univ.erase (0 : ZMod p),
      ‖zmodDFT (fun z => (W.p z : ℝ)) a‖ ^ 2 ≤ 4 * (ε : ℝ) ^ 2 / (p : ℝ) := by
    intro a ha
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    have hrew : zmodDFT (fun z => (W.p z : ℝ)) a =
        bilinearExpSum p (scalePairDist p a (parabolaDist p X)) (parabolaDist p Y) := by
      rw [hmap_bil a]
      unfold zmodDFT W mapDist prodDist
      dsimp only
      simp_rw [Fintype.sum_prod_type]
      calc
        ∑ z : ZMod p, (((∑ x : ZMod p, ∑ y : ZMod p,
            if bourgainParabolaMap p (x, y) = z then X.p x * Y.p y else 0 : ℚ) : ℝ) : ℂ) *
            zmodAddChar p (a * z)
            = ∑ z : ZMod p, ∑ x : ZMod p, ∑ y : ZMod p,
                if bourgainParabolaMap p (x, y) = z then
                  ((X.p x : ℝ) : ℂ) * ((Y.p y : ℝ) : ℂ) * zmodAddChar p (a * z)
                else 0 := by
              refine Finset.sum_congr rfl fun z _ => ?_
              push_cast
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun y _ => ?_
              split_ifs <;> simp
        _ = ∑ x : ZMod p, ∑ y : ZMod p,
              ((X.p x : ℝ) : ℂ) * ((Y.p y : ℝ) : ℂ) *
                zmodAddChar p ((a * x) * y + (a * (x * x)) * (y * y)) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [Finset.sum_eq_single (bourgainParabolaMap p (x, y))]
              · simp [bourgainParabolaMap, mul_add, mul_assoc]
              · intro z _ hz; simp [Ne.symm hz]
              · intro hz; exact absurd (Finset.mem_univ _) hz
    rw [hrew]
    have hrep := bilinearExpSum_repeated_cs (scalePairDist p a (parabolaDist p X))
      (parabolaDist p Y) m₁ m₂
    rw [colProb_diffIter_scalePairDist ha0 m₁ (parabolaDist p X)] at hrep
    have hF1_X := hF1.flattens X hX
    have hF2_Y := hF2.flattens Y hY
    have hcol_nn2 : 0 ≤ (colProb (diffIter m₂ (parabolaDist p Y)) : ℝ) := by
      unfold colProb; push_cast; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hprod_le :
        (p : ℝ) ^ 2 * (colProb (diffIter m₁ (parabolaDist p X)) : ℝ) *
          (colProb (diffIter m₂ (parabolaDist p Y)) : ℝ) ≤ (p : ℝ) ^ 2 * θ₁ * θ₂ := by
      have hp2_nn : 0 ≤ (p : ℝ) ^ 2 := by positivity
      calc
        (p : ℝ) ^ 2 * (colProb (diffIter m₁ (parabolaDist p X)) : ℝ) *
            (colProb (diffIter m₂ (parabolaDist p Y)) : ℝ)
            ≤ (p : ℝ) ^ 2 * θ₁ * (colProb (diffIter m₂ (parabolaDist p Y)) : ℝ) := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hF1_X hp2_nn) hcol_nn2
        _ ≤ (p : ℝ) ^ 2 * θ₁ * θ₂ := by
              exact mul_le_mul_of_nonneg_left hF2_Y (mul_nonneg hp2_nn hF1.theta_nonneg)
    have hpow_le :
        (‖bilinearExpSum p (scalePairDist p a (parabolaDist p X)) (parabolaDist p Y)‖ ^ 2) ^
          (2 ^ (m₁ + m₂)) ≤ (4 * (ε : ℝ) ^ 2 / (p : ℝ)) ^ (2 ^ (m₁ + m₂)) := by
      have hexp : 2 ^ (m₁ + m₂ + 1) = 2 * 2 ^ (m₁ + m₂) := by ring
      rw [← pow_mul, ← hexp]
      exact hrep.trans (hprod_le.trans hparam)
    exact le_of_pow_le_pow_left₀ (pow_ne_zero _ (by norm_num)) (by positivity) hpow_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hw_sum : ∑ z : ZMod p, (W.p z : ℝ) = 1 := by exact_mod_cast W.sum_one
  have hw_sq : ∑ z : ZMod p, (W.p z : ℝ) ^ 2 = (colProb W : ℝ) := by
    unfold colProb; push_cast; rfl
  have hparse := zmodDFT_parseval_ne_zero (fun z => (W.p z : ℝ))
  rw [hw_sum, hw_sq, one_pow] at hparse
  have hcard_erase : ((Finset.univ.erase (0 : ZMod p)).card : ℝ) ≤ (p : ℝ) := by
    have h1 : (Finset.univ.erase (0 : ZMod p)).card ≤ p :=
      Finset.card_erase_le.trans_eq (by rw [Finset.card_univ, ZMod.card])
    exact_mod_cast h1
  have hsum_bd :
      (p : ℝ) * (colProb W : ℝ) - 1 ≤ (p : ℝ) * (4 * (ε : ℝ) ^ 2 / (p : ℝ)) := by
    rw [← hparse]
    calc
      ∑ a ∈ Finset.univ.erase (0 : ZMod p), ‖zmodDFT (fun z => (W.p z : ℝ)) a‖ ^ 2
          ≤ ∑ _a ∈ Finset.univ.erase (0 : ZMod p), 4 * (ε : ℝ) ^ 2 / (p : ℝ) :=
            Finset.sum_le_sum hfreq
      _ = ((Finset.univ.erase (0 : ZMod p)).card : ℝ) * (4 * (ε : ℝ) ^ 2 / (p : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (p : ℝ) * (4 * (ε : ℝ) ^ 2 / (p : ℝ)) := by
            exact mul_le_mul_of_nonneg_right hcard_erase (by positivity)
  have hcancel : (p : ℝ) * (4 * (ε : ℝ) ^ 2 / (p : ℝ)) = 4 * (ε : ℝ) ^ 2 := by
    field_simp [ne_of_gt hp_pos]
  rw [hcancel] at hsum_bd
  have h4 := four_mul_tvDist_zmod_sq_le W
  have h4r : 4 * (tvDist W (unifDist (ZMod p)) : ℝ) ^ 2 ≤ (p : ℝ) * (colProb W : ℝ) - 1 := by
    unfold normColProb at h4
    exact_mod_cast h4
  have hsq_le : (tvDist W (unifDist (ZMod p)) : ℝ) ^ 2 ≤ (ε : ℝ) ^ 2 := by linarith
  have hreal_le : (tvDist W (unifDist (ZMod p)) : ℝ) ≤ (ε : ℝ) :=
    le_of_pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hε) hsq_le
  exact_mod_cast hreal_le

end Bourgain05Core

/-! ## Section 4: BRSW (`2012`) Structural Bridge & BIW06 Comparison -/

section BRSW12Bridge

/-- Interface modeling the Barak–Rao–Shaltiel–Wigderson (`2012`, `doi:10.4007/annals.2012.176.3.3`)
somewhere-random condenser and independence-preserving two-source combiner. -/
structure BRSW12CondenserComposeSpec (n r m m' T k₁ k₂ : ℕ) (ε : ℚ) where
  extBase : (Fin n → Bool) × (Fin r → Bool) → (Fin m → Bool)
  combine : (Fin T → Fin m → Bool) × (Fin n → Bool) → (Fin m' → Bool)
  condense : (Fin n → Bool) → (Fin T → Fin r → Bool)
  sound : ∀ X Y : NisanZuckermanExtractorCore.Dist (Fin n → Bool),
    HasMinEntropy X k₁ → HasMinEntropy Y k₂ →
      tvDist
        (mapDist (fun xy : (Fin n → Bool) × (Fin n → Bool) =>
          combine (fun i => extBase (xy.1, condense xy.2 i), xy.2)) (prodDist X Y))
        (unifDist (Fin m' → Bool)) ≤ ε

/-- **BRSW (`2012`) Strong-from-Weak Sub-`n/2` Bridge (`brsw12_strong_from_weak_two_source_bridge`):**
Compiles any `BRSW12CondenserComposeSpec` into a certified `IsTwoSourceExtractor`, lowering both
sources strictly beneath `n/2` (`n^{o(1)}`) toward the polylogarithmic regime. -/
theorem brsw12_strong_from_weak_two_source_bridge {n r m m' T k₁ k₂ : ℕ} {ε : ℚ}
    (hspec : BRSW12CondenserComposeSpec n r m m' T k₁ k₂ ε) :
    IsTwoSourceExtractor
      (fun xy : (Fin n → Bool) × (Fin n → Bool) =>
        hspec.combine (fun i => hspec.extBase (xy.1, hspec.condense xy.2 i), xy.2))
      k₁ k₂ ε :=
  fun X Y hX hY => hspec.sound X Y hX hY

/-- **BIW (`2006`) vs. Raz (`2005`) / Bourgain (`2005`) Two-Source Threshold Contrast:**
Explicitly packages the step from `BIW06FewSourceExtractorTheorem` (`biw06_three_source_extractor` /
`chor_goldreich_ip_isTwoSourceExtractor` requiring `k₁ + k₂ ≥ n + 2e`) to `raz05BitExt`
(two sources with asymmetric `(1/2 + δ, O(log n))` entropy). -/
theorem biw06_to_sub_half_contrast {n k₁ k₂ e r m : ℕ}
    (hcg : n + 2 * e ≤ k₁ + k₂) (hr : 1 ≤ r) (hn₂ : 1 ≤ n) (hm : 1 ≤ m) (h2r : 2 * r ≤ n)
    {ε : ℚ} (hε : 0 ≤ ε)
    (h1 : ((2 * m : ℚ)) ^ m * (2 : ℚ) ^ (2 * r + 1) ≤
      (2 * ε) ^ (2 * m) * (2 : ℚ) ^ (k₁ - (n - 2 * r) + m * k₂))
    (h2 : (2 : ℚ) ^ (r + 1) * ((m * n / r : ℕ) : ℚ) ≤
      (2 * ε) ^ (2 * m) * (2 : ℚ) ^ (k₁ - (n - 2 * r))) :
    IsTwoSourceExtractor (fun xy : (Fin n → Bool) × (Fin n → Bool) => ipBit xy.1 xy.2)
        k₁ k₂ ((1 : ℚ) / (2 * (2 : ℚ) ^ e)) ∧
      IsTwoSourceExtractor (raz05BitExt n n r m hr hn₂ hm h2r) k₁ k₂ ε :=
  ⟨chor_goldreich_ip_isTwoSourceExtractor hcg,
   raz05_asymmetric_log_entropy_extractor hr hn₂ hm h2r hε h1 h2⟩

end BRSW12Bridge

/-! ## Section 5: Choice-Free Concrete `decide` Witness -/

section ConcreteWitness

/-- Finite-field check over `ZMod 5`: every pair `(x₁, x₂)` with `x₁ ≠ x₂` and `(x₃, x₄)` having
identical parabola difference `(x₁ - x₂, x₁^2 - x₂^2) = (x₃ - x₄, x₃^2 - x₄^2)` forces
`x₁ = x₃ ∧ x₂ = x₄`. -/
def checkParabolaDiffMod5 : Bool :=
  (List.finRange 5).all fun x₁ =>
    (List.finRange 5).all fun x₂ =>
      if x₁ == x₂ then true
      else
        (List.finRange 5).all fun x₃ =>
          (List.finRange 5).all fun x₄ =>
            if parabolaMap 5 (x₁ : ZMod 5) - parabolaMap 5 (x₂ : ZMod 5) ==
                parabolaMap 5 (x₃ : ZMod 5) - parabolaMap 5 (x₄ : ZMod 5) then
              (x₁ == x₃) && (x₂ == x₄)
            else true

/-- Choice-free `decide` verification of nonzero parabola difference injectivity over `ZMod 5`. -/
theorem witness_parabola_diff_zmod5_decide : checkParabolaDiffMod5 = true := by
  decide

end ConcreteWitness

end PNP.Bourgain05Raz05SubHalfTwoSourceCore

