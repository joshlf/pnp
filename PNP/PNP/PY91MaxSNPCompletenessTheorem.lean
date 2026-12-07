/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PY91MaxSNPAndLReductionCore
import PNP.PY91ConstantApproxAndAPXCore
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Fintype.Prod

/-!
# Papadimitriou–Yannakakis Theorem 2 & 3: `MAX SNP`-Completeness Web

This module establishes the `MAX SNP`-completeness theorems of Christos H. Papadimitriou and
Mihalis Yannakakis (*"Optimization, approximation, and complexity classes"*, *J. Comput. Syst. Sci.*
43(3):425–440, 1991, `doi:10.1016/0022-0000(91)90023-x`; preliminary version in *20th ACM STOC*,
pp. 229–234, 1988, `doi:10.1145/62212.62233`):

1. **`MAX-3SAT` Completeness (`py91_max3sat_is_maxSNP_complete`):**
   Combining `max3SAT_inMaxSNP` and `py91_maxSNP0_lReduces_to_max3sat` proves that `max3SAT` is
   `MAX SNP`-complete under `L`-reductions.
2. **Bounded-Occurrence Reduction (`py91_max3sat_to_max3satB`):**
   Constructs an explicit constant-degree Gabber–Galil toroidal expander on `Fin m × Fin m` (`m²`
   vertices), proves its discrete 2D Fourier / potential-function edge expansion bound, and uses it
   to `L`-reduce `max3SAT` to `max3SATB` for a fixed uniform occurrence bound `B`.
3. **`MAX SNP`-Completeness of Bounded-Degree Independent Set (`py91_max3satB_to_maxIS_B`):**
   - `py91_max3satB_to_maxIS_B`: `(1, 1)` `L`-reduction from `max3SATB B` to `maxISB (3 * B + 2)`
     via the clause-conflict graph gadget (`py91_maxISB_is_maxSNP_complete`).

The remaining completeness reductions (`MAX-2SAT`, `MAX-NAE-3SAT`, `MAX-CUT`), PTAS equivalence
corollary (`py91_ptas_collapse`), concrete witnesses, and `L`-reduction sharpness counterexample
appear in `PNP.PY91MaxCutAndPTASCollapseTheorem`.
-/

namespace PNP.PY91

open scoped BigOperators

/-! ## Section 1: `MAX SNP`-Completeness Definition and `MAX-3SAT` Completeness -/

/-- A combinatorial maximization problem `B` is `MAX SNP`-complete (`MaxSNPComplete B`) if `B`
belongs to `InMaxSNP B` and every `MAX SNP₀` problem `maxSNP0Problem sig φ` admits an explicit
`L`-reduction to `B`. -/
structure MaxSNPComplete (B : MaxOptProblem) : Type where
  in_maxSNP : InMaxSNP B
  hard : ∀ (sig : MaxSNPSig) (φ : QFForm sig),
    Σ α β : Rat, LReduction (maxSNP0Problem sig φ) B α β

/-- Downward propagation of `MAX SNP`-completeness along any `L`-reduction `B ≤_L C` into a
problem `C` in `MAX SNP`. -/
def maxSNPComplete_of_lReduction {B C : MaxOptProblem} {α₀ β₀ : Rat}
    (hB : MaxSNPComplete B) (hC : InMaxSNP C) (hred : LReduction B C α₀ β₀) :
    MaxSNPComplete C where
  in_maxSNP := hC
  hard sig φ :=
    let ⟨α, β, r⟩ := hB.hard sig φ
    ⟨α * α₀, β * β₀, lReduction_trans r hred⟩

/-- Every `MAX SNP` problem `L`-reduces to any `MAX SNP`-complete problem `B`. -/
def maxSNP_reduces_to_of_complete {A B : MaxOptProblem} (hA : InMaxSNP A)
    (hB : MaxSNPComplete B) : Σ α β : Rat, LReduction A B α β :=
  let ⟨α, β, r⟩ := hB.hard hA.sig hA.φ
  ⟨hA.α * α, hA.β * β, lReduction_trans hA.lred r⟩

/-- **Papadimitriou–Yannakakis Theorem 2 (`MAX-3SAT` Completeness):** `max3SAT` is
`MAX SNP`-complete under `L`-reductions. -/
def py91_max3sat_is_maxSNP_complete : MaxSNPComplete max3SAT where
  in_maxSNP := max3SAT_inMaxSNP
  hard sig φ :=
    ⟨((2 ^ (2 * φ.numSAtoms) * max 1 φ.numSAtoms : Nat) : Rat), 1,
      py91_maxSNP0_lReduces_to_max3sat sig φ⟩

/-! ## Section 2: Constructive Gabber–Galil Expander and `MAX-3SAT ≤_L MAX-3SAT(B)` -/

private abbrev Grid (m : Nat) : Type := Fin m × Fin m

private def ggT1 {m : Nat} [NeZero m] (v : Grid m) : Grid m := ⟨v.1 + 2 * v.2, v.2⟩
private def ggT1Inv {m : Nat} [NeZero m] (v : Grid m) : Grid m := ⟨v.1 - 2 * v.2, v.2⟩
private def ggT2 {m : Nat} [NeZero m] (v : Grid m) : Grid m := ⟨v.1, v.2 + 2 * v.1⟩
private def ggT2Inv {m : Nat} [NeZero m] (v : Grid m) : Grid m := ⟨v.1, v.2 - 2 * v.1⟩
private def ggSx {m : Nat} [NeZero m] (v : Grid m) : Grid m := ⟨v.1 + 1, v.2⟩
private def ggSy {m : Nat} [NeZero m] (v : Grid m) : Grid m := ⟨v.1, v.2 + 1⟩

private def ggPermT1 (m : Nat) [NeZero m] : Equiv.Perm (Grid m) where
  toFun := ggT1; invFun := ggT1Inv
  left_inv v := by ext <;> simp only [ggT1, ggT1Inv, add_sub_cancel_right]
  right_inv v := by ext <;> simp only [ggT1, ggT1Inv, sub_add_cancel]

private def ggPermT2 (m : Nat) [NeZero m] : Equiv.Perm (Grid m) where
  toFun := ggT2; invFun := ggT2Inv
  left_inv v := by ext <;> simp only [ggT2, ggT2Inv, add_sub_cancel_right]
  right_inv v := by ext <;> simp only [ggT2, ggT2Inv, sub_add_cancel]

private def ggPermSx (m : Nat) [NeZero m] : Equiv.Perm (Grid m) where
  toFun := ggSx; invFun v := ⟨v.1 - 1, v.2⟩
  left_inv v := by ext <;> simp only [ggSx, add_sub_cancel_right]
  right_inv v := by ext <;> simp only [ggSx, sub_add_cancel]

private def ggPermSy (m : Nat) [NeZero m] : Equiv.Perm (Grid m) where
  toFun := ggSy; invFun v := ⟨v.1, v.2 - 1⟩
  left_inv v := by ext <;> simp only [ggSy, add_sub_cancel_right]
  right_inv v := by ext <;> simp only [ggSy, sub_add_cancel]

-- Grid root-of-unity phase `exp (2π i k / m)`.
private noncomputable def ggOmega (m : Nat) (k : Int) : Complex :=
  Complex.exp (2 * Real.pi * Complex.I * ((k : Complex) / (m : Complex)))

private lemma ggOmega_add (m : Nat) (k₁ k₂ : Int) :
    ggOmega m (k₁ + k₂) = ggOmega m k₁ * ggOmega m k₂ := by
  simp only [ggOmega, Int.cast_add, add_div, mul_add, Complex.exp_add]

private lemma ggOmega_neg (m : Nat) (k : Int) : ggOmega m (-k) = star (ggOmega m k) := by
  rw [ggOmega, ggOmega, Complex.star_def, ← Complex.exp_conj]
  congr 1; simp only [map_mul, map_div₀, Complex.conj_ofReal, Complex.conj_I, map_natCast, map_intCast,
    Complex.conj_ofNat, Int.cast_neg]; ring

private lemma ggOmega_mul_nat (m : Nat) (k : Int) (n : Nat) :
    ggOmega m (k * (n : Int)) = (ggOmega m k) ^ n := by
  induction n with
  | zero =>
      simp only [Int.natCast_zero, mul_zero, pow_zero, ggOmega, Int.cast_zero, zero_div, Complex.exp_zero]
  | succ n ih =>
      rw [Nat.cast_succ, mul_add, mul_one, ggOmega_add, ih, pow_succ]

private lemma ggOmega_mul_m (m : Nat) (hm : 0 < m) (q : Int) : ggOmega m ((m : Int) * q) = 1 := by
  have hm0 : (m : Complex) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  have h1 : 2 * Real.pi * Complex.I * ((((m : Int) * q : Int) : Complex) / (m : Complex)) =
      ((q : Complex) * (2 * Real.pi * Complex.I)) := by push_cast; field_simp [hm0]
  rw [ggOmega, h1]; exact Complex.exp_int_mul_two_pi_mul_I q

private lemma ggOmega_periodic (m : Nat) (hm : 0 < m) (k q : Int) :
    ggOmega m (k + (m : Int) * q) = ggOmega m k := by
  rw [ggOmega_add, ggOmega_mul_m m hm q, mul_one]

private lemma ggOmega_ortho (m : Nat) [NeZero m] (k : Int) :
    (∑ x : Fin m, ggOmega m (k * (x.val : Int))) = if (m : Int) ∣ k then (m : Complex) else 0 := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hmC : (m : Complex) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  split_ifs with hdiv
  · rcases hdiv with ⟨q, rfl⟩
    have hterm : ∀ x : Fin m, ggOmega m ((m : Int) * q * (x.val : Int)) = 1 := fun x => by
      rw [show (m : Int) * q * (x.val : Int) = (m : Int) * (q * (x.val : Int)) by ring]
      exact ggOmega_mul_m m hm _
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  · have hne1 : ggOmega m k ≠ 1 := by
      intro heq; rw [ggOmega, Complex.exp_eq_one_iff] at heq; rcases heq with ⟨n, hn⟩
      have h2pi : (2 * Real.pi * Complex.I : Complex) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
      have hn' : (k : Complex) / (m : Complex) = (n : Complex) :=
        mul_left_cancel₀ h2pi (by linear_combination hn)
      have hn'' : (k : Complex) = ((m * n : Int) : Complex) := by
        push_cast; field_simp [hmC] at hn'; linear_combination hn'
      exact hdiv ⟨n, Int.cast_injective hn''⟩
    have hgeom : (ggOmega m k - 1) * (∑ x : Fin m, ggOmega m (k * (x.val : Int))) = 0 := by
      have hpow : ∀ x : Fin m, ggOmega m (k * (x.val : Int)) = (ggOmega m k) ^ x.val :=
        fun x => ggOmega_mul_nat m k x.val
      simp_rw [hpow, Fin.sum_univ_eq_sum_range, sub_mul, one_mul, Finset.mul_sum]
      have hshift : (∑ x ∈ Finset.range m, ggOmega m k * (ggOmega m k) ^ x) =
          ∑ x ∈ Finset.range m, (ggOmega m k) ^ (x + 1) :=
        Finset.sum_congr rfl fun x _ => by rw [pow_succ']
      rw [hshift, ← Finset.sum_sub_distrib, Finset.sum_range_sub (fun x => (ggOmega m k) ^ x) m]
      rw [pow_zero, ← ggOmega_mul_nat m k m, mul_comm, ggOmega_mul_m m hm k, sub_self]
    exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hne1)

private noncomputable def ggChi {m : Nat} (a b x y : Fin m) : Complex :=
  ggOmega m ((a.val : Int) * (x.val : Int) + (b.val : Int) * (y.val : Int))

private noncomputable def ggDft {m : Nat} (f : Grid m → Complex) (a b : Fin m) : Complex :=
  ∑ v : Grid m, f v * star (ggChi a b v.1 v.2)

private lemma ggDft_zero_zero {m : Nat} [NeZero m] (f : Grid m → Complex) :
    ggDft f 0 0 = ∑ v : Grid m, f v := by
  simp only [ggDft, ggChi, Fin.val_zero, Int.natCast_zero, zero_mul, add_zero, ggOmega, Int.cast_zero,
    zero_div, mul_zero, Complex.exp_zero, star_one, mul_one]

private lemma int_mul_lt_bounds_eq_zero {m q d : Int} (hm : 0 < m)
    (hlo : -m < d) (hhi : d < m) (hq : m * q = d) : q = 0 := by
  by_contra hne
  rcases Int.lt_trichotomy q 0 with hn | rfl | hp
  · have : m * q ≤ -m := by
      simpa [mul_neg_one] using Int.mul_le_mul_of_nonneg_left (by omega : q ≤ -1) (le_of_lt hm)
    omega
  · exact hne rfl
  · have : m ≤ m * q := by
      simpa [mul_one] using Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ q) (le_of_lt hm)
    omega

private lemma ggChi_ortho {m : Nat} [NeZero m] (v w : Grid m) :
    (∑ p : Grid m, star (ggChi p.1 p.2 v.1 v.2) * ggChi p.1 p.2 w.1 w.2) =
      if v = w then (m : Complex) ^ 2 else 0 := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hterm : ∀ p : Grid m, star (ggChi p.1 p.2 v.1 v.2) * ggChi p.1 p.2 w.1 w.2 =
      ggOmega m (((w.1 : Int) - (v.1 : Int)) * (p.1.val : Int)) *
        ggOmega m (((w.2 : Int) - (v.2 : Int)) * (p.2.val : Int)) := fun p => by
    simp only [ggChi, ← ggOmega_neg, ← ggOmega_add]; congr 1; ring
  simp_rw [hterm, Fintype.sum_prod_type]
  rw [← Finset.sum_mul_sum Finset.univ Finset.univ
    (fun a : Fin m => ggOmega m (((w.1 : Int) - (v.1 : Int)) * (a.val : Int)))
    (fun b : Fin m => ggOmega m (((w.2 : Int) - (v.2 : Int)) * (b.val : Int)))]
  have hdiag : ∀ x x' : Fin m,
      (∑ a : Fin m, ggOmega m (((x' : Int) - (x : Int)) * (a.val : Int))) =
        if x' = x then (m : Complex) else 0 := fun x x' => by
    rw [ggOmega_ortho m ((x' : Int) - (x : Int))]
    congr 1; simp only [eq_iff_iff]; constructor
    · rintro ⟨q, hq⟩
      have hq0 := int_mul_lt_bounds_eq_zero (Int.natCast_pos.mpr hm)
        (by have := x.isLt; have := x'.isLt; omega)
        (by have := x.isLt; have := x'.isLt; omega) hq.symm
      subst hq0; simp only [mul_zero] at hq; exact Fin.ext (by omega)
    · rintro rfl; exact ⟨0, by simp only [sub_self, mul_zero]⟩
  rw [hdiag v.1 w.1, hdiag v.2 w.2]
  by_cases h1 : w.1 = v.1 <;> by_cases h2 : w.2 = v.2
  · have heq : v = w := Prod.ext h1.symm h2.symm
    simp only [heq, h1, h2, ↓reduceIte, sq]
  · have hne : v ≠ w := fun h => h2 (congrArg Prod.snd h).symm
    simp only [hne, h1, h2, ↓reduceIte, mul_zero]
  · have hne : v ≠ w := fun h => h1 (congrArg Prod.fst h).symm
    simp only [hne, h1, ↓reduceIte, zero_mul]
  · have hne : v ≠ w := fun h => h1 (congrArg Prod.fst h).symm
    simp only [hne, h1, ↓reduceIte, zero_mul]

private lemma ggDft_plancherel {m : Nat} [NeZero m] (f : Grid m → Complex) :
    (m : ℝ) ^ 2 * (∑ v : Grid m, ‖f v‖ ^ 2) = ∑ p : Grid m, ‖ggDft f p.1 p.2‖ ^ 2 := by
  suffices hC : ∑ p : Grid m, ggDft f p.1 p.2 * star (ggDft f p.1 p.2) =
      ((m : Complex) ^ 2) * (∑ v : Grid m, f v * star (f v)) by
    have hre := congrArg Complex.re hC.symm
    have h1 : ∀ z : Complex, (z * star z).re = ‖z‖ ^ 2 := fun z => by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have h2 : ((m : Complex) ^ 2) = ((((m : ℝ) ^ 2) : ℝ) : Complex) := by push_cast; ring
    rw [h2, Complex.re_ofReal_mul, Complex.re_sum, Complex.re_sum] at hre
    simp_rw [h1] at hre; exact hre
  calc ∑ p : Grid m, ggDft f p.1 p.2 * star (ggDft f p.1 p.2)
      = ∑ p : Grid m, ∑ v : Grid m, ∑ w : Grid m,
          f v * star (f w) * (star (ggChi p.1 p.2 v.1 v.2) * ggChi p.1 p.2 w.1 w.2) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        dsimp only [ggDft]; rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => ?_
        rw [star_mul, star_star]; ring
    _ = ∑ v : Grid m, ∑ w : Grid m,
          f v * star (f w) * (∑ p : Grid m, star (ggChi p.1 p.2 v.1 v.2) * ggChi p.1 p.2 w.1 w.2) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w _ => by rw [Finset.mul_sum]
    _ = ((m : Complex) ^ 2) * (∑ v : Grid m, f v * star (f v)) := by
        simp only [ggChi_ortho, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => by ring

private lemma ggDft_perm {m : Nat} [NeZero m] (f : Grid m → Complex) (T : Equiv.Perm (Grid m))
    (a b a' b' : Fin m) (k : Int)
    (hphase : ∀ v : Grid m,
      ggChi a b (T.symm v).1 (T.symm v).2 = ggOmega m (-k) * ggChi a' b' v.1 v.2) :
    ggDft (fun v => f (T v)) a b = ggOmega m k * ggDft f a' b' := by
  simp only [ggDft]
  rw [← Equiv.sum_comp T.symm]
  simp only [Equiv.apply_symm_apply, hphase, star_mul, ggOmega_neg, star_star, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => by ring

private lemma ggOmega_eq_of_dvd_sub (m : Nat) (hm : 0 < m) {k₁ k₂ : Int} (h : (m : Int) ∣ (k₁ - k₂)) :
    ggOmega m k₁ = ggOmega m k₂ := by
  rcases h with ⟨q, hq⟩; rw [show k₁ = k₂ + (m : Int) * q by omega, ggOmega_periodic m hm]

private lemma fin_val_sub_dvd {m : Nat} [NeZero m] (x y : Fin m) :
    (m : Int) ∣ (((x - y).val : Int) - ((x.val : Int) - (y.val : Int))) := by
  have hxy : ((x - y).val + y.val) % m = x.val := by
    have h := congrArg Fin.val (sub_add_cancel x y)
    rwa [Fin.val_add] at h
  have hd := Nat.div_add_mod ((x - y).val + y.val) m
  rw [hxy] at hd
  have hdZ : (m : Int) * (((x - y).val + y.val) / m : Nat) + (x.val : Int) =
      ((x - y).val : Int) + (y.val : Int) := by
    simpa [Nat.cast_add, Nat.cast_mul] using congrArg Int.ofNat hd
  refine ⟨((((x - y).val + y.val) / m : Nat) : Int), ?_⟩
  linear_combination -hdZ

private lemma fin_val_mul_dvd {m : Nat} [NeZero m] (x y : Fin m) :
    (m : Int) ∣ (((x * y).val : Int) - ((x.val : Int) * (y.val : Int))) := by
  have hd := Nat.div_add_mod (x.val * y.val) m
  rw [← Fin.val_mul] at hd
  have hdZ : (m : Int) * ((x.val * y.val) / m : Nat) + ((x * y).val : Int) =
      (x.val : Int) * (y.val : Int) := by
    simpa [Nat.cast_add, Nat.cast_mul] using congrArg Int.ofNat hd
  refine ⟨-(((x.val * y.val) / m : Nat) : Int), ?_⟩
  rw [mul_neg]; linarith

private lemma fin_val_two_mul_dvd {m : Nat} [NeZero m] (x : Fin m) :
    (m : Int) ∣ ((((2 : Fin m) * x).val : Int) - 2 * (x.val : Int)) := by
  have hmul := fin_val_mul_dvd (2 : Fin m) x
  have h2v : (2 : Fin m).val = 2 % m := rfl
  have hd := Nat.div_add_mod 2 m; rw [← h2v] at hd
  have hdiv : (m : Int) * ((2 / m : Nat) : Int) + ((2 : Fin m).val : Int) = 2 := by
    simpa [Nat.cast_add, Nat.cast_mul] using congrArg Int.ofNat hd
  rcases hmul with ⟨q, hq⟩
  refine ⟨q - ((2 / m : Nat) : Int) * (x.val : Int), ?_⟩
  linear_combination hq + (x.val : Int) * hdiv

private lemma ggOmega_zero (m : Nat) : ggOmega m 0 = 1 := by
  simp only [ggOmega, Int.cast_zero, zero_div, mul_zero, Complex.exp_zero]

private lemma ggDft_T1 {m : Nat} [NeZero m] (f : Grid m → Complex) (a b : Fin m) :
    ggDft (fun v => f (ggT1 v)) a b = ggDft f a (b - 2 * a) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  rw [← one_mul (ggDft f a (b - 2 * a)), ← ggOmega_zero m]
  change ggDft (fun v => f ((ggPermT1 m) v)) a b = ggOmega m 0 * ggDft f a (b - 2 * a)
  refine ggDft_perm f (ggPermT1 m) a b a (b - 2 * a) 0 fun v => ?_
  simp only [ggPermT1, Equiv.coe_fn_symm_mk, ggT1Inv, ggChi, neg_zero, ggOmega_zero, one_mul]
  apply ggOmega_eq_of_dvd_sub m hm
  have h1 := fin_val_sub_dvd v.1 (2 * v.2); have h2 := fin_val_two_mul_dvd v.2
  have h3 := fin_val_sub_dvd b (2 * a); have h4 := fin_val_two_mul_dvd a
  rcases h1 with ⟨q1, hq1⟩; rcases h2 with ⟨q2, hq2⟩; rcases h3 with ⟨q3, hq3⟩; rcases h4 with ⟨q4, hq4⟩
  refine ⟨(a.val : Int) * (q1 - q2) - (v.2.val : Int) * (q3 - q4), ?_⟩
  linear_combination (a.val : Int) * hq1 - (a.val : Int) * hq2 - (v.2.val : Int) * hq3 + (v.2.val : Int) * hq4

private lemma ggDft_T2 {m : Nat} [NeZero m] (f : Grid m → Complex) (a b : Fin m) :
    ggDft (fun v => f (ggT2 v)) a b = ggDft f (a - 2 * b) b := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  rw [← one_mul (ggDft f (a - 2 * b) b), ← ggOmega_zero m]
  change ggDft (fun v => f ((ggPermT2 m) v)) a b = ggOmega m 0 * ggDft f (a - 2 * b) b
  refine ggDft_perm f (ggPermT2 m) a b (a - 2 * b) b 0 fun v => ?_
  simp only [ggPermT2, Equiv.coe_fn_symm_mk, ggT2Inv, ggChi, neg_zero, ggOmega_zero, one_mul]
  apply ggOmega_eq_of_dvd_sub m hm
  have h1 := fin_val_sub_dvd v.2 (2 * v.1); have h2 := fin_val_two_mul_dvd v.1
  have h3 := fin_val_sub_dvd a (2 * b); have h4 := fin_val_two_mul_dvd b
  rcases h1 with ⟨q1, hq1⟩; rcases h2 with ⟨q2, hq2⟩; rcases h3 with ⟨q3, hq3⟩; rcases h4 with ⟨q4, hq4⟩
  refine ⟨(b.val : Int) * (q1 - q2) - (v.1.val : Int) * (q3 - q4), ?_⟩
  linear_combination (b.val : Int) * hq1 - (b.val : Int) * hq2 - (v.1.val : Int) * hq3 + (v.1.val : Int) * hq4

private lemma fin_val_one_dvd (m : Nat) [NeZero m] :
    (m : Int) ∣ (((1 : Fin m).val : Int) - 1) := by
  have h1v : (1 : Fin m).val = 1 % m := rfl
  have hd := Nat.div_add_mod 1 m; rw [← h1v] at hd
  have hdiv : (m : Int) * ((1 / m : Nat) : Int) + ((1 : Fin m).val : Int) = 1 := by
    simpa [Nat.cast_add, Nat.cast_mul] using congrArg Int.ofNat hd
  exact ⟨-((1 / m : Nat) : Int), by linarith⟩

private lemma ggDft_Sx {m : Nat} [NeZero m] (f : Grid m → Complex) (a b : Fin m) :
    ggDft (fun v => f (ggSx v)) a b = ggOmega m (a.val : Int) * ggDft f a b := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  change ggDft (fun v => f ((ggPermSx m) v)) a b = _
  refine ggDft_perm f (ggPermSx m) a b a b (a.val : Int) fun v => ?_
  simp only [ggPermSx, Equiv.coe_fn_symm_mk, ggChi, ← ggOmega_add]
  apply ggOmega_eq_of_dvd_sub m hm
  rcases fin_val_sub_dvd v.1 1 with ⟨q1, hq1⟩
  rcases fin_val_one_dvd m with ⟨q2, hq2⟩
  exact ⟨(a.val : Int) * (q1 - q2), by linear_combination (a.val : Int) * hq1 - (a.val : Int) * hq2⟩

private lemma ggDft_Sy {m : Nat} [NeZero m] (f : Grid m → Complex) (a b : Fin m) :
    ggDft (fun v => f (ggSy v)) a b = ggOmega m (b.val : Int) * ggDft f a b := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  change ggDft (fun v => f ((ggPermSy m) v)) a b = _
  refine ggDft_perm f (ggPermSy m) a b a b (b.val : Int) fun v => ?_
  simp only [ggPermSy, Equiv.coe_fn_symm_mk, ggChi, ← ggOmega_add]
  apply ggOmega_eq_of_dvd_sub m hm
  rcases fin_val_sub_dvd v.2 1 with ⟨q1, hq1⟩
  rcases fin_val_one_dvd m with ⟨q2, hq2⟩
  exact ⟨(b.val : Int) * (q1 - q2), by linear_combination (b.val : Int) * hq1 - (b.val : Int) * hq2⟩

/-- Canonical signed representative of `a : Fin m` in `(-m / 2, m / 2]`. -/
private def ggSignedRep (m : Nat) (a : Fin m) : Int :=
  if 2 * a.val ≤ m then (a.val : Int) else (a.val : Int) - (m : Int)

private lemma ggSignedRep_bounds (m : Nat) [NeZero m] (a : Fin m) :
    -(m : Int) < 2 * ggSignedRep m a ∧ 2 * ggSignedRep m a ≤ m := by
  have hlt := a.isLt; dsimp only [ggSignedRep]; split_ifs <;> omega

private lemma ggSignedRep_eq_zero_iff (m : Nat) [NeZero m] (a : Fin m) :
    ggSignedRep m a = 0 ↔ a = 0 := by
  have hlt := a.isLt; dsimp only [ggSignedRep]; split_ifs with h
  · constructor <;> intro he
    · exact Fin.ext (by rw [Fin.val_zero]; omega)
    · subst he; simp only [Fin.val_zero, Int.natCast_zero]
  · constructor <;> intro he
    · exfalso; omega
    · subst he; simp only [Fin.val_zero, mul_zero, Nat.zero_le, not_true_eq_false] at h

private lemma ggOmega_signedRep (m : Nat) [NeZero m] (a : Fin m) :
    ggOmega m (ggSignedRep m a) = ggOmega m (a.val : Int) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  dsimp only [ggSignedRep]; split_ifs
  · rfl
  · apply ggOmega_eq_of_dvd_sub m hm
    exact ⟨-1, by ring⟩

private lemma norm_exp_mul_I_sub_one_sq (θ : ℝ) :
    ‖Complex.exp ((θ : Complex) * Complex.I) - 1‖ ^ 2 = 4 * Real.sin (θ / 2) ^ 2 := by
  rw [Complex.exp_mul_I, ← Complex.normSq_eq_norm_sq]
  have hre : Complex.cos (θ : Complex) + Complex.sin (θ : Complex) * Complex.I - 1 =
      ((Real.cos θ - 1 : ℝ) : Complex) + ((Real.sin θ : ℝ) : Complex) * Complex.I := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]; push_cast; ring
  rw [hre, Complex.normSq_add_mul_I]
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring, Real.cos_sq'] at this; linarith
  have hsc := Real.sin_sq_add_cos_sq θ
  calc (Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2
      = (Real.sin θ ^ 2 + Real.cos θ ^ 2) + 1 - 2 * Real.cos θ := by ring
    _ = 4 * Real.sin (θ / 2) ^ 2 := by rw [hsc, hcos]; ring

private lemma norm_ggOmega_sub_one_sq (m : Nat) [NeZero m] (a : Fin m) :
    16 * (((ggSignedRep m a : ℝ) / (m : ℝ)) ^ 2) ≤ ‖ggOmega m (a.val : Int) - 1‖ ^ 2 := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [← ggOmega_signedRep m a]
  set k : Int := ggSignedRep m a
  set θ : ℝ := 2 * Real.pi * ((k : ℝ) / (m : ℝ))
  have harg : 2 * Real.pi * Complex.I * ((k : Complex) / (m : Complex)) = (θ : Complex) * Complex.I := by
    simp only [θ]; push_cast; ring
  rw [ggOmega, harg, norm_exp_mul_I_sub_one_sq]
  have hk_bd := ggSignedRep_bounds m a
  have hkR : |((k : Int) : ℝ)| ≤ (m : ℝ) / 2 := by
    have h1 : -(m : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast (le_of_lt hk_bd.1)
    have h2 : 2 * (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk_bd.2
    rw [abs_le]; constructor <;> linarith
  have hhalf : |θ / 2| ≤ Real.pi / 2 := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have heq : θ / 2 = Real.pi * ((k : ℝ) / (m : ℝ)) := by simp only [θ]; ring
    rw [heq, abs_mul, abs_of_pos hpi, abs_div, abs_of_pos hmR]
    calc Real.pi * (|(k : ℝ)| / (m : ℝ))
        ≤ Real.pi * (((m : ℝ) / 2) / (m : ℝ)) := by gcongr
      _ = Real.pi / 2 := by field_simp [ne_of_gt hmR]
  have hsin := Real.mul_le_sin (abs_nonneg (θ / 2)) hhalf
  have hsin_sq : ((2 / Real.pi) * |θ / 2|) ^ 2 ≤ Real.sin (θ / 2) ^ 2 := by
    have hpos : 0 ≤ (2 / Real.pi) * |θ / 2| := by positivity
    have habs : |Real.sin (θ / 2)| = Real.sin |θ / 2| := by
      rcases le_total 0 (θ / 2) with h | h
      · have hpi : θ / 2 ≤ Real.pi := by rw [abs_of_nonneg h] at hhalf; linarith [Real.pi_pos]
        rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h hpi)]
      · have hpi : -(θ / 2) ≤ Real.pi := by rw [abs_of_nonpos h] at hhalf; linarith [Real.pi_pos]
        have hs0 : 0 ≤ -Real.sin (θ / 2) := by
          rw [← Real.sin_neg]; exact Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr h) hpi
        rw [abs_of_nonpos h, Real.sin_neg, abs_of_nonpos (by linarith)]
    rw [← sq_abs (Real.sin (θ / 2)), habs]
    exact pow_le_pow_left₀ hpos hsin 2
  have heq2 : (2 / Real.pi) * |θ / 2| = 2 * |((k : Int) : ℝ)| / (m : ℝ) := by
    have heq : θ / 2 = Real.pi * ((k : ℝ) / (m : ℝ)) := by simp only [θ]; ring
    rw [heq, abs_mul, abs_of_pos Real.pi_pos, abs_div, abs_of_pos hmR]
    field_simp [Real.pi_ne_zero]
  rw [heq2, div_pow] at hsin_sq
  have heq3 : 16 * (((k : ℝ) / (m : ℝ)) ^ 2) = 4 * ((2 * |(k : ℝ)|) ^ 2 / (m : ℝ) ^ 2) := by
    rw [mul_pow, sq_abs]; ring
  linarith

private noncomputable def ggPhi (x y : ℝ) : ℝ :=
  1 / Real.sqrt (Real.sqrt (x ^ 2 + y ^ 2))

private lemma ggPhi_pos {x y : ℝ} (h : x ^ 2 + y ^ 2 ≠ 0) : 0 < ggPhi x y := by
  have hp : 0 < x ^ 2 + y ^ 2 := lt_of_le_of_ne (by positivity) h.symm
  dsimp only [ggPhi]; positivity

private lemma ggPhi_neg_left (x y : ℝ) : ggPhi (-x) y = ggPhi x y := by
  simp only [ggPhi, neg_sq]

private lemma ggPhi_neg_right (x y : ℝ) : ggPhi x (-y) = ggPhi x y := by
  simp only [ggPhi, neg_sq]

private lemma ggPhi_swap (x y : ℝ) : ggPhi x y = ggPhi y x := by
  simp only [ggPhi, add_comm (x ^ 2)]

private lemma fourthRoot_le_of_le_pow4 {x y c : ℝ} (_hx : 0 ≤ x) (hc : 0 ≤ c) (hy : 0 < y)
    (h : x ≤ y * c ^ 4) : Real.sqrt (Real.sqrt (x / y)) ≤ c := by
  have h1 : x / y ≤ c ^ 4 := (div_le_iff₀ hy).mpr (by linarith)
  have h2 : Real.sqrt (x / y) ≤ c ^ 2 := by
    rw [Real.sqrt_le_iff]; refine ⟨sq_nonneg c, ?_⟩
    rw [show (c ^ 2) ^ 2 = c ^ 4 by ring]; exact h1
  calc Real.sqrt (Real.sqrt (x / y)) ≤ Real.sqrt (c ^ 2) := Real.sqrt_le_sqrt h2
    _ = c := Real.sqrt_sq hc

private lemma gg_quad_lo_le {lo t a b c d : ℝ} (ht : lo ≤ t) (ha : 0 ≤ a)
    (hb : 0 ≤ 2 * a * lo + b) (hd : d ≤ a * lo ^ 2 + b * lo + c) : d ≤ a * t ^ 2 + b * t + c := by
  have h1 : (a * t ^ 2 + b * t + c) - (a * lo ^ 2 + b * lo + c) =
      (t - lo) * (a * (t - lo) + (2 * a * lo + b)) := by ring
  have h2 := mul_nonneg (sub_nonneg.mpr ht) (add_nonneg (mul_nonneg ha (sub_nonneg.mpr ht)) hb)
  linarith

private lemma gg_step320 {t poly : ℝ} {hi d c : Nat} (ht0 : 0 ≤ t) (hthi : t ≤ (hi : ℝ) / 8)
    (hpoly : (d : ℝ) / 320 ≤ poly) (hc : (64 + hi ^ 2) * 5 * 256 ^ 4 ≤ d * c ^ 4) :
    Real.sqrt (Real.sqrt ((1 + t ^ 2) / poly)) ≤ (c : ℝ) / 256 := by
  have hd : 0 < d := Nat.pos_of_ne_zero fun h => by
    rw [h, Nat.zero_mul] at hc; have hp : 0 < (64 + hi ^ 2) * 5 * 256 ^ 4 := by positivity
    omega
  have h1 : 1 + t ^ 2 ≤ 1 + ((hi : ℝ) / 8) ^ 2 := by
    have hsq : ((hi : ℝ) / 8) ^ 2 - t ^ 2 = ((hi : ℝ) / 8 - t) * ((hi : ℝ) / 8 + t) := by ring
    linarith [mul_nonneg (sub_nonneg.mpr hthi) (add_nonneg (le_trans ht0 hthi) ht0)]
  have hcast : (64 + (hi : ℝ) ^ 2) * 320 * (256 : ℝ) ^ 4 ≤ 64 * (d : ℝ) * (c : ℝ) ^ 4 := by
    exact_mod_cast (by linarith [Nat.mul_le_mul_left 64 hc] : (64 + hi ^ 2) * 320 * 256 ^ 4 ≤ 64 * d * c ^ 4)
  have h1c : 1 + ((hi : ℝ) / 8) ^ 2 ≤ ((d : ℝ) / 320) * ((c : ℝ) / 256) ^ 4 := by
    rw [show 1 + ((hi : ℝ) / 8) ^ 2 = (64 + (hi : ℝ) ^ 2) / 64 by ring, div_pow, ← mul_div_mul_comm,
      div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  exact fourthRoot_le_of_le_pow4 (add_nonneg zero_le_one (sq_nonneg t)) (by positivity)
    (lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr hd) (by norm_num)) hpoly)
    (le_trans h1 (le_trans h1c (mul_le_mul_of_nonneg_right hpoly (by positivity))))

private def ggD2 (lo hi : Nat) : Nat :=
  if 5 * hi ≤ 16 then 5 * (5 * hi ^ 2 + 64 - 32 * hi)
  else if 16 ≤ 5 * lo then 5 * (5 * lo ^ 2 + 64 - 32 * lo) else 64

private def ggIntvOK (lo hi c1 c2 c3 c4 : Nat) : Bool :=
  decide (lo ≤ hi) && decide (hi ≤ 8) &&
  decide ((64 + hi ^ 2) * 5 * 256 ^ 4 ≤ 5 * (5 * lo ^ 2 + 32 * lo + 64) * c1 ^ 4) &&
  decide ((64 + hi ^ 2) * 5 * 256 ^ 4 ≤ ggD2 lo hi * c2 ^ 4) &&
  decide ((64 + hi ^ 2) * 5 * 256 ^ 4 ≤ 5 * (lo ^ 2 + 32 * lo + 320) * c3 ^ 4) &&
  decide ((64 + hi ^ 2) * 5 * 256 ^ 4 ≤ 5 * (hi ^ 2 + 320 - 32 * hi) * c4 ^ 4) &&
  decide (c1 + c2 + c3 + c4 ≤ 985)

private lemma gg_quad_hi_le {hi t a b c d : ℝ} (ht : t ≤ hi) (ha : 0 ≤ a)
    (hb : 2 * a * hi + b ≤ 0) (hd : d ≤ a * hi ^ 2 + b * hi + c) : d ≤ a * t ^ 2 + b * t + c := by
  have h1 : (a * t ^ 2 + b * t + c) - (a * hi ^ 2 + b * hi + c) =
      (hi - t) * (a * (hi - t) - (2 * a * hi + b)) := by ring
  linarith [mul_nonneg (sub_nonneg.mpr ht) (add_nonneg (mul_nonneg ha (sub_nonneg.mpr ht)) (neg_nonneg.mpr hb))]

private lemma ggPhi_interval_nat {t : ℝ} (lo hi c1 c2 c3 c4 : Nat)
    (htlo : (lo : ℝ) / 8 ≤ t) (hthi : t ≤ (hi : ℝ) / 8)
    (hok : ggIntvOK lo hi c1 c2 c3 c4 = true) :
    Real.sqrt (Real.sqrt ((1 + t ^ 2) / (5 * t ^ 2 + 4 * t + 1))) +
    Real.sqrt (Real.sqrt ((1 + t ^ 2) / (5 * t ^ 2 - 4 * t + 1))) +
    Real.sqrt (Real.sqrt ((1 + t ^ 2) / (t ^ 2 + 4 * t + 5))) +
    Real.sqrt (Real.sqrt ((1 + t ^ 2) / (t ^ 2 - 4 * t + 5))) ≤ 77 / 20 := by
  simp only [ggIntvOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨_, hhi8⟩, h1c⟩, h2c⟩, h3c⟩, h4c⟩, hsum⟩
  have ht0 : 0 ≤ t := le_trans (div_nonneg (Nat.cast_nonneg lo) (by norm_num)) htlo
  have h5lt : ∀ k : Nat, 32 * k < 5 * k ^ 2 + 64 := fun k => by
    exact_mod_cast (by linarith [sq_nonneg ((k : ℝ) - 16 / 5)] : (32 : ℝ) * k < 5 * (k : ℝ) ^ 2 + 64)
  have h4le : 32 * hi ≤ hi ^ 2 + 320 := Nat.le_trans (Nat.mul_le_mul_left 32 hhi8) (by omega)
  have h1d : ((5 * (5 * lo ^ 2 + 32 * lo + 64) : Nat) : ℝ) / 320 ≤ 5 * t ^ 2 + 4 * t + 1 :=
    gg_quad_lo_le htlo (by norm_num) (by positivity) (le_of_eq (by push_cast; ring))
  have h3d : ((5 * (lo ^ 2 + 32 * lo + 320) : Nat) : ℝ) / 320 ≤ t ^ 2 + 4 * t + 5 :=
    (gg_quad_lo_le (a := 1) (b := 4) (c := 5) htlo zero_le_one (by positivity)
      (le_of_eq (by push_cast; ring))).trans_eq (by ring)
  have h4d : ((5 * (hi ^ 2 + 320 - 32 * hi) : Nat) : ℝ) / 320 ≤ t ^ 2 - 4 * t + 5 := by
    have : (hi : ℝ) ≤ 8 := by exact_mod_cast hhi8
    exact (gg_quad_hi_le (a := 1) (b := -4) (c := 5) hthi zero_le_one (by linarith)
      (le_of_eq (by rw [Nat.cast_mul, Nat.cast_sub h4le]; push_cast; ring))).trans_eq (by ring)
  have h2d : (ggD2 lo hi : ℝ) / 320 ≤ 5 * t ^ 2 - 4 * t + 1 := by
    dsimp only [ggD2]; split_ifs with hhi25 hlo25
    · have : 5 * (hi : ℝ) ≤ 16 := by exact_mod_cast hhi25
      exact (gg_quad_hi_le (a := 5) (b := -4) (c := 1) hthi (by norm_num) (by linarith)
        (le_of_eq (by rw [Nat.cast_mul, Nat.cast_sub (le_of_lt (h5lt hi))]; push_cast; ring))).trans_eq (by ring)
    · have : 16 ≤ 5 * (lo : ℝ) := by exact_mod_cast hlo25
      exact (gg_quad_lo_le (a := 5) (b := -4) (c := 1) htlo (by norm_num) (by linarith)
        (le_of_eq (by rw [Nat.cast_mul, Nat.cast_sub (le_of_lt (h5lt lo))]; push_cast; ring))).trans_eq (by ring)
    · linarith [sq_nonneg (t - 2 / 5), show ((64 : Nat) : ℝ) / 320 = 1 / 5 by norm_num]
  have b1 := gg_step320 ht0 hthi h1d h1c; have b2 := gg_step320 ht0 hthi h2d h2c
  have b3 := gg_step320 ht0 hthi h3d h3c; have b4 := gg_step320 ht0 hthi h4d h4c
  have hsumR : ((c1 + c2 + c3 + c4 : Nat) : ℝ) ≤ 985 := by exact_mod_cast hsum
  push_cast at hsumR; linarith

private lemma gg_unit_interval_bound {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.sqrt (Real.sqrt ((1 + t ^ 2) / (5 * t ^ 2 + 4 * t + 1))) +
    Real.sqrt (Real.sqrt ((1 + t ^ 2) / (5 * t ^ 2 - 4 * t + 1))) +
    Real.sqrt (Real.sqrt ((1 + t ^ 2) / (t ^ 2 + 4 * t + 5))) +
    Real.sqrt (Real.sqrt ((1 + t ^ 2) / (t ^ 2 - 4 * t + 5))) ≤ 77 / 20 := by
  by_cases h1 : t ≤ ((1 : Nat) : ℝ) / 8
  · exact ggPhi_interval_nat 0 1 257 295 172 177 (by simpa only [Nat.cast_zero, zero_div] using ht0) h1 (by decide)
  · by_cases h2 : t ≤ ((2 : Nat) : ℝ) / 8
    · exact ggPhi_interval_nat 1 2 232 348 170 184 (le_of_not_ge h1) h2 (by decide)
    · by_cases h3 : t ≤ ((3 : Nat) : ℝ) / 8
      · exact ggPhi_interval_nat 2 3 215 395 169 192 (le_of_not_ge h2) h3 (by decide)
      · by_cases h4 : t ≤ ((4 : Nat) : ℝ) / 8
        · exact ggPhi_interval_nat 3 4 203 405 169 202 (le_of_not_ge h3) h4 (by decide)
        · by_cases h5 : t ≤ ((5 : Nat) : ℝ) / 8
          · exact ggPhi_interval_nat 4 5 194 394 170 214 (le_of_not_ge h4) h5 (by decide)
          · by_cases h6 : t ≤ ((6 : Nat) : ℝ) / 8
            · exact ggPhi_interval_nat 5 6 188 349 171 227 (le_of_not_ge h5) h6 (by decide)
            · by_cases h7 : t ≤ ((7 : Nat) : ℝ) / 8
              · exact ggPhi_interval_nat 6 7 183 311 173 241 (le_of_not_ge h6) h7 (by decide)
              · exact ggPhi_interval_nat 7 8 180 284 175 256 (le_of_not_ge h7) (by linarith) (by decide)

private lemma ggPhi_div_eq {x y u v : ℝ} (hxy : 0 < x ^ 2 + y ^ 2) (_huv : 0 < u ^ 2 + v ^ 2) :
    ggPhi u v / ggPhi x y = Real.sqrt (Real.sqrt ((x ^ 2 + y ^ 2) / (u ^ 2 + v ^ 2))) := by
  dsimp only [ggPhi]
  have h1 : 0 < Real.sqrt (x ^ 2 + y ^ 2) := Real.sqrt_pos.mpr hxy
  rw [div_eq_mul_inv, one_div, one_div, inv_inv, mul_comm, ← div_eq_mul_inv,
    ← Real.sqrt_div (le_of_lt h1), ← Real.sqrt_div (le_of_lt hxy)]

private lemma ggPhi_nonneg_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : 0 < y) :
    ggPhi x (y + 2 * x) + ggPhi x (y - 2 * x) + ggPhi (x + 2 * y) y + ggPhi (x - 2 * y) y ≤
      (77 / 20) * ggPhi x y := by
  have hy2 : 0 < y ^ 2 := sq_pos_of_pos hy
  have hxy0 : 0 < x ^ 2 + y ^ 2 := by positivity
  have hpos := ggPhi_pos (ne_of_gt hxy0)
  rw [← div_le_iff₀ hpos, add_div, add_div, add_div]
  set t : ℝ := x / y
  have ht0 : 0 ≤ t := div_nonneg hx (le_of_lt hy)
  have ht1 : t ≤ 1 := (div_le_one hy).mpr hxy
  have hy0 := ne_of_gt hy
  have hq : ∀ {a b : ℝ}, 0 < a ^ 2 + b ^ 2 → ∀ p : ℝ,
      ((a / y) ^ 2 + (b / y) ^ 2 = p) →
      ggPhi a b / ggPhi x y = Real.sqrt (Real.sqrt ((1 + t ^ 2) / p)) := fun hab _ hp => by
    rw [ggPhi_div_eq hxy0 hab, ← hp]; simp only [t]; congr 2; field_simp [hy0, ne_of_gt hab]; ring
  have hd1 : 0 < x ^ 2 + (y + 2 * x) ^ 2 := by positivity
  have hd2 : 0 < x ^ 2 + (y - 2 * x) ^ 2 := by
    have h0 : 0 ≤ (y - 2 * x) ^ 2 := sq_nonneg _
    rcases eq_or_lt_of_le hx with rfl | hxp
    · simpa using hy2
    · have : 0 < x ^ 2 := sq_pos_of_pos hxp; linarith
  have hd3 : 0 < (x + 2 * y) ^ 2 + y ^ 2 := by positivity
  have hd4 : 0 < (x - 2 * y) ^ 2 + y ^ 2 := by positivity
  rw [hq hd1 (5 * t ^ 2 + 4 * t + 1) (by simp only [t]; field_simp [hy0]; ring),
    hq hd2 (5 * t ^ 2 - 4 * t + 1) (by simp only [t]; field_simp [hy0]; ring),
    hq hd3 (t ^ 2 + 4 * t + 5) (by simp only [t]; field_simp [hy0]; ring),
    hq hd4 (t ^ 2 - 4 * t + 5) (by simp only [t]; field_simp [hy0]; ring)]
  exact gg_unit_interval_bound ht0 ht1

private lemma ggPhi_sum_neg_right (x y : ℝ) :
    ggPhi x (-y + 2 * x) + ggPhi x (-y - 2 * x) + ggPhi (x + 2 * -y) (-y) + ggPhi (x - 2 * -y) (-y) =
      ggPhi x (y + 2 * x) + ggPhi x (y - 2 * x) + ggPhi (x + 2 * y) y + ggPhi (x - 2 * y) y := by
  rw [show (-y + 2 * x) = -(y - 2 * x) by ring, show (-y - 2 * x) = -(y + 2 * x) by ring,
    ggPhi_neg_right, ggPhi_neg_right, ggPhi_neg_right, ggPhi_neg_right,
    show x + 2 * -y = x - 2 * y by ring, show x - 2 * -y = x + 2 * y by ring]; ring

private lemma ggPhi_sum_neg_left (x y : ℝ) :
    ggPhi (-x) (y + 2 * -x) + ggPhi (-x) (y - 2 * -x) + ggPhi (-x + 2 * y) y + ggPhi (-x - 2 * y) y =
      ggPhi x (y + 2 * x) + ggPhi x (y - 2 * x) + ggPhi (x + 2 * y) y + ggPhi (x - 2 * y) y := by
  rw [ggPhi_neg_left, ggPhi_neg_left, show (-x + 2 * y) = -(x - 2 * y) by ring,
    show (-x - 2 * y) = -(x + 2 * y) by ring, ggPhi_neg_left, ggPhi_neg_left,
    show y + 2 * -x = y - 2 * x by ring, show y - 2 * -x = y + 2 * x by ring]; ring

private lemma ggPhi_potential_bound (x y : ℝ) (h : x ^ 2 + y ^ 2 ≠ 0) :
    ggPhi x (y + 2 * x) + ggPhi x (y - 2 * x) + ggPhi (x + 2 * y) y + ggPhi (x - 2 * y) y ≤
      (77 / 20) * ggPhi x y := by
  have h1 : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ^ 2 + b ^ 2 ≠ 0 →
      ggPhi a (b + 2 * a) + ggPhi a (b - 2 * a) + ggPhi (a + 2 * b) b + ggPhi (a - 2 * b) b ≤
        (77 / 20) * ggPhi a b := by
    intro a b ha hb hab
    rcases le_total a b with hle | hge
    · exact ggPhi_nonneg_le ha hle
        (lt_of_le_of_ne hb fun h0 => hab (by have ha0 : a = 0 := le_antisymm (h0 ▸ hle) ha; simp [ha0, ← h0]))
    · have ha0 : 0 < a :=
        lt_of_le_of_ne ha fun h0 => hab (by have hb0 : b = 0 := le_antisymm (h0 ▸ hge) hb; simp [← h0, hb0])
      have hs := ggPhi_nonneg_le hb hge ha0
      rw [ggPhi_swap b (a + 2 * b), ggPhi_swap b (a - 2 * b), ggPhi_swap (b + 2 * a) a,
        ggPhi_swap (b - 2 * a) a, ggPhi_swap b a] at hs
      linarith
  have hy_nonneg : ∀ a b : ℝ, 0 ≤ a → a ^ 2 + b ^ 2 ≠ 0 →
      ggPhi a (b + 2 * a) + ggPhi a (b - 2 * a) + ggPhi (a + 2 * b) b + ggPhi (a - 2 * b) b ≤
        (77 / 20) * ggPhi a b := by
    intro a b ha hab
    rcases le_total 0 b with hb | hb
    · exact h1 a b ha hb hab
    · have := h1 a (-b) ha (neg_nonneg.mpr hb) (by simpa only [neg_sq] using hab)
      rwa [ggPhi_sum_neg_right, ggPhi_neg_right] at this
  rcases le_total 0 x with hx | hx
  · exact hy_nonneg x y hx h
  · have := hy_nonneg (-x) y (neg_nonneg.mpr hx) (by simpa only [neg_sq] using h)
    rwa [ggPhi_sum_neg_left, ggPhi_neg_left] at this

private noncomputable def ggEnergy (m : Nat) [NeZero m] (g : Grid m → Complex) : ℝ :=
  (∑ v : Grid m, ‖g (ggT1 v) - g v‖ ^ 2) + (∑ v : Grid m, ‖g (ggT2 v) - g v‖ ^ 2) +
    10 * ((∑ v : Grid m, ‖g (ggSx v) - g v‖ ^ 2) + (∑ v : Grid m, ‖g (ggSy v) - g v‖ ^ 2))

private lemma ggSignedRep_sub_val_dvd {m : Nat} (x : Fin m) :
    (m : Int) ∣ (ggSignedRep m x - (x.val : Int)) := by
  dsimp only [ggSignedRep]; split_ifs <;> [exact ⟨0, by ring⟩; exact ⟨-1, by ring⟩]

private lemma ggSignedRep_eq_of_dvd {m : Nat} [NeZero m] (x : Fin m) (v : Int)
    (hbd : -(m : Int) < 2 * v ∧ 2 * v ≤ m) (hdvd : (m : Int) ∣ (x.val - v)) :
    ggSignedRep m x = v := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  rcases dvd_add (ggSignedRep_sub_val_dvd x) hdvd with ⟨q, hq⟩
  have h3 := ggSignedRep_bounds m x
  have hq0 := int_mul_lt_bounds_eq_zero (Int.natCast_pos.mpr hm)
    (by omega : -(m : Int) < ggSignedRep m x - v) (by omega : ggSignedRep m x - v < m)
    (by linarith : (m : Int) * q = ggSignedRep m x - v)
  subst hq0; omega

private lemma ggSignedRep_sub_two_mul {m : Nat} [NeZero m] (a b : Fin m)
    (hbd : -(m : Int) < 2 * (ggSignedRep m a - 2 * ggSignedRep m b) ∧
      2 * (ggSignedRep m a - 2 * ggSignedRep m b) ≤ m) :
    ggSignedRep m (a - 2 * b) = ggSignedRep m a - 2 * ggSignedRep m b := by
  refine ggSignedRep_eq_of_dvd (a - 2 * b) _ hbd ?_
  rcases fin_val_sub_dvd a (2 * b) with ⟨q1, hq1⟩; rcases fin_val_two_mul_dvd b with ⟨q2, hq2⟩
  rcases ggSignedRep_sub_val_dvd a with ⟨r1, hr1⟩; rcases ggSignedRep_sub_val_dvd b with ⟨r2, hr2⟩
  exact ⟨q1 - q2 - r1 + 2 * r2, by linear_combination hq1 - hq2 - hr1 + 2 * hr2⟩

private lemma ggSignedRep_add_two_mul {m : Nat} [NeZero m] (a b : Fin m)
    (hbd : -(m : Int) < 2 * (ggSignedRep m a + 2 * ggSignedRep m b) ∧
      2 * (ggSignedRep m a + 2 * ggSignedRep m b) ≤ m) :
    ggSignedRep m (a + 2 * b) = ggSignedRep m a + 2 * ggSignedRep m b := by
  refine ggSignedRep_eq_of_dvd (a + 2 * b) _ hbd ?_
  have hd := Nat.div_add_mod (a.val + (2 * b).val) m; rw [← Fin.val_add] at hd
  have hdZ : (m : Int) * ((a.val + (2 * b).val) / m : Nat) + ((a + 2 * b).val : Int) =
      (a.val : Int) + ((2 * b).val : Int) := by simpa [Nat.cast_add, Nat.cast_mul] using congrArg Int.ofNat hd
  rcases fin_val_two_mul_dvd b with ⟨q2, hq2⟩
  rcases ggSignedRep_sub_val_dvd a with ⟨r1, hr1⟩; rcases ggSignedRep_sub_val_dvd b with ⟨r2, hr2⟩
  exact ⟨-((a.val + (2 * b).val) / m : Nat) + q2 - r1 - 2 * r2, by linear_combination hdZ + hq2 - hr1 - 2 * hr2⟩

private lemma ggDft_sub {m : Nat} (f g : Grid m → Complex) (a b : Fin m) :
    ggDft (fun v => f v - g v) a b = ggDft f a b - ggDft g a b := by
  simp only [ggDft, sub_mul, Finset.sum_sub_distrib]

private lemma ggEnergy_plancherel {m : Nat} [NeZero m] (g : Grid m → Complex) :
    (m : ℝ) ^ 2 * ggEnergy m g =
      ∑ p : Grid m,
        (‖ggDft g p.1 (p.2 - 2 * p.1) - ggDft g p.1 p.2‖ ^ 2 +
         ‖ggDft g (p.1 - 2 * p.2) p.2 - ggDft g p.1 p.2‖ ^ 2 +
         10 * ((‖ggOmega m (p.1.val : Int) - 1‖ ^ 2 + ‖ggOmega m (p.2.val : Int) - 1‖ ^ 2) *
           ‖ggDft g p.1 p.2‖ ^ 2)) := by
  have h1 : (m : ℝ) ^ 2 * ∑ v : Grid m, ‖g (ggT1 v) - g v‖ ^ 2 =
      ∑ p : Grid m, ‖ggDft g p.1 (p.2 - 2 * p.1) - ggDft g p.1 p.2‖ ^ 2 := by
    rw [ggDft_plancherel]; refine Finset.sum_congr rfl fun p _ => ?_
    rw [ggDft_sub, ggDft_T1]
  have h2 : (m : ℝ) ^ 2 * ∑ v : Grid m, ‖g (ggT2 v) - g v‖ ^ 2 =
      ∑ p : Grid m, ‖ggDft g (p.1 - 2 * p.2) p.2 - ggDft g p.1 p.2‖ ^ 2 := by
    rw [ggDft_plancherel]; refine Finset.sum_congr rfl fun p _ => ?_
    rw [ggDft_sub, ggDft_T2]
  have hx : (m : ℝ) ^ 2 * ∑ v : Grid m, ‖g (ggSx v) - g v‖ ^ 2 =
      ∑ p : Grid m, ‖ggOmega m (p.1.val : Int) - 1‖ ^ 2 * ‖ggDft g p.1 p.2‖ ^ 2 := by
    rw [ggDft_plancherel]; refine Finset.sum_congr rfl fun p _ => ?_
    rw [ggDft_sub, ggDft_Sx, ← sub_one_mul, norm_mul, mul_pow]
  have hy : (m : ℝ) ^ 2 * ∑ v : Grid m, ‖g (ggSy v) - g v‖ ^ 2 =
      ∑ p : Grid m, ‖ggOmega m (p.2.val : Int) - 1‖ ^ 2 * ‖ggDft g p.1 p.2‖ ^ 2 := by
    rw [ggDft_plancherel]; refine Finset.sum_congr rfl fun p _ => ?_
    rw [ggDft_sub, ggDft_Sy, ← sub_one_mul, norm_mul, mul_pow]
  dsimp only [ggEnergy]
  rw [mul_add, mul_add, mul_left_comm ((m : ℝ) ^ 2) 10 _, mul_add, h1, h2, hx, hy]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => by ring

private lemma sq_sub_amgm_weight {a b X Y : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (1 - a / b) * X ^ 2 + (1 - b / a) * Y ^ 2 ≤ (X - Y) ^ 2 := by
  have h := mul_nonneg (mul_nonneg (le_of_lt ha) (le_of_lt hb)) (sq_nonneg (X / b - Y / a))
  have ha0 : a ≠ 0 := ne_of_gt ha; have hb0 : b ≠ 0 := ne_of_gt hb
  have hid : (X - Y) ^ 2 - ((1 - a / b) * X ^ 2 + (1 - b / a) * Y ^ 2) =
      (a * b) * (X / b - Y / a) ^ 2 := by field_simp [ha0, hb0]; ring
  linarith

private noncomputable def ggWeight (m : Nat) [NeZero m] (p : Grid m) : ℝ :=
  if p = 0 then 1 else ggPhi (ggSignedRep m p.1) (ggSignedRep m p.2)

private lemma ggWeight_pos {m : Nat} [NeZero m] (p : Grid m) : 0 < ggWeight m p := by
  dsimp only [ggWeight]; split_ifs with h
  · norm_num
  · apply ggPhi_pos; intro heq
    have h1 : (ggSignedRep m p.1 : ℝ) ^ 2 = 0 := by
      have : 0 ≤ (ggSignedRep m p.2 : ℝ) ^ 2 := sq_nonneg _; linarith [sq_nonneg (ggSignedRep m p.1 : ℝ)]
    have h2 : (ggSignedRep m p.2 : ℝ) ^ 2 = 0 := by linarith
    have hp1 : p.1 = 0 := (ggSignedRep_eq_zero_iff m p.1).mp (Int.cast_eq_zero.mp (sq_eq_zero_iff.mp h1))
    have hp2 : p.2 = 0 := (ggSignedRep_eq_zero_iff m p.2).mp (Int.cast_eq_zero.mp (sq_eq_zero_iff.mp h2))
    exact h (Prod.ext hp1 hp2)

private lemma ggInBox_no_wrap {m : Nat} (_hm16 : 16 ≤ m) {a b : Fin m}
    (ha : 8 * Int.natAbs (ggSignedRep m a) ≤ m) (hb : 8 * Int.natAbs (ggSignedRep m b) ≤ m) :
    (-(m : Int) < 2 * (ggSignedRep m a - 2 * ggSignedRep m b) ∧
      2 * (ggSignedRep m a - 2 * ggSignedRep m b) ≤ m) ∧
    (-(m : Int) < 2 * (ggSignedRep m a + 2 * ggSignedRep m b) ∧
      2 * (ggSignedRep m a + 2 * ggSignedRep m b) ≤ m) := by
  have ha' : -(m : Int) ≤ 8 * ggSignedRep m a ∧ 8 * ggSignedRep m a ≤ m := by
    have h1 : 8 * |ggSignedRep m a| ≤ m := by
      have : (8 * (ggSignedRep m a).natAbs : Int) ≤ m := by exact_mod_cast ha
      rwa [← Int.abs_eq_natAbs] at this
    have h1a := neg_abs_le (ggSignedRep m a)
    have h1b := le_abs_self (ggSignedRep m a)
    constructor <;> linarith
  have hb' : -(m : Int) ≤ 8 * ggSignedRep m b ∧ 8 * ggSignedRep m b ≤ m := by
    have h1 : 8 * |ggSignedRep m b| ≤ m := by
      have : (8 * (ggSignedRep m b).natAbs : Int) ≤ m := by exact_mod_cast hb
      rwa [← Int.abs_eq_natAbs] at this
    have h1a := neg_abs_le (ggSignedRep m b)
    have h1b := le_abs_self (ggSignedRep m b)
    constructor <;> linarith
  constructor <;> constructor <;> linarith

private lemma gg_shear_sq_le {m : Nat} (_hm16 : 16 ≤ m) [NeZero m] {a b : Fin m}
    (ha : 8 * Int.natAbs (ggSignedRep m a) ≤ m) (hb : 8 * Int.natAbs (ggSignedRep m b) ≤ m) :
    ((ggSignedRep m a : ℝ) ^ 2 + (ggSignedRep m (b + 2 * a) : ℝ) ^ 2 ≤
      6 * ((ggSignedRep m a : ℝ) ^ 2 + (ggSignedRep m b : ℝ) ^ 2)) ∧
    ((ggSignedRep m a : ℝ) ^ 2 + (ggSignedRep m (b - 2 * a) : ℝ) ^ 2 ≤
      6 * ((ggSignedRep m a : ℝ) ^ 2 + (ggSignedRep m b : ℝ) ^ 2)) := by
  have hw := ggInBox_no_wrap _hm16 hb ha
  rw [ggSignedRep_add_two_mul b a hw.2, ggSignedRep_sub_two_mul b a hw.1]
  push_cast
  set x : ℝ := (ggSignedRep m a : ℝ); set y : ℝ := (ggSignedRep m b : ℝ)
  have hx2 : 0 ≤ (x - 2 * y) ^ 2 := sq_nonneg _
  have hy2 : 0 ≤ y ^ 2 := sq_nonneg y
  have h1 : 0 ≤ (x + 2 * y) ^ 2 := sq_nonneg _
  have hid1 : 6 * (x ^ 2 + y ^ 2) - (x ^ 2 + (y + 2 * x) ^ 2) = (x - 2 * y) ^ 2 + y ^ 2 := by ring
  have hid2 : 6 * (x ^ 2 + y ^ 2) - (x ^ 2 + (y - 2 * x) ^ 2) = (x + 2 * y) ^ 2 + y ^ 2 := by ring
  exact ⟨by linarith, by linarith⟩

private lemma gg_outBox_shift_lb {m : Nat} (hm : 0 < m) [NeZero m] (x : Fin m)
    (hx : ¬(8 * Int.natAbs (ggSignedRep m x) ≤ m)) :
    (1 / 4 : ℝ) ≤ ‖ggOmega m (x.val : Int) - 1‖ ^ 2 := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm2R : (0 : ℝ) < (m : ℝ) ^ 2 := sq_pos_of_pos hmR
  have hgt : (m : ℝ) < 8 * |((ggSignedRep m x : Int) : ℝ)| := by
    have hlt : (m : Int) < 8 * |ggSignedRep m x| := by
      have := Nat.lt_of_not_ge hx
      have hz : (m : Int) < 8 * ((ggSignedRep m x).natAbs : Int) := by exact_mod_cast this
      simpa only [← Int.abs_eq_natAbs] using hz
    exact_mod_cast hlt
  have hlb := norm_ggOmega_sub_one_sq m x
  have hm_sq : (m : ℝ) ^ 2 ≤ 64 * ((ggSignedRep m x : ℝ)) ^ 2 := by
    have h := pow_le_pow_left₀ (le_of_lt hmR) (le_of_lt hgt) 2
    rw [mul_pow, sq_abs] at h; linarith
  have hsq : (1 / 64 : ℝ) ≤ ((ggSignedRep m x : ℝ) / (m : ℝ)) ^ 2 := by
    rw [div_pow, le_div_iff₀ hm2R]; linarith
  linarith

private lemma ggEnergy_ge_gap {m : Nat} (hm2 : 2 ≤ m) [NeZero m] (g : Grid m → Complex)
    (hmean : ∑ v : Grid m, g v = 0) :
    (3 / 40 : ℝ) * (∑ v : Grid m, ‖g v‖ ^ 2) ≤ ggEnergy m g := by
  have hm : 0 < m := by omega
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm2R : (0 : ℝ) < (m : ℝ) ^ 2 := sq_pos_of_pos hmR
  suffices hscaled :
      (3 / 40 : ℝ) * ((m : ℝ) ^ 2 * ∑ v : Grid m, ‖g v‖ ^ 2) ≤ (m : ℝ) ^ 2 * ggEnergy m g from
    le_of_mul_le_mul_left (by linarith : (m : ℝ) ^ 2 * ((3 / 40 : ℝ) * ∑ v : Grid m, ‖g v‖ ^ 2) ≤
      (m : ℝ) ^ 2 * ggEnergy m g) hm2R
  rw [ggDft_plancherel, ggEnergy_plancherel]
  have hf0 : ggDft g 0 0 = 0 := by rw [ggDft_zero_zero, hmean]
  let H : Grid m → ℝ := fun p => ‖ggDft g p.1 p.2‖
  have hH0 : H 0 = 0 := by change ‖ggDft g 0 0‖ = 0; rw [hf0, norm_zero]
  have hrhs_H : ∑ p : Grid m, (3 / 40 : ℝ) * H p ^ 2 ≤
      ∑ p : Grid m,
        ((H ⟨p.1, p.2 - 2 * p.1⟩ - H p) ^ 2 + (H ⟨p.1 - 2 * p.2, p.2⟩ - H p) ^ 2 +
          10 * (‖ggOmega m (p.1.val : Int) - 1‖ ^ 2 + ‖ggOmega m (p.2.val : Int) - 1‖ ^ 2) * H p ^ 2) →
      (3 / 40 : ℝ) * ∑ p : Grid m, ‖ggDft g p.1 p.2‖ ^ 2 ≤
        ∑ p : Grid m,
          (‖ggDft g p.1 (p.2 - 2 * p.1) - ggDft g p.1 p.2‖ ^ 2 +
           ‖ggDft g (p.1 - 2 * p.2) p.2 - ggDft g p.1 p.2‖ ^ 2 +
           10 * ((‖ggOmega m (p.1.val : Int) - 1‖ ^ 2 + ‖ggOmega m (p.2.val : Int) - 1‖ ^ 2) *
             ‖ggDft g p.1 p.2‖ ^ 2)) := by
    intro hmain; rw [Finset.mul_sum]; refine le_trans hmain (Finset.sum_le_sum fun p _ => ?_)
    have htri : ∀ q : Grid m, (H q - H p) ^ 2 ≤ ‖ggDft g q.1 q.2 - ggDft g p.1 p.2‖ ^ 2 := fun q => by
      rw [← sq_abs (H q - H p)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le (ggDft g q.1 q.2) (ggDft g p.1 p.2)) 2
    have h1 := htri ⟨p.1, p.2 - 2 * p.1⟩; have h2 := htri ⟨p.1 - 2 * p.2, p.2⟩
    dsimp only [H] at h1 h2 ⊢; linarith
  apply hrhs_H
  by_cases hm16 : m < 16
  · refine Finset.sum_le_sum fun p _ => ?_
    by_cases hp0 : p = 0
    · subst hp0; rw [hH0]; norm_num; positivity
    · have hm15 : (m : ℝ) ≤ 15 := by exact_mod_cast (by omega : m ≤ 15)
      have hnz : p.1 ≠ 0 ∨ p.2 ≠ 0 := by
        by_contra hbot; apply hp0; rw [not_or] at hbot; exact Prod.ext (not_not.mp hbot.1) (not_not.mp hbot.2)
      have hcoord : ∀ c : Fin m, c ≠ 0 → 16 / (225 : ℝ) ≤ ‖ggOmega m (c.val : Int) - 1‖ ^ 2 := fun c hne => by
        have h1 : (1 : ℝ) ≤ (ggSignedRep m c : ℝ) ^ 2 := by
          rw [← sq_abs]
          exact one_le_pow₀ (by exact_mod_cast Int.one_le_abs ((ggSignedRep_eq_zero_iff m c).not.mpr hne))
        have hm_sq : (m : ℝ) ^ 2 ≤ 225 := by linarith [pow_le_pow_left₀ (Nat.cast_nonneg m) hm15 2]
        have hlb := norm_ggOmega_sub_one_sq m c
        rw [div_pow] at hlb
        linarith [div_le_div₀ (by positivity) h1 (by positivity) hm_sq]
      have hsh : 16 / (225 : ℝ) ≤ ‖ggOmega m (p.1.val : Int) - 1‖ ^ 2 + ‖ggOmega m (p.2.val : Int) - 1‖ ^ 2 := by
        rcases hnz with hne1 | hne2
        · linarith [hcoord p.1 hne1, sq_nonneg ‖ggOmega m (p.2.val : Int) - 1‖]
        · linarith [hcoord p.2 hne2, sq_nonneg ‖ggOmega m (p.1.val : Int) - 1‖]
      have hnorm_pos : (3 / 40 : ℝ) ≤
          10 * (‖ggOmega m (p.1.val : Int) - 1‖ ^ 2 + ‖ggOmega m (p.2.val : Int) - 1‖ ^ 2) := by linarith
      have hmul := mul_le_mul_of_nonneg_right hnorm_pos (sq_nonneg (H p))
      linarith [sq_nonneg (H ⟨p.1, p.2 - 2 * p.1⟩ - H p), sq_nonneg (H ⟨p.1 - 2 * p.2, p.2⟩ - H p)]
  · have hm16' : 16 ≤ m := Nat.le_of_not_lt hm16
    let inBox : Grid m → Bool := fun p =>
      decide (p ≠ 0) && decide (8 * Int.natAbs (ggSignedRep m p.1) ≤ m) &&
        decide (8 * Int.natAbs (ggSignedRep m p.2) ≤ m)
    let keep : Grid m → Grid m → Bool := fun u v => inBox u || inBox v
    let f1 : Equiv.Perm (Grid m) :=
      { toFun := fun p => ⟨p.1, p.2 - 2 * p.1⟩, invFun := fun p => ⟨p.1, p.2 + 2 * p.1⟩
        left_inv := fun p => Prod.ext rfl (sub_add_cancel _ _)
        right_inv := fun p => Prod.ext rfl (add_sub_cancel_right _ _) }
    let f2 : Equiv.Perm (Grid m) :=
      { toFun := fun p => ⟨p.1 - 2 * p.2, p.2⟩, invFun := fun p => ⟨p.1 + 2 * p.2, p.2⟩
        left_inv := fun p => Prod.ext (sub_add_cancel _ _) rfl
        right_inv := fun p => Prod.ext (add_sub_cancel_right _ _) rfl }
    have hf1_0 : f1 0 = 0 := Prod.ext rfl (by dsimp [f1]; rw [mul_zero, sub_zero])
    have hf2_0 : f2 0 = 0 := Prod.ext (by dsimp [f2]; rw [mul_zero, sub_zero]) rfl
    have hperm_step : ∀ (T : Equiv.Perm (Grid m)), T 0 = 0 →
        ∑ p : Grid m,
          (if keep p (T p) then (1 - ggWeight m (T p) / ggWeight m p) * H p ^ 2 else 0) +
        ∑ p : Grid m,
          (if keep p (T.symm p) then (1 - ggWeight m (T.symm p) / ggWeight m p) * H p ^ 2 else 0) ≤
        2 * ∑ p : Grid m, (H (T p) - H p) ^ 2 := fun T hT0 => by
      have hreidx : ∑ p : Grid m,
          (if keep p (T.symm p) then (1 - ggWeight m (T.symm p) / ggWeight m p) * H p ^ 2 else 0) =
          ∑ p : Grid m,
            (if keep (T p) p then (1 - ggWeight m p / ggWeight m (T p)) * H (T p) ^ 2 else 0) := by
        rw [← Equiv.sum_comp T]; simp only [Equiv.symm_apply_apply]
      have hkeep_sym : ∀ u v : Grid m, keep u v = keep v u := fun u v => Bool.or_comm _ _
      rw [hreidx, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun p _ => ?_
      rw [hkeep_sym (T p) p]
      by_cases hk : keep p (T p) = true
      · simp only [hk, ↓reduceIte]
        have h1 := sq_sub_amgm_weight (X := H (T p)) (Y := H p) (ggWeight_pos p) (ggWeight_pos (T p))
        have h2 : (H p - H (T p)) ^ 2 = (H (T p) - H p) ^ 2 := by ring
        have h3 : 0 ≤ (H (T p) - H p) ^ 2 := sq_nonneg _
        linarith
      · simp only [hk, Bool.false_eq_true, ↓reduceIte, add_zero]; positivity
    have hf1s_0 : f1.symm 0 = 0 := Prod.ext rfl (by dsimp [f1]; rw [mul_zero, add_zero])
    have hf2s_0 : f2.symm 0 = 0 := Prod.ext (by dsimp [f2]; rw [mul_zero, add_zero]) rfl
    have hsum1 := hperm_step f1 hf1_0
    have hsum2 := hperm_step f2 hf2_0
    have hcomb : ∑ p : Grid m, (1 / 2 : ℝ) *
        ((if keep p (f1 p) then (1 - ggWeight m (f1 p) / ggWeight m p) * H p ^ 2 else 0) +
         (if keep p (f1.symm p) then (1 - ggWeight m (f1.symm p) / ggWeight m p) * H p ^ 2 else 0) +
         (if keep p (f2 p) then (1 - ggWeight m (f2 p) / ggWeight m p) * H p ^ 2 else 0) +
         (if keep p (f2.symm p) then (1 - ggWeight m (f2.symm p) / ggWeight m p) * H p ^ 2 else 0)) ≤
        ∑ p : Grid m, ((H ⟨p.1, p.2 - 2 * p.1⟩ - H p) ^ 2 + (H ⟨p.1 - 2 * p.2, p.2⟩ - H p) ^ 2) := by
      rw [← Finset.mul_sum]; simp only [Finset.sum_add_distrib] at hsum1 hsum2 ⊢
      have hgoal : (∑ p : Grid m, (H ⟨p.1, p.2 - 2 * p.1⟩ - H p) ^ 2) +
          ∑ p : Grid m, (H ⟨p.1 - 2 * p.2, p.2⟩ - H p) ^ 2 =
          (∑ p : Grid m, (H (f1 p) - H p) ^ 2) + ∑ p : Grid m, (H (f2 p) - H p) ^ 2 := rfl
      linarith
    have hinner : ∀ p : Grid m, inBox p = true →
        (1 / 2 : ℝ) *
          ((if keep p (f1 p) then (1 - ggWeight m (f1 p) / ggWeight m p) * H p ^ 2 else 0) +
           (if keep p (f1.symm p) then (1 - ggWeight m (f1.symm p) / ggWeight m p) * H p ^ 2 else 0) +
           (if keep p (f2 p) then (1 - ggWeight m (f2 p) / ggWeight m p) * H p ^ 2 else 0) +
           (if keep p (f2.symm p) then (1 - ggWeight m (f2.symm p) / ggWeight m p) * H p ^ 2 else 0)) ≥
        (3 / 40 : ℝ) * H p ^ 2 := fun p hp => by
      have hk_of : ∀ q : Grid m, keep p q = true := fun q => (Bool.or_eq_true _ _).mpr (Or.inl hp)
      simp only [hk_of, ↓reduceIte]
      simp only [inBox, Bool.and_eq_true, decide_eq_true_eq] at hp
      rcases hp with ⟨⟨hp0, ha⟩, hb⟩
      have hn1 : f1 p ≠ 0 := fun h => hp0 (f1.injective (h.trans hf1_0.symm))
      have hn2 : f1.symm p ≠ 0 := fun h => hp0 (f1.symm.injective (h.trans hf1s_0.symm))
      have hn3 : f2 p ≠ 0 := fun h => hp0 (f2.injective (h.trans hf2_0.symm))
      have hn4 : f2.symm p ≠ 0 := fun h => hp0 (f2.symm.injective (h.trans hf2s_0.symm))
      have hw_ne : ∀ q : Grid m, q ≠ 0 → ggWeight m q = ggPhi (ggSignedRep m q.1) (ggSignedRep m q.2) :=
        fun q hq => by dsimp only [ggWeight]; split_ifs with h; exact absurd h hq; rfl
      have hw1 := ggInBox_no_wrap hm16' hb ha; have hw2 := ggInBox_no_wrap hm16' ha hb
      have hr1 : ggWeight m (f1 p) = ggPhi (ggSignedRep m p.1) (ggSignedRep m p.2 - 2 * ggSignedRep m p.1) := by
        rw [hw_ne _ hn1]; simp only [f1, Equiv.coe_fn_mk, ggSignedRep_sub_two_mul p.2 p.1 hw1.1]; push_cast; rfl
      have hr2 : ggWeight m (f1.symm p) = ggPhi (ggSignedRep m p.1) (ggSignedRep m p.2 + 2 * ggSignedRep m p.1) := by
        rw [hw_ne _ hn2]; simp only [f1, Equiv.coe_fn_symm_mk, ggSignedRep_add_two_mul p.2 p.1 hw1.2]; push_cast; rfl
      have hr3 : ggWeight m (f2 p) = ggPhi (ggSignedRep m p.1 - 2 * ggSignedRep m p.2) (ggSignedRep m p.2) := by
        rw [hw_ne _ hn3]; simp only [f2, Equiv.coe_fn_mk, ggSignedRep_sub_two_mul p.1 p.2 hw2.1]; push_cast; rfl
      have hr4 : ggWeight m (f2.symm p) = ggPhi (ggSignedRep m p.1 + 2 * ggSignedRep m p.2) (ggSignedRep m p.2) := by
        rw [hw_ne _ hn4]; simp only [f2, Equiv.coe_fn_symm_mk, ggSignedRep_add_two_mul p.1 p.2 hw2.2]; push_cast; rfl
      have hnz_xy : (ggSignedRep m p.1 : ℝ) ^ 2 + (ggSignedRep m p.2 : ℝ) ^ 2 ≠ 0 := fun heq => by
        have h1 : (ggSignedRep m p.1 : ℝ) ^ 2 = 0 := by
          linarith [sq_nonneg (ggSignedRep m p.1 : ℝ), sq_nonneg (ggSignedRep m p.2 : ℝ)]
        have h2 : (ggSignedRep m p.2 : ℝ) ^ 2 = 0 := by linarith
        exact hp0 (Prod.ext ((ggSignedRep_eq_zero_iff m p.1).mp (Int.cast_eq_zero.mp (sq_eq_zero_iff.mp h1)))
          ((ggSignedRep_eq_zero_iff m p.2).mp (Int.cast_eq_zero.mp (sq_eq_zero_iff.mp h2))))
      have hpot := ggPhi_potential_bound (ggSignedRep m p.1) (ggSignedRep m p.2) hnz_xy
      rw [← hw_ne p hp0, ← hr1, ← hr2, ← hr3, ← hr4] at hpot
      have hdiv : ggWeight m (f1 p) / ggWeight m p + ggWeight m (f1.symm p) / ggWeight m p +
          ggWeight m (f2 p) / ggWeight m p + ggWeight m (f2.symm p) / ggWeight m p ≤ 77 / 20 := by
        rw [← add_div, ← add_div, ← add_div, div_le_iff₀ (ggWeight_pos p)]; linarith
      have hfac : (1 - ggWeight m (f1 p) / ggWeight m p) * H p ^ 2 +
          (1 - ggWeight m (f1.symm p) / ggWeight m p) * H p ^ 2 +
          (1 - ggWeight m (f2 p) / ggWeight m p) * H p ^ 2 +
          (1 - ggWeight m (f2.symm p) / ggWeight m p) * H p ^ 2 =
          (4 - (ggWeight m (f1 p) / ggWeight m p + ggWeight m (f1.symm p) / ggWeight m p +
            ggWeight m (f2 p) / ggWeight m p + ggWeight m (f2.symm p) / ggWeight m p)) * H p ^ 2 := by ring
      have hle4 : (3 / 20 : ℝ) ≤
          4 - (ggWeight m (f1 p) / ggWeight m p + ggWeight m (f1.symm p) / ggWeight m p +
            ggWeight m (f2 p) / ggWeight m p + ggWeight m (f2.symm p) / ggWeight m p) := by linarith
      have hbd := mul_le_mul_of_nonneg_right hle4 (sq_nonneg (H p))
      linarith
    have houter_edge : ∀ (T : Equiv.Perm (Grid m)) (p : Grid m), p ≠ 0 →
        (∀ q : Grid m, inBox q = true → (T p = q) →
          (ggSignedRep m p.1 : ℝ) ^ 2 + (ggSignedRep m p.2 : ℝ) ^ 2 ≤
            6 * ((ggSignedRep m q.1 : ℝ) ^ 2 + (ggSignedRep m q.2 : ℝ) ^ 2)) →
        inBox p = false →
        -(3 / 5 : ℝ) * H p ^ 2 ≤
          if keep p (T p) then (1 - ggWeight m (T p) / ggWeight m p) * H p ^ 2 else 0 := fun T p hp0 hsq hnot => by
      by_cases hk : keep p (T p) = true
      · have hTbox : inBox (T p) = true := by simp only [keep, hnot, Bool.false_or] at hk; exact hk
        have hT0 : T p ≠ 0 := by simp only [inBox, Bool.and_eq_true, decide_eq_true_eq] at hTbox; exact hTbox.1.1
        have hnorm := hsq (T p) hTbox rfl
        have hpos_sum : ∀ q : Grid m, q ≠ 0 → 0 < (ggSignedRep m q.1 : ℝ) ^ 2 + (ggSignedRep m q.2 : ℝ) ^ 2 :=
          fun q hq => by
            have hwq := ggWeight_pos q; by_contra hle; have hle' := le_of_not_gt hle
            have h0 : (ggSignedRep m q.1 : ℝ) ^ 2 + (ggSignedRep m q.2 : ℝ) ^ 2 = 0 := by
              linarith [sq_nonneg (ggSignedRep m q.1 : ℝ), sq_nonneg (ggSignedRep m q.2 : ℝ)]
            dsimp only [ggWeight] at hwq; split_ifs at hwq with h
            · exact absurd h hq
            · simp only [ggPhi, h0, Real.sqrt_zero, div_zero] at hwq; linarith
        have hwp : ggWeight m p = ggPhi (ggSignedRep m p.1) (ggSignedRep m p.2) := by
          dsimp only [ggWeight]; split_ifs with h; exact absurd h hp0; rfl
        have hwT : ggWeight m (T p) = ggPhi (ggSignedRep m (T p).1) (ggSignedRep m (T p).2) := by
          dsimp only [ggWeight]; split_ifs with h; exact absurd h hT0; rfl
        have hratio : ggWeight m (T p) / ggWeight m p ≤ 8 / 5 := by
          rw [hwT, hwp, ggPhi_div_eq (hpos_sum p hp0) (hpos_sum (T p) hT0)]
          have h6pow : (6 : ℝ) ≤ (8 / 5 : ℝ) ^ 4 := by norm_num
          have hpow := mul_le_mul_of_nonneg_left h6pow (le_of_lt (hpos_sum (T p) hT0))
          rw [mul_comm 6 _] at hnorm
          exact fourthRoot_le_of_le_pow4 (le_of_lt (hpos_sum p hp0)) (by norm_num) (hpos_sum (T p) hT0)
            (le_trans hnorm hpow)
        simp only [hk, ↓reduceIte]
        exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg (H p))
      · simp only [hk, Bool.false_eq_true, ↓reduceIte]
        have hH2 : 0 ≤ H p ^ 2 := sq_nonneg _
        linarith
    have houter_f : ∀ p q : Grid m, inBox q = true →
        (f1 p = q ∨ f1.symm p = q ∨ f2 p = q ∨ f2.symm p = q) →
        (ggSignedRep m p.1 : ℝ) ^ 2 + (ggSignedRep m p.2 : ℝ) ^ 2 ≤
          6 * ((ggSignedRep m q.1 : ℝ) ^ 2 + (ggSignedRep m q.2 : ℝ) ^ 2) := fun p q hq hor => by
      simp only [inBox, Bool.and_eq_true, decide_eq_true_eq] at hq
      rcases hor with h | h | h | h
      · have hpq := (Equiv.eq_symm_apply f1).mpr h
        rw [show p.1 = q.1 by rw [hpq]; rfl, show p.2 = q.2 + 2 * q.1 by rw [hpq]; rfl]
        exact (gg_shear_sq_le hm16' hq.1.2 hq.2).1
      · have hpq := (Equiv.symm_apply_eq f1).mp h
        rw [show p.1 = q.1 by rw [hpq]; rfl, show p.2 = q.2 - 2 * q.1 by rw [hpq]; rfl]
        exact (gg_shear_sq_le hm16' hq.1.2 hq.2).2
      · have hpq := (Equiv.eq_symm_apply f2).mpr h
        rw [show p.1 = q.1 + 2 * q.2 by rw [hpq]; rfl, show p.2 = q.2 by rw [hpq]; rfl, add_comm,
          add_comm ((ggSignedRep m q.1 : ℝ) ^ 2)]
        exact (gg_shear_sq_le hm16' hq.2 hq.1.2).1
      · have hpq := (Equiv.symm_apply_eq f2).mp h
        rw [show p.1 = q.1 - 2 * q.2 by rw [hpq]; rfl, show p.2 = q.2 by rw [hpq]; rfl, add_comm,
          add_comm ((ggSignedRep m q.1 : ℝ) ^ 2)]
        exact (gg_shear_sq_le hm16' hq.2 hq.1.2).2
    refine le_trans ?_ (le_of_le_of_eq (add_le_add hcomb (le_refl _)) (Finset.sum_add_distrib).symm)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p _ => ?_
    by_cases hp0 : p = 0
    · subst hp0
      have hk_zero : ∀ T : Equiv.Perm (Grid m), T 0 = 0 → keep 0 (T 0) = false := fun T hT => by
        simp only [keep, inBox, ne_eq, not_true_eq_false, decide_false, Bool.false_and, hT, Bool.or_self]
      simp only [hH0, hk_zero f1 hf1_0, hk_zero f1.symm hf1s_0, hk_zero f2 hf2_0, hk_zero f2.symm hf2s_0,
        Bool.false_eq_true, ↓reduceIte, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, le_refl]
    · by_cases hin : inBox p = true
      · linarith [hinner p hin,
          show 0 ≤ 10 * (‖ggOmega m (p.1.val : Int) - 1‖ ^ 2 + ‖ggOmega m (p.2.val : Int) - 1‖ ^ 2) * H p ^ 2
            by positivity]
      · have hnot : inBox p = false := Bool.eq_false_iff.mpr hin
        have hg1 := houter_edge f1 p hp0 (fun q hq h => houter_f p q hq (Or.inl h)) hnot
        have hg2 := houter_edge f1.symm p hp0 (fun q hq h => houter_f p q hq (Or.inr (Or.inl h))) hnot
        have hg3 := houter_edge f2 p hp0 (fun q hq h => houter_f p q hq (Or.inr (Or.inr (Or.inl h)))) hnot
        have hg4 := houter_edge f2.symm p hp0 (fun q hq h => houter_f p q hq (Or.inr (Or.inr (Or.inr h)))) hnot
        have hbig : ¬(8 * Int.natAbs (ggSignedRep m p.1) ≤ m) ∨
            ¬(8 * Int.natAbs (ggSignedRep m p.2) ≤ m) := by
          by_contra hbot; rw [not_or, not_not, not_not] at hbot
          exact hin (by simp only [inBox, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨hp0, hbot.1⟩, hbot.2⟩)
        have hshift : (1 / 4 : ℝ) ≤ ‖ggOmega m (p.1.val : Int) - 1‖ ^ 2 + ‖ggOmega m (p.2.val : Int) - 1‖ ^ 2 := by
          rcases hbig with hb1 | hb2
          · linarith [gg_outBox_shift_lb hm p.1 hb1, sq_nonneg ‖ggOmega m (p.2.val : Int) - 1‖]
          · linarith [gg_outBox_shift_lb hm p.2 hb2, sq_nonneg ‖ggOmega m (p.1.val : Int) - 1‖]
        have h52 : (5 / 2 : ℝ) ≤ 10 * (‖ggOmega m (p.1.val : Int) - 1‖ ^ 2 + ‖ggOmega m (p.2.val : Int) - 1‖ ^ 2) := by
          linarith
        have hs10 := mul_le_mul_of_nonneg_right h52 (sq_nonneg (H p))
        linarith [sq_nonneg (H p)]

private lemma perm_directed_cut_eq {α : Type} [Fintype α] [DecidableEq α] (T : Equiv.Perm α) (A : α → Bool) :
    (Finset.univ.filter fun v : α => A v = true ∧ A (T v) = false).card =
      (Finset.univ.filter fun v : α => A v = false ∧ A (T v) = true).card := by
  let I : α → Int := fun v => if A v then 1 else 0
  have hsum : (∑ v : α, I v) = ∑ v : α, I (T v) := (Equiv.sum_comp T I).symm
  have hdiff : ∑ v : α, (I v - I (T v)) = 0 := by rw [Finset.sum_sub_distrib, hsum, sub_self]
  have hsplit : ∀ v : α, I v - I (T v) =
      (if A v = true ∧ A (T v) = false then 1 else 0) -
      (if A v = false ∧ A (T v) = true then 1 else 0) := fun v => by
    cases h1 : A v <;> cases h2 : A (T v) <;> simp only [I, h1, h2] <;> decide
  simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_boole] at hdiff
  exact_mod_cast (by linarith : ((Finset.univ.filter fun v : α => A v = true ∧ A (T v) = false).card : Int) =
    (Finset.univ.filter fun v : α => A v = false ∧ A (T v) = true).card)

private lemma perm_neq_eq_two_mul_dir {α : Type} [Fintype α] [DecidableEq α] (T : Equiv.Perm α) (A : α → Bool) :
    (Finset.univ.filter fun v : α => A v ≠ A (T v)).card =
      2 * (Finset.univ.filter fun v : α => A v = true ∧ A (T v) = false).card := by
  have hdisj : Disjoint
      (Finset.univ.filter fun v : α => A v = true ∧ A (T v) = false)
      (Finset.univ.filter fun v : α => A v = false ∧ A (T v) = true) := by
    rw [Finset.disjoint_left]; intro v h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h1.1] at h2; cases h2.1
  have hunion : (Finset.univ.filter fun v : α => A v ≠ A (T v)) =
      (Finset.univ.filter fun v : α => A v = true ∧ A (T v) = false) ∪
      (Finset.univ.filter fun v : α => A v = false ∧ A (T v) = true) := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_union, true_and]
    cases A v <;> cases A (T v) <;> decide
  rw [hunion, Finset.card_union_of_disjoint hdisj, perm_directed_cut_eq T A]; ring

private def ggDirCut {m : Nat} (T : Grid m → Grid m) (A : Grid m → Bool) : Nat :=
  (Finset.univ.filter fun v : Grid m => A v = true ∧ A (T v) = false).card

private def ggBadCount (m : Nat) [NeZero m] (A : Grid m → Bool) : Nat :=
  ggDirCut ggT1 A + ggDirCut ggT2 A + 10 * (ggDirCut ggSx A + ggDirCut ggSy A)

/-- Constructive Gabber–Galil toroidal edge expansion: for every grid side `m ≥ 2` and boolean
coloring `A : Grid m → Bool`, `54 * ggBadCount m A ≥ min |A| (m^2 - |A|)`. -/
theorem gg_expander_cut {m : Nat} (hm2 : 2 ≤ m) [NeZero m] (A : Grid m → Bool) :
    min (Finset.univ.filter fun v : Grid m => A v = true).card
        (m ^ 2 - (Finset.univ.filter fun v : Grid m => A v = true).card) ≤
      54 * ggBadCount m A := by
  have hhalf : ∀ B : Grid m → Bool,
      2 * (Finset.univ.filter fun v : Grid m => B v = true).card ≤ m ^ 2 →
      (Finset.univ.filter fun v : Grid m => B v = true).card ≤ 54 * ggBadCount m B := fun B hB => by
    set k : Nat := (Finset.univ.filter fun v : Grid m => B v = true).card
    have hm : 0 < m := by omega
    have hm2R : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
    let g : Grid m → Complex := fun v => (((if B v then (1 : ℝ) else 0) - (k : ℝ) / (m : ℝ) ^ 2 : ℝ) : Complex)
    have hcard_grid : (Fintype.card (Grid m) : ℝ) = (m : ℝ) ^ 2 := by
      simp only [Grid, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, sq]
    have hsumB : (∑ v : Grid m, (if B v then (1 : ℝ) else 0)) = (k : ℝ) := by
      simp only [k, Finset.sum_boole]
    have hmean : ∑ v : Grid m, g v = 0 := by
      have hr : ∑ v : Grid m, ((if B v then (1 : ℝ) else 0) - (k : ℝ) / (m : ℝ) ^ 2) = 0 := by
        rw [Finset.sum_sub_distrib, hsumB, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_grid]
        field_simp [ne_of_gt hm2R]; ring
      simpa only [g, Complex.ofReal_sum, Complex.ofReal_zero] using congrArg Complex.ofReal hr
    have hnorm2 : ∑ v : Grid m, ‖g v‖ ^ 2 = (k : ℝ) * (1 - (k : ℝ) / (m : ℝ) ^ 2) := by
      have hterm : ∀ v : Grid m, ‖g v‖ ^ 2 =
          ((if B v then (1 : ℝ) else 0) ^ 2 - 2 * ((k : ℝ) / (m : ℝ) ^ 2) * (if B v then (1 : ℝ) else 0) +
            ((k : ℝ) / (m : ℝ) ^ 2) ^ 2) := fun v => by
        dsimp only [g]; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
      have hsq : ∑ v : Grid m, (if B v then (1 : ℝ) else 0) ^ 2 = (k : ℝ) := by
        have h1 : ∀ v : Grid m, (if B v then (1 : ℝ) else 0) ^ 2 = if B v then 1 else 0 := fun v => by
          cases B v <;> simp only [↓reduceIte, Bool.false_eq_true, one_pow, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow]
        simp_rw [h1]; exact hsumB
      have hlin : ∑ v : Grid m, 2 * ((k : ℝ) / (m : ℝ) ^ 2) * (if B v then (1 : ℝ) else 0) =
          2 * ((k : ℝ) / (m : ℝ) ^ 2) * (k : ℝ) := by rw [← Finset.mul_sum, hsumB]
      have hcon : ∑ _v : Grid m, ((k : ℝ) / (m : ℝ) ^ 2) ^ 2 = (m : ℝ) ^ 2 * ((k : ℝ) / (m : ℝ) ^ 2) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_grid]
      rw [Finset.sum_congr rfl fun v _ => hterm v, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        hsq, hlin, hcon]
      field_simp [ne_of_gt hm2R]; ring
    have hdiff : ∀ (T : Equiv.Perm (Grid m)),
        ∑ v : Grid m, ‖g (T v) - g v‖ ^ 2 = (2 * ggDirCut T B : ℝ) := fun T => by
      have h1 : ∀ v : Grid m, ‖g (T v) - g v‖ ^ 2 = if B v ≠ B (T v) then 1 else 0 := fun v => by
        dsimp only [g]
        have hre : (((if B (T v) then (1 : ℝ) else 0) - (k : ℝ) / (m : ℝ) ^ 2 : ℝ) : Complex) -
            (((if B v then (1 : ℝ) else 0) - (k : ℝ) / (m : ℝ) ^ 2 : ℝ) : Complex) =
            (((if B (T v) then (1 : ℝ) else 0) - (if B v then (1 : ℝ) else 0) : ℝ) : Complex) := by
          push_cast; ring
        rw [hre, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        cases B v <;> cases B (T v) <;> norm_num
      simp_rw [h1, Finset.sum_boole]
      exact_mod_cast perm_neq_eq_two_mul_dir T B
    have henergy : ggEnergy m g = (2 * ggBadCount m B : ℝ) := by
      dsimp only [ggEnergy, ggBadCount]
      have e1 : (∑ v : Grid m, ‖g (ggT1 v) - g v‖ ^ 2) = (2 * ggDirCut ggT1 B : ℝ) := hdiff (ggPermT1 m)
      have e2 : (∑ v : Grid m, ‖g (ggT2 v) - g v‖ ^ 2) = (2 * ggDirCut ggT2 B : ℝ) := hdiff (ggPermT2 m)
      have e3 : (∑ v : Grid m, ‖g (ggSx v) - g v‖ ^ 2) = (2 * ggDirCut ggSx B : ℝ) := hdiff (ggPermSx m)
      have e4 : (∑ v : Grid m, ‖g (ggSy v) - g v‖ ^ 2) = (2 * ggDirCut ggSy B : ℝ) := hdiff (ggPermSy m)
      rw [e1, e2, e3, e4]; push_cast; ring
    have hgap := ggEnergy_ge_gap hm2 g hmean
    rw [henergy, hnorm2] at hgap
    have hk_le : 2 * (k : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast hB
    have hhalf_f : (1 / 2 : ℝ) ≤ 1 - (k : ℝ) / (m : ℝ) ^ 2 := by
      rw [le_sub_comm, div_le_iff₀ hm2R]; linarith
    have hm1 : (3 / 80 : ℝ) * (k : ℝ) ≤ (3 / 40 : ℝ) * ((k : ℝ) * (1 - (k : ℝ) / (m : ℝ) ^ 2)) := by
      have hsub := mul_le_mul_of_nonneg_left hhalf_f (Nat.cast_nonneg k)
      linarith [mul_le_mul_of_nonneg_left hsub (by norm_num : (0 : ℝ) ≤ 3 / 40)]
    have hfinalR : (k : ℝ) ≤ 54 * (ggBadCount m B : ℝ) := by linarith
    exact_mod_cast hfinalR
  set k : Nat := (Finset.univ.filter fun v : Grid m => A v = true).card
  by_cases hk : 2 * k ≤ m ^ 2
  · exact le_trans (min_le_left _ _) (hhalf A hk)
  · set B : Grid m → Bool := fun v => !A v
    have hcompl : (Finset.univ.filter fun v : Grid m => B v = true).card = m ^ 2 - k := by
      have hpart : (Finset.univ.filter fun v : Grid m => A v = true).card +
          (Finset.univ.filter fun v : Grid m => B v = true).card = Fintype.card (Grid m) := by
        rw [← Finset.card_union_of_disjoint]
        · have hun : (Finset.univ.filter fun v : Grid m => A v = true) ∪
              (Finset.univ.filter fun v : Grid m => B v = true) = Finset.univ := by
            ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, B]
            cases A v <;> decide
          rw [hun, Finset.card_univ]
        · rw [Finset.disjoint_left]; intro v h1 h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, B] at h1 h2; rw [h1] at h2; cases h2
      have hcard : Fintype.card (Grid m) = m ^ 2 := by simp only [Grid, Fintype.card_prod, Fintype.card_fin, sq]
      omega
    have hB : 2 * (Finset.univ.filter fun v : Grid m => B v = true).card ≤ m ^ 2 := by omega
    have hbad : ggBadCount m B = ggBadCount m A := by
      have hdir : ∀ T : Equiv.Perm (Grid m), ggDirCut T B = ggDirCut T A := fun T => by
        dsimp only [ggDirCut]; rw [perm_directed_cut_eq T A]
        congr 1; ext v; simp only [B, Bool.not_eq_false', Bool.not_eq_true']
      dsimp only [ggBadCount]
      have d1 : ggDirCut ggT1 B = ggDirCut ggT1 A := hdir (ggPermT1 m)
      have d2 : ggDirCut ggT2 B = ggDirCut ggT2 A := hdir (ggPermT2 m)
      have d3 : ggDirCut ggSx B = ggDirCut ggSx A := hdir (ggPermSx m)
      have d4 : ggDirCut ggSy B = ggDirCut ggSy A := hdir (ggPermSy m)
      rw [d1, d2, d3, d4]
    have hres := hhalf B hB
    rw [hcompl, hbad] at hres
    exact le_trans (min_le_right _ _) hres


/-! ### Section 2C: Shared Polynomial-Time Constructors & `MAX-3SAT ≤_L MAX-3SAT(2377)` -/

private def fstPoly {α β : Type} (ca : ValCodec α) (cb : ValCodec β) :
    PolyTime (codecProd ca cb) ca Prod.fst := ⟨.fst, fun _ => rfl⟩

private def sndPoly {α β : Type} (ca : ValCodec α) (cb : ValCodec β) :
    PolyTime (codecProd ca cb) cb Prod.snd := ⟨.snd, fun _ => rfl⟩

private def polyTime_repeatN {γ α : Type} {cg : ValCodec γ} {ca : ValCodec α} (n : Nat)
    {f : γ → α} (hf : PolyTime cg ca f) :
    PolyTime cg (codecList ca) (fun e => (List.range n).map fun _ => f e) :=
  polyTime_listMap (polyTime_rangeBounded n 0 (polyTime_const cg codecNat n) fun _ => by
    simp only [Nat.pow_zero, Nat.mul_one, le_refl])
    (polyTime_comp hf (polyTime_fst (polyTime_id (codecProd cg codecNat))))

private def polyTime_mkLit {γ : Type} {cg : ValCodec γ} {vFn : γ → Nat} {bFn : γ → Bool}
    (hv : PolyTime cg codecNat vFn) (hb : PolyTime cg codecBool bFn) :
    PolyTime cg codecLit (fun e => ⟨vFn e, bFn e⟩) :=
  let h := polyTime_pair hv hb
  ⟨h.prog, fun e => h.spec e⟩

private def polyTime_mkClause2 {γ : Type} {cg : ValCodec γ} {l1Fn l2Fn : γ → Lit}
    (h1 : PolyTime cg codecLit l1Fn) (h2 : PolyTime cg codecLit l2Fn) :
    PolyTime cg codecClause3 (fun e => Clause3.c2 (l1Fn e) (l2Fn e)) :=
  let h := polyTime_listCons h1 (polyTime_listCons h2 (polyTime_const cg (codecList codecLit) []))
  ⟨h.prog, fun e => h.spec e⟩

private def polyTime_mkCNF3 {γ : Type} {cg : ValCodec γ} (C D : Nat)
    {nvFn : γ → Nat} {clsFn : γ → List Clause3}
    (wf : ∀ e, ∀ cl ∈ clsFn e, ∀ l ∈ cl.lits, l.var < nvFn e)
    (hnv : PolyTime cg codecNat nvFn)
    (hcls : PolyTime cg (codecList codecClause3) clsFn)
    (hb : ∀ e, nvFn e ≤ C * ((cg.encode e).size + 1) ^ D) :
    PolyTime cg codecCNF3Inst (fun e => ⟨nvFn e, clsFn e, wf e⟩) :=
  let h := polyTime_pair (polyTime_replicate (ca := codecBool) C D false hnv hb) hcls
  ⟨h.prog, fun e => by
    have hs := h.spec e
    have henc_u : (codecList codecBool).encode (List.replicate (nvFn e) false) =
        codecUnaryNat.encode (nvFn e) := by
      simp only [codecList, codecUnaryNat, codecBool, List.map_replicate]
    dsimp only [codecProd] at hs
    change h.prog.eval (cg.encode e) = _ at hs
    rw [henc_u] at hs
    simpa only [codecCNF3Inst, codecUnaryNatList] using hs⟩

private def polyTime_mkMultiGraph {γ : Type} {cg : ValCodec γ} (C D : Nat)
    {nvFn : γ → Nat} {edgesFn : γ → List (Nat × Nat)}
    (wf : ∀ e, ∀ p ∈ edgesFn e, p.1 < p.2 ∧ p.2 < nvFn e)
    (hnv : PolyTime cg codecNat nvFn)
    (hedges : PolyTime cg (codecList (codecProd codecNat codecNat)) edgesFn)
    (hb : ∀ e, nvFn e ≤ C * ((cg.encode e).size + 1) ^ D) :
    PolyTime cg codecMultiGraphInst (fun e => ⟨nvFn e, edgesFn e, wf e⟩) :=
  let h := polyTime_pair (polyTime_replicate (ca := codecBool) C D false hnv hb) hedges
  ⟨h.prog, fun e => by
    have hs := h.spec e
    have henc_u : (codecList codecBool).encode (List.replicate (nvFn e) false) =
        codecUnaryNat.encode (nvFn e) := by
      simp only [codecList, codecUnaryNat, codecBool, List.map_replicate]
    dsimp only [codecProd] at hs
    change h.prog.eval (cg.encode e) = _ at hs
    rw [henc_u] at hs
    simpa only [codecMultiGraphInst, codecUnaryNatList, codecProd] using hs⟩

private def findGridSide (bound occ : Nat) : Nat :=
  ((List.range (bound + 3)).filter fun m => decide (2 ≤ m) && decide (occ ≤ m * m)).getD 0 0

private def findGridSide_poly {γ : Type} {cg : ValCodec γ} (C D : Nat)
    {bFn occFn : γ → Nat}
    (hb : PolyTime cg codecNat bFn) (ho : PolyTime cg codecNat occFn)
    (hcap : ∀ e, bFn e + 3 ≤ C * ((cg.encode e).size + 1) ^ D) :
    PolyTime cg codecNat (fun e => findGridSide (bFn e) (occFn e)) :=
  let hr := polyTime_rangeBounded C D
    (polyTime_natAdd hb (polyTime_const cg codecNat 3)) hcap
  let hp := polyTime_boolAnd
    (polyTime_natLe (polyTime_const _ codecNat 2) (polyTime_snd (polyTime_id (codecProd cg codecNat))))
    (polyTime_natLe (polyTime_comp ho (polyTime_fst (polyTime_id (codecProd cg codecNat))))
      (polyTime_natMul (polyTime_snd (polyTime_id _)) (polyTime_snd (polyTime_id _))))
  polyTime_listGetD 0 (polyTime_listFilter hr hp) (polyTime_const cg codecNat 0)

private lemma list_pairwise_range_le (N : Nat) : (List.range N).Pairwise (· ≤ ·) :=
  List.pairwise_iff_getElem.mpr fun _ _ _ _ hij => by
    simp only [List.getElem_range]; omega

private lemma list_getD_zero_mem {xs : List Nat} (hne : xs ≠ []) : xs.getD 0 0 ∈ xs := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons a t => simp only [List.getD_cons_zero, List.mem_cons, true_or]

private lemma list_getD_zero_le_of_mem {xs : List Nat} (hs : xs.Pairwise (· ≤ ·))
    {y : Nat} (hy : y ∈ xs) : xs.getD 0 0 ≤ y := by
  cases xs with
  | nil => simp only [List.not_mem_nil] at hy
  | cons a t =>
      simp only [List.getD_cons_zero]
      rcases List.mem_cons.mp hy with rfl | ht
      · exact le_rfl
      · exact (List.pairwise_cons.mp hs).1 y ht

private lemma findGridSide_spec {bound occ : Nat} (hocc2 : 2 ≤ occ) (hocc_le : occ ≤ bound) :
    let m := findGridSide bound occ
    2 ≤ m ∧ occ ≤ m * m ∧ m * m ≤ 4 * occ := by
  set L := (List.range (bound + 3)).filter fun m => decide (2 ≤ m) && decide (occ ≤ m * m)
  have hmem_top : bound + 2 ∈ L := by
    rw [List.mem_filter]; refine ⟨List.mem_range.mpr (by omega), ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    have : bound ≤ (bound + 2) * (bound + 2) :=
      le_trans (Nat.le_add_right bound 2) (Nat.le_mul_self (bound + 2))
    exact ⟨by omega, by omega⟩
  have hm_mem : L.getD 0 0 ∈ L := list_getD_zero_mem (List.ne_nil_of_mem hmem_top)
  have hm_pred : 2 ≤ L.getD 0 0 ∧ occ ≤ L.getD 0 0 * L.getD 0 0 := by
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using (List.mem_filter.mp hm_mem).2
  have hm_ub : L.getD 0 0 * L.getD 0 0 ≤ 4 * occ := by
    set m := L.getD 0 0
    by_cases hm2 : m = 2
    · rw [hm2]; omega
    · have hmr := List.mem_range.mp (List.mem_filter.mp hm_mem).1
      have hnot_occ : ¬(occ ≤ (m - 1) * (m - 1)) := fun hok => by
        have hm1 : m - 1 ∈ L := List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by
          simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨by omega, hok⟩⟩
        have hle := list_getD_zero_le_of_mem ((list_pairwise_range_le _).filter _) hm1
        change m ≤ m - 1 at hle; omega
      have hlt : (m - 1) * (m - 1) < occ := Nat.lt_of_not_ge hnot_occ
      have hadd : m = (m - 1) + 1 := by omega
      have hk2 : 2 ≤ m - 1 := by omega
      have hle4 : ((m - 1) + 1) * ((m - 1) + 1) ≤ 4 * ((m - 1) * (m - 1)) := by
        have hstep : (m - 1) + 1 ≤ 2 * (m - 1) := by omega
        calc ((m - 1) + 1) * ((m - 1) + 1)
            ≤ (2 * (m - 1)) * (2 * (m - 1)) := Nat.mul_le_mul hstep hstep
          _ = 4 * ((m - 1) * (m - 1)) := by ring
      rw [← hadd] at hle4; omega
  exact ⟨hm_pred.1, hm_pred.2, hm_ub⟩

private lemma list_map_eq_range_map_getD {α β : Type} (xs : List α) (d : α) (f : α → β) :
    xs.map f = (List.range xs.length).map fun i => f (xs.getD i d) := by
  refine List.ext_getElem? fun i => ?_
  by_cases hi : i < xs.length
  · simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_range hi,
      Option.map_some, List.getD_eq_getElem?_getD, Option.getD_some]
  · have hge := Nat.le_of_not_lt hi
    have hr : (List.range xs.length)[i]? = none := List.getElem?_eq_none (by rw [List.length_range]; exact hge)
    simp only [List.getElem?_map, List.getElem?_eq_none hge, hr, Option.map_none]

private lemma clause3_occCount_eq_sum (clauses : List Clause3) (v : Nat) :
    varOccCount clauses v =
      ((List.range clauses.length).map fun j =>
        (clauses.getD j (.c1 ⟨0, false⟩)).occCount v).sum := by
  rw [varOccCount, list_map_eq_range_map_getD clauses (.c1 ⟨0, false⟩) (fun cl => cl.occCount v)]

private lemma clause3_occCount_le_three (cl : Clause3) (v : Nat) : cl.occCount v ≤ 3 := by
  cases cl <;> simp only [Clause3.occCount, Clause3.lits, List.countP_cons, List.countP_nil, Nat.zero_add]
  all_goals repeat (split_ifs <;> omega)

private lemma varOccCount_le_three_mul (clauses : List Clause3) (v : Nat) :
    varOccCount clauses v ≤ 3 * clauses.length := by
  induction clauses with
  | nil => simp only [varOccCount, List.map_nil, List.sum_nil, List.length_nil, mul_zero, le_refl]
  | cons cl cs ih =>
      simp only [varOccCount, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
      have := clause3_occCount_le_three cl v
      omega

private lemma sum_varOccCount_le (clauses : List Clause3) (nv : Nat)
    (hwf : ∀ cl ∈ clauses, ∀ l ∈ cl.lits, l.var < nv) :
    ((List.range nv).map (varOccCount clauses)).sum ≤ 3 * clauses.length := by
  have hmap_add : ∀ (xs : List Nat) (f g : Nat → Nat),
      (xs.map fun v => f v + g v).sum = (xs.map f).sum + (xs.map g).sum := fun xs f g => by
    induction xs with | nil => rfl | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]; omega
  have h1 : ∀ l : Lit, ((List.range nv).map fun v => (decide (l.var = v)).toNat).sum ≤ 1 := fun l => by
    have hs : ∀ xs : List Nat, xs.Nodup → (xs.map fun v => (decide (l.var = v)).toNat).sum ≤ 1 := fun xs hnd => by
      induction xs with
      | nil => exact Nat.zero_le _
      | cons a t ih =>
          rcases List.nodup_cons.mp hnd with ⟨ha, ht⟩
          by_cases h : l.var = a
          · have hz : (t.map fun v => (decide (l.var = v)).toNat).sum = 0 := by
              rw [List.sum_eq_zero_iff]; intro x hx; rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
              have hne : l.var ≠ u := fun he => ha (h ▸ he ▸ hu)
              simp only [decide_eq_false hne, Bool.toNat_false]
            rw [List.map_cons, List.sum_cons, hz, h, decide_eq_true rfl, Bool.toNat_true]
          · simp only [List.map_cons, List.sum_cons, decide_eq_false h, Bool.toNat_false, zero_add]; exact ih ht
    exact hs (List.range nv) List.nodup_range
  have hswap : ∀ ls : List Lit,
      ((List.range nv).map fun v => ls.countP fun l => decide (l.var = v)).sum ≤ ls.length := fun ls => by
    induction ls with
    | nil =>
        have hz : ((List.range nv).map fun _ => (0 : Nat)).sum = 0 :=
          List.sum_eq_zero_iff.mpr fun _ hx => by rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; rfl
        simpa only [List.countP_nil] using Nat.le_trans (le_of_eq hz) (Nat.zero_le _)
    | cons l ls ihs =>
        have hm1 : (fun v => (l :: ls).countP fun l' => decide (l'.var = v)) =
            fun v => (decide (l.var = v)).toNat + ls.countP fun l' => decide (l'.var = v) := by
          funext v; simp only [List.countP_cons]; by_cases hv : l.var = v <;> simp [hv, Nat.add_comm]
        rw [hm1, hmap_add]; have := h1 l; simp only [List.length_cons]; omega
  induction clauses with
  | nil =>
      rw [List.sum_eq_zero_iff.mpr fun _ hx => by rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; rfl]
      exact Nat.zero_le _
  | cons cl cs ih =>
      have ih' := ih fun c hc => hwf c (List.mem_cons_of_mem _ hc)
      have hcl : ((List.range nv).map fun v => cl.occCount v).sum ≤ 3 := by
        simp_rw [show ∀ v, cl.occCount v = cl.lits.countP fun l => decide (l.var = v) from
          fun v => by simp [Clause3.occCount]]
        exact le_trans (hswap cl.lits) (by cases cl <;> simp [Clause3.lits])
      rw [show varOccCount (cl :: cs) = fun v => cl.occCount v + varOccCount cs v from
        funext fun v => by simp only [varOccCount, List.map_cons, List.sum_cons], hmap_add]
      simp only [List.length_cons]; omega

-- Shared Gabber–Galil block sizing helper: `1` variable when occurrence count `≤ 1`,
-- and an `m × m` grid (`2 ≤ m`, `occ ≤ m^2 ≤ 4 * occ`) otherwise.
private def ggBlockSide (bound occ : Nat) : Nat :=
  if occ ≤ 1 then 1 else findGridSide bound occ

private def ggBlockSize (bound occ : Nat) : Nat :=
  let m := ggBlockSide bound occ
  m * m

private def ggBlockSide_poly {γ : Type} {cg : ValCodec γ} (C D : Nat)
    {bFn occFn : γ → Nat} (hb : PolyTime cg codecNat bFn) (ho : PolyTime cg codecNat occFn)
    (hcap : ∀ e, bFn e + 3 ≤ C * ((cg.encode e).size + 1) ^ D) :
    PolyTime cg codecNat (fun e => ggBlockSide (bFn e) (occFn e)) :=
  let h := polyTime_ite (polyTime_natLe ho (polyTime_const cg codecNat 1))
    (polyTime_const cg codecNat 1) (findGridSide_poly C D hb ho hcap)
  ⟨h.prog, fun e => by rw [h.spec e]; simp only [ggBlockSide, decide_eq_true_eq]⟩

private lemma ggBlockSize_pos {bound occ : Nat} (hle : occ ≤ bound) :
    1 ≤ ggBlockSize bound occ := by
  dsimp only [ggBlockSize, ggBlockSide]
  split_ifs with h
  · simp only [Nat.mul_one, le_refl]
  · have h1 := (findGridSide_spec (by omega : 2 ≤ occ) hle).1
    exact Nat.le_trans (by decide : 1 ≤ 2 * 2) (Nat.mul_le_mul h1 h1)

private lemma ggBlockSize_ge_occ {bound occ : Nat} (hle : occ ≤ bound) :
    occ ≤ ggBlockSize bound occ := by
  dsimp only [ggBlockSize, ggBlockSide]
  split_ifs with h
  · omega
  · exact (findGridSide_spec (by omega : 2 ≤ occ) hle).2.1

private lemma ggBlockSize_le_four_occ {bound occ : Nat} (hle : occ ≤ bound) (h2 : 2 ≤ occ) :
    ggBlockSize bound occ ≤ 4 * occ := by
  dsimp only [ggBlockSize, ggBlockSide]
  have hn1 : ¬(occ ≤ 1) := by omega
  simp only [hn1, ↓reduceIte]
  exact (findGridSide_spec h2 hle).2.2

private lemma list_filter_sum_insert_le (f : Nat → Nat) (xs : List Nat) (v : Nat) (p q : Nat → Bool)
    (hpq : ∀ x ∈ xs, p x = true → q x = true) (hpv : p v = false) (hqv : q v = true) :
    ((xs.filter p).map f).sum + (if v ∈ xs then f v else 0) ≤ ((xs.filter q).map f).sum := by
  induction xs with
  | nil => simp only [List.filter_nil, List.map_nil, List.sum_nil, List.not_mem_nil, ↓reduceIte, add_zero, le_refl]
  | cons a t ih =>
      have iht := ih (fun x hx => hpq x (List.mem_cons_of_mem _ hx))
      have hmono : ∀ ys : List Nat, (∀ x ∈ ys, p x = true → q x = true) →
          ((ys.filter p).map f).sum ≤ ((ys.filter q).map f).sum := fun ys => by
        induction ys with
        | nil => intro _; simp only [List.filter_nil, List.map_nil, List.sum_nil, le_refl]
        | cons b bs ihb =>
            intro hys; have ihb' := ihb fun x hx => hys x (List.mem_cons_of_mem _ hx)
            cases hpb : p b <;> cases hqb : q b <;> simp only [List.filter_cons, hpb, hqb, ↓reduceIte,
              Bool.false_eq_true, List.map_cons, List.sum_cons]
            · omega
            · omega
            · exact absurd (hys b List.mem_cons_self hpb) (by rw [hqb]; decide)
            · omega
      by_cases hav : a = v
      · subst hav; have hm := hmono t fun x hx => hpq x (List.mem_cons_of_mem _ hx)
        simp only [List.filter_cons, hpv, hqv, Bool.false_eq_true, ↓reduceIte,
          List.map_cons, List.sum_cons, List.mem_cons, true_or]; omega
      · have hne : v ≠ a := fun h => hav h.symm
        simp only [List.mem_cons, hne, false_or]
        cases hpa : p a <;> cases hqa : q a <;> simp only [List.filter_cons, hpa, hqa, ↓reduceIte,
          Bool.false_eq_true, List.map_cons, List.sum_cons]
        · exact iht
        · omega
        · exact absurd (hpq a List.mem_cons_self hpa) (by rw [hqa]; decide)
        · omega

private lemma list_filter_sum_add_le (f : Nat → Nat) (xs : List Nat) (v : Nat) :
    ((xs.filter fun u => decide (u < v)).map f).sum + (if v ∈ xs then f v else 0) ≤
      (xs.map f).sum := by
  have hflt : xs.filter (fun _ => true) = xs := by induction xs <;> simp_all
  simpa only [hflt] using list_filter_sum_insert_le f xs v (fun u => decide (u < v)) (fun _ => true)
    (fun _ _ _ => rfl) (decide_eq_false (Nat.lt_irrefl v)) rfl

private lemma list_filter_sum_lt_le (f : Nat → Nat) (xs : List Nat) {u v : Nat} (huv : u < v) :
    ((xs.filter fun w => decide (w < u)).map f).sum + (if u ∈ xs then f u else 0) ≤
      ((xs.filter fun w => decide (w < v)).map f).sum :=
  list_filter_sum_insert_le f xs u (fun w => decide (w < u)) (fun w => decide (w < v))
    (fun _ _ hw => decide_eq_true (lt_trans (of_decide_eq_true hw) huv))
    (decide_eq_false (Nat.lt_irrefl u)) (decide_eq_true huv)

private lemma ggBlockSide_pos {bound occ : Nat} (hle : occ ≤ bound) :
    0 < ggBlockSide bound occ := by
  have hpos := ggBlockSize_pos hle
  change 1 ≤ ggBlockSide bound occ * ggBlockSide bound occ at hpos
  by_contra h0; have hm0 : ggBlockSide bound occ = 0 := by omega
  rw [hm0, Nat.mul_zero] at hpos; exact absurd hpos (by decide)

-- Variable-occurrence offset in the Gabber–Galil expansion of a clause list.
private def ggVarOffset (clauses : List Clause3) (nv v : Nat) : Nat :=
  let bound := 3 * clauses.length
  ((List.range nv).filter (fun u => decide (u < v)) |>.map
    fun u => ggBlockSize bound (varOccCount clauses u)).sum

private def ggTotalVars (clauses : List Clause3) (nv : Nat) : Nat :=
  let bound := 3 * clauses.length
  ((List.range nv).map fun u => ggBlockSize bound (varOccCount clauses u)).sum

private lemma ggVarOffset_add_blockSize_le {clauses : List Clause3} {nv v : Nat} (hv : v < nv) :
    ggVarOffset clauses nv v + ggBlockSize (3 * clauses.length) (varOccCount clauses v) ≤
      ggTotalVars clauses nv := by
  have hs := list_filter_sum_add_le (fun u => ggBlockSize (3 * clauses.length) (varOccCount clauses u))
    (List.range nv) v
  simpa only [ggVarOffset, ggTotalVars, List.mem_range.mpr hv, ↓reduceIte] using hs

private lemma ggVarOffset_disjoint {clauses : List Clause3} {nv u v : Nat} (huv : u < v)
    (hv : v < nv) :
    ggVarOffset clauses nv u + ggBlockSize (3 * clauses.length) (varOccCount clauses u) ≤
      ggVarOffset clauses nv v := by
  have hs := list_filter_sum_lt_le (fun w => ggBlockSize (3 * clauses.length) (varOccCount clauses w))
    (List.range nv) huv
  simpa only [ggVarOffset, List.mem_range.mpr (lt_trans huv hv), ↓reduceIte] using hs

private lemma ggTotalVars_le_twelve_mul (clauses : List Clause3) (nv : Nat)
    (hwf : ∀ cl ∈ clauses, ∀ l ∈ cl.lits, l.var < nv) :
    ggTotalVars clauses nv ≤ nv + 12 * clauses.length := by
  dsimp only [ggTotalVars]
  have hterm : ∀ u : Nat,
      ggBlockSize (3 * clauses.length) (varOccCount clauses u) ≤ 1 + 4 * varOccCount clauses u := by
    intro u
    by_cases h1 : varOccCount clauses u ≤ 1
    · simp only [ggBlockSize, ggBlockSide, h1, ↓reduceIte]; omega
    · have h2 := ggBlockSize_le_four_occ (varOccCount_le_three_mul clauses u) (by omega)
      omega
  have hsum : ∀ (xs : List Nat),
      (xs.map fun u => ggBlockSize (3 * clauses.length) (varOccCount clauses u)).sum ≤
        xs.length + 4 * (xs.map (varOccCount clauses)).sum := by
    intro xs; induction xs with
    | nil => simp only [List.map_nil, List.sum_nil, List.length_nil, mul_zero, add_zero, le_refl]
    | cons a t ih =>
        have ha := hterm a
        simp only [List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
        omega
  have h1 := hsum (List.range nv)
  have h2 := sum_varOccCount_le clauses nv hwf
  rw [List.length_range] at h1
  omega

/-- Constant bounded-occurrence bound `2377` (`1 + 2 * 54 * (1 + 1 + 10 + 10)`) for `MAX-3SAT(B)`. -/
def ggSatBound : Nat := 2377

private def prefixClauseOcc (clauses : List Clause3) (cIdx v : Nat) : Nat :=
  ((List.range clauses.length).filter fun j => decide (j < cIdx)).map
    (fun j => (clauses.getD j (.c1 ⟨0, false⟩)).occCount v) |>.sum

private def rewriteClauseLit (x : CNF3Inst) (cIdx intraOffset : Nat) (l : Lit) : Lit :=
  let v := l.var
  let off := ggVarOffset x.clauses x.numVars v
  let slot := prefixClauseOcc x.clauses cIdx v + intraOffset
  ⟨off + slot, l.neg⟩

private def rewriteClause (x : CNF3Inst) (cIdx : Nat) : Clause3 → Clause3
  | .c1 l1 => .c1 (rewriteClauseLit x cIdx 0 l1)
  | .c2 l1 l2 =>
      let i2 := if l1.var == l2.var then 1 else 0
      .c2 (rewriteClauseLit x cIdx 0 l1) (rewriteClauseLit x cIdx i2 l2)
  | .c3 l1 l2 l3 =>
      let i2 := if l1.var == l2.var then 1 else 0
      let i3 := (if l1.var == l3.var then 1 else 0) + (if l2.var == l3.var then 1 else 0)
      .c3 (rewriteClauseLit x cIdx 0 l1) (rewriteClauseLit x cIdx i2 l2)
        (rewriteClauseLit x cIdx i3 l3)

private def expStepClauses (m off copies : Nat) (step : Nat → Nat → Nat × Nat) : List Clause3 :=
  (List.range copies).flatMap fun _ =>
    (List.range m).flatMap fun r =>
      (List.range m).flatMap fun c =>
        let q := step r c
        if decide (r = q.1) && decide (c = q.2) then []
        else [Clause3.c2 ⟨off + r * m + c, true⟩ ⟨off + q.1 * m + q.2, false⟩]

private def expClausesForVar (x : CNF3Inst) (v : Nat) : List Clause3 :=
  let occ := varOccCount x.clauses v
  if occ ≤ 1 then []
  else
    let m := ggBlockSide (3 * x.clauses.length) occ
    let off := ggVarOffset x.clauses x.numVars v
    expStepClauses m off 54 (fun r c => ((r + 2 * c) % m, c)) ++
      expStepClauses m off 54 (fun r c => (r, (c + 2 * r) % m)) ++
      expStepClauses m off 540 (fun r c => ((r + 1) % m, c)) ++
      expStepClauses m off 540 (fun r c => (r, (c + 1) % m))

private def max3SATToMax3SATBClauses (x : CNF3Inst) : List Clause3 :=
  ((List.range x.clauses.length).map fun cIdx =>
    rewriteClause x cIdx (x.clauses.getD cIdx (.c1 ⟨0, false⟩))) ++
    ((List.range x.numVars).flatMap (expClausesForVar x))

private lemma prefixClauseOcc_add_le {clauses : List Clause3} {cIdx v : Nat}
    (hc : cIdx < clauses.length) :
    prefixClauseOcc clauses cIdx v + (clauses.getD cIdx (.c1 ⟨0, false⟩)).occCount v ≤
      varOccCount clauses v := by
  rw [clause3_occCount_eq_sum]
  have hs := list_filter_sum_add_le (fun j => (clauses.getD j (.c1 ⟨0, false⟩)).occCount v)
    (List.range clauses.length) cIdx
  simpa only [prefixClauseOcc, List.mem_range.mpr hc, ↓reduceIte] using hs

private lemma prefixClauseOcc_lt_of_lt {clauses : List Clause3} {c1 c2 v : Nat}
    (h12 : c1 < c2) (hc2 : c2 < clauses.length) :
    prefixClauseOcc clauses c1 v + (clauses.getD c1 (.c1 ⟨0, false⟩)).occCount v ≤
      prefixClauseOcc clauses c2 v := by
  have hs := list_filter_sum_lt_le (fun j => (clauses.getD j (.c1 ⟨0, false⟩)).occCount v)
    (List.range clauses.length) h12
  simpa only [prefixClauseOcc, List.mem_range.mpr (lt_trans h12 hc2), ↓reduceIte] using hs

private def clauseSlotOffsets : Clause3 → List (Lit × Nat)
  | .c1 l1 => [(l1, 0)]
  | .c2 l1 l2 => [(l1, 0), (l2, if l1.var == l2.var then 1 else 0)]
  | .c3 l1 l2 l3 =>
      [(l1, 0), (l2, if l1.var == l2.var then 1 else 0),
       (l3, (if l1.var == l3.var then 1 else 0) + (if l2.var == l3.var then 1 else 0))]

private lemma rewriteClause_lits_map (x : CNF3Inst) (cIdx : Nat) (cl : Clause3) :
    (rewriteClause x cIdx cl).lits =
      (clauseSlotOffsets cl).map fun p => rewriteClauseLit x cIdx p.2 p.1 := by
  cases cl <;> simp only [rewriteClause, Clause3.lits, clauseSlotOffsets, List.map_cons, List.map_nil]

private lemma clauseSlotOffsets_bounds (cl : Clause3) :
    ∀ p ∈ clauseSlotOffsets cl, p.2 < cl.occCount p.1.var := by
  cases cl with
  | c1 l1 =>
      intro p hp; rw [List.mem_singleton.mp hp]
      simp [Clause3.occCount, Clause3.lits]
  | c2 l1 l2 =>
      intro p hp; simp only [clauseSlotOffsets, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;>
        simp [Clause3.occCount, Clause3.lits, List.countP_cons, List.countP_nil]
  | c3 l1 l2 l3 =>
      intro p hp; simp only [clauseSlotOffsets, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;>
        simp [Clause3.occCount, Clause3.lits, List.countP_cons, List.countP_nil]
      all_goals omega

private lemma clauseSlotOffsets_mem (cl : Clause3) :
    ∀ p ∈ clauseSlotOffsets cl, p.1 ∈ cl.lits := by
  cases cl with
  | c1 l1 =>
      intro p hp; rw [List.mem_singleton.mp hp]; simp [Clause3.lits]
  | c2 l1 l2 =>
      intro p hp; simp only [clauseSlotOffsets, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> simp [Clause3.lits]
  | c3 l1 l2 l3 =>
      intro p hp; simp only [clauseSlotOffsets, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> simp [Clause3.lits]

private lemma clauseSlotOffsets_nodup (cl : Clause3) :
    ((clauseSlotOffsets cl).map fun p => (p.1.var, p.2)).Nodup := by
  cases cl with
  | c1 l1 => simp [clauseSlotOffsets]
  | c2 l1 l2 => by_cases h : l1.var = l2.var <;> simp [clauseSlotOffsets, h]
  | c3 l1 l2 l3 =>
      by_cases h12 : l1.var = l2.var <;> by_cases h13 : l1.var = l3.var <;>
        by_cases h23 : l2.var = l3.var <;> simp [clauseSlotOffsets, h12, h13, h23]

private lemma rewriteClause_eval_eq (x : CNF3Inst) (cIdx : Nat) (cl : Clause3) (a y : List Bool)
    (h : ∀ p ∈ clauseSlotOffsets cl, (rewriteClauseLit x cIdx p.2 p.1).eval y = p.1.eval a) :
    (rewriteClause x cIdx cl).eval y = cl.eval a := by
  cases hcl : cl with
  | c1 l1 =>
      have h1 := h (l1, 0) (by simp only [hcl, clauseSlotOffsets, List.mem_singleton])
      simp only [Clause3.eval, Clause3.toTriple, rewriteClause, h1]
  | c2 l1 l2 =>
      set i2 := if l1.var == l2.var then 1 else 0
      have h1 := h (l1, 0) (by rw [hcl, clauseSlotOffsets]; exact List.mem_cons_self)
      have h2 := h (l2, i2) (by rw [hcl, clauseSlotOffsets]; exact List.mem_cons_of_mem _ List.mem_cons_self)
      simp only [Clause3.eval, Clause3.toTriple, rewriteClause] at h1 h2 ⊢; rw [h1, h2]
  | c3 l1 l2 l3 =>
      set i2 := if l1.var == l2.var then 1 else 0
      set i3 := (if l1.var == l3.var then 1 else 0) + (if l2.var == l3.var then 1 else 0)
      have h1 := h (l1, 0) (by rw [hcl, clauseSlotOffsets]; exact List.mem_cons_self)
      have h2 := h (l2, i2) (by rw [hcl, clauseSlotOffsets]; exact List.mem_cons_of_mem _ List.mem_cons_self)
      have h3 := h (l3, i3)
        (by rw [hcl, clauseSlotOffsets]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      simp only [Clause3.eval, Clause3.toTriple, rewriteClause] at h1 h2 h3 ⊢; rw [h1, h2, h3]

private lemma rewriteClause_vars_lt (x : CNF3Inst) (cIdx : Nat) (hc : cIdx < x.clauses.length) :
    let cl := x.clauses.getD cIdx (.c1 ⟨0, false⟩)
    ∀ l ∈ (rewriteClause x cIdx cl).lits, l.var < ggTotalVars x.clauses x.numVars := by
  intro cl l hl
  rw [rewriteClause_lits_map, List.mem_map] at hl
  rcases hl with ⟨p, hp, rfl⟩
  have hcl_mem : cl ∈ x.clauses := by
    rw [show cl = x.clauses[cIdx] by simp only [cl, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hc, Option.getD_some]]
    exact List.getElem_mem hc
  have hv : p.1.var < x.numVars := x.vars_lt cl hcl_mem p.1 (clauseSlotOffsets_mem cl p hp)
  have h1 := prefixClauseOcc_add_le (clauses := x.clauses) (v := p.1.var) hc
  have hk : p.2 < (x.clauses.getD cIdx (.c1 ⟨0, false⟩)).occCount p.1.var := clauseSlotOffsets_bounds cl p hp
  have h3 := ggBlockSize_ge_occ (varOccCount_le_three_mul x.clauses p.1.var)
  have h4 := ggVarOffset_add_blockSize_le (clauses := x.clauses) (nv := x.numVars) hv
  dsimp only [rewriteClauseLit]; omega

private lemma grid_flat_lt {r c m : Nat} (hr : r < m) (hc : c < m) : r * m + c < m * m :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc (r * m))
    (Nat.succ_mul r m ▸ Nat.mul_le_mul_right m hr)

private lemma expStepClauses_var_bounds {m off copies : Nat} {step : Nat → Nat → Nat × Nat}
    (hstep : ∀ r c, r < m → c < m → (step r c).1 < m ∧ (step r c).2 < m) :
    ∀ cl ∈ expStepClauses m off copies step, ∀ l ∈ cl.lits, off ≤ l.var ∧ l.var < off + m * m := by
  intro cl hcl l hl
  simp only [expStepClauses, List.mem_flatMap, List.mem_range] at hcl
  rcases hcl with ⟨_, _, r, hr, c, hc, hcl'⟩
  split_ifs at hcl' with heq
  · simp at hcl'
  · simp only [List.mem_singleton] at hcl'; subst hcl'
    simp only [Clause3.lits, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · have : r * m + c < m * m := grid_flat_lt hr hc
      dsimp only; omega
    · have hs := hstep r c hr hc
      have : (step r c).1 * m + (step r c).2 < m * m := grid_flat_lt hs.1 hs.2
      dsimp only; omega

private lemma expClausesForVar_mem_spec (x : CNF3Inst) (v : Nat) (cl : Clause3)
    (hcl : cl ∈ expClausesForVar x v) :
    let m := ggBlockSide (3 * x.clauses.length) (varOccCount x.clauses v)
    let off := ggVarOffset x.clauses x.numVars v
    ∃ copies step, (∀ r c, r < m → c < m → (step r c).1 < m ∧ (step r c).2 < m) ∧
      cl ∈ expStepClauses m off copies step := by
  dsimp only [expClausesForVar] at hcl; split_ifs at hcl with h1
  · simp at hcl
  · have hm_pos : 0 < ggBlockSide (3 * x.clauses.length) (varOccCount x.clauses v) :=
      ggBlockSide_pos (varOccCount_le_three_mul x.clauses v)
    simp only [List.mem_append] at hcl
    rcases hcl with ((hcl | hcl) | hcl) | hcl
    · exact ⟨54, _, fun _ c _ hc => ⟨Nat.mod_lt _ hm_pos, hc⟩, hcl⟩
    · exact ⟨54, _, fun r _ hr _ => ⟨hr, Nat.mod_lt _ hm_pos⟩, hcl⟩
    · exact ⟨540, _, fun _ c _ hc => ⟨Nat.mod_lt _ hm_pos, hc⟩, hcl⟩
    · exact ⟨540, _, fun r _ hr _ => ⟨hr, Nat.mod_lt _ hm_pos⟩, hcl⟩

private lemma max3SATToMax3SATB_vars_lt (x : CNF3Inst) :
    ∀ cl ∈ max3SATToMax3SATBClauses x, ∀ l ∈ cl.lits, l.var < ggTotalVars x.clauses x.numVars := by
  intro cl hcl l hl
  simp only [max3SATToMax3SATBClauses, List.mem_append, List.mem_map, List.mem_flatMap,
    List.mem_range] at hcl
  rcases hcl with ⟨cIdx, hc, rfl⟩ | ⟨v, hv, hcl⟩
  · exact rewriteClause_vars_lt x cIdx hc l hl
  · rcases expClausesForVar_mem_spec x v cl hcl with ⟨_, _, hst, hcl'⟩
    have hb := expStepClauses_var_bounds hst cl hcl' l hl
    have htot := ggVarOffset_add_blockSize_le (clauses := x.clauses) (nv := x.numVars) hv
    change _ + ggBlockSide _ _ * ggBlockSide _ _ ≤ _ at htot
    omega

private lemma varOccCount_append (cs1 cs2 : List Clause3) (v : Nat) :
    varOccCount (cs1 ++ cs2) v = varOccCount cs1 v + varOccCount cs2 v := by
  simp [varOccCount]

private lemma varOccCount_flatMap {α : Type} (xs : List α) (f : α → List Clause3) (v : Nat) :
    varOccCount (xs.flatMap f) v = (xs.map fun x => varOccCount (f x) v).sum := by
  induction xs with
  | nil => simp [varOccCount]
  | cons a t ih => simp [List.flatMap_cons, varOccCount_append, ih]

private lemma sum_unique_le_bound {α : Type} (xs : List α) (f : α → Nat) (M : Nat)
    (h1 : ∀ a ∈ xs, f a ≤ M) (huniq : ∀ a b, a ∈ xs → b ∈ xs → 0 < f a → 0 < f b → a = b)
    (hnodup : xs.Nodup) : (xs.map f).sum ≤ M := by
  induction xs with
  | nil => simp
  | cons a t ih =>
      rcases List.nodup_cons.mp hnodup with ⟨ha_notin, ht_nodup⟩
      have iht := ih (fun x hx => h1 x (List.mem_cons_of_mem _ hx))
        (fun x y hx hy => huniq x y (List.mem_cons_of_mem _ hx) (List.mem_cons_of_mem _ hy)) ht_nodup
      have haM := h1 a List.mem_cons_self
      simp only [List.map_cons, List.sum_cons]
      by_cases ha0 : f a = 0
      · omega
      · have hzero : (t.map f).sum = 0 := by
          rw [List.sum_eq_zero_iff]; intro y hy
          rw [List.mem_map] at hy; rcases hy with ⟨b, hb, rfl⟩
          by_contra hb0
          have heq := huniq a b List.mem_cons_self (List.mem_cons_of_mem _ hb)
            (Nat.pos_of_ne_zero ha0) (Nat.pos_of_ne_zero hb0)
          exact ha_notin (heq ▸ hb)
        omega

private lemma ggSlot_inj (x : CNF3Inst) (c1 c2 : Nat)
    (hc1 : c1 < x.clauses.length) (hc2 : c2 < x.clauses.length)
    (l1 l2 : Lit) (k1 k2 : Nat)
    (hl1 : l1 ∈ (x.clauses.getD c1 (.c1 ⟨0, false⟩)).lits)
    (hl2 : l2 ∈ (x.clauses.getD c2 (.c1 ⟨0, false⟩)).lits)
    (hk1 : k1 < (x.clauses.getD c1 (.c1 ⟨0, false⟩)).occCount l1.var)
    (hk2 : k2 < (x.clauses.getD c2 (.c1 ⟨0, false⟩)).occCount l2.var)
    (heq : (rewriteClauseLit x c1 k1 l1).var = (rewriteClauseLit x c2 k2 l2).var) :
    c1 = c2 ∧ l1.var = l2.var ∧ k1 = k2 := by
  have hm1 : x.clauses.getD c1 (.c1 ⟨0, false⟩) ∈ x.clauses := by
    rw [show x.clauses.getD c1 (.c1 ⟨0, false⟩) = x.clauses[c1] by simp [hc1]]
    exact List.getElem_mem hc1
  have hm2 : x.clauses.getD c2 (.c1 ⟨0, false⟩) ∈ x.clauses := by
    rw [show x.clauses.getD c2 (.c1 ⟨0, false⟩) = x.clauses[c2] by simp [hc2]]
    exact List.getElem_mem hc2
  have hv1 : l1.var < x.numVars := x.vars_lt _ hm1 l1 hl1
  have hv2 : l2.var < x.numVars := x.vars_lt _ hm2 l2 hl2
  have hp1 := prefixClauseOcc_add_le (clauses := x.clauses) (v := l1.var) hc1
  have hp2 := prefixClauseOcc_add_le (clauses := x.clauses) (v := l2.var) hc2
  have hs1 := ggBlockSize_ge_occ (varOccCount_le_three_mul x.clauses l1.var)
  have hs2 := ggBlockSize_ge_occ (varOccCount_le_three_mul x.clauses l2.var)
  dsimp only [rewriteClauseLit] at heq
  have hvar : l1.var = l2.var := by
    rcases lt_trichotomy l1.var l2.var with hlt | hveq | hgt
    · have hgap := ggVarOffset_disjoint (clauses := x.clauses) hlt hv2; omega
    · exact hveq
    · have hgap := ggVarOffset_disjoint (clauses := x.clauses) hgt hv1; omega
  have hc_eq : c1 = c2 := by
    rcases lt_trichotomy c1 c2 with hlt | hceq | hgt
    · have hgap := prefixClauseOcc_lt_of_lt (clauses := x.clauses) (v := l1.var) hlt hc2
      rw [hvar] at hgap heq hk1; omega
    · exact hceq
    · have hgap := prefixClauseOcc_lt_of_lt (clauses := x.clauses) (v := l1.var) hgt hc1
      rw [hvar] at hgap heq; omega
  subst hc_eq
  rw [hvar] at heq
  exact ⟨rfl, hvar, by omega⟩

private lemma rewriteClause_occCount_le_one (x : CNF3Inst) (cIdx z : Nat)
    (hc : cIdx < x.clauses.length) :
    (rewriteClause x cIdx (x.clauses.getD cIdx (.c1 ⟨0, false⟩))).occCount z ≤ 1 := by
  set cl := x.clauses.getD cIdx (.c1 ⟨0, false⟩)
  have hcp : ∀ xs : List (Lit × Nat), (xs.map fun p => (p.1.var, p.2)).Nodup →
      (∀ a ∈ xs, ∀ b ∈ xs,
        (rewriteClauseLit x cIdx a.2 a.1).var = z →
        (rewriteClauseLit x cIdx b.2 b.1).var = z → (a.1.var, a.2) = (b.1.var, b.2)) →
      (xs.map fun p => rewriteClauseLit x cIdx p.2 p.1).countP (fun l => decide (l.var = z)) ≤ 1 := by
    intro xs; induction xs with
    | nil => simp
    | cons a t ih =>
        intro hnd hxs
        rw [List.map_cons] at hnd
        rcases List.nodup_cons.mp hnd with ⟨ha_n, ht_n⟩
        have iht := ih ht_n fun u hu v hv => hxs u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv)
        rw [List.map_cons, List.countP_cons]
        by_cases ha : (rewriteClauseLit x cIdx a.2 a.1).var = z
        · have hz : (t.map fun p => rewriteClauseLit x cIdx p.2 p.1).countP (fun l => decide (l.var = z)) = 0 := by
            rw [List.countP_eq_zero]; intro l hl
            rw [List.mem_map] at hl; rcases hl with ⟨b, hb, rfl⟩
            simp only [decide_eq_true_eq]
            intro hbz
            have heq := hxs a List.mem_cons_self b (List.mem_cons_of_mem _ hb) ha hbz
            exact ha_n (heq ▸ List.mem_map.mpr ⟨b, hb, rfl⟩)
          simp [ha, hz]
        · simp [ha]; exact le_trans (by simpa [List.countP_map] using iht) le_rfl
  dsimp only [Clause3.occCount]; rw [rewriteClause_lits_map]
  refine hcp (clauseSlotOffsets cl) (clauseSlotOffsets_nodup cl) fun a ha b hb haz hbz => ?_
  have hs := ggSlot_inj x cIdx cIdx hc hc a.1 b.1 a.2 b.2
    (clauseSlotOffsets_mem cl a ha) (clauseSlotOffsets_mem cl b hb)
    (clauseSlotOffsets_bounds cl a ha) (clauseSlotOffsets_bounds cl b hb) (haz.trans hbz.symm)
  exact Prod.ext hs.2.1 hs.2.2

private lemma rewriteClause_occCount_pos_mem (x : CNF3Inst) (cIdx z : Nat)
    (_hc : cIdx < x.clauses.length)
    (hpos : 0 < (rewriteClause x cIdx (x.clauses.getD cIdx (.c1 ⟨0, false⟩))).occCount z) :
    ∃ l ∈ (x.clauses.getD cIdx (.c1 ⟨0, false⟩)).lits,
      ∃ k < (x.clauses.getD cIdx (.c1 ⟨0, false⟩)).occCount l.var,
        (rewriteClauseLit x cIdx k l).var = z := by
  set cl := x.clauses.getD cIdx (.c1 ⟨0, false⟩)
  dsimp only [Clause3.occCount] at hpos
  rw [rewriteClause_lits_map, List.countP_pos_iff] at hpos
  rcases hpos with ⟨r, hr, hrz⟩
  rw [List.mem_map] at hr; rcases hr with ⟨p, hp, rfl⟩
  exact ⟨p.1, clauseSlotOffsets_mem cl p hp, p.2, clauseSlotOffsets_bounds cl p hp, of_decide_eq_true hrz⟩

private lemma origClauses_varOccCount_le_one (x : CNF3Inst) (z : Nat) :
    varOccCount ((List.range x.clauses.length).map fun cIdx =>
      rewriteClause x cIdx (x.clauses.getD cIdx (.c1 ⟨0, false⟩))) z ≤ 1 := by
  dsimp only [varOccCount]
  rw [List.map_map]
  refine sum_unique_le_bound (List.range x.clauses.length)
    (fun cIdx => (rewriteClause x cIdx (x.clauses.getD cIdx (.c1 ⟨0, false⟩))).occCount z) 1
    (fun cIdx hc => rewriteClause_occCount_le_one x cIdx z (List.mem_range.mp hc))
    (fun c1 c2 hc1 hc2 hp1 hp2 => by
      rcases rewriteClause_occCount_pos_mem x c1 z (List.mem_range.mp hc1) hp1 with ⟨l1, hl1, k1, hk1, he1⟩
      rcases rewriteClause_occCount_pos_mem x c2 z (List.mem_range.mp hc2) hp2 with ⟨l2, hl2, k2, hk2, he2⟩
      exact (ggSlot_inj x c1 c2 (List.mem_range.mp hc1) (List.mem_range.mp hc2)
        l1 l2 k1 k2 hl1 hl2 hk1 hk2 (he1.trans he2.symm)).1)
    List.nodup_range

private lemma expStepClauses_varOccCount_le (m off copies z : Nat)
    (step : Nat → Nat → Nat × Nat)
    (hstep : ∀ r c, r < m → c < m → (step r c).1 < m ∧ (step r c).2 < m)
    (hinj : ∀ r1 c1 r2 c2, r1 < m → c1 < m → r2 < m → c2 < m →
      step r1 c1 = step r2 c2 → r1 = r2 ∧ c1 = c2) :
    varOccCount (expStepClauses m off copies step) z ≤ 2 * copies := by
  set gridList := (List.range m).flatMap fun r => (List.range m).map fun c => (r, c)
  have hnodup_grid : gridList.Nodup := List.nodup_flatMap.mpr
    ⟨fun _ _ => List.nodup_range.map (fun _ _ h => (Prod.mk.inj h).2),
     List.nodup_range.pairwise_of_forall_ne fun _ _ _ _ hne p hp1 hp2 => by
      rcases List.mem_map.mp hp1 with ⟨_, _, rfl⟩; rcases List.mem_map.mp hp2 with ⟨_, _, h⟩
      exact hne (Prod.mk.inj h).1.symm⟩
  have hmem_grid : ∀ p ∈ gridList, p.1 < m ∧ p.2 < m := fun p hp => by
    simp only [gridList, List.mem_flatMap, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨r, hr, c, hc, rfl⟩; exact ⟨hr, hc⟩
  have hgrid_eq : ∀ r1 c1 r2 c2, r1 < m → c1 < m → r2 < m → c2 < m →
      r1 * m + c1 = r2 * m + c2 → r1 = r2 ∧ c1 = c2 := fun r1 c1 r2 c2 _ hc1 _ hc2 heq => by
    have hpos : 0 < m := lt_of_le_of_lt (Nat.zero_le _) hc1
    have hd := congrArg (· / m) heq; have hm := congrArg (· % m) heq
    rw [Nat.mul_comm r1 m, Nat.mul_comm r2 m] at hd hm
    rw [Nat.mul_add_div hpos, Nat.mul_add_div hpos, Nat.div_eq_of_lt hc1, Nat.div_eq_of_lt hc2] at hd
    rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hc1, Nat.mod_eq_of_lt hc2] at hm
    exact ⟨by omega, hm⟩
  set f1 : Nat × Nat → Nat := fun p =>
    if decide (p.1 = (step p.1 p.2).1) && decide (p.2 = (step p.1 p.2).2) then 0
    else if off + p.1 * m + p.2 = z then 1 else 0
  set f2 : Nat × Nat → Nat := fun p =>
    if decide (p.1 = (step p.1 p.2).1) && decide (p.2 = (step p.1 p.2).2) then 0
    else if off + (step p.1 p.2).1 * m + (step p.1 p.2).2 = z then 1 else 0
  have h1_le : (gridList.map f1).sum ≤ 1 :=
    sum_unique_le_bound gridList f1 1 (fun p _ => by dsimp only [f1]; split_ifs <;> omega)
      (fun p q hp hq hp0 hq0 => by
        have hpb := hmem_grid p hp; have hqb := hmem_grid q hq; dsimp only [f1] at hp0 hq0
        split_ifs at hp0 <;> split_ifs at hq0 <;> try omega
        exact Prod.ext (hgrid_eq p.1 p.2 q.1 q.2 hpb.1 hpb.2 hqb.1 hqb.2 (by omega)).1
          (hgrid_eq p.1 p.2 q.1 q.2 hpb.1 hpb.2 hqb.1 hqb.2 (by omega)).2) hnodup_grid
  have h2_le : (gridList.map f2).sum ≤ 1 :=
    sum_unique_le_bound gridList f2 1 (fun p _ => by dsimp only [f2]; split_ifs <;> omega)
      (fun p q hp hq hp0 hq0 => by
        have hpb := hmem_grid p hp; have hqb := hmem_grid q hq
        have hsp := hstep p.1 p.2 hpb.1 hpb.2; have hsq := hstep q.1 q.2 hqb.1 hqb.2; dsimp only [f2] at hp0 hq0
        split_ifs at hp0 <;> split_ifs at hq0 <;> try omega
        have hg := hgrid_eq _ _ _ _ hsp.1 hsp.2 hsq.1 hsq.2 (by omega)
        have hst := hinj p.1 p.2 q.1 q.2 hpb.1 hpb.2 hqb.1 hqb.2 (Prod.ext hg.1 hg.2)
        exact Prod.ext hst.1 hst.2) hnodup_grid
  set oneCopy : List Clause3 := (List.range m).flatMap fun r => (List.range m).flatMap fun c =>
    let q := step r c
    if decide (r = q.1) && decide (c = q.2) then []
    else [Clause3.c2 ⟨off + r * m + c, true⟩ ⟨off + q.1 * m + q.2, false⟩]
  have hone : varOccCount oneCopy z ≤ 2 := by
    have hsplit : ∀ (stepCl : Nat → Nat → List Clause3),
        varOccCount ((List.range m).flatMap fun r => (List.range m).flatMap fun c => stepCl r c) z =
          (gridList.map fun p => varOccCount (stepCl p.1 p.2) z).sum := fun stepCl => by
      dsimp only [gridList]
      have hfm : ∀ (xs : List Nat) (g : Nat → List (Nat × Nat)) (w : Nat × Nat → Nat),
          ((xs.flatMap g).map w).sum = (xs.map fun a => ((g a).map w).sum).sum := fun xs g w => by
        induction xs with | nil => simp | cons _ t ih => simp [List.flatMap_cons, List.sum_append, ih]
      rw [varOccCount_flatMap, hfm]; congr 1; apply List.map_congr_left; intro r _
      simp only [varOccCount_flatMap, List.map_map]; rfl
    have hsum_step : ∀ xs : List (Nat × Nat), (xs.map fun p => f1 p + f2 p).sum = (xs.map f1).sum + (xs.map f2).sum :=
      fun xs => by induction xs with | nil => simp | cons _ _ ih => simp [ih]; omega
    rw [hsplit]
    have hpt : (gridList.map fun p => varOccCount (let q := step p.1 p.2
        if decide (p.1 = q.1) && decide (p.2 = q.2) then []
        else [Clause3.c2 ⟨off + p.1 * m + p.2, true⟩ ⟨off + q.1 * m + q.2, false⟩]) z) =
        gridList.map fun p => f1 p + f2 p := by
      congr 1; ext p; dsimp only [f1, f2, varOccCount, Clause3.occCount, Clause3.lits]
      by_cases hloop : (decide (p.1 = (step p.1 p.2).1) && decide (p.2 = (step p.1 p.2).2)) = true
      · simp [hloop]
      · simp only [hloop, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, Clause3.occCount, Clause3.lits, List.countP_cons, List.countP_nil, decide_eq_true_eq]
        split_ifs <;> omega
    rw [hpt, hsum_step]; omega
  dsimp only [expStepClauses]; rw [varOccCount_flatMap]
  have hsum_c : ∀ xs : List Nat, (xs.map fun _ => varOccCount oneCopy z).sum ≤ 2 * xs.length := fun xs => by
    induction xs with | nil => simp | cons _ _ ih => rw [List.map_cons, List.sum_cons, List.length_cons]; omega
  simpa [oneCopy] using hsum_c (List.range copies)

private lemma add_mod_inj {m a b c : Nat} (hm : 0 < m) (hb : b < m) (hc : c < m)
    (h : (b + a) % m = (c + a) % m) : b = c := by
  have h1 := Nat.div_add_mod (b + a) m
  have h2 := Nat.div_add_mod (c + a) m
  rw [← h] at h2
  have hle : ∀ u v qu qv : Nat, v < m → u ≤ v →
      m * qu + (b + a) % m = u + a → m * qv + (b + a) % m = v + a → u = v := by
    intro u v qu qv hv huv hu hv'
    have hq : qu ≤ qv := by
      by_contra hlt; have hlt' : qv + 1 ≤ qu := by omega
      have : m * qv + m ≤ m * qu := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left m hlt'
      omega
    have hmul : m * (qv - qu) = v - u := by rw [Nat.mul_sub_left_distrib]; omega
    rcases Nat.eq_zero_or_pos (qv - qu) with h0 | hpos
    · rw [h0, mul_zero] at hmul; omega
    · have : m ≤ m * (qv - qu) := Nat.le_mul_of_pos_right m hpos; omega
  rcases le_total b c with hbc | hcb
  · exact hle b c ((b + a) / m) ((c + a) / m) hc hbc h1 h2
  · exact (hle c b ((c + a) / m) ((b + a) / m) hb hcb h2 h1).symm

private lemma expClausesForVar_varOccCount_le (x : CNF3Inst) (v z : Nat) (_hv : v < x.numVars) :
    varOccCount (expClausesForVar x v) z ≤ 2376 ∧
      (z < ggVarOffset x.clauses x.numVars v ∨
        ggVarOffset x.clauses x.numVars v + ggBlockSize (3 * x.clauses.length) (varOccCount x.clauses v) ≤ z →
        varOccCount (expClausesForVar x v) z = 0) := by
  dsimp only [expClausesForVar]
  split_ifs with h1
  · simp [varOccCount]
  · set m := ggBlockSide (3 * x.clauses.length) (varOccCount x.clauses v)
    set off := ggVarOffset x.clauses x.numVars v
    have hm_pos : 0 < m := ggBlockSide_pos (varOccCount_le_three_mul x.clauses v)
    have b1 := expStepClauses_varOccCount_le m off 54 z (fun r c => ((r + 2 * c) % m, c))
      (fun r c _ hc => ⟨Nat.mod_lt _ hm_pos, hc⟩)
      (fun r1 c1 r2 c2 hr1 hc1 hr2 hc2 heq => by
        have hc := (Prod.mk.inj heq).2; subst hc
        exact ⟨add_mod_inj hm_pos hr1 hr2 (Prod.mk.inj heq).1, rfl⟩)
    have b2 := expStepClauses_varOccCount_le m off 54 z (fun r c => (r, (c + 2 * r) % m))
      (fun r c hr _ => ⟨hr, Nat.mod_lt _ hm_pos⟩)
      (fun r1 c1 r2 c2 hr1 hc1 hr2 hc2 heq => by
        have hr := (Prod.mk.inj heq).1; subst hr
        exact ⟨rfl, add_mod_inj hm_pos hc1 hc2 (Prod.mk.inj heq).2⟩)
    have b3 := expStepClauses_varOccCount_le m off 540 z (fun r c => ((r + 1) % m, c))
      (fun r c _ hc => ⟨Nat.mod_lt _ hm_pos, hc⟩)
      (fun r1 c1 r2 c2 hr1 hc1 hr2 hc2 heq => by
        have hc := (Prod.mk.inj heq).2; subst hc
        exact ⟨add_mod_inj hm_pos hr1 hr2 (Prod.mk.inj heq).1, rfl⟩)
    have b4 := expStepClauses_varOccCount_le m off 540 z (fun r c => (r, (c + 1) % m))
      (fun r c hr _ => ⟨hr, Nat.mod_lt _ hm_pos⟩)
      (fun r1 c1 r2 c2 hr1 hc1 hr2 hc2 heq => by
        have hr := (Prod.mk.inj heq).1; subst hr
        exact ⟨rfl, add_mod_inj hm_pos hc1 hc2 (Prod.mk.inj heq).2⟩)
    constructor
    · simp only [varOccCount_append]; omega
    · intro hz
      dsimp only [varOccCount]; rw [List.sum_eq_zero_iff]
      intro c hc; rw [List.mem_map] at hc; rcases hc with ⟨cl, hcl, rfl⟩
      simp only [Clause3.occCount, List.countP_eq_zero]; intro l hl heq
      have hcl' : cl ∈ expClausesForVar x v := by
        dsimp only [expClausesForVar]; simp only [h1, ↓reduceIte]; exact hcl
      rcases expClausesForVar_mem_spec x v cl hcl' with ⟨_, _, hst, hstep⟩
      have hl' := expStepClauses_var_bounds hst cl hstep l hl
      change off ≤ l.var ∧ l.var < off + m * m at hl'
      have hzeq : l.var = z := of_decide_eq_true heq
      change z < off ∨ off + m * m ≤ z at hz
      omega

private lemma max3SATToMax3SATB_occ_le (x : CNF3Inst) (z : Nat) :
    varOccCount (max3SATToMax3SATBClauses x) z ≤ ggSatBound := by
  dsimp only [max3SATToMax3SATBClauses]
  rw [varOccCount_append, varOccCount_flatMap]
  have h1 := origClauses_varOccCount_le_one x z
  have hdisj : ∀ a b : Nat, a < b → a < x.numVars → b < x.numVars →
      0 < varOccCount (expClausesForVar x a) z → 0 < varOccCount (expClausesForVar x b) z → False := by
    intro a b hab ha hb hpa hpb
    have hd := ggVarOffset_disjoint (clauses := x.clauses) hab hb
    have hz0 := (expClausesForVar_varOccCount_le x a z ha).2
    have hnz : ¬(z < ggVarOffset x.clauses x.numVars a ∨
        ggVarOffset x.clauses x.numVars a + ggBlockSize (3 * x.clauses.length) (varOccCount x.clauses a) ≤ z) :=
      fun h => by have := hz0 h; omega
    have hz_lt_b : z < ggVarOffset x.clauses x.numVars b := lt_of_lt_of_le (by omega) hd
    have hz0b := (expClausesForVar_varOccCount_le x b z hb).2 (Or.inl hz_lt_b)
    omega
  have h2 := sum_unique_le_bound (List.range x.numVars)
    (fun v => varOccCount (expClausesForVar x v) z) 2376
    (fun v hv => (expClausesForVar_varOccCount_le x v z (List.mem_range.mp hv)).1)
    (fun u v hu hv hpu hpv => by
      have hu' := List.mem_range.mp hu; have hv' := List.mem_range.mp hv
      rcases lt_trichotomy u v with hlt | heq | hgt
      · exact absurd hpv (fun h => hdisj u v hlt hu' hv' hpu h)
      · exact heq
      · exact absurd hpu (fun h => hdisj v u hgt hv' hu' hpv h))
    List.nodup_range
  change _ + _ ≤ 2377
  omega

private def max3SATToMax3SATB (x : CNF3Inst) : CNF3BInst ggSatBound :=
  ⟨⟨ggTotalVars x.clauses x.numVars, max3SATToMax3SATBClauses x, max3SATToMax3SATB_vars_lt x⟩,
   by simp only [List.all_eq_true, decide_eq_true_eq]
      intro v _; exact max3SATToMax3SATB_occ_le x v⟩

private lemma val_size_prod_fst {α β : Type} (ca : ValCodec α) (cb : ValCodec β) (p : α × β) :
    (ca.encode p.1).size ≤ ((codecProd ca cb).encode p).size := by
  simp only [codecProd, Val.size]; omega

private lemma expStepClauses_eq_flatten (m off copies : Nat) (step : Nat → Nat → Nat × Nat) :
    expStepClauses m off copies step =
      ((List.range copies).map fun _ =>
        (List.range m).flatMap fun r =>
          (List.range m).flatMap fun c =>
            let q := step r c
            if decide (r = q.1) && decide (c = q.2) then []
            else [Clause3.c2 ⟨off + r * m + c, true⟩ ⟨off + q.1 * m + q.2, false⟩]).flatten := by
  have hfl : ∀ (xs : List Nat) (l : List Clause3),
      (xs.map fun _ => l).flatten = xs.flatMap fun _ => l := fun xs l => by
    induction xs with
    | nil => rfl
    | cons _ t ih => simp only [List.map_cons, List.flatten_cons, List.flatMap_cons, ih]
  exact (hfl _ _).symm

private def varOccCount_poly {γ : Type} {cg : ValCodec γ} {clsFn : γ → List Clause3} {vFn : γ → Nat}
    (hcls : PolyTime cg (codecList codecClause3) clsFn) (hv : PolyTime cg codecNat vFn) :
    PolyTime cg codecNat (fun e => varOccCount (clsFn e) (vFn e)) :=
  let cPair := codecProd cg codecClause3
  let hOcc1 : PolyTime cPair codecNat (fun p => p.2.occCount (vFn p.1)) :=
    polyTime_listCountP (polyTime_comp clause3LitsPoly (polyTime_snd (polyTime_id cPair)))
      (polyTime_eq (polyTime_comp litVarPoly (polyTime_snd (polyTime_id _)))
        (polyTime_comp hv (polyTime_comp (polyTime_fst (polyTime_id cPair)) (polyTime_fst (polyTime_id _)))))
  polyTime_listSum (polyTime_listMap hcls hOcc1)

private def expStepClauses_poly {γ : Type} {cg : ValCodec γ} (C D copies : Nat)
    {mFn offFn : γ → Nat} {step : Nat → Nat → Nat → Nat × Nat}
    (hm : PolyTime cg codecNat mFn) (hoff : PolyTime cg codecNat offFn)
    (hstep : PolyTime (codecProd codecNat (codecProd codecNat codecNat)) (codecProd codecNat codecNat)
      (fun q => step q.1 q.2.1 q.2.2))
    (hmCap : ∀ e, mFn e ≤ C * ((cg.encode e).size + 1) ^ D) :
    PolyTime cg (codecList codecClause3) (fun e => expStepClauses (mFn e) (offFn e) copies (step (mFn e))) :=
  let cR := codecProd cg codecNat
  let cRC := codecProd cR codecNat
  let hmR := polyTime_comp hm (polyTime_fst (polyTime_id cR))
  let hr_range := polyTime_rangeBounded C D hm hmCap
  let hc_range := polyTime_rangeBounded C D hmR fun p => by
    have hsz := val_size_prod_fst cg codecNat p
    exact le_trans (hmCap p.1) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hsz) _))
  let hge := polyTime_comp (fstPoly cg codecNat) (fstPoly cR codecNat)
  let hr := polyTime_comp (sndPoly cg codecNat) (fstPoly cR codecNat)
  let hc := sndPoly cR codecNat
  let hmRC := polyTime_comp hm hge
  let hq := polyTime_comp hstep (polyTime_pair hmRC (polyTime_pair hr hc))
  let hq1 := polyTime_fst hq; let hq2 := polyTime_snd hq
  let hoffRC := polyTime_comp hoff hge
  let hpIdx := polyTime_natAdd (polyTime_natAdd hoffRC (polyTime_natMul hr hmRC)) hc
  let hqIdx := polyTime_natAdd (polyTime_natAdd hoffRC (polyTime_natMul hq1 hmRC)) hq2
  let hCl := polyTime_mkClause2
    (polyTime_mkLit hpIdx (polyTime_const cRC codecBool true))
    (polyTime_mkLit hqIdx (polyTime_const cRC codecBool false))
  let cNil := polyTime_const cRC (codecList codecClause3) []
  let hInner := polyTime_ite (polyTime_boolAnd (polyTime_eq hr hq1) (polyTime_eq hc hq2))
    cNil (polyTime_listCons hCl cNil)
  let hAll := polyTime_listFlatten
    (polyTime_repeatN copies (polyTime_listFlatMap hr_range (polyTime_listFlatMap hc_range hInner)))
  ⟨hAll.prog, fun e => by
    have hs := hAll.spec e
    rw [← expStepClauses_eq_flatten (mFn e) (offFn e) copies (step (mFn e))] at hs
    exact hs⟩

private def cnf3GGBlockSidePoly :
    PolyTime (codecProd codecCNF3Inst codecNat) codecNat
      (fun p => ggBlockSide (3 * p.1.clauses.length) (varOccCount p.1.clauses p.2)) :=
  let cXN := codecProd codecCNF3Inst codecNat
  let hx := fstPoly codecCNF3Inst codecNat
  let hBound := polyTime_natMul (polyTime_const cXN codecNat 3) (polyTime_listLen (polyTime_comp cnf3ClausesPoly hx))
  let hOcc := varOccCount_poly (polyTime_comp cnf3ClausesPoly hx) (sndPoly _ _)
  ggBlockSide_poly 3 1 hBound hOcc fun p => by
    have hb := (cnf3Inst_size_bounds p.1).2; have hsz := val_size_prod_fst codecCNF3Inst codecNat p
    simp only [Nat.pow_one]; omega

private def cnf3GGBlockSizePoly :
    PolyTime (codecProd codecCNF3Inst codecNat) codecNat
      (fun p => ggBlockSize (3 * p.1.clauses.length) (varOccCount p.1.clauses p.2)) :=
  polyTime_natMul cnf3GGBlockSidePoly cnf3GGBlockSidePoly

private def cnf3GGOffsetPoly :
    PolyTime (codecProd codecCNF3Inst codecNat) codecNat
      (fun p => ggVarOffset p.1.clauses p.1.numVars p.2) :=
  let cXN := codecProd codecCNF3Inst codecNat
  let hVarRange := polyTime_rangeBounded 1 1 (polyTime_comp cnf3NumVarsPoly (fstPoly _ _)) fun p => by
    have hb := (cnf3Inst_size_bounds p.1).1
    have hsz : (codecCNF3Inst.encode p.1).size ≤ ((codecProd codecCNF3Inst codecNat).encode p).size := by
      simp only [codecProd, Val.size]; omega
    simp only [Nat.one_mul, Nat.pow_one]; omega
  polyTime_listSum (polyTime_listMap
    (polyTime_listFilter hVarRange
      (polyTime_natLt (sndPoly cXN codecNat) (polyTime_comp (sndPoly _ _) (fstPoly cXN codecNat))))
    (polyTime_comp cnf3GGBlockSizePoly (polyTime_pair
      (polyTime_comp (fstPoly _ _) (fstPoly cXN codecNat)) (sndPoly cXN codecNat))))

private def prefixClauseOcc_poly :
    PolyTime (codecProd codecCNF3Inst (codecProd codecNat codecNat)) codecNat
      (fun p => prefixClauseOcc p.1.clauses p.2.1 p.2.2) :=
  let cEnv := codecProd codecCNF3Inst (codecProd codecNat codecNat)
  let hx' : PolyTime cEnv codecCNF3Inst Prod.fst := ⟨.fst, fun _ => rfl⟩
  let hc' : PolyTime cEnv codecNat (fun p => p.2.1) :=
    polyTime_comp (fstPoly codecNat codecNat) (sndPoly codecCNF3Inst (codecProd codecNat codecNat))
  let hCRange := polyTime_rangeBounded 1 1 (polyTime_listLen (polyTime_comp cnf3ClausesPoly hx')) fun p => by
    dsimp only [cEnv]
    have hb := (cnf3Inst_size_bounds p.1).2
    have hsz : (codecCNF3Inst.encode p.1).size ≤
        ((codecProd codecCNF3Inst (codecProd codecNat codecNat)).encode p).size := by
      simp only [codecProd, Val.size]; omega
    simp only [Nat.one_mul, Nat.pow_one]; omega
  let hFilt := polyTime_listFilter hCRange
    (polyTime_natLt (sndPoly cEnv codecNat) (polyTime_comp hc' (fstPoly cEnv codecNat)))
  let hGet := polyTime_listGetD (.c1 ⟨0, false⟩)
    (polyTime_comp cnf3ClausesPoly (polyTime_comp hx' (fstPoly cEnv codecNat))) (sndPoly cEnv codecNat)
  let hvGet : PolyTime (codecProd (codecProd cEnv codecNat) codecLit) codecNat (fun w => w.1.1.2.2) :=
    polyTime_comp (sndPoly codecNat codecNat)
      (polyTime_comp (sndPoly codecCNF3Inst (codecProd codecNat codecNat))
        (polyTime_comp (fstPoly cEnv codecNat) (fstPoly (codecProd cEnv codecNat) codecLit)))
  polyTime_listSum (polyTime_listMap hFilt
    (polyTime_listCountP (polyTime_comp clause3LitsPoly hGet)
      (polyTime_eq (polyTime_comp litVarPoly (sndPoly (codecProd cEnv codecNat) codecLit)) hvGet)))

private lemma cnf3_numVars_cap (x : CNF3Inst) :
    x.numVars ≤ 1 * ((codecCNF3Inst.encode x).size + 1) ^ 1 := by
  have hb := (cnf3Inst_size_bounds x).1; simp only [Nat.one_mul, Nat.pow_one]; omega

private lemma cnf3_clauses_cap (x : CNF3Inst) :
    x.clauses.length ≤ 1 * ((codecCNF3Inst.encode x).size + 1) ^ 1 := by
  have hb := (cnf3Inst_size_bounds x).2; simp only [Nat.one_mul, Nat.pow_one]; omega

private lemma cnf3GGBlockSide_cap (p : CNF3Inst × Nat) :
    ggBlockSide (3 * p.1.clauses.length) (varOccCount p.1.clauses p.2) ≤
      3 * (((codecProd codecCNF3Inst codecNat).encode p).size + 1) ^ 1 := by
  have h1 : ggBlockSide (3 * p.1.clauses.length) (varOccCount p.1.clauses p.2) ≤ 3 * p.1.clauses.length + 2 := by
    dsimp only [ggBlockSide]; split_ifs
    · omega
    · set L := (List.range (3 * p.1.clauses.length + 3)).filter fun m =>
          decide (2 ≤ m) && decide (varOccCount p.1.clauses p.2 ≤ m * m)
      by_cases hne : L = []
      · simp only [findGridSide, L, hne, List.getD_nil]; omega
      · have hr := List.mem_range.mp (List.mem_filter.mp (list_getD_zero_mem hne)).1
        exact le_trans (Nat.lt_succ_iff.mp hr) (by omega)
  have hb := (cnf3Inst_size_bounds p.1).2
  have hsz := val_size_prod_fst codecCNF3Inst codecNat p
  simp only [Nat.pow_one]; omega

private def rewriteClause_poly :
    PolyTime (codecProd codecCNF3Inst codecNat) codecClause3
      (fun p => rewriteClause p.1 p.2 (p.1.clauses.getD p.2 (.c1 ⟨0, false⟩))) :=
  let cRew := codecProd codecCNF3Inst codecNat
  let hxXN := fstPoly codecCNF3Inst codecNat; let hvXN := sndPoly codecCNF3Inst codecNat
  let cRwEnv := codecProd cRew (codecProd codecLit codecNat)
  let hRwLit :=
    let hx' := polyTime_comp hxXN (fstPoly cRew (codecProd codecLit codecNat))
    let hc' := polyTime_comp hvXN (fstPoly cRew (codecProd codecLit codecNat))
    let hl' := polyTime_comp (fstPoly codecLit codecNat) (sndPoly cRew (codecProd codecLit codecNat))
    let hk' := polyTime_comp (sndPoly codecLit codecNat) (sndPoly cRew (codecProd codecLit codecNat))
    let hvar := polyTime_comp litVarPoly hl'
    let hOff := polyTime_comp (f := fun q : CNF3Inst × Nat => ggVarOffset q.1.clauses q.1.numVars q.2)
      cnf3GGOffsetPoly (polyTime_pair hx' hvar)
    let hPr := polyTime_comp (f := fun q : CNF3Inst × Nat × Nat => prefixClauseOcc q.1.clauses q.2.1 q.2.2)
      prefixClauseOcc_poly (polyTime_pair hx' (polyTime_pair hc' hvar))
    polyTime_mkLit (polyTime_natAdd hOff (polyTime_natAdd hPr hk')) (polyTime_comp litNegPoly hl')
  let c0 := polyTime_const cRew codecNat 0; let c1 := polyTime_const cRew codecNat 1
  let hLitsAt := polyTime_comp clause3LitsPoly
    (polyTime_listGetD (.c1 ⟨0, false⟩) (polyTime_comp cnf3ClausesPoly hxXN) hvXN)
  let hLenAt := polyTime_listLen hLitsAt
  let hl1 := polyTime_listGetD ⟨0, false⟩ hLitsAt c0
  let hl2 := polyTime_listGetD ⟨0, false⟩ hLitsAt c1
  let hl3 := polyTime_listGetD ⟨0, false⟩ hLitsAt (polyTime_const cRew codecNat 2)
  let hv1 := polyTime_comp litVarPoly hl1; let hv2 := polyTime_comp litVarPoly hl2
  let hv3 := polyTime_comp litVarPoly hl3
  let hi2 := polyTime_ite (polyTime_eq hv1 hv2) c1 c0
  let hi3 := polyTime_natAdd (polyTime_ite (polyTime_eq hv1 hv3) c1 c0) (polyTime_ite (polyTime_eq hv2 hv3) c1 c0)
  let hr1 := polyTime_comp hRwLit (polyTime_pair (polyTime_id cRew) (polyTime_pair hl1 c0))
  let hr2 := polyTime_comp hRwLit (polyTime_pair (polyTime_id cRew) (polyTime_pair hl2 hi2))
  let hr3 := polyTime_comp hRwLit (polyTime_pair (polyTime_id cRew) (polyTime_pair hl3 hi3))
  let hNil := polyTime_const cRew (codecList codecLit) []
  let h' := polyTime_ite (polyTime_eq hLenAt c1) (polyTime_listCons hr1 hNil)
    (polyTime_ite (polyTime_eq hLenAt (polyTime_const cRew codecNat 2))
      (polyTime_listCons hr1 (polyTime_listCons hr2 hNil))
      (polyTime_listCons hr1 (polyTime_listCons hr2 (polyTime_listCons hr3 hNil))))
  ⟨h'.prog, fun p => by
    have hs := h'.spec p
    cases hcl : p.1.clauses.getD p.2 (.c1 ⟨0, false⟩) <;>
      simp only [hcl, Clause3.lits, List.length_cons, List.length_nil, List.getD_cons_zero,
        List.getD_cons_succ, Nat.zero_add, decide_true, ↓reduceIte, rewriteClause, codecClause3] at hs ⊢ <;>
      exact hs⟩

private def expClausesForVar_poly :
    PolyTime (codecProd codecCNF3Inst codecNat) (codecList codecClause3)
      (fun p => expClausesForVar p.1 p.2) :=
  let cXN := codecProd codecCNF3Inst codecNat
  let hOccXN := varOccCount_poly (polyTime_comp cnf3ClausesPoly (fstPoly _ _)) (sndPoly _ _)
  let cStep := codecProd codecNat (codecProd codecNat codecNat)
  let hsm : PolyTime cStep codecNat (fun q => q.1) := ⟨.fst, fun _ => rfl⟩
  let hsr : PolyTime cStep codecNat (fun q => q.2.1) :=
    polyTime_comp (fstPoly codecNat codecNat) (sndPoly codecNat (codecProd codecNat codecNat))
  let hsc : PolyTime cStep codecNat (fun q => q.2.2) :=
    polyTime_comp (sndPoly codecNat codecNat) (sndPoly codecNat (codecProd codecNat codecNat))
  let htwo := polyTime_const cStep codecNat 2; let hone := polyTime_const cStep codecNat 1
  let hStepT1 := expStepClauses_poly 3 1 54 cnf3GGBlockSidePoly cnf3GGOffsetPoly
    (step := fun m r c => ((r + 2 * c) % m, c))
    (polyTime_pair (polyTime_natMod (polyTime_natAdd hsr (polyTime_natMul htwo hsc)) hsm) hsc) cnf3GGBlockSide_cap
  let hStepT2 := expStepClauses_poly 3 1 54 cnf3GGBlockSidePoly cnf3GGOffsetPoly
    (step := fun m r c => (r, (c + 2 * r) % m))
    (polyTime_pair hsr (polyTime_natMod (polyTime_natAdd hsc (polyTime_natMul htwo hsr)) hsm)) cnf3GGBlockSide_cap
  let hStepSx := expStepClauses_poly 3 1 540 cnf3GGBlockSidePoly cnf3GGOffsetPoly
    (step := fun m r c => ((r + 1) % m, c))
    (polyTime_pair (polyTime_natMod (polyTime_natAdd hsr hone) hsm) hsc) cnf3GGBlockSide_cap
  let hStepSy := expStepClauses_poly 3 1 540 cnf3GGBlockSidePoly cnf3GGOffsetPoly
    (step := fun m r c => (r, (c + 1) % m))
    (polyTime_pair hsr (polyTime_natMod (polyTime_natAdd hsc hone) hsm)) cnf3GGBlockSide_cap
  let h := polyTime_ite (polyTime_natLe hOccXN (polyTime_const cXN codecNat 1))
    (polyTime_const cXN (codecList codecClause3) [])
    (polyTime_listAppend (polyTime_listAppend (polyTime_listAppend hStepT1 hStepT2) hStepSx) hStepSy)
  ⟨h.prog, fun p => by
    have hs := h.spec p
    dsimp only [expClausesForVar] at hs ⊢
    by_cases h1 : varOccCount p.1.clauses p.2 ≤ 1 <;> simp [h1] at hs ⊢ <;> exact hs⟩

private def max3SATToMax3SATB_poly :
    PolyTime codecCNF3Inst (codecCNF3BInst ggSatBound) max3SATToMax3SATB :=
  let hTotalVars : PolyTime codecCNF3Inst codecNat (fun x => ggTotalVars x.clauses x.numVars) :=
    polyTime_listSum (polyTime_listMap (polyTime_rangeBounded 1 1 cnf3NumVarsPoly cnf3_numVars_cap)
      cnf3GGBlockSizePoly)
  let hOrigClauses := polyTime_listMap
    (polyTime_rangeBounded 1 1 (polyTime_listLen cnf3ClausesPoly) cnf3_clauses_cap) rewriteClause_poly
  let hExpAll := polyTime_listFlatMap
    (polyTime_rangeBounded 1 1 cnf3NumVarsPoly cnf3_numVars_cap) expClausesForVar_poly
  let hInst := polyTime_mkCNF3 13 1 (fun x => max3SATToMax3SATB_vars_lt x) hTotalVars
    (polyTime_listAppend hOrigClauses hExpAll) (fun x => by
      have h1 := ggTotalVars_le_twelve_mul x.clauses x.numVars x.vars_lt
      have hb := cnf3Inst_size_bounds x; simp only [Nat.pow_one]; omega)
  ⟨hInst.prog, fun x => hInst.spec x⟩

private lemma expStepClauses_len_le (m off copies : Nat) (step : Nat → Nat → Nat × Nat) :
    (expStepClauses m off copies step).length ≤ copies * (m * m) := by
  dsimp only [expStepClauses]
  have hfm : ∀ {α : Type} (xs : List α) (f : α → List Clause3) (M : Nat),
      (∀ a ∈ xs, (f a).length ≤ M) → (xs.flatMap f).length ≤ xs.length * M := fun xs f M hM => by
    induction xs with
    | nil => simp
    | cons a t ih =>
        rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
        have := hM a List.mem_cons_self
        have := ih fun x hx => hM x (List.mem_cons_of_mem _ hx)
        omega
  let inner : Nat → Nat → List Clause3 := fun r c =>
    let q := step r c
    if decide (r = q.1) && decide (c = q.2) then []
    else [Clause3.c2 ⟨off + r * m + c, true⟩ ⟨off + q.1 * m + q.2, false⟩]
  have hr : ∀ r ∈ List.range m, ((List.range m).flatMap (inner r)).length ≤ m := fun r _ => by
    have h := hfm (List.range m) (inner r) 1 fun c _ => by dsimp only [inner]; split_ifs <;> simp
    simpa [List.length_range] using h
  have h1 := hfm (List.range copies)
    (fun _ => (List.range m).flatMap fun r => (List.range m).flatMap (inner r)) (m * m) fun _ _ => by
      have h := hfm (List.range m) (fun r => (List.range m).flatMap (inner r)) m hr
      simpa [List.length_range] using h
  simpa [List.length_range, inner] using h1

private lemma expClausesForVar_len_le (x : CNF3Inst) (v : Nat) :
    (expClausesForVar x v).length ≤ 4752 * varOccCount x.clauses v := by
  dsimp only [expClausesForVar]
  split_ifs with h1
  · simp
  · have h4 := ggBlockSize_le_four_occ (varOccCount_le_three_mul x.clauses v) (by omega : 2 ≤ varOccCount x.clauses v)
    change _ ≤ 4 * varOccCount x.clauses v at h4
    set m := ggBlockSide (3 * x.clauses.length) (varOccCount x.clauses v)
    have b1 := expStepClauses_len_le m (ggVarOffset x.clauses x.numVars v) 54 (fun r c => ((r + 2 * c) % m, c))
    have b2 := expStepClauses_len_le m (ggVarOffset x.clauses x.numVars v) 54 (fun r c => (r, (c + 2 * r) % m))
    have b3 := expStepClauses_len_le m (ggVarOffset x.clauses x.numVars v) 540 (fun r c => ((r + 1) % m, c))
    have b4 := expStepClauses_len_le m (ggVarOffset x.clauses x.numVars v) 540 (fun r c => (r, (c + 1) % m))
    have hbm : m * m = ggBlockSize (3 * x.clauses.length) (varOccCount x.clauses v) := rfl
    rw [hbm] at b1 b2 b3 b4; simp only [List.length_append]; omega

private lemma max3SATToMax3SATB_clauses_len_le (x : CNF3Inst) :
    (max3SATToMax3SATB x).val.clauses.length ≤ 14257 * x.clauses.length := by
  dsimp only [max3SATToMax3SATB, max3SATToMax3SATBClauses]
  rw [List.length_append, List.length_map, List.length_range]
  have haux : ∀ xs : List Nat, (xs.flatMap (expClausesForVar x)).length ≤
      4752 * (xs.map (varOccCount x.clauses)).sum := fun xs => by
    induction xs with
    | nil => simp
    | cons a t ih =>
        rw [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
        have := expClausesForVar_len_le x a; omega
  have hfm := haux (List.range x.numVars)
  have hs := sum_varOccCount_le x.clauses x.numVars x.vars_lt
  omega

private def ggLiftSol (x : CNF3Inst) (a : List Bool) : List Bool :=
  (List.range x.numVars).flatMap fun v =>
    List.replicate (ggBlockSize (3 * x.clauses.length) (varOccCount x.clauses v)) (a.getD v false)

private lemma ggLiftSol_spec (x : CNF3Inst) (a : List Bool) :
    (ggLiftSol x a).length = ggTotalVars x.clauses x.numVars ∧
      ∀ v j, v < x.numVars → j < ggBlockSize (3 * x.clauses.length) (varOccCount x.clauses v) →
        (ggLiftSol x a).getD (ggVarOffset x.clauses x.numVars v + j) false = a.getD v false := by
  set sz : Nat → Nat := fun v => ggBlockSize (3 * x.clauses.length) (varOccCount x.clauses v)
  have hlen : ∀ n : Nat,
      ((List.range n).flatMap fun v => List.replicate (sz v) (a.getD v false)).length = ((List.range n).map sz).sum :=
    fun n => by
      induction n with
      | zero => simp
      | succ k ih =>
          rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
            List.length_replicate, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, ih]
  have hget : ∀ n v j, v < n → j < sz v →
      ((List.range n).flatMap fun u => List.replicate (sz u) (a.getD u false)).getD
        (((List.range n).filter (fun u => decide (u < v)) |>.map sz).sum + j) false = a.getD v false := by
    intro n v j hv hj
    induction n with
    | zero => omega
    | succ k ih =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.filter_append,
          List.filter_cons, List.filter_nil]
        by_cases hvk : v < k
        · have hfk : (decide (k < v)) = false := decide_eq_false (by omega)
          have hbound := list_filter_sum_add_le sz (List.range k) v
          simp only [List.mem_range.mpr hvk, ↓reduceIte] at hbound
          have hidx_lt : ((List.range k).filter (fun u => decide (u < v)) |>.map sz).sum + j <
              ((List.range k).flatMap fun u => List.replicate (sz u) (a.getD u false)).length := by
            rw [hlen]; omega
          simp only [hfk, Bool.false_eq_true, ↓reduceIte, List.append_nil]
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hidx_lt, ← List.getD_eq_getElem?_getD]
          exact ih hvk
        · have hveq : v = k := by omega
          subst hveq
          have hfilt : (List.range v).filter (fun u => decide (u < v)) = List.range v :=
            List.filter_eq_self.mpr fun u hu => decide_eq_true (List.mem_range.mp hu)
          simp only [hfilt, decide_eq_false (Nat.lt_irrefl v), Bool.false_eq_true, ↓reduceIte, List.append_nil, ← hlen]
          set pref := (List.range v).flatMap fun u => List.replicate (sz u) (a.getD u false)
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right pref.length j)]
          simp only [Nat.add_sub_cancel_left]
          rw [List.getElem?_eq_getElem (by simpa using hj), Option.getD_some, List.getElem_replicate]
  exact ⟨hlen x.numVars, fun v j hv hj => hget x.numVars v j hv hj⟩

private lemma ggLiftSol_eval_all (x : CNF3Inst) (a : List Bool) :
    (max3SATToMax3SATB x).val.clauses.countP (Clause3.eval (ggLiftSol x a)) =
      x.clauses.countP (Clause3.eval a) +
        ((List.range x.numVars).flatMap (expClausesForVar x)).length := by
  have hl := (ggLiftSol_spec x a).2
  have hrew : ((List.range x.clauses.length).map fun cIdx =>
      rewriteClause x cIdx (x.clauses.getD cIdx (.c1 ⟨0, false⟩))).countP (Clause3.eval (ggLiftSol x a)) =
      x.clauses.countP (Clause3.eval a) := by
    have hev : ∀ cIdx < x.clauses.length,
        (rewriteClause x cIdx (x.clauses.getD cIdx (.c1 ⟨0, false⟩))).eval (ggLiftSol x a) =
          (x.clauses.getD cIdx (.c1 ⟨0, false⟩)).eval a := by
      intro cIdx hc
      set cl := x.clauses.getD cIdx (.c1 ⟨0, false⟩)
      have hcl_mem : cl ∈ x.clauses := by
        rw [show cl = x.clauses[cIdx] by simp [cl, hc]]; exact List.getElem_mem hc
      refine rewriteClause_eval_eq x cIdx cl a (ggLiftSol x a) fun p hp => ?_
      have hv := x.vars_lt cl hcl_mem p.1 (clauseSlotOffsets_mem cl p hp)
      have hp1 := prefixClauseOcc_add_le (clauses := x.clauses) (v := p.1.var) hc
      have hs := ggBlockSize_ge_occ (varOccCount_le_three_mul x.clauses p.1.var)
      have hk : p.2 < (x.clauses.getD cIdx (.c1 ⟨0, false⟩)).occCount p.1.var := clauseSlotOffsets_bounds cl p hp
      dsimp only [Lit.eval, rewriteClauseLit]
      rw [hl p.1.var _ hv (by omega)]
    have heq_cls : ((List.range x.clauses.length).map fun cIdx =>
        (rewriteClause x cIdx (x.clauses.getD cIdx (.c1 ⟨0, false⟩))).eval (ggLiftSol x a)) =
        x.clauses.map (Clause3.eval a) := by
      rw [list_map_eq_range_map_getD x.clauses (.c1 ⟨0, false⟩) (Clause3.eval a)]
      exact List.map_congr_left fun i hi => hev i (List.mem_range.mp hi)
    have hcp : ∀ {α : Type} (xs : List α) (p : α → Bool),
        xs.countP p = ((xs.map p).map Bool.toNat).sum := fun xs p => by
      induction xs with | nil => simp | cons hd _ ih => simp [List.countP_cons, ih]; cases p hd <;> simp [Nat.add_comm]
    rw [hcp, hcp]; congr 1; simpa [List.map_map, Function.comp_def] using congrArg (List.map Bool.toNat) heq_cls
  have hexp : ((List.range x.numVars).flatMap (expClausesForVar x)).countP (Clause3.eval (ggLiftSol x a)) =
      ((List.range x.numVars).flatMap (expClausesForVar x)).length := by
    rw [List.countP_eq_length]; intro cl hcl
    simp only [List.mem_flatMap, List.mem_range] at hcl; rcases hcl with ⟨v, hv, hcl⟩
    rcases expClausesForVar_mem_spec x v cl hcl with ⟨_, step, hst, hcl'⟩
    set m := ggBlockSide (3 * x.clauses.length) (varOccCount x.clauses v)
    have hm_eq : m * m = ggBlockSize (3 * x.clauses.length) (varOccCount x.clauses v) := rfl
    simp only [expStepClauses, List.mem_flatMap, List.mem_range] at hcl'
    rcases hcl' with ⟨_, _, r, hr, c, hc, hm⟩; split_ifs at hm with hs
    · simp at hm
    · simp only [List.mem_singleton] at hm; subst hm
      have hrc : r * m + c < ggBlockSize (3 * x.clauses.length) (varOccCount x.clauses v) := by
        rw [← hm_eq]; exact grid_flat_lt hr hc
      have hs' := hst r c hr hc
      have hqc : (step r c).1 * m + (step r c).2 <
          ggBlockSize (3 * x.clauses.length) (varOccCount x.clauses v) := by
        rw [← hm_eq]; exact grid_flat_lt hs'.1 hs'.2
      simp only [Clause3.eval, Clause3.toTriple, Lit.eval]
      rw [Nat.add_assoc, Nat.add_assoc, hl v _ hv hrc, hl v _ hv hqc]; cases a.getD v false <;> rfl
  dsimp only [max3SATToMax3SATB, max3SATToMax3SATBClauses]; rw [List.countP_append, hrew, hexp]

private def ggMajPullback (x : CNF3Inst) (y : List Bool) : List Bool :=
  (List.range x.numVars).map fun v =>
    let off := ggVarOffset x.clauses x.numVars v
    let b := ggBlockSize (3 * x.clauses.length) (varOccCount x.clauses v)
    let t := (List.range b).countP fun j => y.getD (off + j) false
    decide (b < 2 * t)

private def ggMajPullback_poly :
    PolyTime (codecProd codecCNF3Inst (codecList codecBool)) (codecList codecBool)
      (fun p => ggMajPullback p.1 p.2) :=
  let cXY := codecProd codecCNF3Inst (codecList codecBool)
  let hx := fstPoly codecCNF3Inst (codecList codecBool); let hy := sndPoly codecCNF3Inst (codecList codecBool)
  let cXYV := codecProd cXY codecNat
  let hXV := polyTime_pair (polyTime_comp hx (fstPoly cXY codecNat)) (sndPoly cXY codecNat)
  let hB := polyTime_comp cnf3GGBlockSizePoly hXV
  let hBRange := polyTime_rangeBounded 15 2 hB fun q => by
    have hle : ggBlockSize (3 * q.1.1.clauses.length) (varOccCount q.1.1.clauses q.2) ≤
        15 * q.1.1.clauses.length + 2 := by
      dsimp only [ggBlockSize, ggBlockSide]; split_ifs
      · omega
      · have hm2 := ggBlockSize_le_four_occ (varOccCount_le_three_mul q.1.1.clauses q.2) (by omega)
        have h3 := varOccCount_le_three_mul q.1.1.clauses q.2
        dsimp only [ggBlockSize, ggBlockSide] at hm2; split_ifs at hm2; omega
    have hb := (cnf3Inst_size_bounds q.1.1).2
    have hsz : (codecCNF3Inst.encode q.1.1).size ≤ ((codecProd cXY codecNat).encode q).size := by
      simp only [cXY, codecProd, Val.size]; omega
    have hsq : ((codecProd cXY codecNat).encode q).size + 1 ≤
        (((codecProd cXY codecNat).encode q).size + 1) ^ 2 := by
      rw [Nat.pow_two]; exact Nat.le_mul_self _
    exact le_trans hle (by omega)
  let hOffW : PolyTime (codecProd cXYV codecNat) codecNat
      (fun w => ggVarOffset w.1.1.1.clauses w.1.1.1.numVars w.1.2) :=
    ⟨.comp (polyTime_comp cnf3GGOffsetPoly hXV).prog .fst,
      fun w => (polyTime_comp cnf3GGOffsetPoly hXV).spec w.1⟩
  let ht := polyTime_listCountP hBRange (polyTime_listGetD false
    (polyTime_comp (polyTime_comp hy (fstPoly cXY codecNat)) (fstPoly cXYV codecNat))
    (polyTime_natAdd hOffW (sndPoly cXYV codecNat)))
  let hNVRange := polyTime_rangeBounded 1 1 (polyTime_comp cnf3NumVarsPoly hx) fun p => by
    have hb := (cnf3Inst_size_bounds p.1).1
    have hsz : (codecCNF3Inst.encode p.1).size ≤ ((codecProd codecCNF3Inst (codecList codecBool)).encode p).size := by
      simp only [codecProd, Val.size]; omega
    simp only [Nat.one_mul, Nat.pow_one]; omega
  polyTime_listMap hNVRange (polyTime_natLt hB (polyTime_natMul (polyTime_const _ codecNat 2) ht))

private lemma list_map_range_sum (k : Nat) (g : Nat → Nat) :
    ((List.range k).map g).sum = ∑ i ∈ Finset.range k, g i := by
  induction k with
  | zero => simp only [List.range_zero, List.map_nil, List.sum_nil, Finset.range_zero, Finset.sum_empty]
  | succ k ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton, Finset.sum_range_succ, ih]

private lemma list_map_range_mul_sum (k m : Nat) (g : Nat → Nat) :
    ((List.range (k * m)).map g).sum =
      ((List.range k).map fun r => ((List.range m).map fun c => g (r * m + c)).sum).sum := by
  induction k with
  | zero => simp only [Nat.zero_mul, List.range_zero, List.map_nil, List.sum_nil]
  | succ k ih =>
      rw [Nat.succ_mul, List.range_add, List.map_append, List.sum_append, List.range_succ,
        List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, ih]
      congr 1; rw [List.map_map]; rfl

private lemma countP_eq_sum_range {p : Nat → Bool} {n : Nat} :
    (List.range n).countP p = ((List.range n).map fun j => (p j).toNat).sum := by
  have haux : ∀ xs : List Nat, xs.countP p = (xs.map fun j => (p j).toNat).sum := fun xs => by
    induction xs with
    | nil => simp only [List.countP_nil, List.map_nil, List.sum_nil]
    | cons a t ih =>
        simp only [List.countP_cons, List.map_cons, List.sum_cons, ih]
        cases p a <;> simp [Nat.add_comm]
  exact haux (List.range n)

private lemma countP_range_mono {p : Nat → Bool} {a b : Nat} (hab : a ≤ b) :
    (List.range a).countP p ≤ (List.range b).countP p := by
  have h : b = a + (b - a) := by omega
  rw [h, List.range_add, List.countP_append]; omega

private lemma countP_compl_add (xs : List Bool) :
    xs.countP (fun b => b) + xs.countP (fun b => !b) = xs.length := by
  induction xs with
  | nil => simp only [List.countP_nil, add_zero, List.length_nil]
  | cons b t ih =>
      cases b <;> simp only [List.countP_cons, Bool.false_eq_true, Bool.not_false, Bool.not_true,
        ↓reduceIte, List.length_cons] <;> omega

private lemma countP_flatMap_eq_sum {α β : Type} (xs : List α) (f : α → List β) (p : β → Bool) :
    (xs.flatMap f).countP p = (xs.map fun a => (f a).countP p).sum := by
  induction xs with
  | nil => simp only [List.flatMap_nil, List.countP_nil, List.map_nil, List.sum_nil]
  | cons a t ih => simp only [List.flatMap_cons, List.countP_append, List.map_cons, List.sum_cons, ih]

private lemma expStepClauses_unsat_eq {m off copies : Nat} [NeZero m]
    (step : Grid m → Grid m) (stepN : Nat → Nat → Nat × Nat)
    (hstep : ∀ r c : Fin m, stepN r.val c.val = ((step (r, c)).1.val, (step (r, c)).2.val)) (y : List Bool) :
    let A : Grid m → Bool := fun p => y.getD (off + p.1.val * m + p.2.val) false
    (expStepClauses m off copies stepN).countP (fun cl => !cl.eval y) = copies * ggDirCut step A := by
  intro A; dsimp only [expStepClauses]; rw [countP_flatMap_eq_sum]
  have hone : ((List.range m).flatMap fun r => (List.range m).flatMap fun c =>
      let q := stepN r c; if decide (r = q.1) && decide (c = q.2) then []
      else [Clause3.c2 ⟨off + r * m + c, true⟩ ⟨off + q.1 * m + q.2, false⟩]).countP (fun cl => !cl.eval y) =
      ggDirCut step A := by
    rw [countP_flatMap_eq_sum]
    have hrow : ∀ r : Fin m, ((List.range m).flatMap fun c =>
          let q := stepN r.val c; if decide (r.val = q.1) && decide (c = q.2) then []
          else [Clause3.c2 ⟨off + r.val * m + c, true⟩ ⟨off + q.1 * m + q.2, false⟩]).countP (fun cl => !cl.eval y) =
        ∑ c : Fin m, if A (r, c) = true ∧ A (step (r, c)) = false then 1 else 0 := fun r => by
      rw [countP_flatMap_eq_sum, list_map_range_sum, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun c _ => ?_; dsimp only; rw [hstep r c]
      by_cases hloop : (decide (r.val = (step (r, c)).1.val) && decide (c.val = (step (r, c)).2.val)) = true
      · simp only [hloop, ↓reduceIte, List.countP_nil]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hloop
        have hpeq : (r, c) = step (r, c) := Prod.ext (Fin.ext hloop.1) (Fin.ext hloop.2)
        rw [← hpeq]; split_ifs with h; exact absurd h.2 (by rw [h.1]; decide); rfl
      · simp only [hloop, Bool.false_eq_true, ↓reduceIte, List.countP_cons, List.countP_nil, Nat.zero_add,
          Clause3.eval, Clause3.toTriple, Lit.eval, Bool.not_or, A, Nat.add_assoc]
        cases y.getD (off + (r.val * m + c.val)) false <;>
          cases y.getD (off + ((step (r, c)).1.val * m + (step (r, c)).2.val)) false <;> rfl
    have houter : (List.range m).map (fun r => ((List.range m).flatMap fun c =>
        let q := stepN r c; if decide (r = q.1) && decide (c = q.2) then []
        else [Clause3.c2 ⟨off + r * m + c, true⟩ ⟨off + q.1 * m + q.2, false⟩]).countP (fun cl => !cl.eval y)) =
        (List.range m).map fun r => if hr : r < m then
          ∑ c : Fin m, if A (⟨r, hr⟩, c) = true ∧ A (step (⟨r, hr⟩, c)) = false then 1 else 0 else 0 :=
      List.map_congr_left fun r hr => by have hr' := List.mem_range.mp hr; simp only [hr', ↓reduceDIte, hrow ⟨r, hr'⟩]
    rw [houter, list_map_range_sum, ← Fin.sum_univ_eq_sum_range]
    dsimp only [ggDirCut]; rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => by simp only [r.isLt, ↓reduceDIte, Fin.eta]
  have hconst : (List.range copies).map (fun _ => ((List.range m).flatMap fun r => (List.range m).flatMap fun c =>
        let q := stepN r c; if decide (r = q.1) && decide (c = q.2) then []
        else [Clause3.c2 ⟨off + r * m + c, true⟩ ⟨off + q.1 * m + q.2, false⟩]).countP (fun cl => !cl.eval y)) =
      List.replicate copies (ggDirCut step A) := List.ext_getElem? fun i => by
    by_cases hi : i < copies
    · simp only [List.getElem?_map, List.getElem?_range hi, Option.map_some, List.getElem?_replicate, hi, ↓reduceIte]
      exact congrArg some hone
    · have hge := Nat.le_of_not_lt hi
      have h1 : (List.range copies)[i]? = none := List.getElem?_eq_none (by rw [List.length_range]; exact hge)
      have h2 : (List.replicate copies (ggDirCut step A))[i]? = none :=
        List.getElem?_eq_none (by rw [List.length_replicate]; exact hge)
      simp only [List.getElem?_map, h1, h2, Option.map_none]
  rw [hconst, List.sum_replicate, smul_eq_mul]

private lemma gg_var_slot_discrepancy_le (x : CNF3Inst) (y : List Bool) (v : Nat) (hv : v < x.numVars) :
    (List.range (varOccCount x.clauses v)).countP
      (fun j => y.getD (ggVarOffset x.clauses x.numVars v + j) false != (ggMajPullback x y).getD v false) ≤
      (expClausesForVar x v).countP (fun cl => !cl.eval y) := by
  set occ := varOccCount x.clauses v; set off := ggVarOffset x.clauses x.numVars v
  set m := ggBlockSide (3 * x.clauses.length) occ; set b := m * m
  set t := (List.range b).countP fun j => y.getD (off + j) false; set bit := decide (b < 2 * t)
  have hbit_eq : (ggMajPullback x y).getD v false = bit := by
    dsimp only [ggMajPullback]; rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hv]
    rfl
  rw [hbit_eq]
  have hocc_le_b : occ ≤ b := ggBlockSize_ge_occ (varOccCount_le_three_mul x.clauses v)
  have hstep1 := countP_range_mono (p := fun j => y.getD (off + j) false != bit) hocc_le_b
  have ht_le_b : t ≤ b := by simpa only [List.length_range] using List.countP_le_length (l := List.range b)
  have hstep2 : (List.range b).countP (fun j => y.getD (off + j) false != bit) = min t (b - t) := by
    by_cases hbt : bit = true
    · have hlt : b < 2 * t := of_decide_eq_true (by simpa only [bit] using hbt)
      have hc : (List.range b).countP (fun j => y.getD (off + j) false != true) =
          (List.range b).countP (fun j => !y.getD (off + j) false) := by
        congr 1; ext j; cases y.getD (off + j) false <;> rfl
      have hsum : (List.range b).countP (fun j => y.getD (off + j) false) +
          (List.range b).countP (fun j => !y.getD (off + j) false) = b := by
        simpa only [List.length_map, List.length_range, List.countP_map, Function.comp_def] using
          countP_compl_add ((List.range b).map fun j => y.getD (off + j) false)
      rw [hbt, hc]; change _ = min t (b - t); omega
    · have hle : 2 * t ≤ b := Nat.le_of_not_lt fun h => hbt (by dsimp only [bit]; exact decide_eq_true h)
      have hbf : bit = false := Bool.eq_false_iff.mpr hbt
      have hc : (List.range b).countP (fun j => y.getD (off + j) false != false) = t := by
        dsimp only [t]; congr 1; ext j; cases y.getD (off + j) false <;> rfl
      rw [hbf, hc]; omega
  refine le_trans hstep1 (le_trans (le_of_eq hstep2) ?_); dsimp only [expClausesForVar]
  by_cases h1 : occ ≤ 1
  · have hb1 : b = 1 := by simp only [b, m, ggBlockSide, h1, ↓reduceIte, mul_one]
    rw [hb1] at ht_le_b ⊢; omega
  · have hn1 : ¬(occ ≤ 1) := h1; simp only [occ] at hn1 ⊢; simp only [hn1, ↓reduceIte]
    have hm2 : 2 ≤ m := by
      dsimp only [m, ggBlockSide]; split_ifs
      exact (findGridSide_spec (by omega : 2 ≤ occ) (varOccCount_le_three_mul x.clauses v)).1
    have : NeZero m := ⟨by omega⟩
    let A : Grid m → Bool := fun p => y.getD (off + p.1.val * m + p.2.val) false
    have ht_card : t = (Finset.univ.filter fun p : Grid m => A p = true).card := by
      dsimp only [t, b]; rw [countP_eq_sum_range, list_map_range_mul_sum]
      have hm1 : (List.range m).map (fun r =>
            ((List.range m).map fun c => (y.getD (off + (r * m + c)) false).toNat).sum) =
          (List.range m).map fun r => if hr : r < m then
            ∑ c : Fin m, if A (⟨r, hr⟩, c) = true then 1 else 0 else 0 :=
        List.map_congr_left fun r hr => by
          have hr' := List.mem_range.mp hr
          simp only [hr', ↓reduceDIte, list_map_range_sum, ← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun c _ => by
            simp only [A, Nat.add_assoc]; cases y.getD (off + (r * m + c.val)) false <;> rfl
      rw [hm1, list_map_range_sum, ← Fin.sum_univ_eq_sum_range, Finset.card_eq_sum_ones, Finset.sum_filter,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ => by simp only [r.isLt, ↓reduceDIte, Fin.eta]
    have hexp_cut := gg_expander_cut hm2 A; rw [← ht_card, sq] at hexp_cut
    have hT1 := expStepClauses_unsat_eq (m := m) (off := off) (copies := 54) ggT1 (fun r c => ((r + 2 * c) % m, c))
      (fun r c => Prod.ext (by simp [ggT1, Fin.val_add, Fin.val_mul]) rfl) y
    have hT2 := expStepClauses_unsat_eq (m := m) (off := off) (copies := 54) ggT2 (fun r c => (r, (c + 2 * r) % m))
      (fun r c => Prod.ext rfl (by simp [ggT2, Fin.val_add, Fin.val_mul])) y
    have hS_step : ∀ a : Fin m, (a + 1).val = (a.val + 1) % m := fun a => by
      have h1 : (1 : Fin m).val = 1 := Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by decide) hm2)
      rw [Fin.val_add, h1]
    have hSx := expStepClauses_unsat_eq (m := m) (off := off) (copies := 540) ggSx (fun r c => ((r + 1) % m, c))
      (fun r c => Prod.ext (hS_step r).symm rfl) y
    have hSy := expStepClauses_unsat_eq (m := m) (off := off) (copies := 540) ggSy (fun r c => (r, (c + 1) % m))
      (fun r c => Prod.ext rfl (hS_step c).symm) y
    simp only [List.countP_append]; change _ ≤ _
    rw [show ggBlockSide (3 * x.clauses.length) (varOccCount x.clauses v) = m from rfl,
      show ggVarOffset x.clauses x.numVars v = off from rfl, hT1, hT2, hSx, hSy]
    dsimp only [ggBadCount, A] at hexp_cut; omega

private lemma gg_orig_discrepancy_le (x : CNF3Inst) (y : List Bool) :
    ((List.range x.clauses.length).map fun cIdx =>
      (rewriteClause x cIdx (x.clauses.getD cIdx (.c1 ⟨0, false⟩))).eval y).countP (fun b => b) ≤
    x.clauses.countP (Clause3.eval (ggMajPullback x y)) +
      ((List.range x.numVars).flatMap (expClausesForVar x)).countP (fun cl => !cl.eval y) := by
  set a := ggMajPullback x y
  set badClauses := (Finset.range x.clauses.length).filter fun cIdx =>
    (rewriteClause x cIdx (x.clauses.getD cIdx (.c1 ⟨0, false⟩))).eval y = true ∧
      (x.clauses.getD cIdx (.c1 ⟨0, false⟩)).eval a = false
  have hslot_wit : ∀ cIdx ∈ badClauses, ∃ p ∈ clauseSlotOffsets (x.clauses.getD cIdx (.c1 ⟨0, false⟩)),
      p.1.var < x.numVars ∧ prefixClauseOcc x.clauses cIdx p.1.var + p.2 < varOccCount x.clauses p.1.var ∧
      y.getD (ggVarOffset x.clauses x.numVars p.1.var + (prefixClauseOcc x.clauses cIdx p.1.var + p.2)) false ≠
        a.getD p.1.var false := by
    intro cIdx hcIdx
    simp only [badClauses, Finset.mem_filter, Finset.mem_range] at hcIdx
    rcases hcIdx with ⟨hc, hrew, hfa⟩
    set cl := x.clauses.getD cIdx (.c1 ⟨0, false⟩)
    have hcl_mem : cl ∈ x.clauses := by
      rw [show cl = x.clauses[cIdx] by simp only [cl, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hc, Option.getD_some]]
      exact List.getElem_mem hc
    by_contra hnone; push Not at hnone
    have hev := rewriteClause_eval_eq x cIdx cl a y fun p hp => by
      have hv := x.vars_lt cl hcl_mem p.1 (clauseSlotOffsets_mem cl p hp)
      have hp1 := prefixClauseOcc_add_le (clauses := x.clauses) (v := p.1.var) hc
      have hk : p.2 < (x.clauses.getD cIdx (.c1 ⟨0, false⟩)).occCount p.1.var := clauseSlotOffsets_bounds cl p hp
      dsimp only [Lit.eval, rewriteClauseLit]; rw [hnone p hp hv (by omega)]
    rw [hev, hfa] at hrew; cases hrew
  classical
  set wit : Nat → Lit × Nat := fun cIdx => if h : cIdx ∈ badClauses then (hslot_wit cIdx h).choose else (⟨0, false⟩, 0)
  let tgt : Finset (Σ _ : Nat, Nat) := (Finset.range x.numVars).sigma fun v =>
    (Finset.range (varOccCount x.clauses v)).filter fun j =>
      y.getD (ggVarOffset x.clauses x.numVars v + j) false != a.getD v false
  have hcard_le : badClauses.card ≤ tgt.card :=
    Finset.card_le_card_of_injOn
      (fun cIdx => ⟨(wit cIdx).1.var, prefixClauseOcc x.clauses cIdx (wit cIdx).1.var + (wit cIdx).2⟩)
      (fun cIdx hc => by
        have hcf : cIdx ∈ badClauses := hc; have hs := (hslot_wit cIdx hcf).choose_spec
        simp only [tgt, wit, hcf, ↓reduceDIte, Finset.mem_coe, Finset.mem_sigma, Finset.mem_range,
          Finset.mem_filter, bne_iff_ne]
        exact ⟨hs.2.1, hs.2.2.1, hs.2.2.2⟩)
      (fun c1 hc1 c2 hc2 heq => by
        have hc1' := Finset.mem_range.mp (Finset.mem_filter.mp hc1).1
        have hc2' := Finset.mem_range.mp (Finset.mem_filter.mp hc2).1
        have hs1 := (hslot_wit c1 hc1).choose_spec; have hs2 := (hslot_wit c2 hc2).choose_spec
        have hcf1 : c1 ∈ badClauses := hc1; have hcf2 : c2 ∈ badClauses := hc2
        simp only [wit, hcf1, hcf2, ↓reduceDIte] at heq
        rcases Sigma.ext_iff.mp heq with ⟨hvar_eq, hpos_heq⟩
        have hpos_eq := eq_of_heq hpos_heq; dsimp only at hvar_eq hpos_eq
        let p1 := (hslot_wit c1 hc1).choose; let p2 := (hslot_wit c2 hc2).choose
        have hlit_eq : (rewriteClauseLit x c1 p1.2 p1.1).var = (rewriteClauseLit x c2 p2.2 p2.1).var := by
          dsimp only [rewriteClauseLit]; rw [hpos_eq, hvar_eq]
        exact (ggSlot_inj x c1 c2 hc1' hc2' _ _ _ _
          (clauseSlotOffsets_mem _ _ hs1.1) (clauseSlotOffsets_mem _ _ hs2.1)
          (clauseSlotOffsets_bounds _ _ hs1.1) (clauseSlotOffsets_bounds _ _ hs2.1) hlit_eq).1)
  have htgt_le : tgt.card ≤ ((List.range x.numVars).flatMap (expClausesForVar x)).countP (fun cl => !cl.eval y) := by
    rw [Finset.card_sigma, countP_flatMap_eq_sum, list_map_range_sum]
    refine Finset.sum_le_sum fun v hv => ?_
    have hfilt : ((Finset.range (varOccCount x.clauses v)).filter fun j =>
        y.getD (ggVarOffset x.clauses x.numVars v + j) false != a.getD v false).card =
        (List.range (varOccCount x.clauses v)).countP
          (fun j => y.getD (ggVarOffset x.clauses x.numVars v + j) false != a.getD v false) := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, countP_eq_sum_range, list_map_range_sum]
      refine Finset.sum_congr rfl fun j _ => ?_; cases _ : (y.getD _ false != a.getD v false) <;> rfl
    rw [hfilt]; exact gg_var_slot_discrepancy_le x y v (Finset.mem_range.mp hv)
  have hdiff : ((List.range x.clauses.length).map fun cIdx =>
      (rewriteClause x cIdx (x.clauses.getD cIdx (.c1 ⟨0, false⟩))).eval y).countP (fun b => b) ≤
      x.clauses.countP (Clause3.eval a) + badClauses.card := by
    have hsat_a : x.clauses.countP (Clause3.eval a) =
        ((List.range x.clauses.length).map fun cIdx =>
          (x.clauses.getD cIdx (.c1 ⟨0, false⟩)).eval a).countP (fun b => b) := by
      rw [show x.clauses.countP (Clause3.eval a) = (x.clauses.map (Clause3.eval a)).countP (fun b => b) by
        rw [List.countP_map]; rfl]
      rw [list_map_eq_range_map_getD x.clauses (.c1 ⟨0, false⟩) (Clause3.eval a)]
    rw [hsat_a, List.countP_map, List.countP_map, countP_eq_sum_range, countP_eq_sum_range,
      list_map_range_sum, list_map_range_sum, Finset.card_eq_sum_ones, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_; dsimp only [Function.comp]
    cases (rewriteClause x i (x.clauses.getD i (.c1 ⟨0, false⟩))).eval y <;>
      cases (x.clauses.getD i (.c1 ⟨0, false⟩)).eval a <;> decide
  omega

private lemma optVal_le_clauses_max3SAT (x : CNF3Inst) : max3SAT.optVal x ≤ x.clauses.length :=
  let ⟨_, _, heq⟩ := max3SAT.optVal_attained x
  heq ▸ List.countP_le_length

/-- **Papadimitriou–Yannakakis Bounded-Occurrence `MAX-3SAT(B)` Reduction (`py91_max3sat_to_max3satB`):**
`MAX-3SAT` `L`-reduces to `MAX-3SAT(2377)` via explicit Gabber–Galil expander variable splitting. -/
def py91_max3sat_to_max3satB : LReduction max3SAT (max3SATB ggSatBound) 28514 1 where
  alpha_pos := by decide
  beta_pos := one_pos
  f := max3SATToMax3SATB
  f_poly := max3SATToMax3SATB_poly
  g := ggMajPullback
  g_poly := ggMajPullback_poly
  g_valid x y _ := by simp only [max3SAT, ggMajPullback, List.length_map, List.length_range, decide_true]
  opt_bound x := by
    have hx : max3SAT.optVal x ≤ x.clauses.length := optVal_le_clauses_max3SAT x
    have hopt_le := optVal_le_clauses_max3SAT (max3SATToMax3SATB x).val
    have hlen := max3SATToMax3SATB_clauses_len_le x
    have hhalf := optVal_max3SAT_ge_half_clauses x
    have hopt_eq : (max3SATB ggSatBound).optVal (max3SATToMax3SATB x) =
        max3SAT.optVal (max3SATToMax3SATB x).val := by
      simp only [max3SATB, MaxOptProblem.optVal, restrictProblem]
    have hnat : (max3SATB ggSatBound).optVal (max3SATToMax3SATB x) ≤ 28514 * max3SAT.optVal x := by omega
    exact_mod_cast hnat
  gap_bound x y hy := by
    dsimp only [max3SAT] at x
    have ha_att := max3SAT.optVal_attained x
    rcases ha_att with ⟨a_opt, ha_val, ha_eq⟩
    dsimp only [max3SAT] at a_opt ha_eq
    have ha_lift_val : (max3SATB ggSatBound).valid (max3SATToMax3SATB x) (ggLiftSol x a_opt) = true := by
      simp only [max3SATB, restrictProblem, max3SAT, (ggLiftSol_spec x a_opt).1, max3SATToMax3SATB,
        decide_true]
    have hopt_lb : max3SAT.optVal x + ((List.range x.numVars).flatMap (expClausesForVar x)).length ≤
        (max3SATB ggSatBound).optVal (max3SATToMax3SATB x) := by
      have h1 := (max3SATB ggSatBound).val_le_optVal ha_lift_val
      change (max3SATToMax3SATB x).val.clauses.countP (Clause3.eval (ggLiftSol x a_opt)) ≤ _ at h1
      rw [ggLiftSol_eval_all x a_opt, ha_eq] at h1
      exact h1
    have hcompl : ((List.range x.numVars).flatMap (expClausesForVar x)).countP (Clause3.eval y) +
        ((List.range x.numVars).flatMap (expClausesForVar x)).countP (fun cl => !cl.eval y) =
        ((List.range x.numVars).flatMap (expClausesForVar x)).length := by
      have h := countP_compl_add (((List.range x.numVars).flatMap (expClausesForVar x)).map (Clause3.eval y))
      simpa only [List.length_map, List.countP_map, Function.comp_def] using h
    have hval_y : (max3SATB ggSatBound).val (max3SATToMax3SATB x) y =
        ((List.range x.clauses.length).map fun cIdx =>
          (rewriteClause x cIdx (x.clauses.getD cIdx (.c1 ⟨0, false⟩))).eval y).countP (fun b => b) +
        ((List.range x.numVars).flatMap (expClausesForVar x)).countP (Clause3.eval y) := by
      dsimp only [max3SATB, restrictProblem, max3SAT, max3SATToMax3SATB, max3SATToMax3SATBClauses]
      rw [List.countP_append, List.countP_map, List.countP_map]; rfl
    have hdisc := gg_orig_discrepancy_le x y
    have hva : max3SAT.val x (ggMajPullback x y) ≤ max3SAT.optVal x :=
      max3SAT.val_le_optVal (by simp only [max3SAT, ggMajPullback, List.length_map, List.length_range, decide_true])
    have hvy : (max3SATB ggSatBound).val (max3SATToMax3SATB x) y ≤
        (max3SATB ggSatBound).optVal (max3SATToMax3SATB x) :=
      (max3SATB ggSatBound).val_le_optVal hy
    have hnat : max3SAT.optVal x + (max3SATB ggSatBound).val (max3SATToMax3SATB x) y ≤
        (max3SATB ggSatBound).optVal (max3SATToMax3SATB x) + max3SAT.val x (ggMajPullback x y) := by
      change max3SAT.optVal x + (max3SATB ggSatBound).val (max3SATToMax3SATB x) y ≤
        (max3SATB ggSatBound).optVal (max3SATToMax3SATB x) + x.clauses.countP (Clause3.eval (ggMajPullback x y))
      omega
    have hq : (max3SAT.optVal x : Rat) + ((max3SATB ggSatBound).val (max3SATToMax3SATB x) y : Rat) ≤
        ((max3SATB ggSatBound).optVal (max3SATToMax3SATB x) : Rat) +
          (max3SAT.val x (ggMajPullback x y) : Rat) := by
      exact_mod_cast hnat
    linarith

/-- **`MAX-3SAT(2377)` Completeness (`py91_max3satB_is_maxSNP_complete`):**
Bounded-occurrence `MAX-3SAT(B)` (`B = 2377`) is `MAX SNP`-complete under `L`-reductions. -/
def py91_max3satB_is_maxSNP_complete : MaxSNPComplete (max3SATB ggSatBound) :=
  maxSNPComplete_of_lReduction py91_max3sat_is_maxSNP_complete
    (max3SATB_inMaxSNP ggSatBound) py91_max3sat_to_max3satB

/-! ## Section 3: Completeness Web (`MAX-IS-B`, `MAX-2SAT`, `MAX-NAE-3SAT`, `MAX-CUT`) -/

private def unitLReduction {A B : MaxOptProblem}
    (f : A.Inst → B.Inst) (hf : PolyTime A.instCodec B.instCodec f)
    (g : A.Inst → B.Sol → A.Sol)
    (hg : PolyTime (codecProd A.instCodec B.solCodec) A.solCodec (fun p => g p.1 p.2))
    (embed : A.Inst → A.Sol → B.Sol)
    (h1 : ∀ x y, B.valid (f x) y = true → A.valid x (g x y) = true ∧ B.val (f x) y ≤ A.val x (g x y))
    (h2 : ∀ x z, A.valid x z = true → B.valid (f x) (embed x z) = true ∧ A.val x z ≤ B.val (f x) (embed x z)) :
    LReduction A B 1 1 where
  alpha_pos := one_pos; beta_pos := one_pos; f := f; f_poly := hf; g := g; g_poly := hg
  g_valid x y hy := (h1 x y hy).1
  opt_bound x := by
    rcases B.optVal_attained (f x) with ⟨y, hy, hye⟩; have ⟨hgv, hge⟩ := h1 x y hy
    have hle : B.optVal (f x) ≤ A.optVal x := le_trans (by rw [← hye]; exact hge) (A.val_le_optVal hgv)
    simp only [one_mul]; exact Nat.cast_le.mpr hle
  gap_bound x y hy := by
    rcases A.optVal_attained x with ⟨z, hz, hze⟩; have ⟨hev, hee⟩ := h2 x z hz
    have hle1 : A.optVal x ≤ B.optVal (f x) := le_trans (by rw [← hze]; exact hee) (B.val_le_optVal hev)
    have ⟨_, hge⟩ := h1 x y hy
    have h1r : (A.optVal x : Rat) ≤ (B.optVal (f x) : Rat) := Nat.cast_le.mpr hle1
    have h2r : (B.val (f x) y : Rat) ≤ (A.val x (g x y) : Rat) := Nat.cast_le.mpr hge
    linarith

private lemma list_countP_eq_finset_range_card (xs : List Bool) (n : Nat) (hn : xs.length = n) :
    xs.countP (fun b => b) = ((Finset.range n).filter fun i => xs.getD i false = true).card := by
  have hs' : ∀ ys : List Bool,
      ys.countP (fun b => b) = ((List.range ys.length).map fun i => (ys.getD i false).toNat).sum :=
    fun ys => by
      induction ys with
      | nil => simp only [List.countP_nil, List.length_nil, List.range_zero, List.map_nil, List.sum_nil]
      | cons a t ih =>
        simp only [List.countP_cons, List.length_cons, List.range_succ_eq_map, List.map_cons,
          List.sum_cons, List.getD_cons_zero]
        have hshift : List.map (fun i => Bool.toNat ((a :: t).getD i false))
            (List.map Nat.succ (List.range t.length)) =
            List.map (fun i => Bool.toNat (t.getD i false)) (List.range t.length) := by rw [List.map_map]; rfl
        rw [hshift, ← ih]; cases a <;> simp [Nat.add_comm]
  rw [hs' xs, hn, list_map_range_sum, Finset.card_eq_sum_ones, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_; cases xs.getD i false <;> rfl

private lemma list_map_eq_range_getD {α : Type} (xs : List α) (d : α) (f : α → Bool) :
    xs.countP f = ((Finset.range xs.length).filter fun i => f (xs.getD i d) = true).card := by
  rw [show xs.countP f = ((List.range xs.length).map fun i => f (xs.getD i d)).countP (fun b => b) by
    rw [show xs.countP f = (xs.map f).countP (fun b => b) by rw [List.countP_map]; rfl]
    rw [list_map_eq_range_map_getD xs d f]]
  rw [List.countP_map, countP_eq_sum_range, list_map_range_sum, Finset.card_eq_sum_ones, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_; dsimp only [Function.comp]; cases f (xs.getD i d) <;> rfl

private def litAt3 (i : Nat) (t : Lit × Lit × Lit) : Lit :=
  match i with | 0 => t.1 | 1 => t.2.1 | _ => t.2.2

private def sat3LitAt (x : CNF3Inst) (u : Nat) : Lit :=
  litAt3 (u % 3) (x.clauses.getD (u / 3) (.c1 ⟨0, false⟩)).toTriple

private def sat3LitAt_poly {γ : Type} {cg : ValCodec γ} {xFn : γ → CNF3Inst} {uFn : γ → Nat}
    (hx : PolyTime cg codecCNF3Inst xFn) (hu : PolyTime cg codecNat uFn) :
    PolyTime cg codecLit (fun e => sat3LitAt (xFn e) (uFn e)) :=
  let htri := polyTime_comp clause3TriplePoly
    (polyTime_listGetD (.c1 ⟨0, false⟩) (polyTime_comp cnf3ClausesPoly hx)
      (polyTime_natDiv hu (polyTime_const cg codecNat 3)))
  let hs := polyTime_natMod hu (polyTime_const cg codecNat 3)
  let h := polyTime_ite (polyTime_eq hs (polyTime_const cg codecNat 0)) (polyTime_fst htri)
    (polyTime_ite (polyTime_eq hs (polyTime_const cg codecNat 1)) (polyTime_fst (polyTime_snd htri))
      (polyTime_snd (polyTime_snd htri)))
  ⟨h.prog, fun e => by
    have hp := h.spec e; dsimp only [sat3LitAt]
    rcases (by omega : uFn e % 3 = 0 ∨ uFn e % 3 = 1 ∨ uFn e % 3 = 2) with hm | hm | hm <;>
      simp [hm, litAt3] at hp ⊢ <;> exact hp⟩

private def sat3Conflict (x : CNF3Inst) (u v : Nat) : Bool :=
  let lu := sat3LitAt x u; let lv := sat3LitAt x v
  decide (u / 3 = v / 3) || (decide (lu.var = lv.var) && decide (lu.neg != lv.neg))

private lemma sat3Conflict_symm (x : CNF3Inst) (u v : Nat) :
    sat3Conflict x u v = sat3Conflict x v u := by
  dsimp only [sat3Conflict]
  cases h1 : (sat3LitAt x u).neg <;> cases h2 : (sat3LitAt x v).neg <;>
    simp [eq_comm]

private def sat3Conflict_poly :
    PolyTime (codecProd codecCNF3Inst (codecProd codecNat codecNat)) codecBool
      (fun q => sat3Conflict q.1 q.2.1 q.2.2) :=
  let hx := polyTime_fst (polyTime_id (codecProd codecCNF3Inst (codecProd codecNat codecNat)))
  let hu := polyTime_fst (polyTime_snd (polyTime_id _)); let hv := polyTime_snd (polyTime_snd (polyTime_id _))
  let hlu := sat3LitAt_poly hx hu; let hlv := sat3LitAt_poly hx hv
  let h := polyTime_boolOr
    (polyTime_eq (polyTime_natDiv hu (polyTime_const _ codecNat 3)) (polyTime_natDiv hv (polyTime_const _ codecNat 3)))
    (polyTime_boolAnd (polyTime_eq (polyTime_comp litVarPoly hlu) (polyTime_comp litVarPoly hlv))
      (polyTime_boolNot (polyTime_eq (polyTime_comp litNegPoly hlu) (polyTime_comp litNegPoly hlv))))
  ⟨h.prog, fun q => by
    have hs := h.spec q; dsimp only [sat3Conflict]
    cases h1 : (sat3LitAt q.1 q.2.1).neg <;> cases h2 : (sat3LitAt q.1 q.2.2).neg <;>
      simp [h1, h2] at hs ⊢ <;> exact hs⟩

private def sat3ConflictEdges (x : CNF3Inst) : List (Nat × Nat) :=
  let n := 3 * x.clauses.length
  (List.range n).flatMap fun u =>
    ((List.range n).filter fun v => decide (u < v) && sat3Conflict x u v).map fun v => (u, v)

private lemma sat3ConflictEdges_nodup (x : CNF3Inst) : (sat3ConflictEdges x).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun _ _ => (List.nodup_range.filter _).map fun _ _ h => (Prod.mk.inj h).2,
    List.nodup_range.pairwise_of_forall_ne fun _ _ _ _ hne _ hp1 hp2 => ?_⟩
  rcases List.mem_map.mp hp1 with ⟨_, _, rfl⟩; rcases List.mem_map.mp hp2 with ⟨_, _, h⟩
  exact hne (Prod.mk.inj h).1.symm

private lemma sat3LitAt_mem (x : CNF3Inst) (u : Nat) :
    sat3LitAt x u ∈ (x.clauses.getD (u / 3) (.c1 ⟨0, false⟩)).lits := by
  dsimp only [sat3LitAt]
  cases hcl : x.clauses.getD (u / 3) (.c1 ⟨0, false⟩) <;>
    rcases (by omega : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2) with hm | hm | hm <;>
    simp only [hm, litAt3, Clause3.toTriple, Clause3.lits, List.mem_cons, List.not_mem_nil, or_false,
      or_true, true_or]

private lemma sat3ConflictEdges_deg_le {B : Nat} (x : CNF3BInst B) (w : Nat) :
    graphDeg (sat3ConflictEdges x.val) w ≤ 3 * B + 2 := by
  let n := 3 * x.val.clauses.length; let edges := sat3ConflictEdges x.val
  have hmem_e : ∀ u v, (u, v) ∈ edges ↔ u < v ∧ v < n ∧ sat3Conflict x.val u v = true := fun u v => by
    simp only [edges, sat3ConflictEdges, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
      Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by rintro ⟨_, _, _, ⟨hb, hab, hcf⟩, h⟩; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact ⟨hab, hb, hcf⟩,
      fun ⟨huv, hvn, hcf⟩ => ⟨u, by omega, v, ⟨hvn, huv, hcf⟩, rfl⟩⟩
  by_cases hw : w < n
  · have hdeg_le : graphDeg edges w ≤
        ((Finset.range n).filter fun z => z ≠ w ∧ sat3Conflict x.val w z = true).card := by
      dsimp only [graphDeg]; rw [← List.toFinset_card_of_nodup ((sat3ConflictEdges_nodup x.val).filter _)]
      refine Finset.card_le_card_of_injOn (fun e => if e.1 = w then e.2 else e.1)
        (fun e he => by
          simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq] at he
          rcases hmem_e e.1 e.2 |>.mp he.1 with ⟨h12, h2n, hcf⟩
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
          rcases he.2 with rfl | rfl
          · simp only [↓reduceIte]; exact ⟨h2n, Nat.ne_of_gt h12, hcf⟩
          · simp only [Nat.ne_of_lt h12, ↓reduceIte]
            exact ⟨by omega, Nat.ne_of_lt h12, (sat3Conflict_symm x.val e.1 e.2).symm ▸ hcf⟩)
        (fun e1 he1 e2 he2 heq => by
          simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq] at he1 he2
          have h12_1 := (hmem_e e1.1 e1.2).mp he1.1; have h12_2 := (hmem_e e2.1 e2.2).mp he2.1
          rcases he1.2 with he1a | he1b <;> rcases he2.2 with he2a | he2b <;> dsimp only at heq
          · rw [he1a, he2a] at heq; simp only [↓reduceIte] at heq; exact Prod.ext (he1a.trans he2a.symm) heq
          · have hne2 : e2.1 ≠ w := he2b ▸ Nat.ne_of_lt h12_2.1
            simp only [he1a, hne2, ↓reduceIte] at heq; omega
          · have hne1 : e1.1 ≠ w := he1b ▸ Nat.ne_of_lt h12_1.1
            simp only [hne1, he2a, ↓reduceIte] at heq; omega
          · have hne1 : e1.1 ≠ w := he1b ▸ Nat.ne_of_lt h12_1.1
            have hne2 : e2.1 ≠ w := he2b ▸ Nat.ne_of_lt h12_2.1
            simp only [hne1, hne2, ↓reduceIte] at heq; exact Prod.ext heq (he1b.trans he2b.symm))
    let sameC := (Finset.range n).filter fun z => z ≠ w ∧ z / 3 = w / 3
    let oppV := (Finset.range n).filter fun z =>
      (sat3LitAt x.val z).var = (sat3LitAt x.val w).var ∧ (sat3LitAt x.val z).neg ≠ (sat3LitAt x.val w).neg
    have hsub : ((Finset.range n).filter fun z => z ≠ w ∧ sat3Conflict x.val w z = true) ⊆ sameC ∪ oppV := by
      intro z hz; simp only [Finset.mem_filter, Finset.mem_range, sat3Conflict, Bool.or_eq_true,
        Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hz
      rcases hz with ⟨hzn, hne, hdiv | ⟨hv, hn⟩⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hzn, hne, hdiv.symm⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hzn, hv.symm, hn.symm⟩)
    have hsame_le : sameC.card ≤ 2 := by
      let S3 : Finset Nat := {3 * (w / 3), 3 * (w / 3) + 1, 3 * (w / 3) + 2}
      have hsub3 : sameC ⊆ S3.erase w := fun z hz => by
        simp only [sameC, Finset.mem_filter, Finset.mem_range] at hz
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton, S3]; exact ⟨hz.2.1, by omega⟩
      have h3c : S3.card ≤ 3 := le_trans (Finset.card_insert_le _ _)
        (le_trans (Nat.succ_le_succ (Finset.card_insert_le _ _)) (by simp only [Finset.card_singleton, le_refl]))
      have hwin : w ∈ S3 := by simp only [Finset.mem_insert, Finset.mem_singleton, S3]; omega
      have her := Finset.card_erase_of_mem hwin
      have := Finset.card_le_card hsub3; omega
    have hopp_le : oppV.card ≤ 3 * B := by
      set v0 := (sat3LitAt x.val w).var
      have hm : x.val.clauses.getD (w / 3) (.c1 ⟨0, false⟩) ∈ x.val.clauses := by
        have hdiv : w / 3 < x.val.clauses.length := by omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hdiv, Option.getD_some]; exact List.getElem_mem hdiv
      have hoccB : varOccCount x.val.clauses v0 ≤ B := by
        have hprop := x.property; simp only [List.all_eq_true, decide_eq_true_eq, List.mem_range] at hprop
        exact hprop v0 (x.val.vars_lt _ hm _ (sat3LitAt_mem x.val w))
      let goodC := (Finset.range x.val.clauses.length).filter fun c =>
        1 ≤ (x.val.clauses.getD c (.c1 ⟨0, false⟩)).occCount v0
      have hgood_le : goodC.card ≤ B := by
        have hsum : goodC.card ≤ ((List.range x.val.clauses.length).map fun c =>
            (x.val.clauses.getD c (.c1 ⟨0, false⟩)).occCount v0).sum := by
          rw [Finset.card_eq_sum_ones, Finset.sum_filter, list_map_range_sum]
          exact Finset.sum_le_sum fun c _ => by split_ifs <;> omega
        rw [← clause3_occCount_eq_sum] at hsum; omega
      have hsub_sigma : oppV ⊆ (goodC.sigma fun _ => Finset.range 3).image fun p => 3 * p.1 + p.2 := fun z hz => by
        simp only [oppV, Finset.mem_filter, Finset.mem_range] at hz
        simp only [Finset.mem_image, Finset.mem_sigma, goodC, Finset.mem_filter, Finset.mem_range]
        refine ⟨⟨z / 3, z % 3⟩, ⟨⟨by dsimp only; omega, ?_⟩, Nat.mod_lt z (by omega)⟩, Nat.div_add_mod z 3⟩
        dsimp only; rw [show v0 = (sat3LitAt x.val z).var from hz.2.1.symm]
        exact List.countP_pos_iff.mpr ⟨sat3LitAt x.val z, sat3LitAt_mem x.val z, decide_eq_true rfl⟩
      have hcard : (goodC.sigma fun _ => Finset.range 3).card = 3 * goodC.card := by
        simp only [Finset.card_sigma, Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.mul_comm]
      have := le_trans (Finset.card_le_card hsub_sigma) (le_trans Finset.card_image_le (le_of_eq hcard)); omega
    exact le_trans hdeg_le (le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) (by omega)))
  · have hzero : graphDeg edges w = 0 := by
      rw [graphDeg, List.length_eq_zero_iff, List.eq_nil_iff_forall_not_mem]
      intro e he; simp only [List.mem_filter, Bool.or_eq_true, decide_eq_true_eq] at he
      rcases (hmem_e e.1 e.2).mp he.1 with ⟨h12, h2n, _⟩; omega
    dsimp only [edges] at hzero; rw [hzero]; omega

private def sat3BToIS {B : Nat} (x : CNF3BInst B) : BoundedDegGraphInst (3 * B + 2) :=
  ⟨⟨⟨3 * x.val.clauses.length, sat3ConflictEdges x.val, fun e he => by
      simp only [sat3ConflictEdges, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
        Bool.and_eq_true, decide_eq_true_eq] at he
      rcases he with ⟨_, _, _, ⟨hb, hab, _⟩, rfl⟩; exact ⟨hab, hb⟩⟩,
    decide_eq_true (sat3ConflictEdges_nodup x.val)⟩,
   by simp only [List.all_eq_true, decide_eq_true_eq]; intro w _; exact sat3ConflictEdges_deg_le x w⟩

private def sat3BToIS_poly (B : Nat) :
    PolyTime (codecCNF3BInst B) (codecBoundedDegGraphInst (3 * B + 2)) (@sat3BToIS B) :=
  let hx : PolyTime (codecCNF3BInst B) codecCNF3Inst Subtype.val := polyTime_subtypeVal _ _
  let hN := polyTime_natMul (polyTime_const _ codecNat 3) (polyTime_listLen (polyTime_comp cnf3ClausesPoly hx))
  let hN_cap : ∀ x : CNF3BInst B, 3 * x.val.clauses.length ≤ 3 * ((codecCNF3Inst.encode x.val).size + 1) ^ 1 :=
    fun x => by have := (cnf3Inst_size_bounds x.val).2; simp only [Nat.pow_one]; omega
  let hR := polyTime_rangeBounded 3 1 hN hN_cap; let cXU := codecProd (codecCNF3BInst B) codecNat
  let hxU := polyTime_comp hx (fstPoly (codecCNF3BInst B) codecNat); let huXU := sndPoly (codecCNF3BInst B) codecNat
  let hRU := polyTime_rangeBounded 3 1 (polyTime_comp hN (fstPoly _ _)) fun p => by
    have hsub : ((codecCNF3BInst B).encode p.1).size = (codecCNF3Inst.encode p.1.val).size := rfl
    have hsz := val_size_prod_fst (codecCNF3BInst B) codecNat p
    have hc := hN_cap p.1; simp only [Nat.pow_one] at hc ⊢; omega
  let huW : PolyTime (codecProd cXU codecNat) codecNat (fun q => q.1.2) := polyTime_comp huXU (fstPoly cXU codecNat)
  let hvW : PolyTime (codecProd cXU codecNat) codecNat (fun q => q.2) := sndPoly cXU codecNat
  let hPred := polyTime_boolAnd (polyTime_natLt huW hvW)
    (polyTime_comp sat3Conflict_poly (polyTime_pair (polyTime_comp hxU (fstPoly cXU codecNat)) (polyTime_pair huW hvW)))
  let hInner : PolyTime cXU (codecList (codecProd codecNat codecNat))
      (fun e => ((List.range (3 * e.1.val.clauses.length)).filter
        (fun v => decide (e.2 < v) && sat3Conflict e.1.val e.2 v)).map fun v => (e.2, v)) :=
    polyTime_listMap (polyTime_listFilter hRU hPred) (polyTime_pair huW hvW)
  let hMG := polyTime_mkMultiGraph 3 1 (fun x => (sat3BToIS x).val.val.edges_wf) hN
    (polyTime_listFlatMap hR hInner) hN_cap
  ⟨hMG.prog, fun x => hMG.spec x⟩

private def sat3ISPullback (x : CNF3Inst) (S : List Bool) : List Bool :=
  (List.range x.numVars).map fun v => (List.range (3 * x.clauses.length)).any fun u =>
    S.getD u false && decide ((sat3LitAt x u).var = v) && !(sat3LitAt x u).neg

private def sat3ISPullback_poly (B : Nat) :
    PolyTime (codecProd (codecCNF3BInst B) (codecList codecBool)) (codecList codecBool)
      (fun p => sat3ISPullback p.1.val p.2) :=
  let cXS := codecProd (codecCNF3BInst B) (codecList codecBool)
  let hx : PolyTime cXS codecCNF3Inst (fun p => p.1.val) :=
    polyTime_comp (polyTime_subtypeVal _ _) (fstPoly (codecCNF3BInst B) (codecList codecBool))
  let hVRange := polyTime_rangeBounded 1 1 (polyTime_comp cnf3NumVarsPoly hx) fun p => by
    have hbd := cnf3_numVars_cap p.1.val
    have hsub : ((codecCNF3BInst B).encode p.1).size = (codecCNF3Inst.encode p.1.val).size := rfl
    have hsz := val_size_prod_fst (codecCNF3BInst B) (codecList codecBool) p
    dsimp only [cXS]; rw [← hsub] at hbd; simp only [Nat.one_mul, Nat.pow_one] at hbd ⊢; omega
  let cXSV := codecProd cXS codecNat; let hxV := polyTime_comp hx (fstPoly cXS codecNat)
  let hURange := polyTime_rangeBounded 3 1
    (polyTime_natMul (polyTime_const _ codecNat 3) (polyTime_listLen (polyTime_comp cnf3ClausesPoly hxV))) fun q => by
      have hbd := cnf3_clauses_cap q.1.1.val
      have hsub : ((codecCNF3BInst B).encode q.1.1).size = (codecCNF3Inst.encode q.1.1.val).size := rfl
      have hsz := val_size_prod_fst cXS codecNat q
      have hsz2 := val_size_prod_fst (codecCNF3BInst B) (codecList codecBool) q.1
      dsimp only [cXS] at hsz ⊢; rw [← hsub] at hbd; simp only [Nat.one_mul, Nat.pow_one] at hbd ⊢; omega
  let hlit := sat3LitAt_poly (polyTime_comp hxV (fstPoly cXSV codecNat)) (sndPoly cXSV codecNat)
  let hS := polyTime_comp (polyTime_comp (sndPoly _ _) (fstPoly cXS codecNat)) (fstPoly cXSV codecNat)
  polyTime_listMap hVRange (polyTime_listAny hURange (polyTime_boolAnd
    (polyTime_boolAnd (polyTime_listGetD false hS (sndPoly cXSV codecNat))
      (polyTime_eq (polyTime_comp litVarPoly hlit) (polyTime_comp (sndPoly cXS codecNat) (fstPoly cXSV codecNat))))
    (polyTime_boolNot (polyTime_comp litNegPoly hlit))))

private def sat3ISLift (x : CNF3Inst) (a : List Bool) : List Bool :=
  (List.range (3 * x.clauses.length)).map fun u =>
    let t := (x.clauses.getD (u / 3) (.c1 ⟨0, false⟩)).toTriple
    match u % 3 with
    | 0 => t.1.eval a | 1 => !t.1.eval a && t.2.1.eval a | _ => !t.1.eval a && !t.2.1.eval a && t.2.2.eval a

/-- **Papadimitriou–Yannakakis `MAX-3SAT(B) ≤_L MAX-IS-(3B+2)` (`py91_max3satB_to_maxIS_B`):**
The clause-conflict graph reduction with `(α, β) = (1, 1)`. -/
def py91_max3satB_to_maxIS_B (B : Nat) : LReduction (max3SATB B) (maxISB (3 * B + 2)) 1 1 :=
  unitLReduction (@sat3BToIS B) (sat3BToIS_poly B) (fun x S => sat3ISPullback x.val S)
    ⟨(sat3ISPullback_poly B).prog, fun p => (sat3ISPullback_poly B).spec p⟩ (fun x a => sat3ISLift x.val a)
    (fun x S hS => by
      simp only [maxISB, sat3BToIS, Bool.and_eq_true, decide_eq_true_eq, isIndSetBool, List.all_eq_true] at hS
      rcases hS with ⟨hSlen, hSind⟩
      have hpull_len : (sat3ISPullback x.val S).length = x.val.numVars := by
        simp only [sat3ISPullback, List.length_map, List.length_range]
      refine ⟨by simpa only [max3SATB, restrictProblem, max3SAT, decide_eq_true_eq] using hpull_len, ?_⟩
      change S.countP (fun b => b) ≤ x.val.clauses.countP (Clause3.eval (sat3ISPullback x.val S))
      have hmem_e : ∀ u v, u < v → v < 3 * x.val.clauses.length →
          sat3Conflict x.val u v = true → !(S.getD u false && S.getD v false) = true :=
        fun u v huv hvn hcf => by
          simpa using hSind (u, v) (by
            simp only [sat3ConflictEdges, List.mem_flatMap, List.mem_map, List.mem_filter,
              List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨u, by omega, v, ⟨hvn, huv, hcf⟩, rfl⟩)
      have hno_edge : ∀ u v, u < 3 * x.val.clauses.length → v < 3 * x.val.clauses.length →
          S.getD u false = true → S.getD v false = true → u ≠ v → sat3Conflict x.val u v = false := by
        intro u v hun hvn hu hv hne; by_contra hcf; have hcf' := Bool.eq_true_of_not_eq_false hcf
        rcases Nat.lt_trichotomy u v with hlt | rfl | hgt
        · have := hmem_e u v hlt hvn hcf'; simp [hu, hv] at this
        · exact hne rfl
        · have := hmem_e v u hgt hun ((sat3Conflict_symm x.val u v) ▸ hcf')
          simp [hu, hv] at this
      have hsat_u : ∀ u < 3 * x.val.clauses.length, S.getD u false = true →
          (sat3LitAt x.val u).eval (sat3ISPullback x.val S) = true := by
        intro u hun hu
        have hm : x.val.clauses.getD (u / 3) (.c1 ⟨0, false⟩) ∈ x.val.clauses := by
          have hdiv : u / 3 < x.val.clauses.length := by omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hdiv, Option.getD_some]
          exact List.getElem_mem hdiv
        have hpull_at : (sat3ISPullback x.val S).getD (sat3LitAt x.val u).var false =
            ((List.range (3 * x.val.clauses.length)).any fun z =>
              S.getD z false && decide ((sat3LitAt x.val z).var = (sat3LitAt x.val u).var) &&
                !(sat3LitAt x.val z).neg) := by
          dsimp only [sat3ISPullback]
          rw [List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_range (x.val.vars_lt _ hm _ (sat3LitAt_mem x.val u))]; rfl
        dsimp only [Lit.eval]; rw [hpull_at]
        cases hneg : (sat3LitAt x.val u).neg
        · rw [List.any_eq_true.mpr ⟨u, List.mem_range.mpr hun, by simp [hu, hneg]⟩]; rfl
        · have hnone : ((List.range (3 * x.val.clauses.length)).any fun z =>
              S.getD z false && decide ((sat3LitAt x.val z).var = (sat3LitAt x.val u).var) &&
                !(sat3LitAt x.val z).neg) = false := by
            rw [← Bool.not_eq_true]; intro hany; rcases List.any_eq_true.mp hany with ⟨z, hz, hcond⟩
            simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
            have hne : z ≠ u := fun he => by subst he; rw [hneg] at hcond; exact absurd hcond.2 (by decide)
            have hcf := hno_edge z u (List.mem_range.mp hz) hun hcond.1.1 hu hne
            simp [sat3Conflict, hcond.1.2, hcond.2, hneg] at hcf
          simp [hnone]
      rw [list_countP_eq_finset_range_card S (3 * x.val.clauses.length) hSlen,
        list_map_eq_range_getD x.val.clauses (.c1 ⟨0, false⟩) (Clause3.eval (sat3ISPullback x.val S))]
      refine Finset.card_le_card_of_injOn (fun u => u / 3) (fun u hu => ?_) (fun u1 hu1 u2 hu2 heq => ?_)
      · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hu ⊢
        refine ⟨by omega, ?_⟩
        have hlu := hsat_u u hu.1 hu.2; dsimp only [sat3LitAt, Clause3.eval] at hlu ⊢
        rcases (by omega : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2) with h0 | h1 | h2
        · simp [h0, litAt3] at hlu; simp [hlu]
        · simp [h1, litAt3] at hlu; simp [hlu]
        · simp [h2, litAt3] at hlu; simp [hlu]
      · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hu1 hu2
        by_contra hne; have hcf := hno_edge u1 u2 hu1.1 hu2.1 hu1.2 hu2.2 hne
        simp [sat3Conflict, heq] at hcf)
    (fun x a _ha => by
      dsimp only [max3SATB, restrictProblem, max3SAT] at x a
      have hlen : (sat3ISLift x.val a).length = 3 * x.val.clauses.length := by
        simp only [sat3ISLift, List.length_map, List.length_range]
      have hl_sat : ∀ u < 3 * x.val.clauses.length, (sat3ISLift x.val a).getD u false = true →
          (sat3LitAt x.val u).eval a = true ∧ (u % 3 = 0 ∨
            (u % 3 = 1 ∧ ((x.val.clauses.getD (u / 3) (.c1 ⟨0, false⟩)).toTriple).1.eval a = false) ∨
            (u % 3 = 2 ∧ ((x.val.clauses.getD (u / 3) (.c1 ⟨0, false⟩)).toTriple).1.eval a = false ∧
              ((x.val.clauses.getD (u / 3) (.c1 ⟨0, false⟩)).toTriple).2.1.eval a = false)) := by
        intro u hun hu; dsimp only [sat3ISLift] at hu
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hun] at hu
        simp only [Option.map_some, Option.getD_some] at hu; dsimp only [sat3LitAt]
        rcases (by omega : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2) with h0 | h1 | h2
        · simp [h0, litAt3] at hu ⊢; exact hu
        · simp [h1, litAt3] at hu ⊢; exact ⟨hu.2, hu.1⟩
        · simp [h2, litAt3] at hu ⊢; exact ⟨hu.2, hu.1.1, hu.1.2⟩
      have hind : isIndSetBool (sat3ConflictEdges x.val) (sat3ISLift x.val a) = true := by
        rw [isIndSetBool, List.all_eq_true]; intro e he
        simp only [sat3ConflictEdges, List.mem_flatMap, List.mem_map, List.mem_filter,
          List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at he
        rcases he with ⟨u, _, v, ⟨hvn, huv, hcf⟩, rfl⟩
        rw [Bool.not_eq_true', Bool.and_eq_false_iff]; by_contra hboth
        rw [not_or, Bool.not_eq_false, Bool.not_eq_false] at hboth
        have hu := hl_sat u (by omega) hboth.1; have hv := hl_sat v hvn hboth.2
        simp only [sat3Conflict, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hcf
        rcases hcf with hdiv | ⟨hveq, hneg⟩
        · have hu3 := Nat.mod_lt u (by decide : 0 < 3); have hv3 := Nat.mod_lt v (by decide : 0 < 3)
          have hlt3 : u % 3 < v % 3 := by omega
          rcases hu.2 with h0 | ⟨h1, _⟩ | ⟨h2, _⟩ <;> rcases hv.2 with hv0 | ⟨hv1, f1⟩ | ⟨hv2, f1, f2⟩ <;> try omega
          · have hlu := hu.1; dsimp only [sat3LitAt] at hlu; rw [h0, hdiv] at hlu
            change ((x.val.clauses.getD (v / 3) (.c1 ⟨0, false⟩)).toTriple.1.eval a) = true at hlu
            rw [hlu] at f1; cases f1
          · have hlu := hu.1; dsimp only [sat3LitAt] at hlu; rw [h0, hdiv] at hlu
            change ((x.val.clauses.getD (v / 3) (.c1 ⟨0, false⟩)).toTriple.1.eval a) = true at hlu
            rw [hlu] at f1; cases f1
          · have hlu := hu.1; dsimp only [sat3LitAt] at hlu; rw [h1, hdiv] at hlu
            change ((x.val.clauses.getD (v / 3) (.c1 ⟨0, false⟩)).toTriple.2.1.eval a) = true at hlu
            rw [hlu] at f2; cases f2
        · have hl1 := hu.1; have hl2 := hv.1; dsimp only [Lit.eval] at hl1 hl2; rw [hveq] at hl1
          cases hneg1 : (sat3LitAt x.val u).neg <;> cases hneg2 : (sat3LitAt x.val v).neg <;>
            simp [hneg1, hneg2] at hl1 hl2 hneg <;> (rw [hl1] at hl2; cases hl2)
      refine ⟨by simp only [maxISB, sat3BToIS, hlen, hind, decide_true, Bool.and_self], ?_⟩
      change x.val.clauses.countP (Clause3.eval a) ≤ (sat3ISLift x.val a).countP (fun b => b)
      rw [list_map_eq_range_getD x.val.clauses (.c1 ⟨0, false⟩) (Clause3.eval a),
        list_countP_eq_finset_range_card _ (3 * x.val.clauses.length) hlen]
      have hcard_eq : ((Finset.range x.val.clauses.length).filter fun c =>
          (x.val.clauses.getD c (.c1 ⟨0, false⟩)).eval a = true).card =
          ((Finset.range x.val.clauses.length).filter fun c =>
            ((sat3ISLift x.val a).getD (3 * c + 0) false ||
             (sat3ISLift x.val a).getD (3 * c + 1) false ||
             (sat3ISLift x.val a).getD (3 * c + 2) false) = true).card := by
        congr 1; ext c; simp only [Finset.mem_filter, Finset.mem_range]; refine and_congr_right fun hc => ?_
        have hl : ∀ j, j < 3 → (sat3ISLift x.val a).getD (3 * c + j) false =
            let t := (x.val.clauses.getD c (.c1 ⟨0, false⟩)).toTriple
            match j with
            | 0 => t.1.eval a | 1 => !t.1.eval a && t.2.1.eval a
            | _ => !t.1.eval a && !t.2.1.eval a && t.2.2.eval a := by
          intro j hj; dsimp only [sat3ISLift]
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
          simp only [Option.map_some, Option.getD_some, Nat.mul_add_div (by decide : 0 < 3),
            Nat.div_eq_of_lt hj, Nat.add_zero, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hj]
        rw [hl 0 (by omega), hl 1 (by omega), hl 2 (by omega)]; dsimp only [Clause3.eval]
        cases (x.val.clauses.getD c (.c1 ⟨0, false⟩)).toTriple.1.eval a <;>
          cases (x.val.clauses.getD c (.c1 ⟨0, false⟩)).toTriple.2.1.eval a <;>
          cases (x.val.clauses.getD c (.c1 ⟨0, false⟩)).toTriple.2.2.eval a <;> rfl
      rw [hcard_eq]
      refine Finset.card_le_card_of_injOn (fun c => 3 * c +
          if (sat3ISLift x.val a).getD (3 * c + 0) false then 0
          else if (sat3ISLift x.val a).getD (3 * c + 1) false then 1 else 2)
        (fun c hc => by
          dsimp only; rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hc ⊢
          rcases hc with ⟨hc, hdisj⟩
          split_ifs with g0 g1
          · exact ⟨by omega, g0⟩
          · exact ⟨by omega, g1⟩
          · have h0f : (sat3ISLift x.val a).getD (3 * c + 0) false = false := Bool.eq_false_iff.mpr g0
            have h1f : (sat3ISLift x.val a).getD (3 * c + 1) false = false := Bool.eq_false_iff.mpr g1
            rw [h0f, h1f] at hdisj; simp only [Bool.false_or] at hdisj; exact ⟨by omega, hdisj⟩)
        (fun c1 hc1 c2 hc2 heq => by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hc1 hc2
          dsimp only at heq; split_ifs at heq <;> omega))

/-- **`MAX-IS-(7133)` Completeness (`py91_maxISB_is_maxSNP_complete`):**
Bounded-degree `MAX-IS(B)` (`B = 7133`) is `MAX SNP`-complete under `L`-reductions. -/
def py91_maxISB_is_maxSNP_complete : MaxSNPComplete (maxISB (3 * ggSatBound + 2)) :=
  maxSNPComplete_of_lReduction py91_max3satB_is_maxSNP_complete
    (maxISB_inMaxSNP _) (py91_max3satB_to_maxIS_B ggSatBound)

end PNP.PY91
