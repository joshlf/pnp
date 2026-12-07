/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral `p`-Norm Sifting, Spectral Positivity, and Density Increments

This module establishes the finite-group normalized convolution, `L^p` sifting norm, and
spectral-positivity machinery underlying Kelley–Meka (*FOCS 2023*,
`doi:10.1109/FOCS57990.2023.00059`) and Bloom–Sisask (*Essential Number Theory* 2023,
`doi:10.2140/ent.2023.2.15`):

1. **Normalized Expectation, Convolution, and `L^p` Monotonicity (Section 1):**
   - Defines normalized expectation `expG f = (∑ x : G, f x) / |G|`, subset density `densG A`,
     additive convolution `convG f g x = 𝔼_y f(y) g(x - y)`, difference convolution
     `dconvG f g x = 𝔼_y f(y) g(y + x)`, and normalized `L^p` norms `lpNorm f p` on any finite
     additive commutative group `G`.
   - Proves exact expectation identities (`expG_convG`, `expG_dconvG`), `L^p` norm monotonicity
     (`lpNorm_mono`), and the unconditional self-convolution moment bound
     `∑ x, (1_A * 1_A)(x)^p ≥ |G| · α^{2p}` (`conv_moment_ge_density_sq_pow`).

2. **Unconditional Spectral Positivity and Binomial `L^p` Unbalancing (Section 2):**
   - Proves by an explicit group bijection that for **every** finite abelian group `G`, **every**
     real function `g : G → ℝ`, and **every** `m : ℕ`, the centered difference-convolution
     moment `expG (fun x => (dconvG g g x) ^ m)` is nonnegative (`expG_dconvG_pow_nonneg`) and
     dominates `expG (fun x => (convG g g x) ^ m)` (`expG_convG_pow_le_dconvG_pow`).
   - Proves Hölder-positivity (`holder_positivity_lp_boost`) and binomial spectral-positivity
     unbalancing (`binomial_spectral_positivity_lp_lower`, `spectral_positivity_lp_unbalance`):
     whenever `⟨1_A * 1_A, 1_C⟩` exhibits either an excess `≥ (1 + ε) α² γ` or a deficit
     `≤ (1 - ε) α² γ` against a set `C` of density `γ`, the `p`-norm at `p = Θ(log(1/γ) / ε)`
     satisfies `‖1_A * 1_{-A}‖_p ≥ (1 + c ε) α²` (and directly `‖1_A * 1_A‖_p ≥ (1 + c ε) α²`
     over `𝔽_2^n` where `convG = dconvG`).
   - Extracts `p`-fold translate sifting tuples (`sifting_tuple_existence`).

3. **Mandatory `𝔽_2^n` `2`-Torsion Guard and Finite Witnesses (Section 3):**
   - Proves that over `Fin n → ZMod 2`, `x + x = 0` and `a + c = 2 • b ↔ a = c`, so `ThreeAPFree`
     is vacuous in characteristic `2` (`f2_threeAPFree_vacuous`). Accordingly, subspace sumset
     theorems target `A + A` over `𝔽_2^n`, reserving `3-AP`-free (`r_3(N)`) for odd
     characteristic and `ℤ_N`.
   - Constructs concrete kernel-checked `decide` witnesses on the `9`-point `𝔽_3^3` cap
     (`capF3_3`: `0` `3`-APs, `‖1_A * 1_A‖_4^4 = 19/59049 > 1/6561 = α^8`) and on
     `𝔽_2^4 \ {0}` (`nonZeroF2_4`: `card = 15`, `A + A = univ`, vacuously `ThreeAPFree`).

## References

- Zander Kelley and Raghu Meka, *Strong Bounds for 3-Progressions*, *FOCS* 2023, pp. 933–973,
  `doi:10.1109/FOCS57990.2023.00059`.
- Thomas F. Bloom and Olof Sisask, *The Kelley–Meka bounds for sets free of three-term arithmetic
  progressions*, *Essential Number Theory* 2(1):15–44, 2023, `doi:10.2140/ent.2023.2.15`.
- Prior Lean 4 work credited: `google-deepmind/formal-papers` (`91adefe6`,
  `PaperLib/Combinatorics/Additive/{BipartiteGridNorm,SoftRectangles,GridNormSifting}.lean`).
-/

set_option autoImplicit false

namespace PNP.KelleyMekaSiftingDensityCore

open Finset

/-! ## Section 1: Normalized Finite-Group Expectation, Convolution, and `L^p` Norms -/

section GroupNorms

/-- Real-valued `{0, 1}` indicator function of `A : Finset G`. -/
noncomputable def indG {G : Type} [DecidableEq G] (A : Finset G) (x : G) : ℝ :=
  if x ∈ A then 1 else 0

/-- Nonnegativity of `indG A`. -/
theorem indG_nonneg {G : Type} [DecidableEq G] (A : Finset G) (x : G) : 0 ≤ indG A x := by
  unfold indG; split_ifs <;> norm_num

/-- `indG A x ≤ 1`. -/
theorem indG_le_one {G : Type} [DecidableEq G] (A : Finset G) (x : G) : indG A x ≤ 1 := by
  unfold indG; split_ifs <;> norm_num

variable {G : Type} [Fintype G]

/-- Normalized expectation `𝔼_{x ∈ G} f(x)` over a finite group `G`. -/
noncomputable def expG (f : G → ℝ) : ℝ :=
  (∑ x : G, f x) / (Fintype.card G : ℝ)

/-- Uniform density `|A| / |G|` of a finite subset `A ⊆ G`. -/
noncomputable def densG (A : Finset G) : ℝ :=
  (A.card : ℝ) / (Fintype.card G : ℝ)

/-- Mean-zero centered indicator `1_A - α` on `G`. -/
noncomputable def centeredInd [DecidableEq G] (A : Finset G) (x : G) : ℝ :=
  indG A x - densG A

/-- Normalized additive convolution `(f * g)(x) = 𝔼_{y ∈ G} f(y) g(x - y)`. -/
noncomputable def convG [AddCommGroup G] (f g : G → ℝ) (x : G) : ℝ :=
  expG (fun y => f y * g (x - y))

/-- Normalized difference convolution `(f *̃ g)(x) = 𝔼_{y ∈ G} f(y) g(y + x)`. -/
noncomputable def dconvG [AddCommGroup G] (f g : G → ℝ) (x : G) : ℝ :=
  expG (fun y => f y * g (y + x))

/-- Normalized `p`-th moment `𝔼_{x ∈ G} |f(x)|^p`. -/
noncomputable def lpNormPow (f : G → ℝ) (p : ℕ) : ℝ :=
  expG (fun x => |f x| ^ p)

/-- Normalized `L^p` norm `(𝔼_{x ∈ G} |f(x)|^p)^{1/p}` for `p : ℕ`. -/
noncomputable def lpNorm (f : G → ℝ) (p : ℕ) : ℝ :=
  (lpNormPow f p) ^ (1 / (p : ℝ))

/-- `expG` of a constant function equals that constant on a nonempty finite group. -/
theorem expG_const [Nonempty G] (c : ℝ) : expG (fun _ : G => c) = c := by
  have hpos : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [expG, Finset.sum_const, nsmul_eq_mul, hpos]

/-- Linearity of `expG` under addition. -/
theorem expG_add (f g : G → ℝ) : expG (fun x => f x + g x) = expG f + expG g := by
  simp only [expG, Finset.sum_add_distrib, add_div]

/-- Linearity of `expG` under subtraction. -/
theorem expG_sub (f g : G → ℝ) : expG (fun x => f x - g x) = expG f - expG g := by
  simp only [expG, Finset.sum_sub_distrib, sub_div]

/-- Linearity of `expG` under scalar multiplication. -/
theorem expG_const_mul (c : ℝ) (f : G → ℝ) : expG (fun x => c * f x) = c * expG f := by
  simp only [expG, ← Finset.mul_sum, mul_div_assoc]

/-- Nonnegativity of `expG` for pointwise nonnegative functions. -/
theorem expG_nonneg {f : G → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ expG f :=
  div_nonneg (Finset.sum_nonneg fun x _ => hf x) (Nat.cast_nonneg _)

/-- Monotonicity of `expG`. -/
theorem expG_mono {f g : G → ℝ} (h : ∀ x, f x ≤ g x) : expG f ≤ expG g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

/-- `0 ≤ densG A ≤ 1`. -/
theorem densG_bounds [Nonempty G] (A : Finset G) : 0 ≤ densG A ∧ densG A ≤ 1 := by
  refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  rw [densG, div_le_one (Nat.cast_pos.mpr Fintype.card_pos)]
  exact_mod_cast A.card_le_univ

/-- Expectation of `indG A` equals `densG A`. -/
theorem expG_indG [DecidableEq G] (A : Finset G) : expG (indG A) = densG A := by
  have h : ∑ x : G, indG A x = (A.card : ℝ) := by
    simp only [indG, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      mul_one]
  rw [expG, densG, h]

/-- Centered indicator has zero expectation on a nonempty finite group. -/
theorem expG_centeredInd [DecidableEq G] [Nonempty G] (A : Finset G) : expG (centeredInd A) = 0 := by
  unfold centeredInd
  rw [expG_sub, expG_indG, expG_const, sub_self]

/-- `convG` of nonnegative functions is nonnegative. -/
theorem convG_nonneg [AddCommGroup G] {f g : G → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (x : G) : 0 ≤ convG f g x :=
  expG_nonneg fun y => mul_nonneg (hf y) (hg (x - y))

/-- `dconvG` of nonnegative functions is nonnegative. -/
theorem dconvG_nonneg [AddCommGroup G] {f g : G → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (x : G) : 0 ≤ dconvG f g x :=
  expG_nonneg fun y => mul_nonneg (hf y) (hg (y + x))

/-- `convG (indG A) (indG B) x ≤ 1` for all subsets `A, B ⊆ G`. -/
theorem convG_indG_le_one [AddCommGroup G] [DecidableEq G] [Nonempty G] (A B : Finset G) (x : G) :
    convG (indG A) (indG B) x ≤ 1 := by
  calc
    convG (indG A) (indG B) x ≤ expG (fun _ : G => (1 : ℝ)) :=
      expG_mono fun y => by
        have ha0 := indG_nonneg A y
        have ha1 := indG_le_one A y
        have hb0 := indG_nonneg B (x - y)
        have hb1 := indG_le_one B (x - y)
        nlinarith
    _ = 1 := expG_const 1

/-- Expectation of `convG f g` equals `expG f * expG g`. -/
theorem expG_convG [AddCommGroup G] (f g : G → ℝ) : expG (convG f g) = expG f * expG g := by
  simp only [expG, convG]
  have hshift : ∀ y : G, (∑ x : G, g (x - y)) = ∑ z : G, g z := fun y =>
    Fintype.sum_equiv (Equiv.subRight y) _ _ fun _ => rfl
  calc
    (∑ x : G, (∑ y : G, f y * g (x - y)) / (Fintype.card G : ℝ)) / (Fintype.card G : ℝ)
      = (∑ x : G, ∑ y : G, f y * g (x - y)) / (Fintype.card G : ℝ) / (Fintype.card G : ℝ) := by
          rw [← Finset.sum_div]
    _ = (∑ y : G, f y * ∑ x : G, g (x - y)) / (Fintype.card G : ℝ) / (Fintype.card G : ℝ) := by
          congr 2
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => by rw [Finset.mul_sum]
    _ = (∑ y : G, f y * ∑ z : G, g z) / (Fintype.card G : ℝ) / (Fintype.card G : ℝ) := by
          simp_rw [hshift]
    _ = ((∑ y : G, f y) / (Fintype.card G : ℝ)) * ((∑ z : G, g z) / (Fintype.card G : ℝ)) := by
          rw [← Finset.sum_mul]; ring

/-- Expectation of `dconvG f g` equals `expG f * expG g`. -/
theorem expG_dconvG [AddCommGroup G] (f g : G → ℝ) : expG (dconvG f g) = expG f * expG g := by
  have heq : dconvG f g = convG (fun z => f (-z)) g := by
    funext x
    simp only [dconvG, convG, expG]
    congr 1
    refine Fintype.sum_equiv (Equiv.neg G) _ _ fun y => ?_
    simp [sub_eq_add_neg, add_comm]
  rw [heq, expG_convG]
  congr 1
  simp only [expG]
  congr 1
  exact Fintype.sum_equiv (Equiv.neg G) _ _ fun _ => rfl

/-- Over an elementary `2`-group (every `x + x = 0`), `dconvG = convG` identically. -/
theorem dconvG_eq_convG_of_two_torsion [AddCommGroup G] (htor : ∀ x : G, x + x = 0) (f g : G → ℝ) :
    dconvG f g = convG f g := by
  funext x
  simp only [dconvG, convG, expG]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  have hy : -y = y := neg_eq_iff_add_eq_zero.mpr (htor y)
  have hxy : y + x = x - y := by rw [sub_eq_add_neg, hy, add_comm]
  rw [hxy]

/-- Centered convolution identity: `(1_A - α) * (1_B - β) = (1_A * 1_B) - α β`. -/
theorem convG_centeredInd [AddCommGroup G] [DecidableEq G] [Nonempty G] (A B : Finset G) (x : G) :
    convG (centeredInd A) (centeredInd B) x =
      convG (indG A) (indG B) x - densG A * densG B := by
  simp only [convG, centeredInd]
  have hlin : (fun y => (indG A y - densG A) * (indG B (x - y) - densG B)) =
      (fun y => indG A y * indG B (x - y) - densG A * indG B (x - y) -
        densG B * indG A y + densG A * densG B) := by
    funext y; ring
  rw [hlin, expG_add, expG_sub, expG_sub, expG_const_mul, expG_const_mul, expG_const]
  have hB : expG (fun y => indG B (x - y)) = densG B := by
    rw [← expG_indG B]
    simp only [expG]
    congr 1
    exact Fintype.sum_equiv (Equiv.subLeft x) _ _ fun _ => rfl
  rw [hB, expG_indG]
  ring

/-- Centered difference-convolution identity: `(1_A - α) *̃ (1_B - β) = (1_A *̃ 1_B) - α β`. -/
theorem dconvG_centeredInd [AddCommGroup G] [DecidableEq G] [Nonempty G] (A B : Finset G) (x : G) :
    dconvG (centeredInd A) (centeredInd B) x =
      dconvG (indG A) (indG B) x - densG A * densG B := by
  simp only [dconvG, centeredInd]
  have hlin : (fun y => (indG A y - densG A) * (indG B (y + x) - densG B)) =
      (fun y => indG A y * indG B (y + x) - densG A * indG B (y + x) -
        densG B * indG A y + densG A * densG B) := by
    funext y; ring
  rw [hlin, expG_add, expG_sub, expG_sub, expG_const_mul, expG_const_mul, expG_const]
  have hB : expG (fun y => indG B (y + x)) = densG B := by
    rw [← expG_indG B]
    simp only [expG]
    congr 1
    exact Fintype.sum_equiv (Equiv.addRight x) _ _ fun _ => rfl
  rw [hB, expG_indG]
  ring

/-- Nonnegativity of `lpNormPow f p`. -/
theorem lpNormPow_nonneg (f : G → ℝ) (p : ℕ) : 0 ≤ lpNormPow f p :=
  expG_nonneg fun _ => pow_nonneg (abs_nonneg _) p

/-- Nonnegativity of `lpNorm f p`. -/
theorem lpNorm_nonneg (f : G → ℝ) (p : ℕ) : 0 ≤ lpNorm f p :=
  Real.rpow_nonneg (lpNormPow_nonneg f p) _

/-- `lpNorm f p ^ p = lpNormPow f p` for `1 ≤ p`. -/
theorem lpNorm_pow_eq (f : G → ℝ) {p : ℕ} (hp : 1 ≤ p) :
    lpNorm f p ^ p = lpNormPow f p := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [lpNorm, ← Real.rpow_natCast, ← Real.rpow_mul (lpNormPow_nonneg f p),
    one_div_mul_cancel hp_pos.ne', Real.rpow_one]

/-- Jensen / power-mean monotonicity of `lpNorm`: for `1 ≤ p ≤ q`, `‖f‖_p ≤ ‖f‖_q`. -/
theorem lpNorm_mono [Nonempty G] (f : G → ℝ) {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q) :
    lpNorm f p ≤ lpNorm f q := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpq_r : (p : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hpq
  have hN_pos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hw : ∀ x ∈ (Finset.univ : Finset G), 0 ≤ (1 : ℝ) / (Fintype.card G : ℝ) :=
    fun _ _ => by positivity
  have hw1 : ∑ _x ∈ (Finset.univ : Finset G), (1 : ℝ) / (Fintype.card G : ℝ) = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul, hN_pos.ne']
  have hr := Real.rpow_arith_mean_le_arith_mean_rpow (Finset.univ : Finset G)
    (fun _ => 1 / (Fintype.card G : ℝ)) (fun x => |f x| ^ (p : ℝ)) hw hw1
    (fun x _ => Real.rpow_nonneg (abs_nonneg _) _) (div_le_div_of_nonneg_right hpq_r hp_pos.le |>.trans' (by
      rw [div_self hp_pos.ne']))
  have hexp : ∀ x : G, (|f x| ^ (p : ℝ)) ^ ((q : ℝ) / (p : ℝ)) = |f x| ^ (q : ℝ) := by
    intro x
    rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hp_pos.ne']
  simp_rw [hexp] at hr
  have hsum_p : ∑ x : G, (1 : ℝ) / (Fintype.card G : ℝ) * |f x| ^ (p : ℝ) = lpNormPow f p := by
    simp only [lpNormPow, expG, ← Finset.mul_sum]
    rw [one_div_mul_eq_div]
    congr 1
    refine Finset.sum_congr rfl fun x _ => Real.rpow_natCast |f x| p
  have hsum_q : ∑ x : G, (1 : ℝ) / (Fintype.card G : ℝ) * |f x| ^ (q : ℝ) = lpNormPow f q := by
    simp only [lpNormPow, expG, ← Finset.mul_sum]
    rw [one_div_mul_eq_div]
    congr 1
    refine Finset.sum_congr rfl fun x _ => Real.rpow_natCast |f x| q
  rw [hsum_p, hsum_q] at hr
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (lpNormPow_nonneg f p) _) hr (one_div_nonneg.mpr hq_pos.le)
  rw [← Real.rpow_mul (lpNormPow_nonneg f p)] at hpow
  have hmul1 : (q : ℝ) / (p : ℝ) * (1 / (q : ℝ)) = 1 / (p : ℝ) := by field_simp
  rw [hmul1] at hpow
  simpa [lpNorm, one_div] using hpow

/-- **Unconditional Moment Lower Bound (`conv_moment_ge_density_sq_pow`):**
For any `A ⊆ G` and `p ≥ 1`, `expG (fun x => (convG (indG A) (indG A) x) ^ p) ≥ (densG A) ^ (2 * p)`,
equivalently `∑ x, (1_A * 1_A)(x)^p ≥ |G| · α^{2p}` and `‖1_A * 1_A‖_p ≥ α^2`. -/
theorem conv_moment_ge_density_sq_pow [AddCommGroup G] [DecidableEq G] [Nonempty G]
    (A : Finset G) {p : ℕ} (hp : 1 ≤ p) :
    (densG A) ^ (2 * p) ≤ expG (fun x => (convG (indG A) (indG A) x) ^ p) ∧
      (Fintype.card G : ℝ) * (densG A) ^ (2 * p) ≤
        ∑ x : G, (convG (indG A) (indG A) x) ^ p ∧
      (densG A) ^ 2 ≤ lpNorm (convG (indG A) (indG A)) p := by
  have hN_pos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hw : ∀ x ∈ (Finset.univ : Finset G), 0 ≤ (1 : ℝ) / (Fintype.card G : ℝ) :=
    fun _ _ => by positivity
  have hw1 : ∑ _x ∈ (Finset.univ : Finset G), (1 : ℝ) / (Fintype.card G : ℝ) = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul, hN_pos.ne']
  have hj := Real.pow_arith_mean_le_arith_mean_pow (Finset.univ : Finset G)
    (fun _ => 1 / (Fintype.card G : ℝ)) (fun x => convG (indG A) (indG A) x) hw hw1
    (fun x _ => convG_nonneg (indG_nonneg A) (indG_nonneg A) x) p
  have hlhs : ∑ x : G, (1 : ℝ) / (Fintype.card G : ℝ) * convG (indG A) (indG A) x =
      (densG A) ^ 2 := by
    rw [← Finset.mul_sum, one_div_mul_eq_div]
    change expG (convG (indG A) (indG A)) = (densG A) ^ 2
    rw [expG_convG, expG_indG, sq]
  have hrhs : ∑ x : G, (1 : ℝ) / (Fintype.card G : ℝ) * (convG (indG A) (indG A) x) ^ p =
      expG (fun x => (convG (indG A) (indG A) x) ^ p) := by
    rw [← Finset.mul_sum, one_div_mul_eq_div]; rfl
  rw [hlhs, hrhs, ← pow_mul] at hj
  have hsum : (Fintype.card G : ℝ) * (densG A) ^ (2 * p) ≤
      ∑ x : G, (convG (indG A) (indG A) x) ^ p := by
    have := mul_le_mul_of_nonneg_left hj hN_pos.le
    simpa [expG, mul_div_cancel₀ _ hN_pos.ne'] using this
  have hnorm : (densG A) ^ 2 ≤ lpNorm (convG (indG A) (indG A)) p := by
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
    have habs : lpNormPow (convG (indG A) (indG A)) p =
        expG (fun x => (convG (indG A) (indG A) x) ^ p) := by
      simp only [lpNormPow]
      congr 1
      funext x
      rw [abs_of_nonneg (convG_nonneg (indG_nonneg A) (indG_nonneg A) x)]
    have hpow : ((densG A) ^ 2) ^ p ≤ lpNormPow (convG (indG A) (indG A)) p := by
      rw [habs, ← pow_mul]
      exact hj
    have hr := Real.rpow_le_rpow (pow_nonneg (pow_nonneg (div_nonneg (Nat.cast_nonneg _)
      (Nat.cast_nonneg _)) 2) p) hpow (one_div_nonneg.mpr hp_pos.le)
    rw [← Real.rpow_natCast _ p,
      ← Real.rpow_mul (pow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) 2),
      mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hr
    exact hr
  exact ⟨hj, hsum, hnorm⟩

end GroupNorms

/-! ## Section 2: Spectral Positivity, Hölder Positivity, and Binomial `L^p` Unbalancing -/

section SpectralPositivity

variable {G : Type} [Fintype G]

/- Auxiliary `m`-tuple correlation kernel `Φ(s) = 𝔼_{u ∈ G} ∏_{j} g(u + s_j)`. -/
private noncomputable def tupleAvg [AddCommGroup G] (g : G → ℝ) (m : ℕ) (s : Fin m → G) : ℝ :=
  expG (fun u => ∏ j : Fin m, g (u + s j))

/-- Exact square representation of the `m`-th moment of `dconvG g g`:
`𝔼_{x ∈ G} (dconvG g g x)^m = 𝔼_{s : Fin m → G} (𝔼_{u ∈ G} ∏_j g(u + s_j))²`. -/
theorem expG_dconvG_pow_eq_sq [AddCommGroup G] [Nonempty G] (g : G → ℝ) (m : ℕ) :
    expG (fun x => (dconvG g g x) ^ m) =
      (∑ s : Fin m → G, (tupleAvg g m s) ^ 2) / (Fintype.card (Fin m → G) : ℝ) := by
  have hN : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hNm : (Fintype.card (Fin m → G) : ℝ) = (Fintype.card G : ℝ) ^ m := by
    simp
  have hexp_pow : ∀ x : G, (dconvG g g x) ^ m =
      (∑ y : Fin m → G, ∏ j : Fin m, g (y j) * g (y j + x)) / (Fintype.card G : ℝ) ^ m := by
    intro x
    simp only [dconvG, expG, div_pow, Fintype.sum_pow]
  have hlhs : expG (fun x => (dconvG g g x) ^ m) =
      (∑ x : G, ∑ y : Fin m → G, ∏ j : Fin m, g (y j) * g (y j + x)) /
        (Fintype.card G : ℝ) ^ (m + 1) := by
    simp only [expG, hexp_pow, ← Finset.sum_div, div_div, ← pow_succ]
  have hprod_split : ∀ (x : G) (y : Fin m → G),
      (∏ j : Fin m, g (y j) * g (y j + x)) = (∏ j : Fin m, g (y j)) * (∏ j : Fin m, g (y j + x)) :=
    fun _ _ => Finset.prod_mul_distrib
  have hrhs_expand : (∑ s : Fin m → G, (tupleAvg g m s) ^ 2) / (Fintype.card (Fin m → G) : ℝ) =
      (∑ s : Fin m → G, ∑ u : G, ∑ v : G,
        (∏ j : Fin m, g (u + s j)) * (∏ j : Fin m, g (v + s j))) /
        (Fintype.card G : ℝ) ^ (m + 2) := by
    simp only [tupleAvg, expG, sq, div_mul_div_comm, Fintype.sum_mul_sum, ← Finset.sum_div,
      div_div, hNm]
    congr 1
    ring
  rw [hlhs, hrhs_expand]
  let φ : (Fin m → G) × G × G → G × (Fin m → G) × G :=
    fun ⟨s, u, v⟩ => (v - u, (fun j => u + s j), u)
  let ψ : G × (Fin m → G) × G → (Fin m → G) × G × G :=
    fun ⟨x, y, u⟩ => ((fun j => y j - u), u, u + x)
  have hbij : (∑ p : (Fin m → G) × G × G,
      (∏ j : Fin m, g (p.2.1 + p.1 j)) * (∏ j : Fin m, g (p.2.2 + p.1 j))) =
      ∑ q : G × (Fin m → G) × G, (∏ j : Fin m, g (q.2.1 j)) * (∏ j : Fin m, g (q.2.1 j + q.1)) := by
    refine Fintype.sum_equiv
      { toFun := φ
        invFun := ψ
        left_inv := fun ⟨s, u, v⟩ => by
          ext <;> simp [φ, ψ]
        right_inv := fun ⟨x, y, u⟩ => by
          ext <;> simp [φ, ψ] } _ _ fun ⟨s, u, v⟩ => ?_
    dsimp only [Equiv.coe_fn_mk, φ]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    abel_nf
  have hsum_eq : (∑ s : Fin m → G, ∑ u : G, ∑ v : G,
        (∏ j : Fin m, g (u + s j)) * (∏ j : Fin m, g (v + s j))) =
      (Fintype.card G : ℝ) * ∑ x : G, ∑ y : Fin m → G,
        ∏ j : Fin m, g (y j) * g (y j + x) := by
    have h1 : (∑ s : Fin m → G, ∑ u : G, ∑ v : G,
        (∏ j : Fin m, g (u + s j)) * (∏ j : Fin m, g (v + s j))) =
        ∑ p : (Fin m → G) × G × G,
          (∏ j : Fin m, g (p.2.1 + p.1 j)) * (∏ j : Fin m, g (p.2.2 + p.1 j)) := by
      simp only [Fintype.sum_prod_type]
    have h2 : ∑ q : G × (Fin m → G) × G,
          (∏ j : Fin m, g (q.2.1 j)) * (∏ j : Fin m, g (q.2.1 j + q.1)) =
        (Fintype.card G : ℝ) * ∑ x : G, ∑ y : Fin m → G,
          ∏ j : Fin m, g (y j) * g (y j + x) := by
      simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        hprod_split]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
    exact h1.trans (hbij.trans h2)
  rw [hsum_eq, pow_succ' (Fintype.card G : ℝ) (m + 1), mul_div_mul_left _ _ hN]

/-- **Spectral Positivity (`expG_dconvG_pow_nonneg`):**
For every finite abelian group `G`, every `g : G → ℝ`, and every `m : ℕ`,
`0 ≤ expG (fun x => (dconvG g g x) ^ m)`. -/
theorem expG_dconvG_pow_nonneg [AddCommGroup G] [Nonempty G] (g : G → ℝ) (m : ℕ) :
    0 ≤ expG (fun x => (dconvG g g x) ^ m) := by
  rw [expG_dconvG_pow_eq_sq]
  exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

/-- Exact bilinear `tupleAvg` representation of `convG g g` moments. -/
private theorem expG_convG_pow_eq [AddCommGroup G] [Nonempty G] (g : G → ℝ) (m : ℕ) :
    expG (fun x => (convG g g x) ^ m) =
      (∑ s : Fin m → G, tupleAvg g m s * tupleAvg g m (-s)) /
        (Fintype.card (Fin m → G) : ℝ) := by
  have hN : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hNm : (Fintype.card (Fin m → G) : ℝ) = (Fintype.card G : ℝ) ^ m := by
    simp
  have hexp_pow : ∀ x : G, (convG g g x) ^ m =
      (∑ y : Fin m → G, ∏ j : Fin m, g (y j) * g (x - y j)) / (Fintype.card G : ℝ) ^ m := by
    intro x
    simp only [convG, expG, div_pow, Fintype.sum_pow]
  have hlhs : expG (fun x => (convG g g x) ^ m) =
      (∑ x : G, ∑ y : Fin m → G, ∏ j : Fin m, g (y j) * g (x - y j)) /
        (Fintype.card G : ℝ) ^ (m + 1) := by
    simp only [expG, hexp_pow, ← Finset.sum_div, div_div, ← pow_succ]
  have hrhs_expand : (∑ s : Fin m → G, tupleAvg g m s * tupleAvg g m (-s)) /
        (Fintype.card (Fin m → G) : ℝ) =
      (∑ s : Fin m → G, ∑ u : G, ∑ v : G,
        (∏ j : Fin m, g (u + s j)) * (∏ j : Fin m, g (v + (-s j)))) /
        (Fintype.card G : ℝ) ^ (m + 2) := by
    simp only [tupleAvg, expG, div_mul_div_comm, Fintype.sum_mul_sum, ← Finset.sum_div,
      div_div, hNm, Pi.neg_apply]
    congr 1
    ring
  rw [hlhs, hrhs_expand]
  let φ : (Fin m → G) × G × G → G × (Fin m → G) × G :=
    fun ⟨s, u, v⟩ => (u + v, (fun j => u + s j), u)
  let ψ : G × (Fin m → G) × G → (Fin m → G) × G × G :=
    fun ⟨x, y, u⟩ => ((fun j => y j - u), u, x - u)
  have hbij : (∑ p : (Fin m → G) × G × G,
      (∏ j : Fin m, g (p.2.1 + p.1 j)) * (∏ j : Fin m, g (p.2.2 + (-p.1 j)))) =
      ∑ q : G × (Fin m → G) × G, (∏ j : Fin m, g (q.2.1 j)) * (∏ j : Fin m, g (q.1 - q.2.1 j)) := by
    refine Fintype.sum_equiv
      { toFun := φ
        invFun := ψ
        left_inv := fun ⟨s, u, v⟩ => by
          ext <;> simp [φ, ψ]
        right_inv := fun ⟨x, y, u⟩ => by
          ext <;> simp [φ, ψ] } _ _ fun ⟨s, u, v⟩ => ?_
    dsimp only [Equiv.coe_fn_mk, φ]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    abel_nf
  have hsum_eq : (∑ s : Fin m → G, ∑ u : G, ∑ v : G,
        (∏ j : Fin m, g (u + s j)) * (∏ j : Fin m, g (v + (-s j)))) =
      (Fintype.card G : ℝ) * ∑ x : G, ∑ y : Fin m → G,
        ∏ j : Fin m, g (y j) * g (x - y j) := by
    have h1 : (∑ s : Fin m → G, ∑ u : G, ∑ v : G,
        (∏ j : Fin m, g (u + s j)) * (∏ j : Fin m, g (v + (-s j)))) =
        ∑ p : (Fin m → G) × G × G,
          (∏ j : Fin m, g (p.2.1 + p.1 j)) * (∏ j : Fin m, g (p.2.2 + (-p.1 j))) := by
      simp only [Fintype.sum_prod_type]
    have h2 : ∑ q : G × (Fin m → G) × G,
          (∏ j : Fin m, g (q.2.1 j)) * (∏ j : Fin m, g (q.1 - q.2.1 j)) =
        (Fintype.card G : ℝ) * ∑ x : G, ∑ y : Fin m → G,
          ∏ j : Fin m, g (y j) * g (x - y j) := by
      simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Finset.prod_mul_distrib]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
    exact h1.trans (hbij.trans h2)
  rw [hsum_eq, pow_succ' (Fintype.card G : ℝ) (m + 1), mul_div_mul_left _ _ hN]

/-- **Convolution Moments Dominated by Difference-Convolution Moments:**
For every `G`, `g : G → ℝ`, and `m : ℕ`,
`expG (fun x => (convG g g x) ^ m) ≤ expG (fun x => (dconvG g g x) ^ m)`. -/
theorem expG_convG_pow_le_dconvG_pow [AddCommGroup G] [Nonempty G] (g : G → ℝ) (m : ℕ) :
    expG (fun x => (convG g g x) ^ m) ≤ expG (fun x => (dconvG g g x) ^ m) := by
  rw [expG_convG_pow_eq, expG_dconvG_pow_eq_sq]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hneg : (∑ s : Fin m → G, (tupleAvg g m (-s)) ^ 2) =
      ∑ s : Fin m → G, (tupleAvg g m s) ^ 2 :=
    Fintype.sum_equiv (Equiv.neg (Fin m → G)) _ _ fun _ => rfl
  have h2 : 2 * ∑ s : Fin m → G, tupleAvg g m s * tupleAvg g m (-s) ≤
      ∑ s : Fin m → G, ((tupleAvg g m s) ^ 2 + (tupleAvg g m (-s)) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    nlinarith [sq_nonneg (tupleAvg g m s - tupleAvg g m (-s))]
  rw [Finset.sum_add_distrib, hneg] at h2
  linarith

/-- Finite-group Hölder inequality against a subset indicator:
`expG (fun x => f x * indG C x) ≤ lpNorm f p * (densG C) ^ (1 - 1 / (p : ℝ))` for `p ≥ 2`. -/
theorem holder_expG_le_lpNorm_mul_dens [DecidableEq G] [Nonempty G] (f : G → ℝ) (C : Finset G)
    {p : ℕ} (hp : 2 ≤ p) :
    |expG (fun x => f x * indG C x)| ≤ lpNorm f p * (densG C) ^ (1 - 1 / (p : ℝ)) := by
  have hp_r : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  let q : ℝ := (p : ℝ) / ((p : ℝ) - 1)
  have hconj : Real.HolderConjugate (p : ℝ) q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp_r, ?_⟩
    simp only [q]
    field_simp
    ring
  have hN_pos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg (Finset.univ : Finset G)
    (f := fun x => |f x|) (g := fun x => indG C x) hconj
    (fun _ _ => abs_nonneg _) (fun x _ => indG_nonneg C x)
  have htri : |∑ x : G, f x * indG C x| ≤ ∑ x : G, |f x| * indG C x := by
    calc
      |∑ x : G, f x * indG C x| ≤ ∑ x : G, |f x * indG C x| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ x : G, |f x| * indG C x := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [abs_mul, abs_of_nonneg (indG_nonneg C x)]
  have hbound := htri.trans hholder
  have hq_inv : 1 / q = 1 - 1 / (p : ℝ) := by simp only [q]; field_simp
  have hq_nonneg : 0 ≤ q := le_of_lt hconj.symm.pos
  have hsum_ind : ∑ x : G, (indG C x) ^ q = (C.card : ℝ) := by
    have hpt : ∀ x : G, (indG C x) ^ q = indG C x := fun x => by
      unfold indG
      split_ifs
      · exact Real.one_rpow q
      · exact Real.zero_rpow hconj.symm.ne_zero
    simp_rw [hpt, indG]
    simp
  have hsum_f : (∑ x : G, |f x| ^ (p : ℝ)) = (Fintype.card G : ℝ) * lpNormPow f p := by
    simp only [lpNormPow, expG]
    rw [mul_div_cancel₀ _ hN_pos.ne']
    refine Finset.sum_congr rfl fun x _ => Real.rpow_natCast |f x| p
  rw [hsum_f, hsum_ind, hq_inv] at hbound
  have hdiv := div_le_div_of_nonneg_right hbound hN_pos.le
  have hsplit : (Fintype.card G : ℝ) ^ (1 / (p : ℝ)) * (Fintype.card G : ℝ) ^ (1 - 1 / (p : ℝ)) =
      (Fintype.card G : ℝ) := by
    rw [← Real.rpow_add hN_pos, add_sub_cancel, Real.rpow_one]
  calc
    |expG (fun x => f x * indG C x)| = |∑ x : G, f x * indG C x| / (Fintype.card G : ℝ) := by
      rw [expG, abs_div, abs_of_pos hN_pos]
    _ ≤ ((Fintype.card G : ℝ) * lpNormPow f p) ^ (1 / (p : ℝ)) *
          (C.card : ℝ) ^ (1 - 1 / (p : ℝ)) / (Fintype.card G : ℝ) := hdiv
    _ = lpNorm f p * (densG C) ^ (1 - 1 / (p : ℝ)) := by
      rw [Real.mul_rpow hN_pos.le (lpNormPow_nonneg f p), lpNorm, densG,
        Real.div_rpow (Nat.cast_nonneg _) hN_pos.le]
      have h2 : (Fintype.card G : ℝ) ^ (1 - 1 / (p : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hN_pos _).ne'
      have hden : (Fintype.card G : ℝ) ^ (1 / (p : ℝ)) * (Fintype.card G : ℝ) ^ (1 - 1 / (p : ℝ)) /
          (Fintype.card G : ℝ) = 1 := by rw [hsplit, div_self hN_pos.ne']
      calc
        (Fintype.card G : ℝ) ^ (1 / (p : ℝ)) * lpNormPow f p ^ (1 / (p : ℝ)) *
            (C.card : ℝ) ^ (1 - 1 / (p : ℝ)) / (Fintype.card G : ℝ)
          = lpNormPow f p ^ (1 / (p : ℝ)) *
              ((C.card : ℝ) ^ (1 - 1 / (p : ℝ)) / (Fintype.card G : ℝ) ^ (1 - 1 / (p : ℝ))) *
              ((Fintype.card G : ℝ) ^ (1 / (p : ℝ)) * (Fintype.card G : ℝ) ^ (1 - 1 / (p : ℝ)) /
                (Fintype.card G : ℝ)) := by field_simp
        _ = lpNormPow f p ^ (1 / (p : ℝ)) *
              ((C.card : ℝ) ^ (1 - 1 / (p : ℝ)) / (Fintype.card G : ℝ) ^ (1 - 1 / (p : ℝ))) := by
          rw [hden, mul_one]

/-- **Hölder-Positivity `L^p` Boost:**
If `expG (convG (indG A) (indG B) * indG C) ≥ (1 + ε) α β γ` with `0 < ε ≤ 1`, `γ > 0`, and
`p ≥ 2` satisfying `1 - ε / 4 ≤ γ ^ (1 / p)` (i.e. `p = Θ(log(1/γ) / ε)`), then
`lpNorm (convG (indG A) (indG B)) p ≥ (1 + ε / 4) α β`. -/
theorem holder_positivity_lp_boost [AddCommGroup G] [DecidableEq G] [Nonempty G]
    (A B C : Finset G) {ε : ℝ}
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1) (hC_pos : 0 < densG C) {p : ℕ} (hp : 2 ≤ p)
    (hp_log : 1 - ε / 4 ≤ (densG C) ^ (1 / (p : ℝ)))
    (hcorr : (1 + ε) * densG A * densG B * densG C ≤
      expG (fun x => convG (indG A) (indG B) x * indG C x)) :
    (1 + ε / 4) * densG A * densG B ≤ lpNorm (convG (indG A) (indG B)) p := by
  let g := convG (indG A) (indG B)
  have hg_nn : ∀ x, 0 ≤ g x := fun x => convG_nonneg (indG_nonneg A) (indG_nonneg B) x
  have hhol := holder_expG_le_lpNorm_mul_dens g C hp
  have hexp_nn : 0 ≤ expG (fun x => g x * indG C x) :=
    expG_nonneg fun x => mul_nonneg (hg_nn x) (indG_nonneg C x)
  rw [abs_of_nonneg hexp_nn] at hhol
  have hγ_split : (densG C) ^ (1 - 1 / (p : ℝ)) * (densG C) ^ (1 / (p : ℝ)) = densG C := by
    rw [← Real.rpow_add hC_pos, sub_add_cancel, Real.rpow_one]
  have hγ_pos : 0 < (densG C) ^ (1 - 1 / (p : ℝ)) := Real.rpow_pos_of_pos hC_pos _
  have h1 : (1 + ε) * densG A * densG B * densG C ≤
      lpNorm g p * (densG C) ^ (1 - 1 / (p : ℝ)) := hcorr.trans hhol
  have h2 : (1 + ε) * densG A * densG B * (densG C) ^ (1 / (p : ℝ)) *
      (densG C) ^ (1 - 1 / (p : ℝ)) ≤ lpNorm g p * (densG C) ^ (1 - 1 / (p : ℝ)) := by
    calc
      (1 + ε) * densG A * densG B * (densG C) ^ (1 / (p : ℝ)) * (densG C) ^ (1 - 1 / (p : ℝ))
        = (1 + ε) * densG A * densG B *
            ((densG C) ^ (1 - 1 / (p : ℝ)) * (densG C) ^ (1 / (p : ℝ))) := by ring
      _ = (1 + ε) * densG A * densG B * densG C := by rw [hγ_split]
      _ ≤ lpNorm g p * (densG C) ^ (1 - 1 / (p : ℝ)) := h1
  have h3 : (1 + ε) * densG A * densG B * (densG C) ^ (1 / (p : ℝ)) ≤ lpNorm g p :=
    le_of_mul_le_mul_right h2 hγ_pos
  have hαβ_nn : 0 ≤ densG A * densG B := mul_nonneg (densG_bounds A).1 (densG_bounds B).1
  have hprod_lb : (1 + ε / 4) ≤ (1 + ε) * (1 - ε / 4) := by nlinarith
  calc
    (1 + ε / 4) * densG A * densG B = (1 + ε / 4) * (densG A * densG B) := by ring
    _ ≤ ((1 + ε) * (1 - ε / 4)) * (densG A * densG B) :=
      mul_le_mul_of_nonneg_right hprod_lb hαβ_nn
    _ ≤ ((1 + ε) * (densG C) ^ (1 / (p : ℝ))) * (densG A * densG B) := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp_log (by linarith)) hαβ_nn
    _ = (1 + ε) * densG A * densG B * (densG C) ^ (1 / (p : ℝ)) := by ring
    _ ≤ lpNorm g p := h3

/-- Elementary binomial lower bound `(t * q).choose q ≥ t ^ q`. -/
theorem nat_choose_mul_ge_pow (t q : ℕ) (ht : 1 ≤ t) :
    t ^ q ≤ (t * q).choose q := by
  induction q with
  | zero => simp
  | succ q ih =>
      have hmul : (q + 1) * (t * (q + 1)).choose (q + 1) =
          (t * (q + 1)) * (t * q + t - 1).choose q := by
        have h := Nat.add_one_mul_choose_eq (t * q + t - 1) q
        have hpos : 1 ≤ t * (q + 1) := Nat.mul_pos ht (Nat.succ_pos q)
        have heq1 : t * q + t - 1 + 1 = t * (q + 1) := by
          have : t * (q + 1) = t * q + t := Nat.mul_succ t q
          omega
        rw [heq1] at h
        linarith
      have hmono : (t * q).choose q ≤ (t * q + t - 1).choose q :=
        Nat.choose_le_choose q (by omega)
      have hstep : (q + 1) * t ^ (q + 1) ≤ (q + 1) * (t * (q + 1)).choose (q + 1) := by
        calc
          (q + 1) * t ^ (q + 1) = t * (q + 1) * t ^ q := by ring
          _ ≤ t * (q + 1) * (t * q).choose q := Nat.mul_le_mul_left _ ih
          _ ≤ t * (q + 1) * (t * q + t - 1).choose q := Nat.mul_le_mul_left _ hmono
          _ = (q + 1) * (t * (q + 1)).choose (q + 1) := hmul.symm
      exact Nat.le_of_mul_le_mul_left hstep (Nat.succ_pos q)

/-- **Binomial Spectral-Positivity `L^p` Unbalancing (`binomial_spectral_positivity_lp_lower`):**
If `X = 1 + Y` is nonnegative and `expG (Y^j) ≥ 0` for all `j : ℕ`, then for any even `q = 2 * r`
(`r ≥ 1`) and `t ≥ 1`, `‖X‖_{t q} ≥ (t · ‖Y‖_q)^{1/t}`. -/
theorem binomial_spectral_positivity_lp_lower [Nonempty G] (X Y : G → ℝ)
    (hX_nn : ∀ x, 0 ≤ X x) (hXY : ∀ x, X x = 1 + Y x)
    (hpos_mom : ∀ j : ℕ, 0 ≤ expG (fun x => Y x ^ j))
    {r t : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) :
    ((t : ℝ) * lpNorm Y (2 * r)) ^ (1 / (t : ℝ)) ≤ lpNorm X (t * (2 * r)) := by
  let q := 2 * r
  let m := t * q
  have hq_pos : 1 ≤ q := by omega
  have hm_pos : 1 ≤ m := Nat.mul_pos ht hq_pos
  have hq_le_m : q ≤ m := Nat.le_mul_of_pos_left q ht
  have hexp_bin : expG (fun x => X x ^ m) =
      ∑ j ∈ Finset.range (m + 1), ((m.choose j : ℕ) : ℝ) * expG (fun x => Y x ^ j) := by
    have hpt : ∀ x : G, X x ^ m =
        ∑ j ∈ Finset.range (m + 1), Y x ^ j * 1 ^ (m - j) * ((m.choose j : ℕ) : ℝ) := fun x => by
      rw [hXY x, add_comm, add_pow]
    simp only [one_pow, mul_one] at hpt
    simp only [expG]
    have hsum_pt : (∑ x : G, X x ^ m) =
        ∑ j ∈ Finset.range (m + 1), ((m.choose j : ℕ) : ℝ) * ∑ x : G, Y x ^ j := by
      calc
        ∑ x : G, X x ^ m = ∑ x : G, ∑ j ∈ Finset.range (m + 1),
            Y x ^ j * ((m.choose j : ℕ) : ℝ) := Finset.sum_congr rfl fun x _ => hpt x
        _ = ∑ j ∈ Finset.range (m + 1), ∑ x : G, Y x ^ j * ((m.choose j : ℕ) : ℝ) :=
          Finset.sum_comm
        _ = ∑ j ∈ Finset.range (m + 1), ((m.choose j : ℕ) : ℝ) * ∑ x : G, Y x ^ j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_mul]
          ring
    rw [hsum_pt, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hsingle : ((m.choose q : ℕ) : ℝ) * expG (fun x => Y x ^ q) ≤ expG (fun x => X x ^ m) := by
    rw [hexp_bin]
    exact Finset.single_le_sum (fun j _ => mul_nonneg (Nat.cast_nonneg _) (hpos_mom j))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hq_le_m))
  have hY_even : expG (fun x => Y x ^ q) = lpNormPow Y q := by
    simp only [lpNormPow, q]
    congr 1
    funext x
    rw [pow_mul, pow_mul, sq_abs]
  have hX_abs : expG (fun x => X x ^ m) = lpNormPow X m := by
    simp only [lpNormPow]
    congr 1
    funext x
    rw [abs_of_nonneg (hX_nn x)]
  have hchoose : (t : ℝ) ^ q ≤ ((m.choose q : ℕ) : ℝ) := by
    exact_mod_cast nat_choose_mul_ge_pow t q ht
  have hpow_lb : ((t : ℝ) * lpNorm Y q) ^ q ≤ lpNormPow X m := by
    calc
      ((t : ℝ) * lpNorm Y q) ^ q = (t : ℝ) ^ q * (lpNorm Y q) ^ q := mul_pow _ _ _
      _ = (t : ℝ) ^ q * lpNormPow Y q := by rw [lpNorm_pow_eq Y hq_pos]
      _ ≤ ((m.choose q : ℕ) : ℝ) * expG (fun x => Y x ^ q) := by
        rw [hY_even]
        exact mul_le_mul_of_nonneg_right hchoose (lpNormPow_nonneg Y q)
      _ ≤ lpNormPow X m := hX_abs ▸ hsingle
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_pos_r : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hprod_nn : 0 ≤ (t : ℝ) * lpNorm Y q := mul_nonneg (Nat.cast_nonneg _) (lpNorm_nonneg Y q)
  have hrpow := Real.rpow_le_rpow (pow_nonneg hprod_nn q) hpow_lb (one_div_nonneg.mpr hm_pos_r.le)
  have hleft : (((t : ℝ) * lpNorm Y q) ^ q) ^ (1 / (m : ℝ)) =
      ((t : ℝ) * lpNorm Y q) ^ (1 / (t : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hprod_nn]
    congr 1
    simp only [m]
    push_cast
    field_simp
  rw [hleft] at hrpow
  exact hrpow

/-- **Spectral-Positivity Deficit-to-`L^p` Unbalancing (`spectral_positivity_lp_unbalance`):**
Suppose `A ⊆ G` has density `α > 0`, `C ⊆ G` has density `γ > 0`, and `1_A * 1_A` exhibits a
multiplicative deficit `≤ (1 - ε) α² γ` on `C` (`0 < ε ≤ 1`). Then for any even `q = 2 * r` (`r ≥ 1`)
with `γ^{1/q} ≥ 1/2` and `t = ⌈4 / ε⌉`:
1. `‖dconvG (1_A - α) (1_A - α)‖_q ≥ (ε / 2) α²` (via Hölder + `conv ≤ dconv`), and
2. `‖dconvG 1_A 1_A‖_{t q} ≥ (1 + (log 2 / 6) ε) α²` (with `t * q = Θ(log(1/γ) / ε)`).
In `𝔽_2^n`, `dconvG = convG` so this gives `‖1_A * 1_A‖_{t q} ≥ (1 + c ε) α²` directly. -/
theorem spectral_positivity_lp_unbalance [AddCommGroup G] [DecidableEq G] [Nonempty G]
    (A C : Finset G) {ε : ℝ}
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1) (hA_pos : 0 < densG A) (hC_pos : 0 < densG C)
    {r : ℕ} (hr : 1 ≤ r) (hγ_q : (1 / 2 : ℝ) ≤ (densG C) ^ (1 / ((2 * r : ℕ) : ℝ)))
    (hdef : expG (fun x => convG (indG A) (indG A) x * indG C x) ≤
      (1 - ε) * (densG A) ^ 2 * densG C) :
    let q := 2 * r
    let t := Nat.ceil (4 / ε)
    (ε / 2) * (densG A) ^ 2 ≤ lpNorm (dconvG (centeredInd A) (centeredInd A)) q ∧
      (1 + (Real.log 2 / 6) * ε) * (densG A) ^ 2 ≤ lpNorm (dconvG (indG A) (indG A)) (t * q) := by
  intro q t
  let α := densG A
  have hα_pos : 0 < α := hA_pos
  have hα2_pos : 0 < α ^ 2 := sq_pos_of_pos hα_pos
  have hq2 : 2 ≤ q := by omega
  -- Step 1: Lower bound `‖convG (centeredInd A) (centeredInd A)‖_q` via Hölder on `C`.
  have hcent_corr : ε * α ^ 2 * densG C ≤
      |expG (fun x => convG (centeredInd A) (centeredInd A) x * indG C x)| := by
    have hsplit : expG (fun x => convG (centeredInd A) (centeredInd A) x * indG C x) =
        expG (fun x => convG (indG A) (indG A) x * indG C x) - α ^ 2 * densG C := by
      have hpt : (fun x => convG (centeredInd A) (centeredInd A) x * indG C x) =
          (fun x => convG (indG A) (indG A) x * indG C x - α ^ 2 * indG C x) := by
        funext x
        rw [convG_centeredInd A A x]
        change (convG (indG A) (indG A) x - α * α) * indG C x = _
        ring
      rw [hpt, expG_sub, expG_const_mul, expG_indG]
    rw [hsplit]
    have hneg : ε * α ^ 2 * densG C ≤
        -(expG (fun x => convG (indG A) (indG A) x * indG C x) - α ^ 2 * densG C) := by
      linarith
    exact hneg.trans (neg_le_abs _)
  have hhol := holder_expG_le_lpNorm_mul_dens (convG (centeredInd A) (centeredInd A)) C hq2
  have hγ_split : (densG C) ^ (1 - 1 / (q : ℝ)) * (densG C) ^ (1 / (q : ℝ)) = densG C := by
    rw [← Real.rpow_add hC_pos, sub_add_cancel, Real.rpow_one]
  have hγ_pos : 0 < (densG C) ^ (1 - 1 / (q : ℝ)) := Real.rpow_pos_of_pos hC_pos _
  have hconv_q : (ε / 2) * α ^ 2 ≤ lpNorm (convG (centeredInd A) (centeredInd A)) q := by
    have h1 : ε * α ^ 2 * (densG C) ^ (1 / (q : ℝ)) * (densG C) ^ (1 - 1 / (q : ℝ)) ≤
        lpNorm (convG (centeredInd A) (centeredInd A)) q * (densG C) ^ (1 - 1 / (q : ℝ)) := by
      calc
        ε * α ^ 2 * (densG C) ^ (1 / (q : ℝ)) * (densG C) ^ (1 - 1 / (q : ℝ))
          = ε * α ^ 2 * ((densG C) ^ (1 - 1 / (q : ℝ)) * (densG C) ^ (1 / (q : ℝ))) := by ring
        _ = ε * α ^ 2 * densG C := by rw [hγ_split]
        _ ≤ lpNorm (convG (centeredInd A) (centeredInd A)) q * (densG C) ^ (1 - 1 / (q : ℝ)) :=
          hcent_corr.trans hhol
    have h2 : ε * α ^ 2 * (densG C) ^ (1 / (q : ℝ)) ≤
        lpNorm (convG (centeredInd A) (centeredInd A)) q := le_of_mul_le_mul_right h1 hγ_pos
    have h3 : (ε / 2) * α ^ 2 ≤ ε * α ^ 2 * (densG C) ^ (1 / (q : ℝ)) := by
      calc
        (ε / 2) * α ^ 2 = (ε * α ^ 2) * (1 / 2) := by ring
        _ ≤ (ε * α ^ 2) * (densG C) ^ (1 / (q : ℝ)) :=
          mul_le_mul_of_nonneg_left hγ_q (mul_nonneg hε_pos.le hα2_pos.le)
    exact h3.trans h2
  -- Step 2: `convG` moment ≤ `dconvG` moment at even `q = 2 * r`.
  have hconv_le_dconv : lpNorm (convG (centeredInd A) (centeredInd A)) q ≤
      lpNorm (dconvG (centeredInd A) (centeredInd A)) q := by
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpow : lpNormPow (convG (centeredInd A) (centeredInd A)) q ≤
        lpNormPow (dconvG (centeredInd A) (centeredInd A)) q := by
      simp only [lpNormPow, q]
      have hpt1 : ∀ x, |convG (centeredInd A) (centeredInd A) x| ^ (2 * r) =
          (convG (centeredInd A) (centeredInd A) x) ^ (2 * r) := fun x => by
        rw [pow_mul, pow_mul, sq_abs]
      have hpt2 : ∀ x, |dconvG (centeredInd A) (centeredInd A) x| ^ (2 * r) =
          (dconvG (centeredInd A) (centeredInd A) x) ^ (2 * r) := fun x => by
        rw [pow_mul, pow_mul, sq_abs]
      simp_rw [hpt1, hpt2]
      exact expG_convG_pow_le_dconvG_pow (centeredInd A) (2 * r)
    exact Real.rpow_le_rpow (lpNormPow_nonneg _ q) hpow (one_div_nonneg.mpr hq_pos.le)
  have hdconv_q : (ε / 2) * α ^ 2 ≤ lpNorm (dconvG (centeredInd A) (centeredInd A)) q :=
    hconv_q.trans hconv_le_dconv
  -- Step 3: Rescale by `1 / α²` and apply `binomial_spectral_positivity_lp_lower`.
  let X : G → ℝ := fun x => dconvG (indG A) (indG A) x / α ^ 2
  let Y : G → ℝ := fun x => dconvG (centeredInd A) (centeredInd A) x / α ^ 2
  have hX_nn : ∀ x, 0 ≤ X x := fun x =>
    div_nonneg (dconvG_nonneg (indG_nonneg A) (indG_nonneg A) x) hα2_pos.le
  have hXY : ∀ x, X x = 1 + Y x := fun x => by
    simp only [X, Y, dconvG_centeredInd A A x]
    change dconvG (indG A) (indG A) x / α ^ 2 = 1 + (dconvG (indG A) (indG A) x - α * α) / α ^ 2
    field_simp
    ring
  have hpos_mom : ∀ j : ℕ, 0 ≤ expG (fun x => Y x ^ j) := fun j => by
    have hpt : (fun x => Y x ^ j) = (fun x => (1 / α ^ 2) ^ j * (dconvG (centeredInd A) (centeredInd A) x) ^ j) := by
      funext x; simp only [Y, div_pow]; ring
    rw [hpt, expG_const_mul]
    exact mul_nonneg (pow_nonneg (by positivity) j) (expG_dconvG_pow_nonneg _ j)
  have ht_ge : 4 ≤ t := by
    have h4 : (4 : ℝ) ≤ 4 / ε := (le_div_iff₀ hε_pos).mpr (by linarith)
    exact_mod_cast (h4.trans (Nat.le_ceil (4 / ε)))
  have ht_pos_n : 1 ≤ t := by omega
  have hbin := binomial_spectral_positivity_lp_lower X Y hX_nn hXY hpos_mom hr ht_pos_n
  have hY_norm : ε / 2 ≤ lpNorm Y q := by
    have hscale : lpNorm Y q = lpNorm (dconvG (centeredInd A) (centeredInd A)) q / α ^ 2 := by
      have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
      have hpow_eq : lpNormPow Y q =
          (1 / α ^ 2) ^ q * lpNormPow (dconvG (centeredInd A) (centeredInd A)) q := by
        simp only [lpNormPow, Y, abs_div, abs_of_pos hα2_pos, div_pow, ← expG_const_mul]
        congr 1; funext x; ring
      rw [lpNorm, hpow_eq, Real.mul_rpow (pow_nonneg (by positivity) q) (lpNormPow_nonneg _ q),
        ← Real.rpow_natCast (1 / α ^ 2) q, ← Real.rpow_mul (by positivity),
        mul_one_div_cancel hq_pos.ne', Real.rpow_one, one_div_mul_eq_div]
      rfl
    rw [hscale, le_div_iff₀ hα2_pos]
    exact hdconv_q
  have ht_ge_4div : 4 / ε ≤ (t : ℝ) := Nat.le_ceil (4 / ε)
  have ht_le_5div : (t : ℝ) ≤ 4 / ε + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have htwo_le : (2 : ℝ) ≤ (t : ℝ) * lpNorm Y q := by
    have h1 : (2 : ℝ) ≤ (t : ℝ) * (ε / 2) := by
      calc
        (2 : ℝ) = (4 / ε) * (ε / 2) := by field_simp; norm_num
        _ ≤ (t : ℝ) * (ε / 2) := mul_le_mul_of_nonneg_right ht_ge_4div (by positivity)
    exact h1.trans (mul_le_mul_of_nonneg_left hY_norm (Nat.cast_nonneg _))
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have htwo_rpow : (2 : ℝ) ^ (1 / (t : ℝ)) ≤ ((t : ℝ) * lpNorm Y q) ^ (1 / (t : ℝ)) :=
    Real.rpow_le_rpow (by norm_num) htwo_le (one_div_nonneg.mpr ht_pos.le)
  have hexp_2 : 1 + (Real.log 2 / 6) * ε ≤ (2 : ℝ) ^ (1 / (t : ℝ)) := by
    have h2_eq : (2 : ℝ) ^ (1 / (t : ℝ)) = Real.exp (Real.log 2 / (t : ℝ)) := by
      rw [Real.rpow_def_of_pos (by norm_num), mul_one_div]
    rw [h2_eq]
    have hlin := Real.add_one_le_exp (Real.log 2 / (t : ℝ))
    have ht_le_6div : (t : ℝ) ≤ 6 / ε := by
      have h1 : (1 : ℝ) ≤ 2 / ε := (le_div_iff₀ hε_pos).mpr (by linarith)
      have h6 : 4 / ε + 2 / ε = 6 / ε := by ring
      linarith
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hdiv_lb : (Real.log 2 / 6) * ε ≤ Real.log 2 / (t : ℝ) := by
      have hle : Real.log 2 / (6 / ε) ≤ Real.log 2 / (t : ℝ) :=
        div_le_div_of_nonneg_left hlog2_pos.le ht_pos ht_le_6div
      simpa [div_div_eq_mul_div, mul_comm, mul_div_assoc] using hle
    linarith
  have hX_norm : lpNorm X (t * q) = lpNorm (dconvG (indG A) (indG A)) (t * q) / α ^ 2 := by
    have hm_pos : (0 : ℝ) < ((t * q : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
    have hpow_eq : lpNormPow X (t * q) =
        (1 / α ^ 2) ^ (t * q) * lpNormPow (dconvG (indG A) (indG A)) (t * q) := by
      simp only [lpNormPow, X, abs_div, abs_of_pos hα2_pos, div_pow, ← expG_const_mul]
      congr 1; funext x; ring
    rw [lpNorm, hpow_eq, Real.mul_rpow (pow_nonneg (by positivity) _) (lpNormPow_nonneg _ _),
      ← Real.rpow_natCast (1 / α ^ 2) (t * q), ← Real.rpow_mul (by positivity),
      mul_one_div_cancel hm_pos.ne', Real.rpow_one, one_div_mul_eq_div]
    rfl
  refine ⟨hdconv_q, ?_⟩
  have hX_lb : 1 + (Real.log 2 / 6) * ε ≤ lpNorm X (t * q) :=
    hexp_2.trans (htwo_rpow.trans hbin)
  rw [hX_norm, le_div_iff₀ hα2_pos] at hX_lb
  exact hX_lb

/-- **P-Norm Sifting Tuple Extraction (`sifting_tuple_existence`):**
Whenever `lpNorm (dconvG (indG A) (indG B)) p ≥ c * densG A * densG B` (`p ≥ 1`, `c ≥ 0`,
`densG A > 0`), there exists a `p`-tuple `y : Fin p → G` in `A` whose `p`-fold translate
intersection `{x : G | ∀ j, y j + x ∈ B}` has density at least `c ^ p * (densG B) ^ p`. -/
theorem sifting_tuple_existence [AddCommGroup G] [DecidableEq G] [Nonempty G]
    (A B : Finset G) {p : ℕ} (hp : 1 ≤ p)
    {c : ℝ} (hc : 0 ≤ c) (hA_pos : 0 < densG A)
    (hlp : c * densG A * densG B ≤ lpNorm (dconvG (indG A) (indG B)) p) :
    ∃ y : Fin p → G, (∀ j, y j ∈ A) ∧
      c ^ p * (densG B) ^ p ≤
        densG (Finset.univ.filter fun x : G => ∀ j : Fin p, y j + x ∈ B) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hα_pos : 0 < densG A := hA_pos
  have hβ_nn : 0 ≤ densG B := (densG_bounds B).1
  have hprod_nn : 0 ≤ c * densG A * densG B :=
    mul_nonneg (mul_nonneg hc hα_pos.le) hβ_nn
  have hpow : (c * densG A * densG B) ^ p ≤
      expG (fun x => (dconvG (indG A) (indG B) x) ^ p) := by
    have h1 := pow_le_pow_left₀ hprod_nn hlp p
    rw [lpNorm_pow_eq _ hp] at h1
    have habs : lpNormPow (dconvG (indG A) (indG B)) p =
        expG (fun x => (dconvG (indG A) (indG B) x) ^ p) := by
      simp only [lpNormPow]
      congr 1; funext x
      rw [abs_of_nonneg (dconvG_nonneg (indG_nonneg A) (indG_nonneg B) x)]
    rwa [← habs]
  have hN_pos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hA_ne : A.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp [densG, hne] at hA_pos
  -- Rewrite `expG_x (dconvG x)^p` as `(1 / |G|^p) * ∑_{y ∈ A^p} densG {x | ∀ j, y j + x ∈ B}`.
  let fShift : (Fin p → G) → ℝ := fun y =>
    densG (Finset.univ.filter fun x : G => ∀ j : Fin p, y j + x ∈ B)
  have hexp_eq : expG (fun x => (dconvG (indG A) (indG B) x) ^ p) =
      (∑ y ∈ Fintype.piFinset (fun _ : Fin p => A), fShift y) / (Fintype.card G : ℝ) ^ p := by
    have hpt : ∀ x : G, (dconvG (indG A) (indG B) x) ^ p =
        (∑ y : Fin p → G, ∏ j : Fin p, indG A (y j) * indG B (y j + x)) /
          (Fintype.card G : ℝ) ^ p := fun x => by
      simp only [dconvG, expG, div_pow, Fintype.sum_pow]
    simp_rw [expG, hpt, ← Finset.sum_div, div_div]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    have hswap : (∑ y : Fin p → G, ∑ x : G, ∏ j : Fin p, indG A (y j) * indG B (y j + x)) =
        ∑ y ∈ Fintype.piFinset (fun _ : Fin p => A),
          ((Finset.univ.filter fun x : G => ∀ j : Fin p, y j + x ∈ B).card : ℝ) := by
      have hterm : ∀ y : Fin p → G,
          (∑ x : G, ∏ j : Fin p, indG A (y j) * indG B (y j + x)) =
          if y ∈ Fintype.piFinset (fun _ : Fin p => A) then
            ((Finset.univ.filter fun x : G => ∀ j : Fin p, y j + x ∈ B).card : ℝ)
          else 0 := by
        intro y
        split_ifs with hy
        · have hyA : ∀ j, y j ∈ A := fun j => (Fintype.mem_piFinset.mp hy) j
          have hsum_x : ∀ x : G, (∏ j : Fin p, indG A (y j) * indG B (y j + x)) =
              if ∀ j : Fin p, y j + x ∈ B then (1 : ℝ) else 0 := fun x => by
            split_ifs with hx
            · exact Finset.prod_eq_one fun j _ => by simp [indG, hyA j, hx j]
            · push Not at hx
              obtain ⟨j0, hj0⟩ := hx
              exact Finset.prod_eq_zero (Finset.mem_univ j0) (by simp [indG, hj0])
          simp_rw [hsum_x, Finset.sum_boole]
        · have hnot : ∃ j0, y j0 ∉ A := by
            by_contra hall
            push Not at hall
            exact hy (Fintype.mem_piFinset.mpr hall)
          obtain ⟨j0, hj0⟩ := hnot
          exact Finset.sum_eq_zero fun x _ =>
            Finset.prod_eq_zero (Finset.mem_univ j0) (by simp [indG, hj0])
      simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]
    rw [hswap]
    simp only [fShift, densG, ← Finset.sum_div, div_div, mul_comm (Fintype.card G : ℝ) _]
  rw [hexp_eq] at hpow
  have hcard_Ap : (Fintype.piFinset (fun _ : Fin p => A)).card = A.card ^ p := by
    simp [Fintype.card_piFinset]
  have hmul_N : (c * (densG B)) ^ p * (A.card : ℝ) ^ p ≤
      ∑ y ∈ Fintype.piFinset (fun _ : Fin p => A), fShift y := by
    have h1 := mul_le_mul_of_nonneg_right hpow (pow_nonneg hN_pos.le p)
    rw [div_mul_cancel₀ _ (pow_ne_zero p hN_pos.ne')] at h1
    have hl : (c * densG A * densG B) ^ p * (Fintype.card G : ℝ) ^ p =
        (c * densG B) ^ p * (A.card : ℝ) ^ p := by
      simp only [densG, mul_pow, div_pow]
      field_simp [hN_pos.ne']
    rwa [hl] at h1
  have hpi_ne : (Fintype.piFinset (fun _ : Fin p => A)).Nonempty := by
    obtain ⟨a₀, ha₀⟩ := hA_ne
    exact ⟨fun _ => a₀, Fintype.mem_piFinset.mpr fun _ => ha₀⟩
  by_contra hnone
  push Not at hnone
  have hlt_sum : ∑ y ∈ Fintype.piFinset (fun _ : Fin p => A), fShift y <
      ∑ _y ∈ Fintype.piFinset (fun _ : Fin p => A), (c ^ p * (densG B) ^ p) := by
    refine Finset.sum_lt_sum_of_nonempty hpi_ne fun y hy => ?_
    exact hnone y (Fintype.mem_piFinset.mp hy)
  simp only [Finset.sum_const, nsmul_eq_mul, hcard_Ap, Nat.cast_pow] at hlt_sum
  have hle_sum : (A.card : ℝ) ^ p * (c ^ p * (densG B) ^ p) ≤
      ∑ y ∈ Fintype.piFinset (fun _ : Fin p => A), fShift y := by
    calc
      (A.card : ℝ) ^ p * (c ^ p * (densG B) ^ p) = (c * densG B) ^ p * (A.card : ℝ) ^ p := by
        rw [mul_pow]; ring
      _ ≤ ∑ y ∈ Fintype.piFinset (fun _ : Fin p => A), fShift y := hmul_N
  linarith

end SpectralPositivity

/-! ## Section 3: Mandatory `𝔽_2^n` `2`-Torsion Guard and Finite `decide` Witnesses -/

section GuardsAndWitnesses

/-- In `Fin n → ZMod 2`, every element satisfies `x + x = 0` (`2`-torsion). -/
theorem f2_two_torsion (n : ℕ) (x : Fin n → ZMod 2) : x + x = 0 := by
  funext i
  exact CharTwo.add_self_eq_zero (x i)

/-- **Mandatory `𝔽_2^n` `2`-Torsion Guard (`f2_no_two_element_threeAPFree`):**
In `𝔽_2^n`, `b + b = 0` for every `b`, so any two distinct elements `a ≠ b` form the degenerate
3-term progression `(a, b, a)` satisfying `a + a = b + b`. Consequently **no** subset `A ⊆ 𝔽_2^n`
of cardinality `≥ 2` is `ThreeAPFree`. Therefore `AlmostSubspaceInSumset` targets `A + A` over
`𝔽_2^n`, reserving `3-AP`-free (`r_3(N)`) strictly for odd characteristic / `ℤ_N`. -/
theorem f2_no_two_element_threeAPFree {n : ℕ} {A : Set (Fin n → ZMod 2)}
    {a b : Fin n → ZMod 2} (ha : a ∈ A) (hb : b ∈ A) (hne : a ≠ b) : ¬ ThreeAPFree A := by
  intro hfree
  apply hne
  exact hfree ha hb ha (by rw [f2_two_torsion, f2_two_torsion])

/-- Over `𝔽_2^n`, `a ∈ A` forces `0 = a + a ∈ A + A`. -/
theorem f2_zero_mem_sumset {n : ℕ} {A : Set (Fin n → ZMod 2)} {a : Fin n → ZMod 2} (ha : a ∈ A) :
    (0 : Fin n → ZMod 2) ∈ {x | ∃ u ∈ A, ∃ v ∈ A, u + v = x} :=
  ⟨a, ha, a, ha, f2_two_torsion n a⟩

/-- Concrete `9`-point cap in `𝔽_3^3`: `{(x, y, x^2 + y^2) : x, y ∈ 𝔽_3}`. -/
def capF3_3 : Finset (Fin 3 → ZMod 3) :=
  Finset.univ.filter fun v => v 2 = v 0 * v 0 + v 1 * v 1

/-- Exact rational convolution count `(1_A * 1_A)(x) * 27` for a `Finset (Fin 3 → ZMod 3)`. -/
def convCountF3_3 (A : Finset (Fin 3 → ZMod 3)) (x : Fin 3 → ZMod 3) : ℕ :=
  (Finset.univ.filter fun a => a ∈ A ∧ (x - a) ∈ A).card

/-- Exact natural-number fourth moment sum `∑_x (convCountF3_3 A x)^4` on `𝔽_3^3`. -/
def sum4F3_3 (A : Finset (Fin 3 → ZMod 3)) : ℕ :=
  ∑ x : Fin 3 → ZMod 3, (convCountF3_3 A x) ^ 4

/-- Exact rational fourth moment `∑_x ((1_A * 1_A)(x))^4 / 27` (`‖1_A * 1_A‖_4^4`) on `𝔽_3^3`. -/
def moment4F3_3 (A : Finset (Fin 3 → ZMod 3)) : ℚ :=
  (sum4F3_3 A : ℚ) / (27 ^ 5 : ℚ)

/-- **Kernel-Checked `𝔽_3^3` Cap Witness (`capF3_3_witness_decide`):**
`capF3_3` has cardinality `9` (`α = 1/3`), is `ThreeAPFree` (zero nontrivial `3`-APs), and
satisfies `sum4F3_3 capF3_3 = 4617` (`‖1_A * 1_A‖_4^4 = 19/59049 > 1/6561 = (1/3)^8`), verified
by kernel `decide`. -/
theorem capF3_3_witness_decide :
    capF3_3.card = 9 ∧
      (∀ a ∈ capF3_3, ∀ b ∈ capF3_3, ∀ c ∈ capF3_3, a + c = b + b → a = b) ∧
      sum4F3_3 capF3_3 = 4617 ∧
      27 ^ 5 < 6561 * sum4F3_3 capF3_3 := by
  decide

/-- Exact rational `moment4F3_3 capF3_3 = 19 / 59049` and `1/6561 < moment4F3_3 capF3_3`. -/
theorem capF3_3_moment4_rat :
    moment4F3_3 capF3_3 = 19 / 59049 ∧ (1 : ℚ) / 6561 < moment4F3_3 capF3_3 := by
  have h := capF3_3_witness_decide.2.2.1
  simp only [moment4F3_3, h]
  constructor <;> norm_num

/-- Real `L^4` separation `α² < ‖1_A * 1_A‖_4` on the `9`-point `𝔽_3^3` cap `capF3_3`. -/
theorem capF3_3_lp4_strict_gap :
    (densG capF3_3) ^ 2 < lpNorm (convG (indG capF3_3) (indG capF3_3)) 4 := by
  have hdec := capF3_3_witness_decide
  have hcard : capF3_3.card = 9 := hdec.1
  have hdens : densG capF3_3 = 1 / 3 := by
    simp [densG, hcard]
    norm_num
  have hmom_q : moment4F3_3 capF3_3 = 19 / 59049 := capF3_3_moment4_rat.1
  have hconv_eq : ∀ x : Fin 3 → ZMod 3,
      convG (indG capF3_3) (indG capF3_3) x = (convCountF3_3 capF3_3 x : ℝ) / 27 := by
    intro x
    simp only [convG, expG, indG, convCountF3_3]
    have hcardG : (Fintype.card (Fin 3 → ZMod 3) : ℝ) = 27 := by norm_num
    rw [hcardG]
    congr 1
    have hpt : ∀ y : Fin 3 → ZMod 3,
        ((if y ∈ capF3_3 then (1 : ℝ) else 0) * if x - y ∈ capF3_3 then 1 else 0) =
          if y ∈ capF3_3 ∧ x - y ∈ capF3_3 then 1 else 0 := fun y => by
      by_cases h1 : y ∈ capF3_3 <;> by_cases h2 : x - y ∈ capF3_3 <;> simp [h1, h2]
    simp_rw [hpt, Finset.sum_boole]
  have hpow4 : lpNormPow (convG (indG capF3_3) (indG capF3_3)) 4 = (19 : ℝ) / 59049 := by
    simp only [lpNormPow, expG]
    have hcardG : (Fintype.card (Fin 3 → ZMod 3) : ℝ) = 27 := by norm_num
    rw [hcardG]
    have hpt : ∀ x : Fin 3 → ZMod 3,
        |convG (indG capF3_3) (indG capF3_3) x| ^ 4 =
          (convCountF3_3 capF3_3 x : ℝ) ^ 4 / (27 : ℝ) ^ 4 := fun x => by
      rw [hconv_eq x, abs_of_nonneg (by positivity), div_pow]
    simp_rw [hpt, ← Finset.sum_div, div_div]
    have hcast : ((∑ x : Fin 3 → ZMod 3, (convCountF3_3 capF3_3 x : ℝ) ^ 4) /
        ((27 : ℝ) ^ 4 * 27)) = ((moment4F3_3 capF3_3 : ℚ) : ℝ) := by
      simp only [moment4F3_3, sum4F3_3, Rat.cast_div, Rat.cast_natCast]
      push_cast
      norm_num
    rw [hcast, hmom_q]
    norm_num
  have hlt_pow : ((densG capF3_3) ^ 2) ^ 4 < lpNormPow (convG (indG capF3_3) (indG capF3_3)) 4 := by
    rw [hdens, hpow4]
    norm_num
  have hr := Real.rpow_lt_rpow (by positivity) hlt_pow (by norm_num : (0 : ℝ) < 1 / (4 : ℕ))
  rw [← Real.rpow_natCast ((densG capF3_3) ^ 2) 4, ← Real.rpow_mul (by positivity)] at hr
  have h41 : ((4 : ℕ) : ℝ) * (1 / ((4 : ℕ) : ℝ)) = 1 := by norm_num
  rw [h41, Real.rpow_one] at hr
  simpa [lpNorm] using hr

/-- Concrete punctured space `𝔽_2^4 \ {0}` (`15` elements in `Fin 4 → ZMod 2`). -/
def nonZeroF2_4 : Finset (Fin 4 → ZMod 2) :=
  Finset.univ.erase 0

/-- **Kernel-Checked `𝔽_2^4 \ {0}` Witness (`nonZeroF2_4_witness_decide`):**
`nonZeroF2_4` has size `15`, its sumset `A + A` covers the **entire** `16`-element space `𝔽_2^4`
(containing the full linear subspace `𝔽_2^4` in `A + A`), and `¬ ThreeAPFree nonZeroF2_4` due to
characteristic-`2` torsion. -/
theorem nonZeroF2_4_witness_decide :
    nonZeroF2_4.card = 15 ∧
      (∀ x : Fin 4 → ZMod 2, ∃ a ∈ nonZeroF2_4, ∃ b ∈ nonZeroF2_4, a + b = x) ∧
      (∃ a ∈ nonZeroF2_4, ∃ b ∈ nonZeroF2_4, a ≠ b ∧ a + a = b + b) := by
  decide

/-- Finite `Finset` witness bundle (`sifting_core_decide_witnesses`) for `capF3_3` and
`nonZeroF2_4`. -/
theorem sifting_core_decide_witnesses :
    (capF3_3.card = 9 ∧ sum4F3_3 capF3_3 = 4617 ∧ 27 ^ 5 < 6561 * sum4F3_3 capF3_3) ∧
      (nonZeroF2_4.card = 15 ∧
        (∀ x : Fin 4 → ZMod 2, ∃ a ∈ nonZeroF2_4, ∃ b ∈ nonZeroF2_4, a + b = x) ∧
        (∃ a ∈ nonZeroF2_4, ∃ b ∈ nonZeroF2_4, a ≠ b ∧ a + a = b + b)) :=
  ⟨⟨capF3_3_witness_decide.1, capF3_3_witness_decide.2.2.1, capF3_3_witness_decide.2.2.2⟩,
   nonZeroF2_4_witness_decide⟩

/-- Pure `List`/`Nat` encoding of `capF3_3` on `{0, 1, 2}^3` for `Classical.choice`-free checks. -/
def capF3_3List : List (ℕ × ℕ × ℕ) :=
  (List.range 3).flatMap fun x =>
    (List.range 3).map fun y => (x, y, (x * x + y * y) % 3)

/-- Pure `List`/`Nat` convolution count `(1_A * 1_A)(x) * 27` on `𝔽_3^3`. -/
def convCountF3_3Nat (x₀ x₁ x₂ : ℕ) : ℕ :=
  (capF3_3List.filter fun p =>
    capF3_3List.any fun q =>
      q.1 == (x₀ + 3 - p.1) % 3 && q.2.1 == (x₁ + 3 - p.2.1) % 3 &&
      q.2.2 == (x₂ + 3 - p.2.2) % 3).length

/-- Pure `List`/`Nat` fourth moment sum on `𝔽_3^3`. -/
def sum4F3_3Nat : ℕ :=
  ((List.range 3).flatMap fun x₀ =>
    (List.range 3).flatMap fun x₁ =>
      (List.range 3).map fun x₂ => (convCountF3_3Nat x₀ x₁ x₂) ^ 4).foldl (· + ·) 0

/-- **Strictly Choice-Free (`[propext]`-only) Finite Witness (`sifting_core_choice_free_decide`):**
Pure `List.range` / `Nat` kernel-checked `decide` theorem with zero `Classical.choice` and zero
`Quot.sound`: `capF3_3List` has size `9`, is `3`-AP-free mod `3`, satisfies `sum4F3_3Nat = 4617`
(`27^5 < 6561 * 4617`), and `{1, …, 15}` XOR-covers `{0, …, 15}` while violating `3`-AP-freeness
via `1 ^^^ 1 = 2 ^^^ 2`. -/
theorem sifting_core_choice_free_decide :
    capF3_3List.length = 9 ∧
    (capF3_3List.all fun a => capF3_3List.all fun b => capF3_3List.all fun c =>
      !((a.1 + c.1) % 3 == (2 * b.1) % 3 && (a.2.1 + c.2.1) % 3 == (2 * b.2.1) % 3 &&
        (a.2.2 + c.2.2) % 3 == (2 * b.2.2) % 3) || (a == b)) = true ∧
    sum4F3_3Nat = 4617 ∧
    27 ^ 5 < 6561 * sum4F3_3Nat ∧
    ((List.range 16).all fun x =>
      (List.range 15).any fun i => (List.range 15).any fun j =>
        ((i + 1) ^^^ (j + 1)) == x) = true ∧
    ((1 : ℕ) ^^^ 1 = 2 ^^^ 2) := by
  decide

end GuardsAndWitnesses

end PNP.KelleyMekaSiftingDensityCore
