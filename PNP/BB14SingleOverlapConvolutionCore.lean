/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.BB14ChebyshevAdmissibleCore
import PNP.Boppana97AverageSensitivityCore
import PNP.DFKO07BoundedFourierTailCore
import PNP.GKKRWHypercontractivityKKLCore

/-!
# Single-Overlap Convolution Operator `M_S^{=1}`, Kernel `P_S`, and `L₁` Influences (BB14)

This module develops the hypercube Fourier-convolution engine of Artūrs Bačkurs and
Mohammad Bavarian, *"On the Sum of `L₁` Influences"*, *29th IEEE Conference on Computational
Complexity (CCC 2014)*, pp. 132–143 (`https://doi.org/10.1109/CCC.2014.21`; `arXiv:1302.4625v4`,
`https://arxiv.org/abs/1302.4625`, `https://doi.org/10.48550/arXiv.1302.4625`; *ECCC TR13-039*,
`https://eccc.weizmann.ac.il/report/2013/039/`).

## Main Results

1. **`L₁` Influences and Exact Bridges (`Definition 1.1`):**
   - `discreteDeriv` (`B_i f(x) = (f(x) - f(x^i)) / 2`), `coordL1Inf` (`‖B_i f‖₁`),
     `totalL1Inf` (`∑_i ‖B_i f‖₁`), `l1Norm`, and `linfNorm` built natively over
     `DFKO07BoundedFourierTailCore` (`unifExpect`, `fourierHat`, `HasDegreeLe`).
   - Direct bridges `coordL1Inf_sq_le_dfko07_coordInf` (`‖B_i f‖₁² ≤ ‖D_i f‖₂²`) and
     `totalL1Inf_pm1_eq_boppana97_avgSens` (exact coincidence of `L₁` total influence with
     `Boppana97AverageSensitivityCore.avgSens` on `±1`-valued Boolean functions).
2. **Hypercube Convolution and Product Kernels:**
   - Exact Fourier multiplicativity `fourierHat_conv` (`(f ⋆ g)^ = f̂ · ĝ`), Young's inequality
     `linfNorm_conv_le` (`‖f ⋆ g‖_∞ ≤ ‖g‖₁ ‖f‖_∞`), and exact Fourier/norm identities for
     product kernels `prodKernel a x = ∏_i (1 + a_i x_i)`.
3. **Single-Overlap Operator `M_S^{=1}` (`Definition 4.2`), Kernel `P_S` (`Proposition 4.4`,
   `Lemma 5.4`), and `Proposition 4.3`:**
   - Constructs `kernelOfMeasure H S` from any `d`-admissible discrete measure `H`, proving exact
     Fourier coefficients `P̂_S(r) = H.moment |R ∩ S|`, support vanishing off `x_i = +1` (`i ∉ S`),
     and `‖P_S‖₁ ≤ ‖H‖₁` (`bb14_lem5_4_kernel_from_measure`, correcting the paper's typo citing
     Proposition 4.3 instead of Proposition 4.4).
   - Combines `BB14ChebyshevAdmissibleCore.bb14_lem5_3_exists_admissible` to obtain
     `bb14_prop4_4_kernel_exists` (`‖P_S‖₁ ≤ d` for every `d ≥ 1`) and
     `bb14_prop4_3_singleOverlap_linf` (`‖M_S^{=1} f‖_∞ ≤ d ‖f‖_∞` for every `d : ℕ`).
4. **Derivative-to-Value Inequality (`Proposition 4.7` with Total-Sign Hypercube Repair):**
   - `bb14_prop4_7_sum_deriv_eq_eval` constructs `y ∈ {±1}^n` using total sign
     `y_i := if 0 ≤ c_i then +1 else -1` (never `Real.sign 0 = 0`) so that
     `∑_{i ∈ S} |B_i M_S^{=1} f(x)| = M_S^{=1} f(y)`, yielding
     `sum_coordL1Inf_singleOverlap_le_linfNorm`.
-/

set_option autoImplicit false

namespace PNP.BB14SingleOverlapConvolutionCore

open Finset
open PNP.BB14ChebyshevAdmissibleCore
open PNP.GKKRWHypercontractivityKKLCore (sgn wt chi sgn_false sgn_true sgn_mul_self sgn_not
  chi_symm chi_zero_left chi_mul_self abs_chi_le_one chi_xor_right)
open PNP.DFKO07BoundedFourierTailCore (unifExpect l2NormSq fourierHat HasDegreeLe coordDeriv
  coordInf totalInf fourier_inversion fourierHat_eq_iff fourierHat_sum_chi fourierHat_zero
  unifExpect_const unifExpect_add unifExpect_sub unifExpect_mul_const unifExpect_sum
  unifExpect_nonneg unifExpect_mono abs_unifExpect_le unifExpect_le_const unifExpect_comp_equiv
  sq_unifExpect_le_unifExpect_sq chi_update coordDeriv_eq_sum coordDeriv_eq_zero_of_deg_zero)

/-! ## Section 1: `L₁`/`L∞` Norms, Discrete Derivative `B_i f`, and `L₁` Influences -/

/-- The `L₁` norm `‖f‖₁ = 𝔼_x[|f(x)|]` on `{0, 1}^n`. -/
noncomputable def l1Norm {n : ℕ} (f : (Fin n → Bool) → ℝ) : ℝ :=
  unifExpect (fun x => |f x|)

/-- The `L₁` norm is nonnegative. -/
theorem l1Norm_nonneg {n : ℕ} (f : (Fin n → Bool) → ℝ) : 0 ≤ l1Norm f :=
  unifExpect_nonneg (fun _ => abs_nonneg _)

/-- The `L∞` norm `‖f‖_∞ = max_{x ∈ {0,1}^n} |f(x)|` on the nonempty finite hypercube. -/
noncomputable def linfNorm {n : ℕ} (f : (Fin n → Bool) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun x => |f x|)

/-- Every pointwise value satisfies `|f x| ≤ ‖f‖_∞`. -/
theorem abs_le_linfNorm {n : ℕ} (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    |f x| ≤ linfNorm f :=
  Finset.le_sup' (fun y => |f y|) (Finset.mem_univ x)

/-- The `L∞` norm is nonnegative. -/
theorem linfNorm_nonneg {n : ℕ} (f : (Fin n → Bool) → ℝ) : 0 ≤ linfNorm f :=
  le_trans (abs_nonneg _) (abs_le_linfNorm f (fun _ => false))

/-- A uniform pointwise bound `|f x| ≤ C` implies `‖f‖_∞ ≤ C`. -/
theorem linfNorm_le_of_forall_abs_le {n : ℕ} {f : (Fin n → Bool) → ℝ} {C : ℝ}
    (h : ∀ x : Fin n → Bool, |f x| ≤ C) : linfNorm f ≤ C :=
  Finset.sup'_le Finset.univ_nonempty _ (fun x _ => h x)

/-- `‖f‖_∞` is attained at some point `x` of the hypercube. -/
theorem exists_abs_eq_linfNorm {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    ∃ x : Fin n → Bool, |f x| = linfNorm f := by
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun y => |f y|)
  exact ⟨x, hx.symm⟩

/-- BB14 Definition 1.1: the `i`-th discrete derivative `B_i f(x) = (f(x) - f(x^i)) / 2`. -/
noncomputable def discreteDeriv {n : ℕ} (i : Fin n) (f : (Fin n → Bool) → ℝ)
    (x : Fin n → Bool) : ℝ :=
  (f x - f (Function.update x i (!x i))) / 2

/-- Pointwise relation between BB14's `B_i f` and `DFKO07BoundedFourierTailCore.coordDeriv i f`:
`B_i f(x) = sgn (x i) · D_i f(x)`. -/
theorem discreteDeriv_eq_sgn_mul_coordDeriv {n : ℕ} (i : Fin n) (f : (Fin n → Bool) → ℝ)
    (x : Fin n → Bool) :
    discreteDeriv i f x = sgn (x i) * coordDeriv i f x := by
  unfold discreteDeriv coordDeriv
  cases hxi : x i
  · have h1 : Function.update x i false = x := Function.update_eq_self_iff.mpr hxi.symm
    rw [h1]; simp [sgn_false]
  · have h1 : Function.update x i true = x := Function.update_eq_self_iff.mpr hxi.symm
    rw [h1]; simp [sgn_true]; ring

/-- Pointwise absolute value identity `|B_i f(x)| = |D_i f(x)|`. -/
theorem abs_discreteDeriv_eq_abs_coordDeriv {n : ℕ} (i : Fin n) (f : (Fin n → Bool) → ℝ)
    (x : Fin n → Bool) :
    |discreteDeriv i f x| = |coordDeriv i f x| := by
  rw [discreteDeriv_eq_sgn_mul_coordDeriv, abs_mul]
  have hs : |sgn (x i)| = 1 := by cases x i <;> simp
  rw [hs, one_mul]

/-- Fourier expansion of `B_i f`: `B_i f(x) = ∑_{r : r i = true} f̂(r) χ_r(x)` (Definition 1.1). -/
theorem discreteDeriv_eq_fourier_sum {n : ℕ} (i : Fin n) (f : (Fin n → Bool) → ℝ)
    (x : Fin n → Bool) :
    discreteDeriv i f x =
      ∑ r : Fin n → Bool, (if r i = true then fourierHat f r else 0) * chi r x := by
  rw [discreteDeriv_eq_sgn_mul_coordDeriv, coordDeriv_eq_sum, Finset.mul_sum]
  let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun r => Function.update r i (!r i)
      invFun := fun r => Function.update r i (!r i)
      left_inv := fun r => by
        funext j; by_cases hj : j = i <;> simp [hj]
      right_inv := fun r => by
        funext j; by_cases hj : j = i <;> simp [hj] }
  rw [← Equiv.sum_comp flip]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  simp only [flip, Equiv.coe_fn_mk, Function.update_self, Bool.not_eq_false']
  by_cases hr : r i = true
  · have hupd : Function.update (Function.update r i false) i true = r := by
      funext j
      by_cases hj : j = i
      · subst hj; simp [hr]
      · simp [Function.update_of_ne hj]
    have hchi : sgn (x i) * chi (Function.update r i false) x = chi r x := by
      have hcu := chi_update r x i (x i)
      have hself : Function.update x i (x i) = x := Function.update_eq_self i x
      rw [hself, hr, Bool.true_and] at hcu
      exact hcu.symm
    simp only [hr, ↓reduceIte, Bool.not_true, hupd]
    calc
      sgn (x i) * (fourierHat f r * chi (Function.update r i false) x)
          = fourierHat f r * (sgn (x i) * chi (Function.update r i false) x) := by ring
      _ = fourierHat f r * chi r x := by rw [hchi]
  · simp [hr]

/-- Fourier coefficients of `B_i f`: `(B_i f)^ (r) = f̂(r)` if `r i = true`, else `0`. -/
theorem fourierHat_discreteDeriv {n : ℕ} (i : Fin n) (f : (Fin n → Bool) → ℝ)
    (r : Fin n → Bool) :
    fourierHat (discreteDeriv i f) r = if r i = true then fourierHat f r else 0 := by
  have heq : discreteDeriv i f =
      fun x => ∑ t : Fin n → Bool, (if t i = true then fourierHat f t else 0) * chi t x :=
    funext (discreteDeriv_eq_fourier_sum i f)
  rw [heq]
  exact fourierHat_sum_chi _ r

/-- The `i`-th `L₁` influence `Inf_i(f) = ‖B_i f‖₁ = 𝔼_x[|B_i f(x)|]` (Definition 1.1). -/
noncomputable def coordL1Inf {n : ℕ} (i : Fin n) (f : (Fin n → Bool) → ℝ) : ℝ :=
  l1Norm (discreteDeriv i f)

/-- The total `L₁` influence `Inf(f) = ∑_i ‖B_i f‖₁` (Definition 1.1). -/
noncomputable def totalL1Inf {n : ℕ} (f : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ i : Fin n, coordL1Inf i f

/-- Coordinate `L₁` influence is nonnegative. -/
theorem coordL1Inf_nonneg {n : ℕ} (i : Fin n) (f : (Fin n → Bool) → ℝ) : 0 ≤ coordL1Inf i f :=
  l1Norm_nonneg _

/-- Total `L₁` influence is nonnegative. -/
theorem totalL1Inf_nonneg {n : ℕ} (f : (Fin n → Bool) → ℝ) : 0 ≤ totalL1Inf f :=
  Finset.sum_nonneg (fun i _ => coordL1Inf_nonneg i f)

/-- Every degree-`0` (constant) function has zero coordinate and total `L₁` influence. -/
theorem totalL1Inf_eq_zero_of_deg_zero {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : HasDegreeLe 0 f) :
    totalL1Inf f = 0 := by
  unfold totalL1Inf
  refine Finset.sum_eq_zero (fun i _ => ?_)
  unfold coordL1Inf l1Norm
  have h0 : ∀ x : Fin n → Bool, |discreteDeriv i f x| = 0 := by
    intro x
    rw [abs_discreteDeriv_eq_abs_coordDeriv, coordDeriv_eq_zero_of_deg_zero hf i]
    simp
  simp_rw [h0]
  exact unifExpect_const 0

/-- Direct Cauchy–Schwarz bridge to `DFKO07BoundedFourierTailCore.coordInf`:
`Inf_i^{L₁}(f)² ≤ Inf_i^{L²}(f)`. -/
theorem coordL1Inf_sq_le_dfko07_coordInf {n : ℕ} (i : Fin n) (f : (Fin n → Bool) → ℝ) :
    coordL1Inf i f ^ 2 ≤ coordInf i f := by
  unfold coordL1Inf l1Norm coordInf l2NormSq
  have hsq := sq_unifExpect_le_unifExpect_sq (fun x => |discreteDeriv i f x|)
  have heq : (fun x => |discreteDeriv i f x| ^ 2) = (fun x => coordDeriv i f x ^ 2) := by
    funext x
    rw [abs_discreteDeriv_eq_abs_coordDeriv, sq_abs]
  rwa [heq] at hsq

/-- Exact coincidence of BB14 coordinate `L₁` influence on `±1`-valued Boolean functions
with `Boppana97AverageSensitivityCore.coordInf` (Footnote 1 of BB14). -/
theorem coordL1Inf_pm1_eq_boppana97_coordInf {n : ℕ} (g : (Fin n → Bool) → Bool) (i : Fin n) :
    coordL1Inf i (PNP.Boppana97AverageSensitivityCore.pm1 g) =
      PNP.Boppana97AverageSensitivityCore.coordInf g i := by
  unfold coordL1Inf l1Norm unifExpect PNP.Boppana97AverageSensitivityCore.coordInf
  have hterm : ∀ x : Fin n → Bool,
      |discreteDeriv i (PNP.Boppana97AverageSensitivityCore.pm1 g) x| =
        if g (PNP.Boppana97AverageSensitivityCore.flipBit x i) ≠ g x then (1 : ℝ) else 0 := by
    intro x
    unfold discreteDeriv PNP.Boppana97AverageSensitivityCore.pm1
      PNP.Boppana97AverageSensitivityCore.boolSign PNP.Boppana97AverageSensitivityCore.flipBit
    cases g x <;> cases g (Function.update x i (!x i)) <;> norm_num
  simp_rw [hterm]
  rw [Finset.sum_boole, div_eq_mul_inv, inv_pow, mul_comm]

/-- Exact coincidence of BB14 total `L₁` influence on `±1`-valued Boolean functions
with `Boppana97AverageSensitivityCore.avgSens` (Footnote 1 of BB14). -/
theorem totalL1Inf_pm1_eq_boppana97_avgSens {n : ℕ} (g : (Fin n → Bool) → Bool) :
    totalL1Inf (PNP.Boppana97AverageSensitivityCore.pm1 g) =
      PNP.Boppana97AverageSensitivityCore.avgSens g := by
  rw [PNP.Boppana97AverageSensitivityCore.avgSens_eq_sum_inf]
  unfold totalL1Inf
  exact Finset.sum_congr rfl (fun i _ => coordL1Inf_pm1_eq_boppana97_coordInf g i)

/-! ## Section 2: Hypercube Convolution, Product Kernels, and Young's Inequality -/

/-- Pointwise XOR translation `y ↦ x ⊕ y` as an involutive bijection of `Fin n → Bool`. -/
def xorEquiv {n : ℕ} (x : Fin n → Bool) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun := fun y i => xor (x i) (y i)
  invFun := fun y i => xor (x i) (y i)
  left_inv := fun y => by funext i; dsimp; cases x i <;> cases y i <;> rfl
  right_inv := fun y => by funext i; dsimp; cases x i <;> cases y i <;> rfl

/-- Hypercube convolution `(f ⋆ g)(x) = 𝔼_y[f(y) g(x ⊕ y)]` (Eq. (3) of BB14). -/
noncomputable def conv {n : ℕ} (f g : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : ℝ :=
  unifExpect (fun y => f y * g (fun i => xor (x i) (y i)))

/-- Exact Fourier multiplicativity of convolution: `(f ⋆ g)^(r) = f̂(r) · ĝ(r)`. -/
theorem fourierHat_conv {n : ℕ} (f g : (Fin n → Bool) → ℝ) (r : Fin n → Bool) :
    fourierHat (conv f g) r = fourierHat f r * fourierHat g r := by
  unfold fourierHat conv unifExpect
  have hL : (∑ x : Fin n → Bool,
        (∑ y : Fin n → Bool, f y * g (fun i => xor (x i) (y i))) / (2 : ℝ) ^ n * chi r x) /
      (2 : ℝ) ^ n =
      ∑ y : Fin n → Bool, ∑ x : Fin n → Bool,
        f y * g (fun i => xor (x i) (y i)) / (2 : ℝ) ^ n * chi r x / (2 : ℝ) ^ n := by
    rw [Finset.sum_div]
    have h1 : ∀ x : Fin n → Bool,
        (∑ y : Fin n → Bool, f y * g (fun i => xor (x i) (y i))) / (2 : ℝ) ^ n * chi r x /
          (2 : ℝ) ^ n =
        ∑ y : Fin n → Bool,
          f y * g (fun i => xor (x i) (y i)) / (2 : ℝ) ^ n * chi r x / (2 : ℝ) ^ n := by
      intro x
      rw [Finset.sum_div, Finset.sum_mul, Finset.sum_div]
    simp_rw [h1]
    exact Finset.sum_comm
  rw [hL]
  have hinner : ∀ y : Fin n → Bool,
      ∑ x : Fin n → Bool, f y * g (fun i => xor (x i) (y i)) / (2 : ℝ) ^ n * chi r x / (2 : ℝ) ^ n =
        (f y * chi r y / (2 : ℝ) ^ n) *
          ((∑ z : Fin n → Bool, g z * chi r z) / (2 : ℝ) ^ n) := by
    intro y
    have hreidx : ∑ z : Fin n → Bool, g z * chi r z =
        ∑ x : Fin n → Bool, g (fun i => xor (x i) (y i)) * chi r (fun i => xor (x i) (y i)) := by
      rw [← Equiv.sum_comp (xorEquiv y) (fun z => g z * chi r z)]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      have hcomm : xorEquiv y x = fun i => xor (x i) (y i) := by
        funext i; exact Bool.xor_comm _ _
      rw [hcomm]
    rw [hreidx, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [chi_xor_right r x y]
    have hsq : chi r y * chi r y = 1 := chi_mul_self r y
    calc
      f y * g (fun i => xor (x i) (y i)) / (2 : ℝ) ^ n * chi r x / (2 : ℝ) ^ n
          = f y * g (fun i => xor (x i) (y i)) * chi r x * (chi r y * chi r y) /
              ((2 : ℝ) ^ n * (2 : ℝ) ^ n) := by rw [hsq, mul_one]; ring
      _ = f y * chi r y / (2 : ℝ) ^ n *
            (g (fun i => xor (x i) (y i)) * (chi r x * chi r y) / (2 : ℝ) ^ n) := by ring
  simp_rw [hinner]
  rw [← Finset.sum_mul, ← Finset.sum_div]

/-- Pointwise Young `(∞, 1 → ∞)` inequality: `|(f ⋆ g)(x)| ≤ ‖g‖₁ · ‖f‖_∞`. -/
theorem abs_conv_le_l1Norm_mul_linfNorm {n : ℕ} (f g : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    |conv f g x| ≤ l1Norm g * linfNorm f := by
  unfold conv l1Norm
  calc
    |unifExpect (fun y => f y * g (fun i => xor (x i) (y i)))|
        ≤ unifExpect (fun y => |f y * g (fun i => xor (x i) (y i))|) := abs_unifExpect_le _
    _ ≤ unifExpect (fun y => linfNorm f * |g (fun i => xor (x i) (y i))|) := by
          refine unifExpect_mono (fun y => ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (abs_le_linfNorm f y) (abs_nonneg _)
    _ = linfNorm f * unifExpect (fun y => |g (xorEquiv x y)|) := by
          rw [unifExpect_mul_const]; rfl
    _ = linfNorm f * unifExpect (fun y => |g y|) := by
          rw [unifExpect_comp_equiv (xorEquiv x) (fun y => |g y|)]
    _ = unifExpect (fun y => |g y|) * linfNorm f := mul_comm _ _

/-- Operator-norm Young inequality: `‖f ⋆ g‖_∞ ≤ ‖g‖₁ · ‖f‖_∞`. -/
theorem linfNorm_conv_le {n : ℕ} (f g : (Fin n → Bool) → ℝ) :
    linfNorm (conv f g) ≤ l1Norm g * linfNorm f :=
  linfNorm_le_of_forall_abs_le (abs_conv_le_l1Norm_mul_linfNorm f g)

/-- Factorized product kernel `K_a(x) = ∏_{i : Fin n} (1 + a_i x_i)` on `{±1}^n`. -/
def prodKernel {n : ℕ} (a : Fin n → ℝ) (x : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, (1 + a i * sgn (x i))

/-- Exact multilinear Fourier expansion of `prodKernel a`. -/
theorem prodKernel_eq_fourier_sum {n : ℕ} (a : Fin n → ℝ) (x : Fin n → Bool) :
    prodKernel a x =
      ∑ r : Fin n → Bool, (∏ i : Fin n, if r i then a i else 1) * chi r x := by
  unfold prodKernel chi
  have hfactor : ∀ i : Fin n,
      1 + a i * sgn (x i) = ∑ b : Bool, if b then a i * sgn (x i) else 1 := by
    intro i
    simp [add_comm]
  simp_rw [hfactor]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  cases r i <;> simp

/-- Exact Fourier coefficients of `prodKernel a`: `K̂_a(r) = ∏_{i : r i = true} a_i`. -/
theorem fourierHat_prodKernel {n : ℕ} (a : Fin n → ℝ) (r : Fin n → Bool) :
    fourierHat (prodKernel a) r = ∏ i : Fin n, if r i then a i else 1 := by
  have heq : prodKernel a =
      fun x => ∑ t : Fin n → Bool, (∏ i : Fin n, if t i then a i else 1) * chi t x :=
    funext (prodKernel_eq_fourier_sum a)
  rw [heq]
  exact fourierHat_sum_chi _ r

/-- Uniform expectation of any product kernel `∏_i (1 + a_i x_i)` is identically `1`. -/
theorem unifExpect_prodKernel {n : ℕ} (a : Fin n → ℝ) :
    unifExpect (prodKernel a) = 1 := by
  rw [← fourierHat_zero, fourierHat_prodKernel]
  simp

/-- If `|a_i| ≤ 1` for every coordinate `i`, then `prodKernel a x ≥ 0` everywhere. -/
theorem prodKernel_nonneg {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, |a i| ≤ 1) (x : Fin n → Bool) :
    0 ≤ prodKernel a x := by
  unfold prodKernel
  refine Finset.prod_nonneg (fun i _ => ?_)
  have h1 : |a i * sgn (x i)| ≤ 1 := by
    rw [abs_mul]
    have hs : |sgn (x i)| = 1 := by cases x i <;> simp
    rw [hs, mul_one]
    exact ha i
  linarith [(abs_le.mp h1).1]

/-- If `|a_i| ≤ 1` for every coordinate `i`, then `‖prodKernel a‖₁ = 1`. -/
theorem l1Norm_prodKernel {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, |a i| ≤ 1) :
    l1Norm (prodKernel a) = 1 := by
  unfold l1Norm
  have heq : (fun x => |prodKernel a x|) = prodKernel a :=
    funext (fun x => abs_of_nonneg (prodKernel_nonneg ha x))
  rw [heq, unifExpect_prodKernel]

/-! ## Section 3: Single-Overlap Operator `M_S^{=1}`, Kernel `P_S`, and `Proposition 4.3` -/

/-- The overlap subset `R ∩ S` for a Fourier character index `r : Fin n → Bool` and `S ⊆ [n]`. -/
def overlapSet {n : ℕ} (S : Finset (Fin n)) (r : Fin n → Bool) : Finset (Fin n) :=
  S.filter (fun i => r i = true)

/-- The overlap cardinality `|R ∩ S|`. -/
def overlapCard {n : ℕ} (S : Finset (Fin n)) (r : Fin n → Bool) : ℕ :=
  (overlapSet S r).card

/-- Overlap cardinality never exceeds the Hamming weight `|R|`. -/
theorem overlapCard_le_wt {n : ℕ} (S : Finset (Fin n)) (r : Fin n → Bool) :
    overlapCard S r ≤ wt r := by
  unfold overlapCard overlapSet wt
  rw [Finset.card_filter]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun _ _ _ => Nat.zero_le _)

/-- BB14 Definition 4.2: the single-overlap Fourier projection
`M_S^{=1} f(x) = ∑_{R : |R ∩ S| = 1} f̂(R) χ_R(x)`. -/
noncomputable def singleOverlap {n : ℕ} (S : Finset (Fin n)) (f : (Fin n → Bool) → ℝ)
    (x : Fin n → Bool) : ℝ :=
  ∑ r : Fin n → Bool, (if overlapCard S r = 1 then fourierHat f r else 0) * chi r x

/-- Fourier coefficients of `M_S^{=1} f`. -/
theorem fourierHat_singleOverlap {n : ℕ} (S : Finset (Fin n)) (f : (Fin n → Bool) → ℝ)
    (r : Fin n → Bool) :
    fourierHat (singleOverlap S f) r = if overlapCard S r = 1 then fourierHat f r else 0 :=
  fourierHat_sum_chi _ r

/-- For `i ∈ S`, the condition `r i = true ∧ |R ∩ S| = 1` is equivalent to `R ∩ S = {i}`. -/
theorem overlapSet_eq_singleton_iff {n : ℕ} {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S)
    (r : Fin n → Bool) :
    overlapSet S r = {i} ↔ r i = true ∧ overlapCard S r = 1 := by
  constructor
  · intro heq
    have hmem : i ∈ overlapSet S r := by rw [heq]; simp
    refine ⟨(Finset.mem_filter.mp hmem).2, ?_⟩
    unfold overlapCard
    rw [heq, Finset.card_singleton]
  · rintro ⟨hri, hcard⟩
    have hmem : i ∈ overlapSet S r := Finset.mem_filter.mpr ⟨hi, hri⟩
    rcases Finset.card_eq_one.mp hcard with ⟨j, hj⟩
    rw [hj] at hmem
    have hij : i = j := Finset.mem_singleton.mp hmem
    rw [hj, hij]

/-- Exact Fourier expansion of `B_i M_S^{=1} f(x)` for `i ∈ S` (Eq. (8) of BB14). -/
theorem discreteDeriv_singleOverlap {n : ℕ} {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S)
    (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    discreteDeriv i (singleOverlap S f) x =
      ∑ r : Fin n → Bool, (if overlapSet S r = {i} then fourierHat f r else 0) * chi r x := by
  rw [discreteDeriv_eq_fourier_sum]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [fourierHat_singleOverlap]
  by_cases h1 : overlapSet S r = {i}
  · rcases (overlapSet_eq_singleton_iff hi r).mp h1 with ⟨hri, hcard⟩
    simp [h1, hri, hcard]
  · by_cases hri : r i = true
    · have hncard : overlapCard S r ≠ 1 := fun hc =>
        h1 ((overlapSet_eq_singleton_iff hi r).mpr ⟨hri, hc⟩)
      simp [h1, hri, hncard]
    · simp [h1, hri]

/-- BB14 Eq. (10): the convolution kernel `P_S` constructed from a discrete measure `H`:
`P_S(x) = (∏_{i ∉ S} (1 + x_i)) ∫ ∏_{i ∈ S} (1 + γ x_i) dH(γ)`. -/
noncomputable def kernelOfMeasure {n : ℕ} (H : DiscreteMeasure) (S : Finset (Fin n))
    (x : Fin n → Bool) : ℝ :=
  H.integral (fun γ => prodKernel (fun i => if i ∈ S then γ else 1) x)

/-- Product factorization matching BB14 Eq. (10):
`P_S(x) = (∏_{i ∉ S} (1 + x_i)) · ∑_j w_j ∏_{i ∈ S} (1 + γ_j x_i)`. -/
theorem kernelOfMeasure_eq_prod_integral {n : ℕ} (H : DiscreteMeasure) (S : Finset (Fin n))
    (x : Fin n → Bool) :
    kernelOfMeasure H S x =
      (∏ i ∈ Sᶜ, (1 + sgn (x i))) *
        H.integral (fun γ => ∏ i ∈ S, (1 + γ * sgn (x i))) := by
  unfold kernelOfMeasure DiscreteMeasure.integral prodKernel
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hunion : (Finset.univ : Finset (Fin n)) = S ∪ Sᶜ := (Finset.union_compl S).symm
  have hsplit : ∏ i : Fin n, (1 + (if i ∈ S then H.point j else 1) * sgn (x i)) =
      (∏ i ∈ S, (1 + H.point j * sgn (x i))) * (∏ i ∈ Sᶜ, (1 + sgn (x i))) := by
    conv_lhs => rw [hunion]
    rw [Finset.prod_union disjoint_compl_right]
    congr 1
    · refine Finset.prod_congr rfl (fun i hi => by simp [hi])
    · refine Finset.prod_congr rfl (fun i hi => by
        have hni : i ∉ S := Finset.mem_compl.mp hi
        simp [hni])
  dsimp only
  rw [hsplit]
  ring

/-- Proposition 4.4(iii): `P_S(x) = 0` whenever some `i ∉ S` has `x_i = -1` (i.e. `x i = true`). -/
theorem kernelOfMeasure_eq_zero_of_outside {n : ℕ} (H : DiscreteMeasure) (S : Finset (Fin n))
    {x : Fin n → Bool} {i : Fin n} (hi : i ∉ S) (hxi : x i = true) :
    kernelOfMeasure H S x = 0 := by
  rw [kernelOfMeasure_eq_prod_integral]
  have hmem : i ∈ Sᶜ := Finset.mem_compl.mpr hi
  have hzero : ∏ j ∈ Sᶜ, (1 + sgn (x j)) = 0 :=
    Finset.prod_eq_zero hmem (by simp [hxi])
  rw [hzero, zero_mul]

/-- Exact Fourier coefficients of `P_S`: `P̂_S(r) = H.moment |R ∩ S|` (BB14 Section 5, p. 11). -/
theorem fourierHat_kernelOfMeasure {n : ℕ} (H : DiscreteMeasure) (S : Finset (Fin n))
    (r : Fin n → Bool) :
    fourierHat (kernelOfMeasure H S) r = H.moment (overlapCard S r) := by
  have heq : kernelOfMeasure H S =
      fun x => ∑ t : Fin n → Bool, H.moment (overlapCard S t) * chi t x := by
    funext x
    unfold kernelOfMeasure DiscreteMeasure.moment DiscreteMeasure.integral
    simp_rw [prodKernel_eq_fourier_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hprod : (∏ i : Fin n, if t i then (if i ∈ S then H.point j else 1) else 1) =
        (H.point j) ^ overlapCard S t := by
      have hrew : (∏ i : Fin n, if t i then (if i ∈ S then H.point j else 1) else 1) =
          ∏ i : Fin n, if i ∈ overlapSet S t then H.point j else 1 := by
        refine Finset.prod_congr rfl (fun i _ => ?_)
        unfold overlapSet
        by_cases hti : t i = true <;> by_cases hiS : i ∈ S <;> simp [hti, hiS]
      rw [hrew, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      congr 1
      unfold overlapCard
      congr 1
      ext i
      simp
    rw [hprod]
    ring
  rw [heq]
  exact fourierHat_sum_chi _ r

/-- **BB14 Lemma 5.4 (with repaired citation to Proposition 4.4):**
For any discrete measure `H` supported on `[-1, 1]` and any `S ⊆ [n]`, `‖P_S‖₁ ≤ ‖H‖₁`.
Moreover, if `H` is `d`-admissible, then `P_S` satisfies all three conditions of Proposition 4.4. -/
theorem bb14_lem5_4_kernel_from_measure {n d : ℕ} {H : DiscreteMeasure} (hH : IsAdmissible d H)
    (S : Finset (Fin n)) :
    (∀ r : Fin n → Bool, overlapCard S r = 1 → fourierHat (kernelOfMeasure H S) r = 1) ∧
    (∀ r : Fin n → Bool, (overlapCard S r = 0 ∨ (2 ≤ overlapCard S r ∧ overlapCard S r ≤ d)) →
      fourierHat (kernelOfMeasure H S) r = 0) ∧
    (∀ x : Fin n → Bool, ∀ i : Fin n, i ∉ S → x i = true → kernelOfMeasure H S x = 0) ∧
    l1Norm (kernelOfMeasure H S) ≤ H.l1Norm := by
  refine ⟨?_, ?_, fun _ _ hi hxi => kernelOfMeasure_eq_zero_of_outside H S hi hxi, ?_⟩
  · intro r hr
    rw [fourierHat_kernelOfMeasure, hr, hH.2.1]
  · intro r hr
    rw [fourierHat_kernelOfMeasure]
    rcases hr with h0 | ⟨h2, hd⟩
    · rw [h0, hH.1]
    · exact hH.2.2 _ h2 hd
  · unfold l1Norm kernelOfMeasure DiscreteMeasure.integral DiscreteMeasure.l1Norm
    have hpt : ∀ x : Fin n → Bool,
        |∑ j : Fin H.numAtoms, H.weight j * prodKernel (fun i => if i ∈ S then H.point j else 1) x| ≤
          ∑ j : Fin H.numAtoms,
            |H.weight j| * prodKernel (fun i => if i ∈ S then H.point j else 1) x := by
      intro x
      calc
        |∑ j : Fin H.numAtoms,
              H.weight j * prodKernel (fun i => if i ∈ S then H.point j else 1) x|
            ≤ ∑ j : Fin H.numAtoms,
                |H.weight j * prodKernel (fun i => if i ∈ S then H.point j else 1) x| :=
              Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin H.numAtoms,
              |H.weight j| * prodKernel (fun i => if i ∈ S then H.point j else 1) x := by
              refine Finset.sum_congr rfl (fun j _ => ?_)
              have hnn : 0 ≤ prodKernel (fun i => if i ∈ S then H.point j else 1) x := by
                refine prodKernel_nonneg (fun i => ?_) x
                split_ifs
                · exact H.abs_point_le_one j
                · norm_num
              rw [abs_mul, abs_of_nonneg hnn]
    calc
      unifExpect (fun x =>
          |∑ j : Fin H.numAtoms,
              H.weight j * prodKernel (fun i => if i ∈ S then H.point j else 1) x|)
          ≤ unifExpect (fun x =>
              ∑ j : Fin H.numAtoms,
                |H.weight j| * prodKernel (fun i => if i ∈ S then H.point j else 1) x) :=
            unifExpect_mono hpt
      _ = ∑ j : Fin H.numAtoms,
            |H.weight j| * unifExpect (prodKernel (fun i => if i ∈ S then H.point j else 1)) := by
            rw [unifExpect_sum]
            refine Finset.sum_congr rfl (fun j _ => unifExpect_mul_const _ _)
      _ = ∑ j : Fin H.numAtoms, |H.weight j| := by
            refine Finset.sum_congr rfl (fun j _ => by rw [unifExpect_prodKernel, mul_one])

/-- **BB14 Proposition 4.4 (repaired with exact constant `‖P_S‖₁ ≤ d` for every `d ≥ 1`):**
For every `d ≥ 1` and `S ⊆ [n]`, there exists a kernel `P_S` satisfying conditions (i)–(iii)
and `‖P_S‖₁ ≤ d`. -/
theorem bb14_prop4_4_kernel_exists {n d : ℕ} (hd : 1 ≤ d) (S : Finset (Fin n)) :
    ∃ P : (Fin n → Bool) → ℝ,
      (∀ r : Fin n → Bool, overlapCard S r = 1 → fourierHat P r = 1) ∧
      (∀ r : Fin n → Bool, (overlapCard S r = 0 ∨ (2 ≤ overlapCard S r ∧ overlapCard S r ≤ d)) →
        fourierHat P r = 0) ∧
      (∀ x : Fin n → Bool, ∀ i : Fin n, i ∉ S → x i = true → P x = 0) ∧
      l1Norm P ≤ (d : ℝ) := by
  obtain ⟨H, hH, hHnorm⟩ := bb14_lem5_3_exists_admissible hd
  obtain ⟨h1, h2, h3, h4⟩ := bb14_lem5_4_kernel_from_measure hH S
  exact ⟨kernelOfMeasure H S, h1, h2, h3, le_trans h4 hHnorm⟩

/-- Convolution identity `f ⋆ P_S = M_S^{=1} f` (Eq. (3)) for every degree-`≤ d` function `f`
and every `d`-admissible measure `H`. -/
theorem conv_kernelOfMeasure_eq_singleOverlap {n d : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : HasDegreeLe d f) {H : DiscreteMeasure} (hH : IsAdmissible d H) (S : Finset (Fin n)) :
    conv f (kernelOfMeasure H S) = singleOverlap S f := by
  rw [← fourierHat_eq_iff]
  intro r
  rw [fourierHat_conv, fourierHat_kernelOfMeasure, fourierHat_singleOverlap]
  by_cases hdeg : wt r ≤ d
  · have hov : overlapCard S r ≤ d := le_trans (overlapCard_le_wt S r) hdeg
    by_cases h1 : overlapCard S r = 1
    · rw [h1, hH.2.1]; simp
    · by_cases h0 : overlapCard S r = 0
      · rw [h0, hH.1]; simp
      · have h2 : 2 ≤ overlapCard S r := by omega
        rw [hH.2.2 _ h2 hov]; simp [h1]
  · have hlt : d < wt r := Nat.lt_of_not_le hdeg
    rw [hf r hlt]
    simp

/-- **BB14 Proposition 4.3 (exact constant `d` for ALL `d : ℕ`):**
For every `f : {0, 1}^n → ℝ` of Fourier degree at most `d` and every `S ⊆ [n]`,
`‖M_S^{=1} f‖_∞ ≤ d · ‖f‖_∞`. -/
theorem bb14_prop4_3_singleOverlap_linf {n d : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : HasDegreeLe d f) (S : Finset (Fin n)) :
    linfNorm (singleOverlap S f) ≤ (d : ℝ) * linfNorm f := by
  rcases Nat.eq_zero_or_pos d with rfl | hdpos
  · have hzero : singleOverlap S f = fun _ => 0 := by
      rw [← fourierHat_eq_iff]
      intro r
      rw [fourierHat_singleOverlap]
      have h0 : fourierHat (fun _ : Fin n → Bool => (0 : ℝ)) r = 0 := by
        unfold fourierHat
        simp only [zero_mul]
        exact unifExpect_const 0
      rw [h0]
      split_ifs with h1
      · apply hf r
        have := overlapCard_le_wt S r
        omega
      · rfl
    have hnorm0 : linfNorm (singleOverlap S f) = 0 := by
      apply le_antisymm _ (linfNorm_nonneg _)
      refine linfNorm_le_of_forall_abs_le (fun x => ?_)
      rw [hzero]; simp
    rw [hnorm0]; simp
  · obtain ⟨H, hH, hHnorm⟩ := bb14_lem5_3_exists_admissible hdpos
    rw [← conv_kernelOfMeasure_eq_singleOverlap hf hH S]
    have hl1 := (bb14_lem5_4_kernel_from_measure hH S).2.2.2
    calc
      linfNorm (conv f (kernelOfMeasure H S))
          ≤ l1Norm (kernelOfMeasure H S) * linfNorm f := linfNorm_conv_le f _
      _ ≤ H.l1Norm * linfNorm f := mul_le_mul_of_nonneg_right hl1 (linfNorm_nonneg f)
      _ ≤ (d : ℝ) * linfNorm f := mul_le_mul_of_nonneg_right hHnorm (linfNorm_nonneg f)

/-! ## Section 4: Derivative-to-Value Inequality (`Proposition 4.7`) -/

/-- **BB14 Proposition 4.7 (exact equality with total-sign hypercube repair):**
For every `f : {0, 1}^n → ℝ`, `S ⊆ [n]`, and `x ∈ {0, 1}^n`, defining `y` on `S` via the total
sign `y_i = false` (`+1`) when `0 ≤ c_i` and `y_i = true` (`-1`) when `c_i < 0` (leaving `y_i = x_i`
outside `S`, never using `Real.sign 0 = 0`) yields a genuine hypercube point `y` satisfying
`∑_{i ∈ S} |B_i M_S^{=1} f(x)| = M_S^{=1} f(y)`. -/
theorem bb14_prop4_7_sum_deriv_eq_eval {n : ℕ} (S : Finset (Fin n)) (f : (Fin n → Bool) → ℝ)
    (x : Fin n → Bool) :
    ∃ y : Fin n → Bool,
      ∑ i ∈ S, |discreteDeriv i (singleOverlap S f) x| = singleOverlap S f y := by
  let c : Fin n → ℝ := fun i =>
    ∑ r : Fin n → Bool,
      if overlapSet S r = {i} then fourierHat f r * chi (Function.update r i false) x else 0
  let y : Fin n → Bool := fun i =>
    if i ∈ S then decide (c i < 0) else x i
  refine ⟨y, ?_⟩
  -- Step 1: For every `i ∈ S`, `|B_i M_S^{=1} f(x)| = |c i| = sgn (y i) * c i`.
  have hderiv_eq : ∀ i ∈ S, |discreteDeriv i (singleOverlap S f) x| = sgn (y i) * c i := by
    intro i hi
    have hfactor : discreteDeriv i (singleOverlap S f) x = sgn (x i) * c i := by
      rw [discreteDeriv_singleOverlap hi f x]
      dsimp only [c]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      split_ifs with hset
      · have hri : r i = true := ((overlapSet_eq_singleton_iff hi r).mp hset).1
        have hchi : chi r x = sgn (x i) * chi (Function.update r i false) x := by
          have hcu := chi_update r x i (x i)
          rw [Function.update_eq_self, hri, Bool.true_and] at hcu
          exact hcu
        rw [hchi]; ring
      · simp
    rw [hfactor, abs_mul]
    have hsx : |sgn (x i)| = 1 := by cases x i <;> simp
    rw [hsx, one_mul]
    dsimp only [y]
    simp only [hi, ↓reduceIte]
    by_cases hc : c i < 0
    · simp only [hc, decide_true, sgn_true, neg_one_mul]
      exact abs_of_neg hc
    · simp only [hc, decide_false, sgn_false, one_mul]
      exact abs_of_nonneg (le_of_not_gt hc)
  -- Step 2: For `overlapSet S r = {i}`, `chi (update r i false) y = chi (update r i false) x`,
  -- so `sgn (y i) * chi (update r i false) x = chi r y`.
  have hchi_y : ∀ i ∈ S, ∀ r : Fin n → Bool, overlapSet S r = {i} →
      sgn (y i) * chi (Function.update r i false) x = chi r y := by
    intro i hi r hset
    have hri : r i = true := ((overlapSet_eq_singleton_iff hi r).mp hset).1
    have hrest : chi (Function.update r i false) x = chi (Function.update r i false) y := by
      unfold chi
      refine Finset.prod_congr rfl (fun j _ => ?_)
      by_cases hji : j = i
      · subst hji; simp
      · simp only [Function.update_of_ne hji]
        by_cases hrj : r j = true
        · have hjS : j ∉ S := by
            intro hjS
            have hmem : j ∈ overlapSet S r := Finset.mem_filter.mpr ⟨hjS, hrj⟩
            rw [hset] at hmem
            exact hji (Finset.mem_singleton.mp hmem)
          simp [y, hjS]
        · have hrf : r j = false := Bool.eq_false_iff.mpr hrj
          simp [hrf]
    rw [hrest]
    have hcu := chi_update r y i (y i)
    rw [Function.update_eq_self, hri, Bool.true_and] at hcu
    exact hcu.symm
  -- Step 3: Sum over `i ∈ S` and swap sums to recover `singleOverlap S f y`.
  rw [Finset.sum_congr rfl hderiv_eq]
  have hinner : ∑ i ∈ S, sgn (y i) * c i =
      ∑ i ∈ S, ∑ r : Fin n → Bool,
        if overlapSet S r = {i} then fourierHat f r * chi r y else 0 := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    dsimp only [c]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    split_ifs with hset
    · rw [← hchi_y i hi r hset]; ring
    · simp
  rw [hinner, Finset.sum_comm]
  unfold singleOverlap
  refine Finset.sum_congr rfl (fun r _ => ?_)
  by_cases h1 : overlapCard S r = 1
  · rcases Finset.card_eq_one.mp h1 with ⟨i₀, hi₀⟩
    have hi₀S : i₀ ∈ S := by
      have hmem : i₀ ∈ overlapSet S r := by rw [hi₀]; simp
      exact (Finset.mem_filter.mp hmem).1
    have huniq : ∀ i ∈ S, (overlapSet S r = {i}) ↔ i = i₀ := by
      intro i _
      rw [hi₀]
      constructor
      · intro h
        have : i ∈ ({i₀} : Finset (Fin n)) := by rw [h]; simp
        exact Finset.mem_singleton.mp this
      · rintro rfl; rfl
    have hsum_eq : ∑ i ∈ S, (if overlapSet S r = {i} then fourierHat f r * chi r y else 0) =
        ∑ i ∈ S, (if i = i₀ then fourierHat f r * chi r y else 0) :=
      Finset.sum_congr rfl (fun i hi => by simp [huniq i hi])
    rw [hsum_eq, Finset.sum_ite_eq' S i₀]
    simp [hi₀S, h1]
  · have hzero : ∑ i ∈ S, (if overlapSet S r = {i} then fourierHat f r * chi r y else 0) = 0 := by
      refine Finset.sum_eq_zero (fun i _ => ?_)
      have hne : overlapSet S r ≠ {i} := by
        intro heq
        apply h1
        unfold overlapCard
        rw [heq, Finset.card_singleton]
      simp [hne]
    rw [hzero]
    simp [h1]

/-- **BB14 Proposition 4.7:** For every `f`, `S ⊆ [n]`, and `x ∈ {0, 1}^n`, there exists
`y ∈ {0, 1}^n` with `∑_{i ∈ S} |B_i M_S^{=1} f(x)| ≤ M_S^{=1} f(y)`. -/
theorem bb14_prop4_7_sum_deriv_le {n : ℕ} (S : Finset (Fin n)) (f : (Fin n → Bool) → ℝ)
    (x : Fin n → Bool) :
    ∃ y : Fin n → Bool,
      ∑ i ∈ S, |discreteDeriv i (singleOverlap S f) x| ≤ singleOverlap S f y := by
  obtain ⟨y, hy⟩ := bb14_prop4_7_sum_deriv_eq_eval S f x
  exact ⟨y, le_of_eq hy⟩

/-- Expectation consequence of Proposition 4.7 (BB14 p. 8):
`∑_{i ∈ S} Inf_i(M_S^{=1} f) ≤ ‖M_S^{=1} f‖_∞`. -/
theorem sum_coordL1Inf_singleOverlap_le_linfNorm {n : ℕ} (S : Finset (Fin n))
    (f : (Fin n → Bool) → ℝ) :
    ∑ i ∈ S, coordL1Inf i (singleOverlap S f) ≤ linfNorm (singleOverlap S f) := by
  unfold coordL1Inf l1Norm
  rw [← unifExpect_sum]
  refine unifExpect_le_const (fun x => ?_)
  obtain ⟨y, hy⟩ := bb14_prop4_7_sum_deriv_le S f x
  exact le_trans hy (le_trans (le_abs_self _) (abs_le_linfNorm _ y))

end PNP.BB14SingleOverlapConvolutionCore
