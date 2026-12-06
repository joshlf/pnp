/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.ForrelationQuantumQueryCore
import PNP.RazTalAC0FourierTailCore
import PNP.GMRTV12PseudorandomRestrictCore

/-!
# Polarizing Random Walks over `[-1, 1]^n` and `CHHL '19` Fourier-Tail PRGs

This module formalizes the polarizing random walk pseudorandom generator framework of
Chattopadhyay, Hatami, Hosseini, and Lovett (*Theory of Computing* 15(10):1–26, 2019,
`doi:10.4086/toc.2019.v015a010`; preliminary version in *CCC 2018*,
`doi:10.4230/LIPIcs.CCC.2018.1`):

1. **Discrete `ℝ`-Expectation Bridge & Polarizing Walk Dynamics (`Section 1`):**
   - Bridges `GMRTV12PseudorandomRestrictCore.Dist` (`IsEpsBiased`, `IsKWiseIndep`, `aghpBitGen`)
     with `RazTalAC0FourierTailCore` (`fourierChar`, `fourierL1Level`, `multilinearExt`).
   - Defines `polarStepCoord p x s = x + p * (1 - |x|) * s` and the iterated walk `polarWalk p T`
     over `[-1, 1]^n`, proving `[-1, 1]`-invariance (`polarWalk_abs_le_one`), martingale
     unbiasedness (`polarStepCoord_expect_unbiased`, `polarStepCoord_expect_epsBiased`), and
     exact `k`-wise multilinear martingale preservation (`polarStepCoord_kWise_prod_expect`).
2. **Polarization Convergence in `O(log(n / ε) / p²)` Steps (`Section 2`):**
   - Using the quadratic potential `polarPot x = √(1 - x²)`, proves the exact 1-step
     contraction `(polarPot x₊ + polarPot x₋) / 2 ≤ (1 - p² / 32) * polarPot x` for all
     `x ∈ [-1, 1]` and `0 ≤ p ≤ 1 / 2` (`polarPot_step_avg_le`), extends it to `δ`-biased
     increments (`polarPot_step_epsBiased_le`), and derives `O(log(n / ε) / p²)` polarization
     convergence (`polarWalk_polarization_decay`) plus rounding error control
     (`polarWalkRound_expect_sub_le`).
3. **Exact Polarizing Random-Restriction Shift Identity & `CHHL '19` PRG (`Section 3`):**
   - Proves the exact restriction-shift identity `multilinearExt_polar_shift`:
     `f̃(x + p(1 - |x|)y) = ∑_ρ polarRestrictPMF x ρ * (f|_ρ)~(p · y)`.
   - Telescopes the multilinear Taylor error over `T` steps under bounded `L₁` Fourier tails
     `L_{1, k}(f|_ρ) ≤ A · t^k` (`chhl_one_step_fourier_bound`, `chhl_walk_telescoping`) and
     instantiates `aghpBitGen` at each step to construct `chhlPRG` with explicit nontrivial seed
     length `O(t² · log²(n · A · t / ε))` (`chhl19_polarizing_walk_prg_theorem`).
4. **Concrete `decide` Witnesses (`Section 4`):**
   - Rational polarizing step witnesses on `n = 2, 3` verifying invariance, martingale
     unbiasedness, and strict `1 - x²` contraction (`3 / 4 < 1`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.PolarizingRandomWalkCore

open scoped BigOperators
open PNP.ForrelationQuantumQueryCore
open PNP.RazTalAC0FourierTailCore
open PNP.NisanZuckermanExtractorCore (unifDist mapDist prodDist expect mapDist_id mapDist_comp
  prodDist_unif mapDist_unif_of_bijective)
open PNP.GMRTV12PseudorandomRestrictCore (IsKWiseIndep IsEpsBiased aghpBitGen
  aghpBitGen_isEpsBiased isKWiseIndep_expect_chi_zero kWiseGF2BitGen kWiseGF2BitGen_isKWiseIndep)

attribute [local instance 2000] Fintype.decidablePiFintype

/-- Alias for `PNP.NisanZuckermanExtractorCore.Dist`, avoiding collision with Mathlib `Dist`. -/
abbrev RatDist (α : Type) [Fintype α] : Type :=
  PNP.NisanZuckermanExtractorCore.Dist α

private theorem mapDist_prod_map {α₁ α₂ β₁ β₂ : Type}
    [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂]
    [DecidableEq β₁] [DecidableEq β₂]
    (f₁ : α₁ → β₁) (f₂ : α₂ → β₂) (D₁ : RatDist α₁) (D₂ : RatDist α₂) :
    mapDist (fun p : α₁ × α₂ => (f₁ p.1, f₂ p.2)) (prodDist D₁ D₂) =
      prodDist (mapDist f₁ D₁) (mapDist f₂ D₂) := by
  apply PNP.NisanZuckermanExtractorCore.Dist.ext
  rintro ⟨b₁, b₂⟩
  unfold mapDist prodDist
  dsimp only
  have h1 :
      (∑ x : α₁ × α₂, if (f₁ x.1, f₂ x.2) = (b₁, b₂) then D₁.p x.1 * D₂.p x.2 else 0) =
      ∑ x : α₁ × α₂,
        (if f₁ x.1 = b₁ then D₁.p x.1 else 0) * (if f₂ x.2 = b₂ then D₂.p x.2 else 0) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h₁ : f₁ p.1 = b₁ <;> by_cases h₂ : f₂ p.2 = b₂ <;> simp [h₁, h₂]
  rw [h1, Fintype.sum_prod_type, Finset.sum_mul_sum]

/-! ## Section 1: Discrete `ℝ`-Expectation Bridge and Polarizing Walk Dynamics -/

section WalkDynamics

/-- Real-valued expectation `∑ x, (D.p x : ℝ) * g x` of `g : α → ℝ` under a rational
distribution `D : RatDist α`. -/
noncomputable def distExpectR {α : Type} [Fintype α] (D : RatDist α) (g : α → ℝ) : ℝ :=
  ∑ x : α, (D.p x : ℝ) * g x

/-- Linearity of `distExpectR` with respect to addition. -/
theorem distExpectR_add {α : Type} [Fintype α] (D : RatDist α) (f g : α → ℝ) :
    distExpectR D (fun x => f x + g x) = distExpectR D f + distExpectR D g := by
  unfold distExpectR
  simp_rw [mul_add, Finset.sum_add_distrib]

/-- Linearity of `distExpectR` with respect to subtraction. -/
theorem distExpectR_sub {α : Type} [Fintype α] (D : RatDist α) (f g : α → ℝ) :
    distExpectR D (fun x => f x - g x) = distExpectR D f - distExpectR D g := by
  unfold distExpectR
  simp_rw [mul_sub, Finset.sum_sub_distrib]

/-- Scalar homogeneity of `distExpectR`. -/
theorem distExpectR_mul_const {α : Type} [Fintype α] (D : RatDist α) (c : ℝ) (f : α → ℝ) :
    distExpectR D (fun x => c * f x) = c * distExpectR D f := by
  unfold distExpectR
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => by ring

/-- Expectation of a constant under `distExpectR` equals that constant. -/
theorem distExpectR_const {α : Type} [Fintype α] (D : RatDist α) (c : ℝ) :
    distExpectR D (fun _ => c) = c := by
  unfold distExpectR
  rw [← Finset.sum_mul]
  have hsum : (∑ x : α, (D.p x : ℝ)) = 1 := by exact_mod_cast D.sum_one
  rw [hsum, one_mul]

/-- Monotonicity of `distExpectR`. -/
theorem distExpectR_mono {α : Type} [Fintype α] (D : RatDist α) {f g : α → ℝ}
    (h : ∀ x, f x ≤ g x) : distExpectR D f ≤ distExpectR D g := by
  unfold distExpectR
  refine Finset.sum_le_sum fun x _ => ?_
  exact mul_le_mul_of_nonneg_left (h x) (by exact_mod_cast D.nonneg x)

/-- Triangle inequality for `distExpectR`. -/
theorem abs_distExpectR_le {α : Type} [Fintype α] (D : RatDist α) (f : α → ℝ) :
    |distExpectR D f| ≤ distExpectR D (fun x => |f x|) := by
  unfold distExpectR
  calc
    |∑ x : α, (D.p x : ℝ) * f x|
        ≤ ∑ x : α, |(D.p x : ℝ) * f x| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x : α, (D.p x : ℝ) * |f x| := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [abs_mul, abs_of_nonneg (by exact_mod_cast D.nonneg x)]

/-- `distExpectR` over `unifDist α` equals `ForrelationQuantumQueryCore.uniformExpect`. -/
theorem distExpectR_unifDist {α : Type} [Fintype α] [Nonempty α] (g : α → ℝ) :
    distExpectR (unifDist α) g = uniformExpect g := by
  unfold distExpectR uniformExpect unifDist
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  push_cast
  ring

/-- `distExpectR (mapDist f D) g = distExpectR D (g ∘ f)`. -/
theorem distExpectR_mapDist {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (D : RatDist α) (g : β → ℝ) :
    distExpectR (mapDist f D) g = distExpectR D (fun x => g (f x)) := by
  unfold distExpectR mapDist
  dsimp only
  have h1 : ∀ y : β, ((∑ x : α, if f x = y then D.p x else 0 : ℚ) : ℝ) * g y =
      ∑ x : α, if f x = y then (D.p x : ℝ) * g (f x) else 0 := by
    intro y
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hfx : f x = y
    · simp [hfx]
    · simp [hfx]
  have h2 :
      (∑ y : β, ((∑ x : α, if f x = y then D.p x else 0 : ℚ) : ℝ) * g y) =
      ∑ y : β, ∑ x : α, if f x = y then (D.p x : ℝ) * g (f x) else 0 :=
    Finset.sum_congr rfl fun y _ => h1 y
  rw [h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [Finset.sum_ite_eq']

/-- Fubini factorization for `distExpectR` on `prodDist D₁ D₂`. -/
theorem distExpectR_prodDist {α β : Type} [Fintype α] [Fintype β]
    (D₁ : RatDist α) (D₂ : RatDist β) (g : α × β → ℝ) :
    distExpectR (prodDist D₁ D₂) g =
      distExpectR D₁ (fun a => distExpectR D₂ (fun b => g (a, b))) := by
  unfold distExpectR prodDist
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  push_cast
  ring

/-- Exact cast equality between `GMRTV12PseudorandomRestrictCore.chi` (`ℚ`) and
`RazTalAC0FourierTailCore.fourierChar` (`ℝ`). -/
theorem ratToReal_chi_eq_fourierChar {n : Nat} (S : Finset (Fin n)) (x : Fin n → Bool) :
    (PNP.GMRTV12PseudorandomRestrictCore.chi S x : ℝ) = fourierChar S x := by
  unfold PNP.GMRTV12PseudorandomRestrictCore.chi fourierChar
  push_cast
  refine Finset.prod_congr rfl fun i _ => ?_
  cases x i <;> norm_num [PNP.GMRTV12PseudorandomRestrictCore.boolSign,
    PNP.ForrelationQuantumQueryCore.boolSign]

/-- `distExpectR D (fourierChar S)` equals `(expect D (chi S) : ℝ)`. -/
theorem distExpectR_fourierChar_eq_cast {n : Nat} (D : RatDist (Fin n → Bool))
    (S : Finset (Fin n)) :
    distExpectR D (fourierChar S) =
      (expect D (PNP.GMRTV12PseudorandomRestrictCore.chi S) : ℝ) := by
  unfold distExpectR expect
  push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [ratToReal_chi_eq_fourierChar]

/-- Any `δ`-biased distribution satisfies `|distExpectR D (fourierChar S)| ≤ (δ : ℝ)`
for all `S ≠ ∅`. -/
theorem distExpectR_isEpsBiased_fourierChar {n : Nat} {D : RatDist (Fin n → Bool)} {δ : ℚ}
    (hD : IsEpsBiased D δ) {S : Finset (Fin n)} (hS : S ≠ ∅) :
    |distExpectR D (fourierChar S)| ≤ (δ : ℝ) := by
  rw [distExpectR_fourierChar_eq_cast]
  exact_mod_cast hD S hS

/-- Any `k`-wise independent distribution satisfies `distExpectR D (fourierChar S) = 0`
for all nonempty `S` with `S.card ≤ k`. -/
theorem distExpectR_isKWiseIndep_fourierChar {n : Nat} {D : RatDist (Fin n → Bool)} {k : Nat}
    (hD : IsKWiseIndep D k) {S : Finset (Fin n)} (hSk : S.card ≤ k) (hSne : S ≠ ∅) :
    distExpectR D (fourierChar S) = 0 := by
  rw [distExpectR_fourierChar_eq_cast, isKWiseIndep_expect_chi_zero hD hSk hSne]
  norm_num

/-- Single coordinate update of the `CHHL '19` polarizing random walk:
`x ↦ x + p * (1 - |x|) * s`. -/
def polarStepCoord (p x s : ℝ) : ℝ :=
  x + p * (1 - |x|) * s

/-- `[-1, 1]`-invariance of `polarStepCoord`: if `|x| ≤ 1`, `0 ≤ p ≤ 1`, and `|s| ≤ 1`,
then `|polarStepCoord p x s| ≤ 1`. -/
theorem polarStepCoord_abs_le_one {p x s : ℝ} (hx : |x| ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hs : |s| ≤ 1) : |polarStepCoord p x s| ≤ 1 := by
  unfold polarStepCoord
  have h1x : 0 ≤ 1 - |x| := sub_nonneg.mpr hx
  have hps : |p * (1 - |x|) * s| ≤ 1 - |x| := by
    rw [abs_mul, abs_mul, abs_of_nonneg hp0, abs_of_nonneg h1x]
    calc
      p * (1 - |x|) * |s| ≤ 1 * (1 - |x|) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hp1 h1x) hs (abs_nonneg s) (by linarith)
      _ = 1 - |x| := by ring
  have hps' := abs_le.mp hps
  rw [abs_le]
  constructor <;> linarith [abs_nonneg x, le_abs_self x, neg_le_abs x]

/-- `T`-step polarizing random walk over `[-1, 1]^n` starting from `X₀ = 0`, driven by a
sequence of Boolean increment vectors `ys : Fin T → (Fin n → Bool)`. -/
def polarWalk {n : Nat} (p : ℝ) : (T : Nat) → (Fin T → (Fin n → Bool)) → (Fin n → ℝ)
  | 0, _ => fun _ => 0
  | T + 1, ys => fun i =>
      polarStepCoord p
        (polarWalk p T (fun t => ys t.castSucc) i)
        (boolSign (ys (Fin.last T) i))

/-- Every coordinate of `polarWalk p T ys` remains in `[-1, 1]` whenever `0 ≤ p ≤ 1`. -/
theorem polarWalk_abs_le_one {n : Nat} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ (T : Nat) (ys : Fin T → (Fin n → Bool)) (i : Fin n), |polarWalk p T ys i| ≤ 1
  | 0, _, _ => by simp [polarWalk]
  | T + 1, ys, i => by
      dsimp only [polarWalk]
      exact polarStepCoord_abs_le_one
        (polarWalk_abs_le_one hp0 hp1 T (fun t => ys t.castSucc) i)
        hp0 hp1 (by rw [abs_boolSign])

/-- Nearest-corner Boolean rounding of `polarWalk p T ys`: maps `x_i < 0` to `true` (`-1`)
and `x_i ≥ 0` to `false` (`+1`). -/
noncomputable def polarWalkRound {n : Nat} (p : ℝ) (T : Nat)
    (ys : Fin T → (Fin n → Bool)) : Fin n → Bool := by
  classical
  exact fun i => if polarWalk p T ys i < 0 then true else false

/-- Martingale unbiasedness of a single coordinate step under any mean-zero increment. -/
theorem polarStepCoord_expect_unbiased {n : Nat} {D : RatDist (Fin n → Bool)} (p x : ℝ)
    (i : Fin n) (hzero : distExpectR D (fun y => boolSign (y i)) = 0) :
    distExpectR D (fun y => polarStepCoord p x (boolSign (y i))) = x := by
  have heq : (fun y : Fin n → Bool => polarStepCoord p x (boolSign (y i))) =
      (fun y => x + (p * (1 - |x|)) * boolSign (y i)) := by
    funext y; unfold polarStepCoord; ring
  rw [heq, distExpectR_add, distExpectR_const, distExpectR_mul_const, hzero, mul_zero,
    add_zero]

/-- Approximate martingale unbiasedness of a single coordinate step under a `δ`-biased
distribution `D`. -/
theorem polarStepCoord_expect_epsBiased {n : Nat} {D : RatDist (Fin n → Bool)} {δ : ℚ}
    (hD : IsEpsBiased D δ) {p x : ℝ} (hx : |x| ≤ 1) (hp : 0 ≤ p) (i : Fin n) :
    |distExpectR D (fun y => polarStepCoord p x (boolSign (y i))) - x| ≤
      p * (1 - |x|) * (δ : ℝ) := by
  have heq : (fun y : Fin n → Bool => polarStepCoord p x (boolSign (y i))) =
      (fun y => x + (p * (1 - |x|)) * boolSign (y i)) := by
    funext y; unfold polarStepCoord; ring
  rw [heq, distExpectR_add, distExpectR_const, distExpectR_mul_const, add_sub_cancel_left,
    abs_mul, abs_of_nonneg (mul_nonneg hp (sub_nonneg.mpr hx))]
  have hchar : (fun y : Fin n → Bool => boolSign (y i)) = fourierChar ({i} : Finset (Fin n)) := by
    funext y; unfold fourierChar; simp
  rw [hchar]
  exact mul_le_mul_of_nonneg_left
    (distExpectR_isEpsBiased_fourierChar hD (Finset.singleton_ne_empty i))
    (mul_nonneg hp (sub_nonneg.mpr hx))

/-- Exact `k`-wise multilinear martingale property: if `D` is `k`-wise independent and
`|S| ≤ k`, then `𝔼_{y ~ D}[∏_{i ∈ S} polarStepCoord p (x i) (boolSign (y i))] = ∏_{i ∈ S} x i`. -/
theorem polarStepCoord_kWise_prod_expect {n k : Nat} {D : RatDist (Fin n → Bool)}
    (hD : IsKWiseIndep D k) (p : ℝ) (x : Fin n → ℝ) {S : Finset (Fin n)} (hSk : S.card ≤ k) :
    distExpectR D (fun y => ∏ i ∈ S, polarStepCoord p (x i) (boolSign (y i))) =
      ∏ i ∈ S, x i := by
  have hexpand : ∀ y : Fin n → Bool,
      (∏ i ∈ S, polarStepCoord p (x i) (boolSign (y i))) =
        ∑ T ∈ S.powerset,
          ((∏ i ∈ S \ T, x i) * (∏ i ∈ T, p * (1 - |x i|))) * fourierChar T y := by
    intro y
    have hstep : ∀ i : Fin n, polarStepCoord p (x i) (boolSign (y i)) =
        (p * (1 - |x i|) * boolSign (y i)) + x i := fun i => by unfold polarStepCoord; ring
    simp_rw [hstep, Finset.prod_add]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hprod : ∏ i ∈ T, p * (1 - |x i|) * boolSign (y i) =
        (∏ i ∈ T, p * (1 - |x i|)) * fourierChar T y := by
      unfold fourierChar
      rw [← Finset.prod_mul_distrib]
    rw [hprod]
    ring
  simp_rw [hexpand]
  have hswap :
      distExpectR D (fun y : Fin n → Bool =>
        ∑ T ∈ S.powerset,
          ((∏ i ∈ S \ T, x i) * (∏ i ∈ T, p * (1 - |x i|))) * fourierChar T y) =
      ∑ T ∈ S.powerset,
        ((∏ i ∈ S \ T, x i) * (∏ i ∈ T, p * (1 - |x i|))) * distExpectR D (fourierChar T) := by
    unfold distExpectR
    have hmul : ∀ y : Fin n → Bool,
        (D.p y : ℝ) * ∑ T ∈ S.powerset,
          ((∏ i ∈ S \ T, x i) * (∏ i ∈ T, p * (1 - |x i|))) * fourierChar T y =
          ∑ T ∈ S.powerset,
            ((∏ i ∈ S \ T, x i) * (∏ i ∈ T, p * (1 - |x i|))) * ((D.p y : ℝ) * fourierChar T y) := by
      intro y; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun T _ => by ring
    simp_rw [hmul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [← Finset.mul_sum]
  rw [hswap]
  rw [Finset.sum_eq_single (∅ : Finset (Fin n))]
  · have h0 : distExpectR D (fourierChar (∅ : Finset (Fin n))) = 1 := by
      have hf1 : fourierChar (∅ : Finset (Fin n)) = fun _ => 1 := funext fun y => fourierChar_empty y
      rw [hf1]
      exact distExpectR_const D 1
    simp only [Finset.sdiff_empty, Finset.prod_empty, mul_one, h0]
  · intro T hT hne
    have hTsub : T ⊆ S := Finset.mem_powerset.mp hT
    have hTk : T.card ≤ k := le_trans (Finset.card_le_card hTsub) hSk
    rw [distExpectR_isKWiseIndep_fourierChar hD hTk hne, mul_zero]
  · intro hmem; exact absurd (Finset.empty_mem_powerset S) hmem

end WalkDynamics

/-! ## Section 2: Quadratic Potential Convergence & Rounding Error -/

section PolarizationConvergence

/-- Quadratic polarization potential `polarPot x = √(1 - x²)` on `[-1, 1]`. -/
noncomputable def polarPot (x : ℝ) : ℝ :=
  Real.sqrt (1 - x ^ 2)

/-- Nonnegativity of `polarPot x`. -/
theorem polarPot_nonneg (x : ℝ) : 0 ≤ polarPot x :=
  Real.sqrt_nonneg _

/-- `polarPot 0 = 1`. -/
@[simp] theorem polarPot_zero : polarPot 0 = 1 := by
  simp [polarPot]

/-- Distance to the boundary `1 - |x|` is bounded by `polarPot x` on `[-1, 1]`. -/
theorem one_sub_abs_le_polarPot {x : ℝ} (hx : |x| ≤ 1) : 1 - |x| ≤ polarPot x := by
  have hnn : 0 ≤ 1 - |x| := sub_nonneg.mpr hx
  have hsq : (1 - |x|) ^ 2 ≤ 1 - x ^ 2 := by
    have habs : |x| ^ 2 = x ^ 2 := sq_abs x
    nlinarith [abs_nonneg x]
  rw [polarPot, ← Real.sqrt_sq hnn]
  exact Real.sqrt_le_sqrt hsq

private theorem polarPot_step_avg_aux {p x u a b : ℝ}
    (hx : |x| ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (hu_eq : u = 1 - |x|)
    (ha_sq : a ^ 2 = (1 - x ^ 2 - p ^ 2 * u ^ 2) - 2 * p * x * u)
    (hb_sq : b ^ 2 = (1 - x ^ 2 - p ^ 2 * u ^ 2) + 2 * p * x * u) :
    ((a + b) / 2) ^ 2 ≤ (1 - p ^ 2 / 32) ^ 2 * (1 - x ^ 2) := by
  have hx2_le1 : x ^ 2 ≤ 1 := by
    have : |x| ^ 2 ≤ 1 := by nlinarith [abs_nonneg x]
    rwa [sq_abs] at this
  have h1x_nn : 0 ≤ 1 - x ^ 2 := by linarith
  have hu0 : 0 ≤ u := by linarith
  have hA_eq : a ^ 2 + b ^ 2 = 2 * (1 - x ^ 2 - p ^ 2 * u ^ 2) := by linarith
  by_cases hx_half : |x| ≤ 1 / 2
  · have hu_half : 1 / 2 ≤ u := by linarith
    have hpu : p ^ 2 / 4 ≤ p ^ 2 * u ^ 2 := by
      have hu2 : (4 : ℝ)⁻¹ ≤ u ^ 2 := by nlinarith
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hu2 (sq_nonneg p)
    have hp4 : 0 ≤ p ^ 4 / 1024 * (1 - x ^ 2) := by positivity
    have hp2_le : p ^ 2 / 16 * (1 - x ^ 2) ≤ p ^ 2 / 16 := by
      nlinarith [sq_nonneg p]
    have hp2_4 : p ^ 2 / 16 ≤ p ^ 2 / 4 := by linarith [sq_nonneg p]
    have hC_ge : 1 - x ^ 2 - p ^ 2 * u ^ 2 ≤ (1 - p ^ 2 / 32) ^ 2 * (1 - x ^ 2) := by
      have hC_id : (1 - p ^ 2 / 32) ^ 2 * (1 - x ^ 2) =
          1 - x ^ 2 - p ^ 2 / 16 * (1 - x ^ 2) + p ^ 4 / 1024 * (1 - x ^ 2) := by ring
      linarith
    have hcs : ((a + b) / 2) ^ 2 ≤ (a ^ 2 + b ^ 2) / 2 := by nlinarith [sq_nonneg (a - b)]
    linarith
  · push Not at hx_half
    let A : ℝ := 1 - x ^ 2 - p ^ 2 * u ^ 2
    let C : ℝ := (1 - p ^ 2 / 32) ^ 2 * (1 - x ^ 2)
    have h1x_eq : 1 - x ^ 2 = u * (1 + |x|) := by
      have hsq : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
      rw [hu_eq, hsq]; ring
    have h1x_2u : 1 - x ^ 2 ≤ 2 * u := by rw [h1x_eq]; nlinarith [abs_nonneg x]
    have h1x_sq_4u : (1 - x ^ 2) ^ 2 ≤ 4 * u ^ 2 := by
      have hnn : 0 ≤ 1 - x ^ 2 := h1x_nn
      calc
        (1 - x ^ 2) ^ 2 = (1 - x ^ 2) * (1 - x ^ 2) := sq _
        _ ≤ (2 * u) * (2 * u) := mul_le_mul h1x_2u h1x_2u hnn (by positivity)
        _ = 4 * u ^ 2 := by ring
    have hp_sq_le : p ^ 2 ≤ 1 / 4 := by nlinarith
    have h1_half : 1 / 2 ≤ (1 - p ^ 2 / 32) ^ 2 := by nlinarith
    have hA_le : A ≤ 1 - x ^ 2 := by dsimp only [A]; nlinarith [sq_nonneg (p * u)]
    have hC_le : C ≤ 1 - x ^ 2 := by
      have hsq1 : (1 - p ^ 2 / 32) ^ 2 ≤ 1 := by nlinarith
      exact mul_le_of_le_one_left h1x_nn hsq1
    have h2CA_nn : 0 ≤ 2 * C - A := by
      have hC_ge_half : (1 / 2) * (1 - x ^ 2) ≤ C :=
        mul_le_mul_of_nonneg_right h1_half h1x_nn
      linarith
    have hx2_ge : 1 / 4 ≤ x ^ 2 := by
      have : 1 / 4 ≤ |x| ^ 2 := by nlinarith
      rwa [sq_abs] at this
    have hBx : (2 * p * x * u) ^ 2 = 4 * x ^ 2 * (p ^ 2 * u ^ 2) := by ring
    have hB_ge : p ^ 2 * u ^ 2 ≤ (2 * p * x * u) ^ 2 := by
      rw [hBx]
      have hpu0 : 0 ≤ p ^ 2 * u ^ 2 := by positivity
      calc
        p ^ 2 * u ^ 2 = (4 * (1 / 4)) * (p ^ 2 * u ^ 2) := by ring
        _ ≤ (4 * x ^ 2) * (p ^ 2 * u ^ 2) :=
            mul_le_mul_of_nonneg_right (by linarith) hpu0
    have hCA_ge : -(p ^ 2 / 16) * (1 - x ^ 2) + p ^ 2 * u ^ 2 ≤ C - A := by
      have hC_id : C = 1 - x ^ 2 - (p ^ 2 / 16 - p ^ 4 / 1024) * (1 - x ^ 2) := by
        dsimp only [C]; ring
      have hp4 : 0 ≤ p ^ 4 / 1024 * (1 - x ^ 2) := by positivity
      dsimp only [A]; linarith
    have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
    have h4CA : 4 * C * (-(p ^ 2 / 16) * (1 - x ^ 2) + p ^ 2 * u ^ 2) ≤ 4 * C * (C - A) :=
      mul_le_mul_of_nonneg_left hCA_ge (by linarith)
    have h4C1x : 4 * C * (p ^ 2 / 16 * (1 - x ^ 2)) ≤ 4 * (1 - x ^ 2) * (p ^ 2 / 16 * (1 - x ^ 2)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hcomb : p ^ 2 * (1 - x ^ 2) ^ 2 / 4 ≤ p ^ 2 * u ^ 2 := by
      have := mul_le_mul_of_nonneg_left h1x_sq_4u (sq_nonneg p)
      linarith
    have h4Cpu : 0 ≤ 4 * C * (p ^ 2 * u ^ 2) := by positivity
    have hdiff_sq : (a * b) ^ 2 ≤ (2 * C - A) ^ 2 := by
      have hid1 : (a * b) ^ 2 = A ^ 2 - (2 * p * x * u) ^ 2 := by
        rw [mul_pow, ha_sq, hb_sq]; dsimp only [A]; ring
      have hid2 : (2 * C - A) ^ 2 - (A ^ 2 - (2 * p * x * u) ^ 2) =
          4 * C * (C - A) + (2 * p * x * u) ^ 2 := by ring
      have hid3 : 4 * (1 - x ^ 2) * (p ^ 2 / 16 * (1 - x ^ 2)) =
          p ^ 2 * (1 - x ^ 2) ^ 2 / 4 := by ring
      linarith
    have hab_le : a * b ≤ 2 * C - A := by
      nlinarith
    have h4 : (a + b) ^ 2 = a ^ 2 + b ^ 2 + 2 * (a * b) := by ring
    change ((a + b) / 2) ^ 2 ≤ C
    linarith [hA_eq]

/-- Exact 1-step potential contraction on symmetric `±1` steps: for all `|x| ≤ 1` and
`0 ≤ p ≤ 1 / 2`,
`(polarPot (polarStepCoord p x 1) + polarPot (polarStepCoord p x (-1))) / 2 ≤ (1 - p² / 32) * polarPot x`. -/
theorem polarPot_step_avg_le {p x : ℝ} (hx : |x| ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    (polarPot (polarStepCoord p x 1) + polarPot (polarStepCoord p x (-1))) / 2 ≤
      (1 - p ^ 2 / 32) * polarPot x := by
  let u := 1 - |x|
  let a := polarPot (polarStepCoord p x 1)
  let b := polarPot (polarStepCoord p x (-1))
  have h1x_nn : 0 ≤ 1 - x ^ 2 := by
    have : x ^ 2 ≤ 1 := by
      have : |x| ^ 2 ≤ 1 := by nlinarith [abs_nonneg x]
      rwa [sq_abs] at this
    linarith
  have hxp_le : |polarStepCoord p x 1| ≤ 1 :=
    polarStepCoord_abs_le_one hx hp0 (by linarith) (by norm_num)
  have hxm_le : |polarStepCoord p x (-1)| ≤ 1 :=
    polarStepCoord_abs_le_one hx hp0 (by linarith) (by norm_num)
  have hxp_sq_nn : 0 ≤ 1 - polarStepCoord p x 1 ^ 2 := by
    have : polarStepCoord p x 1 ^ 2 ≤ 1 := by
      have : |polarStepCoord p x 1| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (polarStepCoord p x 1)]
      rwa [sq_abs] at this
    linarith
  have hxm_sq_nn : 0 ≤ 1 - polarStepCoord p x (-1) ^ 2 := by
    have : polarStepCoord p x (-1) ^ 2 ≤ 1 := by
      have : |polarStepCoord p x (-1)| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (polarStepCoord p x (-1))]
      rwa [sq_abs] at this
    linarith
  have ha_sq : a ^ 2 = (1 - x ^ 2 - p ^ 2 * u ^ 2) - 2 * p * x * u := by
    dsimp only [a, polarPot]
    rw [Real.sq_sqrt hxp_sq_nn]
    unfold polarStepCoord; dsimp only [u]; ring
  have hb_sq : b ^ 2 = (1 - x ^ 2 - p ^ 2 * u ^ 2) + 2 * p * x * u := by
    dsimp only [b, polarPot]
    rw [Real.sq_sqrt hxm_sq_nn]
    unfold polarStepCoord; dsimp only [u]; ring
  have hsq := polarPot_step_avg_aux hx hp0 hp1 rfl ha_sq hb_sq
  have h1p32 : 0 ≤ 1 - p ^ 2 / 32 := by nlinarith
  have hrhs_sq : ((1 - p ^ 2 / 32) * polarPot x) ^ 2 = (1 - p ^ 2 / 32) ^ 2 * (1 - x ^ 2) := by
    rw [mul_pow, polarPot, Real.sq_sqrt h1x_nn]
  rw [← hrhs_sq] at hsq
  have ha0 : 0 ≤ a := polarPot_nonneg _
  have hb0 : 0 ≤ b := polarPot_nonneg _
  have hL0 : 0 ≤ (a + b) / 2 := by linarith
  have hR0 : 0 ≤ (1 - p ^ 2 / 32) * polarPot x := mul_nonneg h1p32 (polarPot_nonneg x)
  nlinarith

/-- 1-step potential contraction under any `δ`-biased distribution `D` with `0 ≤ δ ≤ p² / 128`. -/
theorem polarPot_step_epsBiased_le {n : Nat} {D : RatDist (Fin n → Bool)} {δ : ℚ}
    (hD : IsEpsBiased D δ) (hδ0 : 0 ≤ δ) {p x : ℝ} (hx : |x| ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (hδ_small : (δ : ℝ) ≤ p ^ 2 / 128) (i : Fin n) :
    distExpectR D (fun y => polarPot (polarStepCoord p x (boolSign (y i)))) ≤
      (1 - p ^ 2 / 64) * polarPot x := by
  set a := polarPot (polarStepCoord p x 1)
  set b := polarPot (polarStepCoord p x (-1))
  have hexpr : ∀ y : Fin n → Bool,
      polarPot (polarStepCoord p x (boolSign (y i))) =
        (a + b) / 2 + ((a - b) / 2) * boolSign (y i) := by
    intro y
    cases y i <;> simp [boolSign, a, b] <;> ring
  simp_rw [hexpr]
  rw [distExpectR_add, distExpectR_const, distExpectR_mul_const]
  have havg : (a + b) / 2 ≤ (1 - p ^ 2 / 32) * polarPot x :=
    polarPot_step_avg_le hx hp0 hp1
  have hab_bound : a ≤ 2 * polarPot x ∧ b ≤ 2 * polarPot x := by
    have hub : ∀ s : ℝ, |s| ≤ 1 → 1 - polarStepCoord p x s ^ 2 ≤ 4 * (1 - x ^ 2) := by
      intro s hs
      set u := 1 - |x|
      have hu0 : 0 ≤ u := sub_nonneg.mpr hx
      have h1x_eq : 1 - x ^ 2 = u * (1 + |x|) := by
        have := sq_abs x; dsimp only [u]; nlinarith
      have hstep_abs : |polarStepCoord p x s| ≤ 1 :=
        polarStepCoord_abs_le_one hx hp0 (by linarith) hs
      have hdiff_abs : |polarStepCoord p x s - x| ≤ p * u := by
        unfold polarStepCoord
        rw [add_sub_cancel_left, abs_mul, abs_mul, abs_of_nonneg hp0, abs_of_nonneg hu0]
        exact mul_le_of_le_one_right (mul_nonneg hp0 hu0) hs
      have hsum_abs : |polarStepCoord p x s + x| ≤ 2 := by
        calc
          |polarStepCoord p x s + x| ≤ |polarStepCoord p x s| + |x| := abs_add_le _ _
          _ ≤ 1 + 1 := add_le_add hstep_abs hx
          _ = 2 := by norm_num
      have hprod_le : |x ^ 2 - polarStepCoord p x s ^ 2| ≤ 2 * (p * u) := by
        rw [show x ^ 2 - polarStepCoord p x s ^ 2 =
            -(polarStepCoord p x s - x) * (polarStepCoord p x s + x) by ring,
          abs_mul, abs_neg]
        nlinarith [abs_nonneg (polarStepCoord p x s - x), abs_nonneg (polarStepCoord p x s + x)]
      have hpu_le : 2 * (p * u) ≤ 3 * (1 - x ^ 2) := by
        have hux : u ≤ 1 - x ^ 2 := by
          rw [h1x_eq]; exact le_mul_of_one_le_right hu0 (by linarith [abs_nonneg x])
        nlinarith
      linarith [(abs_le.mp hprod_le).2]
    constructor
    · dsimp only [a, polarPot]
      rw [show 2 * Real.sqrt (1 - x ^ 2) = Real.sqrt (4 * (1 - x ^ 2)) by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (hub 1 (by norm_num))
    · dsimp only [b, polarPot]
      rw [show 2 * Real.sqrt (1 - x ^ 2) = Real.sqrt (4 * (1 - x ^ 2)) by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (hub (-1) (by norm_num))
  have hdiff_le : |(a - b) / 2| ≤ 2 * polarPot x := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have ha0 : 0 ≤ a := polarPot_nonneg _
    have hb0 : 0 ≤ b := polarPot_nonneg _
    have h1 : |a - b| ≤ 2 * polarPot x :=
      abs_le.mpr ⟨by linarith [hab_bound.2, ha0], by linarith [hab_bound.1, hb0]⟩
    linarith [h1, polarPot_nonneg x]
  have hchar : (fun y : Fin n → Bool => boolSign (y i)) = fourierChar ({i} : Finset (Fin n)) := by
    funext y; unfold fourierChar; simp
  have hexp_char : |distExpectR D (fun y => boolSign (y i))| ≤ (δ : ℝ) := by
    rw [hchar]
    exact distExpectR_isEpsBiased_fourierChar hD (Finset.singleton_ne_empty i)
  have hδ_nn : (0 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ0
  have hprod_le : ((a - b) / 2) * distExpectR D (fun y => boolSign (y i)) ≤
      (2 * polarPot x) * (δ : ℝ) := by
    calc
      ((a - b) / 2) * distExpectR D (fun y => boolSign (y i))
          ≤ |((a - b) / 2) * distExpectR D (fun y => boolSign (y i))| := le_abs_self _
      _ = |(a - b) / 2| * |distExpectR D (fun y => boolSign (y i))| := abs_mul _ _
      _ ≤ (2 * polarPot x) * (δ : ℝ) :=
          mul_le_mul hdiff_le hexp_char (abs_nonneg _) (mul_nonneg (by norm_num) (polarPot_nonneg x))
  have hδ_mul : (2 * polarPot x) * (δ : ℝ) ≤ (2 * (p ^ 2 / 128)) * polarPot x := by
    have hnn : 0 ≤ polarPot x := polarPot_nonneg x
    nlinarith
  linarith

/-- Product distribution over `T` independent draws from `D : RatDist α` on `Fin T → α`. -/
def iterDist {α : Type} [Fintype α] [DecidableEq α] (D : RatDist α) :
    (T : Nat) → RatDist (Fin T → α)
  | 0 =>
      { p := fun _ => 1
        nonneg := fun _ => by norm_num
        sum_one := by simp }
  | T + 1 =>
      let e : (Fin T → α) × α ≃ (Fin (T + 1) → α) :=
        { toFun := fun pr => Fin.snoc pr.1 pr.2
          invFun := fun ys => (fun t => ys t.castSucc, ys (Fin.last T))
          left_inv := fun ⟨ys, y⟩ => by
            ext t
            · simp [Fin.snoc_castSucc]
            · simp [Fin.snoc_last]
          right_inv := fun ys => Fin.snoc_init_self ys }
      mapDist e (prodDist (iterDist D T) D)

/-- Fubini expectation formula for `iterDist D (T + 1)`. -/
theorem distExpectR_iterDist_succ {α : Type} [Fintype α] [DecidableEq α] (D : RatDist α) (T : Nat)
    (g : (Fin (T + 1) → α) → ℝ) :
    distExpectR (iterDist D (T + 1)) g =
      distExpectR (iterDist D T) (fun ys =>
        distExpectR D (fun y => g (Fin.snoc ys y))) := by
  classical
  dsimp only [iterDist]
  rw [distExpectR_mapDist, distExpectR_prodDist]
  rfl

/-- Polarization convergence theorem: after `T` steps with `δ`-biased increments
(`0 ≤ δ ≤ p² / 128`, `0 ≤ p ≤ 1 / 2`),
`∑_i 𝔼[1 - |polarWalk p T ys i|] ≤ n * (1 - p² / 64) ^ T`. -/
theorem polarWalk_polarization_decay {n : Nat} {D : RatDist (Fin n → Bool)} {δ : ℚ}
    (hD : IsEpsBiased D δ) (hδ0 : 0 ≤ δ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (hδ_small : (δ : ℝ) ≤ p ^ 2 / 128) :
    ∀ (T : Nat),
      (∑ i : Fin n, distExpectR (iterDist D T) (fun ys => polarPot (polarWalk p T ys i))) ≤
        (n : ℝ) * (1 - p ^ 2 / 64) ^ T
  | 0 => by
      have hterm : ∀ i : Fin n,
          distExpectR (iterDist D 0) (fun ys => polarPot (polarWalk p 0 ys i)) = 1 := by
        intro i
        have hzero : (fun ys : Fin 0 → (Fin n → Bool) => polarPot (polarWalk p 0 ys i)) =
            fun _ => 1 := by funext ys; simp [polarWalk]
        rw [hzero, distExpectR_const]
      simp [hterm]
  | T + 1 => by
      have ih := polarWalk_polarization_decay hD hδ0 hp0 hp1 hδ_small T
      have hstep : ∀ i : Fin n,
          distExpectR (iterDist D (T + 1)) (fun ys => polarPot (polarWalk p (T + 1) ys i)) ≤
            (1 - p ^ 2 / 64) *
              distExpectR (iterDist D T) (fun ys => polarPot (polarWalk p T ys i)) := by
        intro i
        rw [distExpectR_iterDist_succ]
        have hpt : ∀ ys : Fin T → (Fin n → Bool),
            distExpectR D (fun y => polarPot (polarWalk p (T + 1) (Fin.snoc ys y) i)) ≤
              (1 - p ^ 2 / 64) * polarPot (polarWalk p T ys i) := by
          intro ys
          have hrew : (fun y : Fin n → Bool =>
              polarPot (polarWalk p (T + 1) (Fin.snoc ys y) i)) =
              (fun y : Fin n → Bool =>
                polarPot (polarStepCoord p (polarWalk p T ys i) (boolSign (y i)))) := by
            funext y
            dsimp only [polarWalk]
            have hcast : (fun t : Fin T =>
                Fin.snoc (α := fun _ => Fin n → Bool) ys y t.castSucc) = ys := by
              funext t; simp [Fin.snoc_castSucc]
            rw [hcast, Fin.snoc_last]
          rw [hrew]
          exact polarPot_step_epsBiased_le hD hδ0
            (polarWalk_abs_le_one hp0 (by linarith) T ys i) hp0 hp1 hδ_small i
        calc
          distExpectR (iterDist D T) (fun ys =>
              distExpectR D (fun y => polarPot (polarWalk p (T + 1) (Fin.snoc ys y) i)))
              ≤ distExpectR (iterDist D T) (fun ys =>
                  (1 - p ^ 2 / 64) * polarPot (polarWalk p T ys i)) :=
                distExpectR_mono _ hpt
          _ = (1 - p ^ 2 / 64) *
                distExpectR (iterDist D T) (fun ys => polarPot (polarWalk p T ys i)) :=
              distExpectR_mul_const _ _ _
      calc
        ∑ i : Fin n, distExpectR (iterDist D (T + 1))
            (fun ys => polarPot (polarWalk p (T + 1) ys i))
            ≤ ∑ i : Fin n, (1 - p ^ 2 / 64) *
                distExpectR (iterDist D T) (fun ys => polarPot (polarWalk p T ys i)) :=
              Finset.sum_le_sum fun i _ => hstep i
        _ = (1 - p ^ 2 / 64) *
              ∑ i : Fin n, distExpectR (iterDist D T) (fun ys => polarPot (polarWalk p T ys i)) := by
            rw [← Finset.mul_sum]
        _ ≤ (1 - p ^ 2 / 64) * ((n : ℝ) * (1 - p ^ 2 / 64) ^ T) := by
            have h1p : 0 ≤ 1 - p ^ 2 / 64 := by nlinarith
            exact mul_le_mul_of_nonneg_left ih h1p
        _ = (n : ℝ) * (1 - p ^ 2 / 64) ^ (T + 1) := by rw [pow_succ']; ring

/-- Helper inequality `0 ≤ ∏ (1 - δ_i) ≤ 1` and `1 - ∏_{i ∈ s} (1 - δ_i) ≤ ∑_{i ∈ s} δ_i`. -/
private theorem one_sub_prod_aux {ι : Type} (s : Finset ι) (δ : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ δ i) (h1 : ∀ i ∈ s, δ i ≤ 1) :
    0 ≤ ∏ i ∈ s, (1 - δ i) ∧ ∏ i ∈ s, (1 - δ i) ≤ 1 ∧
      1 - ∏ i ∈ s, (1 - δ i) ≤ ∑ i ∈ s, δ i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have ha0 : 0 ≤ δ a := h0 a (Finset.mem_insert_self a s)
      have ha1 : δ a ≤ 1 := h1 a (Finset.mem_insert_self a s)
      have hs0 : ∀ i ∈ s, 0 ≤ δ i := fun i hi => h0 i (Finset.mem_insert_of_mem hi)
      have hs1 : ∀ i ∈ s, δ i ≤ 1 := fun i hi => h1 i (Finset.mem_insert_of_mem hi)
      obtain ⟨hp0, hp1, hsum⟩ := ih hs0 hs1
      refine ⟨mul_nonneg (sub_nonneg.mpr ha1) hp0, ?_, ?_⟩
      · nlinarith
      · nlinarith

/-- Helper inequality `1 - ∏_{i ∈ s} (1 - δ_i) ≤ ∑_{i ∈ s} δ_i` for `δ_i ∈ [0, 1]`. -/
theorem one_sub_prod_one_sub_le_sum {ι : Type} (s : Finset ι) (δ : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ δ i) (h1 : ∀ i ∈ s, δ i ≤ 1) :
    1 - ∏ i ∈ s, (1 - δ i) ≤ ∑ i ∈ s, δ i :=
  (one_sub_prod_aux s δ h0 h1).2.2

/-- Rounding error bound: for any `x ∈ [-1, 1]^n` and `f` with `|f z| ≤ 1`,
`|multilinearExt f x - f (fun i => if x i < 0 then true else false)| ≤ ∑ i, (1 - |x i|)`. -/
theorem multilinearExt_sub_round_le {n : Nat} {f : (Fin n → Bool) → ℝ}
    (hf : ∀ z, |f z| ≤ 1) {x : Fin n → ℝ} (hx : ∀ i, |x i| ≤ 1) :
    |multilinearExt f x - f (fun i => @ite Bool (x i < 0) (Classical.propDecidable _) true false)| ≤
      ∑ i : Fin n, (1 - |x i|) := by
  let sgn : Fin n → Bool := fun i => @ite Bool (x i < 0) (Classical.propDecidable _) true false
  have hr_nn : ∀ z : Fin n → Bool, 0 ≤ roundPMF x z := roundPMF_nonneg hx
  have hr_sum : ∑ z : Fin n → Bool, roundPMF x z = 1 := roundPMF_sum_eq_one x
  have hdiff : multilinearExt f x - f sgn =
      ∑ z : Fin n → Bool, roundPMF x z * (f z - f sgn) := by
    unfold multilinearExt
    calc
      (∑ z : Fin n → Bool, roundPMF x z * f z) - f sgn
          = (∑ z : Fin n → Bool, roundPMF x z * f z) -
              (∑ z : Fin n → Bool, roundPMF x z) * f sgn := by rw [hr_sum, one_mul]
      _ = ∑ z : Fin n → Bool, roundPMF x z * (f z - f sgn) := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun z _ => by ring
  have h1 : |multilinearExt f x - f sgn| ≤
      2 * (1 - roundPMF x sgn) := by
    rw [hdiff]
    calc
      |∑ z : Fin n → Bool, roundPMF x z * (f z - f sgn)|
          ≤ ∑ z : Fin n → Bool, |roundPMF x z * (f z - f sgn)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ z : Fin n → Bool, roundPMF x z * |f z - f sgn| := by
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [abs_mul, abs_of_nonneg (hr_nn z)]
      _ ≤ ∑ z : Fin n → Bool, roundPMF x z * (if z = sgn then 0 else 2) := by
            refine Finset.sum_le_sum fun z _ => ?_
            by_cases hz : z = sgn
            · subst hz; simp
            · simp only [hz, ↓reduceIte]
              refine mul_le_mul_of_nonneg_left ?_ (hr_nn z)
              have hfz := abs_le.mp (hf z)
              have hfs := abs_le.mp (hf sgn)
              rw [abs_le]; constructor <;> linarith
      _ = 2 * (1 - roundPMF x sgn) := by
            have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin n → Bool))
              (fun z => roundPMF x z * (if z = sgn then (0 : ℝ) else 2)) (Finset.mem_univ sgn)
            simp only [↓reduceIte, mul_zero, zero_add] at hsplit
            have hrest : ∑ z ∈ Finset.univ.erase sgn,
                roundPMF x z * (if z = sgn then (0 : ℝ) else 2) =
                2 * ∑ z ∈ Finset.univ.erase sgn, roundPMF x z := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun z hz => ?_
              have hne := (Finset.mem_erase.mp hz).1
              simp [hne]; ring
            have hsum_er : ∑ z ∈ Finset.univ.erase sgn, roundPMF x z = 1 - roundPMF x sgn := by
              have h2 := Finset.add_sum_erase (Finset.univ : Finset (Fin n → Bool))
                (roundPMF x) (Finset.mem_univ sgn)
              linarith [hr_sum]
            rw [← hsplit, hrest, hsum_er]
  have hr_sgn : roundPMF x sgn = ∏ i : Fin n, (1 - (1 - |x i|) / 2) := by
    unfold roundPMF
    refine Finset.prod_congr rfl fun i _ => ?_
    dsimp only [sgn]
    by_cases hxi : x i < 0
    · simp only [hxi, ↓reduceIte, boolSign, abs_of_neg hxi]; ring
    · simp only [hxi, Bool.false_eq_true, ↓reduceIte, boolSign, abs_of_nonneg (not_lt.mp hxi)]; ring
  have hprod_bound := one_sub_prod_one_sub_le_sum (Finset.univ : Finset (Fin n))
    (fun i => (1 - |x i|) / 2)
    (fun i _ => by linarith [hx i])
    (fun i _ => by linarith [abs_nonneg (x i)])
  rw [hr_sgn] at h1
  have hsum_half : ∑ i : Fin n, (1 - |x i|) / 2 = (∑ i : Fin n, (1 - |x i|)) / 2 := by
    rw [Finset.sum_div]
  linarith

/-- Expected rounding error of `polarWalkRound` after `T` steps. -/
theorem polarWalkRound_expect_sub_le {n : Nat} {D : RatDist (Fin n → Bool)} {δ : ℚ}
    (hD : IsEpsBiased D δ) (hδ0 : 0 ≤ δ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (hδ_small : (δ : ℝ) ≤ p ^ 2 / 128) {f : (Fin n → Bool) → ℝ} (hf : ∀ z, |f z| ≤ 1)
    (T : Nat) :
    |distExpectR (iterDist D T) (fun ys => multilinearExt f (polarWalk p T ys)) -
        distExpectR (iterDist D T) (fun ys => f (polarWalkRound p T ys))| ≤
      (n : ℝ) * (1 - p ^ 2 / 64) ^ T := by
  rw [← distExpectR_sub]
  have hle1 : |distExpectR (iterDist D T)
        (fun ys => multilinearExt f (polarWalk p T ys) - f (polarWalkRound p T ys))| ≤
      distExpectR (iterDist D T)
        (fun ys => |multilinearExt f (polarWalk p T ys) - f (polarWalkRound p T ys)|) :=
    abs_distExpectR_le _ _
  have hle2 : distExpectR (iterDist D T)
        (fun ys => |multilinearExt f (polarWalk p T ys) - f (polarWalkRound p T ys)|) ≤
      distExpectR (iterDist D T) (fun ys => ∑ i : Fin n, polarPot (polarWalk p T ys i)) := by
    refine distExpectR_mono _ fun ys => ?_
    have hround_eq : polarWalkRound p T ys =
        fun i => @ite Bool (polarWalk p T ys i < 0) (Classical.propDecidable _) true false := by
      funext i; unfold polarWalkRound; rfl
    have h1 := multilinearExt_sub_round_le hf (polarWalk_abs_le_one hp0 (by linarith) T ys)
    rw [← hround_eq] at h1
    have h2 : ∑ i : Fin n, (1 - |polarWalk p T ys i|) ≤
        ∑ i : Fin n, polarPot (polarWalk p T ys i) :=
      Finset.sum_le_sum fun i _ =>
        one_sub_abs_le_polarPot (polarWalk_abs_le_one hp0 (by linarith) T ys i)
    exact le_trans h1 h2
  have hsum : distExpectR (iterDist D T)
        (fun ys => ∑ i : Fin n, polarPot (polarWalk p T ys i)) =
      ∑ i : Fin n, distExpectR (iterDist D T) (fun ys => polarPot (polarWalk p T ys i)) := by
    unfold distExpectR
    have hmul : ∀ ys : Fin T → (Fin n → Bool),
        ((iterDist D T).p ys : ℝ) * ∑ i : Fin n, polarPot (polarWalk p T ys i) =
          ∑ i : Fin n, ((iterDist D T).p ys : ℝ) * polarPot (polarWalk p T ys i) := fun ys =>
      Finset.mul_sum _ _ _
    simp_rw [hmul]
    exact Finset.sum_comm
  exact le_trans hle1 (le_trans hle2 (hsum ▸ polarWalk_polarization_decay hD hδ0 hp0 hp1 hδ_small T))

end PolarizationConvergence

/-! ## Section 3: Polarizing Shift Identity, Fourier Telescoping, and `CHHL '19` PRG -/

section PolarizingShiftAndPRG

/-- Single-coordinate weight for `polarRestrictPMF` at center `x ∈ [-1, 1]`. -/
noncomputable def polarRestrictCoord (x : ℝ) : Option Bool → ℝ
  | none => 1 - |x|
  | some false => max x 0
  | some true => max (-x) 0

/-- Random-restriction PMF for the polarizing walk shift identity at `x ∈ [-1, 1]^n`:
each coordinate `i` stays free (`none`) with probability `1 - |x_i|`, is fixed to `false`
(`+1`) with probability `max x_i 0`, or is fixed to `true` (`-1`) with probability `max (-x_i) 0`. -/
noncomputable def polarRestrictPMF {n : Nat} (x : Fin n → ℝ) (ρ : Fin n → Option Bool) : ℝ :=
  ∏ i : Fin n, polarRestrictCoord (x i) (ρ i)

/-- `polarRestrictPMF x ρ ≥ 0` whenever `∀ i, |x i| ≤ 1`. -/
theorem polarRestrictPMF_nonneg {n : Nat} {x : Fin n → ℝ} (hx : ∀ i, |x i| ≤ 1)
    (ρ : Fin n → Option Bool) : 0 ≤ polarRestrictPMF x ρ := by
  refine Finset.prod_nonneg fun i _ => ?_
  cases ρ i with
  | none => exact sub_nonneg.mpr (hx i)
  | some b => cases b <;> simp [polarRestrictCoord]

/-- `polarRestrictPMF x` sums to `1` over all `ρ : Fin n → Option Bool`. -/
theorem polarRestrictPMF_sum_eq_one {n : Nat} (x : Fin n → ℝ) :
    ∑ ρ : Fin n → Option Bool, polarRestrictPMF x ρ = 1 := by
  unfold polarRestrictPMF
  rw [← Fintype.prod_sum (fun (i : Fin n) (o : Option Bool) => polarRestrictCoord (x i) o)]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [Fintype.sum_option, Fintype.sum_bool]
  simp only [polarRestrictCoord]
  have hmax : max (x i) 0 + max (-x i) 0 = |x i| := by
    by_cases h : 0 ≤ x i
    · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring
    · have hlt : x i < 0 := not_le.mp h
      rw [max_eq_right (le_of_lt hlt), max_eq_left (by linarith), abs_of_neg hlt]; ring
  linarith

/-- Single-coordinate character factor under `polarRestrictCoord` at `p * y`. -/
private def polarCharFactor (p y : ℝ) : Option Bool → ℝ
  | none => p * y
  | some b => boolSign b

/-- Rounding expectation of `restrictFn (fourierChar S) ρ` at `fun i => p * y i`. -/
private theorem multilinearExt_restrict_char_polar {n : Nat} (S : Finset (Fin n))
    (ρ : Fin n → Option Bool) (p : ℝ) (y : Fin n → ℝ) :
    multilinearExt (restrictFn (fourierChar S) ρ) (fun i => p * y i) =
      ∏ i ∈ S, polarCharFactor p (y i) (ρ i) := by
  unfold multilinearExt restrictFn fourierChar completeAssign
  have hterm : ∀ z : Fin n → Bool,
      roundPMF (fun i => p * y i) z * ∏ i ∈ S, boolSign ((ρ i).getD (z i)) =
        ∏ i : Fin n, ((1 + boolSign (z i) * (p * y i)) / 2 *
          (if i ∈ S then boolSign ((ρ i).getD (z i)) else 1)) := by
    intro z; unfold roundPMF
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) =>
    (1 + boolSign b * (p * y i)) / 2 * (if i ∈ S then boolSign ((ρ i).getD b) else 1))]
  have hinner : ∀ i : Fin n,
      ∑ b : Bool, (1 + boolSign b * (p * y i)) / 2 *
          (if i ∈ S then boolSign ((ρ i).getD b) else 1) =
        if i ∈ S then polarCharFactor p (y i) (ρ i) else 1 := by
    intro i
    by_cases hi : i ∈ S
    · cases hρ : ρ i with
      | none => simp [hi, hρ, polarCharFactor, boolSign]; ring
      | some c => cases c <;> (simp [hi, hρ, polarCharFactor, boolSign]; ring)
    · simp [hi, boolSign]; ring
  simp_rw [hinner]
  rw [Finset.prod_ite_mem, Finset.univ_inter]

/-- **Exact `CHHL '19` Polarizing Random-Restriction Shift Identity (`multilinearExt_polar_shift`):**
For EVERY `f : (Fin n → Bool) → ℝ`, EVERY `x, y : Fin n → ℝ`, and EVERY `p : ℝ`:
`multilinearExt f (fun i => polarStepCoord p (x i) (y i))` equals
`∑ ρ, polarRestrictPMF x ρ * multilinearExt (restrictFn f ρ) (fun i => p * y i)`. -/
theorem multilinearExt_polar_shift {n : Nat} (f : (Fin n → Bool) → ℝ)
    (x y : Fin n → ℝ) (p : ℝ) :
    multilinearExt f (fun i => polarStepCoord p (x i) (y i)) =
      ∑ ρ : Fin n → Option Bool,
        polarRestrictPMF x ρ * multilinearExt (restrictFn f ρ) (fun i => p * y i) := by
  have hchar : ∀ S : Finset (Fin n),
      ∑ ρ : Fin n → Option Bool,
        polarRestrictPMF x ρ * multilinearExt (restrictFn (fourierChar S) ρ) (fun i => p * y i) =
      ∏ i ∈ S, polarStepCoord p (x i) (y i) := by
    intro S
    simp_rw [multilinearExt_restrict_char_polar]
    have hcomb : ∀ ρ : Fin n → Option Bool,
        polarRestrictPMF x ρ * (∏ i ∈ S, polarCharFactor p (y i) (ρ i)) =
        ∏ i : Fin n, (polarRestrictCoord (x i) (ρ i) *
          (if i ∈ S then polarCharFactor p (y i) (ρ i) else 1)) := by
      intro ρ; unfold polarRestrictPMF
      rw [Finset.prod_mul_distrib]
      congr 1
      rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    simp_rw [hcomb]
    rw [← Fintype.prod_sum (fun (i : Fin n) (o : Option Bool) =>
      polarRestrictCoord (x i) o * (if i ∈ S then polarCharFactor p (y i) o else 1))]
    have hinner : ∀ i : Fin n,
        ∑ o : Option Bool,
          polarRestrictCoord (x i) o * (if i ∈ S then polarCharFactor p (y i) o else 1) =
        if i ∈ S then polarStepCoord p (x i) (y i) else 1 := by
      intro i
      rw [Fintype.sum_option, Fintype.sum_bool]
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceIte, polarRestrictCoord, polarCharFactor, boolSign, polarStepCoord]
        have hdiff : max (x i) 0 - max (-x i) 0 = x i := by
          by_cases h : 0 ≤ x i
          · rw [max_eq_left h, max_eq_right (by linarith)]; ring
          · have hlt : x i < 0 := not_le.mp h
            rw [max_eq_right (le_of_lt hlt), max_eq_left (by linarith)]; ring
        norm_num
        linarith
      · simp only [hi, Bool.false_eq_true, ↓reduceIte, mul_one, polarRestrictCoord]
        have hsum : max (x i) 0 + max (-x i) 0 = |x i| := by
          by_cases h : 0 ≤ x i
          · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring
          · have hlt : x i < 0 := not_le.mp h
            rw [max_eq_right (le_of_lt hlt), max_eq_left (by linarith), abs_of_neg hlt]; ring
        linarith
    simp_rw [hinner]
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  have hlin : ∀ ρ : Fin n → Option Bool,
      multilinearExt (restrictFn f ρ) (fun i => p * y i) =
        ∑ S : Finset (Fin n), fourierCoeff f S *
          multilinearExt (restrictFn (fourierChar S) ρ) (fun i => p * y i) := by
    intro ρ
    unfold multilinearExt restrictFn
    have h1 : ∀ z : Fin n → Bool,
        roundPMF (fun i => p * y i) z * f (completeAssign ρ z) =
          ∑ S : Finset (Fin n), fourierCoeff f S *
            (roundPMF (fun i => p * y i) z * fourierChar S (completeAssign ρ z)) := by
      intro z
      conv_lhs => rw [← fourier_inversion f (completeAssign ρ z)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Finset.mul_sum]
  rw [multilinearExt_eq_fourier]
  simp_rw [hlin, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← hchar S, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ _ => by ring

/-- Specialization of `multilinearExt_polar_shift` at `y = 0`:
`multilinearExt f x = ∑ ρ, polarRestrictPMF x ρ * uniformExpect (restrictFn f ρ)`. -/
theorem multilinearExt_eq_polar_restrict_expect {n : Nat} (f : (Fin n → Bool) → ℝ)
    (x : Fin n → ℝ) :
    multilinearExt f x =
      ∑ ρ : Fin n → Option Bool, polarRestrictPMF x ρ * uniformExpect (restrictFn f ρ) := by
  have hx0 : (fun i : Fin n => polarStepCoord 0 (x i) 0) = x := by
    funext i; unfold polarStepCoord; ring
  have hshift := multilinearExt_polar_shift f x (fun _ => 0) 0
  rw [hx0] at hshift
  simp_rw [zero_mul, multilinearExt_zero] at hshift
  exact hshift

/-- Geometric sum bound `∑_{k ∈ [1..n]} r ^ k ≤ 2 * r` whenever `0 ≤ r ≤ 1 / 2`. -/
theorem geom_sum_one_to_n_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) (N : Nat) :
    ∑ k ∈ (Finset.range (N + 1)).filter (fun k => 1 ≤ k), r ^ k ≤ 2 * r := by
  have hgeom : ∀ K : Nat, ∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ j ≤ 2 := by
    intro K
    induction K with
    | zero => norm_num
    | succ K _ =>
        have hid : (1 - (1 / 2 : ℝ)) * ∑ j ∈ Finset.range (K + 1), (1 / 2 : ℝ) ^ j =
            1 - (1 / 2 : ℝ) ^ (K + 1) := by
          have := mul_geom_sum (1 / 2 : ℝ) (K + 1)
          linarith
        have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (K + 1) := by positivity
        linarith
  have hmap :
      ∑ k ∈ (Finset.range (N + 1)).filter (fun k => 1 ≤ k), r ^ k =
        ∑ j ∈ ((Finset.range (N + 1)).filter (fun k => 1 ≤ k)).image (fun k => k - 1),
          r ^ (j + 1) := by
    symm
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [Nat.sub_add_cancel (Finset.mem_filter.mp hk).2]
    · intro a ha b hb hab
      dsimp only at hab
      have ha1 := (Finset.mem_filter.mp ha).2
      have hb1 := (Finset.mem_filter.mp hb).2
      omega
  rw [hmap]
  have himg_sub :
      ((Finset.range (N + 1)).filter (fun k => 1 ≤ k)).image (fun k => k - 1) ⊆
        Finset.range (N + 1) := by
    intro j hj
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
    have hkN : k < N + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
    exact Finset.mem_range.mpr (by omega)
  calc
    ∑ j ∈ ((Finset.range (N + 1)).filter (fun k => 1 ≤ k)).image (fun k => k - 1), r ^ (j + 1)
        ≤ ∑ j ∈ Finset.range (N + 1), r ^ (j + 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ => by positivity
    _ = r * ∑ j ∈ Finset.range (N + 1), r ^ j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by rw [pow_succ']
    _ ≤ r * ∑ j ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ j :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun j _ => pow_le_pow_left₀ hr0 hr1 j) hr0
    _ ≤ r * 2 := mul_le_mul_of_nonneg_left (hgeom (N + 1)) hr0
    _ = 2 * r := by ring

/-- Single-restriction Fourier Taylor bound for `g` with `∀ k ≥ 1, fourierL1Level g k ≤ A * t ^ k`
under any `δ`-biased distribution `D` (`0 ≤ δ`). -/
theorem restricted_taylor_epsBiased_bound {n : Nat} {D : RatDist (Fin n → Bool)} {δ : ℚ}
    (hD : IsEpsBiased D δ) (hδ0 : 0 ≤ δ) {g : (Fin n → Bool) → ℝ} {A t p : ℝ}
    (hA : 0 ≤ A) (ht : 0 ≤ t) (hp : 0 ≤ p) (hpt : p * t ≤ 1 / 2)
    (hL1 : ∀ k : Nat, 1 ≤ k → fourierL1Level g k ≤ A * t ^ k) :
    |distExpectR D (fun y => multilinearExt g (fun i => p * boolSign (y i))) -
        uniformExpect g| ≤ 2 * A * (p * t) * (δ : ℝ) := by
  have hexpand : ∀ y : Fin n → Bool,
      multilinearExt g (fun i => p * boolSign (y i)) - uniformExpect g =
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card ≠ 0),
          fourierCoeff g S * p ^ S.card * fourierChar S y := by
    intro y
    rw [multilinearExt_eq_fourier, ← fourierCoeff_empty]
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Finset (Fin n)))
      (fun S => fourierCoeff g S * ∏ i ∈ S, (p * boolSign (y i))) (Finset.mem_univ ∅)
    have herase : (Finset.univ : Finset (Finset (Fin n))).erase ∅ =
        (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card ≠ 0) := by
      ext S; simp [Finset.card_eq_zero]
    rw [herase] at hsplit
    simp only [Finset.prod_empty, mul_one] at hsplit
    have hprod_eq : ∀ S : Finset (Fin n),
        fourierCoeff g S * (∏ _i ∈ S, p * boolSign (y _i)) =
          fourierCoeff g S * p ^ S.card * fourierChar S y := by
      intro S
      unfold fourierChar
      rw [Finset.prod_mul_distrib, Finset.prod_const]
      ring
    simp_rw [hprod_eq] at hsplit ⊢
    linarith
  have hsub_eq : distExpectR D (fun y => multilinearExt g (fun i => p * boolSign (y i))) -
      uniformExpect g =
      distExpectR D (fun y => multilinearExt g (fun i => p * boolSign (y i)) - uniformExpect g) := by
    rw [distExpectR_sub, distExpectR_const]
  rw [hsub_eq]
  simp_rw [hexpand]
  have hswap :
      distExpectR D (fun y : Fin n → Bool =>
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card ≠ 0),
          fourierCoeff g S * p ^ S.card * fourierChar S y) =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card ≠ 0),
        fourierCoeff g S * p ^ S.card * distExpectR D (fourierChar S) := by
    unfold distExpectR
    have hmul : ∀ y : Fin n → Bool,
        (D.p y : ℝ) * ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card ≠ 0),
          fourierCoeff g S * p ^ S.card * fourierChar S y =
          ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card ≠ 0),
            fourierCoeff g S * p ^ S.card * ((D.p y : ℝ) * fourierChar S y) := by
      intro y; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S _ => by ring
    simp_rw [hmul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Finset.mul_sum]
  rw [hswap]
  have hgroup :
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card ≠ 0),
          fourierCoeff g S * p ^ S.card * distExpectR D (fourierChar S) =
        ∑ k ∈ (Finset.range (n + 1)).filter (fun k => 1 ≤ k),
          ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k),
            fourierCoeff g S * p ^ k * distExpectR D (fourierChar S) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card)]
    · refine Finset.sum_congr rfl fun k hk => ?_
      refine Finset.sum_congr ?_ fun S hS => ?_
      · ext S
        have hk1 : 1 ≤ k := (Finset.mem_filter.mp hk).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨by omega, h⟩⟩
      · have hSk : S.card = k := (Finset.mem_filter.mp hS).2
        rw [hSk]
    · intro S hS
      have hne : S.card ≠ 0 := (Finset.mem_filter.mp hS).2
      have hle : S.card ≤ n := by
        simpa [Fintype.card_fin] using Finset.card_le_univ S
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by omega⟩
  rw [hgroup]
  have hδ_nn : (0 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ0
  have hterm_k : ∀ k ∈ (Finset.range (n + 1)).filter (fun k => 1 ≤ k),
      |∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k),
          fourierCoeff g S * p ^ k * distExpectR D (fourierChar S)| ≤
        A * (p * t) ^ k * (δ : ℝ) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_filter.mp hk).2
    calc
      |∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k),
          fourierCoeff g S * p ^ k * distExpectR D (fourierChar S)|
          ≤ ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k),
              |fourierCoeff g S * p ^ k * distExpectR D (fourierChar S)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k),
              |fourierCoeff g S| * (p ^ k * (δ : ℝ)) := by
            refine Finset.sum_le_sum fun S hS => ?_
            have hSc : S.card = k := (Finset.mem_filter.mp hS).2
            have hSne : S ≠ ∅ := by
              intro h0; rw [h0, Finset.card_empty] at hSc; omega
            rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hp k), mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (distExpectR_isEpsBiased_fourierChar hD hSne)
                (pow_nonneg hp k)) (abs_nonneg _)
      _ = fourierL1Level g k * (p ^ k * (δ : ℝ)) := by
            rw [← Finset.sum_mul]; rfl
      _ ≤ (A * t ^ k) * (p ^ k * (δ : ℝ)) :=
            mul_le_mul_of_nonneg_right (hL1 k hk1) (by positivity)
      _ = A * (p * t) ^ k * (δ : ℝ) := by rw [mul_pow]; ring
  calc
    |∑ k ∈ (Finset.range (n + 1)).filter (fun k => 1 ≤ k),
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k),
          fourierCoeff g S * p ^ k * distExpectR D (fourierChar S)|
        ≤ ∑ k ∈ (Finset.range (n + 1)).filter (fun k => 1 ≤ k),
            |∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k),
              fourierCoeff g S * p ^ k * distExpectR D (fourierChar S)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ (Finset.range (n + 1)).filter (fun k => 1 ≤ k), A * (p * t) ^ k * (δ : ℝ) :=
          Finset.sum_le_sum hterm_k
    _ = A * (δ : ℝ) * ∑ k ∈ (Finset.range (n + 1)).filter (fun k => 1 ≤ k), (p * t) ^ k := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    _ ≤ A * (δ : ℝ) * (2 * (p * t)) :=
          mul_le_mul_of_nonneg_left (geom_sum_one_to_n_le (mul_nonneg hp ht) hpt n)
            (mul_nonneg hA hδ_nn)
    _ = 2 * A * (p * t) * (δ : ℝ) := by ring

/-- **Single-Step `CHHL '19` Polarizing-Walk Fourier Bound:**
If `∀ ρ, ∀ k ≥ 1, fourierL1Level (restrictFn f ρ) k ≤ A * t ^ k` and `∀ i, |x i| ≤ 1`,
then one step `polarStepCoord p (x i) (boolSign (y i))` under any `δ`-biased `D` shifts
`multilinearExt f x` by at most `2 * A * (p * t) * δ`. -/
theorem chhl_one_step_fourier_bound {n : Nat} {D : RatDist (Fin n → Bool)} {δ : ℚ}
    (hD : IsEpsBiased D δ) (hδ0 : 0 ≤ δ) {f : (Fin n → Bool) → ℝ} {A t p : ℝ}
    (hA : 0 ≤ A) (ht : 0 ≤ t) (hp : 0 ≤ p) (hpt : p * t ≤ 1 / 2)
    (hL1 : ∀ (ρ : Fin n → Option Bool) (k : Nat), 1 ≤ k →
      fourierL1Level (restrictFn f ρ) k ≤ A * t ^ k)
    {x : Fin n → ℝ} (hx : ∀ i, |x i| ≤ 1) :
    |distExpectR D (fun y => multilinearExt f (fun i => polarStepCoord p (x i) (boolSign (y i)))) -
        multilinearExt f x| ≤ 2 * A * (p * t) * (δ : ℝ) := by
  have h1 : ∀ y : Fin n → Bool,
      multilinearExt f (fun i => polarStepCoord p (x i) (boolSign (y i))) =
        ∑ ρ : Fin n → Option Bool,
          polarRestrictPMF x ρ * multilinearExt (restrictFn f ρ) (fun i => p * boolSign (y i)) :=
    fun y => multilinearExt_polar_shift f x (fun i => boolSign (y i)) p
  simp_rw [h1]
  have hswap :
      distExpectR D (fun y : Fin n → Bool =>
        ∑ ρ : Fin n → Option Bool,
          polarRestrictPMF x ρ *
            multilinearExt (restrictFn f ρ) (fun i => p * boolSign (y i))) =
      ∑ ρ : Fin n → Option Bool,
        polarRestrictPMF x ρ *
          distExpectR D (fun y => multilinearExt (restrictFn f ρ) (fun i => p * boolSign (y i))) := by
    unfold distExpectR
    have hmul : ∀ y : Fin n → Bool,
        (D.p y : ℝ) * ∑ ρ : Fin n → Option Bool,
          polarRestrictPMF x ρ * multilinearExt (restrictFn f ρ) (fun i => p * boolSign (y i)) =
          ∑ ρ : Fin n → Option Bool,
            polarRestrictPMF x ρ *
              ((D.p y : ℝ) * multilinearExt (restrictFn f ρ) (fun i => p * boolSign (y i))) := by
      intro y; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ρ _ => by ring
    simp_rw [hmul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [← Finset.mul_sum]
  rw [hswap, multilinearExt_eq_polar_restrict_expect f x, ← Finset.sum_sub_distrib]
  have hsub_term : ∀ ρ : Fin n → Option Bool,
      polarRestrictPMF x ρ *
          distExpectR D (fun y => multilinearExt (restrictFn f ρ) (fun i => p * boolSign (y i))) -
        polarRestrictPMF x ρ * uniformExpect (restrictFn f ρ) =
      polarRestrictPMF x ρ *
        (distExpectR D (fun y => multilinearExt (restrictFn f ρ) (fun i => p * boolSign (y i))) -
          uniformExpect (restrictFn f ρ)) := fun _ => by ring
  simp_rw [hsub_term]
  calc
    |∑ ρ : Fin n → Option Bool, polarRestrictPMF x ρ *
        (distExpectR D (fun y => multilinearExt (restrictFn f ρ) (fun i => p * boolSign (y i))) -
          uniformExpect (restrictFn f ρ))|
        ≤ ∑ ρ : Fin n → Option Bool, |polarRestrictPMF x ρ *
            (distExpectR D (fun y =>
                multilinearExt (restrictFn f ρ) (fun i => p * boolSign (y i))) -
              uniformExpect (restrictFn f ρ))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ρ : Fin n → Option Bool, polarRestrictPMF x ρ * (2 * A * (p * t) * (δ : ℝ)) := by
          refine Finset.sum_le_sum fun ρ _ => ?_
          rw [abs_mul, abs_of_nonneg (polarRestrictPMF_nonneg hx ρ)]
          exact mul_le_mul_of_nonneg_left
            (restricted_taylor_epsBiased_bound hD hδ0 hA ht hp hpt (hL1 ρ))
            (polarRestrictPMF_nonneg hx ρ)
    _ = (∑ ρ : Fin n → Option Bool, polarRestrictPMF x ρ) * (2 * A * (p * t) * (δ : ℝ)) := by
          rw [← Finset.sum_mul]
    _ = 2 * A * (p * t) * (δ : ℝ) := by rw [polarRestrictPMF_sum_eq_one, one_mul]

/-- Multi-step error telescoping for `multilinearExt f (polarWalk p T ys)` over `T` steps. -/
theorem chhl_walk_telescoping {n : Nat} {D : RatDist (Fin n → Bool)} {δ : ℚ}
    (hD : IsEpsBiased D δ) (hδ0 : 0 ≤ δ) {f : (Fin n → Bool) → ℝ} {A t p : ℝ}
    (hA : 0 ≤ A) (ht : 0 ≤ t) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hpt : p * t ≤ 1 / 2)
    (hL1 : ∀ (ρ : Fin n → Option Bool) (k : Nat), 1 ≤ k →
      fourierL1Level (restrictFn f ρ) k ≤ A * t ^ k) :
    ∀ T : Nat,
      |distExpectR (iterDist D T) (fun ys => multilinearExt f (polarWalk p T ys)) -
          uniformExpect f| ≤ (T : ℝ) * (2 * A * (p * t) * (δ : ℝ))
  | 0 => by
      have hzero : (fun ys : Fin 0 → (Fin n → Bool) => multilinearExt f (polarWalk p 0 ys)) =
          fun _ => uniformExpect f := by
        funext ys
        change multilinearExt f (fun _ => 0) = uniformExpect f
        exact multilinearExt_zero f
      rw [hzero, distExpectR_const, sub_self, abs_zero]
      simp
  | T + 1 => by
      have ih := chhl_walk_telescoping hD hδ0 hA ht hp0 hp1 hpt hL1 T
      rw [distExpectR_iterDist_succ]
      have hrew : ∀ (ys : Fin T → (Fin n → Bool)) (y : Fin n → Bool),
          multilinearExt f (polarWalk p (T + 1) (Fin.snoc ys y)) =
            multilinearExt f (fun i => polarStepCoord p (polarWalk p T ys i) (boolSign (y i))) := by
        intro ys y
        congr 1; funext i
        dsimp only [polarWalk]
        have hcast : (fun s : Fin T =>
            Fin.snoc (α := fun _ => Fin n → Bool) ys y s.castSucc) = ys := by
          funext s; simp [Fin.snoc_castSucc]
        rw [hcast, Fin.snoc_last]
      simp_rw [hrew]
      have hstep_pt : ∀ ys : Fin T → (Fin n → Bool),
          |distExpectR D (fun y =>
              multilinearExt f (fun i => polarStepCoord p (polarWalk p T ys i) (boolSign (y i)))) -
            multilinearExt f (polarWalk p T ys)| ≤ 2 * A * (p * t) * (δ : ℝ) := by
        intro ys
        exact chhl_one_step_fourier_bound hD hδ0 hA ht hp0 hpt hL1
          (polarWalk_abs_le_one hp0 hp1 T ys)
      have hstep :
          |distExpectR (iterDist D T) (fun ys => distExpectR D (fun y =>
              multilinearExt f (fun i => polarStepCoord p (polarWalk p T ys i) (boolSign (y i))))) -
            distExpectR (iterDist D T) (fun ys => multilinearExt f (polarWalk p T ys))| ≤
            2 * A * (p * t) * (δ : ℝ) := by
        rw [← distExpectR_sub]
        calc
          |distExpectR (iterDist D T) (fun ys =>
              distExpectR D (fun y => multilinearExt f
                (fun i => polarStepCoord p (polarWalk p T ys i) (boolSign (y i)))) -
              multilinearExt f (polarWalk p T ys))|
              ≤ distExpectR (iterDist D T) (fun ys =>
                  |distExpectR D (fun y => multilinearExt f
                      (fun i => polarStepCoord p (polarWalk p T ys i) (boolSign (y i)))) -
                    multilinearExt f (polarWalk p T ys)|) := abs_distExpectR_le _ _
          _ ≤ distExpectR (iterDist D T) (fun _ => 2 * A * (p * t) * (δ : ℝ)) :=
              distExpectR_mono _ hstep_pt
          _ = 2 * A * (p * t) * (δ : ℝ) := distExpectR_const _ _
      have htri := abs_add_le
        (distExpectR (iterDist D T) (fun ys => distExpectR D (fun y => multilinearExt f
          (fun i => polarStepCoord p (polarWalk p T ys i) (boolSign (y i))))) -
          distExpectR (iterDist D T) (fun ys => multilinearExt f (polarWalk p T ys)))
        (distExpectR (iterDist D T) (fun ys => multilinearExt f (polarWalk p T ys)) -
          uniformExpect f)
      have hsum_eq :
          (distExpectR (iterDist D T) (fun ys => distExpectR D (fun y => multilinearExt f
            (fun i => polarStepCoord p (polarWalk p T ys i) (boolSign (y i))))) -
            distExpectR (iterDist D T) (fun ys => multilinearExt f (polarWalk p T ys))) +
          (distExpectR (iterDist D T) (fun ys => multilinearExt f (polarWalk p T ys)) -
            uniformExpect f) =
          distExpectR (iterDist D T) (fun ys => distExpectR D (fun y => multilinearExt f
            (fun i => polarStepCoord p (polarWalk p T ys i) (boolSign (y i))))) -
            uniformExpect f := by ring
      rw [hsum_eq] at htri
      calc
        |distExpectR (iterDist D T) (fun ys => distExpectR D (fun y => multilinearExt f
            (fun i => polarStepCoord p (polarWalk p T ys i) (boolSign (y i))))) -
            uniformExpect f|
            ≤ 2 * A * (p * t) * (δ : ℝ) + (T : ℝ) * (2 * A * (p * t) * (δ : ℝ)) :=
              le_trans htri (add_le_add hstep ih)
        _ = ((T + 1 : Nat) : ℝ) * (2 * A * (p * t) * (δ : ℝ)) := by push_cast; ring

/-- Number of polarizing-walk steps `T = 256 * t^2 * (clog₂(4 * n * invEps + 2) + 2)`. -/
def chhlSteps (n tNat invEps : Nat) : Nat :=
  256 * tNat ^ 2 * (Nat.clog 2 (4 * n * invEps + 2) + 2)

/-- Bit-precision parameter `d` for the per-step `aghpBitGen` small-bias generator. -/
def chhlStepD (n A_nat tNat invEps : Nat) : Nat :=
  Nat.clog 2 (8 * chhlSteps n tNat invEps * n * A_nat * invEps + 512 * n * tNat ^ 2 + 2) + 8

/-- Explicit seed length `chhlSeedLen n A_nat tNat invEps = T * (2 * d)` of the `CHHL '19` PRG. -/
def chhlSeedLen (n A_nat tNat invEps : Nat) : Nat :=
  chhlSteps n tNat invEps * (2 * chhlStepD n A_nat tNat invEps)

/-- Decode a flat Boolean seed of length `T * (2 * d)` into `T` blocks of length `2 * d`. -/
def chhlSplitSeed (T d : Nat) (seed : Fin (T * (2 * d)) → Bool) :
    Fin T → Fin (2 * d) → Bool :=
  fun r j => seed ⟨r.1 * (2 * d) + j.1, by
    have h1 : r.1 * (2 * d) + j.1 < r.1 * (2 * d) + 2 * d := Nat.add_lt_add_left j.isLt _
    have h2 : r.1 * (2 * d) + 2 * d = (r.1 + 1) * (2 * d) := by ring
    have h3 : (r.1 + 1) * (2 * d) ≤ T * (2 * d) := Nat.mul_le_mul_right (2 * d) r.isLt
    omega⟩

/-- Explicit `CHHL '19` polarizing random walk pseudorandom generator stretching
`chhlSeedLen n A_nat tNat invEps` bits to `n` bits. -/
noncomputable def chhlPRG (n A_nat tNat invEps : Nat)
    (seed : Fin (chhlSeedLen n A_nat tNat invEps) → Bool) : Fin n → Bool :=
  let T := chhlSteps n tNat invEps
  let d := chhlStepD n A_nat tNat invEps
  have hd : 0 < d := by dsimp only [d, chhlStepD]; omega
  let p : ℝ := 1 / (2 * ((max tNat 1 : Nat) : ℝ))
  let blocks := chhlSplitSeed T d seed
  let ys : Fin T → (Fin n → Bool) := fun r => aghpBitGen d n hd (blocks r)
  polarWalkRound p T ys

/-- `chhlSplitSeed` maps the uniform seed distribution to
`iterDist (unifDist (Fin (2 * d) → Bool)) T`. -/
theorem mapDist_chhlSplitSeed_unif (T d : Nat) :
    mapDist (chhlSplitSeed T d) (unifDist (Fin (T * (2 * d)) → Bool)) =
      iterDist (unifDist (Fin (2 * d) → Bool)) T := by
  induction T with
  | zero =>
      apply PNP.NisanZuckermanExtractorCore.Dist.ext
      intro x
      have huniq : ∀ y : Fin 0 → (Fin (2 * d) → Bool), y = x := fun y => funext fun i => i.elim0
      have hcard : Fintype.card (Fin (0 * (2 * d)) → Bool) = 1 := by simp
      unfold mapDist iterDist unifDist
      dsimp only
      have huniq0 : ∀ a : Fin (0 * (2 * d)) → Bool, chhlSplitSeed 0 d a = x :=
        fun a => funext fun i => i.elim0
      simp only [huniq0, ↓reduceIte, Finset.sum_const, Finset.card_univ, hcard, Nat.cast_one,
        inv_one, nsmul_eq_mul, mul_one]
  | succ T ih =>
      let eProd : (Fin (T * (2 * d)) → Bool) × (Fin (2 * d) → Bool) ≃
          (Fin ((T + 1) * (2 * d)) → Bool) :=
        { toFun := fun pr idx =>
            if h : idx.1 < T * (2 * d) then pr.1 ⟨idx.1, h⟩
            else pr.2 ⟨idx.1 - T * (2 * d), by
              have hlt : idx.1 < (T + 1) * (2 * d) := idx.isLt
              have hmul : (T + 1) * (2 * d) = T * (2 * d) + 2 * d := by ring
              omega⟩
          invFun := fun s =>
            (fun i => s ⟨i.1, by
              have hi : i.1 < T * (2 * d) := i.isLt
              rw [Nat.add_mul, one_mul]; omega⟩,
             fun j => s ⟨T * (2 * d) + j.1, by
              have hj : j.1 < 2 * d := j.isLt
              rw [Nat.add_mul, one_mul]; omega⟩)
          left_inv := fun ⟨s₁, s₂⟩ => by
            ext i
            · simp [i.isLt]
            · have hnot : ¬ (T * (2 * d) + i.1 < T * (2 * d)) := by omega
              simp [hnot]
          right_inv := fun s => by
            funext idx
            by_cases h : idx.1 < T * (2 * d)
            · simp [h]
            · simp [h]
              congr 1; ext; dsimp; omega }
      have heq_fn : (fun pr : (Fin (T * (2 * d)) → Bool) × (Fin (2 * d) → Bool) =>
          chhlSplitSeed (T + 1) d (eProd pr)) =
          (fun pr => Fin.snoc (chhlSplitSeed T d pr.1) pr.2) := by
        funext ⟨s₁, s₂⟩ r j
        by_cases hr : r.1 < T
        · have hr' : r = Fin.castSucc ⟨r.1, hr⟩ := by ext; rfl
          rw [hr', Fin.snoc_castSucc]
          unfold chhlSplitSeed eProd
          have hlt : r.1 * (2 * d) + j.1 < T * (2 * d) := by
            have h1 : r.1 * (2 * d) + j.1 < (r.1 + 1) * (2 * d) := by
              have hj := j.isLt; nlinarith
            have h2 : (r.1 + 1) * (2 * d) ≤ T * (2 * d) := Nat.mul_le_mul_right _ hr
            omega
          simp [hlt]
        · have hr_eq : r = Fin.last T := by
            ext; have hrl := r.isLt; rw [Fin.val_last]; omega
          rw [hr_eq, Fin.snoc_last]
          unfold chhlSplitSeed eProd
          have hnot : ¬ (T * (2 * d) + j.1 < T * (2 * d)) := by omega
          simp [hnot]
      have hunif_e : mapDist eProd
          (prodDist (unifDist (Fin (T * (2 * d)) → Bool)) (unifDist (Fin (2 * d) → Bool))) =
          unifDist (Fin ((T + 1) * (2 * d)) → Bool) := by
        have hprod : prodDist (unifDist (Fin (T * (2 * d)) → Bool))
            (unifDist (Fin (2 * d) → Bool)) =
            unifDist ((Fin (T * (2 * d)) → Bool) × (Fin (2 * d) → Bool)) := prodDist_unif
        rw [hprod]
        exact mapDist_unif_of_bijective eProd eProd.bijective
      rw [← hunif_e, mapDist_comp, heq_fn]
      let eSnoc : (Fin T → (Fin (2 * d) → Bool)) × (Fin (2 * d) → Bool) ≃
          (Fin (T + 1) → (Fin (2 * d) → Bool)) :=
        { toFun := fun pr => Fin.snoc pr.1 pr.2
          invFun := fun ys => (fun t => ys t.castSucc, ys (Fin.last T))
          left_inv := fun ⟨ys, y⟩ => by
            ext t
            · simp [Fin.snoc_castSucc]
            · simp [Fin.snoc_last]
          right_inv := fun ys => Fin.snoc_init_self ys }
      have hfactor : (fun pr : (Fin (T * (2 * d)) → Bool) × (Fin (2 * d) → Bool) =>
          Fin.snoc (chhlSplitSeed T d pr.1) pr.2) =
          fun pr => eSnoc (chhlSplitSeed T d pr.1, id pr.2) := rfl
      have hcomp := mapDist_comp eSnoc
        (fun pr : (Fin (T * (2 * d)) → Bool) × (Fin (2 * d) → Bool) =>
          (chhlSplitSeed T d pr.1, id pr.2))
        (prodDist (unifDist (Fin (T * (2 * d)) → Bool)) (unifDist (Fin (2 * d) → Bool)))
      rw [hfactor, ← hcomp, mapDist_prod_map (chhlSplitSeed T d) id, ih, mapDist_id]
      rfl

/-- Mapping `iterDist D T` under componentwise `g` equals `iterDist (mapDist g D) T`. -/
theorem mapDist_iterDist_comp {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (g : α → β) (D : RatDist α) :
    ∀ T : Nat, mapDist (fun (ys : Fin T → α) (t : Fin T) => g (ys t)) (iterDist D T) =
      iterDist (mapDist g D) T
  | 0 => by
      apply PNP.NisanZuckermanExtractorCore.Dist.ext
      intro x
      have huniq : ∀ y : Fin 0 → α, (fun t => g (y t)) = x := fun _ => funext fun i => i.elim0
      unfold mapDist iterDist
      simp [huniq]
  | T + 1 => by
      have ih := mapDist_iterDist_comp g D T
      let eA : (Fin T → α) × α ≃ (Fin (T + 1) → α) :=
        { toFun := fun pr => Fin.snoc pr.1 pr.2
          invFun := fun ys => (fun t => ys t.castSucc, ys (Fin.last T))
          left_inv := fun ⟨ys, y⟩ => by
            ext t
            · simp [Fin.snoc_castSucc]
            · simp [Fin.snoc_last]
          right_inv := fun ys => Fin.snoc_init_self ys }
      let eB : (Fin T → β) × β ≃ (Fin (T + 1) → β) :=
        { toFun := fun pr => Fin.snoc pr.1 pr.2
          invFun := fun ys => (fun t => ys t.castSucc, ys (Fin.last T))
          left_inv := fun ⟨ys, y⟩ => by
            ext t
            · simp [Fin.snoc_castSucc]
            · simp [Fin.snoc_last]
          right_inv := fun ys => Fin.snoc_init_self ys }
      have hcomm : (fun (ys : Fin (T + 1) → α) (t : Fin (T + 1)) => g (ys t)) ∘ eA =
          fun pr => eB ((fun (ys : Fin T → α) (t : Fin T) => g (ys t)) pr.1, g pr.2) := by
        funext ⟨ys, y⟩ t
        dsimp only [Function.comp_def, eA, eB]
        by_cases ht : t.1 < T
        · have ht' : t = Fin.castSucc ⟨t.1, ht⟩ := by ext; rfl
          rw [ht']
          change g (Fin.snoc (α := fun _ => α) ys y (⟨t.1, ht⟩ : Fin T).castSucc) =
            Fin.snoc (α := fun _ => β) (fun s => g (ys s)) (g y) (⟨t.1, ht⟩ : Fin T).castSucc
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        · have ht' : t = Fin.last T := by ext; have := t.isLt; rw [Fin.val_last]; omega
          rw [ht']
          change g (Fin.snoc (α := fun _ => α) ys y (Fin.last T)) =
            Fin.snoc (α := fun _ => β) (fun s => g (ys s)) (g y) (Fin.last T)
          rw [Fin.snoc_last, Fin.snoc_last]
      change mapDist (fun (ys : Fin (T + 1) → α) (t : Fin (T + 1)) => g (ys t))
          (mapDist eA (prodDist (iterDist D T) D)) =
          mapDist eB (prodDist (iterDist (mapDist g D) T) (mapDist g D))
      rw [mapDist_comp]
      change mapDist ((fun (ys : Fin (T + 1) → α) (t : Fin (T + 1)) => g (ys t)) ∘ eA)
          (prodDist (iterDist D T) D) =
          mapDist eB (prodDist (iterDist (mapDist g D) T) (mapDist g D))
      have hmap := mapDist_comp eB
        (fun pr : (Fin T → α) × α => ((fun (ys : Fin T → α) (t : Fin T) => g (ys t)) pr.1, g pr.2))
        (prodDist (iterDist D T) D)
      rw [hcomm, ← hmap, mapDist_prod_map (fun (ys : Fin T → α) (t : Fin T) => g (ys t)) g, ih]

private theorem chhl_herr2_aux {n tNat invEps : Nat} (ht : 1 ≤ tNat) (heps : 1 ≤ invEps) :
    let K : Nat := Nat.clog 2 (4 * n * invEps + 2) + 2
    let p : ℝ := 1 / (2 * (tNat : ℝ))
    (n : ℝ) * (1 - p ^ 2 / 64) ^ (256 * tNat ^ 2 * K) ≤ 1 / (2 * (invEps : ℝ)) := by
  intro K p
  have ht_pos : (0 : ℝ) < (tNat : ℝ) := by exact_mod_cast ht
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 / 2 := by
    dsimp only [p]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (1 : ℝ) ≤ (tNat : ℝ) := by exact_mod_cast ht
    linarith
  have hbase_nn : 0 ≤ 1 - p ^ 2 / 64 := by
    have : p ^ 2 ≤ 1 / 4 := by nlinarith
    linarith
  have hpow_exp : (1 - p ^ 2 / 64) ^ (256 * tNat ^ 2 * K) ≤
      Real.exp (-(p ^ 2 / 64 * ((256 * tNat ^ 2 * K : Nat) : ℝ))) := by
    calc
      (1 - p ^ 2 / 64) ^ (256 * tNat ^ 2 * K)
          ≤ (Real.exp (-(p ^ 2 / 64))) ^ (256 * tNat ^ 2 * K) := by
            refine pow_le_pow_left₀ hbase_nn ?_ _
            have := Real.add_one_le_exp (-(p ^ 2 / 64))
            linarith
      _ = Real.exp (-(p ^ 2 / 64 * ((256 * tNat ^ 2 * K : Nat) : ℝ))) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
  have hprod_eq : p ^ 2 / 64 * ((256 * tNat ^ 2 * K : Nat) : ℝ) = (K : ℝ) := by
    dsimp only [p]
    push_cast
    have htsq : (tNat : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 ht_pos.ne'
    have hdiv : (1 / (2 * (tNat : ℝ))) ^ 2 / 64 * (256 * (tNat : ℝ) ^ 2 * (K : ℝ)) = (K : ℝ) := by
      field_simp [htsq]; ring
    exact hdiv
  rw [hprod_eq, Real.exp_neg] at hpow_exp
  have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have h2K_le_eK : (2 : ℝ) ^ K ≤ Real.exp (K : ℝ) := by
    calc
      (2 : ℝ) ^ K ≤ (Real.exp 1) ^ K := pow_le_pow_left₀ (by norm_num) h2_le_e K
      _ = Real.exp (K : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
  have hinv_le : (Real.exp (K : ℝ))⁻¹ ≤ ((2 : ℝ) ^ K)⁻¹ :=
    inv_anti₀ (by positivity) h2K_le_eK
  have hlogK : 4 * n * invEps ≤ 2 ^ K := by
    have h1 := Nat.le_pow_clog (by decide : 1 < 2) (4 * n * invEps + 2)
    have h2 : Nat.clog 2 (4 * n * invEps + 2) ≤ K := by dsimp only [K]; omega
    exact le_trans (by omega) (Nat.pow_le_pow_right (by decide : 0 < 2) h2)
  have hlogK_r : (4 : ℝ) * (n : ℝ) * (invEps : ℝ) ≤ (2 : ℝ) ^ K := by exact_mod_cast hlogK
  have heps_pos : (0 : ℝ) < (invEps : ℝ) := by exact_mod_cast heps
  have h2K_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
  calc
    (n : ℝ) * (1 - p ^ 2 / 64) ^ (256 * tNat ^ 2 * K) ≤ (n : ℝ) * ((2 : ℝ) ^ K)⁻¹ :=
        mul_le_mul_of_nonneg_left (le_trans hpow_exp hinv_le) (Nat.cast_nonneg n)
    _ = (n : ℝ) / (2 : ℝ) ^ K := by rw [div_eq_mul_inv]
    _ ≤ 1 / (2 * (invEps : ℝ)) := by
        rw [div_le_div_iff₀ h2K_pos (by positivity)]
        nlinarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n,
          show (0 : ℝ) ≤ (invEps : ℝ) from Nat.cast_nonneg invEps]

/-- **Main `CHHL '19` Polarizing-Walk PRG Theorem (`chhl19_polarizing_walk_prg_theorem`):**
For every `n ≥ 1`, `A_nat ≥ 1`, `tNat ≥ 1`, `invEps ≥ 1`, and every `[-1, 1]`-valued `f` whose
restrictions satisfy `L_{1, k}(f|_ρ) ≤ A_nat · tNat^k` for all `k ≥ 1`, the explicit generator
`chhlPRG n A_nat tNat invEps` `(1 / invEps)`-fools `f` with seed length
`O(tNat² · polylog(n · A_nat · tNat · invEps))`. -/
theorem chhl19_polarizing_walk_prg_theorem {n A_nat tNat invEps : Nat}
    (_hn : 1 ≤ n) (_hA : 1 ≤ A_nat) (ht : 1 ≤ tNat) (heps : 1 ≤ invEps)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ z, |f z| ≤ 1)
    (hL1 : ∀ (ρ : Fin n → Option Bool) (k : Nat), 1 ≤ k →
      fourierL1Level (restrictFn f ρ) k ≤ (A_nat : ℝ) * (tNat : ℝ) ^ k) :
    |distExpectR (unifDist (Fin (chhlSeedLen n A_nat tNat invEps) → Bool))
          (fun seed => f (chhlPRG n A_nat tNat invEps seed)) -
        uniformExpect f| ≤ (1 : ℝ) / (invEps : ℝ) ∧
      chhlSeedLen n A_nat tNat invEps ≤
        2 * 256 * tNat ^ 2 *
          (Nat.clog 2 (4 * n * invEps + 2) + 2) *
          (Nat.clog 2 (8 * chhlSteps n tNat invEps * n * A_nat * invEps +
            512 * n * tNat ^ 2 + 2) + 8) := by
  let T := chhlSteps n tNat invEps
  let d := chhlStepD n A_nat tNat invEps
  have hd : 0 < d := by dsimp only [d, chhlStepD]; omega
  have ht_max : max tNat 1 = tNat := Nat.max_eq_left ht
  let p : ℝ := 1 / (2 * (tNat : ℝ))
  let D : RatDist (Fin n → Bool) := mapDist (aghpBitGen d n hd) (unifDist (Fin (2 * d) → Bool))
  let δ : ℚ := (n : ℚ) / (2 : ℚ) ^ d
  have hD : IsEpsBiased D δ := aghpBitGen_isEpsBiased d n hd
  have hδ0 : 0 ≤ δ := by unfold δ; positivity
  have ht_pos : (0 : ℝ) < (tNat : ℝ) := by exact_mod_cast ht
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 / 2 := by
    dsimp only [p]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (1 : ℝ) ≤ (tNat : ℝ) := by exact_mod_cast ht
    linarith
  have hpt : p * (tNat : ℝ) ≤ 1 / 2 := by
    dsimp only [p]
    have hmul : 1 / (2 * (tNat : ℝ)) * (tNat : ℝ) = 1 / 2 := by field_simp [ht_pos.ne']
    linarith
  have hd_ge : 8 * T * n * A_nat * invEps + 512 * n * tNat ^ 2 + 2 ≤ 2 ^ d := by
    have hlog := Nat.le_pow_clog (by decide : 1 < 2)
      (8 * T * n * A_nat * invEps + 512 * n * tNat ^ 2 + 2)
    have hd_sub : Nat.clog 2 (8 * T * n * A_nat * invEps + 512 * n * tNat ^ 2 + 2) ≤ d := by
      dsimp only [d, chhlStepD, T]; exact Nat.le_add_right _ 8
    exact le_trans hlog (Nat.pow_le_pow_right (by decide : 0 < 2) hd_sub)
  have hδ_small : (δ : ℝ) ≤ p ^ 2 / 128 := by
    have hnat : 512 * n * tNat ^ 2 ≤ 2 ^ d := by omega
    have hr : (512 : ℝ) * (n : ℝ) * (tNat : ℝ) ^ 2 ≤ (2 : ℝ) ^ d := by exact_mod_cast hnat
    have hδ_cast : (δ : ℝ) = (n : ℝ) / (2 : ℝ) ^ d := by unfold δ; push_cast; rfl
    rw [hδ_cast]
    have hp2 : p ^ 2 / 128 = 1 / (512 * (tNat : ℝ) ^ 2) := by
      dsimp only [p]; ring
    rw [hp2, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hwalk_dist :
      distExpectR (unifDist (Fin (chhlSeedLen n A_nat tNat invEps) → Bool))
          (fun seed => f (chhlPRG n A_nat tNat invEps seed)) =
        distExpectR (iterDist D T) (fun ys => f (polarWalkRound p T ys)) := by
    have h1 : (fun seed : Fin (chhlSeedLen n A_nat tNat invEps) → Bool =>
        f (chhlPRG n A_nat tNat invEps seed)) =
        (fun seed => f (polarWalkRound p T (fun r => aghpBitGen d n hd (chhlSplitSeed T d seed r)))) := by
      funext seed
      unfold chhlPRG
      simp only [ht_max]
      rfl
    rw [h1]
    have h2 : distExpectR (unifDist (Fin (T * (2 * d)) → Bool))
          (fun seed => f (polarWalkRound p T (fun r => aghpBitGen d n hd (chhlSplitSeed T d seed r)))) =
        distExpectR (mapDist (fun ys => fun r => aghpBitGen d n hd (ys r))
          (mapDist (chhlSplitSeed T d) (unifDist (Fin (T * (2 * d)) → Bool))))
          (fun ys => f (polarWalkRound p T ys)) := by
      rw [distExpectR_mapDist, distExpectR_mapDist]
    change distExpectR (unifDist (Fin (T * (2 * d)) → Bool)) _ = _
    rw [h2, mapDist_chhlSplitSeed_unif, mapDist_iterDist_comp]
  rw [hwalk_dist]
  have htel := chhl_walk_telescoping hD hδ0 (by exact_mod_cast (Nat.zero_le A_nat))
    ht_pos.le hp0 (by linarith) hpt hL1 T
  have hround := polarWalkRound_expect_sub_le hD hδ0 hp0 hp1 hδ_small hf T
  rw [abs_sub_comm (distExpectR (iterDist D T) (fun ys => multilinearExt f (polarWalk p T ys))) _]
    at hround
  have herr1 : (T : ℝ) * (2 * (A_nat : ℝ) * (p * (tNat : ℝ)) * (δ : ℝ)) ≤
      1 / (2 * (invEps : ℝ)) := by
    have hpt_eq : p * (tNat : ℝ) = 1 / 2 := by
      dsimp only [p]; field_simp [ht_pos.ne']
    rw [hpt_eq]
    have hδ_cast : (δ : ℝ) = (n : ℝ) / (2 : ℝ) ^ d := by unfold δ; push_cast; rfl
    rw [hδ_cast]
    have hnat : 8 * T * n * A_nat * invEps ≤ 2 ^ d := le_trans (by omega) hd_ge
    have hreal : (8 : ℝ) * (T : ℝ) * (n : ℝ) * (A_nat : ℝ) * (invEps : ℝ) ≤ (2 : ℝ) ^ d := by
      exact_mod_cast hnat
    have heps_pos : (0 : ℝ) < (invEps : ℝ) := by exact_mod_cast heps
    have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
    calc
      (T : ℝ) * (2 * (A_nat : ℝ) * (1 / 2) * ((n : ℝ) / (2 : ℝ) ^ d))
          = ((T : ℝ) * (A_nat : ℝ) * (n : ℝ)) / (2 : ℝ) ^ d := by ring
      _ ≤ 1 / (2 * (invEps : ℝ)) := by
          rw [div_le_div_iff₀ h2d_pos (by positivity)]
          linarith
  have herr2 : (n : ℝ) * (1 - p ^ 2 / 64) ^ T ≤ 1 / (2 * (invEps : ℝ)) :=
    chhl_herr2_aux ht heps
  constructor
  · have htri := abs_add_le
      (distExpectR (iterDist D T) (fun ys => f (polarWalkRound p T ys)) -
        distExpectR (iterDist D T) (fun ys => multilinearExt f (polarWalk p T ys)))
      (distExpectR (iterDist D T) (fun ys => multilinearExt f (polarWalk p T ys)) -
        uniformExpect f)
    have hsum_eq :
        (distExpectR (iterDist D T) (fun ys => f (polarWalkRound p T ys)) -
          distExpectR (iterDist D T) (fun ys => multilinearExt f (polarWalk p T ys))) +
        (distExpectR (iterDist D T) (fun ys => multilinearExt f (polarWalk p T ys)) -
          uniformExpect f) =
        distExpectR (iterDist D T) (fun ys => f (polarWalkRound p T ys)) - uniformExpect f := by
      ring
    rw [hsum_eq] at htri
    have hsum_eps : 1 / (2 * (invEps : ℝ)) + 1 / (2 * (invEps : ℝ)) = 1 / (invEps : ℝ) := by
      ring
    linarith
  · dsimp only [chhlSeedLen, chhlStepD, chhlSteps]
    exact le_of_eq (by ring)

end PolarizingShiftAndPRG

/-! ## Section 4: Concrete Polarizing Walk `decide` & Rational Witnesses -/

section ConcreteWitnesses

/-- Integer-scaled polarizing random walk coordinate step at step size `1 / 2`:
`x ↦ (2 * x + s * (D - |x|)) / 2` over denominator `D`, enabling pure kernel `decide`. -/
def polarStepScaled (D x s : Int) : Int :=
  (2 * x + s * (D - Int.ofNat x.natAbs)) / 2

/-- Exact rational single-coordinate polarizing walk step `x + p * (1 - |x|) * s`. -/
def polarStepCoordQ (p x s : ℚ) : ℚ :=
  x + p * (1 - |x|) * s

/-- Concrete `decide` witness on `n = 2`, scaled denominator `D = 4`: starting from `x = (0, 0)`
with `p = 1 / 2`, all `±1` steps stay within `[-4, 4]`, have exact mean `0`, and strictly
contract `D² - x²` from `16` to `12` (`3 / 4` of `16`). -/
theorem polarStep_n2_decide_witness :
    (∀ b : Bool, (polarStepScaled 4 0 (if b then -1 else 1)).natAbs ≤ 4) ∧
    ((polarStepScaled 4 0 1 + polarStepScaled 4 0 (-1)) = 0) ∧
    (((16 - polarStepScaled 4 0 1 ^ 2) + (16 - polarStepScaled 4 0 (-1) ^ 2)) / 2 = 12) := by
  decide

/-- Concrete `decide` witness at nonzero `x = 1 / 2` (numerator `8` over denominator `16`, `p = 1/2`):
`polarStepScaled 16 8 1 = 12`, `polarStepScaled 16 8 (-1) = 4`, average stays `8`, and
`16² - x'²` strictly contracts from `192` (`3/4 * 256`) to `176` (`11/16 * 256 < 192`). -/
theorem polarStep_half_decide_witness :
    polarStepScaled 16 8 1 = 12 ∧
    polarStepScaled 16 8 (-1) = 4 ∧
    (polarStepScaled 16 8 1 + polarStepScaled 16 8 (-1)) / 2 = 8 ∧
    ((256 - polarStepScaled 16 8 1 ^ 2) + (256 - polarStepScaled 16 8 (-1) ^ 2)) / 2 = 176 ∧
    176 < 192 := by
  decide

/-- Concrete `n = 3` polarizing-walk coordinate invariance & quadratic potential witness (`decide`):
all `2^3` sign choices at `(8, -8, 0)` over `D = 16` stay within `[-16, 16]^3`, with exact
rational verification in `polarStepCoordQ_witness`. -/
theorem polarStep_n3_decide_witness :
    (∀ s₁ s₂ s₃ : Bool,
      (polarStepScaled 16 8 (if s₁ then -1 else 1)).natAbs ≤ 16 ∧
      (polarStepScaled 16 (-8) (if s₂ then -1 else 1)).natAbs ≤ 16 ∧
      (polarStepScaled 16 0 (if s₃ then -1 else 1)).natAbs ≤ 16) ∧
    (256 - (8 : Int) ^ 2) + (256 - (-8 : Int) ^ 2) + (256 - (0 : Int) ^ 2) = 640 := by
  decide

/-- Exact rational verification of `polarStepCoordQ` matching `polarStep_half_decide_witness`. -/
theorem polarStepCoordQ_witness :
    polarStepCoordQ (1 / 2) (1 / 2) 1 = 3 / 4 ∧
    polarStepCoordQ (1 / 2) (1 / 2) (-1) = 1 / 4 ∧
    ((1 - polarStepCoordQ (1 / 2) (1 / 2) 1 ^ 2) +
      (1 - polarStepCoordQ (1 / 2) (1 / 2) (-1) ^ 2)) / 2 = (11 : ℚ) / 16 := by
  norm_num [polarStepCoordQ]

end ConcreteWitnesses

end PNP.PolarizingRandomWalkCore

