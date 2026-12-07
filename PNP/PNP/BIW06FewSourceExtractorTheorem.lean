/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.NisanZuckermanExtractorCore
import PNP.BIW06SumProductAndAdditiveEnergyCore
import PNP.BIW06ThreeSourceCondenserCore

/-!
# Chor–Goldreich Two-Source Extractor, BIW Seedless Multi-Source Extractors, & 1-Source Impossibility

This module establishes the headline seedless multi-source extraction theorems and the sharp
1-source impossibility barrier corresponding to Boaz Barak, Russell Impagliazzo, and Avi Wigderson
(*Extracting Randomness Using Few Independent Sources*, *SIAM J. Comput.* 36(4):1095–1118, 2006,
`doi:10.1137/s0097539705447141`; *FOCS 2004*, `doi:10.1109/focs.2004.29`) and Benny Chor and
Oded Goldreich (*Unbiased Bits from Sources of Weak Randomness and Probabilistic Communication
Complexity*, *SIAM J. Comput.* 17(2):230–261, 1988, `doi:10.1137/0217015`):

1. **Chor–Goldreich (`1988`) Two-Source Inner-Product Extractors (`Section 1`):**
   - Binary inner product `ipBit x y = ⊕_i (x i && y i)` over `Fin n → Bool`, Walsh–Hadamard
     character `walshChar x y ∈ {-1, 1}`, and exact orthogonality (`walshChar_sum_orthog`).
   - **Lindsey's Lemma for distributions (`chor_goldreich_ip_bias_sq_le`):**
     `(∑_{x,y} X(x) Y(y) (-1)^{⟨x, y⟩})² ≤ 2^n * colProb X * colProb Y`.
   - **Chor–Goldreich Binary Two-Source Extractor (`chor_goldreich_two_source_ip_tvDist_sq`,
     `chor_goldreich_two_source_ip_extractor`):** for independent `(k₁, k₂)`-sources `X, Y` on
     `Fin n → Bool` with `k₁ + k₂ ≥ n + 2 * e`, `tvDist (ipBit(X, Y)) U_Bool ≤ 1 / (2 * 2^e)`.
   - **Finite-Field Multi-Bit Inner-Product Extractor (`chor_goldreich_zmod_ip_colProb_le`,
     `chor_goldreich_zmod_ip_tvDist_sq`):** over `(ZMod p)^d` (`Fact p.Prime`), `⟨x, y⟩ mod p`
     satisfies `colProb ⟨X, Y⟩ - 1/p ≤ p^d * colProb X * colProb Y` and
     `4 * tvDist(⟨X, Y⟩, U_p)² ≤ p^(d + 1) * colProb X * colProb Y`, extracting all `log₂ p` bits
     from two independent sources whenever `k₁ + k₂ > (d + 1) log₂ p`.
2. **BIW (`2006`) Seedless Three-Source & Few-Source Extractor Theorems (`Section 2`):**
   - Abstract `IsTwoSourceExtractor`, `IsThreeSourceExtractor`, and `IsMultiSourceExtractor`
     specifications.
   - **`biw06_three_source_extractor`:** unconditional 3-source seedless extractor
     `(x, y, z) ↦ x * y + z` over `ZMod p` for `k₁ + k₂ + k₃ > 2 log₂ p + 2 log₂(1 / (2 ε))`.
   - **`biw06_few_source_extractor` & `biw06_constant_rate_above_half_extractor`:** for EVERY
     constant `δ > 0`, there exists a constant source count `m = 3 ^ (d + 1)` (independent of `p`)
     such that for every prime `p ≥ 8` and `m` independent sources on `ZMod p` of collision
     probability `≤ (1 / 2) * p^(-(1/2 + δ))` (min-entropy rate `≥ 1/2 + δ`), `biwTreeCondense`
     extracts all `log₂ p` bits with statistical distance `≤ √(2 / p)` and zero seed.
3. **Sharp 1-Source Deterministic Impossibility Barrier (`Section 3`):**
   - **`biw06_one_source_extractor_impossible`:** for every `n ≥ 1` and every deterministic
     function `f : (Fin n → Bool) → Bool`, there exists a flat `(n - 1)`-source `D` on
     `Fin n → Bool` (`HasMinEntropy D (n - 1)`) on which `f` is constant, giving
     `tvDist (mapDist f D) (unifDist Bool) = 1 / 2`.
   - **`biw06_one_source_multibit_impossible`:** extends the `1/2` barrier via data processing to
     every deterministic `f : (Fin n → Bool) → (Fin m → Bool)` with `n ≥ 1` and `m ≥ 1`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BIW06FewSourceExtractorTheorem

open scoped BigOperators
open PNP.NisanZuckermanExtractorCore
open PNP.BIW06SumProductAndAdditiveEnergyCore
open PNP.BIW06ThreeSourceCondenserCore

/-! ## Section 1: Chor–Goldreich (`1988`) Two-Source Inner-Product Extractors -/

section ChorGoldreichIP

/-- Binary inner product `⟨x, y⟩ mod 2` over `Fin n → Bool`, computed via `xorAll`. -/
def ipBit {n : ℕ} (x y : Fin n → Bool) : Bool :=
  xorAll (fun i : Fin n => x i && y i)

/-- Walsh–Hadamard sign character `χ(x, y) = (-1)^{⟨x, y⟩} ∈ {-1, 1}` over `ℚ`. -/
def walshChar {n : ℕ} (x y : Fin n → Bool) : ℚ :=
  if ipBit x y then (-1 : ℚ) else (1 : ℚ)

/-- Splitting `ipBit` on `Fin (n + 1)` into head coordinate and tail inner product. -/
theorem ipBit_succ {n : ℕ} (x y : Fin (n + 1) → Bool) :
    ipBit x y = xor (x 0 && y 0) (ipBit (fun i : Fin n => x i.succ) (fun i : Fin n => y i.succ)) := by
  rfl

/-- Splitting `walshChar` on `Fin (n + 1)` into a product of head and tail characters. -/
theorem walshChar_succ {n : ℕ} (x y : Fin (n + 1) → Bool) :
    walshChar x y =
      (if x 0 && y 0 then (-1 : ℚ) else 1) *
        walshChar (fun i : Fin n => x i.succ) (fun i : Fin n => y i.succ) := by
  unfold walshChar
  rw [ipBit_succ]
  cases x 0 <;> cases y 0 <;> cases ipBit (fun i : Fin n => x i.succ) (fun i : Fin n => y i.succ) <;>
    norm_num

/-- **Walsh–Hadamard Orthogonality over `{0, 1}^n`:**
`∑ x : Fin n → Bool, χ(x, y₁) * χ(x, y₂) = if y₁ = y₂ then 2 ^ n else 0`. -/
theorem walshChar_sum_orthog : ∀ (n : ℕ) (y₁ y₂ : Fin n → Bool),
    ∑ x : Fin n → Bool, walshChar x y₁ * walshChar x y₂ =
      if y₁ = y₂ then (2 : ℚ) ^ n else 0 := by
  intro n
  induction n with
  | zero =>
      intro y₁ y₂
      have heq : y₁ = y₂ := funext fun i => Fin.elim0 i
      subst heq
      simp [walshChar, ipBit, xorAll]
  | succ n ih =>
      intro y₁ y₂
      let e : (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool) :=
        { toFun := fun x => (x 0, fun i => x i.succ)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun x => by
            funext i
            refine Fin.cases ?_ ?_ i <;> simp
          right_inv := fun p => by
            ext <;> simp }
      rw [← Equiv.sum_comp e.symm]
      rw [Fintype.sum_prod_type]
      have hterm : ∀ (b : Bool) (t : Fin n → Bool),
          walshChar (e.symm (b, t)) y₁ * walshChar (e.symm (b, t)) y₂ =
            ((if b && y₁ 0 then (-1 : ℚ) else 1) * (if b && y₂ 0 then (-1 : ℚ) else 1)) *
              (walshChar t (fun i => y₁ i.succ) * walshChar t (fun i => y₂ i.succ)) := by
        intro b t
        rw [walshChar_succ, walshChar_succ]
        have h0 : e.symm (b, t) 0 = b := rfl
        have ht : (fun i : Fin n => e.symm (b, t) i.succ) = t := by
          funext i; rfl
        rw [h0, ht]
        ring
      simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [ih (fun i => y₁ i.succ) (fun i => y₂ i.succ)]
      have hhead :
          ∑ b : Bool, (if b && y₁ 0 then (-1 : ℚ) else 1) * (if b && y₂ 0 then (-1 : ℚ) else 1) =
            if y₁ 0 = y₂ 0 then (2 : ℚ) else 0 := by
        cases y₁ 0 <;> cases y₂ 0 <;> norm_num
      rw [hhead]
      by_cases h0 : y₁ 0 = y₂ 0
      · by_cases ht : (fun i : Fin n => y₁ i.succ) = (fun i : Fin n => y₂ i.succ)
        · have hfull : y₁ = y₂ := by
            funext i
            refine Fin.cases h0 (fun j => congrFun ht j) i
          simp [h0, ht, hfull, pow_succ']
        · have hne : y₁ ≠ y₂ := fun h => ht (by funext i; exact congrFun h i.succ)
          simp [h0, ht, hne]
      · have hne : y₁ ≠ y₂ := fun h => h0 (congrFun h 0)
        simp [h0, hne]

/-- **Lindsey's Lemma for Independent Distributions on `{0, 1}^n`:**
`(∑_{x, y} X(x) * Y(y) * χ(x, y))² ≤ 2 ^ n * colProb X * colProb Y`. -/
theorem chor_goldreich_ip_bias_sq_le {n : ℕ}
    (X Y : NisanZuckermanExtractorCore.Dist (Fin n → Bool)) :
    (∑ x : Fin n → Bool, ∑ y : Fin n → Bool, X.p x * Y.p y * walshChar x y) ^ 2 ≤
      (2 : ℚ) ^ n * colProb X * colProb Y := by
  have hfactor :
      (∑ x : Fin n → Bool, ∑ y : Fin n → Bool, X.p x * Y.p y * walshChar x y) =
        ∑ x : Fin n → Bool, X.p x * (∑ y : Fin n → Bool, Y.p y * walshChar x y) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [hfactor]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin n → Bool)))
    (f := X.p) (g := fun x => ∑ y : Fin n → Bool, Y.p y * walshChar x y)
  have hparseval :
      ∑ x : Fin n → Bool, (∑ y : Fin n → Bool, Y.p y * walshChar x y) ^ 2 =
        (2 : ℚ) ^ n * colProb Y := by
    calc
      ∑ x : Fin n → Bool, (∑ y : Fin n → Bool, Y.p y * walshChar x y) ^ 2
          = ∑ x : Fin n → Bool, ∑ y₁ : Fin n → Bool, ∑ y₂ : Fin n → Bool,
              Y.p y₁ * Y.p y₂ * (walshChar x y₁ * walshChar x y₂) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun y₁ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y₂ _ => by ring
      _ = ∑ y₁ : Fin n → Bool, ∑ y₂ : Fin n → Bool,
            Y.p y₁ * Y.p y₂ * ∑ x : Fin n → Bool, walshChar x y₁ * walshChar x y₂ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y₁ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y₂ _ => ?_
            rw [Finset.mul_sum]
      _ = ∑ y₁ : Fin n → Bool, ∑ y₂ : Fin n → Bool,
            Y.p y₁ * Y.p y₂ * (if y₁ = y₂ then (2 : ℚ) ^ n else 0) := by
            refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => ?_
            rw [walshChar_sum_orthog]
      _ = ∑ y₁ : Fin n → Bool, Y.p y₁ * Y.p y₁ * (2 : ℚ) ^ n := by
            refine Finset.sum_congr rfl fun y₁ _ => ?_
            rw [Finset.sum_eq_single y₁]
            · simp
            · intro y₂ _ hy2
              have hne : y₁ ≠ y₂ := Ne.symm hy2
              simp [hne]
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
      _ = (2 : ℚ) ^ n * colProb Y := by
            unfold colProb
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => by ring
  calc
    (∑ x : Fin n → Bool, X.p x * ∑ y : Fin n → Bool, Y.p y * walshChar x y) ^ 2
        ≤ colProb X * ∑ x : Fin n → Bool, (∑ y : Fin n → Bool, Y.p y * walshChar x y) ^ 2 := hcs
    _ = colProb X * ((2 : ℚ) ^ n * colProb Y) := by rw [hparseval]
    _ = (2 : ℚ) ^ n * colProb X * colProb Y := by ring

/-- Exact pushforward distribution of the binary inner product `ipBit` under independent sources
`X, Y : Dist (Fin n → Bool)`. -/
def chorGoldreichIPDist {n : ℕ}
    (X Y : NisanZuckermanExtractorCore.Dist (Fin n → Bool)) :
    NisanZuckermanExtractorCore.Dist Bool :=
  mapDist (fun xy : (Fin n → Bool) × (Fin n → Bool) => ipBit xy.1 xy.2) (prodDist X Y)

/-- Exact total-variation formula for any Boolean distribution `D : Dist Bool`:
`2 * tvDist D (unifDist Bool) = |D.p false - D.p true|`. -/
theorem two_mul_tvDist_bool_unif (D : NisanZuckermanExtractorCore.Dist Bool) :
    2 * tvDist D (unifDist Bool) = |D.p false - D.p true| := by
  have hsum : D.p false + D.p true = 1 := by
    have h := D.sum_one
    rw [Fintype.sum_bool] at h
    linarith
  have h1 : D.p false - (2 : ℚ)⁻¹ = (D.p false - D.p true) / 2 := by linarith
  have h2 : D.p true - (2 : ℚ)⁻¹ = -((D.p false - D.p true) / 2) := by linarith
  unfold tvDist l1Dist unifDist
  dsimp only
  rw [Fintype.sum_bool]
  have hcard : (Fintype.card Bool : ℚ) = 2 := by norm_num
  rw [hcard, one_div, h1, h2, abs_neg, abs_div]
  have habs2 : |(2 : ℚ)| = 2 := by norm_num
  rw [habs2]
  ring

/-- Exact signed bias identity for `chorGoldreichIPDist X Y`. -/
theorem chorGoldreichIPDist_bias_eq {n : ℕ}
    (X Y : NisanZuckermanExtractorCore.Dist (Fin n → Bool)) :
    (chorGoldreichIPDist X Y).p false - (chorGoldreichIPDist X Y).p true =
      ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, X.p x * Y.p y * walshChar x y := by
  unfold chorGoldreichIPDist mapDist prodDist walshChar
  dsimp only
  rw [← Finset.sum_sub_distrib, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  dsimp only
  by_cases h : ipBit x y = true <;> simp [h]

/-- **Chor–Goldreich (`1988`) Two-Source Inner-Product Squared Distance Bound:**
For any independent distributions `X, Y` on `Fin n → Bool`,
`4 * tvDist (ipBit(X, Y)) U_Bool ^ 2 ≤ 2 ^ n * colProb X * colProb Y`. -/
theorem chor_goldreich_two_source_ip_tvDist_sq {n : ℕ}
    (X Y : NisanZuckermanExtractorCore.Dist (Fin n → Bool)) :
    4 * tvDist (chorGoldreichIPDist X Y) (unifDist Bool) ^ 2 ≤
      (2 : ℚ) ^ n * colProb X * colProb Y := by
  have h2 := two_mul_tvDist_bool_unif (chorGoldreichIPDist X Y)
  have hsq : 4 * tvDist (chorGoldreichIPDist X Y) (unifDist Bool) ^ 2 =
      ((chorGoldreichIPDist X Y).p false - (chorGoldreichIPDist X Y).p true) ^ 2 := by
    have : (2 * tvDist (chorGoldreichIPDist X Y) (unifDist Bool)) ^ 2 =
        |(chorGoldreichIPDist X Y).p false - (chorGoldreichIPDist X Y).p true| ^ 2 := by
      rw [h2]
    rw [sq_abs] at this
    linarith
  rw [hsq, chorGoldreichIPDist_bias_eq]
  exact chor_goldreich_ip_bias_sq_le X Y

/-- **Chor–Goldreich (`1988`) Two-Source Inner-Product Extractor Theorem (`k₁ + k₂ ≥ n + 2e`):**
If `X` and `Y` are independent distributions on `Fin n → Bool` with `HasMinEntropy X k₁` and
`HasMinEntropy Y k₂` satisfying `n + 2 * e ≤ k₁ + k₂`, then
`tvDist (chorGoldreichIPDist X Y) (unifDist Bool) ≤ 1 / (2 * 2 ^ e)`. -/
theorem chor_goldreich_two_source_ip_extractor {n k₁ k₂ e : ℕ}
    {X Y : NisanZuckermanExtractorCore.Dist (Fin n → Bool)}
    (hX : HasMinEntropy X k₁) (hY : HasMinEntropy Y k₂) (hparam : n + 2 * e ≤ k₁ + k₂) :
    tvDist (chorGoldreichIPDist X Y) (unifDist Bool) ≤ (1 : ℚ) / (2 * (2 : ℚ) ^ e) := by
  have hcX := colProb_le_of_hasMinEntropy X hX
  have hcY := colProb_le_of_hasMinEntropy Y hY
  have htv_sq : 4 * tvDist (chorGoldreichIPDist X Y) (unifDist Bool) ^ 2 ≤
      (2 : ℚ) ^ n / (2 : ℚ) ^ (k₁ + k₂) := by
    have h1 := chor_goldreich_two_source_ip_tvDist_sq X Y
    have hprod : colProb X * colProb Y ≤
        ((1 : ℚ) / (2 : ℚ) ^ k₁) * ((1 : ℚ) / (2 : ℚ) ^ k₂) :=
      mul_le_mul hcX hcY (colProb_nonneg Y) (by positivity)
    have hpow : (2 : ℚ) ^ n * (((1 : ℚ) / (2 : ℚ) ^ k₁) * ((1 : ℚ) / (2 : ℚ) ^ k₂)) =
        (2 : ℚ) ^ n / (2 : ℚ) ^ (k₁ + k₂) := by
      rw [pow_add]; field_simp
    calc
      4 * tvDist (chorGoldreichIPDist X Y) (unifDist Bool) ^ 2
          ≤ (2 : ℚ) ^ n * (colProb X * colProb Y) := by linarith
      _ ≤ (2 : ℚ) ^ n * (((1 : ℚ) / (2 : ℚ) ^ k₁) * ((1 : ℚ) / (2 : ℚ) ^ k₂)) :=
            mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = (2 : ℚ) ^ n / (2 : ℚ) ^ (k₁ + k₂) := hpow
  have hpow_le : (2 : ℚ) ^ (n + 2 * e) ≤ (2 : ℚ) ^ (k₁ + k₂) :=
    pow_le_pow_right₀ (by norm_num) hparam
  have hrhs : (2 : ℚ) ^ n / (2 : ℚ) ^ (k₁ + k₂) ≤ 4 * ((1 : ℚ) / (2 * (2 : ℚ) ^ e)) ^ 2 := by
    rw [div_le_iff₀ (by positivity : (0 : ℚ) < (2 : ℚ) ^ (k₁ + k₂))]
    have heq : 4 * ((1 : ℚ) / (2 * (2 : ℚ) ^ e)) ^ 2 * (2 : ℚ) ^ (n + 2 * e) = (2 : ℚ) ^ n := by
      have h2e : (2 : ℚ) ^ (2 * e) = ((2 : ℚ) ^ e) ^ 2 := by rw [Nat.mul_comm, pow_mul]
      rw [pow_add, h2e]
      field_simp
      ring
    have hmono :
        4 * ((1 : ℚ) / (2 * (2 : ℚ) ^ e)) ^ 2 * (2 : ℚ) ^ (n + 2 * e) ≤
          4 * ((1 : ℚ) / (2 * (2 : ℚ) ^ e)) ^ 2 * (2 : ℚ) ^ (k₁ + k₂) :=
      mul_le_mul_of_nonneg_left hpow_le (by positivity)
    linarith
  have hsq_le : tvDist (chorGoldreichIPDist X Y) (unifDist Bool) ^ 2 ≤
      ((1 : ℚ) / (2 * (2 : ℚ) ^ e)) ^ 2 := by linarith
  have hnn : 0 ≤ tvDist (chorGoldreichIPDist X Y) (unifDist Bool) := tvDist_nonneg _ _
  have he_nn : (0 : ℚ) ≤ (1 : ℚ) / (2 * (2 : ℚ) ^ e) := by positivity
  nlinarith

/-- Finite-field vector inner product `⟨x, y⟩ = ∑ i, x i * y i` over `(ZMod p) ^ d`. -/
def zmodDot {p d : ℕ} (x y : Fin d → ZMod p) : ZMod p :=
  ∑ i : Fin d, x i * y i

/-- Multi-dimensional additive character orthogonality over `(ZMod p)^d`:
`∑ x : Fin d → ZMod p, ψ(⟨x, u⟩) = if u = 0 then p ^ d else 0`. -/
theorem zmodAddChar_dot_orthog {p : ℕ} [NeZero p] : ∀ (d : ℕ) (u : Fin d → ZMod p),
    ∑ x : Fin d → ZMod p, zmodAddChar p (zmodDot x u) =
      if u = 0 then (p : ℂ) ^ d else 0 := by
  intro d
  induction d with
  | zero =>
      intro u
      have hu : u = 0 := funext fun i => Fin.elim0 i
      subst hu
      simp [zmodDot]
  | succ d ih =>
      intro u
      let e : (Fin (d + 1) → ZMod p) ≃ ZMod p × (Fin d → ZMod p) :=
        { toFun := fun x => (x 0, fun i => x i.succ)
          invFun := fun q => Fin.cons q.1 q.2
          left_inv := fun x => by
            funext i
            refine Fin.cases ?_ ?_ i <;> simp
          right_inv := fun q => by
            ext <;> simp }
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      have hterm : ∀ (a : ZMod p) (t : Fin d → ZMod p),
          zmodAddChar p (zmodDot (e.symm (a, t)) u) =
            zmodAddChar p (u 0 * a) * zmodAddChar p (zmodDot t (fun i => u i.succ)) := by
        intro a t
        unfold zmodDot
        rw [Fin.sum_univ_succ, zmodAddChar_add]
        have h0 : e.symm (a, t) 0 = a := rfl
        have ht : ∀ i : Fin d, e.symm (a, t) i.succ = t i := fun _ => rfl
        simp_rw [h0, ht, mul_comm a (u 0)]
      simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [zmodAddChar_sum_orthog (u 0), ih (fun i => u i.succ)]
      by_cases h0 : u 0 = 0
      · by_cases ht : (fun i : Fin d => u i.succ) = 0
        · have hu : u = 0 := by
            funext i
            refine Fin.cases h0 (fun j => congrFun ht j) i
          split_ifs
          exact (pow_succ' (p : ℂ) d).symm
        · have hne : u ≠ 0 := fun h => ht (by funext i; exact congrFun h i.succ)
          simp [h0, ht, hne]
      · have hne : u ≠ 0 := fun h => h0 (congrFun h 0)
        simp [h0, hne]

/-- Exact pushforward distribution of the finite-field inner product `zmodDot` on `(ZMod p)^d`. -/
def chorGoldreichZModIPDist {p d : ℕ} [NeZero p]
    (X Y : NisanZuckermanExtractorCore.Dist (Fin d → ZMod p)) :
    NisanZuckermanExtractorCore.Dist (ZMod p) :=
  mapDist (fun xy : (Fin d → ZMod p) × (Fin d → ZMod p) => zmodDot xy.1 xy.2) (prodDist X Y)

/-- **Chor–Goldreich Finite-Field Multi-Bit Inner-Product Collision Bound:**
For any prime `p`, dimension `d`, and independent distributions `X, Y` on `(ZMod p)^d`,
`colProb (⟨X, Y⟩ mod p) - 1 / p ≤ p ^ d * colProb X * colProb Y`. -/
theorem chor_goldreich_zmod_ip_colProb_le {p d : ℕ} [Fact p.Prime]
    (X Y : NisanZuckermanExtractorCore.Dist (Fin d → ZMod p)) :
    colProb (chorGoldreichZModIPDist X Y) - (1 : ℚ) / (p : ℚ) ≤
      (p : ℚ) ^ d * colProb X * colProb Y := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  let w : ZMod p → ℝ := fun u => ((chorGoldreichZModIPDist X Y).p u : ℝ)
  have hw_sum : ∑ u : ZMod p, w u = 1 := by
    unfold w; exact_mod_cast (chorGoldreichZModIPDist X Y).sum_one
  have hw_sq : ∑ u : ZMod p, (w u) ^ 2 = (colProb (chorGoldreichZModIPDist X Y) : ℝ) := by
    unfold w colProb; push_cast; rfl
  have hdft : ∀ a : ZMod p,
      zmodDFT w a =
        ∑ x : Fin d → ZMod p, ∑ y : Fin d → ZMod p,
          ((X.p x : ℝ) : ℂ) * ((Y.p y : ℝ) : ℂ) * zmodAddChar p (a * zmodDot x y) := by
    intro a
    unfold zmodDFT w chorGoldreichZModIPDist mapDist prodDist
    dsimp only
    calc
      ∑ u : ZMod p, (((∑ xy : (Fin d → ZMod p) × (Fin d → ZMod p),
          if zmodDot xy.1 xy.2 = u then X.p xy.1 * Y.p xy.2 else 0 : ℚ) : ℝ) : ℂ) *
          zmodAddChar p (a * u)
          = ∑ u : ZMod p, ∑ xy : (Fin d → ZMod p) × (Fin d → ZMod p),
              (if zmodDot xy.1 xy.2 = u then
                ((X.p xy.1 : ℝ) : ℂ) * ((Y.p xy.2 : ℝ) : ℂ) * zmodAddChar p (a * u)
              else 0) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            push_cast
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun xy _ => ?_
            split_ifs <;> simp
      _ = ∑ xy : (Fin d → ZMod p) × (Fin d → ZMod p),
            ∑ u : ZMod p,
              (if zmodDot xy.1 xy.2 = u then
                ((X.p xy.1 : ℝ) : ℂ) * ((Y.p xy.2 : ℝ) : ℂ) * zmodAddChar p (a * u)
              else 0) := Finset.sum_comm
      _ = ∑ xy : (Fin d → ZMod p) × (Fin d → ZMod p),
            ((X.p xy.1 : ℝ) : ℂ) * ((Y.p xy.2 : ℝ) : ℂ) *
              zmodAddChar p (a * zmodDot xy.1 xy.2) := by
            refine Finset.sum_congr rfl fun xy _ => ?_
            rw [Finset.sum_eq_single (zmodDot xy.1 xy.2)]
            · simp
            · intro u _ hu; simp [Ne.symm hu]
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
      _ = ∑ x : Fin d → ZMod p, ∑ y : Fin d → ZMod p,
            ((X.p x : ℝ) : ℂ) * ((Y.p y : ℝ) : ℂ) * zmodAddChar p (a * zmodDot x y) := by
            rw [Fintype.sum_prod_type]
  have hfreq_bound : ∀ a : ZMod p, a ≠ 0 →
      ‖zmodDFT w a‖ ^ 2 ≤ (p : ℝ) ^ d * (colProb X : ℝ) * (colProb Y : ℝ) := by
    intro a ha
    rw [hdft a]
    have hfac :
        (∑ x : Fin d → ZMod p, ∑ y : Fin d → ZMod p,
          ((X.p x : ℝ) : ℂ) * ((Y.p y : ℝ) : ℂ) * zmodAddChar p (a * zmodDot x y)) =
        ∑ x : Fin d → ZMod p, ((X.p x : ℝ) : ℂ) *
          (∑ y : Fin d → ZMod p, ((Y.p y : ℝ) : ℂ) * zmodAddChar p (zmodDot (fun i => a * x i) y)) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hdot : a * zmodDot x y = zmodDot (fun i => a * x i) y := by
        unfold zmodDot
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hdot]; ring
    rw [hfac]
    have htri :
        ‖∑ x : Fin d → ZMod p, ((X.p x : ℝ) : ℂ) *
          (∑ y : Fin d → ZMod p, ((Y.p y : ℝ) : ℂ) *
            zmodAddChar p (zmodDot (fun i => a * x i) y))‖ ≤
        ∑ x : Fin d → ZMod p, |(X.p x : ℝ)| *
          ‖∑ y : Fin d → ZMod p, ((Y.p y : ℝ) : ℂ) *
            zmodAddChar p (zmodDot (fun i => a * x i) y)‖ := by
      calc
        _ ≤ ∑ x : Fin d → ZMod p, ‖((X.p x : ℝ) : ℂ) *
              (∑ y : Fin d → ZMod p, ((Y.p y : ℝ) : ℂ) *
                zmodAddChar p (zmodDot (fun i => a * x i) y))‖ := norm_sum_le _ _
        _ = _ := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin d → ZMod p)))
      (f := fun x => |(X.p x : ℝ)|)
      (g := fun x => ‖∑ y : Fin d → ZMod p, ((Y.p y : ℝ) : ℂ) *
        zmodAddChar p (zmodDot (fun i => a * x i) y)‖)
    have hX2 : ∑ x : Fin d → ZMod p, |(X.p x : ℝ)| ^ 2 = (colProb X : ℝ) := by
      unfold colProb; push_cast
      refine Finset.sum_congr rfl fun x _ => sq_abs _
    have hbij :
        ∑ x : Fin d → ZMod p, ‖∑ y : Fin d → ZMod p, ((Y.p y : ℝ) : ℂ) *
            zmodAddChar p (zmodDot (fun i => a * x i) y)‖ ^ 2 =
        ∑ u : Fin d → ZMod p, ‖∑ y : Fin d → ZMod p, ((Y.p y : ℝ) : ℂ) *
            zmodAddChar p (zmodDot u y)‖ ^ 2 := by
      let e : (Fin d → ZMod p) ≃ (Fin d → ZMod p) :=
        Equiv.piCongrRight (fun _ => Equiv.mulLeft₀ a ha)
      exact Equiv.sum_comp e (fun u =>
        ‖∑ y : Fin d → ZMod p, ((Y.p y : ℝ) : ℂ) * zmodAddChar p (zmodDot u y)‖ ^ 2)
    have hparseval_d :
        ∑ u : Fin d → ZMod p, ‖∑ y : Fin d → ZMod p, ((Y.p y : ℝ) : ℂ) *
            zmodAddChar p (zmodDot u y)‖ ^ 2 = (p : ℝ) ^ d * (colProb Y : ℝ) := by
      have hC :
          ((∑ u : Fin d → ZMod p, ‖∑ y : Fin d → ZMod p, ((Y.p y : ℝ) : ℂ) *
              zmodAddChar p (zmodDot u y)‖ ^ 2 : ℝ) : ℂ) =
            (((p : ℝ) ^ d * (colProb Y : ℝ) : ℝ) : ℂ) := by
        have h1 : ∀ u : Fin d → ZMod p,
            ((‖∑ y : Fin d → ZMod p, ((Y.p y : ℝ) : ℂ) * zmodAddChar p (zmodDot u y)‖ : ℂ) ^ 2) =
              (∑ y : Fin d → ZMod p, ((Y.p y : ℝ) : ℂ) * zmodAddChar p (zmodDot u y)) *
              star (∑ y : Fin d → ZMod p, ((Y.p y : ℝ) : ℂ) * zmodAddChar p (zmodDot u y)) := by
          intro u
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          push_cast; rfl
        rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow]
        simp_rw [Complex.ofReal_pow, h1]
        have hstar : ∀ u : Fin d → ZMod p,
            star (∑ y : Fin d → ZMod p, ((Y.p y : ℝ) : ℂ) * zmodAddChar p (zmodDot u y)) =
              ∑ y : Fin d → ZMod p, ((Y.p y : ℝ) : ℂ) * zmodAddChar p (-(zmodDot u y)) := by
          intro u
          rw [Complex.star_def, map_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [map_mul, Complex.conj_ofReal, ← Complex.star_def, zmodAddChar_neg]
        simp_rw [hstar]
        calc
          ∑ u : Fin d → ZMod p,
              (∑ y₁ : Fin d → ZMod p, ((Y.p y₁ : ℝ) : ℂ) * zmodAddChar p (zmodDot u y₁)) *
              (∑ y₂ : Fin d → ZMod p, ((Y.p y₂ : ℝ) : ℂ) * zmodAddChar p (-(zmodDot u y₂)))
              = ∑ u : Fin d → ZMod p, ∑ y₁ : Fin d → ZMod p, ∑ y₂ : Fin d → ZMod p,
                  ((Y.p y₁ : ℝ) : ℂ) * ((Y.p y₂ : ℝ) : ℂ) *
                    zmodAddChar p (zmodDot u (y₁ - y₂)) := by
                refine Finset.sum_congr rfl fun u _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun y₁ _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun y₂ _ => ?_
                have hdot_sub : zmodDot u y₁ + -(zmodDot u y₂) = zmodDot u (y₁ - y₂) := by
                  unfold zmodDot
                  rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
                  refine Finset.sum_congr rfl fun i _ => by simp [Pi.sub_apply, mul_sub]
                have hch : zmodAddChar p (zmodDot u y₁) * zmodAddChar p (-(zmodDot u y₂)) =
                    zmodAddChar p (zmodDot u (y₁ - y₂)) := by
                  rw [← zmodAddChar_add, hdot_sub]
                linear_combination (((Y.p y₁ : ℝ) : ℂ) * ((Y.p y₂ : ℝ) : ℂ)) * hch
          _ = ∑ y₁ : Fin d → ZMod p, ∑ y₂ : Fin d → ZMod p,
                ((Y.p y₁ : ℝ) : ℂ) * ((Y.p y₂ : ℝ) : ℂ) *
                  ∑ u : Fin d → ZMod p, zmodAddChar p (zmodDot u (y₁ - y₂)) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun y₁ _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun y₂ _ => ?_
                rw [Finset.mul_sum]
          _ = ∑ y₁ : Fin d → ZMod p, ∑ y₂ : Fin d → ZMod p,
                ((Y.p y₁ : ℝ) : ℂ) * ((Y.p y₂ : ℝ) : ℂ) *
                  (if y₁ - y₂ = 0 then (p : ℂ) ^ d else 0) := by
                refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => ?_
                rw [zmodAddChar_dot_orthog]
          _ = ∑ y₁ : Fin d → ZMod p, ((Y.p y₁ : ℝ) : ℂ) * ((Y.p y₁ : ℝ) : ℂ) * (p : ℂ) ^ d := by
                refine Finset.sum_congr rfl fun y₁ _ => ?_
                rw [Finset.sum_eq_single y₁]
                · simp
                · intro y₂ _ hy2
                  have hne : y₁ - y₂ ≠ 0 := sub_ne_zero.mpr (Ne.symm hy2)
                  simp [hne]
                · intro hnot; exact absurd (Finset.mem_univ _) hnot
          _ = (p : ℂ) ^ d * ((colProb Y : ℝ) : ℂ) := by
                unfold colProb; push_cast
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun y _ => by ring
      exact Complex.ofReal_injective hC
    calc
      ‖∑ x : Fin d → ZMod p, ((X.p x : ℝ) : ℂ) *
          (∑ y : Fin d → ZMod p, ((Y.p y : ℝ) : ℂ) *
            zmodAddChar p (zmodDot (fun i => a * x i) y))‖ ^ 2
          ≤ (∑ x : Fin d → ZMod p, |(X.p x : ℝ)| *
              ‖∑ y : Fin d → ZMod p, ((Y.p y : ℝ) : ℂ) *
                zmodAddChar p (zmodDot (fun i => a * x i) y)‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ (∑ x : Fin d → ZMod p, |(X.p x : ℝ)| ^ 2) *
            (∑ x : Fin d → ZMod p, ‖∑ y : Fin d → ZMod p, ((Y.p y : ℝ) : ℂ) *
              zmodAddChar p (zmodDot (fun i => a * x i) y)‖ ^ 2) := hcs
      _ = (colProb X : ℝ) * ((p : ℝ) ^ d * (colProb Y : ℝ)) := by rw [hX2, hbij, hparseval_d]
      _ = (p : ℝ) ^ d * (colProb X : ℝ) * (colProb Y : ℝ) := by ring
  have hp_card : ((Finset.univ.erase (0 : ZMod p)).card : ℝ) ≤ (p : ℝ) := by
    have hle : (Finset.univ.erase (0 : ZMod p)).card ≤ p :=
      (Finset.card_erase_le).trans_eq (by rw [Finset.card_univ, ZMod.card])
    exact_mod_cast hle
  have hsum_nz :
      (p : ℝ) * (colProb (chorGoldreichZModIPDist X Y) : ℝ) - 1 ≤
        (p : ℝ) * ((p : ℝ) ^ d * (colProb X : ℝ) * (colProb Y : ℝ)) := by
    have hparse := zmodDFT_parseval_ne_zero w
    rw [hw_sum, hw_sq, one_pow] at hparse
    rw [← hparse]
    calc
      ∑ a ∈ Finset.univ.erase (0 : ZMod p), ‖zmodDFT w a‖ ^ 2
          ≤ ∑ _a ∈ Finset.univ.erase (0 : ZMod p),
              ((p : ℝ) ^ d * (colProb X : ℝ) * (colProb Y : ℝ)) :=
            Finset.sum_le_sum fun a ha => hfreq_bound a (Finset.mem_erase.mp ha).1
      _ = ((Finset.univ.erase (0 : ZMod p)).card : ℝ) *
            ((p : ℝ) ^ d * (colProb X : ℝ) * (colProb Y : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (p : ℝ) * ((p : ℝ) ^ d * (colProb X : ℝ) * (colProb Y : ℝ)) :=
            mul_le_mul_of_nonneg_right hp_card (by
              have hX : (0 : ℝ) ≤ (colProb X : ℝ) := by exact_mod_cast colProb_nonneg X
              have hY : (0 : ℝ) ≤ (colProb Y : ℝ) := by exact_mod_cast colProb_nonneg Y
              positivity)
  have hreal :
      ((colProb (chorGoldreichZModIPDist X Y) - (1 : ℚ) / (p : ℚ) : ℚ) : ℝ) ≤
        (((p : ℚ) ^ d * colProb X * colProb Y : ℚ) : ℝ) := by
    push_cast
    have hmul :
        (p : ℝ) * ((colProb (chorGoldreichZModIPDist X Y) : ℝ) - 1 / (p : ℝ)) ≤
          (p : ℝ) * ((p : ℝ) ^ d * (colProb X : ℝ) * (colProb Y : ℝ)) := by
      have hlhs : (p : ℝ) * ((colProb (chorGoldreichZModIPDist X Y) : ℝ) - 1 / (p : ℝ)) =
          (p : ℝ) * (colProb (chorGoldreichZModIPDist X Y) : ℝ) - 1 := by
        field_simp [ne_of_gt hp_pos]
      rw [hlhs]
      exact hsum_nz
    exact le_of_mul_le_mul_left hmul hp_pos
  exact_mod_cast hreal

/-- **Chor–Goldreich Finite-Field Multi-Bit Inner-Product Total-Variation Bound:**
`4 * tvDist (⟨X, Y⟩ mod p) U_p ^ 2 ≤ p ^ (d + 1) * colProb X * colProb Y`. -/
theorem chor_goldreich_zmod_ip_tvDist_sq {p d : ℕ} [Fact p.Prime]
    (X Y : NisanZuckermanExtractorCore.Dist (Fin d → ZMod p)) :
    4 * tvDist (chorGoldreichZModIPDist X Y) (unifDist (ZMod p)) ^ 2 ≤
      (p : ℚ) ^ (d + 1) * colProb X * colProb Y := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have h4 := four_mul_tvDist_zmod_sq_le (chorGoldreichZModIPDist X Y)
  have hcol := chor_goldreich_zmod_ip_colProb_le X Y
  have hmul := mul_le_mul_of_nonneg_left hcol (le_of_lt hp_pos)
  have hlhs : (p : ℚ) * (colProb (chorGoldreichZModIPDist X Y) - (1 : ℚ) / (p : ℚ)) =
      normColProb (chorGoldreichZModIPDist X Y) - 1 := by
    unfold normColProb
    field_simp [ne_of_gt hp_pos]
  have hrhs : (p : ℚ) * ((p : ℚ) ^ d * colProb X * colProb Y) =
      (p : ℚ) ^ (d + 1) * colProb X * colProb Y := by
    rw [pow_succ']
    ring
  rw [hlhs, hrhs] at hmul
  linarith

end ChorGoldreichIP

/-! ## Section 2: BIW (`2006`) Seedless Multi-Source Extractor Headline Theorems -/

section BIWExtractors

/-- Predicate that a deterministic 2-source function `Ext : α × β → γ` is a seedless
`(k₁, k₂, ε)`-two-source extractor. -/
def IsTwoSourceExtractor {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq γ] [Nonempty γ]
    (Ext : α × β → γ) (k₁ k₂ : ℕ) (ε : ℚ) : Prop :=
  ∀ (X : NisanZuckermanExtractorCore.Dist α) (Y : NisanZuckermanExtractorCore.Dist β),
    HasMinEntropy X k₁ → HasMinEntropy Y k₂ →
      tvDist (mapDist Ext (prodDist X Y)) (unifDist γ) ≤ ε

/-- Predicate that a deterministic 3-source function `Ext : (α × β) × γ → δ` is a seedless
`(k₁, k₂, k₃, ε)`-three-source extractor. -/
def IsThreeSourceExtractor {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [DecidableEq δ] [Nonempty δ]
    (Ext : (α × β) × γ → δ) (k₁ k₂ k₃ : ℕ) (ε : ℚ) : Prop :=
  ∀ (X : NisanZuckermanExtractorCore.Dist α) (Y : NisanZuckermanExtractorCore.Dist β)
    (Z : NisanZuckermanExtractorCore.Dist γ),
    HasMinEntropy X k₁ → HasMinEntropy Y k₂ → HasMinEntropy Z k₃ →
      tvDist (mapDist Ext (prodDist (prodDist X Y) Z)) (unifDist δ) ≤ ε

/-- **Chor–Goldreich (`1988`) Binary Inner-Product Two-Source Extractor Certificate:**
`ipBit` is an unconditional `(k₁, k₂, 1 / (2 * 2^e))`-two-source extractor whenever
`n + 2 * e ≤ k₁ + k₂`. -/
theorem chor_goldreich_ip_isTwoSourceExtractor {n k₁ k₂ e : ℕ} (hparam : n + 2 * e ≤ k₁ + k₂) :
    IsTwoSourceExtractor (fun xy : (Fin n → Bool) × (Fin n → Bool) => ipBit xy.1 xy.2)
      k₁ k₂ ((1 : ℚ) / (2 * (2 : ℚ) ^ e)) :=
  fun _ _ hX hY => chor_goldreich_two_source_ip_extractor hX hY hparam

/-- **BIW (`2006`) Unconditional Three-Source Seedless Extractor (`biw06_three_source_extractor`):**
Over every prime field `ZMod p`, the deterministic map `(x, y, z) ↦ x * y + z` is a seedless
`(k₁, k₂, k₃, ε)`-three-source extractor extracting all `log₂ p` bits whenever
`p² ≤ 4 * ε² * 2^(k₁ + k₂ + k₃)` (i.e. `k₁ + k₂ + k₃ ≥ 2 log₂ p + 2 log₂(1 / (2 ε))`). -/
theorem biw06_three_source_extractor {p k₁ k₂ k₃ : ℕ} [Fact p.Prime]
    {ε : ℚ} (hε : 0 ≤ ε)
    (hparam : (p : ℚ) ^ 2 ≤ 4 * ε ^ 2 * (2 : ℚ) ^ (k₁ + k₂ + k₃)) :
    IsThreeSourceExtractor (biwThreeSourceMap p) k₁ k₂ k₃ ε :=
  fun _ _ _ hX hY hZ => biw06_three_source_minEntropy_tvDist_le hX hY hZ hε hparam

/-- **BIW (`2006`) Few-Source Seedless Extractor (`biw06_few_source_extractor`):**
For every prime `p ≥ 8`, depth `d : ℕ`, and `3 ^ (d + 1)` independent sources `xs` over `ZMod p`
satisfying `normColProb (xs i) ≤ u₀` with `biwTreeEnvelope p u₀ d ≤ 2` (in particular, at any
min-entropy rate `≥ 1/2 + 1 / (2 * 3 ^ d)`), the seedless ternary-tree extractor
`biwTreeCondense (d + 1) xs` extracts all `log₂ p` bits with
`4 * tvDist² ≤ 8 / p` (`tvDist ≤ √(2 / p)`). -/
theorem biw06_few_source_extractor {p d : ℕ} [Fact p.Prime] (hp8 : 8 ≤ p)
    {u₀ : ℚ} (hu₀ : 0 ≤ u₀) (henv : biwTreeEnvelope p u₀ d ≤ 2)
    (xs : Fin (3 ^ (d + 1)) → NisanZuckermanExtractorCore.Dist (ZMod p))
    (hxs : ∀ i, normColProb (xs i) ≤ u₀) :
    4 * tvDist (biwTreeCondense (d + 1) xs) (unifDist (ZMod p)) ^ 2 ≤ (8 : ℚ) / (p : ℚ) ∧
      (tvDist (biwTreeCondense (d + 1) xs) (unifDist (ZMod p)) : ℝ) ≤
        Real.sqrt ((2 : ℝ) / (p : ℝ)) :=
  ⟨(biwTreeCondense_polish_tvDist_sq hp8 hu₀ henv xs hxs).2,
   biwTreeCondense_polish_tvDist_real hp8 hu₀ henv xs hxs⟩

/-- **Constant-Source Seedless Extraction for EVERY Constant Min-Entropy Rate `1/2 + δ`
(`biw06_constant_rate_above_half_extractor`):**
For every real `δ > 0`, there exists a constant tree depth `d` (depending ONLY on `δ`, using a
constant `3 ^ (d + 1)` independent sources independent of `p`) such that for every prime `p ≥ 8`
and every `3 ^ (d + 1)` independent sources `xs` on `ZMod p` satisfying
`(colProb (xs i) : ℝ) ≤ (1 / 2 : ℝ) * (p : ℝ) ^ (-(1 / 2 + δ))` (Rényi-2 / min-entropy rate
`≥ 1/2 + δ`), `biwTreeCondense (d + 1) xs` has statistical distance `≤ √(2 / p)` from uniform
on `ZMod p` with zero seed. -/
theorem biw06_constant_rate_above_half_extractor {δ : ℝ} (hδ : 0 < δ) :
    ∃ d : ℕ, ∀ (p : ℕ) [Fact p.Prime], 8 ≤ p →
      ∀ (xs : Fin (3 ^ (d + 1)) → NisanZuckermanExtractorCore.Dist (ZMod p)),
        (∀ i, (colProb (xs i) : ℝ) ≤ (1 / 2 : ℝ) * (p : ℝ) ^ (-(1 / 2 + δ))) →
        (tvDist (biwTreeCondense (d + 1) xs) (unifDist (ZMod p)) : ℝ) ≤
          Real.sqrt ((2 : ℝ) / (p : ℝ)) := by
  -- Choose `d` so that `1 ≤ 2 * δ * 3 ^ d`, i.e., `3 ^ d ≥ 1 / (2 * δ)`.
  obtain ⟨d, hd⟩ : ∃ d : ℕ, (1 : ℝ) ≤ 2 * δ * (3 : ℝ) ^ d := by
    have h3k : ∀ k : ℕ, (k : ℝ) ≤ (3 : ℝ) ^ k := by
      intro k
      induction k with
      | zero => norm_num
      | succ k ih =>
          push_cast
          rw [pow_succ']
          have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ k := one_le_pow₀ (by norm_num)
          linarith
    obtain ⟨n, hn⟩ := exists_nat_gt ((1 : ℝ) / (2 * δ))
    refine ⟨n, ?_⟩
    have hgt : (1 : ℝ) / (2 * δ) < (3 : ℝ) ^ n := lt_of_lt_of_le hn (h3k n)
    rw [div_lt_iff₀ (by positivity)] at hgt
    linarith
  refine ⟨d, fun p _ hp8 xs hxs => ?_⟩
  have hp_r : (8 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp8
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  -- Choose rational threshold `u₀ = max_i normColProb (xs i)` (exact `ℚ`, bounded by `(p/2)^(1/2 - δ)`!)
  have hfin_ne : (Finset.univ : Finset (Fin (3 ^ (d + 1)))).Nonempty :=
    ⟨⟨0, by positivity⟩, Finset.mem_univ _⟩
  let u₀ : ℚ := Finset.univ.sup' hfin_ne (fun i => normColProb (xs i))
  have hu₀_ge : ∀ i, normColProb (xs i) ≤ u₀ := fun i =>
    Finset.le_sup' (fun j => normColProb (xs j)) (Finset.mem_univ i)
  have hu₀_nn : 0 ≤ u₀ :=
    (normColProb_nonneg (xs ⟨0, by positivity⟩)).trans (hu₀_ge ⟨0, by positivity⟩)
  have hu₀_real_le : (u₀ : ℝ) ≤ (1 / 2 : ℝ) * (p : ℝ) ^ (1 / 2 - δ) := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hfin_ne (fun i => normColProb (xs i))
    have hu_eq : u₀ = normColProb (xs i₀) := hi₀
    rw [hu_eq]
    unfold normColProb
    push_cast
    calc
      (p : ℝ) * (colProb (xs i₀) : ℝ)
          ≤ (p : ℝ) * ((1 / 2 : ℝ) * (p : ℝ) ^ (-(1 / 2 + δ))) :=
            mul_le_mul_of_nonneg_left (hxs i₀) (le_of_lt hp_pos)
      _ = (1 / 2 : ℝ) * ((p : ℝ) ^ (1 : ℝ) * (p : ℝ) ^ (-(1 / 2 + δ))) := by
            rw [Real.rpow_one]; ring
      _ = (1 / 2 : ℝ) * (p : ℝ) ^ (1 / 2 - δ) := by
            rw [← Real.rpow_add hp_pos]
            congr 2
            ring
  have henv_le : biwTreeEnvelope p u₀ d ≤ 2 := by
    have henv_r : ((biwTreeEnvelope p u₀ d : ℚ) : ℝ) ≤ (2 : ℝ) := by
      unfold biwTreeEnvelope
      push_cast
      have hu₀_r_nn : (0 : ℝ) ≤ (u₀ : ℝ) := by exact_mod_cast hu₀_nn
      have h3d_pos : (0 : ℝ) < ((3 : ℕ) ^ d : ℝ) := by positivity
      have hexp_eq : 2 * (ternaryExp d : ℝ) + 1 = (3 : ℝ) ^ d := by
        exact_mod_cast two_mul_ternaryExp_add_one d
      -- Square both sides to avoid fractional exponents on `(2/p)`!
      have hsq : (((u₀ : ℝ) ^ (3 ^ d) * (2 / (p : ℝ)) ^ ternaryExp d)) ^ 2 ≤ 1 := by
        have h1 : (u₀ : ℝ) ^ (3 ^ d) ≤ ((1 / 2 : ℝ) * (p : ℝ) ^ (1 / 2 - δ)) ^ (3 ^ d) :=
          pow_le_pow_left₀ hu₀_r_nn hu₀_real_le (3 ^ d)
        have h2 : (((u₀ : ℝ) ^ (3 ^ d) * (2 / (p : ℝ)) ^ ternaryExp d)) ^ 2 ≤
            ((((1 / 2 : ℝ) * (p : ℝ) ^ (1 / 2 - δ)) ^ (3 ^ d)) *
              (2 / (p : ℝ)) ^ ternaryExp d) ^ 2 := by
          exact pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_right h1 (by positivity)) 2
        have h3 :
            ((((1 / 2 : ℝ) * (p : ℝ) ^ (1 / 2 - δ)) ^ (3 ^ d)) *
              (2 / (p : ℝ)) ^ ternaryExp d) ^ 2 =
            ((1 / 2 : ℝ) ^ (2 * 3 ^ d - 2 * ternaryExp d) *
              (p : ℝ) ^ (1 - 2 * δ * (3 : ℝ) ^ d)) := by
          have h2pow : ((1 / 2 : ℝ) ^ (3 ^ d)) ^ 2 * ((2 : ℝ) ^ ternaryExp d) ^ 2 =
              (1 / 2 : ℝ) ^ (2 * 3 ^ d - 2 * ternaryExp d) := by
            have hsub : 2 * 3 ^ d - 2 * ternaryExp d = 3 ^ d + 1 := by
              have := two_mul_ternaryExp_add_one d; omega
            rw [hsub, ← pow_mul, ← pow_mul]
            have hadd : 3 ^ d * 2 = (3 ^ d + 1) + (ternaryExp d * 2) := by
              have := two_mul_ternaryExp_add_one d; omega
            rw [hadd, pow_add, mul_assoc, ← mul_pow]
            norm_num
          have hppow :
              (((p : ℝ) ^ (1 / 2 - δ)) ^ (3 ^ d)) ^ 2 * ((p : ℝ)⁻¹ ^ ternaryExp d) ^ 2 =
                (p : ℝ) ^ (1 - 2 * δ * (3 : ℝ) ^ d) := by
            rw [← Real.rpow_natCast ((p : ℝ) ^ (1 / 2 - δ)),
              ← Real.rpow_mul (le_of_lt hp_pos),
              ← Real.rpow_natCast _ 2, ← Real.rpow_mul (le_of_lt hp_pos),
              ← Real.rpow_natCast (p : ℝ)⁻¹, ← Real.rpow_natCast _ 2,
              ← Real.rpow_mul (by positivity),
              Real.inv_rpow (le_of_lt hp_pos), ← Real.rpow_neg (le_of_lt hp_pos),
              ← Real.rpow_add hp_pos]
            congr 1
            push_cast
            linarith [hexp_eq]
          calc
            ((((1 / 2 : ℝ) * (p : ℝ) ^ (1 / 2 - δ)) ^ (3 ^ d)) *
                (2 / (p : ℝ)) ^ ternaryExp d) ^ 2
                = (((1 / 2 : ℝ) ^ (3 ^ d)) ^ 2 * ((2 : ℝ) ^ ternaryExp d) ^ 2) *
                    ((((p : ℝ) ^ (1 / 2 - δ)) ^ (3 ^ d)) ^ 2 *
                      ((p : ℝ)⁻¹ ^ ternaryExp d) ^ 2) := by
                  rw [mul_pow, mul_pow, div_eq_mul_inv, mul_pow, mul_pow]
                  ring
            _ = (1 / 2 : ℝ) ^ (2 * 3 ^ d - 2 * ternaryExp d) *
                  (p : ℝ) ^ (1 - 2 * δ * (3 : ℝ) ^ d) := by rw [h2pow, hppow]
        have h4 : (1 / 2 : ℝ) ^ (2 * 3 ^ d - 2 * ternaryExp d) ≤ 1 :=
          pow_le_one₀ (by norm_num) (by norm_num)
        have h5 : (p : ℝ) ^ (1 - 2 * δ * (3 : ℝ) ^ d) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
        have h6 : (1 / 2 : ℝ) ^ (2 * 3 ^ d - 2 * ternaryExp d) *
            (p : ℝ) ^ (1 - 2 * δ * (3 : ℝ) ^ d) ≤ 1 := by
          have : (0 : ℝ) ≤ (p : ℝ) ^ (1 - 2 * δ * (3 : ℝ) ^ d) := by positivity
          nlinarith
        linarith
      have hnn : (0 : ℝ) ≤ (u₀ : ℝ) ^ (3 ^ d) * (2 / (p : ℝ)) ^ ternaryExp d := by positivity
      nlinarith
    exact_mod_cast henv_r
  exact biwTreeCondense_polish_tvDist_real hp8 hu₀_nn henv_le xs hu₀_ge

end BIWExtractors

/-! ## Section 3: Sharp 1-Source Deterministic Impossibility Barrier -/

section OneSourceImpossibility

/-- **Sharp 1-Source Deterministic Impossibility Theorem (`biw06_one_source_extractor_impossible`):**
For every `n ≥ 1` and every deterministic Boolean function `f : (Fin n → Bool) → Bool`, there
exists a flat `(n - 1)`-source `D : Dist (Fin n → Bool)` (`HasMinEntropy D (n - 1)`) and an output
bit `b : Bool` such that `mapDist f D = diracDist b` and
`tvDist (mapDist f D) (unifDist Bool) = 1 / 2`. -/
theorem biw06_one_source_extractor_impossible {n : ℕ} (hn : 1 ≤ n)
    (f : (Fin n → Bool) → Bool) :
    ∃ (D : NisanZuckermanExtractorCore.Dist (Fin n → Bool)) (b : Bool),
      HasMinEntropy D (n - 1) ∧
      mapDist f D = diracDist b ∧
      tvDist (mapDist f D) (unifDist Bool) = (1 : ℚ) / 2 := by
  let Strue : Finset (Fin n → Bool) := Finset.univ.filter (fun x => f x = true)
  let Sfalse : Finset (Fin n → Bool) := Finset.univ.filter (fun x => f x = false)
  have hsum_card : Strue.card + Sfalse.card = 2 ^ n := by
    have h1 : Strue.card + (Finset.univ.filter (fun x => ¬f x = true)).card =
        (Finset.univ : Finset (Fin n → Bool)).card :=
      Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun x => f x = true)
    have h2 : Finset.univ.filter (fun x => ¬f x = true) = Sfalse := by
      ext x; simp [Sfalse]
    rw [h2, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h1
    exact h1
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ k => simp [pow_succ']
  have hex_fiber : ∃ b : Bool, 2 ^ (n - 1) ≤ (Finset.univ.filter (fun x => f x = b)).card := by
    by_cases ht : 2 ^ (n - 1) ≤ Strue.card
    · exact ⟨true, ht⟩
    · exact ⟨false, by change 2 ^ (n - 1) ≤ Sfalse.card; omega⟩
  rcases hex_fiber with ⟨b, hb_card⟩
  let S : Finset (Fin n → Bool) := Finset.univ.filter (fun x => f x = b)
  have hSne : S.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (by positivity) hb_card)
  let D : NisanZuckermanExtractorCore.Dist (Fin n → Bool) := unifFinsetDist S hSne
  have hmin : HasMinEntropy D (n - 1) := by
    intro x
    unfold D unifFinsetDist
    dsimp only
    split_ifs
    · have hpos : (0 : ℚ) < (2 : ℚ) ^ (n - 1) := by positivity
      have hle : (2 : ℚ) ^ (n - 1) ≤ (S.card : ℚ) := by exact_mod_cast hb_card
      exact one_div_le_one_div_of_le hpos hle
    · positivity
  have hmap : mapDist f D = diracDist b := by
    ext y
    unfold mapDist diracDist D unifFinsetDist
    dsimp only
    by_cases hy : y = b
    · subst hy
      have hterm : ∀ x : Fin n → Bool,
          (if f x = y then if x ∈ S then (1 : ℚ) / (S.card : ℚ) else 0 else 0) =
          if x ∈ S then (1 : ℚ) / (S.card : ℚ) else 0 := by
        intro x
        by_cases hx : x ∈ S
        · have hfx : f x = y := (Finset.mem_filter.mp hx).2
          simp [hx, hfx]
        · simp [hx]
      simp_rw [hterm]
      simp only [↓reduceIte]
      exact (unifFinsetDist S hSne).sum_one
    · have hzero : ∀ x : Fin n → Bool,
          (if f x = y then if x ∈ S then (1 : ℚ) / (S.card : ℚ) else 0 else 0) = 0 := by
        intro x
        by_cases hx : x ∈ S
        · have hfx : f x = b := (Finset.mem_filter.mp hx).2
          have hne : f x ≠ y := by rw [hfx]; exact Ne.symm hy
          simp [hne]
        · simp [hx]
      simp_rw [hzero]
      simp [hy]
  have htv : tvDist (mapDist f D) (unifDist Bool) = (1 : ℚ) / 2 := by
    rw [hmap]
    have h2 := two_mul_tvDist_bool_unif (diracDist b)
    have hdiff : |(diracDist b).p false - (diracDist b).p true| = 1 := by
      cases b <;> norm_num [diracDist]
    linarith
  exact ⟨D, b, hmin, hmap, htv⟩

/-- **Multi-Bit 1-Source Impossibility Corollary (`biw06_one_source_multibit_impossible`):**
For every `n ≥ 1`, `m ≥ 1`, and deterministic `f : (Fin n → Bool) → (Fin m → Bool)`, there exists
an `(n - 1)`-source `D` on `Fin n → Bool` with `1 / 2 ≤ tvDist (mapDist f D) (unifDist (Fin m → Bool))`. -/
theorem biw06_one_source_multibit_impossible {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (f : (Fin n → Bool) → (Fin m → Bool)) :
    ∃ D : NisanZuckermanExtractorCore.Dist (Fin n → Bool),
      HasMinEntropy D (n - 1) ∧
      (1 : ℚ) / 2 ≤ tvDist (mapDist f D) (unifDist (Fin m → Bool)) := by
  let idx0 : Fin m := ⟨0, by omega⟩
  let proj : (Fin m → Bool) → Bool := fun v => v idx0
  obtain ⟨D, _, hmin, _, htv⟩ := biw06_one_source_extractor_impossible hn (fun x => proj (f x))
  refine ⟨D, hmin, ?_⟩
  have hdp := tvDist_mapDist_le proj (mapDist f D) (unifDist (Fin m → Bool))
  have hcomp : mapDist proj (mapDist f D) = mapDist (fun x => proj (f x)) D :=
    mapDist_comp proj f D
  have hunif_proj : mapDist proj (unifDist (Fin m → Bool)) = unifDist Bool := by
    apply mapDist_unif_of_regular proj (2 ^ (m - 1))
    intro b
    have hcard_eq : (Finset.univ.filter (fun v : Fin m → Bool => v idx0 = b)).card =
        2 ^ (m - 1) := by
      cases m with
      | zero => omega
      | succ k =>
          have hbij : (Finset.univ.filter (fun v : Fin (k + 1) → Bool => v idx0 = b)).card =
              (Finset.univ : Finset (Fin k → Bool)).card := by
            refine Finset.card_bij (fun v _ => fun i : Fin k => v i.succ) ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro v₁ hv₁ v₂ hv₂ htail
              have h1 : v₁ 0 = b := (Finset.mem_filter.mp hv₁).2
              have h2 : v₂ 0 = b := (Finset.mem_filter.mp hv₂).2
              funext i
              refine Fin.cases (h1.trans h2.symm) (fun j => congrFun htail j) i
            · intro t _
              refine ⟨Fin.cons (α := fun _ => Bool) b t, ?_, by funext i; rfl⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
          rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
          simp
    exact hcard_eq
  rw [hcomp, hunif_proj, htv] at hdp
  exact hdp

end OneSourceImpossibility

end PNP.BIW06FewSourceExtractorTheorem
