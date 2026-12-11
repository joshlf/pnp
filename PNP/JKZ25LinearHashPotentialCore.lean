/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GZ97ErrorReductionAndUniversalHashCore
import PNP.IK10MomentMethodChernoffCore
import PNP.SupermarketMeanFieldDoublyExpTheorem
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear Hashing Potential Functions & Warmup Max-Load Bounds (`JKZ '25` §§2–4)

This module formalizes Sections 2–4 of Michael Jaber, Vinayak M. Kumar, and David Zuckerman,
*"Linear Hashing Is Optimal"* (*STOC 2025*, `doi:10.1145/3717823.3718208`; ECCC TR25-064;
`doi:10.48550/arXiv.2505.14061`), anchoring directly on `PNP.GZ97ErrorReductionAndUniversalHashCore`,
`PNP.IK10MomentMethodChernoffCore`, and `PNP.SupermarketMeanFieldDoublyExpTheorem`:

1. **`F₂`-Linear Maps, Subspace Spans, & Surjective Kernel Equivalence (`Section 1`):**
   - Bridges `F2LinearMap u ℓ := GZ97.LinearHash u ℓ` and `evalF2 := GZ97.evalLinearHash`, defines
     the maximum bin load `maxLoad S h` (`Definition 1`), surjective linear maps `SurjF2LinearMap`,
     linear independence `LinIndep`, and coset span `spanFinset`.
   - Proves via elementary `ZMod 2` basis extension (`extendLinIndepToBasis`) that sampling a
     uniformly random surjective linear map `h : 𝔽₂^u → 𝔽₂^ℓ` induces the exact same kernel
     distribution as sampling `k = u - ℓ` linearly independent kernel vectors `v₁, ..., v_k`
     sequentially (`surjF2_expect_eq_linIndep_expect`, `surjF2_prob_eq_linIndep_prob`).
2. **Coset Loads `S_i`, Exponential Potentials `Φ_i`, & Core Lemmas (`Section 2`):**
   - Defines `cosetLoad S vs x = |(x + Span(vs)) ∩ S|` (`(1)`) and
     `potential S b vs = E_{x}[b^{cosetLoad S vs x}]`.
   - Proves **Lemma 1** (`lemma1_heavy_bin_potential_lb`, `b ≥ 1`), **Lemma 2**
     (`lemma2_light_bin_potential_lb`, `0 ≤ b ≤ 1`), **Claim 1** (`claim1_cosetLoad_add`),
     **Lemma 3** (`lemma3_cond_expect_potential_sq`, `E_{v ∉ V_i}[Φ_{i+1}] ≤ Φ_i^2`), and
     **Lemma 4** (`lemma4_potential_doubling_and_mono`, `Φ_{i+1} - 1 ≥ 2(Φ_i - 1)` and
     `Φ_{i+1} ≤ Φ_i` when `b ≤ 1`).
   - Packages the sequential subspace sampling chain (`subspaceStep`, `subspaceWeight`,
     `subspaceInit`) into `SupermarketMeanFieldDoublyExpTheorem.trajWeight` and proves exact
     weight equivalence (`subspaceTraj_eq_linIndep_prob`).
3. **Existential Bound (`Theorem 6`), `Lemma 5`, & Warmup `Theorem 7` (`Section 3`):**
   - Proves **Theorem 6** (`jkz25_theorem6_existential_max_load`): for `ℓ ≥ 2`, `u ≥ ℓ`,
     `|S| = 2^ℓ`, there exists `h : SurjF2LinearMap u ℓ` with `M(S, h) < 2 ln n / ln ln n`.
   - Proves **Claim 2** (`claim2_linear_upper_bound`) and **Lemma 5** (`jkz25_lemma5_quad_tail`),
     together with **Remark 1** tightness (`jkz25_remark1_lemma5_tight`).
   - Mechanizes **`[JKZ25-E1]`** (`jkz25_e1_ell_one_div_zero_witness`): at `ℓ = 1` (`n = 2`),
     `log₂(log₂ 2) = 0` divides by zero and `ln(ln 2) < 0` breaks `Theorem 1 / 6 / 7`,
     and proves repaired **Theorem 7** (`jkz25_theorem7_warmup_linear_tail`) with `ℓ ≥ 2`.
-/

set_option autoImplicit false

namespace PNP.JKZ25LinearHashPotentialCore

open scoped BigOperators
open Finset
open PNP.GZ97ErrorReductionAndUniversalHashCore
open PNP.IK10MomentMethodChernoffCore
open PNP.SupermarketMeanFieldDoublyExpTheorem

/-! ## Section 1: `𝔽₂`-Linear Maps, Spans, Linear Independence, & Surjective Equivalence -/

section F2LinearAlgebra

/-- Linear hash map `𝔽₂^u → 𝔽₂^ℓ`, identified with `GZ97.LinearHash u ℓ` (`ℓ × u` matrix over
`ZMod 2`). -/
abbrev F2LinearMap (u ℓ : ℕ) : Type := LinearHash u ℓ

/-- Evaluate an `𝔽₂`-linear map `h : F2LinearMap u ℓ` on `x : Cube u`. -/
def evalF2 {u ℓ : ℕ} (h : F2LinearMap u ℓ) (x : Cube u) : Cube ℓ :=
  evalLinearHash h x

/-- **Definition 1 (`maxLoad`):** Maximum bin load `max_{y ∈ 𝔽₂^ℓ} |h⁻¹(y) ∩ S|`. -/
def maxLoad {u ℓ : ℕ} (S : Finset (Cube u)) (h : F2LinearMap u ℓ) : ℕ :=
  Finset.univ.sup fun y : Cube ℓ => (S.filter fun x => evalF2 h x = y).card

/-- Every bin load under `h` is at most `maxLoad S h`, and `maxLoad S h ≤ S.card`. -/
theorem fiber_card_le_maxLoad {u ℓ : ℕ} (S : Finset (Cube u)) (h : F2LinearMap u ℓ) (y : Cube ℓ) :
    (S.filter fun x => evalF2 h x = y).card ≤ maxLoad S h :=
  Finset.le_sup (f := fun z : Cube ℓ => (S.filter fun x => evalF2 h x = z).card) (Finset.mem_univ y)

/-- `maxLoad S h` never exceeds the number of balls `S.card`. -/
theorem maxLoad_le_card {u ℓ : ℕ} (S : Finset (Cube u)) (h : F2LinearMap u ℓ) :
    maxLoad S h ≤ S.card := by
  unfold maxLoad
  refine Finset.sup_le fun y _ => ?_
  exact Finset.card_filter_le S _

/-- If `S` is nonempty, there exists a target bin `y : Cube ℓ` attaining `maxLoad S h`. -/
theorem exists_bin_eq_maxLoad {u ℓ : ℕ} (S : Finset (Cube u)) (h : F2LinearMap u ℓ)
    (_hS : S.Nonempty) :
    ∃ y : Cube ℓ, (S.filter fun x => evalF2 h x = y).card = maxLoad S h := by
  have huniv : (Finset.univ : Finset (Cube ℓ)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  obtain ⟨y, _, hy⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Cube ℓ)) huniv
    (fun z : Cube ℓ => (S.filter fun x => evalF2 h x = z).card)
  exact ⟨y, hy.symm⟩

/-- Pointwise `ZMod 2` equality `x + x = 0` on `Cube u`. -/
@[simp] theorem cube_add_self {u : ℕ} (x : Cube u) : x + x = 0 := by
  funext i
  simp only [Pi.add_apply, Pi.zero_apply]
  rcases zmod2_eq_zero_or_one (x i) with h | h <;> rw [h] <;> decide

/-- Pointwise `ZMod 2` subtraction equals addition on `Cube u`. -/
@[simp] theorem cube_sub_eq_add {u : ℕ} (x y : Cube u) : x - y = x + y := by
  funext i
  simp only [Pi.sub_apply, Pi.add_apply]
  rcases zmod2_eq_zero_or_one (x i) with hx | hx <;>
    rcases zmod2_eq_zero_or_one (y i) with hy | hy <;>
    rw [hx, hy] <;> decide

/-- Canceling `x + (x + y) = y` in `Cube u`. -/
@[simp] theorem cube_add_cancel_left {u : ℕ} (x y : Cube u) : x + (x + y) = y := by
  rw [← add_assoc, cube_add_self, zero_add]

/-- Canceling `(x + y) + y = x` in `Cube u`. -/
@[simp] theorem cube_add_cancel_right {u : ℕ} (x y : Cube u) : (x + y) + y = x := by
  rw [add_assoc, cube_add_self, add_zero]

/-- Negation is the identity in `Cube u`. -/
@[simp] theorem cube_neg_eq {u : ℕ} (x : Cube u) : -x = x := by
  have h : -x = 0 - x := by simp
  rw [h, cube_sub_eq_add, zero_add]

/-- `evalF2` maps `0` to `0`. -/
@[simp] theorem evalF2_zero {u ℓ : ℕ} (h : F2LinearMap u ℓ) : evalF2 h 0 = 0 := by
  funext j
  simp [evalF2, evalLinearHash, cubeDot]

/-- `evalF2` is additive over `𝔽₂`. -/
theorem evalF2_add {u ℓ : ℕ} (h : F2LinearMap u ℓ) (x y : Cube u) :
    evalF2 h (x + y) = evalF2 h x + evalF2 h y := by
  funext j
  simp only [evalF2, evalLinearHash, cubeDot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- `evalF2` respects scalar multiplication by `c : ZMod 2`. -/
theorem evalF2_smul {u ℓ : ℕ} (h : F2LinearMap u ℓ) (c : ZMod 2) (x : Cube u) :
    evalF2 h (fun i => c * x i) = fun j => c * evalF2 h x j := by
  rcases zmod2_eq_zero_or_one c with rfl | rfl
  · funext j; simp [evalF2, evalLinearHash, cubeDot]
  · funext j; simp [evalF2, evalLinearHash, cubeDot]

/-- `evalF2 h x = evalF2 h y ↔ evalF2 h (x + y) = 0`. -/
theorem evalF2_eq_iff_add_ker {u ℓ : ℕ} (h : F2LinearMap u ℓ) (x y : Cube u) :
    evalF2 h x = evalF2 h y ↔ evalF2 h (x + y) = 0 := by
  rw [evalF2_add]
  constructor
  · intro hxy; rw [hxy, cube_add_self]
  · intro h0
    calc evalF2 h x = evalF2 h x + 0 := (add_zero _).symm
      _ = evalF2 h x + (evalF2 h x + evalF2 h y) := by rw [h0]
      _ = evalF2 h y := cube_add_cancel_left _ _

/-- Standard `i`-th basis vector in `Cube u`. -/
def stdBasisVec (u : ℕ) (i : Fin u) : Cube u :=
  fun k => if k = i then 1 else 0

/-- Every vector `x : Cube u` expands as `∑ i, x i * stdBasisVec u i`. -/
theorem cube_eq_sum_stdBasis {u : ℕ} (x : Cube u) (coord : Fin u) :
    x coord = ∑ i : Fin u, x i * stdBasisVec u i coord := by
  simp [stdBasisVec]

/-- Surjectivity predicate on `F2LinearMap u ℓ`. -/
def IsSurjF2 {u ℓ : ℕ} (h : F2LinearMap u ℓ) : Prop :=
  ∀ y : Cube ℓ, ∃ x : Cube u, evalF2 h x = y

/-- Decidability of `IsSurjF2`. -/
instance instDecidablePredIsSurjF2 {u ℓ : ℕ} : DecidablePred (@IsSurjF2 u ℓ) :=
  fun _ => Fintype.decidableForallFintype

/-- Subtype of surjective `𝔽₂`-linear maps `𝔽₂^u → 𝔽₂^ℓ`. -/
abbrev SurjF2LinearMap (u ℓ : ℕ) : Type :=
  { h : F2LinearMap u ℓ // IsSurjF2 h }

/-- Canonical projection matrix onto the first `ℓ` coordinates (`ℓ ≤ u`). -/
def projF2Map {u ℓ : ℕ} (_hℓu : ℓ ≤ u) : F2LinearMap u ℓ :=
  fun j i => if i.1 = j.1 then 1 else 0

/-- `projF2Map` is surjective whenever `ℓ ≤ u`. -/
theorem projF2Map_surj {u ℓ : ℕ} (hℓu : ℓ ≤ u) : IsSurjF2 (projF2Map hℓu) := by
  intro y
  refine ⟨fun i => if h : i.1 < ℓ then y ⟨i.1, h⟩ else 0, ?_⟩
  funext j
  simp only [evalF2, evalLinearHash, cubeDot, projF2Map]
  have hj : (⟨j.1, by omega⟩ : Fin u) ∈ (Finset.univ : Finset (Fin u)) := Finset.mem_univ _
  rw [Finset.sum_eq_single ⟨j.1, by omega⟩]
  · simp [j.isLt]
  · intro i _ hi
    have hne : i.1 ≠ j.1 := fun h => hi (Fin.ext h)
    simp [hne]
  · intro hmem; exact absurd hj hmem

/-- `SurjF2LinearMap u ℓ` is nonempty whenever `ℓ ≤ u`. -/
theorem surjF2LinearMap_nonempty {u ℓ : ℕ} (hℓu : ℓ ≤ u) : Nonempty (SurjF2LinearMap u ℓ) :=
  ⟨⟨projF2Map hℓu, projF2Map_surj hℓu⟩⟩

/-- Kernel of `h : F2LinearMap u ℓ` as a finite subset of `Cube u`. -/
def kerFinset {u ℓ : ℕ} (h : F2LinearMap u ℓ) : Finset (Cube u) :=
  Finset.univ.filter fun x => evalF2 h x = 0

/-- Image of `h : F2LinearMap u ℓ` as a finite subset of `Cube ℓ`. -/
def rangeFinset {u ℓ : ℕ} (h : F2LinearMap u ℓ) : Finset (Cube ℓ) :=
  Finset.univ.image (evalF2 h)

/-- `0` lies in `kerFinset h`. -/
theorem zero_mem_kerFinset {u ℓ : ℕ} (h : F2LinearMap u ℓ) : (0 : Cube u) ∈ kerFinset h := by
  simp [kerFinset]

/-- `kerFinset h` is closed under addition. -/
theorem add_mem_kerFinset {u ℓ : ℕ} (h : F2LinearMap u ℓ) {x y : Cube u}
    (hx : x ∈ kerFinset h) (hy : y ∈ kerFinset h) : x + y ∈ kerFinset h := by
  simp only [kerFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy ⊢
  rw [evalF2_add, hx, hy, add_zero]

/-- `IsSurjF2 h` holds iff `rangeFinset h = Finset.univ`. -/
theorem isSurjF2_iff_rangeFinset_eq_univ {u ℓ : ℕ} (h : F2LinearMap u ℓ) :
    IsSurjF2 h ↔ rangeFinset h = Finset.univ := by
  simp only [IsSurjF2, rangeFinset, Finset.eq_univ_iff_forall, Finset.mem_image, Finset.mem_univ,
    true_and]

/-- `IsSurjF2 h` holds iff `(rangeFinset h).card = 2 ^ ℓ`. -/
theorem isSurjF2_iff_card_range {u ℓ : ℕ} (h : F2LinearMap u ℓ) :
    IsSurjF2 h ↔ (rangeFinset h).card = 2 ^ ℓ := by
  rw [isSurjF2_iff_rangeFinset_eq_univ]
  constructor
  · intro heq; rw [heq, Finset.card_univ, card_cube]
  · intro hcard
    exact Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      (by rw [Finset.card_univ, card_cube, hcard])

/-- Exact rank-nullity cardinality product `|ker h| * |Im h| = 2^u`. -/
theorem card_ker_mul_card_range {u ℓ : ℕ} (h : F2LinearMap u ℓ) :
    (kerFinset h).card * (rangeFinset h).card = 2 ^ u := by
  have hfib : ∀ y ∈ rangeFinset h,
      (Finset.univ.filter fun x : Cube u => evalF2 h x = y).card = (kerFinset h).card := by
    intro y hy
    obtain ⟨x₀, _, rfl⟩ := Finset.mem_image.mp hy
    refine Finset.card_bij (fun x _ => x + x₀) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp only [kerFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (evalF2_eq_iff_add_ker h x x₀).mp hx
    · intro x₁ _ x₂ _ heq
      calc x₁ = (x₁ + x₀) + x₀ := (cube_add_cancel_right x₁ x₀).symm
        _ = (x₂ + x₀) + x₀ := by rw [heq]
        _ = x₂ := cube_add_cancel_right x₂ x₀
    · intro z hz
      simp only [kerFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      refine ⟨z + x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, cube_add_cancel_right z x₀⟩
      rw [evalF2_add, hz, zero_add]
  have hsum := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Cube u))) (t := rangeFinset h) (f := evalF2 h)
    (fun x _ => Finset.mem_image_of_mem (evalF2 h) (Finset.mem_univ x))
  rw [Finset.card_univ, card_cube] at hsum
  calc (kerFinset h).card * (rangeFinset h).card
      = ∑ _y ∈ rangeFinset h, (kerFinset h).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ = ∑ y ∈ rangeFinset h, (Finset.univ.filter fun x : Cube u => evalF2 h x = y).card :=
          Finset.sum_congr rfl fun y hy => (hfib y hy).symm
    _ = 2 ^ u := hsum.symm

/-- Every non-surjective linear map has `2 * |Im h| ≤ 2^ℓ` (proper additive coset bound). -/
theorem two_mul_card_range_le_of_not_surj {u ℓ : ℕ} {h : F2LinearMap u ℓ}
    (hns : ¬ IsSurjF2 h) : 2 * (rangeFinset h).card ≤ 2 ^ ℓ := by
  have hne : rangeFinset h ≠ Finset.univ := fun heq => hns ((isSurjF2_iff_rangeFinset_eq_univ h).mpr heq)
  have hsub : ∃ z : Cube ℓ, z ∉ rangeFinset h := by
    by_contra hall
    push Not at hall
    apply hne
    exact Finset.eq_univ_of_forall hall
  obtain ⟨z, hz⟩ := hsub
  let shift : Finset (Cube ℓ) := (rangeFinset h).image (fun y => z + y)
  have hdisj : Disjoint (rangeFinset h) shift := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw2
    obtain ⟨x₁, _, hx₁⟩ := Finset.mem_image.mp hy
    obtain ⟨x₂, _, hx₂⟩ := Finset.mem_image.mp hw1
    apply hz
    refine Finset.mem_image.mpr ⟨x₁ + x₂, Finset.mem_univ _, ?_⟩
    rw [evalF2_add, hx₁, hx₂]
    calc y + (z + y) = y + (y + z) := by rw [add_comm z y]
      _ = z := cube_add_cancel_left y z
  have hshift_card : shift.card = (rangeFinset h).card := by
    refine Finset.card_image_of_injective _ fun y₁ y₂ heq => ?_
    calc y₁ = z + (z + y₁) := (cube_add_cancel_left z y₁).symm
      _ = z + (z + y₂) := by rw [heq]
      _ = y₂ := cube_add_cancel_left z y₂
  have hunion : (rangeFinset h ∪ shift).card ≤ 2 ^ ℓ := by
    rw [← card_cube (m := ℓ), ← Finset.card_univ]
    exact Finset.card_le_card (Finset.subset_univ _)
  rw [Finset.card_union_of_disjoint hdisj, hshift_card] at hunion
  omega

/-- Every `F2LinearMap u ℓ` has `2 ^ (u - ℓ) ≤ (kerFinset h).card`. -/
theorem two_pow_le_card_ker {u ℓ : ℕ} (hℓu : ℓ ≤ u) (h : F2LinearMap u ℓ) :
    2 ^ (u - ℓ) ≤ (kerFinset h).card := by
  have hmul := card_ker_mul_card_range h
  have hr_le : (rangeFinset h).card ≤ 2 ^ ℓ := by
    simpa [card_cube] using Finset.card_le_univ (rangeFinset h)
  have h2u : 2 ^ (u - ℓ) * 2 ^ ℓ = 2 ^ u := by
    rw [← pow_add, Nat.sub_add_cancel hℓu]
  nlinarith [pow_pos (by decide : 0 < 2) ℓ]

/-- A linear map `h : F2LinearMap u ℓ` (`ℓ ≤ u`) is surjective iff `|ker h| = 2 ^ (u - ℓ)`. -/
theorem isSurjF2_iff_card_ker {u ℓ : ℕ} (hℓu : ℓ ≤ u) (h : F2LinearMap u ℓ) :
    IsSurjF2 h ↔ (kerFinset h).card = 2 ^ (u - ℓ) := by
  rw [isSurjF2_iff_card_range]
  have hmul := card_ker_mul_card_range h
  have h2u : 2 ^ (u - ℓ) * 2 ^ ℓ = 2 ^ u := by
    rw [← pow_add, Nat.sub_add_cancel hℓu]
  have hpos_r : 0 < (rangeFinset h).card :=
    Finset.card_pos.mpr ⟨0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, evalF2_zero h⟩⟩
  have hpos_p : 0 < 2 ^ ℓ := pow_pos (by decide : 0 < 2) ℓ
  constructor
  · intro hr
    rw [hr] at hmul
    exact Nat.eq_of_mul_eq_mul_right hpos_p (hmul.trans h2u.symm)
  · intro hk
    rw [hk] at hmul
    have hpos_k : 0 < 2 ^ (u - ℓ) := pow_pos (by decide : 0 < 2) (u - ℓ)
    exact Nat.eq_of_mul_eq_mul_left hpos_k (hmul.trans h2u.symm)

/-- When `h` is not surjective (`ℓ ≤ u`), `2 ^ (u - ℓ + 1) ≤ (kerFinset h).card`. -/
theorem two_pow_succ_le_card_ker_of_not_surj {u ℓ : ℕ} (hℓu : ℓ ≤ u)
    {h : F2LinearMap u ℓ} (hns : ¬ IsSurjF2 h) :
    2 ^ (u - ℓ + 1) ≤ (kerFinset h).card := by
  have hmul := card_ker_mul_card_range h
  have hr := two_mul_card_range_le_of_not_surj hns
  have hpos_r : 0 < (rangeFinset h).card :=
    Finset.card_pos.mpr ⟨0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, evalF2_zero h⟩⟩
  have h2u : 2 ^ (u - ℓ + 1) * (rangeFinset h).card ≤ 2 ^ u := by
    calc 2 ^ (u - ℓ + 1) * (rangeFinset h).card
        = 2 ^ (u - ℓ) * (2 * (rangeFinset h).card) := by rw [pow_succ]; ring
      _ ≤ 2 ^ (u - ℓ) * 2 ^ ℓ := Nat.mul_le_mul_left _ hr
      _ = 2 ^ u := by rw [← pow_add, Nat.sub_add_cancel hℓu]
  nlinarith

/-- Linear combination of `i` vectors `vs : Fin i → Cube u` with coefficients `c : Cube i`. -/
def vecCombo {u i : ℕ} (vs : Fin i → Cube u) (c : Cube i) : Cube u :=
  fun coord => ∑ j : Fin i, c j * vs j coord

/-- `vecCombo` at `0` coefficients equals `0`. -/
@[simp] theorem vecCombo_zero {u i : ℕ} (vs : Fin i → Cube u) : vecCombo vs 0 = 0 := by
  funext coord; simp [vecCombo]

/-- `vecCombo` is linear in the coefficient vector `c`. -/
theorem vecCombo_add {u i : ℕ} (vs : Fin i → Cube u) (c₁ c₂ : Cube i) :
    vecCombo vs (c₁ + c₂) = vecCombo vs c₁ + vecCombo vs c₂ := by
  funext coord
  simp only [vecCombo, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- `vecCombo` on `Fin.snoc vs v` splits into `vecCombo vs` and the last coordinate. -/
theorem vecCombo_snoc {u i : ℕ} (vs : Fin i → Cube u) (v : Cube u) (c : Cube (i + 1)) :
    vecCombo (Fin.snoc vs v) c =
      vecCombo vs (fun j => c j.castSucc) + (fun coord => c (Fin.last i) * v coord) := by
  funext coord
  simp only [vecCombo, Pi.add_apply, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

/-- Predicate that `x : Cube u` lies in the `𝔽₂`-linear span of `vs : Fin i → Cube u`. -/
def inSpan {u i : ℕ} (vs : Fin i → Cube u) (x : Cube u) : Prop :=
  ∃ c : Cube i, vecCombo vs c = x

/-- Decidability of `inSpan`. -/
instance instDecidablePredInSpan {u i : ℕ} (vs : Fin i → Cube u) :
    DecidablePred (inSpan vs) :=
  fun _ => Fintype.decidableExistsFintype

/-- Finite span `spanFinset vs` as the image of `vecCombo vs`. -/
def spanFinset {u i : ℕ} (vs : Fin i → Cube u) : Finset (Cube u) :=
  Finset.univ.image (vecCombo vs)

/-- Membership equivalence `x ∈ spanFinset vs ↔ inSpan vs x`. -/
theorem mem_spanFinset_iff {u i : ℕ} (vs : Fin i → Cube u) (x : Cube u) :
    x ∈ spanFinset vs ↔ inSpan vs x := by
  simp [spanFinset, inSpan]

/-- `0` belongs to `spanFinset vs`. -/
theorem zero_mem_spanFinset {u i : ℕ} (vs : Fin i → Cube u) : (0 : Cube u) ∈ spanFinset vs :=
  (mem_spanFinset_iff vs 0).mpr ⟨0, vecCombo_zero vs⟩

/-- `spanFinset vs` is closed under addition. -/
theorem add_mem_spanFinset {u i : ℕ} (vs : Fin i → Cube u) {x y : Cube u}
    (hx : x ∈ spanFinset vs) (hy : y ∈ spanFinset vs) : x + y ∈ spanFinset vs := by
  obtain ⟨c₁, rfl⟩ := (mem_spanFinset_iff vs x).mp hx
  obtain ⟨c₂, rfl⟩ := (mem_spanFinset_iff vs y).mp hy
  exact (mem_spanFinset_iff vs _).mpr ⟨c₁ + c₂, vecCombo_add vs c₁ c₂⟩

/-- Each vector `vs j` lies in `spanFinset vs`. -/
theorem mem_spanFinset_self {u i : ℕ} (vs : Fin i → Cube u) (j : Fin i) :
    vs j ∈ spanFinset vs := by
  refine (mem_spanFinset_iff vs (vs j)).mpr ⟨fun k => if k = j then 1 else 0, ?_⟩
  funext coord
  simp [vecCombo]

/-- Linear independence of `vs : Fin i → Cube u` over `𝔽₂`: `vecCombo vs` vanishes only at `0`. -/
def LinIndep {u i : ℕ} (vs : Fin i → Cube u) : Prop :=
  ∀ c : Cube i, vecCombo vs c = 0 → c = 0

/-- Decidability of `LinIndep`. -/
instance instDecidableLinIndep {u i : ℕ} (vs : Fin i → Cube u) : Decidable (LinIndep vs) :=
  Fintype.decidableForallFintype

/-- `LinIndep` holds iff `vecCombo vs` is injective. -/
theorem linIndep_iff_injective {u i : ℕ} (vs : Fin i → Cube u) :
    LinIndep vs ↔ Function.Injective (vecCombo vs) := by
  constructor
  · intro h c₁ c₂ heq
    have h0 : vecCombo vs (c₁ + c₂) = 0 := by rw [vecCombo_add, heq, cube_add_self]
    have hc := h (c₁ + c₂) h0
    calc c₁ = c₁ + 0 := (add_zero _).symm
      _ = c₁ + (c₁ + c₂) := by rw [hc]
      _ = c₂ := cube_add_cancel_left c₁ c₂
  · intro hinj c hc
    exact hinj (hc.trans (vecCombo_zero vs).symm)

/-- When `LinIndep vs`, `(spanFinset vs).card = 2 ^ i`. -/
theorem card_spanFinset {u i : ℕ} {vs : Fin i → Cube u} (hvs : LinIndep vs) :
    (spanFinset vs).card = 2 ^ i := by
  unfold spanFinset
  rw [Finset.card_image_of_injective _ ((linIndep_iff_injective vs).mp hvs)]
  rw [Finset.card_univ, card_cube]

/-- Extending a `LinIndep` tuple `vs` by `v ∉ spanFinset vs` preserves `LinIndep`. -/
theorem linIndep_snoc {u i : ℕ} {vs : Fin i → Cube u} (hvs : LinIndep vs)
    {v : Cube u} (hv : v ∉ spanFinset vs) : LinIndep (Fin.snoc vs v) := by
  intro c hc
  rw [vecCombo_snoc] at hc
  rcases zmod2_eq_zero_or_one (c (Fin.last i)) with hlast | hlast
  · have hc0 : vecCombo vs (fun j => c j.castSucc) = 0 := by
      funext coord
      have hc' := congrFun hc coord
      simp only [Pi.add_apply, Pi.zero_apply, hlast, zero_mul, add_zero] at hc'
      exact hc'
    have hrest := hvs (fun j => c j.castSucc) hc0
    funext k
    refine Fin.lastCases ?_ (fun j => ?_) k
    · exact hlast
    · exact congrFun hrest j
  · exfalso
    apply hv
    refine (mem_spanFinset_iff vs v).mpr ⟨fun j => c j.castSucc, ?_⟩
    have hv_eq : vecCombo vs (fun j => c j.castSucc) + v = 0 := by
      funext coord
      have hc' := congrFun hc coord
      simp only [Pi.add_apply, Pi.zero_apply, hlast, one_mul] at hc'
      exact hc'
    calc vecCombo vs (fun j => c j.castSucc)
        = vecCombo vs (fun j => c j.castSucc) + 0 := (add_zero _).symm
      _ = vecCombo vs (fun j => c j.castSucc) + (vecCombo vs (fun j => c j.castSucc) + v) := by
            rw [hv_eq]
      _ = v := cube_add_cancel_left _ _

/-- Span of `Fin.snoc vs v` decomposes as `spanFinset vs ∪ (v + spanFinset vs)`. -/
theorem spanFinset_snoc_eq {u i : ℕ} (vs : Fin i → Cube u) (v : Cube u) :
    spanFinset (Fin.snoc vs v) = spanFinset vs ∪ (spanFinset vs).image (fun w => v + w) := by
  ext x
  simp only [mem_spanFinset_iff, inSpan, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨c, rfl⟩
    rw [vecCombo_snoc]
    rcases zmod2_eq_zero_or_one (c (Fin.last i)) with h0 | h1
    · left; refine ⟨fun j => c j.castSucc, ?_⟩; funext coord; simp [h0]
    · right
      refine ⟨vecCombo vs (fun j => c j.castSucc), ⟨fun j => c j.castSucc, rfl⟩, ?_⟩
      funext coord; simp [h1, add_comm]
  · rintro (⟨c, rfl⟩ | ⟨w, ⟨c, rfl⟩, rfl⟩)
    · refine ⟨Fin.snoc c 0, ?_⟩
      rw [vecCombo_snoc]; funext coord; simp
    · refine ⟨Fin.snoc c 1, ?_⟩
      rw [vecCombo_snoc]; funext coord; simp [add_comm]

/-- When `v ∉ spanFinset vs`, `spanFinset vs` and `v + spanFinset vs` are disjoint. -/
theorem spanFinset_disjoint_shift {u i : ℕ} (vs : Fin i → Cube u) {v : Cube u}
    (hv : v ∉ spanFinset vs) :
    Disjoint (spanFinset vs) ((spanFinset vs).image (fun w => v + w)) := by
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw2
  apply hv
  have hadd := add_mem_spanFinset vs hw1 hy
  rwa [add_assoc, cube_add_self, add_zero] at hadd

/-- For `h : SurjF2LinearMap u ℓ`, `maxLoad S h.1` depends only on `kerFinset h.1`:
`maxLoad S h.1 = Finset.univ.sup (fun x => (S.filter (fun z => z ∈ kerFinset + x)).card)`. -/
theorem maxLoad_eq_sup_coset_ker {u ℓ : ℕ} (S : Finset (Cube u)) (h : SurjF2LinearMap u ℓ) :
    maxLoad S h.1 =
      Finset.univ.sup fun x : Cube u => (S.filter fun z => x + z ∈ kerFinset h.1).card := by
  unfold maxLoad
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun y _ => ?_
    obtain ⟨x, hx⟩ := h.2 y
    refine le_trans (le_of_eq ?_) (Finset.le_sup (f := fun x' : Cube u =>
      (S.filter fun z => x' + z ∈ kerFinset h.1).card) (Finset.mem_univ x))
    congr 1; ext z
    simp only [Finset.mem_filter, kerFinset, Finset.mem_univ, true_and]
    rw [← evalF2_eq_iff_add_ker, hx, eq_comm]
  · refine Finset.sup_le fun x _ => ?_
    refine le_trans (le_of_eq ?_) (Finset.le_sup (f := fun y : Cube ℓ =>
      (S.filter fun z => evalF2 h.1 z = y).card) (Finset.mem_univ (evalF2 h.1 x)))
    congr 1; ext z
    simp only [Finset.mem_filter, kerFinset, Finset.mem_univ, true_and]
    rw [← evalF2_eq_iff_add_ker, eq_comm]

/-- Standard `k`-element prefix of the canonical basis (`k ≤ u`). -/
def stdBasisTuple (k u : ℕ) (hku : k ≤ u) : Fin k → Cube u :=
  fun j => stdBasisVec u ⟨j.1, by omega⟩

/-- `stdBasisTuple k u hku` is linearly independent whenever `k ≤ u`. -/
theorem linIndep_stdBasisTuple {k u : ℕ} (hku : k ≤ u) : LinIndep (stdBasisTuple k u hku) := by
  intro c hc
  funext j
  have hc_j := congrFun hc ⟨j.1, by omega⟩
  simp only [vecCombo, stdBasisTuple, stdBasisVec, Pi.zero_apply] at hc_j
  rw [Finset.sum_eq_single j] at hc_j
  · simpa using hc_j
  · intro k' _ hk'
    have hne : j ≠ k' := hk'.symm
    have hne_val : (j.1 : ℕ) ≠ (k'.1 : ℕ) := fun h => hne (Fin.ext h)
    simp [hne_val]
  · intro hm; exact absurd (Finset.mem_univ j) hm

/-- Nonemptiness of `{ vs : Fin k → Cube u // LinIndep vs }` when `k ≤ u`. -/
theorem linIndepTuple_nonempty {k u : ℕ} (hku : k ≤ u) :
    Nonempty { vs : Fin k → Cube u // LinIndep vs } :=
  ⟨⟨stdBasisTuple k u hku, linIndep_stdBasisTuple hku⟩⟩

/-- Every additive subset `W : Finset (Cube u)` (`0 ∈ W`, closed under `+`) containing
`spanFinset vs` with `2^i < W.card` admits a vector `v ∈ W \ spanFinset vs`. -/
private theorem exists_extend_in_subspace {u i : ℕ} (W : Finset (Cube u))
    (vs : Fin i → Cube u) (hvs : LinIndep vs)
    (_hsub : spanFinset vs ⊆ W) (hlt : 2 ^ i < W.card) :
    ∃ v ∈ W, v ∉ spanFinset vs := by
  have hcard : (spanFinset vs).card < W.card := by rw [card_spanFinset hvs]; exact hlt
  by_contra hnone
  push Not at hnone
  have hW_sub : W ⊆ spanFinset vs := fun v hv => hnone v hv
  exact absurd (Finset.card_le_card hW_sub) (not_le_of_gt hcard)

/-- Constructive extension of a `LinIndep` `i`-tuple inside `W` (`0 ∈ W`, `+`-closed, `2^k = W.card`)
to a `LinIndep` `k`-tuple spanning `W`. -/
private theorem exists_basis_of_subspace_aux {u : ℕ} (W : Finset (Cube u))
    (hW_add : ∀ x y, x ∈ W → y ∈ W → x + y ∈ W) (k : ℕ) (hkW : W.card = 2 ^ k) :
    ∀ r i : ℕ, k - i = r → i ≤ k → ∀ vs : Fin i → Cube u, LinIndep vs → spanFinset vs ⊆ W →
      ∃ ws : Fin k → Cube u, LinIndep ws ∧ spanFinset ws = W := by
  intro r
  induction r with
  | zero =>
      intro i hr hik vs hvs hsub
      have heq : i = k := by omega
      subst heq
      refine ⟨vs, hvs, Finset.eq_of_subset_of_card_le hsub ?_⟩
      rw [card_spanFinset hvs, hkW]
  | succ r ih =>
      intro i hr hik vs hvs hsub
      have hilt : i < k := by omega
      have hpow_lt : 2 ^ i < 2 ^ k := Nat.pow_lt_pow_right (by decide) hilt
      obtain ⟨v, hvW, hv_not⟩ := exists_extend_in_subspace W vs hvs hsub (hkW ▸ hpow_lt)
      have hsub' : spanFinset (Fin.snoc vs v) ⊆ W := by
        rw [spanFinset_snoc_eq]
        intro x hx
        rcases Finset.mem_union.mp hx with hx1 | hx2
        · exact hsub hx1
        · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx2
          exact hW_add v w hvW (hsub hw)
      exact ih (i + 1) (by omega) (by omega) (Fin.snoc vs v) (linIndep_snoc hvs hv_not) hsub'

/-- Every `SurjF2LinearMap u ℓ` (`ℓ ≤ u`) has `kerFinset h.1 = spanFinset vs` for some
`LinIndep` `(u - ℓ)`-tuple `vs`. -/
theorem exists_linIndep_ker {u ℓ : ℕ} (hℓu : ℓ ≤ u) (h : SurjF2LinearMap u ℓ) :
    ∃ vs : Fin (u - ℓ) → Cube u, LinIndep vs ∧ spanFinset vs = kerFinset h.1 := by
  have hk_card : (kerFinset h.1).card = 2 ^ (u - ℓ) := (isSurjF2_iff_card_ker hℓu h.1).mp h.2
  refine exists_basis_of_subspace_aux (kerFinset h.1)
    (fun _ _ hx hy => add_mem_kerFinset h.1 hx hy) (u - ℓ) hk_card (u - ℓ) 0 rfl
    (Nat.zero_le _) Fin.elim0 (fun c _ => funext fun j => j.elim0) ?_
  intro x hx
  obtain ⟨c, rfl⟩ := (mem_spanFinset_iff Fin.elim0 x).mp hx
  have hc0 : c = 0 := funext fun j => j.elim0
  rw [hc0, vecCombo_zero]
  exact zero_mem_kerFinset h.1

/-- Extending any `LinIndep` `i`-tuple `vs` (`i ≤ u`) to a full `u`-element `LinIndep` basis. -/
private theorem extendLinIndep_full {u : ℕ} :
    ∀ (r i : ℕ), u - i = r → ∀ (hiu : i ≤ u) (vs : Fin i → Cube u), LinIndep vs →
      ∃ B : Fin u → Cube u, LinIndep B ∧
        (∀ j : Fin i, B ⟨j.1, Nat.lt_of_lt_of_le j.isLt hiu⟩ = vs j) := by
  intro r
  induction r with
  | zero =>
      intro i hr hiu vs hvs
      have heq : i = u := by omega
      subst heq
      exact ⟨vs, hvs, fun j => rfl⟩
  | succ r ih =>
      intro i hr hiu vs hvs
      have hilt : i < u := by omega
      have hpow_lt : 2 ^ i < (Finset.univ : Finset (Cube u)).card := by
        rw [Finset.card_univ, card_cube]
        exact Nat.pow_lt_pow_right (by decide) hilt
      obtain ⟨v, _, hv_not⟩ :=
        exists_extend_in_subspace Finset.univ vs hvs (Finset.subset_univ _) hpow_lt
      obtain ⟨B, hB_ind, hB_ext⟩ :=
        ih (i + 1) (by omega) (by omega) (Fin.snoc vs v) (linIndep_snoc hvs hv_not)
      refine ⟨B, hB_ind, fun j => ?_⟩
      simpa [Fin.snoc_castSucc] using hB_ext j.castSucc

-- Matrix-encoded linear equivalence `Cube u ≃ Cube u` induced by a full basis `B : Fin u → Cube u`
-- mapping `stdBasisVec u j ↦ B j`.
private noncomputable def basisEquiv {u : ℕ} (B : Fin u → Cube u) (hB : LinIndep B) :
    Cube u ≃ Cube u :=
  Equiv.ofBijective (vecCombo B)
    ((Fintype.bijective_iff_injective_and_card (vecCombo B)).mpr
      ⟨(linIndep_iff_injective B).mp hB, rfl⟩)

/-- `basisEquiv` preserves addition over `𝔽₂`. -/
private theorem basisEquiv_add {u : ℕ} (B : Fin u → Cube u) (hB : LinIndep B) (x y : Cube u) :
    basisEquiv B hB (x + y) = basisEquiv B hB x + basisEquiv B hB y :=
  vecCombo_add B x y

/-- `basisEquiv.symm` preserves addition over `𝔽₂`. -/
private theorem basisEquiv_symm_add {u : ℕ} (B : Fin u → Cube u) (hB : LinIndep B) (x y : Cube u) :
    (basisEquiv B hB).symm (x + y) = (basisEquiv B hB).symm x + (basisEquiv B hB).symm y := by
  apply (basisEquiv B hB).injective
  rw [Equiv.apply_symm_apply, basisEquiv_add, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- `basisEquiv B hB` evaluates on standard basis vector `stdBasisVec u j` to `B j`. -/
private theorem basisEquiv_stdBasis {u : ℕ} (B : Fin u → Cube u) (hB : LinIndep B) (j : Fin u) :
    basisEquiv B hB (stdBasisVec u j) = B j := by
  change vecCombo B (stdBasisVec u j) = B j
  funext coord
  simp [vecCombo, stdBasisVec]

/-- Represent any additive map `f : Cube u → Cube ℓ` as a matrix `F2LinearMap u ℓ`. -/
private def addFunToMap {u ℓ : ℕ} (f : Cube u → Cube ℓ) : F2LinearMap u ℓ :=
  fun j i => f (stdBasisVec u i) j

/-- Additive maps commute with `vecCombo`. -/
private theorem addFun_vecCombo {u v k : ℕ} (g : Cube u → Cube v)
    (hg0 : g 0 = 0) (hg_add : ∀ x y, g (x + y) = g x + g y)
    (ws : Fin k → Cube u) (c : Cube k) :
    g (vecCombo ws c) = vecCombo (fun j => g (ws j)) c := by
  have hsum : ∀ (S : Finset (Fin k)),
      g (fun coord => ∑ j ∈ S, c j * ws j coord) =
        fun coord => ∑ j ∈ S, c j * g (ws j) coord := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa [show (fun _ : Fin u => (0 : ZMod 2)) = 0 from rfl,
        show (fun _ : Fin v => (0 : ZMod 2)) = 0 from rfl] using hg0
    | @insert a s ha ih =>
        have hsp : (fun coord => ∑ j ∈ insert a s, c j * ws j coord) =
            (fun coord => c a * ws a coord) +
              (fun coord => ∑ j ∈ s, c j * ws j coord) := by
          funext coord; rw [Finset.sum_insert ha]; rfl
        rw [hsp, hg_add, ih]
        funext coord
        rw [Finset.sum_insert ha, Pi.add_apply]
        rcases zmod2_eq_zero_or_one (c a) with hca | hca
        · have hz : (fun coord => c a * ws a coord) = 0 := by funext z; simp [hca]
          rw [hz, hg0]; simp [hca]
        · have ho : (fun coord => c a * ws a coord) = ws a := by funext z; simp [hca]
          rw [ho]; simp [hca]
  exact hsum Finset.univ

/-- Every additive map `f : Cube u → Cube ℓ` (`f (x + y) = f x + f y`) agrees everywhere with
`evalF2 (addFunToMap f)`. -/
private theorem evalF2_addFunToMap {u ℓ : ℕ} (f : Cube u → Cube ℓ)
    (hf0 : f 0 = 0) (hf_add : ∀ x y, f (x + y) = f x + f y) (x : Cube u) :
    evalF2 (addFunToMap f) x = f x := by
  have hx : x = vecCombo (stdBasisVec u) x := by
    funext coord; exact cube_eq_sum_stdBasis x coord
  conv_rhs => rw [hx, addFun_vecCombo f hf0 hf_add]
  funext j
  simp [evalF2, evalLinearHash, cubeDot, vecCombo, addFunToMap, mul_comm]

/-- Helper evaluating `basisEquiv B hB` on `vecCombo (stdBasisTuple k u hku) c`. -/
private theorem basisEquiv_vecCombo_stdBasis {k u : ℕ} (hku : k ≤ u) (vs : Fin k → Cube u)
    (B : Fin u → Cube u) (hB : LinIndep B)
    (hB_ext : ∀ j : Fin k, B ⟨j.1, by omega⟩ = vs j) (c : Cube k) :
    basisEquiv B hB (vecCombo (stdBasisTuple k u hku) c) = vecCombo vs c := by
  rw [addFun_vecCombo (basisEquiv B hB) (vecCombo_zero B) (basisEquiv_add B hB)]
  congr 1
  funext j
  change basisEquiv B hB (stdBasisVec u ⟨j.1, by omega⟩) = vs j
  rw [basisEquiv_stdBasis, hB_ext j]

/-- Applying `basisEquiv B hB` maps `spanFinset (stdBasisTuple k u hku)` bijectively onto
`spanFinset vs` whenever `B` extends `vs`. -/
private theorem basisEquiv_image_stdSpan {k u : ℕ} (hku : k ≤ u) (vs : Fin k → Cube u)
    (B : Fin u → Cube u) (hB : LinIndep B)
    (hB_ext : ∀ j : Fin k, B ⟨j.1, by omega⟩ = vs j) :
    (spanFinset (stdBasisTuple k u hku)).image (basisEquiv B hB) = spanFinset vs := by
  ext x
  simp only [Finset.mem_image, mem_spanFinset_iff, inSpan]
  constructor
  · rintro ⟨w, ⟨c, rfl⟩, rfl⟩
    exact ⟨c, (basisEquiv_vecCombo_stdBasis hku vs B hB hB_ext c).symm⟩
  · rintro ⟨c, rfl⟩
    exact ⟨vecCombo (stdBasisTuple k u hku) c, ⟨c, rfl⟩,
      basisEquiv_vecCombo_stdBasis hku vs B hB hB_ext c⟩

/-- All `k`-dimensional subspaces `spanFinset vs` (`k ≤ u`) have the same number of `LinIndep`
generating `k`-tuples as `spanFinset (stdBasisTuple k u hku)`. -/
private theorem card_linIndep_span_eq {k u : ℕ} (hku : k ≤ u) {vs : Fin k → Cube u}
    (hvs : LinIndep vs) :
    (Finset.univ.filter fun ws : { w : Fin k → Cube u // LinIndep w } =>
      spanFinset ws.1 = spanFinset vs).card =
    (Finset.univ.filter fun ws : { w : Fin k → Cube u // LinIndep w } =>
      spanFinset ws.1 = spanFinset (stdBasisTuple k u hku)).card := by
  classical
  obtain ⟨B, hB, hB_ext⟩ := extendLinIndep_full (u - k) k rfl hku vs hvs
  let e := basisEquiv B hB
  have himg := basisEquiv_image_stdSpan hku vs B hB hB_ext
  have hlin_preserve : ∀ (ws : Fin k → Cube u) (g : Cube u ≃ Cube u),
      (∀ x y, g (x + y) = g x + g y) → (g 0 = 0) →
      (LinIndep (fun j => g (ws j)) ↔ LinIndep ws) := by
    intro ws g hg_add hg0
    constructor
    · intro hgw c hc
      apply hgw c
      rw [← addFun_vecCombo g hg0 hg_add ws c, hc, hg0]
    · intro hw c hc
      apply hw c
      apply g.injective
      rw [addFun_vecCombo g hg0 hg_add ws c, hc, hg0]
  have he0 : e 0 = 0 := vecCombo_zero B
  have hes0 : e.symm 0 = 0 := by apply e.injective; rw [Equiv.apply_symm_apply, he0]
  refine Finset.card_bij
    (fun ws _ => ⟨fun j => e.symm (ws.1 j),
      (hlin_preserve ws.1 e.symm (basisEquiv_symm_add B hB) hes0).mpr ws.2⟩) ?_ ?_ ?_
  · intro ws hws
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hws ⊢
    rw [← himg] at hws
    ext x
    simp only [mem_spanFinset_iff, inSpan]
    constructor
    · rintro ⟨c, rfl⟩
      rw [← addFun_vecCombo e.symm hes0 (basisEquiv_symm_add B hB)]
      have hmem : vecCombo ws.1 c ∈ spanFinset ws.1 := (mem_spanFinset_iff ws.1 _).mpr ⟨c, rfl⟩
      rw [hws] at hmem
      obtain ⟨y, hy, hy_eq⟩ := Finset.mem_image.mp hmem
      rw [← hy_eq, Equiv.symm_apply_apply]
      exact (mem_spanFinset_iff _ _).mp hy
    · intro hx
      have hmem : e x ∈ spanFinset ws.1 := by
        rw [hws]; exact Finset.mem_image_of_mem e ((mem_spanFinset_iff _ _).mpr hx)
      obtain ⟨c, hc⟩ := (mem_spanFinset_iff ws.1 (e x)).mp hmem
      refine ⟨c, ?_⟩
      rw [← addFun_vecCombo e.symm hes0 (basisEquiv_symm_add B hB), hc, Equiv.symm_apply_apply]
  · intro w₁ _ w₂ _ heq
    ext j coord
    have heq' : e.symm (w₁.1 j) = e.symm (w₂.1 j) :=
      congrFun (congrArg Subtype.val heq) j
    exact congrFun (e.symm.injective heq') coord
  · intro ws hws
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hws
    refine ⟨⟨fun j => e (ws.1 j),
      (hlin_preserve ws.1 e (basisEquiv_add B hB) he0).mpr ws.2⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← himg, ← hws]
      ext x
      simp only [Finset.mem_image, mem_spanFinset_iff, inSpan]
      constructor
      · rintro ⟨c, rfl⟩
        exact ⟨vecCombo ws.1 c, ⟨c, rfl⟩,
          addFun_vecCombo e he0 (basisEquiv_add B hB) ws.1 c⟩
      · rintro ⟨y, ⟨c, rfl⟩, rfl⟩
        exact ⟨c, (addFun_vecCombo e he0 (basisEquiv_add B hB) ws.1 c).symm⟩
    · ext j; simp

/-- All `(u - ℓ)`-dimensional subspaces `spanFinset vs` (`ℓ ≤ u`) have the same number of
surjective linear maps `h : SurjF2LinearMap u ℓ` with `kerFinset h.1 = spanFinset vs`. -/
private theorem card_surj_ker_eq {u ℓ : ℕ} (_hℓu : ℓ ≤ u) {vs : Fin (u - ℓ) → Cube u}
    (hvs : LinIndep vs) :
    (Finset.univ.filter fun h : SurjF2LinearMap u ℓ => kerFinset h.1 = spanFinset vs).card =
    (Finset.univ.filter fun h : SurjF2LinearMap u ℓ =>
      kerFinset h.1 = spanFinset (stdBasisTuple (u - ℓ) u (Nat.sub_le u ℓ))).card := by
  classical
  obtain ⟨B, hB, hB_ext⟩ := extendLinIndep_full (u - (u - ℓ)) (u - ℓ) rfl (Nat.sub_le u ℓ) vs hvs
  let e := basisEquiv B hB
  have himg := basisEquiv_image_stdSpan (Nat.sub_le u ℓ) vs B hB hB_ext
  have he0 : e 0 = 0 := vecCombo_zero B
  have hes0 : e.symm 0 = 0 := by apply e.injective; rw [Equiv.apply_symm_apply, he0]
  let pushMap : F2LinearMap u ℓ → F2LinearMap u ℓ :=
    fun h => addFunToMap (fun x => evalF2 h (e.symm x))
  let pullMap : F2LinearMap u ℓ → F2LinearMap u ℓ :=
    fun h => addFunToMap (fun x => evalF2 h (e x))
  have hpush_eval : ∀ h x, evalF2 (pushMap h) x = evalF2 h (e.symm x) := by
    intro h x
    exact evalF2_addFunToMap (fun z => evalF2 h (e.symm z)) (by simp [hes0])
      (fun a b => by rw [basisEquiv_symm_add B hB, evalF2_add]) x
  have hpull_eval : ∀ h x, evalF2 (pullMap h) x = evalF2 h (e x) := by
    intro h x
    exact evalF2_addFunToMap (fun z => evalF2 h (e z)) (by simp [he0])
      (fun a b => by rw [basisEquiv_add B hB, evalF2_add]) x
  have hpush_surj : ∀ {h}, IsSurjF2 h → IsSurjF2 (pushMap h) := by
    intro h hs y
    obtain ⟨x, hx⟩ := hs y
    exact ⟨e x, by rw [hpush_eval, Equiv.symm_apply_apply, hx]⟩
  have hpull_surj : ∀ {h}, IsSurjF2 h → IsSurjF2 (pullMap h) := by
    intro h hs y
    obtain ⟨x, hx⟩ := hs y
    exact ⟨e.symm x, by rw [hpull_eval, Equiv.apply_symm_apply, hx]⟩
  have hpush_ker : ∀ h, kerFinset (pushMap h) = (kerFinset h).image e := by
    intro h; ext x
    simp only [kerFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      hpush_eval]
    constructor
    · intro hx; exact ⟨e.symm x, hx, Equiv.apply_symm_apply e x⟩
    · rintro ⟨z, hz, rfl⟩; simpa using hz
  have hpull_ker : ∀ h, kerFinset (pullMap h) = (kerFinset h).image e.symm := by
    intro h; ext x
    simp only [kerFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      hpull_eval]
    constructor
    · intro hx; exact ⟨e x, hx, Equiv.symm_apply_apply e x⟩
    · rintro ⟨z, hz, rfl⟩; simpa using hz
  refine Finset.card_bij
    (fun h _ => ⟨pullMap h.1, hpull_surj h.2⟩) ?_ ?_ ?_
  · intro h hh
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
    rw [hpull_ker, hh, ← himg]
    ext x; simp [e]
  · intro h₁ _ h₂ _ heq
    ext j i
    have h1 := hpull_eval h₁.1 (stdBasisVec u i)
    have h2 := hpull_eval h₂.1 (stdBasisVec u i)
    have hpull_eq : pullMap h₁.1 = pullMap h₂.1 := congrArg Subtype.val heq
    have hev : evalF2 h₁.1 (e (e.symm (stdBasisVec u i))) =
        evalF2 h₂.1 (e (e.symm (stdBasisVec u i))) := by
      have := congrArg (fun m => evalF2 m (e.symm (stdBasisVec u i))) hpull_eq
      rwa [hpull_eval, hpull_eval] at this
    rw [Equiv.apply_symm_apply] at hev
    have hj := congrFun hev j
    simpa [evalF2, evalLinearHash, cubeDot, stdBasisVec] using hj
  · intro h hh
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
    refine ⟨⟨pushMap h.1, hpush_surj h.2⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hpush_ker, hh, himg]
    · ext j i
      have hp : evalF2 (pullMap (pushMap h.1)) (stdBasisVec u i) =
          evalF2 h.1 (stdBasisVec u i) := by
        rw [hpull_eval, hpush_eval, Equiv.symm_apply_apply]
      have hj := congrFun hp j
      simpa [evalF2, evalLinearHash, cubeDot, stdBasisVec] using hj

/-- **Exact Surjective-Map vs. Sequential-Basis Expectation Identity
(`surjF2_expect_eq_linIndep_expect`):**
For any `ℓ ≤ u` (`k = u - ℓ`) and any functional `f : Finset (Cube u) → ℝ` of the `k`-dimensional
kernel subspace, the expectation of `f (kerFinset h)` over a uniformly random surjective linear
map `h : SurjF2LinearMap u ℓ` equals the expectation of `f (spanFinset vs)` over a uniformly
random linearly independent `k`-tuple `vs : { v : Fin k → Cube u // LinIndep v }`. -/
theorem surjF2_expect_eq_linIndep_expect {u ℓ : ℕ} (hℓu : ℓ ≤ u) (f : Finset (Cube u) → ℝ) :
    let _instS : Nonempty (SurjF2LinearMap u ℓ) := surjF2LinearMap_nonempty hℓu
    let _instL : Nonempty { vs : Fin (u - ℓ) → Cube u // LinIndep vs } :=
      linIndepTuple_nonempty (Nat.sub_le u ℓ)
    expect (unifProbDist (SurjF2LinearMap u ℓ)) (fun h => f (kerFinset h.1)) =
      expect (unifProbDist { vs : Fin (u - ℓ) → Cube u // LinIndep vs })
        (fun vs => f (spanFinset vs.1)) := by
  classical
  let _instS : Nonempty (SurjF2LinearMap u ℓ) := surjF2LinearMap_nonempty hℓu
  let _instL : Nonempty { vs : Fin (u - ℓ) → Cube u // LinIndep vs } :=
    linIndepTuple_nonempty (Nat.sub_le u ℓ)
  let subspaces : Finset (Finset (Cube u)) :=
    (Finset.univ : Finset { vs : Fin (u - ℓ) → Cube u // LinIndep vs }).image (fun vs => spanFinset vs.1)
  let vs₀ : Fin (u - ℓ) → Cube u := stdBasisTuple (u - ℓ) u (Nat.sub_le u ℓ)
  let cB : ℕ := (Finset.univ.filter fun ws : { w : Fin (u - ℓ) → Cube u // LinIndep w } =>
    spanFinset ws.1 = spanFinset vs₀).card
  let cS : ℕ := (Finset.univ.filter fun h : SurjF2LinearMap u ℓ =>
    kerFinset h.1 = spanFinset vs₀).card
  have hcB_pos : 0 < cB := by
    refine Finset.card_pos.mpr ⟨⟨vs₀, linIndep_stdBasisTuple _⟩, ?_⟩
    simp
  have hcS_pos : 0 < cS := by
    let h0 : SurjF2LinearMap u ℓ := ⟨projF2Map hℓu, projF2Map_surj hℓu⟩
    obtain ⟨vs_0, hvs_0, hsp_0⟩ := exists_linIndep_ker hℓu h0
    have hcard := card_surj_ker_eq hℓu hvs_0
    have hpos : 0 < (Finset.univ.filter fun h : SurjF2LinearMap u ℓ =>
        kerFinset h.1 = spanFinset vs_0).card :=
      Finset.card_pos.mpr ⟨h0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsp_0.symm⟩⟩
    have hcS_eq : cS = (Finset.univ.filter fun h : SurjF2LinearMap u ℓ =>
        kerFinset h.1 = spanFinset vs_0).card := hcard.symm
    rw [hcS_eq]
    exact hpos
  have hsum_L : ∀ g : Finset (Cube u) → ℝ,
      (∑ vs : { vs : Fin (u - ℓ) → Cube u // LinIndep vs }, g (spanFinset vs.1)) =
        (cB : ℝ) * ∑ V ∈ subspaces, g V := by
    intro g
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset { vs : Fin (u - ℓ) → Cube u // LinIndep vs }))
      (t := subspaces) (g := fun vs => spanFinset vs.1) (f := fun vs => g (spanFinset vs.1))
      (fun vs _ => Finset.mem_image_of_mem _ (Finset.mem_univ vs))
    rw [← hfib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun V hV => ?_
    obtain ⟨vs, _, rfl⟩ := Finset.mem_image.mp hV
    have hconst := card_linIndep_span_eq (Nat.sub_le u ℓ) vs.2
    have hsum_f : (∑ x ∈ (Finset.univ.filter fun y : { w : Fin (u - ℓ) → Cube u // LinIndep w } =>
        spanFinset y.1 = spanFinset vs.1), g (spanFinset x.1)) =
        ∑ _x ∈ (Finset.univ.filter fun y : { w : Fin (u - ℓ) → Cube u // LinIndep w } =>
        spanFinset y.1 = spanFinset vs.1), g (spanFinset vs.1) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [(Finset.mem_filter.mp hx).2]
    rw [hsum_f, Finset.sum_const, nsmul_eq_mul, hconst]
  have hsum_S : ∀ g : Finset (Cube u) → ℝ,
      (∑ h : SurjF2LinearMap u ℓ, g (kerFinset h.1)) =
        (cS : ℝ) * ∑ V ∈ subspaces, g V := by
    intro g
    have hmaps : ∀ h ∈ (Finset.univ : Finset (SurjF2LinearMap u ℓ)), kerFinset h.1 ∈ subspaces := by
      intro h _
      obtain ⟨vs, hvs, hsp⟩ := exists_linIndep_ker hℓu h
      exact Finset.mem_image.mpr ⟨⟨vs, hvs⟩, Finset.mem_univ _, hsp⟩
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (SurjF2LinearMap u ℓ)))
      (t := subspaces) (g := fun h => kerFinset h.1) (f := fun h => g (kerFinset h.1)) hmaps
    rw [← hfib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun V hV => ?_
    obtain ⟨vs, _, rfl⟩ := Finset.mem_image.mp hV
    have hconst := card_surj_ker_eq hℓu vs.2
    have hsum_f : (∑ x ∈ (Finset.univ.filter fun h : SurjF2LinearMap u ℓ =>
        kerFinset h.1 = spanFinset vs.1), g (kerFinset x.1)) =
        ∑ _x ∈ (Finset.univ.filter fun h : SurjF2LinearMap u ℓ =>
        kerFinset h.1 = spanFinset vs.1), g (spanFinset vs.1) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [(Finset.mem_filter.mp hx).2]
    rw [hsum_f, Finset.sum_const, nsmul_eq_mul, hconst]
  have hcard_L : (Fintype.card { vs : Fin (u - ℓ) → Cube u // LinIndep vs } : ℝ) =
      (cB : ℝ) * (subspaces.card : ℝ) := by
    simpa [Finset.card_univ] using hsum_L (fun _ => (1 : ℝ))
  have hcard_S : (Fintype.card (SurjF2LinearMap u ℓ) : ℝ) =
      (cS : ℝ) * (subspaces.card : ℝ) := by
    simpa [Finset.card_univ] using hsum_S (fun _ => (1 : ℝ))
  have hsub_pos : (0 : ℝ) < (subspaces.card : ℝ) := by
    have : subspaces.Nonempty := ⟨spanFinset vs₀, Finset.mem_image.mpr ⟨⟨vs₀, linIndep_stdBasisTuple _⟩,
      Finset.mem_univ _, rfl⟩⟩
    exact_mod_cast Finset.card_pos.mpr this
  unfold IK10MomentMethodChernoffCore.expect unifProbDist
  dsimp only
  simp_rw [← Finset.mul_sum]
  rw [hsum_S f, hsum_L f, hcard_S, hcard_L]
  have hcS_ne : (cS : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcS_pos.ne'
  have hcB_ne : (cB : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcB_pos.ne'
  have hsub_ne : (subspaces.card : ℝ) ≠ 0 := hsub_pos.ne'
  field_simp [hcS_ne, hcB_ne, hsub_ne]

/-- **Surjective-Map vs. Sequential-Basis Probability Identity (`surjF2_prob_eq_linIndep_prob`):**
Event probability version of `surjF2_expect_eq_linIndep_expect` for predicates on the kernel
subspace `V`. -/
theorem surjF2_prob_eq_linIndep_prob {u ℓ : ℕ} (hℓu : ℓ ≤ u)
    (P : Finset (Cube u) → Prop) [DecidablePred P] :
    let _instS : Nonempty (SurjF2LinearMap u ℓ) := surjF2LinearMap_nonempty hℓu
    let _instL : Nonempty { vs : Fin (u - ℓ) → Cube u // LinIndep vs } :=
      linIndepTuple_nonempty (Nat.sub_le u ℓ)
    probEvent (unifProbDist (SurjF2LinearMap u ℓ)) (fun h => P (kerFinset h.1)) =
      probEvent (unifProbDist { vs : Fin (u - ℓ) → Cube u // LinIndep vs })
        (fun vs => P (spanFinset vs.1)) := by
  let _instS : Nonempty (SurjF2LinearMap u ℓ) := surjF2LinearMap_nonempty hℓu
  let _instL : Nonempty { vs : Fin (u - ℓ) → Cube u // LinIndep vs } :=
    linIndepTuple_nonempty (Nat.sub_le u ℓ)
  have heq := surjF2_expect_eq_linIndep_expect hℓu (fun V => if P V then (1 : ℝ) else 0)
  unfold probEvent
  unfold IK10MomentMethodChernoffCore.expect at heq
  dsimp only at heq ⊢
  simp_rw [mul_ite, mul_one, mul_zero] at heq
  exact heq

end F2LinearAlgebra

/-! ## Section 2: Coset Loads `S_i`, Potentials `Φ_i`, & Core Lemmas (`Lems 1–4`, `Claim 1`) -/

section PotentialFunctions

/-- Coset load `S_i(x) := |(x + Span(vs)) ∩ S|` (`(1)` of JKZ '25). -/
def cosetLoad {u i : ℕ} (S : Finset (Cube u)) (vs : Fin i → Cube u) (x : Cube u) : ℕ :=
  (S.filter fun z => x + z ∈ spanFinset vs).card

/-- `cosetLoad S vs x` is invariant under shifting `x` by any vector `v ∈ spanFinset vs`. -/
theorem cosetLoad_add_mem_span {u i : ℕ} (S : Finset (Cube u)) (vs : Fin i → Cube u)
    (x : Cube u) {v : Cube u} (hv : v ∈ spanFinset vs) :
    cosetLoad S vs (x + v) = cosetLoad S vs x := by
  unfold cosetLoad
  congr 1; ext z
  simp only [Finset.mem_filter]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h
    have hadd := add_mem_spanFinset vs h hv
    have heq : (x + v) + z + v = x + z := by
      funext coord; simp only [Pi.add_apply]; ring_nf; simp [show (2 : ZMod 2) = 0 from rfl]
    rwa [heq] at hadd
  · intro h
    have hadd := add_mem_spanFinset vs h hv
    have heq : (x + z) + v = (x + v) + z := by
      funext coord; simp [Pi.add_apply]; ring
    rwa [heq] at hadd

/-- For `h : SurjF2LinearMap u ℓ` with `kerFinset h.1 = spanFinset vs`, `maxLoad S h.1` equals
`Finset.univ.sup (cosetLoad S vs)`. -/
theorem maxLoad_eq_sup_cosetLoad {u ℓ : ℕ} (S : Finset (Cube u)) (h : SurjF2LinearMap u ℓ)
    {vs : Fin (u - ℓ) → Cube u} (hker : kerFinset h.1 = spanFinset vs) :
    maxLoad S h.1 = Finset.univ.sup (cosetLoad S vs) := by
  rw [maxLoad_eq_sup_coset_ker]
  unfold cosetLoad
  simp only [hker]

/-- Exponential potential `Φ_i(S; b; vs) := E_{x ∼ 𝔽₂^u}[b^{S_i(x)}]`. -/
noncomputable def potential {u i : ℕ} (S : Finset (Cube u)) (b : ℝ) (vs : Fin i → Cube u) : ℝ :=
  (∑ x : Cube u, b ^ cosetLoad S vs x) / (2 ^ u : ℝ)

/-- Every `potential S b vs` is nonnegative when `0 ≤ b`. -/
theorem potential_nonneg {u i : ℕ} (S : Finset (Cube u)) {b : ℝ} (hb : 0 ≤ b)
    (vs : Fin i → Cube u) : 0 ≤ potential S b vs := by
  unfold potential
  exact div_nonneg (Finset.sum_nonneg fun x _ => pow_nonneg hb _) (by positivity)

/-- At `i = 0`, `cosetLoad S Fin.elim0 x = 1` if `x ∈ S` else `0`. -/
theorem cosetLoad_zero {u : ℕ} (S : Finset (Cube u)) (vs : Fin 0 → Cube u) (x : Cube u) :
    cosetLoad S vs x = if x ∈ S then 1 else 0 := by
  unfold cosetLoad
  have hsp : spanFinset vs = {0} := by
    ext z
    simp only [mem_spanFinset_iff, inSpan, Finset.mem_singleton]
    constructor
    · rintro ⟨c, rfl⟩; funext coord; simp [vecCombo]
    · intro hz; refine ⟨0, hz ▸ vecCombo_zero vs⟩
  rw [hsp]
  by_cases hx : x ∈ S
  · simp only [hx, ↓reduceIte]
    have heq : (S.filter fun z => x + z ∈ ({0} : Finset (Cube u))) = {x} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hz0⟩
        calc z = x + (x + z) := (cube_add_cancel_left x z).symm
          _ = x + 0 := by rw [hz0]
          _ = x := add_zero x
      · intro hz; rw [hz]; exact ⟨hx, cube_add_self x⟩
    rw [heq, Finset.card_singleton]
  · simp only [hx, ↓reduceIte]
    have heq : (S.filter fun z => x + z ∈ ({0} : Finset (Cube u))) = ∅ := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
      rintro ⟨hzS, hz0⟩
      have hzx : z = x := by
        calc z = x + (x + z) := (cube_add_cancel_left x z).symm
          _ = x + 0 := by rw [hz0]
          _ = x := add_zero x
      exact hx (hzx ▸ hzS)
    rw [heq, Finset.card_empty]

/-- Exact formula for initial potential `Φ_0`: `1 + (b - 1) * |S| / 2^u`. -/
theorem potential_zero_eq {u : ℕ} (S : Finset (Cube u)) (b : ℝ) (vs : Fin 0 → Cube u) :
    potential S b vs = 1 - (S.card : ℝ) / (2 ^ u : ℝ) + (S.card : ℝ) * b / (2 ^ u : ℝ) := by
  unfold potential
  have hterm : ∀ x : Cube u, b ^ cosetLoad S vs x = if x ∈ S then b else 1 := by
    intro x
    rw [cosetLoad_zero]
    split_ifs <;> simp
  simp_rw [hterm]
  have hsum : (∑ x : Cube u, if x ∈ S then b else (1 : ℝ)) =
      (S.card : ℝ) * b + ((2 ^ u : ℝ) - (S.card : ℝ)) := by
    have hc_univ : S.card ≤ 2 ^ u := by
      simpa [card_cube] using Finset.card_le_univ S
    have hdiff : ((Finset.univ \ S : Finset (Cube u)).card : ℝ) = (2 ^ u : ℝ) - (S.card : ℝ) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, card_cube]
      rw [Nat.cast_sub hc_univ]; push_cast; rfl
    rw [Finset.sum_ite]
    have hf1 : (Finset.univ.filter fun x => x ∈ S) = S := by ext x; simp
    have hf2 : (Finset.univ.filter fun x => x ∉ S) = Finset.univ \ S := by ext x; simp
    rw [hf1, hf2, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, hdiff]
  rw [hsum]
  have h2u : (2 : ℝ) ^ u ≠ 0 := by positivity
  field_simp [h2u]
  ring

/-- When `1 ≤ b`, `1 ≤ potential S b vs`. -/
theorem one_le_potential_of_one_le {u i : ℕ} (S : Finset (Cube u)) {b : ℝ} (hb : 1 ≤ b)
    (vs : Fin i → Cube u) : 1 ≤ potential S b vs := by
  unfold potential
  have hsum : (2 ^ u : ℝ) ≤ ∑ x : Cube u, b ^ cosetLoad S vs x := by
    calc (2 ^ u : ℝ) = ∑ _x : Cube u, (1 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, card_cube, nsmul_eq_mul, mul_one]; push_cast; rfl
      _ ≤ ∑ x : Cube u, b ^ cosetLoad S vs x :=
          Finset.sum_le_sum fun x _ => one_le_pow₀ hb
  exact (one_le_div (by positivity)).mpr hsum

/-- **Lemma 1 (`lemma1_heavy_bin_potential_lb`):**
Let `vs : Fin i → Cube u` be linearly independent and `1 ≤ b`. If some `x : Cube u` satisfies
`m ≤ |(x + Span(vs)) ∩ S|`, then `b ^ m / 2 ^ (u - i) ≤ Φ_i`. -/
theorem lemma1_heavy_bin_potential_lb {u i : ℕ} (hiu : i ≤ u) (S : Finset (Cube u))
    {vs : Fin i → Cube u} (hvs : LinIndep vs) {b : ℝ} (hb : 1 ≤ b) {m : ℕ}
    (hx : ∃ x : Cube u, m ≤ cosetLoad S vs x) :
    b ^ m / (2 ^ (u - i) : ℝ) ≤ potential S b vs := by
  obtain ⟨x, hm⟩ := hx
  let coset : Finset (Cube u) := (spanFinset vs).image (fun v => x + v)
  have hcoset_card : coset.card = 2 ^ i := by
    rw [Finset.card_image_of_injective _ (fun v₁ v₂ heq => by
      calc v₁ = x + (x + v₁) := (cube_add_cancel_left x v₁).symm
        _ = x + (x + v₂) := by rw [heq]
        _ = v₂ := cube_add_cancel_left x v₂)]
    exact card_spanFinset hvs
  have hcoset_ge : ∀ x' ∈ coset, b ^ m ≤ b ^ cosetLoad S vs x' := by
    intro x' hx'
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx'
    rw [cosetLoad_add_mem_span S vs x hv]
    exact pow_le_pow_right₀ hb hm
  have hsum : (2 ^ i : ℝ) * b ^ m ≤ ∑ x' : Cube u, b ^ cosetLoad S vs x' := by
    calc (2 ^ i : ℝ) * b ^ m = (coset.card : ℝ) * b ^ m := by rw [hcoset_card]; push_cast; rfl
      _ = ∑ _x' ∈ coset, b ^ m := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x' ∈ coset, b ^ cosetLoad S vs x' := Finset.sum_le_sum hcoset_ge
      _ ≤ ∑ x' : Cube u, b ^ cosetLoad S vs x' :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
              pow_nonneg (by linarith) _
  unfold potential
  have h2u : (2 : ℝ) ^ u = (2 : ℝ) ^ i * (2 : ℝ) ^ (u - i) := by
    rw [← pow_add, Nat.add_sub_cancel' hiu]
  rw [h2u, le_div_iff₀ (by positivity)]
  calc b ^ m / (2 ^ (u - i) : ℝ) * ((2 : ℝ) ^ i * (2 : ℝ) ^ (u - i))
      = (2 ^ i : ℝ) * b ^ m := by field_simp [show (2 : ℝ) ^ (u - i) ≠ 0 by positivity]
    _ ≤ ∑ x' : Cube u, b ^ cosetLoad S vs x' := hsum

/-- **Lemma 2 (`lemma2_light_bin_potential_lb`):**
Let `vs : Fin i → Cube u` be linearly independent and `0 ≤ b ≤ 1`. If some `x : Cube u`
satisfies `|(x + Span(vs)) ∩ S| ≤ m`, then `b ^ m / 2 ^ (u - i) ≤ Φ_i`. -/
theorem lemma2_light_bin_potential_lb {u i : ℕ} (hiu : i ≤ u) (S : Finset (Cube u))
    {vs : Fin i → Cube u} (hvs : LinIndep vs) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) {m : ℕ}
    (hx : ∃ x : Cube u, cosetLoad S vs x ≤ m) :
    b ^ m / (2 ^ (u - i) : ℝ) ≤ potential S b vs := by
  obtain ⟨x, hm⟩ := hx
  let coset : Finset (Cube u) := (spanFinset vs).image (fun v => x + v)
  have hcoset_card : coset.card = 2 ^ i := by
    rw [Finset.card_image_of_injective _ (fun v₁ v₂ heq => by
      calc v₁ = x + (x + v₁) := (cube_add_cancel_left x v₁).symm
        _ = x + (x + v₂) := by rw [heq]
        _ = v₂ := cube_add_cancel_left x v₂)]
    exact card_spanFinset hvs
  have hcoset_ge : ∀ x' ∈ coset, b ^ m ≤ b ^ cosetLoad S vs x' := by
    intro x' hx'
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx'
    rw [cosetLoad_add_mem_span S vs x hv]
    exact pow_le_pow_of_le_one hb0 hb1 hm
  have hsum : (2 ^ i : ℝ) * b ^ m ≤ ∑ x' : Cube u, b ^ cosetLoad S vs x' := by
    calc (2 ^ i : ℝ) * b ^ m = (coset.card : ℝ) * b ^ m := by rw [hcoset_card]; push_cast; rfl
      _ = ∑ _x' ∈ coset, b ^ m := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x' ∈ coset, b ^ cosetLoad S vs x' := Finset.sum_le_sum hcoset_ge
      _ ≤ ∑ x' : Cube u, b ^ cosetLoad S vs x' :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
              pow_nonneg hb0 _
  unfold potential
  have h2u : (2 : ℝ) ^ u = (2 : ℝ) ^ i * (2 : ℝ) ^ (u - i) := by
    rw [← pow_add, Nat.add_sub_cancel' hiu]
  rw [h2u, le_div_iff₀ (by positivity)]
  calc b ^ m / (2 ^ (u - i) : ℝ) * ((2 : ℝ) ^ i * (2 : ℝ) ^ (u - i))
      = (2 ^ i : ℝ) * b ^ m := by field_simp [show (2 : ℝ) ^ (u - i) ≠ 0 by positivity]
    _ ≤ ∑ x' : Cube u, b ^ cosetLoad S vs x' := hsum

/-- **Claim 1 (`claim1_cosetLoad_add`):**
For any `vs : Fin i → Cube u` and `v : Cube u`,
`S_i(x) + S_i(x + v) = 2 * S_i(x)` when `v ∈ Span(vs)` and `S_{i+1}(x)` when `v ∉ Span(vs)`. -/
theorem claim1_cosetLoad_add {u i : ℕ} (S : Finset (Cube u)) (vs : Fin i → Cube u)
    (v x : Cube u) :
    cosetLoad S vs x + cosetLoad S vs (x + v) =
      if v ∈ spanFinset vs then 2 * cosetLoad S vs x else cosetLoad S (Fin.snoc vs v) x := by
  by_cases hv : v ∈ spanFinset vs
  · simp only [hv, ↓reduceIte, cosetLoad_add_mem_span S vs x hv]; ring
  · simp only [hv, ↓reduceIte]
    unfold cosetLoad
    rw [spanFinset_snoc_eq]
    have hdisj_mem : Disjoint
        (S.filter fun z => x + z ∈ spanFinset vs)
        (S.filter fun z => x + z ∈ (spanFinset vs).image (fun w => v + w)) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      exact Finset.disjoint_left.mp (spanFinset_disjoint_shift vs hv)
        (Finset.mem_filter.mp hz1).2 (Finset.mem_filter.mp hz2).2
    have hunion :
        (S.filter fun z => x + z ∈ spanFinset vs ∪ (spanFinset vs).image (fun w => v + w)) =
          (S.filter fun z => x + z ∈ spanFinset vs) ∪
            (S.filter fun z => x + z ∈ (spanFinset vs).image (fun w => v + w)) := by
      ext z; simp only [Finset.mem_filter, Finset.mem_union]; tauto
    have hshift :
        (S.filter fun z => x + z ∈ (spanFinset vs).image (fun w => v + w)) =
          (S.filter fun z => (x + v) + z ∈ spanFinset vs) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_image]
      refine and_congr_right fun _ => ?_
      constructor
      · rintro ⟨w, hw, heq⟩
        have h1 : (x + v) + z = w := by
          calc (x + v) + z = v + (x + z) := by funext coord; simp [Pi.add_apply]; ring
            _ = v + (v + w) := by rw [heq]
            _ = w := cube_add_cancel_left v w
        rwa [h1]
      · intro hmem
        refine ⟨(x + v) + z, hmem, ?_⟩
        calc v + ((x + v) + z) = v + (v + (x + z)) := by
              congr 1; funext coord; simp only [Pi.add_apply]; ring
          _ = x + z := cube_add_cancel_left v (x + z)
    rw [hunion, Finset.card_union_of_disjoint hdisj_mem, hshift]

/-- **Lemma 3 (`lemma3_cond_expect_potential_sq`):**
For linearly independent `vs : Fin i → Cube u` with `i < u` and any `b ≥ 0`, sampling
`v ∼ 𝔽₂^u \ Span(vs)` uniformly gives `E_v[Φ_{i+1}(v)] ≤ Φ_i^2`. -/
theorem lemma3_cond_expect_potential_sq {u i : ℕ} (hiu : i < u) (S : Finset (Cube u))
    {vs : Fin i → Cube u} (hvs : LinIndep vs) {b : ℝ} (_hb : 0 ≤ b) :
    (∑ v ∈ (Finset.univ \ spanFinset vs), potential S b (Fin.snoc vs v)) /
        ((2 ^ u - 2 ^ i : ℕ) : ℝ) ≤
      (potential S b vs) ^ 2 := by
  have h2i_lt : 2 ^ i < 2 ^ u := Nat.pow_lt_pow_right (by decide) hiu
  have hsp_card : (spanFinset vs).card = 2 ^ i := card_spanFinset hvs
  have hcomp_card : (Finset.univ \ spanFinset vs).card = 2 ^ u - 2 ^ i := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, card_cube, hsp_card]
  have hpos_comp : (0 : ℝ) < ((2 ^ u - 2 ^ i : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt h2i_lt
  have hfull :
      (∑ x : Cube u, ∑ v : Cube u, b ^ (cosetLoad S vs x + cosetLoad S vs (x + v))) =
        (2 ^ u : ℝ) ^ 2 * (potential S b vs) ^ 2 := by
    have hterm : ∀ x : Cube u,
        (∑ v : Cube u, b ^ (cosetLoad S vs x + cosetLoad S vs (x + v))) =
          b ^ cosetLoad S vs x * ∑ y : Cube u, b ^ cosetLoad S vs y := by
      intro x
      simp_rw [pow_add, ← Finset.mul_sum]
      congr 1
      refine Finset.sum_bij (fun v _ => x + v) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
      · intro v₁ _ v₂ _ heq
        calc v₁ = x + (x + v₁) := (cube_add_cancel_left x v₁).symm
          _ = x + (x + v₂) := by rw [heq]
          _ = v₂ := cube_add_cancel_left x v₂
      · intro y _; exact ⟨x + y, Finset.mem_univ _, cube_add_cancel_left x y⟩
    simp_rw [hterm, ← Finset.sum_mul]
    unfold potential
    have h2u_ne : (2 : ℝ) ^ u ≠ 0 := by positivity
    field_simp [h2u_ne]
  have hsub_ge :
      (2 ^ i : ℝ) * ((2 ^ u : ℝ) * (potential S b vs) ^ 2) ≤
        ∑ v ∈ spanFinset vs, ∑ x : Cube u, b ^ (cosetLoad S vs x + cosetLoad S vs (x + v)) := by
    have hcs : ∀ v ∈ spanFinset vs,
        (2 ^ u : ℝ) * (potential S b vs) ^ 2 ≤
          ∑ x : Cube u, b ^ (cosetLoad S vs x + cosetLoad S vs (x + v)) := by
      intro v hv
      have heq_sum :
          (∑ x : Cube u, b ^ (cosetLoad S vs x + cosetLoad S vs (x + v))) =
            ∑ x : Cube u, (b ^ cosetLoad S vs x) ^ 2 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [claim1_cosetLoad_add]; simp only [hv, ↓reduceIte, two_mul, pow_add, ← sq]
      rw [heq_sum]
      have hsq_sum : (∑ x : Cube u, b ^ cosetLoad S vs x) ^ 2 ≤
          (2 ^ u : ℝ) * ∑ x : Cube u, (b ^ cosetLoad S vs x) ^ 2 := by
        let g : Cube u → ℝ := fun x => b ^ cosetLoad S vs x
        have hnn : (0 : ℝ) ≤ ∑ x : Cube u, ∑ y : Cube u, (g x - g y) ^ 2 :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hexp : ∑ x : Cube u, ∑ y : Cube u, (g x - g y) ^ 2 =
            2 * ((2 ^ u : ℝ) * ∑ x : Cube u, g x ^ 2) - 2 * (∑ x : Cube u, g x) ^ 2 := by
          have hterm : ∀ x y : Cube u,
              (g x - g y) ^ 2 = g x ^ 2 + g y ^ 2 - 2 * g x * g y := fun x y => by ring
          simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
          have hs1 : ∑ x : Cube u, ∑ _y : Cube u, g x ^ 2 =
              (2 ^ u : ℝ) * ∑ x : Cube u, g x ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_const, Finset.card_univ, card_cube, nsmul_eq_mul]
            push_cast; ring
          have hs2 : ∑ _x : Cube u, ∑ y : Cube u, g y ^ 2 =
              (2 ^ u : ℝ) * ∑ y : Cube u, g y ^ 2 := by
            simp_rw [Finset.sum_const, Finset.card_univ, card_cube, nsmul_eq_mul]
            push_cast; rfl
          have hs3 : ∑ x : Cube u, ∑ y : Cube u, 2 * g x * g y =
              2 * (∑ x : Cube u, g x) ^ 2 := by
            have hf : ∀ x : Cube u, ∑ y : Cube u, 2 * g x * g y =
                (2 * g x) * ∑ y : Cube u, g y := fun x => by
              calc ∑ y : Cube u, 2 * g x * g y = ∑ y : Cube u, (2 * g x) * g y :=
                    Finset.sum_congr rfl fun y _ => by ring
                _ = (2 * g x) * ∑ y : Cube u, g y := (Finset.mul_sum _ _ _).symm
            simp_rw [hf, ← Finset.sum_mul, ← Finset.mul_sum, sq]
            ring
          rw [hs1, hs2, hs3]; ring
        linarith
      unfold potential
      have h2u_pos : (0 : ℝ) < (2 ^ u : ℝ) := by positivity
      have hsq_mul : (2 ^ u : ℝ) * (∑ x : Cube u, b ^ cosetLoad S vs x) ^ 2 ≤
          (2 ^ u : ℝ) ^ 2 * ∑ x : Cube u, (b ^ cosetLoad S vs x) ^ 2 := by
        nlinarith [hsq_sum, h2u_pos.le]
      rw [div_pow, mul_div_assoc']
      exact div_le_of_le_mul₀ (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (by simpa [mul_comm] using hsq_mul)
    calc (2 ^ i : ℝ) * ((2 ^ u : ℝ) * (potential S b vs) ^ 2)
        = ((spanFinset vs).card : ℝ) * ((2 ^ u : ℝ) * (potential S b vs) ^ 2) := by
            rw [hsp_card]; push_cast; rfl
      _ = ∑ _v ∈ spanFinset vs, ((2 ^ u : ℝ) * (potential S b vs) ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ spanFinset vs, ∑ x : Cube u, b ^ (cosetLoad S vs x + cosetLoad S vs (x + v)) :=
            Finset.sum_le_sum hcs
  have hsplit :
      (∑ x : Cube u, ∑ v : Cube u, b ^ (cosetLoad S vs x + cosetLoad S vs (x + v))) =
        (∑ v ∈ spanFinset vs, ∑ x : Cube u, b ^ (cosetLoad S vs x + cosetLoad S vs (x + v))) +
        (∑ v ∈ (Finset.univ \ spanFinset vs),
          ∑ x : Cube u, b ^ (cosetLoad S vs x + cosetLoad S vs (x + v))) := by
    rw [Finset.sum_comm, ← Finset.sum_sdiff (Finset.subset_univ (spanFinset vs)), add_comm]
  have hcomp_sum :
      (∑ v ∈ (Finset.univ \ spanFinset vs),
          ∑ x : Cube u, b ^ (cosetLoad S vs x + cosetLoad S vs (x + v))) =
        (2 ^ u : ℝ) * ∑ v ∈ (Finset.univ \ spanFinset vs), potential S b (Fin.snoc vs v) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hv_not : v ∉ spanFinset vs := (Finset.mem_sdiff.mp hv).2
    have hinner :
        (∑ x : Cube u, b ^ (cosetLoad S vs x + cosetLoad S vs (x + v))) =
          ∑ x : Cube u, b ^ cosetLoad S (Fin.snoc vs v) x := by
      refine Finset.sum_congr rfl fun x _ => ?_
      have hc := claim1_cosetLoad_add S vs v x
      simp only [hv_not, ↓reduceIte] at hc
      rw [← hc]
    rw [hinner]
    unfold potential
    have h2u_ne : (2 : ℝ) ^ u ≠ 0 := by positivity
    field_simp [h2u_ne]
  have hdiff_le :
      (2 ^ u : ℝ) * ∑ v ∈ (Finset.univ \ spanFinset vs), potential S b (Fin.snoc vs v) ≤
        ((2 ^ u - 2 ^ i : ℕ) : ℝ) * ((2 ^ u : ℝ) * (potential S b vs) ^ 2) := by
    have hsub_cast : ((2 ^ u - 2 ^ i : ℕ) : ℝ) = (2 ^ u : ℝ) - (2 ^ i : ℝ) := by
      rw [Nat.cast_sub (le_of_lt h2i_lt)]; push_cast; rfl
    rw [hsub_cast]
    linarith [hfull, hsub_ge, hsplit, hcomp_sum]
  rw [div_le_iff₀ hpos_comp]
  have h2u_pos : (0 : ℝ) < (2 ^ u : ℝ) := by positivity
  nlinarith

/-- **Lemma 4 (`lemma4_potential_doubling_and_mono`):**
For any `vs : Fin i → Cube u`, `v ∉ spanFinset vs`, and `b ≥ 0`:
1. `2 * (Φ_i - 1) ≤ Φ_{i+1}(v) - 1`;
2. If additionally `b ≤ 1`, then `Φ_{i+1}(v) ≤ Φ_i`. -/
theorem lemma4_potential_doubling_and_mono {u i : ℕ} (S : Finset (Cube u)) (vs : Fin i → Cube u)
    {v : Cube u} (hv : v ∉ spanFinset vs) {b : ℝ} (hb : 0 ≤ b) :
    2 * (potential S b vs - 1) ≤ potential S b (Fin.snoc vs v) - 1 ∧
      (b ≤ 1 → potential S b (Fin.snoc vs v) ≤ potential S b vs) := by
  have hshift : ∑ x : Cube u, b ^ cosetLoad S vs (x + v) = ∑ x : Cube u, b ^ cosetLoad S vs x := by
    refine Finset.sum_bij (fun x _ => x + v) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro x₁ _ x₂ _ heq
      calc x₁ = (x₁ + v) + v := (cube_add_cancel_right x₁ v).symm
        _ = (x₂ + v) + v := by rw [heq]
        _ = x₂ := cube_add_cancel_right x₂ v
    · intro y _; exact ⟨y + v, Finset.mem_univ _, cube_add_cancel_right y v⟩
  have hid :
      potential S b (Fin.snoc vs v) - 1 =
        2 * (potential S b vs - 1) +
          (∑ x : Cube u, (b ^ cosetLoad S vs x - 1) * (b ^ cosetLoad S vs (x + v) - 1)) /
            (2 ^ u : ℝ) := by
    unfold potential
    have hprod_sum :
        ∑ x : Cube u, b ^ cosetLoad S (Fin.snoc vs v) x =
          ∑ x : Cube u, (b ^ cosetLoad S vs x * b ^ cosetLoad S vs (x + v)) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      have hc := claim1_cosetLoad_add S vs v x
      simp only [hv, ↓reduceIte] at hc
      rw [← hc, pow_add]
    have hexp :
        ∑ x : Cube u, (b ^ cosetLoad S vs x - 1) * (b ^ cosetLoad S vs (x + v) - 1) =
          (∑ x : Cube u, b ^ cosetLoad S vs x * b ^ cosetLoad S vs (x + v)) -
            2 * (∑ x : Cube u, b ^ cosetLoad S vs x) + (2 ^ u : ℝ) := by
      have h1 : ∀ x : Cube u,
          (b ^ cosetLoad S vs x - 1) * (b ^ cosetLoad S vs (x + v) - 1) =
            b ^ cosetLoad S vs x * b ^ cosetLoad S vs (x + v) - b ^ cosetLoad S vs x -
              b ^ cosetLoad S vs (x + v) + 1 := fun x => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, hshift,
        Finset.sum_const, Finset.card_univ, card_cube, nsmul_eq_mul, mul_one]
      push_cast
      ring
    rw [hprod_sum, hexp]
    have h2u_ne : (2 : ℝ) ^ u ≠ 0 := by positivity
    field_simp [h2u_ne]
    ring
  have hsame_sign : ∀ x : Cube u,
      0 ≤ (b ^ cosetLoad S vs x - 1) * (b ^ cosetLoad S vs (x + v) - 1) := by
    intro x
    by_cases hb1 : 1 ≤ b
    · exact mul_nonneg (sub_nonneg.mpr (one_le_pow₀ hb1)) (sub_nonneg.mpr (one_le_pow₀ hb1))
    · have hb_le : b ≤ 1 := le_of_not_ge hb1
      have h1 : b ^ cosetLoad S vs x ≤ 1 := pow_le_one₀ hb hb_le
      have h2 : b ^ cosetLoad S vs (x + v) ≤ 1 := pow_le_one₀ hb hb_le
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h1) (sub_nonpos.mpr h2)
  constructor
  · have hnn : 0 ≤ (∑ x : Cube u, (b ^ cosetLoad S vs x - 1) *
        (b ^ cosetLoad S vs (x + v) - 1)) / (2 ^ u : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun x _ => hsame_sign x) (by positivity)
    linarith
  · intro hb1
    unfold potential
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine Finset.sum_le_sum fun x _ => ?_
    have hc := claim1_cosetLoad_add S vs v x
    simp only [hv, ↓reduceIte] at hc
    rw [← hc]
    exact pow_le_pow_of_le_one hb hb1 (Nat.le_add_right _ _)

/-- Sequential subspace state for the Markov-chain formalization of `Lemma 3 / Lemma 4`:
tracks `dim ≤ u` linearly independent basis vectors in `Cube u`. -/
structure SubspaceState (u : ℕ) where
  -- Current subspace dimension `i ≤ u`.
  dim : ℕ
  -- Dimension bound.
  dim_le : dim ≤ u
  -- Basis vectors generating the current subspace.
  vecs : Fin dim → Cube u
  -- Linear independence invariant.
  indep : LinIndep vecs

/-- Initial `0`-dimensional subspace state. -/
def subspaceInit (u : ℕ) : SubspaceState u where
  dim := 0
  dim_le := Nat.zero_le u
  vecs := Fin.elim0
  indep := fun _ _ => funext fun j => j.elim0

/-- Transition function extending `s : SubspaceState u` by `v : Cube u` when `s.dim < u` and
`v ∉ spanFinset s.vecs`, and idling otherwise. -/
def subspaceStep (u : ℕ) (s : SubspaceState u) (v : Cube u) : SubspaceState u :=
  if h : s.dim < u ∧ v ∉ spanFinset s.vecs then
    { dim := s.dim + 1
      dim_le := by omega
      vecs := Fin.snoc s.vecs v
      indep := linIndep_snoc s.indep h.2 }
  else s

/-- Transition probability kernel `w s v`: uniform on `Cube u \ spanFinset s.vecs` when `s.dim < u`,
and uniform on `Cube u` when `s.dim = u`. -/
noncomputable def subspaceWeight (u : ℕ) (s : SubspaceState u) (v : Cube u) : ℝ :=
  if s.dim < u then
    if v ∈ spanFinset s.vecs then 0 else ((2 ^ u - 2 ^ s.dim : ℕ) : ℝ)⁻¹
  else ((2 ^ u : ℕ) : ℝ)⁻¹

/-- Every weight of `subspaceWeight u` is nonnegative. -/
theorem subspaceWeight_nonneg (u : ℕ) (s : SubspaceState u) (v : Cube u) :
    0 ≤ subspaceWeight u s v := by
  unfold subspaceWeight
  split_ifs <;> positivity

/-- Weights of `subspaceWeight u s` sum to `1`. -/
theorem subspaceWeight_sum_one (u : ℕ) (s : SubspaceState u) :
    ∑ v : Cube u, subspaceWeight u s v = 1 := by
  unfold subspaceWeight
  by_cases h : s.dim < u
  · simp only [h, ↓reduceIte]
    have hsp : (spanFinset s.vecs).card = 2 ^ s.dim := card_spanFinset s.indep
    have hcard : (Finset.univ \ spanFinset s.vecs).card = 2 ^ u - 2 ^ s.dim := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, card_cube, hsp]
    have hlt : 2 ^ s.dim < 2 ^ u := Nat.pow_lt_pow_right (by decide) h
    have hpos : ((2 ^ u - 2 ^ s.dim : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt hlt).ne'
    have hsum : (∑ v : Cube u,
        if v ∈ spanFinset s.vecs then (0 : ℝ) else ((2 ^ u - 2 ^ s.dim : ℕ) : ℝ)⁻¹) =
        ∑ _v ∈ (Finset.univ \ spanFinset s.vecs), ((2 ^ u - 2 ^ s.dim : ℕ) : ℝ)⁻¹ := by
      rw [← Finset.sum_sdiff (Finset.subset_univ (spanFinset s.vecs))]
      have hz : ∑ v ∈ spanFinset s.vecs,
          (if v ∈ spanFinset s.vecs then (0 : ℝ) else ((2 ^ u - 2 ^ s.dim : ℕ) : ℝ)⁻¹) = 0 :=
        Finset.sum_eq_zero fun v hv => by simp [hv]
      rw [hz, add_zero]
      refine Finset.sum_congr rfl fun v hv => by simp [(Finset.mem_sdiff.mp hv).2]
    rw [hsum, Finset.sum_const, hcard, nsmul_eq_mul, mul_inv_cancel₀ hpos]
  · simp only [h, ↓reduceIte]
    rw [Finset.sum_const, Finset.card_univ, card_cube, nsmul_eq_mul]
    have hpos : ((2 ^ u : ℕ) : ℝ) ≠ 0 := by positivity
    exact mul_inv_cancel₀ hpos

/-- Product of `2^u - 2^j` over `j < k`. -/
noncomputable def linIndepCountReal (u k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, ((2 ^ u - 2 ^ j : ℕ) : ℝ)

/-- Every prefix of a trajectory `ω : Fin k → Cube u` (`k ≤ u`) with positive `trajWeight` reaches
dimension `j` with `vecs = fun idx => ω ⟨idx.1, ...⟩` and exact product weight. -/
theorem subspace_runSeqStep_pos_weight {u : ℕ} :
    ∀ (k : ℕ), k ≤ u → ∀ (ω : Fin k → Cube u),
      (0 < trajWeight (subspaceStep u) (subspaceWeight u) (subspaceInit u) ω ↔ LinIndep ω) ∧
      (LinIndep ω →
        (runSeqStep (subspaceStep u) (subspaceInit u) ω).dim = k ∧
        spanFinset (runSeqStep (subspaceStep u) (subspaceInit u) ω).vecs = spanFinset ω ∧
        trajWeight (subspaceStep u) (subspaceWeight u) (subspaceInit u) ω =
          (linIndepCountReal u k)⁻¹) := by
  intro k hku
  induction k with
  | zero =>
      intro ω
      have hli : LinIndep ω := fun c _ => funext fun j => j.elim0
      refine ⟨⟨fun _ => hli, fun _ => by simp [trajWeight]⟩, fun _ => ?_⟩
      refine ⟨rfl, ?_, by simp [trajWeight, linIndepCountReal]⟩
      ext x; simp only [mem_spanFinset_iff, inSpan]
      constructor
      · rintro ⟨c, rfl⟩; exact ⟨c, rfl⟩
      · rintro ⟨c, rfl⟩; exact ⟨c, rfl⟩
  | succ k ih =>
      intro ω
      let pref : Fin k → Cube u := fun j => ω j.castSucc
      let v : Cube u := ω (Fin.last k)
      have hω_snoc : ω = Fin.snoc pref v := by
        funext j; refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [pref, v]
      obtain ⟨ih_iff, ih_val⟩ := ih (by omega) pref
      let sPrev := runSeqStep (subspaceStep u) (subspaceInit u) pref
      have hw_nn := trajWeight_nonneg (subspaceStep u) (subspaceWeight u)
        (subspaceWeight_nonneg u) (subspaceInit u) pref
      have hli_iff : LinIndep ω ↔ LinIndep pref ∧ v ∉ spanFinset pref := by
        constructor
        · intro hω
          have hp : LinIndep pref := by
            intro c hc
            have hc' : vecCombo ω (Fin.snoc c 0) = 0 := by
              rw [hω_snoc, vecCombo_snoc]
              simp only [Fin.snoc_castSucc, Fin.snoc_last, zero_mul]
              rw [hc]
              funext coord; simp
            have h0 := hω (Fin.snoc c 0) hc'
            funext j; simpa using congrFun h0 j.castSucc
          have hv_not : v ∉ spanFinset pref := by
            intro hv
            obtain ⟨c, hc⟩ := (mem_spanFinset_iff pref v).mp hv
            have hc' : vecCombo ω (Fin.snoc c 1) = 0 := by
              rw [hω_snoc, vecCombo_snoc]
              simp only [Fin.snoc_castSucc, Fin.snoc_last, one_mul, hc]
              exact cube_add_self v
            have h0 := hω (Fin.snoc c 1) hc'
            have h1 := congrFun h0 (Fin.last k)
            simp at h1
          exact ⟨hp, hv_not⟩
        · rintro ⟨hp, hv⟩
          rw [hω_snoc]
          exact linIndep_snoc hp hv
      have hpos_step : ∀ hp : LinIndep pref,
          (0 < subspaceWeight u sPrev v ↔ v ∉ spanFinset pref) := by
        intro hp
        obtain ⟨hdim, hsp, _⟩ := ih_val hp
        have hilt : sPrev.dim < u := by
          rw [hdim]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hku
        unfold subspaceWeight
        simp only [hilt, ↓reduceIte]
        by_cases hv : v ∈ spanFinset pref
        · have hvs' : v ∈ spanFinset sPrev.vecs := hsp.symm ▸ hv
          simp [hv, hvs']
        · have hvs' : v ∉ spanFinset sPrev.vecs := fun h => hv (hsp ▸ h)
          simp only [hvs', ↓reduceIte, inv_pos, hv, not_false_eq_true, iff_true]
          have h2lt : 2 ^ sPrev.dim < 2 ^ u := Nat.pow_lt_pow_right (by decide) hilt
          exact_mod_cast Nat.sub_pos_of_lt h2lt
      constructor
      · rw [hli_iff]
        constructor
        · intro htw
          change 0 < trajWeight (subspaceStep u) (subspaceWeight u) (subspaceInit u) pref *
              subspaceWeight u sPrev v at htw
          have hp_pos : 0 < trajWeight (subspaceStep u) (subspaceWeight u) (subspaceInit u) pref := by
            by_contra hnp
            have h0 : trajWeight (subspaceStep u) (subspaceWeight u) (subspaceInit u) pref = 0 :=
              le_antisymm (le_of_not_gt hnp) hw_nn
            rw [h0, zero_mul] at htw
            exact lt_irrefl 0 htw
          have hp := ih_iff.mp hp_pos
          have hwv_pos : 0 < subspaceWeight u sPrev v := by
            by_contra hnv
            have h0 : subspaceWeight u sPrev v = 0 :=
              le_antisymm (le_of_not_gt hnv) (subspaceWeight_nonneg u sPrev v)
            rw [h0, mul_zero] at htw
            exact lt_irrefl 0 htw
          exact ⟨hp, (hpos_step hp).mp hwv_pos⟩
        · rintro ⟨hp, hv⟩
          change 0 < trajWeight (subspaceStep u) (subspaceWeight u) (subspaceInit u) pref *
              subspaceWeight u sPrev v
          exact mul_pos (ih_iff.mpr hp) ((hpos_step hp).mpr hv)
      · intro hω
        obtain ⟨hp, hv⟩ := hli_iff.mp hω
        obtain ⟨hdim, hsp, htw⟩ := ih_val hp
        have hilt : sPrev.dim < u := by
          rw [hdim]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hku
        have hv_s : v ∉ spanFinset sPrev.vecs := by rw [hsp]; exact hv
        have hstep_eq : subspaceStep u sPrev v =
            { dim := sPrev.dim + 1, dim_le := by omega, vecs := Fin.snoc sPrev.vecs v,
              indep := linIndep_snoc sPrev.indep hv_s } := by
          unfold subspaceStep
          simp only [hilt, hv_s, not_false_eq_true, and_self, ↓reduceDIte]
        have hsp_step : spanFinset (subspaceStep u sPrev v).vecs = spanFinset (Fin.snoc sPrev.vecs v) :=
          congrArg (fun st : SubspaceState u => spanFinset st.vecs) hstep_eq
        refine ⟨?_, ?_, ?_⟩
        · change (subspaceStep u sPrev v).dim = k + 1
          rw [hstep_eq]; exact congrArg (· + 1) hdim
        · change spanFinset (subspaceStep u sPrev v).vecs = spanFinset ω
          rw [hsp_step, spanFinset_snoc_eq, hsp]
          conv_rhs => rw [hω_snoc]
          rw [spanFinset_snoc_eq]
        · change trajWeight (subspaceStep u) (subspaceWeight u) (subspaceInit u) pref *
              subspaceWeight u sPrev v = (linIndepCountReal u (k + 1))⁻¹
          rw [htw]
          unfold subspaceWeight linIndepCountReal
          simp only [hilt, ↓reduceIte, hv_s, Finset.prod_range_succ, mul_inv]
          have hsdim : sPrev.dim = k := hdim
          rw [hsdim]

/-- Total weight of all trajectories `ω : Fin k → Cube u` under `subspaceWeight` equals `1`,
so `∑_{LinIndep ω} 1 = linIndepCountReal u k` and trajectory expectation equals uniform `LinIndep`
expectation. -/
theorem subspaceTraj_expect_eq_linIndep_expect {u k : ℕ} (hku : k ≤ u)
    (f : Finset (Cube u) → ℝ) :
    let _instL : Nonempty { vs : Fin k → Cube u // LinIndep vs } := linIndepTuple_nonempty hku
    (∑ ω : Fin k → Cube u,
        trajWeight (subspaceStep u) (subspaceWeight u) (subspaceInit u) ω *
          f (spanFinset (runSeqStep (subspaceStep u) (subspaceInit u) ω).vecs)) =
      IK10MomentMethodChernoffCore.expect (unifProbDist { vs : Fin k → Cube u // LinIndep vs })
        (fun vs => f (spanFinset vs.1)) := by
  classical
  let _instL : Nonempty { vs : Fin k → Cube u // LinIndep vs } := linIndepTuple_nonempty hku
  have hsum_all :
      ∀ g : (Fin k → Cube u) → ℝ,
        (∑ ω : Fin k → Cube u,
          trajWeight (subspaceStep u) (subspaceWeight u) (subspaceInit u) ω * g ω) =
        (linIndepCountReal u k)⁻¹ *
          ∑ vs : { vs : Fin k → Cube u // LinIndep vs }, g vs.1 := by
    intro g
    have hsplit :
        (∑ ω : Fin k → Cube u,
          trajWeight (subspaceStep u) (subspaceWeight u) (subspaceInit u) ω * g ω) =
        ∑ ω ∈ (Finset.univ.filter fun ω : Fin k → Cube u => LinIndep ω),
          (linIndepCountReal u k)⁻¹ * g ω := by
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun ω => LinIndep ω)]
      have hzero :
          ∑ ω ∈ (Finset.univ.filter fun ω : Fin k → Cube u => ¬ LinIndep ω),
            trajWeight (subspaceStep u) (subspaceWeight u) (subspaceInit u) ω * g ω = 0 := by
        refine Finset.sum_eq_zero fun ω hω => ?_
        have hn : ¬ LinIndep ω := (Finset.mem_filter.mp hω).2
        have hle : trajWeight (subspaceStep u) (subspaceWeight u) (subspaceInit u) ω ≤ 0 := by
          by_contra hgt
          exact hn ((subspace_runSeqStep_pos_weight k hku ω).1.mp (lt_of_not_ge hgt))
        have hw0 : trajWeight (subspaceStep u) (subspaceWeight u) (subspaceInit u) ω = 0 :=
          le_antisymm hle (trajWeight_nonneg _ _ (subspaceWeight_nonneg u) _ _)
        rw [hw0, zero_mul]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun ω hω => ?_
      rw [((subspace_runSeqStep_pos_weight k hku ω).2 (Finset.mem_filter.mp hω).2).2.2]
    rw [hsplit, ← Finset.mul_sum]
    congr 1
    exact Finset.sum_bij (fun ω hω => ⟨ω, (Finset.mem_filter.mp hω).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun vs _ => ⟨vs.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, vs.2⟩, rfl⟩)
      (fun _ _ => rfl)
  have htot_one :
      (∑ ω : Fin k → Cube u,
        trajWeight (subspaceStep u) (subspaceWeight u) (subspaceInit u) ω) = 1 := by
    have hconst := azuma_hoeffding_mgf (subspaceStep u) (subspaceWeight u) (fun _ _ => (0 : ℝ))
      (subspaceWeight_nonneg u) (subspaceWeight_sum_one u) (fun _ => by simp)
      (le_refl 0) (fun _ _ => by simp) 0 k (subspaceInit u)
    have hge : 1 ≤ ∑ ω : Fin k → Cube u,
        trajWeight (subspaceStep u) (subspaceWeight u) (subspaceInit u) ω := by
      clear * -
      induction k with
      | zero => simp [trajWeight]
      | succ k ih =>
          rw [← Equiv.sum_comp (snocEquiv k (Cube u)).symm, Fintype.sum_prod_type]
          have hstep : ∀ pref : Fin k → Cube u,
              ∑ c : Cube u,
                trajWeight (subspaceStep u) (subspaceWeight u) (subspaceInit u)
                  ((snocEquiv k (Cube u)).symm (pref, c)) =
                trajWeight (subspaceStep u) (subspaceWeight u) (subspaceInit u) pref := by
            intro pref
            have h1 : ∀ c : Cube u,
                trajWeight (subspaceStep u) (subspaceWeight u) (subspaceInit u)
                  ((snocEquiv k (Cube u)).symm (pref, c)) =
                trajWeight (subspaceStep u) (subspaceWeight u) (subspaceInit u) pref *
                  subspaceWeight u (runSeqStep (subspaceStep u) (subspaceInit u) pref) c := by
              intro c
              have hpref : (fun j : Fin k => (snocEquiv k (Cube u)).symm (pref, c) j.castSucc) = pref := by
                funext j; simp [snocEquiv]
              have hlast : (snocEquiv k (Cube u)).symm (pref, c) (Fin.last k) = c := by simp [snocEquiv]
              simp [trajWeight, hpref, hlast]
            simp_rw [h1, ← Finset.mul_sum, subspaceWeight_sum_one, mul_one]
          simp_rw [hstep]
          exact ih (by omega)
    simp only [zero_mul, mul_zero, zero_pow (by decide : 2 ≠ 0), Real.exp_zero, mul_one] at hconst
    rw [zero_div, Real.exp_zero] at hconst
    linarith
  have hcard : (Fintype.card { vs : Fin k → Cube u // LinIndep vs } : ℝ) = linIndepCountReal u k := by
    have h1 := hsum_all (fun _ => (1 : ℝ))
    simp only [mul_one] at h1
    rw [htot_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h1
    have hpos : 0 < linIndepCountReal u k := by
      unfold linIndepCountReal
      refine Finset.prod_pos fun j hj => ?_
      have hj_lt : j < u := lt_of_lt_of_le (Finset.mem_range.mp hj) hku
      exact_mod_cast Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by decide) hj_lt)
    rw [eq_comm, inv_mul_eq_one₀ hpos.ne'] at h1
    exact h1.symm
  have hmain := hsum_all (fun ω => f (spanFinset (runSeqStep (subspaceStep u) (subspaceInit u) ω).vecs))
  have hcong :
      ∑ vs : { vs : Fin k → Cube u // LinIndep vs },
        f (spanFinset (runSeqStep (subspaceStep u) (subspaceInit u) vs.1).vecs) =
      ∑ vs : { vs : Fin k → Cube u // LinIndep vs }, f (spanFinset vs.1) := by
    refine Finset.sum_congr rfl fun vs _ => ?_
    rw [((subspace_runSeqStep_pos_weight k hku vs.1).2 vs.2).2.1]
  rw [hcong, ← hcard] at hmain
  unfold IK10MomentMethodChernoffCore.expect unifProbDist
  dsimp only
  rw [← Finset.mul_sum]
  exact hmain

/-- Probability version of `subspaceTraj_expect_eq_linIndep_expect` linking `trajWeight` directly
to `probEvent (unifProbDist (SurjF2LinearMap u ℓ))` when `k = u - ℓ`. -/
theorem subspaceTraj_prob_eq_surjF2_prob {u ℓ : ℕ} (hℓu : ℓ ≤ u)
    (P : Finset (Cube u) → Prop) [DecidablePred P] :
    let _instS : Nonempty (SurjF2LinearMap u ℓ) := surjF2LinearMap_nonempty hℓu
    (∑ ω ∈ (Finset.univ.filter fun ω : Fin (u - ℓ) → Cube u =>
        P (spanFinset (runSeqStep (subspaceStep u) (subspaceInit u) ω).vecs)),
      trajWeight (subspaceStep u) (subspaceWeight u) (subspaceInit u) ω) =
      probEvent (unifProbDist (SurjF2LinearMap u ℓ)) (fun h => P (kerFinset h.1)) := by
  classical
  let _instS : Nonempty (SurjF2LinearMap u ℓ) := surjF2LinearMap_nonempty hℓu
  let _instL : Nonempty { vs : Fin (u - ℓ) → Cube u // LinIndep vs } :=
    linIndepTuple_nonempty (Nat.sub_le u ℓ)
  dsimp only
  rw [surjF2_prob_eq_linIndep_prob hℓu P]
  have h1 := subspaceTraj_expect_eq_linIndep_expect (Nat.sub_le u ℓ)
    (fun V => if P V then (1 : ℝ) else 0)
  unfold probEvent
  unfold IK10MomentMethodChernoffCore.expect at h1
  dsimp only at h1 ⊢
  simp_rw [mul_ite, mul_one, mul_zero] at h1 ⊢
  rw [Finset.sum_filter]
  convert h1

private theorem potential_subspaceStep_pos {u : ℕ} (S : Finset (Cube u)) (b : ℝ)
    (s : SubspaceState u) {v : Cube u} (h : s.dim < u ∧ v ∉ spanFinset s.vecs) :
    potential S b (subspaceStep u s v).vecs = potential S b (Fin.snoc s.vecs v) := by
  have hstep : ∀ (P : Prop) (inst : Decidable P) (t : P → SubspaceState u) (e : SubspaceState u)
      (hp : P), potential S b (@dite _ P inst t (fun _ => e)).vecs =
        potential S b (t hp).vecs := by
    intro P inst t e hp
    cases inst with
    | isFalse hnp => exact absurd hp hnp
    | isTrue _ => rfl
  unfold subspaceStep
  exact hstep _ _ _ _ h

private theorem subspace_potential_step_laws_of_state {u : ℕ} (S : Finset (Cube u))
    {b : ℝ} (hb : 0 ≤ b) (s : SubspaceState u) (hilt : s.dim < u) :
    (∀ v, 0 < subspaceWeight u s v →
      2 * (potential S b s.vecs - 1) ≤ potential S b (subspaceStep u s v).vecs - 1 ∧
      (b ≤ 1 → potential S b (subspaceStep u s v).vecs ≤ potential S b s.vecs)) ∧
    (∑ v : Cube u, subspaceWeight u s v * potential S b (subspaceStep u s v).vecs) ≤
      (potential S b s.vecs) ^ 2 := by
  constructor
  · intro v hwv
    have hv_not : v ∉ spanFinset s.vecs := by
      intro hv
      unfold subspaceWeight at hwv
      simp [hilt, hv] at hwv
    rw [potential_subspaceStep_pos S b s ⟨hilt, hv_not⟩]
    exact lemma4_potential_doubling_and_mono S s.vecs hv_not hb
  · have hlem3 := lemma3_cond_expect_potential_sq hilt S s.indep hb
    have hsum : (∑ v : Cube u, subspaceWeight u s v * potential S b (subspaceStep u s v).vecs) =
        (∑ v ∈ (Finset.univ \ spanFinset s.vecs), potential S b (Fin.snoc s.vecs v)) /
          ((2 ^ u - 2 ^ s.dim : ℕ) : ℝ) := by
      rw [← Finset.sum_sdiff (Finset.subset_univ (spanFinset s.vecs))]
      have hz : ∑ v ∈ spanFinset s.vecs,
          subspaceWeight u s v * potential S b (subspaceStep u s v).vecs = 0 := by
        refine Finset.sum_eq_zero fun v hv => ?_
        unfold subspaceWeight
        simp [hilt, hv]
      rw [hz, add_zero, Finset.sum_div]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hv_not : v ∉ spanFinset s.vecs := (Finset.mem_sdiff.mp hv).2
      rw [potential_subspaceStep_pos S b s ⟨hilt, hv_not⟩]
      unfold subspaceWeight
      simp only [hilt, ↓reduceIte, hv_not]
      ring
    rw [hsum]
    exact hlem3

/-- Reachable step properties for `(subspaceStep u, subspaceWeight u, potential S b)` up to depth
`k ≤ u`. -/
theorem subspace_potential_step_laws {u : ℕ} (S : Finset (Cube u)) {b : ℝ} (hb : 0 ≤ b)
    (j : ℕ) (hju : j < u) (pref : Fin j → Cube u)
    (hpos : 0 < trajWeight (subspaceStep u) (subspaceWeight u) (subspaceInit u) pref) :
    let s := runSeqStep (subspaceStep u) (subspaceInit u) pref
    (∀ v, 0 < subspaceWeight u s v →
      2 * (potential S b s.vecs - 1) ≤ potential S b (subspaceStep u s v).vecs - 1 ∧
      (b ≤ 1 → potential S b (subspaceStep u s v).vecs ≤ potential S b s.vecs)) ∧
    (∑ v : Cube u, subspaceWeight u s v * potential S b (subspaceStep u s v).vecs) ≤
      (potential S b s.vecs) ^ 2 := by
  have hp := (subspace_runSeqStep_pos_weight j (le_of_lt hju) pref).1.mp hpos
  obtain ⟨hdim, _, _⟩ := (subspace_runSeqStep_pos_weight j (le_of_lt hju) pref).2 hp
  intro s
  have hilt : s.dim < u := by rw [hdim]; exact hju
  exact subspace_potential_step_laws_of_state S hb s hilt

end PotentialFunctions

/-! ## Section 3: Existential `Thm 6`, `Lemma 5`, `Claim 2`, `Rem 1`, & Repaired `Thm 7` -/

section WarmupBounds

/-- Auxiliary strict exponential inequality: `(1 + x / 2^k) ^ (2^k) < exp x` for `x > 0`. -/
theorem one_add_div_two_pow_lt_exp (x : ℝ) (hx : 0 < x) (k : ℕ) :
    (1 + x / (2 ^ k : ℝ)) ^ (2 ^ k) < Real.exp x := by
  have h1 : 1 + x / (2 ^ k : ℝ) < Real.exp (x / (2 ^ k : ℝ)) := by
    have hpos : 0 < x / (2 ^ k : ℝ) := by positivity
    linarith [Real.add_one_lt_exp hpos.ne']
  have hpow : (1 + x / (2 ^ k : ℝ)) ^ (2 ^ k) < (Real.exp (x / (2 ^ k : ℝ))) ^ (2 ^ k) :=
    pow_lt_pow_left₀ h1 (by positivity) (pow_ne_zero k (by decide : (2 : ℕ) ≠ 0))
  have hexp : (Real.exp (x / (2 ^ k : ℝ))) ^ (2 ^ k) = Real.exp x := by
    rw [← Real.exp_nat_mul]
    congr 1
    have hne : (2 : ℝ) ^ k ≠ 0 := by positivity
    push_cast
    field_simp [hne]
  exact hpow.trans_eq hexp

/-- For `ℓ ≥ 2`, `Real.log (2 ^ ℓ : ℝ) > 1` so `Real.log (Real.log (2 ^ ℓ : ℝ)) > 0`. -/
theorem log_two_pow_gt_one {ℓ : ℕ} (hℓ : 2 ≤ ℓ) : 1 < Real.log ((2 ^ ℓ : ℕ) : ℝ) := by
  have h4 : (4 : ℝ) ≤ ((2 ^ ℓ : ℕ) : ℝ) := by
    exact_mod_cast le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hℓ)
  have he : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
  have hlog : Real.log (Real.exp 1) < Real.log ((2 ^ ℓ : ℕ) : ℝ) :=
    Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le he h4)
  rwa [Real.log_exp] at hlog

/-- For `ℓ ≥ 2`, `Real.log (Real.log (2 ^ ℓ : ℝ)) > 0`. -/
theorem log_log_two_pow_pos {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    0 < Real.log (Real.log ((2 ^ ℓ : ℕ) : ℝ)) :=
  Real.log_pos (log_two_pow_gt_one hℓ)

/-- **Theorem 6 (`jkz25_theorem6_existential_max_load`, `[JKZ25-E1]` `ℓ ≥ 2` guard):**
For integers `ℓ ≥ 2`, `u ≥ ℓ`, `n := 2 ^ ℓ`, and any `S ⊆ 𝔽₂^u` of cardinality `n`, there exists
a surjective linear map `h : SurjF2LinearMap u ℓ` satisfying
`M(S, h) < 2 * ln n / ln (ln n)`. -/
theorem jkz25_theorem6_existential_max_load {u ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hℓu : ℓ ≤ u)
    (S : Finset (Cube u)) (hS : S.card = 2 ^ ℓ) :
    ∃ h : SurjF2LinearMap u ℓ,
      (maxLoad S h.1 : ℝ) <
        2 * Real.log ((2 ^ ℓ : ℕ) : ℝ) / Real.log (Real.log ((2 ^ ℓ : ℕ) : ℝ)) := by
  let nR : ℝ := ((2 ^ ℓ : ℕ) : ℝ)
  let b : ℝ := Real.log nR
  have hb_gt1 : 1 < b := log_two_pow_gt_one hℓ
  have hb_pos : 0 < b := by linarith
  have hlnb_pos : 0 < Real.log b := Real.log_pos hb_gt1
  let k : ℕ := u - ℓ
  have hpick : ∀ i : ℕ, i ≤ k →
      ∃ vs : Fin i → Cube u, LinIndep vs ∧
        potential S b vs ≤ (1 + b / (2 ^ k : ℝ)) ^ (2 ^ i) := by
    intro i hik
    induction i with
    | zero =>
        refine ⟨Fin.elim0, fun c _ => funext fun j => j.elim0, ?_⟩
        rw [potential_zero_eq, hS, pow_zero, pow_one]
        have h0_eq : 1 - ((2 ^ ℓ : ℕ) : ℝ) / (2 ^ u : ℝ) + ((2 ^ ℓ : ℕ) : ℝ) * b / (2 ^ u : ℝ) =
            1 + (b - 1) / (2 ^ k : ℝ) := by
          push_cast
          have h2u : (2 : ℝ) ^ u = (2 : ℝ) ^ ℓ * (2 : ℝ) ^ k := by
            rw [← pow_add, Nat.add_sub_cancel' hℓu]
          rw [h2u]
          field_simp [show (2 : ℝ) ^ ℓ ≠ 0 by positivity, show (2 : ℝ) ^ k ≠ 0 by positivity]
          ring
        rw [h0_eq]
        have hle : (b - 1) / (2 ^ k : ℝ) ≤ b / (2 ^ k : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
        linarith
    | succ i ih =>
        obtain ⟨vs, hvs, hphi⟩ := ih (by omega)
        have hiu : i < u := by omega
        have hlem3 := lemma3_cond_expect_potential_sq hiu S hvs hb_pos.le
        have hex : ∃ v ∈ (Finset.univ \ spanFinset vs),
            potential S b (Fin.snoc vs v) ≤ (potential S b vs) ^ 2 := by
          by_contra hnone
          push Not at hnone
          have hcomp_card : (Finset.univ \ spanFinset vs).card = 2 ^ u - 2 ^ i := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, card_cube,
              card_spanFinset hvs]
          have h2i_lt : 2 ^ i < 2 ^ u := Nat.pow_lt_pow_right (by decide) hiu
          have hpos_comp : (0 : ℝ) < ((2 ^ u - 2 ^ i : ℕ) : ℝ) :=
            by exact_mod_cast Nat.sub_pos_of_lt h2i_lt
          have hsum_gt : ((2 ^ u - 2 ^ i : ℕ) : ℝ) * (potential S b vs) ^ 2 <
              ∑ v ∈ (Finset.univ \ spanFinset vs), potential S b (Fin.snoc vs v) := by
            have hne : (Finset.univ \ spanFinset vs).Nonempty :=
              Finset.card_pos.mp (by rw [hcomp_card]; exact Nat.sub_pos_of_lt h2i_lt)
            calc ((2 ^ u - 2 ^ i : ℕ) : ℝ) * (potential S b vs) ^ 2
                = ∑ _v ∈ (Finset.univ \ spanFinset vs), (potential S b vs) ^ 2 := by
                    rw [← hcomp_card, Finset.sum_const, nsmul_eq_mul]
              _ < ∑ v ∈ (Finset.univ \ spanFinset vs), potential S b (Fin.snoc vs v) :=
                    Finset.sum_lt_sum (fun v hv => le_of_lt (hnone v hv))
                      ⟨hne.choose, hne.choose_spec, hnone hne.choose hne.choose_spec⟩
          rw [div_le_iff₀ hpos_comp, mul_comm] at hlem3
          linarith
        obtain ⟨v, hv_mem, hv_le⟩ := hex
        have hv_not : v ∉ spanFinset vs := (Finset.mem_sdiff.mp hv_mem).2
        refine ⟨Fin.snoc vs v, linIndep_snoc hvs hv_not, ?_⟩
        calc potential S b (Fin.snoc vs v) ≤ (potential S b vs) ^ 2 := hv_le
          _ ≤ ((1 + b / (2 ^ k : ℝ)) ^ (2 ^ i)) ^ 2 :=
                pow_le_pow_left₀ (potential_nonneg S hb_pos.le vs) hphi 2
          _ = (1 + b / (2 ^ k : ℝ)) ^ (2 ^ (i + 1)) := by
                rw [← pow_mul, pow_succ]
  obtain ⟨vs, hvs, hphi_k⟩ := hpick k le_rfl
  obtain ⟨h, hker⟩ : ∃ h : SurjF2LinearMap u ℓ, kerFinset h.1 = spanFinset vs := by
    let h0 : SurjF2LinearMap u ℓ := ⟨projF2Map hℓu, projF2Map_surj hℓu⟩
    obtain ⟨B, hB, hB_ext⟩ := extendLinIndep_full (u - k) k rfl (Nat.sub_le u ℓ) vs hvs
    obtain ⟨vs0, hvs0, hsp0⟩ := exists_linIndep_ker hℓu h0
    obtain ⟨B0, hB0, hB0_ext⟩ := extendLinIndep_full (u - k) k rfl (Nat.sub_le u ℓ) vs0 hvs0
    let e0 := basisEquiv B0 hB0
    let e1 := basisEquiv B hB
    let compMap : F2LinearMap u ℓ := addFunToMap (fun x => evalF2 h0.1 (e0 (e1.symm x)))
    have he0_0 : e0 0 = 0 := vecCombo_zero B0
    have he1s_0 : e1.symm 0 = 0 := by
      apply e1.injective; rw [Equiv.apply_symm_apply]; exact (vecCombo_zero B).symm
    have hcomp_eval : ∀ x, evalF2 compMap x = evalF2 h0.1 (e0 (e1.symm x)) := fun x =>
      evalF2_addFunToMap (fun z => evalF2 h0.1 (e0 (e1.symm z)))
        (by simp [he0_0, he1s_0])
        (fun x₁ x₂ => by rw [basisEquiv_symm_add, basisEquiv_add, evalF2_add]) x
    have hcomp_surj : IsSurjF2 compMap := fun y => by
      obtain ⟨x, hx⟩ := h0.2 y
      exact ⟨e1 (e0.symm x), by rw [hcomp_eval, Equiv.symm_apply_apply, Equiv.apply_symm_apply, hx]⟩
    have hker_eq : kerFinset compMap = spanFinset vs := by
      have himg0 := basisEquiv_image_stdSpan (Nat.sub_le u ℓ) vs0 B0 hB0 hB0_ext
      have himg1 := basisEquiv_image_stdSpan (Nat.sub_le u ℓ) vs B hB hB_ext
      ext x
      simp only [kerFinset, Finset.mem_filter, Finset.mem_univ, true_and, hcomp_eval]
      have hker0 : (evalF2 h0.1 (e0 (e1.symm x)) = 0) ↔ e0 (e1.symm x) ∈ spanFinset vs0 := by
        rw [hsp0]; simp [kerFinset]
      rw [hker0, ← himg0, ← himg1]
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨w, hw, hw_eq⟩
        have heq_w : e1.symm x = w := e0.injective hw_eq.symm
        exact ⟨w, hw, by rw [← heq_w, Equiv.apply_symm_apply]⟩
      · rintro ⟨w, hw, rfl⟩
        exact ⟨w, hw, by rw [Equiv.symm_apply_apply]⟩
    exact ⟨⟨compMap, hcomp_surj⟩, hker_eq⟩
  refine ⟨h, ?_⟩
  have hphi_lt : potential S b vs < nR := by
    calc potential S b vs ≤ (1 + b / (2 ^ k : ℝ)) ^ (2 ^ k) := hphi_k
      _ < Real.exp b := one_add_div_two_pow_lt_exp b hb_pos k
      _ = nR := Real.exp_log (by positivity)
  by_contra hge
  push Not at hge
  have hex_x : ∃ x : Cube u, (maxLoad S h.1 : ℝ) ≤ (cosetLoad S vs x : ℝ) := by
    have huniv : (Finset.univ : Finset (Cube u)).Nonempty := ⟨0, Finset.mem_univ 0⟩
    obtain ⟨x₀, _, hx₀⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Cube u)) huniv
      (cosetLoad S vs)
    refine ⟨x₀, ?_⟩
    rw [maxLoad_eq_sup_cosetLoad S h hker, hx₀]
  obtain ⟨x₀, hx₀⟩ := hex_x
  have hxm : 2 * Real.log nR / Real.log (Real.log nR) ≤ (cosetLoad S vs x₀ : ℝ) :=
    le_trans hge hx₀
  have hpow_ge : nR ^ 2 ≤ b ^ cosetLoad S vs x₀ := by
    have hlog_lhs : Real.log (nR ^ 2) = 2 * Real.log nR := by rw [Real.log_pow]; ring
    have hlog_rhs : Real.log (b ^ cosetLoad S vs x₀) = (cosetLoad S vs x₀ : ℝ) * Real.log b :=
      Real.log_pow b (cosetLoad S vs x₀)
    rw [← Real.log_le_log_iff (by positivity) (by positivity), hlog_lhs, hlog_rhs]
    exact (div_le_iff₀ hlnb_pos).mp hxm
  have hlem1 : b ^ cosetLoad S vs x₀ / (2 ^ (u - k) : ℝ) ≤ potential S b vs :=
    lemma1_heavy_bin_potential_lb (Nat.sub_le u ℓ) S hvs hb_gt1.le ⟨x₀, le_rfl⟩
  have h2uk : (2 ^ (u - k) : ℝ) = nR := by
    have huk : u - k = ℓ := by omega
    rw [huk]; dsimp only [nR]; push_cast; rfl
  rw [h2uk] at hlem1
  have hnR_le : nR ≤ potential S b vs := by
    have hdiv : nR ^ 2 / nR ≤ b ^ cosetLoad S vs x₀ / nR :=
      div_le_div_of_nonneg_right hpow_ge (by positivity)
    have hsq : nR ^ 2 / nR = nR := by field_simp [show nR ≠ 0 by positivity]
    linarith
  linarith

/-- **Claim 2 (`claim2_linear_upper_bound`):**
For all reals `1 ≤ x` and `1 < t`, `min 1 ((x ^ 2 - 1) / (t ^ 2 - 1)) ≤ (x - 1) / (t - 1)`. -/
theorem claim2_linear_upper_bound {x t : ℝ} (hx : 1 ≤ x) (ht : 1 < t) :
    min 1 ((x ^ 2 - 1) / (t ^ 2 - 1)) ≤ (x - 1) / (t - 1) := by
  have ht1 : 0 < t - 1 := by linarith
  have ht2 : 0 < t ^ 2 - 1 := by nlinarith
  by_cases hxt : x ≤ t
  · have hnum : x ^ 2 - 1 ≤ t ^ 2 - 1 := by nlinarith
    have hle1 : (x ^ 2 - 1) / (t ^ 2 - 1) ≤ 1 := (div_le_one ht2).mpr hnum
    rw [min_eq_right hle1]
    have hfac : (x ^ 2 - 1) / (t ^ 2 - 1) = (x - 1) / (t - 1) * ((x + 1) / (t + 1)) := by
      have ht_add : t + 1 ≠ 0 := by linarith
      field_simp [ht1.ne', ht_add]; ring
    rw [hfac]
    have hfrac : (x + 1) / (t + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hnn : 0 ≤ (x - 1) / (t - 1) := div_nonneg (by linarith) ht1.le
    calc (x - 1) / (t - 1) * ((x + 1) / (t + 1)) ≤ (x - 1) / (t - 1) * 1 :=
          mul_le_mul_of_nonneg_left hfrac hnn
      _ = (x - 1) / (t - 1) := mul_one _
  · have hlt : t < x := lt_of_not_ge hxt
    have hgt1 : 1 < (x - 1) / (t - 1) := (one_lt_div ht1).mpr (by linarith)
    exact le_trans (min_le_left _ _) hgt1.le

/-- Helper for finite-horizon Markov trajectory probability under `trajWeight`. -/
noncomputable def trajProb {S C : Type*} [Fintype C] (step : S → C → S) (w : S → C → ℝ)
    (N : ℕ) (s₀ : S) (P : (Fin N → C) → Prop) [DecidablePred P] : ℝ :=
  ∑ ω ∈ (Finset.univ.filter P), trajWeight step w s₀ ω

private theorem fin_cons_castSucc {C : Type*} {k : ℕ} (c₀ : C) (ω : Fin (k + 1) → C) :
    (fun j : Fin (k + 1) => (Fin.cons c₀ ω : Fin (k + 2) → C) j.castSucc) =
      (Fin.cons c₀ (fun j : Fin k => ω j.castSucc) : Fin (k + 1) → C) := by
  let cω : Fin (k + 2) → C := Fin.cons c₀ ω
  let psub : Fin (k + 1) → C := Fin.cons c₀ (fun j : Fin k => ω j.castSucc)
  change (fun j : Fin (k + 1) => cω j.castSucc) = psub
  funext ⟨j, hj⟩
  cases j with
  | zero => rfl
  | succ j' =>
      change cω (Fin.succ ⟨j', by omega⟩) = psub (Fin.succ ⟨j', by omega⟩)
      simp only [cω, psub, Fin.cons_succ]
      rfl

/-- Tail step helper splitting `Fin (k + 1) → C` into head `c₀ : C` and tail `Fin k → C`. -/
theorem trajWeight_cons {S C : Type*} (step : S → C → S) (w : S → C → ℝ)
    (s₀ : S) (k : ℕ) (c₀ : C) (ω : Fin k → C) :
    trajWeight step w s₀ (Fin.cons c₀ ω) =
      w s₀ c₀ * trajWeight step w (step s₀ c₀) ω := by
  induction k with
  | zero =>
      have h0 : Fin.cons c₀ ω = fun _ => c₀ := by
        funext j; exact Fin.eq_zero j ▸ rfl
      rw [h0]
      simp [trajWeight, runSeqStep]
  | succ k ih =>
      let cω : Fin (k + 2) → C := Fin.cons c₀ ω
      let psub : Fin (k + 1) → C := Fin.cons c₀ (fun j : Fin k => ω j.castSucc)
      have hpref : (fun j : Fin (k + 1) => cω j.castSucc) = psub :=
        fin_cons_castSucc c₀ ω
      have hrun :
          runSeqStep step s₀ psub =
            runSeqStep step (step s₀ c₀) (fun j : Fin k => ω j.castSucc) := by
        clear * -
        induction k with
        | zero =>
            have h0 : psub = fun _ => c₀ := by
              funext j; exact Fin.eq_zero j ▸ rfl
            rw [h0]
            simp [runSeqStep]
        | succ k' ih' =>
            let cω' : Fin (k' + 2) → C := Fin.cons c₀ (fun i : Fin (k' + 1) => ω i.castSucc)
            let psub' : Fin (k' + 1) → C :=
              Fin.cons c₀ (fun i : Fin k' => ω i.castSucc.castSucc)
            have hpref' : (fun j : Fin (k' + 1) => cω' j.castSucc) = psub' :=
              fin_cons_castSucc c₀ (fun i : Fin (k' + 1) => ω i.castSucc)
            change step (runSeqStep step s₀ (fun j => cω' j.castSucc)) (cω' (Fin.last (k' + 1))) =
              step (runSeqStep step (step s₀ c₀) (fun j => (fun i => ω i.castSucc) j.castSucc))
                (ω (Fin.last k').castSucc)
            rw [hpref', ih' (fun i => ω i.castSucc)]
            rfl
      change trajWeight step w s₀ (fun j => cω j.castSucc) *
          w (runSeqStep step s₀ (fun j => cω j.castSucc)) (cω (Fin.last (k + 1))) =
        w s₀ c₀ * (trajWeight step w (step s₀ c₀) (fun j => ω j.castSucc) *
          w (runSeqStep step (step s₀ c₀) (fun j => ω j.castSucc)) (ω (Fin.last k)))
      rw [hpref, hrun, ih (fun j => ω j.castSucc), mul_assoc]
      rfl

/-- `runSeqStep` starting from `s₀` on `Fin.cons c₀ ω` equals starting from `step s₀ c₀` on `ω`. -/
theorem runSeqStep_cons {S C : Type*} (step : S → C → S) (s₀ : S) (k : ℕ)
    (c₀ : C) (ω : Fin k → C) :
    runSeqStep step s₀ (Fin.cons c₀ ω) = runSeqStep step (step s₀ c₀) ω := by
  induction k with
  | zero =>
      have h0 : Fin.cons c₀ ω = fun _ => c₀ := by
        funext j; exact Fin.eq_zero j ▸ rfl
      rw [h0]
      simp [runSeqStep]
  | succ k ih =>
      let cω : Fin (k + 2) → C := Fin.cons c₀ ω
      let psub : Fin (k + 1) → C := Fin.cons c₀ (fun j : Fin k => ω j.castSucc)
      have hpref : (fun j : Fin (k + 1) => cω j.castSucc) = psub :=
        fin_cons_castSucc c₀ ω
      change step (runSeqStep step s₀ (fun j => cω j.castSucc)) (cω (Fin.last (k + 1))) =
        step (runSeqStep step (step s₀ c₀) (fun j => ω j.castSucc)) (ω (Fin.last k))
      rw [hpref, ih (fun j => ω j.castSucc)]
      rfl

/-- **Lemma 5 (`jkz25_lemma5_quad_tail`):**
Let `(step, w, val)` satisfy `1 ≤ val s₀`, and along all reachable positive-weight states up to
depth `k - 1`: `1 ≤ val (step s c)` and `E[val(step s c) | s] ≤ (val s) ^ 2`. Then for `k ≥ 1`
and `t > 1`, `Pr[X_k ≥ t ^ (2 ^ (k - 1))] ≤ ((val s₀) ^ 2 - 1) / (t - 1)`. -/
theorem jkz25_lemma5_quad_tail {S C : Type*} [Fintype C]
    (step : S → C → S) (w : S → C → ℝ) (val : S → ℝ)
    (hw0 : ∀ s c, 0 ≤ w s c) (hw1 : ∀ s, ∑ c : C, w s c = 1) :
    ∀ (k : ℕ), 1 ≤ k → ∀ (s₀ : S) {t : ℝ}, 1 < t → 1 ≤ val s₀ →
      (∀ (j : ℕ), j < k → ∀ (pref : Fin j → C), 0 < trajWeight step w s₀ pref →
        let s := runSeqStep step s₀ pref
        (∀ c, 0 < w s c → 1 ≤ val (step s c)) ∧
        ∑ c : C, w s c * val (step s c) ≤ (val s) ^ 2) →
      trajProb step w k s₀ (fun ω => t ^ (2 ^ (k - 1)) ≤ val (runSeqStep step s₀ ω)) ≤
        ((val s₀) ^ 2 - 1) / (t - 1) := by
  classical
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
      intro s₀ t ht hval0 hstep
      cases k with
      | zero =>
          simp only [Nat.succ_sub_succ_eq_sub, tsub_zero, pow_zero, pow_one]
          obtain ⟨hge1, hexp⟩ := hstep 0 (by omega) Fin.elim0 (by simp [trajWeight])
          have hrun0 : runSeqStep step s₀ Fin.elim0 = s₀ := rfl
          rw [hrun0] at hge1 hexp
          change trajProb step w 1 s₀ (fun ω => t ≤ val (step s₀ (ω 0))) ≤
            ((val s₀) ^ 2 - 1) / (t - 1)
          unfold trajProb
          let D : ProbDist C :=
            { p := w s₀, nonneg := hw0 s₀, sum_one := hw1 s₀ }
          have hprob_eq :
              (∑ ω ∈ (Finset.univ.filter fun ω : Fin 1 → C => t ≤ val (step s₀ (ω 0))),
                  trajWeight step w s₀ ω) =
                probEvent D (fun c => t ≤ val (step s₀ c)) := by
            unfold probEvent D
            dsimp only
            rw [← Finset.sum_filter]
            refine Finset.sum_bij (fun ω _ => ω 0) ?_ ?_ ?_ ?_
            · intro ω hω; simpa using hω
            · intro ω₁ _ ω₂ _ heq; funext j; rw [Fin.eq_zero j]; exact heq
            · intro c hc
              refine ⟨fun _ => c, by simpa using hc, rfl⟩
            · intro ω _
              simp [trajWeight, runSeqStep]
          rw [hprob_eq]
          have hmark := markov_ineq D (fun c => if 0 < w s₀ c then val (step s₀ c) - 1 else 0)
            (fun c => by split_ifs with hc; linarith [hge1 c hc]; exact le_rfl)
            (show 0 < t - 1 by linarith)
          have hsub : probEvent D (fun c => t ≤ val (step s₀ c)) ≤
              probEvent D (fun c => t - 1 ≤ if 0 < w s₀ c then val (step s₀ c) - 1 else 0) := by
            unfold probEvent D; dsimp only
            refine Finset.sum_le_sum fun c _ => ?_
            by_cases hc_pos : 0 < w s₀ c
            · by_cases htv : t ≤ val (step s₀ c)
              · simp [hc_pos, htv, show t - 1 ≤ val (step s₀ c) - 1 by linarith]
              · simp [hc_pos, htv]
            · have hc0 : w s₀ c = 0 := le_antisymm (le_of_not_gt hc_pos) (hw0 s₀ c)
              simp [hc0]
          have hexp_le :
              IK10MomentMethodChernoffCore.expect D
                (fun c => if 0 < w s₀ c then val (step s₀ c) - 1 else 0) ≤
                (val s₀) ^ 2 - 1 := by
            unfold IK10MomentMethodChernoffCore.expect D; dsimp only
            have hterm : ∀ c : C,
                w s₀ c * (if 0 < w s₀ c then val (step s₀ c) - 1 else 0) =
                  w s₀ c * val (step s₀ c) - w s₀ c := by
              intro c
              by_cases hc_pos : 0 < w s₀ c
              · simp [hc_pos]; ring
              · have hc0 : w s₀ c = 0 := le_antisymm (le_of_not_gt hc_pos) (hw0 s₀ c)
                simp [hc0]
            simp_rw [hterm, Finset.sum_sub_distrib, hw1 s₀]
            linarith [hexp]
          exact le_trans hsub (le_trans hmark (div_le_div_of_nonneg_right hexp_le (by linarith)))
      | succ k' =>
          have h1k : 1 ≤ k' + 1 := by omega
          obtain ⟨_, hexp_0⟩ := hstep 0 (by omega) Fin.elim0 (by simp [trajWeight])
          have hrun0 : runSeqStep step s₀ Fin.elim0 = s₀ := rfl
          obtain ⟨hge1_0, _⟩ := hstep 0 (by omega) Fin.elim0 (by simp [trajWeight])
          rw [hrun0] at hge1_0 hexp_0
          let consEquiv : C × (Fin (k' + 1) → C) ≃ (Fin (k' + 2) → C) :=
            { toFun := fun p => Fin.cons p.1 p.2
              invFun := fun ω => (ω 0, Fin.tail ω)
              left_inv := fun ⟨c, ω⟩ => Prod.ext rfl (by funext j; simp)
              right_inv := fun ω => by funext j; refine Fin.cases rfl (fun _ => rfl) j }
          unfold trajProb
          rw [Finset.sum_filter]
          simp only [Nat.add_sub_cancel]
          have hsum_eq :
              (∑ ω : Fin (k' + 2) → C,
                if t ^ (2 ^ (k' + 1)) ≤ val (runSeqStep step s₀ ω) then
                  trajWeight step w s₀ ω else 0) =
              ∑ c₀ : C, w s₀ c₀ *
                ∑ ω : Fin (k' + 1) → C,
                  if t ^ (2 ^ (k' + 1)) ≤ val (runSeqStep step (step s₀ c₀) ω) then
                    trajWeight step w (step s₀ c₀) ω else 0 := by
            rw [← Equiv.sum_comp consEquiv, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun c₀ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ω _ => ?_
            simp only [consEquiv, Equiv.coe_fn_mk, runSeqStep_cons, trajWeight_cons]
            split_ifs <;> ring
          rw [hsum_eq]
          have hterm_le : ∀ c₀ : C,
              w s₀ c₀ * (∑ ω : Fin (k' + 1) → C,
                if t ^ (2 ^ (k' + 1)) ≤ val (runSeqStep step (step s₀ c₀) ω) then
                  trajWeight step w (step s₀ c₀) ω else 0) ≤
              w s₀ c₀ * (if 0 < w s₀ c₀ then (val (step s₀ c₀) - 1) / (t - 1) else 0) := by
            intro c₀
            by_cases hc₀ : 0 < w s₀ c₀
            · refine mul_le_mul_of_nonneg_left ?_ (hw0 s₀ c₀)
              simp only [hc₀, ↓reduceIte]
              have hval1 : 1 ≤ val (step s₀ c₀) := hge1_0 c₀ hc₀
              have htail_step : ∀ (j : ℕ), j < k' + 1 → ∀ (pref : Fin j → C),
                  0 < trajWeight step w (step s₀ c₀) pref →
                  let s := runSeqStep step (step s₀ c₀) pref
                  (∀ c, 0 < w s c → 1 ≤ val (step s c)) ∧
                  ∑ c : C, w s c * val (step s c) ≤ (val s) ^ 2 := by
                intro j hj pref hpos
                have hpos_full : 0 < trajWeight step w s₀ (Fin.cons c₀ pref) := by
                  rw [trajWeight_cons]; exact mul_pos hc₀ hpos
                have hs_full := hstep (j + 1) (by omega) (Fin.cons c₀ pref) hpos_full
                simpa [runSeqStep_cons] using hs_full
              have hih := ih h1k (step s₀ c₀) (t := t ^ 2) (by nlinarith) hval1 htail_step
              have hpow_eq : (t ^ 2) ^ (2 ^ ((k' + 1) - 1)) = t ^ (2 ^ (k' + 1)) := by
                rw [← pow_mul]; congr 1; simp only [Nat.add_sub_cancel]; rw [pow_succ']
              rw [hpow_eq] at hih
              unfold trajProb at hih
              rw [Finset.sum_filter] at hih
              have htot_one :
                  (∑ ω : Fin (k' + 1) → C,
                    if t ^ (2 ^ (k' + 1)) ≤ val (runSeqStep step (step s₀ c₀) ω) then
                      trajWeight step w (step s₀ c₀) ω else 0) ≤ 1 := by
                have hle_sum :
                    (∑ ω : Fin (k' + 1) → C,
                      if t ^ (2 ^ (k' + 1)) ≤ val (runSeqStep step (step s₀ c₀) ω) then
                        trajWeight step w (step s₀ c₀) ω else 0) ≤
                    ∑ ω : Fin (k' + 1) → C, trajWeight step w (step s₀ c₀) ω :=
                  Finset.sum_le_sum fun ω _ => by
                    split_ifs
                    · exact le_rfl
                    · exact trajWeight_nonneg step w hw0 (step s₀ c₀) ω
                have hall1 : ∀ (m : ℕ) (s : S),
                    ∑ ω : Fin m → C, trajWeight step w s ω = 1 := by
                  intro m
                  induction m with
                  | zero => intro s; simp [trajWeight]
                  | succ m ihm =>
                      intro s
                      rw [← Equiv.sum_comp (snocEquiv m C).symm, Fintype.sum_prod_type]
                      have hs_fac : ∀ pref : Fin m → C,
                          ∑ c : C, trajWeight step w s ((snocEquiv m C).symm (pref, c)) =
                            trajWeight step w s pref := by
                        intro pref
                        have hf : ∀ c : C,
                            trajWeight step w s ((snocEquiv m C).symm (pref, c)) =
                              trajWeight step w s pref * w (runSeqStep step s pref) c := by
                          intro c
                          have hpref : (fun j : Fin m =>
                              (snocEquiv m C).symm (pref, c) j.castSucc) = pref := by
                            funext j; simp [snocEquiv]
                          have hlast : (snocEquiv m C).symm (pref, c) (Fin.last m) = c := by
                            simp [snocEquiv]
                          simp [trajWeight, hpref, hlast]
                        simp_rw [hf, ← Finset.mul_sum, hw1, mul_one]
                      simp_rw [hs_fac]
                      exact ihm s
                exact le_trans hle_sum (le_of_eq (hall1 (k' + 1) (step s₀ c₀)))
              exact le_trans (le_min htot_one hih) (claim2_linear_upper_bound hval1 ht)
            · have hc0_eq : w s₀ c₀ = 0 := le_antisymm (le_of_not_gt hc₀) (hw0 s₀ c₀)
              simp [hc0_eq]
          have hsum_le :
              ∑ c₀ : C, w s₀ c₀ * (if 0 < w s₀ c₀ then (val (step s₀ c₀) - 1) / (t - 1) else 0) ≤
                ((val s₀) ^ 2 - 1) / (t - 1) := by
            have hfac :
                ∑ c₀ : C, w s₀ c₀ *
                  (if 0 < w s₀ c₀ then (val (step s₀ c₀) - 1) / (t - 1) else 0) =
                (∑ c₀ : C, (w s₀ c₀ * val (step s₀ c₀) - w s₀ c₀)) / (t - 1) := by
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun c₀ _ => ?_
              by_cases hc₀ : 0 < w s₀ c₀
              · simp [hc₀]; ring
              · have hc0_eq : w s₀ c₀ = 0 := le_antisymm (le_of_not_gt hc₀) (hw0 s₀ c₀)
                simp [hc0_eq]
            rw [hfac, Finset.sum_sub_distrib, hw1 s₀]
            exact div_le_div_of_nonneg_right (by linarith [hexp_0]) (by linarith)
          exact le_trans (Finset.sum_le_sum fun c₀ _ => hterm_le c₀) hsum_le

/-- **Remark 1 (`jkz25_remark1_lemma5_tight`):**
For any `1 ≤ X₀`, `t > X₀^2`, and `k ≥ 1`, the tight 2-outcome Markov chain (`X₁ = t` with
probability `(X₀^2 - 1)/(t - 1)` and `X₁ = 1` otherwise, then `X_{i+1} = X_i^2`) satisfies
all hypotheses of `Lemma 5` and achieves exact equality `Pr[X_k ≥ t^{2^{k-1}}] = (X₀^2 - 1)/(t - 1)`. -/
theorem jkz25_remark1_lemma5_tight {X₀ t : ℝ} (hX0 : 1 ≤ X₀) (ht : X₀ ^ 2 < t) (k : ℕ)
    (hk : 1 ≤ k) :
    let step : (ℕ × ℝ) → Bool → (ℕ × ℝ) := fun s b =>
      if s.1 = 0 then (1, if b then t else 1) else (s.1 + 1, s.2 ^ 2)
    let p : ℝ := (X₀ ^ 2 - 1) / (t - 1)
    let w : (ℕ × ℝ) → Bool → ℝ := fun s b =>
      if s.1 = 0 then (if b then p else 1 - p) else (if b then 1 else 0)
    (∀ s b, 0 ≤ w s b) ∧ (∀ s, ∑ b : Bool, w s b = 1) ∧
    (∑ b : Bool, w (0, X₀) b * (step (0, X₀) b).2 = X₀ ^ 2) ∧
    trajProb step w k (0, X₀) (fun ω => t ^ (2 ^ (k - 1)) ≤ (runSeqStep step (0, X₀) ω).2) = p := by
  intro step p w
  have ht1 : 1 < t := lt_of_le_of_lt (by nlinarith) ht
  have hp0 : 0 ≤ p := div_nonneg (by nlinarith) (by linarith)
  have hp1 : p ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hw0 : ∀ s b, 0 ≤ w s b := by
    intro s b; dsimp only [w]
    split_ifs <;> linarith
  have hw1 : ∀ s, ∑ b : Bool, w s b = 1 := by
    intro s; dsimp only [w]
    rw [Fintype.sum_bool]
    by_cases hs : s.1 = 0 <;> simp [hs]
  have hexp0 : ∑ b : Bool, w (0, X₀) b * (step (0, X₀) b).2 = X₀ ^ 2 := by
    rw [Fintype.sum_bool]
    dsimp only [w, step, p]
    simp only [↓reduceIte, Bool.false_eq_true]
    have ht_ne : t - 1 ≠ 0 := by linarith
    field_simp [ht_ne]
    ring
  have hstep_ne : ∀ (s : ℕ × ℝ) (b : Bool), s.1 ≠ 0 → step s b = (s.1 + 1, s.2 ^ 2) := by
    intro s b h; dsimp only [step]; simp [h]
  have htraj : ∀ (m : ℕ) (ω : Fin (m + 1) → Bool),
      (ω 0 = true → (runSeqStep step (0, X₀) ω).1 = m + 1 ∧
        (runSeqStep step (0, X₀) ω).2 = t ^ (2 ^ m)) ∧
      (ω 0 = false → (runSeqStep step (0, X₀) ω).1 = m + 1 ∧
        (runSeqStep step (0, X₀) ω).2 = 1) := by
    intro m
    induction m with
    | zero =>
        intro ω
        have h0 : runSeqStep step (0, X₀) ω = step (0, X₀) (ω 0) := by
          simp [runSeqStep]
        rw [h0]
        constructor <;> intro h <;> simp [step, h]
    | succ m ih =>
        intro ω
        let pref : Fin (m + 1) → Bool := fun j => ω j.castSucc
        obtain ⟨ihT, ihF⟩ := ih pref
        have hp0 : pref 0 = ω 0 := rfl
        constructor
        · intro hT
          obtain ⟨h1, h2⟩ := ihT (hp0.trans hT)
          have hst : runSeqStep step (0, X₀) ω = step (runSeqStep step (0, X₀) pref) (ω (Fin.last (m + 1))) :=
            rfl
          rw [hst, hstep_ne _ _ (by omega), h1, h2, ← pow_mul, pow_succ]
          exact ⟨rfl, rfl⟩
        · intro hF
          obtain ⟨h1, h2⟩ := ihF (hp0.trans hF)
          have hst : runSeqStep step (0, X₀) ω = step (runSeqStep step (0, X₀) pref) (ω (Fin.last (m + 1))) :=
            rfl
          rw [hst, hstep_ne _ _ (by omega), h1, h2, one_pow]
          exact ⟨rfl, rfl⟩
  have hprob : trajProb step w k (0, X₀)
      (fun ω => t ^ (2 ^ (k - 1)) ≤ (runSeqStep step (0, X₀) ω).2) = p := by
    cases k with
    | zero => omega
    | succ m =>
        simp only [Nat.succ_sub_succ_eq_sub, tsub_zero]
        have hlt_pow : 1 < t ^ (2 ^ m) := one_lt_pow₀ ht1 (pow_ne_zero m (by decide))
        have hfilt : (Finset.univ.filter fun ω : Fin (m + 1) → Bool =>
            t ^ (2 ^ m) ≤ (runSeqStep step (0, X₀) ω).2) =
            Finset.univ.filter fun ω : Fin (m + 1) → Bool => ω 0 = true := by
          ext ω
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          cases h0 : ω 0
          · have hfalse := (htraj m ω).2 h0
            rw [hfalse.2]
            exact ⟨fun h => absurd h (not_le_of_gt hlt_pow), fun h => by cases h⟩
          · have htrue := (htraj m ω).1 h0
            rw [htrue.2]
            exact ⟨fun _ => rfl, fun _ => le_rfl⟩
        unfold trajProb
        rw [hfilt]
        have hsum_all : ∀ (r : ℕ) (ω₀ : ℕ × ℝ), ω₀.1 ≠ 0 →
            ∑ ω : Fin r → Bool, trajWeight step w ω₀ ω = 1 := by
          intro r
          induction r with
          | zero => intro ω₀ _; simp [trajWeight]
          | succ r ihr =>
              intro ω₀ hne
              rw [← Equiv.sum_comp (snocEquiv r Bool).symm, Fintype.sum_prod_type]
              have hfac : ∀ pref : Fin r → Bool,
                  ∑ b : Bool, trajWeight step w ω₀ ((snocEquiv r Bool).symm (pref, b)) =
                    trajWeight step w ω₀ pref := by
                intro pref
                have hf : ∀ b : Bool,
                    trajWeight step w ω₀ ((snocEquiv r Bool).symm (pref, b)) =
                      trajWeight step w ω₀ pref * w (runSeqStep step ω₀ pref) b := by
                  intro b
                  have hp : (fun j : Fin r => (snocEquiv r Bool).symm (pref, b) j.castSucc) = pref := by
                    funext j; simp [snocEquiv]
                  have hl : (snocEquiv r Bool).symm (pref, b) (Fin.last r) = b := by simp [snocEquiv]
                  simp [trajWeight, hp, hl]
                simp_rw [hf, ← Finset.mul_sum, hw1, mul_one]
              simp_rw [hfac]
              exact ihr ω₀ hne
        have hbij :
            ∑ ω ∈ (Finset.univ.filter fun ω : Fin (m + 1) → Bool => ω 0 = true),
              trajWeight step w (0, X₀) ω =
            p * ∑ ω : Fin m → Bool, trajWeight step w (step (0, X₀) true) ω := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun ω _ => Fin.tail ω) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro ω₁ h₁ ω₂ h₂ heq
            funext j
            refine Fin.cases ?_ (fun i => congrFun heq i) j
            exact (Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm
          · intro ω' _
            refine ⟨Fin.cons true ω', Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
              by funext j; simp⟩
          · intro ω hω
            have h0 : ω 0 = true := (Finset.mem_filter.mp hω).2
            have hcons : ω = Fin.cons true (Fin.tail ω) := by
              funext j; refine Fin.cases h0 (fun _ => rfl) j
            conv_lhs => rw [hcons, trajWeight_cons]
            dsimp only [w]
            simp
        rw [hbij, hsum_all m (step (0, X₀) true) (by simp [step]), mul_one]
  exact ⟨hw0, hw1, hexp0, hprob⟩

/-- **`[JKZ25-E1]` Concrete `ℓ = 1` (`n = 2`) Division-by-Zero & Sign-Inversion Witness
(`jkz25_e1_ell_one_div_zero_witness`):**
At `ℓ = 1, n = 2`, both `log₂(log₂ 2) = 0` (making `16 * log₂ 2 / log₂(log₂ 2) = 0` by Lean's
division convention, strictly smaller than `maxLoad Finset.univ id = 1`) and `ln(ln 2) < 0`
(making `2 * ln 2 / ln(ln 2) < 0 < 1 = maxLoad`), establishing why `ℓ ≥ 2` (`n ≥ 4`) is
required in `Theorem 1 / Theorem 6 / Theorem 7`. -/
theorem jkz25_e1_ell_one_div_zero_witness :
    let n : ℕ := 2
    Real.logb 2 (Real.logb 2 (n : ℝ)) = 0 ∧
    Real.log (Real.log (n : ℝ)) < 0 ∧
    (let S : Finset (Cube 1) := Finset.univ
     let h : SurjF2LinearMap 1 1 := ⟨projF2Map le_rfl, projF2Map_surj le_rfl⟩
     S.card = n ∧
     maxLoad S h.1 = 1 ∧
     16 * Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ)) < (maxLoad S h.1 : ℝ) ∧
     2 * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) < (maxLoad S h.1 : ℝ)) := by
  have hlog2_b : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one (by norm_num)
  have hlog2_1 : Real.logb 2 (1 : ℝ) = 0 := Real.logb_one
  have hln2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hln2_lt1 : Real.log (2 : ℝ) < 1 := by linarith [Real.log_two_lt_d9]
  have hlnln2_neg : Real.log (Real.log (2 : ℝ)) < 0 := Real.log_neg hln2_pos hln2_lt1
  let S : Finset (Cube 1) := Finset.univ
  let h : SurjF2LinearMap 1 1 := ⟨projF2Map le_rfl, projF2Map_surj le_rfl⟩
  have hS_card : S.card = 2 := by rw [Finset.card_univ, card_cube]; decide
  have hmax : maxLoad S h.1 = 1 := by
    have hev : ∀ x : Cube 1, evalF2 h.1 x = x := by
      intro x; funext j; have hj : j = 0 := Fin.eq_zero j; subst hj
      dsimp only [h]
      simp [evalF2, evalLinearHash, cubeDot, projF2Map]
    have h1 : ∀ y : Cube 1, (S.filter fun x => evalF2 h.1 x = y).card = 1 := by
      intro y
      have heq : (S.filter fun x => evalF2 h.1 x = y) = {y} := by
        ext x; simp [S, hev, eq_comm]
      rw [heq, Finset.card_singleton]
    unfold maxLoad
    simp_rw [h1]
    exact Finset.sup_const Finset.univ_nonempty 1
  refine ⟨by norm_num [hlog2_b, hlog2_1], hlnln2_neg, hS_card, hmax, ?_, ?_⟩
  · rw [hmax]; norm_num [hlog2_b, hlog2_1]
  · rw [hmax]
    have hneg : 2 * Real.log (2 : ℝ) / Real.log (Real.log (2 : ℝ)) < 0 :=
      div_neg_of_pos_of_neg (by linarith) hlnln2_neg
    linarith

/-- **Repaired Theorem 7 (`jkz25_theorem7_warmup_linear_tail`, `[JKZ25-E1]`):**
For `ℓ ≥ 2`, `u ≥ ℓ + Nat.clog 2 ℓ`, `n := 2 ^ ℓ`, `|S| = n`, and any `r > 1`,
`Pr_{h ∼ Surj}[M(S, h) ≥ r * log₂ n / log₂(log₂ n)] ≤ (3 * log₂ e) / (2 * (r - 1))`. -/
theorem jkz25_theorem7_warmup_linear_tail {u ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (hu : ℓ + Nat.clog 2 ℓ ≤ u) (S : Finset (Cube u)) (hS : S.card = 2 ^ ℓ)
    {r : ℝ} (hr : 1 < r) :
    let _instS : Nonempty (SurjF2LinearMap u ℓ) := surjF2LinearMap_nonempty (by omega)
    let nR : ℝ := ((2 ^ ℓ : ℕ) : ℝ)
    probEvent (unifProbDist (SurjF2LinearMap u ℓ))
      (fun h => r * Real.logb 2 nR / Real.logb 2 (Real.logb 2 nR) ≤ (maxLoad S h.1 : ℝ)) ≤
      3 * Real.logb 2 (Real.exp 1) / (2 * (r - 1)) := by
  classical
  let _instS : Nonempty (SurjF2LinearMap u ℓ) := surjF2LinearMap_nonempty (by omega)
  let k : ℕ := u - ℓ
  have hℓu : ℓ ≤ u := by omega
  have hclog_pos : 1 ≤ Nat.clog 2 ℓ := by
    have h1 : 1 < ℓ := by omega
    exact Nat.clog_pos (by decide) h1
  have hk_pos : 1 ≤ k := by omega
  have hk_pow : ℓ ≤ 2 ^ k := by
    have h1 : ℓ ≤ 2 ^ Nat.clog 2 ℓ := Nat.le_pow_clog (by decide) ℓ
    exact le_trans h1 (Nat.pow_le_pow_right (by decide) (by omega))
  have hℓR_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have hℓ_ge2R : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hlog2n : Real.logb 2 ((2 ^ ℓ : ℕ) : ℝ) = (ℓ : ℝ) := by
    push_cast
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have hlog2ℓ_pos : 0 < Real.logb 2 (ℓ : ℝ) := by
    have h1 : Real.logb 2 (2 : ℝ) ≤ Real.logb 2 (ℓ : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (by norm_num) hℓ_ge2R
    rw [Real.logb_self_eq_one (by norm_num)] at h1
    linarith
  let b : ℝ := (ℓ : ℝ)
  have hb_ge1 : 1 ≤ b := by linarith
  have h0_eq : potential S b (subspaceInit u).vecs ≤ 1 + (ℓ : ℝ) / (2 ^ k : ℝ) := by
    change potential S b (Fin.elim0 : Fin 0 → Cube u) ≤ 1 + (ℓ : ℝ) / (2 ^ k : ℝ)
    rw [potential_zero_eq, hS]
    have h2u : (2 : ℝ) ^ u = (2 : ℝ) ^ ℓ * (2 : ℝ) ^ k := by
      rw [← pow_add, Nat.add_sub_cancel' hℓu]
    push_cast
    rw [h2u]
    have h2ℓ_ne : (2 : ℝ) ^ ℓ ≠ 0 := by positivity
    have h2k_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
    have hsimp : 1 - (2 : ℝ) ^ ℓ / ((2 : ℝ) ^ ℓ * (2 : ℝ) ^ k) +
        (2 : ℝ) ^ ℓ * (ℓ : ℝ) / ((2 : ℝ) ^ ℓ * (2 : ℝ) ^ k) =
        1 + ((ℓ : ℝ) - 1) / (2 ^ k : ℝ) := by
      field_simp [h2ℓ_ne, h2k_ne]; ring
    rw [hsimp]
    linarith [div_le_div_of_nonneg_right (show (ℓ : ℝ) - 1 ≤ (ℓ : ℝ) by linarith)
      (show (0 : ℝ) ≤ (2 ^ k : ℝ) by positivity)]
  have h0_ge1 : 1 ≤ potential S b (subspaceInit u).vecs :=
    one_le_potential_of_one_le S hb_ge1 _
  have hX0_sq : (potential S b (subspaceInit u).vecs) ^ 2 ≤
      1 + 3 * (ℓ : ℝ) / (2 ^ k : ℝ) := by
    let d : ℝ := (ℓ : ℝ) / (2 ^ k : ℝ)
    have hd1 : d ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hk_pow)
    have hd0 : 0 ≤ d := div_nonneg hℓR_pos.le (by positivity)
    have hsq : (potential S b (subspaceInit u).vecs) ^ 2 ≤ (1 + d) ^ 2 :=
      pow_le_pow_left₀ (by linarith) h0_eq 2
    have hsq2 : (1 + d) ^ 2 ≤ 1 + 3 * d := by nlinarith
    calc (potential S b (subspaceInit u).vecs) ^ 2 ≤ 1 + 3 * d := hsq.trans hsq2
      _ = 1 + 3 * (ℓ : ℝ) / (2 ^ k : ℝ) := by dsimp only [d]; ring
  let t : ℝ := ((2 ^ ℓ : ℕ) : ℝ) ^ ((r - 1) / (2 ^ (k - 1) : ℝ))
  have ht_gt1 : 1 < t := by
    have hn_gt1 : (1 : ℝ) < ((2 ^ ℓ : ℕ) : ℝ) := by
      exact_mod_cast lt_of_lt_of_le (by decide : 1 < 4)
        (Nat.pow_le_pow_right (by decide : 0 < 2) hℓ)
    have hexp_pos : 0 < (r - 1) / (2 ^ (k - 1) : ℝ) := div_pos (by linarith) (by positivity)
    exact Real.one_lt_rpow hn_gt1 hexp_pos
  have ht_pow : t ^ (2 ^ (k - 1)) = ((2 ^ ℓ : ℕ) : ℝ) ^ (r - 1) := by
    dsimp only [t]
    rw [← Real.rpow_natCast (((2 ^ ℓ : ℕ) : ℝ) ^ ((r - 1) / (2 ^ (k - 1) : ℝ))),
      ← Real.rpow_mul (by positivity)]
    congr 1
    have hne : (2 : ℝ) ^ (k - 1) ≠ 0 := by positivity
    push_cast
    field_simp [hne]
  have hev_sub :
      probEvent (unifProbDist (SurjF2LinearMap u ℓ))
        (fun h => r * Real.logb 2 ((2 ^ ℓ : ℕ) : ℝ) /
          Real.logb 2 (Real.logb 2 ((2 ^ ℓ : ℕ) : ℝ)) ≤ (maxLoad S h.1 : ℝ)) ≤
      trajProb (subspaceStep u) (subspaceWeight u) k (subspaceInit u)
        (fun ω => t ^ (2 ^ (k - 1)) ≤
          potential S b (runSeqStep (subspaceStep u) (subspaceInit u) ω).vecs) := by
    have hsurj_mono :
        probEvent (unifProbDist (SurjF2LinearMap u ℓ))
          (fun h => r * Real.logb 2 ((2 ^ ℓ : ℕ) : ℝ) /
            Real.logb 2 (Real.logb 2 ((2 ^ ℓ : ℕ) : ℝ)) ≤ (maxLoad S h.1 : ℝ)) ≤
        probEvent (unifProbDist (SurjF2LinearMap u ℓ))
          (fun h => ∃ x : Cube u, ((2 ^ ℓ : ℕ) : ℝ) ^ (r - 1) ≤
            (ℓ : ℝ) ^ (S.filter fun z => x + z ∈ kerFinset h.1).card / ((2 ^ ℓ : ℕ) : ℝ)) := by
      refine probEvent_mono _ fun h hh => ?_
      rw [hlog2n] at hh
      have hS_ne : S.Nonempty := Finset.card_pos.mp (by rw [hS]; positivity)
      obtain ⟨y, hy⟩ := exists_bin_eq_maxLoad S h.1 hS_ne
      obtain ⟨x, hx⟩ := h.2 y
      refine ⟨x, ?_⟩
      have hfilt : (S.filter fun z => x + z ∈ kerFinset h.1).card = maxLoad S h.1 := by
        rw [← hy]
        congr 1; ext z
        simp only [Finset.mem_filter, kerFinset, Finset.mem_univ, true_and]
        rw [← evalF2_eq_iff_add_ker, hx, eq_comm]
      rw [hfilt]
      have hpow_le : (2 : ℝ) ^ (r * (ℓ : ℝ)) ≤ (ℓ : ℝ) ^ (maxLoad S h.1) := by
        have h2_eq : (2 : ℝ) ^ (r * (ℓ : ℝ)) =
            (ℓ : ℝ) ^ (r * (ℓ : ℝ) / Real.logb 2 (ℓ : ℝ)) := by
          have hℓ_pow : (2 : ℝ) ^ Real.logb 2 (ℓ : ℝ) = (ℓ : ℝ) :=
            Real.rpow_logb (by norm_num) (by norm_num) hℓR_pos
          conv_rhs => lhs; rw [← hℓ_pow]
          rw [← Real.rpow_mul (by norm_num)]
          congr 1
          field_simp [hlog2ℓ_pos.ne']
        rw [h2_eq, ← Real.rpow_natCast (ℓ : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ ℓ)) hh
      have hdiv_le : (2 : ℝ) ^ (r * (ℓ : ℝ)) / (2 : ℝ) ^ ℓ ≤
          (ℓ : ℝ) ^ maxLoad S h.1 / ((2 ^ ℓ : ℕ) : ℝ) := by
        push_cast
        exact div_le_div_of_nonneg_right hpow_le (by positivity)
      have hlhs : (2 : ℝ) ^ (r * (ℓ : ℝ)) / (2 : ℝ) ^ ℓ = ((2 ^ ℓ : ℕ) : ℝ) ^ (r - 1) := by
        push_cast
        rw [← Real.rpow_natCast (2 : ℝ) ℓ, ← Real.rpow_sub (by norm_num),
          ← Real.rpow_mul (by norm_num)]
        congr 1; ring
      linarith
    have hP_eq :
        probEvent (unifProbDist (SurjF2LinearMap u ℓ))
          (fun h => ∃ x : Cube u, ((2 ^ ℓ : ℕ) : ℝ) ^ (r - 1) ≤
            (ℓ : ℝ) ^ (S.filter fun z => x + z ∈ kerFinset h.1).card / ((2 ^ ℓ : ℕ) : ℝ)) =
        ∑ ω ∈ (Finset.univ.filter fun ω : Fin k → Cube u =>
            ∃ x : Cube u, ((2 ^ ℓ : ℕ) : ℝ) ^ (r - 1) ≤
              (ℓ : ℝ) ^ (cosetLoad S (runSeqStep (subspaceStep u) (subspaceInit u) ω).vecs x) /
                ((2 ^ ℓ : ℕ) : ℝ)),
          trajWeight (subspaceStep u) (subspaceWeight u) (subspaceInit u) ω := by
      have heq := subspaceTraj_prob_eq_surjF2_prob hℓu
        (fun V => ∃ x : Cube u, ((2 ^ ℓ : ℕ) : ℝ) ^ (r - 1) ≤
          (ℓ : ℝ) ^ (S.filter fun z => x + z ∈ V).card / ((2 ^ ℓ : ℕ) : ℝ))
      have hcos : ∀ {i : ℕ} (vs : Fin i → Cube u) (x : Cube u),
          cosetLoad S vs x = (S.filter fun z => x + z ∈ spanFinset vs).card :=
        fun _ _ => rfl
      simp_rw [hcos]
      convert heq.symm
    have htraj_le :
        (∑ ω ∈ (Finset.univ.filter fun ω : Fin k → Cube u =>
            ∃ x : Cube u, ((2 ^ ℓ : ℕ) : ℝ) ^ (r - 1) ≤
              (ℓ : ℝ) ^ (cosetLoad S (runSeqStep (subspaceStep u) (subspaceInit u) ω).vecs x) /
                ((2 ^ ℓ : ℕ) : ℝ)),
          trajWeight (subspaceStep u) (subspaceWeight u) (subspaceInit u) ω) ≤
        trajProb (subspaceStep u) (subspaceWeight u) k (subspaceInit u)
          (fun ω => t ^ (2 ^ (k - 1)) ≤
            potential S b (runSeqStep (subspaceStep u) (subspaceInit u) ω).vecs) := by
      unfold trajProb
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_le_sum fun ω _ => ?_
      by_cases hpos : 0 < trajWeight (subspaceStep u) (subspaceWeight u) (subspaceInit u) ω
      · have hli := (subspace_runSeqStep_pos_weight k (Nat.sub_le u ℓ) ω).1.mp hpos
        obtain ⟨hdim, _, _⟩ := (subspace_runSeqStep_pos_weight k (Nat.sub_le u ℓ) ω).2 hli
        split_ifs with hex hpot
        · exact le_rfl
        · exfalso; apply hpot
          obtain ⟨x, hx⟩ := hex
          have hlem1x := lemma1_heavy_bin_potential_lb
            (runSeqStep (subspaceStep u) (subspaceInit u) ω).dim_le S
            (runSeqStep (subspaceStep u) (subspaceInit u) ω).indep hb_ge1 ⟨x, le_rfl⟩
          have huk : (2 ^ (u - (runSeqStep (subspaceStep u) (subspaceInit u) ω).dim) : ℝ) =
              ((2 ^ ℓ : ℕ) : ℝ) := by
            rw [hdim]; have hsub : u - k = ℓ := by omega
            rw [hsub]; push_cast; rfl
          rw [huk] at hlem1x
          rw [ht_pow]
          exact le_trans hx hlem1x
        · exact hpos.le
        · exact le_rfl
      · have hw0 : trajWeight (subspaceStep u) (subspaceWeight u) (subspaceInit u) ω = 0 :=
          le_antisymm (le_of_not_gt hpos)
            (trajWeight_nonneg _ _ (subspaceWeight_nonneg u) _ _)
        simp only [hw0, ite_self, le_refl]
    exact le_trans hsurj_mono (hP_eq ▸ htraj_le)
  have hlem5 := jkz25_lemma5_quad_tail (subspaceStep u) (subspaceWeight u)
    (fun s => potential S b s.vecs) (subspaceWeight_nonneg u) (subspaceWeight_sum_one u)
    k hk_pos (subspaceInit u) ht_gt1 h0_ge1 (fun j hj pref hpos => by
      have hju : j < u := by omega
      have hlaw := subspace_potential_step_laws S (show 0 ≤ b by linarith) j hju pref hpos
      refine ⟨fun c _ => one_le_potential_of_one_le S hb_ge1 _, hlaw.2⟩)
  have htail_bnd :
      ((potential S b (subspaceInit u).vecs) ^ 2 - 1) / (t - 1) ≤
        3 * Real.logb 2 (Real.exp 1) / (2 * (r - 1)) := by
    have hnum : (potential S b (subspaceInit u).vecs) ^ 2 - 1 ≤ 3 * (ℓ : ℝ) / (2 ^ k : ℝ) := by
      linarith [hX0_sq]
    have ht_lb : (r - 1) * (ℓ : ℝ) * Real.log 2 / (2 ^ (k - 1) : ℝ) ≤ t - 1 := by
      have hlog_n : Real.log ((2 ^ ℓ : ℕ) : ℝ) = (ℓ : ℝ) * Real.log 2 := by
        push_cast; rw [Real.log_pow]
      have harg_le : (r - 1) * (ℓ : ℝ) * Real.log 2 / (2 ^ (k - 1) : ℝ) ≤
          Real.log (((2 ^ ℓ : ℕ) : ℝ) ^ ((r - 1) / (2 ^ (k - 1) : ℝ))) := by
        rw [Real.log_rpow (by positivity), hlog_n]
        exact le_of_eq (by ring)
      have hexp := Real.add_one_le_exp
        (Real.log (((2 ^ ℓ : ℕ) : ℝ) ^ ((r - 1) / (2 ^ (k - 1) : ℝ))))
      rw [Real.exp_log (Real.rpow_pos_of_pos (by positivity) _)] at hexp
      have ht_def : t = ((2 ^ ℓ : ℕ) : ℝ) ^ ((r - 1) / (2 ^ (k - 1) : ℝ)) := rfl
      linarith [hexp, harg_le, ht_def]
    have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlb_pos : 0 < (r - 1) * (ℓ : ℝ) * Real.log 2 / (2 ^ (k - 1) : ℝ) :=
      div_pos (mul_pos (mul_pos (by linarith) hℓR_pos) hln2_pos) (by positivity)
    have hdiv_le :
        ((potential S b (subspaceInit u).vecs) ^ 2 - 1) / (t - 1) ≤
          (3 * (ℓ : ℝ) / (2 ^ k : ℝ)) /
            ((r - 1) * (ℓ : ℝ) * Real.log 2 / (2 ^ (k - 1) : ℝ)) := by
      calc ((potential S b (subspaceInit u).vecs) ^ 2 - 1) / (t - 1)
          ≤ (3 * (ℓ : ℝ) / (2 ^ k : ℝ)) / (t - 1) :=
              div_le_div_of_nonneg_right hnum (by linarith)
        _ ≤ (3 * (ℓ : ℝ) / (2 ^ k : ℝ)) /
              ((r - 1) * (ℓ : ℝ) * Real.log 2 / (2 ^ (k - 1) : ℝ)) :=
              div_le_div_of_nonneg_left (by positivity) hlb_pos ht_lb
    have h2k_eq : (2 ^ k : ℝ) = 2 * (2 ^ (k - 1) : ℝ) := by
      have hk1 : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk1, pow_succ]
      ring
    have hlog2e : Real.logb 2 (Real.exp 1) = (Real.log 2)⁻¹ := by
      rw [Real.logb, Real.log_exp, one_div]
    have halg : (3 * (ℓ : ℝ) / (2 ^ k : ℝ)) /
          ((r - 1) * (ℓ : ℝ) * Real.log 2 / (2 ^ (k - 1) : ℝ)) =
          3 * Real.logb 2 (Real.exp 1) / (2 * (r - 1)) := by
      rw [h2k_eq, hlog2e]
      have hne1 : (2 ^ (k - 1) : ℝ) ≠ 0 := by positivity
      have hne2 : (r - 1) ≠ 0 := by linarith
      field_simp [hne1, hℓR_pos.ne', hln2_pos.ne', hne2]
    exact hdiv_le.trans_eq halg
  exact le_trans hev_sub (le_trans hlem5 htail_bnd)

end WarmupBounds

end PNP.JKZ25LinearHashPotentialCore
