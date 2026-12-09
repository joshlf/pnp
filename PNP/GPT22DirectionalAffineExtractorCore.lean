/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HHLAffineSubspaceFourierCore
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit Directional Affine Extractors via Finite-Field Trace (Gryaznov–Pudlák–Talebanfard 2022)

This module formalizes the finite-field harmonic analysis and explicit directional affine extractor
construction from Sections 2 and 4 of Svyatoslav Gryaznov, Pavel Pudlák, and Navid Talebanfard
(*Linear Branching Programs and Directional Affine Extractors*, *CCC 2022*, LIPIcs Vol. 234,
Art. 4, pp. 4:1–4:16, `https://doi.org/10.4230/LIPIcs.CCC.2022.4`):

1. **Finite-Field Trace Duality (`Propositions 5 & 6`):**
   - Instantiates `GF2 k := GaloisField 2 k` (`1 ≤ k`) and proves non-degeneracy of the
     `𝔽₂`-linear trace map `Tr : GF2 k → ZMod 2` via `FiniteField.trace_to_zmod_nondegenerate`.
   - Constructs the linear isomorphism `gf2Iso k hk : (Fin k → ZMod 2) ≃ₗ[ZMod 2] GF2 k` and
     proves that every `𝔽₂`-linear Boolean form on `Assignment k` coincides uniquely with
     `x ↦ Tr(μ · ϕ(x))` (`μ ∈ GF2 k`).
2. **Affine Subspace Bias, Bent Functions, & `Lemma 13`:**
   - Defines `affBias`, `IsAffineExtractor`, `IsAffineDisperser`, directional derivatives
     `dirDeriv`, `IsDirectionalAffineExtractor`, and `IsDirectionalAffineDisperser` over
     `PNP.HHLAffineSubspaceFourierCore.LinearSubspace`.
   - Defines `IsBentFunction` via uniform Fourier coefficient magnitude, proves via Parseval that
     every bent function on `2 * m` variables has `|f̂(S)| = 2 ^ (-m)`, and proves **Lemma 13**
     (`gpt22_lemma13_bent_is_affine_extractor`): every bent function on `2 * m` variables is an
     affine extractor for dimension `m + c` with bias at most `2 ^ (-c)`.
3. **Quadratic Trace Bentness (`Lemma 14` with Exact Sign Repair):**
   - Defines `quadTraceFn k hk a₀ a₁ a₂ a₃ : Assignment (2 * k) → Bool` (`Tr(a₀ xy + a₁ x + a₂ y + a₃)`).
   - Computes every unnormalized Walsh–Hadamard coefficient explicitly as
     `(-1)^{Tr(b₃)} · 2^k` (repairing the missing `ĝ(0)` sign factor in the printed proof of
     Lemma 14, and witnessing `unnormHat(0) = -2^k` when `Tr(a₃) = 1`, `a₁ = a₂ = 0`), proving
     bentness and **Lemma 14** (`gpt22_lemma14_quad_trace_extractor`) for `a₀ ≠ 0`.
4. **Explicit Cubic Trace Directional Affine Extractor (`Theorem 15`):**
   - Defines `cubicTraceDAE k hk : Assignment (3 * k) → Bool` by `f(x, y, z) = Tr(ϕ(x) ϕ(y) ϕ(z))`.
   - Proves **Theorem 15** (`gpt22_thm15_cubic_trace_dae`): for every `k ≥ 1` and `c : Nat`,
     `cubicTraceDAE k hk` is a `(2 * k + c, 2 ^ (-c))`-directional affine extractor (and therefore a
     `(2 * k + 1)`-directional affine disperser), handling all three coordinate-block cases
     uniformly via `Fin 3` block-permutation invariance and Rank–Nullity on `z`-fibers `S_{z₀}`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.GPT22DirectionalAffineExtractorCore

open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.XORCommFourierSparsityCore
  (vecZero vecUnit vecXor vecZMod zmodToVec vecZModEquiv vecZMod_zero vecZMod_xor
    vecZMod_injective vecXor_comm vecXor_assoc vecXor_self vecXor_zero_left vecXor_zero_right
    vecXor_cancel_right vecXor_cancel_left vecXor_eq_zero_iff sum_xor_shift
    f2Dot f2Dot_comm f2Dot_zero_left f2Dot_zero_right f2Dot_xor_left f2Dot_xor_right
    f2Dot_unit_left f2Dot_unit_right walshSignF walshSignF_xor walshSignF_mul_self
    walshCharF walshCharF_comm walshCharF_zero_left walshCharF_zero_right
    walshCharF_mul_left walshCharF_mul_right walshCharF_mul_self card_assignment
    fourierCoeff unnormHat two_pow_mul_fourierCoeff fourierCoeff_add fourierCoeff_smul
    boolSign parseval_boolSign)
open PNP.HHLAffineSubspaceFourierCore
  (LinearSubspace subspaceDim subspaceCodim orthComp mem_orthComp subspaceDim_add_subspaceCodim
    subspaceDim_orthComp subspaceDim_add_orthComp orthComp_orthComp card_linearSubspace
    card_orthComp subspaceEmbed vecZMod_subspaceEmbed_mem subspaceEmbed_zero
    subspaceEmbed_xor subspaceEmbed_injective mem_subspace_iff_exists_subspaceEmbed
    restrictFn fourierCoeff_restrictFn_zero)

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ## Section 1: Finite-Field `GF(2^k)` Trace Duality (`Propositions 5 & 6`) -/

/-- The finite field `𝔽_{2^k}` realized as `GaloisField 2 k`. -/
abbrev GF2 (k : Nat) : Type := GaloisField 2 k

private theorem ringChar_gf2 (k : Nat) : ringChar (GF2 k) = 2 :=
  ringChar.eq_iff.mpr (inferInstance : CharP (GF2 k) 2)

private theorem two_eq_zero_gf2 (k : Nat) : (2 : GF2 k) = 0 := by
  have h := CharP.cast_eq_zero (GF2 k) 2
  simpa using h

private theorem add_self_gf2 {k : Nat} (x : GF2 k) : x + x = 0 := by
  rw [← two_mul, two_eq_zero_gf2 k, zero_mul]

private theorem neg_eq_self_gf2 {k : Nat} (x : GF2 k) : -x = x := by
  rw [neg_eq_iff_add_eq_zero]
  exact add_self_gf2 x

private theorem sub_eq_add_gf2 {k : Nat} (x y : GF2 k) : x - y = x + y := by
  rw [sub_eq_add_neg, neg_eq_self_gf2]

/-- The `𝔽₂`-linear field trace map `Tr : GF2 k →ₗ[ZMod 2] ZMod 2`. -/
noncomputable def gf2Trace (k : Nat) : GF2 k →ₗ[ZMod 2] ZMod 2 :=
  Algebra.trace (ZMod 2) (GF2 k)

private theorem trace_nondeg_aux (k : Nat) :
    ∀ {p : Nat} [Algebra (ZMod p) (GF2 k)], p = ringChar (GF2 k) →
      ∀ {a : GF2 k}, a ≠ 0 → ∃ b : GF2 k, Algebra.trace (ZMod p) (GF2 k) (a * b) ≠ 0 := by
  intro p _ hp a ha
  subst hp
  exact FiniteField.trace_to_zmod_nondegenerate (GF2 k) ha

/-- **Nondegeneracy of `gf2Trace` (`Proposition 5` helper):**
for every nonzero `a : GF2 k`, there exists `b : GF2 k` with `Tr(a · b) ≠ 0`. -/
theorem gf2Trace_nondegenerate {k : Nat} {a : GF2 k} (ha : a ≠ 0) :
    ∃ b : GF2 k, gf2Trace k (a * b) ≠ 0 :=
  trace_nondeg_aux k (ringChar_gf2 k).symm ha

/-- Boolean-valued trace map `traceBool k x = decide (Tr(x) = 1)`. -/
noncomputable def traceBool (k : Nat) (x : GF2 k) : Bool :=
  decide (gf2Trace k x = 1)

private theorem zmod2_eq_one_or_zero (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem traceBool_zero (k : Nat) : traceBool k 0 = false := by
  dsimp only [traceBool, gf2Trace]
  simp

private theorem traceBool_add {k : Nat} (x y : GF2 k) :
    traceBool k (x + y) = xor (traceBool k x) (traceBool k y) := by
  dsimp only [traceBool]
  rw [map_add]
  rcases zmod2_eq_one_or_zero (gf2Trace k x) with hx | hx <;>
    rcases zmod2_eq_one_or_zero (gf2Trace k y) with hy | hy <;>
    simp [hx, hy]

private theorem traceBool_eq_true_iff {k : Nat} (x : GF2 k) :
    traceBool k x = true ↔ gf2Trace k x = 1 := by
  simp [traceBool]

private theorem traceBool_eq_false_iff {k : Nat} (x : GF2 k) :
    traceBool k x = false ↔ gf2Trace k x = 0 := by
  dsimp only [traceBool]
  rcases zmod2_eq_one_or_zero (gf2Trace k x) with h | h <;> simp [h]

/-- Canonical `𝔽₂`-linear isomorphism `(Fin k → ZMod 2) ≃ₗ[ZMod 2] GF2 k` for `1 ≤ k`. -/
noncomputable def gf2Iso (k : Nat) (hk : 1 ≤ k) : (Fin k → ZMod 2) ≃ₗ[ZMod 2] GF2 k :=
  LinearEquiv.ofFinrankEq (Fin k → ZMod 2) (GF2 k)
    (by rw [Module.finrank_fin_fun, GaloisField.finrank 2 (by omega)])

/-- Bijection between Boolean vectors `Assignment k` and finite-field elements `GF2 k`. -/
noncomputable def vecToGF2 (k : Nat) (hk : 1 ≤ k) (x : Assignment k) : GF2 k :=
  gf2Iso k hk (vecZMod x)

/-- Inverse bijection `GF2 k → Assignment k` matching `vecToGF2 k hk`. -/
noncomputable def gf2ToVec (k : Nat) (hk : 1 ≤ k) (u : GF2 k) : Assignment k :=
  zmodToVec ((gf2Iso k hk).symm u)

/-- Exact equivalence `Assignment k ≃ GF2 k` induced by `gf2Iso k hk`. -/
noncomputable def assignmentGF2Equiv (k : Nat) (hk : 1 ≤ k) : Assignment k ≃ GF2 k where
  toFun := vecToGF2 k hk
  invFun := gf2ToVec k hk
  left_inv x := by
    dsimp only [vecToGF2, gf2ToVec]
    rw [LinearEquiv.symm_apply_apply]
    exact (vecZModEquiv k).left_inv x
  right_inv u := by
    dsimp only [vecToGF2, gf2ToVec]
    have hr : vecZMod (zmodToVec ((gf2Iso k hk).symm u)) = (gf2Iso k hk).symm u :=
      (vecZModEquiv k).right_inv ((gf2Iso k hk).symm u)
    rw [hr]
    exact (gf2Iso k hk).apply_symm_apply u

/-- `vecToGF2 k hk` maps the zero vector to `0 : GF2 k`. -/
@[simp] theorem vecToGF2_zero (k : Nat) (hk : 1 ≤ k) :
    vecToGF2 k hk (vecZero k) = 0 := by
  dsimp only [vecToGF2]
  rw [vecZMod_zero, map_zero]

/-- `vecToGF2 k hk` is `vecXor`-additive into `GF2 k`. -/
theorem vecToGF2_xor (k : Nat) (hk : 1 ≤ k) (x y : Assignment k) :
    vecToGF2 k hk (vecXor x y) = vecToGF2 k hk x + vecToGF2 k hk y := by
  dsimp only [vecToGF2]
  rw [vecZMod_xor, map_add]

/-- `vecToGF2 k hk` is bijective. -/
theorem vecToGF2_bijective (k : Nat) (hk : 1 ≤ k) :
    Function.Bijective (vecToGF2 k hk) :=
  (assignmentGF2Equiv k hk).bijective

private noncomputable def traceDualVec (k : Nat) (hk : 1 ≤ k) (μ : GF2 k) : Assignment k :=
  fun i => traceBool k (μ * vecToGF2 k hk (vecUnit k i))

private theorem dot_traceDualVec (k : Nat) (hk : 1 ≤ k) (μ : GF2 k) (x : Assignment k) :
    f2Dot (traceDualVec k hk μ) x = traceBool k (μ * vecToGF2 k hk x) := by
  have hx : vecZMod x = ∑ i : Fin k, vecZMod x i • Pi.single i (1 : ZMod 2) := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    have hs : ∀ i : Fin k, vecZMod x i * (if j = i then (1 : ZMod 2) else 0) =
        if i = j then vecZMod x j else 0 := by
      intro i
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    rw [Finset.sum_congr rfl fun i _ => hs i, Finset.sum_ite_eq']
    simp
  have hunit : ∀ i : Fin k, vecZMod (vecUnit k i) = Pi.single i (1 : ZMod 2) := by
    intro i; ext j
    by_cases hij : j = i
    · subst hij; simp [vecZMod, vecUnit]
    · simp [vecZMod, vecUnit, hij]
  have hlin : gf2Trace k (μ * vecToGF2 k hk x) =
      ∑ i : Fin k, vecZMod x i * gf2Trace k (μ * vecToGF2 k hk (vecUnit k i)) := by
    have hphi : vecToGF2 k hk x =
        ∑ i : Fin k, vecZMod x i • vecToGF2 k hk (vecUnit k i) := by
      dsimp only [vecToGF2]
      conv_lhs => rw [hx, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, hunit i]
    rw [hphi, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, mul_left_comm, ← Algebra.smul_def, map_smul, smul_eq_mul]
  have hdot : vecZMod (traceDualVec k hk μ) ⬝ᵥ vecZMod x =
      gf2Trace k (μ * vecToGF2 k hk x) := by
    rw [hlin, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm]
    congr 1
    dsimp only [vecZMod, traceDualVec, traceBool]
    rcases zmod2_eq_one_or_zero (gf2Trace k (μ * vecToGF2 k hk (vecUnit k i))) with h0 | h1
    · simp [h0]
    · simp [h1]
  dsimp only [f2Dot, traceBool]
  rw [hdot]

private theorem traceDualVec_injective (k : Nat) (hk : 1 ≤ k) :
    Function.Injective (traceDualVec k hk) := by
  intro μ₁ μ₂ h
  by_contra hne
  have hdiff : μ₁ + μ₂ ≠ 0 := by
    intro hz
    apply hne
    calc μ₁ = μ₁ + (μ₂ + μ₂) := by rw [add_self_gf2, add_zero]
      _ = (μ₁ + μ₂) + μ₂ := by rw [add_assoc]
      _ = 0 + μ₂ := by rw [hz]
      _ = μ₂ := zero_add μ₂
  obtain ⟨b, hb⟩ := gf2Trace_nondegenerate hdiff
  obtain ⟨x, rfl⟩ := (vecToGF2_bijective k hk).surjective b
  have h1 := dot_traceDualVec k hk μ₁ x
  have h2 := dot_traceDualVec k hk μ₂ x
  rw [h] at h1
  have htb : traceBool k ((μ₁ + μ₂) * vecToGF2 k hk x) = false := by
    rw [add_mul, traceBool_add, ← h1, ← h2, Bool.xor_self]
  exact hb ((traceBool_eq_false_iff _).mp htb)

/-- **Proposition 6 (`prop6_linear_forms_via_trace`):**
Every `𝔽₂`-linear form `⟨α, x⟩` on `Assignment k` (`1 ≤ k`) is uniquely represented as
`Tr(μ · ϕ(x))` for some `μ : GF2 k`, and `μ = 0` iff `α = 0`. -/
theorem prop6_linear_forms_via_trace (k : Nat) (hk : 1 ≤ k) (α : Assignment k) :
    ∃! μ : GF2 k, ∀ x : Assignment k,
      f2Dot α x = traceBool k (μ * vecToGF2 k hk x) := by
  let _inst : Fintype (GF2 k) := Fintype.ofFinite (GF2 k)
  have hcard : Fintype.card (GF2 k) = Fintype.card (Assignment k) := by
    dsimp only [GF2]
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 k (by omega), card_assignment]
  have hbij : Function.Bijective (traceDualVec k hk) :=
    (Fintype.bijective_iff_injective_and_card (traceDualVec k hk)).mpr
      ⟨traceDualVec_injective k hk, hcard⟩
  obtain ⟨μ, hμ⟩ := hbij.surjective α
  refine ⟨μ, fun x => by rw [← hμ, dot_traceDualVec], fun μ' hμ' => ?_⟩
  apply hbij.injective
  funext i
  have hi := hμ' (vecUnit k i)
  have hj := dot_traceDualVec k hk μ (vecUnit k i)
  rw [hμ, f2Dot_unit_right] at hj
  rw [f2Dot_unit_right] at hi
  simp only [traceDualVec]
  rw [← hi, hj]

open Classical in
/-- Exact character-sum cancellation for the finite-field trace over `GF2 k`. -/
theorem sum_traceBool_mul (k : Nat) (hk : 1 ≤ k) (u : GF2 k) [Fintype (GF2 k)] :
    ∑ y : GF2 k, walshSignF ℚ (traceBool k (u * y)) =
      if u = 0 then (2 ^ k : ℚ) else 0 := by
  by_cases hu : u = 0
  · subst hu
    have hcard : Fintype.card (GF2 k) = 2 ^ k := by
      dsimp only [GF2]
      rw [← Nat.card_eq_fintype_card, GaloisField.card 2 k (by omega)]
    simp [zero_mul, traceBool_zero, walshSignF, hcard]
  · simp only [hu, ↓reduceIte]
    obtain ⟨b, hb⟩ := gf2Trace_nondegenerate hu
    have htb : traceBool k (u * b) = true := by
      dsimp only [traceBool]
      rcases zmod2_eq_one_or_zero (gf2Trace k (u * b)) with h0 | h1
      · exact False.elim (hb h0)
      · simp [h1]
    let shift : GF2 k ≃ GF2 k :=
      { toFun := fun y => y + b
        invFun := fun y => y + b
        left_inv := fun y => by dsimp only; rw [add_assoc, add_self_gf2, add_zero]
        right_inv := fun y => by dsimp only; rw [add_assoc, add_self_gf2, add_zero] }
    set s : ℚ := ∑ y : GF2 k, walshSignF ℚ (traceBool k (u * y))
    have hneg : s = -s := by
      calc s = ∑ y : GF2 k, walshSignF ℚ (traceBool k (u * (y + b))) :=
            (Equiv.sum_comp shift (fun y => walshSignF ℚ (traceBool k (u * y)))).symm
        _ = ∑ y : GF2 k, walshSignF ℚ (traceBool k (u * y)) *
              walshSignF ℚ (traceBool k (u * b)) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [mul_add, traceBool_add, walshSignF_xor]
        _ = ∑ y : GF2 k, -walshSignF ℚ (traceBool k (u * y)) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            simp [walshSignF, htb]
        _ = -s := by simp [s, Finset.sum_neg_distrib]
    linarith

/-! ## Section 2: Affine Subspaces, Bias, Bent Functions, & `Lemma 13` -/

/-- Exact bias `E_{x ∈ a + V}[(-1)^{f(x)}]` of `f : Assignment n → Bool` on the affine coset
`a + V`. -/
noncomputable def affBias {n : Nat} (f : Assignment n → Bool)
    (V : LinearSubspace n) (a : Assignment n) : ℚ :=
  fourierCoeff ℚ (restrictFn (boolSign ℚ f) V a) (vecZero (subspaceDim V))

/-- Direct sum expansion of `affBias f V a` over the affine coset `a + V`. -/
theorem affBias_eq_avg {n : Nat} (f : Assignment n → Bool)
    (V : LinearSubspace n) (a : Assignment n) :
    affBias f V a =
      (2 ^ subspaceDim V : ℚ)⁻¹ *
        ∑ u : Assignment (subspaceDim V), boolSign ℚ f (vecXor a (subspaceEmbed V u)) := by
  dsimp only [affBias, fourierCoeff, restrictFn]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [walshCharF_zero_left, mul_one]

/-- A Boolean function `f` is a `(d, ε)`-affine extractor if `|bias(f|_{a+V})| ≤ ε` on every
affine subspace `a + V` with `d ≤ dim V`. -/
def IsAffineExtractor (n d : Nat) (ε : ℚ) (f : Assignment n → Bool) : Prop :=
  ∀ (V : LinearSubspace n) (a : Assignment n), d ≤ subspaceDim V → |affBias f V a| ≤ ε

/-- A Boolean function `f` is a `d`-affine disperser if `f` takes both Boolean values on every
affine subspace `a + V` with `d ≤ dim V`. -/
def IsAffineDisperser (n d : Nat) (f : Assignment n → Bool) : Prop :=
  ∀ (V : LinearSubspace n) (a : Assignment n), d ≤ subspaceDim V →
    ∃ x y : Assignment n,
      vecZMod (vecXor x a) ∈ V ∧ vecZMod (vecXor y a) ∈ V ∧ f x ≠ f y

/-- Every `(d, ε)`-affine extractor with `ε < 1` is a `d`-affine disperser. -/
theorem isAffineExtractor_to_disperser {n d : Nat} {ε : ℚ} {f : Assignment n → Bool}
    (hε : ε < 1) (hExt : IsAffineExtractor n d ε f) :
    IsAffineDisperser n d f := by
  intro V a hdim
  have hbias := hExt V a hdim
  by_contra hconst
  have hsame : ∀ u : Assignment (subspaceDim V),
      f (vecXor a (subspaceEmbed V u)) = f a := by
    intro u
    by_contra hne
    apply hconst
    refine ⟨vecXor a (subspaceEmbed V u), a, ?_, ?_, hne⟩
    · have hxor : vecXor (vecXor a (subspaceEmbed V u)) a = subspaceEmbed V u := by
        rw [vecXor_comm a (subspaceEmbed V u), vecXor_cancel_right]
      rw [hxor]
      exact vecZMod_subspaceEmbed_mem V u
    · rw [vecXor_self, vecZMod_zero]
      exact V.zero_mem
  have havg : affBias f V a = boolSign ℚ f a := by
    rw [affBias_eq_avg]
    have hsum : ∑ u : Assignment (subspaceDim V),
        boolSign ℚ f (vecXor a (subspaceEmbed V u)) =
        (2 ^ subspaceDim V : ℚ) * boolSign ℚ f a := by
      have hcongr : ∀ u : Assignment (subspaceDim V),
          boolSign ℚ f (vecXor a (subspaceEmbed V u)) = boolSign ℚ f a :=
        fun u => by simp [boolSign, hsame u]
      rw [Finset.sum_congr rfl fun u _ => hcongr u, Finset.sum_const, Finset.card_univ,
        card_assignment, nsmul_eq_mul]
      norm_cast
    rw [hsum, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  have habs : |affBias f V a| = 1 := by
    rw [havg]
    dsimp only [boolSign]
    exact PNP.XORCommFourierSparsityCore.abs_walshSignF_rat (f a)
  linarith

/-- Directional derivative `D_a f(x) = f(x ⊕ a) ⊕ f(x)`. -/
def dirDeriv {n : Nat} (a : Assignment n) (f : Assignment n → Bool) : Assignment n → Bool :=
  fun x => xor (f (vecXor x a)) (f x)

/-- A Boolean function `f` is a `(d, ε)`-directional affine extractor if `D_a f` is a
`(d, ε)`-affine extractor for every nonzero direction `a ≠ 0`. -/
def IsDirectionalAffineExtractor (n d : Nat) (ε : ℚ) (f : Assignment n → Bool) : Prop :=
  ∀ a : Assignment n, a ≠ vecZero n → IsAffineExtractor n d ε (dirDeriv a f)

/-- A Boolean function `f` is a `d`-directional affine disperser if `D_a f` is a
`d`-affine disperser for every nonzero direction `a ≠ 0`. -/
def IsDirectionalAffineDisperser (n d : Nat) (f : Assignment n → Bool) : Prop :=
  ∀ a : Assignment n, a ≠ vecZero n → IsAffineDisperser n d (dirDeriv a f)

/-- Every `(d, ε)`-directional affine extractor with `ε < 1` is a `d`-directional affine
disperser. -/
theorem isDirectionalAffineExtractor_to_disperser {n d : Nat} {ε : ℚ}
    {f : Assignment n → Bool} (hε : ε < 1) (hExt : IsDirectionalAffineExtractor n d ε f) :
    IsDirectionalAffineDisperser n d f :=
  fun a ha => isAffineExtractor_to_disperser hε (hExt a ha)

/-- A Boolean function `f` is bent if all Walsh–Hadamard Fourier coefficients of its `±1`
encoding have equal absolute value. -/
def IsBentFunction {n : Nat} (f : Assignment n → Bool) : Prop :=
  ∀ S T : Assignment n,
    |fourierCoeff ℚ (boolSign ℚ f) S| = |fourierCoeff ℚ (boolSign ℚ f) T|

/-- Every bent function on `2 * m` variables has `|f̂(S)| = 2 ^ (-m)` for every `S`. -/
theorem bent_coeff_abs_eq {m : Nat} {f : Assignment (2 * m) → Bool}
    (hb : IsBentFunction f) (S : Assignment (2 * m)) :
    |fourierCoeff ℚ (boolSign ℚ f) S| = (2 ^ m : ℚ)⁻¹ := by
  have hp := parseval_boolSign (F := ℚ) (by norm_num) f
  set c : ℚ := |fourierCoeff ℚ (boolSign ℚ f) S|
  have hc_nonneg : 0 ≤ c := abs_nonneg _
  have hsq : ∀ T : Assignment (2 * m), fourierCoeff ℚ (boolSign ℚ f) T ^ 2 = c ^ 2 := by
    intro T
    rw [← sq_abs (fourierCoeff ℚ (boolSign ℚ f) T), hb T S]
  have hsum : ∑ T : Assignment (2 * m), fourierCoeff ℚ (boolSign ℚ f) T ^ 2 =
      (2 ^ (2 * m) : ℚ) * c ^ 2 := by
    rw [Finset.sum_congr rfl fun T _ => hsq T, Finset.sum_const, Finset.card_univ,
      card_assignment, nsmul_eq_mul]
    norm_cast
  rw [hsum] at hp
  have hpow : (2 ^ (2 * m) : ℚ) = (2 ^ m : ℚ) ^ 2 := by
    rw [two_mul, pow_add, sq]
  have hc2 : (c - (2 ^ m : ℚ)⁻¹) * (c + (2 ^ m : ℚ)⁻¹) = 0 := by
    have hmul : (2 ^ m : ℚ) ^ 2 * (c ^ 2 - ((2 ^ m : ℚ)⁻¹) ^ 2) = 0 := by
      have hne : (2 ^ m : ℚ) ≠ 0 := by positivity
      calc (2 ^ m : ℚ) ^ 2 * (c ^ 2 - ((2 ^ m : ℚ)⁻¹) ^ 2)
          = (2 ^ m : ℚ) ^ 2 * c ^ 2 - ((2 ^ m : ℚ) * (2 ^ m : ℚ)⁻¹) ^ 2 := by ring
        _ = (2 ^ (2 * m) : ℚ) * c ^ 2 - 1 := by rw [mul_inv_cancel₀ hne, one_pow, hpow]
        _ = 0 := by linarith
    have hne2 : (2 ^ m : ℚ) ^ 2 ≠ 0 := by positivity
    have hdiff := (mul_eq_zero.mp hmul).resolve_left hne2
    linarith [show (c - (2 ^ m : ℚ)⁻¹) * (c + (2 ^ m : ℚ)⁻¹) =
      c ^ 2 - ((2 ^ m : ℚ)⁻¹) ^ 2 by ring]
  rcases mul_eq_zero.mp hc2 with h1 | h2
  · linarith
  · exfalso
    have hpos : (0 : ℚ) < (2 ^ m : ℚ)⁻¹ := by positivity
    linarith

/-- **Lemma 13 (`gpt22_lemma13_bent_is_affine_extractor`, Folklore / GPT '22 Lemma 13):**
Every bent function `f` on `2 * m` variables is an affine extractor for dimension `m + c` with
bias at most `2 ^ (-c)` (and in particular an affine disperser for dimension `m + 1`). -/
theorem gpt22_lemma13_bent_is_affine_extractor {m : Nat} (c : Nat)
    {f : Assignment (2 * m) → Bool} (hb : IsBentFunction f) :
    IsAffineExtractor (2 * m) (m + c) ((2 ^ c : ℚ)⁻¹) f := by
  classical
  intro V a hdim
  dsimp only [affBias]
  rw [fourierCoeff_restrictFn_zero (F := ℚ) (by norm_num) (boolSign ℚ f) V a]
  have htri : |∑ S ∈ Finset.univ.filter (fun S : Assignment (2 * m) => vecZMod S ∈ orthComp V),
      walshCharF ℚ S a * fourierCoeff ℚ (boolSign ℚ f) S| ≤
      ∑ S ∈ Finset.univ.filter (fun S : Assignment (2 * m) => vecZMod S ∈ orthComp V),
        |walshCharF ℚ S a * fourierCoeff ℚ (boolSign ℚ f) S| :=
    Finset.abs_sum_le_sum_abs _ _
  have hterm : ∀ S : Assignment (2 * m),
      |walshCharF ℚ S a * fourierCoeff ℚ (boolSign ℚ f) S| = (2 ^ m : ℚ)⁻¹ := by
    intro S
    rw [abs_mul, bent_coeff_abs_eq hb S]
    dsimp only [walshCharF]
    rw [PNP.XORCommFourierSparsityCore.abs_walshSignF_rat, one_mul]
  have hcard : (Finset.univ.filter (fun S : Assignment (2 * m) => vecZMod S ∈ orthComp V)).card =
      2 ^ subspaceCodim V := by
    have heq : (Finset.univ.filter (fun S : Assignment (2 * m) => vecZMod S ∈ orthComp V)).card =
        Fintype.card (orthComp V) := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun S => ⟨vecZMod S.1, (Finset.mem_filter.mp S.2).2⟩
          invFun := fun w => ⟨zmodToVec w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simp [w.2]⟩⟩
          left_inv := fun S => by ext1; simp
          right_inv := fun w => by ext1; simp }
    rw [heq, card_orthComp V]
  have hsum : ∑ S ∈ Finset.univ.filter (fun S : Assignment (2 * m) => vecZMod S ∈ orthComp V),
      |walshCharF ℚ S a * fourierCoeff ℚ (boolSign ℚ f) S| =
      (2 ^ subspaceCodim V : ℚ) * (2 ^ m : ℚ)⁻¹ := by
    rw [Finset.sum_congr rfl fun S _ => hterm S, Finset.sum_const, nsmul_eq_mul, hcard]
    norm_cast
  have hsum_dim := subspaceDim_add_subspaceCodim V
  have hc_le : c ≤ m := by omega
  have hcodim_le : subspaceCodim V ≤ m - c := by omega
  have hpow_le : (2 ^ subspaceCodim V : ℚ) ≤ (2 ^ (m - c) : ℚ) := by
    have : (2 ^ subspaceCodim V : Nat) ≤ 2 ^ (m - c) := Nat.pow_le_pow_right (by decide) hcodim_le
    exact_mod_cast this
  have hmul_le : (2 ^ subspaceCodim V : ℚ) * (2 ^ m : ℚ)⁻¹ ≤
      (2 ^ (m - c) : ℚ) * (2 ^ m : ℚ)⁻¹ :=
    mul_le_mul_of_nonneg_right hpow_le (by positivity)
  have hpow_id : (2 ^ (m - c) : ℚ) * (2 ^ m : ℚ)⁻¹ = (2 ^ c : ℚ)⁻¹ := by
    have hm : m = (m - c) + c := (Nat.sub_add_cancel hc_le).symm
    conv_lhs => rhs; rw [hm, pow_add]
    have h1 : (2 ^ (m - c) : ℚ) ≠ 0 := by positivity
    have h2 : (2 ^ c : ℚ) ≠ 0 := by positivity
    field_simp [h1, h2]
  linarith [htri, hsum, hmul_le, hpow_id]

/-- **Lemma 13 Disperser Corollary:** every bent function on `2 * m` variables (`1 ≤ m`) is an
affine disperser for dimension `m + 1`. -/
theorem gpt22_lemma13_bent_is_affine_disperser {m : Nat}
    {f : Assignment (2 * m) → Bool} (hb : IsBentFunction f) :
    IsAffineDisperser (2 * m) (m + 1) f :=
  isAffineExtractor_to_disperser (by norm_num : (2 ^ 1 : ℚ)⁻¹ < 1)
    (gpt22_lemma13_bent_is_affine_extractor 1 hb)

/-! ## Section 3: Quadratic Trace Bentness (`Lemma 14` with Exact Sign Repair) -/

/-- Pack two `k`-bit assignments `(x, y)` into a single `(2 * k)`-bit assignment. -/
def pairPack (k : Nat) (x y : Assignment k) : Assignment (2 * k) :=
  fun i => if h : i.val < k then x ⟨i.val, h⟩ else y ⟨i.val - k, by omega⟩

/-- Extract the first `k`-bit block from a `(2 * k)`-bit assignment. -/
def pairLeft {k : Nat} (w : Assignment (2 * k)) : Assignment k :=
  fun i => w ⟨i.val, by omega⟩

/-- Extract the second `k`-bit block from a `(2 * k)`-bit assignment. -/
def pairRight {k : Nat} (w : Assignment (2 * k)) : Assignment k :=
  fun i => w ⟨k + i.val, by omega⟩

/-- Equivalence `Assignment (2 * k) ≃ Assignment k × Assignment k`. -/
def pairEquiv (k : Nat) : Assignment (2 * k) ≃ Assignment k × Assignment k where
  toFun w := (pairLeft w, pairRight w)
  invFun p := pairPack k p.1 p.2
  left_inv w := by
    funext i
    dsimp only [pairPack, pairLeft, pairRight]
    by_cases h : i.val < k
    · simp [h]
    · have hk : k + (i.val - k) = i.val := by omega
      simp [h, hk]
  right_inv p := by
    rcases p with ⟨x, y⟩
    ext i <;> dsimp only [pairPack, pairLeft, pairRight]
    · simp [i.isLt]
    · have hnot : ¬ k + i.val < k := by omega
      simp [hnot]

@[simp] private theorem pairLeft_pairPack {k : Nat} (x y : Assignment k) :
    pairLeft (pairPack k x y) = x :=
  (congrArg Prod.fst ((pairEquiv k).right_inv (x, y)))

@[simp] private theorem pairRight_pairPack {k : Nat} (x y : Assignment k) :
    pairRight (pairPack k x y) = y :=
  (congrArg Prod.snd ((pairEquiv k).right_inv (x, y)))

private theorem f2Dot_pairPack {k : Nat} (α₁ α₂ x y : Assignment k) :
    f2Dot (pairPack k α₁ α₂) (pairPack k x y) =
      xor (f2Dot α₁ x) (f2Dot α₂ y) := by
  have hsum : vecZMod (pairPack k α₁ α₂) ⬝ᵥ vecZMod (pairPack k x y) =
      vecZMod α₁ ⬝ᵥ vecZMod x + vecZMod α₂ ⬝ᵥ vecZMod y := by
    dsimp only [dotProduct]
    have hsplit : ∀ f : Fin (2 * k) → ZMod 2,
        ∑ i : Fin (2 * k), f i =
          (∑ i : Fin k, f ⟨i.val, by omega⟩) + ∑ i : Fin k, f ⟨k + i.val, by omega⟩ := by
      intro f
      let e : Fin k ⊕ Fin k ≃ Fin (2 * k) :=
        { toFun := fun s => match s with
            | .inl i => ⟨i.val, by omega⟩
            | .inr i => ⟨k + i.val, by omega⟩
          invFun := fun i => if h : i.val < k then .inl ⟨i.val, h⟩
            else .inr ⟨i.val - k, by omega⟩
          left_inv := fun s => by
            cases s with
            | inl i => simp [i.isLt]
            | inr i =>
                have hnot : ¬ k + i.val < k := by omega
                simp [hnot]
          right_inv := fun i => by
            by_cases h : i.val < k
            · simp [h]
            · simp [h, show k + (i.val - k) = i.val by omega] }
      rw [← Equiv.sum_comp e f, Fintype.sum_sum_type]
      congr 1
    rw [hsplit]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp [vecZMod, pairPack, i.isLt]
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hnot : ¬ k + i.val < k := by omega
      simp [vecZMod, pairPack, hnot]
  dsimp only [f2Dot]
  rw [hsum]
  rcases zmod2_eq_one_or_zero (vecZMod α₁ ⬝ᵥ vecZMod x) with hx | hx <;>
    rcases zmod2_eq_one_or_zero (vecZMod α₂ ⬝ᵥ vecZMod y) with hy | hy <;>
    simp [hx, hy]

/-- Quadratic finite-field trace Boolean function
`quadTraceFn k hk a₀ a₁ a₂ a₃ (x, y) = Tr(a₀ · ϕ(x) · ϕ(y) + a₁ · ϕ(x) + a₂ · ϕ(y) + a₃)`. -/
noncomputable def quadTraceFn (k : Nat) (hk : 1 ≤ k)
    (a₀ a₁ a₂ a₃ : GF2 k) : Assignment (2 * k) → Bool :=
  fun w =>
    let x := vecToGF2 k hk (pairLeft w)
    let y := vecToGF2 k hk (pairRight w)
    traceBool k (a₀ * x * y + a₁ * x + a₂ * y + a₃)

/-- **Exact Quadratic Trace Fourier Identity (Repairing Printed Lemma 14):**
for every `a₀ ≠ 0` and `α = (α₁, α₂)` represented via `Proposition 6` as `μ₁, μ₂ ∈ GF2 k`,
`unnormHat ℚ (boolSign ℚ (quadTraceFn k hk a₀ a₁ a₂ a₃)) α = (-1)^{Tr(b₃)} · 2^k`
where `b₃ = a₃ + a₀⁻¹ · (a₁ + μ₁) · (a₂ + μ₂)` (fixing the missing sign of `ĝ(0)` in the printed
proof `(-1)^{Tr(b₃)} · ĝ(0)`). -/
theorem quadTraceFn_unnormHat_exact (k : Nat) (hk : 1 ≤ k)
    {a₀ : GF2 k} (ha₀ : a₀ ≠ 0) (a₁ a₂ a₃ : GF2 k) (α : Assignment (2 * k)) :
    ∃ μ₁ μ₂ : GF2 k,
      (∀ x, f2Dot (pairLeft α) x = traceBool k (μ₁ * vecToGF2 k hk x)) ∧
      (∀ y, f2Dot (pairRight α) y = traceBool k (μ₂ * vecToGF2 k hk y)) ∧
      let b₃ := a₃ + a₀⁻¹ * (a₁ + μ₁) * (a₂ + μ₂)
      unnormHat ℚ (boolSign ℚ (quadTraceFn k hk a₀ a₁ a₂ a₃)) α =
        walshSignF ℚ (traceBool k b₃) * (2 ^ k : ℚ) := by
  classical
  let _inst : Fintype (GF2 k) := Fintype.ofFinite (GF2 k)
  obtain ⟨μ₁, hμ₁, _⟩ := prop6_linear_forms_via_trace k hk (pairLeft α)
  obtain ⟨μ₂, hμ₂, _⟩ := prop6_linear_forms_via_trace k hk (pairRight α)
  refine ⟨μ₁, μ₂, hμ₁, hμ₂, ?_⟩
  dsimp only
  set b₁ : GF2 k := a₀⁻¹ * (a₁ + μ₁)
  set b₂ : GF2 k := a₀⁻¹ * (a₂ + μ₂)
  set b₃ : GF2 k := a₃ + a₀⁻¹ * (a₁ + μ₁) * (a₂ + μ₂)
  let e : Assignment (2 * k) ≃ GF2 k × GF2 k :=
    (pairEquiv k).trans (Equiv.prodCongr (assignmentGF2Equiv k hk) (assignmentGF2Equiv k hk))
  have halg : ∀ X Y : GF2 k,
      a₀ * X * Y + a₁ * X + a₂ * Y + a₃ + μ₁ * X + μ₂ * Y =
        a₀ * (X + b₂) * (Y + b₁) + b₃ := by
    intro X Y
    have hmul1 : a₀ * b₁ = a₁ + μ₁ := by
      dsimp only [b₁]
      rw [← mul_assoc, mul_inv_cancel₀ ha₀, one_mul]
    have hmul2 : a₀ * b₂ = a₂ + μ₂ := by
      dsimp only [b₂]
      rw [← mul_assoc, mul_inv_cancel₀ ha₀, one_mul]
    have hmul3 : (a₂ + μ₂) * b₁ + b₃ = a₃ := by
      dsimp only [b₁, b₃]
      have hterm : (a₂ + μ₂) * (a₀⁻¹ * (a₁ + μ₁)) = a₀⁻¹ * (a₁ + μ₁) * (a₂ + μ₂) := by ring
      rw [hterm]
      calc a₀⁻¹ * (a₁ + μ₁) * (a₂ + μ₂) + (a₃ + a₀⁻¹ * (a₁ + μ₁) * (a₂ + μ₂))
          = a₃ + (a₀⁻¹ * (a₁ + μ₁) * (a₂ + μ₂) + a₀⁻¹ * (a₁ + μ₁) * (a₂ + μ₂)) := by ring
        _ = a₃ + 0 := by rw [add_self_gf2]
        _ = a₃ := add_zero a₃
    calc a₀ * X * Y + a₁ * X + a₂ * Y + a₃ + μ₁ * X + μ₂ * Y
        = a₀ * X * Y + (a₁ + μ₁) * X + (a₂ + μ₂) * Y + a₃ := by ring
      _ = a₀ * X * Y + (a₀ * b₁) * X + (a₀ * b₂) * Y + ((a₂ + μ₂) * b₁ + b₃) := by
          rw [hmul1, hmul2, hmul3]
      _ = a₀ * X * Y + (a₀ * b₁) * X + (a₀ * b₂) * Y + (a₀ * b₂ * b₁ + b₃) := by
          rw [hmul2]
      _ = a₀ * (X + b₂) * (Y + b₁) + b₃ := by ring
  have hsum_e : unnormHat ℚ (boolSign ℚ (quadTraceFn k hk a₀ a₁ a₂ a₃)) α =
      ∑ p : GF2 k × GF2 k,
        walshSignF ℚ (traceBool k b₃) *
          walshSignF ℚ (traceBool k (a₀ * (p.1 + b₂) * (p.2 + b₁))) := by
    dsimp only [unnormHat, boolSign, walshCharF]
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rcases p with ⟨X, Y⟩
    have hw : e.symm (X, Y) = pairPack k (gf2ToVec k hk X) (gf2ToVec k hk Y) := rfl
    have hX : vecToGF2 k hk (gf2ToVec k hk X) = X := (assignmentGF2Equiv k hk).right_inv X
    have hY : vecToGF2 k hk (gf2ToVec k hk Y) = Y := (assignmentGF2Equiv k hk).right_inv Y
    have hα : α = pairPack k (pairLeft α) (pairRight α) := by
      have := (pairEquiv k).left_inv α
      exact this.symm
    have hdot : f2Dot α (e.symm (X, Y)) = xor (traceBool k (μ₁ * X)) (traceBool k (μ₂ * Y)) := by
      conv_lhs => rw [hw, hα, f2Dot_pairPack]
      rw [hμ₁, hμ₂, hX, hY]
    have hq : quadTraceFn k hk a₀ a₁ a₂ a₃ (e.symm (X, Y)) =
        traceBool k (a₀ * X * Y + a₁ * X + a₂ * Y + a₃) := by
      dsimp only [quadTraceFn]
      rw [hw, pairLeft_pairPack, pairRight_pairPack, hX, hY]
    rw [hq, hdot, ← walshSignF_xor, ← traceBool_add, ← traceBool_add]
    have harg : a₀ * X * Y + a₁ * X + a₂ * Y + a₃ + (μ₁ * X + μ₂ * Y) =
        b₃ + a₀ * (X + b₂) * (Y + b₁) := by
      calc a₀ * X * Y + a₁ * X + a₂ * Y + a₃ + (μ₁ * X + μ₂ * Y)
          = a₀ * X * Y + a₁ * X + a₂ * Y + a₃ + μ₁ * X + μ₂ * Y := by ring
        _ = a₀ * (X + b₂) * (Y + b₁) + b₃ := halg X Y
        _ = b₃ + a₀ * (X + b₂) * (Y + b₁) := add_comm _ _
    rw [harg, traceBool_add, walshSignF_xor]
  rw [hsum_e, ← Finset.mul_sum]
  let shiftPair : GF2 k × GF2 k ≃ GF2 k × GF2 k :=
    { toFun := fun p => (a₀ * (p.1 + b₂), p.2 + b₁)
      invFun := fun q => (a₀⁻¹ * q.1 + b₂, q.2 + b₁)
      left_inv := fun p => by
        ext <;> dsimp only
        · rw [← mul_assoc, inv_mul_cancel₀ ha₀, one_mul, add_assoc, add_self_gf2, add_zero]
        · rw [add_assoc, add_self_gf2, add_zero]
      right_inv := fun q => by
        ext <;> dsimp only
        · rw [add_assoc, add_self_gf2, add_zero, ← mul_assoc, mul_inv_cancel₀ ha₀, one_mul]
        · rw [add_assoc, add_self_gf2, add_zero] }
  have hinner : ∑ p : GF2 k × GF2 k, walshSignF ℚ (traceBool k (a₀ * (p.1 + b₂) * (p.2 + b₁))) =
      (2 ^ k : ℚ) := by
    have hre : ∑ p : GF2 k × GF2 k, walshSignF ℚ (traceBool k (a₀ * (p.1 + b₂) * (p.2 + b₁))) =
        ∑ q : GF2 k × GF2 k, walshSignF ℚ (traceBool k (q.1 * q.2)) :=
      Equiv.sum_comp shiftPair (fun q => walshSignF ℚ (traceBool k (q.1 * q.2)))
    rw [hre, Fintype.sum_prod_type]
    have hrow : ∀ u : GF2 k,
        (∑ v : GF2 k, walshSignF ℚ (traceBool k (u * v))) =
          if u = 0 then (2 ^ k : ℚ) else 0 :=
      fun u => sum_traceBool_mul k hk u
    rw [Finset.sum_congr rfl fun u _ => hrow u]
    simp
  rw [hinner]

/-- Explicit counterexample witnessing why the printed Lemma 14 identity
`ĝ(α) = (-1)^{Tr(b₃)} · ĝ(0)` fails when `Tr(a₃) = 1`, `a₁ = a₂ = 0` (`ĝ(0) = -2^k`, whereas
choosing `μ₁ = μ₂ = 1` with `Tr(a₀⁻¹) = 1` gives `(-1)^{Tr(b₃)} · ĝ(0) = -2^k ≠ +2^k = ĝ(α)`):
we directly evaluate `unnormHat` at `α = 0` and verify `unnormHat(0) = -(2 ^ k : ℚ) ≠ 2 ^ k`. -/
theorem quadTraceFn_zero_coeff_sign_witness (k : Nat) (hk : 1 ≤ k)
    {a₀ a₃ : GF2 k} (ha₀ : a₀ ≠ 0) (ha₃ : traceBool k a₃ = true) :
    unnormHat ℚ (boolSign ℚ (quadTraceFn k hk a₀ 0 0 a₃)) (vecZero (2 * k)) =
      -(2 ^ k : ℚ) ∧
    (-(2 ^ k : ℚ) ≠ (2 ^ k : ℚ)) := by
  obtain ⟨μ₁, μ₂, hμ₁, hμ₂, hval⟩ := quadTraceFn_unnormHat_exact k hk ha₀ 0 0 a₃ (vecZero (2 * k))
  have h1 : μ₁ = 0 := by
    obtain ⟨μ', _, huniq⟩ := prop6_linear_forms_via_trace k hk (vecZero k)
    have h0 : ∀ x : Assignment k, f2Dot (vecZero k) x = traceBool k (0 * vecToGF2 k hk x) := by
      intro x; rw [f2Dot_zero_left, zero_mul, traceBool_zero]
    have hl0 : pairLeft (vecZero (2 * k)) = vecZero k := rfl
    rw [hl0] at hμ₁
    exact (huniq μ₁ hμ₁).trans (huniq 0 h0).symm
  have h2 : μ₂ = 0 := by
    obtain ⟨μ', _, huniq⟩ := prop6_linear_forms_via_trace k hk (vecZero k)
    have h0 : ∀ x : Assignment k, f2Dot (vecZero k) x = traceBool k (0 * vecToGF2 k hk x) := by
      intro x; rw [f2Dot_zero_left, zero_mul, traceBool_zero]
    have hr0 : pairRight (vecZero (2 * k)) = vecZero k := rfl
    rw [hr0] at hμ₂
    exact (huniq μ₂ hμ₂).trans (huniq 0 h0).symm
  rw [h1, h2] at hval
  simp only [add_zero, mul_zero] at hval
  rw [hval, ha₃]
  refine ⟨by simp [walshSignF], ?_⟩
  have hpos : (0 : ℚ) < 2 ^ k := by positivity
  linarith

/-- Every `quadTraceFn` with `a₀ ≠ 0` is a bent function on `2 * k` variables. -/
theorem quadTraceFn_isBent (k : Nat) (hk : 1 ≤ k)
    {a₀ : GF2 k} (ha₀ : a₀ ≠ 0) (a₁ a₂ a₃ : GF2 k) :
    IsBentFunction (quadTraceFn k hk a₀ a₁ a₂ a₃) := by
  intro S T
  have hcoeff : ∀ α : Assignment (2 * k),
      |fourierCoeff ℚ (boolSign ℚ (quadTraceFn k hk a₀ a₁ a₂ a₃)) α| = (2 ^ k : ℚ)⁻¹ := by
    intro α
    obtain ⟨μ₁, μ₂, _, _, hhat⟩ := quadTraceFn_unnormHat_exact k hk ha₀ a₁ a₂ a₃ α
    have hmul := two_pow_mul_fourierCoeff (F := ℚ) (by norm_num)
      (boolSign ℚ (quadTraceFn k hk a₀ a₁ a₂ a₃)) α
    rw [hhat] at hmul
    have hpow2 : (2 ^ (2 * k) : ℚ) = (2 ^ k : ℚ) * (2 ^ k : ℚ) := by
      rw [two_mul, pow_add]
    have hne : (2 ^ k : ℚ) ≠ 0 := by positivity
    have heq : fourierCoeff ℚ (boolSign ℚ (quadTraceFn k hk a₀ a₁ a₂ a₃)) α =
        walshSignF ℚ (traceBool k (a₃ + a₀⁻¹ * (a₁ + μ₁) * (a₂ + μ₂))) * (2 ^ k : ℚ)⁻¹ := by
      calc fourierCoeff ℚ (boolSign ℚ (quadTraceFn k hk a₀ a₁ a₂ a₃)) α
          = (2 ^ (2 * k) : ℚ)⁻¹ * ((2 ^ (2 * k) : ℚ) *
              fourierCoeff ℚ (boolSign ℚ (quadTraceFn k hk a₀ a₁ a₂ a₃)) α) := by
            rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
        _ = (2 ^ (2 * k) : ℚ)⁻¹ *
              (walshSignF ℚ (traceBool k (a₃ + a₀⁻¹ * (a₁ + μ₁) * (a₂ + μ₂))) * (2 ^ k : ℚ)) := by
            rw [hmul]
        _ = walshSignF ℚ (traceBool k (a₃ + a₀⁻¹ * (a₁ + μ₁) * (a₂ + μ₂))) * (2 ^ k : ℚ)⁻¹ := by
            rw [hpow2]; field_simp [hne]
    rw [heq, abs_mul, PNP.XORCommFourierSparsityCore.abs_walshSignF_rat, one_mul,
      abs_of_pos (by positivity)]
  rw [hcoeff S, hcoeff T]

/-- **Lemma 14 (`gpt22_lemma14_quad_trace_extractor`):**
For `1 ≤ k`, `a₀ ≠ 0`, and any `a₁, a₂, a₃ ∈ GF2 k`, `quadTraceFn k hk a₀ a₁ a₂ a₃` is an
affine extractor for dimension `k + c` with bias at most `2 ^ (-c)`. -/
theorem gpt22_lemma14_quad_trace_extractor (k : Nat) (hk : 1 ≤ k) (c : Nat)
    {a₀ : GF2 k} (ha₀ : a₀ ≠ 0) (a₁ a₂ a₃ : GF2 k) :
    IsAffineExtractor (2 * k) (k + c) ((2 ^ c : ℚ)⁻¹)
      (quadTraceFn k hk a₀ a₁ a₂ a₃) :=
  gpt22_lemma13_bent_is_affine_extractor c (quadTraceFn_isBent k hk ha₀ a₁ a₂ a₃)

/-! ## Section 4: Explicit Cubic Trace Directional Affine Extractor (`Theorem 15`) -/

/-- Pack three `k`-bit assignments `(x, y, z)` into a single `(3 * k)`-bit assignment. -/
def triplePack (k : Nat) (x y z : Assignment k) : Assignment (3 * k) :=
  fun i =>
    if h1 : i.val < k then x ⟨i.val, h1⟩
    else if h2 : i.val < 2 * k then y ⟨i.val - k, by omega⟩
    else z ⟨i.val - 2 * k, by omega⟩

/-- First `k`-bit block of a `(3 * k)`-bit assignment. -/
def triple1 {k : Nat} (w : Assignment (3 * k)) : Assignment k :=
  fun i => w ⟨i.val, by omega⟩

/-- Second `k`-bit block of a `(3 * k)`-bit assignment. -/
def triple2 {k : Nat} (w : Assignment (3 * k)) : Assignment k :=
  fun i => w ⟨k + i.val, by omega⟩

/-- Third `k`-bit block of a `(3 * k)`-bit assignment. -/
def triple3 {k : Nat} (w : Assignment (3 * k)) : Assignment k :=
  fun i => w ⟨2 * k + i.val, by omega⟩

/-- Equivalence `Assignment (3 * k) ≃ Assignment k × Assignment k × Assignment k`. -/
def tripleEquiv (k : Nat) :
    Assignment (3 * k) ≃ Assignment k × Assignment k × Assignment k where
  toFun w := (triple1 w, triple2 w, triple3 w)
  invFun p := triplePack k p.1 p.2.1 p.2.2
  left_inv w := by
    funext i
    dsimp only [triplePack, triple1, triple2, triple3]
    by_cases h1 : i.val < k
    · simp [h1]
    · by_cases h2 : i.val < 2 * k
      · simp [h1, h2, show k + (i.val - k) = i.val by omega]
      · simp [h1, h2, show 2 * k + (i.val - 2 * k) = i.val by omega]
  right_inv p := by
    rcases p with ⟨x, y, z⟩
    ext i <;> dsimp only [triplePack, triple1, triple2, triple3]
    · simp [i.isLt]
    · have h1 : ¬ k + i.val < k := by omega
      have h2 : k + i.val < 2 * k := by omega
      simp [h1, h2]
    · have h1 : ¬ 2 * k + i.val < k := by omega
      have h2 : ¬ 2 * k + i.val < 2 * k := by omega
      simp [h1, h2]

@[simp] private theorem triple1_pack {k : Nat} (x y z : Assignment k) :
    triple1 (triplePack k x y z) = x :=
  congrArg Prod.fst ((tripleEquiv k).right_inv (x, y, z))

@[simp] private theorem triple2_pack {k : Nat} (x y z : Assignment k) :
    triple2 (triplePack k x y z) = y :=
  congrArg (fun p => p.2.1) ((tripleEquiv k).right_inv (x, y, z))

@[simp] private theorem triple3_pack {k : Nat} (x y z : Assignment k) :
    triple3 (triplePack k x y z) = z :=
  congrArg (fun p => p.2.2) ((tripleEquiv k).right_inv (x, y, z))

@[simp] private theorem triplePack_123 {k : Nat} (w : Assignment (3 * k)) :
    triplePack k (triple1 w) (triple2 w) (triple3 w) = w :=
  (tripleEquiv k).left_inv w

private theorem triple1_xor {k : Nat} (u v : Assignment (3 * k)) :
    triple1 (vecXor u v) = vecXor (triple1 u) (triple1 v) :=
  rfl

private theorem triple2_xor {k : Nat} (u v : Assignment (3 * k)) :
    triple2 (vecXor u v) = vecXor (triple2 u) (triple2 v) :=
  rfl

private theorem triple3_xor {k : Nat} (u v : Assignment (3 * k)) :
    triple3 (vecXor u v) = vecXor (triple3 u) (triple3 v) :=
  rfl

private theorem triplePack_xor {k : Nat} (x₁ y₁ z₁ x₂ y₂ z₂ : Assignment k) :
    vecXor (triplePack k x₁ y₁ z₁) (triplePack k x₂ y₂ z₂) =
      triplePack k (vecXor x₁ x₂) (vecXor y₁ y₂) (vecXor z₁ z₂) := by
  funext i
  dsimp only [vecXor, triplePack]
  by_cases h1 : i.val < k
  · simp [h1]
  · by_cases h2 : i.val < 2 * k <;> simp [h1, h2]

/-- Explicit cubic finite-field trace Boolean function
`cubicTraceDAE k hk (x, y, z) = Tr(ϕ(x) · ϕ(y) · ϕ(z))` on `3 * k` bits. -/
noncomputable def cubicTraceDAE (k : Nat) (hk : 1 ≤ k) : Assignment (3 * k) → Bool :=
  fun w =>
    traceBool k (vecToGF2 k hk (triple1 w) * vecToGF2 k hk (triple2 w) * vecToGF2 k hk (triple3 w))

private def blockSwap13 (k : Nat) : Equiv.Perm (Fin (3 * k)) :=
  { toFun := fun i =>
      if h1 : i.val < k then ⟨2 * k + i.val, by omega⟩
      else if h2 : i.val < 2 * k then ⟨i.val, by omega⟩
      else ⟨i.val - 2 * k, by omega⟩
    invFun := fun i =>
      if h1 : i.val < k then ⟨2 * k + i.val, by omega⟩
      else if h2 : i.val < 2 * k then ⟨i.val, by omega⟩
      else ⟨i.val - 2 * k, by omega⟩
    left_inv := fun i => by
      ext; dsimp only
      by_cases h1 : i.val < k
      · have a1 : ¬ 2 * k + i.val < k := by omega
        have a2 : ¬ 2 * k + i.val < 2 * k := by omega
        simp [h1, a1, a2]
      · by_cases h2 : i.val < 2 * k
        · simp [h1, h2]
        · have b1 : i.val - 2 * k < k := by omega
          simp [h1, h2, b1]; omega
    right_inv := fun i => by
      ext; dsimp only
      by_cases h1 : i.val < k
      · have a1 : ¬ 2 * k + i.val < k := by omega
        have a2 : ¬ 2 * k + i.val < 2 * k := by omega
        simp [h1, a1, a2]
      · by_cases h2 : i.val < 2 * k
        · simp [h1, h2]
        · have b1 : i.val - 2 * k < k := by omega
          simp [h1, h2, b1]; omega }

private def blockSwap23 (k : Nat) : Equiv.Perm (Fin (3 * k)) :=
  { toFun := fun i =>
      if h1 : i.val < k then ⟨i.val, by omega⟩
      else if h2 : i.val < 2 * k then ⟨k + i.val, by omega⟩
      else ⟨i.val - k, by omega⟩
    invFun := fun i =>
      if h1 : i.val < k then ⟨i.val, by omega⟩
      else if h2 : i.val < 2 * k then ⟨k + i.val, by omega⟩
      else ⟨i.val - k, by omega⟩
    left_inv := fun i => by
      ext; dsimp only
      by_cases h1 : i.val < k
      · simp [h1]
      · by_cases h2 : i.val < 2 * k
        · have a1 : ¬ k + i.val < k := by omega
          have a2 : ¬ k + i.val < 2 * k := by omega
          simp [h1, h2, a1, a2]
        · have b1 : ¬ i.val - k < k := by omega
          have b2 : i.val - k < 2 * k := by omega
          simp [h1, h2, b1, b2]; omega
    right_inv := fun i => by
      ext; dsimp only
      by_cases h1 : i.val < k
      · simp [h1]
      · by_cases h2 : i.val < 2 * k
        · have a1 : ¬ k + i.val < k := by omega
          have a2 : ¬ k + i.val < 2 * k := by omega
          simp [h1, h2, a1, a2]
        · have b1 : ¬ i.val - k < k := by omega
          have b2 : i.val - k < 2 * k := by omega
          simp [h1, h2, b1, b2]; omega }

private def permLinEquiv {n : Nat} (σ : Equiv.Perm (Fin n)) :
    (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2) :=
  LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) σ

private theorem vecZMod_comp_perm {n : Nat} (σ : Equiv.Perm (Fin n)) (x : Assignment n) :
    vecZMod (fun i => x (σ i)) = permLinEquiv σ (vecZMod x) :=
  rfl

private theorem bias_perm_invariance {n : Nat} (σ : Equiv.Perm (Fin n))
    (f : Assignment n → Bool) (V : LinearSubspace n) (a : Assignment n) :
    affBias (fun x => f (fun i => x (σ i))) V a =
      affBias f (V.map (permLinEquiv σ).toLinearMap) (fun i => a (σ i)) ∧
    subspaceDim (V.map (permLinEquiv σ).toLinearMap) = subspaceDim V := by
  classical
  let V' : LinearSubspace n := V.map (permLinEquiv σ).toLinearMap
  have hdim : subspaceDim V' = subspaceDim V :=
    LinearEquiv.finrank_map_eq (permLinEquiv σ) V
  refine ⟨?_, hdim⟩
  have hsum_V : ∀ (W : LinearSubspace n) (g : Assignment n → Bool) (b : Assignment n),
      affBias g W b =
        (2 ^ subspaceDim W : ℚ)⁻¹ *
          ∑ v ∈ Finset.univ.filter (fun v : Assignment n => vecZMod v ∈ W),
            boolSign ℚ g (vecXor b v) := by
    intro W g b
    rw [affBias_eq_avg]
    congr 1
    refine Finset.sum_bij (i := fun u _ => subspaceEmbed W u)
      (fun u _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, vecZMod_subspaceEmbed_mem W u⟩)
      (fun u₁ _ u₂ _ h => subspaceEmbed_injective W h)
      (fun v hv => by
        obtain ⟨u, hu⟩ := (mem_subspace_iff_exists_subspaceEmbed W v).mp (Finset.mem_filter.mp hv).2
        exact ⟨u, Finset.mem_univ _, hu⟩)
      (fun u _ => rfl)
  rw [hsum_V V (fun x => f (fun i => x (σ i))) a,
    hsum_V V' f (fun i => a (σ i)), hdim]
  congr 1
  refine Finset.sum_bij (i := fun v _ => (fun i => v (σ i)))
    (fun v hv => by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [vecZMod_comp_perm]
      exact Submodule.mem_map_of_mem (Finset.mem_filter.mp hv).2)
    (fun v₁ _ v₂ _ h => by
      funext j
      have hj := congrFun h (σ.symm j)
      simpa using hj)
    (fun v' hv' => by
      obtain ⟨w, hw, hweq⟩ := Submodule.mem_map.mp (Finset.mem_filter.mp hv').2
      refine ⟨zmodToVec w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hw⟩, ?_⟩
      apply vecZMod_injective
      rw [vecZMod_comp_perm]
      simpa using hweq)
    (fun v _ => rfl)

private noncomputable def proj3Lin (k : Nat) :
    (Fin (3 * k) → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2) where
  toFun w i := w ⟨2 * k + i.val, by omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def pairPad0Lin (k : Nat) :
    (Fin (2 * k) → ZMod 2) →ₗ[ZMod 2] (Fin (3 * k) → ZMod 2) where
  toFun xy i :=
    if h1 : i.val < k then xy ⟨i.val, by omega⟩
    else if h2 : i.val < 2 * k then xy ⟨k + (i.val - k), by omega⟩
    else 0
  map_add' u v := by
    ext i
    by_cases h1 : i.val < k
    · simp [h1]
    · by_cases h2 : i.val < 2 * k <;> simp [h1, h2]
  map_smul' c u := by
    ext i
    by_cases h1 : i.val < k
    · simp [h1]
    · by_cases h2 : i.val < 2 * k <;> simp [h1, h2]

private theorem pairPad0Lin_injective (k : Nat) : Function.Injective (pairPad0Lin k) := by
  intro u v huv
  ext j
  have hj := congrFun huv
  by_cases h : j.val < k
  · have h1 := hj ⟨j.val, by omega⟩
    simpa [pairPad0Lin, h] using h1
  · have hnot : ¬ j.val < k := h
    have hlt : j.val < 2 * k := j.isLt
    have h1 := hj ⟨j.val, by omega⟩
    have h2 : k + (j.val - k) = j.val := by omega
    simpa [pairPad0Lin, hnot, hlt, h2] using h1

private theorem pairPad0Lin_eq_vecZMod {k : Nat} (xy : Assignment (2 * k)) :
    pairPad0Lin k (vecZMod xy) =
      vecZMod (triplePack k (pairLeft xy) (pairRight xy) (vecZero k)) := by
  ext i
  by_cases h1 : i.val < k
  · simp [pairPad0Lin, vecZMod, triplePack, pairLeft, h1]
  · by_cases h2 : i.val < 2 * k
    · simp [pairPad0Lin, vecZMod, triplePack, pairRight, h1, h2]
    · simp [pairPad0Lin, vecZMod, triplePack, vecZero, h1, h2]

private theorem triple_proj3_eq_zero_iff {k : Nat} (w : Fin (3 * k) → ZMod 2) :
    proj3Lin k w = 0 ↔ ∃ xy : Fin (2 * k) → ZMod 2, pairPad0Lin k xy = w := by
  constructor
  · intro hw
    refine ⟨fun j => w ⟨j.val, by omega⟩, ?_⟩
    ext i
    dsimp only [pairPad0Lin]
    by_cases h1 : i.val < k
    · simp [h1]
    · by_cases h2 : i.val < 2 * k
      · simp [h1, h2, show k + (i.val - k) = i.val by omega]
      · have hw' := congrFun hw ⟨i.val - 2 * k, by omega⟩
        simp only [proj3Lin, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply,
          show 2 * k + (i.val - 2 * k) = i.val by omega] at hw'
        simp [h1, h2, hw']
  · rintro ⟨xy, rfl⟩
    ext i
    have h1 : ¬ 2 * k + i.val < k := by omega
    have h2 : ¬ 2 * k + i.val < 2 * k := by omega
    simp [proj3Lin, pairPad0Lin, h1, h2]

private theorem cubicTraceDAE_dirDeriv_a3_nonzero (k : Nat) (hk : 1 ≤ k) (c : Nat)
    {a : Assignment (3 * k)} (ha3 : triple3 a ≠ vecZero k)
    (V : LinearSubspace (3 * k)) (s₀ : Assignment (3 * k)) (hdim : 2 * k + c ≤ subspaceDim V) :
    |affBias (dirDeriv a (cubicTraceDAE k hk)) V s₀| ≤ (2 ^ c : ℚ)⁻¹ := by
  classical
  let _inst : Fintype (GF2 k) := Fintype.ofFinite (GF2 k)
  let pV : V →ₗ[ZMod 2] (Fin k → ZMod 2) := (proj3Lin k).comp V.subtype
  let Vxy : LinearSubspace (2 * k) := V.comap (pairPad0Lin k)
  let hker_equiv : Vxy ≃ₗ[ZMod 2] LinearMap.ker pV :=
    { toFun := fun u => ⟨⟨pairPad0Lin k u.1, u.2⟩, by
        rw [LinearMap.mem_ker]
        exact (triple_proj3_eq_zero_iff (pairPad0Lin k u.1)).mpr ⟨u.1, rfl⟩⟩
      invFun := fun v => ⟨fun j => v.1.1 ⟨j.val, by omega⟩, by
        change pairPad0Lin k (fun j => v.1.1 ⟨j.val, by omega⟩) ∈ V
        have hpeq : pairPad0Lin k (fun j => v.1.1 ⟨j.val, by omega⟩) = v.1.1 := by
          ext i
          dsimp only [pairPad0Lin]
          by_cases h1 : i.val < k
          · simp [h1]
          · by_cases h2 : i.val < 2 * k
            · simp [h1, h2, show k + (i.val - k) = i.val by omega]
            · have hv0 : proj3Lin k v.1.1 = 0 := LinearMap.mem_ker.mp v.2
              have hv' := congrFun hv0 ⟨i.val - 2 * k, by omega⟩
              simp only [proj3Lin, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply,
                show 2 * k + (i.val - 2 * k) = i.val by omega] at hv'
              simp [h1, h2, hv']
        rw [hpeq]
        exact v.1.2⟩
      left_inv := fun u => by
        ext j
        dsimp only [pairPad0Lin]
        by_cases h1 : j.val < k
        · simp [h1]
        · have hlt : j.val < 2 * k := j.isLt
          simp [h1, hlt, show k + (j.val - k) = j.val by omega]
      right_inv := fun v => by
        ext i
        dsimp only [pairPad0Lin]
        by_cases h1 : i.val < k
        · simp [h1]
        · by_cases h2 : i.val < 2 * k
          · simp [h1, h2, show k + (i.val - k) = i.val by omega]
          · have hv0 : proj3Lin k v.1.1 = 0 := LinearMap.mem_ker.mp v.2
            have hv' := congrFun hv0 ⟨i.val - 2 * k, by omega⟩
            simp only [proj3Lin, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply,
              show 2 * k + (i.val - 2 * k) = i.val by omega] at hv'
            simp [h1, h2, hv']
      map_add' := fun u₁ u₂ => by ext1; ext1; exact (pairPad0Lin k).map_add u₁.1 u₂.1
      map_smul' := fun r u => by ext1; ext1; exact (pairPad0Lin k).map_smul r u.1 }
  have hdim_ker : subspaceDim Vxy = Module.finrank (ZMod 2) (LinearMap.ker pV) :=
    hker_equiv.finrank_eq
  have hrn := LinearMap.finrank_range_add_finrank_ker pV
  have hrange_le : Module.finrank (ZMod 2) (LinearMap.range pV) ≤ k := by
    calc Module.finrank (ZMod 2) (LinearMap.range pV)
        ≤ Module.finrank (ZMod 2) (Fin k → ZMod 2) := Submodule.finrank_le _
      _ = k := Module.finrank_fin_fun (ZMod 2)
  have hVxy_dim : k + c ≤ subspaceDim Vxy := by
    have hV : Module.finrank (ZMod 2) V = subspaceDim V := rfl
    omega
  -- Express `affBias` as a sum over `V`, then partition by `pV v : LinearMap.range pV`.
  have hsum_V : affBias (dirDeriv a (cubicTraceDAE k hk)) V s₀ =
      (2 ^ subspaceDim V : ℚ)⁻¹ *
        ∑ v : V, boolSign ℚ (dirDeriv a (cubicTraceDAE k hk)) (vecXor s₀ (zmodToVec v.1)) := by
    rw [affBias_eq_avg]
    congr 1
    let φ : Assignment (subspaceDim V) ≃ V :=
      (vecZModEquiv (subspaceDim V)).trans
        (PNP.HHLAffineSubspaceFourierCore.subspaceLinearEquiv V).toEquiv
    rw [← Equiv.sum_comp φ]
    rfl
  rw [hsum_V]
  have hfib : ∑ v : V, boolSign ℚ (dirDeriv a (cubicTraceDAE k hk)) (vecXor s₀ (zmodToVec v.1)) =
      ∑ r : LinearMap.range pV,
        ∑ v ∈ Finset.univ.filter (fun v : V => pV v = r.1),
          boolSign ℚ (dirDeriv a (cubicTraceDAE k hk)) (vecXor s₀ (zmodToVec v.1)) := by
    rw [← Finset.sum_fiberwise (Finset.univ : Finset V) (fun v => pV.rangeRestrict v)]
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 1
    ext v
    simp [Subtype.ext_iff]
  let ha1 : GF2 k := vecToGF2 k hk (triple1 a)
  let ha2 : GF2 k := vecToGF2 k hk (triple2 a)
  let ha3_gf : GF2 k := vecToGF2 k hk (triple3 a)
  have ha3_ne : ha3_gf ≠ 0 := by
    intro h0
    apply ha3
    apply (vecToGF2_bijective k hk).injective
    simpa [ha3_gf, vecToGF2_zero] using h0
  have hfib_bound : ∀ r : LinearMap.range pV,
      |∑ v ∈ Finset.univ.filter (fun v : V => pV v = r.1),
        boolSign ℚ (dirDeriv a (cubicTraceDAE k hk)) (vecXor s₀ (zmodToVec v.1))| ≤
      (2 ^ subspaceDim Vxy : ℚ) * (2 ^ c : ℚ)⁻¹ := by
    intro r
    obtain ⟨v₀, hv₀⟩ := r.2
    let s₀' := vecXor s₀ (zmodToVec v₀.1)
    let z₀ : Assignment k := triple3 s₀'
    let Z₀ : GF2 k := vecToGF2 k hk z₀
    let a_xy : Assignment (2 * k) := pairPack k (triple1 s₀') (triple2 s₀')
    let c₁ : GF2 k := ha2 * (Z₀ + ha3_gf)
    let c₂ : GF2 k := ha1 * (Z₀ + ha3_gf)
    let c₃ : GF2 k := ha1 * ha2 * (Z₀ + ha3_gf)
    have hsum_f : ∑ v ∈ Finset.univ.filter (fun v : V => pV v = r.1),
          boolSign ℚ (dirDeriv a (cubicTraceDAE k hk)) (vecXor s₀ (zmodToVec v.1)) =
        ∑ u : Vxy, boolSign ℚ (quadTraceFn k hk ha3_gf c₁ c₂ c₃)
          (vecXor a_xy (zmodToVec u.1)) := by
      refine Finset.sum_bij
        (i := fun v hv => hker_equiv.symm ⟨v - v₀, by
          rw [LinearMap.mem_ker, map_sub]
          have hv' : pV v = r.1 := (Finset.mem_filter.mp hv).2
          rw [hv', hv₀, sub_self]⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun v₁ _ v₂ _ h => by
          have hsub : v₁ - v₀ = v₂ - v₀ := by
            have := congrArg hker_equiv h
            simp only [LinearEquiv.apply_symm_apply, Subtype.mk.injEq] at this
            exact this
          exact sub_left_injective hsub)
        (fun u _ => by
          refine ⟨v₀ + (hker_equiv u).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · rw [map_add, hv₀, LinearMap.mem_ker.mp (hker_equiv u).2, add_zero]
          · exact hker_equiv.symm_apply_eq.mpr
              (Subtype.ext (add_sub_cancel_left v₀ (hker_equiv u).1)))
        (fun v hv => ?_)
      have hveq : v = v₀ + (hker_equiv (hker_equiv.symm ⟨v - v₀, by
          rw [LinearMap.mem_ker, map_sub, (Finset.mem_filter.mp hv).2, hv₀, sub_self]⟩)).1 := by
        rw [hker_equiv.apply_symm_apply]
        exact (add_sub_cancel v₀ v).symm
      set u : Vxy := hker_equiv.symm ⟨v - v₀, by
        rw [LinearMap.mem_ker, map_sub, (Finset.mem_filter.mp hv).2, hv₀, sub_self]⟩
      have hv_eq : zmodToVec v.1 =
          vecXor (zmodToVec v₀.1)
            (triplePack k (pairLeft (zmodToVec u.1)) (pairRight (zmodToVec u.1)) (vecZero k)) := by
        apply vecZMod_injective
        have hv1 : vecZMod (zmodToVec v.1) = v.1 := (vecZModEquiv (3 * k)).right_inv v.1
        have hv0 : vecZMod (zmodToVec v₀.1) = v₀.1 := (vecZModEquiv (3 * k)).right_inv v₀.1
        have hu1 : vecZMod (zmodToVec u.1) = u.1 := (vecZModEquiv (2 * k)).right_inv u.1
        rw [hv1, vecZMod_xor, hv0, ← pairPad0Lin_eq_vecZMod, hu1, hveq]
        rfl
      have hw_eq : vecXor s₀ (zmodToVec v.1) =
          triplePack k
            (vecXor (triple1 s₀') (pairLeft (zmodToVec u.1)))
            (vecXor (triple2 s₀') (pairRight (zmodToVec u.1)))
            z₀ := by
        rw [hv_eq, ← vecXor_assoc]
        change vecXor s₀'
          (triplePack k (pairLeft (zmodToVec u.1)) (pairRight (zmodToVec u.1)) (vecZero k)) = _
        conv_lhs => rw [← triplePack_123 s₀']
        rw [triplePack_xor, vecXor_zero_right]
      have hderiv : dirDeriv a (cubicTraceDAE k hk) (vecXor s₀ (zmodToVec v.1)) =
          quadTraceFn k hk ha3_gf c₁ c₂ c₃ (vecXor a_xy (zmodToVec u.1)) := by
        rw [hw_eq]
        dsimp only [dirDeriv, cubicTraceDAE, quadTraceFn]
        have hxy1 : pairLeft (vecXor a_xy (zmodToVec u.1)) =
            vecXor (triple1 s₀') (pairLeft (zmodToVec u.1)) := by
          ext i; simp [a_xy, pairLeft, pairPack, vecXor, triple1, i.isLt]
        have hxy2 : pairRight (vecXor a_xy (zmodToVec u.1)) =
            vecXor (triple2 s₀') (pairRight (zmodToVec u.1)) := by
          ext i
          have hnot : ¬ k + i.val < k := by omega
          simp [a_xy, pairRight, pairPack, vecXor, triple2, hnot]
        rw [hxy1, hxy2]
        conv_lhs => rw [← triplePack_123 a]
        rw [triplePack_xor]
        simp only [triple1_pack, triple2_pack, triple3_pack, vecToGF2_xor]
        rw [← traceBool_add]
        congr 1
        set X' := vecToGF2 k hk (triple1 s₀') + vecToGF2 k hk (pairLeft (zmodToVec u.1))
        set Y' := vecToGF2 k hk (triple2 s₀') + vecToGF2 k hk (pairRight (zmodToVec u.1))
        have hchar : ∀ t : GF2 k, t + t = 0 := add_self_gf2
        calc (X' + ha1) * (Y' + ha2) * (Z₀ + ha3_gf) + X' * Y' * Z₀
            = (X' * Y' * Z₀ + X' * Y' * Z₀) +
                (ha3_gf * X' * Y' + ha2 * (Z₀ + ha3_gf) * X' + ha1 * (Z₀ + ha3_gf) * Y' +
                  ha1 * ha2 * (Z₀ + ha3_gf)) := by ring
          _ = 0 + (ha3_gf * X' * Y' + c₁ * X' + c₂ * Y' + c₃) := by rw [hchar]
          _ = ha3_gf * X' * Y' + c₁ * X' + c₂ * Y' + c₃ := zero_add _
      simp only [boolSign, hderiv]
    rw [hsum_f]
    have hVxy_bias : affBias (quadTraceFn k hk ha3_gf c₁ c₂ c₃) Vxy a_xy =
        (2 ^ subspaceDim Vxy : ℚ)⁻¹ *
          ∑ u : Vxy, boolSign ℚ (quadTraceFn k hk ha3_gf c₁ c₂ c₃)
            (vecXor a_xy (zmodToVec u.1)) := by
      rw [affBias_eq_avg]
      congr 1
      let φ : Assignment (subspaceDim Vxy) ≃ Vxy :=
        (vecZModEquiv (subspaceDim Vxy)).trans
          (PNP.HHLAffineSubspaceFourierCore.subspaceLinearEquiv Vxy).toEquiv
      rw [← Equiv.sum_comp φ]
      rfl
    have hSumEq : ∑ u : Vxy, boolSign ℚ (quadTraceFn k hk ha3_gf c₁ c₂ c₃)
          (vecXor a_xy (zmodToVec u.1)) =
        (2 ^ subspaceDim Vxy : ℚ) * affBias (quadTraceFn k hk ha3_gf c₁ c₂ c₃) Vxy a_xy := by
      rw [hVxy_bias, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    rw [hSumEq, abs_mul, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left
      (gpt22_lemma14_quad_trace_extractor k hk c ha3_ne c₁ c₂ c₃ Vxy a_xy hVxy_dim)
      (by positivity)
  have hcard_range : (Fintype.card (LinearMap.range pV) : ℚ) =
      (2 ^ Module.finrank (ZMod 2) (LinearMap.range pV) : ℚ) := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.range pV), ZMod.card 2]
    norm_cast
  have hpow_split : (2 ^ Module.finrank (ZMod 2) (LinearMap.range pV) : ℚ) *
      (2 ^ subspaceDim Vxy : ℚ) = (2 ^ subspaceDim V : ℚ) := by
    rw [← pow_add, hdim_ker, hrn]
  rw [abs_mul, abs_of_pos (by positivity), hfib]
  have htri : |∑ r : LinearMap.range pV,
      ∑ v ∈ Finset.univ.filter (fun v : V => pV v = r.1),
        boolSign ℚ (dirDeriv a (cubicTraceDAE k hk)) (vecXor s₀ (zmodToVec v.1))| ≤
      ∑ r : LinearMap.range pV,
        |∑ v ∈ Finset.univ.filter (fun v : V => pV v = r.1),
          boolSign ℚ (dirDeriv a (cubicTraceDAE k hk)) (vecXor s₀ (zmodToVec v.1))| :=
    Finset.abs_sum_le_sum_abs _ _
  have hsum_bd : ∑ r : LinearMap.range pV,
      |∑ v ∈ Finset.univ.filter (fun v : V => pV v = r.1),
        boolSign ℚ (dirDeriv a (cubicTraceDAE k hk)) (vecXor s₀ (zmodToVec v.1))| ≤
      (2 ^ subspaceDim V : ℚ) * (2 ^ c : ℚ)⁻¹ := by
    calc ∑ r : LinearMap.range pV,
          |∑ v ∈ Finset.univ.filter (fun v : V => pV v = r.1),
            boolSign ℚ (dirDeriv a (cubicTraceDAE k hk)) (vecXor s₀ (zmodToVec v.1))|
        ≤ ∑ _r : LinearMap.range pV, (2 ^ subspaceDim Vxy : ℚ) * (2 ^ c : ℚ)⁻¹ :=
          Finset.sum_le_sum fun r _ => hfib_bound r
      _ = (Fintype.card (LinearMap.range pV) : ℚ) *
            ((2 ^ subspaceDim Vxy : ℚ) * (2 ^ c : ℚ)⁻¹) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ((2 ^ Module.finrank (ZMod 2) (LinearMap.range pV) : ℚ) *
            (2 ^ subspaceDim Vxy : ℚ)) * (2 ^ c : ℚ)⁻¹ := by
          rw [hcard_range]; ring
      _ = (2 ^ subspaceDim V : ℚ) * (2 ^ c : ℚ)⁻¹ := by rw [hpow_split]
  calc (2 ^ subspaceDim V : ℚ)⁻¹ *
        |∑ r : LinearMap.range pV,
          ∑ v ∈ Finset.univ.filter (fun v : V => pV v = r.1),
            boolSign ℚ (dirDeriv a (cubicTraceDAE k hk)) (vecXor s₀ (zmodToVec v.1))|
      ≤ (2 ^ subspaceDim V : ℚ)⁻¹ * ((2 ^ subspaceDim V : ℚ) * (2 ^ c : ℚ)⁻¹) :=
        mul_le_mul_of_nonneg_left (htri.trans hsum_bd) (by positivity)
    _ = (2 ^ c : ℚ)⁻¹ := by rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

private theorem blockSwap13_triple1 {k : Nat} (w : Assignment (3 * k)) :
    triple1 (fun i => w (blockSwap13 k i)) = triple3 w := by
  ext i
  dsimp only [triple1, triple3, blockSwap13]
  simp [i.isLt]

private theorem blockSwap13_triple2 {k : Nat} (w : Assignment (3 * k)) :
    triple2 (fun i => w (blockSwap13 k i)) = triple2 w := by
  ext i
  have h1 : ¬ k + i.val < k := by omega
  have h2 : k + i.val < 2 * k := by omega
  simp [triple2, blockSwap13, h1, h2]

private theorem blockSwap13_triple3 {k : Nat} (w : Assignment (3 * k)) :
    triple3 (fun i => w (blockSwap13 k i)) = triple1 w := by
  ext i
  have h1 : ¬ 2 * k + i.val < k := by omega
  have h2 : ¬ 2 * k + i.val < 2 * k := by omega
  simp only [triple3, triple1, blockSwap13, Equiv.coe_fn_mk, h1, ↓reduceDIte, h2]
  congr 1; ext; dsimp only; omega

private theorem blockSwap23_triple1 {k : Nat} (w : Assignment (3 * k)) :
    triple1 (fun i => w (blockSwap23 k i)) = triple1 w := by
  ext i
  dsimp only [triple1, blockSwap23]
  simp [i.isLt]

private theorem blockSwap23_triple2 {k : Nat} (w : Assignment (3 * k)) :
    triple2 (fun i => w (blockSwap23 k i)) = triple3 w := by
  ext i
  have h1 : ¬ k + i.val < k := by omega
  have h2 : k + i.val < 2 * k := by omega
  simp only [triple2, triple3, blockSwap23, Equiv.coe_fn_mk, h1, ↓reduceDIte, h2]
  congr 1; ext; dsimp only; omega

private theorem blockSwap23_triple3 {k : Nat} (w : Assignment (3 * k)) :
    triple3 (fun i => w (blockSwap23 k i)) = triple2 w := by
  ext i
  have h1 : ¬ 2 * k + i.val < k := by omega
  have h2 : ¬ 2 * k + i.val < 2 * k := by omega
  simp only [triple3, triple2, blockSwap23, Equiv.coe_fn_mk, h1, ↓reduceDIte, h2]
  congr 1; ext; dsimp only; omega

private theorem cubicTraceDAE_perm13 {k : Nat} (hk : 1 ≤ k) (w : Assignment (3 * k)) :
    cubicTraceDAE k hk (fun i => w (blockSwap13 k i)) = cubicTraceDAE k hk w := by
  dsimp only [cubicTraceDAE]
  rw [blockSwap13_triple1, blockSwap13_triple2, blockSwap13_triple3]
  congr 1; ring

private theorem cubicTraceDAE_perm23 {k : Nat} (hk : 1 ≤ k) (w : Assignment (3 * k)) :
    cubicTraceDAE k hk (fun i => w (blockSwap23 k i)) = cubicTraceDAE k hk w := by
  dsimp only [cubicTraceDAE]
  rw [blockSwap23_triple1, blockSwap23_triple2, blockSwap23_triple3]
  congr 1; ring

/-- **Theorem 15 (`gpt22_thm15_cubic_trace_dae`):**
For every `1 ≤ k` and `c : Nat`, the explicit cubic finite-field trace function
`cubicTraceDAE k hk (x, y, z) = Tr(ϕ(x) · ϕ(y) · ϕ(z))` on `3 * k` bits is a
`(2 * k + c, 2 ^ (-c))`-directional affine extractor. -/
theorem gpt22_thm15_cubic_trace_dae (k : Nat) (hk : 1 ≤ k) (c : Nat) :
    IsDirectionalAffineExtractor (3 * k) (2 * k + c) ((2 ^ c : ℚ)⁻¹) (cubicTraceDAE k hk) := by
  intro a ha V s₀ hdim
  by_cases ha3 : triple3 a ≠ vecZero k
  · exact cubicTraceDAE_dirDeriv_a3_nonzero k hk c ha3 V s₀ hdim
  · have ha3' : triple3 a = vecZero k := by by_contra h; exact ha3 h
    by_cases ha2 : triple2 a ≠ vecZero k
    · let a' : Assignment (3 * k) := fun i => a (blockSwap23 k i)
      have ha'3 : triple3 a' ≠ vecZero k := by
        simpa [a', blockSwap23_triple3] using ha2
      have hbias := bias_perm_invariance (blockSwap23 k) (dirDeriv a' (cubicTraceDAE k hk)) V s₀
      have hderiv : (fun x : Assignment (3 * k) =>
          dirDeriv a' (cubicTraceDAE k hk) (fun i => x (blockSwap23 k i))) =
          dirDeriv a (cubicTraceDAE k hk) := by
        funext x
        dsimp only [dirDeriv]
        have hL : (fun i => vecXor x a (blockSwap23 k i)) =
            vecXor (fun i => x (blockSwap23 k i)) a' := rfl
        rw [← hL, cubicTraceDAE_perm23 hk, cubicTraceDAE_perm23 hk]
      rw [← hderiv, hbias.1]
      exact cubicTraceDAE_dirDeriv_a3_nonzero k hk c ha'3 _ _ (by rw [hbias.2]; exact hdim)
    · have ha2' : triple2 a = vecZero k := by by_contra h; exact ha2 h
      have ha1 : triple1 a ≠ vecZero k := by
        intro h1
        apply ha
        rw [← triplePack_123 a, h1, ha2', ha3']
        funext i
        dsimp only [triplePack, vecZero]
        split_ifs <;> rfl
      let a' : Assignment (3 * k) := fun i => a (blockSwap13 k i)
      have ha'3 : triple3 a' ≠ vecZero k := by
        simpa [a', blockSwap13_triple3] using ha1
      have hbias := bias_perm_invariance (blockSwap13 k) (dirDeriv a' (cubicTraceDAE k hk)) V s₀
      have hderiv : (fun x : Assignment (3 * k) =>
          dirDeriv a' (cubicTraceDAE k hk) (fun i => x (blockSwap13 k i))) =
          dirDeriv a (cubicTraceDAE k hk) := by
        funext x
        dsimp only [dirDeriv]
        have hL : (fun i => vecXor x a (blockSwap13 k i)) =
            vecXor (fun i => x (blockSwap13 k i)) a' := rfl
        rw [← hL, cubicTraceDAE_perm13 hk, cubicTraceDAE_perm13 hk]
      rw [← hderiv, hbias.1]
      exact cubicTraceDAE_dirDeriv_a3_nonzero k hk c ha'3 _ _ (by rw [hbias.2]; exact hdim)

/-- **Theorem 15 Disperser Corollary:** for every `1 ≤ k`, `cubicTraceDAE k hk` is a
`(2 * k + 1)`-directional affine disperser. -/
theorem gpt22_thm15_cubic_trace_disperser (k : Nat) (hk : 1 ≤ k) :
    IsDirectionalAffineDisperser (3 * k) (2 * k + 1) (cubicTraceDAE k hk) :=
  isDirectionalAffineExtractor_to_disperser (by norm_num : (2 ^ 1 : ℚ)⁻¹ < 1)
    (gpt22_thm15_cubic_trace_dae k hk 1)

end PNP.GPT22DirectionalAffineExtractorCore
