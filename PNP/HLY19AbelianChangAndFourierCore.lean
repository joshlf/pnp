/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ConicalJuntaAndNonnegRankCore
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Finite Abelian Harmonic Analysis, Inlined Chang's Lemma, AM–GM Decay, & Yao Minimax

This module establishes the finite abelian Fourier-analytic and LP-duality toolkit underlying
Hosseini, Lovett, and Yaroslavtsev (*Optimality of Linear Sketching Under Modular Updates*,
*CCC 2019*, LIPIcs Vol. 137, Art. 13, `doi:10.4230/LIPIcs.CCC.2019.13`,
`doi:10.48550/arXiv.1809.09063`):

1. **Finite Abelian Fourier Analysis & Pontryagin Annihilator Duality:**
   - Defines character transforms `abelianFourierCoeff`, group convolution `abelianConv`
     (`𝔼_y [f(y) g(x - y)]`), normalized subset indicators `normIndG`, and annihilator
     subgroups `annihilatorSubgroup Γ`.
   - Proves character orthogonality (`sum_char_eq_ite`, `sum_dualChar_eq_ite`), Fourier inversion
     (`abelianFourier_inversion`), convolution multiplicativity (`abelianFourierCoeff_conv`),
     subgroup-indicator transforms (`abelianFourierCoeff_normInd_subgroup`), exact Pontryagin
     quotient cardinality `|G / Γ⊥| = |⟨Γ⟩|` (`annihilatorSubgroup_card_quotient`), and the
     bounded-exponent bound `|G / Γ⊥| ≤ m ^ |Γ₀|` (`card_quotient_annihilator_le_exponent_pow`).
2. **Inlined 6-Line General Finite-Abelian Chang's Lemma (`[HLY19-E3]`):**
   - Defines `IsDissociated` via `{-1, 0, 1}` character relations and proves the Riesz product
     expectation identity `𝔼_{x ∈ G}[∏_{γ ∈ Γ} (1 + Re(b_γ γ(x)))] = 1` (`rieszProd_expect_eq_one`)
     together with `log(1 + u) ≥ u - u²` on `[-1/2, 1/2]` (`log_one_add_ge_sub_sq`).
   - Derives `∑_{γ ∈ Γ} ‖φ̂_A(γ)‖² ≤ 4 ln(1 / α)` (`abelian_chang_lemma`) with zero external
     citations, plus concrete `ZMod 4` phase-sign and `ZMod 3` non-dissociated witnesses.
3. **AM–GM Fourier Decay & Claim 11 Markov Counterexample (`[HLY19-E1]`):**
   - Exhibits `claim11_markov_counterexample` refuting the published Markov coordinate-count claim
     at `u = (51/100, 51/100, 51/100, 46/100)` (`∑ u_i < 2` yet only `1 < 2` entry is `≤ 1/2`).
   - Proves the tighter elementary AM–GM decay (`am_gm_prod_le`, `claim20_abelian_multiconv_fourier_decay`)
     giving `2^{-N/4}` error decay (squaring the published `2^{-N/8}` rate).
4. **Zero-Black-Box Finite-LP Yao Minimax (`[HLY19-E6]`):**
   - Proves `yao_minimax_farkas` over `ℝ` directly from
     `PNP.ConicalJuntaAndNonnegRankCore.farkas_cone_dichotomy`, specializing to both exact Boolean
     protocols (`yao_minimax_exact_bool`) and finite-grid `Q_M`-discretized `ℓ₂` losses
     (`yao_minimax_l2_grid`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.HLY19AbelianChangAndFourierCore

open scoped BigOperators
open PNP.ConicalJuntaAndNonnegRankCore (InCone vecDot farkas_cone_dichotomy)

/-! ## Section 1: Finite Abelian Characters, Orthogonality, Inversion, & Convolution -/

section AbelianFourier

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Coerce a circle-valued character `γ : AddChar G Circle` at `x : G` to `ℂ`. -/
noncomputable def charVal (γ : AddChar G Circle) (x : G) : ℂ :=
  ((γ x : Circle) : ℂ)

/-- Complex modulus of any character value equals `1`. -/
@[simp] theorem norm_charVal (γ : AddChar G Circle) (x : G) :
    ‖charVal γ x‖ = 1 :=
  Circle.norm_coe (γ x)

/-- Trivial character evaluates to `1`. -/
@[simp] theorem charVal_zero_left (x : G) : charVal (0 : AddChar G Circle) x = 1 := by
  simp [charVal]

/-- Every character maps `0 : G` to `1`. -/
@[simp] theorem charVal_zero_right (γ : AddChar G Circle) : charVal γ 0 = 1 := by
  simp [charVal]

/-- Character multiplicativity in the group element `γ(x + y) = γ(x) γ(y)`. -/
theorem charVal_add_right (γ : AddChar G Circle) (x y : G) :
    charVal γ (x + y) = charVal γ x * charVal γ y := by
  simp [charVal, AddChar.map_add_eq_mul]

/-- Character multiplicativity in the character `((γ₁ + γ₂) x) = γ₁(x) γ₂(x)`. -/
theorem charVal_add_left (γ₁ γ₂ : AddChar G Circle) (x : G) :
    charVal (γ₁ + γ₂) x = charVal γ₁ x * charVal γ₂ x := by
  simp [charVal]

/-- Complex conjugation negates the character argument: `star (γ x) = γ (-x)`. -/
theorem star_charVal (γ : AddChar G Circle) (x : G) :
    starRingEnd ℂ (charVal γ x) = charVal γ (-x) := by
  unfold charVal
  rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

/-- Complex conjugation also negates the character: `star (γ x) = (-γ) x`. -/
theorem star_charVal_eq_neg (γ : AddChar G Circle) (x : G) :
    starRingEnd ℂ (charVal γ x) = charVal (-γ) x := by
  rw [star_charVal]
  rfl

/-- Integer multiple of a character matches group negation/multiplication:
`charVal (k • γ) x = charVal γ (k • x)`. -/
theorem charVal_zsmul (k : ℤ) (γ : AddChar G Circle) (x : G) :
    charVal (k • γ) x = (charVal γ x) ^ k := by
  simp [charVal]

/-- Canonical equivalence between `AddChar G Circle` and `Multiplicative G →* Circleˣ`. -/
noncomputable def addCharEquivUnitsHom (G : Type*) [AddCommGroup G] :
    AddChar G Circle ≃* (Multiplicative G →* Circleˣ) where
  toFun γ := (toUnits : Circle ≃* Circleˣ).toMonoidHom.comp γ.toMonoidHom
  invFun φ := AddChar.toMonoidHomEquiv.symm
    ((toUnits : Circle ≃* Circleˣ).symm.toMonoidHom.comp φ)
  left_inv γ := AddChar.ext _ _ fun _ => rfl
  right_inv φ := MonoidHom.ext fun _ => Units.ext rfl
  map_mul' γ₁ γ₂ := by
    ext x
    simp

-- `AddChar G Circle` is finite whenever `G` is finite.
noncomputable instance instFiniteAddCharCircle : Finite (AddChar G Circle) := by
  have : NeZero (Monoid.exponent (Multiplicative G)) :=
    ⟨Monoid.exponent_ne_zero_of_finite⟩
  obtain ⟨e⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity
    (Multiplicative G) Circle
  exact Finite.of_equiv (Multiplicative G)
    ((addCharEquivUnitsHom G).toEquiv.trans e.toEquiv).symm

-- Canonical `Fintype` instance on `AddChar G Circle` for finite `G`.
noncomputable instance instFintypeAddCharCircle : Fintype (AddChar G Circle) :=
  Fintype.ofFinite (AddChar G Circle)

/-- Exact cardinality equality `|AddChar G Circle| = |G|`. -/
theorem card_addCharCircle :
    Fintype.card (AddChar G Circle) = Fintype.card G := by
  have : NeZero (Monoid.exponent (Multiplicative G)) :=
    ⟨Monoid.exponent_ne_zero_of_finite⟩
  obtain ⟨e⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity
    (Multiplicative G) Circle
  have hnat : Nat.card (AddChar G Circle) = Nat.card (Multiplicative G) :=
    Nat.card_congr ((addCharEquivUnitsHom G).toEquiv.trans e.toEquiv)
  simpa [Nat.card_eq_fintype_card] using hnat

/-- Injectivity of evaluation of characters: if `∀ γ, γ x = γ y`, then `x = y`. -/
theorem eq_of_forall_charVal_eq {x y : G}
    (h : ∀ γ : AddChar G Circle, γ x = γ y) : x = y := by
  have : NeZero (Monoid.exponent (Multiplicative G)) :=
    ⟨Monoid.exponent_ne_zero_of_finite⟩
  have h' : ∀ φ : Multiplicative G →* Circleˣ,
      φ (Multiplicative.ofAdd x) = φ (Multiplicative.ofAdd y) := by
    intro φ
    have hγ := h ((addCharEquivUnitsHom G).symm φ)
    dsimp [addCharEquivUnitsHom] at hγ
    exact Units.ext hγ
  have hmul := (CommGroup.forall_apply_eq_apply_iff (G := Multiplicative G)
    (M := Circle)).mp h'
  exact Multiplicative.ofAdd.injective hmul

/-- Character sum orthogonality over `x ∈ G`: `∑ x, γ(x) = |G|` if `γ = 0`, else `0`. -/
theorem sum_charVal_eq_ite (γ : AddChar G Circle) :
    (∑ x : G, charVal γ x) = if γ = 0 then (Fintype.card G : ℂ) else 0 := by
  let ψ : AddChar G ℂ := Circle.coeHom.compAddChar γ
  have h : ψ = 0 ↔ γ = 0 := by
    rw [← AddChar.one_eq_zero, ← AddChar.one_eq_zero]
    constructor
    · intro hψ
      ext x
      exact DFunLike.ext_iff.mp hψ x
    · rintro rfl
      rfl
  have h1 : (∑ x : G, charVal γ x) = ∑ x : G, ψ x := rfl
  rw [h1, AddChar.sum_eq_ite ψ]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (h.mp h1) h2
  · exact absurd (h.mpr h2) h1
  · rfl

/-- Dual character sum orthogonality over `γ ∈ AddChar G Circle`:
`∑ γ, γ(x) = |G|` if `x = 0`, else `0`. -/
theorem sum_dualCharVal_eq_ite (x : G) :
    (∑ γ : AddChar G Circle, charVal γ x) =
      if x = 0 then (Fintype.card G : ℂ) else 0 := by
  let eval : AddChar (AddChar G Circle) ℂ :=
    Circle.coeHom.compAddChar (AddChar.doubleDualEmb x)
  have hev : eval = 0 ↔ x = 0 := by
    rw [← AddChar.one_eq_zero]
    constructor
    · intro h0
      apply eq_of_forall_charVal_eq
      intro γ
      have hx := DFunLike.ext_iff.mp h0 γ
      have hsub : (γ x : ℂ) = ((1 : Circle) : ℂ) := hx
      exact (Subtype.ext hsub).trans γ.map_zero_eq_one.symm
    · rintro rfl
      ext γ
      simp [eval]
  have h1 : (∑ γ : AddChar G Circle, charVal γ x) = ∑ γ : AddChar G Circle, eval γ := rfl
  rw [h1, AddChar.sum_eq_ite eval]
  have hcard : ((Fintype.card (AddChar G Circle) : ℕ) : ℂ) = (Fintype.card G : ℂ) := by
    rw [card_addCharCircle]
  split_ifs with h1 h2 h2
  · exact hcard
  · exact absurd (hev.mp h1) h2
  · exact absurd (hev.mpr h2) h1
  · rfl

/-- Finite abelian Fourier coefficient `f̂(γ) = |G|⁻¹ ∑_{x ∈ G} f(x) · conj(γ(x))`. -/
noncomputable def abelianFourierCoeff (f : G → ℂ) (γ : AddChar G Circle) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ x : G, f x * starRingEnd ℂ (charVal γ x)

/-- Finite abelian convolution `(f * g)(x) = |G|⁻¹ ∑_{y ∈ G} f(y) g(x - y)`. -/
noncomputable def abelianConv (f g : G → ℂ) (x : G) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ y : G, f y * g (x - y)

/-- Normalized subset indicator `φ_A(x) = |G| / |A|` for `x ∈ A`, `0` otherwise. -/
noncomputable def normIndG (G : Type*) [Fintype G] [DecidableEq G]
    (A : Finset G) (x : G) : ℝ :=
  if x ∈ A then (Fintype.card G : ℝ) / (A.card : ℝ) else 0

/-- Exact Fourier inversion formula `f(x) = ∑_{γ} f̂(γ) γ(x)`. -/
theorem abelianFourier_inversion (f : G → ℂ) (x : G) :
    f x = ∑ γ : AddChar G Circle, abelianFourierCoeff f γ * charVal γ x := by
  have hG : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  symm
  calc
    ∑ γ : AddChar G Circle, abelianFourierCoeff f γ * charVal γ x
        = (Fintype.card G : ℂ)⁻¹ * ∑ γ : AddChar G Circle, ∑ y : G,
            f y * (starRingEnd ℂ (charVal γ y) * charVal γ x) := by
          simp only [abelianFourierCoeff, Finset.mul_sum]
          refine Finset.sum_congr rfl fun γ _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ => ?_
          ring
    _ = (Fintype.card G : ℂ)⁻¹ * ∑ y : G, f y *
          ∑ γ : AddChar G Circle, charVal γ (x - y) := by
          rw [Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun γ _ => ?_
          rw [star_charVal, sub_eq_add_neg, charVal_add_right]
          ring
    _ = (Fintype.card G : ℂ)⁻¹ * ∑ y : G,
          f y * (if x - y = 0 then (Fintype.card G : ℂ) else 0) := by
          congr 1
          refine Finset.sum_congr rfl fun y _ => by rw [sum_dualCharVal_eq_ite]
    _ = (Fintype.card G : ℂ)⁻¹ * (f x * (Fintype.card G : ℂ)) := by
          congr 1
          have hsub : ∀ y : G,
              (f y * (if x - y = 0 then (Fintype.card G : ℂ) else 0)) =
              if y = x then f x * (Fintype.card G : ℂ) else 0 := by
            intro y
            by_cases hy : y = x
            · subst hy; simp
            · have hne : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
              simp [hy, hne]
          simp_rw [hsub]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    _ = f x := by
          calc (Fintype.card G : ℂ)⁻¹ * (f x * (Fintype.card G : ℂ))
              = f x * ((Fintype.card G : ℂ)⁻¹ * (Fintype.card G : ℂ)) := by ring
            _ = f x := by rw [inv_mul_cancel₀ hG, mul_one]

/-- Convolution theorem `(f * g)̂(γ) = f̂(γ) · ĝ(γ)`. -/
theorem abelianFourierCoeff_conv (f g : G → ℂ) (γ : AddChar G Circle) :
    abelianFourierCoeff (abelianConv f g) γ =
      abelianFourierCoeff f γ * abelianFourierCoeff g γ := by
  unfold abelianFourierCoeff abelianConv
  have hinner : ∀ x : G,
      ((Fintype.card G : ℂ)⁻¹ * ∑ y : G, f y * g (x - y)) * starRingEnd ℂ (charVal γ x) =
      (Fintype.card G : ℂ)⁻¹ * ∑ y : G, f y * (g (x - y) * starRingEnd ℂ (charVal γ x)) := by
    intro x
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  calc
    (Fintype.card G : ℂ)⁻¹ * ∑ x : G,
        ((Fintype.card G : ℂ)⁻¹ * ∑ y : G, f y * g (x - y)) * starRingEnd ℂ (charVal γ x)
        = (Fintype.card G : ℂ)⁻¹ * ((Fintype.card G : ℂ)⁻¹ *
            ∑ x : G, ∑ y : G, f y * (g (x - y) * starRingEnd ℂ (charVal γ x))) := by
          simp_rw [hinner, ← Finset.mul_sum]
    _ = (Fintype.card G : ℂ)⁻¹ * (Fintype.card G : ℂ)⁻¹ *
          ∑ y : G, f y * ∑ x : G, g (x - y) * starRingEnd ℂ (charVal γ x) := by
          rw [Finset.sum_comm, ← mul_assoc]
          congr 1
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
    _ = (Fintype.card G : ℂ)⁻¹ * (Fintype.card G : ℂ)⁻¹ *
          ∑ y : G, f y * (starRingEnd ℂ (charVal γ y) *
            ∑ z : G, g z * starRingEnd ℂ (charVal γ z)) := by
          congr 1
          refine Finset.sum_congr rfl fun y _ => ?_
          congr 1
          rw [Finset.mul_sum]
          refine Fintype.sum_equiv (Equiv.subRight y) _ _ fun x => ?_
          have hx : charVal γ x = charVal γ y * charVal γ (x - y) := by
            rw [← charVal_add_right]
            congr 1
            abel
          rw [hx, map_mul]
          simp only [Equiv.subRight_apply]
          ring
    _ = ((Fintype.card G : ℂ)⁻¹ * ∑ y : G, f y * starRingEnd ℂ (charVal γ y)) *
          ((Fintype.card G : ℂ)⁻¹ * ∑ z : G, g z * starRingEnd ℂ (charVal γ z)) := by
          have hfac : ∀ y : G, f y * (starRingEnd ℂ (charVal γ y) *
              ∑ z : G, g z * starRingEnd ℂ (charVal γ z)) =
              (f y * starRingEnd ℂ (charVal γ y)) * ∑ z : G, g z * starRingEnd ℂ (charVal γ z) :=
            fun y => by ring
          simp_rw [hfac, ← Finset.sum_mul]
          ring

/-- Fourier coefficient of a normalized subset indicator `normIndG G A` is `|A|⁻¹ ∑_{x ∈ A} conj(γ(x))`. -/
theorem abelianFourierCoeff_normIndG_eq (A : Finset G) (hA : A.Nonempty)
    (γ : AddChar G Circle) :
    abelianFourierCoeff (fun x => (normIndG G A x : ℂ)) γ =
      (A.card : ℂ)⁻¹ * ∑ x ∈ A, starRingEnd ℂ (charVal γ x) := by
  unfold abelianFourierCoeff normIndG
  have hG : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hAc : (A.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_pos.ne'
  have hterm : ∀ x : G,
      ((if x ∈ A then (Fintype.card G : ℝ) / (A.card : ℝ) else 0 : ℝ) : ℂ) *
        starRingEnd ℂ (charVal γ x) =
      if x ∈ A then ((Fintype.card G : ℂ) / (A.card : ℂ)) * starRingEnd ℂ (charVal γ x)
      else 0 := by
    intro x
    by_cases hx : x ∈ A <;> simp [hx]
  simp_rw [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    ← Finset.mul_sum]
  field_simp [hG, hAc]

/-- `φ̂_A(0) = 1` for every nonempty `A : Finset G`. -/
theorem abelianFourierCoeff_normIndG_zero (A : Finset G) (hA : A.Nonempty) :
    abelianFourierCoeff (fun x => (normIndG G A x : ℂ)) 0 = 1 := by
  rw [abelianFourierCoeff_normIndG_eq A hA 0]
  have hAc : (A.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_pos.ne'
  simp [hAc]

/-- Upper bound `‖f̂(γ)‖ ≤ 1` whenever `‖f(x)‖ ≤ 1` everywhere. -/
theorem norm_abelianFourierCoeff_le_one {f : G → ℂ} (hf : ∀ x : G, ‖f x‖ ≤ 1)
    (γ : AddChar G Circle) : ‖abelianFourierCoeff f γ‖ ≤ 1 := by
  unfold abelianFourierCoeff
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have hsum : ‖∑ x : G, f x * starRingEnd ℂ (charVal γ x)‖ ≤ (Fintype.card G : ℝ) := by
    calc
      ‖∑ x : G, f x * starRingEnd ℂ (charVal γ x)‖
          ≤ ∑ x : G, ‖f x * starRingEnd ℂ (charVal γ x)‖ := norm_sum_le _ _
      _ ≤ ∑ _x : G, (1 : ℝ) := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [norm_mul, Complex.norm_conj, norm_charVal, mul_one]
          exact hf x
      _ = (Fintype.card G : ℝ) := by simp
  calc
    (Fintype.card G : ℝ)⁻¹ * ‖∑ x : G, f x * starRingEnd ℂ (charVal γ x)‖
        ≤ (Fintype.card G : ℝ)⁻¹ * (Fintype.card G : ℝ) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hGpos.le)
    _ = 1 := inv_mul_cancel₀ hGpos.ne'

/-- Upper bound `‖φ̂_A(γ)‖ ≤ 1` for every nonempty `A : Finset G`. -/
theorem norm_abelianFourierCoeff_normIndG_le_one (A : Finset G) (hA : A.Nonempty)
    (γ : AddChar G Circle) :
    ‖abelianFourierCoeff (fun x => (normIndG G A x : ℂ)) γ‖ ≤ 1 := by
  rw [abelianFourierCoeff_normIndG_eq A hA γ, norm_mul, norm_inv, Complex.norm_natCast]
  have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hsum : ‖∑ x ∈ A, starRingEnd ℂ (charVal γ x)‖ ≤ (A.card : ℝ) := by
    calc
      ‖∑ x ∈ A, starRingEnd ℂ (charVal γ x)‖
          ≤ ∑ x ∈ A, ‖starRingEnd ℂ (charVal γ x)‖ := norm_sum_le _ _
      _ = ∑ _x ∈ A, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Complex.norm_conj, norm_charVal]
      _ = (A.card : ℝ) := by simp
  calc
    (A.card : ℝ)⁻¹ * ‖∑ x ∈ A, starRingEnd ℂ (charVal γ x)‖
        ≤ (A.card : ℝ)⁻¹ * (A.card : ℝ) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hApos.le)
    _ = 1 := inv_mul_cancel₀ hApos.ne'

end AbelianFourier

/-! ## Section 2: Annihilator Subgroups, Pontryagin Duality, & Exponent Quotient Bound -/

section Annihilators

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Annihilator subgroup `Γ⊥ = {x ∈ G | ∀ γ ∈ Γ, γ(x) = 1}` of `Γ : Set (AddChar G Circle)`. -/
def annihilatorSubgroup (Γ : Set (AddChar G Circle)) : AddSubgroup G where
  carrier := {x : G | ∀ γ ∈ Γ, γ x = 1}
  zero_mem' γ _ := γ.map_zero_eq_one
  add_mem' hx hy γ hγ := by rw [γ.map_add_eq_mul, hx γ hγ, hy γ hγ, mul_one]
  neg_mem' hx γ hγ := by rw [γ.map_neg_eq_inv, hx γ hγ, inv_one]

/-- Membership characterization for `annihilatorSubgroup Γ`. -/
@[simp] theorem mem_annihilatorSubgroup {Γ : Set (AddChar G Circle)} {x : G} :
    x ∈ annihilatorSubgroup Γ ↔ ∀ γ ∈ Γ, γ x = 1 :=
  Iff.rfl

/-- Every character in `AddSubgroup.closure Γ` vanishes on `annihilatorSubgroup Γ`. -/
theorem char_eq_one_on_annihilator_of_mem_closure {Γ : Set (AddChar G Circle)}
    {γ : AddChar G Circle} (hγ : γ ∈ AddSubgroup.closure Γ)
    {x : G} (hx : x ∈ annihilatorSubgroup Γ) : γ x = 1 := by
  induction hγ using AddSubgroup.closure_induction with
  | mem δ hδ => exact hx δ hδ
  | zero => simp
  | add δ₁ δ₂ _ _ ih₁ ih₂ =>
      change (δ₁ + δ₂) x = 1
      rw [AddChar.add_apply, ih₁, ih₂, mul_one]
  | neg δ _ ih =>
      change (-δ) x = 1
      rw [AddChar.neg_apply, AddChar.map_neg_eq_inv, ih, inv_one]

/-- Annihilator of a character set equals the annihilator of its generated subgroup. -/
theorem annihilatorSubgroup_closure_eq (Γ : Set (AddChar G Circle)) :
    annihilatorSubgroup (AddSubgroup.closure Γ : Set (AddChar G Circle)) =
      annihilatorSubgroup Γ := by
  ext x
  constructor
  · intro hx γ hγ
    exact hx γ (AddSubgroup.subset_closure hγ)
  · intro hx γ hγ
    exact char_eq_one_on_annihilator_of_mem_closure hγ hx

/-- Finite subset corresponding to an `AddSubgroup G`. -/
noncomputable def subgroupFinset (H : AddSubgroup G) : Finset G := by
  classical
  exact Finset.univ.filter fun x => x ∈ H

/-- `subgroupFinset H` is always nonempty since `0 ∈ H`. -/
theorem subgroupFinset_nonempty (H : AddSubgroup G) : (subgroupFinset H).Nonempty := by
  classical
  exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, H.zero_mem⟩⟩

/-- Fourier transform of the normalized subgroup indicator `normIndG G (subgroupFinset H)` equals
`1` on the annihilator of `H` (`∀ x ∈ H, γ x = 1`) and `0` outside it. -/
theorem abelianFourierCoeff_normInd_subgroup (H : AddSubgroup G)
    (γ : AddChar G Circle) [Decidable (∀ x ∈ H, γ x = 1)] :
    abelianFourierCoeff (fun x => (normIndG G (subgroupFinset H) x : ℂ)) γ =
      if ∀ x ∈ H, γ x = 1 then 1 else 0 := by
  classical
  rw [abelianFourierCoeff_normIndG_eq (subgroupFinset H) (subgroupFinset_nonempty H) γ]
  let ψ : AddChar H ℂ := Circle.coeHom.compAddChar (γ.compAddMonoidHom H.subtype)
  have hsum : ∑ x ∈ subgroupFinset H, starRingEnd ℂ (charVal γ x) =
      starRingEnd ℂ (∑ x : H, ψ x) := by
    rw [map_sum]
    have hsub : (∑ x ∈ subgroupFinset H, starRingEnd ℂ (charVal γ x)) =
        ∑ x : H, starRingEnd ℂ (charVal γ x.1) := by
      refine Finset.sum_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun x _ => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, rfl⟩)
        (fun _ _ => rfl)
    rw [hsub]
    rfl
  have hψ0 : ψ = 0 ↔ ∀ x ∈ H, γ x = 1 := by
    rw [← AddChar.one_eq_zero]
    constructor
    · intro h0 x hx
      have heq := DFunLike.ext_iff.mp h0 ⟨x, hx⟩
      exact Subtype.ext heq
    · intro hall
      ext ⟨x, hx⟩
      simp [ψ, hall x hx]
  rw [hsum, AddChar.sum_eq_ite ψ]
  have hcard : Fintype.card H = (subgroupFinset H).card := by
    unfold subgroupFinset
    rw [Fintype.card_of_subtype (Finset.univ.filter fun x => x ∈ H) (fun _ => by simp)]
  by_cases hψ : ψ = 0
  · rw [ite_eq_left_iff.mpr fun h => absurd hψ h]
    have hHc : ((subgroupFinset H).card : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (subgroupFinset_nonempty H).card_pos.ne'
    have hall : ∀ x ∈ H, γ x = 1 := hψ0.mp hψ
    rw [ite_eq_left_iff.mpr fun h => absurd hall h, hcard]
    simp [hHc]
  · rw [ite_eq_right_iff.mpr fun h => absurd h hψ, starRingEnd_apply, star_zero, mul_zero]
    have hn : ¬∀ x ∈ H, γ x = 1 := fun h => hψ (hψ0.mpr h)
    rw [ite_eq_right_iff.mpr fun h => absurd h hn]

-- Clean bridge mapping `AddSubgroup (AddChar G Circle)` to `Subgroup (Multiplicative G →* Circleˣ)`.
private def charAddSubgroupToUnitsSubgroup (Φ : AddSubgroup (AddChar G Circle)) :
    Subgroup (Multiplicative G →* Circleˣ) where
  carrier := {φ | (addCharEquivUnitsHom G).symm φ ∈ Φ}
  one_mem' := by
    change (addCharEquivUnitsHom G).symm 1 ∈ Φ
    rw [map_one]
    exact Φ.zero_mem
  mul_mem' ha hb := by
    change (addCharEquivUnitsHom G).symm (_ * _) ∈ Φ
    rw [map_mul]
    exact Φ.add_mem ha hb
  inv_mem' {φ} ha := by
    have hneg : (addCharEquivUnitsHom G).symm φ⁻¹ = -((addCharEquivUnitsHom G).symm φ) := by
      refine AddChar.ext _ _ fun x => ?_
      change (toUnits : Circle ≃* Circleˣ).symm (φ⁻¹ (Multiplicative.ofAdd x)) =
        (-((addCharEquivUnitsHom G).symm φ)) x
      rw [MonoidHom.inv_apply, map_inv, AddChar.neg_apply]
      change ((toUnits : Circle ≃* Circleˣ).symm (φ (Multiplicative.ofAdd x)))⁻¹ =
        (toUnits : Circle ≃* Circleˣ).symm (φ (Multiplicative.ofAdd x)⁻¹)
      rw [map_inv φ]
      exact (map_inv (toUnits : Circle ≃* Circleˣ).symm (φ (Multiplicative.ofAdd x))).symm
    change (addCharEquivUnitsHom G).symm φ⁻¹ ∈ Φ
    rw [hneg]
    exact Φ.neg_mem ha

/-- Exact Pontryagin quotient cardinality `|G / Γ⊥| = |⟨Γ⟩|` (`[HLY19-E5]` repair). -/
theorem annihilatorSubgroup_card_quotient (Γ : Set (AddChar G Circle)) :
    Nat.card (G ⧸ annihilatorSubgroup Γ) = Nat.card (AddSubgroup.closure Γ) := by
  have : NeZero (Monoid.exponent (Multiplicative G)) :=
    ⟨Monoid.exponent_ne_zero_of_finite⟩
  let Φ : AddSubgroup (AddChar G Circle) := AddSubgroup.closure Γ
  let Ψ : Subgroup (Multiplicative G →* Circleˣ) := charAddSubgroupToUnitsSubgroup Φ
  let iso := CommGroup.subgroupOrderIsoSubgroupMonoidHom (Multiplicative G) Circle
  let Hmul : Subgroup (Multiplicative G) := iso.symm (OrderDual.toDual Ψ)
  have hH_mem : ∀ x : G, Multiplicative.ofAdd x ∈ Hmul ↔ x ∈ annihilatorSubgroup Γ := by
    intro x
    rw [CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_symm_iff]
    constructor
    · intro h γ hγ
      have hmem : addCharEquivUnitsHom G γ ∈ Ψ := by
        change (addCharEquivUnitsHom G).symm (addCharEquivUnitsHom G γ) ∈ Φ
        rw [MulEquiv.symm_apply_apply]
        exact AddSubgroup.subset_closure hγ
      have hu := congrArg Units.val (h (addCharEquivUnitsHom G γ) hmem)
      simpa [addCharEquivUnitsHom] using hu
    · intro hx φ hφ
      have hγ_mem : (addCharEquivUnitsHom G).symm φ ∈ Φ := hφ
      have h1 : (addCharEquivUnitsHom G).symm φ x = 1 :=
        char_eq_one_on_annihilator_of_mem_closure hγ_mem hx
      apply Units.ext
      simpa [addCharEquivUnitsHom] using h1
  have hcard_q : Nat.card (G ⧸ annihilatorSubgroup Γ) = Nat.card (Multiplicative G ⧸ Hmul) := by
    let fTo : G →+ Additive (Multiplicative G ⧸ Hmul) :=
      { toFun := fun x => Additive.ofMul (QuotientGroup.mk (s := Hmul) (Multiplicative.ofAdd x))
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    let fInv : Multiplicative G →* Multiplicative (G ⧸ annihilatorSubgroup Γ) :=
      { toFun := fun x =>
          Multiplicative.ofAdd (QuotientAddGroup.mk (s := annihilatorSubgroup Γ) x.toAdd)
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    let eqG : (G ⧸ annihilatorSubgroup Γ) ≃ (Multiplicative G ⧸ Hmul) :=
      { toFun := fun q => (QuotientAddGroup.lift (annihilatorSubgroup Γ) fTo (fun x hx => by
          change Additive.ofMul (QuotientGroup.mk (s := Hmul) (Multiplicative.ofAdd x)) = 0
          exact congrArg Additive.ofMul
            ((QuotientGroup.eq_one_iff (N := Hmul) _).mpr ((hH_mem x).mpr hx))) q).toMul
        invFun := fun q => (QuotientGroup.lift Hmul fInv (fun x hx => by
          change
            Multiplicative.ofAdd (QuotientAddGroup.mk (s := annihilatorSubgroup Γ) x.toAdd) = 1
          exact congrArg Multiplicative.ofAdd
            ((QuotientAddGroup.eq_zero_iff (N := annihilatorSubgroup Γ) _).mpr
              ((hH_mem x.toAdd).mp hx))) q).toAdd
        left_inv := fun q => QuotientAddGroup.induction_on q fun _ => rfl
        right_inv := fun q => QuotientGroup.induction_on q fun _ => rfl }
    exact Nat.card_congr eqG
  have hcard_dual : Nat.card Ψ = Nat.card (Multiplicative G ⧸ Hmul) := by
    have hinv : (iso Hmul).ofDual = Ψ := by
      have h2 := iso.apply_symm_apply (OrderDual.toDual Ψ)
      exact congrArg OrderDual.ofDual h2
    rw [← hinv]
    exact CommGroup.card_subgroupOrderIsoSubgroupMonoidHom (M := Circle) Hmul
  have hcard_phi : Nat.card Φ = Nat.card Ψ := by
    refine Nat.card_congr
      { toFun := fun γ => ⟨addCharEquivUnitsHom G γ.1, by
          change (addCharEquivUnitsHom G).symm (addCharEquivUnitsHom G γ.1) ∈ Φ
          rw [MulEquiv.symm_apply_apply]; exact γ.2⟩
        invFun := fun φ => ⟨(addCharEquivUnitsHom G).symm φ.1, φ.2⟩
        left_inv := fun γ => Subtype.ext ((addCharEquivUnitsHom G).symm_apply_apply γ.1)
        right_inv := fun φ => Subtype.ext ((addCharEquivUnitsHom G).apply_symm_apply φ.1) }
  exact hcard_q.trans (hcard_dual.symm.trans hcard_phi.symm)

/-- In a group of exponent `m` (`∀ x, m • x = 0`), every character satisfies `m • γ = 0`. -/
theorem nsmul_char_eq_zero_of_exponent {m : ℕ} (hm : ∀ x : G, m • x = 0)
    (γ : AddChar G Circle) : m • γ = 0 := by
  refine AddChar.ext _ _ fun x => ?_
  rw [AddChar.nsmul_apply, ← AddChar.map_nsmul_eq_pow, hm x, γ.map_zero_eq_one, AddChar.zero_apply]

/-- Every finite subset `Γ₀` in a group of exponent `m ≥ 1` generates a subgroup of size `≤ m^|Γ₀|`. -/
theorem card_closure_le_exponent_pow {m : ℕ} (hm_pos : 1 ≤ m) (hm : ∀ x : G, m • x = 0)
    (Γ₀ : Finset (AddChar G Circle)) :
    Nat.card (AddSubgroup.closure (Γ₀ : Set (AddChar G Circle))) ≤ m ^ Γ₀.card := by
  let S := AddSubgroup.closure (Γ₀ : Set (AddChar G Circle))
  let φ : (Γ₀ → Fin m) → S := fun c =>
    ⟨∑ γ ∈ Γ₀.attach, (c γ : ℕ) • γ.1,
      S.sum_mem fun γ _ => S.nsmul_mem (AddSubgroup.subset_closure γ.2) _⟩
  have hsurj : Function.Surjective φ := by
    rintro ⟨g, hg⟩
    have hex : ∃ f : Γ₀ → ℕ, g = ∑ γ ∈ Γ₀.attach, f γ • γ.1 := by
      induction hg using AddSubgroup.closure_induction with
      | mem γ hγ =>
          classical
          refine ⟨fun δ => if δ.1 = γ then 1 else 0, ?_⟩
          have hsum : ∑ δ ∈ Γ₀.attach, (if δ.1 = γ then 1 else 0) • δ.1 = γ := by
            have h1 : ∀ δ ∈ Γ₀.attach,
                (if δ.1 = γ then 1 else 0) • δ.1 =
                  if δ = ⟨γ, hγ⟩ then γ else 0 := by
              intro δ _
              by_cases hd : δ.1 = γ
              · have hsub : δ = ⟨γ, hγ⟩ := Subtype.ext hd
                simp [hd, hsub]
              · have hsub : δ ≠ ⟨γ, hγ⟩ := fun h => hd (congrArg Subtype.val h)
                simp [hd, hsub]
            rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq']
            simp
          exact hsum.symm
      | zero =>
          exact ⟨fun _ => 0, by simp⟩
      | add x y _ _ ihx ihy =>
          obtain ⟨fx, rfl⟩ := ihx
          obtain ⟨fy, rfl⟩ := ihy
          refine ⟨fun δ => fx δ + fy δ, ?_⟩
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun δ _ => ?_
          rw [add_nsmul]
      | neg x _ ih =>
          obtain ⟨fx, rfl⟩ := ih
          refine ⟨fun δ => m - fx δ % m, ?_⟩
          have hneg : -(∑ δ ∈ Γ₀.attach, fx δ • δ.1) =
              ∑ δ ∈ Γ₀.attach, (m - fx δ % m) • δ.1 := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun δ _ => ?_
            have hmod : fx δ • δ.1 = (fx δ % m) • δ.1 := by
              conv_lhs => rw [← Nat.div_add_mod (fx δ) m, mul_comm m _, add_nsmul, mul_nsmul',
                nsmul_char_eq_zero_of_exponent hm δ.1, nsmul_zero, zero_add]
            have hadd : (fx δ % m) • δ.1 + (m - fx δ % m) • δ.1 = 0 := by
              have hlt : fx δ % m < m := Nat.mod_lt _ (by omega)
              rw [← add_nsmul, Nat.add_sub_of_le hlt.le, nsmul_char_eq_zero_of_exponent hm δ.1]
            rw [hmod]
            exact neg_eq_of_add_eq_zero_right hadd
          exact hneg
    obtain ⟨f, rfl⟩ := hex
    refine ⟨fun δ => ⟨f δ % m, Nat.mod_lt _ (by omega)⟩, Subtype.ext ?_⟩
    dsimp only [φ]
    refine Finset.sum_congr rfl fun δ _ => ?_
    conv_rhs => rw [← Nat.div_add_mod (f δ) m, mul_comm m _, add_nsmul, mul_nsmul',
      nsmul_char_eq_zero_of_exponent hm δ.1, nsmul_zero, zero_add]
  let ψ : S → (Γ₀ → Fin m) := fun s => Classical.choose (hsurj s)
  have hinj : Function.Injective ψ := fun s₁ s₂ heq => by
    have h1 := Classical.choose_spec (hsurj s₁)
    have h2 := Classical.choose_spec (hsurj s₂)
    exact h1.symm.trans ((congrArg φ heq).trans h2)
  have : Fintype S := Fintype.ofFinite S
  have hle : Nat.card S ≤ Nat.card (Γ₀ → Fin m) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective ψ hinj
  have hpow : Nat.card (Γ₀ → Fin m) = m ^ Γ₀.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  exact hle.trans_eq hpow

/-- A finite set `Γ` of characters is dissociated if it admits no nontrivial `{-1, 0, 1}`
linear relations `∑_{γ ∈ Γ} a_γ • γ = 0`. -/
def IsDissociated (Γ : Finset (AddChar G Circle)) : Prop :=
  ∀ a : Γ → ℤ, (∀ γ : Γ, a γ = -1 ∨ a γ = 0 ∨ a γ = 1) →
    (∑ γ ∈ Γ.attach, a γ • γ.1 = 0) → ∀ γ : Γ, a γ = 0

/-- The empty character set is dissociated. -/
theorem isDissociated_empty : IsDissociated (∅ : Finset (AddChar G Circle)) :=
  fun _ _ _ γ => Finset.notMem_empty γ.1 γ.2 |>.elim

/-- Every finite character set `Γ` has a dissociated subset `Γ₀ ⊆ Γ` whose generated subgroup
contains `Γ`. -/
theorem exists_max_dissociated_subset (Γ : Finset (AddChar G Circle)) :
    ∃ Γ₀ : Finset (AddChar G Circle),
      Γ₀ ⊆ Γ ∧ IsDissociated Γ₀ ∧
        ∀ γ ∈ Γ, γ ∈ AddSubgroup.closure (Γ₀ : Set (AddChar G Circle)) := by
  classical
  let D : Finset (Finset (AddChar G Circle)) := Γ.powerset.filter IsDissociated
  have hDne : D.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset Γ, isDissociated_empty⟩⟩
  obtain ⟨Γ₀, hΓ₀D, hmax⟩ := Finset.exists_max_image D Finset.card hDne
  have hΓ₀_sub : Γ₀ ⊆ Γ := Finset.mem_powerset.mp (Finset.mem_filter.mp hΓ₀D).1
  have hΓ₀_diss : IsDissociated Γ₀ := (Finset.mem_filter.mp hΓ₀D).2
  refine ⟨Γ₀, hΓ₀_sub, hΓ₀_diss, fun γ hγ => ?_⟩
  by_cases hmem : γ ∈ Γ₀
  · exact AddSubgroup.subset_closure hmem
  · have hnot : ¬ IsDissociated (insert γ Γ₀) := by
      intro hdiss
      have hinsD : insert γ Γ₀ ∈ D :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hγ hΓ₀_sub), hdiss⟩
      have hcard := hmax (insert γ Γ₀) hinsD
      rw [Finset.card_insert_of_notMem hmem] at hcard
      omega
    unfold IsDissociated at hnot
    push Not at hnot
    obtain ⟨a, ha, hsum, δ₀, hδ₀⟩ := hnot
    let S := AddSubgroup.closure (Γ₀ : Set (AddChar G Circle))
    have hγmem : γ ∈ insert γ Γ₀ := Finset.mem_insert_self γ Γ₀
    have haγ_ne : a ⟨γ, hγmem⟩ ≠ 0 := by
      intro ha0
      let a₀ : Γ₀ → ℤ := fun δ => a ⟨δ.1, Finset.mem_insert_of_mem δ.2⟩
      have ha₀ : ∀ δ : Γ₀, a₀ δ = -1 ∨ a₀ δ = 0 ∨ a₀ δ = 1 := fun δ => ha _
      have hsum₀ : ∑ δ ∈ Γ₀.attach, a₀ δ • δ.1 = 0 := by
        have hsplit : ∑ δ ∈ (insert γ Γ₀).attach, a δ • δ.1 =
            a ⟨γ, hγmem⟩ • γ + ∑ δ ∈ Γ₀.attach, a₀ δ • δ.1 := by
          have hin : (insert γ Γ₀).attach =
              insert ⟨γ, hγmem⟩ (Γ₀.attach.image fun δ => ⟨δ.1, Finset.mem_insert_of_mem δ.2⟩) := by
            ext ⟨x, hx⟩
            simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_image, Subtype.mk.injEq,
              true_iff, true_and]
            rcases Finset.mem_insert.mp hx with rfl | hx₀
            · left; rfl
            · right; exact ⟨⟨x, hx₀⟩, rfl⟩
          have hnot_in : (⟨γ, hγmem⟩ : ↥(insert γ Γ₀)) ∉
              Γ₀.attach.image (fun δ : Γ₀ => (⟨δ.1, Finset.mem_insert_of_mem δ.2⟩ :
                ↥(insert γ Γ₀))) := by
            simp only [Finset.mem_image, Subtype.mk.injEq]
            rintro ⟨δ, _, heq⟩
            exact hmem (heq ▸ δ.2)
          rw [hin, Finset.sum_insert hnot_in, Finset.sum_image]
          · rintro ⟨x, hx⟩ _ ⟨y, hy⟩ _ hxy
            exact Subtype.ext (Subtype.mk.inj hxy)
        rw [hsplit, ha0, zero_zsmul, zero_add] at hsum
        exact hsum
      have hall := hΓ₀_diss a₀ ha₀ hsum₀
      rcases Finset.mem_insert.mp δ₀.2 with heq | hδ₀_mem
      · apply hδ₀
        have : δ₀ = ⟨γ, hγmem⟩ := Subtype.ext heq
        rwa [this]
      · exact hδ₀ (hall ⟨δ₀.1, hδ₀_mem⟩)
    have hsplit : ∑ δ ∈ (insert γ Γ₀).attach, a δ • δ.1 =
        a ⟨γ, hγmem⟩ • γ +
          ∑ δ ∈ Γ₀.attach, a ⟨δ.1, Finset.mem_insert_of_mem δ.2⟩ • δ.1 := by
      have hin : (insert γ Γ₀).attach =
          insert ⟨γ, hγmem⟩ (Γ₀.attach.image fun δ => ⟨δ.1, Finset.mem_insert_of_mem δ.2⟩) := by
        ext ⟨x, hx⟩
        simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_image, Subtype.mk.injEq,
          true_iff, true_and]
        rcases Finset.mem_insert.mp hx with rfl | hx₀
        · left; rfl
        · right; exact ⟨⟨x, hx₀⟩, rfl⟩
      have hnot_in : (⟨γ, hγmem⟩ : ↥(insert γ Γ₀)) ∉
          Γ₀.attach.image (fun δ : Γ₀ => (⟨δ.1, Finset.mem_insert_of_mem δ.2⟩ :
            ↥(insert γ Γ₀))) := by
        simp only [Finset.mem_image, Subtype.mk.injEq]
        rintro ⟨δ, _, heq⟩
        exact hmem (heq ▸ δ.2)
      rw [hin, Finset.sum_insert hnot_in, Finset.sum_image]
      · rintro ⟨x, hx⟩ _ ⟨y, hy⟩ _ hxy
        exact Subtype.ext (Subtype.mk.inj hxy)
    have htail_mem : (∑ δ ∈ Γ₀.attach, a ⟨δ.1, Finset.mem_insert_of_mem δ.2⟩ • δ.1) ∈ S :=
      S.sum_mem fun δ _ => S.zsmul_mem (AddSubgroup.subset_closure δ.2) _
    rw [hsplit] at hsum
    rcases ha ⟨γ, hγmem⟩ with hm1 | h0 | hp1
    · have hγeq : γ = ∑ δ ∈ Γ₀.attach, a ⟨δ.1, Finset.mem_insert_of_mem δ.2⟩ • δ.1 := by
        rw [hm1, neg_one_smul] at hsum
        exact eq_of_neg_add_eq_zero hsum
      rwa [hγeq]
    · exact absurd h0 haγ_ne
    · have hγeq : γ = -(∑ δ ∈ Γ₀.attach, a ⟨δ.1, Finset.mem_insert_of_mem δ.2⟩ • δ.1) := by
        rw [hp1, one_smul] at hsum
        exact eq_neg_of_add_eq_zero_left hsum
      rw [hγeq]
      exact S.neg_mem htail_mem

/-- If `Γ ⊆ ⟨Γ₀⟩`, then `|G / Γ⊥| ≤ m ^ |Γ₀|` for any group `G` of exponent `m ≥ 1`. -/
theorem card_quotient_annihilator_le_exponent_pow {m : ℕ} (hm_pos : 1 ≤ m)
    (hm : ∀ x : G, m • x = 0) (Γ Γ₀ : Finset (AddChar G Circle))
    (hcov : ∀ γ ∈ Γ, γ ∈ AddSubgroup.closure (Γ₀ : Set (AddChar G Circle))) :
    Nat.card (G ⧸ annihilatorSubgroup (Γ : Set (AddChar G Circle))) ≤ m ^ Γ₀.card := by
  have hsub : AddSubgroup.closure (Γ : Set (AddChar G Circle)) ≤
      AddSubgroup.closure (Γ₀ : Set (AddChar G Circle)) := by
    rw [AddSubgroup.closure_le]
    exact fun γ hγ => hcov γ hγ
  rw [annihilatorSubgroup_card_quotient]
  have hcard_le : Nat.card (AddSubgroup.closure (Γ : Set (AddChar G Circle))) ≤
      Nat.card (AddSubgroup.closure (Γ₀ : Set (AddChar G Circle))) := by
    have : Fintype (AddSubgroup.closure (Γ : Set (AddChar G Circle))) := Fintype.ofFinite _
    have : Fintype (AddSubgroup.closure (Γ₀ : Set (AddChar G Circle))) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective (AddSubgroup.inclusion hsub)
      (AddSubgroup.inclusion_injective hsub)
  exact hcard_le.trans (card_closure_le_exponent_pow hm_pos hm Γ₀)

end Annihilators

/-! ## Section 3: Inlined 6-Line General Finite-Abelian Chang's Lemma (`[HLY19-E3]`) -/

section ChangsLemma

/-- Elementary real logarithm quadratic lower bound: `u - u² ≤ ln(1 + u)` for all `|u| ≤ 1 / 2`. -/
theorem log_one_add_ge_sub_sq {u : ℝ} (hu : |u| ≤ 1 / 2) :
    u - u ^ 2 ≤ Real.log (1 + u) := by
  let g : ℝ → ℝ := fun t => Real.log (1 + t) - (t - t ^ 2)
  have hbounds := abs_le.mp hu
  have hderiv : ∀ t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt g ((1 + t)⁻¹ - (1 - 2 * t)) t := by
    intro t ht
    have hpos : 0 < 1 + t := by linarith [ht.1]
    have h1 : HasDerivAt (fun s : ℝ => 1 + s) 1 t := (hasDerivAt_id t).const_add 1
    have hlog := h1.log hpos.ne'
    have hpow : HasDerivAt (fun s : ℝ => s - s ^ 2) (1 - 2 * t) t := by
      simpa using (hasDerivAt_id' t).fun_sub (hasDerivAt_pow 2 t)
    simpa [g] using hlog.fun_sub hpow
  have hcont_pos : ContinuousOn g (Set.Icc 0 (1 / 2)) := by
    intro t ht
    exact (hderiv t ⟨by linarith [ht.1], ht.2⟩).continuousAt.continuousWithinAt
  have hcont_neg : ContinuousOn g (Set.Icc (-1 / 2) 0) := by
    intro t ht
    exact (hderiv t ⟨ht.1, by linarith [ht.2]⟩).continuousAt.continuousWithinAt
  have hdiff_pos : DifferentiableOn ℝ g (interior (Set.Icc (0 : ℝ) (1 / 2))) :=
    fun t ht => (hderiv t ⟨by linarith [interior_subset ht |>.1],
      interior_subset ht |>.2⟩).differentiableAt.differentiableWithinAt
  have hdiff_neg : DifferentiableOn ℝ g (interior (Set.Icc (-1 / 2 : ℝ) 0)) :=
    fun t ht => (hderiv t ⟨interior_subset ht |>.1,
      by linarith [interior_subset ht |>.2]⟩).differentiableAt.differentiableWithinAt
  have hg0 : g 0 = 0 := by simp [g]
  rcases le_total 0 u with hu0 | hu0
  · have hmono : MonotoneOn g (Set.Icc 0 (1 / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) hcont_pos hdiff_pos fun t ht => ?_
      have ht' := interior_subset ht
      have hpos : 0 < 1 + t := by linarith [ht'.1]
      rw [(hderiv t ⟨by linarith [ht'.1], ht'.2⟩).deriv]
      have hnum : 0 ≤ t * (1 + 2 * t) := by nlinarith [ht'.1, ht'.2]
      have hid : (1 + t)⁻¹ - (1 - 2 * t) = (t * (1 + 2 * t)) / (1 + t) := by
        field_simp [hpos.ne']; ring
      rw [hid]
      exact div_nonneg hnum hpos.le
    have hle := hmono ⟨le_rfl, by norm_num⟩ ⟨hu0, hbounds.2⟩ hu0
    dsimp only [g] at hle
    linarith [hg0]
  · have hanti : AntitoneOn g (Set.Icc (-1 / 2) 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc (-1 / 2) 0) hcont_neg hdiff_neg fun t ht => ?_
      have ht' := interior_subset ht
      have hpos : 0 < 1 + t := by linarith [ht'.1]
      rw [(hderiv t ⟨ht'.1, by linarith [ht'.2]⟩).deriv]
      have hnum : t * (1 + 2 * t) ≤ 0 := by nlinarith [ht'.1, ht'.2]
      have hid : (1 + t)⁻¹ - (1 - 2 * t) = (t * (1 + 2 * t)) / (1 + t) := by
        field_simp [hpos.ne']; ring
      rw [hid]
      exact div_nonpos_of_nonpos_of_nonneg hnum hpos.le
    have hle := hanti ⟨by linarith [hbounds.1], hu0⟩ ⟨by norm_num, le_rfl⟩ hu0
    dsimp only [g] at hle
    linarith [hg0]

/-- Riesz product `P(x) = ∏_{γ ∈ Γ} (1 + Re(b_γ γ(x)))` (without extra conjugation on `b_γ`). -/
noncomputable def rieszProd {G : Type*} [AddCommGroup G]
    (Γ : Finset (AddChar G Circle)) (b : AddChar G Circle → ℂ) (x : G) : ℝ :=
  ∏ γ ∈ Γ, (1 + (b γ * charVal γ x).re)

/-- Complex Riesz product expectation identity: for any dissociated `Γ` and any `b`,
`𝔼_{x ∈ G}[P(x)] = 1`. -/
theorem rieszProd_expect_eq_one {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (Γ : Finset (AddChar G Circle)) (hΓ : IsDissociated Γ) (b : AddChar G Circle → ℂ) :
    (Fintype.card G : ℝ)⁻¹ * ∑ x : G, rieszProd Γ b x = 1 := by
  classical
  let w : AddChar G Circle → Fin 3 → ℂ := fun γ k =>
    match k with
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => (1 / 2 : ℂ) * b γ
    | ⟨2, _⟩ => (1 / 2 : ℂ) * starRingEnd ℂ (b γ)
  let c : Fin 3 → ℤ := ![0, 1, -1]
  have hexpand : ∀ x : G, ((rieszProd Γ b x : ℝ) : ℂ) =
      ∑ f : Γ → Fin 3,
        (∏ γ : Γ, w γ.1 (f γ)) * charVal (∑ γ ∈ Γ.attach, c (f γ) • γ.1) x := by
    intro x
    unfold rieszProd
    push_cast
    have hfac : ∀ γ : Γ,
        (1 : ℂ) + (((b γ.1 * charVal γ.1 x).re : ℝ) : ℂ) =
          ∑ k : Fin 3, w γ.1 k * charVal (c k • γ.1) x := by
      intro γ
      rw [Fin.sum_univ_three]
      dsimp only [w, c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [Complex.re_eq_add_conj, map_mul, star_charVal_eq_neg]
      simp [charVal, zsmul_neg]
      ring
    calc
      ∏ γ ∈ Γ, ((1 : ℂ) + (((b γ * charVal γ x).re : ℝ) : ℂ))
          = ∏ γ : Γ, ((1 : ℂ) + (((b γ.1 * charVal γ.1 x).re : ℝ) : ℂ)) :=
            (Finset.prod_attach Γ _).symm
      _ = ∏ γ : Γ, ∑ k : Fin 3, w γ.1 k * charVal (c k • γ.1) x :=
            Finset.prod_congr rfl fun γ _ => hfac γ
      _ = ∑ f : Γ → Fin 3, ∏ γ : Γ, (w γ.1 (f γ) * charVal (c (f γ) • γ.1) x) :=
            Fintype.prod_sum (fun (γ : Γ) (k : Fin 3) => w γ.1 k * charVal (c k • γ.1) x)
      _ = ∑ f : Γ → Fin 3,
            (∏ γ : Γ, w γ.1 (f γ)) * charVal (∑ γ ∈ Γ.attach, c (f γ) • γ.1) x := by
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [Finset.prod_mul_distrib]
          congr 1
          have hprod : (∏ γ : Γ, charVal (c (f γ) • γ.1) x) =
              charVal (∑ γ : Γ, c (f γ) • γ.1) x := by
            clear hfac
            induction (Finset.univ : Finset Γ) using Finset.cons_induction with
            | empty => simp
            | cons a s ha ih =>
                rw [Finset.prod_cons, Finset.sum_cons, charVal_add_left, ih]
          rw [hprod]
          rfl
  have hsumC : ∑ x : G, ((rieszProd Γ b x : ℝ) : ℂ) = (Fintype.card G : ℂ) := by
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    have hterm : ∀ f : Γ → Fin 3,
        (∑ x : G, (∏ γ : Γ, w γ.1 (f γ)) * charVal (∑ γ ∈ Γ.attach, c (f γ) • γ.1) x) =
          if f = (fun _ => 0) then (Fintype.card G : ℂ) else 0 := by
      intro f
      rw [← Finset.mul_sum, sum_charVal_eq_ite]
      by_cases hf : f = (fun _ => 0)
      · subst hf
        have hzero : (∑ γ ∈ Γ.attach, c (0 : Fin 3) • γ.1) = 0 := by simp [c]
        have hw1 : (∏ γ : Γ, w γ.1 0) = 1 := by simp [w]
        have hwa : (∏ γ ∈ Γ.attach, w γ.1 0) = 1 := by simp [w]
        simp [hzero, hw1, hwa]
      · have hne : (∑ γ ∈ Γ.attach, c (f γ) • γ.1) ≠ 0 := by
          intro hsum0
          apply hf
          funext γ
          have hcf0 : c (f γ) = 0 :=
            hΓ (fun δ => c (f δ)) (fun δ => by
              match f δ with
              | 0 => right; left; simp [c]
              | 1 => right; right; simp [c]
              | 2 => left; simp [c]) hsum0 γ
          match h : f γ with
          | 0 => rfl
          | 1 => simp [c, h] at hcf0
          | 2 => simp [c, h] at hcf0
        rw [ite_eq_right_iff.mpr fun h => absurd h hne,
          ite_eq_right_iff.mpr fun h => absurd h hf, mul_zero]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hsumR : ∑ x : G, rieszProd Γ b x = (Fintype.card G : ℝ) := by
    have hre := congrArg Complex.re hsumC
    rw [Complex.re_sum] at hre
    simpa [Complex.ofReal_re, Complex.natCast_re] using hre
  rw [hsumR, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- **Inlined General Finite-Abelian Chang's Lemma (`[HLY19-E3]`):**
For any finite abelian group `G`, any nonempty `A ⊆ G` of density `α = |A| / |G|`, and any
dissociated character set `Γ ⊆ G^`,
`∑_{γ ∈ Γ} ‖φ̂_A(γ)‖² ≤ 4 · ln(1 / α)`. -/
theorem abelian_chang_lemma {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (hA : A.Nonempty) (Γ : Finset (AddChar G Circle)) (hΓ : IsDissociated Γ) :
    ∑ γ ∈ Γ, ‖abelianFourierCoeff (fun x => (normIndG G A x : ℂ)) γ‖ ^ 2 ≤
      4 * Real.log ((Fintype.card G : ℝ) / (A.card : ℝ)) := by
  let φ := fun x => (normIndG G A x : ℂ)
  let b : AddChar G Circle → ℂ := fun γ => (1 / 2 : ℂ) * abelianFourierCoeff φ γ
  let u : AddChar G Circle → G → ℝ := fun γ x => (b γ * charVal γ x).re
  have hu_le : ∀ γ x, |u γ x| ≤ 1 / 2 := by
    intro γ x
    dsimp only [u, b]
    have h1 := Complex.abs_re_le_norm ((1 / 2 : ℂ) * abelianFourierCoeff φ γ * charVal γ x)
    have hnorm : ‖(1 / 2 : ℂ) * abelianFourierCoeff φ γ * charVal γ x‖ ≤ 1 / 2 := by
      rw [norm_mul, norm_mul, norm_charVal, mul_one]
      have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      rw [hhalf]
      have hbd := norm_abelianFourierCoeff_normIndG_le_one A hA γ
      linarith
    linarith [h1, hnorm]
  have hP_pos : ∀ x : G, 0 < rieszProd Γ b x := by
    intro x
    unfold rieszProd
    refine Finset.prod_pos fun γ _ => ?_
    have h := (abs_le.mp (hu_le γ x)).1
    linarith
  have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have havgP_le : (A.card : ℝ)⁻¹ * ∑ x ∈ A, rieszProd Γ b x ≤
      (Fintype.card G : ℝ) / (A.card : ℝ) := by
    have hsub : ∑ x ∈ A, rieszProd Γ b x ≤ ∑ x : G, rieszProd Γ b x :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun x _ _ => (hP_pos x).le
    have hG1 := rieszProd_expect_eq_one Γ hΓ b
    have hsumG : ∑ x : G, rieszProd Γ b x = (Fintype.card G : ℝ) := by
      have hmul := congrArg (fun t => (Fintype.card G : ℝ) * t) hG1
      simpa [mul_inv_cancel_left₀ hGpos.ne'] using hmul
    rw [hsumG] at hsub
    calc
      (A.card : ℝ)⁻¹ * ∑ x ∈ A, rieszProd Γ b x
          ≤ (A.card : ℝ)⁻¹ * (Fintype.card G : ℝ) :=
            mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr hApos.le)
      _ = (Fintype.card G : ℝ) / (A.card : ℝ) := by ring
  have havgP_pos : 0 < (A.card : ℝ)⁻¹ * ∑ x ∈ A, rieszProd Γ b x :=
    mul_pos (inv_pos.mpr hApos) (Finset.sum_pos (fun x _ => hP_pos x) hA)
  have hjensen : (A.card : ℝ)⁻¹ * ∑ x ∈ A, Real.log (rieszProd Γ b x) ≤
      Real.log ((A.card : ℝ)⁻¹ * ∑ x ∈ A, rieszProd Γ b x) := by
    have hconc := strictConcaveOn_log_Ioi.concaveOn
    have hw0 : ∀ x ∈ A, (0 : ℝ) ≤ (A.card : ℝ)⁻¹ := fun _ _ => inv_nonneg.mpr hApos.le
    have hw1 : ∑ _x ∈ A, (A.card : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hApos.ne']
    have hmem : ∀ x ∈ A, rieszProd Γ b x ∈ Set.Ioi (0 : ℝ) := fun x _ => hP_pos x
    have hj := hconc.le_map_sum hw0 hw1 hmem
    simpa only [smul_eq_mul, ← Finset.mul_sum] using hj
  have hlog_ub : (A.card : ℝ)⁻¹ * ∑ x ∈ A, Real.log (rieszProd Γ b x) ≤
      Real.log ((Fintype.card G : ℝ) / (A.card : ℝ)) :=
    hjensen.trans (Real.log_le_log havgP_pos havgP_le)
  have hlog_lb_pt : ∀ x : G,
      ∑ γ ∈ Γ, (u γ x - u γ x ^ 2) ≤ Real.log (rieszProd Γ b x) := by
    intro x
    unfold rieszProd
    rw [Real.log_prod fun γ _ => by linarith [(abs_le.mp (hu_le γ x)).1]]
    exact Finset.sum_le_sum fun γ _ => log_one_add_ge_sub_sq (hu_le γ x)
  have hu_avg : ∀ γ : AddChar G Circle,
      (A.card : ℝ)⁻¹ * ∑ x ∈ A, u γ x = (1 / 2 : ℝ) * ‖abelianFourierCoeff φ γ‖ ^ 2 := by
    intro γ
    let s : ℂ := (A.card : ℂ)⁻¹ * ∑ x ∈ A, charVal γ x
    have hφ : abelianFourierCoeff φ γ = starRingEnd ℂ s := by
      rw [abelianFourierCoeff_normIndG_eq A hA γ]
      dsimp only [s]
      simp [map_mul, map_inv₀, map_natCast, map_sum]
    have hre : ((A.card : ℝ)⁻¹ * ∑ x ∈ A, u γ x) =
        ((1 / 2 : ℂ) * abelianFourierCoeff φ γ * s).re := by
      have hsum_re : ((A.card : ℝ)⁻¹ * ∑ x ∈ A, u γ x) =
          ((A.card : ℂ)⁻¹ * ∑ x ∈ A, b γ * charVal γ x).re := by
        have h1 : ∑ x ∈ A, u γ x = (∑ x ∈ A, b γ * charVal γ x).re := by
          simp [u, Complex.re_sum]
        rw [h1]
        have hc : ((A.card : ℂ)⁻¹ * ∑ x ∈ A, b γ * charVal γ x).re =
            (A.card : ℝ)⁻¹ * (∑ x ∈ A, b γ * charVal γ x).re := by
          have : (A.card : ℂ)⁻¹ = (((A.card : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
          rw [this, Complex.re_ofReal_mul]
        rw [hc]
      have hprod_eq : (A.card : ℂ)⁻¹ * ∑ x ∈ A, b γ * charVal γ x =
          (1 / 2 : ℂ) * abelianFourierCoeff φ γ * s := by
        dsimp only [b, s]
        rw [← Finset.mul_sum]
        ring
      rw [hsum_re, hprod_eq]
    rw [hre, hφ]
    have hmul : starRingEnd ℂ s * s = ((Complex.normSq s : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj]
    rw [mul_assoc, hmul, Complex.normSq_eq_norm_sq, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      Complex.re_ofReal_mul, Complex.ofReal_re, Complex.norm_conj]
  have hu_sq_le : ∀ γ x, u γ x ^ 2 ≤ (1 / 4 : ℝ) * ‖abelianFourierCoeff φ γ‖ ^ 2 := by
    intro γ x
    have h1 := Complex.abs_re_le_norm (b γ * charVal γ x)
    have hnorm : ‖b γ * charVal γ x‖ = (1 / 2 : ℝ) * ‖abelianFourierCoeff φ γ‖ := by
      dsimp only [b]
      rw [norm_mul, norm_mul, norm_charVal, mul_one]
      have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      rw [hhalf]
    have hsq : u γ x ^ 2 ≤ ((1 / 2 : ℝ) * ‖abelianFourierCoeff φ γ‖) ^ 2 := by
      have habs : |u γ x| ≤ (1 / 2 : ℝ) * ‖abelianFourierCoeff φ γ‖ := by
        dsimp only [u]
        exact h1.trans_eq hnorm
      calc
        u γ x ^ 2 = |u γ x| ^ 2 := (sq_abs _).symm
        _ ≤ ((1 / 2 : ℝ) * ‖abelianFourierCoeff φ γ‖) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) habs 2
    linarith [hsq]
  have hlog_lb_avg : (1 / 4 : ℝ) * ∑ γ ∈ Γ, ‖abelianFourierCoeff φ γ‖ ^ 2 ≤
      (A.card : ℝ)⁻¹ * ∑ x ∈ A, Real.log (rieszProd Γ b x) := by
    have hpt : (A.card : ℝ)⁻¹ * ∑ x ∈ A, ∑ γ ∈ Γ, (u γ x - u γ x ^ 2) ≤
        (A.card : ℝ)⁻¹ * ∑ x ∈ A, Real.log (rieszProd Γ b x) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hlog_lb_pt x) (inv_nonneg.mpr hApos.le)
    have hswap : (A.card : ℝ)⁻¹ * ∑ x ∈ A, ∑ γ ∈ Γ, (u γ x - u γ x ^ 2) =
        ∑ γ ∈ Γ, ((A.card : ℝ)⁻¹ * ∑ x ∈ A, u γ x - (A.card : ℝ)⁻¹ * ∑ x ∈ A, u γ x ^ 2) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [Finset.sum_sub_distrib, mul_sub]
    have hterm_ge : ∀ γ ∈ Γ, (1 / 4 : ℝ) * ‖abelianFourierCoeff φ γ‖ ^ 2 ≤
        (A.card : ℝ)⁻¹ * ∑ x ∈ A, u γ x - (A.card : ℝ)⁻¹ * ∑ x ∈ A, u γ x ^ 2 := by
      intro γ _
      rw [hu_avg γ]
      have hs : (A.card : ℝ)⁻¹ * ∑ x ∈ A, u γ x ^ 2 ≤
          (1 / 4 : ℝ) * ‖abelianFourierCoeff φ γ‖ ^ 2 := by
        have hle : ∑ x ∈ A, u γ x ^ 2 ≤ ∑ _x ∈ A, ((1 / 4 : ℝ) * ‖abelianFourierCoeff φ γ‖ ^ 2) :=
          Finset.sum_le_sum fun x _ => hu_sq_le γ x
        rw [Finset.sum_const, nsmul_eq_mul] at hle
        calc
          (A.card : ℝ)⁻¹ * ∑ x ∈ A, u γ x ^ 2
              ≤ (A.card : ℝ)⁻¹ * ((A.card : ℝ) * ((1 / 4 : ℝ) * ‖abelianFourierCoeff φ γ‖ ^ 2)) :=
                mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hApos.le)
          _ = (1 / 4 : ℝ) * ‖abelianFourierCoeff φ γ‖ ^ 2 := by
                rw [← mul_assoc, inv_mul_cancel₀ hApos.ne', one_mul]
      linarith
    have hsum_ge : (1 / 4 : ℝ) * ∑ γ ∈ Γ, ‖abelianFourierCoeff φ γ‖ ^ 2 ≤
        ∑ γ ∈ Γ, ((A.card : ℝ)⁻¹ * ∑ x ∈ A, u γ x - (A.card : ℝ)⁻¹ * ∑ x ∈ A, u γ x ^ 2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hterm_ge
    linarith [hpt, hswap, hsum_ge]
  linarith [hlog_lb_avg, hlog_ub]

/-- Concrete `ZMod 4` witness confirming `Re(b_γ * γ(1)) = 1/2 > 0` while `Re(star b_γ * γ(1)) = -1/2 < 0`,
justifying why `rieszProd` must omit the extra conjugate bar on `b_γ` (`[HLY19-E3]`). -/
theorem zmod4_chang_sign_witness :
    let b : ℂ := -(1 / 2 : ℂ) * Complex.I
    let γ1 : ℂ := Complex.I
    (b * γ1).re = 1 / 2 ∧ (starRingEnd ℂ b * γ1).re = -(1 / 2 : ℝ) := by
  intro b γ1
  simp [b, γ1]

/-- Negative control (`[HLY19-E3]`): over `ZMod 3`, the pair `{χ₁, χ₂}` is non-dissociated
(`χ₁ + χ₂ = 0`), and the Riesz product for `A = {0}` has expectation `9 / 8 ≠ 1` (represented
directly with exact rational roots `Re(b * ω) = -1/4` at `x ≠ 0` and `1/2` at `x = 0`). -/
theorem zmod3_non_dissociated_riesz_expect :
    let p0 : ℚ := (1 + 1 / 2) * (1 + 1 / 2)
    let p1 : ℚ := (1 - 1 / 4) * (1 - 1 / 4)
    let p2 : ℚ := (1 - 1 / 4) * (1 - 1 / 4)
    (p0 + p1 + p2) / 3 = 9 / 8 ∧ (9 : ℚ) / 8 ≠ 1 := by
  norm_num

end ChangsLemma

/-! ## Section 4: AM–GM Fourier Decay (`Claim 11 / 20`) & Markov Counterexample (`[HLY19-E1]`) -/

section AMGMDecay

/-- **Counterexample to Published `Claim 11` Markov Step (`[HLY19-E1]`):**
For `|B| = 4` and `u = (51/100, 51/100, 51/100, 46/100) ∈ [0, 1]^4`,
`∑ u_i = 199/100 < 2 = |B|/2`, yet only `1 < 2` coordinate satisfies `u_i ≤ 1/2`. -/
theorem claim11_markov_counterexample :
    let u : Fin 4 → ℚ := ![51 / 100, 51 / 100, 51 / 100, 46 / 100]
    (∀ i : Fin 4, 0 ≤ u i ∧ u i ≤ 1) ∧
    (∑ i : Fin 4, u i) < (4 : ℚ) / 2 ∧
    (Finset.univ.filter fun i : Fin 4 => u i ≤ 1 / 2).card = 1 := by
  intro u
  refine ⟨fun i => by dsimp only [u]; fin_cases i <;> norm_num, ?_, ?_⟩
  · simp [u, Fin.sum_univ_four]; norm_num
  · have hset : (Finset.univ.filter fun i : Fin 4 => u i ≤ 1 / 2) = {3} := by
      ext i
      fin_cases i <;> simp [u] <;> norm_num
    rw [hset, Finset.card_singleton]

/-- Elementary AM–GM inequality for nonnegative reals over any nonempty finite set `B`:
`∏ i ∈ B, u i ≤ ((∑ i ∈ B, u i) / |B|) ^ |B|`. -/
theorem am_gm_prod_le {ι : Type*} (B : Finset ι) (hB : B.Nonempty) (u : ι → ℝ)
    (hu : ∀ i ∈ B, 0 ≤ u i) :
    ∏ i ∈ B, u i ≤ ((∑ i ∈ B, u i) / (B.card : ℝ)) ^ B.card := by
  have hBpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB.card_pos
  let a : ℝ := (∑ i ∈ B, u i) / (B.card : ℝ)
  have ha_nn : 0 ≤ a := div_nonneg (Finset.sum_nonneg hu) hBpos.le
  by_cases ha0 : a = 0
  · have hBc : B.card ≠ 0 := Nat.ne_of_gt hB.card_pos
    have hsum0 : ∑ i ∈ B, u i = 0 := by
      have := mul_eq_zero_of_left ha0 (B.card : ℝ)
      simpa [a, div_mul_cancel₀ _ hBpos.ne'] using this
    obtain ⟨i₀, hi₀⟩ := hB
    have hu0 : u i₀ = 0 :=
      le_antisymm ((Finset.single_le_sum hu hi₀).trans hsum0.le) (hu i₀ hi₀)
    have hprod0 : ∏ i ∈ B, u i = 0 := Finset.prod_eq_zero hi₀ hu0
    rw [hprod0, hsum0, zero_div, zero_pow hBc]
  · have ha_pos : 0 < a := lt_of_le_of_ne ha_nn (Ne.symm ha0)
    have hratio : ∏ i ∈ B, (u i / a) ≤ 1 := by
      have hterm : ∀ i ∈ B, u i / a ≤ Real.exp (u i / a - 1) := fun i _ =>
        Real.add_one_le_exp (u i / a - 1) |>.trans_eq' (by ring)
      calc
        ∏ i ∈ B, (u i / a)
            ≤ ∏ i ∈ B, Real.exp (u i / a - 1) :=
              Finset.prod_le_prod₀ (fun i hi => div_nonneg (hu i hi) ha_pos.le) hterm
        _ = Real.exp (∑ i ∈ B, (u i / a - 1)) := (Real.exp_sum B fun i => u i / a - 1).symm
        _ = Real.exp 0 := by
            congr 1
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.sum_div]
            have hsum_ne : ∑ i ∈ B, u i ≠ 0 := fun hzero => ha0 (by simp [a, hzero])
            have ha_eq : (∑ i ∈ B, u i) / a = (B.card : ℝ) := by
              dsimp only [a]
              rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hsum_ne]
            rw [ha_eq, sub_self]
        _ = 1 := Real.exp_zero
    have hprod_div : (∏ i ∈ B, u i) / a ^ B.card = ∏ i ∈ B, (u i / a) := by
      rw [Finset.prod_div_distrib, Finset.prod_const]
    rw [← hprod_div, div_le_one (pow_pos ha_pos B.card)] at hratio
    exact hratio

/-- Tighter AM–GM bound on product of Fourier moduli:
if `∑ i ∈ B, ‖z i‖² < |B| / 2`, then `(∏ i ∈ B, ‖z i‖) ^ 2 < (1 / 2) ^ |B|`. -/
theorem am_gm_prod_norm_sq_lt {ι : Type*} (B : Finset ι) (hB : B.Nonempty) (z : ι → ℂ)
    (hsum : ∑ i ∈ B, ‖z i‖ ^ 2 < (B.card : ℝ) / 2) :
    (∏ i ∈ B, ‖z i‖) ^ 2 < (1 / 2 : ℝ) ^ B.card := by
  have hBpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB.card_pos
  have ham := am_gm_prod_le B hB (fun i => ‖z i‖ ^ 2) (fun _ _ => sq_nonneg _)
  have havg : (∑ i ∈ B, ‖z i‖ ^ 2) / (B.card : ℝ) < 1 / 2 := by
    rw [div_lt_iff₀ hBpos]
    linarith
  have havg_nn : 0 ≤ (∑ i ∈ B, ‖z i‖ ^ 2) / (B.card : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hBpos.le
  have hpow : ((∑ i ∈ B, ‖z i‖ ^ 2) / (B.card : ℝ)) ^ B.card < (1 / 2 : ℝ) ^ B.card :=
    pow_lt_pow_left₀ havg havg_nn hB.card_pos.ne'
  have hsq : (∏ i ∈ B, ‖z i‖) ^ 2 = ∏ i ∈ B, ‖z i‖ ^ 2 := by
    rw [Finset.prod_pow]
  rw [hsq]
  exact ham.trans_lt hpow

/-- Recursive `m`-fold abelian convolution `h * φ_{A_0} * ... * φ_{A_{m-1}}`. -/
noncomputable def iterAbelianConv {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (h : G → ℂ) : List (Finset G) → G → ℂ
  | [] => h
  | A :: As => abelianConv (iterAbelianConv h As) (fun y => (normIndG G A y : ℂ))

/-- Fourier transform of `iterAbelianConv h As` factors as `ĥ(γ) · ∏ A ∈ As, φ̂_A(γ)`. -/
theorem abelianFourierCoeff_iterAbelianConv {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (h : G → ℂ) (As : List (Finset G)) (γ : AddChar G Circle) :
    abelianFourierCoeff (iterAbelianConv h As) γ =
      abelianFourierCoeff h γ *
        (As.map fun A => abelianFourierCoeff (fun y => (normIndG G A y : ℂ)) γ).prod := by
  induction As with
  | nil => simp [iterAbelianConv]
  | cons A As ih =>
      simp only [iterAbelianConv, abelianFourierCoeff_conv, ih, List.map_cons, List.prod_cons]
      ring

/-- Real `iterAbelianConv` coincides with direct uniform expectation over `A₀ × ... × A_{N-1}`
on `h(x - ∑ y_i)`. -/
theorem iterAbelianConv_listOfFn_eq_expect {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (h : G → ℂ) {N : ℕ} (A : Fin N → Finset G) (hA : ∀ i, (A i).Nonempty) (x : G) :
    iterAbelianConv h (List.ofFn A) x =
      ((∏ i : Fin N, (A i).card : ℕ) : ℂ)⁻¹ *
        ∑ y : ((i : Fin N) → A i), h (x - ∑ i : Fin N, (y i).1) := by
  induction N generalizing x with
  | zero =>
      simp [List.ofFn_zero, iterAbelianConv, Fintype.sum_unique]
  | succ N ih =>
      have hof : List.ofFn A = A 0 :: List.ofFn (fun i : Fin N => A i.succ) := by
        simp [List.ofFn_succ]
      rw [hof, iterAbelianConv, abelianConv]
      have hG : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hA0 : ((A 0).card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hA 0).card_pos.ne'
      have hterm : ∀ y : G,
          iterAbelianConv h (List.ofFn (fun i : Fin N => A i.succ)) y *
            (normIndG G (A 0) (x - y) : ℂ) =
          if x - y ∈ A 0 then
            ((Fintype.card G : ℂ) / ((A 0).card : ℂ)) *
              iterAbelianConv h (List.ofFn (fun i : Fin N => A i.succ)) y
          else 0 := by
        intro y
        dsimp only [normIndG]
        by_cases hy : x - y ∈ A 0 <;> simp [hy, mul_comm]
      simp_rw [hterm]
      have hshift : ∑ y : G, (if x - y ∈ A 0 then
            ((Fintype.card G : ℂ) / ((A 0).card : ℂ)) *
              iterAbelianConv h (List.ofFn (fun i : Fin N => A i.succ)) y
          else 0) =
          ((Fintype.card G : ℂ) / ((A 0).card : ℂ)) *
            ∑ z ∈ A 0, iterAbelianConv h (List.ofFn (fun i : Fin N => A i.succ)) (x - z) := by
        have hbij := Fintype.sum_equiv (Equiv.subLeft x)
          (fun y => if x - y ∈ A 0 then ((Fintype.card G : ℂ) / ((A 0).card : ℂ)) *
            iterAbelianConv h (List.ofFn (fun i : Fin N => A i.succ)) y else 0)
          (fun z => if z ∈ A 0 then ((Fintype.card G : ℂ) / ((A 0).card : ℂ)) *
            iterAbelianConv h (List.ofFn (fun i : Fin N => A i.succ)) (x - z) else 0)
          (fun y => by simp [Equiv.subLeft_apply, sub_sub_cancel])
        rw [hbij, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          ← Finset.mul_sum]
      rw [hshift]
      have hcoeff : (Fintype.card G : ℂ)⁻¹ * ((Fintype.card G : ℂ) / ((A 0).card : ℂ)) =
          ((A 0).card : ℂ)⁻¹ := by
        field_simp [hG, hA0]
      rw [← mul_assoc, hcoeff]
      have ih_sub : ∀ z : G,
          iterAbelianConv h (List.ofFn (fun i : Fin N => A i.succ)) (x - z) =
            ((∏ i : Fin N, (A i.succ).card : ℕ) : ℂ)⁻¹ *
              ∑ y : ((i : Fin N) → A i.succ),
                h ((x - z) - ∑ i : Fin N, (y i).1) :=
        fun z => ih (fun i => A i.succ) (fun i => hA i.succ) (x - z)
      simp_rw [ih_sub, ← Finset.mul_sum]
      have hprod_split : ((∏ i : Fin (N + 1), (A i).card : ℕ) : ℂ)⁻¹ =
          ((A 0).card : ℂ)⁻¹ * ((∏ i : Fin N, (A i.succ).card : ℕ) : ℂ)⁻¹ := by
        rw [Fin.prod_univ_succ, Nat.cast_mul, mul_inv]
      rw [← mul_assoc, ← hprod_split]
      congr 1
      have hsum_A0 : ∑ z ∈ A 0, ∑ y : ((i : Fin N) → A i.succ),
          h ((x - z) - ∑ i : Fin N, (y i).1) =
          ∑ z : A 0, ∑ y : ((i : Fin N) → A i.succ),
            h ((x - z.1) - ∑ i : Fin N, (y i).1) := by
        refine Finset.sum_bij (fun z hz => ⟨z, hz⟩) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h) (fun z _ => ⟨z.1, z.2, rfl⟩) (fun _ _ => rfl)
      rw [hsum_A0, ← Fintype.sum_prod_type
        (fun p : A 0 × ((i : Fin N) → A i.succ) => h ((x - p.1.1) - ∑ i : Fin N, (p.2 i).1))]
      let eProd : (A 0 × ((i : Fin N) → A i.succ)) ≃ ((i : Fin (N + 1)) → A i) :=
        { toFun := fun p i => Fin.cases p.1 (fun j => p.2 j) i
          invFun := fun y => (y 0, fun j => y j.succ)
          left_inv := fun p => Prod.ext rfl (funext fun j => rfl)
          right_inv := fun y => funext fun i => by refine Fin.cases rfl (fun j => rfl) i }
      refine Fintype.sum_equiv eProd _ _ fun p => ?_
      congr 1
      rw [Fin.sum_univ_succ]
      dsimp only [eProd, Fin.cases_zero, Fin.cases_succ]
      abel

/-- **AM–GM Fourier Decay (`Claim 11 / 20`, `[HLY19-E1]`):**
Given `N` nonempty sets `A_i ⊆ G`, a heavy-index subset `B` with `N ≤ 2 * |B|`, a character set
`S` covering `{γ | ∑_{i ∈ B} ‖φ̂_{A_i}(γ)‖² ≥ |B| / 2}`, and `H = S⊥`, for every `h : G → ℂ`
with `‖h‖_∞ ≤ 1` and every `x : G`:
`‖(h * φ_{A_0} * ... * φ_{A_{N-1}})(x) - (h * φ_{A_0} * ... * φ_{A_{N-1}} * φ_H)(x)‖ ≤ |G| · 2^{-(N / 4)}`. -/
theorem claim20_abelian_multiconv_fourier_decay {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {N : ℕ} (hN : 0 < N) (A : Fin N → Finset G) (hA : ∀ i, (A i).Nonempty)
    (B : Finset (Fin N)) (hB_size : N ≤ 2 * B.card)
    (S : Finset (AddChar G Circle))
    (hS : ∀ γ : AddChar G Circle,
      (B.card : ℝ) / 2 ≤ ∑ i ∈ B,
        ‖abelianFourierCoeff (fun x => (normIndG G (A i) x : ℂ)) γ‖ ^ 2 →
      γ ∈ S)
    (h : G → ℂ) (hh : ∀ x : G, ‖h x‖ ≤ 1) (x : G) :
    let H := annihilatorSubgroup (S : Set (AddChar G Circle))
    ‖iterAbelianConv h (List.ofFn A) x -
      abelianConv (iterAbelianConv h (List.ofFn A))
        (fun v => (normIndG G (subgroupFinset H) v : ℂ)) x‖ ≤
      (Fintype.card G : ℝ) * (1 / 2 : ℝ) ^ (N / 4) := by
  classical
  intro H
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  let convBase := iterAbelianConv h (List.ofFn A)
  let convH := abelianConv convBase (fun v => (normIndG G (subgroupFinset H) v : ℂ))
  have hinv_diff : convBase x - convH x =
      ∑ γ : AddChar G Circle,
        (abelianFourierCoeff convBase γ *
          (1 - abelianFourierCoeff (fun v => (normIndG G (subgroupFinset H) v : ℂ)) γ)) *
          charVal γ x := by
    conv_lhs =>
      rw [abelianFourier_inversion convBase x, abelianFourier_inversion convH x,
        ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun γ _ => ?_
    dsimp only [convH]
    rw [abelianFourierCoeff_conv]
    ring
  rw [show iterAbelianConv h (List.ofFn A) x -
      abelianConv (iterAbelianConv h (List.ofFn A))
        (fun v => (normIndG G (subgroupFinset H) v : ℂ)) x = convBase x - convH x from rfl,
    hinv_diff]
  have hterm_le : ∀ γ : AddChar G Circle,
      ‖abelianFourierCoeff convBase γ *
        (1 - abelianFourierCoeff (fun v => (normIndG G (subgroupFinset H) v : ℂ)) γ) *
        charVal γ x‖ ≤ (1 / 2 : ℝ) ^ (N / 4) := by
    intro γ
    rw [abelianFourierCoeff_normInd_subgroup H γ]
    by_cases hHγ : ∀ v ∈ H, γ v = 1
    · rw [ite_eq_left_iff.mpr fun h => absurd hHγ h, sub_self, mul_zero, zero_mul, norm_zero]
      positivity
    · have hγnotS : γ ∉ S := fun hmem => hHγ fun v hv => hv γ hmem
      have hlt_B : ∑ i ∈ B, ‖abelianFourierCoeff (fun y => (normIndG G (A i) y : ℂ)) γ‖ ^ 2 <
          (B.card : ℝ) / 2 := lt_of_not_ge fun hge => hγnotS (hS γ hge)
      have hprod_B_sq : (∏ i ∈ B,
          ‖abelianFourierCoeff (fun y => (normIndG G (A i) y : ℂ)) γ‖) ^ 2 <
          (1 / 2 : ℝ) ^ B.card :=
        am_gm_prod_norm_sq_lt B hBne _ hlt_B
      have hprod_all_le_B :
          (List.ofFn A |>.map fun Ai =>
            ‖abelianFourierCoeff (fun y => (normIndG G Ai y : ℂ)) γ‖).prod ≤
          ∏ i ∈ B, ‖abelianFourierCoeff (fun y => (normIndG G (A i) y : ℂ)) γ‖ := by
        rw [List.map_ofFn, List.prod_ofFn]
        calc
          ∏ i : Fin N, ‖abelianFourierCoeff (fun y => (normIndG G (A i) y : ℂ)) γ‖
              = (∏ i ∈ B, ‖abelianFourierCoeff (fun y => (normIndG G (A i) y : ℂ)) γ‖) *
                (∏ i ∈ Finset.univ \ B,
                  ‖abelianFourierCoeff (fun y => (normIndG G (A i) y : ℂ)) γ‖) :=
                (Finset.prod_sdiff (Finset.subset_univ B)).symm.trans (mul_comm _ _)
          _ ≤ (∏ i ∈ B, ‖abelianFourierCoeff (fun y => (normIndG G (A i) y : ℂ)) γ‖) * 1 := by
              refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _)
              exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
                (fun i _ => norm_abelianFourierCoeff_normIndG_le_one (A i) (hA i) γ)
          _ = ∏ i ∈ B, ‖abelianFourierCoeff (fun y => (normIndG G (A i) y : ℂ)) γ‖ := mul_one _
      have hdiv_le : N / 4 ≤ B.card / 2 := by omega
      have hpow4 : (∏ i ∈ B,
          ‖abelianFourierCoeff (fun y => (normIndG G (A i) y : ℂ)) γ‖) ^ 4 ≤
          ((1 / 2 : ℝ) ^ (N / 4)) ^ 4 := by
        have hsq2 : (∏ i ∈ B,
            ‖abelianFourierCoeff (fun y => (normIndG G (A i) y : ℂ)) γ‖) ^ 4 =
            ((∏ i ∈ B,
              ‖abelianFourierCoeff (fun y => (normIndG G (A i) y : ℂ)) γ‖) ^ 2) ^ 2 := by ring
        rw [hsq2]
        have h1 : ((∏ i ∈ B,
            ‖abelianFourierCoeff (fun y => (normIndG G (A i) y : ℂ)) γ‖) ^ 2) ^ 2 ≤
            ((1 / 2 : ℝ) ^ B.card) ^ 2 :=
          pow_le_pow_left₀ (sq_nonneg _) hprod_B_sq.le 2
        have h2 : ((1 / 2 : ℝ) ^ B.card) ^ 2 ≤ ((1 / 2 : ℝ) ^ (N / 4)) ^ 4 := by
          rw [← pow_mul, ← pow_mul]
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : N / 4 * 4 ≤ B.card * 2)
        exact h1.trans h2
      have hB_le : ∏ i ∈ B,
          ‖abelianFourierCoeff (fun y => (normIndG G (A i) y : ℂ)) γ‖ ≤
          (1 / 2 : ℝ) ^ (N / 4) := by
        by_contra hgt
        push Not at hgt
        have hlt4 := pow_lt_pow_left₀ hgt (by positivity) (by norm_num : 4 ≠ 0)
        linarith
      have hbase_le : ‖abelianFourierCoeff convBase γ‖ ≤ (1 / 2 : ℝ) ^ (N / 4) := by
        dsimp only [convBase]
        rw [abelianFourierCoeff_iterAbelianConv, norm_mul]
        have hlist_norm :
            ‖(List.map (fun Ai => abelianFourierCoeff (fun y => (normIndG G Ai y : ℂ)) γ)
              (List.ofFn A)).prod‖ =
            (List.map (fun Ai => ‖abelianFourierCoeff (fun y => (normIndG G Ai y : ℂ)) γ‖)
              (List.ofFn A)).prod := by
          rw [List.map_ofFn, List.map_ofFn, List.prod_ofFn, List.prod_ofFn, norm_prod]
          rfl
        rw [hlist_norm]
        have hh1 := norm_abelianFourierCoeff_le_one hh γ
        calc
          ‖abelianFourierCoeff h γ‖ *
              (List.map (fun Ai => ‖abelianFourierCoeff (fun y => (normIndG G Ai y : ℂ)) γ‖)
                (List.ofFn A)).prod
              ≤ 1 * (∏ i ∈ B, ‖abelianFourierCoeff (fun y => (normIndG G (A i) y : ℂ)) γ‖) :=
                mul_le_mul hh1 hprod_all_le_B (List.prod_nonneg fun x hx => by
                  obtain ⟨Ai, _, rfl⟩ := List.mem_map.mp hx
                  exact norm_nonneg _) zero_le_one
          _ ≤ (1 / 2 : ℝ) ^ (N / 4) := by rwa [one_mul]
      simpa [hHγ, norm_mul, norm_charVal] using hbase_le
  calc
    ‖∑ γ : AddChar G Circle,
        (abelianFourierCoeff convBase γ *
          (1 - abelianFourierCoeff (fun v => (normIndG G (subgroupFinset H) v : ℂ)) γ)) *
          charVal γ x‖
        ≤ ∑ γ : AddChar G Circle,
            ‖abelianFourierCoeff convBase γ *
              (1 - abelianFourierCoeff (fun v => (normIndG G (subgroupFinset H) v : ℂ)) γ) *
              charVal γ x‖ := norm_sum_le _ _
    _ ≤ ∑ _γ : AddChar G Circle, (1 / 2 : ℝ) ^ (N / 4) :=
        Finset.sum_le_sum fun γ _ => hterm_le γ
    _ = (Fintype.card G : ℝ) * (1 / 2 : ℝ) ^ (N / 4) := by
        rw [Finset.sum_const, Finset.card_univ, card_addCharCircle, nsmul_eq_mul]

/-- Real-valued expectation form of `claim20_abelian_multiconv_fourier_decay`. -/
theorem claim20_abelian_multiconv_fourier_decay_real {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {N : ℕ} (hN : 0 < N) (A : Fin N → Finset G) (hA : ∀ i, (A i).Nonempty)
    (B : Finset (Fin N)) (hB_size : N ≤ 2 * B.card)
    (S : Finset (AddChar G Circle))
    (hS : ∀ γ : AddChar G Circle,
      (B.card : ℝ) / 2 ≤ ∑ i ∈ B,
        ‖abelianFourierCoeff (fun x => (normIndG G (A i) x : ℂ)) γ‖ ^ 2 →
      γ ∈ S)
    (h : G → ℝ) (hh : ∀ x : G, |h x| ≤ 1) (x : G) :
    let H := annihilatorSubgroup (S : Set (AddChar G Circle))
    |(iterAbelianConv (fun z => (h z : ℂ)) (List.ofFn A) x).re -
      (abelianConv (iterAbelianConv (fun z => (h z : ℂ)) (List.ofFn A))
        (fun v => (normIndG G (subgroupFinset H) v : ℂ)) x).re| ≤
      (Fintype.card G : ℝ) * (1 / 2 : ℝ) ^ (N / 4) := by
  have hdec := claim20_abelian_multiconv_fourier_decay hN A hA B hB_size S hS
    (fun z => (h z : ℂ)) (fun z => by simpa [Complex.norm_real] using hh z) x
  have hre := Complex.abs_re_le_norm
    (iterAbelianConv (fun z => (h z : ℂ)) (List.ofFn A) x -
      abelianConv (iterAbelianConv (fun z => (h z : ℂ)) (List.ofFn A))
        (fun v => (normIndG G (subgroupFinset (annihilatorSubgroup (S : Set _))) v : ℂ)) x)
  rw [Complex.sub_re] at hre
  exact hre.trans hdec

end AMGMDecay

/-! ## Section 5: Finite-LP Yao Minimax via Farkas Cone Dichotomy (`[HLY19-E6]`) -/

section YaoMinimax

/-- Probability distribution on a finite type `α`: nonnegative weights summing to `1`. -/
def IsProbDist {α : Type*} [Fintype α] (D : α → ℝ) : Prop :=
  (∀ x : α, 0 ≤ D x) ∧ ∑ x : α, D x = 1

/-- **Finite-LP Yao's Minimax Principle via Farkas Cone Dichotomy (`[HLY19-E6]`):**
For any finite nonempty input space `X`, finite nonempty hypothesis class `H`, loss function
`loss : H → X → ℝ`, and threshold `ε : ℝ`, if every input distribution `D` admits a hypothesis
`h : H` with `𝔼_{x ~ D}[loss h x] ≤ ε`, then there exists a randomized mixture `μ` over `H` with
worst-case expected loss `≤ ε` at every `x ∈ X`. -/
theorem yao_minimax_farkas {X H : Type*} [Fintype X] [Nonempty X] [Fintype H] [Nonempty H]
    (loss : H → X → ℝ) (ε : ℝ)
    (hdist : ∀ D : X → ℝ, IsProbDist D → ∃ h : H, ∑ x : X, D x * loss h x ≤ ε) :
    ∃ μ : H → ℝ, IsProbDist μ ∧ ∀ x : X, ∑ h : H, μ h * loss h x ≤ ε := by
  classical
  let m := Fintype.card X
  let kH := Fintype.card H
  let eX : X ≃ Fin m := Fintype.equivFin X
  let eH : H ≃ Fin kH := Fintype.equivFin H
  let b : Fin (m + 1) → ℝ := Fin.lastCases 1 (fun _ => ε)
  let wHyp : Fin kH → (Fin (m + 1) → ℝ) := fun j =>
    Fin.lastCases 1 (fun i => loss (eH.symm j) (eX.symm i))
  let wSlack : Fin m → (Fin (m + 1) → ℝ) := fun j =>
    Fin.lastCases 0 (fun i => if i = j then 1 else 0)
  let W : List (Fin (m + 1) → ℝ) := (List.ofFn wHyp) ++ (List.ofFn wSlack)
  have hb_inCone : InCone ℝ W b := by
    rw [farkas_cone_dichotomy]
    rintro ⟨ψ, hW, hpos⟩
    let d : X → ℝ := fun x => ψ (Fin.castSucc (eX x))
    let t : ℝ := ψ (Fin.last m)
    have hd_nonpos : ∀ x : X, d x ≤ 0 := by
      intro x
      have hmem : wSlack (eX x) ∈ W := List.mem_append_right _ (List.mem_ofFn.mpr ⟨eX x, rfl⟩)
      have hdot := hW (wSlack (eX x)) hmem
      have hcalc : vecDot (wSlack (eX x)) ψ = d x := by
        dsimp only [vecDot, wSlack, d]
        rw [Fin.sum_univ_castSucc]
        simp [Fin.lastCases_last, Fin.lastCases_castSucc]
      linarith
    let p : X → ℝ := fun x => -d x
    have hp_nonneg : ∀ x : X, 0 ≤ p x := fun x => neg_nonneg.mpr (hd_nonpos x)
    have hdot_b : vecDot b ψ = t - ε * ∑ x : X, p x := by
      dsimp only [vecDot, b, t, p, d]
      rw [Fin.sum_univ_castSucc, Fin.lastCases_last]
      have hsum : ∑ i : Fin m, Fin.lastCases 1 (fun _ : Fin m => ε) (Fin.castSucc i) *
          ψ (Fin.castSucc i) = -(ε * ∑ x : X, -ψ (Fin.castSucc (eX x))) := by
        simp only [Fin.lastCases_castSucc, ← Finset.mul_sum]
        rw [← Equiv.sum_comp eX (fun i => ψ (Fin.castSucc i)), Finset.sum_neg_distrib, mul_neg,
          neg_neg]
      rw [hsum]
      ring
    have hdot_hyp : ∀ h : H, t - ∑ x : X, p x * loss h x ≤ 0 := by
      intro h
      have hmem : wHyp (eH h) ∈ W := List.mem_append_left _ (List.mem_ofFn.mpr ⟨eH h, rfl⟩)
      have hdot := hW (wHyp (eH h)) hmem
      have hcalc : vecDot (wHyp (eH h)) ψ = t - ∑ x : X, p x * loss h x := by
        dsimp only [vecDot, wHyp, t, p, d]
        rw [Fin.sum_univ_castSucc, Fin.lastCases_last]
        have hsum : ∑ i : Fin m, Fin.lastCases 1
            (fun k => loss (eH.symm (eH h)) (eX.symm k)) (Fin.castSucc i) *
            ψ (Fin.castSucc i) = -∑ x : X, -ψ (Fin.castSucc (eX x)) * loss h x := by
          simp only [Fin.lastCases_castSucc, Equiv.symm_apply_apply]
          rw [← Equiv.sum_comp eX (fun i => loss h (eX.symm i) * ψ (Fin.castSucc i))]
          simp only [Equiv.symm_apply_apply, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hsum]
        ring
      linarith
    have hS_pos : 0 < ∑ x : X, p x := by
      by_contra hS_le
      have hS0 : ∑ x : X, p x = 0 :=
        le_antisymm (not_lt.mp hS_le) (Finset.sum_nonneg fun x _ => hp_nonneg x)
      have hp0 : ∀ x : X, p x = 0 := fun x =>
        le_antisymm ((Finset.single_le_sum (fun y _ => hp_nonneg y)
          (Finset.mem_univ x)).trans hS0.le) (hp_nonneg x)
      obtain ⟨h₀⟩ := ‹Nonempty H›
      rw [hS0, mul_zero, sub_zero] at hdot_b
      have h1 : 0 < t := by linarith [hpos, hdot_b]
      have h2 : t ≤ 0 := by
        have ht := hdot_hyp h₀
        have hz : ∑ x : X, p x * loss h₀ x = 0 :=
          Finset.sum_eq_zero fun x _ => by rw [hp0 x, zero_mul]
        linarith
      linarith
    let S : ℝ := ∑ x : X, p x
    let D : X → ℝ := fun x => p x / S
    have hD : IsProbDist D := by
      refine ⟨fun x => div_nonneg (hp_nonneg x) hS_pos.le, ?_⟩
      dsimp only [D]
      rw [← Finset.sum_div, div_self hS_pos.ne']
    obtain ⟨h_good, h_good_le⟩ := hdist D hD
    have ht_lt : ε * S < t := by linarith [hpos, hdot_b]
    have ht_le : t ≤ ∑ x : X, p x * loss h_good x := by linarith [hdot_hyp h_good]
    have hmul : ε * S < ∑ x : X, p x * loss h_good x := lt_of_lt_of_le ht_lt ht_le
    have hdiv := div_lt_div_of_pos_right hmul hS_pos
    rw [mul_div_cancel_right₀ _ hS_pos.ne', Finset.sum_div] at hdiv
    have hDsum : ∑ x : X, D x * loss h_good x = (∑ x : X, p x * loss h_good x / S) := by
      refine Finset.sum_congr rfl fun x _ => by dsimp only [D]; ring
    linarith [hDsum, h_good_le, hdiv]
  rw [PNP.ConicalJuntaAndNonnegRankCore.inCone_iff_exists_fin_weights] at hb_inCone
  obtain ⟨cs, hcs, hsum⟩ := hb_inCone
  have hlen : W.length = kH + m := by
    dsimp only [W]
    rw [List.length_append, List.length_ofFn, List.length_ofFn]
  let eW : Fin (kH + m) ≃ Fin W.length :=
    { toFun := fun k => ⟨k.1, by omega⟩
      invFun := fun k => ⟨k.1, by omega⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let cs' : Fin (kH + m) → ℝ := fun k => cs (eW k)
  have hsum_cast : (∑ k : Fin (kH + m), cs' k •
      PNP.ConicalJuntaAndNonnegRankCore.listAt W (eW k)) = b := by
    rw [← hsum, PNP.ConicalJuntaAndNonnegRankCore.listSum_eq_fin_sum]
    have hlistAt_id : ∀ i : Fin (List.finRange W.length).length,
        PNP.ConicalJuntaAndNonnegRankCore.listAt (List.finRange W.length) i =
          (Fin.castOrderIso List.length_finRange).toEquiv i := by
      intro i
      apply Fin.ext
      dsimp only [PNP.ConicalJuntaAndNonnegRankCore.listAt]
      simp
    have hfin_eq : ∑ i : Fin (List.finRange W.length).length,
        cs (PNP.ConicalJuntaAndNonnegRankCore.listAt (List.finRange W.length) i) •
          PNP.ConicalJuntaAndNonnegRankCore.listAt W
            (PNP.ConicalJuntaAndNonnegRankCore.listAt (List.finRange W.length) i) =
        ∑ i : Fin W.length, cs i • PNP.ConicalJuntaAndNonnegRankCore.listAt W i := by
      refine Fintype.sum_equiv (Fin.castOrderIso (List.length_finRange)).toEquiv _ _ fun i => ?_
      rw [hlistAt_id i]
    rw [hfin_eq]
    exact Equiv.sum_comp eW (fun k => cs k • PNP.ConicalJuntaAndNonnegRankCore.listAt W k)
  have helem_hyp : ∀ i : Fin kH,
      PNP.ConicalJuntaAndNonnegRankCore.listAt W (eW (Fin.castAdd m i)) = wHyp i := by
    intro i
    have hlt : i.1 < (List.ofFn wHyp).length := by rw [List.length_ofFn]; exact i.isLt
    change PNP.ConicalJuntaAndNonnegRankCore.listAt (List.ofFn wHyp ++ List.ofFn wSlack)
      ⟨i.1, by rw [List.length_append, List.length_ofFn, List.length_ofFn]; omega⟩ = wHyp i
    dsimp only [PNP.ConicalJuntaAndNonnegRankCore.listAt]
    rw [List.getElem_append_left hlt, List.getElem_ofFn]
  have helem_slack : ∀ j : Fin m,
      PNP.ConicalJuntaAndNonnegRankCore.listAt W (eW (Fin.natAdd kH j)) = wSlack j := by
    intro j
    have hle : (List.ofFn wHyp).length ≤ kH + j.1 := by
      rw [List.length_ofFn]; exact Nat.le_add_right _ _
    change PNP.ConicalJuntaAndNonnegRankCore.listAt (List.ofFn wHyp ++ List.ofFn wSlack)
      ⟨kH + j.1, by rw [List.length_append, List.length_ofFn, List.length_ofFn]; omega⟩ = wSlack j
    dsimp only [PNP.ConicalJuntaAndNonnegRankCore.listAt]
    rw [List.getElem_append_right hle, List.getElem_ofFn]
    congr 1; ext; simp [List.length_ofFn]
  let μ : H → ℝ := fun h => cs' (Fin.castAdd m (eH h))
  have hμ_nn : ∀ h : H, 0 ≤ μ h := fun h => hcs _
  have hμ_sum1 : ∑ h : H, μ h = 1 := by
    have h1 := congrFun hsum_cast (Fin.last m)
    rw [Finset.sum_apply, Fin.sum_univ_add] at h1
    have hL : ∑ i : Fin kH, (cs' (Fin.castAdd m i) •
        PNP.ConicalJuntaAndNonnegRankCore.listAt W (eW (Fin.castAdd m i))) (Fin.last m) =
        ∑ h : H, μ h := by
      rw [← Equiv.sum_comp eH (fun i => (cs' (Fin.castAdd m i) •
        PNP.ConicalJuntaAndNonnegRankCore.listAt W (eW (Fin.castAdd m i))) (Fin.last m))]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, helem_hyp]
      dsimp only [wHyp]
      rw [Fin.lastCases_last, mul_one]
    have hR : ∑ j : Fin m, (cs' (Fin.natAdd kH j) •
        PNP.ConicalJuntaAndNonnegRankCore.listAt W (eW (Fin.natAdd kH j))) (Fin.last m) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, helem_slack]
      dsimp only [wSlack]
      rw [Fin.lastCases_last, mul_zero]
    rw [hL, hR, add_zero] at h1
    simpa [b, Fin.lastCases_last] using h1
  refine ⟨μ, ⟨hμ_nn, hμ_sum1⟩, fun x => ?_⟩
  have hx := congrFun hsum_cast (Fin.castSucc (eX x))
  rw [Finset.sum_apply, Fin.sum_univ_add] at hx
  have hL : ∑ i : Fin kH, (cs' (Fin.castAdd m i) •
      PNP.ConicalJuntaAndNonnegRankCore.listAt W (eW (Fin.castAdd m i)))
      (Fin.castSucc (eX x)) = ∑ h : H, μ h * loss h x := by
    rw [← Equiv.sum_comp eH (fun i => (cs' (Fin.castAdd m i) •
      PNP.ConicalJuntaAndNonnegRankCore.listAt W (eW (Fin.castAdd m i)))
      (Fin.castSucc (eX x)))]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, helem_hyp]
    dsimp only [wHyp]
    rw [Fin.lastCases_castSucc, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have hR_nn : 0 ≤ ∑ j : Fin m, (cs' (Fin.natAdd kH j) •
      PNP.ConicalJuntaAndNonnegRankCore.listAt W (eW (Fin.natAdd kH j)))
      (Fin.castSucc (eX x)) := by
    refine Finset.sum_nonneg fun j _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, helem_slack]
    dsimp only [wSlack]
    rw [Fin.lastCases_castSucc]
    refine mul_nonneg (hcs _) ?_
    split_ifs <;> norm_num
  have hbx : b (Fin.castSucc (eX x)) = ε := by simp [b, Fin.lastCases_castSucc]
  linarith [hx, hL, hR_nn, hbx]

/-- Exact Boolean Yao minimax corollary (`loss h x = if h x = f x then 0 else 1`):
if every distribution `D` has a deterministic hypothesis matching `f` with probability `≥ q`,
then there exists a randomized mixture achieving pointwise success probability `≥ q`. -/
theorem yao_minimax_exact_bool {X H : Type*} [Fintype X] [Nonempty X] [Fintype H] [Nonempty H]
    (eval : H → X → Bool) (f : X → Bool) (q : ℝ)
    (hdist : ∀ D : X → ℝ, IsProbDist D →
      ∃ h : H, q ≤ ∑ x : X, D x * (if eval h x = f x then (1 : ℝ) else 0)) :
    ∃ μ : H → ℝ, IsProbDist μ ∧
      ∀ x : X, q ≤ ∑ h : H, μ h * (if eval h x = f x then (1 : ℝ) else 0) := by
  let loss : H → X → ℝ := fun h x => if eval h x = f x then 0 else 1
  have hloss : ∀ D : X → ℝ, IsProbDist D → ∃ h : H, ∑ x : X, D x * loss h x ≤ 1 - q := by
    intro D hD
    obtain ⟨h, hq⟩ := hdist D hD
    refine ⟨h, ?_⟩
    have hsplit : ∑ x : X, D x * loss h x =
        (∑ x : X, D x) - ∑ x : X, D x * (if eval h x = f x then (1 : ℝ) else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [loss]
      by_cases he : eval h x = f x <;> simp [he]
    rw [hsplit, hD.2]
    linarith
  obtain ⟨μ, hμ, hpt⟩ := yao_minimax_farkas loss (1 - q) hloss
  refine ⟨μ, hμ, fun x => ?_⟩
  have hsplit : ∑ h : H, μ h * loss h x =
      (∑ h : H, μ h) - ∑ h : H, μ h * (if eval h x = f x then (1 : ℝ) else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun h _ => ?_
    dsimp only [loss]
    by_cases he : eval h x = f x <;> simp [he]
  have hptx := hpt x
  rw [hsplit, hμ.2] at hptx
  linarith

/-- Finite-grid `Q_M` `ℓ₂` Yao minimax corollary (`[HLY19-E6]`):
discretized `[0, 1]`-valued hypotheses over `Fin (M + 1)` form a finite class where
distributional `ℓ₂` error `≤ ε` transfers directly to pointwise `ℓ₂` error `≤ ε`. -/
theorem yao_minimax_l2_grid {X H : Type*} [Fintype X] [Nonempty X] [Fintype H] [Nonempty H]
    (eval : H → X → ℝ) (f : X → ℝ) (ε : ℝ)
    (hdist : ∀ D : X → ℝ, IsProbDist D → ∃ h : H, ∑ x : X, D x * (eval h x - f x) ^ 2 ≤ ε) :
    ∃ μ : H → ℝ, IsProbDist μ ∧ ∀ x : X, ∑ h : H, μ h * (eval h x - f x) ^ 2 ≤ ε :=
  yao_minimax_farkas (fun h x => (eval h x - f x) ^ 2) ε hdist

end YaoMinimax

end PNP.HLY19AbelianChangAndFourierCore
