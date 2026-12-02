/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FractionalRectangleCoverCore
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# KKN Direct-Sum Multiplicativity, Lovász's Integrality Gap, & Amortized Communication

This module proves the core structural theorems of Karchmer–Kushilevitz–Nisan (1995, *SIAM J.
Discrete Math.* 8(1):76–92, `doi:10.1137/s0895480192238482`; *Structures* 1992,
`doi:10.1109/sct.1992.215401`):

1. **Exact Direct-Sum Multiplicativity for Fractional Covers (`Section 1`):**
   - Defines the direct-sum tensor product `relProd R₁ R₂` (`R₁ ⊗ R₂`) and `k`-fold tensor
     power `relPow R k` (`R^{⊗ k}`), along with isomorphism invariance
     (`coverNum_and_fracCover_congr`).
   - Proves **both inequalities unconditionally**: `fracCover (relProd R₁ R₂) ≤ fracCover R₁ *
     fracCover R₂` via product fractional covers, and `fracCover R₁ * fracCover R₂ ≤
     fracCover (relProd R₁ R₂)` via product optimal LP-dual distributions projected onto
     marginal monochromatic rectangles (`relProd_isMonoRect_proj_fst`, `relProd_isMonoRect_proj_snd`).
   - Obtains **exact multiplicativity** `kkn_fracCover_directSum_mul` and the exact power law
     `kkn_fracCover_pow` (`fracCover (relPow R k) = (fracCover R) ^ k`).
2. **Lovász's Greedy Set-Cover Integrality Gap (`Section 2`):**
   - Formalizes the greedy rectangle-selection invariant (`|uncovered_t| ≤ (1 - 1 / C_frac)^t ·
     |U|`) using `Real.add_one_le_exp`, proving constructively that every finite communication
     search relation satisfies `coverNum R ≤ fracCover R * (1 + Real.log (|X| * |Y|))` and
     `coverNum R ≤ fracCover R * (1 + ⌈Real.log (|X| * |Y|)⌉₊)` (`kkn_coverNum_le_log_mul_fracCover`).
3. **Amortized Nondeterministic Communication Complexity (`Section 3`, KKN Theorem 3.1):**
   - Defines `nondetCommBits R := Nat.clog 2 (coverNum R)`, establishes the explicit finite-`k`
     two-sided sandwich `kkn_amortized_nondet_sandwich`, and proves the exact asymptotic limit
     `lim_{k → ∞} nondetCommBits (relPow R k) / k = log₂ (fracCover R)`
     (`kkn_amortized_nondet_eq_log_fracCover`).
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.KKNDirectSumAndIntegralityGapCore

open Classical
open PNP.FractionalRectangleCoverCore

/-! ## Section 1: Equiv Invariance & Direct-Sum Multiplicativity (`R₁ ⊗ R₂`) -/

section EquivInvariance

variable {X₁ Y₁ O₁ X₂ Y₂ O₂ : Type*}
  [Fintype X₁] [DecidableEq X₁] [Fintype Y₁] [DecidableEq Y₁]
  [Fintype X₂] [DecidableEq X₂] [Fintype Y₂] [DecidableEq Y₂]

/-- Map a rectangle `q : Rect X₁ Y₁` forward along bijections `eX : X₁ ≃ X₂`, `eY : Y₁ ≃ Y₂`. -/
def mapRectEquiv (eX : X₁ ≃ X₂) (eY : Y₁ ≃ Y₂) (q : Rect X₁ Y₁) : Rect X₂ Y₂ :=
  ⟨q.A.map eX.toEmbedding, q.B.map eY.toEmbedding⟩

/-- Mapping a rectangle along inverse bijections cancels identically. -/
theorem mapRectEquiv_symm (eX : X₁ ≃ X₂) (eY : Y₁ ≃ Y₂) (q : Rect X₁ Y₁) :
    mapRectEquiv eX.symm eY.symm (mapRectEquiv eX eY q) = q := by
  cases q with
  | mk A B =>
      simp only [mapRectEquiv]
      congr 1 <;> ext z <;> simp

private theorem isMonoRect_mapEquiv {R₁ : CommRel X₁ Y₁ O₁} {R₂ : CommRel X₂ Y₂ O₂}
    (eX : X₁ ≃ X₂) (eY : Y₁ ≃ Y₂) (eO : O₁ ≃ O₂)
    (hrel : ∀ x y o, R₁.rel x y o ↔ R₂.rel (eX x) (eY y) (eO o))
    {q : Rect X₁ Y₁} (hq : R₁.IsMonoRect q) :
    R₂.IsMonoRect (mapRectEquiv eX eY q) := by
  obtain ⟨o, ho⟩ := hq
  refine ⟨eO o, fun x₂ hx₂ y₂ hy₂ => ?_⟩
  rcases Finset.mem_map.mp hx₂ with ⟨x₁, hx₁, rfl⟩
  rcases Finset.mem_map.mp hy₂ with ⟨y₁, hy₁, rfl⟩
  exact (hrel x₁ y₁ o).mp (ho x₁ hx₁ y₁ hy₁)

private theorem coverNum_and_fracCover_congr_dir
    {A₁ B₁ C₁ A₂ B₂ C₂ : Type*}
    [Fintype A₁] [DecidableEq A₁] [Fintype B₁] [DecidableEq B₁]
    [Fintype A₂] [DecidableEq A₂] [Fintype B₂] [DecidableEq B₂]
    (S₁ : CommRel A₁ B₁ C₁) (S₂ : CommRel A₂ B₂ C₂)
    (fA : A₁ ≃ A₂) (fB : B₁ ≃ B₂) (fC : C₁ ≃ C₂)
    (hd : ∀ x y, S₁.dom x y ↔ S₂.dom (fA x) (fB y))
    (hr : ∀ x y o, S₁.rel x y o ↔ S₂.rel (fA x) (fB y) (fC o)) :
    coverNum S₂ ≤ coverNum S₁ ∧ fracCover S₂ ≤ fracCover S₁ := by
  constructor
  · obtain ⟨T, hT, hcard⟩ := coverNumLP_achievable (commRel_domPair_covered S₁)
    let T' : Finset (Rect A₂ B₂) := T.image (fun q => mapRectEquiv fA fB q.1)
    have hmono' : ∀ q ∈ T', S₂.IsMonoRect q := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨q₁, _, rfl⟩
      exact isMonoRect_mapEquiv fA fB fC hr q₁.2
    have hcov' : ∀ x₂ y₂, S₂.dom x₂ y₂ → ∃ q ∈ T', x₂ ∈ q.A ∧ y₂ ∈ q.B := by
      intro x₂ y₂ hxy₂
      have hxy₁ : S₁.dom (fA.symm x₂) (fB.symm y₂) := (hd _ _).mpr (by simpa using hxy₂)
      obtain ⟨q₁, hq₁T, hx₁, hy₁⟩ := hT ⟨(fA.symm x₂, fB.symm y₂), hxy₁⟩
      refine ⟨mapRectEquiv fA fB q₁.1, Finset.mem_image_of_mem _ hq₁T, ?_, ?_⟩
      · exact Finset.mem_map.mpr ⟨fA.symm x₂, hx₁, fA.apply_symm_apply x₂⟩
      · exact Finset.mem_map.mpr ⟨fB.symm y₂, hy₁, fB.apply_symm_apply y₂⟩
    exact (coverNum_le_of_finset S₂ T' hmono' hcov').trans ((Finset.card_image_le).trans hcard.le)
  · obtain ⟨w, hw, hsum⟩ := lp_fracCover_attained (commRel_domPair_covered S₁)
    let fRect : S₁.MonoRect → Rect A₂ B₂ := fun q => mapRectEquiv fA fB q.1
    have hfRect_inj : Function.Injective fRect := by
      intro q₁ q₂ h
      apply Subtype.ext
      have hback := congrArg (mapRectEquiv fA.symm fB.symm) h
      simpa [fRect, mapRectEquiv_symm] using hback
    let T' : Finset (Rect A₂ B₂) := Finset.univ.image fRect
    let w' : Rect A₂ B₂ → ℝ := fun q =>
      if hq : ∃ q₁ : S₁.MonoRect, fRect q₁ = q then w (Classical.choose hq) else 0
    have hw'0 : ∀ q ∈ T', 0 ≤ w' q := by
      intro q _
      by_cases hq : ∃ q₁ : S₁.MonoRect, fRect q₁ = q
      · simp only [w', hq, ↓reduceDIte]; exact hw.1 _
      · simp only [w', hq, ↓reduceDIte]; exact le_rfl
    have hmono' : ∀ q ∈ T', S₂.IsMonoRect q := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨q₁, _, rfl⟩
      exact isMonoRect_mapEquiv fA fB fC hr q₁.2
    have hcov' : ∀ x₂ y₂, S₂.dom x₂ y₂ →
        (1 : ℝ) ≤ ∑ q ∈ T'.filter (fun q => x₂ ∈ q.A ∧ y₂ ∈ q.B), w' q := by
      intro x₂ y₂ hxy₂
      have hxy₁ : S₁.dom (fA.symm x₂) (fB.symm y₂) := (hd _ _).mpr (by simpa using hxy₂)
      have hwCov := hw.2 ⟨(fA.symm x₂, fB.symm y₂), hxy₁⟩
      refine hwCov.trans (le_of_eq ?_)
      refine Finset.sum_bij (fun q₁ _ => fRect q₁) ?_ ?_ ?_ ?_
      · intro q₁ hq₁
        obtain ⟨hx₁, hy₁⟩ := (Finset.mem_filter.mp hq₁).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ q₁), ?_, ?_⟩
        · exact Finset.mem_map.mpr ⟨fA.symm x₂, hx₁, fA.apply_symm_apply x₂⟩
        · exact Finset.mem_map.mpr ⟨fB.symm y₂, hy₁, fB.apply_symm_apply y₂⟩
      · intro q₁ _ q₂ _ h
        exact hfRect_inj h
      · intro q₂ hq₂
        obtain ⟨hq₂T, hx₂, hy₂⟩ := Finset.mem_filter.mp hq₂
        rcases Finset.mem_image.mp hq₂T with ⟨q₁, _, rfl⟩
        refine ⟨q₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, rfl⟩
        · rcases Finset.mem_map.mp hx₂ with ⟨a, ha, haeq⟩
          have ha' : a = fA.symm x₂ := by
            have := congrArg fA.symm haeq
            simpa using this
          dsimp only
          rwa [← ha']
        · rcases Finset.mem_map.mp hy₂ with ⟨b, hb, hbeq⟩
          have hb' : b = fB.symm y₂ := by
            have := congrArg fB.symm hbeq
            simpa using this
          dsimp only
          rwa [← hb']
      · intro q₁ _
        have hex : ∃ r : S₁.MonoRect, fRect r = fRect q₁ := ⟨q₁, rfl⟩
        have hch : Classical.choose hex = q₁ := hfRect_inj (Classical.choose_spec hex)
        simp only [w', hex, ↓reduceDIte, hch]
    have hsum' : ∑ q ∈ T', w' q = ∑ q₁ : S₁.MonoRect, w q₁ := by
      refine (Finset.sum_bij (fun q₁ _ => fRect q₁) ?_ ?_ ?_ ?_).symm
      · intro q₁ _; exact Finset.mem_image_of_mem _ (Finset.mem_univ q₁)
      · intro q₁ _ q₂ _ h; exact hfRect_inj h
      · intro q₂ hq₂
        rcases Finset.mem_image.mp hq₂ with ⟨q₁, _, rfl⟩
        exact ⟨q₁, Finset.mem_univ _, rfl⟩
      · intro q₁ _
        have hex : ∃ r : S₁.MonoRect, fRect r = fRect q₁ := ⟨q₁, rfl⟩
        have hch : Classical.choose hex = q₁ := hfRect_inj (Classical.choose_spec hex)
        simp only [w', hex, ↓reduceDIte, hch]
    have hle := fracCover_le_of_finset_weights S₂ T' w' hw'0 hmono' hcov'
    rw [hsum', hsum] at hle
    exact hle

/-- Isomorphism invariance of `coverNum` and `fracCover` under equivalences of Alice inputs,
Bob inputs, and outputs preserving `dom` and `rel`. -/
theorem coverNum_and_fracCover_congr {R₁ : CommRel X₁ Y₁ O₁} {R₂ : CommRel X₂ Y₂ O₂}
    (eX : X₁ ≃ X₂) (eY : Y₁ ≃ Y₂) (eO : O₁ ≃ O₂)
    (hdom : ∀ x y, R₁.dom x y ↔ R₂.dom (eX x) (eY y))
    (hrel : ∀ x y o, R₁.rel x y o ↔ R₂.rel (eX x) (eY y) (eO o)) :
    coverNum R₁ = coverNum R₂ ∧ fracCover R₁ = fracCover R₂ := by
  have hrel_symm : ∀ x₂ y₂ o₂, R₂.rel x₂ y₂ o₂ ↔ R₁.rel (eX.symm x₂) (eY.symm y₂) (eO.symm o₂) := by
    intro x₂ y₂ o₂
    have h := hrel (eX.symm x₂) (eY.symm y₂) (eO.symm o₂)
    simpa using h.symm
  have h1 := coverNum_and_fracCover_congr_dir R₁ R₂ eX eY eO hdom hrel
  have h2 := coverNum_and_fracCover_congr_dir R₂ R₁ eX.symm eY.symm eO.symm
    (fun x₂ y₂ => by simpa using (hdom (eX.symm x₂) (eY.symm y₂)).symm) hrel_symm
  exact ⟨Nat.le_antisymm h2.1 h1.1, le_antisymm h2.2 h1.2⟩

end EquivInvariance

section DirectSum

variable {X₁ Y₁ O₁ X₂ Y₂ O₂ : Type*}
  [Fintype X₁] [DecidableEq X₁] [Fintype Y₁] [DecidableEq Y₁]
  [Fintype X₂] [DecidableEq X₂] [Fintype Y₂] [DecidableEq Y₂]

/-- Cartesian product rectangle `(A₁ × A₂) × (B₁ × B₂)` in `(X₁ × X₂) × (Y₁ × Y₂)`. -/
def prodRect (q₁ : Rect X₁ Y₁) (q₂ : Rect X₂ Y₂) : Rect (X₁ × X₂) (Y₁ × Y₂) :=
  ⟨q₁.A ×ˢ q₂.A, q₁.B ×ˢ q₂.B⟩

/-- Direct-sum (tensor product) communication search relation `R₁ ⊗ R₂`: Alice receives
`(x₁, x₂)`, Bob receives `(y₁, y₂)`, and valid outputs `(o₁, o₂)` must simultaneously solve
`R₁` and `R₂`. -/
def relProd (R₁ : CommRel X₁ Y₁ O₁) (R₂ : CommRel X₂ Y₂ O₂) :
    CommRel (X₁ × X₂) (Y₁ × Y₂) (O₁ × O₂) where
  dom x y := R₁.dom x.1 y.1 ∧ R₂.dom x.2 y.2
  rel x y o := R₁.rel x.1 y.1 o.1 ∧ R₂.rel x.2 y.2 o.2
  total x y h := by
    obtain ⟨o₁, ho₁⟩ := R₁.total x.1 y.1 h.1
    obtain ⟨o₂, ho₂⟩ := R₂.total x.2 y.2 h.2
    exact ⟨(o₁, o₂), ho₁, ho₂⟩

/-- Product of monochromatic rectangles is monochromatic for `relProd R₁ R₂`. -/
theorem relProd_isMonoRect_prod {R₁ : CommRel X₁ Y₁ O₁} {R₂ : CommRel X₂ Y₂ O₂}
    {q₁ : Rect X₁ Y₁} {q₂ : Rect X₂ Y₂}
    (h₁ : R₁.IsMonoRect q₁) (h₂ : R₂.IsMonoRect q₂) :
    (relProd R₁ R₂).IsMonoRect (prodRect q₁ q₂) := by
  obtain ⟨o₁, ho₁⟩ := h₁
  obtain ⟨o₂, ho₂⟩ := h₂
  refine ⟨(o₁, o₂), fun x hx y hy => ?_⟩
  obtain ⟨hx₁, hx₂⟩ := Finset.mem_product.mp hx
  obtain ⟨hy₁, hy₂⟩ := Finset.mem_product.mp hy
  exact ⟨ho₁ x.1 hx₁ y.1 hy₁, ho₂ x.2 hx₂ y.2 hy₂⟩

/-- Marginal projection onto the first coordinate preserves monochromaticity for `relProd R₁ R₂`. -/
theorem relProd_isMonoRect_proj_fst {R₁ : CommRel X₁ Y₁ O₁} {R₂ : CommRel X₂ Y₂ O₂}
    {q : Rect (X₁ × X₂) (Y₁ × Y₂)} (hq : (relProd R₁ R₂).IsMonoRect q) :
    R₁.IsMonoRect ⟨q.A.image Prod.fst, q.B.image Prod.fst⟩ := by
  obtain ⟨⟨o₁, _⟩, ho⟩ := hq
  refine ⟨o₁, fun x₁ hx₁ y₁ hy₁ => ?_⟩
  rcases Finset.mem_image.mp hx₁ with ⟨x, hxA, rfl⟩
  rcases Finset.mem_image.mp hy₁ with ⟨y, hyB, rfl⟩
  exact (ho x hxA y hyB).1

/-- Marginal projection onto the second coordinate preserves monochromaticity for `relProd R₁ R₂`. -/
theorem relProd_isMonoRect_proj_snd {R₁ : CommRel X₁ Y₁ O₁} {R₂ : CommRel X₂ Y₂ O₂}
    {q : Rect (X₁ × X₂) (Y₁ × Y₂)} (hq : (relProd R₁ R₂).IsMonoRect q) :
    R₂.IsMonoRect ⟨q.A.image Prod.snd, q.B.image Prod.snd⟩ := by
  obtain ⟨⟨_, o₂⟩, ho⟩ := hq
  refine ⟨o₂, fun x₂ hx₂ y₂ hy₂ => ?_⟩
  rcases Finset.mem_image.mp hx₂ with ⟨x, hxA, rfl⟩
  rcases Finset.mem_image.mp hy₂ with ⟨y, hyB, rfl⟩
  exact (ho x hxA y hyB).2

/-- Integral direct-sum submultiplicativity: `coverNum (relProd R₁ R₂) ≤ coverNum R₁ * coverNum R₂`. -/
theorem coverNum_relProd_le (R₁ : CommRel X₁ Y₁ O₁) (R₂ : CommRel X₂ Y₂ O₂) :
    coverNum (relProd R₁ R₂) ≤ coverNum R₁ * coverNum R₂ := by
  obtain ⟨S₁, hS₁, hcard₁⟩ := coverNumLP_achievable (commRel_domPair_covered R₁)
  obtain ⟨S₂, hS₂, hcard₂⟩ := coverNumLP_achievable (commRel_domPair_covered R₂)
  let S : Finset (Rect (X₁ × X₂) (Y₁ × Y₂)) := (S₁ ×ˢ S₂).image fun p => prodRect p.1.1 p.2.1
  have hmono : ∀ q ∈ S, (relProd R₁ R₂).IsMonoRect q := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨⟨q₁, q₂⟩, _, rfl⟩
    exact relProd_isMonoRect_prod q₁.2 q₂.2
  have hcov : ∀ x y, (relProd R₁ R₂).dom x y → ∃ q ∈ S, x ∈ q.A ∧ y ∈ q.B := by
    intro x y hxy
    obtain ⟨q₁, hq₁, hqx₁, hqy₁⟩ := hS₁ ⟨(x.1, y.1), hxy.1⟩
    obtain ⟨q₂, hq₂, hqx₂, hqy₂⟩ := hS₂ ⟨(x.2, y.2), hxy.2⟩
    refine ⟨prodRect q₁.1 q₂.1,
      Finset.mem_image.mpr ⟨(q₁, q₂), Finset.mem_product.mpr ⟨hq₁, hq₂⟩, rfl⟩, ?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨hqx₁, hqx₂⟩
    · exact Finset.mem_product.mpr ⟨hqy₁, hqy₂⟩
  calc
    coverNum (relProd R₁ R₂) ≤ S.card := coverNum_le_of_finset (relProd R₁ R₂) S hmono hcov
    _ ≤ (S₁ ×ˢ S₂).card := Finset.card_image_le
    _ = S₁.card * S₂.card := Finset.card_product _ _
    _ = coverNum R₁ * coverNum R₂ := by
      dsimp only [coverNum]
      rw [hcard₁, hcard₂]

/-- Fractional cover submultiplicativity (`fracCover (relProd R₁ R₂) ≤ fracCover R₁ * fracCover R₂`)
via product of optimal primal fractional covers. -/
theorem fracCover_relProd_le (R₁ : CommRel X₁ Y₁ O₁) (R₂ : CommRel X₂ Y₂ O₂) :
    fracCover (relProd R₁ R₂) ≤ fracCover R₁ * fracCover R₂ := by
  obtain ⟨w₁, hw₁, hsum₁⟩ := lp_fracCover_attained (commRel_domPair_covered R₁)
  obtain ⟨w₂, hw₂, hsum₂⟩ := lp_fracCover_attained (commRel_domPair_covered R₂)
  let S : Finset (Rect (X₁ × X₂) (Y₁ × Y₂)) :=
    (Finset.univ : Finset (R₁.MonoRect × R₂.MonoRect)).image fun p => prodRect p.1.1 p.2.1
  let w : Rect (X₁ × X₂) (Y₁ × Y₂) → ℝ := fun q =>
    ∑ p₁ : R₁.MonoRect, ∑ p₂ : R₂.MonoRect, if prodRect p₁.1 p₂.1 = q then w₁ p₁ * w₂ p₂ else 0
  have hw0 : ∀ q ∈ S, 0 ≤ w q := by
    intro q _
    refine Finset.sum_nonneg fun p₁ _ => Finset.sum_nonneg fun p₂ _ => ?_
    split_ifs
    · exact mul_nonneg (hw₁.1 p₁) (hw₂.1 p₂)
    · exact le_rfl
  have hmono : ∀ q ∈ S, (relProd R₁ R₂).IsMonoRect q := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨⟨p₁, p₂⟩, _, rfl⟩
    exact relProd_isMonoRect_prod p₁.2 p₂.2
  have hcov : ∀ x y, (relProd R₁ R₂).dom x y →
      (1 : ℝ) ≤ ∑ q ∈ S.filter (fun q => x ∈ q.A ∧ y ∈ q.B), w q := by
    intro x y hxy
    have hsum_eq :
        (∑ q ∈ S.filter (fun q => x ∈ q.A ∧ y ∈ q.B), w q) =
        (∑ p₁ ∈ Finset.univ.filter (R₁.rectMem ⟨(x.1, y.1), hxy.1⟩), w₁ p₁) *
        (∑ p₂ ∈ Finset.univ.filter (R₂.rectMem ⟨(x.2, y.2), hxy.2⟩), w₂ p₂) := by
      calc
        ∑ q ∈ S.filter (fun q => x ∈ q.A ∧ y ∈ q.B), w q
            = ∑ q ∈ S, if x ∈ q.A ∧ y ∈ q.B then w q else 0 := Finset.sum_filter _ _
        _ = ∑ q ∈ S, ∑ p₁ : R₁.MonoRect, ∑ p₂ : R₂.MonoRect,
              if x ∈ q.A ∧ y ∈ q.B then
                (if prodRect p₁.1 p₂.1 = q then w₁ p₁ * w₂ p₂ else 0)
              else 0 := by
              refine Finset.sum_congr rfl fun q _ => ?_
              dsimp only [w]
              by_cases h : x ∈ q.A ∧ y ∈ q.B <;> simp [h]
        _ = ∑ p₁ : R₁.MonoRect, ∑ q ∈ S, ∑ p₂ : R₂.MonoRect,
              if x ∈ q.A ∧ y ∈ q.B then
                (if prodRect p₁.1 p₂.1 = q then w₁ p₁ * w₂ p₂ else 0)
              else 0 := Finset.sum_comm
        _ = ∑ p₁ : R₁.MonoRect, ∑ p₂ : R₂.MonoRect, ∑ q ∈ S,
              if x ∈ q.A ∧ y ∈ q.B then
                (if prodRect p₁.1 p₂.1 = q then w₁ p₁ * w₂ p₂ else 0)
              else 0 := by
              refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ p₁ : R₁.MonoRect, ∑ p₂ : R₂.MonoRect,
              if x ∈ (prodRect p₁.1 p₂.1).A ∧ y ∈ (prodRect p₁.1 p₂.1).B then w₁ p₁ * w₂ p₂ else 0 := by
              refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => ?_
              have hmemS : prodRect p₁.1 p₂.1 ∈ S :=
                Finset.mem_image_of_mem _ (Finset.mem_univ (p₁, p₂))
              have hsimp :
                  (∑ q ∈ S, if x ∈ q.A ∧ y ∈ q.B then
                    (if prodRect p₁.1 p₂.1 = q then w₁ p₁ * w₂ p₂ else 0) else 0) =
                  ∑ q ∈ S, if prodRect p₁.1 p₂.1 = q then
                    (if x ∈ q.A ∧ y ∈ q.B then w₁ p₁ * w₂ p₂ else 0) else 0 := by
                refine Finset.sum_congr rfl fun q _ => ?_
                by_cases h1 : x ∈ q.A ∧ y ∈ q.B <;> by_cases h2 : prodRect p₁.1 p₂.1 = q <;> simp [h1, h2]
              rw [hsimp, Finset.sum_ite_eq S (prodRect p₁.1 p₂.1) _]
              simp [hmemS]
        _ = ∑ p₁ : R₁.MonoRect, ∑ p₂ : R₂.MonoRect,
              (if R₁.rectMem ⟨(x.1, y.1), hxy.1⟩ p₁ then w₁ p₁ else 0) *
              (if R₂.rectMem ⟨(x.2, y.2), hxy.2⟩ p₂ then w₂ p₂ else 0) := by
              refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => ?_
              have heq12 : (x ∈ (prodRect p₁.1 p₂.1).A ∧ y ∈ (prodRect p₁.1 p₂.1).B) ↔
                  (R₁.rectMem ⟨(x.1, y.1), hxy.1⟩ p₁ ∧ R₂.rectMem ⟨(x.2, y.2), hxy.2⟩ p₂) := by
                simp only [prodRect, Finset.mem_product, CommRel.rectMem]
                tauto
              by_cases h1 : R₁.rectMem ⟨(x.1, y.1), hxy.1⟩ p₁ <;>
                by_cases h2 : R₂.rectMem ⟨(x.2, y.2), hxy.2⟩ p₂ <;>
                simp [heq12, h1, h2]
        _ = (∑ p₁ ∈ Finset.univ.filter (R₁.rectMem ⟨(x.1, y.1), hxy.1⟩), w₁ p₁) *
            (∑ p₂ ∈ Finset.univ.filter (R₂.rectMem ⟨(x.2, y.2), hxy.2⟩), w₂ p₂) := by
              rw [← Finset.sum_mul_sum, Finset.sum_filter, Finset.sum_filter]
    rw [hsum_eq]
    have h1 := hw₁.2 ⟨(x.1, y.1), hxy.1⟩
    have h2 := hw₂.2 ⟨(x.2, y.2), hxy.2⟩
    nlinarith
  have hsum_total : ∑ q ∈ S, w q = (∑ p₁ : R₁.MonoRect, w₁ p₁) * ∑ p₂ : R₂.MonoRect, w₂ p₂ := by
    calc
      ∑ q ∈ S, w q
          = ∑ p₁ : R₁.MonoRect, ∑ q ∈ S, ∑ p₂ : R₂.MonoRect,
              if prodRect p₁.1 p₂.1 = q then w₁ p₁ * w₂ p₂ else 0 := Finset.sum_comm
      _ = ∑ p₁ : R₁.MonoRect, ∑ p₂ : R₂.MonoRect, ∑ q ∈ S,
              if prodRect p₁.1 p₂.1 = q then w₁ p₁ * w₂ p₂ else 0 := by
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ p₁ : R₁.MonoRect, ∑ p₂ : R₂.MonoRect, w₁ p₁ * w₂ p₂ := by
            refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => ?_
            have hmemS : prodRect p₁.1 p₂.1 ∈ S :=
              Finset.mem_image_of_mem _ (Finset.mem_univ (p₁, p₂))
            rw [Finset.sum_ite_eq S (prodRect p₁.1 p₂.1) _]
            simp [hmemS]
      _ = (∑ p₁ : R₁.MonoRect, w₁ p₁) * ∑ p₂ : R₂.MonoRect, w₂ p₂ :=
            (Finset.sum_mul_sum _ _ _ _).symm
  have hle := fracCover_le_of_finset_weights (relProd R₁ R₂) S w hw0 hmono hcov
  rw [hsum_total, hsum₁, hsum₂] at hle
  exact hle

/-- Sum over `(x, y) ∈ q.A × q.B` restricted to `R.dom` equals the `R.DomPair` filter sum. -/
private theorem sum_dom_rect_eq {X Y O : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (R : CommRel X Y O) (q : R.MonoRect) (μ : R.DomPair → ℝ) :
    (∑ x ∈ q.1.A, ∑ y ∈ q.1.B, if h : R.dom x y then μ ⟨(x, y), h⟩ else 0) =
    ∑ u ∈ Finset.univ.filter (fun u => R.rectMem u q), μ u := by
  rw [← Finset.sum_product']
  have heq :
      (∑ p ∈ q.1.A ×ˢ q.1.B, if h : R.dom p.1 p.2 then μ ⟨p, h⟩ else 0) =
      ∑ p ∈ (q.1.A ×ˢ q.1.B).filter (fun p => R.dom p.1 p.2),
        if h : R.dom p.1 p.2 then μ ⟨p, h⟩ else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs <;> rfl
  rw [heq]
  refine Finset.sum_bij (fun p hp => ⟨p, (Finset.mem_filter.mp hp).2⟩) ?_ ?_ ?_ ?_
  · intro p hp
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Finset.mem_product.mp (Finset.mem_filter.mp hp).1⟩
  · intro _ _ _ _ h
    exact congrArg Subtype.val h
  · intro u hu
    obtain ⟨hp1, hp2⟩ := (Finset.mem_filter.mp hu).2
    exact ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp1, hp2⟩, u.2⟩, Subtype.ext rfl⟩
  · intro p hp
    simp [(Finset.mem_filter.mp hp).2]

/-- Sum over all `R.DomPair` equals the `X × Y` sum guarded by `R.dom`. -/
private theorem sum_domPair_eq {X Y O : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (R : CommRel X Y O) (μ : R.DomPair → ℝ) :
    (∑ u : R.DomPair, μ u) = ∑ p : X × Y, if h : R.dom p.1 p.2 then μ ⟨p, h⟩ else 0 := by
  have heq :
      (∑ p : X × Y, if h : R.dom p.1 p.2 then μ ⟨p, h⟩ else 0) =
      ∑ p ∈ Finset.univ.filter (fun p : X × Y => R.dom p.1 p.2),
        if h : R.dom p.1 p.2 then μ ⟨p, h⟩ else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs <;> rfl
  rw [heq]
  refine (Finset.sum_bij (fun p hp => ⟨p, (Finset.mem_filter.mp hp).2⟩) ?_ ?_ ?_ ?_).symm
  · intro _ _; exact Finset.mem_univ _
  · intro _ _ _ _ h; exact congrArg Subtype.val h
  · intro u _; exact ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩, Subtype.ext rfl⟩
  · intro p hp; simp [(Finset.mem_filter.mp hp).2]

/-- Fractional cover supermultiplicativity (`fracCover R₁ * fracCover R₂ ≤ fracCover (relProd R₁ R₂)`)
via product of optimal LP-dual packings projected onto marginal monochromatic rectangles. -/
theorem fracCover_relProd_ge (R₁ : CommRel X₁ Y₁ O₁) (R₂ : CommRel X₂ Y₂ O₂) :
    fracCover R₁ * fracCover R₂ ≤ fracCover (relProd R₁ R₂) := by
  obtain ⟨μ₁, hμ₁, hsum₁⟩ := lp_fracDual_attained (commRel_domPair_covered R₁)
  obtain ⟨μ₂, hμ₂, hsum₂⟩ := lp_fracDual_attained (commRel_domPair_covered R₂)
  let μ : (X₁ × X₂) → (Y₁ × Y₂) → ℝ := fun x y =>
    if h : R₁.dom x.1 y.1 ∧ R₂.dom x.2 y.2 then μ₁ ⟨(x.1, y.1), h.1⟩ * μ₂ ⟨(x.2, y.2), h.2⟩ else 0
  have hμ0 : ∀ x y, 0 ≤ μ x y := by
    intro x y
    by_cases h : R₁.dom x.1 y.1 ∧ R₂.dom x.2 y.2
    · simp only [μ, h, ↓reduceDIte]; exact mul_nonneg (hμ₁.1 _) (hμ₂.1 _)
    · simp only [μ, h, ↓reduceDIte]; exact le_rfl
  have hμrect : ∀ q : Rect (X₁ × X₂) (Y₁ × Y₂), (relProd R₁ R₂).IsMonoRect q →
      ∑ x ∈ q.A, ∑ y ∈ q.B, (if (relProd R₁ R₂).dom x y then μ x y else 0) ≤ 1 := by
    intro q hq
    let A₁ := q.A.image Prod.fst
    let B₁ := q.B.image Prod.fst
    let A₂ := q.A.image Prod.snd
    let B₂ := q.B.image Prod.snd
    have hq₁ : R₁.IsMonoRect ⟨A₁, B₁⟩ := relProd_isMonoRect_proj_fst hq
    have hq₂ : R₂.IsMonoRect ⟨A₂, B₂⟩ := relProd_isMonoRect_proj_snd hq
    have hA_sub : q.A ⊆ A₁ ×ˢ A₂ := fun x hx =>
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hx, Finset.mem_image_of_mem _ hx⟩
    have hB_sub : q.B ⊆ B₁ ×ˢ B₂ := fun y hy =>
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hy, Finset.mem_image_of_mem _ hy⟩
    have hnonneg_term : ∀ x y, 0 ≤ if (relProd R₁ R₂).dom x y then μ x y else 0 := by
      intro x y
      split_ifs
      · exact hμ0 x y
      · exact le_rfl
    have hsub_sum :
        (∑ x ∈ q.A, ∑ y ∈ q.B, if (relProd R₁ R₂).dom x y then μ x y else 0) ≤
        ∑ x ∈ A₁ ×ˢ A₂, ∑ y ∈ B₁ ×ˢ B₂, if (relProd R₁ R₂).dom x y then μ x y else 0 := by
      calc
        ∑ x ∈ q.A, ∑ y ∈ q.B, (if (relProd R₁ R₂).dom x y then μ x y else 0)
            ≤ ∑ x ∈ q.A, ∑ y ∈ B₁ ×ˢ B₂, (if (relProd R₁ R₂).dom x y then μ x y else 0) :=
              Finset.sum_le_sum fun x _ =>
                Finset.sum_le_sum_of_subset_of_nonneg hB_sub fun y _ _ => hnonneg_term x y
        _ ≤ ∑ x ∈ A₁ ×ˢ A₂, ∑ y ∈ B₁ ×ˢ B₂, (if (relProd R₁ R₂).dom x y then μ x y else 0) :=
            Finset.sum_le_sum_of_subset_of_nonneg hA_sub fun x _ _ =>
              Finset.sum_nonneg fun y _ => hnonneg_term x y
    let g₁ : X₁ → Y₁ → ℝ := fun x₁ y₁ =>
      if h₁ : R₁.dom x₁ y₁ then μ₁ ⟨(x₁, y₁), h₁⟩ else 0
    let g₂ : X₂ → Y₂ → ℝ := fun x₂ y₂ =>
      if h₂ : R₂.dom x₂ y₂ then μ₂ ⟨(x₂, y₂), h₂⟩ else 0
    have hfactor :
        (∑ x ∈ A₁ ×ˢ A₂, ∑ y ∈ B₁ ×ˢ B₂, if (relProd R₁ R₂).dom x y then μ x y else 0) =
        (∑ x₁ ∈ A₁, ∑ y₁ ∈ B₁, g₁ x₁ y₁) * (∑ x₂ ∈ A₂, ∑ y₂ ∈ B₂, g₂ x₂ y₂) := by
      rw [Finset.sum_product]
      simp_rw [Finset.sum_product]
      have hcomm : ∀ x₁ : X₁,
          (∑ x₂ ∈ A₂, ∑ y₁ ∈ B₁, ∑ y₂ ∈ B₂,
            if (relProd R₁ R₂).dom (x₁, x₂) (y₁, y₂) then μ (x₁, x₂) (y₁, y₂) else 0) =
          ∑ y₁ ∈ B₁, ∑ x₂ ∈ A₂, ∑ y₂ ∈ B₂, g₁ x₁ y₁ * g₂ x₂ y₂ := by
        intro x₁
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun x₂ _ =>
          Finset.sum_congr rfl fun y₂ _ => ?_
        by_cases h1 : R₁.dom x₁ y₁ <;> by_cases h2 : R₂.dom x₂ y₂ <;>
          simp [relProd, μ, g₁, g₂, h1, h2]
      calc
        ∑ x₁ ∈ A₁, ∑ x₂ ∈ A₂, ∑ y₁ ∈ B₁, ∑ y₂ ∈ B₂,
            (if (relProd R₁ R₂).dom (x₁, x₂) (y₁, y₂) then μ (x₁, x₂) (y₁, y₂) else 0)
            = ∑ x₁ ∈ A₁, ∑ y₁ ∈ B₁, ∑ x₂ ∈ A₂, ∑ y₂ ∈ B₂, g₁ x₁ y₁ * g₂ x₂ y₂ :=
              Finset.sum_congr rfl fun x₁ _ => hcomm x₁
        _ = ∑ x₁ ∈ A₁, ∑ y₁ ∈ B₁, g₁ x₁ y₁ * (∑ x₂ ∈ A₂, ∑ y₂ ∈ B₂, g₂ x₂ y₂) := by
            refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun y₁ _ => ?_
            simp_rw [← Finset.mul_sum]
        _ = (∑ x₁ ∈ A₁, ∑ y₁ ∈ B₁, g₁ x₁ y₁) * (∑ x₂ ∈ A₂, ∑ y₂ ∈ B₂, g₂ x₂ y₂) := by
            simp_rw [← Finset.sum_mul]
    have hrect₁ : 0 ≤ ∑ x₁ ∈ A₁, ∑ y₁ ∈ B₁, g₁ x₁ y₁ ∧ ∑ x₁ ∈ A₁, ∑ y₁ ∈ B₁, g₁ x₁ y₁ ≤ 1 := by
      refine ⟨Finset.sum_nonneg fun x₁ _ => Finset.sum_nonneg fun y₁ _ => ?_, ?_⟩
      · by_cases h₁ : R₁.dom x₁ y₁ <;> simp [g₁, h₁, hμ₁.1]
      · rw [show (∑ x₁ ∈ A₁, ∑ y₁ ∈ B₁, g₁ x₁ y₁) =
            ∑ u ∈ Finset.univ.filter (fun u => R₁.rectMem u ⟨⟨A₁, B₁⟩, hq₁⟩), μ₁ u from
          sum_dom_rect_eq R₁ ⟨⟨A₁, B₁⟩, hq₁⟩ μ₁]
        exact hμ₁.2 ⟨⟨A₁, B₁⟩, hq₁⟩
    have hrect₂ : 0 ≤ ∑ x₂ ∈ A₂, ∑ y₂ ∈ B₂, g₂ x₂ y₂ ∧ ∑ x₂ ∈ A₂, ∑ y₂ ∈ B₂, g₂ x₂ y₂ ≤ 1 := by
      refine ⟨Finset.sum_nonneg fun x₂ _ => Finset.sum_nonneg fun y₂ _ => ?_, ?_⟩
      · by_cases h₂ : R₂.dom x₂ y₂ <;> simp [g₂, h₂, hμ₂.1]
      · rw [show (∑ x₂ ∈ A₂, ∑ y₂ ∈ B₂, g₂ x₂ y₂) =
            ∑ u ∈ Finset.univ.filter (fun u => R₂.rectMem u ⟨⟨A₂, B₂⟩, hq₂⟩), μ₂ u from
          sum_dom_rect_eq R₂ ⟨⟨A₂, B₂⟩, hq₂⟩ μ₂]
        exact hμ₂.2 ⟨⟨A₂, B₂⟩, hq₂⟩
    have hprod_le :
        (∑ x₁ ∈ A₁, ∑ y₁ ∈ B₁, g₁ x₁ y₁) * (∑ x₂ ∈ A₂, ∑ y₂ ∈ B₂, g₂ x₂ y₂) ≤ 1 := by
      nlinarith [hrect₁.1, hrect₁.2, hrect₂.1, hrect₂.2]
    exact hsub_sum.trans (hfactor ▸ hprod_le)
  have hle := le_fracCover_of_dual (relProd R₁ R₂) μ hμ0 hμrect
  have hsum_total :
      (∑ p : (X₁ × X₂) × (Y₁ × Y₂), if (relProd R₁ R₂).dom p.1 p.2 then μ p.1 p.2 else 0) =
      (∑ u₁ : R₁.DomPair, μ₁ u₁) * ∑ u₂ : R₂.DomPair, μ₂ u₂ := by
    let g₁ : X₁ × Y₁ → ℝ := fun p₁ => if h₁ : R₁.dom p₁.1 p₁.2 then μ₁ ⟨p₁, h₁⟩ else 0
    let g₂ : X₂ × Y₂ → ℝ := fun p₂ => if h₂ : R₂.dom p₂.1 p₂.2 then μ₂ ⟨p₂, h₂⟩ else 0
    let eProd : ((X₁ × X₂) × (Y₁ × Y₂)) ≃ (X₁ × Y₁) × (X₂ × Y₂) :=
      { toFun := fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))
        invFun := fun q => ((q.1.1, q.2.1), (q.1.2, q.2.2))
        left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
    have hreidx :
        (∑ p : (X₁ × X₂) × (Y₁ × Y₂), if (relProd R₁ R₂).dom p.1 p.2 then μ p.1 p.2 else 0) =
        ∑ q : (X₁ × Y₁) × (X₂ × Y₂), g₁ q.1 * g₂ q.2 := by
      rw [← Equiv.sum_comp eProd (fun q => g₁ q.1 * g₂ q.2)]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases h1 : R₁.dom p.1.1 p.2.1 <;> by_cases h2 : R₂.dom p.1.2 p.2.2 <;>
        simp [eProd, relProd, μ, g₁, g₂, h1, h2, mul_zero, zero_mul]
    rw [hreidx, Fintype.sum_prod_type]
    have hmul :
        (∑ p₁ : X₁ × Y₁, ∑ p₂ : X₂ × Y₂, g₁ p₁ * g₂ p₂) =
        (∑ p₁ : X₁ × Y₁, g₁ p₁) * ∑ p₂ : X₂ × Y₂, g₂ p₂ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p₁ _ => ?_
      rw [Finset.mul_sum]
    rw [hmul, ← sum_domPair_eq R₁ μ₁, ← sum_domPair_eq R₂ μ₂]
  rw [hsum_total, hsum₁, hsum₂] at hle
  rw [kkn_lp_duality_fracCover R₁, kkn_lp_duality_fracCover R₂]
  exact hle

/-- **KKN Exact Direct-Sum Multiplicativity (`kkn_fracCover_directSum_mul`):**
For any two finite communication search relations `R₁, R₂`,
`fracCover (relProd R₁ R₂) = fracCover R₁ * fracCover R₂`. -/
theorem kkn_fracCover_directSum_mul (R₁ : CommRel X₁ Y₁ O₁) (R₂ : CommRel X₂ Y₂ O₂) :
    fracCover (relProd R₁ R₂) = fracCover R₁ * fracCover R₂ :=
  le_antisymm (fracCover_relProd_le R₁ R₂) (fracCover_relProd_ge R₁ R₂)

end DirectSum

section TensorPower

variable {X Y O : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- `k`-fold direct-sum tensor power `R^{⊗ k}` over `Fin k → X` and `Fin k → Y`. -/
def relPow (R : CommRel X Y O) (k : Nat) :
    CommRel (Fin k → X) (Fin k → Y) (Fin k → O) where
  dom x y := ∀ i : Fin k, R.dom (x i) (y i)
  rel x y o := ∀ i : Fin k, R.rel (x i) (y i) (o i)
  total x y h := ⟨fun i => Classical.choose (R.total (x i) (y i) (h i)),
    fun i => Classical.choose_spec (R.total (x i) (y i) (h i))⟩

private def finFunSuccEquiv (α : Type*) (k : Nat) : (Fin (k + 1) → α) ≃ α × (Fin k → α) where
  toFun f := (f 0, fun i => f i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv f := funext (Fin.cases rfl (fun _ => rfl))
  right_inv p := by
    ext
    · rfl
    · simp

/-- `fracCover (relPow R 0) = 1` unconditionally. -/
theorem fracCover_relPow_zero (R : CommRel X Y O) :
    fracCover (relPow R 0) = 1 := by
  have hle1 : fracCover (relPow R 0) ≤ 1 := by
    let q0 : Rect (Fin 0 → X) (Fin 0 → Y) := ⟨Finset.univ, Finset.univ⟩
    have hmono : (relPow R 0).IsMonoRect q0 :=
      ⟨Fin.elim0, fun _ _ _ _ i => Fin.elim0 i⟩
    have hle := fracCover_le_of_finset_weights (relPow R 0) {q0} (fun _ => 1)
      (fun _ _ => zero_le_one)
      (fun q hq => by rw [Finset.mem_singleton.mp hq]; exact hmono)
      (fun x y _ => by
        have hfilt : ({q0} : Finset (Rect (Fin 0 → X) (Fin 0 → Y))).filter
            (fun q => x ∈ q.A ∧ y ∈ q.B) = {q0} := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun h => h.1, fun hq => ⟨hq, hq ▸ Finset.mem_univ _, hq ▸ Finset.mem_univ _⟩⟩
        rw [hfilt]
        simp)
    simpa using hle
  have hge1 : 1 ≤ fracCover (relPow R 0) :=
    one_le_fracCover_of_nonempty (relPow R 0) ⟨Fin.elim0, Fin.elim0, fun i => Fin.elim0 i⟩
  exact le_antisymm hle1 hge1

/-- `coverNum (relPow R 0) = 1` unconditionally. -/
theorem coverNum_relPow_zero (R : CommRel X Y O) :
    coverNum (relPow R 0) = 1 := by
  let q0 : Rect (Fin 0 → X) (Fin 0 → Y) := ⟨Finset.univ, Finset.univ⟩
  have hmono : (relPow R 0).IsMonoRect q0 :=
    ⟨Fin.elim0, fun _ _ _ _ i => Fin.elim0 i⟩
  have hle := coverNum_le_of_finset (relPow R 0) {q0}
    (fun q hq => by rw [Finset.mem_singleton.mp hq]; exact hmono)
    (fun _ _ _ => ⟨q0, Finset.mem_singleton_self _, Finset.mem_univ _, Finset.mem_univ _⟩)
  have hge : 1 ≤ coverNum (relPow R 0) := by
    have h1 := one_le_fracCover_of_nonempty (relPow R 0)
      ⟨Fin.elim0, Fin.elim0, fun i => Fin.elim0 i⟩
    have h2 := fracCover_le_coverNum (relPow R 0)
    have hreal : (1 : ℝ) ≤ (coverNum (relPow R 0) : ℝ) := h1.trans h2
    exact_mod_cast hreal
  exact Nat.le_antisymm (by simpa using hle) hge

/-- Inductive decomposition `relPow R (k + 1) ≃ relProd R (relPow R k)`. -/
theorem coverNum_and_fracCover_relPow_succ (R : CommRel X Y O) (k : Nat) :
    coverNum (relPow R (k + 1)) = coverNum (relProd R (relPow R k)) ∧
    fracCover (relPow R (k + 1)) = fracCover (relProd R (relPow R k)) := by
  refine coverNum_and_fracCover_congr
    (finFunSuccEquiv X k) (finFunSuccEquiv Y k) (finFunSuccEquiv O k) ?_ ?_
  · intro x y
    simpa [relPow, relProd, finFunSuccEquiv] using Fin.forall_fin_succ
  · intro x y o
    simpa [relPow, relProd, finFunSuccEquiv] using Fin.forall_fin_succ

/-- **KKN Exact Tensor-Power Multiplicativity (`kkn_fracCover_pow`):**
For every finite `CommRel` `R` and every `k : Nat`,
`fracCover (relPow R k) = (fracCover R) ^ k`. -/
theorem kkn_fracCover_pow (R : CommRel X Y O) (k : Nat) :
    fracCover (relPow R k) = (fracCover R) ^ k := by
  induction k with
  | zero =>
      simp [fracCover_relPow_zero]
  | succ k ih =>
      rw [(coverNum_and_fracCover_relPow_succ R k).2, kkn_fracCover_directSum_mul, ih,
        pow_succ']

/-- Integral cover submultiplicativity under tensor powers:
`coverNum (relPow R k) ≤ (coverNum R) ^ k`. -/
theorem coverNum_relPow_le (R : CommRel X Y O) (k : Nat) :
    coverNum (relPow R k) ≤ (coverNum R) ^ k := by
  induction k with
  | zero =>
      simp [coverNum_relPow_zero]
  | succ k ih =>
      rw [(coverNum_and_fracCover_relPow_succ R k).1]
      calc
        coverNum (relProd R (relPow R k)) ≤ coverNum R * coverNum (relPow R k) :=
          coverNum_relProd_le R (relPow R k)
        _ ≤ coverNum R * (coverNum R) ^ k := Nat.mul_le_mul_left _ ih
        _ = (coverNum R) ^ (k + 1) := (pow_succ' _ _).symm

end TensorPower

/-! ## Section 2: Lovász's Greedy Set-Cover Integrality Gap -/

section LovaszGap

variable {U Q : Type*} [Fintype U] [DecidableEq U] [Fintype Q] [DecidableEq Q]

/-- Single greedy selection step: any nonempty subset `S ⊆ U` has some set `q : Q` reducing the
uncovered remainder to at most `(1 - 1 / C) * |S|`, where `C = ∑ w` for a fractional cover `w`. -/
private theorem greedy_cover_step {mem : U → Q → Prop} {w : Q → ℝ}
    (hw : IsFracCover mem w) (S : Finset U) (hSne : S.Nonempty) :
    ∃ q : Q, ((S.filter (fun u => ¬ mem u q)).card : ℝ) ≤
      (1 - 1 / (∑ q' : Q, w q')) * (S.card : ℝ) := by
  set C : ℝ := ∑ q' : Q, w q'
  obtain ⟨u₀, hu₀⟩ := hSne
  have hCge1 : 1 ≤ C := by
    have h1 := hw.2 u₀
    have hsub : Finset.univ.filter (mem u₀) ⊆ Finset.univ := Finset.subset_univ _
    have hle : ∑ q ∈ Finset.univ.filter (mem u₀), w q ≤ C :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => hw.1 q
    exact h1.trans hle
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hCge1
  have hdouble :
      (S.card : ℝ) ≤ ∑ q : Q, w q * ((S.filter (fun u => mem u q)).card : ℝ) := by
    calc
      (S.card : ℝ) = ∑ _u ∈ S, (1 : ℝ) := by simp
      _ ≤ ∑ u ∈ S, ∑ q ∈ Finset.univ.filter (mem u), w q :=
          Finset.sum_le_sum fun u _ => hw.2 u
      _ = ∑ u ∈ S, ∑ q : Q, if mem u q then w q else 0 := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_filter]
      _ = ∑ q : Q, ∑ u ∈ S, if mem u q then w q else 0 := Finset.sum_comm
      _ = ∑ q : Q, w q * ((S.filter (fun u => mem u q)).card : ℝ) := by
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hex_q : ∃ q : Q, (S.card : ℝ) / C ≤ ((S.filter (fun u => mem u q)).card : ℝ) := by
    by_contra hnone
    push Not at hnone
    have hq0 : ∃ q₀ : Q, 0 < w q₀ := by
      by_contra hzero
      push Not at hzero
      have hC0 : C ≤ 0 := Finset.sum_nonpos fun q _ => hzero q
      linarith
    obtain ⟨q₀, hq₀⟩ := hq0
    have hlt : ∑ q : Q, w q * ((S.filter (fun u => mem u q)).card : ℝ) <
        ∑ q : Q, w q * ((S.card : ℝ) / C) := by
      refine Finset.sum_lt_sum ?_ ⟨q₀, Finset.mem_univ q₀, ?_⟩
      · intro q _
        exact mul_le_mul_of_nonneg_left (hnone q).le (hw.1 q)
      · exact mul_lt_mul_of_pos_left (hnone q₀) hq₀
    have hrhs : ∑ q : Q, w q * ((S.card : ℝ) / C) = (S.card : ℝ) := by
      rw [← Finset.sum_mul]
      change C * ((S.card : ℝ) / C) = (S.card : ℝ)
      field_simp [hCpos.ne']
    linarith
  obtain ⟨q, hq⟩ := hex_q
  refine ⟨q, ?_⟩
  have hpart : (S.filter (fun u => mem u q)).card + (S.filter (fun u => ¬ mem u q)).card =
      S.card := Finset.card_filter_add_card_filter_not (p := fun u => mem u q)
  have hpartR : ((S.filter (fun u => mem u q)).card : ℝ) +
      ((S.filter (fun u => ¬ mem u q)).card : ℝ) = (S.card : ℝ) := by
    exact_mod_cast hpart
  have hcalc : (1 - 1 / C) * (S.card : ℝ) = (S.card : ℝ) - (S.card : ℝ) / C := by ring
  linarith

/-- Iterated greedy cover bound for `t` steps: starting from any `S ⊆ U`, `t` greedy sets
leave at most `(1 - 1 / C)^t · |S|` uncovered elements. -/
private theorem greedy_cover_iter {mem : U → Q → Prop} {w : Q → ℝ}
    (hw : IsFracCover mem w) (hCge1 : 1 ≤ ∑ q : Q, w q) :
    ∀ (t : Nat) (S : Finset U),
      ∃ T : Finset Q, T.card ≤ t ∧
        ((S.filter (fun u => ∀ q ∈ T, ¬ mem u q)).card : ℝ) ≤
          (1 - 1 / (∑ q : Q, w q)) ^ t * (S.card : ℝ)
  | 0, S => ⟨∅, le_rfl, by simp⟩
  | t + 1, S => by
      have hnonneg : 0 ≤ 1 - 1 / (∑ q : Q, w q) := by
        have hpos : 0 < ∑ q : Q, w q := lt_of_lt_of_le zero_lt_one hCge1
        rw [sub_nonneg, div_le_one hpos]
        exact hCge1
      by_cases hSne : S.Nonempty
      · obtain ⟨q, hq⟩ := greedy_cover_step hw S hSne
        let S' := S.filter (fun u => ¬ mem u q)
        obtain ⟨T', hT'card, hT'rem⟩ := greedy_cover_iter hw hCge1 t S'
        refine ⟨insert q T', (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hT'card), ?_⟩
        have hfilt : S.filter (fun u => ∀ r ∈ insert q T', ¬ mem u r) =
            S'.filter (fun u => ∀ r ∈ T', ¬ mem u r) := by
          ext u
          simp only [Finset.mem_filter, S', Finset.mem_insert]
          exact ⟨fun ⟨hS, hAll⟩ => ⟨⟨hS, hAll q (Or.inl rfl)⟩, fun r hr => hAll r (Or.inr hr)⟩,
            fun ⟨⟨hS, hq'⟩, hT'⟩ => ⟨hS, fun r hr => by rcases hr with rfl | hr <;> [exact hq'; exact hT' r hr]⟩⟩
        rw [hfilt]
        calc
          ((S'.filter (fun u => ∀ r ∈ T', ¬ mem u r)).card : ℝ)
              ≤ (1 - 1 / (∑ q : Q, w q)) ^ t * (S'.card : ℝ) := hT'rem
          _ ≤ (1 - 1 / (∑ q : Q, w q)) ^ t *
                ((1 - 1 / (∑ q : Q, w q)) * (S.card : ℝ)) :=
              mul_le_mul_of_nonneg_left hq (pow_nonneg hnonneg t)
          _ = (1 - 1 / (∑ q : Q, w q)) ^ (t + 1) * (S.card : ℝ) := by
              rw [pow_succ']
              ring
      · rw [Finset.not_nonempty_iff_eq_empty] at hSne
        subst hSne
        exact ⟨∅, Nat.zero_le _, by simp⟩

/-- **Lovász Greedy Set-Cover Integrality Gap (Abstract LP Form):**
For every finite set-cover system `(U, Q, mem)` in which every `u` is covered,
`coverNumLP mem ≤ Nat.floor (fracCoverLP mem * Real.log (Fintype.card U)) + 1` (for nonempty `U`),
and unconditionally `(coverNumLP mem : ℝ) ≤ fracCoverLP mem * (1 + Real.log (Fintype.card U))`
and `(coverNumLP mem : ℝ) ≤ fracCoverLP mem * (1 + (Nat.ceil (Real.log (Fintype.card U)) : ℝ))`. -/
theorem lovasz_setCover_integrality_gap {mem : U → Q → Prop}
    (hcov : ∀ u : U, ∃ q : Q, mem u q) :
    (coverNumLP mem : ℝ) ≤ fracCoverLP mem * (1 + Real.log (Fintype.card U)) ∧
    (coverNumLP mem : ℝ) ≤ fracCoverLP mem * (1 + (Nat.ceil (Real.log (Fintype.card U)) : ℝ)) := by
  by_cases hU : IsEmpty U
  · have hc0 : coverNumLP mem = 0 := coverNumLP_eq_zero_of_isEmpty mem
    have hf0 : fracCoverLP mem = 0 := lp_fracCover_eq_zero_of_isEmpty mem
    simp [hc0, hf0]
  · rw [not_isEmpty_iff] at hU
    obtain ⟨w, hw, hsum⟩ := lp_fracCover_attained hcov
    have hCge1 : 1 ≤ ∑ q : Q, w q := by
      rw [hsum]
      exact lp_one_le_fracCover_of_nonempty hcov
    have hCpos : 0 < ∑ q : Q, w q := lt_of_lt_of_le zero_lt_one hCge1
    set C : ℝ := ∑ q : Q, w q
    have hNpos : (0 : ℝ) < (Fintype.card U : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hNge1 : (1 : ℝ) ≤ (Fintype.card U : ℝ) := by exact_mod_cast Fintype.card_pos
    have hlog_nonneg : 0 ≤ Real.log (Fintype.card U) := Real.log_nonneg hNge1
    set t : Nat := Nat.floor (C * Real.log (Fintype.card U)) + 1
    obtain ⟨T, hTcard, hTrem⟩ := greedy_cover_iter hw hCge1 t Finset.univ
    have hstep_exp : (1 - 1 / C) ^ t ≤ Real.exp (-(t : ℝ) / C) := by
      have h01 : 0 ≤ 1 - 1 / C := by
        rw [sub_nonneg, div_le_one hCpos]
        exact hCge1
      have hle : 1 - 1 / C ≤ Real.exp (-(1 / C)) := by
        simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(1 / C))
      calc
        (1 - 1 / C) ^ t ≤ (Real.exp (-(1 / C))) ^ t := pow_le_pow_left₀ h01 hle t
        _ = Real.exp ((t : ℝ) * (-(1 / C))) := (Real.exp_nat_mul _ t).symm
        _ = Real.exp (-(t : ℝ) / C) := by ring_nf
    have ht_gt : C * Real.log (Fintype.card U) < (t : ℝ) := by
      simpa [t] using Nat.lt_floor_add_one (C * Real.log (Fintype.card U))
    have hdiv_gt : Real.log (Fintype.card U) < (t : ℝ) / C :=
      (lt_div_iff₀ hCpos).mpr (by simpa [mul_comm] using ht_gt)
    have hexp_lt : Real.exp (-(t : ℝ) / C) * (Fintype.card U : ℝ) < 1 := by
      have hneg_lt : -(t : ℝ) / C < -Real.log (Fintype.card U) := by
        rw [neg_div]
        exact neg_lt_neg hdiv_gt
      have hexp_lt' : Real.exp (-(t : ℝ) / C) < Real.exp (-Real.log (Fintype.card U)) :=
        Real.exp_lt_exp.mpr hneg_lt
      have hexp_inv : Real.exp (-Real.log (Fintype.card U)) * (Fintype.card U : ℝ) = 1 := by
        rw [Real.exp_neg, Real.exp_log hNpos, inv_mul_cancel₀ hNpos.ne']
      calc
        Real.exp (-(t : ℝ) / C) * (Fintype.card U : ℝ)
            < Real.exp (-Real.log (Fintype.card U)) * (Fintype.card U : ℝ) :=
              mul_lt_mul_of_pos_right hexp_lt' hNpos
        _ = 1 := hexp_inv
    have hcard_lt : ((Finset.univ.filter (fun u : U => ∀ q ∈ T, ¬ mem u q)).card : ℝ) < 1 := by
      calc
        ((Finset.univ.filter (fun u : U => ∀ q ∈ T, ¬ mem u q)).card : ℝ)
            ≤ (1 - 1 / C) ^ t * (Finset.univ (α := U)).card := hTrem
        _ = (1 - 1 / C) ^ t * (Fintype.card U : ℝ) := by simp
        _ ≤ Real.exp (-(t : ℝ) / C) * (Fintype.card U : ℝ) :=
            mul_le_mul_of_nonneg_right hstep_exp hNpos.le
        _ < 1 := hexp_lt
    have hcard_zero : (Finset.univ.filter (fun u : U => ∀ q ∈ T, ¬ mem u q)).card = 0 := by
      have hltNat : (Finset.univ.filter (fun u : U => ∀ q ∈ T, ¬ mem u q)).card < 1 := by
        exact_mod_cast hcard_lt
      omega
    have hTcov : IsSetCover mem T := by
      intro u
      by_contra hnot
      push Not at hnot
      have hmem : u ∈ Finset.univ.filter (fun u : U => ∀ q ∈ T, ¬ mem u q) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ u, hnot⟩
      have hpos : 0 < (Finset.univ.filter (fun u : U => ∀ q ∈ T, ¬ mem u q)).card :=
        Finset.card_pos.mpr ⟨u, hmem⟩
      omega
    have hcov_le_t : coverNumLP mem ≤ t := (coverNumLP_le_card hTcov).trans hTcard
    have hfloor_le : (Nat.floor (C * Real.log (Fintype.card U)) : ℝ) ≤
        C * Real.log (Fintype.card U) :=
      Nat.floor_le (mul_nonneg hCpos.le hlog_nonneg)
    have hbound1 : (coverNumLP mem : ℝ) ≤ C * (1 + Real.log (Fintype.card U)) := by
      have hcast : (coverNumLP mem : ℝ) ≤ (t : ℝ) := by exact_mod_cast hcov_le_t
      have ht_eq : (t : ℝ) = (Nat.floor (C * Real.log (Fintype.card U)) : ℝ) + 1 := by
        simp [t]
      linarith
    have hceil : Real.log (Fintype.card U) ≤ (Nat.ceil (Real.log (Fintype.card U)) : ℝ) :=
      Nat.le_ceil _
    have hbound2 : (coverNumLP mem : ℝ) ≤ C * (1 + (Nat.ceil (Real.log (Fintype.card U)) : ℝ)) := by
      refine hbound1.trans ?_
      exact mul_le_mul_of_nonneg_left (by linarith) hCpos.le
    rw [hsum] at hbound1 hbound2
    exact ⟨hbound1, hbound2⟩

/-- **Lovász / KKN Set-Cover Integrality Gap (`kkn_coverNum_le_log_mul_fracCover`):**
For every finite communication search relation `R : CommRel X Y O`:
1. `(coverNum R : ℝ) ≤ fracCover R * (1 + Real.log (Fintype.card X * Fintype.card Y))`
   (when `0 < Fintype.card X * Fintype.card Y`, and `coverNum R = 0 = fracCover R` otherwise);
2. `(coverNum R : ℝ) ≤ fracCover R * (1 + (Nat.ceil (Real.log (Fintype.card X * Fintype.card Y)) : ℝ))`. -/
theorem kkn_coverNum_le_log_mul_fracCover {X Y O : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (R : CommRel X Y O) :
    (coverNum R : ℝ) ≤ fracCover R * (1 + Real.log (Fintype.card X * Fintype.card Y)) ∧
    (coverNum R : ℝ) ≤ fracCover R * (1 + (Nat.ceil (Real.log (Fintype.card X * Fintype.card Y)) : ℝ)) := by
  by_cases hemp : ∀ x y, ¬ R.dom x y
  · obtain ⟨hf0, hc0⟩ := fracCover_and_coverNum_eq_zero_of_empty R hemp
    simp [hf0, hc0]
  · push Not at hemp
    rcases hemp with ⟨x₀, y₀, hxy₀⟩
    have hgap := lovasz_setCover_integrality_gap (commRel_domPair_covered R)
    have hcard_le : Fintype.card R.DomPair ≤ Fintype.card X * Fintype.card Y := by
      have h1 : Fintype.card R.DomPair ≤ Fintype.card (X × Y) := Fintype.card_subtype_le _
      simpa [Fintype.card_prod] using h1
    have hUpos : (0 : ℝ) < (Fintype.card R.DomPair : ℝ) := by
      have hpos : 0 < Fintype.card R.DomPair := Fintype.card_pos_iff.mpr ⟨⟨(x₀, y₀), hxy₀⟩⟩
      exact Nat.cast_pos.mpr hpos
    have hlog_le : Real.log (Fintype.card R.DomPair) ≤ Real.log (Fintype.card X * Fintype.card Y) := by
      apply Real.log_le_log hUpos
      exact_mod_cast hcard_le
    have hceil_le : (Nat.ceil (Real.log (Fintype.card R.DomPair)) : ℝ) ≤
        (Nat.ceil (Real.log (Fintype.card X * Fintype.card Y)) : ℝ) := by
      exact_mod_cast Nat.ceil_mono hlog_le
    have hfrac_nonneg : 0 ≤ fracCover R := fracCover_nonneg R
    refine ⟨hgap.1.trans ?_, hgap.2.trans ?_⟩
    · exact mul_le_mul_of_nonneg_left (by linarith) hfrac_nonneg
    · exact mul_le_mul_of_nonneg_left (by linarith) hfrac_nonneg

end LovaszGap

/-! ## Section 3: Amortized Nondeterministic Communication Complexity (KKN Theorem 3.1) -/

section AmortizedComm

variable {X Y O : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- Nondeterministic communication bit complexity `N(R) := ⌈log₂ C(R)⌉`. -/
noncomputable def nondetCommBits (R : CommRel X Y O) : Nat :=
  Nat.clog 2 (coverNum R)

/-- Elementary logarithmic growth bound: `Real.log (1 + y) ≤ 2 * Real.sqrt y` for all `0 ≤ y`. -/
private theorem real_log_one_add_le_two_sqrt {y : ℝ} (hy : 0 ≤ y) :
    Real.log (1 + y) ≤ 2 * Real.sqrt y := by
  have h1y : 0 < 1 + y := by linarith
  have hs : 0 < Real.sqrt (1 + y) := Real.sqrt_pos.mpr h1y
  have hlog : Real.log (Real.sqrt (1 + y)) ≤ Real.sqrt (1 + y) - 1 :=
    Real.log_le_sub_one_of_pos hs
  have hlog2 : Real.log (1 + y) = 2 * Real.log (Real.sqrt (1 + y)) := by
    have hsq : Real.sqrt (1 + y) ^ 2 = 1 + y := Real.sq_sqrt h1y.le
    calc
      Real.log (1 + y) = Real.log (Real.sqrt (1 + y) ^ 2) := by rw [hsq]
      _ = 2 * Real.log (Real.sqrt (1 + y)) := by rw [Real.log_pow]; norm_num
  have hsqrt_le : Real.sqrt (1 + y) ≤ 1 + Real.sqrt y := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hsqy : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy
    nlinarith [Real.sqrt_nonneg y, hsqy]
  linarith

/-- Vanishing error term `(Real.logb 2 (1 + k * C) + c₀) / k → 0` as `k → ∞`. -/
private theorem tendsto_logb_one_add_mul_div {C c₀ : ℝ} (hC : 0 ≤ C) (hc₀ : 0 ≤ c₀) :
    Filter.Tendsto (fun k : Nat => (Real.logb 2 (1 + (k : ℝ) * C) + c₀) / (k : ℝ))
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let B : ℝ := 2 * Real.sqrt C / Real.log 2 + c₀
  have hB : 0 ≤ B := by positivity
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt ((B / ε) ^ 2)
  refine ⟨max K₀ 1, fun k hk => ?_⟩
  have hk1 : 1 ≤ k := le_trans (le_max_right K₀ 1) hk
  have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hksqrt_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk0
  have hksqrt_ge1 : 1 ≤ Real.sqrt (k : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hk0.le]
    exact_mod_cast hk1
  have hnum_nonneg : 0 ≤ Real.logb 2 (1 + (k : ℝ) * C) + c₀ := by
    have h1 : 1 ≤ 1 + (k : ℝ) * C := by nlinarith
    have hlogb : 0 ≤ Real.logb 2 (1 + (k : ℝ) * C) := Real.logb_nonneg (by norm_num) h1
    linarith
  have hnum_le : Real.logb 2 (1 + (k : ℝ) * C) + c₀ ≤ B * Real.sqrt (k : ℝ) := by
    have hlog_le := real_log_one_add_le_two_sqrt (mul_nonneg hk0.le hC)
    have hlogb_le : Real.logb 2 (1 + (k : ℝ) * C) ≤
        (2 * Real.sqrt C / Real.log 2) * Real.sqrt (k : ℝ) := by
      rw [Real.logb, div_le_iff₀ hlog2_pos]
      have hsqrt_mul : Real.sqrt ((k : ℝ) * C) = Real.sqrt (k : ℝ) * Real.sqrt C :=
        Real.sqrt_mul hk0.le C
      calc
        Real.log (1 + (k : ℝ) * C) ≤ 2 * Real.sqrt ((k : ℝ) * C) := hlog_le
        _ = 2 * (Real.sqrt (k : ℝ) * Real.sqrt C) := by rw [hsqrt_mul]
        _ = (2 * Real.sqrt C / Real.log 2) * Real.sqrt (k : ℝ) * Real.log 2 := by
            field_simp [hlog2_pos.ne']
    calc
      Real.logb 2 (1 + (k : ℝ) * C) + c₀
          ≤ (2 * Real.sqrt C / Real.log 2) * Real.sqrt (k : ℝ) + c₀ * Real.sqrt (k : ℝ) := by
            nlinarith [hksqrt_ge1, hc₀]
      _ = B * Real.sqrt (k : ℝ) := by simp [B]; ring
  have hratio_le : (Real.logb 2 (1 + (k : ℝ) * C) + c₀) / (k : ℝ) ≤ B / Real.sqrt (k : ℝ) := by
    rw [div_le_div_iff₀ hk0 hksqrt_pos]
    calc
      (Real.logb 2 (1 + (k : ℝ) * C) + c₀) * Real.sqrt (k : ℝ)
          ≤ (B * Real.sqrt (k : ℝ)) * Real.sqrt (k : ℝ) :=
            mul_le_mul_of_nonneg_right hnum_le hksqrt_pos.le
      _ = B * (Real.sqrt (k : ℝ) ^ 2) := by ring
      _ = B * (k : ℝ) := by rw [Real.sq_sqrt hk0.le]
  have hB_lt : B / Real.sqrt (k : ℝ) < ε := by
    have hk_gt : (B / ε) ^ 2 < (k : ℝ) := lt_of_lt_of_le hK₀ (by
      exact_mod_cast le_trans (le_max_left K₀ 1) hk)
    have hsqrt_gt : B / ε < Real.sqrt (k : ℝ) := by
      rw [Real.lt_sqrt]
      · exact hk_gt
      · positivity
    rw [div_lt_iff₀ hksqrt_pos]
    have h1 := (div_lt_iff₀ hε).mp hsqrt_gt
    linarith
  have hnonneg : 0 ≤ (Real.logb 2 (1 + (k : ℝ) * C) + c₀) / (k : ℝ) :=
    div_nonneg hnum_nonneg hk0.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  exact lt_of_le_of_lt hratio_le hB_lt

/-- **Quantitative Finite-`k` Amortized Nondeterministic Communication Sandwich:**
For every `CommRel` `R` with nonempty domain and every `k ≥ 1`:
`log₂ (fracCover R) ≤ log₂ (coverNum (relPow R k)) / k ≤ (nondetCommBits (relPow R k)) / k
  ≤ log₂ (fracCover R) + (log₂ (1 + k * Real.log (|X| * |Y|)) + 1) / k`. -/
theorem kkn_amortized_nondet_sandwich (R : CommRel X Y O) (hne : ∃ x y, R.dom x y)
    {k : Nat} (hk : 1 ≤ k) :
    Real.logb 2 (fracCover R) ≤ Real.logb 2 (coverNum (relPow R k)) / (k : ℝ) ∧
    Real.logb 2 (coverNum (relPow R k)) / (k : ℝ) ≤ (nondetCommBits (relPow R k) : ℝ) / (k : ℝ) ∧
    (nondetCommBits (relPow R k) : ℝ) / (k : ℝ) ≤
      Real.logb 2 (fracCover R) +
        (Real.logb 2 (1 + (k : ℝ) * Real.log (Fintype.card X * Fintype.card Y)) + 1) / (k : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hFge1 : 1 ≤ fracCover R := one_le_fracCover_of_nonempty R hne
  have hFpos : 0 < fracCover R := lt_of_lt_of_le zero_lt_one hFge1
  have hpow_ge1 : 1 ≤ (fracCover R) ^ k := one_le_pow₀ hFge1
  have hpow_pos : 0 < (fracCover R) ^ k := pow_pos hFpos k
  have hcover_ge_pow : (fracCover R) ^ k ≤ (coverNum (relPow R k) : ℝ) := by
    rw [← kkn_fracCover_pow R k]
    exact fracCover_le_coverNum (relPow R k)
  have hcover_ge1 : 1 ≤ coverNum (relPow R k) := by
    have : (1 : ℝ) ≤ (coverNum (relPow R k) : ℝ) := hpow_ge1.trans hcover_ge_pow
    exact_mod_cast this
  have hcover_pos : (0 : ℝ) < (coverNum (relPow R k) : ℝ) := hpow_pos.trans_le hcover_ge_pow
  have hlb : Real.logb 2 (fracCover R) ≤ Real.logb 2 (coverNum (relPow R k)) / (k : ℝ) := by
    rw [le_div_iff₀ hkpos, mul_comm, ← Real.logb_pow]
    exact Real.logb_le_logb_of_le (by norm_num) hpow_pos hcover_ge_pow
  have hmid : Real.logb 2 (coverNum (relPow R k)) / (k : ℝ) ≤
      (nondetCommBits (relPow R k) : ℝ) / (k : ℝ) := by
    refine div_le_div_of_nonneg_right ?_ hkpos.le
    have hclog : (coverNum (relPow R k) : ℝ) ≤ (2 : ℝ) ^ (nondetCommBits (relPow R k)) := by
      exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (coverNum (relPow R k))
    have hlog_clog : Real.logb 2 (coverNum (relPow R k)) ≤
        Real.logb 2 ((2 : ℝ) ^ (nondetCommBits (relPow R k))) :=
      Real.logb_le_logb_of_le (by norm_num) hcover_pos hclog
    have hrhs : Real.logb 2 ((2 : ℝ) ^ (nondetCommBits (relPow R k))) =
        (nondetCommBits (relPow R k) : ℝ) := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    exact hlog_clog.trans_eq hrhs
  have hclog_ub : (nondetCommBits (relPow R k) : ℝ) ≤
      Real.logb 2 (coverNum (relPow R k)) + 1 := by
    by_cases hgt1 : 1 < coverNum (relPow R k)
    · have hpred := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hgt1
      have hpredR : (2 : ℝ) ^ ((nondetCommBits (relPow R k)).pred) < (coverNum (relPow R k) : ℝ) := by
        exact_mod_cast hpred
      have hlog_pred : ((nondetCommBits (relPow R k)).pred : ℝ) <
          Real.logb 2 (coverNum (relPow R k)) := by
        have := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hpredR
        rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this
      have hclog_pos : 1 ≤ nondetCommBits (relPow R k) := Nat.clog_pos (by decide) hgt1
      have hpred_eq : ((nondetCommBits (relPow R k)).pred : ℝ) + 1 =
          (nondetCommBits (relPow R k) : ℝ) := by
        exact_mod_cast Nat.succ_pred_eq_of_pos hclog_pos
      linarith
    · have heq1 : coverNum (relPow R k) = 1 := by omega
      simp [nondetCommBits, heq1]
  have hub_gap : (coverNum (relPow R k) : ℝ) ≤
      (fracCover R) ^ k * (1 + (k : ℝ) * Real.log (Fintype.card X * Fintype.card Y)) := by
    have hgap := (kkn_coverNum_le_log_mul_fracCover (relPow R k)).1
    rw [kkn_fracCover_pow R k] at hgap
    simpa only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ← mul_pow, Real.log_pow] using hgap
  have hlog_ub : Real.logb 2 (coverNum (relPow R k)) ≤
      (k : ℝ) * Real.logb 2 (fracCover R) +
        Real.logb 2 (1 + (k : ℝ) * Real.log (Fintype.card X * Fintype.card Y)) := by
    have h1 : Real.logb 2 (coverNum (relPow R k)) ≤
        Real.logb 2 ((fracCover R) ^ k *
          (1 + (k : ℝ) * Real.log (Fintype.card X * Fintype.card Y))) :=
      Real.logb_le_logb_of_le (by norm_num) hcover_pos hub_gap
    have hlog_nonneg : 0 ≤ Real.log (Fintype.card X * Fintype.card Y) := by
      rcases hne with ⟨x₀, y₀, _⟩
      have hX1 : 1 ≤ Fintype.card X := Fintype.card_pos_iff.mpr ⟨x₀⟩
      have hY1 : 1 ≤ Fintype.card Y := Fintype.card_pos_iff.mpr ⟨y₀⟩
      have h1' : (1 : ℝ) ≤ (Fintype.card X * Fintype.card Y : ℝ) := by
        exact_mod_cast Nat.mul_pos hX1 hY1
      exact Real.log_nonneg h1'
    have hfactor_ne : 1 + (k : ℝ) * Real.log (Fintype.card X * Fintype.card Y) ≠ 0 := by
      have : 0 < 1 + (k : ℝ) * Real.log (Fintype.card X * Fintype.card Y) := by
        nlinarith [hkpos.le, hlog_nonneg]
      exact this.ne'
    rw [Real.logb_mul hpow_pos.ne' hfactor_ne, Real.logb_pow] at h1
    exact h1
  have hub : (nondetCommBits (relPow R k) : ℝ) / (k : ℝ) ≤
      Real.logb 2 (fracCover R) +
        (Real.logb 2 (1 + (k : ℝ) * Real.log (Fintype.card X * Fintype.card Y)) + 1) / (k : ℝ) := by
    rw [div_le_iff₀ hkpos]
    have htmp : (nondetCommBits (relPow R k) : ℝ) ≤
        (k : ℝ) * Real.logb 2 (fracCover R) +
          (Real.logb 2 (1 + (k : ℝ) * Real.log (Fintype.card X * Fintype.card Y)) + 1) := by
      linarith [hclog_ub, hlog_ub]
    calc
      (nondetCommBits (relPow R k) : ℝ)
          ≤ (k : ℝ) * Real.logb 2 (fracCover R) +
              (Real.logb 2 (1 + (k : ℝ) * Real.log (Fintype.card X * Fintype.card Y)) + 1) := htmp
      _ = (Real.logb 2 (fracCover R) +
            (Real.logb 2 (1 + (k : ℝ) * Real.log (Fintype.card X * Fintype.card Y)) + 1) / (k : ℝ)) *
            (k : ℝ) := by
          field_simp [hkpos.ne']
  exact ⟨hlb, hmid, hub⟩

/-- **KKN Theorem 3.1 (`kkn_amortized_nondet_eq_log_fracCover`):**
For every finite communication search relation `R` with nonempty domain, the amortized
nondeterministic communication complexity of `R^{⊗ k}` converges to `log₂ C_frac(R)`:
both `nondetCommBits (relPow R k) / k → log₂ (fracCover R)` and
`log₂ (coverNum (relPow R k)) / k → log₂ (fracCover R)` as `k → ∞`. -/
theorem kkn_amortized_nondet_eq_log_fracCover (R : CommRel X Y O) (hne : ∃ x y, R.dom x y) :
    Filter.Tendsto (fun k : Nat => (nondetCommBits (relPow R k) : ℝ) / (k : ℝ))
      Filter.atTop (nhds (Real.logb 2 (fracCover R))) ∧
    Filter.Tendsto (fun k : Nat => Real.logb 2 (coverNum (relPow R k)) / (k : ℝ))
      Filter.atTop (nhds (Real.logb 2 (fracCover R))) := by
  rcases hne with ⟨x₀, y₀, hdom₀⟩
  have hX1 : 1 ≤ Fintype.card X := Fintype.card_pos_iff.mpr ⟨x₀⟩
  have hY1 : 1 ≤ Fintype.card Y := Fintype.card_pos_iff.mpr ⟨y₀⟩
  have hlog_nonneg : 0 ≤ Real.log (Fintype.card X * Fintype.card Y) := by
    have h1' : (1 : ℝ) ≤ (Fintype.card X * Fintype.card Y : ℝ) := by
      exact_mod_cast Nat.mul_pos hX1 hY1
    exact Real.log_nonneg h1'
  have herr :
      Filter.Tendsto
        (fun k : Nat =>
          Real.logb 2 (fracCover R) +
            (Real.logb 2 (1 + (k : ℝ) * Real.log (Fintype.card X * Fintype.card Y)) + 1) / (k : ℝ))
        Filter.atTop (nhds (Real.logb 2 (fracCover R))) := by
    simpa using tendsto_const_nhds.add
      (tendsto_logb_one_add_mul_div (C := Real.log (Fintype.card X * Fintype.card Y))
        (c₀ := 1) hlog_nonneg zero_le_one)
  have hbits :
      Filter.Tendsto (fun k : Nat => (nondetCommBits (relPow R k) : ℝ) / (k : ℝ))
        Filter.atTop (nhds (Real.logb 2 (fracCover R))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds herr ?_ ?_
    · rw [Filter.eventually_atTop]
      refine ⟨1, fun k hk => ?_⟩
      have hs := kkn_amortized_nondet_sandwich R ⟨x₀, y₀, hdom₀⟩ hk
      exact hs.1.trans hs.2.1
    · rw [Filter.eventually_atTop]
      refine ⟨1, fun k hk => (kkn_amortized_nondet_sandwich R ⟨x₀, y₀, hdom₀⟩ hk).2.2⟩
  have hlogc :
      Filter.Tendsto (fun k : Nat => Real.logb 2 (coverNum (relPow R k)) / (k : ℝ))
        Filter.atTop (nhds (Real.logb 2 (fracCover R))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbits ?_ ?_
    · rw [Filter.eventually_atTop]
      refine ⟨1, fun k hk => (kkn_amortized_nondet_sandwich R ⟨x₀, y₀, hdom₀⟩ hk).1⟩
    · rw [Filter.eventually_atTop]
      refine ⟨1, fun k hk => (kkn_amortized_nondet_sandwich R ⟨x₀, y₀, hdom₀⟩ hk).2.1⟩
  exact ⟨hbits, hlogc⟩

end AmortizedComm

end PNP.KKNDirectSumAndIntegralityGapCore
