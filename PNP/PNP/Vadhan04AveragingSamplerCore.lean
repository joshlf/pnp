/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import PNP.NisanZuckermanExtractorCore
import PNP.NisanZuckermanBlockSourcePRG

/-!
# Locally Computable Extractors & Averaging Samplers (`Vadhan04AveragingSamplerCore`)

This module builds the core definitions, explicit sampler constructions, and sampler–extractor
equivalence underlying Salil P. Vadhan (*Constructing Locally Computable Extractors and
Cryptosystems in the Bounded-Storage Model*, *J. Cryptology* 17(1):43–77, 2004,
`doi:10.1007/s00145-003-0237-x`; preliminary version: *CRYPTO 2003*, pp. 61–77,
`doi:10.1007/978-3-540-45146-4_4`), working over the exact finite `ℚ`-valued probability framework
of `PNP.NisanZuckermanExtractorCore` and `PNP.NisanZuckermanBlockSourcePRG`:

1. **Seeded & `q`-Locally Computable Extractors (`Section 1`):**
   - `extOutDist`, `IsExtractor`, `IsStrongExtractor`, `IsStrongExtractor.toIsExtractor`, data
     processing (`tvDist_lhlJointDist_le`, `tvDist_extOutDist_le`), and the exact seed-averaging
     identity `lhlJointDist_tvDist_unif_eq_expect`.
   - Non-adaptive `q`-locally computable extractors (`LocalExtCore`, `LocalExtractor`,
     `composeLocalExt`) whose evaluation reads at most `q` bit positions of the `n`-bit source,
     certified by `LocalExtCore.eval_eq_of_proj_eq`.
2. **Averaging Samplers (`Section 2`):**
   - `avgVal`, `sampleAvg`, one-sided `(θ, γ)`-averaging samplers (`IsAvgSampler`), thresholded
     `(μ, θ, γ)`-averaging samplers (`IsAvgSamplerAbove`), two-sided averaging samplers
     (`IsTwoSidedAvgSampler`), and distinct-coordinate samplers (`IsDistinctSampler`).
3. **Explicit Computable Averaging Samplers (`Section 3`):**
   - **Pairwise-Independent Chebyshev Sampler (`poly2WiseSampler` & `poly2WiseZModSampler`):**
     degree-`< 2` polynomials over `ZMod p`, reading `t` distinct coordinates with Popoviciu
     variance bound `≤ 1 / 4` and Chebyshev failure probability `≤ 1 / (4 * t * θ ^ 2)`.
   - **`2r`-Wise Polynomial Moment Sampler (`polyKWiseSampler`):** degree-`< 2r` polynomials over
     `ZMod p`, reading `t` distinct coordinates with failure probability
     `≤ (r ^ 2 / (t * θ ^ 2)) ^ r` via exact `2r`-th central moments.
4. **Sampler–Extractor Equivalence (`Section 4`):**
   - Forward direction (`extractor_to_avgSampler`, `extractor_to_twoSidedAvgSampler`): every
     `(k, ε)`-extractor induces a `(ε, 2 ^ k / |α|)`-averaging sampler (and two-sided variant with
     failure probability `≤ 2 * 2 ^ k / |α|`).
   - Converse direction (`avgSampler_to_extractor`): every `(θ, γ)`-averaging sampler induces a
     `(k, θ + (|α| / 2 ^ k) * γ)`-extractor.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.Vadhan04AveragingSamplerCore

open scoped BigOperators
open PNP.NisanZuckermanExtractorCore
open PNP.NisanZuckermanBlockSourcePRG

/-! ## Section 1: Seeded & `q`-Locally Computable Extractors -/

section Extractors

/-- Output marginal distribution `Ext(U_σ, D)` of a seeded extractor `Ext : σ → α → γ`. -/
def extOutDist {σ α γ : Type} [Fintype σ] [Fintype α] [Fintype γ]
    [Nonempty σ] [DecidableEq γ]
    (Ext : σ → α → γ) (D : Dist α) : Dist γ :=
  mapDist (fun sx : σ × α => Ext sx.1 sx.2) (prodDist (unifDist σ) D)

/-- A seeded `(k, ε)`-extractor: for every source `D : Dist α` with `HasMinEntropy D k`, the
output `extOutDist Ext D` is `ε`-close in total variation distance to `unifDist γ`. -/
def IsExtractor {σ α γ : Type} [Fintype σ] [Fintype α] [Fintype γ]
    [Nonempty σ] [Nonempty γ] [DecidableEq γ]
    (Ext : σ → α → γ) (k : Nat) (ε : ℚ) : Prop :=
  ∀ D : Dist α, HasMinEntropy D k → tvDist (extOutDist Ext D) (unifDist γ) ≤ ε

/-- A seeded strong `(k, ε)`-extractor: for every source `D : Dist α` with `HasMinEntropy D k`,
the joint distribution `(S, Ext S X) = lhlJointDist Ext D` is `ε`-close to `unifDist (σ × γ)`. -/
def IsStrongExtractor {σ α γ : Type} [Fintype σ] [Fintype α] [Fintype γ]
    [Nonempty σ] [Nonempty γ] [DecidableEq σ] [DecidableEq γ]
    (Ext : σ → α → γ) (k : Nat) (ε : ℚ) : Prop :=
  ∀ D : Dist α, HasMinEntropy D k → tvDist (lhlJointDist Ext D) (unifDist (σ × γ)) ≤ ε

/-- Every strong `(k, ε)`-extractor is also a weak `(k, ε)`-extractor by data processing on the
second projection `Prod.snd`. -/
theorem IsStrongExtractor.toIsExtractor {σ α γ : Type} [Fintype σ] [Fintype α] [Fintype γ]
    [Nonempty σ] [Nonempty γ] [DecidableEq σ] [DecidableEq γ]
    {Ext : σ → α → γ} {k : Nat} {ε : ℚ} (h : IsStrongExtractor Ext k ε) :
    IsExtractor Ext k ε := by
  intro D hmin
  have hmap : mapDist Prod.snd (lhlJointDist Ext D) = extOutDist Ext D := by
    unfold lhlJointDist extOutDist
    rw [mapDist_comp]
  have hunif : mapDist Prod.snd (unifDist (σ × γ)) = unifDist γ := by
    rw [← prodDist_unif]
    exact marginalSnd_prodDist (unifDist σ) (unifDist γ)
  rw [← hmap, ← hunif]
  exact le_trans (tvDist_mapDist_le Prod.snd _ _) (h D hmin)

/-- Data processing for `lhlJointDist`: `tvDist (lhlJointDist Ext P) (lhlJointDist Ext Q) ≤ tvDist P Q`. -/
theorem tvDist_lhlJointDist_le {σ α γ : Type} [Fintype σ] [Fintype α] [Fintype γ]
    [Nonempty σ] [DecidableEq σ] [DecidableEq γ]
    (Ext : σ → α → γ) (P Q : Dist α) :
    tvDist (lhlJointDist Ext P) (lhlJointDist Ext Q) ≤ tvDist P Q := by
  unfold lhlJointDist
  calc
    tvDist (mapDist (fun sx : σ × α => (sx.1, Ext sx.1 sx.2)) (prodDist (unifDist σ) P))
        (mapDist (fun sx : σ × α => (sx.1, Ext sx.1 sx.2)) (prodDist (unifDist σ) Q))
        ≤ tvDist (prodDist (unifDist σ) P) (prodDist (unifDist σ) Q) :=
          tvDist_mapDist_le _ _ _
    _ ≤ tvDist (unifDist σ) (unifDist σ) + tvDist P Q := tvDist_prodDist_le _ _ _ _
    _ = tvDist P Q := by rw [tvDist_self, zero_add]

/-- Data processing for `extOutDist`: `tvDist (extOutDist Ext P) (extOutDist Ext Q) ≤ tvDist P Q`. -/
theorem tvDist_extOutDist_le {σ α γ : Type} [Fintype σ] [Fintype α] [Fintype γ]
    [Nonempty σ] [DecidableEq γ]
    (Ext : σ → α → γ) (P Q : Dist α) :
    tvDist (extOutDist Ext P) (extOutDist Ext Q) ≤ tvDist P Q := by
  unfold extOutDist
  calc
    tvDist (mapDist (fun sx : σ × α => Ext sx.1 sx.2) (prodDist (unifDist σ) P))
        (mapDist (fun sx : σ × α => Ext sx.1 sx.2) (prodDist (unifDist σ) Q))
        ≤ tvDist (prodDist (unifDist σ) P) (prodDist (unifDist σ) Q) :=
          tvDist_mapDist_le _ _ _
    _ ≤ tvDist (unifDist σ) (unifDist σ) + tvDist P Q := tvDist_prodDist_le _ _ _ _
    _ = tvDist P Q := by rw [tvDist_self, zero_add]

/-- Exact seed-averaging identity for strong extraction:
`tvDist (lhlJointDist Ext D) (unifDist (σ × γ))` equals the `unifDist σ`-expectation of
`tvDist (mapDist (Ext s) D) (unifDist γ)`. -/
theorem lhlJointDist_tvDist_unif_eq_expect {σ α γ : Type} [Fintype σ] [Fintype α] [Fintype γ]
    [Nonempty σ] [Nonempty γ] [DecidableEq σ] [DecidableEq γ]
    (Ext : σ → α → γ) (D : Dist α) :
    tvDist (lhlJointDist Ext D) (unifDist (σ × γ)) =
      expect (unifDist σ) (fun s => tvDist (mapDist (Ext s) D) (unifDist γ)) := by
  have hbind : lhlJointDist Ext D = bindDist (unifDist σ) (fun s => mapDist (Ext s) D) := by
    ext ⟨s, y⟩
    rw [lhlJointDist_apply]
    rfl
  have hunif : unifDist (σ × γ) = bindDist (unifDist σ) (fun _ => unifDist γ) := by
    rw [← prodDist_unif]
    rfl
  rw [hbind, hunif, tvDist_bindDist_right]
  rfl

/-- Coordinate projection of an `n`-bit source `x : Fin n → Bool` onto `q` index positions `locs`. -/
def projBits {n q : Nat} (locs : Fin q → Fin n) (x : Fin n → Bool) : Fin q → Bool :=
  fun j => x (locs j)

/-- Pushforward distribution of `D : Dist (Fin n → Bool)` onto the `q` coordinates `locs`. -/
def projDist {n q : Nat} (locs : Fin q → Fin n) (D : Dist (Fin n → Bool)) : Dist (Fin q → Bool) :=
  mapDist (projBits locs) D

/-- Non-adaptive `q`-locally computable extractor with general finite seed type `σ`: for each seed
`s : σ`, evaluation reads only the `q` source bit positions `locs s : Fin q → Fin n` and applies
`evalLocal s` to the resulting `q`-bit projection. -/
structure LocalExtCore (n : Nat) (σ : Type) (m q : Nat) where
  -- Non-adaptive query positions `Fin q → Fin n` determined by the seed `s : σ`.
  locs : σ → Fin q → Fin n
  -- Local extraction function operating solely on the `q` queried source bits.
  evalLocal : σ → (Fin q → Bool) → (Fin m → Bool)

/-- Full evaluation of a `q`-locally computable extractor `E : LocalExtCore n σ m q`. -/
def LocalExtCore.eval {n m q : Nat} {σ : Type} (E : LocalExtCore n σ m q)
    (s : σ) (x : Fin n → Bool) : Fin m → Bool :=
  E.evalLocal s (projBits (E.locs s) x)

/-- Non-adaptive `q`-locality invariance: `E.eval s x` depends only on the `q` bits of `x` at
positions `E.locs s`. -/
theorem LocalExtCore.eval_eq_of_proj_eq {n m q : Nat} {σ : Type} (E : LocalExtCore n σ m q)
    (s : σ) {x₁ x₂ : Fin n → Bool}
    (h : ∀ j : Fin q, x₁ (E.locs s j) = x₂ (E.locs s j)) :
    E.eval s x₁ = E.eval s x₂ := by
  unfold LocalExtCore.eval projBits
  have hproj : (fun j => x₁ (E.locs s j)) = (fun j => x₂ (E.locs s j)) := funext h
  rw [hproj]

/-- Bit-vector-seeded `q`-locally computable extractor with split seed `(y₁, y₂)` of length
`d₁ + d₂`: `locs y₁` selects `q` coordinates of `x : Fin n → Bool`, and `extLoc` extracts `m`
bits from the `q` queried bits using the second seed half `y₂`. -/
structure LocalExtractor (n d₁ d₂ m q : Nat) where
  -- Non-adaptive query map determined by the `d₁`-bit sampler seed.
  locs : (Fin d₁ → Bool) → Fin q → Fin n
  -- Local extractor acting on the `q` queried bits and the `d₂`-bit extractor seed.
  extLoc : (Fin q → Bool) → (Fin d₂ → Bool) → (Fin m → Bool)

/-- View a `LocalExtractor n d₁ d₂ m q` as a `LocalExtCore` over the product seed space. -/
def LocalExtractor.toCore {n d₁ d₂ m q : Nat} (E : LocalExtractor n d₁ d₂ m q) :
    LocalExtCore n ((Fin d₁ → Bool) × (Fin d₂ → Bool)) m q where
  locs y := E.locs y.1
  evalLocal y bits := E.extLoc bits y.2

/-- Flat-seed evaluation `Ext : (Fin n → Bool) × (Fin (d₁ + d₂) → Bool) → (Fin m → Bool)` of a
`LocalExtractor`, splitting the `(d₁ + d₂)`-bit seed into its sampler and local-extractor halves. -/
def LocalExtractor.eval {n d₁ d₂ m q : Nat} (E : LocalExtractor n d₁ d₂ m q)
    (xy : (Fin n → Bool) × (Fin (d₁ + d₂) → Bool)) : Fin m → Bool :=
  let y₁ : Fin d₁ → Bool := fun i => xy.2 ⟨i.1, by omega⟩
  let y₂ : Fin d₂ → Bool := fun j => xy.2 ⟨d₁ + j.1, by omega⟩
  E.extLoc (projBits (E.locs y₁) xy.1) y₂

/-- Flat-seed `q`-locality invariance for `LocalExtractor.eval`. -/
theorem LocalExtractor.eval_eq_of_proj_eq {n d₁ d₂ m q : Nat} (E : LocalExtractor n d₁ d₂ m q)
    (y : Fin (d₁ + d₂) → Bool) {x₁ x₂ : Fin n → Bool}
    (h : ∀ j : Fin q, x₁ (E.locs (fun i => y ⟨i.1, by omega⟩) j) =
      x₂ (E.locs (fun i => y ⟨i.1, by omega⟩) j)) :
    E.eval (x₁, y) = E.eval (x₂, y) := by
  unfold LocalExtractor.eval projBits
  dsimp only
  have hproj :
      (fun j => x₁ (E.locs (fun i => y ⟨i.1, by omega⟩) j)) =
        (fun j => x₂ (E.locs (fun i => y ⟨i.1, by omega⟩) j)) := funext h
  rw [hproj]

/-- Sample-then-extract composition: pairing a sampler `Samp : σ₁ → Fin q → Fin n` with a local
extractor `Ext₀ : σ₂ → (Fin q → Bool) → (Fin m → Bool)` produces a `q`-locally computable
extractor `LocalExtCore n (σ₁ × σ₂) m q`. -/
def composeLocalExt {n q m : Nat} {σ₁ σ₂ : Type}
    (Samp : σ₁ → Fin q → Fin n)
    (Ext₀ : σ₂ → (Fin q → Bool) → (Fin m → Bool)) :
    LocalExtCore n (σ₁ × σ₂) m q where
  locs s := Samp s.1
  evalLocal s bits := Ext₀ s.2 bits

/-- Pointwise evaluation formula for `composeLocalExt`. -/
@[simp] theorem composeLocalExt_eval {n q m : Nat} {σ₁ σ₂ : Type}
    (Samp : σ₁ → Fin q → Fin n)
    (Ext₀ : σ₂ → (Fin q → Bool) → (Fin m → Bool))
    (z : σ₁) (s : σ₂) (x : Fin n → Bool) :
    (composeLocalExt Samp Ext₀).eval (z, s) x = Ext₀ s (projBits (Samp z) x) := rfl

end Extractors

/-! ## Section 2: Averaging Samplers -/

section AveragingSamplers

/-- Uniform average `(1 / |α|) * ∑ x, f x` of `f : α → ℚ`. -/
def avgVal {α : Type} [Fintype α] (f : α → ℚ) : ℚ :=
  (Fintype.card α : ℚ)⁻¹ * ∑ x : α, f x

/-- `avgVal f` coincides with `expect (unifDist α) f`. -/
theorem avgVal_eq_expect {α : Type} [Fintype α] [Nonempty α] (f : α → ℚ) :
    avgVal f = expect (unifDist α) f := by
  unfold avgVal expect
  simp only [unifDist_apply, Finset.mul_sum]

/-- Empirical sample average `(1 / t) * ∑ j, f (Samp z j)` of `f` on the `t` points generated by
sampler seed `z : σ`. -/
def sampleAvg {σ α : Type} {t : Nat} (Samp : σ → Fin t → α) (f : α → ℚ) (z : σ) : ℚ :=
  (t : ℚ)⁻¹ * ∑ j : Fin t, f (Samp z j)

/-- One-sided `(θ, γ)`-averaging sampler: for every `[0, 1]`-valued function `f : α → ℚ`, the
empirical average falls strictly below `avgVal f - θ` with probability at most `γ`. -/
def IsAvgSampler {σ α : Type} [Fintype σ] [Nonempty σ] [Fintype α] {t : Nat}
    (Samp : σ → Fin t → α) (θ γ : ℚ) : Prop :=
  ∀ f : α → ℚ, (∀ x : α, 0 ≤ f x ∧ f x ≤ 1) →
    probEvent (unifDist σ) (fun z => decide (sampleAvg Samp f z < avgVal f - θ)) ≤ γ

/-- Thresholded `(μ, θ, γ)`-averaging sampler: one-sided averaging guarantee restricted to
`[0, 1]`-valued functions `f : α → ℚ` with mean `avgVal f ≥ μ`. -/
def IsAvgSamplerAbove {σ α : Type} [Fintype σ] [Nonempty σ] [Fintype α] {t : Nat}
    (Samp : σ → Fin t → α) (μ θ γ : ℚ) : Prop :=
  ∀ f : α → ℚ, (∀ x : α, 0 ≤ f x ∧ f x ≤ 1) → μ ≤ avgVal f →
    probEvent (unifDist σ) (fun z => decide (sampleAvg Samp f z < avgVal f - θ)) ≤ γ

/-- Two-sided `(θ, γ)`-averaging sampler: for every `[0, 1]`-valued function `f : α → ℚ`,
`|sampleAvg Samp f z - avgVal f| ≥ θ` holds with probability at most `γ`. -/
def IsTwoSidedAvgSampler {σ α : Type} [Fintype σ] [Nonempty σ] [Fintype α] {t : Nat}
    (Samp : σ → Fin t → α) (θ γ : ℚ) : Prop :=
  ∀ f : α → ℚ, (∀ x : α, 0 ≤ f x ∧ f x ≤ 1) →
    probEvent (unifDist σ) (fun z => decide (θ ≤ |sampleAvg Samp f z - avgVal f|)) ≤ γ

/-- Distinct-coordinate sampler: for every seed `z : σ`, the `t` sampled indices `Samp z` are
pairwise distinct. -/
def IsDistinctSampler {σ α : Type} {t : Nat} (Samp : σ → Fin t → α) : Prop :=
  ∀ z : σ, Function.Injective (Samp z)

/-- Every two-sided `(θ, γ)`-averaging sampler is a one-sided `(θ, γ)`-averaging sampler. -/
theorem IsTwoSidedAvgSampler.toIsAvgSampler {σ α : Type} [Fintype σ] [Nonempty σ]
    [Fintype α] {t : Nat} {Samp : σ → Fin t → α} {θ γ : ℚ}
    (h : IsTwoSidedAvgSampler Samp θ γ) : IsAvgSampler Samp θ γ := by
  intro f hf
  refine le_trans (probEvent_mono (unifDist σ) fun z hz => ?_) (h f hf)
  have hlt : sampleAvg Samp f z < avgVal f - θ := of_decide_eq_true hz
  refine decide_eq_true ?_
  have hneg : θ ≤ -(sampleAvg Samp f z - avgVal f) := by linarith
  exact le_trans hneg (neg_le_abs _)

/-- Every unrestricted `(θ, γ)`-averaging sampler is a `(μ, θ, γ)`-averaging sampler for every `μ`. -/
theorem IsAvgSampler.toIsAvgSamplerAbove {σ α : Type} [Fintype σ] [Nonempty σ]
    [Fintype α] {t : Nat} {Samp : σ → Fin t → α} {θ γ : ℚ}
    (h : IsAvgSampler Samp θ γ) (μ : ℚ) : IsAvgSamplerAbove Samp μ θ γ :=
  fun f hf _ => h f hf

/-- Monotonicity of `IsAvgSampler` in the accuracy `θ` and failure probability `γ`. -/
theorem IsAvgSampler.mono {σ α : Type} [Fintype σ] [Nonempty σ]
    [Fintype α] {t : Nat} {Samp : σ → Fin t → α} {θ₁ θ₂ γ₁ γ₂ : ℚ}
    (h : IsAvgSampler Samp θ₁ γ₁) (hθ : θ₁ ≤ θ₂) (hγ : γ₁ ≤ γ₂) :
    IsAvgSampler Samp θ₂ γ₂ := by
  intro f hf
  refine le_trans (probEvent_mono (unifDist σ) fun z hz => ?_) (le_trans (h f hf) hγ)
  have hlt : sampleAvg Samp f z < avgVal f - θ₂ := of_decide_eq_true hz
  exact decide_eq_true (by linarith)

/-- Monotonicity of `IsTwoSidedAvgSampler` in `θ` and `γ`. -/
theorem IsTwoSidedAvgSampler.mono {σ α : Type} [Fintype σ] [Nonempty σ]
    [Fintype α] {t : Nat} {Samp : σ → Fin t → α} {θ₁ θ₂ γ₁ γ₂ : ℚ}
    (h : IsTwoSidedAvgSampler Samp θ₁ γ₁) (hθ : θ₁ ≤ θ₂) (hγ : γ₁ ≤ γ₂) :
    IsTwoSidedAvgSampler Samp θ₂ γ₂ := by
  intro f hf
  refine le_trans (probEvent_mono (unifDist σ) fun z hz => ?_) (le_trans (h f hf) hγ)
  exact decide_eq_true (le_trans hθ (of_decide_eq_true hz))

/-- Complement symmetry: `avgVal (fun x => 1 - f x) = 1 - avgVal f`. -/
theorem avgVal_one_sub {α : Type} [Fintype α] [Nonempty α] (f : α → ℚ) :
    avgVal (fun x => 1 - f x) = 1 - avgVal f := by
  unfold avgVal
  have hN : (Fintype.card α : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    mul_sub, inv_mul_cancel₀ hN]

/-- Complement symmetry: `sampleAvg Samp (fun x => 1 - f x) z = 1 - sampleAvg Samp f z` for `1 ≤ t`. -/
theorem sampleAvg_one_sub {σ α : Type} {t : Nat} (ht : 1 ≤ t)
    (Samp : σ → Fin t → α) (f : α → ℚ) (z : σ) :
    sampleAvg Samp (fun x => 1 - f x) z = 1 - sampleAvg Samp f z := by
  unfold sampleAvg
  have htne : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, mul_sub, inv_mul_cancel₀ htne]

/-- Upper-tail bound for any one-sided `(θ, γ)`-averaging sampler via complementation `1 - f`. -/
theorem IsAvgSampler.prob_upper_le {σ α : Type} [Fintype σ] [Nonempty σ]
    [Fintype α] [Nonempty α] {t : Nat} (ht : 1 ≤ t) {Samp : σ → Fin t → α} {θ γ : ℚ}
    (h : IsAvgSampler Samp θ γ) (f : α → ℚ) (hf : ∀ x : α, 0 ≤ f x ∧ f x ≤ 1) :
    probEvent (unifDist σ) (fun z => decide (avgVal f + θ < sampleAvg Samp f z)) ≤ γ := by
  have hg : ∀ x : α, 0 ≤ (1 - f x) ∧ (1 - f x) ≤ 1 := fun x =>
    ⟨by linarith [(hf x).2], by linarith [(hf x).1]⟩
  have h1 := h (fun x => 1 - f x) hg
  refine le_trans (probEvent_mono (unifDist σ) fun z hz => ?_) h1
  have hgt : avgVal f + θ < sampleAvg Samp f z := of_decide_eq_true hz
  refine decide_eq_true ?_
  rw [sampleAvg_one_sub ht, avgVal_one_sub]
  linarith

end AveragingSamplers

/-! ## Section 3: Explicit Computable Averaging Samplers -/

section ExplicitSamplers

/-- Exact Popoviciu variance bound on `[0, 1]`: for any `g : ZMod p → ℚ` with `0 ≤ g z ≤ 1` and
mean `μ = (p : ℚ)⁻¹ * ∑ z, g z`, the variance satisfies `(p : ℚ)⁻¹ * ∑ z, (g z - μ) ^ 2 ≤ 1 / 4`. -/
theorem popoviciu_var_le_quarter {p : Nat} [Fact p.Prime] (g : ZMod p → ℚ)
    (hg : ∀ z : ZMod p, 0 ≤ g z ∧ g z ≤ 1) :
    let μ : ℚ := (p : ℚ)⁻¹ * ∑ z : ZMod p, g z
    (p : ℚ)⁻¹ * ∑ z : ZMod p, (g z - μ) ^ 2 ≤ 1 / 4 := by
  intro μ
  have hp_pos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp_ne : (p : ℚ) ≠ 0 := ne_of_gt hp_pos
  have hsum_g : ∑ z : ZMod p, g z = (p : ℚ) * μ := by
    dsimp only [μ]
    field_simp [hp_ne]
  have hsq_le : ∑ z : ZMod p, (g z) ^ 2 ≤ ∑ z : ZMod p, g z := by
    refine Finset.sum_le_sum fun z _ => ?_
    have h0 := (hg z).1
    have h1 := (hg z).2
    nlinarith
  have hexp : ∑ z : ZMod p, (g z - μ) ^ 2 = (∑ z : ZMod p, (g z) ^ 2) - (p : ℚ) * μ ^ 2 := by
    have hterm : ∀ z : ZMod p, (g z - μ) ^ 2 = (g z) ^ 2 - 2 * μ * g z + μ ^ 2 := fun z => by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, ZMod.card p, nsmul_eq_mul, hsum_g]
    ring
  have hvar : ∑ z : ZMod p, (g z - μ) ^ 2 ≤ (p : ℚ) * (1 / 4) := by
    have hq : 0 ≤ (μ - 1 / 2) ^ 2 := sq_nonneg _
    nlinarith [hexp, hsq_le, hsum_g, hp_pos]
  calc
    (p : ℚ)⁻¹ * ∑ z : ZMod p, (g z - μ) ^ 2
        ≤ (p : ℚ)⁻¹ * ((p : ℚ) * (1 / 4)) :=
          mul_le_mul_of_nonneg_left hvar (inv_nonneg.mpr (le_of_lt hp_pos))
    _ = 1 / 4 := by field_simp [hp_ne]

/-- Zero covariance for distinct evaluations of a uniformly random degree-`< 2` polynomial over
`ZMod p`: if `∑ z, F₁ z = 0` and `j₁ ≠ j₂ : Fin t` (`t ≤ p`), then
`expect (unifDist (Fin 2 → ZMod p)) (fun a => F₁ (polyEvalZMod a j₁.1) * F₂ (polyEvalZMod a j₂.1)) = 0`. -/
theorem poly2Wise_cross_expect_zero {p t : Nat} [Fact p.Prime] (ht : t ≤ p)
    {j₁ j₂ : Fin t} (hne : j₁ ≠ j₂) (F₁ F₂ : ZMod p → ℚ)
    (hF1 : ∑ z : ZMod p, F₁ z = 0) :
    expect (unifDist (Fin 2 → ZMod p))
      (fun a => F₁ (polyEvalZMod a (j₁.1 : ZMod p)) * F₂ (polyEvalZMod a (j₂.1 : ZMod p))) = 0 := by
  let u : Fin 2 → ZMod p := fun i => if i.1 = 0 then (j₁.1 : ZMod p) else (j₂.1 : ZMod p)
  have hu_inj : Function.Injective u := by
    intro i₁ i₂ heq
    have h1 : j₁.1 < p := lt_of_lt_of_le j₁.isLt ht
    have h2 : j₂.1 < p := lt_of_lt_of_le j₂.isLt ht
    fin_cases i₁ <;> fin_cases i₂
    · rfl
    · exfalso
      simp only [u, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero] at heq
      have hval : j₁.1 = j₂.1 := by
        calc
          j₁.1 = ((j₁.1 : ZMod p)).val := (ZMod.val_natCast_of_lt h1).symm
          _ = ((j₂.1 : ZMod p)).val := congrArg ZMod.val heq
          _ = j₂.1 := ZMod.val_natCast_of_lt h2
      exact hne (Fin.ext hval)
    · exfalso
      simp only [u, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero] at heq
      have hval : j₂.1 = j₁.1 := by
        calc
          j₂.1 = ((j₂.1 : ZMod p)).val := (ZMod.val_natCast_of_lt h2).symm
          _ = ((j₁.1 : ZMod p)).val := congrArg ZMod.val heq
          _ = j₁.1 := ZMod.val_natCast_of_lt h1
      exact hne (Fin.ext hval.symm)
    · rfl
  have hunif := kWisePolyHash_uniform_on_tuples (p := p) (k := 2) (s := 2) le_rfl u hu_inj
  have heq_exp :
      expect (unifDist (Fin 2 → ZMod p))
        (fun a => F₁ (polyEvalZMod a (j₁.1 : ZMod p)) * F₂ (polyEvalZMod a (j₂.1 : ZMod p))) =
      expect (unifDist (Fin 2 → ZMod p)) (fun v => F₁ (v 0) * F₂ (v 1)) := by
    have hmap := expect_mapDist (fun a : Fin 2 → ZMod p => fun i : Fin 2 => polyEvalZMod a (u i))
      (unifDist (Fin 2 → ZMod p)) (fun v => F₁ (v 0) * F₂ (v 1))
    rw [hunif] at hmap
    rw [hmap]
    unfold expect
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [u]
  rw [heq_exp]
  unfold expect
  simp_rw [unifDist_apply, ← Finset.mul_sum]
  let e : (Fin 2 → ZMod p) ≃ ZMod p × ZMod p :=
    { toFun := fun v => (v 0, v 1)
      invFun := fun pr i => if i.1 = 0 then pr.1 else pr.2
      left_inv := fun v => by
        funext i
        fin_cases i <;> rfl
      right_inv := fun ⟨x, y⟩ => rfl }
  have hsum0 : ∑ v : Fin 2 → ZMod p, F₁ (v 0) * F₂ (v 1) = 0 := by
    rw [Fintype.sum_equiv e (fun v => F₁ (v 0) * F₂ (v 1)) (fun pr => F₁ pr.1 * F₂ pr.2)
      (fun _ => rfl), Fintype.sum_prod_type]
    have hfac : ∀ x : ZMod p, (∑ y : ZMod p, F₁ x * F₂ y) = F₁ x * ∑ y : ZMod p, F₂ y :=
      fun x => (Finset.mul_sum _ _ _).symm
    simp_rw [hfac, ← Finset.sum_mul, hF1, zero_mul]
  rw [hsum0, mul_zero]

/-- Single-coordinate uniformity of degree-`< 2` polynomial evaluation over `ZMod p`. -/
theorem poly2Wise_single_expect {p : Nat} [Fact p.Prime] (x : ZMod p) (F : ZMod p → ℚ) :
    expect (unifDist (Fin 2 → ZMod p)) (fun a => F (polyEvalZMod a x)) =
      (p : ℚ)⁻¹ * ∑ z : ZMod p, F z := by
  let u : Fin 1 → ZMod p := fun _ => x
  have hu_inj : Function.Injective u := fun i₁ i₂ _ => Subsingleton.elim i₁ i₂
  have hunif := kWisePolyHash_uniform_on_tuples (p := p) (k := 2) (s := 1) (by omega) u hu_inj
  have heq : expect (unifDist (Fin 2 → ZMod p)) (fun a => F (polyEvalZMod a x)) =
      expect (unifDist (Fin 1 → ZMod p)) (fun v => F (v 0)) := by
    have hmap := expect_mapDist (fun a : Fin 2 → ZMod p => fun i : Fin 1 => polyEvalZMod a (u i))
      (unifDist (Fin 2 → ZMod p)) (fun v => F (v 0))
    rw [hunif] at hmap
    exact hmap.symm
  rw [heq]
  unfold expect
  simp_rw [unifDist_apply, ← Finset.mul_sum]
  let e : (Fin 1 → ZMod p) ≃ ZMod p :=
    { toFun := fun v => v 0
      invFun := fun z _ => z
      left_inv := fun v => funext fun i => by fin_cases i; rfl
      right_inv := fun _ => rfl }
  have hcard : (Fintype.card (Fin 1 → ZMod p) : ℚ) = (p : ℚ) := by
    simp [Fintype.card_pi, ZMod.card p]
  rw [hcard, Fintype.sum_equiv e (fun v => F (v 0)) F (fun _ => rfl)]

/-- **Explicit Construction 1 (Pairwise-Independent Chebyshev Sampler on `Fin (t * p)`):**
partitions `Fin (t * p)` into `t` equal bins of prime width `p` via `blockIndexEquiv` and selects
one coordinate per bin using a random degree-`< 2` polynomial over `ZMod p`. Seed size is `p ^ 2`. -/
def poly2WiseSampler {t p : Nat} (hp : 0 < p) (a : Fin 2 → ZMod p) (j : Fin t) : Fin (t * p) :=
  blockIndexEquiv t p hp (j, polyEvalZMod a (j.1 : ZMod p))

/-- `poly2WiseSampler` always selects `t` pairwise distinct coordinates. -/
theorem poly2WiseSampler_distinct {t p : Nat} (hp : 0 < p) :
    IsDistinctSampler (poly2WiseSampler (t := t) (p := p) hp) := by
  intro a j₁ j₂ heq
  have heq' := (blockIndexEquiv t p hp).injective heq
  exact (Prod.mk.inj heq').1

/-- **Pairwise-Independent Chebyshev Averaging Bound (`poly2WiseSampler`):**
for prime `p`, `1 ≤ t ≤ p`, and `0 < θ`, `poly2WiseSampler` is a two-sided
`(θ, 1 / (4 * t * θ ^ 2))`-averaging sampler on `Fin (t * p)`. -/
theorem poly2WiseSampler_isTwoSidedAvgSampler {t p : Nat} [Fact p.Prime]
    (htpos : 1 ≤ t) (ht : t ≤ p) {θ : ℚ} (hθ : 0 < θ) :
    IsTwoSidedAvgSampler (poly2WiseSampler (t := t) (p := p) (Fact.out : p.Prime).pos)
      θ (1 / (4 * (t : ℚ) * θ ^ 2)) := by
  let hp : 0 < p := (Fact.out : p.Prime).pos
  let e := blockIndexEquiv t p hp
  let U := unifDist (Fin 2 → ZMod p)
  have ht_pos : (0 : ℚ) < (t : ℚ) := by exact_mod_cast htpos
  have hp_pos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp
  have ht_ne : (t : ℚ) ≠ 0 := ne_of_gt ht_pos
  have hp_ne : (p : ℚ) ≠ 0 := ne_of_gt hp_pos
  intro f hf
  let g : Fin t → ZMod p → ℚ := fun j z => f (e (j, z))
  let μj : Fin t → ℚ := fun j => (p : ℚ)⁻¹ * ∑ z : ZMod p, g j z
  let Y : Fin t → (Fin 2 → ZMod p) → ℚ := fun j a => g j (polyEvalZMod a (j.1 : ZMod p)) - μj j
  let Z : (Fin 2 → ZMod p) → ℚ := fun a => ∑ j : Fin t, Y j a
  have hsum_μj : ∑ j : Fin t, μj j = (t : ℚ) * avgVal f := by
    have hsum_g : (∑ j : Fin t, ∑ z : ZMod p, g j z) = ∑ i : Fin (t * p), f i := by
      rw [← Fintype.sum_prod_type']
      exact Fintype.sum_equiv e _ f (fun _ => rfl)
    dsimp only [μj, avgVal]
    rw [← Finset.mul_sum, hsum_g, Fintype.card_fin, Nat.cast_mul]
    field_simp [ht_ne, hp_ne]
  have hZ_eq : ∀ a, Z a = (t : ℚ) * (sampleAvg (poly2WiseSampler hp) f a - avgVal f) := by
    intro a
    dsimp only [Z, Y, sampleAvg, poly2WiseSampler, g]
    rw [Finset.sum_sub_distrib, hsum_μj]
    change (∑ j : Fin t, f (e (j, polyEvalZMod a (j.1 : ZMod p)))) - (t : ℚ) * avgVal f =
      (t : ℚ) * ((t : ℚ)⁻¹ * (∑ j : Fin t, f (e (j, polyEvalZMod a (j.1 : ZMod p)))) - avgVal f)
    field_simp [ht_ne]
  have hmarkov : ((t : ℚ) * θ) ^ 2 *
      probEvent U (fun a => decide (θ ≤ |sampleAvg (poly2WiseSampler hp) f a - avgVal f|)) ≤
      expect U (fun a => (Z a) ^ 2) := by
    have hmk := markov_probEvent U (fun a => (Z a) ^ 2) (fun a => sq_nonneg _)
      (c := ((t : ℚ) * θ) ^ 2)
    refine le_trans ?_ hmk
    refine mul_le_mul_of_nonneg_left (probEvent_mono U fun a ha => ?_) (sq_nonneg _)
    have hle : θ ≤ |sampleAvg (poly2WiseSampler hp) f a - avgVal f| := of_decide_eq_true ha
    refine decide_eq_true ?_
    have habs : (t : ℚ) * θ ≤ |Z a| := by
      rw [hZ_eq a, abs_mul, abs_of_pos ht_pos]
      exact mul_le_mul_of_nonneg_left hle (le_of_lt ht_pos)
    have hsq := pow_le_pow_left₀ (by positivity : (0 : ℚ) ≤ (t : ℚ) * θ) habs 2
    rwa [sq_abs] at hsq
  have hvar_sum : expect U (fun a => (Z a) ^ 2) =
      ∑ j : Fin t, expect U (fun a => (Y j a) ^ 2) := by
    have hexpand : ∀ a, (Z a) ^ 2 = ∑ j₁ : Fin t, ∑ j₂ : Fin t, Y j₁ a * Y j₂ a := fun a => by
      dsimp only [Z]
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j₁ _ => Finset.mul_sum _ _ _
    have hlin : expect U (fun a => (Z a) ^ 2) =
        ∑ j₁ : Fin t, ∑ j₂ : Fin t, expect U (fun a => Y j₁ a * Y j₂ a) := by
      unfold expect
      simp_rw [hexpand, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_comm
    rw [hlin]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    have hinner : ∀ j₂ : Fin t, expect U (fun a => Y j₁ a * Y j₂ a) =
        if j₂ = j₁ then expect U (fun a => (Y j₁ a) ^ 2) else 0 := by
      intro j₂
      by_cases h12 : j₂ = j₁
      · subst h12
        simp [sq]
      · simp only [h12, ↓reduceIte]
        have hF0 : ∑ z : ZMod p, (g j₁ z - μj j₁) = 0 := by
          dsimp only [μj]
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card p,
            nsmul_eq_mul]
          field_simp [hp_ne]
          ring
        exact poly2Wise_cross_expect_zero ht (Ne.symm h12)
          (fun z => g j₁ z - μj j₁) (fun z => g j₂ z - μj j₂) hF0
    simp_rw [hinner, Finset.sum_ite_eq']
    simp
  have hvar_le : expect U (fun a => (Z a) ^ 2) ≤ (t : ℚ) / 4 := by
    rw [hvar_sum]
    calc
      ∑ j : Fin t, expect U (fun a => (Y j a) ^ 2)
          ≤ ∑ _j : Fin t, ((1 : ℚ) / 4) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have h1 := poly2Wise_single_expect (p := p) (j.1 : ZMod p) (fun z => (g j z - μj j) ^ 2)
            rw [show expect U (fun a => (Y j a) ^ 2) =
                (p : ℚ)⁻¹ * ∑ z : ZMod p, (g j z - μj j) ^ 2 from h1]
            exact popoviciu_var_le_quarter (g j) (fun z => hf (e (j, z)))
      _ = (t : ℚ) / 4 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
  have hden_pos : (0 : ℚ) < ((t : ℚ) * θ) ^ 2 := by positivity
  have hdiv : probEvent U (fun a => decide (θ ≤ |sampleAvg (poly2WiseSampler hp) f a - avgVal f|)) ≤
      ((t : ℚ) / 4) / ((t : ℚ) * θ) ^ 2 :=
    (le_div_iff₀' hden_pos).mpr (le_trans hmarkov hvar_le)
  have hrhs : ((t : ℚ) / 4) / ((t : ℚ) * θ) ^ 2 = 1 / (4 * (t : ℚ) * θ ^ 2) := by
    field_simp [ht_ne, ne_of_gt hθ]
  exact hdiv.trans_eq hrhs

/-- One-sided `(θ, 1 / (4 * t * θ ^ 2))`-averaging sampler corollary for `poly2WiseSampler`. -/
theorem poly2WiseSampler_isAvgSampler {t p : Nat} [Fact p.Prime]
    (htpos : 1 ≤ t) (ht : t ≤ p) {θ : ℚ} (hθ : 0 < θ) :
    IsAvgSampler (poly2WiseSampler (t := t) (p := p) (Fact.out : p.Prime).pos)
      θ (1 / (4 * (t : ℚ) * θ ^ 2)) :=
  (poly2WiseSampler_isTwoSidedAvgSampler htpos ht hθ).toIsAvgSampler

/-- Direct pairwise-independent Chebyshev sampler on `ZMod p` (evaluating a random degree-`< 2`
polynomial at `0, 1, ..., t - 1 ∈ ZMod p`). -/
def poly2WiseZModSampler {t p : Nat} (a : Fin 2 → ZMod p) (j : Fin t) : ZMod p :=
  polyEvalZMod a (j.1 : ZMod p)

/-- Two-sided Chebyshev averaging bound `≤ 1 / (4 * t * θ ^ 2)` for `poly2WiseZModSampler`. -/
theorem poly2WiseZModSampler_isTwoSidedAvgSampler {t p : Nat} [Fact p.Prime]
    (htpos : 1 ≤ t) (ht : t ≤ p) {θ : ℚ} (hθ : 0 < θ) :
    IsTwoSidedAvgSampler (poly2WiseZModSampler (t := t) (p := p))
      θ (1 / (4 * (t : ℚ) * θ ^ 2)) := by
  let hp : 0 < p := (Fact.out : p.Prime).pos
  let e := blockIndexEquiv t p hp
  have hbase := poly2WiseSampler_isTwoSidedAvgSampler (t := t) (p := p) htpos ht hθ
  intro f hf
  let fLift : Fin (t * p) → ℚ := fun i => f (e.symm i).2
  have hfLift : ∀ i, 0 ≤ fLift i ∧ fLift i ≤ 1 := fun i => hf (e.symm i).2
  have havg : avgVal fLift = avgVal f := by
    unfold avgVal fLift
    have hsum : ∑ i : Fin (t * p), f (e.symm i).2 = (t : ℚ) * ∑ z : ZMod p, f z := by
      rw [← Fintype.sum_equiv e (fun uz : Fin t × ZMod p => f uz.2) (fun i => f (e.symm i).2)
        (fun uz => by simp [e.symm_apply_apply]), Fintype.sum_prod_type]
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hsum, Fintype.card_fin, ZMod.card p, Nat.cast_mul]
    have ht_ne : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp)
    field_simp [ht_ne, hp_ne]
  have hsamp : ∀ a, sampleAvg (poly2WiseSampler hp) fLift a = sampleAvg poly2WiseZModSampler f a :=
    fun a => by
      unfold sampleAvg poly2WiseSampler poly2WiseZModSampler fLift
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      change f (e.symm (e (j, polyEvalZMod a (j.1 : ZMod p)))).2 = f (polyEvalZMod a (j.1 : ZMod p))
      rw [e.symm_apply_apply]
  have h := hbase fLift hfLift
  simpa [havg, hsamp] using h

/-- **Explicit Construction 2 (`2r`-Wise Polynomial Moment Sampler on `Fin (t * p)`):**
partitions `Fin (t * p)` into `t` bins of prime width `p` and evaluates a uniformly random
degree-`< 2r` polynomial over `ZMod p` across the `t` bins. -/
def polyKWiseSampler {t p r : Nat} (hp : 0 < p) (a : Fin (2 * r) → ZMod p) (j : Fin t) :
    Fin (t * p) :=
  blockIndexEquiv t p hp (j, polyEvalZMod a (j.1 : ZMod p))

/-- `polyKWiseSampler` always selects `t` pairwise distinct coordinates. -/
theorem polyKWiseSampler_distinct {t p r : Nat} (hp : 0 < p) :
    IsDistinctSampler (polyKWiseSampler (t := t) (p := p) (r := r) hp) := by
  intro a j₁ j₂ heq
  have heq' := (blockIndexEquiv t p hp).injective heq
  exact (Prod.mk.inj heq').1

/-- **`2r`-Wise Even-Moment Averaging Bound (`polyKWiseSampler`):**
for prime `p`, `1 ≤ r`, `1 ≤ t ≤ p`, and `0 < θ`, `polyKWiseSampler` is a one-sided
`(θ, ((r : ℚ) ^ 2 / ((t : ℚ) * θ ^ 2)) ^ r)`-averaging sampler on `Fin (t * p)`. -/
theorem polyKWiseSampler_isAvgSampler {t p r : Nat} [Fact p.Prime]
    (hr : 1 ≤ r) (htpos : 1 ≤ t) (ht : t ≤ p) {θ : ℚ} (hθ : 0 < θ) :
    IsAvgSampler (polyKWiseSampler (t := t) (p := p) (r := r) (Fact.out : p.Prime).pos)
      θ (((r : ℚ) ^ 2 / ((t : ℚ) * θ ^ 2)) ^ r) := by
  let hp : 0 < p := (Fact.out : p.Prime).pos
  let e := blockIndexEquiv t p hp
  have ht_pos : (0 : ℚ) < (t : ℚ) := by exact_mod_cast htpos
  have hp_pos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp
  have ht_ne : (t : ℚ) ≠ 0 := ne_of_gt ht_pos
  have hp_ne : (p : ℚ) ≠ 0 := ne_of_gt hp_pos
  intro f hf
  let w : Fin t → ZMod p → ℚ := fun u z => f (e (u, z))
  have hw : ∀ u z, 0 ≤ w u z ∧ w u z ≤ (1 : ℚ) := fun u z => hf (e (u, z))
  have hsum_w : (∑ u : Fin t, ∑ z : ZMod p, w u z) = ∑ i : Fin (t * p), f i := by
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv e _ f (fun _ => rfl)
  have hμ_eq : (p : ℚ)⁻¹ * (∑ u : Fin t, ∑ z : ZMod p, w u z) = (t : ℚ) * avgVal f := by
    rw [hsum_w]
    unfold avgVal
    rw [Fintype.card_fin, Nat.cast_mul]
    field_simp [ht_ne, hp_ne]
  have hmom := kWise_weighted_low_prob_le (p := p) (r := r) (t := t) hr ht htpos w
    (L := 1) (θ := (t : ℚ) * avgVal f - (t : ℚ) * θ) (Δ := θ)
    (by norm_num) hw hθ (by linarith [hμ_eq])
  have hmono :
      probEvent (unifDist (Fin (2 * r) → ZMod p))
        (fun a => decide (sampleAvg (polyKWiseSampler hp) f a < avgVal f - θ)) ≤
      probEvent (unifDist (Fin (2 * r) → ZMod p))
        (fun a => decide (∑ u : Fin t, w u (polyEvalZMod a (u.1 : ZMod p)) ≤
          (t : ℚ) * avgVal f - (t : ℚ) * θ)) := by
    refine probEvent_mono (unifDist (Fin (2 * r) → ZMod p)) fun a ha => ?_
    have hlt : sampleAvg (polyKWiseSampler hp) f a < avgVal f - θ := of_decide_eq_true ha
    refine decide_eq_true ?_
    unfold sampleAvg polyKWiseSampler at hlt
    have hmul := mul_lt_mul_of_pos_left hlt ht_pos
    have hlhs : (t : ℚ) * ((t : ℚ)⁻¹ *
        ∑ j : Fin t, f (e (j, polyEvalZMod a (j.1 : ZMod p)))) =
        ∑ u : Fin t, w u (polyEvalZMod a (u.1 : ZMod p)) := by
      field_simp [ht_ne]; rfl
    linarith
  have hrhs :
      ((t : ℚ) ^ r * (r : ℚ) ^ (2 * r) * (1 : ℚ) ^ (2 * r)) / ((t : ℚ) * θ) ^ (2 * r) =
        ((r : ℚ) ^ 2 / ((t : ℚ) * θ ^ 2)) ^ r := by
    rw [one_pow, mul_one, mul_pow, div_pow, mul_pow]
    have hr2 : ((r : ℚ) ^ 2) ^ r = (r : ℚ) ^ (2 * r) := by rw [← pow_mul, mul_comm]
    have hθ2 : (θ ^ 2) ^ r = θ ^ (2 * r) := by rw [← pow_mul, mul_comm]
    have ht2 : (t : ℚ) ^ (2 * r) = (t : ℚ) ^ r * (t : ℚ) ^ r := by rw [two_mul, pow_add]
    rw [hr2, hθ2, ht2]
    have htr_ne : (t : ℚ) ^ r ≠ 0 := pow_ne_zero r ht_ne
    have hθr_ne : θ ^ (2 * r) ≠ 0 := pow_ne_zero (2 * r) (ne_of_gt hθ)
    field_simp [htr_ne, hθr_ne]
  exact le_trans hmono (hmom.trans_eq hrhs)

/-- Two-sided `2r`-wise polynomial moment averaging bound `≤ 2 * ((r ^ 2 / (t * θ ^ 2)) ^ r)` via
the lower-tail bound applied to both `f` and `1 - f`. -/
theorem polyKWiseSampler_isTwoSidedAvgSampler {t p r : Nat} [Fact p.Prime]
    (hr : 1 ≤ r) (htpos : 1 ≤ t) (ht : t ≤ p) {θ : ℚ} (hθ : 0 < θ) :
    IsTwoSidedAvgSampler (polyKWiseSampler (t := t) (p := p) (r := r) (Fact.out : p.Prime).pos)
      θ (2 * ((r : ℚ) ^ 2 / ((t : ℚ) * θ ^ 2)) ^ r) := by
  let hp : 0 < p := (Fact.out : p.Prime).pos
  let e := blockIndexEquiv t p hp
  let U := unifDist (Fin (2 * r) → ZMod p)
  have ht_pos : (0 : ℚ) < (t : ℚ) := by exact_mod_cast htpos
  have hp_pos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp
  have ht_ne : (t : ℚ) ≠ 0 := ne_of_gt ht_pos
  have hp_ne : (p : ℚ) ≠ 0 := ne_of_gt hp_pos
  have hlow_le : ∀ g : Fin (t * p) → ℚ, (∀ i, 0 ≤ g i ∧ g i ≤ 1) →
      probEvent U (fun a => decide (sampleAvg (polyKWiseSampler hp) g a ≤ avgVal g - θ)) ≤
        ((r : ℚ) ^ 2 / ((t : ℚ) * θ ^ 2)) ^ r := by
    intro g hg
    let w : Fin t → ZMod p → ℚ := fun u z => g (e (u, z))
    have hw : ∀ u z, 0 ≤ w u z ∧ w u z ≤ (1 : ℚ) := fun u z => hg (e (u, z))
    have hsum_w : (∑ u : Fin t, ∑ z : ZMod p, w u z) = ∑ i : Fin (t * p), g i := by
      rw [← Fintype.sum_prod_type']
      exact Fintype.sum_equiv e _ g (fun _ => rfl)
    have hμ_eq : (p : ℚ)⁻¹ * (∑ u : Fin t, ∑ z : ZMod p, w u z) = (t : ℚ) * avgVal g := by
      rw [hsum_w]
      unfold avgVal
      rw [Fintype.card_fin, Nat.cast_mul]
      field_simp [ht_ne, hp_ne]
    have hmom := kWise_weighted_low_prob_le (p := p) (r := r) (t := t) hr ht htpos w
      (L := 1) (θ := (t : ℚ) * avgVal g - (t : ℚ) * θ) (Δ := θ)
      (by norm_num) hw hθ (by linarith [hμ_eq])
    have hmono :
        probEvent U (fun a => decide (sampleAvg (polyKWiseSampler hp) g a ≤ avgVal g - θ)) ≤
        probEvent U (fun a => decide (∑ u : Fin t, w u (polyEvalZMod a (u.1 : ZMod p)) ≤
          (t : ℚ) * avgVal g - (t : ℚ) * θ)) := by
      refine probEvent_mono U fun a ha => ?_
      have hle : sampleAvg (polyKWiseSampler hp) g a ≤ avgVal g - θ := of_decide_eq_true ha
      refine decide_eq_true ?_
      unfold sampleAvg polyKWiseSampler at hle
      have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt ht_pos)
      have hlhs : (t : ℚ) * ((t : ℚ)⁻¹ *
          ∑ j : Fin t, g (e (j, polyEvalZMod a (j.1 : ZMod p)))) =
          ∑ u : Fin t, w u (polyEvalZMod a (u.1 : ZMod p)) := by
        field_simp [ht_ne]; rfl
      linarith
    have hrhs :
        ((t : ℚ) ^ r * (r : ℚ) ^ (2 * r) * (1 : ℚ) ^ (2 * r)) / ((t : ℚ) * θ) ^ (2 * r) =
          ((r : ℚ) ^ 2 / ((t : ℚ) * θ ^ 2)) ^ r := by
      rw [one_pow, mul_one, mul_pow, div_pow, mul_pow]
      have hr2 : ((r : ℚ) ^ 2) ^ r = (r : ℚ) ^ (2 * r) := by rw [← pow_mul, mul_comm]
      have hθ2 : (θ ^ 2) ^ r = θ ^ (2 * r) := by rw [← pow_mul, mul_comm]
      have ht2 : (t : ℚ) ^ (2 * r) = (t : ℚ) ^ r * (t : ℚ) ^ r := by rw [two_mul, pow_add]
      rw [hr2, hθ2, ht2]
      have htr_ne : (t : ℚ) ^ r ≠ 0 := pow_ne_zero r ht_ne
      have hθr_ne : θ ^ (2 * r) ≠ 0 := pow_ne_zero (2 * r) (ne_of_gt hθ)
      field_simp [htr_ne, hθr_ne]
    exact le_trans hmono (hmom.trans_eq hrhs)
  intro f hf
  have hcomp : ∀ i, 0 ≤ (1 - f i) ∧ (1 - f i) ≤ 1 := fun i =>
    ⟨by linarith [(hf i).2], by linarith [(hf i).1]⟩
  have h1 := hlow_le f hf
  have h2 := hlow_le (fun i => 1 - f i) hcomp
  have hunion :
      probEvent U (fun a => decide (θ ≤ |sampleAvg (polyKWiseSampler hp) f a - avgVal f|)) ≤
        probEvent U (fun a => decide (sampleAvg (polyKWiseSampler hp) f a ≤ avgVal f - θ)) +
        probEvent U (fun a => decide (sampleAvg (polyKWiseSampler hp) (fun i => 1 - f i) a ≤
          avgVal (fun i => 1 - f i) - θ)) := by
    unfold probEvent
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    by_cases habs : θ ≤ |sampleAvg (polyKWiseSampler hp) f a - avgVal f|
    · simp only [decide_eq_true habs, ↓reduceIte]
      rcases le_abs.mp habs with hpos | hneg
      · have h2t : sampleAvg (polyKWiseSampler hp) (fun i => 1 - f i) a ≤
            avgVal (fun i => 1 - f i) - θ := by
          have hne_tp : Nonempty (Fin (t * p)) := ⟨⟨0, Nat.mul_pos htpos hp⟩⟩
          rw [sampleAvg_one_sub htpos, @avgVal_one_sub _ _ hne_tp]
          linarith
        simp only [decide_eq_true h2t, ↓reduceIte]
        split_ifs <;> linarith [U.nonneg a]
      · have h1t : sampleAvg (polyKWiseSampler hp) f a ≤ avgVal f - θ := by linarith
        simp only [decide_eq_true h1t, ↓reduceIte]
        split_ifs <;> linarith [U.nonneg a]
    · simp only [decide_eq_false habs, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> linarith [U.nonneg a]
  linarith

end ExplicitSamplers

/-! ## Section 4: Basic Sampler–Extractor Equivalence -/

section SamplerExtractorEquivalence

/-- Flat uniform distribution on a nonempty `Finset α` `B`. -/
def flatDist {α : Type} [Fintype α] [DecidableEq α] (B : Finset α) (hB : B.Nonempty) : Dist α where
  p x := if x ∈ B then (B.card : ℚ)⁻¹ else 0
  nonneg x := by split_ifs <;> positivity
  sum_one := by
    have hcard_ne : (B.card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hB).ne'
    rw [← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun x => x ∈ B) = B := by ext x; simp
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_ne]

/-- A flat distribution on `B : Finset α` with `2 ^ k ≤ B.card` has `HasMinEntropy ... k`. -/
theorem flatDist_hasMinEntropy {α : Type} [Fintype α] [DecidableEq α]
    (B : Finset α) (hB : B.Nonempty) {k : Nat} (hk : 2 ^ k ≤ B.card) :
    HasMinEntropy (flatDist B hB) k := by
  intro x
  dsimp only [flatDist]
  split_ifs
  · have h2k_pos : (0 : ℚ) < (2 : ℚ) ^ k := by positivity
    have hle : (2 : ℚ) ^ k ≤ (B.card : ℚ) := by exact_mod_cast hk
    rw [one_div]
    exact inv_anti₀ h2k_pos hle
  · positivity

/-- Expectation of `f : β → ℚ` under `extOutDist Ext D` equals the `D`-expectation of the
empirical sample average `sampleAvg (fun x j => Ext j x) f`. -/
theorem expect_extOutDist_eq_sampleAvg {t : Nat} [NeZero t] {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq β] (Ext : Fin t → α → β) (D : Dist α) (f : β → ℚ) :
    expect (extOutDist Ext D) f = expect D (sampleAvg (fun x j => Ext j x) f) := by
  unfold extOutDist
  rw [expect_mapDist]
  unfold expect prodDist sampleAvg
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hrw : ∀ j : Fin t, (unifDist (Fin t)).p j * D.p x * f (Ext j x) =
      D.p x * ((t : ℚ)⁻¹ * f (Ext j x)) := fun j => by
    simp only [unifDist_apply, Fintype.card_fin]
    ring
  simp_rw [hrw, ← Finset.mul_sum]

/-- **Sampler–Extractor Equivalence (Forward Direction, Zuckerman 1997 / Vadhan 2004):**
every `(k, ε)`-extractor `Ext : Fin t → α → β` induces a `(ε, 2 ^ k / |α|)`-averaging sampler
`Samp x j := Ext j x`. -/
theorem extractor_to_avgSampler {t k : Nat} [NeZero t] {α β : Type} [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] [DecidableEq α] [DecidableEq β]
    (Ext : Fin t → α → β) {ε : ℚ} (hExt : IsExtractor Ext k ε) :
    IsAvgSampler (fun x j => Ext j x) ε ((2 : ℚ) ^ k / (Fintype.card α : ℚ)) := by
  let Samp : α → Fin t → β := fun x j => Ext j x
  intro f hf
  let B : Finset α := Finset.univ.filter (fun x => sampleAvg Samp f x < avgVal f - ε)
  have hB_lt : B.card < 2 ^ k := by
    by_contra hge
    have hle : 2 ^ k ≤ B.card := Nat.le_of_not_lt hge
    have hBne : B.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (Nat.two_pow_pos k) hle)
    let DB := flatDist B hBne
    have hmin : HasMinEntropy DB k := flatDist_hasMinEntropy B hBne hle
    have htv := hExt DB hmin
    have habs := abs_expect_sub_le_tvDist (extOutDist Ext DB) (unifDist β) f
      (fun y => (hf y).1) (fun y => (hf y).2)
    have hge_exp : avgVal f - ε ≤ expect (extOutDist Ext DB) f := by
      rw [← avgVal_eq_expect] at habs
      have hlow := (abs_le.mp habs).1
      linarith
    have hlt_exp : expect (extOutDist Ext DB) f < avgVal f - ε := by
      rw [expect_extOutDist_eq_sampleAvg Ext DB f]
      unfold expect DB flatDist
      have hcard_pos : (0 : ℚ) < (B.card : ℚ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hBne)
      have hcard_ne : (B.card : ℚ) ≠ 0 := ne_of_gt hcard_pos
      have hrewrite :
          (∑ x : α, (if x ∈ B then (B.card : ℚ)⁻¹ else 0) * sampleAvg Samp f x) =
            (B.card : ℚ)⁻¹ * ∑ x ∈ B, sampleAvg Samp f x := by
        have hstep : ∀ x : α,
            (if x ∈ B then (B.card : ℚ)⁻¹ else 0) * sampleAvg Samp f x =
              if x ∈ B then (B.card : ℚ)⁻¹ * sampleAvg Samp f x else 0 := fun x => by
          split_ifs <;> ring
        simp_rw [hstep]
        rw [← Finset.sum_filter, Finset.mul_sum]
        have hfilt : Finset.univ.filter (fun x => x ∈ B) = B := by ext x; simp
        rw [hfilt]
      rw [hrewrite]
      have hsum_lt : ∑ x ∈ B, sampleAvg Samp f x < ∑ _x ∈ B, (avgVal f - ε) :=
        Finset.sum_lt_sum_of_nonempty hBne fun x hx => (Finset.mem_filter.mp hx).2
      have hconst : ∑ _x ∈ B, (avgVal f - ε) = (B.card : ℚ) * (avgVal f - ε) := by
        simp [Finset.sum_const, nsmul_eq_mul]
        ring
      rw [hconst] at hsum_lt
      calc
        (B.card : ℚ)⁻¹ * ∑ x ∈ B, sampleAvg Samp f x
            < (B.card : ℚ)⁻¹ * ((B.card : ℚ) * (avgVal f - ε)) :=
              mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hcard_pos)
        _ = avgVal f - ε := by field_simp [hcard_ne]
    linarith
  have hprob : probEvent (unifDist α) (fun x => decide (sampleAvg Samp f x < avgVal f - ε)) =
      (B.card : ℚ) / (Fintype.card α : ℚ) := by
    unfold probEvent
    have hrw : (∑ x : α, if decide (sampleAvg Samp f x < avgVal f - ε) = true then
        (unifDist α).p x else 0) =
        ∑ _x ∈ B, (Fintype.card α : ℚ)⁻¹ := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun x _ => rfl
      ext x
      simp [B]
    rw [hrw, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  rw [hprob]
  have hNpos : (0 : ℚ) < (Fintype.card α : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  have hBle : (B.card : ℚ) ≤ (2 : ℚ) ^ k := by exact_mod_cast Nat.le_of_lt hB_lt
  exact div_le_div_of_nonneg_right hBle (le_of_lt hNpos)

/-- Two-sided strict-deviation corollary of `extractor_to_avgSampler`:
every `(k, ε)`-extractor induces a sampler whose empirical average deviates by strictly more than
`ε` with probability at most `2 * 2 ^ k / |α|`. -/
theorem extractor_to_twoSidedAvgSampler {t k : Nat} [NeZero t] {α β : Type} [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] [DecidableEq α] [DecidableEq β]
    (Ext : Fin t → α → β) {ε : ℚ} (hExt : IsExtractor Ext k ε) :
    ∀ f : β → ℚ, (∀ y : β, 0 ≤ f y ∧ f y ≤ 1) →
      probEvent (unifDist α) (fun x => decide (ε < |sampleAvg (fun x j => Ext j x) f x - avgVal f|)) ≤
        2 * ((2 : ℚ) ^ k / (Fintype.card α : ℚ)) := by
  let Samp : α → Fin t → β := fun x j => Ext j x
  have h1 := extractor_to_avgSampler Ext hExt
  have ht : 1 ≤ t := Nat.succ_le_of_lt (NeZero.pos t)
  intro f hf
  have hlow := h1 f hf
  have hhigh := h1.prob_upper_le ht f hf
  have hunion :
      probEvent (unifDist α) (fun x => decide (ε < |sampleAvg Samp f x - avgVal f|)) ≤
        probEvent (unifDist α) (fun x => decide (sampleAvg Samp f x < avgVal f - ε)) +
        probEvent (unifDist α) (fun x => decide (avgVal f + ε < sampleAvg Samp f x)) := by
    unfold probEvent
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases habs : ε < |sampleAvg Samp f x - avgVal f|
    · simp only [decide_eq_true habs, ↓reduceIte]
      rcases lt_abs.mp habs with hpos | hneg
      · have hgt : avgVal f + ε < sampleAvg Samp f x := by linarith
        simp only [decide_eq_true hgt, ↓reduceIte]
        split_ifs <;> linarith [(unifDist α).nonneg x]
      · have hlt : sampleAvg Samp f x < avgVal f - ε := by linarith
        simp only [decide_eq_true hlt, ↓reduceIte]
        split_ifs <;> linarith [(unifDist α).nonneg x]
    · simp only [decide_eq_false habs, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> linarith [(unifDist α).nonneg x]
  linarith

/-- **Sampler–Extractor Equivalence (Converse Direction, Zuckerman 1997 / Vadhan 2004):**
every `(θ, γ)`-averaging sampler `Samp : α → Fin t → β` (with `0 ≤ θ`) induces a
`(k, θ + (|α| / 2 ^ k) * γ)`-extractor `Ext j x := Samp x j`. -/
theorem avgSampler_to_extractor {t k : Nat} [NeZero t] {α β : Type} [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] [DecidableEq β]
    (Samp : α → Fin t → β) {θ γ : ℚ} (hθ : 0 ≤ θ)
    (hSamp : IsAvgSampler Samp θ γ) :
    IsExtractor (fun j x => Samp x j) k (θ + ((Fintype.card α : ℚ) / (2 : ℚ) ^ k) * γ) := by
  let Ext : Fin t → α → β := fun j x => Samp x j
  intro D hmin
  let T : β → Bool := fun y => decide ((extOutDist Ext D).p y ≤ (unifDist β).p y)
  have htv_eq : tvDist (extOutDist Ext D) (unifDist β) =
      probEvent (unifDist β) T - probEvent (extOutDist Ext D) T := by
    rw [tvDist_symm]
    exact (tvDist_achieved (unifDist β) (extOutDist Ext D)).symm
  let f : β → ℚ := fun y => if T y = true then 1 else 0
  have hf : ∀ y : β, 0 ≤ f y ∧ f y ≤ 1 := fun y => by
    dsimp only [f]; split_ifs <;> norm_num
  have havg_T : avgVal f = probEvent (unifDist β) T := by
    rw [avgVal_eq_expect]
    unfold expect probEvent f
    refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
  have hout_T : expect (extOutDist Ext D) f = probEvent (extOutDist Ext D) T := by
    unfold expect probEvent f
    refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
  have hsample_ge0 : ∀ x : α, 0 ≤ sampleAvg Samp f x := fun x => by
    unfold sampleAvg
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg t))
      (Finset.sum_nonneg fun j _ => (hf (Samp x j)).1)
  have havg_le1 : avgVal f ≤ 1 := by
    rw [havg_T]; exact probEvent_le_one _ _
  have hNpos : (0 : ℚ) < (Fintype.card α : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  have hNne : (Fintype.card α : ℚ) ≠ 0 := ne_of_gt hNpos
  have h2k_pos : (0 : ℚ) < (2 : ℚ) ^ k := by positivity
  have hbad_prob := hSamp f hf
  rw [htv_eq, ← havg_T, ← hout_T, expect_extOutDist_eq_sampleAvg Ext D f]
  have hdiff : avgVal f - expect D (sampleAvg Samp f) =
      ∑ x : α, D.p x * (avgVal f - sampleAvg Samp f x) := by
    unfold expect
    have h1 : avgVal f = ∑ x : α, D.p x * avgVal f := by
      rw [← Finset.sum_mul, D.sum_one, one_mul]
    nth_rw 1 [h1]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [hdiff]
  calc
    ∑ x : α, D.p x * (avgVal f - sampleAvg Samp f x)
        ≤ ∑ x : α, (D.p x * θ +
            (if decide (sampleAvg Samp f x < avgVal f - θ) = true then D.p x else 0)) := by
          refine Finset.sum_le_sum fun x _ => ?_
          by_cases hbad : sampleAvg Samp f x < avgVal f - θ
          · simp only [decide_eq_true hbad, ↓reduceIte]
            have hle1 : avgVal f - sampleAvg Samp f x ≤ 1 := by linarith [hsample_ge0 x]
            have h0 : 0 ≤ D.p x := D.nonneg x
            nlinarith
          · simp only [decide_eq_false hbad, Bool.false_eq_true, ↓reduceIte, add_zero]
            have hle : avgVal f - sampleAvg Samp f x ≤ θ := by linarith [not_lt.mp hbad]
            exact mul_le_mul_of_nonneg_left hle (D.nonneg x)
    _ = θ + ∑ x : α, (if decide (sampleAvg Samp f x < avgVal f - θ) = true then D.p x else 0) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, D.sum_one, one_mul]
    _ ≤ θ + ((Fintype.card α : ℚ) / (2 : ℚ) ^ k) *
          probEvent (unifDist α) (fun x => decide (sampleAvg Samp f x < avgVal f - θ)) := by
          refine add_le_add le_rfl ?_
          unfold probEvent
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun x _ => ?_
          split_ifs
          · have hx : D.p x ≤ 1 / (2 : ℚ) ^ k := hmin x
            have hrw : ((Fintype.card α : ℚ) / (2 : ℚ) ^ k) * (unifDist α).p x = 1 / (2 : ℚ) ^ k := by
              simp only [unifDist_apply]
              field_simp [hNne, ne_of_gt h2k_pos]
            rw [hrw]
            exact hx
          · simp
    _ ≤ θ + ((Fintype.card α : ℚ) / (2 : ℚ) ^ k) * γ :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hbad_prob (by positivity))

end SamplerExtractorEquivalence

end PNP.Vadhan04AveragingSamplerCore
