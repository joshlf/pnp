/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.FejerRealLineL1FourierCore

/-!
# Landau '67 Multi-Band Necessary Sampling & Interpolation Density (`D⁻(Λ) ≥ |S|`, `D⁺(Λ) ≤ |S|`)

This module formalizes H. J. Landau's multi-band necessary density theorems for stable sampling
and stable interpolation in Paley–Wiener spaces `PW_S` over arbitrary finite unions of disjoint
frequency bands `S = ⋃_{j=1}^m [a_j, b_j]` (*Necessary density conditions for sampling and
interpolation of certain entire functions*, *Acta Math.* **117** (1967), 37–52,
`doi:10.1007/BF02395039`), together with exact Beurling-density calculations and concrete
multi-band sub-Nyquist witnesses.

## Main Results

1. **Multi-Band Spectra & Beurling Densities (`Section 1`):**
   - Defines `Band`, `bandSet B = ⋃ b ∈ B, Icc b.lo b.hi`, `bandMeasure B`, pairwise
     disjointness `BandsDisjoint B`, `ε`-thickening `thickenBands`, uniform separation
     `IsSeparated Λ δ`, interval counting `countIn Λ x r`, lower/upper Beurling densities
     `lowerBeurlingDensity Λ` (`D⁻(Λ)`) and `upperBeurlingDensity Λ` (`D⁺(Λ)`), buffer-shift
     asymptotics, and exact densities for lattices `α ℤ`.
2. **Multi-Band Paley–Wiener Space `PW_S`, Reproducing Kernel, & Plancherel (`Section 2`):**
   - Represents `PW_S` unitarily via `PWSpec S := Lp ℂ 2 (volume.restrict S)` with reproducing
     evaluation `pwEval S F t = ⟪expAtom S hS t, F⟫_ℂ` (`‖expAtom S hS t‖² = |S|`), proves the
     `L¹ ∩ L²` Plancherel agreement `coeFn_fourier_toLp_ae_eq`, and establishes exact Parseval
     norm preservation `∫ t, ‖pwEval S F t‖² = ‖F‖²`.
3. **Time-Frequency Concentration Form, Plancherel Defect, & `O_S(1 + log r)` Bound (`Section 3`):**
   - Defines the interval concentration form `concEnergy a r S F = ∫_{[a,a+r]} |pwEval S F|²` and
     out-of-band Plancherel defect `tailDefect a r S F = ∫_{Sᶜ} |𝓕(1_I · pwEval S F)|²`.
   - Proves the algebraic unit-vector inequality `Q (1 - Q) ≤ D` via Cauchy–Schwarz + Plancherel,
     the Bessel/Parseval trace bounds over finite orthonormal sets and orthogonal complements
     (`HilbertBasis`), and the logarithmic multi-band boundary integral bound
     `∫_{Sᶜ} ∫_S |K_I(η - ξ)|² ≤ C_B (1 + log r)` for EVERY `m`-band union `S = ⋃_j [a_j, b_j]`.
4. **Landau '67 Multi-Band Necessary Density Theorems & Sub-Nyquist Witness (`Section 4`):**
   - Proves the `Fejér`/de la Vallée Poussin band-reproducing Bessel and local tail bounds for
     uniformly separated sets `Λ`.
   - **`landau67_multiband_sampling_density`:** stable sampling on `PW_S` implies `|S| ≤ D⁻(Λ)`.
   - **`landau67_multiband_interpolation_density`:** stable interpolation (uniform-norm
     biorthogonal Lagrange functions) on `PW_S` implies `D⁺(Λ) ≤ |S|`.
   - **`landau67_multiband_riesz_density_eq`:** simultaneous sampling and interpolation forces
     exact critical density `D⁻(Λ) = D⁺(Λ) = |S|`.
   - **`witness_multiband_subnyquist_density`:** concrete 2-band bandpass spectrum
     `S = [-2, -1] ∪ [1, 2]` (`|S| = 2 < 4 = diam(S)`) separating multi-band Landau density from
     single-interval Nyquist/Beurling density.

## Prior-Art Credit & Deductions

- Strictly credits and deducts single-interval and exponential-completeness prior art:
  - `https://github.com/facebookresearch/atlas-lean`
    (`42536a26a6760a69ccd3c33ca720c444557c434a`,
    `MathlibExt/Analysis/Fourier/NyquistShannonL2.lean#L540`, single-interval Whittaker–Shannon
    cardinal series only),
  - `https://github.com/google-deepmind/formal-papers`
    (`c28811be418dce558b225fd513bc3756df808472`,
    `PaperLib/Analysis/Fourier/BeurlingSampling/SamplingTheorem.lean#L1408` and
    `PaperLib/Analysis/Fourier/BeurlingSampling/SubnyquistWindow.lean#L565`, single-interval
    Beurling '66 `PW_B` sampling only),
  - `https://github.com/google-deepmind/formal-papers`
    (`c28811be418dce558b225fd513bc3756df808472`,
    `PaperLib/Analysis/Fourier/LandauExponentials.lean#L876`, Landau '64 sparse exponential
    completeness on `Ω_{h, K}` without `L²` multi-band sampling/interpolation density inequalities).
-/

set_option autoImplicit false

open Filter MeasureTheory Set Topology
open scoped ComplexInnerProductSpace ENNReal FourierTransform NNReal SchwartzMap
local notation "⟪" x ", " y "⟫_ℂ" => @inner ℂ _ _ x y

noncomputable section

namespace PNP.LandauMultiBandSamplingDensityCore

/-! ## Section 1: Multi-Band Frequency Spectra & Uniform Beurling Densities -/

section MultiBandAndDensity

/-- A closed bounded frequency band `[lo, hi]` with ordering invariant `lo ≤ hi`. -/
structure Band where
  lo : ℝ
  hi : ℝ
  hle : lo ≤ hi

/-- The frequency support set `⋃ b ∈ B, [b.lo, b.hi]` of a finite multi-band list `B`. -/
def bandSet (B : List Band) : Set ℝ := ⋃ b ∈ B, Icc b.lo b.hi

/-- Total Lebesgue bandwidth `∑ b ∈ B, (b.hi - b.lo)` of a finite multi-band list `B`. -/
def bandMeasure (B : List Band) : ℝ := (B.map fun b => b.hi - b.lo).sum

/-- Pairwise disjointness of the closed bands in `B`. -/
def BandsDisjoint (B : List Band) : Prop := B.Pairwise fun b₁ b₂ => Disjoint (Icc b₁.lo b₁.hi) (Icc b₂.lo b₂.hi)

/-- `bandMeasure B ≥ 0` for every multi-band specification `B`. -/
theorem bandMeasure_nonneg (B : List Band) : 0 ≤ bandMeasure B := by
  induction B with
  | nil => simp [bandMeasure]
  | cons b bs ih =>
    simp only [bandMeasure, List.map_cons, List.sum_cons] at ih ⊢; linarith [b.hle]

/-- `bandSet B` is Lebesgue measurable. -/
theorem measurableSet_bandSet (B : List Band) : MeasurableSet (bandSet B) := by
  induction B with
  | nil => simp [bandSet]
  | cons b bs ih =>
    have hsplit : bandSet (b :: bs) = Icc b.lo b.hi ∪ bandSet bs := by
      ext ξ; simp only [bandSet, List.mem_cons, Set.mem_iUnion, Set.mem_union, exists_prop]; constructor
      · rintro ⟨c, rfl | hc, hξ⟩
        · exact Or.inl hξ
        · exact Or.inr ⟨c, hc, hξ⟩
      · rintro (hξ | ⟨c, hc, hξ⟩)
        · exact ⟨b, Or.inl rfl, hξ⟩
        · exact ⟨c, Or.inr hc, hξ⟩
    rw [hsplit]; exact measurableSet_Icc.union ih

/-- Every finite multi-band union `bandSet B` is contained in some symmetric box `[-M, M]` (`M > 0`). -/
theorem exists_box_bandSet (B : List Band) : ∃ M : ℝ, 0 < M ∧ bandSet B ⊆ Icc (-M) M := by
  induction B with
  | nil => exact ⟨1, zero_lt_one, by simp [bandSet]⟩
  | cons b bs ih =>
    obtain ⟨M, hM_pos, hM⟩ := ih
    refine ⟨max M (max |b.lo| |b.hi|), lt_of_lt_of_le hM_pos (le_max_left _ _), ?_⟩
    intro ξ hξ; simp only [bandSet, List.mem_cons, Set.mem_iUnion, exists_prop] at hξ
    rcases hξ with ⟨c, rfl | hcb, hξc⟩
    · have hlo : -max M (max |c.lo| |c.hi|) ≤ c.lo := by
        have := neg_le_abs c.lo
        have := le_max_left |c.lo| |c.hi|
        have := le_max_right M (max |c.lo| |c.hi|)
        linarith
      have hhi : c.hi ≤ max M (max |c.lo| |c.hi|) :=
        le_trans (le_abs_self c.hi) (le_trans (le_max_right _ _) (le_max_right _ _))
      exact ⟨le_trans hlo hξc.1, le_trans hξc.2 hhi⟩
    · have hmem : ξ ∈ bandSet bs := Set.mem_biUnion hcb hξc
      have hbox := hM hmem
      have hle : M ≤ max M (max |b.lo| |b.hi|) := le_max_left _ _
      exact ⟨by linarith [hbox.1], by linarith [hbox.2]⟩

/-- Every finite multi-band union `bandSet B` has finite Lebesgue measure. -/
theorem volume_bandSet_lt_top (B : List Band) : volume (bandSet B) < ∞ := by
  obtain ⟨M, _, hM⟩ := exists_box_bandSet B
  exact lt_of_le_of_lt (measure_mono hM) (by simp)

/-- Exact Lebesgue measure of a pairwise-disjoint multi-band union equals `bandMeasure B`. -/
theorem volume_bandSet_eq (B : List Band) (hdisj : BandsDisjoint B) :
    volume (bandSet B) = ENNReal.ofReal (bandMeasure B) := by
  induction B with
  | nil => simp [bandSet, bandMeasure]
  | cons b bs ih =>
    rw [BandsDisjoint, List.pairwise_cons] at hdisj
    have hsplit : bandSet (b :: bs) = Icc b.lo b.hi ∪ bandSet bs := by
      ext ξ; simp only [bandSet, List.mem_cons, Set.mem_iUnion, Set.mem_union, exists_prop]; constructor
      · rintro ⟨c, rfl | hc, hξ⟩
        · exact Or.inl hξ
        · exact Or.inr ⟨c, hc, hξ⟩
      · rintro (hξ | ⟨c, hc, hξ⟩)
        · exact ⟨b, Or.inl rfl, hξ⟩
        · exact ⟨c, Or.inr hc, hξ⟩
    have hdisj_union : Disjoint (Icc b.lo b.hi) (bandSet bs) := by
      rw [Set.disjoint_left]; intro ξ h1 h2; simp only [bandSet, Set.mem_iUnion, exists_prop] at h2
      rcases h2 with ⟨c, hc, hξc⟩
      exact Set.disjoint_left.mp (hdisj.1 c hc) h1 hξc
    rw [hsplit, measure_union hdisj_union (measurableSet_bandSet bs), Real.volume_Icc,
      ih hdisj.2, ← ENNReal.ofReal_add (sub_nonneg.mpr b.hle) (bandMeasure_nonneg bs)]
    simp [bandMeasure]

/-- Real-valued Lebesgue measure `(volume (bandSet B)).toReal = bandMeasure B`. -/
theorem volume_bandSet_toReal (B : List Band) (hdisj : BandsDisjoint B) :
    (volume (bandSet B)).toReal = bandMeasure B := by
  rw [volume_bandSet_eq B hdisj, ENNReal.toReal_ofReal (bandMeasure_nonneg B)]

/-- `ε`-thickening of a multi-band list `B`, enlarging each band `[lo, hi]` to `[lo - ε, hi + ε]`. -/
def thickenBands (B : List Band) (ε : ℝ) (hε : 0 ≤ ε) : List Band :=
  B.map fun b => ⟨b.lo - ε, b.hi + ε, by linarith [b.hle]⟩

/-- Measure upper bound for the `ε`-thickening of `B`:
`(volume (bandSet (thickenBands B ε hε))).toReal ≤ bandMeasure B + 2 * B.length * ε`. -/
theorem volume_thickenBands_le (B : List Band) {ε : ℝ} (hε : 0 ≤ ε) :
    (volume (bandSet (thickenBands B ε hε))).toReal ≤ bandMeasure B + 2 * (B.length : ℝ) * ε := by
  have hle_enn : volume (bandSet (thickenBands B ε hε)) ≤
      ENNReal.ofReal (bandMeasure B + 2 * (B.length : ℝ) * ε) := by
    induction B with
    | nil => simp [thickenBands, bandSet, bandMeasure]
    | cons b bs ih =>
      have hsplit : bandSet (thickenBands (b :: bs) ε hε) =
          Icc (b.lo - ε) (b.hi + ε) ∪ bandSet (thickenBands bs ε hε) := by
        ext ξ
        simp only [thickenBands, bandSet, List.map_cons, List.mem_cons, Set.mem_iUnion,
          Set.mem_union, exists_prop]
        constructor
        · rintro ⟨c, rfl | hc, hξ⟩
          · exact Or.inl hξ
          · exact Or.inr ⟨c, hc, hξ⟩
        · rintro (hξ | ⟨c, hc, hξ⟩)
          · exact ⟨⟨b.lo - ε, b.hi + ε, by linarith [b.hle]⟩, Or.inl rfl, hξ⟩
          · exact ⟨c, Or.inr hc, hξ⟩
      rw [hsplit]
      calc
        volume (Icc (b.lo - ε) (b.hi + ε) ∪ bandSet (thickenBands bs ε hε))
          ≤ volume (Icc (b.lo - ε) (b.hi + ε)) + volume (bandSet (thickenBands bs ε hε)) := measure_union_le _ _
        _ ≤ ENNReal.ofReal ((b.hi + ε) - (b.lo - ε)) + ENNReal.ofReal (bandMeasure bs + 2 * (bs.length : ℝ) * ε) := by
            rw [Real.volume_Icc]; exact add_le_add le_rfl ih
        _ = ENNReal.ofReal (bandMeasure (b :: bs) + 2 * ((b :: bs).length : ℝ) * ε) := by
            rw [← ENNReal.ofReal_add (by linarith [b.hle])
              (add_nonneg (bandMeasure_nonneg bs) (by positivity))]
            congr 1
            simp only [bandMeasure, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
              Nat.cast_one]
            ring
  have hnn : 0 ≤ bandMeasure B + 2 * (B.length : ℝ) * ε := add_nonneg (bandMeasure_nonneg B) (by positivity)
  rw [← ENNReal.toReal_ofReal hnn]; exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn

/-- If `ξ ∈ bandSet B` and `|η| ≤ ε`, then `ξ + η ∈ bandSet (thickenBands B ε hε)`. -/
theorem add_mem_thickenBands {B : List Band} {ε : ℝ} (hε : 0 ≤ ε)
    {ξ η : ℝ} (hξ : ξ ∈ bandSet B) (hη : |η| ≤ ε) :
    ξ + η ∈ bandSet (thickenBands B ε hε) := by
  simp only [bandSet, Set.mem_iUnion, exists_prop] at hξ ⊢
  rcases hξ with ⟨b, hb, hξb⟩
  rw [abs_le] at hη
  refine ⟨⟨b.lo - ε, b.hi + ε, by linarith [b.hle]⟩, ?_, ⟨by linarith [hξb.1], by linarith [hξb.2]⟩⟩
  exact List.mem_map.mpr ⟨b, hb, rfl⟩

/-- Uniform separation predicate: distinct points of `Λ ⊆ ℝ` are at distance at least `δ > 0`. -/
def IsSeparated (Λ : Set ℝ) (δ : ℝ) : Prop := 0 < δ ∧ ∀ x ∈ Λ, ∀ y ∈ Λ, x ≠ y → δ ≤ |x - y|

/-- Every bounded closed interval `[a, b]` meets a `δ`-separated set `Λ` in a finite set of
cardinality at most `⌊(b - a) / δ⌋₊ + 1`. -/
theorem finite_and_ncard_le_of_separated {Λ : Set ℝ} {δ : ℝ} (hΛ : IsSeparated Λ δ)
    {a b : ℝ} (_hab : a ≤ b) :
    (Λ ∩ Icc a b).Finite ∧ (Λ ∩ Icc a b).ncard ≤ Nat.floor ((b - a) / δ) + 1 := by
  let N : ℕ := Nat.floor ((b - a) / δ) + 1
  let f : ↑(Λ ∩ Icc a b) → Fin N := fun p =>
    ⟨Nat.floor ((p.1 - a) / δ), by
      have hle : (p.1 - a) / δ ≤ (b - a) / δ := div_le_div_of_nonneg_right (by linarith [p.2.2.2]) hΛ.1.le
      have hfl : Nat.floor ((p.1 - a) / δ) ≤ Nat.floor ((b - a) / δ) := Nat.floor_mono hle
      omega⟩
  have hfinj : Function.Injective f := by
    intro p q hpq; apply Subtype.ext
    by_contra hne
    have hsep := hΛ.2 p.1 p.2.1 q.1 q.2.1 hne
    have hfl_eq : Nat.floor ((p.1 - a) / δ) = Nat.floor ((q.1 - a) / δ) := congrArg Fin.val hpq
    have hp_nn : 0 ≤ (p.1 - a) / δ := div_nonneg (by linarith [p.2.2.1]) hΛ.1.le
    have hq_nn : 0 ≤ (q.1 - a) / δ := div_nonneg (by linarith [q.2.2.1]) hΛ.1.le
    have hp1 := Nat.floor_le hp_nn
    have hp2 := Nat.lt_floor_add_one ((p.1 - a) / δ)
    have hq1 := Nat.floor_le hq_nn
    have hq2 := Nat.lt_floor_add_one ((q.1 - a) / δ)
    rw [hfl_eq] at hp1 hp2
    have hdiff_lt : |(p.1 - a) / δ - (q.1 - a) / δ| < 1 := by rw [abs_lt]; constructor <;> linarith
    have hrew : (p.1 - a) / δ - (q.1 - a) / δ = (p.1 - q.1) / δ := by ring
    rw [hrew, abs_div, abs_of_pos hΛ.1, div_lt_one hΛ.1] at hdiff_lt; linarith
  have hfin_type : Finite ↑(Λ ∩ Icc a b) := Finite.of_injective f hfinj
  have hfin : (Λ ∩ Icc a b).Finite := Set.finite_coe_iff.mp hfin_type
  refine ⟨hfin, ?_⟩
  have hcard : Nat.card ↑(Λ ∩ Icc a b) ≤ Nat.card (Fin N) := Nat.card_le_card_of_injective f hfinj
  simpa [Set.ncard_def, Nat.card_eq_fintype_card, N] using hcard

/-- Number of points of `Λ` in the closed interval `[x, x + r]`. -/
def countIn (Λ : Set ℝ) (x r : ℝ) : ℕ := (Λ ∩ Icc x (x + r)).ncard

/-- Minimum count `n⁻(Λ, r) = inf_{x ∈ ℝ} #(Λ ∩ [x, x + r])`. -/
def nMinus (Λ : Set ℝ) (r : ℝ) : ℝ := sInf { c : ℝ | ∃ x : ℝ, c = (countIn Λ x r : ℝ) }

/-- Maximum count `n⁺(Λ, r) = sup_{x ∈ ℝ} #(Λ ∩ [x, x + r])`. -/
def nPlus (Λ : Set ℝ) (r : ℝ) : ℝ := sSup { c : ℝ | ∃ x : ℝ, c = (countIn Λ x r : ℝ) }

/-- Lower uniform Beurling density `D⁻(Λ) = liminf_{r → ∞} n⁻(Λ, r) / r`. -/
def lowerBeurlingDensity (Λ : Set ℝ) : ℝ := Filter.liminf (fun r : ℝ => nMinus Λ r / r) atTop

/-- Upper uniform Beurling density `D⁺(Λ) = limsup_{r → ∞} n⁺(Λ, r) / r`. -/
def upperBeurlingDensity (Λ : Set ℝ) : ℝ := Filter.limsup (fun r : ℝ => nPlus Λ r / r) atTop

/-- Nonnegativity and pointwise ordering `0 ≤ n⁻(Λ, r) ≤ countIn Λ x r ≤ n⁺(Λ, r)` for separated `Λ`. -/
theorem nMinus_le_countIn_le_nPlus {Λ : Set ℝ} {δ : ℝ} (hΛ : IsSeparated Λ δ)
    {r : ℝ} (hr : 0 ≤ r) (x : ℝ) :
    0 ≤ nMinus Λ r ∧ nMinus Λ r ≤ (countIn Λ x r : ℝ) ∧ (countIn Λ x r : ℝ) ≤ nPlus Λ r ∧ nPlus Λ r ≤ r / δ + 1 := by
  let S : Set ℝ := { c : ℝ | ∃ y : ℝ, c = (countIn Λ y r : ℝ) }
  have hmem : (countIn Λ x r : ℝ) ∈ S := ⟨x, rfl⟩
  have hlb : ∀ c ∈ S, (0 : ℝ) ≤ c := by rintro c ⟨y, rfl⟩; positivity
  have hub : ∀ c ∈ S, c ≤ r / δ + 1 := by
    rintro c ⟨y, rfl⟩
    have hc := (finite_and_ncard_le_of_separated hΛ (a := y) (b := y + r) (by linarith)).2
    have hcr : (countIn Λ y r : ℝ) ≤ (Nat.floor ((y + r - y) / δ) : ℝ) + 1 := by unfold countIn; exact_mod_cast hc
    have hfl : (Nat.floor (r / δ) : ℝ) ≤ r / δ := Nat.floor_le (div_nonneg hr hΛ.1.le)
    simp only [add_sub_cancel_left] at hcr; linarith
  exact ⟨le_csInf ⟨_, hmem⟩ hlb, csInf_le ⟨0, hlb⟩ hmem, le_csSup ⟨r / δ + 1, hub⟩ hmem,
    csSup_le ⟨_, hmem⟩ hub⟩

/-- Helper asymptotic: `(1 + log (r + c)) / r → 0` as `r → ∞` for any `c : ℝ`. -/
theorem tendsto_one_add_log_div_atTop (c : ℝ) :
    Tendsto (fun r : ℝ => (1 + Real.log (r + c)) / r) atTop (𝓝 0) := by
  have hlog : Tendsto (fun u : ℝ => Real.log u / u) atTop (𝓝 0) := by
    simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hshift : Tendsto (fun r : ℝ => Real.log (r + c) / (r + c)) atTop (𝓝 0) :=
    hlog.comp (tendsto_id.atTop_add tendsto_const_nhds)
  have hrat : Tendsto (fun r : ℝ => (r + c) / r) atTop (𝓝 1) := by
    have hinv : Tendsto (fun r : ℝ => 1 + c * r⁻¹) atTop (𝓝 (1 + c * 0)) :=
      tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul c)
    simp only [mul_zero, add_zero] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    field_simp
  have hprod : Tendsto (fun r : ℝ => (Real.log (r + c) / (r + c)) * ((r + c) / r)) atTop (𝓝 0) := by
    simpa using hshift.mul hrat
  have hsum : Tendsto (fun r : ℝ => r⁻¹ + (Real.log (r + c) / (r + c)) * ((r + c) / r))
      atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.add hprod
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 (-c))] with r hr
  have hr0 : 0 < r := lt_of_le_of_lt (le_max_left _ _) hr
  have hrc : 0 < r + c := by linarith [lt_of_le_of_lt (le_max_right 0 (-c)) hr]
  field_simp

/-- Lower Beurling density is bounded above by upper Beurling density: `0 ≤ D⁻(Λ) ≤ D⁺(Λ) ≤ 1 / δ`. -/
theorem lowerBeurlingDensity_le_upperBeurlingDensity {Λ : Set ℝ} {δ : ℝ} (hΛ : IsSeparated Λ δ) :
    0 ≤ lowerBeurlingDensity Λ ∧ lowerBeurlingDensity Λ ≤ upperBeurlingDensity Λ ∧
      upperBeurlingDensity Λ ≤ 1 / δ := by
  have hbdd_min : ∀ᶠ r : ℝ in atTop, 0 ≤ nMinus Λ r / r ∧ nMinus Λ r / r ≤ 1 / δ + 1 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    have h := nMinus_le_countIn_le_nPlus hΛ (by linarith) 0
    refine ⟨div_nonneg h.1 (by linarith), ?_⟩
    have h1 : nMinus Λ r ≤ r / δ + 1 := le_trans (le_trans h.2.1 h.2.2.1) h.2.2.2
    rw [div_le_iff₀ (by linarith : 0 < r)]
    have hdiv : (1 / δ + 1) * r = r / δ + r := by field_simp
    linarith
  have hbdd_max : ∀ᶠ r : ℝ in atTop, 0 ≤ nPlus Λ r / r ∧ nPlus Λ r / r ≤ 1 / δ + 1 / r := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    have h := nMinus_le_countIn_le_nPlus hΛ (by linarith) 0
    refine ⟨div_nonneg (le_trans h.1 (le_trans h.2.1 h.2.2.1)) (by linarith), ?_⟩
    rw [div_le_iff₀ (by linarith : 0 < r)]
    have hdiv : (1 / δ + 1 / r) * r = r / δ + 1 := by field_simp
    linarith [h.2.2.2]
  have hbd_min_le : IsBoundedUnder (· ≤ ·) atTop (fun r : ℝ => nMinus Λ r / r) :=
    Filter.isBoundedUnder_of_eventually_le (a := 1 / δ + 1) (hbdd_min.mono fun _ h => h.2)
  have hco_min : IsCoboundedUnder (· ≥ ·) atTop (fun r : ℝ => nMinus Λ r / r) := hbd_min_le.isCoboundedUnder_ge
  have hbd_min : IsBoundedUnder (· ≥ ·) atTop (fun r : ℝ => nMinus Λ r / r) :=
    Filter.isBoundedUnder_of_eventually_ge (a := 0) (hbdd_min.mono fun _ h => h.1)
  have hco_min_le : IsCoboundedUnder (· ≤ ·) atTop (fun r : ℝ => nMinus Λ r / r) := hbd_min.isCoboundedUnder_le
  have hbd_max : IsBoundedUnder (· ≤ ·) atTop (fun r : ℝ => nPlus Λ r / r) :=
    Filter.isBoundedUnder_of_eventually_le (a := 1 / δ + 1) <| by
      filter_upwards [hbdd_max, eventually_ge_atTop (1 : ℝ)] with r hr hr1
      have : 1 / r ≤ 1 := div_le_one_of_le₀ hr1 (by linarith)
      linarith [hr.2]
  have hco_max : IsCoboundedUnder (· ≤ ·) atTop (fun r : ℝ => nPlus Λ r / r) :=
    (Filter.isBoundedUnder_of_eventually_ge (a := 0)
      (hbdd_max.mono fun _ h => h.1)).isCoboundedUnder_le
  refine ⟨?_, ?_, ?_⟩
  · exact Filter.le_liminf_of_le hco_min (hbdd_min.mono fun _ h => h.1)
  · have hle : ∀ᶠ r : ℝ in atTop, nMinus Λ r / r ≤ nPlus Λ r / r := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
      have h := nMinus_le_countIn_le_nPlus hΛ (by linarith) 0
      exact div_le_div_of_nonneg_right (le_trans h.2.1 h.2.2.1) (by linarith)
    exact le_trans (Filter.liminf_le_limsup hbd_min_le hbd_min)
      (Filter.limsup_le_limsup hle hco_min_le hbd_max)
  · have hlim : Tendsto (fun r : ℝ => 1 / δ + 1 / r) atTop (𝓝 (1 / δ)) := by
      have h := (tendsto_const_nhds (x := 1 / δ)).add tendsto_inv_atTop_zero
      simpa [one_div] using h
    rw [← hlim.limsup_eq]
    exact Filter.limsup_le_limsup (hbdd_max.mono fun _ h => h.2) hco_max
      hlim.isBoundedUnder_le

/-- **Buffer-shift criterion for `D⁻(Λ) ≥ L`:**
if for fixed buffer `R ≥ 0` and constant `C ≥ 0`, every interval `[x - R, x + r + R]` (`r ≥ 1`)
contains at least `r * L - C * (1 + log r)` points of `Λ`, then `L ≤ lowerBeurlingDensity Λ`. -/
theorem lowerBeurlingDensity_ge_of_shift_bound {Λ : Set ℝ} {δ : ℝ} (hΛ : IsSeparated Λ δ)
    {L R C : ℝ} (hR : 0 ≤ R)
    (hcnt : ∀ r : ℝ, 1 ≤ r → ∀ x : ℝ,
      r * L - C * (1 + Real.log r) ≤ (countIn Λ (x - R) (r + 2 * R) : ℝ)) :
    L ≤ lowerBeurlingDensity Λ := by
  have hnmin : ∀ᶠ s : ℝ in atTop,
      ((s - 2 * R) * L - C * (1 + Real.log (s - 2 * R))) / s ≤ nMinus Λ s / s := by
    filter_upwards [eventually_ge_atTop (1 + 2 * R)] with s hs
    have hs_pos : 0 < s := by linarith
    refine div_le_div_of_nonneg_right ?_ hs_pos.le
    refine le_csInf ⟨(countIn Λ 0 s : ℝ), 0, rfl⟩ ?_
    rintro c ⟨y, rfl⟩
    have h := hcnt (s - 2 * R) (by linarith) (y + R)
    have h1 : y + R - R = y := by ring
    have h2 : s - 2 * R + 2 * R = s := by ring
    rwa [h1, h2] at h
  have hlim_lo : Tendsto (fun s : ℝ => ((s - 2 * R) * L - C * (1 + Real.log (s - 2 * R))) / s)
      atTop (𝓝 L) := by
    have hlin : Tendsto (fun s : ℝ => (s - 2 * R) / s * L) atTop (𝓝 L) := by
      have h1 : Tendsto (fun s : ℝ => (1 - 2 * R * s⁻¹) * L) atTop (𝓝 ((1 - 2 * R * 0) * L)) :=
        (tendsto_const_nhds.sub (tendsto_inv_atTop_zero.const_mul (2 * R))).mul_const L
      simp only [mul_zero, sub_zero, one_mul] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      field_simp
    have hlog : Tendsto (fun s : ℝ => C * ((1 + Real.log (s + -(2 * R))) / s)) atTop (𝓝 0) := by
      simpa using (tendsto_one_add_log_div_atTop (-(2 * R))).const_mul C
    have hsub := hlin.sub hlog
    simp only [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    have : s + -(2 * R) = s - 2 * R := by ring
    rw [this]; field_simp
  have hco_min : IsCoboundedUnder (· ≥ ·) atTop (fun s : ℝ => nMinus Λ s / s) :=
    (Filter.isBoundedUnder_of_eventually_le (a := 1 / δ + 1) <| by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
      have h := nMinus_le_countIn_le_nPlus hΛ (by linarith) 0
      have h1 : nMinus Λ r ≤ r / δ + 1 := le_trans (le_trans h.2.1 h.2.2.1) h.2.2.2
      rw [div_le_iff₀ (by linarith : 0 < r)]
      have hdiv : (1 / δ + 1) * r = r / δ + r := by field_simp
      linarith).isCoboundedUnder_ge
  rw [← hlim_lo.liminf_eq]; exact Filter.liminf_le_liminf hnmin hlim_lo.isBoundedUnder_ge hco_min

/-- **Buffer-shift criterion for `D⁺(Λ) ≤ U`:**
if for fixed buffer `R ≥ 0` and constant `C`, every interval `[x, x + r]` (`r ≥ 1`) contains at
most `(r + 2 * R) * U + C * (1 + log (r + 2 * R))` points of `Λ`, then
`upperBeurlingDensity Λ ≤ U`. -/
theorem upperBeurlingDensity_le_of_shift_bound {Λ : Set ℝ} {δ : ℝ} (hΛ : IsSeparated Λ δ)
    {U R C : ℝ} (hR : 0 ≤ R)
    (hcnt : ∀ r : ℝ, 1 ≤ r → ∀ x : ℝ,
      (countIn Λ x r : ℝ) ≤ (r + 2 * R) * U + C * (1 + Real.log (r + 2 * R))) :
    upperBeurlingDensity Λ ≤ U := by
  have hnplus : ∀ᶠ r : ℝ in atTop,
      nPlus Λ r / r ≤ ((r + 2 * R) * U + C * (1 + Real.log (r + 2 * R))) / r := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    refine csSup_le ⟨(countIn Λ 0 r : ℝ), 0, rfl⟩ ?_
    rintro c ⟨x, rfl⟩
    exact hcnt r hr x
  have hlim_hi : Tendsto (fun r : ℝ => ((r + 2 * R) * U + C * (1 + Real.log (r + 2 * R))) / r)
      atTop (𝓝 U) := by
    have hlin : Tendsto (fun r : ℝ => (r + 2 * R) / r * U) atTop (𝓝 U) := by
      have h1 : Tendsto (fun r : ℝ => (1 + 2 * R * r⁻¹) * U) atTop (𝓝 ((1 + 2 * R * 0) * U)) :=
        (tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul (2 * R))).mul_const U
      simp only [mul_zero, add_zero, one_mul] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      field_simp
    have hlog : Tendsto (fun r : ℝ => C * ((1 + Real.log (r + 2 * R)) / r)) atTop (𝓝 0) := by
      simpa using (tendsto_one_add_log_div_atTop (2 * R)).const_mul C
    have hadd := hlin.add hlog
    simp only [add_zero] at hadd
    refine hadd.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    field_simp
  have hco_max : IsCoboundedUnder (· ≤ ·) atTop (fun r : ℝ => nPlus Λ r / r) :=
    (Filter.isBoundedUnder_of_eventually_ge (a := 0) <| by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
      have h := nMinus_le_countIn_le_nPlus hΛ (by linarith) 0
      exact div_nonneg (le_trans h.1 (le_trans h.2.1 h.2.2.1)) (by linarith)).isCoboundedUnder_le
  rw [← hlim_hi.limsup_eq]; exact Filter.limsup_le_limsup hnplus hco_max hlim_hi.isBoundedUnder_le

/-- Exact uniform Beurling density of a regular lattice `α ℤ = {k * α : k ∈ ℤ}` (`α > 0`):
`IsSeparated (α ℤ) α` and `D⁻(α ℤ) = D⁺(α ℤ) = 1 / α`. -/
theorem lattice_beurlingDensity {α : ℝ} (hα : 0 < α) :
    let Λ : Set ℝ := Set.range fun k : ℤ => (k : ℝ) * α
    IsSeparated Λ α ∧ lowerBeurlingDensity Λ = 1 / α ∧ upperBeurlingDensity Λ = 1 / α := by
  intro Λ
  have hsep : IsSeparated Λ α := by
    refine ⟨hα, ?_⟩
    rintro _ ⟨k, rfl⟩ _ ⟨m, rfl⟩ hne
    have hkm : k ≠ m := fun h => hne (by rw [h])
    have h1 : (1 : ℝ) ≤ |(k : ℝ) - (m : ℝ)| := by
      have : (1 : ℤ) ≤ |k - m| := Int.one_le_abs (sub_ne_zero.mpr hkm)
      exact_mod_cast this
    have hrew : (k : ℝ) * α - (m : ℝ) * α = ((k : ℝ) - (m : ℝ)) * α := by ring
    rw [hrew, abs_mul, abs_of_pos hα]; nlinarith
  have hcnt_lo : ∀ r : ℝ, 1 ≤ r → ∀ x : ℝ, r * (1 / α) - 2 * (1 + Real.log r) ≤ (countIn Λ x r : ℝ) := by
    intro r hr x
    let lo : ℤ := ⌈x / α⌉
    let hi : ℤ := ⌊(x + r) / α⌋
    have hlo_ge : x / α ≤ (lo : ℝ) := Int.le_ceil _
    have hlo_lt : (lo : ℝ) < x / α + 1 := Int.ceil_lt_add_one _
    have hhi_le : (hi : ℝ) ≤ (x + r) / α := Int.floor_le _
    have hhi_gt : (x + r) / α - 1 < (hi : ℝ) := by linarith [Int.lt_floor_add_one ((x + r) / α)]
    let S : Finset ℤ := Finset.Icc lo hi
    have hsub : (S.image (fun k : ℤ => (k : ℝ) * α) : Set ℝ) ⊆ Λ ∩ Icc x (x + r) := by
      rintro y hy; simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hy
      rcases hy with ⟨k, hk, rfl⟩
      rw [Finset.mem_Icc] at hk
      have hk1r : (lo : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
      have hk2r : (k : ℝ) ≤ (hi : ℝ) := by exact_mod_cast hk.2
      refine ⟨⟨k, rfl⟩, ⟨?_, ?_⟩⟩
      · have := (div_le_iff₀ hα).mp (le_trans hlo_ge hk1r); linarith
      · have := (le_div_iff₀ hα).mp (le_trans hk2r hhi_le); linarith
    have hinj : Function.Injective (fun k : ℤ => (k : ℝ) * α) := fun a b hab => by
      have : (a : ℝ) = (b : ℝ) := mul_right_cancel₀ hα.ne' hab
      exact_mod_cast this
    have hfin := (finite_and_ncard_le_of_separated hsep (a := x) (b := x + r) (by linarith)).1
    have hle_card : S.card ≤ countIn Λ x r := by
      unfold countIn
      have h1 := Set.ncard_le_ncard hsub hfin
      rw [Set.ncard_coe_finset, Finset.card_image_of_injective _ hinj] at h1; exact h1
    have hScard : (hi : ℝ) - (lo : ℝ) ≤ (S.card : ℝ) := by
      by_cases hle : lo ≤ hi
      · have hcard : S.card = (hi + 1 - lo).toNat := Int.card_Icc lo hi
        rw [hcard]
        have hnn : (0 : ℤ) ≤ hi + 1 - lo := by omega
        have hcast : ((hi + 1 - lo).toNat : ℝ) = (hi : ℝ) + 1 - (lo : ℝ) := by
          have : ((hi + 1 - lo).toNat : ℤ) = hi + 1 - lo := Int.toNat_of_nonneg hnn
          exact_mod_cast this
        linarith
      · have : (hi : ℝ) < (lo : ℝ) := by exact_mod_cast (not_le.mp hle)
        linarith [Nat.cast_nonneg (α := ℝ) S.card]
    have hlog_nn : 0 ≤ Real.log r := Real.log_nonneg hr
    have hcnt_r : (S.card : ℝ) ≤ (countIn Λ x r : ℝ) := by exact_mod_cast hle_card
    have hdiff : (x + r) / α - x / α = r * (1 / α) := by field_simp; ring
    linarith
  have hge : 1 / α ≤ lowerBeurlingDensity Λ := by
    refine lowerBeurlingDensity_ge_of_shift_bound hsep (R := 0) (C := 2) le_rfl ?_
    intro r hr x; simpa only [sub_zero, mul_zero, add_zero] using hcnt_lo r hr x
  have hord := lowerBeurlingDensity_le_upperBeurlingDensity hsep
  exact ⟨hsep, le_antisymm (le_trans hord.2.1 hord.2.2) hge,
    le_antisymm hord.2.2 (le_trans hge hord.2.1)⟩

end MultiBandAndDensity

/-! ## Section 2: Multi-Band Paley–Wiener Space `PW_S`, Reproducing Kernel, & Plancherel -/

section PaleyWienerPlancherel

/-- Frequency-domain Hilbert space `PWSpec S := Lp ℂ 2 (volume.restrict S)` representing the
Paley–Wiener space `PW_S` unitarily via inverse Fourier transform. -/
abbrev PWSpec (S : Set ℝ) := Lp ℂ 2 (volume.restrict S)

/-- Pointwise time-domain evaluation `(pwEval S F)(t) = ∫ ξ in S, F ξ * exp(2π i t ξ) ∂volume`
of a multi-band Paley–Wiener function with spectrum `F ∈ L²(S)`. -/
def pwEval (S : Set ℝ) (F : PWSpec S) (t : ℝ) : ℂ :=
  ∫ ξ in S, F ξ * Complex.exp (2 * Real.pi * t * ξ * Complex.I) ∂volume

/-- Reproducing exponential atom `ξ ↦ exp(-2π i t ξ)` inside `PWSpec S` (`volume S < ∞`). -/
def expAtom (S : Set ℝ) (hS : volume S < ∞) (t : ℝ) : PWSpec S :=
  (by
    have : IsFiniteMeasure (volume.restrict S) := ⟨by simpa using hS⟩
    refine MemLp.of_bound (by fun_prop : Measurable _).aestronglyMeasurable 1
      (Eventually.of_forall fun ξ => ?_)
    have heq : -(2 * Real.pi * t * ξ * Complex.I) =
        ((-(2 * Real.pi * t * ξ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [heq, Complex.norm_exp_ofReal_mul_I] :
    MemLp (fun ξ : ℝ => Complex.exp (-(2 * Real.pi * t * ξ * Complex.I))) 2
      (volume.restrict S)).toLp _

/-- Reproducing kernel identity: `⟪expAtom S hS t, F⟫_ℂ = pwEval S F t`. -/
theorem inner_expAtom_eq_pwEval {S : Set ℝ} (hS : volume S < ∞) (F : PWSpec S) (t : ℝ) :
    ⟪expAtom S hS t, F⟫_ℂ = pwEval S F t := by
  rw [L2.inner_def]; unfold pwEval
  refine integral_congr_ae ?_
  have hcoe := MemLp.coeFn_toLp (f := fun ξ : ℝ => Complex.exp (-(2 * Real.pi * t * ξ * Complex.I)))
    (p := 2) (μ := volume.restrict S) (by
      have : IsFiniteMeasure (volume.restrict S) := ⟨by simpa using hS⟩
      refine MemLp.of_bound (by fun_prop : Measurable _).aestronglyMeasurable 1
        (Eventually.of_forall fun ξ => ?_)
      have heq : -(2 * Real.pi * t * ξ * Complex.I) =
          ((-(2 * Real.pi * t * ξ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [heq, Complex.norm_exp_ofReal_mul_I])
  filter_upwards [hcoe] with ξ hξ
  change (inner ℂ ((expAtom S hS t : ℝ → ℂ) ξ) (F ξ)) = _; rw [RCLike.inner_apply, mul_comm]; unfold expAtom
  rw [hξ, ← Complex.exp_conj, mul_comm]; congr 2
  have harg : -(2 * (Real.pi : ℂ) * (t : ℂ) * (ξ : ℂ) * Complex.I) =
      ((-(2 * Real.pi * t * ξ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring

/-- Squared norm of the reproducing atom: `‖expAtom S hS t‖ ^ 2 = (volume S).toReal`. -/
theorem norm_sq_expAtom {S : Set ℝ} (hS : volume S < ∞) (t : ℝ) :
    ‖expAtom S hS t‖ ^ 2 = (volume S).toReal := by
  have hcoe := MemLp.coeFn_toLp (f := fun ξ : ℝ => Complex.exp (-(2 * Real.pi * t * ξ * Complex.I)))
    (p := 2) (μ := volume.restrict S) (by
      have : IsFiniteMeasure (volume.restrict S) := ⟨by simpa using hS⟩
      refine MemLp.of_bound (by fun_prop : Measurable _).aestronglyMeasurable 1
        (Eventually.of_forall fun ξ => ?_)
      have heq : -(2 * Real.pi * t * ξ * Complex.I) =
          ((-(2 * Real.pi * t * ξ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [heq, Complex.norm_exp_ofReal_mul_I])
  have hnorm : ‖expAtom S hS t‖ ^ 2 = ∫ ξ in S, ‖(expAtom S hS t : ℝ → ℂ) ξ‖ ^ 2 ∂volume := by
    have hre : ‖expAtom S hS t‖ ^ 2 = RCLike.re ⟪expAtom S hS t, expAtom S hS t⟫_ℂ := by rw [inner_self_eq_norm_sq]
    rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner _ _)]; congr 1; funext ξ
    rw [inner_self_eq_norm_sq_to_K, RCLike.re_to_complex]; norm_cast
  rw [hnorm]
  have hpt : (fun ξ : ℝ => ‖(expAtom S hS t : ℝ → ℂ) ξ‖ ^ 2) =ᵐ[volume.restrict S] fun _ => (1 : ℝ) := by
    filter_upwards [hcoe] with ξ hξ
    unfold expAtom; rw [hξ]
    have heq : -(2 * Real.pi * t * ξ * Complex.I) =
        ((-(2 * Real.pi * t * ξ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [heq, Complex.norm_exp_ofReal_mul_I, one_pow]
  rw [integral_congr_ae hpt, setIntegral_const, smul_eq_mul, mul_one, Measure.real]

/-- Pointwise bound `‖pwEval S F t‖ ≤ Real.sqrt (volume S).toReal * ‖F‖` (reproducing kernel bound). -/
theorem norm_pwEval_le {S : Set ℝ} (hS : volume S < ∞) (F : PWSpec S) (t : ℝ) :
    ‖pwEval S F t‖ ≤ Real.sqrt (volume S).toReal * ‖F‖ := by
  rw [← inner_expAtom_eq_pwEval hS F t]
  have hcs := @norm_inner_le_norm ℂ (PWSpec S) _ _ _ (expAtom S hS t) F
  have hsq : ‖expAtom S hS t‖ = Real.sqrt (volume S).toReal := by
    rw [← norm_sq_expAtom hS t, Real.sqrt_sq (norm_nonneg _)]
  rwa [hsq] at hcs

/-- Continuity of `pwEval S F` on `ℝ` for every `F ∈ PWSpec S` (`volume S < ∞`). -/
theorem continuous_pwEval {S : Set ℝ} (hS : volume S < ∞) (F : PWSpec S) :
    Continuous (pwEval S F) := by
  have : IsFiniteMeasure (volume.restrict S) := ⟨by simpa using hS⟩
  have hF1 : Integrable (F : ℝ → ℂ) (volume.restrict S) := (Lp.memLp F).integrable one_le_two
  refine continuous_of_dominated (bound := fun ξ => ‖F ξ‖) ?_ ?_ hF1.norm ?_
  · intro t; exact (Lp.aestronglyMeasurable F).mul (by fun_prop : Measurable _).aestronglyMeasurable
  · intro t
    refine Eventually.of_forall fun ξ => ?_
    have heq : 2 * Real.pi * t * ξ * Complex.I = ((2 * Real.pi * t * ξ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [norm_mul, heq, Complex.norm_exp_ofReal_mul_I, mul_one]
  · refine Eventually.of_forall fun ξ => ?_
    fun_prop

/-- **Agreement of `L²` Plancherel Fourier transform and `L¹` Fourier integral on `L¹(ℝ) ∩ L²(ℝ)`:**
if `f ∈ L¹(ℝ; ℂ) ∩ L²(ℝ; ℂ)`, then `𝓕 (hf2.toLp f) =ᵐ[volume] 𝓕 f`. -/
theorem coeFn_fourier_toLp_ae_eq {f : ℝ → ℂ} (hf1 : Integrable f volume)
    (hf2 : MemLp f 2 volume) :
    ((𝓕 (hf2.toLp f) : Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume] 𝓕 f := by
  refine ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (𝓕 (hf2.toLp f))).locallyIntegrable one_le_two)
    (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf1).locallyIntegrable
    fun g hg_smooth hg_cpt => ?_
  have hg1 : HasCompactSupport (Complex.ofRealCLM ∘ g) := hg_cpt.comp_left rfl
  have hg2 : ContDiff ℝ _ (Complex.ofRealCLM ∘ g) := Complex.ofRealCLM.contDiff.comp hg_smooth
  let gc : 𝓢(ℝ, ℂ) := hg1.toSchwartzMap hg2
  have hgc_eq : ∀ ξ : ℝ, (gc ξ : ℂ) • 𝓕 f ξ = g ξ • 𝓕 f ξ := fun ξ => by simp [gc, Complex.real_smul]
  have hgc_eq2 : ∀ ξ : ℝ,
      (gc ξ : ℂ) • ((𝓕 (hf2.toLp f) : Lp ℂ 2 volume) : ℝ → ℂ) ξ =
        g ξ • ((𝓕 (hf2.toLp f) : Lp ℂ 2 volume) : ℝ → ℂ) ξ := fun ξ => by
    simp [gc, Complex.real_smul]
  calc
    ∫ ξ : ℝ, g ξ • ((𝓕 (hf2.toLp f) : Lp ℂ 2 volume) : ℝ → ℂ) ξ ∂volume
      = ∫ ξ : ℝ, (gc ξ : ℂ) • ((𝓕 (hf2.toLp f) : Lp ℂ 2 volume) : ℝ → ℂ) ξ ∂volume := by simp_rw [hgc_eq2]
    _ = (Lp.toTemperedDistribution (𝓕 (hf2.toLp f))) gc := (Lp.toTemperedDistribution_apply (𝓕 (hf2.toLp f)) gc).symm
    _ = (𝓕 (Lp.toTemperedDistribution (hf2.toLp f))) gc := by rw [Lp.fourier_toTemperedDistribution_eq]
    _ = (Lp.toTemperedDistribution (hf2.toLp f)) (𝓕 gc) := TemperedDistribution.fourier_apply _ gc
    _ = ∫ x : ℝ, (𝓕 gc x) • (hf2.toLp f : ℝ → ℂ) x ∂volume := Lp.toTemperedDistribution_apply (hf2.toLp f) (𝓕 gc)
    _ = ∫ x : ℝ, (𝓕 (gc : ℝ → ℂ) x) • f x ∂volume := by
        apply integral_congr_ae
        filter_upwards [hf2.coeFn_toLp] with x hx
        rw [hx, SchwartzMap.fourier_coe]
    _ = ∫ ξ : ℝ, (gc ξ) • 𝓕 f ξ ∂volume := by
        have hswap := (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
          (μ := volume) (ν := volume) Real.continuous_fourierChar continuous_inner
          hf1 (gc.integrable (μ := volume))).symm
        have hflip : VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ).flip
            (gc : ℝ → ℂ) = 𝓕 (gc : ℝ → ℂ) := by
          ext x
          simp only [Real.fourier_eq, VectorFourier.fourierIntegral, LinearMap.flip_apply,
            innerₗ_apply_apply, real_inner_comm]
        rw [hflip] at hswap
        have hF : VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ) f = 𝓕 f := by
          ext ξ; simp [Real.fourier_eq, VectorFourier.fourierIntegral]
        rw [hF] at hswap; simpa only [smul_eq_mul, mul_comm] using hswap
    _ = ∫ ξ : ℝ, g ξ • 𝓕 f ξ ∂volume := by simp_rw [hgc_eq]

/-- **Plancherel Identity on `L¹(ℝ) ∩ L²(ℝ)`:**
for `f ∈ L¹(ℝ; ℂ) ∩ L²(ℝ; ℂ)`, `𝓕 f ∈ L²(ℝ)` and `∫ ξ, ‖𝓕 f ξ‖² = ∫ x, ‖f x‖²` (and likewise
for `𝓕⁻ f`). -/
theorem plancherel_L1_inter_L2 {f : ℝ → ℂ} (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) :
    (Integrable (fun ξ : ℝ => ‖𝓕 f ξ‖ ^ 2) volume ∧ ∫ ξ : ℝ, ‖𝓕 f ξ‖ ^ 2 ∂volume = ∫ x : ℝ, ‖f x‖ ^ 2 ∂volume) ∧
    (Integrable (fun x : ℝ => ‖𝓕⁻ f x‖ ^ 2) volume ∧ ∫ x : ℝ, ‖𝓕⁻ f x‖ ^ 2 ∂volume = ∫ ξ : ℝ, ‖f ξ‖ ^ 2 ∂volume) := by
  have hnorm_sq : ∀ G : Lp ℂ 2 (volume : Measure ℝ),
      Integrable (fun x : ℝ => ‖G x‖ ^ 2) volume ∧ ∫ x : ℝ, ‖G x‖ ^ 2 ∂volume = ‖G‖ ^ 2 := by
    intro G
    have hi : Integrable (fun x : ℝ => ‖G x‖ ^ 2) volume := (Lp.memLp G).norm.integrable_sq
    refine ⟨hi, ?_⟩
    have hre : ‖G‖ ^ 2 = RCLike.re ⟪G, G⟫_ℂ := by rw [inner_self_eq_norm_sq]
    rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner G G)]; congr 1; funext x
    rw [inner_self_eq_norm_sq_to_K, RCLike.re_to_complex]; norm_cast
  have hF := hnorm_sq (𝓕 (hf2.toLp f))
  have hf_lp := hnorm_sq (hf2.toLp f)
  have haeF := coeFn_fourier_toLp_ae_eq hf1 hf2
  have haef := hf2.coeFn_toLp
  have hF_int : Integrable (fun ξ : ℝ => ‖𝓕 f ξ‖ ^ 2) volume :=
    hF.1.congr (haeF.mono fun ξ hξ => by dsimp only; rw [hξ])
  have hF_eq : ∫ ξ : ℝ, ‖𝓕 f ξ‖ ^ 2 ∂volume = ∫ x : ℝ, ‖f x‖ ^ 2 ∂volume := by
    calc
      ∫ ξ : ℝ, ‖𝓕 f ξ‖ ^ 2 ∂volume
        = ∫ ξ : ℝ, ‖((𝓕 (hf2.toLp f) : Lp ℂ 2 volume) : ℝ → ℂ) ξ‖ ^ 2 ∂volume :=
          integral_congr_ae (haeF.symm.mono fun ξ hξ => by dsimp only; rw [hξ])
      _ = ‖𝓕 (hf2.toLp f)‖ ^ 2 := hF.2
      _ = ‖hf2.toLp f‖ ^ 2 := by rw [Lp.norm_fourier_eq]
      _ = ∫ x : ℝ, ‖(hf2.toLp f : ℝ → ℂ) x‖ ^ 2 ∂volume := hf_lp.2.symm
      _ = ∫ x : ℝ, ‖f x‖ ^ 2 ∂volume := integral_congr_ae (haef.mono fun x hx => by dsimp only; rw [hx])
  have hinv_eq : ∀ x : ℝ, 𝓕⁻ f x = 𝓕 f (-x) := Real.fourierInv_eq_fourier_neg f
  have hFinv_int : Integrable (fun x : ℝ => ‖𝓕⁻ f x‖ ^ 2) volume := by
    have hneg := hF_int.comp_neg
    exact hneg.congr (Eventually.of_forall fun x => by simp [hinv_eq])
  have hFinv_eq : ∫ x : ℝ, ‖𝓕⁻ f x‖ ^ 2 ∂volume = ∫ ξ : ℝ, ‖f ξ‖ ^ 2 ∂volume := by
    simp_rw [hinv_eq]
    rw [MeasureTheory.integral_neg_eq_self (fun ξ : ℝ => ‖𝓕 f ξ‖ ^ 2) volume, hF_eq]
  exact ⟨⟨hF_int, hF_eq⟩, ⟨hFinv_int, hFinv_eq⟩⟩

/-- **Exact Parseval Isometry for `pwEval S F` (`pwEval_plancherel`):**
for any measurable `S` with `volume S < ∞` and any `F : PWSpec S`,
`pwEval S F ∈ L²(ℝ)` and `∫ t, ‖pwEval S F t‖² = ‖F‖²`. -/
theorem pwEval_plancherel {S : Set ℝ} (hSm : MeasurableSet S) (hS : volume S < ∞) (F : PWSpec S) :
    Integrable (fun t : ℝ => ‖pwEval S F t‖ ^ 2) volume ∧ ∫ t : ℝ, ‖pwEval S F t‖ ^ 2 ∂volume = ‖F‖ ^ 2 := by
  have : IsFiniteMeasure (volume.restrict S) := ⟨by simpa using hS⟩
  let f : ℝ → ℂ := S.indicator (F : ℝ → ℂ)
  have hf2 : MemLp f 2 volume := (memLp_indicator_iff_restrict hSm).mpr (Lp.memLp F)
  have hf1 : Integrable f volume := (integrable_indicator_iff hSm).mpr ((Lp.memLp F).integrable one_le_two)
  have hfinv : ∀ t : ℝ, 𝓕⁻ f t = pwEval S F t := by
    intro t; rw [Real.fourierInv_eq']; unfold pwEval
    have hpt : (fun ξ : ℝ => Complex.exp (↑(2 * Real.pi * inner ℝ ξ t) * Complex.I) • f ξ) =
        S.indicator (fun ξ : ℝ => F ξ * Complex.exp (2 * Real.pi * t * ξ * Complex.I)) := by
      funext ξ; dsimp only [f]
      by_cases hξ : ξ ∈ S
      · simp only [Set.indicator_of_mem hξ, smul_eq_mul, mul_comm (F ξ)]
        congr 2; simp only [RCLike.inner_apply, conj_trivial]; push_cast; ring
      · simp [Set.indicator_of_notMem hξ]
    rw [hpt, integral_indicator hSm]
  have hp := (plancherel_L1_inter_L2 hf1 hf2).2
  have hnorm_F : ∫ ξ : ℝ, ‖f ξ‖ ^ 2 ∂volume = ‖F‖ ^ 2 := by
    have hind : (fun ξ : ℝ => ‖f ξ‖ ^ 2) = S.indicator (fun ξ : ℝ => ‖F ξ‖ ^ 2) := by
      funext ξ; dsimp only [f]; by_cases hξ : ξ ∈ S <;> simp [hξ]
    rw [hind, integral_indicator hSm]
    have hre : ‖F‖ ^ 2 = RCLike.re ⟪F, F⟫_ℂ := by rw [inner_self_eq_norm_sq]
    rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner F F)]; congr 1; funext ξ
    rw [inner_self_eq_norm_sq_to_K, RCLike.re_to_complex]; norm_cast
  refine ⟨hp.1.congr (Eventually.of_forall fun t => by dsimp only; rw [hfinv t]), ?_⟩
  simp_rw [← hfinv]; rw [hp.2, hnorm_F]

end PaleyWienerPlancherel

/-! ## Section 3: Time-Frequency Concentration Form, Plancherel Defect, & `O_S(1 + log r)` Bound -/

section ConcentrationAndBoundaryDefect

/-- Interval Dirichlet kernel `K_I(ω) = ∫_{a}^{a+r} exp(-2π i t ω) dt`. -/
def intervalKernel (a r ω : ℝ) : ℂ := ∫ t in Icc a (a + r), Complex.exp (-(2 * Real.pi * t * ω * Complex.I)) ∂volume

/-- Uniform amplitude and `1 / (π |ω|)` tail bounds for `intervalKernel a r ω`. -/
theorem norm_intervalKernel_le {a r : ℝ} (hr : 0 ≤ r) (ω : ℝ) :
    ‖intervalKernel a r ω‖ ≤ r ∧ (ω ≠ 0 → ‖intervalKernel a r ω‖ ≤ 1 / (Real.pi * |ω|)) := by
  constructor
  · unfold intervalKernel
    calc
      ‖∫ t in Icc a (a + r), Complex.exp (-(2 * Real.pi * t * ω * Complex.I)) ∂volume‖
        ≤ ∫ t in Icc a (a + r), ‖Complex.exp (-(2 * Real.pi * t * ω * Complex.I))‖ ∂volume :=
          norm_integral_le_integral_norm _
      _ = ∫ _ in Icc a (a + r), (1 : ℝ) ∂volume := by
          congr 1; funext t
          have heq : -(2 * Real.pi * t * ω * Complex.I) =
              ((-(2 * Real.pi * t * ω) : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [heq, Complex.norm_exp_ofReal_mul_I]
      _ = r := by
          rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Icc,
            add_sub_cancel_left, ENNReal.toReal_ofReal hr]
  · intro hω; unfold intervalKernel
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    let c : ℂ := -(2 * Real.pi * ω * Complex.I)
    have hc_ne : c ≠ 0 := by
      dsimp only [c]
      refine neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) ?_) Complex.I_ne_zero)
      · exact_mod_cast Real.pi_pos.ne'
      · exact_mod_cast hω
    let G : ℝ → ℂ := fun t => Complex.exp (c * t) / c
    have hderiv : ∀ t ∈ uIcc a (a + r), HasDerivAt G (Complex.exp (-(2 * Real.pi * t * ω * Complex.I))) t := by
      intro t _
      have hlin : HasDerivAt (fun x : ℝ => c * (x : ℂ)) c t := by
        have h1 := (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
        simpa using h1
      have hexp := (Complex.hasDerivAt_exp (c * t)).comp t hlin
      have hdiv := hexp.div_const c
      refine hdiv.congr_deriv ?_
      rw [mul_div_cancel_right₀ _ hc_ne]; congr 1; dsimp only [c]; ring
    have hint : IntervalIntegrable (fun t : ℝ => Complex.exp (-(2 * Real.pi * t * ω * Complex.I)))
        volume a (a + r) := by
      refine Continuous.intervalIntegrable ?_ a (a + r)
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; dsimp only [G]; rw [← sub_div, norm_div]
    have hnum : ‖Complex.exp (c * ↑(a + r)) - Complex.exp (c * ↑a)‖ ≤ 2 := by
      have h1 : ‖Complex.exp (c * ↑(a + r))‖ = 1 := by
        have heq : c * ↑(a + r) = ((-(2 * Real.pi * ω * (a + r)) : ℝ) : ℂ) * Complex.I := by
          dsimp only [c]; push_cast; ring
        rw [heq, Complex.norm_exp_ofReal_mul_I]
      have h2 : ‖Complex.exp (c * ↑a)‖ = 1 := by
        have heq : c * ↑a = ((-(2 * Real.pi * ω * a) : ℝ) : ℂ) * Complex.I := by dsimp only [c]; push_cast; ring
        rw [heq, Complex.norm_exp_ofReal_mul_I]
      calc
        ‖Complex.exp (c * ↑(a + r)) - Complex.exp (c * ↑a)‖
          ≤ ‖Complex.exp (c * ↑(a + r))‖ + ‖Complex.exp (c * ↑a)‖ := norm_sub_le _ _
        _ = 2 := by rw [h1, h2]; norm_num
    have hden : ‖c‖ = 2 * Real.pi * |ω| := by
      dsimp only [c]
      rw [norm_neg, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos]
    rw [hden]
    calc
      ‖Complex.exp (c * ↑(a + r)) - Complex.exp (c * ↑a)‖ / (2 * Real.pi * |ω|)
        ≤ 2 / (2 * Real.pi * |ω|) := div_le_div_of_nonneg_right hnum (by positivity)
      _ = 1 / (Real.pi * |ω|) := by
          have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
          have hωa : |ω| ≠ 0 := abs_ne_zero.mpr hω
          field_simp

/-- Time-concentration energy `Q_{I, S}(F) = ∫_{a}^{a+r} |pwEval S F t|² dt`. -/
def concEnergy (a r : ℝ) (S : Set ℝ) (F : PWSpec S) : ℝ := ∫ t in Icc a (a + r), ‖pwEval S F t‖ ^ 2 ∂volume

/-- Out-of-band Plancherel defect `D_{I, S}(F) = ∫_{Sᶜ} |∫_S F(ξ) K_I(η - ξ) dξ|² dη`. -/
def tailDefect (a r : ℝ) (S : Set ℝ) (F : PWSpec S) : ℝ :=
  ∫ η in Sᶜ, ‖∫ ξ in S, F ξ * intervalKernel a r (η - ξ) ∂volume‖ ^ 2 ∂volume

private lemma continuous_intervalKernel (a r : ℝ) : Continuous (intervalKernel a r) := by
  unfold intervalKernel
  refine continuous_of_dominated (bound := fun _ => (1 : ℝ))
    (fun ω => (by fun_prop : Measurable _).aestronglyMeasurable)
    (fun ω => Eventually.of_forall fun t => by
      have heq : -(2 * Real.pi * t * ↑ω * Complex.I) =
          ((-(2 * Real.pi * t * ω) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [heq, Complex.norm_exp_ofReal_mul_I])
    (integrableOn_const (by simp)) (Eventually.of_forall fun t => by fun_prop)

private lemma memLp_kerAtom {a r : ℝ} (hr : 0 ≤ r) {S : Set ℝ} (hS : volume S < ∞) (η : ℝ) :
    MemLp (fun ξ : ℝ => star (intervalKernel a r (η - ξ))) 2 (volume.restrict S) := by
  have : IsFiniteMeasure (volume.restrict S) := ⟨by simpa using hS⟩
  have hc : Continuous (fun ξ : ℝ => star (intervalKernel a r (η - ξ))) :=
    continuous_star.comp ((continuous_intervalKernel a r).comp (continuous_const.sub continuous_id))
  refine MemLp.of_bound hc.aestronglyMeasurable r (Eventually.of_forall fun ξ => ?_)
  rw [norm_star]; exact (norm_intervalKernel_le hr (η - ξ)).1

private lemma memLp_fourier_ind_pwEval (a r : ℝ) {S : Set ℝ} (hS : volume S < ∞) (F : PWSpec S) :
    Integrable ((Icc a (a + r)).indicator (pwEval S F)) volume ∧
    MemLp ((Icc a (a + r)).indicator (pwEval S F)) 2 volume ∧
    MemLp (𝓕 ((Icc a (a + r)).indicator (pwEval S F))) 2 (volume.restrict S) := by
  have hg_cont : Continuous (pwEval S F) := continuous_pwEval hS F
  have hg1 : Integrable ((Icc a (a + r)).indicator (pwEval S F)) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (hg_cont.continuousOn.integrableOn_compact isCompact_Icc)
  have hg2 : MemLp ((Icc a (a + r)).indicator (pwEval S F)) 2 volume := by
    refine (memLp_indicator_iff_restrict measurableSet_Icc).mpr ?_
    have : IsFiniteMeasure (volume.restrict (Icc a (a + r))) := ⟨by simp⟩
    exact MemLp.of_bound hg_cont.aestronglyMeasurable (Real.sqrt (volume S).toReal * ‖F‖)
      (Eventually.of_forall fun t => norm_pwEval_le hS F t)
  have hFg_cont : Continuous (𝓕 ((Icc a (a + r)).indicator (pwEval S F))) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hg1
  exact ⟨hg1, hg2, (memLp_two_iff_integrable_sq_norm hFg_cont.aestronglyMeasurable).mpr
    (plancherel_L1_inter_L2 hg1 hg2).1.1.integrableOn⟩

private lemma fourier_ind_pwEval_eq (a r : ℝ) {S : Set ℝ} (hS : volume S < ∞) (F : PWSpec S) (η : ℝ) :
    𝓕 ((Icc a (a + r)).indicator (pwEval S F)) η = ∫ ξ in S, F ξ * intervalKernel a r (η - ξ) ∂volume := by
  let I : Set ℝ := Icc a (a + r)
  let μI : Measure ℝ := volume.restrict I
  let μS : Measure ℝ := volume.restrict S
  have : IsFiniteMeasure μS := ⟨by simp [μS, hS]⟩
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hpt : (fun t : ℝ => Complex.exp (↑(-2 * Real.pi * t * η) * Complex.I) •
        I.indicator (pwEval S F) t) =
      I.indicator (fun t : ℝ => Complex.exp (↑(-2 * Real.pi * t * η) * Complex.I) * pwEval S F t) := by
    funext t; by_cases ht : t ∈ I <;> simp [ht]
  rw [hpt, integral_indicator measurableSet_Icc]
  have hF1 : Integrable (F : ℝ → ℂ) μS := (Lp.memLp F).integrable one_le_two
  let H : ℝ × ℝ → ℂ := fun p =>
    Complex.exp (↑(-2 * Real.pi * p.1 * η) * Complex.I) * (F p.2 * Complex.exp (2 * Real.pi * p.1 * p.2 * Complex.I))
  have hH_meas : AEStronglyMeasurable H (μI.prod μS) :=
    (by fun_prop : Measurable fun p : ℝ × ℝ =>
      Complex.exp (↑(-2 * Real.pi * p.1 * η) * Complex.I)).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable F).comp_snd.mul
        (by fun_prop : Measurable fun p : ℝ × ℝ =>
          Complex.exp (2 * Real.pi * p.1 * p.2 * Complex.I)).aestronglyMeasurable)
  have hH_int : Integrable H (μI.prod μS) := by
    have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) μI := integrableOn_const (by simp [I])
    refine (by simpa using h1.mul_prod hF1.norm : Integrable (fun p : ℝ × ℝ => ‖F p.2‖)
        (μI.prod μS)).mono' hH_meas (Eventually.of_forall fun p => ?_)
    dsimp only [H]
    have he1 : ‖Complex.exp (↑(-2 * Real.pi * p.1 * η) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have he2 : ‖Complex.exp (2 * Real.pi * p.1 * p.2 * Complex.I)‖ = 1 := by
      have : 2 * Real.pi * p.1 * p.2 * Complex.I = ((2 * Real.pi * p.1 * p.2 : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, norm_mul, he1, he2, one_mul, mul_one]
  have hlhs : (∫ t : ℝ, Complex.exp (↑(-2 * Real.pi * t * η) * Complex.I) * pwEval S F t ∂μI) =
      ∫ t : ℝ, ∫ ξ : ℝ, H (t, ξ) ∂μS ∂μI := by
    congr 1; funext t; unfold pwEval; rw [← integral_const_mul]
  rw [hlhs, integral_integral_swap hH_int]; congr 1; funext ξ; unfold intervalKernel; rw [← integral_const_mul]
  congr 1; funext t; dsimp only [H]
  rw [show Complex.exp (↑(-2 * Real.pi * t * η) * Complex.I) * (F ξ * Complex.exp (2 * Real.pi * t * ξ * Complex.I)) =
      F ξ * (Complex.exp (↑(-2 * Real.pi * t * η) * Complex.I) *
        Complex.exp (2 * Real.pi * t * ξ * Complex.I)) by ring, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- Conjugate kernel atom `ξ ↦ star (intervalKernel a r (η - ξ))` inside `PWSpec S`. -/
def kerAtom (a r : ℝ) (hr : 0 ≤ r) (S : Set ℝ) (hS : volume S < ∞) (η : ℝ) : PWSpec S :=
  (memLp_kerAtom (a := a) hr hS η).toLp (fun ξ : ℝ => star (intervalKernel a r (η - ξ)))

/-- Inner-product representation of the out-of-band Fourier amplitude:
`⟪kerAtom a r hr S hS η, F⟫_ℂ = ∫ ξ in S, F ξ * intervalKernel a r (η - ξ) ∂volume`. -/
theorem inner_kerAtom_eq {a r : ℝ} (hr : 0 ≤ r) {S : Set ℝ} (hS : volume S < ∞)
    (F : PWSpec S) (η : ℝ) :
    ⟪kerAtom a r hr S hS η, F⟫_ℂ = ∫ ξ in S, F ξ * intervalKernel a r (η - ξ) ∂volume := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_kerAtom (a := a) hr hS η).coeFn_toLp] with ξ hξ
  change inner ℂ ((kerAtom a r hr S hS η : ℝ → ℂ) ξ) (F ξ) = _; unfold kerAtom
  rw [hξ, RCLike.inner_apply, mul_comm, starRingEnd_apply, star_star, mul_comm]

/-- The time-frequency concentration operator `concOp a r S hS : PWSpec S →ₗ[ℂ] PWSpec S`
sending `F ↦ 1_S · 𝓕(1_{[a, a + r]} · pwEval S F)` inside `L²(S)`. -/
def concOp (a r : ℝ) (S : Set ℝ) (hS : volume S < ∞) : PWSpec S →ₗ[ℂ] PWSpec S where
  toFun F := (memLp_fourier_ind_pwEval a r hS F).2.2.toLp _
  map_add' F G := by
    have hpw : ∀ t : ℝ, pwEval S (F + G) t = pwEval S F t + pwEval S G t := fun t => by
      rw [← inner_expAtom_eq_pwEval hS, ← inner_expAtom_eq_pwEval hS,
        ← inner_expAtom_eq_pwEval hS, inner_add_right]
    have hFg_eq : ∀ ξ : ℝ,
        𝓕 ((Icc a (a + r)).indicator (pwEval S (F + G))) ξ = 𝓕 ((Icc a (a + r)).indicator (pwEval S F)) ξ +
            𝓕 ((Icc a (a + r)).indicator (pwEval S G)) ξ := by
      intro ξ; simp only [Real.fourier_real_eq_integral_exp_smul]
      have hint_mul : ∀ H : PWSpec S, Integrable (fun t : ℝ =>
          Complex.exp (↑(-2 * Real.pi * t * ξ) * Complex.I) •
            (Icc a (a + r)).indicator (pwEval S H) t) volume := fun H => by
        have hgi := (memLp_fourier_ind_pwEval a r hS H).1
        refine hgi.norm.mono'
          ((by fun_prop : Measurable fun t : ℝ =>
            Complex.exp (↑(-2 * Real.pi * t * ξ) * Complex.I)).aestronglyMeasurable.smul
            hgi.aestronglyMeasurable)
          (Eventually.of_forall fun t => by rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul])
      rw [← integral_add (hint_mul F) (hint_mul G)]; congr 1; funext t
      by_cases ht : t ∈ Icc a (a + r)
      · simp only [Set.indicator_of_mem ht, hpw t, smul_eq_mul]; ring
      · simp [Set.indicator_of_notMem ht]
    apply Lp.ext
    filter_upwards [(memLp_fourier_ind_pwEval a r hS (F + G)).2.2.coeFn_toLp,
      (memLp_fourier_ind_pwEval a r hS F).2.2.coeFn_toLp,
      (memLp_fourier_ind_pwEval a r hS G).2.2.coeFn_toLp,
      Lp.coeFn_add ((memLp_fourier_ind_pwEval a r hS F).2.2.toLp _)
        ((memLp_fourier_ind_pwEval a r hS G).2.2.toLp _)] with ξ h1 h2 h3 h4
    rw [h1, h4, Pi.add_apply, h2, h3, hFg_eq ξ]
  map_smul' c F := by
    have hpw : ∀ t : ℝ, pwEval S (c • F) t = c * pwEval S F t := fun t => by
      rw [← inner_expAtom_eq_pwEval hS, ← inner_expAtom_eq_pwEval hS, inner_smul_right]
    have hFg_eq : ∀ ξ : ℝ,
        𝓕 ((Icc a (a + r)).indicator (pwEval S (c • F))) ξ = c * 𝓕 ((Icc a (a + r)).indicator (pwEval S F)) ξ := by
      intro ξ; simp only [Real.fourier_real_eq_integral_exp_smul]; rw [← integral_const_mul]; congr 1; funext t
      by_cases ht : t ∈ Icc a (a + r)
      · simp only [Set.indicator_of_mem ht, hpw t, smul_eq_mul]; ring
      · simp [Set.indicator_of_notMem ht]
    apply Lp.ext
    filter_upwards [(memLp_fourier_ind_pwEval a r hS (c • F)).2.2.coeFn_toLp,
      (memLp_fourier_ind_pwEval a r hS F).2.2.coeFn_toLp,
      Lp.coeFn_smul c ((memLp_fourier_ind_pwEval a r hS F).2.2.toLp _)] with ξ h1 h2 h3
    simp only [RingHom.id_apply]; rw [h1, h3, Pi.smul_apply, smul_eq_mul, h2, hFg_eq ξ]

/-- **Fundamental Properties of the Concentration Operator `concOp a r S hS`:**
for every measurable `S` (`volume S < ∞`), `r ≥ 0`, and `F, G : PWSpec S`:
1. `⟪F, concOp a r S hS G⟫_ℂ = ∫ t in Icc a (a + r), starRingEnd ℂ (pwEval S F t) * pwEval S G t`;
2. `concOp a r S hS` is Hermitian (`LinearMap.IsSymmetric`);
3. `⟪F, concOp a r S hS F⟫_ℂ = concEnergy a r S F` (`0 ≤ concEnergy ≤ ‖F‖²`);
4. **Exact Plancherel-Defect Identity:**
   `‖concOp a r S hS F‖ ^ 2 + tailDefect a r S F = concEnergy a r S F`. -/
theorem concOp_properties {a r : ℝ} {S : Set ℝ} (hSm : MeasurableSet S) (hS : volume S < ∞) :
    (∀ F G : PWSpec S,
      ⟪F, concOp a r S hS G⟫_ℂ = ∫ t in Icc a (a + r), starRingEnd ℂ (pwEval S F t) * pwEval S G t ∂volume) ∧
    (concOp a r S hS).IsSymmetric ∧
    (∀ F : PWSpec S,
      ⟪F, concOp a r S hS F⟫_ℂ = (concEnergy a r S F : ℂ) ∧
      0 ≤ concEnergy a r S F ∧
      concEnergy a r S F ≤ ‖F‖ ^ 2 ∧
      ‖concOp a r S hS F‖ ^ 2 + tailDefect a r S F = concEnergy a r S F) := by
  have : IsFiniteMeasure (volume.restrict S) := ⟨by simpa using hS⟩
  let I : Set ℝ := Icc a (a + r)
  have hbil : ∀ F G : PWSpec S,
      ⟪F, concOp a r S hS G⟫_ℂ = ∫ t in I, starRingEnd ℂ (pwEval S F t) * pwEval S G t ∂volume := by
    intro F G
    let g : ℝ → ℂ := I.indicator (pwEval S G)
    have hg_cont : Continuous (pwEval S G) := continuous_pwEval hS G
    have hinner_coe : ⟪F, concOp a r S hS G⟫_ℂ = ∫ ξ in S, starRingEnd ℂ (F ξ) * 𝓕 g ξ ∂volume := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      have hcoe : ((concOp a r S hS G : PWSpec S) : ℝ → ℂ) =ᵐ[volume.restrict S] 𝓕 g := by
        unfold concOp; dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; exact MemLp.coeFn_toLp _
      filter_upwards [hcoe] with ξ hξ
      change inner ℂ (F ξ) ((concOp a r S hS G : ℝ → ℂ) ξ) = _; rw [hξ, RCLike.inner_apply, mul_comm]
    rw [hinner_coe]
    let μI : Measure ℝ := volume.restrict I
    let μS : Measure ℝ := volume.restrict S
    have hF1 : Integrable (F : ℝ → ℂ) μS := (Lp.memLp F).integrable one_le_two
    let K : ℝ × ℝ → ℂ := fun p =>
      starRingEnd ℂ (F p.2) * (Complex.exp (↑(-2 * Real.pi * p.1 * p.2) * Complex.I) * pwEval S G p.1)
    have hK_meas : AEStronglyMeasurable K (μI.prod μS) := by
      have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ => starRingEnd ℂ (F p.2)) (μI.prod μS) :=
        (continuous_star.comp_aestronglyMeasurable (Lp.aestronglyMeasurable F)).comp_snd
      have h2 : Measurable (fun p : ℝ × ℝ =>
          Complex.exp (↑(-2 * Real.pi * p.1 * p.2) * Complex.I) * pwEval S G p.1) :=
        ((by fun_prop : Measurable _).mul (hg_cont.measurable.comp measurable_fst))
      exact h1.mul h2.aestronglyMeasurable
    have hK_int : Integrable K (μI.prod μS) := by
      let B : ℝ := Real.sqrt (volume S).toReal * ‖G‖
      have h1 : Integrable (fun _ : ℝ => B) μI := integrableOn_const (by simp [I])
      have hdom : Integrable (fun p : ℝ × ℝ => B * ‖F p.2‖) (μI.prod μS) := h1.mul_prod hF1.norm
      refine hdom.mono' hK_meas (Eventually.of_forall fun p => ?_)
      dsimp only [K]; rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_exp_ofReal_mul_I, one_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (norm_pwEval_le hS G p.1) (norm_nonneg _)
    have hrhs : (∫ t : ℝ, starRingEnd ℂ (pwEval S F t) * pwEval S G t ∂μI) = ∫ t : ℝ, ∫ ξ : ℝ, K (t, ξ) ∂μS ∂μI := by
      congr 1; funext t
      have hconj : starRingEnd ℂ (pwEval S F t) =
          ∫ ξ : ℝ, starRingEnd ℂ (F ξ) * Complex.exp (↑(-2 * Real.pi * t * ξ) * Complex.I) ∂μS := by
        unfold pwEval; rw [← integral_conj]; congr 1; funext ξ; rw [map_mul, ← Complex.exp_conj]; congr 2
        have harg : (2 : ℂ) * ↑Real.pi * ↑t * ↑ξ * Complex.I =
            (((2 * Real.pi * t * ξ : ℝ) : ℂ)) * Complex.I := by push_cast; ring
        rw [harg, map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
      rw [hconj, ← integral_mul_const]; congr 1; funext ξ; dsimp only [K]; ring
    rw [hrhs, integral_integral_swap hK_int]; congr 1; funext ξ; dsimp only [K]; rw [integral_const_mul]; congr 1
    rw [Real.fourier_real_eq_integral_exp_smul]
    have hpt : (fun t : ℝ => Complex.exp (↑(-2 * Real.pi * t * ξ) * Complex.I) • g t) =
        I.indicator (fun t : ℝ => Complex.exp (↑(-2 * Real.pi * t * ξ) * Complex.I) * pwEval S G t) := by
      funext t; dsimp only [g]; by_cases ht : t ∈ I <;> simp [ht]
    rw [hpt, integral_indicator measurableSet_Icc]
  have hsymm : (concOp a r S hS).IsSymmetric := by
    intro F G; rw [← inner_conj_symm (concOp a r S hS F) G, hbil G F, hbil F G, ← integral_conj]; congr 1; funext t
    rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
  refine ⟨hbil, hsymm, fun F => ?_⟩
  have hQ_nn : 0 ≤ concEnergy a r S F := integral_nonneg fun _ => sq_nonneg _
  have hpl := pwEval_plancherel hSm hS F
  have hQ_le : concEnergy a r S F ≤ ‖F‖ ^ 2 := by
    unfold concEnergy; rw [← hpl.2]
    exact setIntegral_le_integral hpl.1 (Eventually.of_forall fun _ => sq_nonneg _)
  have hg_cont : Continuous (pwEval S F) := continuous_pwEval hS F
  have hdiag : ⟪F, concOp a r S hS F⟫_ℂ = (concEnergy a r S F : ℂ) := by
    rw [hbil F F]; unfold concEnergy
    have hint_I : Integrable (fun t : ℝ => ‖pwEval S F t‖ ^ 2) (volume.restrict I) :=
      (hg_cont.norm.pow 2).continuousOn.integrableOn_compact (K := I) (μ := volume) isCompact_Icc
    have hc := Complex.ofRealCLM.integral_comp_comm hint_I
    change (∫ t in I, ((‖pwEval S F t‖ ^ 2 : ℝ) : ℂ) ∂volume) = ((∫ t in I, ‖pwEval S F t‖ ^ 2 ∂volume : ℝ) : ℂ) at hc
    rw [← hc]; congr 1; funext t; rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  refine ⟨hdiag, hQ_nn, hQ_le, ?_⟩
  let g : ℝ → ℂ := I.indicator (pwEval S F)
  have hm := memLp_fourier_ind_pwEval a r hS F
  have hpl_g := (plancherel_L1_inter_L2 hm.1 hm.2.1).1
  have hQ_eq : concEnergy a r S F = ∫ η : ℝ, ‖𝓕 g η‖ ^ 2 ∂volume := by
    rw [hpl_g.2]; unfold concEnergy
    have hind : (fun t : ℝ => ‖g t‖ ^ 2) = I.indicator (fun t : ℝ => ‖pwEval S F t‖ ^ 2) := by
      funext t; dsimp only [g]; by_cases ht : t ∈ I <;> simp [ht]
    rw [hind, integral_indicator measurableSet_Icc]
  have hnorm_AF : ‖concOp a r S hS F‖ ^ 2 = ∫ ξ in S, ‖𝓕 g ξ‖ ^ 2 ∂volume := by
    have hre : ‖concOp a r S hS F‖ ^ 2 = RCLike.re ⟪concOp a r S hS F, concOp a r S hS F⟫_ℂ := by
      rw [inner_self_eq_norm_sq]
    rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
    refine integral_congr_ae ?_
    have hcoe : ((concOp a r S hS F : PWSpec S) : ℝ → ℂ) =ᵐ[volume.restrict S] 𝓕 g := by
      unfold concOp; dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; exact MemLp.coeFn_toLp _
    filter_upwards [hcoe] with ξ hξ
    rw [inner_self_eq_norm_sq_to_K, RCLike.re_to_complex, hξ]; norm_cast
  rw [hnorm_AF, hQ_eq, ← integral_add_compl hSm hpl_g.1]; congr 1; unfold tailDefect
  exact setIntegral_congr_fun hSm.compl fun η _ => by rw [fourier_ind_pwEval_eq a r hS F η]

private lemma integral_Ioi_inv_sq {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun z : ℝ => (1 : ℝ) / z ^ 2) (Ioi c) volume ∧
    (∫ z in Ioi c, (1 : ℝ) / z ^ 2 ∂volume = 1 / c) ∧
    (∫⁻ z in Ioi c, ENNReal.ofReal (1 / z ^ 2) ∂volume = ENNReal.ofReal (1 / c)) := by
  have hcongr : ∀ z ∈ Ioi c, (1 : ℝ) / z ^ 2 = z ^ (-2 : ℝ) := fun z hz => by
    have hz_pos : 0 < z := lt_trans hc hz
    rw [Real.rpow_neg hz_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
  have hi : IntegrableOn (fun z : ℝ => (1 : ℝ) / z ^ 2) (Ioi c) volume :=
    (integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (c := c) (by norm_num) hc).congr_fun
      (fun z hz => (hcongr z hz).symm) measurableSet_Ioi
  have hval : ∫ z in Ioi c, (1 : ℝ) / z ^ 2 ∂volume = 1 / c := by
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      integral_Ioi_rpow_of_lt (a := (-2 : ℝ)) (c := c) (by norm_num) hc]
    norm_num; rw [Real.rpow_neg_one]
  exact ⟨hi, hval, by
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => by positivity), hval]⟩

/-- **Single-Interval Boundary Trace-Defect Bound (`single_interval_boundary_defect_le`):**
for any closed interval `[u, v]` (`u ≤ v`), any `a : ℝ`, and any `r ≥ 1`,
`∫ η in (Icc u v)ᶜ, ∫ ξ in Icc u v, ‖intervalKernel a r (η - ξ)‖² dξ dη ≤ (4 + 2 * log (1 + (v - u))) * (1 + log r)`. -/
theorem single_interval_boundary_defect_le {u v a r : ℝ} (huv : u ≤ v) (hr : 1 ≤ r) :
    ∫⁻ η in (Icc u v)ᶜ, ∫⁻ ξ in Icc u v, ‖intervalKernel a r (η - ξ)‖ₑ ^ (2 : ℝ) ∂volume ∂volume ≤
      ENNReal.ofReal ((4 + 2 * Real.log (1 + (v - u))) * (1 + Real.log r)) := by
  have hr_pos : 0 < r := by linarith
  let L : ℝ := v - u
  have hL : 0 ≤ L := sub_nonneg.mpr huv
  have hhalf_int : ∀ (M : ℝ), 0 ≤ M → ∫⁻ x in Icc (0 : ℝ) M, ∫⁻ y in Ioi (0 : ℝ),
          ENNReal.ofReal (min (r ^ 2) (1 / (x + y) ^ 2)) ∂volume ∂volume ≤
        ENNReal.ofReal (2 + Real.log (1 + r * M)) := by
    intro M hM
    have hinner : ∀ x : ℝ, 0 ≤ x → ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (min (r ^ 2) (1 / (x + y) ^ 2)) ∂volume ≤
          ENNReal.ofReal (if x ≤ 1 / r then 2 * r else 1 / x) := by
      intro x hx
      by_cases hx_le : x ≤ 1 / r
      · simp only [hx_le, ↓reduceIte]
        have hsplit_set : Ioi (0 : ℝ) = Ioc 0 (1 / r - x) ∪ Ioi (1 / r - x) := by
          ext y; simp only [mem_Ioi, mem_union, mem_Ioc]
          exact ⟨fun hy => by by_cases h : y ≤ 1 / r - x; exact Or.inl ⟨hy, h⟩; exact Or.inr (not_le.mp h),
            by rintro (⟨hy, _⟩ | hy); exact hy; linarith⟩
        rw [hsplit_set]
        have hpart1 : ∫⁻ y in Ioc (0 : ℝ) (1 / r - x),
            ENNReal.ofReal (min (r ^ 2) (1 / (x + y) ^ 2)) ∂volume ≤ ENNReal.ofReal r := by
          calc
            ∫⁻ y in Ioc (0 : ℝ) (1 / r - x), ENNReal.ofReal (min (r ^ 2) (1 / (x + y) ^ 2)) ∂volume
              ≤ ∫⁻ _ in Ioc (0 : ℝ) (1 / r - x), ENNReal.ofReal (r ^ 2) ∂volume :=
                lintegral_mono fun y => ENNReal.ofReal_le_ofReal (min_le_left _ _)
            _ = ENNReal.ofReal (r ^ 2 * (1 / r - x)) := by
                rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_mul (sq_nonneg r)]
            _ ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal (by
                have : r ^ 2 * (1 / r - x) = r - r ^ 2 * x := by field_simp
                nlinarith)
        have hpart2 : ∫⁻ y in Ioi (1 / r - x),
            ENNReal.ofReal (min (r ^ 2) (1 / (x + y) ^ 2)) ∂volume ≤ ENNReal.ofReal r := by
          have hmp : MeasurePreserving (fun y : ℝ => x + y) (volume.restrict (Ioi (1 / r - x)))
              (volume.restrict (Ioi (1 / r))) := by
            have h1 := (measurePreserving_add_left (volume : Measure ℝ) x).restrict_preimage
              (s := Ioi (1 / r)) measurableSet_Ioi
            have hpre : (fun y : ℝ => x + y) ⁻¹' Ioi (1 / r) = Ioi (1 / r - x) := by ext y; simp
            simpa [hpre] using h1
          have hint_inv : ∫⁻ y in Ioi (1 / r - x), ENNReal.ofReal (1 / (x + y) ^ 2) ∂volume = ENNReal.ofReal r := by
            rw [hmp.lintegral_comp (f := fun z : ℝ => ENNReal.ofReal (1 / z ^ 2)) (by fun_prop),
              (integral_Ioi_inv_sq (by positivity : (0 : ℝ) < 1 / r)).2.2, one_div_one_div]
          rw [← hint_inv]
          exact lintegral_mono fun y => ENNReal.ofReal_le_ofReal (min_le_right _ _)
        calc
          _ ≤ (∫⁻ y in Ioc 0 (1 / r - x), ENNReal.ofReal (min (r ^ 2) (1 / (x + y) ^ 2)) ∂volume) +
              (∫⁻ y in Ioi (1 / r - x), ENNReal.ofReal (min (r ^ 2) (1 / (x + y) ^ 2)) ∂volume) :=
              lintegral_union_le _ _ _
          _ ≤ ENNReal.ofReal r + ENNReal.ofReal r := add_le_add hpart1 hpart2
          _ = ENNReal.ofReal (2 * r) := by rw [← ENNReal.ofReal_add hr_pos.le hr_pos.le]; ring_nf
      · simp only [hx_le, ↓reduceIte]
        have hx_pos : 0 < x := lt_trans (by positivity) (not_le.mp hx_le)
        have hmp : MeasurePreserving (fun y : ℝ => x + y) (volume.restrict (Ioi (0 : ℝ)))
            (volume.restrict (Ioi x)) := by
          have h1 := (measurePreserving_add_left (volume : Measure ℝ) x).restrict_preimage
            (s := Ioi x) measurableSet_Ioi
          have hpre : (fun y : ℝ => x + y) ⁻¹' Ioi x = Ioi (0 : ℝ) := by ext y; simp
          simpa [hpre] using h1
        have hint_inv : ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (1 / (x + y) ^ 2) ∂volume = ENNReal.ofReal (1 / x) := by
          rw [hmp.lintegral_comp (f := fun z : ℝ => ENNReal.ofReal (1 / z ^ 2)) (by fun_prop),
            (integral_Ioi_inv_sq hx_pos).2.2]
        rw [← hint_inv]
        exact lintegral_mono fun y => ENNReal.ofReal_le_ofReal (min_le_right _ _)
    calc
      ∫⁻ x in Icc (0 : ℝ) M, ∫⁻ y in Ioi (0 : ℝ),
          ENNReal.ofReal (min (r ^ 2) (1 / (x + y) ^ 2)) ∂volume ∂volume
        ≤ ∫⁻ x in Icc (0 : ℝ) M, ENNReal.ofReal (if x ≤ 1 / r then 2 * r else 1 / x) ∂volume := by
          refine setLIntegral_mono_ae ?_ ?_
          · exact ((Measurable.ite (p := fun x : ℝ => x ≤ 1 / r) measurableSet_Iic measurable_const
              (measurable_const.div measurable_id)).ennreal_ofReal).aemeasurable
          · refine Eventually.of_forall fun x hx => hinner x hx.1
      _ ≤ ENNReal.ofReal (2 + Real.log (1 + r * M)) := by
          by_cases hM_le : M ≤ 1 / r
          · calc
              ∫⁻ x in Icc (0 : ℝ) M, ENNReal.ofReal (if x ≤ 1 / r then 2 * r else 1 / x) ∂volume
                ≤ ∫⁻ _ in Icc (0 : ℝ) M, ENNReal.ofReal (2 * r) ∂volume := by
                  refine setLIntegral_mono (by fun_prop) fun x hx => ?_
                  simp only [le_trans hx.2 hM_le, ↓reduceIte, le_rfl]
              _ = ENNReal.ofReal (2 * r * M) := by
                  rw [setLIntegral_const, Real.volume_Icc, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
              _ ≤ ENNReal.ofReal (2 + Real.log (1 + r * M)) := by
                  refine ENNReal.ofReal_le_ofReal ?_
                  have h1 : r * M ≤ 1 := (le_div_iff₀ hr_pos).mp hM_le |> fun h => by linarith
                  have hlog : 0 ≤ Real.log (1 + r * M) := Real.log_nonneg (by nlinarith)
                  linarith
          · push Not at hM_le
            have hsplit : Icc (0 : ℝ) M = Icc 0 (1 / r) ∪ Ioc (1 / r) M := by
              ext x; simp only [mem_Icc, mem_union, mem_Ioc]; constructor
              · intro hx; by_cases h : x ≤ 1 / r
                · exact Or.inl ⟨hx.1, h⟩
                · exact Or.inr ⟨not_le.mp h, hx.2⟩
              · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
                · exact ⟨h1, le_trans h2 hM_le.le⟩
                · exact ⟨by linarith [show (0 : ℝ) < 1 / r by positivity], h2⟩
            rw [hsplit]
            have hu_le := lintegral_union_le (μ := volume) (s := Icc 0 (1 / r)) (t := Ioc (1 / r) M)
              (f := fun x => ENNReal.ofReal (if x ≤ 1 / r then 2 * r else 1 / x))
            have hp1 : ∫⁻ x in Icc (0 : ℝ) (1 / r),
                ENNReal.ofReal (if x ≤ 1 / r then 2 * r else 1 / x) ∂volume = ENNReal.ofReal 2 := by
              have hcongr : ∀ x ∈ Icc (0 : ℝ) (1 / r),
                  ENNReal.ofReal (if x ≤ 1 / r then 2 * r else 1 / x) = ENNReal.ofReal (2 * r) := by
                intro x hx; simp only [hx.2, ↓reduceIte]
              rw [setLIntegral_congr_fun measurableSet_Icc hcongr, setLIntegral_const,
                Real.volume_Icc, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
              congr 1; field_simp
            have hp2 : ∫⁻ x in Ioc (1 / r) M,
                ENNReal.ofReal (if x ≤ 1 / r then 2 * r else 1 / x) ∂volume ≤
                ENNReal.ofReal (Real.log (1 + r * M)) := by
              have hcongr : ∀ x ∈ Ioc (1 / r) M,
                  ENNReal.ofReal (if x ≤ 1 / r then 2 * r else 1 / x) = ENNReal.ofReal (1 / x) := by
                intro x hx; simp only [not_le.mpr hx.1, ↓reduceIte]
              rw [setLIntegral_congr_fun measurableSet_Ioc hcongr]
              have hint_i : IntegrableOn (fun x : ℝ => (1 / x : ℝ)) (Ioc (1 / r) M) volume := by
                have hc : ContinuousOn (fun x : ℝ => (1 / x : ℝ)) (Icc (1 / r) M) :=
                  continuousOn_const.div continuousOn_id fun x hx =>
                    (lt_of_lt_of_le (by positivity) hx.1).ne'
                exact (hc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
              rw [← ofReal_integral_eq_lintegral_ofReal hint_i (by
                filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
                have : 0 < x := lt_trans (by positivity) hx.1; positivity)]
              rw [← intervalIntegral.integral_of_le hM_le.le]
              have hlog_eq : ∫ x in (1 / r)..M, (1 / x : ℝ) = Real.log (M / (1 / r)) := by
                have hinv := integral_inv_of_pos (a := 1 / r) (b := M) (by positivity)
                  (lt_trans (by positivity) hM_le)
                simpa [one_div] using hinv
              rw [hlog_eq]
              have hM_pos : 0 < M := lt_trans (by positivity) hM_le
              refine ENNReal.ofReal_le_ofReal (Real.log_le_log (by positivity) ?_)
              have hdiv : M / (1 / r) = r * M := by field_simp
              linarith
            calc
              _ ≤ (∫⁻ x in Icc (0 : ℝ) (1 / r), ENNReal.ofReal (if x ≤ 1 / r then 2 * r else 1 / x) ∂volume) +
                  (∫⁻ x in Ioc (1 / r) M, ENNReal.ofReal (if x ≤ 1 / r then 2 * r else 1 / x) ∂volume) := hu_le
              _ ≤ ENNReal.ofReal 2 + ENNReal.ofReal (Real.log (1 + r * M)) := add_le_add hp1.le hp2
              _ = ENNReal.ofReal (2 + Real.log (1 + r * M)) := by
                  rw [← ENNReal.ofReal_add (by norm_num) (Real.log_nonneg (by nlinarith))]
  have hcompl : (Icc u v)ᶜ = Iio u ∪ Ioi v := by
    ext η; simp only [mem_compl_iff, mem_Icc, mem_union, mem_Iio, mem_Ioi, not_and_or, not_le]
  have hbound_ker_ne : ∀ η ξ : ℝ, η ≠ ξ →
      ‖intervalKernel a r (η - ξ)‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (min (r ^ 2) (1 / (η - ξ) ^ 2)) := by
    intro η ξ hne
    have h0 : η - ξ ≠ 0 := sub_ne_zero.mpr hne
    have hker := norm_intervalKernel_le (a := a) hr_pos.le (η - ξ)
    have hpow : ‖intervalKernel a r (η - ξ)‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖intervalKernel a r (η - ξ)‖ ^ 2) := by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)]; norm_cast
    rw [hpow]; refine ENNReal.ofReal_le_ofReal
      (le_min (sq_le_sq' (by linarith [norm_nonneg (intervalKernel a r (η - ξ))]) hker.1) ?_)
    have hpi : (1 : ℝ) ≤ Real.pi := le_trans (by norm_num) Real.two_le_pi
    have h1 : ‖intervalKernel a r (η - ξ)‖ ≤ 1 / |η - ξ| := le_trans (hker.2 h0) (by
      rw [div_le_div_iff₀ (by positivity) (abs_pos.mpr h0)]; nlinarith [abs_pos.mpr h0])
    have hnn : (0 : ℝ) ≤ 1 / |η - ξ| := by positivity
    simpa [div_pow, sq_abs] using sq_le_sq' (by linarith [norm_nonneg (intervalKernel a r (η - ξ))]) h1
  have hmeas_min : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (min (r ^ 2) (1 / (p.1 - p.2) ^ 2))) := by fun_prop
  have hside : ∀ (E : Set ℝ) (fX fY : ℝ → ℝ),
      MeasurableSet E → (∀ η ∈ E, ∀ ξ ∈ Icc u v, η ≠ ξ) →
      MeasurePreserving fX (volume.restrict (Icc 0 L)) (volume.restrict (Icc u v)) →
      MeasurePreserving fY (volume.restrict (Ioi (0 : ℝ))) (volume.restrict E) →
      (∀ x y : ℝ, (fY y - fX x) ^ 2 = (x + y) ^ 2) →
      ∫⁻ η in E, ∫⁻ ξ in Icc u v, ‖intervalKernel a r (η - ξ)‖ₑ ^ (2 : ℝ) ∂volume ∂volume ≤
        ENNReal.ofReal (2 + Real.log (1 + r * L)) := by
    intro E fX fY _ hne hmpX hmpY hsq
    have hle1 : ∫⁻ η in E, ∫⁻ ξ in Icc u v, ‖intervalKernel a r (η - ξ)‖ₑ ^ (2 : ℝ) ∂volume ∂volume ≤
        ∫⁻ η in E, ∫⁻ ξ in Icc u v, ENNReal.ofReal (min (r ^ 2) (1 / (η - ξ) ^ 2)) ∂volume ∂volume :=
      setLIntegral_mono_ae hmeas_min.lintegral_prod_right'.aemeasurable (Eventually.of_forall fun η hη =>
        setLIntegral_mono_ae (by fun_prop : Measurable fun ξ : ℝ =>
          ENNReal.ofReal (min (r ^ 2) (1 / (η - ξ) ^ 2))).aemeasurable
          (Eventually.of_forall fun ξ hξ => hbound_ker_ne η ξ (hne η hη ξ hξ)))
    have hswap : ∫⁻ η in E, ∫⁻ ξ in Icc u v, ENNReal.ofReal (min (r ^ 2) (1 / (η - ξ) ^ 2)) ∂volume ∂volume =
        ∫⁻ x in Icc (0 : ℝ) L, ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (min (r ^ 2) (1 / (x + y) ^ 2)) ∂volume ∂volume := by
      have hmeas_out : Measurable (fun ξ : ℝ => ∫⁻ η in E,
          ENNReal.ofReal (min (r ^ 2) (1 / (η - ξ) ^ 2)) ∂volume) :=
        (hmeas_min.comp measurable_swap).lintegral_prod_right'
      rw [lintegral_lintegral_swap hmeas_min.aemeasurable, ← hmpX.lintegral_comp hmeas_out]
      refine setLIntegral_congr_fun measurableSet_Icc fun x _ => ?_
      rw [← hmpY.lintegral_comp (by fun_prop : Measurable fun η : ℝ =>
        ENNReal.ofReal (min (r ^ 2) (1 / (η - fX x) ^ 2)))]
      exact setLIntegral_congr_fun measurableSet_Ioi fun y _ => by rw [hsq x y]
    exact le_trans hle1 (hswap ▸ hhalf_int L hL)
  have hright := hside (Ioi v) (fun x => v - x) (fun y => v + y) measurableSet_Ioi
    (fun η hη ξ hξ => by linarith [mem_Ioi.mp hη, hξ.2])
    (by have h := (Measure.measurePreserving_sub_left (volume : Measure ℝ) v).restrict_preimage
          (s := Icc u v) measurableSet_Icc
        have hpre : (fun x : ℝ => v - x) ⁻¹' Icc u v = Icc 0 L := by ext x; simp [L]
        simpa [hpre] using h)
    (by have h := (measurePreserving_add_left (volume : Measure ℝ) v).restrict_preimage
          (s := Ioi v) measurableSet_Ioi
        have hpre : (fun y : ℝ => v + y) ⁻¹' Ioi v = Ioi (0 : ℝ) := by ext y; simp
        simpa [hpre] using h)
    (fun x y => by ring)
  have hleft := hside (Iio u) (fun x => u + x) (fun y => u - y) measurableSet_Iio
    (fun η hη ξ hξ => by linarith [mem_Iio.mp hη, hξ.1])
    (by have h := (measurePreserving_add_left (volume : Measure ℝ) u).restrict_preimage
          (s := Icc u v) measurableSet_Icc
        have hpre : (fun x : ℝ => u + x) ⁻¹' Icc u v = Icc 0 L := by ext x; simp [L]
        simpa [hpre] using h)
    (by have h := (Measure.measurePreserving_sub_left (volume : Measure ℝ) u).restrict_preimage
          (s := Iio u) measurableSet_Iio
        have hpre : (fun y : ℝ => u - y) ⁻¹' Iio u = Ioi (0 : ℝ) := by ext y; simp
        simpa [hpre] using h)
    (fun x y => by ring)
  rw [hcompl]
  calc
    ∫⁻ η in Iio u ∪ Ioi v, ∫⁻ ξ in Icc u v, ‖intervalKernel a r (η - ξ)‖ₑ ^ (2 : ℝ) ∂volume ∂volume
      ≤ (∫⁻ η in Iio u, ∫⁻ ξ in Icc u v, ‖intervalKernel a r (η - ξ)‖ₑ ^ (2 : ℝ) ∂volume ∂volume) +
        (∫⁻ η in Ioi v, ∫⁻ ξ in Icc u v, ‖intervalKernel a r (η - ξ)‖ₑ ^ (2 : ℝ) ∂volume ∂volume) :=
        lintegral_union_le _ _ _
    _ ≤ ENNReal.ofReal (2 + Real.log (1 + r * L)) + ENNReal.ofReal (2 + Real.log (1 + r * L)) :=
        add_le_add hleft hright
    _ = ENNReal.ofReal (4 + 2 * Real.log (1 + r * L)) := by
        rw [← ENNReal.ofReal_add (by linarith [Real.log_nonneg (by nlinarith : 1 ≤ 1 + r * L)])
          (by linarith [Real.log_nonneg (by nlinarith : 1 ≤ 1 + r * L)])]; congr 1; ring
    _ ≤ ENNReal.ofReal ((4 + 2 * Real.log (1 + L)) * (1 + Real.log r)) := ENNReal.ofReal_le_ofReal (by
        have hlog_sub : Real.log (1 + r * L) ≤ Real.log r + Real.log (1 + L) := by
          rw [← Real.log_mul hr_pos.ne' (by linarith)]; exact Real.log_le_log (by nlinarith) (by nlinarith)
        nlinarith [Real.log_nonneg (by linarith : 1 ≤ 1 + L), Real.log_nonneg hr])

/-- **Multi-Band Logarithmic Boundary Defect Bound (`multiband_boundary_defect_le_log`):**
for EVERY finite multi-band union `B : List Band`, there is an explicit constant `C_B ≥ 0` such
that for ALL `a : ℝ` and ALL `r ≥ 1`,
`∫⁻ η in (bandSet B)ᶜ, ∫⁻ ξ in bandSet B, ‖intervalKernel a r (η - ξ)‖ₑ ^ 2 ≤ ENNReal.ofReal (C_B * (1 + log r))`. -/
theorem multiband_boundary_defect_le_log (B : List Band) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a r : ℝ), 1 ≤ r → ∫⁻ η in (bandSet B)ᶜ, ∫⁻ ξ in bandSet B,
          ‖intervalKernel a r (η - ξ)‖ₑ ^ (2 : ℝ) ∂volume ∂volume ≤
        ENNReal.ofReal (C * (1 + Real.log r)) := by
  let C : ℝ := (B.map fun b => 4 + 2 * Real.log (1 + (b.hi - b.lo))).sum
  have hC_nn : 0 ≤ C := by
    dsimp only [C]
    induction B with
    | nil => simp
    | cons b bs ih =>
      simp only [List.map_cons, List.sum_cons]
      have hlog : 0 ≤ Real.log (1 + (b.hi - b.lo)) := Real.log_nonneg (by linarith [b.hle])
      linarith
  refine ⟨C, hC_nn, fun a r hr => ?_⟩
  have hsum_le : ∀ L : List Band, (∀ b ∈ L, b ∈ B) → ∫⁻ η in (bandSet B)ᶜ, ∫⁻ ξ in bandSet L,
          ‖intervalKernel a r (η - ξ)‖ₑ ^ (2 : ℝ) ∂volume ∂volume ≤
        ENNReal.ofReal (((L.map fun b => 4 + 2 * Real.log (1 + (b.hi - b.lo))).sum) * (1 + Real.log r)) := by
    intro L hLB
    induction L with
    | nil =>
      simp [bandSet]
    | cons b bs ih =>
      have hbB : b ∈ B := hLB b (List.mem_cons_self ..)
      have hbsB : ∀ x ∈ bs, x ∈ B := fun x hx => hLB x (List.mem_cons_of_mem b hx)
      have hsub_compl : (bandSet B)ᶜ ⊆ (Icc b.lo b.hi)ᶜ := by
        intro η hη hmem
        exact hη (by rw [bandSet]; exact Set.mem_iUnion₂.mpr ⟨b, hbB, hmem⟩)
      have hband_cons : bandSet (b :: bs) = Icc b.lo b.hi ∪ bandSet bs := by ext ξ; simp [bandSet]
      have hsplit : ∫⁻ η in (bandSet B)ᶜ, ∫⁻ ξ in bandSet (b :: bs),
            ‖intervalKernel a r (η - ξ)‖ₑ ^ (2 : ℝ) ∂volume ∂volume ≤
          (∫⁻ η in (bandSet B)ᶜ, ∫⁻ ξ in Icc b.lo b.hi,
              ‖intervalKernel a r (η - ξ)‖ₑ ^ (2 : ℝ) ∂volume ∂volume) +
          (∫⁻ η in (bandSet B)ᶜ, ∫⁻ ξ in bandSet bs,
              ‖intervalKernel a r (η - ξ)‖ₑ ^ (2 : ℝ) ∂volume ∂volume) := by
        rw [← lintegral_add_left']
        · refine lintegral_mono fun η => ?_
          rw [hband_cons]; exact lintegral_union_le _ _ _
        · have hmeas : Measurable (fun p : ℝ × ℝ => ‖intervalKernel a r (p.1 - p.2)‖ₑ ^ (2 : ℝ)) := by
            have hc : Continuous (fun ω : ℝ => intervalKernel a r ω) := by
              unfold intervalKernel
              refine continuous_of_dominated (bound := fun _ => (1 : ℝ))
                (fun ω => (by fun_prop : Measurable _).aestronglyMeasurable)
                (fun ω => Eventually.of_forall fun t => by
                  have heq : -(2 * Real.pi * t * ω * Complex.I) =
                      ((-(2 * Real.pi * t * ω) : ℝ) : ℂ) * Complex.I := by push_cast; ring
                  rw [heq, Complex.norm_exp_ofReal_mul_I])
                (integrableOn_const (by simp))
                (Eventually.of_forall fun t => by fun_prop)
            exact (((hc.comp (continuous_fst.sub continuous_snd)).enorm).measurable.pow_const (2 : ℝ))
          exact hmeas.lintegral_prod_right'.aemeasurable
      have hb_part : ∫⁻ η in (bandSet B)ᶜ, ∫⁻ ξ in Icc b.lo b.hi,
            ‖intervalKernel a r (η - ξ)‖ₑ ^ (2 : ℝ) ∂volume ∂volume ≤
          ENNReal.ofReal ((4 + 2 * Real.log (1 + (b.hi - b.lo))) * (1 + Real.log r)) :=
        le_trans (lintegral_mono_set hsub_compl) (single_interval_boundary_defect_le b.hle hr)
      have hbs_part := ih hbsB
      have hnn1 : 0 ≤ (4 + 2 * Real.log (1 + (b.hi - b.lo))) * (1 + Real.log r) := by
        have h1 : 0 ≤ Real.log (1 + (b.hi - b.lo)) := Real.log_nonneg (by linarith [b.hle])
        have h2 : 0 ≤ Real.log r := Real.log_nonneg hr
        nlinarith
      have hnn2 : 0 ≤ ((bs.map fun x => 4 + 2 * Real.log (1 + (x.hi - x.lo))).sum) * (1 + Real.log r) := by
        have hsum_nn : ∀ M : List Band, 0 ≤ (M.map fun x => 4 + 2 * Real.log (1 + (x.hi - x.lo))).sum := by
          intro M
          induction M with
          | nil => simp
          | cons y ys ihy =>
            simp only [List.map_cons, List.sum_cons]
            linarith [Real.log_nonneg (by linarith [y.hle] : (1 : ℝ) ≤ 1 + (y.hi - y.lo))]
        exact mul_nonneg (hsum_nn bs) (by linarith [Real.log_nonneg hr])
      calc
        _ ≤ _ := hsplit
        _ ≤ ENNReal.ofReal ((4 + 2 * Real.log (1 + (b.hi - b.lo))) * (1 + Real.log r)) +
            ENNReal.ofReal (((bs.map fun x => 4 + 2 * Real.log (1 + (x.hi - x.lo))).sum) *
              (1 + Real.log r)) := add_le_add hb_part hbs_part
        _ = ENNReal.ofReal (((4 + 2 * Real.log (1 + (b.hi - b.lo))) +
              (bs.map fun x => 4 + 2 * Real.log (1 + (x.hi - x.lo))).sum) * (1 + Real.log r)) := by
            rw [← ENNReal.ofReal_add hnn1 hnn2]; congr 1; ring
        _ = _ := by simp only [List.map_cons, List.sum_cons]
  exact hsum_le B (fun _ h => h)

/-- **Bessel Bounds for Finite Orthonormal Families (`sum_concEnergy_and_tailDefect_le_of_orthonormal`):**
for any finite orthonormal family `{v_i}_{i : Fin N}` in `PWSpec (bandSet B)` and `r ≥ 1`,
1. `∑ i, concEnergy a r (bandSet B) (v i) ≤ r * (volume (bandSet B)).toReal`;
2. `∑ i, tailDefect a r (bandSet B) (v i) ≤ C * (1 + log r)` whenever the boundary integral is
   bounded by `ENNReal.ofReal (C * (1 + log r))`. -/
theorem sum_concEnergy_and_tailDefect_le_of_orthonormal {B : List Band} {a r C : ℝ}
    (hr : 1 ≤ r) (hC : 0 ≤ C)
    (hbd : ∫⁻ η in (bandSet B)ᶜ, ∫⁻ ξ in bandSet B,
        ‖intervalKernel a r (η - ξ)‖ₑ ^ (2 : ℝ) ∂volume ∂volume ≤
      ENNReal.ofReal (C * (1 + Real.log r)))
    {N : ℕ} {v : Fin N → PWSpec (bandSet B)} (hv : Orthonormal ℂ v) :
    (∑ i : Fin N, concEnergy a r (bandSet B) (v i) ≤ r * (volume (bandSet B)).toReal) ∧
    (∑ i : Fin N, tailDefect a r (bandSet B) (v i) ≤ C * (1 + Real.log r)) := by
  have hr0 : 0 ≤ r := by linarith
  have hS : volume (bandSet B) < ∞ := volume_bandSet_lt_top B
  have hSm : MeasurableSet (bandSet B) := measurableSet_bandSet B
  constructor
  · unfold concEnergy
    have hint : ∀ i : Fin N,
        IntegrableOn (fun t : ℝ => ‖pwEval (bandSet B) (v i) t‖ ^ 2) (Icc a (a + r)) volume :=
      fun i => ((continuous_pwEval hS (v i)).norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc
    rw [← integral_finsetSum _ fun i _ => hint i]
    calc
      ∫ t in Icc a (a + r), ∑ i : Fin N, ‖pwEval (bandSet B) (v i) t‖ ^ 2 ∂volume
        ≤ ∫ _ in Icc a (a + r), (volume (bandSet B)).toReal ∂volume := by
          refine setIntegral_mono_on (integrable_finsetSum _ fun i _ => hint i)
            (integrableOn_const (by simp)) measurableSet_Icc fun t _ => ?_
          have hbes := hv.sum_inner_products_le (s := Finset.univ) (expAtom (bandSet B) hS t)
          have hlhs : ∑ i : Fin N, ‖pwEval (bandSet B) (v i) t‖ ^ 2 =
              ∑ i : Fin N, ‖⟪v i, expAtom (bandSet B) hS t⟫_ℂ‖ ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← inner_expAtom_eq_pwEval hS (v i) t, ← norm_inner_symm]
          rw [hlhs, ← norm_sq_expAtom hS t]; exact hbes
      _ = r * (volume (bandSet B)).toReal := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, add_sub_cancel_left,
            ENNReal.toReal_ofReal hr0]
  · -- Tail defect via `kerAtom` + Bessel + `ENNReal.toReal`!
    have hker_norm_sq : ∀ η : ℝ,
        ‖kerAtom a r hr0 (bandSet B) hS η‖ ^ 2 =
          (∫⁻ ξ in bandSet B, ‖intervalKernel a r (η - ξ)‖ₑ ^ (2 : ℝ) ∂volume).toReal := by
      intro η
      have : IsFiniteMeasure (volume.restrict (bandSet B)) := ⟨by simpa using hS⟩
      have hre : ‖kerAtom a r hr0 (bandSet B) hS η‖ ^ 2 =
          ∫ ξ in bandSet B, ‖intervalKernel a r (η - ξ)‖ ^ 2 ∂volume := by
        have h1 : ‖kerAtom a r hr0 (bandSet B) hS η‖ ^ 2 =
            RCLike.re ⟪kerAtom a r hr0 (bandSet B) hS η, kerAtom a r hr0 (bandSet B) hS η⟫_ℂ := by
          rw [inner_self_eq_norm_sq]
        rw [h1, L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
        refine integral_congr_ae ?_
        have hcoe : ((kerAtom a r hr0 (bandSet B) hS η : PWSpec (bandSet B)) : ℝ → ℂ) =ᵐ[
            volume.restrict (bandSet B)]
            fun ξ => star (intervalKernel a r (η - ξ)) :=
          (memLp_kerAtom (a := a) hr0 hS η).coeFn_toLp
        filter_upwards [hcoe] with ξ hξ
        rw [inner_self_eq_norm_sq_to_K, RCLike.re_to_complex, hξ, norm_star]; norm_cast
      have hc : Continuous (fun ξ : ℝ => intervalKernel a r (η - ξ)) :=
        (continuous_intervalKernel a r).comp (continuous_const.sub continuous_id)
      have hint_sq : Integrable (fun ξ : ℝ => ‖intervalKernel a r (η - ξ)‖ ^ 2)
          (volume.restrict (bandSet B)) :=
        Integrable.of_bound (hc.norm.pow 2).aestronglyMeasurable (r ^ 2)
          (Eventually.of_forall fun ξ => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            exact sq_le_sq' (by linarith [norm_nonneg (intervalKernel a r (η - ξ))])
              (norm_intervalKernel_le hr0 (η - ξ)).1)
      rw [hre, ← ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _),
        ofReal_integral_eq_lintegral_ofReal hint_sq (Eventually.of_forall fun _ => sq_nonneg _)]
      congr 1
      refine setLIntegral_congr_fun hSm fun ξ _ => ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)]; norm_cast
    have htail_eq : ∀ i : Fin N,
        ENNReal.ofReal (tailDefect a r (bandSet B) (v i)) =
          ∫⁻ η in (bandSet B)ᶜ, ENNReal.ofReal (‖⟪v i, kerAtom a r hr0 (bandSet B) hS η⟫_ℂ‖ ^ 2) ∂volume := by
      intro i; unfold tailDefect
      have hm := memLp_fourier_ind_pwEval a r hS (v i)
      have hint_i : IntegrableOn (fun η : ℝ => ‖∫ ξ in bandSet B, (v i : ℝ → ℂ) ξ *
          intervalKernel a r (η - ξ) ∂volume‖ ^ 2) (bandSet B)ᶜ volume :=
        ((plancherel_L1_inter_L2 hm.1 hm.2.1).1.1.integrableOn (s := (bandSet B)ᶜ)).congr_fun
          (fun η _ => by dsimp only; rw [fourier_ind_pwEval_eq a r hS (v i) η]) hSm.compl
      rw [ofReal_integral_eq_lintegral_ofReal hint_i (Eventually.of_forall fun _ => sq_nonneg _)]
      refine setLIntegral_congr_fun hSm.compl fun η _ => ?_
      rw [← inner_kerAtom_eq hr0 hS (v i) η, ← norm_inner_symm]
    have hsum_enn : ENNReal.ofReal (∑ i : Fin N, tailDefect a r (bandSet B) (v i)) ≤
        ENNReal.ofReal (C * (1 + Real.log r)) := by
      have htd_nn : ∀ i ∈ (Finset.univ : Finset (Fin N)), 0 ≤ tailDefect a r (bandSet B) (v i) :=
        fun _ _ => integral_nonneg fun _ => sq_nonneg _
      rw [ENNReal.ofReal_sum_of_nonneg htd_nn]; simp_rw [htail_eq]
      have hmeas_term : ∀ i : Fin N, Measurable fun η : ℝ =>
          ENNReal.ofReal (‖⟪v i, kerAtom a r hr0 (bandSet B) hS η⟫_ℂ‖ ^ 2) := by
        intro i
        have hc : Continuous fun η : ℝ => ⟪v i, kerAtom a r hr0 (bandSet B) hS η⟫_ℂ := by
          have heq : (fun η : ℝ => ⟪v i, kerAtom a r hr0 (bandSet B) hS η⟫_ℂ) =
              fun η => starRingEnd ℂ (∫ ξ in bandSet B, (v i : ℝ → ℂ) ξ * intervalKernel a r (η - ξ) ∂volume) := by
            funext η; rw [← inner_conj_symm, inner_kerAtom_eq hr0 hS (v i) η]
          rw [heq]
          refine Complex.continuous_conj.comp ?_
          have : IsFiniteMeasure (volume.restrict (bandSet B)) := ⟨by simpa using hS⟩
          have hF1 : Integrable (v i : ℝ → ℂ) (volume.restrict (bandSet B)) := (Lp.memLp (v i)).integrable one_le_two
          refine continuous_of_dominated (bound := fun ξ => r * ‖(v i : ℝ → ℂ) ξ‖)
            (fun η => (Lp.aestronglyMeasurable (v i)).mul
              ((continuous_intervalKernel a r).comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
            (fun η => Eventually.of_forall fun ξ => by
              rw [norm_mul, mul_comm r]
              exact mul_le_mul_of_nonneg_left (norm_intervalKernel_le hr0 (η - ξ)).1 (norm_nonneg _))
            (hF1.norm.const_mul r)
            (Eventually.of_forall fun ξ => continuous_const.mul
              ((continuous_intervalKernel a r).comp (continuous_id.sub continuous_const)))
        exact (hc.norm.pow 2).measurable.ennreal_ofReal
      rw [← lintegral_finsetSum _ fun i _ => hmeas_term i]
      refine le_trans ?_ hbd
      refine lintegral_mono fun η => ?_
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
      have hbes := hv.sum_inner_products_le (s := Finset.univ) (kerAtom a r hr0 (bandSet B) hS η)
      have hfin : (∫⁻ ξ in bandSet B, ‖intervalKernel a r (η - ξ)‖ₑ ^ (2 : ℝ) ∂volume) ≠ ∞ := by
        have hle : ∫⁻ ξ in bandSet B, ‖intervalKernel a r (η - ξ)‖ₑ ^ (2 : ℝ) ∂volume ≤
            ENNReal.ofReal (r ^ 2) * volume (bandSet B) := by
          rw [← setLIntegral_const]
          refine lintegral_mono fun ξ => ?_
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)]; norm_cast
          exact ENNReal.ofReal_le_ofReal (sq_le_sq'
            (by linarith [norm_nonneg (intervalKernel a r (η - ξ))])
            (norm_intervalKernel_le hr0 (η - ξ)).1)
        exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS.ne) hle
      calc
        ENNReal.ofReal (∑ i : Fin N, ‖⟪v i, kerAtom a r hr0 (bandSet B) hS η⟫_ℂ‖ ^ 2)
          ≤ ENNReal.ofReal (‖kerAtom a r hr0 (bandSet B) hS η‖ ^ 2) := ENNReal.ofReal_le_ofReal hbes
        _ = ∫⁻ ξ in bandSet B, ‖intervalKernel a r (η - ξ)‖ₑ ^ (2 : ℝ) ∂volume := by
            rw [hker_norm_sq η, ENNReal.ofReal_toReal hfin]
    have hnn_rhs : 0 ≤ C * (1 + Real.log r) := mul_nonneg hC (by linarith [Real.log_nonneg hr])
    exact (ENNReal.ofReal_le_ofReal_iff hnn_rhs).mp hsum_enn

private lemma hilbertBasis_hasSum_sq_norm_inner {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (b : HilbertBasis ι ℂ E) (x : E) :
    HasSum (fun k : ι => ‖⟪b k, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
  have h1 := b.hasSum_inner_mul_inner x x
  have hre : HasSum (fun k : ι => RCLike.re (⟪x, b k⟫_ℂ * ⟪b k, x⟫_ℂ)) (RCLike.re ⟪x, x⟫_ℂ) :=
    (RCLike.reCLM (K := ℂ)).hasSum h1
  rw [inner_self_eq_norm_sq] at hre
  refine hre.congr_fun fun k => ?_
  rw [← inner_conj_symm (b k) x, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_conj,
    RCLike.re_to_complex]
  norm_cast

private lemma hasSum_sum_split {α β : Type*} {f : α ⊕ β → ℝ} {a b : ℝ}
    (ha : HasSum (fun x : α => f (Sum.inl x)) a)
    (hb : HasSum (fun y : β => f (Sum.inr y)) b) :
    HasSum f (a + b) := by
  have h1 : HasSum (fun z : α ⊕ β => Sum.elim (fun x => f (Sum.inl x)) (fun _ => (0 : ℝ)) z) a := by
    rw [← hasSum_subtype_iff_of_support_subset (s := Set.range Sum.inl)]
    · let e : α ≃ ↑(Set.range (Sum.inl : α → α ⊕ β)) := Equiv.ofInjective Sum.inl Sum.inl_injective
      refine e.hasSum_iff.mp ?_
      refine ha.congr_fun fun x => ?_
      simp [e]
    · rintro (x | y) h
      · exact ⟨x, rfl⟩
      · simp at h
  have h2 : HasSum (fun z : α ⊕ β => Sum.elim (fun _ => (0 : ℝ)) (fun y => f (Sum.inr y)) z) b := by
    rw [← hasSum_subtype_iff_of_support_subset (s := Set.range Sum.inr)]
    · let e : β ≃ ↑(Set.range (Sum.inr : β → α ⊕ β)) := Equiv.ofInjective Sum.inr Sum.inr_injective
      refine e.hasSum_iff.mp ?_
      refine hb.congr_fun fun y => ?_
      simp [e]
    · rintro (x | y) h
      · simp at h
      · exact ⟨y, rfl⟩
  refine (h1.add h2).congr_fun fun z => ?_
  cases z <;> simp

private lemma hasSum_sum_unique_add {α β : Type*} [Fintype α] {f : α ⊕ β → ℝ} {b c : ℝ}
    (hb : HasSum (fun y : β => f (Sum.inr y)) b)
    (hc : HasSum f c) : (∑ x : α, f (Sum.inl x)) + b = c :=
  (hasSum_sum_split (hasSum_fintype (fun x : α => f (Sum.inl x))) hb).unique hc

private lemma summable_sum_add_tsum_compl {ι : Type*} {f : ι → ℝ} (hf : Summable f) (s : Finset ι) :
    (∑ k ∈ s, f k) + (∑' k : {k : ι // k ∉ s}, f k.1) = ∑' k : ι, f k := by
  have h := hf.sum_add_tsum_subtype_compl s
  exact h

/-- **Parseval Trace Identity for `concEnergy` over any `HilbertBasis` of `PWSpec S`:**
`HasSum (fun k => concEnergy a r S (b k)) (r * (volume S).toReal)`. -/
theorem hasSum_concEnergy_hilbertBasis {ι : Type*} {a r : ℝ} (hr : 0 ≤ r)
    {S : Set ℝ} (hS : volume S < ∞) (b : HilbertBasis ι ℂ (PWSpec S)) :
    HasSum (fun k : ι => concEnergy a r S (b k)) (r * (volume S).toReal) := by
  have hnn : ∀ k : ι, 0 ≤ concEnergy a r S (b k) := fun k => integral_nonneg fun _ => sq_nonneg _
  have hfin_le : ∀ s : Finset ι,
      ∑ k ∈ s, concEnergy a r S (b k) ≤ r * (volume S).toReal := by
    intro s; unfold concEnergy
    have hint : ∀ k ∈ s, IntegrableOn (fun t : ℝ => ‖pwEval S (b k) t‖ ^ 2) (Icc a (a + r)) volume :=
      fun k _ => ((continuous_pwEval hS (b k)).norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc
    rw [← integral_finsetSum s hint]
    calc
      ∫ t in Icc a (a + r), ∑ k ∈ s, ‖pwEval S (b k) t‖ ^ 2 ∂volume
        ≤ ∫ _ in Icc a (a + r), (volume S).toReal ∂volume := by
          refine setIntegral_mono_on (integrable_finsetSum s hint)
            (integrableOn_const (by simp)) measurableSet_Icc fun t _ => ?_
          have hbes := b.orthonormal.sum_inner_products_le (s := s) (expAtom S hS t)
          have hlhs : ∑ k ∈ s, ‖pwEval S (b k) t‖ ^ 2 = ∑ k ∈ s, ‖⟪b k, expAtom S hS t⟫_ℂ‖ ^ 2 := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← inner_expAtom_eq_pwEval hS (b k) t, ← norm_inner_symm]
          rw [hlhs, ← norm_sq_expAtom hS t]; exact hbes
      _ = r * (volume S).toReal := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, add_sub_cancel_left,
            ENNReal.toReal_ofReal hr]
  have hsumm : Summable (fun k : ι => concEnergy a r S (b k)) := summable_of_sum_le hnn hfin_le
  let supp : Set ι := Function.support (fun k : ι => concEnergy a r S (b k))
  have hsupp_cnt : supp.Countable := hsumm.countable_support
  by_cases hr0 : r = 0
  · subst hr0; simp only [zero_mul]
    have hzero : ∀ k : ι, concEnergy a 0 S (b k) = 0 := fun k => by
      unfold concEnergy
      have hmeas0 : volume (Icc a (a + 0)) = 0 := by simp
      rw [Measure.restrict_eq_zero.mpr hmeas0, integral_zero_measure]
    simp_rw [hzero]; exact hasSum_zero
  · have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
    have hsupp_exp : ∀ t ∈ Icc a (a + r), ∀ k : ι, k ∉ supp → ⟪b k, expAtom S hS t⟫_ℂ = 0 := by
      intro t ht k hk
      have hzero : concEnergy a r S (b k) = 0 := by simpa [supp, Function.mem_support] using hk
      have hcont : Continuous (fun u : ℝ => ‖pwEval S (b k) u‖ ^ 2) := (continuous_pwEval hS (b k)).norm.pow 2
      have hball : ∀ u ∈ Ioo a (a + r), ‖pwEval S (b k) u‖ ^ 2 = 0 := by
        intro u hu
        by_contra hne
        have hpos : 0 < ‖pwEval S (b k) u‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := u))
          ((‖pwEval S (b k) u‖ ^ 2) / 2) (by positivity)
        let ε : ℝ := min (δ / 2) (min (u - a) (a + r - u))
        have hε_pos : 0 < ε := lt_min (by positivity) (lt_min (sub_pos.mpr hu.1) (sub_pos.mpr hu.2))
        have hsub : Icc (u - ε) (u + ε) ⊆ Icc a (a + r) := fun x hx =>
          ⟨by linarith [hx.1, min_le_right (δ / 2) (min (u - a) (a + r - u)),
              min_le_left (u - a) (a + r - u)],
           by linarith [hx.2, min_le_right (δ / 2) (min (u - a) (a + r - u)),
              min_le_right (u - a) (a + r - u)]⟩
        have hge : ∀ x ∈ Icc (u - ε) (u + ε), (‖pwEval S (b k) u‖ ^ 2) / 2 ≤ ‖pwEval S (b k) x‖ ^ 2 := by
          intro x hx
          have hdist : dist x u < δ := by
            rw [Real.dist_eq, abs_lt]
            have h1 : ε ≤ δ / 2 := min_le_left _ _
            constructor <;> linarith [hx.1, hx.2]
          have h2 := hδ hdist
          rw [Real.dist_eq, abs_lt] at h2; linarith
        have hlb : 0 < ∫ x in Icc (u - ε) (u + ε), ‖pwEval S (b k) x‖ ^ 2 ∂volume := by
          calc
            0 < (2 * ε) * ((‖pwEval S (b k) u‖ ^ 2) / 2) := by positivity
            _ = ∫ _ in Icc (u - ε) (u + ε), ((‖pwEval S (b k) u‖ ^ 2) / 2) ∂volume := by
                rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
                  show u + ε - (u - ε) = 2 * ε by ring, ENNReal.toReal_ofReal (by positivity)]
            _ ≤ ∫ x in Icc (u - ε) (u + ε), ‖pwEval S (b k) x‖ ^ 2 ∂volume :=
                setIntegral_mono_on (integrableOn_const (by simp))
                  (hcont.continuousOn.integrableOn_compact (μ := volume) isCompact_Icc)
                  measurableSet_Icc hge
        have hmono := setIntegral_mono_set
          (hcont.continuousOn.integrableOn_compact (K := Icc a (a + r)) (μ := volume) isCompact_Icc)
          (Eventually.of_forall fun _ => sq_nonneg _)
          (Eventually.of_forall hsub)
        unfold concEnergy at hzero; linarith
      have hcl : t ∈ closure (Ioo a (a + r)) := by rw [closure_Ioo (by linarith : a ≠ a + r)]; exact ht
      have hpw0 : ‖pwEval S (b k) t‖ ^ 2 = 0 := by
        have hcl_sub : closure (Ioo a (a + r)) ⊆ {u | ‖pwEval S (b k) u‖ ^ 2 = 0} :=
          IsClosed.closure_subset_iff (isClosed_eq hcont continuous_const) |>.mpr hball
        exact hcl_sub hcl
      have h1 : ‖pwEval S (b k) t‖ = 0 := by nlinarith [norm_nonneg (pwEval S (b k) t)]
      rw [← inner_expAtom_eq_pwEval hS (b k) t, ← norm_inner_symm, norm_eq_zero] at h1; exact h1
    have : Countable supp := hsupp_cnt.to_subtype
    have htsum_eq : ∑' k : ι, concEnergy a r S (b k) = r * (volume S).toReal := by
      have htsum_supp : ∑' k : ι, concEnergy a r S (b k) = ∑' k : supp, concEnergy a r S (b k.1) := by
        exact (tsum_subtype_eq_of_support_subset (s := supp) (fun k hk => hk)).symm
      rw [htsum_supp]
      have hsumm_s : Summable (fun k : supp => concEnergy a r S (b k.1)) := hsumm.subtype supp
      have henn : ENNReal.ofReal (∑' k : supp, concEnergy a r S (b k.1)) =
          ENNReal.ofReal (r * (volume S).toReal) := by
        have hofReal_tsum : ENNReal.ofReal (∑' k : supp, concEnergy a r S (b k.1)) =
            ∑' k : supp, ENNReal.ofReal (concEnergy a r S (b k.1)) :=
          ENNReal.ofReal_tsum_of_nonneg (fun k => hnn k.1) hsumm_s
        rw [hofReal_tsum]
        have hterm : ∀ k : supp, ENNReal.ofReal (concEnergy a r S (b k.1)) =
            ∫⁻ t in Icc a (a + r), ENNReal.ofReal (‖⟪b k.1, expAtom S hS t⟫_ℂ‖ ^ 2) ∂volume := by
          intro k; unfold concEnergy
          have hint : IntegrableOn (fun t : ℝ => ‖pwEval S (b k.1) t‖ ^ 2) (Icc a (a + r)) volume :=
            ((continuous_pwEval hS (b k.1)).norm.pow 2).continuousOn.integrableOn_compact
              (K := Icc a (a + r)) (μ := volume) isCompact_Icc
          rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => sq_nonneg _)]
          refine setLIntegral_congr_fun measurableSet_Icc fun t _ => ?_
          rw [← inner_expAtom_eq_pwEval hS (b k.1) t, ← norm_inner_symm]
        simp_rw [hterm]
        have hmeas : ∀ k : supp, Measurable fun t : ℝ =>
            ENNReal.ofReal (‖⟪b k.1, expAtom S hS t⟫_ℂ‖ ^ 2) := by
          intro k
          have h1 : Measurable fun t : ℝ => ENNReal.ofReal (‖pwEval S (b k.1) t‖ ^ 2) :=
            ((continuous_pwEval hS (b k.1)).norm.pow 2).measurable.ennreal_ofReal
          have heq : (fun t : ℝ => ENNReal.ofReal (‖pwEval S (b k.1) t‖ ^ 2)) =
              fun t : ℝ => ENNReal.ofReal (‖⟪b k.1, expAtom S hS t⟫_ℂ‖ ^ 2) := by
            funext t; rw [← inner_expAtom_eq_pwEval hS (b k.1) t, ← norm_inner_symm]
          rwa [← heq]
        rw [← lintegral_tsum fun k => (hmeas k).aemeasurable]
        have hpt : ∀ t ∈ Icc a (a + r),
            (∑' k : supp, ENNReal.ofReal (‖⟪b k.1, expAtom S hS t⟫_ℂ‖ ^ 2)) = ENNReal.ofReal (volume S).toReal := by
          intro t ht
          have hpars := hilbertBasis_hasSum_sq_norm_inner b (expAtom S hS t)
          have hpars_supp : HasSum (fun k : supp => ‖⟪b k.1, expAtom S hS t⟫_ℂ‖ ^ 2)
              (‖expAtom S hS t‖ ^ 2) := by
            refine (hasSum_subtype_iff_of_support_subset (s := supp) ?_).mpr hpars
            intro k hk
            by_contra hk_not
            have h0 := hsupp_exp t ht k hk_not
            simp [Function.mem_support, h0] at hk
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hpars_supp.summable,
            hpars_supp.tsum_eq, norm_sq_expAtom hS t]
        rw [setLIntegral_congr_fun measurableSet_Icc hpt, setLIntegral_const, Real.volume_Icc,
          add_sub_cancel_left, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, mul_comm]
      have hnn_lhs : 0 ≤ ∑' k : supp, concEnergy a r S (b k.1) := tsum_nonneg fun k => hnn k.1
      have hnn_rhs : 0 ≤ r * (volume S).toReal := mul_nonneg hr ENNReal.toReal_nonneg
      exact (ENNReal.ofReal_eq_ofReal_iff hnn_lhs hnn_rhs).mp henn
    rw [← htsum_eq]; exact hsumm.hasSum

/-- **Finite-Dimensional Spectral Truncation Engine (`landau67_finite_truncation_step`):**
given any finite-dimensional `W ⊆ PWSpec (bandSet B)`, an ONB `bW` of `W`, a `HilbertBasis` `bP` of
`Wᗮ`, and a finite subset `s : Finset ι`, produces the finite eigenbasis `(e, lam)` of the
projected concentration operator on `W ⊔ span(bP '' s)` with exact trace `r |S| - tail(s)` and
trace-defect bound `C * (1 + log r) + tail(s)`. -/
private theorem landau67_finite_truncation_step {B : List Band} {a r C : ℝ}
    (hr : 1 ≤ r) (hC : 0 ≤ C)
    (hbd : ∫⁻ η in (bandSet B)ᶜ, ∫⁻ ξ in bandSet B,
        ‖intervalKernel a r (η - ξ)‖ₑ ^ (2 : ℝ) ∂volume ∂volume ≤
      ENNReal.ofReal (C * (1 + Real.log r)))
    (W : Submodule ℂ (PWSpec (bandSet B))) [FiniteDimensional ℂ W]
    {ι : Type*} (bW : OrthonormalBasis (Fin (Module.finrank ℂ W)) ℂ W)
    (bP : HilbertBasis ι ℂ (Wᗮ : Submodule ℂ (PWSpec (bandSet B))))
    (bAll : HilbertBasis (Fin (Module.finrank ℂ W) ⊕ ι) ℂ (PWSpec (bandSet B)))
    (hbAll : ∀ z, bAll z = Sum.elim (fun j => (bW j : PWSpec (bandSet B)))
      (fun k => (bP k : PWSpec (bandSet B))) z)
    (hsumm_P : Summable (fun k : ι => concEnergy a r (bandSet B) (bP k : PWSpec (bandSet B))))
    (htrace_split : (∑ j : Fin (Module.finrank ℂ W), concEnergy a r (bandSet B) (bW j : PWSpec (bandSet B))) +
      (∑' k : ι, concEnergy a r (bandSet B) (bP k : PWSpec (bandSet B))) = r * (volume (bandSet B)).toReal)
    (s : Finset ι) :
    let S := bandSet B
    let tail : ℝ := ∑' k : {k : ι // k ∉ s}, concEnergy a r S (bP k.1 : PWSpec S)
    ∃ (N : ℕ) (e : Fin N → PWSpec S) (lam : Fin N → ℝ),
      Orthonormal ℂ e ∧
      (∀ i : Fin N, 0 ≤ lam i ∧ lam i ≤ 1) ∧
      (∑ i : Fin N, lam i = r * (volume S).toReal - tail) ∧
      (∑ i : Fin N, lam i * (1 - lam i) ≤ C * (1 + Real.log r) + tail) ∧
      (∀ c : Fin N → ℂ,
        concEnergy a r S (∑ i : Fin N, c i • e i) = ∑ i : Fin N, lam i * ‖c i‖ ^ 2 ∧
        ‖∑ i : Fin N, c i • e i‖ ^ 2 = ∑ i : Fin N, ‖c i‖ ^ 2) ∧
      (∀ w : W,
        concEnergy a r S (w : PWSpec S) = ∑ i : Fin N, lam i * ‖⟪e i, (w : PWSpec S)⟫_ℂ‖ ^ 2 ∧
        ‖(w : PWSpec S)‖ ^ 2 = ∑ i : Fin N, ‖⟪e i, (w : PWSpec S)⟫_ℂ‖ ^ 2) := by
  classical
  intro S tail
  let d : ℕ := Module.finrank ℂ W
  have hSm : MeasurableSet S := measurableSet_bandSet B
  have hS : volume S < ∞ := volume_bandSet_lt_top B
  let A : PWSpec S →ₗ[ℂ] PWSpec S := concOp a r S hS
  have hA := concOp_properties (a := a) (r := r) hSm hS
  let vAll : Fin d ⊕ ι → PWSpec S := Sum.elim (fun j => (bW j : PWSpec S)) (fun k => (bP k : PWSpec S))
  have hvAll_on : Orthonormal ℂ vAll := by
    have h1 := bAll.orthonormal
    have h2 : (bAll : Fin d ⊕ ι → PWSpec S) = vAll := funext hbAll
    rwa [h2] at h1
  let u : Fin d ⊕ s → PWSpec S := Sum.elim (fun j => (bW j : PWSpec S)) (fun k => (bP k.1 : PWSpec S))
  have hu_on : Orthonormal ℂ u := by
    have hinj : Function.Injective (Sum.map (id : Fin d → Fin d) (Subtype.val : s → ι)) :=
      Sum.map_injective.mpr ⟨Function.injective_id, Subtype.val_injective⟩
    have hcomp := hvAll_on.comp (Sum.map (id : Fin d → Fin d) (Subtype.val : s → ι)) hinj
    have heq : (vAll ∘ Sum.map (id : Fin d → Fin d) (Subtype.val : s → ι)) = u := by funext x; cases x <;> rfl
    rwa [heq] at hcomp
  let V : Submodule ℂ (PWSpec S) := Submodule.span ℂ (Set.range u)
  have hWV : W ≤ V := by
    intro w hw
    have hrep := bW.sum_repr ⟨w, hw⟩
    have hcoe : w = ∑ j : Fin d, bW.repr ⟨w, hw⟩ j • (bW j : PWSpec S) := by
      have := congrArg (fun z : W => (z : PWSpec S)) hrep
      simpa using this.symm
    rw [hcoe]
    exact Submodule.sum_mem V fun j _ =>
      Submodule.smul_mem V _ (Submodule.subset_span ⟨Sum.inl j, rfl⟩)
  have : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (Set.finite_range u)
  let uV : Fin d ⊕ s → V := fun x => ⟨u x, Submodule.subset_span ⟨x, rfl⟩⟩
  have huV_on : Orthonormal ℂ uV := hu_on
  have huV_sp : ⊤ ≤ Submodule.span ℂ (Set.range uV) := by
    intro v _
    have hv_mem : (v : PWSpec S) ∈ Submodule.span ℂ (Set.range u) := v.2
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hv_mem ⊢
    rcases hv_mem with ⟨c, hc⟩
    refine ⟨c, Subtype.ext ?_⟩
    simpa [Finsupp.sum, uV] using hc
  let bU : OrthonormalBasis (Fin d ⊕ s) ℂ V := OrthonormalBasis.mk huV_on huV_sp
  have hbU_apply : ∀ x : Fin d ⊕ s, (bU x : PWSpec S) = u x := fun x =>
    congrArg (fun z : V => (z : PWSpec S)) (congrFun (OrthonormalBasis.coe_mk huV_on huV_sp) x)
  let PV : PWSpec S →ₗ[ℂ] V := (Submodule.orthogonalProjectionOnto V).toLinearMap
  let AV : V →ₗ[ℂ] V := PV.comp (A.comp V.subtype)
  have hAV_inner : ∀ x y : V, ⟪x, AV y⟫_ℂ = ⟪(x : PWSpec S), A (y : PWSpec S)⟫_ℂ := fun x y => by
    change ⟪x, Submodule.orthogonalProjectionOnto V (A (y : PWSpec S))⟫_ℂ = _
    exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left x (A (y : PWSpec S))
  have hAV_symm : AV.IsSymmetric := fun x y => by
    rw [hAV_inner x y, ← inner_conj_symm (AV x) y, hAV_inner y x, inner_conj_symm]
    exact hA.2.1 (x : PWSpec S) (y : PWSpec S)
  let N : ℕ := Module.finrank ℂ V
  let eV : OrthonormalBasis (Fin N) ℂ V := hAV_symm.eigenvectorBasis rfl
  let lam : Fin N → ℝ := hAV_symm.eigenvalues rfl
  let e : Fin N → PWSpec S := fun i => (eV i : PWSpec S)
  have he_on : Orthonormal ℂ e := eV.orthonormal
  have he_eig : ∀ i : Fin N, AV (eV i) = (lam i : ℂ) • eV i := fun i =>
    hAV_symm.apply_eigenvectorBasis rfl i
  have hlam_eq : ∀ i : Fin N, lam i = concEnergy a r S (e i) := fun i => by
    have h1 : ⟪eV i, AV (eV i)⟫_ℂ = (lam i : ℂ) := by
      rw [he_eig i, @inner_smul_right ℂ V _ _ _, inner_self_eq_norm_sq_to_K, eV.orthonormal.1 i]; norm_num
    have h2 : ⟪eV i, AV (eV i)⟫_ℂ = (concEnergy a r S (e i) : ℂ) := by rw [hAV_inner, (hA.2.2 (e i)).1]
    exact Complex.ofReal_injective (h1.symm.trans h2)
  have hlam_bounds : ∀ i : Fin N, 0 ≤ lam i ∧ lam i ≤ 1 := fun i => by
    rw [hlam_eq i]
    have hp := hA.2.2 (e i)
    refine ⟨hp.2.1, ?_⟩
    have h1 : ‖e i‖ = 1 := he_on.1 i
    linarith [hp.2.2.1, show ‖e i‖ ^ 2 = 1 by rw [h1, one_pow]]
  have hquad_V : ∀ v : V,
      concEnergy a r S (v : PWSpec S) = ∑ i : Fin N, lam i * ‖⟪eV i, v⟫_ℂ‖ ^ 2 ∧
      ‖(v : PWSpec S)‖ ^ 2 = ∑ i : Fin N, ‖⟪eV i, v⟫_ℂ‖ ^ 2 := by
    intro v
    have hrep := (eV.sum_repr' v).symm
    have hnorm : ‖(v : PWSpec S)‖ ^ 2 = ∑ i : Fin N, ‖⟪eV i, v⟫_ℂ‖ ^ 2 := by
      have h1 := eV.sum_sq_norm_inner_right v
      simpa using h1.symm
    have hq_c : (concEnergy a r S (v : PWSpec S) : ℂ) = ∑ i : Fin N, ((lam i * ‖⟪eV i, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [← (hA.2.2 (v : PWSpec S)).1, ← hAV_inner v v]
      conv_lhs => rw [hrep]
      rw [map_sum, sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum, Finset.sum_eq_single i]
      · rw [map_smul, he_eig i, @inner_smul_left ℂ V _ _ _, @inner_smul_right ℂ V _ _ _,
          @inner_smul_right ℂ V _ _ _, inner_self_eq_norm_sq_to_K, eV.orthonormal.1 i]
        norm_num
        rw [show ⟪(v : PWSpec S), (eV i : PWSpec S)⟫_ℂ = starRingEnd ℂ ⟪eV i, v⟫_ℂ from
          (@inner_conj_symm ℂ V _ _ _ v (eV i)).symm]
        have hmul : starRingEnd ℂ ⟪eV i, v⟫_ℂ * (⟪(eV i : PWSpec S), (v : PWSpec S)⟫_ℂ * (lam i : ℂ)) =
            (lam i : ℂ) * (⟪eV i, v⟫_ℂ * starRingEnd ℂ ⟪eV i, v⟫_ℂ) := by
          change starRingEnd ℂ ⟪eV i, v⟫_ℂ * (⟪eV i, v⟫_ℂ * (lam i : ℂ)) = _; ring
        rw [hmul, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        change (lam i : ℂ) * ((‖⟪eV i, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) = (lam i : ℂ) * ((‖⟪eV i, v⟫_ℂ‖ : ℂ) ^ 2); push_cast; ring
      · intro j _ hji
        rw [map_smul, he_eig j, @inner_smul_left ℂ V _ _ _, @inner_smul_right ℂ V _ _ _,
          @inner_smul_right ℂ V _ _ _, eV.orthonormal.2 hji.symm, mul_zero, mul_zero, mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [← Complex.ofReal_sum] at hq_c
    exact ⟨Complex.ofReal_injective hq_c, hnorm⟩
  have htrace_V : ∑ i : Fin N, lam i = r * (volume S).toReal - tail := by
    have hsum_u : ∑ x : Fin d ⊕ s, concEnergy a r S (u x) = ∑ i : Fin N, lam i := by
      have h1 : ∀ x : Fin d ⊕ s,
          concEnergy a r S (u x) = ∑ i : Fin N, lam i * ‖⟪eV i, bU x⟫_ℂ‖ ^ 2 := fun x => by
        simpa [hbU_apply x] using (hquad_V (bU x)).1
      simp_rw [h1]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_sum]
      have h2 : ∑ x : Fin d ⊕ s, ‖⟪eV i, bU x⟫_ℂ‖ ^ 2 = 1 := by
        have hsym : ∀ x : Fin d ⊕ s, ‖⟪eV i, bU x⟫_ℂ‖ ^ 2 = ‖⟪bU x, eV i⟫_ℂ‖ ^ 2 := fun x => by rw [norm_inner_symm]
        simp_rw [hsym, bU.sum_sq_norm_inner_right (eV i), eV.orthonormal.1 i, one_pow]
      rw [h2, mul_one]
    rw [← hsum_u]
    have hsplit_u : ∑ x : Fin d ⊕ s, concEnergy a r S (u x) = (∑ j : Fin d, concEnergy a r S (bW j : PWSpec S)) +
          ∑ k ∈ s, concEnergy a r S (bP k : PWSpec S) := by
      rw [Fintype.sum_sum_type]; simp only [u, Sum.elim_inl, Sum.elim_inr]; congr 1
      exact Finset.sum_coe_sort s (fun k => concEnergy a r S (bP k : PWSpec S))
    have htsum_split : (∑ k ∈ s, concEnergy a r S (bP k : PWSpec S)) + tail =
        ∑' k : ι, concEnergy a r S (bP k : PWSpec S) :=
      summable_sum_add_tsum_compl hsumm_P s
    linarith [hsplit_u, htsum_split, htrace_split]
  have hdefect_V : ∑ i : Fin N, lam i * (1 - lam i) ≤ C * (1 + Real.log r) + tail := by
    have hbes := sum_concEnergy_and_tailDefect_le_of_orthonormal hr hC hbd he_on
    have hterm_eq : ∀ i : Fin N,
        lam i * (1 - lam i) = tailDefect a r S (e i) +
            ∑' k : {k : ι // k ∉ s}, ‖⟪(bP k.1 : PWSpec S), A (e i)⟫_ℂ‖ ^ 2 := by
      intro i
      have hpars_all := hilbertBasis_hasSum_sq_norm_inner bAll (A (e i))
      have hpars_v : HasSum (fun z : Fin d ⊕ ι => ‖⟪vAll z, A (e i)⟫_ℂ‖ ^ 2) (‖A (e i)‖ ^ 2) := by
        simpa only [hbAll] using hpars_all
      have hsumm_k : Summable (fun k : ι => ‖⟪(bP k : PWSpec S), A (e i)⟫_ℂ‖ ^ 2) := by
        have h1 := hpars_v.summable.comp_injective Sum.inr_injective
        simpa [Function.comp_def, vAll] using h1
      have hnorm_sum : (∑ j : Fin d, ‖⟪(bW j : PWSpec S), A (e i)⟫_ℂ‖ ^ 2) +
          (∑' k : ι, ‖⟪(bP k : PWSpec S), A (e i)⟫_ℂ‖ ^ 2) = ‖A (e i)‖ ^ 2 := by
        exact hasSum_sum_unique_add (f := fun z : Fin d ⊕ ι => ‖⟪vAll z, A (e i)⟫_ℂ‖ ^ 2)
          hsumm_k.hasSum hpars_v
      have hsplit_k : (∑ k ∈ s, ‖⟪(bP k : PWSpec S), A (e i)⟫_ℂ‖ ^ 2) +
          (∑' k : {k : ι // k ∉ s}, ‖⟪(bP k.1 : PWSpec S), A (e i)⟫_ℂ‖ ^ 2) =
          ∑' k : ι, ‖⟪(bP k : PWSpec S), A (e i)⟫_ℂ‖ ^ 2 :=
        summable_sum_add_tsum_compl hsumm_k s
      have hnorm_PV : (∑ j : Fin d, ‖⟪(bW j : PWSpec S), A (e i)⟫_ℂ‖ ^ 2) +
          (∑ k ∈ s, ‖⟪(bP k : PWSpec S), A (e i)⟫_ℂ‖ ^ 2) = lam i ^ 2 := by
        have h1 : ‖AV (eV i)‖ ^ 2 = lam i ^ 2 := by
          rw [he_eig i, norm_smul, Complex.norm_real, Real.norm_eq_abs, eV.orthonormal.1 i,
            mul_one, sq_abs]
        rw [← h1, ← bU.sum_sq_norm_inner_right (AV (eV i)), Fintype.sum_sum_type]
        have hinner_u : ∀ x : Fin d ⊕ s, ‖⟪bU x, AV (eV i)⟫_ℂ‖ ^ 2 = ‖⟪u x, A (e i)⟫_ℂ‖ ^ 2 := fun x => by
          rw [hAV_inner, hbU_apply x]
        simp_rw [hinner_u]; simp only [u, Sum.elim_inl, Sum.elim_inr]; congr 1
        exact (Finset.sum_coe_sort s (fun k => ‖⟪(bP k : PWSpec S), A (e i)⟫_ℂ‖ ^ 2)).symm
      have hdef_i := (hA.2.2 (e i)).2.2.2
      have hlam_i := hlam_eq i
      nlinarith [hnorm_sum, hsplit_k, hnorm_PV, hdef_i, hlam_i]
    have hsumm_term : ∀ i : Fin N,
        Summable (fun k : {k : ι // k ∉ s} => ‖⟪(bP k.1 : PWSpec S), A (e i)⟫_ℂ‖ ^ 2) := fun i => by
      have h1 : Summable (fun k : ι => ‖⟪(bP k : PWSpec S), A (e i)⟫_ℂ‖ ^ 2) := by
        have h0 := (hilbertBasis_hasSum_sq_norm_inner bAll (A (e i))).summable.comp_injective
          Sum.inr_injective
        simpa [Function.comp_def, hbAll, vAll] using h0
      exact h1.comp_injective Subtype.val_injective
    have hsum_tail : ∑ i : Fin N, ∑' k : {k : ι // k ∉ s}, ‖⟪(bP k.1 : PWSpec S), A (e i)⟫_ℂ‖ ^ 2 ≤ tail := by
      rw [← Summable.tsum_finsetSum fun i _ => hsumm_term i]
      have hsumm_tail : Summable (fun k : {k : ι // k ∉ s} => concEnergy a r S (bP k.1 : PWSpec S)) :=
        hsumm_P.comp_injective Subtype.val_injective
      refine Summable.tsum_le_tsum (fun k => ?_) (summable_sum fun i _ => hsumm_term i) hsumm_tail
      have hsym : ∑ i : Fin N, ‖⟪(bP k.1 : PWSpec S), A (e i)⟫_ℂ‖ ^ 2 =
          ∑ i : Fin N, ‖⟪e i, A (bP k.1 : PWSpec S)⟫_ℂ‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hA.2.1 (bP k.1 : PWSpec S) (e i), norm_inner_symm]
      rw [hsym]
      have h1 := he_on.sum_inner_products_le (s := Finset.univ) (A (bP k.1 : PWSpec S))
      have h2 := (hA.2.2 (bP k.1 : PWSpec S)).2.2.2
      have h3 : 0 ≤ tailDefect a r S (bP k.1 : PWSpec S) := integral_nonneg fun _ => sq_nonneg _
      linarith
    simp_rw [hterm_eq, Finset.sum_add_distrib]; linarith [hbes.2, hsum_tail]
  refine ⟨N, e, lam, he_on, hlam_bounds, htrace_V, hdefect_V, ?_, ?_⟩
  · intro c
    let v : V := ∑ i : Fin N, c i • eV i
    have hv_coe : (v : PWSpec S) = ∑ i : Fin N, c i • e i := by simp [v, e]
    have hv_inner : ∀ i : Fin N, ⟪eV i, v⟫_ℂ = c i := fun i => by
      dsimp only [v]; rw [inner_sum, Finset.sum_eq_single i]
      · rw [@inner_smul_right ℂ V _ _ _, inner_self_eq_norm_sq_to_K, eV.orthonormal.1 i]
        simp
      · intro j _ hji; rw [@inner_smul_right ℂ V _ _ _, eV.orthonormal.2 hji.symm, mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simpa only [hv_coe, hv_inner] using hquad_V v
  · intro w
    let wV : V := ⟨(w : PWSpec S), hWV w.2⟩
    have hinner_w : ∀ i : Fin N, ⟪eV i, wV⟫_ℂ = ⟪e i, (w : PWSpec S)⟫_ℂ := fun _ => rfl
    simpa only [hinner_w] using hquad_V wV

/-- **Landau '67 Finite-Dimensional Spectral Truncation Inequalities (`landau67_spectral_truncation_bounds`):**
for any finite multi-band `B`, `r ≥ 1`, constant `C ≥ 0` bounding the boundary trace defect by
`C * (1 + log r)`, and ANY finite-dimensional subspace `W : Submodule ℂ (PWSpec (bandSet B))`:
1. **(Sampling Bound)** If `0 ≤ γ < 1` and `concEnergy a r (bandSet B) v ≤ γ * ‖v‖²` for all
   `v ∈ Wᗮ`, then
   `r * (volume (bandSet B)).toReal ≤ (Module.finrank ℂ W : ℝ) + (C / (1 - γ)) * (1 + log r)`.
2. **(Interpolation Bound)** If `concEnergy a r (bandSet B) w ≥ (1 / 2) * ‖w‖²` for all
   `w ∈ W`, then
   `(Module.finrank ℂ W : ℝ) ≤ r * (volume (bandSet B)).toReal + 2 * C * (1 + log r)`. -/
theorem landau67_spectral_truncation_bounds {B : List Band} {a r C : ℝ}
    (hr : 1 ≤ r) (hC : 0 ≤ C)
    (hbd : ∫⁻ η in (bandSet B)ᶜ, ∫⁻ ξ in bandSet B,
        ‖intervalKernel a r (η - ξ)‖ₑ ^ (2 : ℝ) ∂volume ∂volume ≤
      ENNReal.ofReal (C * (1 + Real.log r)))
    (W : Submodule ℂ (PWSpec (bandSet B))) [FiniteDimensional ℂ W] :
    (∀ {γ : ℝ}, 0 ≤ γ → γ < 1 → (∀ v : PWSpec (bandSet B), v ∈ Wᗮ → concEnergy a r (bandSet B) v ≤ γ * ‖v‖ ^ 2) →
      r * (volume (bandSet B)).toReal ≤ (Module.finrank ℂ W : ℝ) + (C / (1 - γ)) * (1 + Real.log r)) ∧
    ((∀ w : PWSpec (bandSet B), w ∈ W → (1 / 2 : ℝ) * ‖w‖ ^ 2 ≤ concEnergy a r (bandSet B) w) →
      (Module.finrank ℂ W : ℝ) ≤ r * (volume (bandSet B)).toReal + 2 * C * (1 + Real.log r)) := by
  classical
  let S : Set ℝ := bandSet B
  have hS : volume S < ∞ := volume_bandSet_lt_top B
  have hr0 : 0 ≤ r := by linarith
  let d : ℕ := Module.finrank ℂ W
  let bW : OrthonormalBasis (Fin d) ℂ W := stdOrthonormalBasis ℂ W
  have : CompleteSpace (Wᗮ : Submodule ℂ (PWSpec S)) := (Submodule.isClosed_orthogonal W).completeSpace_coe
  obtain ⟨ι, bP, _⟩ := exists_hilbertBasis ℂ (Wᗮ : Submodule ℂ (PWSpec S))
  let vAll : Fin d ⊕ ι → PWSpec S := Sum.elim (fun j => (bW j : PWSpec S)) (fun k => (bP k : PWSpec S))
  have hvAll_on : Orthonormal ℂ vAll := by
    rw [orthonormal_iff_ite]; rintro (j₁ | k₁) (j₂ | k₂)
    · have h1 := (orthonormal_iff_ite.mp bW.orthonormal) j₁ j₂
      simpa [vAll] using h1
    · simp only [vAll, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte]
      exact (Submodule.mem_orthogonal W (bP k₂ : PWSpec S)).mp (bP k₂).2 (bW j₁ : PWSpec S) (bW j₁).2
    · simp only [vAll, Sum.elim_inr, Sum.elim_inl, reduceCtorEq, ↓reduceIte]; rw [← inner_conj_symm]
      have h0 := (Submodule.mem_orthogonal W (bP k₁ : PWSpec S)).mp (bP k₁).2 (bW j₂ : PWSpec S) (bW j₂).2
      rw [h0, map_zero]
    · have h1 := (orthonormal_iff_ite.mp bP.orthonormal) k₁ k₂
      simpa [vAll] using h1
  have hvAll_sp : (Submodule.span ℂ (Set.range vAll))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro x hx; rw [Submodule.mem_orthogonal] at hx
    have hxW : x ∈ Wᗮ := by
      rw [Submodule.mem_orthogonal]; intro w hw
      have hrep := bW.sum_repr ⟨w, hw⟩
      have hcoe : w = ∑ j : Fin d, bW.repr ⟨w, hw⟩ j • (bW j : PWSpec S) := by
        have := congrArg (fun z : W => (z : PWSpec S)) hrep
        simpa using this.symm
      rw [hcoe, sum_inner]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [inner_smul_left]
      have h0 := hx (bW j : PWSpec S) (Submodule.subset_span ⟨Sum.inl j, rfl⟩)
      rw [h0, mul_zero]
    have hxP : ∀ k : ι, ⟪bP k, (⟨x, hxW⟩ : Wᗮ)⟫_ℂ = 0 := fun k =>
      hx (bP k : PWSpec S) (Submodule.subset_span ⟨Sum.inr k, rfl⟩)
    have hnorm0 : ‖(⟨x, hxW⟩ : Wᗮ)‖ ^ 2 = 0 := by
      have hp := hilbertBasis_hasSum_sq_norm_inner bP (⟨x, hxW⟩ : Wᗮ)
      have hzero : (fun k : ι => ‖⟪bP k, (⟨x, hxW⟩ : Wᗮ)⟫_ℂ‖ ^ 2) = fun _ => (0 : ℝ) := by
        funext k; rw [hxP k, norm_zero, zero_pow two_ne_zero]
      rw [hzero] at hp; exact hp.unique hasSum_zero
    have hx0 : ‖x‖ = 0 := by
      have : ‖x‖ ^ 2 = 0 := by simpa using hnorm0
      nlinarith [norm_nonneg x]
    exact norm_eq_zero.mp hx0
  let bAll : HilbertBasis (Fin d ⊕ ι) ℂ (PWSpec S) := HilbertBasis.mkOfOrthogonalEqBot hvAll_on hvAll_sp
  have hbAll_apply : ∀ z : Fin d ⊕ ι, bAll z = vAll z := fun z =>
    congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot hvAll_on hvAll_sp) z
  have htrace_all : HasSum (fun z : Fin d ⊕ ι => concEnergy a r S (vAll z)) (r * (volume S).toReal) := by
    simpa only [hbAll_apply] using hasSum_concEnergy_hilbertBasis hr0 hS bAll
  have hsumm_P : Summable (fun k : ι => concEnergy a r S (bP k : PWSpec S)) := by
    have h1 := htrace_all.summable.comp_injective Sum.inr_injective
    simpa [Function.comp_def, vAll] using h1
  have htrace_split : (∑ j : Fin d, concEnergy a r S (bW j : PWSpec S)) +
      (∑' k : ι, concEnergy a r S (bP k : PWSpec S)) = r * (volume S).toReal :=
    hasSum_sum_unique_add (f := fun z : Fin d ⊕ ι => concEnergy a r S (vAll z))
      hsumm_P.hasSum htrace_all
  have htrunc := fun s : Finset ι =>
    landau67_finite_truncation_step hr hC hbd W bW bP bAll hbAll_apply hsumm_P htrace_split s
  have hexists_small_tail : ∀ ε : ℝ, 0 < ε →
      ∃ s : Finset ι, ∑' k : {k : ι // k ∉ s}, concEnergy a r S (bP k.1 : PWSpec S) < ε := by
    intro ε hε
    have hlim : Tendsto (fun s : Finset ι => ∑ k ∈ s, concEnergy a r S (bP k : PWSpec S))
        atTop (𝓝 (∑' k : ι, concEnergy a r S (bP k : PWSpec S))) := hsumm_P.hasSum
    rw [Metric.tendsto_atTop] at hlim
    obtain ⟨s, hs⟩ := hlim ε hε
    refine ⟨s, ?_⟩
    have hdist : dist (∑ k ∈ s, concEnergy a r S (bP k : PWSpec S))
        (∑' k : ι, concEnergy a r S (bP k : PWSpec S)) < ε := hs s le_rfl
    rw [Real.dist_eq] at hdist
    have hnn : 0 ≤ ∑' k : {k : ι // k ∉ s}, concEnergy a r S (bP k.1 : PWSpec S) :=
      tsum_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
    have hsplit_s : (∑ k ∈ s, concEnergy a r S (bP k : PWSpec S)) +
        (∑' k : {k : ι // k ∉ s}, concEnergy a r S (bP k.1 : PWSpec S)) =
        ∑' k : ι, concEnergy a r S (bP k : PWSpec S) :=
      summable_sum_add_tsum_compl hsumm_P s
    have hsub : (∑ k ∈ s, concEnergy a r S (bP k : PWSpec S)) -
        (∑' k : ι, concEnergy a r S (bP k : PWSpec S)) =
        -(∑' k : {k : ι // k ∉ s}, concEnergy a r S (bP k.1 : PWSpec S)) := by
      linarith
    rw [hsub, abs_neg, abs_of_nonneg hnn] at hdist; exact hdist
  constructor
  · -- (1) Sampling bound: `r |S| ≤ dim W + (C / (1 - γ)) (1 + log r)`!
    intro γ hγ0 hγ1 hWperp
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h1mγ : 0 < 1 - γ := sub_pos.mpr hγ1
    have hη_pos : 0 < ε / (1 + 1 / (1 - γ)) := by positivity
    obtain ⟨s, hs_tail⟩ := hexists_small_tail (ε / (1 + 1 / (1 - γ))) hη_pos
    obtain ⟨N, e, lam, _, hlam_bd, htr, hdef, hquad_c, _⟩ := htrunc s
    let tail : ℝ := ∑' k : {k : ι // k ∉ s}, concEnergy a r S (bP k.1 : PWSpec S)
    let Ihi : Finset (Fin N) := Finset.univ.filter (fun i => γ < lam i)
    let Ψ : (Ihi → ℂ) →ₗ[ℂ] W :=
      { toFun := fun c => Submodule.orthogonalProjectionOnto W (∑ i : Ihi, c i • e i.1)
        map_add' := fun c₁ c₂ => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun α c => by simp [mul_smul, ← Finset.smul_sum] }
    have hΨ_inj : Function.Injective Ψ := by
      rw [injective_iff_map_eq_zero]; intro c hc
      let cFull : Fin N → ℂ := fun i => if h : i ∈ Ihi then c ⟨i, h⟩ else 0
      let u : PWSpec S := ∑ i : Fin N, cFull i • e i
      have hu_eq : u = ∑ i : Ihi, c i • e i.1 := by
        dsimp only [u, cFull]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ Ihi)]
        have hzero : ∑ i ∈ Finset.univ.filter (fun i => i ∉ Ihi),
            (if h : i ∈ Ihi then c ⟨i, h⟩ else 0) • e i = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have hnot : i ∉ Ihi := (Finset.mem_filter.mp hi).2
          simp [hnot]
        rw [hzero, add_zero]
        have hfilt : Finset.univ.filter (fun i => i ∈ Ihi) = Ihi := by ext i; simp
        rw [hfilt, ← Finset.sum_attach Ihi]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [i.2]
      have hu_perp : u ∈ Wᗮ := by rw [hu_eq]; exact (Submodule.orthogonalProjectionOnto_eq_zero_iff.mp hc)
      have hle_γ := hWperp u hu_perp
      have hq := hquad_c cFull
      have hsum_ge : ∀ i : Fin N, γ * ‖cFull i‖ ^ 2 ≤ lam i * ‖cFull i‖ ^ 2 := fun i => by
        dsimp only [cFull]
        by_cases hi : i ∈ Ihi
        · simp only [hi, ↓reduceDIte]
          have hgt : γ < lam i := (Finset.mem_filter.mp hi).2
          exact mul_le_mul_of_nonneg_right hgt.le (sq_nonneg _)
        · simp [hi]
      funext ⟨i₀, hi₀⟩
      by_contra hne
      have hpos_i0 : 0 < ‖c ⟨i₀, hi₀⟩‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
      have hgt_i0 : γ < lam i₀ := (Finset.mem_filter.mp hi₀).2
      have hstrict : γ * ‖cFull i₀‖ ^ 2 < lam i₀ * ‖cFull i₀‖ ^ 2 := by
        simp only [cFull, hi₀, ↓reduceDIte]; exact mul_lt_mul_of_pos_right hgt_i0 hpos_i0
      have hsum_lt : ∑ i : Fin N, γ * ‖cFull i‖ ^ 2 < ∑ i : Fin N, lam i * ‖cFull i‖ ^ 2 :=
        Finset.sum_lt_sum (fun i _ => hsum_ge i) ⟨i₀, Finset.mem_univ i₀, hstrict⟩
      rw [← Finset.mul_sum, ← hq.2, ← hq.1] at hsum_lt; linarith
    have hcard_le : Ihi.card ≤ d := by
      have h1 := LinearMap.finrank_le_finrank_of_injective hΨ_inj
      simpa [d] using h1
    have hsum_lam : ∑ i : Fin N, lam i ≤ (Ihi.card : ℝ) + (1 / (1 - γ)) * ∑ i : Fin N, lam i * (1 - lam i) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => γ < lam i)]
      have hp1 : ∑ i ∈ Ihi, lam i ≤ (Ihi.card : ℝ) := by
        calc
          ∑ i ∈ Ihi, lam i ≤ ∑ _i ∈ Ihi, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hlam_bd i).2
          _ = (Ihi.card : ℝ) := by simp
      have hp2 : ∑ i ∈ Finset.univ.filter (fun i => ¬ γ < lam i), lam i ≤
          (1 / (1 - γ)) * ∑ i : Fin N, lam i * (1 - lam i) := by
        calc
          ∑ i ∈ Finset.univ.filter (fun i => ¬ γ < lam i), lam i
            ≤ ∑ i ∈ Finset.univ.filter (fun i => ¬ γ < lam i), (1 / (1 - γ)) * (lam i * (1 - lam i)) := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hle : lam i ≤ γ := not_lt.mp (Finset.mem_filter.mp hi).2
              have hnn := (hlam_bd i).1
              have h1m : 1 - γ ≤ 1 - lam i := by linarith
              rw [one_div, inv_mul_eq_div, le_div_iff₀ h1mγ]; nlinarith
          _ = (1 / (1 - γ)) * ∑ i ∈ Finset.univ.filter (fun i => ¬ γ < lam i), lam i * (1 - lam i) := by
              rw [Finset.mul_sum]
          _ ≤ (1 / (1 - γ)) * ∑ i : Fin N, lam i * (1 - lam i) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              refine Finset.sum_le_univ_sum_of_nonneg fun i => ?_
              nlinarith [(hlam_bd i).1, (hlam_bd i).2]
      linarith
    have hcard_r : (Ihi.card : ℝ) ≤ (d : ℝ) := by exact_mod_cast hcard_le
    have htail_eps : tail * (1 + 1 / (1 - γ)) < ε := by
      have hpos : 0 < 1 + 1 / (1 - γ) := by positivity
      exact (lt_div_iff₀ hpos).mp hs_tail
    have hcomb : r * (volume S).toReal - tail ≤ (d : ℝ) + (1 / (1 - γ)) * (C * (1 + Real.log r) + tail) := by
      have h1 : (1 / (1 - γ)) * ∑ i : Fin N, lam i * (1 - lam i) ≤ (1 / (1 - γ)) * (C * (1 + Real.log r) + tail) :=
        mul_le_mul_of_nonneg_left hdef (by positivity)
      linarith [htr, hsum_lam, hcard_r, h1]
    have hrew : (1 / (1 - γ)) * (C * (1 + Real.log r) + tail) =
        (C / (1 - γ)) * (1 + Real.log r) + (1 / (1 - γ)) * tail := by ring
    linarith [hcomb, hrew, htail_eps]
  · -- (2) Interpolation bound: `dim W ≤ r |S| + 2 * C * (1 + log r)`!
    intro hW_ge
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨s, hs_tail⟩ := hexists_small_tail (ε / 2) (by positivity)
    obtain ⟨N, e, lam, _, hlam_bd, htr, hdef, _, hquad_w⟩ := htrunc s
    let tail : ℝ := ∑' k : {k : ι // k ∉ s}, concEnergy a r S (bP k.1 : PWSpec S)
    have htail_nn : 0 ≤ tail := tsum_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
    let Ihi : Finset (Fin N) := Finset.univ.filter (fun i => (1 / 2 : ℝ) ≤ lam i)
    let Φ : W →ₗ[ℂ] (Ihi → ℂ) :=
      { toFun := fun w i => ⟪e i.1, (w : PWSpec S)⟫_ℂ
        map_add' := fun w₁ w₂ => by ext i; exact inner_add_right _ _ _
        map_smul' := fun α w => by ext i; exact inner_smul_right _ _ _ }
    have hΦ_inj : Function.Injective Φ := by
      rw [injective_iff_map_eq_zero]; intro w hw
      have hzero_hi : ∀ i ∈ Ihi, ⟪e i, (w : PWSpec S)⟫_ℂ = 0 := fun i hi =>
        congrFun hw ⟨i, hi⟩
      have hq := hquad_w w
      have hge := hW_ge (w : PWSpec S) w.2
      by_contra hw_ne
      have hnorm_pos : 0 < ‖(w : PWSpec S)‖ ^ 2 := by
        have hne : (w : PWSpec S) ≠ 0 := fun h0 => hw_ne (Subtype.ext h0)
        exact sq_pos_of_pos (norm_pos_iff.mpr hne)
      have hex_lo : ∃ i₀ : Fin N, i₀ ∉ Ihi ∧ 0 < ‖⟪e i₀, (w : PWSpec S)⟫_ℂ‖ ^ 2 := by
        by_contra hall
        push Not at hall
        have hzero_all : ∀ i : Fin N, ‖⟪e i, (w : PWSpec S)⟫_ℂ‖ ^ 2 = 0 := fun i => by
          by_cases hi : i ∈ Ihi
          · rw [hzero_hi i hi, norm_zero, zero_pow two_ne_zero]
          · exact le_antisymm (hall i hi) (sq_nonneg _)
        rw [hq.2] at hnorm_pos; simp [hzero_all] at hnorm_pos
      obtain ⟨i₀, hi₀_not, hi₀_pos⟩ := hex_lo
      have hle_all : ∀ i : Fin N, lam i * ‖⟪e i, (w : PWSpec S)⟫_ℂ‖ ^ 2 ≤
          (1 / 2 : ℝ) * ‖⟪e i, (w : PWSpec S)⟫_ℂ‖ ^ 2 := fun i => by
        by_cases hi : i ∈ Ihi
        · simp [hzero_hi i hi]
        · have hlt : lam i < 1 / 2 := not_le.mp fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
          exact mul_le_mul_of_nonneg_right hlt.le (sq_nonneg _)
      have hlt_i0 : lam i₀ * ‖⟪e i₀, (w : PWSpec S)⟫_ℂ‖ ^ 2 < (1 / 2 : ℝ) * ‖⟪e i₀, (w : PWSpec S)⟫_ℂ‖ ^ 2 := by
        have hlt : lam i₀ < 1 / 2 := not_le.mp fun h => hi₀_not (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, h⟩)
        exact mul_lt_mul_of_pos_right hlt hi₀_pos
      have hsum_lt : ∑ i : Fin N, lam i * ‖⟪e i, (w : PWSpec S)⟫_ℂ‖ ^ 2 <
          ∑ i : Fin N, (1 / 2 : ℝ) * ‖⟪e i, (w : PWSpec S)⟫_ℂ‖ ^ 2 :=
        Finset.sum_lt_sum (fun i _ => hle_all i) ⟨i₀, Finset.mem_univ i₀, hlt_i0⟩
      rw [← Finset.mul_sum, ← hq.2, ← hq.1] at hsum_lt; linarith
    have hd_le : d ≤ Ihi.card := by
      have h1 := LinearMap.finrank_le_finrank_of_injective hΦ_inj
      simpa [d] using h1
    have hcard_le_sum : (Ihi.card : ℝ) ≤ (∑ i : Fin N, lam i) + 2 * ∑ i : Fin N, lam i * (1 - lam i) := by
      have h1 : (Ihi.card : ℝ) = ∑ _i ∈ Ihi, (1 : ℝ) := by simp
      rw [h1]
      calc
        ∑ _i ∈ Ihi, (1 : ℝ)
          ≤ ∑ i ∈ Ihi, (lam i + 2 * (lam i * (1 - lam i))) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hge : (1 / 2 : ℝ) ≤ lam i := (Finset.mem_filter.mp hi).2
            have hle : lam i ≤ 1 := (hlam_bd i).2
            nlinarith
        _ ≤ ∑ i : Fin N, (lam i + 2 * (lam i * (1 - lam i))) := by
            refine Finset.sum_le_univ_sum_of_nonneg fun i => ?_
            nlinarith [(hlam_bd i).1, (hlam_bd i).2]
        _ = (∑ i : Fin N, lam i) + 2 * ∑ i : Fin N, lam i * (1 - lam i) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hd_r : (d : ℝ) ≤ (Ihi.card : ℝ) := by exact_mod_cast hd_le
    linarith [hd_r, hcard_le_sum, htr, hdef, htail_nn, hs_tail]

end ConcentrationAndBoundaryDefect

/-! ## Section 4: Landau '67 Multi-Band Sampling & Interpolation Density Theorems -/

section Landau67MainTheorems

open PNP.FejerRealLineL1FourierCore

/-- **Separated Quadratic-Decay Tail Bound (`separated_inv_one_add_sq_bounds`):**
for any `δ`-separated set `Λ ⊆ ℝ` (`δ > 0`), any `t : ℝ`, and any finite subset `F : Finset ℝ`
with `∀ x ∈ F, x ∈ Λ`:
1. `∑ x ∈ F, 1 / (1 + (x - t) ^ 2) ≤ 6 * (1 / δ + 1)`;
2. for `R ≥ 1`, if `∀ x ∈ F, R ≤ |x - t|`, then
   `∑ x ∈ F, 1 / (1 + (x - t) ^ 2) ≤ 8 * (1 / δ + 1) / R`. -/
theorem separated_inv_one_add_sq_bounds {Λ : Set ℝ} {δ : ℝ} (hΛ : IsSeparated Λ δ) (t : ℝ)
    (F : Finset ℝ) (hF : ∀ x ∈ F, x ∈ Λ) :
    (∑ x ∈ F, (1 : ℝ) / (1 + (x - t) ^ 2) ≤ 6 * (1 / δ + 1)) ∧
    (∀ R : ℝ, 1 ≤ R → (∀ x ∈ F, R ≤ |x - t|) → ∑ x ∈ F, (1 : ℝ) / (1 + (x - t) ^ 2) ≤ 8 * (1 / δ + 1) / R) := by
  classical
  have hδ : 0 < δ := hΛ.1
  let shell : ℕ → Finset ℝ := fun k => F.filter fun x => (k : ℝ) ≤ |x - t| ∧ |x - t| < (k : ℝ) + 1
  have hshell_card : ∀ k : ℕ, ((shell k).card : ℝ) ≤ 2 * (1 / δ + 1) := by
    intro k
    let L : Set ℝ := Λ ∩ Icc (t - ((k : ℝ) + 1)) (t - (k : ℝ))
    let R : Set ℝ := Λ ∩ Icc (t + (k : ℝ)) (t + ((k : ℝ) + 1))
    have hL := finite_and_ncard_le_of_separated hΛ (a := t - ((k : ℝ) + 1)) (b := t - (k : ℝ)) (by linarith)
    have hR := finite_and_ncard_le_of_separated hΛ (a := t + (k : ℝ)) (b := t + ((k : ℝ) + 1)) (by linarith)
    have hsub : ((shell k : Set ℝ)) ⊆ L ∪ R := by
      intro x hx; rw [Finset.mem_coe, Finset.mem_filter] at hx
      have hxΛ : x ∈ Λ := hF x hx.1
      by_cases hge : t ≤ x
      · refine Or.inr ⟨hxΛ, ?_⟩
        rw [abs_of_nonneg (sub_nonneg.mpr hge)] at hx
        exact ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
      · refine Or.inl ⟨hxΛ, ?_⟩
        rw [abs_of_neg (sub_neg.mpr (not_le.mp hge))] at hx
        exact ⟨by linarith [hx.2.2], by linarith [hx.2.1]⟩
    have hcard_le : (shell k).card ≤ L.ncard + R.ncard := by
      have h1 := Set.ncard_le_ncard hsub (hL.1.union hR.1)
      rw [Set.ncard_coe_finset] at h1; exact le_trans h1 (Set.ncard_union_le L R)
    have hL_le : (L.ncard : ℝ) ≤ 1 / δ + 1 := by
      have h1 : (L.ncard : ℝ) ≤ (Nat.floor (((t - (k : ℝ)) - (t - ((k : ℝ) + 1))) / δ) : ℝ) + 1 := by
        dsimp only [L]; exact_mod_cast hL.2
      have h2 : (t - (k : ℝ)) - (t - ((k : ℝ) + 1)) = 1 := by ring
      rw [h2] at h1; linarith [Nat.floor_le (div_nonneg zero_le_one hδ.le)]
    have hR_le : (R.ncard : ℝ) ≤ 1 / δ + 1 := by
      have h1 : (R.ncard : ℝ) ≤ (Nat.floor (((t + ((k : ℝ) + 1)) - (t + (k : ℝ))) / δ) : ℝ) + 1 := by
        dsimp only [R]; exact_mod_cast hR.2
      have h2 : (t + ((k : ℝ) + 1)) - (t + (k : ℝ)) = 1 := by ring
      rw [h2] at h1; linarith [Nat.floor_le (div_nonneg zero_le_one hδ.le)]
    have hcr : ((shell k).card : ℝ) ≤ (L.ncard : ℝ) + (R.ncard : ℝ) := by exact_mod_cast hcard_le
    linarith
  have hexK : ∃ K : ℕ, ∀ x ∈ F, Nat.floor |x - t| < K := by
    refine ⟨F.sup (fun x => Nat.floor |x - t|) + 1, fun x hx => ?_⟩
    exact Nat.lt_succ_of_le (Finset.le_sup (f := fun y => Nat.floor |y - t|) hx)
  obtain ⟨K, hK⟩ := hexK
  have hsum_by_shells : ∀ N : ℕ, (∀ x ∈ F, (N : ℝ) ≤ |x - t|) → ∑ x ∈ F, (1 : ℝ) / (1 + (x - t) ^ 2) ≤
        2 * (1 / δ + 1) * ∑ k ∈ Finset.Ico N K, (1 : ℝ) / (1 + (k : ℝ) ^ 2) := by
    intro N hN
    have hpart : F = (Finset.Ico N K).biUnion shell := by
      ext x; simp only [Finset.mem_biUnion, Finset.mem_Ico, shell, Finset.mem_filter]; constructor
      · intro hx
        refine ⟨Nat.floor |x - t|, ⟨Nat.le_floor (hN x hx), hK x hx⟩, hx,
          Nat.floor_le (abs_nonneg _), Nat.lt_floor_add_one _⟩
      · rintro ⟨_, _, hx, _⟩; exact hx
    have hdisj : ((Finset.Ico N K) : Set ℕ).PairwiseDisjoint shell := by
      intro i _ j _ hij; change Disjoint (shell i) (shell j); rw [Finset.disjoint_left]; intro x hi hj
      simp only [shell, Finset.mem_filter] at hi hj; rcases lt_or_gt_of_ne hij with hlt | hgt
      · have : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
        linarith [hi.2.2, hj.2.1]
      · have : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hgt
        linarith [hj.2.2, hi.2.1]
    calc
      ∑ x ∈ F, (1 : ℝ) / (1 + (x - t) ^ 2)
        = ∑ k ∈ Finset.Ico N K, ∑ x ∈ shell k, (1 : ℝ) / (1 + (x - t) ^ 2) := by
            conv_lhs => rw [hpart]
            exact Finset.sum_biUnion hdisj
      _ ≤ ∑ k ∈ Finset.Ico N K, ((shell k).card : ℝ) * ((1 : ℝ) / (1 + (k : ℝ) ^ 2)) := by
            refine Finset.sum_le_sum fun k _ => ?_
            calc
              ∑ x ∈ shell k, (1 : ℝ) / (1 + (x - t) ^ 2)
                ≤ ∑ _x ∈ shell k, (1 : ℝ) / (1 + (k : ℝ) ^ 2) := by
                    refine Finset.sum_le_sum fun x hx => ?_
                    have hge : (k : ℝ) ≤ |x - t| := (Finset.mem_filter.mp hx).2.1
                    have hsq : (k : ℝ) ^ 2 ≤ (x - t) ^ 2 := by
                      rw [← sq_abs (x - t)]
                      exact sq_le_sq' (by linarith [abs_nonneg (x - t), Nat.cast_nonneg (α := ℝ) k]) hge
                    exact one_div_le_one_div_of_le (by positivity) (by linarith)
              _ = ((shell k).card : ℝ) * ((1 : ℝ) / (1 + (k : ℝ) ^ 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.Ico N K, (2 * (1 / δ + 1)) * ((1 : ℝ) / (1 + (k : ℝ) ^ 2)) := by
            refine Finset.sum_le_sum fun k _ =>
              mul_le_mul_of_nonneg_right (hshell_card k) (by positivity)
      _ = 2 * (1 / δ + 1) * ∑ k ∈ Finset.Ico N K, (1 : ℝ) / (1 + (k : ℝ) ^ 2) := by rw [← Finset.mul_sum]
  have htelescope_ge2 : ∀ M : ℕ, 2 ≤ M → ∀ L : ℕ,
      ∑ k ∈ Finset.Ico M L, (1 : ℝ) / (1 + (k : ℝ) ^ 2) ≤ (1 : ℝ) / ((M : ℝ) - 1) := by
    intro M hM L
    have hstrong : ∀ m : ℕ, M ≤ m → ∑ k ∈ Finset.Ico M m, (1 : ℝ) / (1 + (k : ℝ) ^ 2) ≤
          (1 : ℝ) / ((M : ℝ) - 1) - (1 : ℝ) / ((m : ℝ) - 1) := by
      intro m hm
      induction m with
      | zero => omega
      | succ j ihj =>
        by_cases hMj : M ≤ j
        · rw [Finset.sum_Ico_succ_top hMj]
          have hj2 : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (le_trans hM hMj)
          have h1 : (0 : ℝ) < (j : ℝ) - 1 := by linarith
          have h2 : (0 : ℝ) < (j : ℝ) := by linarith
          have hdiff : (1 : ℝ) / ((j : ℝ) - 1) - (1 : ℝ) / (j : ℝ) = 1 / (((j : ℝ) - 1) * (j : ℝ)) := by
            field_simp; ring
          have hle_j : (1 : ℝ) / (1 + (j : ℝ) ^ 2) ≤ (1 : ℝ) / ((j : ℝ) - 1) - (1 : ℝ) / (j : ℝ) := by
            rw [hdiff]; exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
          have hcast : (((j + 1 : ℕ) : ℝ) - 1) = (j : ℝ) := by push_cast; ring
          rw [hcast]; linarith [ihj hMj]
        · have heq : j + 1 = M := by omega
          rw [heq, Finset.Ico_self, Finset.sum_empty, sub_self]
    by_cases hML : M ≤ L
    · have hfin := hstrong L hML
      have hL2 : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (le_trans hM hML)
      have hpos : (0 : ℝ) ≤ (1 : ℝ) / ((L : ℝ) - 1) := by
        have : (0 : ℝ) < (L : ℝ) - 1 := by linarith
        positivity
      linarith
    · rw [Finset.Ico_eq_empty_of_le (le_of_not_ge hML), Finset.sum_empty]
      have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      have : (0 : ℝ) < (M : ℝ) - 1 := by linarith
      positivity
  have hsum_ge1 : ∀ N : ℕ, 1 ≤ N → ∑ k ∈ Finset.Ico N K, (1 : ℝ) / (1 + (k : ℝ) ^ 2) ≤ 2 / (N : ℝ) := by
    intro N hN
    by_cases hN1 : N = 1
    · subst hN1
      by_cases hK2 : 2 ≤ K
      · have hsplit : Finset.Ico 1 K = insert 1 (Finset.Ico 2 K) := by
          ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp)]
        have h2 := htelescope_ge2 2 le_rfl K
        norm_num at h2 ⊢; linarith
      · have hsub : Finset.Ico 1 K ⊆ {1} := fun k hk => by
          simp only [Finset.mem_Ico, Finset.mem_singleton] at hk ⊢; omega
        calc
          ∑ k ∈ Finset.Ico 1 K, (1 : ℝ) / (1 + (k : ℝ) ^ 2)
            ≤ ∑ k ∈ ({1} : Finset ℕ), (1 : ℝ) / (1 + (k : ℝ) ^ 2) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
          _ ≤ 2 / ((1 : ℕ) : ℝ) := by norm_num
    · have hN2 : 2 ≤ N := by omega
      have h1 := htelescope_ge2 N hN2 K
      have hNr : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
      have h2 : (1 : ℝ) / ((N : ℝ) - 1) ≤ 2 / (N : ℝ) := by rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
      exact le_trans h1 h2
  constructor
  · have h0 := hsum_by_shells 0 (fun x _ => by simp)
    have hsum0 : ∑ k ∈ Finset.Ico 0 K, (1 : ℝ) / (1 + (k : ℝ) ^ 2) ≤ 3 := by
      by_cases hK1 : 1 ≤ K
      · have hsplit : Finset.Ico 0 K = insert 0 (Finset.Ico 1 K) := by
          ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp)]
        have h1 := hsum_ge1 1 le_rfl
        norm_num at h1 ⊢; linarith
      · have hK0 : K = 0 := by omega
        subst hK0; simp
    have hfac : 0 ≤ 2 * (1 / δ + 1) := by positivity
    calc
      ∑ x ∈ F, (1 : ℝ) / (1 + (x - t) ^ 2)
        ≤ 2 * (1 / δ + 1) * ∑ k ∈ Finset.Ico 0 K, (1 : ℝ) / (1 + (k : ℝ) ^ 2) := h0
      _ ≤ 2 * (1 / δ + 1) * 3 := mul_le_mul_of_nonneg_left hsum0 hfac
      _ = 6 * (1 / δ + 1) := by ring
  · intro R hR hdist
    let N : ℕ := Nat.floor R
    have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hR)
    have hN_le : (N : ℝ) ≤ R := Nat.floor_le (by linarith)
    have hN_ge : R / 2 ≤ (N : ℝ) := by
      have h1 : R < (N : ℝ) + 1 := Nat.lt_floor_add_one R
      have h2 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
      linarith
    have hsh := hsum_by_shells N (fun x hx => le_trans hN_le (hdist x hx))
    have h1 := hsum_ge1 N hN1
    have h2 : (2 : ℝ) / (N : ℝ) ≤ 4 / R := by
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      rw [div_le_div_iff₀ hNpos (by linarith)]; linarith
    have hfac : 0 ≤ 2 * (1 / δ + 1) := by positivity
    calc
      ∑ x ∈ F, (1 : ℝ) / (1 + (x - t) ^ 2)
        ≤ 2 * (1 / δ + 1) * ∑ k ∈ Finset.Ico N K, (1 : ℝ) / (1 + (k : ℝ) ^ 2) := hsh
      _ ≤ 2 * (1 / δ + 1) * (4 / R) := mul_le_mul_of_nonneg_left (le_trans h1 h2) hfac
      _ = 8 * (1 / δ + 1) / R := by ring

private lemma continuous_vpKernel (α : ℝ) : Continuous (vpKernel α) := by
  unfold vpKernel; exact Complex.continuous_ofReal.comp
    ((continuous_const.mul (continuous_fejerKernel.comp (continuous_const.mul continuous_id))).sub
      (continuous_const.mul (continuous_fejerKernel.comp (continuous_const.mul continuous_id))))

/-- **De la Vallée Poussin Reproducing Kernel Identity & Quadratic Decay on `PW_S`:**
if `S ⊆ [-M, M]` (`M > 0`), then for `α := 2 * Real.pi * M` and every `F : PWSpec S`:
1. `‖vpKernel α u‖ ≤ (3 / Real.pi) * α` and `‖vpKernel α u‖ ≤ (6 / (Real.pi * α)) / u ^ 2` (`u ≠ 0`),
   hence `‖vpKernel α u‖ ≤ C_M / (1 + u ^ 2)` for an explicit `C_M > 0`;
2. **Exact Band-Reproducing Formula:**
   `pwEval S F t = ∫ u : ℝ, pwEval S F u * vpKernel α (t - u) ∂volume` for all `t : ℝ`. -/
theorem vpKernel_reproducing_pwEval {S : Set ℝ} (hSm : MeasurableSet S) (hS : volume S < ∞)
    {M : ℝ} (hM : 0 < M) (hSM : S ⊆ Icc (-M) M) :
    let α : ℝ := 2 * Real.pi * M
    (∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, ‖vpKernel α u‖ ≤ C / (1 + u ^ 2)) ∧
    (∀ (F : PWSpec S) (t : ℝ),
      pwEval S F t = ∫ u : ℝ, pwEval S F u * vpKernel α (t - u) ∂volume) := by
  intro α
  have hα : 0 < α := by positivity
  constructor
  · refine ⟨max (6 * α / Real.pi) (12 / (Real.pi * α)), lt_of_lt_of_le (by positivity) (le_max_left _ _), ?_⟩
    intro u; unfold vpKernel
    have hnorm : ‖((2 * (2 * α) * fejerKernel (2 * α * u) - α * fejerKernel (α * u) : ℝ) : ℂ)‖ ≤
        4 * α * fejerKernel (2 * α * u) + α * fejerKernel (α * u) := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have h1 := fejerKernel_nonneg (2 * α * u)
      have h2 := fejerKernel_nonneg (α * u)
      calc
        |2 * (2 * α) * fejerKernel (2 * α * u) - α * fejerKernel (α * u)|
          ≤ |2 * (2 * α) * fejerKernel (2 * α * u)| + |α * fejerKernel (α * u)| := abs_sub _ _
        _ = 4 * α * fejerKernel (2 * α * u) + α * fejerKernel (α * u) := by
            rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]; ring
    by_cases hu : |u| ≤ 1
    · have h1 := fejerKernel_le_const (2 * α * u)
      have h2 := fejerKernel_le_const (α * u)
      have hnum : 4 * α * fejerKernel (2 * α * u) + α * fejerKernel (α * u) ≤ 3 * α / Real.pi := by
        have hpi : 0 < Real.pi := Real.pi_pos
        have ha : 4 * α * fejerKernel (2 * α * u) ≤ 4 * α * (1 / (2 * Real.pi)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        have hb : α * fejerKernel (α * u) ≤ α * (1 / (2 * Real.pi)) := mul_le_mul_of_nonneg_left h2 (by positivity)
        have hsum : 4 * α * (1 / (2 * Real.pi)) + α * (1 / (2 * Real.pi)) = (5 / 2) * α / Real.pi := by
          field_simp; ring
        have hle : (5 / 2) * α / Real.pi ≤ 3 * α / Real.pi := div_le_div_of_nonneg_right (by linarith) hpi.le
        linarith
      have hu2 : 1 + u ^ 2 ≤ 2 := by
        have : u ^ 2 ≤ 1 := by rw [← sq_abs u]; nlinarith [abs_nonneg u]
        linarith
      have hle_c : 3 * α / Real.pi ≤ (max (6 * α / Real.pi) (12 / (Real.pi * α))) / (1 + u ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        have hm : 6 * α / Real.pi ≤ max (6 * α / Real.pi) (12 / (Real.pi * α)) := le_max_left _ _
        have hmul : (3 * α / Real.pi) * (1 + u ^ 2) ≤ (3 * α / Real.pi) * 2 :=
          mul_le_mul_of_nonneg_left hu2 (by positivity)
        have h2 : (3 * α / Real.pi) * 2 = 6 * α / Real.pi := by ring
        linarith
      exact le_trans hnorm (le_trans hnum hle_c)
    · push Not at hu
      have hu_ne : u ≠ 0 := fun h => by simp [h] at hu; linarith
      have hu1 : 1 ≤ u ^ 2 := by rw [← sq_abs u]; nlinarith
      have h1 := fejerKernel_le_inv_sq (t := 2 * α * u) (by positivity)
      have h2 := fejerKernel_le_inv_sq (t := α * u) (by positivity)
      have hnum : 4 * α * fejerKernel (2 * α * u) + α * fejerKernel (α * u) ≤ (6 / (Real.pi * α)) / u ^ 2 := by
        have ha : 4 * α * fejerKernel (2 * α * u) ≤ 4 * α * (2 / (Real.pi * (2 * α * u) ^ 2)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        have hb : α * fejerKernel (α * u) ≤ α * (2 / (Real.pi * (α * u) ^ 2)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        have hsum : 4 * α * (2 / (Real.pi * (2 * α * u) ^ 2)) + α * (2 / (Real.pi * (α * u) ^ 2)) =
            (4 / (Real.pi * α)) / u ^ 2 := by
          have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
          have ha_ne : α ≠ 0 := hα.ne'
          field_simp; ring
        have hle : (4 / (Real.pi * α)) / u ^ 2 ≤ (6 / (Real.pi * α)) / u ^ 2 :=
          div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) (by positivity)) (sq_nonneg u)
        linarith
      have h1u : 1 + u ^ 2 ≤ 2 * u ^ 2 := by linarith
      have hle_c : (6 / (Real.pi * α)) / u ^ 2 ≤ (max (6 * α / Real.pi) (12 / (Real.pi * α))) / (1 + u ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hm : 12 / (Real.pi * α) ≤ max (6 * α / Real.pi) (12 / (Real.pi * α)) := le_max_right _ _
        have hmul1 : (6 / (Real.pi * α)) * (1 + u ^ 2) ≤ (6 / (Real.pi * α)) * (2 * u ^ 2) :=
          mul_le_mul_of_nonneg_left h1u (by positivity)
        have hmul2 : (12 / (Real.pi * α)) * u ^ 2 ≤ max (6 * α / Real.pi) (12 / (Real.pi * α)) * u ^ 2 :=
          mul_le_mul_of_nonneg_right hm (sq_nonneg u)
        have h2 : (6 / (Real.pi * α)) * (2 * u ^ 2) = (12 / (Real.pi * α)) * u ^ 2 := by ring
        linarith
      exact le_trans hnorm (le_trans hnum hle_c)
  · intro F t
    have hvp_int : Integrable (vpKernel α) volume := integrable_vpKernel hα
    have : IsFiniteMeasure (volume.restrict S) := ⟨by simpa using hS⟩
    have hF1 : Integrable (F : ℝ → ℂ) (volume.restrict S) := (Lp.memLp F).integrable one_le_two
    let μS : Measure ℝ := volume.restrict S
    let H : ℝ × ℝ → ℂ := fun p =>
      (F p.2 * Complex.exp (2 * Real.pi * p.1 * p.2 * Complex.I)) * vpKernel α (t - p.1)
    have hvp_cont : Continuous (vpKernel α) := continuous_vpKernel α
    have hH_meas : AEStronglyMeasurable H (volume.prod μS) := by
      have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ => F p.2) (volume.prod μS) := (Lp.aestronglyMeasurable F).comp_snd
      have h2 : Measurable (fun p : ℝ × ℝ => Complex.exp (2 * Real.pi * p.1 * p.2 * Complex.I)) := by fun_prop
      have h3 : Measurable (fun p : ℝ × ℝ => vpKernel α (t - p.1)) :=
        hvp_cont.measurable.comp (measurable_const.sub measurable_fst)
      exact (h1.mul h2.aestronglyMeasurable).mul h3.aestronglyMeasurable
    have hH_int : Integrable H (volume.prod μS) := by
      have hvp_shift : Integrable (fun u : ℝ => ‖vpKernel α (t - u)‖) volume := hvp_int.norm.comp_sub_left t
      have hdom : Integrable (fun p : ℝ × ℝ => ‖vpKernel α (t - p.1)‖ * ‖F p.2‖) (volume.prod μS) :=
        hvp_shift.mul_prod hF1.norm
      refine hdom.mono' hH_meas (Eventually.of_forall fun p => ?_)
      dsimp only [H]
      have he : ‖Complex.exp (2 * Real.pi * p.1 * p.2 * Complex.I)‖ = 1 := by
        have : 2 * Real.pi * p.1 * p.2 * Complex.I = ((2 * Real.pi * p.1 * p.2 : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, norm_mul, he, mul_one, mul_comm]
    have hrhs : (∫ u : ℝ, pwEval S F u * vpKernel α (t - u) ∂volume) = ∫ u : ℝ, ∫ ξ : ℝ, H (u, ξ) ∂μS ∂volume := by
      congr 1; funext u; unfold pwEval; rw [← integral_mul_const]
    rw [hrhs, integral_integral_swap hH_int]; unfold pwEval
    refine setIntegral_congr_fun hSm fun ξ hξ => ?_
    dsimp only [H]
    have hpull : (∫ u : ℝ, F ξ * Complex.exp (2 * Real.pi * u * ξ * Complex.I) * vpKernel α (t - u) ∂volume) =
        F ξ * ∫ u : ℝ, Complex.exp (2 * Real.pi * u * ξ * Complex.I) * vpKernel α (t - u) ∂volume := by
      rw [← integral_const_mul]; congr 1; funext u; ring
    rw [hpull]; congr 1
    have hsub := MeasureTheory.integral_sub_left_eq_self
      (fun s : ℝ => Complex.exp (2 * Real.pi * (t - s) * ξ * Complex.I) * vpKernel α s) volume t
    have hrew : (∫ u : ℝ, Complex.exp (2 * Real.pi * u * ξ * Complex.I) * vpKernel α (t - u) ∂volume) =
        ∫ s : ℝ, Complex.exp (2 * Real.pi * (t - s) * ξ * Complex.I) * vpKernel α s ∂volume := by
      rw [← hsub]; congr 1; funext u; congr 2; push_cast; ring
    rw [hrew]
    have hfact : ∀ s : ℝ,
        Complex.exp (2 * Real.pi * (t - s) * ξ * Complex.I) * vpKernel α s =
          Complex.exp (2 * Real.pi * t * ξ * Complex.I) *
            (Complex.exp (-(s * ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I)) * vpKernel α s) := by
      intro s; rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    simp_rw [hfact, integral_const_mul]
    have hhat : realFourier (vpKernel α) (2 * Real.pi * ξ) = 1 := by
      have hξM := hSM hξ
      have habs : |2 * Real.pi * ξ| ≤ α := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
        have h1 : |ξ| ≤ M := abs_le.mpr hξM
        dsimp only [α]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
      exact realFourier_vpKernel_eq_one hα habs
    change Complex.exp (2 * Real.pi * t * ξ * Complex.I) =
      Complex.exp (2 * Real.pi * t * ξ * Complex.I) * realFourier (vpKernel α) (2 * Real.pi * ξ)
    rw [hhat, mul_one]

/-- **Multi-Band Local-Sample Tail Bound (`multiband_tail_sampling_bound`):**
for any finite multi-band `B`, `δ`-separated `Λ ⊆ ℝ`, and box bound `S = bandSet B ⊆ [-M, M]`,
there exist explicit constants `B_0 > 0` and `K_tail > 0` such that:
1. **(Plancherel–Pólya Bessel Bound):** for every finite `G ⊆ Λ` and every `F : PWSpec S`,
   `∑ λ ∈ G, ‖pwEval S F λ‖ ^ 2 ≤ B_0 * ‖F‖ ^ 2`;
2. **(Local Tail Control):** for any interval `[a, a + r]`, any buffer `R ≥ 1`, any `F : PWSpec S`,
   if `pwEval S F λ = 0` for all `λ ∈ Λ ∩ [a - R, a + r + R]` and `G ⊆ Λ`, then
   `∑ λ ∈ G, ‖pwEval S F λ‖ ^ 2` — more directly, for every `t ∈ [a, a + r]` and any finite
   `G ⊆ Λ \ [a - R, a + r + R]`,
   `∑ λ ∈ G, ‖pwEval S F λ‖ ^ 2 ≤ (K_tail / R) * concEnergy a r S F + B_0 * (‖F‖ ^ 2 - concEnergy a r S F)`. -/
theorem multiband_tail_sampling_bound {B : List Band} {Λ : Set ℝ} {δ : ℝ} (hΛ : IsSeparated Λ δ) :
    ∃ (B0 Ktail : ℝ), 0 < B0 ∧ 0 < Ktail ∧ (∀ (F : PWSpec (bandSet B)) (G : Finset ℝ), (∀ x ∈ G, x ∈ Λ) →
        ∑ x ∈ G, ‖pwEval (bandSet B) F x‖ ^ 2 ≤ B0 * ‖F‖ ^ 2) ∧
      (∀ (a r R : ℝ), 0 ≤ r → 1 ≤ R → ∀ (F : PWSpec (bandSet B)) (G : Finset ℝ),
        (∀ x ∈ G, x ∈ Λ ∧ x ∉ Icc (a - R) (a + r + R)) →
        ∑ x ∈ G, ‖pwEval (bandSet B) F x‖ ^ 2 ≤ (Ktail / R) * concEnergy a r (bandSet B) F +
            B0 * (‖F‖ ^ 2 - concEnergy a r (bandSet B) F)) := by
  let S : Set ℝ := bandSet B
  have hSm : MeasurableSet S := measurableSet_bandSet B
  have hS : volume S < ∞ := volume_bandSet_lt_top B
  obtain ⟨M, hM, hSM⟩ := exists_box_bandSet B
  obtain ⟨⟨C, hC_pos, hvp_bd⟩, hrep⟩ := vpKernel_reproducing_pwEval hSm hS hM hSM
  let α : ℝ := 2 * Real.pi * M
  have hint_inv : Integrable (fun u : ℝ => (1 : ℝ) / (1 + u ^ 2)) volume := by
    have h1 := integrable_inv_one_add_sq
    simpa [one_div] using h1
  have hI_val : ∫ u : ℝ, (1 : ℝ) / (1 + u ^ 2) ∂volume = Real.pi := by simp [one_div]
  let D : ℝ := 6 * (1 / δ + 1)
  have hD_pos : 0 < D := by have := hΛ.1; positivity
  let B0 : ℝ := 2 * (C ^ 2 * Real.pi * D)
  let Ktail : ℝ := 2 * (C ^ 2 * Real.pi * (8 * (1 / δ + 1)))
  have hB0_pos : 0 < B0 := by have := Real.pi_pos; positivity
  have hK_pos : 0 < Ktail := by have := Real.pi_pos; have := hΛ.1; positivity
  have hpt_cs : ∀ (F : PWSpec S) (x : ℝ) (E : Set ℝ), MeasurableSet E →
      ‖∫ u in E, pwEval S F u * vpKernel α (x - u) ∂volume‖ ^ 2 ≤
        (C ^ 2 * Real.pi) * ∫ u in E, ‖pwEval S F u‖ ^ 2 * ((1 : ℝ) / (1 + (x - u) ^ 2)) ∂volume := by
    intro F x E hEm
    have hpl := pwEval_plancherel hSm hS F
    have hker_cont : Continuous fun u : ℝ => (1 : ℝ) / (1 + (x - u) ^ 2) :=
      continuous_const.div (continuous_const.add ((continuous_const.sub continuous_id).pow 2))
        fun u => by positivity
    have hker_int : IntegrableOn (fun u : ℝ => (1 : ℝ) / (1 + (x - u) ^ 2)) E volume :=
      (hint_inv.comp_sub_left x).integrableOn
    have hker_val : ∫ u in E, (1 : ℝ) / (1 + (x - u) ^ 2) ∂volume ≤ Real.pi := by
      calc
        ∫ u in E, (1 : ℝ) / (1 + (x - u) ^ 2) ∂volume
          ≤ ∫ u : ℝ, (1 : ℝ) / (1 + (x - u) ^ 2) ∂volume :=
            setIntegral_le_integral (hint_inv.comp_sub_left x) (Eventually.of_forall fun _ => by positivity)
        _ = ∫ u : ℝ, (1 : ℝ) / (1 + u ^ 2) ∂volume :=
            MeasureTheory.integral_sub_left_eq_self (fun u => (1 : ℝ) / (1 + u ^ 2)) volume x
        _ = Real.pi := hI_val
    have hprod_int : IntegrableOn (fun u : ℝ => ‖pwEval S F u‖ ^ 2 * ((1 : ℝ) / (1 + (x - u) ^ 2))) E volume := by
      refine hpl.1.integrableOn.mono'
        ((((continuous_pwEval hS F).norm.pow 2).mul hker_cont).aestronglyMeasurable)
        (Eventually.of_forall fun u => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have h1 : (1 : ℝ) / (1 + (x - u) ^ 2) ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
      nlinarith [sq_nonneg ‖pwEval S F u‖]
    have hB1_int : IntegrableOn (fun u : ℝ => ‖pwEval S F u‖ * ((1 : ℝ) / (1 + (x - u) ^ 2))) E volume := by
      refine (hprod_int.add hker_int).mono'
        (((continuous_pwEval hS F).norm.mul hker_cont).aestronglyMeasurable)
        (Eventually.of_forall fun u => ?_)
      dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have h1 : ‖pwEval S F u‖ ≤ ‖pwEval S F u‖ ^ 2 + 1 := by nlinarith [norm_nonneg (pwEval S F u)]
      have hpos : 0 ≤ (1 : ℝ) / (1 + (x - u) ^ 2) := by positivity
      nlinarith
    have hcs_real : (∫ u in E, ‖pwEval S F u‖ * ((1 : ℝ) / (1 + (x - u) ^ 2)) ∂volume) ^ 2 ≤
        (∫ u in E, ‖pwEval S F u‖ ^ 2 * ((1 : ℝ) / (1 + (x - u) ^ 2)) ∂volume) *
          (∫ u in E, (1 : ℝ) / (1 + (x - u) ^ 2) ∂volume) := by
      let A1 : ℝ := ∫ u in E, ‖pwEval S F u‖ ^ 2 * ((1 : ℝ) / (1 + (x - u) ^ 2)) ∂volume
      let B1 : ℝ := ∫ u in E, ‖pwEval S F u‖ * ((1 : ℝ) / (1 + (x - u) ^ 2)) ∂volume
      let C1 : ℝ := ∫ u in E, (1 : ℝ) / (1 + (x - u) ^ 2) ∂volume
      have hquad : ∀ s : ℝ, 0 ≤ s ^ 2 * A1 - 2 * s * B1 + C1 := by
        intro s
        have hpt : ∀ u : ℝ,
            s ^ 2 * (‖pwEval S F u‖ ^ 2 * ((1 : ℝ) / (1 + (x - u) ^ 2))) -
              2 * s * (‖pwEval S F u‖ * ((1 : ℝ) / (1 + (x - u) ^ 2))) +
              (1 : ℝ) / (1 + (x - u) ^ 2) =
            (s * ‖pwEval S F u‖ - 1) ^ 2 * ((1 : ℝ) / (1 + (x - u) ^ 2)) := fun u => by ring
        have h1 : (∫ u in E,
              (s ^ 2 * (‖pwEval S F u‖ ^ 2 * ((1 : ℝ) / (1 + (x - u) ^ 2))) -
                2 * s * (‖pwEval S F u‖ * ((1 : ℝ) / (1 + (x - u) ^ 2)))) +
                (1 : ℝ) / (1 + (x - u) ^ 2) ∂volume) =
            (∫ u in E,
              s ^ 2 * (‖pwEval S F u‖ ^ 2 * ((1 : ℝ) / (1 + (x - u) ^ 2))) -
                2 * s * (‖pwEval S F u‖ * ((1 : ℝ) / (1 + (x - u) ^ 2))) ∂volume) + C1 :=
          integral_add ((hprod_int.const_mul (s ^ 2)).sub (hB1_int.const_mul (2 * s))) hker_int
        have h2 : (∫ u in E,
              s ^ 2 * (‖pwEval S F u‖ ^ 2 * ((1 : ℝ) / (1 + (x - u) ^ 2))) -
                2 * s * (‖pwEval S F u‖ * ((1 : ℝ) / (1 + (x - u) ^ 2))) ∂volume) =
            s ^ 2 * A1 - 2 * s * B1 := by
          rw [integral_sub (hprod_int.const_mul (s ^ 2)) (hB1_int.const_mul (2 * s)),
            integral_const_mul, integral_const_mul]
        have heq : s ^ 2 * A1 - 2 * s * B1 + C1 =
            ∫ u in E, (s * ‖pwEval S F u‖ - 1) ^ 2 * ((1 : ℝ) / (1 + (x - u) ^ 2)) ∂volume := by
          simp_rw [← hpt]; linarith
        rw [heq]
        exact integral_nonneg fun _ => by positivity
      have hA1_nn : 0 ≤ A1 := integral_nonneg fun _ => by positivity
      change B1 ^ 2 ≤ A1 * C1
      by_cases hA0 : A1 = 0
      · have hB0 : B1 = 0 := by
          by_contra hne
          have h3 := hquad ((C1 + 1) / (2 * B1))
          rw [hA0, mul_zero, zero_sub] at h3
          have : 2 * ((C1 + 1) / (2 * B1)) * B1 = C1 + 1 := by field_simp
          linarith
        rw [hA0, hB0]; simp
      · have hA_pos : 0 < A1 := lt_of_le_of_ne hA1_nn (Ne.symm hA0)
        have h := hquad (B1 / A1)
        have hrew : (B1 / A1) ^ 2 * A1 - 2 * (B1 / A1) * B1 + C1 = C1 - B1 ^ 2 / A1 := by field_simp; ring
        rw [hrew] at h
        have hle : B1 ^ 2 / A1 ≤ C1 := by linarith
        exact (div_le_iff₀ hA_pos).mp hle |> fun h' => by linarith
    have hnorm_le : ‖∫ u in E, pwEval S F u * vpKernel α (x - u) ∂volume‖ ≤
        C * ∫ u in E, ‖pwEval S F u‖ * ((1 : ℝ) / (1 + (x - u) ^ 2)) ∂volume := by
      have hvp_cont : Continuous (vpKernel α) := by
        unfold vpKernel; exact Complex.continuous_ofReal.comp
          ((continuous_const.mul (continuous_fejerKernel.comp (continuous_const.mul continuous_id))).sub
            (continuous_const.mul (continuous_fejerKernel.comp (continuous_const.mul continuous_id))))
      have hint_main : IntegrableOn (fun u : ℝ => pwEval S F u * vpKernel α (x - u)) E volume := by
        refine (hB1_int.const_mul C).mono'
          (((continuous_pwEval hS F).mul (hvp_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
          (Eventually.of_forall fun u => ?_)
        rw [norm_mul]
        calc
          ‖pwEval S F u‖ * ‖vpKernel α (x - u)‖
            ≤ ‖pwEval S F u‖ * (C / (1 + (x - u) ^ 2)) := mul_le_mul_of_nonneg_left (hvp_bd (x - u)) (norm_nonneg _)
          _ = C * (‖pwEval S F u‖ * ((1 : ℝ) / (1 + (x - u) ^ 2))) := by ring
      calc
        ‖∫ u in E, pwEval S F u * vpKernel α (x - u) ∂volume‖
          ≤ ∫ u in E, ‖pwEval S F u * vpKernel α (x - u)‖ ∂volume := norm_integral_le_integral_norm _
        _ ≤ ∫ u in E, C * (‖pwEval S F u‖ * ((1 : ℝ) / (1 + (x - u) ^ 2))) ∂volume := by
            refine setIntegral_mono_on hint_main.norm (hB1_int.const_mul C) hEm fun u _ => ?_
            rw [norm_mul]
            calc
              ‖pwEval S F u‖ * ‖vpKernel α (x - u)‖
                ≤ ‖pwEval S F u‖ * (C / (1 + (x - u) ^ 2)) :=
                  mul_le_mul_of_nonneg_left (hvp_bd (x - u)) (norm_nonneg _)
              _ = C * (‖pwEval S F u‖ * ((1 : ℝ) / (1 + (x - u) ^ 2))) := by ring
        _ = C * ∫ u in E, ‖pwEval S F u‖ * ((1 : ℝ) / (1 + (x - u) ^ 2)) ∂volume := integral_const_mul C _
    have hnn_rhs : 0 ≤ C * ∫ u in E, ‖pwEval S F u‖ * ((1 : ℝ) / (1 + (x - u) ^ 2)) ∂volume :=
      mul_nonneg hC_pos.le (integral_nonneg fun _ => by positivity)
    have hsq := sq_le_sq' (by linarith [norm_nonneg (∫ u in E, pwEval S F u * vpKernel α (x - u) ∂volume),
      hnn_rhs]) hnorm_le
    rw [mul_pow] at hsq
    have hprod_nn : 0 ≤ ∫ u in E, ‖pwEval S F u‖ ^ 2 * ((1 : ℝ) / (1 + (x - u) ^ 2)) ∂volume :=
      integral_nonneg fun _ => by positivity
    calc
      ‖∫ u in E, pwEval S F u * vpKernel α (x - u) ∂volume‖ ^ 2
        ≤ C ^ 2 * (∫ u in E, ‖pwEval S F u‖ * ((1 : ℝ) / (1 + (x - u) ^ 2)) ∂volume) ^ 2 := hsq
      _ ≤ C ^ 2 * ((∫ u in E, ‖pwEval S F u‖ ^ 2 * ((1 : ℝ) / (1 + (x - u) ^ 2)) ∂volume) *
            (∫ u in E, (1 : ℝ) / (1 + (x - u) ^ 2) ∂volume)) :=
          mul_le_mul_of_nonneg_left hcs_real (sq_nonneg C)
      _ ≤ C ^ 2 * ((∫ u in E, ‖pwEval S F u‖ ^ 2 * ((1 : ℝ) / (1 + (x - u) ^ 2)) ∂volume) * Real.pi) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hker_val hprod_nn) (sq_nonneg C)
      _ = (C ^ 2 * Real.pi) * ∫ u in E, ‖pwEval S F u‖ ^ 2 * ((1 : ℝ) / (1 + (x - u) ^ 2)) ∂volume := by ring
  have hsum_int_bound : ∀ (F : PWSpec S) (G : Finset ℝ) (E : Set ℝ) (K0 : ℝ),
      MeasurableSet E → (∀ u ∈ E, ∑ x ∈ G, (1 : ℝ) / (1 + (x - u) ^ 2) ≤ K0) →
      ∑ x ∈ G, ∫ u in E, ‖pwEval S F u‖ ^ 2 * ((1 : ℝ) / (1 + (x - u) ^ 2)) ∂volume ≤
        K0 * ∫ u in E, ‖pwEval S F u‖ ^ 2 ∂volume := by
    intro F G E K0 hEm hK0
    have hpl := pwEval_plancherel hSm hS F
    have hint_x : ∀ x ∈ G, IntegrableOn (fun u : ℝ => ‖pwEval S F u‖ ^ 2 * ((1 : ℝ) / (1 + (x - u) ^ 2))) E volume := by
      intro x _
      have hkc : Continuous fun u : ℝ => (1 : ℝ) / (1 + (x - u) ^ 2) :=
        continuous_const.div (continuous_const.add ((continuous_const.sub continuous_id).pow 2))
          fun u => by positivity
      refine hpl.1.integrableOn.mono'
        ((((continuous_pwEval hS F).norm.pow 2).mul hkc).aestronglyMeasurable)
        (Eventually.of_forall fun u => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have h1 : (1 : ℝ) / (1 + (x - u) ^ 2) ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
      nlinarith [sq_nonneg ‖pwEval S F u‖]
    rw [← integral_finsetSum G hint_x]
    calc
      ∫ u in E, ∑ x ∈ G, ‖pwEval S F u‖ ^ 2 * ((1 : ℝ) / (1 + (x - u) ^ 2)) ∂volume
        ≤ ∫ u in E, K0 * ‖pwEval S F u‖ ^ 2 ∂volume := by
          refine setIntegral_mono_on (integrable_finsetSum G hint_x)
            (hpl.1.integrableOn.const_mul K0) hEm fun u hu => ?_
          rw [← Finset.mul_sum, mul_comm K0]; exact mul_le_mul_of_nonneg_left (hK0 u hu) (sq_nonneg _)
      _ = K0 * ∫ u in E, ‖pwEval S F u‖ ^ 2 ∂volume := integral_const_mul K0 _
  refine ⟨B0, Ktail, hB0_pos, hK_pos, ?_, ?_⟩
  · -- (1) Global Plancherel–Pólya Bessel bound!
    intro F G hG
    have hpl := pwEval_plancherel hSm hS F
    have hle_x : ∀ x ∈ G, ‖pwEval S F x‖ ^ 2 ≤
        (C ^ 2 * Real.pi) * ∫ u in (univ : Set ℝ), ‖pwEval S F u‖ ^ 2 * ((1 : ℝ) / (1 + (x - u) ^ 2)) ∂volume := by
      intro x _
      have h1 := hpt_cs F x univ MeasurableSet.univ
      rw [Measure.restrict_univ] at h1 ⊢
      rwa [← hrep F x] at h1
    calc
      ∑ x ∈ G, ‖pwEval S F x‖ ^ 2
        ≤ ∑ x ∈ G, (C ^ 2 * Real.pi) *
            ∫ u in (univ : Set ℝ), ‖pwEval S F u‖ ^ 2 * ((1 : ℝ) / (1 + (x - u) ^ 2)) ∂volume :=
          Finset.sum_le_sum hle_x
      _ = (C ^ 2 * Real.pi) *
            ∑ x ∈ G, ∫ u in (univ : Set ℝ), ‖pwEval S F u‖ ^ 2 * ((1 : ℝ) / (1 + (x - u) ^ 2)) ∂volume := by
          rw [← Finset.mul_sum]
      _ ≤ (C ^ 2 * Real.pi) * (D * ∫ u in (univ : Set ℝ), ‖pwEval S F u‖ ^ 2 ∂volume) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact hsum_int_bound F G univ D MeasurableSet.univ fun u _ =>
            (separated_inv_one_add_sq_bounds hΛ u G hG).1
      _ = (C ^ 2 * Real.pi * D) * ‖F‖ ^ 2 := by rw [Measure.restrict_univ, hpl.2]; ring
      _ ≤ B0 * ‖F‖ ^ 2 := by
          dsimp only [B0]
          nlinarith [sq_nonneg ‖F‖, show (0 : ℝ) < C ^ 2 * Real.pi * D by positivity]
  · -- (2) Local tail control for `G ⊆ Λ \ [a - R, a + r + R]`!
    intro a r R hr hR F G hG
    let I : Set ℝ := Icc a (a + r)
    have hpl := pwEval_plancherel hSm hS F
    have hvp_cont : Continuous (vpKernel α) := continuous_vpKernel α
    have hsplit_x : ∀ x : ℝ,
        ‖pwEval S F x‖ ^ 2 ≤ 2 * ‖∫ u in I, pwEval S F u * vpKernel α (x - u) ∂volume‖ ^ 2 +
            2 * ‖∫ u in Iᶜ, pwEval S F u * vpKernel α (x - u) ∂volume‖ ^ 2 := by
      intro x
      have hint_all : Integrable (fun u : ℝ => pwEval S F u * vpKernel α (x - u)) volume := by
        have hbd_f : ∀ u : ℝ, ‖pwEval S F u‖ ≤ Real.sqrt (volume S).toReal * ‖F‖ := norm_pwEval_le hS F
        have hvp_shift : Integrable (fun u : ℝ => vpKernel α (x - u)) volume :=
          (integrable_vpKernel (by positivity)).comp_sub_left x
        refine (hvp_shift.norm.const_mul (Real.sqrt (volume S).toReal * ‖F‖)).mono'
          (((continuous_pwEval hS F).mul (hvp_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
          (Eventually.of_forall fun u => ?_)
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hbd_f u) (norm_nonneg _)
      have hadd := integral_add_compl (s := I) measurableSet_Icc hint_all
      rw [hrep F x, ← hadd]
      have htri := norm_add_le
        (∫ u in I, pwEval S F u * vpKernel α (x - u) ∂volume)
        (∫ u in Iᶜ, pwEval S F u * vpKernel α (x - u) ∂volume)
      nlinarith [sq_nonneg (‖∫ u in I, pwEval S F u * vpKernel α (x - u) ∂volume‖ -
        ‖∫ u in Iᶜ, pwEval S F u * vpKernel α (x - u) ∂volume‖),
        norm_nonneg (∫ u in I, pwEval S F u * vpKernel α (x - u) ∂volume),
        norm_nonneg (∫ u in Iᶜ, pwEval S F u * vpKernel α (x - u) ∂volume),
        norm_nonneg ((∫ u in I, pwEval S F u * vpKernel α (x - u) ∂volume) +
          (∫ u in Iᶜ, pwEval S F u * vpKernel α (x - u) ∂volume))]
    have hGΛ : ∀ x ∈ G, x ∈ Λ := fun x hx => (hG x hx).1
    have hI_part : ∑ x ∈ G, 2 * ‖∫ u in I, pwEval S F u * vpKernel α (x - u) ∂volume‖ ^ 2 ≤
        (Ktail / R) * concEnergy a r S F := by
      calc
        ∑ x ∈ G, 2 * ‖∫ u in I, pwEval S F u * vpKernel α (x - u) ∂volume‖ ^ 2
          ≤ ∑ x ∈ G, (2 * (C ^ 2 * Real.pi)) *
              ∫ u in I, ‖pwEval S F u‖ ^ 2 * ((1 : ℝ) / (1 + (x - u) ^ 2)) ∂volume := by
            refine Finset.sum_le_sum fun x _ => ?_
            have h1 := hpt_cs F x I measurableSet_Icc
            linarith [mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2)]
        _ = (2 * (C ^ 2 * Real.pi)) *
              ∑ x ∈ G, ∫ u in I, ‖pwEval S F u‖ ^ 2 * ((1 : ℝ) / (1 + (x - u) ^ 2)) ∂volume := by
            rw [← Finset.mul_sum]
        _ ≤ (2 * (C ^ 2 * Real.pi)) * ((8 * (1 / δ + 1) / R) * concEnergy a r S F) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine hsum_int_bound F G I (8 * (1 / δ + 1) / R) measurableSet_Icc fun u hu => ?_
            refine (separated_inv_one_add_sq_bounds hΛ u G hGΛ).2 R hR fun x hx => ?_
            have hnot := (hG x hx).2
            simp only [mem_Icc, not_and_or, not_le] at hnot; rcases hnot with hlt | hgt
            · rw [abs_of_neg (by linarith [hu.1])]; linarith [hu.1]
            · rw [abs_of_pos (by linarith [hu.2])]; linarith [hu.2]
        _ = (Ktail / R) * concEnergy a r S F := by dsimp only [Ktail]; ring
    have hIc_part : ∑ x ∈ G, 2 * ‖∫ u in Iᶜ, pwEval S F u * vpKernel α (x - u) ∂volume‖ ^ 2 ≤
        B0 * (‖F‖ ^ 2 - concEnergy a r S F) := by
      have hIc_eq : ∫ u in Iᶜ, ‖pwEval S F u‖ ^ 2 ∂volume = ‖F‖ ^ 2 - concEnergy a r S F := by
        have hadd := integral_add_compl (s := I) measurableSet_Icc hpl.1
        unfold concEnergy; linarith [hpl.2]
      calc
        ∑ x ∈ G, 2 * ‖∫ u in Iᶜ, pwEval S F u * vpKernel α (x - u) ∂volume‖ ^ 2
          ≤ ∑ x ∈ G, (2 * (C ^ 2 * Real.pi)) *
              ∫ u in Iᶜ, ‖pwEval S F u‖ ^ 2 * ((1 : ℝ) / (1 + (x - u) ^ 2)) ∂volume := by
            refine Finset.sum_le_sum fun x _ => ?_
            have h1 := hpt_cs F x Iᶜ measurableSet_Icc.compl
            linarith [mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2)]
        _ = (2 * (C ^ 2 * Real.pi)) *
              ∑ x ∈ G, ∫ u in Iᶜ, ‖pwEval S F u‖ ^ 2 * ((1 : ℝ) / (1 + (x - u) ^ 2)) ∂volume := by
            rw [← Finset.mul_sum]
        _ ≤ (2 * (C ^ 2 * Real.pi)) * (D * ∫ u in Iᶜ, ‖pwEval S F u‖ ^ 2 ∂volume) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact hsum_int_bound F G Iᶜ D measurableSet_Icc.compl fun u _ =>
              (separated_inv_one_add_sq_bounds hΛ u G hGΛ).1
        _ = B0 * (‖F‖ ^ 2 - concEnergy a r S F) := by rw [hIc_eq]; dsimp only [B0]; ring
    calc
      ∑ x ∈ G, ‖pwEval S F x‖ ^ 2
        ≤ ∑ x ∈ G, (2 * ‖∫ u in I, pwEval S F u * vpKernel α (x - u) ∂volume‖ ^ 2 +
            2 * ‖∫ u in Iᶜ, pwEval S F u * vpKernel α (x - u) ∂volume‖ ^ 2) :=
          Finset.sum_le_sum fun x _ => hsplit_x x
      _ = (∑ x ∈ G, 2 * ‖∫ u in I, pwEval S F u * vpKernel α (x - u) ∂volume‖ ^ 2) +
            (∑ x ∈ G, 2 * ‖∫ u in Iᶜ, pwEval S F u * vpKernel α (x - u) ∂volume‖ ^ 2) :=
          Finset.sum_add_distrib
      _ ≤ (Ktail / R) * concEnergy a r S F + B0 * (‖F‖ ^ 2 - concEnergy a r S F) := add_le_add hI_part hIc_part

/-- **Stable Sampling Predicate for Multi-Band `PW_S`:**
a `δ`-separated set `Λ ⊆ ℝ` is a set of stable sampling for `PW_S` with lower sampling constant
`A > 0` if every `F : PWSpec S` satisfies `A * ‖F‖² ≤ ∑' λ : Λ, ‖pwEval S F λ‖²`. -/
def IsStableSampling (S : Set ℝ) (Λ : Set ℝ) (A : ℝ) : Prop :=
  0 < A ∧ ∀ F : PWSpec S,
    A * ‖F‖ ^ 2 ≤ ∑' x : Λ, ‖pwEval S F x.1‖ ^ 2

/-- **Stable Interpolation Predicate for Multi-Band `PW_S` (Uniform-Norm Biorthogonal Lagrange Family):**
a `δ`-separated set `Λ ⊆ ℝ` is a set of stable interpolation for `PW_S` with constant `M_int > 0`
if for every `λ ∈ Λ` there exists a biorthogonal Lagrange function `g_λ : PWSpec S` satisfying
`‖g_λ‖ ≤ M_int`, `pwEval S g_λ λ = 1`, and `pwEval S g_λ μ = 0` for all `μ ∈ Λ \ {λ}`
(equivalently, every `ℓ²(Λ)` sequence is interpolated by some `F ∈ PW_S` with `‖F‖ ≤ M_int ‖c‖₂`,
specialized to standard basis sequences `δ_λ`). -/
def IsStableInterpolation (S : Set ℝ) (Λ : Set ℝ) (Mint : ℝ) : Prop :=
  0 < Mint ∧ ∀ x : Λ, ∃ g : PWSpec S,
    ‖g‖ ≤ Mint ∧ pwEval S g x.1 = 1 ∧ ∀ y : Λ, y ≠ x → pwEval S g y.1 = 0

/-- **Landau '67 Multi-Band Necessary Sampling Density Theorem (`landau67_multiband_sampling_density`):**
for ANY finite pairwise-disjoint multi-band spectrum `S = bandSet B = ⋃_{j=1}^m [a_j, b_j]` and ANY
uniformly separated set `Λ ⊆ ℝ` that is stably sampling for `PW_S`, the lower Beurling density of
`Λ` is at least the total Lebesgue measure of `S`:
`bandMeasure B ≤ lowerBeurlingDensity Λ` (i.e., `D⁻(Λ) ≥ |S|`). -/
theorem landau67_multiband_sampling_density {B : List Band} (hdisj : BandsDisjoint B)
    {Λ : Set ℝ} {δ A : ℝ} (hΛ : IsSeparated Λ δ) (hsamp : IsStableSampling (bandSet B) Λ A) :
    bandMeasure B ≤ lowerBeurlingDensity Λ := by
  classical
  let S : Set ℝ := bandSet B
  have hS : volume S < ∞ := volume_bandSet_lt_top B
  have hA : 0 < A := hsamp.1
  obtain ⟨B0, Ktail, hB0_pos, hK_pos, hBessel, hTail⟩ := multiband_tail_sampling_bound (B := B) hΛ
  obtain ⟨C_B, hCB_nn, hCB_bd⟩ := multiband_boundary_defect_le_log B
  let R : ℝ := max 1 (2 * Ktail / A)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := by linarith
  have hKR : Ktail / R ≤ A / 2 := by
    have h1 : 2 * Ktail / A ≤ R := le_max_right _ _
    rw [div_le_iff₀ hR_pos]
    have h2 : 2 * Ktail ≤ R * A := (div_le_iff₀ hA).mp h1 |> fun h => by linarith
    linarith
  let B1 : ℝ := max B0 A
  have hB1_ge_B0 : B0 ≤ B1 := le_max_left _ _
  have hB1_ge_A : A ≤ B1 := le_max_right _ _
  have hden_pos : 0 < B1 - A / 2 := by linarith
  let γ : ℝ := (B1 - A) / (B1 - A / 2)
  have hγ0 : 0 ≤ γ := div_nonneg (by linarith) hden_pos.le
  have hγ1 : γ < 1 := by rw [div_lt_one hden_pos]; linarith
  have h1mγ : 0 < 1 - γ := sub_pos.mpr hγ1
  refine lowerBeurlingDensity_ge_of_shift_bound hΛ (L := bandMeasure B) (R := R)
    (C := C_B / (1 - γ)) hR_pos.le ?_
  intro r hr a
  let Ibuf : Set ℝ := Icc (a - R) (a + r + R)
  have hfin_buf := (finite_and_ncard_le_of_separated hΛ (a := a - R) (b := a + r + R) (by linarith)).1
  let Fbuf : Finset ℝ := hfin_buf.toFinset
  let W : Submodule ℂ (PWSpec S) := Submodule.span ℂ ((Fbuf.image (expAtom S hS) : Set (PWSpec S)))
  have : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Finset.finite_toSet _)
  have hdim_le : Module.finrank ℂ W ≤ countIn Λ (a - R) (r + 2 * R) := by
    have h1 : Module.finrank ℂ W ≤ (Fbuf.image (expAtom S hS)).card := by
      have hspan := finrank_span_le_card (R := ℂ) (s := (Fbuf.image (expAtom S hS) : Set (PWSpec S)))
      simpa using hspan
    have h2 : (Fbuf.image (expAtom S hS)).card ≤ Fbuf.card := Finset.card_image_le
    have h3 : Fbuf.card = countIn Λ (a - R) (r + 2 * R) := by
      unfold countIn
      have heq : a - R + (r + 2 * R) = a + r + R := by ring
      rw [heq, ← Set.ncard_coe_finset]; congr 1; ext x; simp [Fbuf]
    omega
  have hWperp : ∀ v : PWSpec S, v ∈ Wᗮ → concEnergy a r S v ≤ γ * ‖v‖ ^ 2 := by
    intro v hv
    have hvan : ∀ x ∈ Λ ∩ Ibuf, pwEval S v x = 0 := by
      intro x hx; rw [← inner_expAtom_eq_pwEval hS v x]
      have hmem : expAtom S hS x ∈ W := by
        refine Submodule.subset_span ?_
        rw [Finset.mem_coe, Finset.mem_image]
        exact ⟨x, hfin_buf.mem_toFinset.mpr hx, rfl⟩
      exact (Submodule.mem_orthogonal W v).mp hv (expAtom S hS x) hmem
    have hsumm : Summable (fun x : Λ => ‖pwEval S v x.1‖ ^ 2) := by
      refine summable_of_sum_le (c := B0 * ‖v‖ ^ 2) (fun _ => sq_nonneg _) fun s => ?_
      have hsum_img : ∑ x ∈ s, ‖pwEval S v x.1‖ ^ 2 = ∑ y ∈ s.image Subtype.val, ‖pwEval S v y‖ ^ 2 := by
        rw [Finset.sum_image fun _ _ _ _ h => Subtype.ext h]
      rw [hsum_img]
      exact hBessel v (s.image Subtype.val) fun y hy => by rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩; exact x.2
    have htsum_le : ∑' x : Λ, ‖pwEval S v x.1‖ ^ 2 ≤
        (A / 2) * concEnergy a r S v + B0 * (‖v‖ ^ 2 - concEnergy a r S v) := by
      refine hsumm.tsum_le_of_sum_le fun s => ?_
      let G : Finset ℝ := (s.image Subtype.val).filter fun y => y ∉ Ibuf
      have hsum_eq : ∑ x ∈ s, ‖pwEval S v x.1‖ ^ 2 = ∑ y ∈ G, ‖pwEval S v y‖ ^ 2 := by
        rw [← Finset.sum_image (f := fun y => ‖pwEval S v y‖ ^ 2) (s := s) (g := Subtype.val)
          fun _ _ _ _ h => Subtype.ext h]
        rw [← Finset.sum_filter_add_sum_filter_not (s.image Subtype.val) (fun y => y ∉ Ibuf)]
        have hzero : ∑ y ∈ (s.image Subtype.val).filter (fun y => ¬ y ∉ Ibuf), ‖pwEval S v y‖ ^ 2 = 0 := by
          refine Finset.sum_eq_zero fun y hy => ?_
          rw [Finset.mem_filter] at hy
          rcases Finset.mem_image.mp hy.1 with ⟨x, _, rfl⟩
          have hmem : x.1 ∈ Ibuf := not_not.mp hy.2
          rw [hvan x.1 ⟨x.2, hmem⟩, norm_zero, zero_pow two_ne_zero]
        rw [hzero, add_zero]
      rw [hsum_eq]
      have htail := hTail a r R (by linarith) hR1 v G fun y hy => by
        rw [Finset.mem_filter] at hy
        rcases Finset.mem_image.mp hy.1 with ⟨x, _, rfl⟩
        exact ⟨x.2, hy.2⟩
      have hQ_nn : 0 ≤ concEnergy a r S v := integral_nonneg fun _ => sq_nonneg _
      have h1 : (Ktail / R) * concEnergy a r S v ≤ (A / 2) * concEnergy a r S v :=
        mul_le_mul_of_nonneg_right hKR hQ_nn
      linarith
    have hlo := hsamp.2 v
    have hQ_le : concEnergy a r S v ≤ ‖v‖ ^ 2 := by
      have hpl := pwEval_plancherel (measurableSet_bandSet B) hS v
      rw [← hpl.2]
      exact setIntegral_le_integral hpl.1 (Eventually.of_forall fun _ => sq_nonneg _)
    have hB1_step : B0 * (‖v‖ ^ 2 - concEnergy a r S v) ≤ B1 * (‖v‖ ^ 2 - concEnergy a r S v) :=
      mul_le_mul_of_nonneg_right hB1_ge_B0 (sub_nonneg.mpr hQ_le)
    have hcomb : (B1 - A / 2) * concEnergy a r S v ≤ (B1 - A) * ‖v‖ ^ 2 := by linarith
    have hdiv : concEnergy a r S v ≤ ((B1 - A) * ‖v‖ ^ 2) / (B1 - A / 2) := (le_div_iff₀ hden_pos).mpr (by linarith)
    simpa [γ, div_mul_eq_mul_div] using hdiv
  have hspec := (landau67_spectral_truncation_bounds hr hCB_nn (hCB_bd a r hr) W).1 hγ0 hγ1 hWperp
  rw [volume_bandSet_toReal B hdisj] at hspec
  have hdim_r : (Module.finrank ℂ W : ℝ) ≤ (countIn Λ (a - R) (r + 2 * R) : ℝ) := by exact_mod_cast hdim_le
  linarith

/-- **Fejér-Windowed Spectral Shift Helper (`fejer_window_pwSpec`):**
multiplying a bandlimited function `pwEval (bandSet B) g t` by the localized Fejér window
`t ↦ 2 * Real.pi * fejerKernel (2 * Real.pi * ε * (t - λ))` (`ε > 0`) produces a function in
`PWSpec (bandSet (thickenBands B ε hε))` equal to `pwEval (bandSet B) g t * 2π fejerKernel(2πε(t - λ))`
everywhere on `ℝ` (equal to `pwEval (bandSet B) g λ` at `t = λ`, and decaying quadratically in `t - λ`). -/
private theorem fejer_window_pwSpec {B : List Band} {ε : ℝ} (hε : 0 < ε) (g : PWSpec (bandSet B))
    (t0 : ℝ) :
    let Bε := thickenBands B ε hε.le
    let Sε := bandSet Bε
    ∃ h : PWSpec Sε,
      ∀ t : ℝ, pwEval Sε h t =
        pwEval (bandSet B) g t * ((2 * Real.pi * fejerKernel (2 * Real.pi * ε * (t - t0)) : ℝ) : ℂ) := by
  intro Bε Sε
  let S : Set ℝ := bandSet B
  have hSm : MeasurableSet S := measurableSet_bandSet B
  have hS : volume S < ∞ := volume_bandSet_lt_top B
  have hSεm : MeasurableSet Sε := measurableSet_bandSet Bε
  have hSε : volume Sε < ∞ := volume_bandSet_lt_top Bε
  have : IsFiniteMeasure (volume.restrict S) := ⟨by simpa using hS⟩
  have : IsFiniteMeasure (volume.restrict Sε) := ⟨by simpa using hSε⟩
  let tri : ℝ → ℝ := fun ζ => max 0 (1 - |ζ| / ε)
  let W : ℝ → ℂ := fun ζ => ((tri ζ / ε : ℝ) : ℂ) * Complex.exp (-(2 * Real.pi * t0 * ζ * Complex.I))
  have hW_cont : Continuous W := by dsimp only [W, tri]; fun_prop
  have hW_supp : ∀ ζ : ℝ, ε < |ζ| → W ζ = 0 := by
    intro ζ hζ
    have h1 : 1 - |ζ| / ε ≤ 0 := by
      have : 1 < |ζ| / ε := (one_lt_div hε).mpr hζ
      linarith
    simp [W, tri, max_eq_left h1]
  have hW_inv : ∀ t : ℝ,
      ∫ ζ : ℝ, W ζ * Complex.exp (2 * Real.pi * t * ζ * Complex.I) ∂volume =
        ((2 * Real.pi * fejerKernel (2 * Real.pi * ε * (t - t0)) : ℝ) : ℂ) := by
    intro t
    have hfejer := fejerKernel_eq_intervalIntegral (2 * Real.pi * ε * (t - t0))
    have hsub_int : ∫ ζ : ℝ, W ζ * Complex.exp (2 * Real.pi * t * ζ * Complex.I) ∂volume =
        ∫ ζ in Icc (-ε) ε, W ζ * Complex.exp (2 * Real.pi * t * ζ * Complex.I) ∂volume := by
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun ζ hζ => ?_
      have hgt : ε < |ζ| := by
        simp only [mem_Icc, not_and_or, not_le] at hζ; rcases hζ with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      simp [hW_supp ζ hgt]
    rw [hsub_int, MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    have hscale := intervalIntegral.integral_comp_mul_left
      (f := fun ζ : ℝ => W ζ * Complex.exp (2 * Real.pi * t * ζ * Complex.I))
      (a := -1) (b := 1) (c := ε) hε.ne'
    have hmul_eq : ε * (-1) = -ε ∧ ε * 1 = ε := by constructor <;> ring
    rw [hmul_eq.1, hmul_eq.2, Complex.real_smul] at hscale
    have hrew : (∫ ζ in (-ε)..ε, W ζ * Complex.exp (2 * Real.pi * t * ζ * Complex.I)) =
        (ε : ℂ) * ∫ s in (-1 : ℝ)..1, W (ε * s) * Complex.exp (2 * Real.pi * t * ((ε * s : ℝ) : ℂ) * Complex.I) := by
      have h1 := congrArg ((ε : ℂ) * ·) hscale
      have hεc : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
      rw [← mul_assoc] at h1
      have hinv : (ε : ℂ) * ((ε⁻¹ : ℝ) : ℂ) = 1 := by push_cast; exact mul_inv_cancel₀ hεc
      rw [hinv, one_mul] at h1; exact h1.symm
    rw [hrew, ← intervalIntegral.integral_const_mul]
    have hpt_W : ∀ s ∈ Set.uIcc (-1 : ℝ) 1,
        (ε : ℂ) * (W (ε * s) * Complex.exp (2 * Real.pi * t * ((ε * s : ℝ) : ℂ) * Complex.I)) =
          ((1 - |s| : ℝ) : ℂ) * Complex.exp ((2 * Real.pi * ε * (t - t0) * s : ℝ) * Complex.I) := by
      intro s hs; rw [Set.uIcc_of_le (by norm_num)] at hs
      have habs : |s| ≤ 1 := abs_le.mpr hs
      have htri : tri (ε * s) = 1 - |s| := by
        dsimp only [tri]; rw [abs_mul, abs_of_pos hε, mul_div_cancel_left₀ _ hε.ne']; exact max_eq_right (by linarith)
      dsimp only [W]; rw [htri]
      have hεc : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
      have hcancel : (ε : ℂ) * (((1 - |s|) / ε : ℝ) : ℂ) = ((1 - |s| : ℝ) : ℂ) := by push_cast; field_simp
      rw [← mul_assoc, ← mul_assoc, hcancel, mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [intervalIntegral.integral_congr hpt_W]
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
    have hmul := congrArg ((2 * Real.pi : ℂ) * ·) hfejer
    rw [← mul_assoc, mul_one_div_cancel hpi, one_mul] at hmul; rw [← hmul]; push_cast; ring
  let H : ℝ → ℂ := fun ξ => ∫ η in S, (g : ℝ → ℂ) η * W (ξ - η) ∂volume
  have hW_bd : ∀ ζ : ℝ, ‖W ζ‖ ≤ 1 / ε := by
    intro ζ; dsimp only [W, tri]
    have he : ‖Complex.exp (-(2 * Real.pi * t0 * ζ * Complex.I))‖ = 1 := by
      have : -(2 * Real.pi * t0 * ζ * Complex.I) = ((-(2 * Real.pi * t0 * ζ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, he, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have hnn : 0 ≤ max 0 (1 - |ζ| / ε) / ε := div_nonneg (le_max_left _ _) hε.le
    rw [abs_of_nonneg hnn]; refine div_le_div_of_nonneg_right (max_le zero_le_one ?_) hε.le
    have : 0 ≤ |ζ| / ε := by positivity
    linarith
  have hg1 : Integrable (g : ℝ → ℂ) (volume.restrict S) := (Lp.memLp g).integrable one_le_two
  have hH_cont : Continuous H := by
    refine continuous_of_dominated (bound := fun η => (1 / ε) * ‖(g : ℝ → ℂ) η‖)
      (fun ξ => (Lp.aestronglyMeasurable g).mul
        (hW_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (fun ξ => Eventually.of_forall fun η => by
        rw [norm_mul, mul_comm (1 / ε)]
        exact mul_le_mul_of_nonneg_left (hW_bd (ξ - η)) (norm_nonneg _))
      (hg1.norm.const_mul (1 / ε))
      (Eventually.of_forall fun η => continuous_const.mul (hW_cont.comp (continuous_id.sub continuous_const)))
  have hH_bd : ∀ ξ : ℝ, ‖H ξ‖ ≤ (1 / ε) * ∫ η in S, ‖(g : ℝ → ℂ) η‖ ∂volume := fun ξ => by
    calc
      ‖H ξ‖ ≤ ∫ η in S, ‖(g : ℝ → ℂ) η * W (ξ - η)‖ ∂volume := norm_integral_le_integral_norm _
      _ ≤ ∫ η in S, (1 / ε) * ‖(g : ℝ → ℂ) η‖ ∂volume := by
          refine setIntegral_mono_on ?_ (hg1.norm.const_mul (1 / ε)) hSm fun η _ => ?_
          · refine (hg1.norm.const_mul (1 / ε)).mono'
              (((Lp.aestronglyMeasurable g).mul
                (hW_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).norm)
              (Eventually.of_forall fun η => by
                rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_mul, mul_comm (1 / ε)]
                exact mul_le_mul_of_nonneg_left (hW_bd (ξ - η)) (norm_nonneg _))
          · rw [norm_mul, mul_comm (1 / ε)]; exact mul_le_mul_of_nonneg_left (hW_bd (ξ - η)) (norm_nonneg _)
      _ = (1 / ε) * ∫ η in S, ‖(g : ℝ → ℂ) η‖ ∂volume := integral_const_mul _ _
  have hH_L2 : MemLp H 2 (volume.restrict Sε) :=
    MemLp.of_bound hH_cont.aestronglyMeasurable ((1 / ε) * ∫ η in S, ‖(g : ℝ → ℂ) η‖ ∂volume)
      (Eventually.of_forall hH_bd)
  refine ⟨hH_L2.toLp H, fun t => ?_⟩
  have hcoe : pwEval Sε (hH_L2.toLp H) t = ∫ ξ in Sε, H ξ * Complex.exp (2 * Real.pi * t * ξ * Complex.I) ∂volume := by
    unfold pwEval
    refine integral_congr_ae ?_
    filter_upwards [hH_L2.coeFn_toLp] with ξ hξ
    rw [hξ]
  rw [hcoe]
  have hH_zero_out : ∀ ξ : ℝ, ξ ∉ Sε → H ξ = 0 := by
    intro ξ hξ; unfold H
    refine setIntegral_eq_zero_of_forall_eq_zero fun η hη => ?_
    have hgt : ε < |ξ - η| := by
      by_contra hle
      push Not at hle
      have hmem : η + (ξ - η) ∈ Sε := add_mem_thickenBands hε.le hη hle
      rw [add_sub_cancel] at hmem; exact hξ hmem
    simp [hW_supp (ξ - η) hgt]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun ξ hξ => by simp [hH_zero_out ξ hξ]]
  let μS : Measure ℝ := volume.restrict S
  have hW_int : Integrable W volume := by
    have hsupp_W : IntegrableOn W (Icc (-ε) ε) volume := hW_cont.continuousOn.integrableOn_compact isCompact_Icc
    have hind : W = (Icc (-ε) ε).indicator W := by
      funext ζ; by_cases hζ : ζ ∈ Icc (-ε) ε
      · simp [Set.indicator_of_mem hζ]
      · rw [Set.indicator_of_notMem hζ]
        refine hW_supp ζ ?_
        simp only [mem_Icc, not_and_or, not_le] at hζ; rcases hζ with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
    rw [hind]; exact (integrable_indicator_iff measurableSet_Icc).mpr hsupp_W
  let K : ℝ × ℝ → ℂ := fun p =>
    (g : ℝ → ℂ) p.2 * W (p.1 - p.2) * Complex.exp (2 * Real.pi * t * p.1 * Complex.I)
  have hK_meas : AEStronglyMeasurable K (volume.prod μS) := by
    have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ => (g : ℝ → ℂ) p.2) (volume.prod μS) :=
      (Lp.aestronglyMeasurable g).comp_snd
    have h2 : Measurable (fun p : ℝ × ℝ => W (p.1 - p.2)) :=
      hW_cont.measurable.comp (measurable_fst.sub measurable_snd)
    have h3 : Measurable (fun p : ℝ × ℝ => Complex.exp (2 * Real.pi * t * p.1 * Complex.I)) := by fun_prop
    exact (h1.mul h2.aestronglyMeasurable).mul h3.aestronglyMeasurable
  have hK_int : Integrable K (volume.prod μS) := by
    rw [integrable_prod_iff' hK_meas]
    refine ⟨Eventually.of_forall fun η => ?_, ?_⟩
    · have hWs : Integrable (fun ξ : ℝ => W (ξ - η)) volume := hW_int.comp_sub_right η
      have hexp_cont : Continuous fun ξ : ℝ => Complex.exp (2 * Real.pi * t * ξ * Complex.I) :=
        Complex.continuous_exp.comp
          ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_id)).mul continuous_const)
      have hK_cont : Continuous fun ξ : ℝ => K (ξ, η) := by
        dsimp only [K]; exact (continuous_const.mul (hW_cont.comp (continuous_id.sub continuous_const))).mul hexp_cont
      refine (hWs.norm.const_mul ‖(g : ℝ → ℂ) η‖).mono' hK_cont.aestronglyMeasurable
        (Eventually.of_forall fun ξ => ?_)
      dsimp only [K]
      have he : ‖Complex.exp (2 * Real.pi * t * ξ * Complex.I)‖ = 1 := by
        have : 2 * Real.pi * t * ξ * Complex.I = ((2 * Real.pi * t * ξ : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, norm_mul, he, mul_one]
    · have heq : (fun η : ℝ => ∫ ξ : ℝ, ‖K (ξ, η)‖ ∂volume) =
          fun η : ℝ => ‖(g : ℝ → ℂ) η‖ * ∫ ζ : ℝ, ‖W ζ‖ ∂volume := by
        funext η
        have hpt : ∀ ξ : ℝ, ‖K (ξ, η)‖ = ‖(g : ℝ → ℂ) η‖ * ‖W (ξ - η)‖ := fun ξ => by
          dsimp only [K]
          have he : ‖Complex.exp (2 * Real.pi * t * ξ * Complex.I)‖ = 1 := by
            have : 2 * Real.pi * t * ξ * Complex.I = ((2 * Real.pi * t * ξ : ℝ) : ℂ) * Complex.I := by push_cast; ring
            rw [this, Complex.norm_exp_ofReal_mul_I]
          rw [norm_mul, norm_mul, he, mul_one]
        simp_rw [hpt, integral_const_mul, integral_sub_right_eq_self (fun ζ => ‖W ζ‖) η]
      rw [heq]; exact hg1.norm.mul_const _
  have hlhs : (∫ ξ : ℝ, H ξ * Complex.exp (2 * Real.pi * t * ξ * Complex.I) ∂volume) =
      ∫ ξ : ℝ, ∫ η : ℝ, K (ξ, η) ∂μS ∂volume := by
    congr 1; funext ξ; unfold H; rw [← integral_mul_const]
  rw [hlhs, integral_integral_swap hK_int]; unfold pwEval; rw [← integral_mul_const]
  refine setIntegral_congr_fun hSm fun η _ => ?_
  dsimp only [K]
  have hrew : (∫ ξ : ℝ, (g : ℝ → ℂ) η * W (ξ - η) * Complex.exp (2 * Real.pi * t * ξ * Complex.I) ∂volume) =
      ∫ ζ : ℝ, (g : ℝ → ℂ) η * W ζ * Complex.exp (2 * Real.pi * t * (ζ + η) * Complex.I) ∂volume := by
    have h1 := integral_sub_right_eq_self (μ := volume)
      (fun ζ : ℝ => (g : ℝ → ℂ) η * W ζ * Complex.exp (2 * Real.pi * t * (ζ + η) * Complex.I)) η
    rw [← h1]; congr 1; funext x; congr 2; rw [Complex.ofReal_sub]; ring
  rw [hrew]
  have hfact : ∀ ζ : ℝ,
      (g : ℝ → ℂ) η * W ζ * Complex.exp (2 * Real.pi * t * (ζ + η) * Complex.I) =
        ((g : ℝ → ℂ) η * Complex.exp (2 * Real.pi * t * η * Complex.I)) *
          (W ζ * Complex.exp (2 * Real.pi * t * ζ * Complex.I)) := by
    intro ζ
    have hexp : Complex.exp (2 * Real.pi * t * (ζ + η) * Complex.I) =
        Complex.exp (2 * Real.pi * t * η * Complex.I) * Complex.exp (2 * Real.pi * t * ζ * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hexp]; ring
  simp_rw [hfact, integral_const_mul, hW_inv t]

/-- **Landau '67 Multi-Band Necessary Interpolation Density Theorem (`landau67_multiband_interpolation_density`):**
for ANY finite pairwise-disjoint multi-band spectrum `S = bandSet B = ⋃_{j=1}^m [a_j, b_j]` and ANY
uniformly separated set `Λ ⊆ ℝ` that is stably interpolating for `PW_S`, the upper Beurling density
of `Λ` is at most the total Lebesgue measure of `S`:
`upperBeurlingDensity Λ ≤ bandMeasure B` (i.e., `D⁺(Λ) ≤ |S|`). -/
theorem landau67_multiband_interpolation_density {B : List Band} (_hdisj : BandsDisjoint B)
    {Λ : Set ℝ} {δ Mint : ℝ} (hΛ : IsSeparated Λ δ)
    (hint : IsStableInterpolation (bandSet B) Λ Mint) :
    upperBeurlingDensity Λ ≤ bandMeasure B := by
  classical
  let S : Set ℝ := bandSet B
  have hSm : MeasurableSet S := measurableSet_bandSet B
  have hS : volume S < ∞ := volume_bandSet_lt_top B
  have hMint : 0 < Mint := hint.1
  suffices hε_bd : ∀ ε : ℝ, 0 < ε → upperBeurlingDensity Λ ≤ bandMeasure B + 2 * (B.length : ℝ) * ε by
    by_contra hgt
    push Not at hgt
    let ε0 : ℝ := (upperBeurlingDensity Λ - bandMeasure B) / (2 * (B.length : ℝ) + 1)
    have hε0 : 0 < ε0 := by positivity
    have hle := hε_bd ε0 hε0
    have hlt : 2 * (B.length : ℝ) * ε0 < upperBeurlingDensity Λ - bandMeasure B := by
      dsimp only [ε0]
      have hden : 0 < 2 * (B.length : ℝ) + 1 := by positivity
      rw [mul_div_assoc', div_lt_iff₀ hden]
      nlinarith [Nat.cast_nonneg (α := ℝ) B.length]
    linarith
  intro ε hε
  let Bε : List Band := thickenBands B ε hε.le
  let Sε : Set ℝ := bandSet Bε
  have hSεm : MeasurableSet Sε := measurableSet_bandSet Bε
  have hSε : volume Sε < ∞ := volume_bandSet_lt_top Bε
  obtain ⟨C_ε, hCε_nn, hCε_bd⟩ := multiband_boundary_defect_le_log Bε
  obtain ⟨B0_ε, _, hB0ε_pos, _, hBessel_ε, _⟩ := multiband_tail_sampling_bound (B := Bε) hΛ
  choose g hg_norm hg_one hg_zero using hint.2
  choose h hh_eval using fun x : Λ => fejer_window_pwSpec (B := B) hε (g x) x.1
  have hh_lagr : ∀ x : Λ, pwEval Sε (h x) x.1 = 1 ∧ ∀ y : Λ, y ≠ x → pwEval Sε (h x) y.1 = 0 := by
    intro x
    refine ⟨?_, fun y hy => ?_⟩
    · rw [hh_eval x x.1, hg_one x, sub_self, mul_zero]
      have h0 : fejerKernel 0 = 1 / (2 * Real.pi) := by simp [fejerKernel]
      rw [h0]
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      have h1 : 2 * Real.pi * (1 / (2 * Real.pi)) = 1 := by field_simp
      rw [h1]; simp
    · rw [hh_eval x y.1, hg_zero x y hy, zero_mul]
  let Kwin : ℝ := Real.sqrt (volume S).toReal * Mint * (1 / (Real.pi ^ 2 * ε ^ 2))
  have hKwin_nn : 0 ≤ Kwin := by positivity
  let Kdecay : ℝ := 2 * Kwin ^ 2 * (16 * (1 / δ + 1)) * B0_ε
  have hKdecay_nn : 0 ≤ Kdecay := by have := hΛ.1; positivity
  let R : ℝ := max 1 (2 * Kdecay + 1)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := by linarith
  have hK_half : Kdecay / R ≤ 1 / 2 := by
    have h1 : 2 * Kdecay + 1 ≤ R := le_max_right _ _
    rw [div_le_iff₀ hR_pos]; linarith
  refine le_trans ?_ (volume_thickenBands_le B hε.le)
  refine upperBeurlingDensity_le_of_shift_bound hΛ (U := (volume Sε).toReal) (R := R)
    (C := 2 * C_ε) hR_pos.le ?_
  intro r hr a
  let I0 : Set ℝ := Icc a (a + r)
  have hfin0 := (finite_and_ncard_le_of_separated hΛ (a := a) (b := a + r) (by linarith)).1
  let s : Finset ℝ := hfin0.toFinset
  let emb : (↑s) ↪ Λ :=
    ⟨fun p => ⟨p.1, (hfin0.mem_toFinset.mp p.2).1⟩,
      fun p q hpq => Subtype.ext (congrArg (Subtype.val : Λ → ℝ) hpq)⟩
  let sΛ : Finset Λ := s.attach.map emb
  have hsΛ_mem_I0 : ∀ x : sΛ, x.1.1 ∈ I0 := by
    intro x
    have hx := x.2
    simp only [sΛ, Finset.mem_map] at hx
    rcases hx with ⟨p, _, hp⟩
    have : x.1.1 = p.1 := congrArg Subtype.val hp.symm
    rw [this]; exact (hfin0.mem_toFinset.mp p.2).2
  have hsΛ_sum : ∀ f : ℝ → ℝ, ∑ x : sΛ, f x.1.1 = ∑ y ∈ s, f y := by
    intro f
    have h1 : ∑ x : sΛ, f x.1.1 = ∑ x ∈ sΛ, f x.1 := Finset.sum_attach sΛ fun x => f x.1
    rw [h1, Finset.sum_map]; exact Finset.sum_attach s f
  have hsΛ_card : sΛ.card = countIn Λ a r := by
    unfold countIn; rw [Finset.card_map, Finset.card_attach, ← Set.ncard_coe_finset]; congr 1; ext x; simp [s]
  let W : Submodule ℂ (PWSpec Sε) := Submodule.span ℂ ((sΛ.image h : Set (PWSpec Sε)))
  have : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Finset.finite_toSet _)
  let Φ : (sΛ → ℂ) →ₗ[ℂ] W :=
    { toFun := fun c => ⟨∑ x : sΛ, c x • h x.1, Submodule.sum_mem W fun x _ =>
        Submodule.smul_mem W _ (Submodule.subset_span (by
          rw [Finset.mem_coe, Finset.mem_image]; exact ⟨x.1, x.2, rfl⟩))⟩
      map_add' := fun c₁ c₂ => Subtype.ext (by simp [add_smul, Finset.sum_add_distrib])
      map_smul' := fun α c => Subtype.ext (by simp [mul_smul, ← Finset.smul_sum]) }
  have hΦ_eval : ∀ (c : sΛ → ℂ) (y : sΛ), pwEval Sε (Φ c : PWSpec Sε) y.1.1 = c y := by
    intro c y
    have hlin : ∀ (t : ℝ), pwEval Sε (∑ x : sΛ, c x • h x.1) t = ∑ x : sΛ, c x * pwEval Sε (h x.1) t := fun t => by
      rw [← inner_expAtom_eq_pwEval hSε, inner_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [inner_smul_right, inner_expAtom_eq_pwEval hSε]
    change pwEval Sε (∑ x : sΛ, c x • h x.1) y.1.1 = c y; rw [hlin y.1.1, Finset.sum_eq_single y]
    · rw [(hh_lagr y.1).1, mul_one]
    · intro x _ hxy
      have hne : y.1 ≠ x.1 := fun heq => hxy (Subtype.ext heq.symm)
      rw [(hh_lagr x.1).2 y.1 hne, mul_zero]
    · intro hy; exact absurd (Finset.mem_univ y) hy
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]; intro c hc; funext y
    have h0 : (Φ c : PWSpec Sε) = 0 := congrArg Subtype.val hc
    have hev := hΦ_eval c y
    rw [h0] at hev
    have hpw0 : pwEval Sε 0 y.1.1 = 0 := by rw [← inner_expAtom_eq_pwEval hSε, inner_zero_right]
    exact hev.symm.trans hpw0
  have hΦ_surj : Function.Surjective Φ := by
    rintro ⟨w, hw⟩
    dsimp only [W] at hw; rw [Finset.coe_image, Finsupp.mem_span_image_iff_linearCombination] at hw
    rcases hw with ⟨l, hl_supp, hl_eq⟩
    refine ⟨fun x => l x.1, Subtype.ext ?_⟩
    change ∑ x : sΛ, l x.1 • h x.1 = w; rw [← hl_eq, Finsupp.linearCombination_apply, Finsupp.sum]
    have hsub : l.support ⊆ sΛ := fun x hx => by have := hl_supp hx; simpa using this
    rw [Finset.sum_coe_sort sΛ fun x => l x • h x]
    exact (Finset.sum_subset hsub fun x _ hx => by simp [Finsupp.notMem_support_iff.mp hx]).symm
  have hdim_eq : countIn Λ a r = Module.finrank ℂ W := by
    rw [← hsΛ_card]
    have hle := LinearMap.finrank_le_finrank_of_injective hΦ_inj
    have hge : Module.finrank ℂ W ≤ sΛ.card := by
      have h1 := finrank_span_le_card (R := ℂ) (s := (sΛ.image h : Set (PWSpec Sε)))
      exact le_trans (by simpa using h1) Finset.card_image_le
    have hdom : Module.finrank ℂ (sΛ → ℂ) = sΛ.card := by simp
    omega
  have hW_ge : ∀ w : PWSpec Sε, w ∈ W → (1 / 2 : ℝ) * ‖w‖ ^ 2 ≤ concEnergy (a - R) (r + 2 * R) Sε w := by
    intro w hw
    obtain ⟨c, hc⟩ := hΦ_surj ⟨w, hw⟩
    have hw_eq : w = ∑ x : sΛ, c x • h x.1 := by have := congrArg Subtype.val hc; exact this.symm
    have hc_bessel : ∑ x : sΛ, ‖c x‖ ^ 2 ≤ B0_ε * ‖w‖ ^ 2 := by
      have hsum_eq : ∑ x : sΛ, ‖c x‖ ^ 2 = ∑ y ∈ s, ‖pwEval Sε w y‖ ^ 2 := by
        have h1 : ∀ x : sΛ, ‖c x‖ ^ 2 = ‖pwEval Sε w x.1.1‖ ^ 2 := fun x => by rw [← hΦ_eval c x, hc]
        simp_rw [h1]
        exact hsΛ_sum (fun y => ‖pwEval Sε w y‖ ^ 2)
      rw [hsum_eq]
      exact hBessel_ε w s fun y hy => (hfin0.mem_toFinset.mp hy).1
    let Ibuf : Set ℝ := Icc (a - R) (a + r + R)
    have hIbuf_eq : Icc (a - R) (a - R + (r + 2 * R)) = Ibuf := by congr 1; ring
    have hpl := pwEval_plancherel hSεm hSε w
    have hsplit_pl : concEnergy (a - R) (r + 2 * R) Sε w + ∫ t in Ibufᶜ, ‖pwEval Sε w t‖ ^ 2 ∂volume = ‖w‖ ^ 2 := by
      unfold concEnergy; rw [hIbuf_eq, integral_add_compl measurableSet_Icc hpl.1, hpl.2]
    have hpt_out : ∀ t ∈ Ibufᶜ,
        ‖pwEval Sε w t‖ ^ 2 ≤
          Kwin ^ 2 * (16 * (1 / δ + 1) / R) * ∑ x : sΛ, ‖c x‖ ^ 2 * ((1 : ℝ) / (t - x.1.1) ^ 2) := by
      intro t ht
      have hdist_x : ∀ x : sΛ, R ≤ |t - x.1.1| := by
        intro x
        have hx_mem : x.1.1 ∈ I0 := hsΛ_mem_I0 x
        simp only [Ibuf, mem_compl_iff, mem_Icc, not_and_or, not_le] at ht; rcases ht with hlt | hgt
        · rw [abs_of_neg (by linarith [hx_mem.1])]; linarith [hx_mem.1]
        · rw [abs_of_pos (by linarith [hx_mem.2])]; linarith [hx_mem.2]
      have hlin_t : pwEval Sε w t = ∑ x : sΛ, c x * pwEval Sε (h x.1) t := by
        rw [hw_eq, ← inner_expAtom_eq_pwEval hSε, inner_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [inner_smul_right, inner_expAtom_eq_pwEval hSε]
      have hterm_bd : ∀ x : sΛ, ‖pwEval Sε (h x.1) t‖ ≤ Kwin * ((1 : ℝ) / (t - x.1.1) ^ 2) := by
        intro x; rw [hh_eval x.1 t, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hne : t - x.1.1 ≠ 0 := by
          have := hdist_x x
          intro h0; rw [h0, abs_zero] at this; linarith
        have h1 : ‖pwEval S (g x.1) t‖ ≤ Real.sqrt (volume S).toReal * Mint :=
          le_trans (norm_pwEval_le hS (g x.1) t)
            (mul_le_mul_of_nonneg_left (hg_norm x.1) (Real.sqrt_nonneg _))
        have h2 : |2 * Real.pi * fejerKernel (2 * Real.pi * ε * (t - x.1.1))| ≤
            1 / (Real.pi ^ 2 * ε ^ 2) * (1 / (t - x.1.1) ^ 2) := by
          rw [abs_of_nonneg (mul_nonneg (by positivity) (fejerKernel_nonneg _))]
          have hf := fejerKernel_le_inv_sq (t := 2 * Real.pi * ε * (t - x.1.1)) (by positivity)
          have hmul := mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ 2 * Real.pi)
          have heq : 2 * Real.pi * (2 / (Real.pi * (2 * Real.pi * ε * (t - x.1.1)) ^ 2)) =
              1 / (Real.pi ^ 2 * ε ^ 2) * (1 / (t - x.1.1) ^ 2) := by
            have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
            have hεn : ε ≠ 0 := hε.ne'
            field_simp
          linarith
        calc
          ‖pwEval S (g x.1) t‖ * |2 * Real.pi * fejerKernel (2 * Real.pi * ε * (t - x.1.1))|
            ≤ (Real.sqrt (volume S).toReal * Mint) * (1 / (Real.pi ^ 2 * ε ^ 2) * (1 / (t - x.1.1) ^ 2)) :=
              mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
          _ = Kwin * (1 / (t - x.1.1) ^ 2) := by dsimp only [Kwin]; ring
      have htri : ‖pwEval Sε w t‖ ≤ Kwin * ∑ x : sΛ, ‖c x‖ * ((1 : ℝ) / (t - x.1.1) ^ 2) := by
        rw [hlin_t, Finset.mul_sum]
        refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun x _ => ?_)
        rw [norm_mul]
        calc
          ‖c x‖ * ‖pwEval Sε (h x.1) t‖ ≤ ‖c x‖ * (Kwin * (1 / (t - x.1.1) ^ 2)) :=
            mul_le_mul_of_nonneg_left (hterm_bd x) (norm_nonneg _)
          _ = Kwin * (‖c x‖ * (1 / (t - x.1.1) ^ 2)) := by ring
      have hcs : (∑ x : sΛ, ‖c x‖ * ((1 : ℝ) / (t - x.1.1) ^ 2)) ^ 2 ≤
          (∑ x : sΛ, ‖c x‖ ^ 2 * ((1 : ℝ) / (t - x.1.1) ^ 2)) * (∑ x : sΛ, (1 : ℝ) / (t - x.1.1) ^ 2) := by
        have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset sΛ)
          (fun x => ‖c x‖ * Real.sqrt ((1 : ℝ) / (t - x.1.1) ^ 2))
          (fun x => Real.sqrt ((1 : ℝ) / (t - x.1.1) ^ 2))
        have hlhs : ∑ x : sΛ, (‖c x‖ * Real.sqrt ((1 : ℝ) / (t - x.1.1) ^ 2)) *
            Real.sqrt ((1 : ℝ) / (t - x.1.1) ^ 2) =
            ∑ x : sΛ, ‖c x‖ * ((1 : ℝ) / (t - x.1.1) ^ 2) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [mul_assoc, Real.mul_self_sqrt (by positivity)]
        have hr1 : ∑ x : sΛ, (‖c x‖ * Real.sqrt ((1 : ℝ) / (t - x.1.1) ^ 2)) ^ 2 =
            ∑ x : sΛ, ‖c x‖ ^ 2 * ((1 : ℝ) / (t - x.1.1) ^ 2) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [mul_pow, Real.sq_sqrt (by positivity)]
        have hr2 : ∑ x : sΛ, (Real.sqrt ((1 : ℝ) / (t - x.1.1) ^ 2)) ^ 2 = ∑ x : sΛ, (1 : ℝ) / (t - x.1.1) ^ 2 := by
          refine Finset.sum_congr rfl fun x _ => Real.sq_sqrt (by positivity)
        rwa [hlhs, hr1, hr2] at h1
      have hsum_d2 : ∑ x : sΛ, (1 : ℝ) / (t - x.1.1) ^ 2 ≤ 16 * (1 / δ + 1) / R := by
        have h1 : ∑ x : sΛ, (1 : ℝ) / (t - x.1.1) ^ 2 ≤ 2 * ∑ x : sΛ, (1 : ℝ) / (1 + (x.1.1 - t) ^ 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun x _ => ?_
          have hd : 1 ≤ |t - x.1.1| := le_trans hR1 (hdist_x x)
          have hsq : 1 ≤ (x.1.1 - t) ^ 2 := by
            have hsym : (x.1.1 - t) ^ 2 = (t - x.1.1) ^ 2 := by ring
            rw [hsym, ← sq_abs]; nlinarith
          have hrew : (t - x.1.1) ^ 2 = (x.1.1 - t) ^ 2 := by ring
          rw [hrew, div_le_iff₀ (by positivity)]
          have : 2 * (1 / (1 + (x.1.1 - t) ^ 2)) * (x.1.1 - t) ^ 2 =
              2 * (x.1.1 - t) ^ 2 / (1 + (x.1.1 - t) ^ 2) := by ring
          rw [this, one_le_div (by positivity)]; linarith
        rw [hsΛ_sum (fun y => (1 : ℝ) / (1 + (y - t) ^ 2))] at h1
        have hsep_bd := (separated_inv_one_add_sq_bounds hΛ t s fun y hy =>
          (hfin0.mem_toFinset.mp hy).1).2 R hR1 fun y hy => by
            have hy0 := (hfin0.mem_toFinset.mp hy).2
            simp only [Ibuf, mem_compl_iff, mem_Icc, not_and_or, not_le] at ht; rcases ht with hlt | hgt
            · rw [abs_of_pos (by linarith [hy0.1])]; linarith [hy0.1]
            · rw [abs_of_neg (by linarith [hy0.2])]; linarith [hy0.2]
        have h2 : 2 * (8 * (1 / δ + 1) / R) = 16 * (1 / δ + 1) / R := by ring
        linarith
      have hsq_tri := sq_le_sq' (by
        have hnn : 0 ≤ Kwin * ∑ x : sΛ, ‖c x‖ * ((1 : ℝ) / (t - x.1.1) ^ 2) :=
          mul_nonneg hKwin_nn (Finset.sum_nonneg fun _ _ => by positivity)
        linarith [norm_nonneg (pwEval Sε w t)]) htri
      rw [mul_pow] at hsq_tri
      have hsum_nn : 0 ≤ ∑ x : sΛ, ‖c x‖ ^ 2 * ((1 : ℝ) / (t - x.1.1) ^ 2) :=
        Finset.sum_nonneg fun _ _ => by positivity
      calc
        ‖pwEval Sε w t‖ ^ 2
          ≤ Kwin ^ 2 * (∑ x : sΛ, ‖c x‖ * ((1 : ℝ) / (t - x.1.1) ^ 2)) ^ 2 := hsq_tri
        _ ≤ Kwin ^ 2 * ((∑ x : sΛ, ‖c x‖ ^ 2 * ((1 : ℝ) / (t - x.1.1) ^ 2)) *
              (∑ x : sΛ, (1 : ℝ) / (t - x.1.1) ^ 2)) :=
            mul_le_mul_of_nonneg_left hcs (sq_nonneg Kwin)
        _ ≤ Kwin ^ 2 * ((∑ x : sΛ, ‖c x‖ ^ 2 * ((1 : ℝ) / (t - x.1.1) ^ 2)) * (16 * (1 / δ + 1) / R)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_d2 hsum_nn) (sq_nonneg Kwin)
        _ = Kwin ^ 2 * (16 * (1 / δ + 1) / R) * ∑ x : sΛ, ‖c x‖ ^ 2 * ((1 : ℝ) / (t - x.1.1) ^ 2) := by ring
    have hint_x : ∀ x : sΛ,
        IntegrableOn (fun t : ℝ => ‖c x‖ ^ 2 * ((1 : ℝ) / (t - x.1.1) ^ 2)) Ibufᶜ volume ∧
        ∫ t in Ibufᶜ, ‖c x‖ ^ 2 * ((1 : ℝ) / (t - x.1.1) ^ 2) ∂volume ≤ ‖c x‖ ^ 2 * (2 / R) := by
      intro x
      have hx_mem : x.1.1 ∈ I0 := hsΛ_mem_I0 x
      have hsub : Ibufᶜ ⊆ Iio (x.1.1 - R) ∪ Ioi (x.1.1 + R) := by
        intro t ht; simp only [Ibuf, mem_compl_iff, mem_Icc, not_and_or, not_le] at ht; rcases ht with hlt | hgt
        · exact Or.inl (by show t < x.1.1 - R; linarith [hx_mem.1])
        · exact Or.inr (by show x.1.1 + R < t; linarith [hx_mem.2])
      have hi_pos := (integral_Ioi_inv_sq hR_pos).1
      have hval_pos := (integral_Ioi_inv_sq hR_pos).2.1
      have hmp_r : MeasurePreserving (fun t : ℝ => t - x.1.1) (volume.restrict (Ioi (x.1.1 + R)))
          (volume.restrict (Ioi R)) := by
        have h1 := (measurePreserving_sub_right (volume : Measure ℝ) x.1.1).restrict_preimage
          (s := Ioi R) measurableSet_Ioi
        have hpre : (fun t : ℝ => t - x.1.1) ⁻¹' Ioi R = Ioi (x.1.1 + R) := by ext t; simp [add_comm]
        simpa [hpre] using h1
      have hi_right : IntegrableOn (fun t : ℝ => (1 : ℝ) / (t - x.1.1) ^ 2) (Ioi (x.1.1 + R)) volume :=
        hmp_r.integrable_comp_of_integrable hi_pos
      have hval_right : ∫ t in Ioi (x.1.1 + R), (1 : ℝ) / (t - x.1.1) ^ 2 ∂volume = 1 / R := by
        rw [hmp_r.integral_comp (MeasurableEquiv.subRight x.1.1).measurableEmbedding
          (fun u : ℝ => (1 : ℝ) / u ^ 2), hval_pos]
      have hmp_l : MeasurePreserving (fun t : ℝ => x.1.1 - t) (volume.restrict (Iio (x.1.1 - R)))
          (volume.restrict (Ioi R)) := by
        have h1 := (Measure.measurePreserving_sub_left (volume : Measure ℝ) x.1.1).restrict_preimage
          (s := Ioi R) measurableSet_Ioi
        have hpre : (fun t : ℝ => x.1.1 - t) ⁻¹' Ioi R = Iio (x.1.1 - R) := by ext t; simp
        simpa [hpre] using h1
      have hi_left : IntegrableOn (fun t : ℝ => (1 : ℝ) / (t - x.1.1) ^ 2) (Iio (x.1.1 - R)) volume := by
        have hc : IntegrableOn (fun t : ℝ => (1 : ℝ) / (x.1.1 - t) ^ 2) (Iio (x.1.1 - R)) volume :=
          hmp_l.integrable_comp_of_integrable hi_pos
        exact hc.congr_fun (fun t _ => by dsimp only; congr 1; ring) measurableSet_Iio
      have hval_left : ∫ t in Iio (x.1.1 - R), (1 : ℝ) / (t - x.1.1) ^ 2 ∂volume = 1 / R := by
        have heq : ∫ t in Iio (x.1.1 - R), (1 : ℝ) / (t - x.1.1) ^ 2 ∂volume =
            ∫ t in Iio (x.1.1 - R), (1 : ℝ) / (x.1.1 - t) ^ 2 ∂volume := by
          refine setIntegral_congr_fun measurableSet_Iio fun t _ => by congr 1; ring
        rw [heq, hmp_l.integral_comp (MeasurableEquiv.subLeft x.1.1).measurableEmbedding
          (fun u : ℝ => (1 : ℝ) / u ^ 2), hval_pos]
      have hi_union : IntegrableOn (fun t : ℝ => (1 : ℝ) / (t - x.1.1) ^ 2)
          (Iio (x.1.1 - R) ∪ Ioi (x.1.1 + R)) volume := hi_left.union hi_right
      refine ⟨(hi_union.mono_set hsub).const_mul (‖c x‖ ^ 2), ?_⟩
      rw [integral_const_mul]; refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      calc
        ∫ t in Ibufᶜ, (1 : ℝ) / (t - x.1.1) ^ 2 ∂volume
          ≤ ∫ t in Iio (x.1.1 - R) ∪ Ioi (x.1.1 + R), (1 : ℝ) / (t - x.1.1) ^ 2 ∂volume :=
            setIntegral_mono_set hi_union (Eventually.of_forall fun _ => by positivity)
              (Eventually.of_forall hsub)
        _ = (∫ t in Iio (x.1.1 - R), (1 : ℝ) / (t - x.1.1) ^ 2 ∂volume) +
              (∫ t in Ioi (x.1.1 + R), (1 : ℝ) / (t - x.1.1) ^ 2 ∂volume) :=
            setIntegral_union (Set.disjoint_left.mpr fun t h1 h2 => by
              simp only [mem_Iio, mem_Ioi] at h1 h2; linarith) measurableSet_Ioi hi_left hi_right
        _ = 2 / R := by rw [hval_left, hval_right]; ring
    have hout_le : ∫ t in Ibufᶜ, ‖pwEval Sε w t‖ ^ 2 ∂volume ≤ (1 / 2 : ℝ) * ‖w‖ ^ 2 := by
      let fac : ℝ := Kwin ^ 2 * (16 * (1 / δ + 1) / R)
      have hfac_nn : 0 ≤ fac := by have := hΛ.1; positivity
      have hint_sum : IntegrableOn (fun t : ℝ => ∑ x : sΛ, ‖c x‖ ^ 2 * ((1 : ℝ) / (t - x.1.1) ^ 2))
          Ibufᶜ volume := integrable_finsetSum _ fun x _ => (hint_x x).1
      calc
        ∫ t in Ibufᶜ, ‖pwEval Sε w t‖ ^ 2 ∂volume
          ≤ ∫ t in Ibufᶜ, fac * ∑ x : sΛ, ‖c x‖ ^ 2 * ((1 : ℝ) / (t - x.1.1) ^ 2) ∂volume :=
            setIntegral_mono_on hpl.1.integrableOn (hint_sum.const_mul fac)
              measurableSet_Icc.compl hpt_out
        _ = fac * ∑ x : sΛ, ∫ t in Ibufᶜ, ‖c x‖ ^ 2 * ((1 : ℝ) / (t - x.1.1) ^ 2) ∂volume := by
            rw [integral_const_mul, integral_finsetSum _ fun x _ => (hint_x x).1]
        _ ≤ fac * ∑ x : sΛ, ‖c x‖ ^ 2 * (2 / R) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => (hint_x x).2) hfac_nn
        _ = fac * (2 / R) * ∑ x : sΛ, ‖c x‖ ^ 2 := by rw [← Finset.sum_mul]; ring
        _ ≤ fac * (2 / R) * (B0_ε * ‖w‖ ^ 2) := mul_le_mul_of_nonneg_left hc_bessel (by positivity)
        _ = (Kdecay / R) * (1 / R) * ‖w‖ ^ 2 := by dsimp only [fac, Kdecay]; ring
        _ ≤ (1 / 2 : ℝ) * ‖w‖ ^ 2 := by
            have h1R : 1 / R ≤ 1 := div_le_one_of_le₀ hR1 hR_pos.le
            have hKR2 : (Kdecay / R) * (1 / R) ≤ 1 / 2 := by nlinarith [show 0 ≤ Kdecay / R by positivity]
            exact mul_le_mul_of_nonneg_right hKR2 (sq_nonneg _)
    linarith [hsplit_pl, hout_le]
  have hrR : 1 ≤ r + 2 * R := by linarith
  have hspec := (landau67_spectral_truncation_bounds hrR hCε_nn (hCε_bd (a - R) (r + 2 * R) hrR) W).2 hW_ge
  rw [← hdim_eq] at hspec; linarith

/-- **Landau '67 Critical-Density Corollary for Simultaneous Sampling & Interpolation
(`landau67_multiband_riesz_density_eq`):**
if a uniformly separated set `Λ ⊆ ℝ` is both stably sampling and stably interpolating for `PW_S`
(`S = bandSet B`, `BandsDisjoint B`), then `Λ` has exact uniform Beurling density equal to `|S|`:
`lowerBeurlingDensity Λ = bandMeasure B ∧ upperBeurlingDensity Λ = bandMeasure B`. -/
theorem landau67_multiband_riesz_density_eq {B : List Band} (hdisj : BandsDisjoint B)
    {Λ : Set ℝ} {δ A Mint : ℝ} (hΛ : IsSeparated Λ δ)
    (hsamp : IsStableSampling (bandSet B) Λ A)
    (hint : IsStableInterpolation (bandSet B) Λ Mint) :
    lowerBeurlingDensity Λ = bandMeasure B ∧ upperBeurlingDensity Λ = bandMeasure B := by
  have hlo := landau67_multiband_sampling_density hdisj hΛ hsamp
  have hhi := landau67_multiband_interpolation_density hdisj hΛ hint
  have hord := (lowerBeurlingDensity_le_upperBeurlingDensity hΛ).2.1
  exact ⟨le_antisymm (le_trans hord hhi) hlo, le_antisymm hhi (le_trans hlo hord)⟩

/-- **Concrete Two-Band Sub-Nyquist Witness (`witness_multiband_subnyquist_density`):**
for the symmetric two-band bandpass spectrum `B = [[-2, -1], [1, 2]]` (`S = [-2, -1] ∪ [1, 2]`):
1. The bands are pairwise disjoint with exact total Lebesgue bandwidth `bandMeasure B = 2`
   (strictly half of the single-interval convex-hull Nyquist width `2 - (-2) = 4`);
2. The regular lattice `Λ_{1/2} = (1/2) ℤ` satisfies exact critical density `D⁻ = D⁺ = 2 = |S|`;
3. The integer lattice `ℤ` has density `1 < 2 = |S|`, hence by `landau67_multiband_sampling_density`
   `ℤ` CANNOT be a set of stable sampling for `PW_S` (for any sampling constant `A > 0`). -/
theorem witness_multiband_subnyquist_density :
    let B : List Band := [⟨-2, -1, by norm_num⟩, ⟨1, 2, by norm_num⟩]
    let Λhalf : Set ℝ := Set.range fun k : ℤ => (k : ℝ) * (1 / 2)
    let Λone : Set ℝ := Set.range fun k : ℤ => (k : ℝ) * 1
    BandsDisjoint B ∧ bandMeasure B = 2 ∧ (volume (bandSet B)).toReal = 2 ∧
      (lowerBeurlingDensity Λhalf = bandMeasure B ∧ upperBeurlingDensity Λhalf = bandMeasure B) ∧
      (∀ A : ℝ, ¬ IsStableSampling (bandSet B) Λone A) := by
  intro B Λhalf Λone
  have hdisj : BandsDisjoint B := by
    simp only [BandsDisjoint, B, List.pairwise_cons, List.mem_singleton, forall_eq, List.Pairwise.nil,
      List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    rw [Set.disjoint_left]; intro ξ h1 h2; simp only [mem_Icc] at h1 h2; linarith
  have hmeas : bandMeasure B = 2 := by
    simp only [bandMeasure, B, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num
  have hvol : (volume (bandSet B)).toReal = 2 := by rw [volume_bandSet_toReal B hdisj, hmeas]
  have hhalf := lattice_beurlingDensity (α := (1 / 2 : ℝ)) (by norm_num)
  have hone := lattice_beurlingDensity (α := (1 : ℝ)) (by norm_num)
  refine ⟨hdisj, hmeas, hvol, ⟨by rw [hmeas]; norm_num at hhalf; exact hhalf.2.1,
      by rw [hmeas]; norm_num at hhalf; exact hhalf.2.2⟩, ?_⟩
  intro A hsamp
  have hge := landau67_multiband_sampling_density hdisj hone.1 hsamp
  have h1 : lowerBeurlingDensity Λone = 1 := by
    have := hone.2.1
    simpa [Λone] using this
  linarith [hmeas, h1, hge]

end Landau67MainTheorems

end PNP.LandauMultiBandSamplingDensityCore
