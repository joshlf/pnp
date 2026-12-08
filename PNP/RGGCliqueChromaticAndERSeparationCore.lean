/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Probability.Distributions.Binomial
import Mathlib.Probability.Distributions.Poisson.Basic
/-!
# Appel–Russo '97/`'02` `ℓ_∞` Bounds, McDiarmid '03 `χ/ω` Ratio, & Erdős–Rényi Separation

Formalizes the shared `Torus2`/`Plane2` random geometric graph geometric and measure-theoretic foundation (Section 1),
Appel–Russo '97/`'02` `ℓ_∞` cube degree and connectivity bounds (Section 2), and McDiarmid '03 sparse vs. dense `χ/ω`
ratio together with Erdős–Rényi `G(n, p)` separation (Section 3).

## Literature
- Martin J. B. Appel & Ralph P. Russo (1997), *Advances in Applied Probability* 29(3):567–581, `doi:10.2307/1428076`.
- Martin J. B. Appel & Ralph P. Russo (1997), *Advances in Applied Probability* 29(3):582–594, `doi:10.2307/1428077`.
- M. J. B. Appel & R. P. Russo (2002), *Statist. Probab. Lett.* 60(4):351–357, `doi:10.1016/S0167-7152(02)00233-X`.
- Colin McDiarmid (2003), *Random Structures & Algorithms* 22(2):105–112, `doi:10.1002/rsa.10077`.
-/
set_option autoImplicit false
namespace PNP.RGGCliqueChromaticAndERSeparationCore
open scoped BigOperators Classical ENNReal NNReal Topology
open Filter Finset MeasureTheory ProbabilityTheory Set
open SimpleGraph (Walk Connected IsTree Adj Reachable IsBridge)
open Real (log exp sqrt cos sin arccos exp_le_exp exp_add exp_sub exp_neg exp_log exp_pos exp_nonneg exp_zero
    exp_nat_mul log_pos log_nonneg log_le_log log_mul log_div log_pow add_one_le_exp sq_sqrt sqrt_pos sqrt_nonneg
    sqrt_mul sqrt_div sqrt_le_sqrt pi_pos pi_gt_three pi_lt_four volume_Icc volume_Ioc volume_Ioo volume_Ico)
open ENNReal (ofReal ofReal_le_ofReal ofReal_le_ofReal_iff ofReal_mul ofReal_add ofReal_sub ofReal_pow ofReal_natCast
    ofReal_sum_of_nonneg ofReal_toReal ofReal_ne_top toReal_ofReal toReal_mono toReal_nonneg toReal_le_of_le_ofReal)
open Metric (closedBall ball mem_closedBall mem_ball isClosed_closedBall)
open AddCircle (equivIoc measurePreserving_equivIoc)
open Fintype (card_prod)
open Measure (pi_pi)
private lemma mml {a b c : ℝ} (h : b ≤ c) (ha : 0 ≤ a) : a * b ≤ a * c := mul_le_mul_of_nonneg_left h ha
private lemma mmr {a b c : ℝ} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := mul_le_mul_of_nonneg_right h hc
private lemma dvr {a b c : ℝ} (h : a ≤ b) (hc : 0 ≤ c) : a / c ≤ b / c := div_le_div_of_nonneg_right h hc
private lemma plp {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) (n : ℕ) : a ^ n ≤ b ^ n := pow_le_pow_left₀ ha h n
private lemma npos {n : ℕ} (h : 0 < n) : (0 : ℝ) < n := Nat.cast_pos.mpr h
private lemma nnn (n : ℕ) : (0 : ℝ) ≤ n := Nat.cast_nonneg n
private abbrev evge (n : ℕ) : ∀ᶠ k : ℕ in atTop, n ≤ k := eventually_ge_atTop n
local notation "πR" => Real.pi
local notation "ofR" => ENNReal.ofReal
local notation "AC1" => AddCircle (1 : ℝ)
local notation "evfa" => Eventually.of_forall
local notation "upi" => Set.univ.pi
private lemma of1 : (1 : ℝ≥0∞) = ofReal 1 := by simp
private lemma sq3sq : sqrt 3 ^ 2 = 3 := sq_sqrt (by norm_num)
private lemma cfin (n : ℕ) : Fintype.card (Fin n) = n := Fintype.card_fin n
private lemma ldi {a b c : ℝ} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := le_div_iff₀ hc
private lemma dli {a b c : ℝ} (hc : 0 < c) : a / c ≤ b ↔ a ≤ b * c := div_le_iff₀ hc
private lemma rde (a b : ℝ) : dist a b = |a - b| := Real.dist_eq a b
local macro "bp" : term => `(by positivity)
local macro "bl" : term => `(by linarith)
local macro "bo" : term => `(by omega)
local macro "bnm" : term => `(by norm_num)
local macro "bnl" : term => `(by nlinarith)
local macro "br" : term => `(by ring)
local macro "ln" : tactic => `(tactic| linarith)
local macro "nl" : tactic => `(tactic| nlinarith)
local macro "ps" : tactic => `(tactic| positivity)
local macro "nn" : tactic => `(tactic| norm_num)
local macro "fs" : tactic => `(tactic| field_simp)
local macro "emc " t:term : tactic => `(tactic| exact_mod_cast $t)
private abbrev Fu {α : Type*} [Fintype α] : Finset α := Finset.univ
local notation "nF" => Nat.floor
local notation "nC" => Nat.ceil
local notation "cB" => Metric.closedBall
local notation "mPi" => Measure.pi
local notation "MS" => MeasurableSet
local notation "ofL" => ENNReal.ofReal_le_ofReal
local notation "tRl" => ENNReal.toReal_le_of_le_ofReal
local notation "tRn" => ENNReal.toReal_nonneg
local notation "fMu" => Finset.mem_univ
local notation "sMu" => Set.mem_univ
local notation "mPa" => measurable_pi_apply
local notation "mCn" => measurable_const
local notation "nAt" => tendsto_natCast_atTop_atTop
local notation "bNh" => Metric.ball_mem_nhds
local notation "fMp" => Finset.mem_filter.mp
local notation "fMpr" => Finset.mem_filter.mpr
local notation "eLe" => Real.exp_le_exp.mpr
local notation "sq3" => Real.sqrt 3
local notation "AC2π" => AddCircle (2 * Real.pi)
local notation "eI0" => AddCircle.equivIoc (1 : ℝ) 0
/-! ## Section 1: Shared Threshold Graphs, Flat Torus `𝕋^2`, & Measure Factorization -/
open Classical in
/-- Metric threshold graph `G(Ψ; r)` connecting distinct vertices at distance `≤ r`. -/
def threshGraph {V X : Type*} [PseudoMetricSpace X] (Ψ : V → X) (r : ℝ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ dist (Ψ u) (Ψ v) ≤ r
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [dist_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
scoped instance : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
/-- Unit flat `2`-torus `𝕋^2 = PiLp 2 (Fin 2 → AddCircle 1)` with its `L^2` product metric. -/
abbrev Torus2 : Type := PiLp 2 (fun _ : Fin 2 => AddCircle (1 : ℝ))
/-- Euclidean `2`-plane `EuclideanSpace ℝ (Fin 2)` used as the covering chart of `Torus2`. -/
abbrev Plane2 : Type := EuclideanSpace ℝ (Fin 2)
/-- Uniform Haar probability measure on `Torus2`. -/
noncomputable def torusMeas2 : Measure Torus2 := (mPi (fun _ : Fin 2 => (volume : Measure (AC1)))).map (WithLp.toLp 2)
scoped instance : IsProbabilityMeasure (volume : Measure (AddCircle (1 : ℝ))) := ⟨by simp [AddCircle.measure_univ]⟩
/-- `torusMeas2` is a probability measure on `Torus2`. -/
instance torusMeas2_isProbabilityMeasure : IsProbabilityMeasure torusMeas2 :=
  ⟨by unfold torusMeas2; rw [Measure.map_apply (WithLp.measurable_toLp 2 _) MeasurableSet.univ,
        preimage_univ, measure_univ]⟩
/-- `n`-fold i.i.d. uniform point process measure on `Fin n → Torus2`. -/
noncomputable def rggMeasure (n : ℕ) : Measure (Fin n → Torus2) := Measure.pi (fun _ : Fin n => torusMeas2)
/-- `rggMeasure n` is a probability measure for every `n`. -/
instance rggMeasure_isProbabilityMeasure (n : ℕ) : IsProbabilityMeasure (rggMeasure n) :=
    Measure.pi.instIsProbabilityMeasure _
local notation "tG" => threshGraph
local notation "rM" => rggMeasure
local notation "tM" => torusMeas2
local notation "inn2" => @inner ℝ Plane2 _
/-- Translation by any `a : Torus2` preserves `torusMeas2`. -/
theorem torusMeas2_measurePreserving_add_left (a : Torus2) : MeasurePreserving (a + ·) torusMeas2 torusMeas2 := by
  have hpi : MeasurePreserving (fun x : Fin 2 → AC1 => fun i => a.ofLp i + x i) (mPi fun _ : Fin 2 =>
    (volume : Measure (AC1))) (mPi fun _ : Fin 2 => (volume : Measure (AC1))) := measurePreserving_pi _ _ (fun i =>
    measurePreserving_add_left volume (a.ofLp i))
  have h_eq : (a + ·) ∘ (WithLp.toLp 2 : (Fin 2 → AC1) → Torus2) = WithLp.toLp 2 ∘ (fun x i => a.ofLp i + x i) :=
    funext fun _ => rfl
  refine ⟨(continuous_const_add a).measurable, ?_⟩; unfold torusMeas2
  rw [Measure.map_map (continuous_const_add a).measurable (WithLp.measurable_toLp 2 _), h_eq,
    ← Measure.map_map (WithLp.measurable_toLp 2 _) hpi.measurable, hpi.map_eq]
/-- Fundamental centered unit square `(-1/2, 1/2]^2 ⊂ EuclideanSpace ℝ (Fin 2)`. -/
def centeredSq2 : Set Plane2 := {v | v 0 ∈ Ioc (-(1 / 2 : ℝ)) (1 / 2) ∧ v 1 ∈ Ioc (-(1 / 2 : ℝ)) (1 / 2)}
/-- Measurability of `centeredSq2`. -/
theorem measurableSet_centeredSq2 : MeasurableSet centeredSq2 := ((EuclideanSpace.proj 0).continuous.measurable
    measurableSet_Ioc).inter ((EuclideanSpace.proj 1).continuous.measurable measurableSet_Ioc)
/-- Quotient covering map `Plane2 → Torus2` projecting each coordinate modulo `1`. -/
def toTorus2 (v : Plane2) : Torus2 := WithLp.toLp 2 (fun i => (v.ofLp i : AddCircle (1 : ℝ)))
/-- `toTorus2` is continuous. -/
theorem continuous_toTorus2 : Continuous toTorus2 := (PiLp.lipschitzWith_toLp 2 (fun _ : Fin 2 =>
    AC1)).continuous.comp (continuous_pi fun i => (AddCircle.continuous_mk' 1).comp (EuclideanSpace.proj i).continuous)
/-- `toTorus2` is measurable. -/
@[fun_prop] theorem measurable_toTorus2 : Measurable toTorus2 := continuous_toTorus2.measurable
private lemma pi_restrict_Ioc_eq : ((mPi fun _ : Fin 2 => (volume : Measure ℝ)).restrict (upi fun _ : Fin 2 =>
    Ioc (-(1 / 2 : ℝ)) (1 / 2))) = mPi fun _ : Fin 2 => (volume.restrict (Ioc (-(1 / 2 : ℝ)) (1 / 2))) := by
  refine (Measure.pi_eq (μ := fun _ : Fin 2 => volume.restrict (Ioc (-(1 / 2 : ℝ)) (1 / 2))) fun s hs => ?_).symm
  have hinter : upi s ∩ upi (fun _ : Fin 2 => Ioc (-(1 / 2 : ℝ)) (1 / 2)) =
      upi fun i => s i ∩ Ioc (-(1 / 2 : ℝ)) (1 / 2) := by
    ext x; simp only [mem_inter_iff, Set.mem_pi, Set.mem_univ, forall_const]
    exact ⟨fun ⟨h1, h2⟩ i => ⟨h1 i, h2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩
  rw [Measure.restrict_apply (MeasurableSet.univ_pi hs), hinter, pi_pi]
  exact prod_congr rfl fun i _ => by rw [Measure.restrict_apply (hs i)]
/-- Restricting Lebesgue measure on `Plane2` to `centeredSq2` makes `toTorus2` measure-preserving into `torusMeas2`. -/
theorem measurePreserving_toTorus2 : MeasurePreserving toTorus2 (volume.restrict centeredSq2) torusMeas2 := by
  let I : Set ℝ := Ioc (-(1 / 2 : ℝ)) (1 / 2); let boxPi : Set (Fin 2 → ℝ) := upi fun _ => I
  have he1 : MeasurePreserving (WithLp.ofLp : Plane2 → Fin 2 → ℝ)
      (volume.restrict centeredSq2) (volume.restrict boxPi) := by
    let e := (MeasurableEquiv.toLp (2 : ℝ≥0∞) (Fin 2 → ℝ)).symm; refine ⟨WithLp.measurable_ofLp 2 _, ?_⟩; ext s hs
    rw [Measure.map_apply (WithLp.measurable_ofLp 2 _) hs, Measure.restrict_apply ((WithLp.measurable_ofLp 2 _) hs),
      Measure.restrict_apply hs]
    have hpre : (WithLp.ofLp ⁻¹' s) ∩ centeredSq2 = e ⁻¹' (s ∩ boxPi) := by
      ext v; simp only [mem_inter_iff, Set.mem_preimage, centeredSq2, boxPi, I, mem_ofPred_eq, Set.mem_pi, Set.mem_univ,
        forall_const, e, MeasurableEquiv.toLp_symm_apply]
      exact ⟨fun ⟨hv, h0, h1⟩ => ⟨hv, fun i => by fin_cases i <;> assumption⟩, fun ⟨hv, hw⟩ => ⟨hv, hw 0, hw 1⟩⟩
    have he_vol : MeasurePreserving e volume volume := (PiLp.volume_preserving_toLp (Fin 2)).symm
    rw [hpre, ← he_vol.measure_preimage (hs.inter (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)).nullMeasurableSet]
  have hq : MeasurePreserving (fun x : Fin 2 → ℝ => fun i => (x i : AC1))
      (volume.restrict boxPi) (Measure.pi fun _ : Fin 2 => (volume : Measure (AC1))) := by
    rw [show (volume.restrict boxPi : Measure (Fin 2 → ℝ)) =
        Measure.pi fun _ : Fin 2 => volume.restrict I by simpa [volume_pi, boxPi, I] using pi_restrict_Ioc_eq]
    refine measurePreserving_pi _ _ fun _ => ?_
    have hmk := AddCircle.measurePreserving_mk (1 : ℝ) (-(1 / 2 : ℝ))
    rwa [show (-(1 / 2 : ℝ) + 1) = 1 / 2 by nn] at hmk
  exact (⟨WithLp.measurable_toLp 2 _, rfl⟩ : MeasurePreserving (WithLp.toLp 2) _ torusMeas2).comp (hq.comp he1)
/-- For `v ∈ centeredSq2`, `‖toTorus2 v‖ = ‖v‖`. -/
theorem norm_toTorus2_eq_of_mem {v : Plane2} (hv : v ∈ centeredSq2) : ‖toTorus2 v‖ = ‖v‖ := by
  have hcoord : ∀ i : Fin 2, ‖(v i : AC1)‖ = ‖v i‖ := fun i => by
    have hi : v i ∈ Ioc (-(1 / 2 : ℝ)) (1 / 2) := by fin_cases i; exact hv.1; exact hv.2
    simpa [Real.norm_eq_abs] using (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr
      (by rw [abs_of_pos zero_lt_one]; exact abs_le.mpr ⟨hi.1.le, hi.2⟩)
  simp only [toTorus2, PiLp.norm_eq_of_L2, hcoord]
/-- Preimage of `closedBall 0 r` inside `centeredSq2` equals its Euclidean counterpart. -/
theorem toTorus2_preimage_closedBall_zero (r : ℝ) :
    toTorus2 ⁻¹' cB (0 : Torus2) r ∩ centeredSq2 = cB (0 : Plane2) r ∩ centeredSq2 := by
  ext v; simp only [mem_inter_iff, Set.mem_preimage, mem_closedBall, dist_zero_right]
  exact ⟨fun ⟨h1, h2⟩ => ⟨(norm_toTorus2_eq_of_mem h2) ▸ h1, h2⟩, fun ⟨h1, h2⟩ =>
    ⟨(norm_toTorus2_eq_of_mem h2).symm ▸ h1, h2⟩⟩
/-- Whenever `r < 1 / 2`, `closedBall 0 r ⊆ centeredSq2`. -/
theorem closedBall_zero_subset_centeredSq2 {r : ℝ} (hr : r < 1 / 2) :
    cB (0 : Plane2) r ⊆ centeredSq2 := fun v hv => by
  simp only [mem_closedBall, dist_zero_right] at hv
  have h0 := abs_lt.mp (((PiLp.norm_apply_le v 0).trans hv).trans_lt hr)
  have h1 := abs_lt.mp (((PiLp.norm_apply_le v 1).trans hv).trans_lt hr); exact ⟨⟨h0.1, h0.2.le⟩, ⟨h1.1, h1.2.le⟩⟩
/-- Exact torus disk measure `torusMeas2 (closedBall x r) = .ofReal (π * r^2)` for `0 ≤ r < 1/2`. -/
theorem torusMeas2_closedBall_eq (x : Torus2) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1 / 2) :
    tM (cB x r) = ofR (πR * r ^ 2) := by
  have htrans : (x + ·) ⁻¹' cB x r = cB (0 : Torus2) r := by ext y; simp [mem_closedBall, dist_eq_norm]
  rw [← (torusMeas2_measurePreserving_add_left x).measure_preimage measurableSet_closedBall.nullMeasurableSet, htrans,
    ← measurePreserving_toTorus2.measure_preimage measurableSet_closedBall.nullMeasurableSet,
    Measure.restrict_apply (measurable_toTorus2 measurableSet_closedBall), toTorus2_preimage_closedBall_zero,
    inter_eq_left.mpr (closedBall_zero_subset_centeredSq2 hr), EuclideanSpace.volume_closedBall_fin_two,
    ← ofReal_pow hr0, ← ofReal_mul bp, mul_comm]
/-- Canonical measurable inverse `liftPlane2 : Torus2 → Plane2` into `centeredSq2`. -/
noncomputable def liftPlane2 (y : Torus2) : Plane2 := WithLp.toLp 2 (fun i => ((equivIoc (1 : ℝ) (-(1 / 2 : ℝ)) (y i) :
    _).1))
/-- Every lifted point `liftPlane2 y` lies in `centeredSq2`. -/
theorem liftPlane2_mem_centeredSq2 (y : Torus2) : liftPlane2 y ∈ centeredSq2 := by
  have h0 := (equivIoc (1 : ℝ) (-(1 / 2 : ℝ)) (y 0)).2; have h1 := (equivIoc (1 : ℝ) (-(1 / 2 : ℝ)) (y 1)).2
  exact ⟨⟨h0.1, by dsimp [liftPlane2]; linarith [h0.2]⟩, ⟨h1.1, by dsimp [liftPlane2]; linarith [h1.2]⟩⟩
/-- `toTorus2 ∘ liftPlane2 = id` identically on `Torus2`. -/
@[simp] theorem toTorus2_liftPlane2 (y : Torus2) : toTorus2 (liftPlane2 y) = y := by
  ext i; exact (equivIoc (1 : ℝ) (-(1 / 2 : ℝ))).symm_apply_apply (y i)
/-- `liftPlane2` is measurable. -/
@[fun_prop] theorem measurable_liftPlane2 : Measurable liftPlane2 := (WithLp.measurable_toLp 2 (Fin 2 →
    ℝ)).comp (measurable_pi_iff.mpr fun i => (measurable_subtype_coe.comp ((AddCircle.measurableEquivIoc (1 : ℝ) (-(1 /
    2 : ℝ))).measurable)).comp ((PiLp.continuous_apply 2 (fun _ : Fin 2 => AC1) i).measurable))
/-- `liftPlane2` preserves `torusMeas2` into `volume.restrict centeredSq2`. -/
theorem measurePreserving_liftPlane2 : MeasurePreserving liftPlane2 torusMeas2 (volume.restrict centeredSq2) := by
  refine ⟨measurable_liftPlane2, ?_⟩; let e0 : Torus2 ≃ᵐ (Fin 2 → AC1) := (MeasurableEquiv.toLp 2 (Fin 2 → AC1)).symm
  have he0 : MeasurePreserving e0 tM (mPi fun _ : Fin 2 => (volume : Measure (AC1))) :=
    ⟨e0.measurable, by unfold torusMeas2; rw [Measure.map_map e0.measurable (WithLp.measurable_toLp 2 _),
      show (e0 ∘ WithLp.toLp 2) = id from rfl, Measure.map_id]⟩
  let q1 : (Fin 2 → AC1) → (Fin 2 → ℝ) := fun x i => ((equivIoc (1 : ℝ) (-(1 / 2 : ℝ)) (x i) : _).1)
  have hq1 : MeasurePreserving q1 (mPi fun _ : Fin 2 => (volume : Measure (AC1)))
      (mPi fun _ : Fin 2 => volume.restrict (Ioc (-(1 / 2 : ℝ)) (1 / 2))) := by
    refine measurePreserving_pi _ _ fun _ => ?_
    have hm1 := measurePreserving_equivIoc (1 : ℝ) (a := -(1 / 2 : ℝ))
    have hm2 := measurePreserving_subtype_coe (μa := (volume : Measure ℝ)) (measurableSet_Ioc (a := -(1 / 2 : ℝ)) (b :=
      -(1 / 2 : ℝ) + 1))
    exact ⟨hm2.measurable.comp hm1.measurable, by
      rw [← show Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1) = Ioc (-(1 / 2 : ℝ)) (1 / 2) by congr 1; nn]
      exact (hm2.comp hm1).map_eq⟩
  let e2 : (Fin 2 → ℝ) ≃ᵐ Plane2 := MeasurableEquiv.toLp 2 (Fin 2 → ℝ)
  let boxPi : Set (Fin 2 → ℝ) := upi fun _ => Ioc (-(1 / 2 : ℝ)) (1 / 2)
  have he2 : MeasurePreserving e2 (volume.restrict boxPi) (volume.restrict centeredSq2) := by
    refine ⟨e2.measurable, ?_⟩; ext s hs
    rw [Measure.map_apply e2.measurable hs, Measure.restrict_apply (e2.measurable hs), Measure.restrict_apply hs]
    have hpre : e2 ⁻¹' s ∩ boxPi = e2 ⁻¹' (s ∩ centeredSq2) := by
      ext w; simp only [mem_inter_iff, Set.mem_preimage, centeredSq2, boxPi, mem_ofPred_eq, Set.mem_pi, Set.mem_univ,
        forall_const]
      exact ⟨fun ⟨hw, h⟩ => ⟨hw, h 0, h 1⟩, fun ⟨hw, h0, h1⟩ => ⟨hw, fun i => by fin_cases i <;> assumption⟩⟩
    rw [hpre, ← (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage (hs.inter
      measurableSet_centeredSq2).nullMeasurableSet]; rfl
  rw [show (Measure.pi fun _ : Fin 2 => volume.restrict (Ioc (-(1 / 2 : ℝ)) (1 / 2))) = volume.restrict boxPi by
    simpa [volume_pi, boxPi] using pi_restrict_Ioc_eq.symm] at hq1
  exact (he2.comp (hq1.comp he0)).map_eq
/-- Any measurable `A ⊆ centeredSq2` whose `toTorus2`-image lies in `B` has `volume A ≤ torusMeas2 B`. -/
theorem volume_le_torusMeas2_of_toTorus2_mapsTo {A : Set Plane2} {B : Set Torus2} (hA_sub : A ⊆ centeredSq2) (hA_meas :
    MS A) (hmap : ∀ z ∈ A, toTorus2 z ∈ B) : volume A ≤ tM B := by
  calc volume A = (volume.restrict centeredSq2) A := by rw [Measure.restrict_apply hA_meas, inter_eq_left.mpr hA_sub]
    _ = tM (liftPlane2 ⁻¹' A) := (measurePreserving_liftPlane2.measure_preimage hA_meas.nullMeasurableSet).symm
    _ ≤ tM B := measure_mono fun y hy => by simpa using hmap (liftPlane2 y) hy
/-- `toTorus2` is `1`-Lipschitz on `Plane2`. -/
theorem dist_toTorus2_le (z w : Plane2) : dist (toTorus2 z) (toTorus2 w) ≤ dist z w := by
  rw [dist_eq_norm, dist_eq_norm, PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  refine sqrt_le_sqrt (sum_le_sum fun i _ => ?_)
  have hsub : ((toTorus2 z - toTorus2 w) i) = ((z i - w i : ℝ) : AC1) := by simp [toTorus2, PiLp.sub_apply]
  have hle : ‖((z i - w i : ℝ) : AC1)‖ ≤ ‖(z - w) i‖ := by
    rw [AddCircle.norm_eq, Real.norm_eq_abs]; simp only [inv_one, one_mul, mul_one, PiLp.sub_apply]
    simpa only [Int.cast_zero, sub_zero] using round_le (z i - w i) 0
  rw [hsub]; exact sq_le_sq' (by linarith [norm_nonneg ((z i - w i : ℝ) : AC1)]) hle
/-- Upper bound `(1 - a)^m ≤ exp (-m * a)` for `0 ≤ a ≤ 1`. -/
theorem one_sub_pow_le_exp {a : ℝ} (_ha0 : 0 ≤ a) (ha1 : a ≤ 1) (m : ℕ) : (1 - a) ^ m ≤ exp (-((m : ℝ) * a)) :=
    (plp bl (by linarith [add_one_le_exp (-a)] : 1 - a ≤ exp (-a)) m).trans_eq (by rw [← exp_nat_mul]; congr 1; ring)
/-- Lower bound `exp (-m * a - 2 * m * a^2) ≤ (1 - a)^m` for `0 ≤ a ≤ 1 / 2`. -/
theorem exp_le_one_sub_pow {a : ℝ} (_ha0 : 0 ≤ a) (ha_half : a ≤ 1 / 2) (m : ℕ) :
    exp (-((m : ℝ) * a) - 2 * (m : ℝ) * a ^ 2) ≤ (1 - a) ^ m := by
  have hpos : 0 < 1 - a := bl; have hrecip : (1 - a)⁻¹ ≤ exp (a / (1 - a)) := by
    rw [show (1 - a)⁻¹ = a / (1 - a) + 1 by fs; ring]; exact add_one_le_exp _
  have h1 : exp (-(a / (1 - a))) ≤ 1 - a := by
    rw [exp_neg]; exact (inv_anti₀ (inv_pos.mpr hpos) hrecip).trans_eq (inv_inv _)
  have hquad : a / (1 - a) ≤ a + 2 * a ^ 2 := by rw [dli hpos]; nlinarith [sq_nonneg a]
  have hstep : exp (-a - 2 * a ^ 2) ≤ 1 - a := (eLe bl).trans h1
  exact (show exp (-((m : ℝ) * a) - 2 * (m : ℝ) * a ^ 2) = (exp (-a - 2 * a ^ 2)) ^ m by
    rw [← exp_nat_mul]; congr 1; ring).trans_le (plp (exp_nonneg _) hstep m)
/-- Fractional negative power decay `(n : ℝ) ^ (-c) → 0` for `c > 0`. -/
lemma nat_rpow_neg_tendsto_zero {c : ℝ} (hc : 0 < c) : Tendsto (fun n : ℕ => (n : ℝ) ^ (-c)) atTop (𝓝 0) := by
  obtain ⟨p, hp⟩ := exists_nat_ge (1 / c)
  have hp1 : 1 ≤ p := by by_contra h; have : p = 0 := bo; subst this; simp at hp; ln
  have hpc : 1 ≤ (p : ℝ) * c := by have := mmr hp hc.le; rwa [one_div_mul_cancel hc.ne'] at this
  rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N₀, hN₀⟩ := exists_nat_gt (ε ^ p)⁻¹
  refine ⟨max N₀ 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right N₀ 1) hn; have hn_pos : (0 : ℝ) < (n : ℝ) := bp
  have hpow_le : ((n : ℝ) ^ (-c)) ^ p ≤ ((n : ℝ))⁻¹ := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ (-c)) p, ← Real.rpow_mul hn_pos.le]
    simpa [Real.rpow_neg_one] using Real.rpow_le_rpow_of_exponent_le (by emc hn1) (by linarith : -c * p ≤ -1)
  have hinv_lt : ((n : ℝ))⁻¹ < ε ^ p := (inv_lt_comm₀ bp hn_pos).mp (lt_of_lt_of_le hN₀
    (by emc le_trans (le_max_left N₀ 1) hn))
  rw [rde, sub_zero, abs_of_nonneg bp]
  by_contra hle; push Not at hle; exact (plp hε.le hle p).not_gt (hpow_le.trans_lt hinv_lt)
/-- Polylogarithmic vs fractional-power decay `(log n)^k / n^c → 0` for any `k : ℕ`, `c > 0`. -/
theorem tendsto_log_pow_div_rpow_zero (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => (log (n : ℝ)) ^ k / (n : ℝ) ^ c) atTop (𝓝 0) := by
  by_cases hk0 : k = 0
  · subst hk0; simp only [pow_zero, one_div]; exact (nat_rpow_neg_tendsto_zero hc).congr fun n => by
      by_cases hn0 : n = 0; · subst hn0; simp [Real.zero_rpow hc.ne', Real.zero_rpow (neg_ne_zero.mpr hc.ne')]
      · rw [Real.rpow_neg bp]
  · let δ : ℝ := c / (2 * (k : ℝ)); have hδ : 0 < δ := bp
    have hpow : Tendsto (fun n : ℕ => (1 / δ) ^ k * (n : ℝ) ^ (-(c / 2))) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (nat_rpow_neg_tendsto_zero (by linarith : (0 : ℝ) < c / 2))
    rw [Metric.tendsto_atTop] at hpow ⊢; intro ε hε; obtain ⟨N₀, hN₀⟩ := hpow ε hε
    refine ⟨max N₀ 1, fun n hn => ?_⟩; have hn1 : (1 : ℝ) ≤ (n : ℝ) := by emc (le_trans (le_max_right N₀ 1) hn)
    have hn_pos : (0 : ℝ) < (n : ℝ) := bp; have hlog_le : log (n : ℝ) ≤ (1 / δ) * (n : ℝ) ^ δ := by
      have h1 : δ * log (n : ℝ) ≤ (n : ℝ) ^ δ := by
        rw [← Real.log_rpow hn_pos δ]; linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos δ)]
      calc log (n : ℝ) = (1 / δ) * (δ * log (n : ℝ)) := by fs
        _ ≤ (1 / δ) * (n : ℝ) ^ δ := by gcongr
    have hkd : (k : ℝ) * δ = c / 2 := by dsimp [δ]; have : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0; fs
    have hnum : (log (n : ℝ)) ^ k ≤ (1 / δ) ^ k * (n : ℝ) ^ (c / 2) := by
      rw [← show ((n : ℝ) ^ δ) ^ k = (n : ℝ) ^ (c / 2) by
        rw [← Real.rpow_natCast ((n : ℝ) ^ δ) k, ← Real.rpow_mul hn_pos.le, mul_comm, hkd], ← mul_pow]
      exact plp (log_nonneg hn1) hlog_le k
    have hfrac : (log (n : ℝ)) ^ k / (n : ℝ) ^ c ≤ (1 / δ) ^ k * (n : ℝ) ^ (-(c / 2)) :=
      (dvr hnum (Real.rpow_pos_of_pos hn_pos c).le).trans_eq (by
        rw [div_eq_mul_inv, mul_assoc, ← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos]; ring_nf)
    have hm := hN₀ n (le_trans (le_max_left N₀ 1) hn)
    rw [rde, sub_zero, abs_of_nonneg bp] at hm ⊢; exact hfrac.trans_lt hm
/-- Inductive reachability predicate inside a finite subset `S` under adjacency `adj`. -/
inductive GridReach {α : Type*} (adj : α → α → Prop) (S : Finset α) : α → α → Prop
  | refl {a : α} (ha : a ∈ S) : GridReach adj S a a
  | step {a b c : α} (ha : a ∈ S) (hb : b ∈ S) (hab : adj a b) (hbc : GridReach adj S b c) : GridReach adj S a c
/-- Transitivity of `GridReach` paths within `S`. -/
lemma GridReach.trans {α : Type*} {adj : α → α → Prop} {S : Finset α} {a b c : α}
    (hab : GridReach adj S a b) (hbc : GridReach adj S b c) : GridReach adj S a c := by
  induction hab with | refl _ => exact hbc | step ha hb h _ ih => exact .step ha hb h (ih hbc)
/-- Symmetry of `GridReach` paths for symmetric adjacency relations. -/
lemma GridReach.symm {α : Type*} {adj : α → α → Prop} {S : Finset α}
    (hsym : ∀ {x y}, adj x y → adj y x) {a b : α} (hab : GridReach adj S a b) : GridReach adj S b a := by
  induction hab with | refl ha => exact .refl ha | step ha hb h _ ih => exact ih.trans (.step hb ha (hsym h) (.refl ha))
/-- Paley–Zygmund zero-event bound for a finite sum of indicator events on any probability space. -/
lemma prob_zero_sum_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : ι → Set Ω) (hmA : ∀ u, MS (A u)) (hsum_pos : 0 < ∑ u : ι,
    (μ (A u)).toReal) : (μ {ω : Ω | ∀ u : ι, ω ∉ A u}).toReal ≤ (∑ u : ι, (μ (A u)).toReal + ∑ u : ι, ∑ v ∈ Fu.erase u,
    (μ (A u ∩ A v)).toReal - (∑ u : ι, (μ (A u)).toReal) ^ 2) / (∑ u : ι, (μ (A u)).toReal) ^ 2 := by
  let E0 : Set Ω := {ω | ∀ u : ι, ω ∉ A u}; have hmE0 : MS E0 :=
    by rw [show E0 = ⋂ u : ι, (A u)ᶜ by ext ω; simp [E0]]; exact MeasurableSet.iInter fun u => (hmA u).compl
  let Z : Ω → ℝ := fun ω => ∑ u : ι, (A u).indicator (1 : Ω → ℝ) ω
  let I : Ω → ℝ := E0ᶜ.indicator (1 : Ω → ℝ)
  have hint_ind : ∀ (S : Set Ω), MS S → Integrable (S.indicator (1 : Ω → ℝ)) μ := fun S hS =>
    (integrable_const (1 : ℝ)).indicator hS
  have hintZ : Integrable Z μ := integrable_finsetSum _ fun u _ => hint_ind (A u) (hmA u)
  have hintI : Integrable I μ := hint_ind E0ᶜ hmE0.compl; have hZ_int : ∫ ω, Z ω ∂μ = ∑ u : ι, (μ (A u)).toReal := by
    rw [integral_finsetSum _ fun u _ => hint_ind (A u) (hmA u)]
    exact sum_congr rfl fun u _ => by rw [integral_indicator_one (hmA u)]; rfl
  have hI_int : ∫ ω, I ω ∂μ = (μ E0ᶜ).toReal := by rw [integral_indicator_one hmE0.compl]; rfl
  have hZ2_eq : ∀ ω, Z ω ^ 2 = ∑ u : ι, (A u).indicator (1 : Ω → ℝ) ω +
      ∑ u : ι, ∑ v ∈ Fu.erase u, (A u ∩ A v).indicator (1 : Ω → ℝ) ω := fun ω => by
    have hmul : ∀ u v : ι, (A u).indicator (1 : Ω → ℝ) ω * (A v).indicator (1 : Ω → ℝ) ω = (A u ∩ A v).indicator (1 : Ω
      → ℝ) ω := fun u v => by by_cases hu : ω ∈ A u <;> by_cases hv : ω ∈ A v <;> simp [hu, hv]
    have h1 : Z ω ^ 2 = ∑ u : ι, ∑ v : ι, (A u ∩ A v).indicator (1 : Ω → ℝ) ω := by
      dsimp [Z]; rw [sq, sum_mul]
      exact sum_congr rfl fun u _ => by rw [mul_sum]; exact sum_congr rfl fun v _ => hmul u v
    rw [h1, sum_congr rfl fun u _ => by rw [← add_sum_erase _ _ (Finset.mem_univ u), Set.inter_self], sum_add_distrib]
  have hint2 : Integrable (fun ω => ∑ u : ι, ∑ v ∈ Fu.erase u, (A u ∩ A v).indicator (1 : Ω → ℝ) ω) μ :=
    integrable_finsetSum _ fun u _ => integrable_finsetSum _ fun v _ => hint_ind _ ((hmA u).inter (hmA v))
  have hintZ2 : Integrable (fun ω => Z ω ^ 2) μ := by simp_rw [hZ2_eq]; exact hintZ.add hint2
  have hZ2_int : ∫ ω, Z ω ^ 2 ∂μ = ∑ u : ι, (μ (A u)).toReal + ∑ u : ι, ∑ v ∈ Fu.erase u, (μ (A u ∩ A v)).toReal := by
    simp_rw [hZ2_eq]; rw [integral_add hintZ hint2, hZ_int,
      integral_finsetSum _ fun u _ => integrable_finsetSum _ fun v _ => hint_ind _ ((hmA u).inter (hmA v))]
    congr 1; exact sum_congr rfl fun u _ => by
      rw [integral_finsetSum _ fun v _ => hint_ind _ ((hmA u).inter (hmA v))]
      exact sum_congr rfl fun v _ => by rw [integral_indicator_one ((hmA u).inter (hmA v))]; rfl
  have hZI : ∀ ω, Z ω * I ω = Z ω := fun ω => by
    by_cases hω : ω ∈ E0
    · dsimp [Z]; rw [sum_eq_zero fun u _ => indicator_of_notMem (hω u) _, zero_mul]
    · dsimp [I]; rw [indicator_of_mem hω, Pi.one_apply, mul_one]
  have hI2 : ∀ ω, I ω ^ 2 = I ω := fun ω => by by_cases hω : ω ∈ E0ᶜ <;> simp [I, hω]
  set a := (μ E0ᶜ).toReal; set b := ∑ u : ι, (μ (A u)).toReal
  have hquad : 0 ≤ ∫ ω, (a * Z ω - b * I ω) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  rw [show (fun ω => (a * Z ω - b * I ω) ^ 2) = fun ω => (a ^ 2 * Z ω ^ 2 - 2 * a * b * Z ω) + b ^ 2 * I ω from
    funext fun ω =>
      by rw [show (a * Z ω - b * I ω) ^ 2 = a ^ 2 * Z ω ^ 2 - 2 * a * b * (Z ω * I ω) + b ^ 2 * I ω ^ 2 by ring, hZI ω,
                                                                                                            hI2 ω],
    integral_add (f := fun ω => a ^ 2 * Z ω ^ 2 - 2 * a * b * Z ω) (g := fun ω =>
      b ^ 2 * I ω) ((hintZ2.const_mul (a ^ 2)).sub (hintZ.const_mul (2 * a * b))) (hintI.const_mul (b ^ 2)),
    integral_sub (f := fun ω => a ^ 2 * Z ω ^ 2) (g := fun ω => 2 * a * b * Z ω) (hintZ2.const_mul (a ^ 2))
      (hintZ.const_mul (2 * a * b)),
    integral_const_mul, integral_const_mul, integral_const_mul, hZ_int, hI_int] at hquad
  have hcs : b ^ 2 ≤ a * ∫ ω, Z ω ^ 2 ∂μ := by
    by_cases ha0 : a = 0
    · exfalso; have h0 : μ E0ᶜ = 0 := (ENNReal.toReal_eq_zero_iff _).mp ha0 |>.resolve_right (measure_ne_top μ _)
      have hZ0 : ∫ ω, Z ω ∂μ = 0 := (integral_congr_ae
        (by filter_upwards [compl_mem_ae_iff.mpr h0] with ω hω; exact sum_eq_zero fun u _ => indicator_of_notMem
             ((by simpa using hω : ω ∈ E0) u) _)).trans (integral_zero _ _)
      linarith [hZ_int, hsum_pos]
    · have ha_pos : 0 < a := lt_of_le_of_ne tRn (Ne.symm ha0); nl
  have hcompl : (μ E0).toReal = 1 - a := by
    have h2 := congrArg ENNReal.toReal ((measure_add_measure_compl hmE0).trans measure_univ : μ E0 + μ E0ᶜ = 1)
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at h2; ln
  have ha1 : a ≤ 1 := tRl zero_le_one (by simpa using measure_mono (μ := μ) (Set.subset_univ E0ᶜ))
  have hZ2_0 : 0 ≤ ∫ ω, Z ω ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg (Z ω)
  have hZ2_ge : b ^ 2 ≤ ∫ ω, Z ω ^ 2 ∂μ := bnl
  rw [hcompl, ldi (sq_pos_of_pos hsum_pos), ← hZ2_int]; nlinarith [toReal_nonneg (a := μ E0ᶜ)]
/-- Any property of `threshGraph X (r X)` with measurable radius `r` is measurable. -/
lemma measurableSet_threshGraph_fun_pred {n : ℕ} {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace (Fin n → α)] {r : (Fin n → α) → ℝ} (hr : Measurable r)
    (P : SimpleGraph (Fin n) → Prop) : MS {X : Fin n → α | P (tG X (r X))} := by
  classical
  rw [show {X : Fin n → α | P (threshGraph X (r X))} =
      ⋃ G ∈ (Finset.univ : Finset (SimpleGraph (Fin n))).filter P, {X : Fin n → α | threshGraph X (r X) = G} by
        ext X; simp]
  refine MeasurableSet.biUnion (countable_toSet _) fun G _ => ?_
  rw [show {X : Fin n → α | threshGraph X (r X) = G} = ⋂ u : Fin n, ⋂ v ∈ Finset.univ.erase u,
        if G.Adj u v then {X : Fin n → α | dist (X u) (X v) ≤ r X} else {X : Fin n → α | r X < dist (X u) (X v)} by
    ext X; simp only [mem_ofPred_eq, mem_iInter, mem_erase, Finset.mem_univ, and_true]; exact ⟨fun hEq u v hvu =>
        by subst hEq; split_ifs with h; exact h.2; exact lt_of_not_ge fun hle => h ⟨hvu.symm, hle⟩,
      fun hall =>
          by ext u v; exact ⟨fun ⟨huv, hd⟩ => by_contra fun hna => by have hlt := hall u v huv.symm; simp [hna] at hlt;
                                                                       exact hlt.not_ge hd,
        fun hadj =>
          by have hle := hall u v (G.ne_of_adj hadj).symm; simp [hadj] at hle; exact ⟨G.ne_of_adj hadj, hle⟩⟩⟩]
  refine MeasurableSet.iInter fun u => MeasurableSet.biInter (countable_toSet _) fun v _ => ?_
  have hm : Measurable fun X : Fin n → α => dist (X u) (X v) := ((continuous_apply u).dist (continuous_apply
    v)).measurable
  split_ifs
  · exact measurableSet_le hm hr
  · exact measurableSet_lt hr hm
/-- Any property of a threshold graph `threshGraph X r` is measurable on `Fin n → α`. -/
lemma measurableSet_threshGraph_pred {n : ℕ} {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α] [OpensMeasurableSpace
    (Fin n → α)] (r : ℝ) (P : SimpleGraph (Fin n) → Prop) : MS {X : Fin n → α | P (tG X r)} :=
    measurableSet_threshGraph_fun_pred mCn P
private lemma plane2_norm_sq (z : Plane2) : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
  rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two, sq_sqrt bp]; simp [Real.norm_eq_abs, sq_abs]
private lemma prob_tendsto_one_of_compl {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n)) [∀ n,
    IsProbabilityMeasure (μ n)] {E : ∀ n, Set (Ω n)} (hm : ∀ n, MS (E n)) (h0 : Tendsto (fun n =>
    (μ n (E n)ᶜ).toReal) atTop (𝓝 0)) : Tendsto (fun n => (μ n (E n)).toReal) atTop (𝓝 1) := by
  have hEq : ∀ n, (μ n (E n)).toReal = 1 - (μ n (E n)ᶜ).toReal := fun n => by
    have h1 := congrArg ENNReal.toReal ((measure_compl (hm n) (measure_ne_top (μ n) _)).trans (by rw [measure_univ]))
    rw [ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one] at h1; ln
  simp_rw [hEq]; simpa using tendsto_const_nhds.sub h0
private lemma lt_of_mem_ball_zero {x a : ℝ} (hx : 0 < x) (h : x ∈ ball (0 : ℝ) a) : x < a := by
  simpa [rde, abs_of_pos hx] using h
/-- Binomial probability mass `C(m, k) p^k (1 - p)^{m - k}`. -/
def binomProb (m : ℕ) (p : ℝ) (k : ℕ) : ℝ := (m.choose k : ℝ) * p ^ k * (1 - p) ^ (m - k)
/-- Nonnegativity of `binomProb m p k` for `p ∈ [0, 1]`. -/
lemma binomProb_nonneg (m : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) : 0 ≤ binomProb m p k := by
  unfold binomProb; exact mul_nonneg (mul_nonneg (nnn _) (pow_nonneg hp0 _)) (pow_nonneg (by linarith) _)
/-- Exact binomial moment generating function identity. -/
lemma binom_mgf_eq (m : ℕ) (p t : ℝ) :
    ∑ k ∈ Finset.range (m + 1), binomProb m p k * exp (t * (k : ℝ)) = (p * exp t + (1 - p)) ^ m := by
  rw [add_pow]; refine sum_congr rfl fun k _ => ?_
  rw [binomProb, mul_pow, ← exp_nat_mul, mul_comm (k : ℝ) t]; ring
private lemma binom_chernoff_exp_core (m : ℕ) {p t a : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (P : ℕ → Prop)
    (hP : ∀ k ∈ (Finset.range (m + 1)).filter P, 0 ≤ t * ((k : ℝ) - a)) :
    ∑ k ∈ (Finset.range (m + 1)).filter P, binomProb m p k ≤ exp (-t * a + (m : ℝ) * p * (exp t - 1)) := by
  have h1 : ∀ k ∈ (Finset.range (m + 1)).filter P, binomProb m p k ≤ binomProb m p k * exp (t * ((k : ℝ) - a)) :=
    fun k hk => le_mul_of_one_le_right (binomProb_nonneg m hp0 hp1 k) (Real.one_le_exp (hP k hk))
  have h2 : ∑ k ∈ (Finset.range (m + 1)).filter P, binomProb m p k ≤
      exp (-t * a) * (p * exp t + (1 - p)) ^ m := calc
    _ ≤ ∑ k ∈ (Finset.range (m + 1)).filter P, binomProb m p k * exp (t * ((k : ℝ) - a)) := sum_le_sum h1
    _ ≤ ∑ k ∈ Finset.range (m + 1), binomProb m p k * exp (t * ((k : ℝ) - a)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ =>
            mul_nonneg (binomProb_nonneg m hp0 hp1 k) (exp_nonneg _)
    _ = exp (-t * a) * ∑ k ∈ Finset.range (m + 1), binomProb m p k * exp (t * (k : ℝ)) := by
          rw [mul_sum]; refine sum_congr rfl fun k _ => ?_
          rw [show t * ((k : ℝ) - a) = -t * a + t * (k : ℝ) by ring, exp_add]; ring
    _ = exp (-t * a) * (p * exp t + (1 - p)) ^ m := by rw [binom_mgf_eq]
  have h3 : p * exp t + (1 - p) ≤ exp (p * (exp t - 1)) := by linarith [add_one_le_exp (p * (exp t - 1))]
  have h3nn : 0 ≤ p * exp t + (1 - p) := add_nonneg (mul_nonneg hp0 (exp_nonneg t)) (sub_nonneg.mpr hp1)
  calc _ ≤ exp (-t * a) * (exp (p * (exp t - 1))) ^ m :=
        h2.trans (mml (plp h3nn h3 m) (exp_nonneg _))
    _ = exp (-t * a + (m : ℝ) * p * (exp t - 1)) := by rw [← exp_nat_mul, ← exp_add]; congr 1; ring
/-- Exponential Markov/Chernoff upper tail for the binomial distribution. -/
lemma binom_chernoff_upper_exp (m : ℕ) {p t a : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ht : 0 ≤ t) : ∑ k ∈ (Finset.range (m +
    1)).filter (fun k : ℕ => a ≤ (k : ℝ)), binomProb m p k ≤ exp (-t * a + (m : ℝ) * p * (exp t - 1)) :=
    binom_chernoff_exp_core m hp0 hp1 _ fun _ hk => mul_nonneg ht (sub_nonneg.mpr (fMp hk).2)
private lemma exp_le_quad_small {t : ℝ} (_ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 3) : exp t ≤ 1 + t + (3 / 2 : ℝ) * t ^ 2 := by
  have hpos : 0 < 1 - t := bl; have hinv : exp t ≤ (1 - t)⁻¹ := by
    rw [le_inv_comm₀ (exp_pos t) hpos, ← exp_neg]; linarith [add_one_le_exp (-t)]
  exact hinv.trans (by rw [inv_le_iff_one_le_mul₀' hpos]; nlinarith [sq_nonneg t])
/-- Multiplicative binomial Chernoff upper tail for `δ ∈ [0, 1]`. -/
lemma binom_chernoff_upper (m : ℕ) {p δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ∑ k ∈ (Finset.range (m + 1)).filter (fun k : ℕ => (1 + δ) * ((m : ℝ) * p) ≤ (k : ℝ)),
        binomProb m p k ≤ exp (-(δ ^ 2 * ((m : ℝ) * p) / 6)) := by
  set t := δ / 3; refine (binom_chernoff_upper_exp m hp0 hp1 (by positivity : 0 ≤ t)).trans (eLe ?_)
  have hexp := exp_le_quad_small (by positivity : 0 ≤ t) (by dsimp [t]; ln)
  have hmp : 0 ≤ (m : ℝ) * p := mul_nonneg (nnn m) hp0
  have hcore : -t * (1 + δ) + (exp t - 1) ≤ -(δ ^ 2 / 6) := (by dsimp [t] at hexp ⊢; nl); nl
/-- Multiplicative binomial Chernoff lower tail for `δ ∈ [0, 1]`. -/
lemma binom_chernoff_lower (m : ℕ) {p δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hδ0 : 0 ≤ δ) (_hδ1 : δ ≤ 1) :
    ∑ k ∈ (Finset.range (m + 1)).filter (fun k : ℕ => (k : ℝ) ≤ (1 - δ) * ((m : ℝ) * p)),
        binomProb m p k ≤ exp (-(δ ^ 2 * ((m : ℝ) * p) / 4)) := by
  set t := δ / 2; set a := (1 - δ) * ((m : ℝ) * p); have ht : 0 ≤ t := bp
  have hcore := binom_chernoff_exp_core (t := -t) (a := a) m hp0 hp1 (fun k => (k : ℝ) ≤ a)
    fun k hk => by have := (fMp hk).2; nl
  refine hcore.trans (eLe ?_); have hexp_neg : exp (-t) ≤ 1 - t + t ^ 2 := by
    have hinv : exp (-t) ≤ (1 + t)⁻¹ := by rw [exp_neg]; exact inv_anti₀ bl (by linarith [add_one_le_exp t])
    exact hinv.trans (by rw [inv_le_iff_one_le_mul₀' (by linarith : (0 : ℝ) < 1 + t)]; nlinarith [pow_nonneg ht 3])
  have hmp : 0 ≤ (m : ℝ) * p := mul_nonneg (nnn m) hp0
  have hq : t * (1 - δ) + (exp (-t) - 1) ≤ -(δ ^ 2 / 4) := (by dsimp [t] at hexp_neg ⊢; nl); dsimp [a]; nl
/-- Exact binomial distribution of a hit count under an `m`-fold i.i.d. product probability measure. -/
lemma pi_count_prob_eq_binom {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (m : ℕ) {A : Set
    Ω} (hmA : MS A) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hμA : μ A = ofR p) (P : ℕ → Prop) : (mPi fun _ : Fin m =>
    μ) {X : Fin m → Ω | P (Fu.filter fun i => X i ∈ A).card} = ofR (∑ k ∈ (Finset.range (m + 1)).filter P,
    binomProb m p k) := by
  let cell (S : Finset (Fin m)) : Set (Fin m → Ω) := upi fun i => if i ∈ S then A else Aᶜ
  have hmcell : ∀ S, MS (cell S) := fun S =>
    MeasurableSet.univ_pi fun i => by split_ifs; exact hmA; exact hmA.compl
  have hpart : {X : Fin m → Ω | P (Fu.filter fun i => X i ∈ A).card} =
      ⋃ S ∈ (Fu : Finset (Finset (Fin m))).filter (fun S => P S.card), cell S := by
    ext X; simp only [mem_ofPred_eq, mem_iUnion, mem_filter, Finset.mem_univ, true_and, cell, Set.mem_pi, Set.mem_univ,
      forall_true_left]
    refine ⟨fun hP => ⟨Fu.filter fun i => X i ∈ A, hP, fun i => by
      split_ifs with hi
      · exact (fMp hi).2
      · exact fun h => hi (fMpr ⟨fMu _, h⟩)⟩, fun ⟨S, hPS, hX⟩ => ?_⟩
    have hEq : (Fu.filter fun i => X i ∈ A) = S := by
      ext i; simp only [mem_filter, Finset.mem_univ, true_and]; have hi := hX i; split_ifs at hi with h
      · exact ⟨fun _ => h, fun _ => hi⟩
      · exact ⟨fun hA => absurd hA hi, fun hS => absurd hS h⟩
    rwa [hEq]
  have hdisj : ((Fu.filter fun S : Finset (Fin m) => P S.card : Finset (Finset (Fin m))) :
      Set (Finset (Fin m))).PairwiseDisjoint cell := fun S _ T _ hST =>
    disjoint_left.mpr fun X hXS hXT => hST <| by
      ext i; have h1 := hXS i (sMu i); have h2 := hXT i (sMu i); dsimp only at h1 h2
      split_ifs at h1 h2 with hS hT hT
      · exact ⟨fun _ => hT, fun _ => hS⟩
      · exact absurd h1 h2
      · exact absurd h2 h1
      · exact ⟨fun h => absurd h hS, fun h => absurd h hT⟩
  have hmc : μ Aᶜ = ofR (1 - p) := by
    rw [measure_compl hmA (measure_ne_top μ _), measure_univ, hμA, of1, ← ofReal_sub _ hp0]
  have hmeas_cell : ∀ S : Finset (Fin m), (mPi fun _ : Fin m => μ) (cell S) =
      ofR (p ^ S.card * (1 - p) ^ (m - S.card)) := fun S => by
    rw [pi_pi, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ S)]
    have h1 : ∏ i ∈ Fu.filter (· ∈ S), μ (if i ∈ S then A else Aᶜ) = ofR (p ^ S.card) := by
      rw [show Finset.univ.filter (· ∈ S) = S by ext; simp]
      have hf : ∀ i ∈ S, μ (if i ∈ S then A else Aᶜ) = ofR p := fun i hi => by simp [hi, hμA]
      rw [prod_congr rfl hf, prod_const, ofReal_pow hp0]
    have h2 : ∏ i ∈ Fu.filter (· ∉ S), μ (if i ∈ S then A else Aᶜ) = ofR ((1 - p) ^ (m - S.card)) := by
      have hc : (Fu.filter (· ∉ S)).card = m - S.card := by
        rw [show Finset.univ.filter (· ∉ S) = Finset.univ \ S by ext; simp,
          card_sdiff_of_subset (Finset.subset_univ _), card_univ, cfin]
      have hf : ∀ i ∈ Fu.filter (· ∉ S), μ (if i ∈ S then A else Aᶜ) = ofR (1 - p) :=
        fun i hi => by simp [(mem_filter.mp hi).2, hmc]
      rw [prod_congr rfl hf, prod_const, hc, ofReal_pow (sub_nonneg.mpr hp1)]
    rw [h1, h2, ← ofReal_mul (pow_nonneg hp0 _)]
  rw [hpart, measure_biUnion_finset hdisj fun S _ => hmcell S]; simp_rw [hmeas_cell]
  rw [← ofReal_sum_of_nonneg fun S _ => mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (sub_nonneg.mpr hp1) _)]; congr 1
  rw [show (Finset.univ.filter fun S : Finset (Fin m) => P S.card) =
      ((Finset.range (m + 1)).filter P).biUnion (fun k => (Finset.univ : Finset (Fin m)).powersetCard k) by
    ext S; simp only [mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range, mem_powersetCard,
      Finset.subset_univ]
    exact ⟨fun h => ⟨S.card, ⟨Nat.lt_succ_of_le ((Finset.card_le_univ S).trans_eq (cfin m)), h⟩, rfl⟩,
      fun ⟨_, ⟨_, hk⟩, hSc⟩ => hSc ▸ hk⟩, Finset.sum_biUnion]
  · refine sum_congr rfl fun k _ => ?_
    rw [sum_congr rfl fun S hS => by rw [(mem_powersetCard.mp hS).2], sum_const,
      card_powersetCard, card_univ, cfin, nsmul_eq_mul, binomProb]; ring
  · intro a _ b _ hab; exact Finset.disjoint_left.mpr fun S ha hb =>
      hab ((mem_powersetCard.mp ha).2.symm.trans (mem_powersetCard.mp hb).2)
/-- Product-measure Chernoff upper tail for `δ ∈ [0, 1]`. -/
lemma pi_count_upper_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (m : ℕ) {A : Set Ω}
    (hmA : MS A) {p q δ : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q) (hq1 : q ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hμA : μ A =
    ofR p) : (mPi fun _ : Fin m => μ) {X : Fin m → Ω | (1 + δ) * ((m : ℝ) * q) ≤ ((Fu.filter fun i =>
    X i ∈ A).card : ℝ)} ≤ ofR (exp (-(δ ^ 2 * ((m : ℝ) * q) / 6))) := by
  rw [pi_count_prob_eq_binom μ m hmA hp0 (hpq.trans hq1) hμA (fun k : ℕ => (1 + δ) * ((m : ℝ) * q) ≤ (k : ℝ))]
  refine ofL ?_; set t := δ / 3
  refine (binom_chernoff_upper_exp m hp0 (hpq.trans hq1) (by positivity : 0 ≤ t)).trans (eLe ?_)
  have hexp := exp_le_quad_small (by positivity : 0 ≤ t) (by dsimp [t]; ln)
  have hmp_le : (m : ℝ) * p * (exp t - 1) ≤ (m : ℝ) * q * (exp t - 1) :=
    mmr (mml hpq (nnn m)) (sub_nonneg.mpr (Real.one_le_exp bp))
  have hmq : 0 ≤ (m : ℝ) * q := mul_nonneg (nnn m) (hp0.trans hpq)
  have hcore : -t * (1 + δ) + (exp t - 1) ≤ -(δ ^ 2 / 6) := (by dsimp [t] at hexp ⊢; nl); nl
/-- Product-measure Chernoff lower tail for `δ ∈ [0, 1]`. -/
lemma pi_count_lower_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (m : ℕ) {A : Set Ω}
    (hmA : MS A) {p q δ : ℝ} (hq0 : 0 ≤ q) (hqp : q ≤ p) (hp1 : p ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hμA : μ A =
    ofR p) : (mPi fun _ : Fin m => μ) {X : Fin m → Ω | ((Fu.filter fun i => X i ∈ A).card : ℝ) ≤ (1 - δ) * ((m : ℝ) *
    q)} ≤ ofR (exp (-(δ ^ 2 * ((m : ℝ) * q) / 4))) := by
  have hp0 : 0 ≤ p := hq0.trans hqp
  rw [pi_count_prob_eq_binom μ m hmA hp0 hp1 hμA (fun k : ℕ => (k : ℝ) ≤ (1 - δ) * ((m : ℝ) * q))]; refine ofL ?_
  have hsub : (Finset.range (m + 1)).filter (fun k : ℕ => (k : ℝ) ≤ (1 - δ) * ((m : ℝ) * q)) ⊆ (Finset.range (m +
    1)).filter (fun k : ℕ => (k : ℝ) ≤ (1 - δ) * ((m : ℝ) * p)) := fun k hk => fMpr ⟨(fMp hk).1,
    (fMp hk).2.trans (mml (mml hqp (nnn m)) (sub_nonneg.mpr hδ1))⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => binomProb_nonneg m hp0 hp1 k).trans ?_
  refine (binom_chernoff_lower m hp0 hp1 hδ0 hδ1).trans (eLe ?_); have : (m : ℝ) * q ≤ (m : ℝ) * p := mml hqp (nnn m)
  nlinarith [sq_nonneg δ]
/-- Uniform probability measure on the `d`-dimensional unit cube `[0, 1]^d` with `ℓ_∞` metric. -/
noncomputable def unitCubeMeas (d : ℕ) : Measure (Fin d → ℝ) := mPi fun _ : Fin d =>
    (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)
/-- `unitCubeMeas d` is a probability measure on `Fin d → ℝ`. -/
instance unitCubeMeas_isProbabilityMeasure (d : ℕ) : IsProbabilityMeasure (unitCubeMeas d) := by
  have : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_Icc]; norm_num⟩
  unfold unitCubeMeas; infer_instance
/-- Joint i.i.d. uniform measure of `n` points in `[0, 1]^d` (`ℓ_∞` metric). -/
noncomputable def cubeMeasure (n d : ℕ) : Measure (Fin n → Fin d → ℝ) := mPi fun _ : Fin n => unitCubeMeas d
/-- `cubeMeasure n d` is a probability measure. -/
instance cubeMeasure_isProbabilityMeasure (n d : ℕ) : IsProbabilityMeasure (cubeMeasure n d) := by
  unfold cubeMeasure; infer_instance
/-- `ℓ_∞` random geometric graph on `Fin n` embedded in `[0, 1]^d` at threshold `r`. -/
def linfGraph {n d : ℕ} (X : Fin n → Fin d → ℝ) (r : ℝ) : SimpleGraph (Fin n) := threshGraph X r
/-- Minimum vertex degree of a finite simple graph on `Fin n` (`0` if `n = 0`). -/
noncomputable def minDeg {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
    if h : 0 < n then Finset.inf' Fu (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩) (fun u => (Fu.filter fun v =>
    G.Adj u v).card) else 0
/-- Maximum vertex degree of a finite simple graph on `Fin n` (`0` if `n = 0`). -/
noncomputable def maxDeg {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ := Finset.sup Fu (fun u => (Fu.filter fun v =>
    G.Adj u v).card)
private noncomputable abbrev linfDeg {n d : ℕ} (X : Fin n → Fin d → ℝ) (r : ℝ) (u : Fin n) : ℕ := (Fu.filter fun v =>
    (linfGraph X r).Adj u v).card
/-- Unit cube `[0, 1]^d` as a subset of `Fin d → ℝ`. -/
def unitBox (d : ℕ) : Set (Fin d → ℝ) := Set.univ.pi fun _ : Fin d => Icc (0 : ℝ) 1
private lemma measurableSet_unitBox (d : ℕ) : MeasurableSet (unitBox d) := MeasurableSet.univ_pi fun _ =>
    measurableSet_Icc
local notation "uM" => unitCubeMeas
local notation "cM" => cubeMeasure
local notation "lG" => linfGraph
local notation "mTG" => measurableSet_threshGraph_pred
private lemma unitCubeMeas_pi_Icc {d : ℕ} {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    uM d (upi fun _ : Fin d => Icc a b) = ofR ((b - a) ^ d) := by
  rw [unitCubeMeas, pi_pi]
  have h1 : ∀ _ : Fin d, ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) (Icc a b) = ofR (b - a) := fun _ => by
    rw [Measure.restrict_apply measurableSet_Icc, Icc_inter_Icc, max_eq_left ha0, min_eq_left hb1, volume_Icc]
  rw [prod_congr rfl fun i _ => h1 i, prod_const, card_univ, cfin, ofReal_pow (sub_nonneg.mpr hab)]
private lemma unitCubeMeas_unitBox (d : ℕ) : unitCubeMeas d (unitBox d) = 1 := by
  simpa [unitBox] using unitCubeMeas_pi_Icc (d := d) (a := 0) (b := 1) le_rfl zero_le_one le_rfl
/-- Exact volume of the `[0, 1]^d` intersection of an `ℓ_∞`-ball `Metric.closedBall x r`. -/
lemma unitCubeMeas_closedBall_eq {d : ℕ} (x : Fin d → ℝ) {r : ℝ} (hr0 : 0 ≤ r) : uM d (cB x r) = ofR (∏ i : Fin d,
    max 0 (min 1 (x i + r) - max 0 (x i - r))) := by
  have hpi : cB x r = upi (fun i : Fin d => Icc (x i - r) (x i + r)) := by
    ext y; simp only [mem_closedBall, dist_pi_le_iff hr0, Set.mem_pi, Set.mem_univ, true_implies, rde, abs_sub_le_iff,
      Set.mem_Icc]
    exact forall_congr' fun i => ⟨fun ⟨h1, h2⟩ => ⟨by ln, by linarith⟩, fun ⟨h1, h2⟩ => ⟨by ln, by linarith⟩⟩
  rw [hpi, unitCubeMeas, pi_pi]
  have h1d : ∀ i : Fin d, ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) (Icc (x i - r) (x i + r)) =
      ofR (max 0 (min 1 (x i + r) - max 0 (x i - r))) := fun i => by
    rw [Measure.restrict_apply measurableSet_Icc, Icc_inter_Icc, volume_Icc, max_comm (x i - r) 0, min_comm (x i + r) 1]
    by_cases h : max 0 (x i - r) ≤ min 1 (x i + r)
    · rw [max_eq_right (sub_nonneg.mpr h)]
    · push Not at h
      rw [max_eq_left (sub_nonpos.mpr h.le), ENNReal.ofReal_of_nonpos (sub_nonpos.mpr h.le), ENNReal.ofReal_zero]
  simp_rw [h1d]; rw [ENNReal.ofReal_prod_of_nonneg fun i _ => le_max_left 0 _]
private lemma unitCubeMeas_closedBall_bounds {d : ℕ} {x : Fin d → ℝ} (hx : x ∈ unitBox d) {r : ℝ} (hr0 : 0 ≤
    r) (hr12 : r ≤ 1 / 2) : ofR (r ^ d) ≤ uM d (cB x r) ∧ uM d (cB x r) ≤ ofR ((2 * r) ^ d) := by
  rw [unitCubeMeas_closedBall_eq x hr0]; have h1 : ∀ i : Fin d, r ≤ max 0 (min 1 (x i + r) - max 0 (x i - r)) ∧
      max 0 (min 1 (x i + r) - max 0 (x i - r)) ≤ 2 * r := fun i => by
    obtain ⟨h0, h1⟩ := hx i (sMu i); refine ⟨le_max_of_le_right ?_, max_le bl ?_⟩
    · rcases le_total (x i) (1 / 2) with hlo | hhi
      · rw [min_eq_right (by linarith : x i + r ≤ 1)]; linarith [max_le h0 (by linarith : x i - r ≤ x i)]
      · rw [max_eq_right (by linarith : 0 ≤ x i - r)]; linarith [le_min h1 (by linarith : x i ≤ x i + r)]
    · linarith [min_le_right 1 (x i + r), le_max_right 0 (x i - r)]
  constructor <;> refine ofL ?_
  · calc r ^ d = ∏ _i : Fin d, r := by simp
      _ ≤ _ := by gcongr with i _; exact (h1 i).1
  · calc _ ≤ ∏ _i : Fin d, (2 * r) := by gcongr with i _; exact (h1 i).2
      _ = (2 * r) ^ d := by simp
private lemma unitCubeMeas_closedBall_interior_eq {d : ℕ} {x : Fin d → ℝ} {r : ℝ} (hr0 : 0 ≤ r) (hx : ∀ i : Fin d,
    x i ∈ Icc r (1 - r)) : uM d (cB x r) = ofR ((2 * r) ^ d) := by
  rw [unitCubeMeas_closedBall_eq x hr0]; congr 1
  have h1 : ∀ i : Fin d, max 0 (min 1 (x i + r) - max 0 (x i - r)) = 2 * r := fun i => by
    obtain ⟨h1, h2⟩ := hx i
    rw [min_eq_right (by linarith : x i + r ≤ 1), max_eq_right (by linarith : 0 ≤ x i - r),
      show x i + r - (x i - r) = 2 * r by ring]; exact max_eq_right bl
  simp_rw [h1]; simp
private lemma unitCubeMeas_closedBall_corner_le {d : ℕ} {x : Fin d → ℝ} {r δ : ℝ} (hr0 : 0 ≤ r) (hδ0 : 0 ≤
    δ) (hx : ∀ i : Fin d, x i ∈ Icc 0 (δ * r)) : uM d (cB x r) ≤ ofR (((1 + δ) * r) ^ d) := by
  rw [unitCubeMeas_closedBall_eq x hr0]; refine ofL ?_
  have h1 : ∀ i : Fin d, max 0 (min 1 (x i + r) - max 0 (x i - r)) ≤ (1 + δ) * r := fun i =>
    max_le bp (by linarith [(hx i).2, min_le_right 1 (x i + r), le_max_left 0 (x i - r)])
  calc _ ≤ ∏ _i : Fin d, ((1 + δ) * r) := by gcongr with i _; exact h1 i
    _ = ((1 + δ) * r) ^ d := by simp
private def cubeSwap {n : ℕ} (hn : 1 ≤ n) (u : Fin n) : Fin ((n - 1) + 1) ≃ Fin n := (Equiv.swap (0 : Fin ((n - 1) +
    1)) ((finCongr bo).symm u)).trans (finCongr bo)
private lemma cubeSwap_zero {n : ℕ} (hn : 1 ≤ n) (u : Fin n) : cubeSwap hn u 0 = u := by simp [cubeSwap]
private noncomputable def cubeSwapEquiv {n d : ℕ} (hn : 1 ≤ n) (u : Fin n) : (Fin n → Fin d → ℝ) ≃ᵐ (Fin d →
    ℝ) × (Fin (n - 1) → Fin d → ℝ) := (MeasurableEquiv.piCongrLeft (fun _ : Fin n =>
    Fin d → ℝ) (cubeSwap hn u)).symm.trans (MeasurableEquiv.piFinSuccAbove (fun _ : Fin ((n - 1) + 1) => Fin d → ℝ) 0)
private lemma cubeSwapEquiv_mp {n d : ℕ} (hn : 1 ≤ n) (u : Fin n) : MeasurePreserving (cubeSwapEquiv (d :=
    d) hn u) (cM n d) ((uM d).prod (mPi fun _ : Fin (n - 1) => uM d)) := (MeasureTheory.measurePreserving_piFinSuccAbove
    (fun _ : Fin ((n - 1) + 1) => uM d) 0).comp (MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin n =>
    uM d) (cubeSwap hn u)).symm
private lemma cubeMeasure_deg_tail_le {n d : ℕ} (hn : 1 ≤ n) (u : Fin n) {S : Set (Fin d → ℝ)} (hmS : MS S) (r : ℝ) (P :
    ℕ → Prop) (bound : ℝ≥0∞) (hsec_le : ∀ x ∈ S, (mPi fun _ : Fin (n - 1) => uM d) {Y : Fin (n - 1) → Fin d →
    ℝ | P (Fu.filter fun i => Y i ∈ cB x r).card} ≤ bound) : (cM n d) {X : Fin n → Fin d → ℝ | X u ∈ S ∧
    P (linfDeg X r u)} ≤ uM d S * bound := by
  let eSwap := cubeSwap hn u; have he0 := cubeSwap_zero hn u
  let eqv := cubeSwapEquiv (d := d) hn u; have hmp := cubeSwapEquiv_mp (d := d) hn u
  have hdeg_eq : ∀ X : Fin n → Fin d → ℝ,
      linfDeg X r u = (Fu.filter fun i : Fin (n - 1) => (eqv X).2 i ∈ cB (eqv X).1 r).card := fun X => by
    refine (Finset.card_bij (fun i _ => eSwap i.succ) (fun i hi => ?_) (fun _ _ _ _ hab =>
      Fin.succ_injective _ (eSwap.injective hab)) (fun v hv => ?_)).symm
    · have hi' : dist (X (eSwap i.succ)) (X (eSwap 0)) ≤ r := (fMp hi).2; rw [he0, dist_comm] at hi'
      exact fMpr ⟨fMu _, by rw [← he0]; exact fun h => Fin.succ_ne_zero i (eSwap.injective h).symm, hi'⟩
    · obtain ⟨_, hne, hd⟩ := fMp hv; obtain ⟨i, hi⟩ := Fin.exists_succ_eq.mpr (show eSwap.symm v ≠ 0 from fun h =>
        hne (by rw [← he0, ← h, Equiv.apply_symm_apply]))
      refine ⟨i, fMpr ⟨fMu _, ?_⟩, by rw [hi, Equiv.apply_symm_apply]⟩
      change dist (X (eSwap i.succ)) (X (eSwap 0)) ≤ r; rw [he0, hi, Equiv.apply_symm_apply, dist_comm]; exact hd
  let Q := {p : (Fin d → ℝ) × (Fin (n - 1) → Fin d → ℝ) |
    p.1 ∈ S ∧ P (Fu.filter fun i : Fin (n - 1) => p.2 i ∈ cB p.1 r).card}
  have hmQ : MS Q := by
    rw [show Q = (S ×ˢ Set.univ) ∩ ⋃ T ∈ (Finset.univ : Finset (Finset (Fin (n - 1)))).filter (fun T => P T.card),
        ((⋂ i ∈ T, {p : (Fin d → ℝ) × (Fin (n - 1) → Fin d → ℝ) | dist (p.2 i) p.1 ≤ r}) ∩
         (⋂ i ∈ Finset.univ \ T, {p : (Fin d → ℝ) × (Fin (n - 1) → Fin d → ℝ) | r < dist (p.2 i) p.1})) by
      ext ⟨x, Y⟩; simp only [Q, mem_ofPred_eq, mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true, mem_iUnion,
        mem_filter, mem_iInter, Finset.mem_sdiff, mem_closedBall]
      refine and_congr_right fun _ => ⟨fun hP => ⟨Finset.univ.filter fun i => dist (Y i) x ≤ r, ⟨Finset.mem_univ _, hP⟩,
        fun i hi => (mem_filter.mp hi).2, fun i hi => lt_of_not_ge fun hle => hi.2 (mem_filter.mpr ⟨Finset.mem_univ _,
        hle⟩)⟩, fun ⟨T, hPT, hin, hout⟩ => ?_⟩
      have hEq : (Finset.univ.filter fun i => dist (Y i) x ≤ r) = T := by
        apply Finset.ext; intro i; rw [mem_filter]
        exact ⟨fun ⟨_, hd⟩ => by_contra fun hi => (hout i ⟨Finset.mem_univ _, hi⟩).not_ge hd, fun hi =>
          ⟨Finset.mem_univ _, hin i hi⟩⟩
      rw [hEq]; exact hPT.2]
    exact (hmS.prod MeasurableSet.univ).inter <| MeasurableSet.biUnion (countable_toSet _) fun T _ =>
      (MeasurableSet.biInter (countable_toSet _) fun i _ => measurableSet_le (((mPa i).comp measurable_snd).dist
      measurable_fst) mCn).inter (MeasurableSet.biInter (countable_toSet _) fun i _ =>
      measurableSet_lt mCn (((mPa i).comp measurable_snd).dist measurable_fst))
  have hpre : {X : Fin n → Fin d → ℝ | X u ∈ S ∧ P (linfDeg X r u)} = eqv ⁻¹' Q := by
    ext X; simp only [mem_ofPred_eq, Set.mem_preimage, Q, hdeg_eq X]
    exact and_congr_left fun _ => by change X u ∈ S ↔ X (eSwap 0) ∈ S; rw [he0]
  rw [hpre, hmp.measure_preimage hmQ.nullMeasurableSet, Measure.prod_apply hmQ]
  calc ∫⁻ x, (mPi fun _ : Fin (n - 1) => uM d) (Prod.mk x ⁻¹' Q) ∂uM d
      ≤ ∫⁻ x, S.indicator (fun _ => bound) x ∂uM d := by
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ S
        · rw [indicator_of_mem hx, show Prod.mk x ⁻¹' Q = {Y | P (Finset.univ.filter fun i =>
            Y i ∈ closedBall x r).card} by ext Y; simp [Q, hx]]
          exact hsec_le x hx
        · rw [indicator_of_notMem hx, show Prod.mk x ⁻¹' Q = ∅ by ext Y; simp [Q, hx], measure_empty]
    _ = uM d S * bound := by rw [lintegral_indicator hmS, setLIntegral_const, mul_comm]
private lemma cubeMeasure_deg_union_tail {n d : ℕ} (hn : 1 ≤ n) {S : Set (Fin d → ℝ)} (hmS : MeasurableSet S) (r : ℝ)
    (P : ℕ → Prop) {b : ℝ} (hsec : ∀ x ∈ S, (mPi fun _ : Fin (n - 1) => uM d) {Y : Fin (n - 1) → Fin d →
    ℝ | P (Fu.filter fun i => Y i ∈ cB x r).card} ≤ ofR b) : cM n d (⋃ u : Fin n, {X | X u ∈ S ∧ P (linfDeg X r u)}) ≤
    ofR ((n : ℝ) * b) := by
  refine (measure_iUnion_fintype_le _ _).trans <| (sum_le_sum fun u _ => (cubeMeasure_deg_tail_le hn u hmS r P (ofR b)
    hsec).trans (by simpa using mul_le_mul_left (prob_le_one (μ := uM d) (s := S)) _)).trans_eq ?_
  rw [sum_const, card_univ, cfin, nsmul_eq_mul, ← ofReal_natCast, ← ofReal_mul (nnn _)]
private lemma cubeMeasure_deg_union_upper {n d : ℕ} (hn : 1 ≤ n) {S : Set (Fin d → ℝ)} (hmS : MeasurableSet S) {r q δ :
    ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hle : ∀ x ∈ S, uM d (cB x r) ≤ ofR q) : cM n d (⋃ u :
    Fin n, {X | X u ∈ S ∧ (1 + δ) * (((n - 1 : ℕ) : ℝ) * q) ≤ (linfDeg X r u : ℝ)}) ≤ ofR ((n : ℝ) * exp (-(δ ^ 2 *
    (((n - 1 : ℕ) : ℝ) * q) / 6))) := cubeMeasure_deg_union_tail hn hmS r (fun k : ℕ => (1 + δ) * (((n - 1 : ℕ) : ℝ) *
    q) ≤ (k : ℝ)) fun x hx => pi_count_upper_le (uM d) (n - 1) measurableSet_closedBall tRn (tRl hq0 (hle x hx)) hq1 hδ0
    hδ1 (ofReal_toReal (measure_ne_top _ _)).symm
private lemma cubeMeasure_deg_union_lower {n d : ℕ} (hn : 1 ≤ n) {S : Set (Fin d → ℝ)} (hmS : MeasurableSet S) {r q δ :
    ℝ} (hq0 : 0 ≤ q) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hge : ∀ x ∈ S, ofR q ≤ uM d (cB x r)) : cM n d (⋃ u : Fin n,
    {X | X u ∈ S ∧ (linfDeg X r u : ℝ) ≤ (1 - δ) * (((n - 1 : ℕ) : ℝ) * q)}) ≤ ofR ((n : ℝ) * exp (-(δ ^ 2 *
    (((n - 1 : ℕ) : ℝ) * q) / 4))) := cubeMeasure_deg_union_tail hn hmS r (fun k : ℕ => (k : ℝ) ≤ (1 - δ) *
    (((n - 1 : ℕ) : ℝ) * q)) fun x hx => pi_count_lower_le (uM d) (n - 1) measurableSet_closedBall hq0 ((toReal_ofReal
    hq0) ▸ toReal_mono (measure_ne_top _ _) (hge x hx))
    (by simpa using toReal_mono ENNReal.one_ne_top (prob_le_one (μ := uM d) (s := cB x r))) hδ0 hδ1 (ofReal_toReal
    (measure_ne_top _ _)).symm
private lemma tendsto_nat_mul_exp_neg_zero {f : ℕ → ℝ} (hf : Tendsto (fun n : ℕ => f n / log (n : ℝ)) atTop atTop) {c :
    ℝ} (hc : 0 < c) : Tendsto (fun n : ℕ => (n : ℝ) * exp (-c * f n)) atTop (𝓝 0) := by
  refine squeeze_zero' (evfa fun n => by ps) ?_ (tendsto_inv_atTop_zero.comp nAt)
  filter_upwards [evge 2, hf.eventually_ge_atTop (2 / c)] with n hn hfn
  have hn1 : (1 : ℝ) < n := (by emc (by omega : 1 < n)); have hL : 0 < log (n : ℝ) := log_pos hn1
  have hcf : 2 * log (n : ℝ) ≤ c * f n := by
    have h2 := mml ((ldi hL).mp hfn) hc.le; rw [show c * (2 / c * log (n : ℝ)) = 2 * log (n : ℝ) by fs] at h2; ln
  calc (n : ℝ) * exp (-c * f n) ≤ (n : ℝ) * exp (-(2 * log (n : ℝ))) :=
        mml (eLe bl) (nnn n)
    _ = (n : ℝ) * ((n : ℝ) ^ 2)⁻¹ := by
        rw [exp_neg, show (2 : ℝ) * log (n : ℝ) = ((2 : ℕ) : ℝ) * log (n : ℝ) by nn,
          exp_nat_mul, exp_log (by linarith : (0 : ℝ) < n)]
    _ = (n : ℝ)⁻¹ := by have hne : (n : ℝ) ≠ 0 := bl; rw [sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
private lemma cubeMeasure_not_all_unitBox (n d : ℕ) :
    cM n d {X : Fin n → Fin d → ℝ | ∃ u : Fin n, X u ∉ unitBox d} = 0 := by
  have hm : MS (upi (fun _ : Fin n => unitBox d)) := MeasurableSet.univ_pi fun _ => measurableSet_unitBox d
  have hall : cM n d (upi (fun _ : Fin n => unitBox d)) = 1 := by
    rw [cubeMeasure, pi_pi]; exact Finset.prod_eq_one fun _ _ => unitCubeMeas_unitBox d
  have heq : {X : Fin n → Fin d → ℝ | ∃ u : Fin n, X u ∉ unitBox d} = (upi (fun _ : Fin n => unitBox d))ᶜ := by
    ext X; simp
  rw [heq, measure_compl hm (measure_ne_top _ _), measure_univ, hall, tsub_self]
private lemma cubeMeasure_avoid_box_eq {n d : ℕ} {S : Set (Fin d → ℝ)} (hmS : MeasurableSet S)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hS : uM d S = ofR p) :
    cM n d {X : Fin n → Fin d → ℝ | ∀ u : Fin n, X u ∉ S} = ofR ((1 - p) ^ n) := by
  have hmc : uM d Sᶜ = ofR (1 - p) := by
    rw [measure_compl hmS (measure_ne_top _ _), measure_univ, hS, of1, ← ofReal_sub _ hp0]
  rw [show {X : Fin n → Fin d → ℝ | ∀ u : Fin n, X u ∉ S} = upi (fun _ : Fin n => Sᶜ) by ext X; simp,
    cubeMeasure, pi_pi, prod_const, card_univ, cfin, hmc,
    ofReal_pow (sub_nonneg.mpr hp1)]
private lemma tendsto_sub_one_div_nat : Tendsto (fun n : ℕ => ((n - 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ => 1 - (1 : ℝ) / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop nAt)
  simp only [sub_zero] at h1; exact h1.congr' (by
    filter_upwards [evge 2] with n hn; have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr bo
    rw [Nat.cast_sub bo, Nat.cast_one]; fs)
private lemma tendsto_super_m1 {d : ℕ} {r : ℕ → ℝ} (hr_super : Tendsto (fun n : ℕ => (n : ℝ) * (r n) ^ d /
    log (n : ℝ)) atTop atTop) : Tendsto (fun n : ℕ => ((n - 1 : ℕ) : ℝ) * (r n) ^ d / log (n : ℝ)) atTop atTop :=
  (Tendsto.pos_mul_atTop zero_lt_one tendsto_sub_one_div_nat hr_super).congr' (by
    filter_upwards [evge 2] with n hn; have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr bo; fs)
private lemma abs_div_sub_one_le {v M ε' ε : ℝ} (hM : 0 < M) (hε : ε' ≤ ε)
    (hlo : (1 - ε') * M ≤ v) (hhi : v ≤ (1 + ε') * M) : |v / M - 1| ≤ ε := by
  rw [abs_sub_le_iff]; constructor
  · rw [sub_le_iff_le_add, dli hM]; nl
  · rw [sub_le_comm, ldi hM]; nl
private lemma cubeMeasure_union4_le {n d : ℕ} {A E1 E2 E3 : Set (Fin n → Fin d → ℝ)} {b1 b2 b3 : ℝ} (hb1 : 0 ≤
    b1) (hb2 : 0 ≤ b2) (hb3 : 0 ≤ b3) (hsub : A ⊆ {X | ∃ u : Fin n, X u ∉ unitBox d} ∪ E1 ∪ E2 ∪ E3) (h1 : cM n d E1 ≤
    ofR b1) (h2 : cM n d E2 ≤ ofR b2) (h3 : cM n d E3 ≤ ofR b3) : (cM n d A).toReal ≤ b1 + b2 + b3 := by
  refine tRl bl <| (measure_mono hsub).trans <| ((measure_union_le _ _).trans <| add_le_add_left ((measure_union_le _
    _).trans <| add_le_add_left (measure_union_le _ _) _) _).trans ?_
  rw [cubeMeasure_not_all_unitBox, zero_add]
  exact (add_le_add (add_le_add h1 h2) h3).trans_eq (by rw [← ofReal_add hb1 hb2, ← ofReal_add bl hb3])
private lemma appelRusso97_02_minDeg_conc {d : ℕ} (_hd : 1 ≤ d) {r : ℕ → ℝ} (hr_pos : ∀ᶠ n : ℕ in atTop,
    0 < r n) (hr_zero : Tendsto r atTop (𝓝 0)) (hr_super : Tendsto (fun n : ℕ => (n : ℝ) * (r n) ^ d /
    log (n : ℝ)) atTop atTop) {ε : ℝ} (hε : 0 < ε) : Tendsto (fun n : ℕ => ((cM n d) {X : Fin n → Fin d →
    ℝ | |(minDeg (lG X (r n)) : ℝ) / ((n : ℝ) * (r n) ^ d) - 1| ≤ ε}).toReal) atTop (𝓝 1) := by
  set ε' := min ε (1 / 2); have hε'0 : 0 < ε' := lt_min hε bnm
  have hε'12 : ε' ≤ 1 / 2 := min_le_right _ _; have hε'le : ε' ≤ ε := min_le_left _ _
  set η : ℝ := min (1 / 2) (ε' / (4 * ((d + 1 : ℕ) : ℝ)))
  have hη0 : 0 < η := lt_min bnm bp; have hη12 : η ≤ 1 / 2 := min_le_left _ _
  have hη_pow : (1 + η) * (1 + η) ^ d ≤ 1 + ε' / 2 := by
    have h1 : (1 + η) ^ (d + 1) ≤ exp (((d + 1 : ℕ) : ℝ) * η) := by
      rw [exp_nat_mul]; exact plp bl (by linarith [add_one_le_exp η]) (d + 1)
    have h3 : ((d + 1 : ℕ) : ℝ) * η ≤ ε' / 4 := by
      have hd1 : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := bp
      have hmul := mml (min_le_right (1 / 2) (ε' / (4 * ((d + 1 : ℕ) : ℝ)))) hd1.le
      rwa [show ((d + 1 : ℕ) : ℝ) * (ε' / (4 * ((d + 1 : ℕ) : ℝ))) = ε' / 4 by fs] at hmul
    have h2 := exp_le_quad_small bp (by linarith : ((d + 1 : ℕ) : ℝ) * η ≤ 1 / 3)
    rw [pow_succ'] at h1; have hnn : 0 ≤ ((d + 1 : ℕ) : ℝ) * η := bp
    nlinarith [sq_nonneg (((d + 1 : ℕ) : ℝ) * η)]
  have hsuper_m1 := tendsto_super_m1 hr_super
  have hnr_atTop : Tendsto (fun n : ℕ => (n : ℝ) * (r n) ^ d) atTop atTop := by
    have hL : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop := Real.tendsto_log_atTop.comp nAt
    exact (Tendsto.atTop_mul_atTop₀ hr_super hL).congr' (by
      filter_upwards [hL.eventually_gt_atTop 0] with n hLn; exact div_mul_cancel₀ _ hLn.ne')
  refine prob_tendsto_one_of_compl (fun n => cM n d) (fun n => mTG (r n) (fun G => |(minDeg G : ℝ) / ((n : ℝ) *
    (r n) ^ d) - 1| ≤ ε)) ?_
  let B (n : ℕ) : ℝ := (n : ℝ) * exp (-((ε' / 2) ^ 2 / 4) * (((n - 1 : ℕ) : ℝ) * (r n) ^ d)) +
    exp (-(η ^ d) * ((n : ℝ) * (r n) ^ d)) +
    (n : ℝ) * exp (-(η ^ 2 / 6) * (((n - 1 : ℕ) : ℝ) * (r n) ^ d))
  have hB0 : Tendsto B atTop (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ => exp (-(η ^ d) * ((n : ℝ) * (r n) ^ d))) atTop (𝓝 0) :=
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop (show 0 < η ^ d
          by ps) hnr_atTop))).congr
        fun n => by dsimp; rw [neg_mul]
    simpa [B] using ((tendsto_nat_mul_exp_neg_zero hsuper_m1 (show 0 < (ε' / 2) ^ 2 / 4 by ps)).add h2).add
      (tendsto_nat_mul_exp_neg_zero hsuper_m1 (show 0 < η ^ 2 / 6 by ps))
  refine squeeze_zero' (evfa fun _ => tRn) ?_ hB0
  filter_upwards [evge 2, hr_pos, hr_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by nn)),
    tendsto_sub_one_div_nat.eventually (lt_mem_nhds (show 1 - ε' / 2 < 1 by ln))] with n hn hr0 hr14 hrat
  have hn0 : (0 : ℝ) < n := (by emc (by omega : 0 < n)); have hnrd : 0 < (n : ℝ) * (r n) ^ d := bp
  let Sc : Set (Fin d → ℝ) := upi fun _ : Fin d => Icc (0 : ℝ) (η * r n)
  have hmSc : MS Sc := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hSc_vol : uM d Sc = ofR ((η * r n) ^ d) := by
    simpa [Sc] using unitCubeMeas_pi_Icc (d := d) (a := 0) (b := η * r n) le_rfl bp bnl
  let Ebox : Set (Fin n → Fin d → ℝ) := {X | ∃ u : Fin n, X u ∉ unitBox d}
  let Elo : Set (Fin n → Fin d → ℝ) := ⋃ u : Fin n, {X | X u ∈ unitBox d ∧
    (linfDeg X (r n) u : ℝ) ≤ (1 - ε' / 2) * (((n - 1 : ℕ) : ℝ) * (r n) ^ d)}
  let EnoC : Set (Fin n → Fin d → ℝ) := {X | ∀ u : Fin n, X u ∉ Sc}
  let EhiC : Set (Fin n → Fin d → ℝ) := ⋃ u : Fin n, {X | X u ∈ Sc ∧
    (1 + η) * (((n - 1 : ℕ) : ℝ) * ((1 + η) * r n) ^ d) ≤ (linfDeg X (r n) u : ℝ)}
  have hsub : {X : Fin n → Fin d → ℝ | |(minDeg (lG X (r n)) : ℝ) / ((n : ℝ) * (r n) ^ d) - 1| ≤ ε}ᶜ ⊆
      Ebox ∪ Elo ∪ EnoC ∪ EhiC := by
    intro X hX; by_contra hnot; simp only [Set.mem_union, not_or] at hnot; obtain ⟨⟨⟨hnb, hnlo⟩, hnnoC⟩, hnhiC⟩ := hnot
    have hall_box : ∀ u : Fin n, X u ∈ unitBox d := by by_contra h; push Not at h; exact hnb h
    have hdeg_lo : ∀ u : Fin n, (1 - ε') * ((n : ℝ) * (r n) ^ d) ≤ (linfDeg X (r n) u : ℝ) := fun u => by
      have hgt : (1 - ε' / 2) * (((n - 1 : ℕ) : ℝ) * (r n) ^ d) < (linfDeg X (r n) u : ℝ) := by
        by_contra hle; push Not at hle; exact hnlo (mem_iUnion.mpr ⟨u, hall_box u, hle⟩)
      have hstep : (1 - ε') * (n : ℝ) ≤ (1 - ε' / 2) * ((n - 1 : ℕ) : ℝ) :=
        (by nlinarith [sq_nonneg ε'] : (1 - ε') * (n : ℝ) ≤ (1 - ε' / 2) * ((1 - ε' / 2) * (n : ℝ))).trans (mml
        ((lt_div_iff₀ hn0).mp hrat).le bl)
      linarith [mmr hstep (pow_nonneg hr0.le d)]
    obtain ⟨u₀, hu₀C⟩ : ∃ u₀ : Fin n, X u₀ ∈ Sc := by by_contra h; push Not at h; exact hnnoC h
    have hdeg_hi : (linfDeg X (r n) u₀ : ℝ) ≤ (1 + ε') * ((n : ℝ) * (r n) ^ d) := by
      have hlt : (linfDeg X (r n) u₀ : ℝ) < (1 + η) * (((n - 1 : ℕ) : ℝ) * ((1 + η) * r n) ^ d) := by
        by_contra hge; push Not at hge; exact hnhiC (mem_iUnion.mpr ⟨u₀, hu₀C, hge⟩)
      have hnm1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by emc Nat.sub_le n 1
      have hbd : (1 + η) * (((n - 1 : ℕ) : ℝ) * ((1 + η) * r n) ^ d) ≤ (1 + ε') * ((n : ℝ) * (r n) ^ d) := by
        rw [mul_pow]; calc _ = ((1 + η) * (1 + η) ^ d) * (((n - 1 : ℕ) : ℝ) * (r n) ^ d) := br
          _ ≤ (1 + ε' / 2) * ((n : ℝ) * (r n) ^ d) := by gcongr
          _ ≤ _ := bnl
      ln
    have hpos : 0 < n := bo; have hmin_ge : (1 - ε') * ((n : ℝ) * (r n) ^ d) ≤ (minDeg (lG X (r n)) : ℝ) := by
      simp only [minDeg, hpos, ↓reduceDIte]
      obtain ⟨u, _, hu⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hpos⟩⟩) (linfDeg X (r n))
      rw [hu]; exact hdeg_lo u
    have hmin_le : (minDeg (lG X (r n)) : ℝ) ≤ (1 + ε') * ((n : ℝ) * (r n) ^ d) := by
      simp only [minDeg, hpos, ↓reduceDIte]
      exact le_trans (by emc Finset.inf'_le (f := linfDeg X (r n)) (fMu u₀)) hdeg_hi
    exact hX (abs_div_sub_one_le hnrd hε'le hmin_ge hmin_le)
  have hElo : cM n d Elo ≤ ofR ((n : ℝ) * exp (-((ε' / 2) ^ 2 / 4) * (((n - 1 : ℕ) : ℝ) * (r n) ^ d))) := by
    simpa [show ((ε' / 2) ^ 2 * (((n - 1 : ℕ) : ℝ) * (r n) ^ d) / 4) = ((ε' / 2) ^ 2 / 4) * (((n - 1 : ℕ) : ℝ) *
      (r n) ^ d) by ring] using cubeMeasure_deg_union_lower (n := n) bo (measurableSet_unitBox d) (r := r n) (q :=
      (r n) ^ d) (δ := ε' / 2) bp bp bl fun x hx => (unitCubeMeas_closedBall_bounds hx hr0.le bl).1
  have hEnoC : cM n d EnoC ≤ ofR (exp (-(η ^ d) * ((n : ℝ) * (r n) ^ d))) := by
    rw [cubeMeasure_avoid_box_eq hmSc bp (pow_le_one₀ bp bnl) hSc_vol]
    refine ofL <| (one_sub_pow_le_exp bp (pow_le_one₀ bp bnl) n).trans ?_
    exact eLe
      (by rw [mul_pow]; linarith [show -((n : ℝ) * (η ^ d * (r n) ^ d)) = -(η ^ d) * ((n : ℝ) * (r n) ^ d) by ring])
  have hEhiC : cM n d EhiC ≤ ofR ((n : ℝ) * exp (-(η ^ 2 / 6) * (((n - 1 : ℕ) : ℝ) * (r n) ^ d))) :=
    (cubeMeasure_deg_union_upper bo hmSc bp (pow_le_one₀ bp bnl) hη0.le bl fun x hx =>
      unitCubeMeas_closedBall_corner_le hr0.le hη0.le fun i => hx i (sMu i)).trans <|
    ofL <| mml (eLe (by
      have : (r n) ^ d ≤ ((1 + η) * r n) ^ d := plp hr0.le bnl d
      have : 0 ≤ η ^ 2 / 6 * ((n - 1 : ℕ) : ℝ) := bp; nl)) (nnn n)
  exact cubeMeasure_union4_le bp bp bp hsub hElo hEnoC hEhiC
private lemma appelRusso97_02_maxDeg_conc {d : ℕ} (_hd : 1 ≤ d) {r : ℕ → ℝ} (hr_pos : ∀ᶠ n : ℕ in atTop,
    0 < r n) (hr_zero : Tendsto r atTop (𝓝 0)) (hr_super : Tendsto (fun n : ℕ => (n : ℝ) * (r n) ^ d /
    log (n : ℝ)) atTop atTop) {ε : ℝ} (hε : 0 < ε) : Tendsto (fun n : ℕ => ((cM n d) {X : Fin n → Fin d →
    ℝ | |(maxDeg (lG X (r n)) : ℝ) / ((n : ℝ) * (2 * r n) ^ d) - 1| ≤ ε}).toReal) atTop (𝓝 1) := by
  set ε' := min ε (1 / 2); have hε'0 : 0 < ε' := lt_min hε bnm
  have hε'12 : ε' ≤ 1 / 2 := min_le_right _ _; have hε'le : ε' ≤ ε := min_le_left _ _
  have hsuper_m1 := tendsto_super_m1 hr_super
  refine prob_tendsto_one_of_compl (fun n => cM n d) (fun n => mTG (r n) (fun G => |(maxDeg G : ℝ) / ((n : ℝ) * (2 *
    r n) ^ d) - 1| ≤ ε)) ?_
  let B (n : ℕ) : ℝ := (n : ℝ) * exp (-(ε' ^ 2 / 6) * (((n - 1 : ℕ) : ℝ) * (r n) ^ d)) +
    exp (-((1 / 2 : ℝ) ^ d) * (n : ℝ)) +
    (n : ℝ) * exp (-((ε' / 2) ^ 2 / 4) * (((n - 1 : ℕ) : ℝ) * (r n) ^ d))
  have hB0 : Tendsto B atTop (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ => exp (-((1 / 2 : ℝ) ^ d) * (n : ℝ))) atTop (𝓝 0) :=
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (Tendsto.const_mul_atTop (show 0 < (1 / 2 : ℝ) ^ d by ps) nAt))).congr fun n => by dsimp; rw [neg_mul]
    simpa [B] using ((tendsto_nat_mul_exp_neg_zero hsuper_m1 (show 0 < ε' ^ 2 / 6 by ps)).add h2).add
      (tendsto_nat_mul_exp_neg_zero hsuper_m1 (show 0 < (ε' / 2) ^ 2 / 4 by ps))
  refine squeeze_zero' (evfa fun _ => tRn) ?_ hB0
  filter_upwards [evge 2, hr_pos, hr_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by nn)),
    tendsto_sub_one_div_nat.eventually (lt_mem_nhds (show 1 - ε' / 2 < 1 by ln))] with n hn hr0 hr14 hrat
  have hn0 : (0 : ℝ) < n := (by emc (by omega : 0 < n)); have hn2rd : 0 < (n : ℝ) * (2 * r n) ^ d := bp
  let Si : Set (Fin d → ℝ) := upi fun _ : Fin d => Icc (r n) (1 - r n)
  have hmSi : MS Si := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hSi_vol : uM d Si = ofR ((1 - 2 * r n) ^ d) := by
    simpa [Si, show 1 - r n - r n = 1 - 2 * r n by ring] using unitCubeMeas_pi_Icc (d := d) (a := r n) (b :=
      1 - r n) hr0.le bl bl
  let Ebox : Set (Fin n → Fin d → ℝ) := {X | ∃ u : Fin n, X u ∉ unitBox d}
  let Ehi : Set (Fin n → Fin d → ℝ) := ⋃ u : Fin n, {X | X u ∈ unitBox d ∧
    (1 + ε') * (((n - 1 : ℕ) : ℝ) * (2 * r n) ^ d) ≤ (linfDeg X (r n) u : ℝ)}
  let EnoI : Set (Fin n → Fin d → ℝ) := {X | ∀ u : Fin n, X u ∉ Si}
  let EloI : Set (Fin n → Fin d → ℝ) := ⋃ u : Fin n, {X | X u ∈ Si ∧
    (linfDeg X (r n) u : ℝ) ≤ (1 - ε' / 2) * (((n - 1 : ℕ) : ℝ) * (2 * r n) ^ d)}
  have hsub : {X : Fin n → Fin d → ℝ | |(maxDeg (lG X (r n)) : ℝ) / ((n : ℝ) * (2 * r n) ^ d) - 1| ≤ ε}ᶜ ⊆
      Ebox ∪ Ehi ∪ EnoI ∪ EloI := by
    intro X hX; by_contra hnot; simp only [Set.mem_union, not_or] at hnot; obtain ⟨⟨⟨hnb, hnhi⟩, hnnoI⟩, hnloI⟩ := hnot
    have hall_box : ∀ u : Fin n, X u ∈ unitBox d := by by_contra h; push Not at h; exact hnb h
    have hdeg_hi : ∀ u : Fin n, (linfDeg X (r n) u : ℝ) ≤ (1 + ε') * ((n : ℝ) * (2 * r n) ^ d) := fun u => by
      have hlt : (linfDeg X (r n) u : ℝ) < (1 + ε') * (((n - 1 : ℕ) : ℝ) * (2 * r n) ^ d) := by
        by_contra hge; push Not at hge; exact hnhi (mem_iUnion.mpr ⟨u, hall_box u, hge⟩)
      have hnm1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by emc Nat.sub_le n 1
      have : (1 + ε') * (((n - 1 : ℕ) : ℝ) * (2 * r n) ^ d) ≤ (1 + ε') * ((n : ℝ) * (2 * r n) ^ d) := (by gcongr); ln
    obtain ⟨u₀, hu₀I⟩ : ∃ u₀ : Fin n, X u₀ ∈ Si := by by_contra h; push Not at h; exact hnnoI h
    have hdeg_lo : (1 - ε') * ((n : ℝ) * (2 * r n) ^ d) ≤ (linfDeg X (r n) u₀ : ℝ) := by
      have hgt : (1 - ε' / 2) * (((n - 1 : ℕ) : ℝ) * (2 * r n) ^ d) < (linfDeg X (r n) u₀ : ℝ) := by
        by_contra hle; push Not at hle; exact hnloI (mem_iUnion.mpr ⟨u₀, hu₀I, hle⟩)
      have hstep : (1 - ε') * (n : ℝ) ≤ (1 - ε' / 2) * ((n - 1 : ℕ) : ℝ) :=
        (by nlinarith [sq_nonneg ε'] : (1 - ε') * (n : ℝ) ≤ (1 - ε' / 2) * ((1 - ε' / 2) * (n : ℝ))).trans (mml
        ((lt_div_iff₀ hn0).mp hrat).le bl)
      linarith [mmr hstep (pow_nonneg (by positivity : 0 ≤ 2 * r n) d)]
    have hmax_le : (maxDeg (lG X (r n)) : ℝ) ≤ (1 + ε') * ((n : ℝ) * (2 * r n) ^ d) := by
      obtain ⟨u, _, hu⟩ := Finset.exists_mem_eq_sup Fu (⟨⟨0, by omega⟩, fMu _⟩) (linfDeg X (r n))
      unfold maxDeg; rw [hu]; exact hdeg_hi u
    have hmax_ge : (1 - ε') * ((n : ℝ) * (2 * r n) ^ d) ≤ (maxDeg (lG X (r n)) : ℝ) := hdeg_lo.trans
      (by emc le_sup (f := linfDeg X (r n)) (fMu u₀))
    exact hX (abs_div_sub_one_le hn2rd hε'le hmax_ge hmax_le)
  have hr_le_2r : (r n) ^ d ≤ (2 * r n) ^ d := plp hr0.le bl d
  have hEhi : cM n d Ehi ≤ ofR ((n : ℝ) * exp (-(ε' ^ 2 / 6) * (((n - 1 : ℕ) : ℝ) * (r n) ^ d))) :=
    (cubeMeasure_deg_union_upper bo (measurableSet_unitBox d) bp (pow_le_one₀ bp bl) hε'0.le bl fun x hx =>
    (unitCubeMeas_closedBall_bounds hx hr0.le bl).2).trans <| ofL <| mml (eLe
    (by have : 0 ≤ ε' ^ 2 / 6 * ((n - 1 : ℕ) : ℝ) := bp; nl)) (nnn n)
  have hEnoI : cM n d EnoI ≤ ofR (exp (-((1 / 2 : ℝ) ^ d) * (n : ℝ))) := by
    have h12r0 : 0 ≤ 1 - 2 * r n := bl
    rw [cubeMeasure_avoid_box_eq hmSi (pow_nonneg h12r0 d) (pow_le_one₀ h12r0 bl) hSi_vol]
    exact ofL <| (one_sub_pow_le_exp (pow_nonneg h12r0 d) (pow_le_one₀ h12r0 bl) n).trans <| eLe
      (by nlinarith [plp (by norm_num : (0 : ℝ) ≤ 1 / 2) (by linarith : 1 / 2 ≤ 1 - 2 * r n) d])
  have hEloI : cM n d EloI ≤ ofR ((n : ℝ) * exp (-((ε' / 2) ^ 2 / 4) * (((n - 1 : ℕ) : ℝ) * (r n) ^ d))) :=
    (cubeMeasure_deg_union_lower bo hmSi bp bp bl fun x hx => (unitCubeMeas_closedBall_interior_eq hr0.le fun i =>
    hx i (sMu i)).ge).trans <| ofL <| mml (eLe (by have : 0 ≤ (ε' / 2) ^ 2 / 4 * ((n - 1 : ℕ) : ℝ) := bp; nl)) (nnn n)
  exact cubeMeasure_union4_le bp bp bp hsub hEhi hEnoI hEloI
/-- **Appel–Russo '97/'02 `ℓ_∞` Minimum and Maximum Degree Concentration** in `[0, 1]^d` (`d ≥ 1`): whenever `r_n → 0`
and `n r_n^d / log n → ∞`, `δ_n / (n r_n^d) → 1` and `Δ_n / (n (2 r_n)^d) → 1` in probability under `cubeMeasure n d`.
-/
theorem appelRusso97_02_linf_degree_concentration {d : ℕ} (hd : 1 ≤ d) {r : ℕ → ℝ} (hr_pos : ∀ᶠ n : ℕ in atTop,
    0 < r n) (hr_zero : Tendsto r atTop (𝓝 0)) (hr_super : Tendsto (fun n : ℕ => (n : ℝ) * (r n) ^ d /
    log (n : ℝ)) atTop atTop) {ε : ℝ} (hε : 0 < ε) : Tendsto (fun n : ℕ => ((cM n d) {X : Fin n → Fin d →
    ℝ | |(minDeg (lG X (r n)) : ℝ) / ((n : ℝ) * (r n) ^ d) - 1| ≤ ε}).toReal) atTop (𝓝 1) ∧ Tendsto (fun n : ℕ =>
    ((cM n d) {X : Fin n → Fin d → ℝ | |(maxDeg (lG X (r n)) : ℝ) / ((n : ℝ) * (2 * r n) ^ d) - 1| ≤ ε}).toReal) atTop
    (𝓝 1) := ⟨appelRusso97_02_minDeg_conc hd hr_pos hr_zero hr_super hε, appelRusso97_02_maxDeg_conc hd hr_pos hr_zero
    hr_super hε⟩
private lemma cubeMeasure_iso_prob {n d : ℕ} (hn : 1 ≤ n) (u : Fin n) {r : ℝ} (hr0 : 0 ≤ r) (hr12 : r ≤ 1 / 2) :
    let Si : Set (Fin d → ℝ) := upi fun _ : Fin d => Icc r (1 - r)
    cM n d {X : Fin n → Fin d → ℝ | X u ∈ Si ∧ ∀ v : Fin n, v ≠ u → r < dist (X u) (X v)} =
      ofR ((1 - 2 * r) ^ d * (1 - (2 * r) ^ d) ^ (n - 1)) := by
  intro Si; have hmSi : MS Si := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hSi_vol : uM d Si = ofR ((1 - 2 * r) ^ d) := by
    simpa [Si, show 1 - r - r = 1 - 2 * r by ring] using unitCubeMeas_pi_Icc (d := d) hr0 (by linarith : r ≤ 1 - r)
      (by linarith : 1 - r ≤ 1)
  let eSwap := cubeSwap hn u; have he0 := cubeSwap_zero hn u
  let eqv := cubeSwapEquiv (d := d) hn u; have hmp := cubeSwapEquiv_mp (d := d) hn u
  let Q : Set ((Fin d → ℝ) × (Fin (n - 1) → Fin d → ℝ)) := {p | p.1 ∈ Si ∧ ∀ i : Fin (n - 1), p.2 i ∉ cB p.1 r}
  have hmQ : MS Q := by
    rw [show Q = (Si ×ˢ Set.univ) ∩ ⋂ i : Fin (n - 1), {p : (Fin d → ℝ) × (Fin (n - 1) → Fin d → ℝ) | r <
        dist (p.2 i) p.1} by
      ext ⟨x, Y⟩; simp [Q, mem_closedBall]]
    exact (hmSi.prod MeasurableSet.univ).inter (MeasurableSet.iInter fun i =>
      measurableSet_lt mCn (((mPa i).comp measurable_snd).dist measurable_fst))
  have hpre : {X : Fin n → Fin d → ℝ | X u ∈ Si ∧ ∀ v : Fin n, v ≠ u → r < dist (X u) (X v)} = eqv ⁻¹' Q := by
    ext X; simp only [mem_ofPred_eq, Set.mem_preimage, Q, mem_closedBall, not_le]
    refine and_congr (by change X u ∈ Si ↔ X (eSwap 0) ∈ Si; rw [he0]) ⟨fun h i => ?_, fun h v hvu => ?_⟩
    · change r < dist (X (eSwap i.succ)) (X (eSwap 0)); rw [he0, dist_comm]
      exact h _ (by rw [← he0]; exact fun heq => Fin.succ_ne_zero i (eSwap.injective heq))
    · obtain ⟨i, hi⟩ := Fin.exists_succ_eq.mpr (show eSwap.symm v ≠ 0 from fun heq =>
        hvu (by rw [← he0, ← heq, Equiv.apply_symm_apply]))
      have h1 := h i; change r < dist (X (eSwap i.succ)) (X (eSwap 0)) at h1
      rw [he0, hi, Equiv.apply_symm_apply, dist_comm] at h1; exact h1
  rw [hpre, hmp.measure_preimage hmQ.nullMeasurableSet, Measure.prod_apply hmQ]
  have hsec : ∀ x, (mPi fun _ : Fin (n - 1) => uM d) (Prod.mk x ⁻¹' Q) =
      Si.indicator (fun _ => ofR ((1 - (2 * r) ^ d) ^ (n - 1))) x := fun x => by
    by_cases hx : x ∈ Si
    · rw [indicator_of_mem hx, show Prod.mk x ⁻¹' Q = upi (fun _ : Fin (n - 1) => (closedBall x r)ᶜ) by
        ext Y; simp [Q, hx], pi_pi, prod_const, card_univ, cfin,
        measure_compl measurableSet_closedBall (measure_ne_top _ _), measure_univ,
        unitCubeMeas_closedBall_interior_eq hr0 (fun i => hx i (Set.mem_univ i)),
        of1, ← ofReal_sub _ bp,
        ofReal_pow (sub_nonneg.mpr (pow_le_one₀ bp bl))]
    · rw [indicator_of_notMem hx, show Prod.mk x ⁻¹' Q = ∅ by ext Y; simp [Q, hx], measure_empty]
  simp_rw [hsec]; rw [lintegral_indicator hmSi, setLIntegral_const, hSi_vol,
    ← ofReal_mul (pow_nonneg (sub_nonneg.mpr (pow_le_one₀ bp bl)) _), mul_comm]
private lemma unitCubeMeas_ball_union_ge_half {d : ℕ} (hd : 1 ≤ d) {x y : Fin d → ℝ} {r : ℝ} (hr0 : 0 < r) (_hr12 : r ≤
    1 / 2) (hx : ∀ i : Fin d, x i ∈ Icc r (1 - r)) (hy : ∀ i : Fin d, y i ∈ Icc r (1 - r)) (hdist : r <
    dist x y) : ofR ((3 / 2 : ℝ) * (2 * r) ^ d) ≤ uM d (cB x r ∪ cB y r) := by
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin d, r < |x i₀ - y i₀| := by
    by_contra h; push Not at h; exact hdist.not_ge ((dist_pi_le_iff hr0.le).mpr fun i => by rw [rde]; exact h i)
  have hinter : uM d (cB x r ∩ cB y r) ≤ ofR ((1 / 2 : ℝ) * (2 * r) ^ d) := by
    have hpi : cB x r ∩ cB y r =
        upi (fun i : Fin d => Icc (max (x i - r) (y i - r)) (min (x i + r) (y i + r))) := by
      ext z; simp only [mem_inter_iff, mem_closedBall, dist_pi_le_iff hr0.le, rde, abs_sub_le_iff, Set.mem_pi,
        Set.mem_univ, true_implies, Set.mem_Icc, max_le_iff, le_min_iff]
      exact ⟨fun ⟨h1, h2⟩ i => ⟨⟨by linarith [(h1 i).2], by linarith [(h2 i).2]⟩,
        ⟨by linarith [(h1 i).1], by linarith [(h2 i).1]⟩⟩, fun h => ⟨fun i => ⟨by linarith [(h i).2.1], by
        linarith [(h i).1.1]⟩, fun i => ⟨by linarith [(h i).2.2], by linarith [(h i).1.2]⟩⟩⟩
    rw [hpi, unitCubeMeas, pi_pi]; have hcoord : ∀ i : Fin d, ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1))
        (Icc (max (x i - r) (y i - r)) (min (x i + r) (y i + r))) ≤ ofR (if i = i₀ then r else 2 * r) := fun i => by
      refine (Measure.restrict_apply_le _ _).trans ?_; rw [volume_Icc]; refine ofReal_le_ofReal ?_; split_ifs with hi
      · subst hi; rcases le_or_gt (x i) (y i) with hxy | hyx
        · rw [abs_sub_comm, abs_of_nonneg bl] at hi₀
          linarith [min_le_left (x i + r) (y i + r), le_max_right (x i - r) (y i - r)]
        · rw [abs_of_nonneg bl] at hi₀; linarith [min_le_right (x i + r) (y i + r), le_max_left (x i - r) (y i - r)]
      · linarith [min_le_left (x i + r) (y i + r), le_max_left (x i - r) (y i - r)]
    calc ∏ i : Fin d, _ ≤ ∏ i : Fin d, ofR (if i = i₀ then r else 2 * r) := Finset.prod_le_prod fun i _ => hcoord i
      _ = ofR (∏ i : Fin d, if i = i₀ then r else 2 * r) :=
          (ENNReal.ofReal_prod_of_nonneg fun i _ => by split_ifs <;> positivity).symm
      _ = ofR ((1 / 2 : ℝ) * (2 * r) ^ d) := by
          congr 1; have hrest : ∀ i ∈ Fu.erase i₀, (if i = i₀ then r else 2 * r) = 2 * r := fun i hi =>
            by simp [(mem_erase.mp hi).1]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
            show (if i₀ = i₀ then r else 2 * r) = r by simp, prod_congr rfl hrest, prod_const,
            card_erase_of_mem (Finset.mem_univ i₀), card_univ, cfin,
            show (2 * r) ^ d = (2 * r) * (2 * r) ^ (d - 1) by rw [← pow_succ']; congr 1; omega]; ring
  have hun : uM d (cB x r ∪ cB y r) +
      uM d (cB x r ∩ cB y r) =
      ofR ((2 * r) ^ d) + ofR ((2 * r) ^ d) := by
    rw [measure_union_add_inter _ measurableSet_closedBall, unitCubeMeas_closedBall_interior_eq hr0.le hx,
      unitCubeMeas_closedBall_interior_eq hr0.le hy]
  have htr := congrArg ENNReal.toReal hun
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_add ofReal_ne_top ofReal_ne_top,
    toReal_ofReal bp] at htr
  rw [← ofReal_toReal (measure_ne_top (unitCubeMeas d) _)]; exact ofL (by linarith [toReal_le_of_le_ofReal bp hinter])
private lemma cubeMeasure_two_iso_prob_le {n d : ℕ} (hd : 1 ≤ d) (_hn : 2 ≤ n) {u v : Fin n} (huv : u ≠ v)
    {r : ℝ} (hr0 : 0 < r) (hr14 : r ≤ 1 / 4) (h2p : 2 * (2 * r) ^ d ≤ 1) :
    let Si : Set (Fin d → ℝ) := upi fun _ : Fin d => Icc r (1 - r)
    cM n d {X : Fin n → Fin d → ℝ | (X u ∈ Si ∧ ∀ w : Fin n, w ≠ u → r < dist (X u) (X w)) ∧
        (X v ∈ Si ∧ ∀ w : Fin n, w ≠ v → r < dist (X v) (X w))} ≤
      ofR ((1 - 2 * r) ^ (2 * d) * (1 - 2 * (2 * r) ^ d) ^ (n - 2) +
        (2 : ℝ) ^ d * (2 * r) ^ d * (1 - (3 / 2 : ℝ) * (2 * r) ^ d) ^ (n - 2)) := by
  intro Si; set p := (2 * r) ^ d; have hp0 : 0 ≤ p := bp
  have hmSi : MS Si := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hSi_vol : uM d Si = ofR ((1 - 2 * r) ^ d) := by
    simpa [Si, show 1 - r - r = 1 - 2 * r by ring] using unitCubeMeas_pi_Icc (d := d) hr0.le (by linarith : r ≤ 1 - r)
      (by linarith : 1 - r ≤ 1)
  let S2 : Finset (Fin n) := {u, v}; have hS2c : S2.card = 2 := Finset.card_pair huv
  let e2 : Fin 2 ≃ S2 := Equiv.ofBijective (fun i => if i = 0 then ⟨u, by simp [S2]⟩ else ⟨v, by simp [S2]⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j h => by fin_cases i <;> fin_cases j <;> simp_all, by
      simp [hS2c]⟩)
  let eRest : Fin (n - 2) ≃ (Fu \ S2 : Finset (Fin n)) := (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe, card_sdiff_of_subset (Finset.subset_univ _), card_univ, cfin, hS2c])).symm
  let eAll : Fin 2 ⊕ Fin (n - 2) ≃ Fin n :=
    (Equiv.sumCongr e2 (eRest.trans (Equiv.subtypeEquivRight fun x =>
      by simp))).trans (Equiv.Set.sumCompl (S2 : Set (Fin n)))
  let eqv := (MeasurableEquiv.piCongrLeft (fun _ : Fin n => Fin d → ℝ) eAll).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin (n - 2) => Fin d → ℝ))
  have hmp : MeasurePreserving eqv (cM n d) ((mPi fun _ : Fin 2 => uM d).prod (mPi fun _ : Fin (n - 2) => uM d)) :=
    (MeasureTheory.measurePreserving_sumPiEquivProdPi _).comp (MeasureTheory.measurePreserving_piCongrLeft _ eAll).symm
  let Q : Set ((Fin 2 → Fin d → ℝ) × (Fin (n - 2) → Fin d → ℝ)) :=
    {q | q.1 0 ∈ Si ∧ q.1 1 ∈ Si ∧ r < dist (q.1 0) (q.1 1) ∧ ∀ i : Fin (n - 2), q.2 i ∉ cB (q.1 0) r ∪ cB (q.1 1) r}
  have hmQ : MS Q := by
    let f0 : (Fin 2 → Fin d → ℝ) × (Fin (n - 2) → Fin d → ℝ) → Fin d → ℝ := fun q => q.1 0
    let f1 : (Fin 2 → Fin d → ℝ) × (Fin (n - 2) → Fin d → ℝ) → Fin d → ℝ := fun q => q.1 1
    have hf0 : Measurable f0 := (mPa 0).comp measurable_fst; have hf1 : Measurable f1 := (mPa 1).comp measurable_fst
    rw [show Q = ({q | f0 q ∈ Si} ∩ {q | f1 q ∈ Si} ∩ {q | r < dist (f0 q) (f1 q)}) ∩
        ⋂ i : Fin (n - 2), ({q | r < dist (q.2 i) (f0 q)} ∩ {q | r < dist (q.2 i) (f1 q)}) by
          ext ⟨Y, Z⟩; simp [Q, f0, f1, mem_closedBall, and_assoc]]
    exact (((hmSi.preimage hf0).inter (hmSi.preimage hf1)).inter (measurableSet_lt mCn (hf0.dist hf1))).inter
      (MeasurableSet.iInter fun i => let fi := (mPa i).comp measurable_snd
        (measurableSet_lt mCn (fi.dist hf0)).inter (measurableSet_lt mCn (fi.dist hf1)))
  have hsub : {X : Fin n → Fin d → ℝ | (X u ∈ Si ∧ ∀ w : Fin n, w ≠ u → r < dist (X u) (X w)) ∧
        (X v ∈ Si ∧ ∀ w : Fin n, w ≠ v → r < dist (X v) (X w))} ⊆ eqv ⁻¹' Q := by
    rintro X ⟨⟨huSi, huI⟩, ⟨hvSi, hvI⟩⟩; have h0 : (eqv X).1 0 = X u := rfl; have h1 : (eqv X).1 1 = X v := rfl
    refine ⟨h0 ▸ huSi, h1 ▸ hvSi, h0 ▸ h1 ▸ huI v huv.symm, fun i hmem => ?_⟩
    have hwi : (eqv X).2 i = X (eAll (Sum.inr i)) := rfl
    have hneS : eAll (Sum.inr i) ∉ S2 := (Finset.mem_sdiff.mp (eRest i).2).2; rcases hmem with hbu | hbv
    · rw [hwi, h0, mem_closedBall, dist_comm] at hbu; exact (huI _ fun h => hneS (by simp [S2, h])).not_ge hbu
    · rw [hwi, h1, mem_closedBall, dist_comm] at hbv; exact (hvI _ fun h => hneS (by simp [S2, h])).not_ge hbv
  refine (measure_mono hsub).trans ?_; rw [hmp.measure_preimage hmQ.nullMeasurableSet, Measure.prod_apply hmQ]
  let Efar : Set (Fin 2 → Fin d → ℝ) := {Y | Y 0 ∈ Si ∧ Y 1 ∈ Si ∧ 2 * r < dist (Y 0) (Y 1)}
  let Emid : Set (Fin 2 → Fin d → ℝ) := {Y | Y 0 ∈ Si ∧ Y 1 ∈ Si ∧ r < dist (Y 0) (Y 1) ∧ dist (Y 0) (Y 1) ≤ 2 * r}
  have hm01 : MS ({Y : Fin 2 → Fin d → ℝ | Y 0 ∈ Si} ∩ {Y | Y 1 ∈ Si}) := (hmSi.preimage (mPa 0)).inter (hmSi.preimage
    (mPa 1))
  have hmd01 : Measurable fun Y : Fin 2 → Fin d → ℝ => dist (Y 0) (Y 1) := (mPa 0).dist (mPa 1)
  have hmEfar : MS Efar :=
    by convert hm01.inter (measurableSet_lt (f := fun _ => 2 * r) mCn hmd01) using 1; ext Y; simp [Efar, and_assoc]
  have hmEmid : MS Emid :=
    by convert (hm01.inter (measurableSet_lt (f := fun _ => r) mCn hmd01)).inter (measurableSet_le hmd01 (g := fun _ =>
        2 * r) mCn) using 1; ext Y; simp [Emid, and_assoc]
  have hsec : ∀ Y : Fin 2 → Fin d → ℝ, (mPi fun _ : Fin (n - 2) => uM d) (Prod.mk Y ⁻¹' Q) ≤
      Efar.indicator (fun _ => ofR ((1 - 2 * p) ^ (n - 2))) Y +
      Emid.indicator (fun _ => ofR ((1 - (3 / 2 : ℝ) * p) ^ (n - 2))) Y := fun Y => by
    by_cases hY : Y 0 ∈ Si ∧ Y 1 ∈ Si ∧ r < dist (Y 0) (Y 1)
    · rw [show Prod.mk Y ⁻¹' Q = upi (fun _ : Fin (n - 2) => (closedBall (Y 0) r ∪ closedBall (Y 1) r)ᶜ)
        by ext Z; simp [Q, hY],
        pi_pi, prod_const, card_univ, cfin,
        measure_compl (measurableSet_closedBall.union measurableSet_closedBall) (measure_ne_top _ _), measure_univ]
      have hstep : ∀ {c : ℝ}, 0 ≤ c → c ≤ 1 → ofR c ≤ uM d (cB (Y 0) r ∪ cB (Y 1) r) →
          (1 - uM d (cB (Y 0) r ∪ cB (Y 1) r)) ^ (n - 2) ≤ ofR ((1 - c) ^ (n - 2)) :=
        fun hc0 hc1 hle =>
          by rw [ofReal_pow (sub_nonneg.mpr hc1)]; refine pow_le_pow_left' ?_ _; rw [of1, ofReal_sub _ hc0]; exact
              tsub_le_tsub_left hle _
      by_cases hfar : 2 * r < dist (Y 0) (Y 1)
      · refine le_trans ?_ (le_add_right le_rfl); rw [indicator_of_mem (show Y ∈ Efar from ⟨hY.1, hY.2.1, hfar⟩)]
        refine hstep bp h2p (le_of_eq ?_)
        have hdisj : Disjoint (cB (Y 0) r) (cB (Y 1) r) := disjoint_left.mpr fun z hz0 hz1 =>
          hfar.not_ge ((dist_triangle (Y 0) z (Y 1)).trans
            (by rw [dist_comm (Y 0) z]; linarith [mem_closedBall.mp hz0, mem_closedBall.mp hz1]))
        rw [measure_union hdisj measurableSet_closedBall, unitCubeMeas_closedBall_interior_eq hr0.le (fun i =>
            hY.1 i (Set.mem_univ i)),
          unitCubeMeas_closedBall_interior_eq hr0.le (fun i => hY.2.1 i (Set.mem_univ i)), ← ofReal_add hp0 hp0,
            two_mul]
      · refine le_trans ?_ (le_add_left le_rfl)
        rw [indicator_of_mem (show Y ∈ Emid from ⟨hY.1, hY.2.1, hY.2.2, not_lt.mp hfar⟩)]
        exact hstep bp bl (unitCubeMeas_ball_union_ge_half hd hr0 bl (fun i => hY.1 i (sMu i)) (fun i =>
          hY.2.1 i (sMu i)) hY.2.2)
    · rw [show Prod.mk Y ⁻¹' Q = ∅
        by ext Z; simp only [Set.mem_preimage, Q, Set.mem_empty_iff_false, iff_false]; exact fun h => hY ⟨h.1, h.2.1,
            h.2.2.1⟩, measure_empty]; exact bot_le
  have hEfar_le : (mPi fun _ : Fin 2 => uM d) Efar ≤ ofR ((1 - 2 * r) ^ (2 * d)) :=
    (measure_mono (show Efar ⊆ upi fun _ : Fin 2 => Si from fun Y hY i _ =>
        by fin_cases i; exact hY.1; exact hY.2.1)).trans_eq <| by
      rw [pi_pi, prod_const, card_univ, cfin, hSi_vol, ← ofReal_pow (pow_nonneg bl d), ← pow_mul, mul_comm d 2]
  have hEmid_le : (mPi fun _ : Fin 2 => uM d) Emid ≤ ofR ((2 : ℝ) ^ d * p) := by
    let M2 : Set ((Fin d → ℝ) × (Fin 1 → Fin d → ℝ)) := {q | q.1 ∈ unitBox d ∧ dist (q.2 0) q.1 ≤ 2 * r}
    have hmM2 : MS M2 := by
      rw [show M2 = {q : (Fin d → ℝ) × (Fin 1 → Fin d → ℝ) | q.1 ∈ unitBox d} ∩ {q | dist (q.2 0) q.1 ≤ 2 * r}
        by ext q; rfl]
      exact ((measurableSet_unitBox d).preimage measurable_fst).inter (measurableSet_le (((mPa 0).comp
        measurable_snd).dist measurable_fst) mCn)
    have hsubM : Emid ⊆ MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => Fin d → ℝ) 0 ⁻¹' M2 := fun Y hY =>
      ⟨fun i _ =>
          by change 0 ≤ Y 0 i ∧ Y 0 i ≤ 1; exact ⟨by linarith [(hY.1 i (Set.mem_univ i)).1], by linarith [(hY.1 i
                                                                                                 (Set.mem_univ i)).2]⟩,
        by change dist (Y 1) (Y 0) ≤ 2 * r; rw [dist_comm]; exact hY.2.2.2⟩
    refine (measure_mono hsubM).trans ?_
    rw [(MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin 2 => unitCubeMeas d) 0).measure_preimage
      hmM2.nullMeasurableSet, Measure.prod_apply hmM2]
    refine (lintegral_mono fun x => ?_).trans (by rw [lintegral_const, measure_univ, mul_one])
    by_cases hx : x ∈ unitBox d
    · rw [show Prod.mk x ⁻¹' M2 = upi (fun _ : Fin 1 => closedBall x (2 * r))
        by ext z; simp [M2, hx, mem_closedBall, Fin.forall_fin_one],
        pi_pi, prod_const, card_univ, cfin, pow_one]
      exact (unitCubeMeas_closedBall_bounds hx bp bl).2.trans_eq (by dsimp [p]; rw [← mul_pow])
    · rw [show Prod.mk x ⁻¹' M2 = ∅ by ext z; simp [M2, hx], measure_empty]; exact bot_le
  refine (lintegral_mono hsec).trans ?_
  rw [lintegral_add_left (measurable_const.indicator hmEfar), lintegral_indicator hmEfar, setLIntegral_const,
    lintegral_indicator hmEmid, setLIntegral_const]
  refine (add_le_add (mul_le_mul_right hEfar_le _) (mul_le_mul_right hEmid_le _)).trans_eq ?_
  have h12p : 0 ≤ (1 - 2 * p) ^ (n - 2) := pow_nonneg (sub_nonneg.mpr h2p) _
  have h132p : 0 ≤ (1 - (3 / 2 : ℝ) * p) ^ (n - 2) := pow_nonneg bl _
  rw [← ofReal_mul h12p, ← ofReal_mul h132p, ← ofReal_add (mul_nonneg h12p (pow_nonneg bl _)) (mul_nonneg h132p bp),
    mul_comm ((1 - 2 * p) ^ (n - 2)), mul_comm ((1 - (3 / 2 : ℝ) * p) ^ (n - 2))]
/-- **Appel–Russo '97/'02 `ℓ_∞` Connectivity Threshold Bounds** in `[0, 1]^d` (`d ≥ 1`):
- **Upper bound:** if `n (r_n / 3)^d - d log(3 / r_n) → ∞`, then `linfGraph X r_n` is connected w.h.p.
- **Lower bound:** if `r_n → 0` and `n (2 r_n)^d ≤ log n - c_n` (`c_n → ∞`), then `linfGraph X r_n` is
  disconnected w.h.p. (via interior isolated vertices and second-moment Paley–Zygmund). -/
theorem appelRusso97_02_linf_connectivity_bounds {d : ℕ} (hd : 1 ≤ d) : (∀ r : ℕ → ℝ, (∀ᶠ n : ℕ in atTop,
    0 < r n ∧ r n ≤ 1 / 2) → Tendsto (fun n : ℕ => (n : ℝ) * (r n / 3) ^ d - (d : ℝ) * log (3 / r n)) atTop atTop →
    Tendsto (fun n : ℕ => ((cM n d) {X : Fin n → Fin d → ℝ | (lG X (r n)).Connected}).toReal) atTop (𝓝 1)) ∧
    (∀ r c : ℕ → ℝ, (∀ᶠ n : ℕ in atTop, 0 < r n) → Tendsto r atTop (𝓝 0) → Tendsto c atTop atTop → (∀ᶠ n : ℕ in atTop,
    (n : ℝ) * (2 * r n) ^ d ≤ log (n : ℝ) - c n) → Tendsto (fun n : ℕ => ((cM n d) {X : Fin n → Fin d →
    ℝ | ¬ (lG X (r n)).Connected}).toReal) atTop (𝓝 1)) := by
  constructor
  · intro r hr hsuper; refine prob_tendsto_one_of_compl (fun n => cM n d) (fun n => mTG (r n) (fun G => G.Connected)) ?_
    refine squeeze_zero' (evfa fun _ => tRn) ?_ (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsuper))
    filter_upwards [evge 1, hr] with n hn ⟨hr0, hr12⟩; let m : ℕ := nC (2 / r n)
    have hm_ge : 4 ≤ m := by emc ((ldi hr0).mpr bl : (4 : ℝ) ≤ 2 / r n).trans (Nat.le_ceil _)
    have hm0 : (0 : ℝ) < m := (by emc (by omega : 0 < m)); have hm_le : (m : ℝ) ≤ 3 / r n := by
      have h1 : (m : ℝ) < 2 / r n + 1 := Nat.ceil_lt_add_one bp; have h2 : (1 : ℝ) ≤ 1 / r n := (ldi hr0).mpr bl
      linarith [show 2 / r n + 1 / r n = 3 / r n by ring]
    have hinv_le : (1 : ℝ) / m ≤ r n / 2 := by
      rw [div_le_div_iff₀ hm0 bnm]; linarith [(dli hr0).mp (Nat.le_ceil (2 / r n))]
    have hinv_ge : r n / 3 ≤ (1 : ℝ) / m := by rw [div_le_div_iff₀ bnm hm0]; linarith [(ldi hr0).mp hm_le]
    let subcube (c : Fin d → Fin m) : Set (Fin d → ℝ) := upi fun i : Fin d => Icc ((c i : ℝ) / m) (((c i : ℝ) + 1) / m)
    have hm_sc : ∀ c, MS (subcube c) := fun c => MeasurableSet.univ_pi fun _ => measurableSet_Icc
    have hsc_vol : ∀ c, uM d (subcube c) = ofR ((1 / (m : ℝ)) ^ d) := fun c => by
      rw [unitCubeMeas, pi_pi]; have h1 : ∀ i : Fin d, ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1))
          (Icc ((c i : ℝ) / m) (((c i : ℝ) + 1) / m)) = ofR (1 / (m : ℝ)) := fun i => by
        rw [Measure.restrict_apply measurableSet_Icc, Icc_inter_Icc, max_eq_left
          (by positivity : (0 : ℝ) ≤ (c i : ℝ) / m), min_eq_left ((div_le_one hm0).mpr (by emc (c i).2)),
          volume_Icc]; congr 1; ring
      simp_rw [h1]; rw [prod_const, card_univ, cfin, ofReal_pow bp]
    let Ebox : Set (Fin n → Fin d → ℝ) := {X | ∃ u : Fin n, X u ∉ unitBox d}
    let Eempty : Set (Fin n → Fin d → ℝ) := ⋃ c : Fin d → Fin m, {X | ∀ u : Fin n, X u ∉ subcube c}
    have hsub : {X : Fin n → Fin d → ℝ | (lG X (r n)).Connected}ᶜ ⊆ Ebox ∪ Eempty := by
      intro X hX; by_contra hnot; simp only [Set.mem_union, not_or] at hnot; obtain ⟨hnb, hne⟩ := hnot
      have hall_box : ∀ u : Fin n, X u ∈ unitBox d := by by_contra h; push Not at h; exact hnb h
      choose w hw using fun c : Fin d → Fin m => by
        show ∃ u : Fin n, X u ∈ subcube c; by_contra h; push Not at h; exact hne (mem_iUnion.mpr ⟨c, h⟩)
      have hadj_sc : ∀ c c' : Fin d → Fin m, (∀ i : Fin d, |(c i : ℝ) - (c' i : ℝ)| ≤ 1) →
          (lG X (r n)).Reachable (w c) (w c') := fun c c' hcc => by
        by_cases hEq : w c = w c'
        · rw [hEq]
        · refine ⟨.cons ⟨hEq, (dist_pi_le_iff hr0.le).mpr fun i => ?_⟩ .nil⟩; rw [rde, abs_sub_le_iff]
          have h1 := hw c i (sMu i); have h2 := hw c' i (sMu i); have h3 := abs_sub_le_iff.mp (hcc i)
          have h2m : (2 : ℝ) / m ≤ r n := by linarith [show (2 : ℝ) / m = 2 * (1 / m) by ring]
          have h12 : ∀ a b : Fin d → Fin m, X (w a) i ∈ Icc ((a i : ℝ) / m) (((a i : ℝ) + 1) / m) →
              X (w b) i ∈ Icc ((b i : ℝ) / m) (((b i : ℝ) + 1) / m) → (a i : ℝ) - (b i : ℝ) ≤ 1 → X (w a) i -
                X (w b) i ≤ r n :=
            fun a b ha hb hab =>
                ((by linarith [ha.2, hb.1, show ((a i : ℝ) + 1) / m - (b i : ℝ) / m = ((a i : ℝ) - (b i : ℝ) + 1) / m
                      by ring] :
              X (w a) i - X (w b) i ≤ ((a i : ℝ) - (b i : ℝ) + 1) / m).trans (dvr bl hm0.le)).trans h2m
          exact ⟨h12 c c' h1 h2 h3.1, h12 c' c h2 h1 h3.2⟩
      have hreach_up : ∀ (k : ℕ) (c : Fin d → Fin m) (i : Fin d) (t : Fin m),
          (c i : ℕ) ≤ (t : ℕ) → (t : ℕ) - (c i : ℕ) ≤ k → (lG X (r n)).Reachable (w c) (w (Function.update c i t)) := by
        intro k; induction k with
        | zero => intro c i t _ _; rw [show t = c i from Fin.ext bo, Function.update_eq_self]
        | succ k ih =>
          intro c i t h1 h2; by_cases hEq : (c i : ℕ) = (t : ℕ)
          · rw [show t = c i from Fin.ext hEq.symm, Function.update_eq_self]
          · let t' : Fin m := ⟨(c i : ℕ) + 1, by omega⟩
            have hrest := ih (Function.update c i t') i t (by simp [t']; omega) (by simp [t']; omega)
            rw [Function.update_idem] at hrest
            exact (hadj_sc c (Function.update c i t') fun j => by by_cases hj : j = i <;> simp [hj, t']).trans hrest
      have hreach_step : ∀ c i t, (lG X (r n)).Reachable (w c) (w (Function.update c i t)) := fun c i t =>
        (le_total (c i : ℕ) (t : ℕ)).elim (fun hle => hreach_up m c i t hle bo) fun hge => by
          have h := hreach_up m (Function.update c i t) i (c i) (by simpa using hge) (by simp; omega)
          rw [Function.update_idem, Function.update_eq_self] at h; exact h.symm
      have hreach_all : ∀ c c' : Fin d → Fin m, (lG X (r n)).Reachable (w c) (w c') := fun c c' => by
        suffices ∀ k c, (Fu.filter fun i : Fin d => c i ≠ c' i).card ≤ k → (lG X (r n)).Reachable (w c) (w c') from this
          d c ((card_filter_le _ _).trans_eq (by simp))
        intro k; induction k with
        | zero => intro c hc; rw [show c = c' from funext fun i => by_contra fun hne => by
            have hmem : i ∈ Finset.univ.filter (fun j : Fin d => c j ≠ c' j) := mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
            exact Nat.not_lt.mpr hc (card_pos.mpr ⟨i, hmem⟩)]
        | succ k ih =>
          intro c hc; by_cases h0 : (Fu.filter fun i : Fin d => c i ≠ c' i).card = 0
          · exact ih c bo
          · obtain ⟨i₀, hi₀⟩ := card_pos.mp (Nat.pos_of_ne_zero h0); let c1 := Function.update c i₀ (c' i₀)
            have := (Finset.card_le_card (show (Fu.filter fun i => c1 i ≠ c' i) ⊆ (Fu.filter fun i =>
                c i ≠ c' i).erase i₀ from
              fun i hi => let hni := (fMp hi).2; let hii : i ≠ i₀ := fun h => hni (by simp [c1, h])
                mem_erase.mpr ⟨hii, fMpr ⟨fMu _, by simpa [c1, hii] using hni⟩⟩)).trans_eq (card_erase_of_mem hi₀)
            exact (hreach_step c i₀ (c' i₀)).trans (ih c1 bo)
      have hto_cell : ∀ u : Fin n, ∃ c : Fin d → Fin m, (lG X (r n)).Reachable u (w c) := fun u => by
        let c : Fin d → Fin m := fun i => ⟨min (m - 1) ⌊(m : ℝ) * X u i⌋₊, by omega⟩
        refine ⟨c, ?_⟩; have huc : X u ∈ subcube c := fun i _ => by
          obtain ⟨h0, h1⟩ := hall_box u i (sMu i); dsimp only [subcube]; by_cases hlt : ⌊(m : ℝ) * X u i⌋₊ < m
          · rw [show (c i : ℕ) = ⌊(m : ℝ) * X u i⌋₊ from Nat.min_eq_right bo]
            exact ⟨(dli hm0).mpr (by rw [mul_comm]; exact Nat.floor_le bp), (ldi hm0).mpr
              (by rw [mul_comm]; exact (Nat.lt_floor_add_one _).le)⟩
          · rw [show (c i : ℕ) = m - 1 from Nat.min_eq_left bo, Nat.cast_sub (by omega : 1 ≤ m)]
            exact ⟨(dli hm0).mpr (by linarith [(Nat.le_floor_iff bp).mp (not_lt.mp hlt)]),
              by rw [show ((m : ℝ) - (1 : ℕ) + 1) = m by push_cast; ring, div_self hm0.ne']; exact h1⟩
        by_cases hEq : u = w c; · rw [hEq]
        · refine ⟨.cons ⟨hEq, (dist_pi_le_iff hr0.le).mpr fun i => ?_⟩ .nil⟩
          rw [rde, abs_sub_le_iff]; have h1 := huc i (sMu i); have h2 := hw c i (sMu i)
          have : (((c i : ℝ) + 1) / m) - ((c i : ℝ) / m) = 1 / m := br
          exact ⟨by linarith [h1.2, h2.1], by linarith [h2.2, h1.1]⟩
      apply hX; have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      exact ⟨fun u v => let ⟨cu, hru⟩ := hto_cell u; let ⟨cv, hrv⟩ := hto_cell v; hru.trans ((hreach_all cu cv).trans
        hrv.symm)⟩
    have hEempty : cM n d Eempty ≤ ofR (exp (-((n : ℝ) * (r n / 3) ^ d - (d : ℝ) * log (3 / r n)))) := by
      refine (measure_iUnion_fintype_le _ _).trans ?_
      have h1m1 : (1 / (m : ℝ)) ^ d ≤ 1 := pow_le_one₀ bp ((div_le_one hm0).mpr (by emc (by omega : 1 ≤ m)))
      simp_rw [show ∀ c : Fin d → Fin m, cubeMeasure n d {X | ∀ u : Fin n, X u ∉ subcube c} = ofR ((1 - (1 /
        (m : ℝ)) ^ d) ^ n) from fun c => cubeMeasure_avoid_box_eq (hm_sc c) bp h1m1 (hsc_vol c)]
      rw [sum_const, card_univ, Fintype.card_fun, cfin, cfin, nsmul_eq_mul, ← ofReal_natCast, ← ofReal_mul (nnn _)]
      refine ofL ?_
      have hmd : ((m ^ d : ℕ) : ℝ) = exp ((d : ℝ) * log (m : ℝ)) := by rw [Nat.cast_pow, exp_nat_mul, exp_log hm0]
      exact (mml (one_sub_pow_le_exp bp h1m1 n) (nnn _)).trans <|
        (by rw [hmd, ← exp_add, sub_eq_add_neg] : _ = exp ((d : ℝ) * log (m : ℝ) - (n : ℝ) * (1 / (m : ℝ)) ^
             d)).trans_le <| eLe (by
          have := mml (log_le_log hm0 hm_le) (nnn d); have := mml (plp bp hinv_ge d) (nnn n); ln)
    exact tRl (exp_nonneg _) (((measure_mono hsub).trans (measure_union_le _ _)).trans
      (by rw [cubeMeasure_not_all_unitBox, zero_add]; exact hEempty))
  · intro r c hr_pos hr_zero hc hsub_c
    refine prob_tendsto_one_of_compl (fun n => cM n d) (fun n => (mTG (r n) _).compl) ?_
    have h2r : Tendsto (fun n => 2 * r n) atTop (𝓝 0) := by simpa using hr_zero.const_mul 2
    have hpow_zero : Tendsto (fun n : ℕ => (2 * r n) ^ d) atTop (𝓝 0) :=
      by simpa [zero_pow (by omega : d ≠ 0)] using h2r.pow d
    have h1_2r : Tendsto (fun n : ℕ => (1 - 2 * r n) ^ d) atTop (𝓝 1) :=
      by simpa using (show Tendsto (fun n => 1 - 2 * r n) atTop (𝓝 1) by simpa using tendsto_const_nhds.sub h2r).pow d
    have hinv_zero : Tendsto (fun n : ℕ => (1 - (2 * r n) ^ d)⁻¹ ^ 2 - 1) atTop (𝓝 0) := by
      simpa using (((show Tendsto (fun n : ℕ => 1 - (2 * r n) ^ d) atTop (𝓝 1)
        by simpa using tendsto_const_nhds.sub hpow_zero).inv₀ one_ne_zero).pow 2).sub (tendsto_const_nhds (x :=
        (1 : ℝ)))
    have hlog_sqrt : Tendsto (fun n : ℕ => log (n : ℝ) / sqrt (n : ℝ)) atTop (𝓝 0) := (tendsto_log_pow_div_rpow_zero 1
      (by norm_num : (0 : ℝ) < 1 / 2)).congr' (by filter_upwards [evge 1] with n _; rw [pow_one, Real.sqrt_eq_rpow])
    let B (n : ℕ) : ℝ := 4 * exp (-c n) + ((1 - (2 * r n) ^ d)⁻¹ ^ 2 - 1) + 32 * (2 : ℝ) ^ d * (log (n : ℝ) /
      sqrt (n : ℝ))
    have hB0 : Tendsto B atTop (𝓝 0) := by
      simpa [B] using (((Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hc)).const_mul 4).add hinv_zero).add
        (hlog_sqrt.const_mul (32 * (2 : ℝ) ^ d))
    refine squeeze_zero' (evfa fun _ => tRn) ?_ hB0
    filter_upwards [evge 4, hr_pos, hr_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by nn)),
      hpow_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 8 by nn)), h1_2r.eventually (lt_mem_nhds (show (1 / 2 : ℝ) <
        1 by nn)),
      hc.eventually_ge_atTop 0, hsub_c, (tendsto_log_pow_div_rpow_zero 2 zero_lt_one).eventually (gt_mem_nhds (show (0 :
        ℝ) < 1 / 16 by nn))] with
      n hn hr0 hr14 hp18 h12r hc0 hnpc hlog2n
    have hn0 : (0 : ℝ) < n := (by emc (by omega : 0 < n)); set p := (2 * r n) ^ d; have hp0 : 0 < p := bp
    let Si : Set (Fin d → ℝ) := upi fun _ : Fin d => Icc (r n) (1 - r n)
    have hmSi : MS Si := MeasurableSet.univ_pi fun _ => measurableSet_Icc
    let A : Fin n → Set (Fin n → Fin d → ℝ) := fun u => {X | X u ∈ Si ∧ ∀ v : Fin n, v ≠ u → r n < dist (X u) (X v)}
    have hmA : ∀ u : Fin n, MS (A u) := fun u => by
      rw [show A u = {X | X u ∈ Si} ∩ ⋂ v ∈ Finset.univ.erase u, {X | r n < dist (X u) (X v)}
        by ext X; simp [A, ne_comm]]
      exact (hmSi.preimage (mPa u)).inter (MeasurableSet.biInter (countable_toSet _) fun v _ =>
        measurableSet_lt mCn ((mPa u).dist (mPa v)))
    have hsub0 : {X : Fin n → Fin d → ℝ | ¬ (lG X (r n)).Connected}ᶜ ⊆ {X | ∀ u : Fin n, X ∉ A u} := by
      intro X hX u hXu; have hconn : (lG X (r n)).Connected := by simpa using hX
      obtain ⟨v, hvu⟩ : ∃ v : Fin n, v ≠ u := if hu0 : u = ⟨0, by omega⟩ then ⟨⟨1, by omega⟩, fun h =>
        by rw [hu0] at h; exact absurd (congrArg Fin.val h) (by simp)⟩ else ⟨⟨0, by omega⟩, Ne.symm hu0⟩
      obtain ⟨w⟩ := hconn.preconnected u v
      cases w with | nil => exact hvu rfl | @cons _ z _ huz _ => exact (hXu.2 z huz.1.symm).not_ge huz.2
    have hprobA : ∀ u : Fin n, ((cM n d) (A u)).toReal = (1 - 2 * r n) ^ d * (1 - p) ^ (n - 1) := fun u => by
      rw [cubeMeasure_iso_prob bo u hr0.le bl, toReal_ofReal (mul_nonneg (pow_nonneg bl _) (pow_nonneg bl _))]
    set μ := ∑ u : Fin n, ((cM n d) (A u)).toReal
    have hμ_eq : μ = (n : ℝ) * ((1 - 2 * r n) ^ d * (1 - p) ^ (n - 1)) := by simp [μ, hprobA]
    have hnp_le : (n : ℝ) * p ≤ log (n : ℝ) := bl; have hnp2 : 2 * (n : ℝ) * p ^ 2 ≤ 1 / 8 := by
      have h1 : (log (n : ℝ)) ^ 2 / (n : ℝ) < 1 / 16 := by simpa [Real.rpow_one] using hlog2n
      rw [show 2 * (n : ℝ) * p ^ 2 = 2 * (((n : ℝ) * p) ^ 2 / (n : ℝ)) by fs]; linarith [dvr (plp bp hnp_le 2) hn0.le]
    have hpow_ge : (1 / 2 : ℝ) * exp (-(n : ℝ) * p) ≤ (1 - p) ^ (n - 1) := by
      have hnm1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by emc Nat.sub_le n 1
      calc (1 / 2 : ℝ) * exp (-(n : ℝ) * p) ≤ exp (-(1 / 8 : ℝ)) * exp (-(n : ℝ) * p) :=
          mmr (by linarith [add_one_le_exp (-(1 / 8 : ℝ))]) (exp_nonneg _)
        _ = exp (-(n : ℝ) * p - 1 / 8) := by rw [← exp_add]; congr 1; ring
        _ ≤ exp (-(((n - 1 : ℕ) : ℝ) * p) - 2 * ((n - 1 : ℕ) : ℝ) * p ^ 2) := eLe (by nlinarith [sq_nonneg p])
        _ ≤ (1 - p) ^ (n - 1) := exp_le_one_sub_pow hp0.le bl (n - 1)
    have hμ_ge_exp : (1 / 4 : ℝ) * (n : ℝ) * exp (-(n : ℝ) * p) ≤ μ := by
      rw [hμ_eq]; exact (show (1 / 4 : ℝ) * (n : ℝ) * exp (-(n : ℝ) * p) = (n : ℝ) * ((1 / 2 : ℝ) * ((1 / 2 : ℝ) *
        exp (-(n : ℝ) * p))) by ring).trans_le (by gcongr)
    have hμ_ge_c : (1 / 4 : ℝ) * exp (c n) ≤ μ := by
      have hne : exp (c n) ≤ (n : ℝ) * exp (-(n : ℝ) * p) := by
        rw [show (n : ℝ) * exp (-(n : ℝ) * p) = exp (log (n : ℝ) - (n : ℝ) * p)
          by rw [sub_eq_add_neg, exp_add, exp_log hn0, neg_mul]]; exact eLe bl
      ln
    have hμ_pos : 0 < μ := lt_of_lt_of_le bp hμ_ge_c
    have hPZ := (toReal_mono (measure_ne_top (cM n d) _) (measure_mono hsub0)).trans (prob_zero_sum_le (cM n d) A hmA
      hμ_pos)
    set Ffar := (1 - 2 * r n) ^ (2 * d) * (1 - 2 * p) ^ (n - 2)
    set Fmid := (2 : ℝ) ^ d * p * (1 - (3 / 2 : ℝ) * p) ^ (n - 2)
    have hFnn : 0 ≤ Ffar + Fmid := add_nonneg (mul_nonneg (pow_nonneg bl _) (pow_nonneg bl _)) (mul_nonneg bp
      (pow_nonneg bl _))
    have hpair_sum : ∑ u : Fin n, ∑ v ∈ Fu.erase u, ((cM n d) (A u ∩ A v)).toReal ≤ (n : ℝ) ^ 2 * (Ffar + Fmid) := calc
      _ ≤ ∑ _u : Fin n, ∑ _v ∈ Fu.erase _u, (Ffar + Fmid) := sum_le_sum fun u _ => sum_le_sum fun v hv =>
          tRl hFnn (cubeMeasure_two_iso_prob_le hd bo (mem_erase.mp hv).1.symm hr0 hr14.le bl)
      _ = (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (Ffar + Fmid) := by simp [card_erase_of_mem (Finset.mem_univ _)]; ring
      _ ≤ (n : ℝ) ^ 2 * (Ffar + Fmid) := by rw [sq]; exact mmr (mml (by emc Nat.sub_le n 1) hn0.le) hFnn
    have h1μ : 1 / μ ≤ 4 * exp (-c n) := (dli hμ_pos).mpr <|
      (show (1 : ℝ) = 4 * exp (-c n) * ((1 / 4 : ℝ) * exp (c n)) by
          rw [show 4 * exp (-c n) * ((1 / 4 : ℝ) * exp (c n)) = exp (-c n) * exp (c n)
          by ring, ← exp_add, neg_add_cancel, exp_zero]).trans_le
        (mml hμ_ge_c bp)
    have hfar_bd : (n : ℝ) ^ 2 * Ffar / μ ^ 2 ≤ (1 - p)⁻¹ ^ 2 := by
      have h1 : (1 - 2 * p) ^ (n - 2) ≤ (1 - p) ^ (2 * (n - 2)) :=
        by rw [pow_mul]; exact plp bl (by nlinarith [sq_nonneg p]) _
      have hμsq : μ ^ 2 = (n : ℝ) ^ 2 * (1 - 2 * r n) ^ (2 * d) * (1 - p) ^ (2 * (n - 1)) :=
        by rw [hμ_eq, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm d 2, mul_comm (n - 1) 2]; ring
      have hfac : (1 - p) ^ (2 * (n - 1)) = (1 - p) ^ 2 * (1 - p) ^ (2 * (n - 2)) := by rw [← pow_add]; congr 1; omega
      have h1p0 : 0 < 1 - p := bl; have h12r0 : 0 < (1 - 2 * r n) ^ (2 * d) := pow_pos bl _; rw [hμsq, hfac, dli bp]
      exact (show (n : ℝ) ^ 2 * Ffar ≤ (n : ℝ) ^ 2 * ((1 - 2 * r n) ^ (2 * d) * (1 - p) ^ (2 * (n - 2)))
        by dsimp [Ffar]; gcongr).trans_eq (by fs)
    have hmid_bd : (n : ℝ) ^ 2 * Fmid / μ ^ 2 ≤ 32 * (2 : ℝ) ^ d * (log (n : ℝ) / sqrt (n : ℝ)) := by
      have h3p : exp (3 * p) ≤ 2 := by
        have h3 : exp (3 * p) ≤ (1 - 3 * p)⁻¹ :=
          by rw [le_inv_comm₀ (exp_pos _) bl, ← exp_neg]; linarith [add_one_le_exp (-(3 * p))]
        exact h3.trans (by rw [inv_le_iff_one_le_mul₀' bl]; ln)
      have hhalf_exp : exp ((1 / 2 : ℝ) * ((n : ℝ) * p)) ≤ sqrt (n : ℝ) :=
        by rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hn0, mul_comm (log (n : ℝ))]; exact eLe bl
      have hstep : (1 - (3 / 2 : ℝ) * p) ^ (n - 2) ≤ 2 * sqrt (n : ℝ) * exp (-2 * ((n : ℝ) * p)) :=
        (one_sub_pow_le_exp bp bl (n - 2)).trans <|
          (by rw [← exp_add, ← exp_add, Nat.cast_sub (by omega : 2 ≤ n)]; congr 1; ring :
            exp (-(((n - 2 : ℕ) : ℝ) * ((3 / 2 : ℝ) * p))) = exp (3 * p) * exp ((1 / 2 : ℝ) * ((n : ℝ) * p)) * exp (-2 *
              ((n : ℝ) * p))).trans_le
          (mmr (mul_le_mul h3p hhalf_exp (exp_nonneg _) bnm) (exp_nonneg _))
      have hp_le_log : p ≤ log (n : ℝ) / (n : ℝ) := (ldi hn0).mpr bl
      have hnum : (n : ℝ) ^ 2 * Fmid ≤ (n : ℝ) ^ 2 * ((2 : ℝ) ^ d * (log (n : ℝ) / (n : ℝ)) * (2 * sqrt (n : ℝ) *
          exp (-2 * ((n : ℝ) * p)))) := by
        have : 0 ≤ (1 - (3 / 2 : ℝ) * p) ^ (n - 2) := pow_nonneg bl _; dsimp [Fmid]; gcongr
      have hden : (1 / 16 : ℝ) * (n : ℝ) ^ 2 * exp (-2 * ((n : ℝ) * p)) ≤ μ ^ 2 :=
        le_trans (by rw [mul_pow, mul_pow, ← exp_nat_mul]; ring_nf; rfl) (plp bp hμ_ge_exp 2)
      rw [dli (sq_pos_of_pos hμ_pos)]
      exact hnum.trans ((show _ = 32 * (2 : ℝ) ^ d * (log (n : ℝ) / sqrt (n : ℝ)) * ((1 / 16 : ℝ) * (n : ℝ) ^ 2 *
          exp (-2 * ((n : ℝ) * p))) by
        have hsr0 : sqrt (n : ℝ) ≠ 0 := (sqrt_pos.mpr hn0).ne'; field_simp [hsr0, hn0.ne']
        rw [show sqrt (n : ℝ) ^ 2 = n from sq_sqrt hn0.le]; ring).trans_le
        (mml hden bp))
    have hsplit : (μ + (n : ℝ) ^ 2 * (Ffar + Fmid) - μ ^ 2) / μ ^ 2 = 1 / μ + ((n : ℝ) ^ 2 * Ffar / μ ^ 2 - 1) +
      (n : ℝ) ^ 2 * Fmid / μ ^ 2 := by have : μ ≠ 0 := hμ_pos.ne'; fs; ring
    have h0 := dvr (sub_le_sub_right (add_le_add (le_refl μ) hpair_sum) (μ ^ 2)) (sq_nonneg μ)
    rw [hsplit] at h0; dsimp [B]; ln
/-! ### Part 3A: Finite Graph Invariants (`ω`, `α`, `χ`) and Deterministic Bounds -/
/-- Clique number `ω(G)` of a finite simple graph on `Fin n`. -/
noncomputable def cliqueNumber {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ := Finset.sup (Fu.filter fun S : Finset (Fin n) =>
    G.IsClique (S : Set (Fin n))) Finset.card
/-- Independence number `α(G)` of a finite simple graph on `Fin n`. -/
noncomputable def independenceNumber {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ := Finset.sup (Fu.filter fun S : Finset (Fin
    n) => ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) Finset.card
/-- Chromatic number `χ(G)` of a finite simple graph on `Fin n`. -/
noncomputable def chromaticNumber {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ := sInf {k : ℕ | Nonempty (G.Coloring (Fin k))}
/-- Every `n`-vertex graph admits a proper `n`-coloring (the identity coloring). -/
lemma chromaticNumber_le_card {n : ℕ} (G : SimpleGraph (Fin n)) : chromaticNumber G ≤ n :=
    Nat.sInf_le ⟨SimpleGraph.Coloring.mk id fun h => G.ne_of_adj h⟩
/-- Any proper `k`-coloring certifies `χ(G) ≤ k`. -/
lemma chromaticNumber_le_of_coloring {n k : ℕ} {G : SimpleGraph (Fin n)} (c : G.Coloring (Fin k)) : chromaticNumber G ≤
    k := Nat.sInf_le ⟨c⟩
/-- `χ(G)` is attained by an optimal proper `χ(G)`-coloring. -/
lemma exists_optimal_coloring {n : ℕ} (G : SimpleGraph (Fin n)) : Nonempty (G.Coloring (Fin (chromaticNumber G))) :=
    Nat.sInf_mem (s := {k : ℕ | Nonempty (G.Coloring (Fin k))}) ⟨n, ⟨SimpleGraph.Coloring.mk id fun h => G.ne_of_adj h⟩⟩
/-- Any clique `S` certifies `|S| ≤ ω(G)`. -/
lemma card_le_cliqueNumber {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} (hS : G.IsClique (S : Set (Fin n))) :
    S.card ≤ cliqueNumber G := le_sup (f := Finset.card) (fMpr ⟨fMu S, hS⟩)
/-- Any independent set `S` certifies `|S| ≤ α(G)`. -/
lemma card_le_independenceNumber {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} (hS : ∀ u ∈ S, ∀ v ∈ S,
    ¬ G.Adj u v) : S.card ≤ independenceNumber G := le_sup (f := Finset.card) (fMpr ⟨fMu S, hS⟩)
local notation "ωG" => cliqueNumber
local notation "αG" => independenceNumber
local notation "χG" => chromaticNumber
/-- Every graph satisfies `ω(G) ≤ χ(G)`. -/
theorem cliqueNumber_le_chromaticNumber {n : ℕ} (G : SimpleGraph (Fin n)) : ωG G ≤ χG G := by
  obtain ⟨c⟩ := exists_optimal_coloring G
  refine Finset.sup_le fun S hS => (Finset.card_le_card_of_injOn c (fun _ _ => fMu _)
    fun u hu v hv heq => by_contra fun hne => c.valid ((fMp hS).2 hu hv hne) heq).trans_eq (by simp)
/-- Every graph on `Fin n` satisfies `n ≤ α(G) * χ(G)`. -/
theorem card_le_indep_mul_chromatic {n : ℕ} (G : SimpleGraph (Fin n)) : n ≤ αG G * χG G := by
  obtain ⟨c⟩ := exists_optimal_coloring G; have hpart : (Fu : Finset (Fin n)).card =
      ∑ i : Fin (χG G), (Fu.filter fun v : Fin n => c v = i).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext v; simp
    · intro i _ j _ hij; exact Finset.disjoint_left.mpr fun v h1 h2 =>
        hij ((fMp h1).2.symm.trans (fMp h2).2)
  calc n = ∑ i : Fin (χG G), (Fu.filter fun v : Fin n => c v = i).card := by simpa using hpart
    _ ≤ ∑ _i : Fin (χG G), αG G := sum_le_sum fun i _ =>
        card_le_independenceNumber fun u hu v hv hadj => c.valid hadj ((fMp hu).2.trans (fMp hv).2.symm)
    _ = αG G * χG G := by simp [mul_comm]
/-- Greedy coloring upper bound: `χ(G) ≤ Δ(G) + 1` for every finite simple graph `G` on `Fin n`. -/
theorem chromaticNumber_le_maxDeg_add_one {n : ℕ} (G : SimpleGraph (Fin n)) : χG G ≤ (Finset.sup Fu fun u : Fin n =>
    (Fu.filter fun v => G.Adj u v).card) + 1 := by
  set D := Finset.sup Fu fun u : Fin n => (Fu.filter fun v => G.Adj u v).card
  suffices hpart : ∀ m : ℕ, m ≤ n → ∃ f : Fin n → Fin (D + 1),
      ∀ u v : Fin n, u.1 < m → v.1 < m → G.Adj u v → f u ≠ f v by
    obtain ⟨f, hf⟩ := hpart n le_rfl
    exact chromaticNumber_le_of_coloring (SimpleGraph.Coloring.mk f fun {u v} h => hf u v u.2 v.2 h)
  intro m; induction m with
  | zero => intro _; exact ⟨fun _ => ⟨0, Nat.succ_pos _⟩, fun u _ hu => by omega⟩
  | succ m ih =>
    intro hm; obtain ⟨f, hf⟩ := ih bo; let u₀ : Fin n := ⟨m, hm⟩
    let used : Finset (Fin (D + 1)) := (Fu.filter fun v : Fin n => G.Adj u₀ v).image f
    have hcard : used.card < (Fu : Finset (Fin (D + 1))).card := by
      have h1 : used.card ≤ (Fu.filter fun v : Fin n => G.Adj u₀ v).card := Finset.card_image_le
      have h2 : (Fu.filter fun v : Fin n => G.Adj u₀ v).card ≤ D := le_sup (f := fun u : Fin n => (Fu.filter fun v =>
        G.Adj u v).card) (fMu u₀)
      rw [card_univ, cfin]; omega
    obtain ⟨col, _, hcol⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    refine ⟨Function.update f u₀ col, fun u v hu hv hadj => ?_⟩; by_cases hu0 : u = u₀
    · subst hu0; rw [Function.update_self, Function.update_of_ne (G.ne_of_adj hadj.symm)]
      exact fun heq => hcol (heq ▸ Finset.mem_image.mpr ⟨v, fMpr ⟨fMu v, hadj⟩, rfl⟩)
    · by_cases hv0 : v = u₀
      · subst hv0; rw [Function.update_self, Function.update_of_ne hu0]
        exact fun heq => hcol (heq ▸ Finset.mem_image.mpr ⟨u, fMpr ⟨fMu u, hadj.symm⟩, rfl⟩)
      · rw [Function.update_of_ne hu0, Function.update_of_ne hv0]
        exact hf u v (by have : u.1 ≠ m := fun h => hu0 (Fin.ext h); omega)
          (by have : v.1 ≠ m := fun h => hv0 (Fin.ext h); omega) hadj
/-! ### Part 3B: 2D Isodiametric Inequality & Thue 2D Circle Packing on `Torus2` -/
private lemma dist_toTorus2_eq_of_coord_lt {z w : Plane2} (h : ∀ i : Fin 2, |z i - w i| < 1 / 2) :
    dist (toTorus2 z) (toTorus2 w) = ‖z - w‖ := by
  rw [dist_eq_norm, PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]; congr 1; refine sum_congr rfl fun i _ => ?_
  have h1 : (toTorus2 z - toTorus2 w) i = ((z i - w i : ℝ) : AC1) := by simp [toTorus2]
  rw [h1, AddCircle.norm_eq, inv_one, one_mul, mul_one,
    round_eq_zero_iff.mpr ⟨by linarith [(abs_lt.mp (h i)).1], (abs_lt.mp (h i)).2⟩, Int.cast_zero, sub_zero,
    PiLp.sub_apply, Real.norm_eq_abs]
private lemma integral_sqrt_sq_sub_sq {R : ℝ} (hR : 0 ≤ R) :
    ∫ t in (0 : ℝ)..R, sqrt (R ^ 2 - t ^ 2) = (πR / 4) * R ^ 2 := by
  by_cases hR0 : R = 0
  · subst hR0; simp
  have hsub : ∫ u in (0 : ℝ)..(πR / 2), sqrt (R ^ 2 - (R * sin u) ^ 2) * (R * cos u) = ∫ t in (R * sin 0)..(R *
    sin (πR / 2)), sqrt (R ^ 2 - t ^ 2) := intervalIntegral.integral_comp_mul_deriv (fun u _ =>
    (Real.hasDerivAt_sin u).const_mul R) ((Real.continuous_cos.const_mul R).continuousOn)
    (by fun_prop : Continuous fun t : ℝ => sqrt (R ^ 2 - t ^ 2))
  rw [Real.sin_zero, mul_zero, Real.sin_pi_div_two, mul_one] at hsub; rw [← hsub]
  have hcongr : ∀ u ∈ Set.uIcc (0 : ℝ) (πR / 2),
      sqrt (R ^ 2 - (R * sin u) ^ 2) * (R * cos u) = R ^ 2 * ((1 + cos (2 * u)) / 2) := fun u hu => by
    rw [Set.uIcc_of_le bp] at hu; have hcos : 0 ≤ cos u := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hu.1, pi_pos], hu.2⟩
    rw [show R ^ 2 - (R * sin u) ^ 2 = (R * cos u) ^ 2 by nlinarith [Real.sin_sq_add_cos_sq u],
      Real.sqrt_sq (mul_nonneg hR hcos)]; nlinarith [Real.cos_two_mul u]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) (πR / 2),
      HasDerivAt (fun x : ℝ => (x + sin (2 * x) / 2) / 2) ((1 + cos (2 * u)) / 2) u := fun u _ => by
    have hsin := (Real.hasDerivAt_sin (2 * u)).comp u (by simpa using (hasDerivAt_id u).const_mul 2)
    exact (((hasDerivAt_id u).add (hsin.div_const 2)).div_const 2).congr_deriv br
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by fun_prop) _ _),
    show 2 * (πR / 2) = πR by ring, Real.sin_pi, mul_zero, Real.sin_zero]; ring
/-- **2D Isodiametric Inequality (compact sets):** any compact `S ⊆ ℝ × ℝ` of Euclidean diameter `≤ D` has Lebesgue area
at most `(π / 4) * D^2`. -/
theorem plane2_isodiametric_ineq {S : Set (ℝ × ℝ)} (hS : IsCompact S) {D : ℝ} (hD : 0 ≤ D) (hdiam : ∀ p ∈ S, ∀ q ∈ S,
    (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 ≤ D ^ 2) : volume S ≤ ofR ((πR / 4) * D ^ 2) := by
  by_cases hne : S.Nonempty
  · have hproj : IsCompact (Prod.fst '' S) := hS.image continuous_fst
    obtain ⟨xmin, ⟨pmin, hpminS, hpmin⟩, hxmin_le⟩ := hproj.exists_isMinOn (hne.image Prod.fst) continuousOn_id
    obtain ⟨xmax, ⟨pmax, hpmaxS, hpmax⟩, hxmax_ge⟩ := hproj.exists_isMaxOn (hne.image Prod.fst) continuousOn_id
    set x0 := (xmin + xmax) / 2; set L := (xmax - xmin) / 2
    have hL0 : 0 ≤ L := by have : xmin ≤ xmax := hxmin_le ⟨pmax, hpmaxS, hpmax⟩; dsimp [L]; ln
    have h2L_le : 2 * L ≤ D := by
      have h1 := hdiam pmax hpmaxS pmin hpminS; rw [hpmax, hpmin] at h1
      have : (2 * L) ^ 2 ≤ D ^ 2 := by dsimp [L]; nlinarith [sq_nonneg (pmax.2 - pmin.2)]
      nlinarith [sq_nonneg (D - 2 * L)]
    let slice (x : ℝ) : Set ℝ := {y : ℝ | (x, y) ∈ S}
    have hslice_cmp : ∀ x, IsCompact (slice x) := fun x => (hS.image continuous_snd).of_isClosed_subset
      (hS.isClosed.preimage (continuous_const.prodMk continuous_id)) (fun y hy => ⟨(x, y), hy, rfl⟩)
    let h (x : ℝ) : ℝ := (volume (slice x)).toReal
    have hspan : ∀ x, (slice x).Nonempty → ∃ a b, (x, a) ∈ S ∧ (x, b) ∈ S ∧ volume (slice x) ≤ ofR (b - a) ∧ a ≤ b :=
        fun x hx => by
      obtain ⟨a, ha, hlo⟩ := (hslice_cmp x).exists_isMinOn hx continuousOn_id
      obtain ⟨b, hb, hhi⟩ := (hslice_cmp x).exists_isMaxOn hx continuousOn_id
      exact ⟨a, b, ha, hb, (measure_mono (show slice x ⊆ Icc a b from fun y hy => ⟨hlo hy,
        hhi hy⟩)).trans_eq volume_Icc, hlo hb⟩
    have hslice_le : ∀ x, volume (slice x) ≤ ofR D := fun x => by
      by_cases hx : (slice x).Nonempty
      · obtain ⟨a, b, ha, hb, hv, hab⟩ := hspan x hx
        exact hv.trans (ofL (by have := hdiam (x, b) hb (x, a) ha; nlinarith [sq_nonneg (D - (b - a))]))
      · rw [Set.not_nonempty_iff_eq_empty.mp hx, measure_empty]; exact bot_le
    have hpair : ∀ x₁ x₂ : ℝ, (slice x₁).Nonempty → (slice x₂).Nonempty →
        h x₁ + h x₂ ≤ 2 * sqrt (D ^ 2 - (x₁ - x₂) ^ 2) := fun x₁ x₂ h1 h2 => by
      obtain ⟨a₁, b₁, ha₁, hb₁, hv₁, hab₁⟩ := hspan x₁ h1; obtain ⟨a₂, b₂, ha₂, hb₂, hv₂, hab₂⟩ := hspan x₂ h2
      have hh₁ : h x₁ ≤ b₁ - a₁ := tRl bl hv₁; have hh₂ : h x₂ ≤ b₂ - a₂ := tRl bl hv₂
      have hnn : 0 ≤ h x₁ + h x₂ := add_nonneg tRn tRn; have hsq : ((h x₁ + h x₂) / 2) ^ 2 ≤ D ^ 2 - (x₁ - x₂) ^ 2 := by
        have := plp (by linarith : 0 ≤ (h x₁ + h x₂) / 2)
          (by linarith : (h x₁ + h x₂) / 2 ≤ ((b₁ - a₂) + (b₂ - a₁)) / 2) 2
        nlinarith [sq_nonneg ((b₁ - a₂) - (b₂ - a₁)), hdiam (x₁, b₁) hb₁ (x₂, a₂) ha₂, hdiam (x₂, b₂) hb₂ (x₁, a₁) ha₁]
      have hrt := sqrt_le_sqrt hsq; rw [Real.sqrt_sq bl] at hrt; ln
    have hsym : ∀ t ∈ Icc (0 : ℝ) L, h (x0 + t) + h (x0 - t) ≤ 4 * sqrt ((D / 2) ^ 2 - t ^ 2) := fun t ht => by
      have hrad : 2 * sqrt (D ^ 2 - (2 * t) ^ 2) = 4 * sqrt ((D / 2) ^ 2 - t ^ 2) := by
        rw [show D ^ 2 - (2 * t) ^ 2 = 2 ^ 2 * ((D / 2) ^ 2 - t ^ 2) by ring, sqrt_mul bnm,
          Real.sqrt_sq bnm]; ring
      have hone : ∀ a b : ℝ, (slice a).Nonempty → (slice b).Nonempty → (2 * t) ^ 2 ≤ (a - b) ^ 2 → h a + h b ≤ 4 *
        sqrt ((D / 2) ^ 2 - t ^ 2) := fun a b ha hb hsq => ((hpair a b ha hb).trans (by gcongr)).trans_eq hrad
      by_cases h1 : (slice (x0 + t)).Nonempty
      · by_cases h2 : (slice (x0 - t)).Nonempty
        · exact hone _ _ h1 h2 (by ring_nf; exact le_rfl)
        · have h0 : h (x0 - t) = 0 := (by simp [h, Set.not_nonempty_iff_eq_empty.mp h2]); exact
              (by rw [h0]; linarith [toReal_nonneg (a := volume (slice xmin))] : h (x0 + t) + h (x0 - t) ≤ h (x0 + t) +
                   h xmin).trans
            (hone _ _ h1 ⟨pmin.2, by dsimp [slice]; rwa [← hpmin]⟩ (plp (by linarith [ht.1])
              (by dsimp [x0, L] at ht ⊢; linarith [ht.2]) 2))
      · by_cases h2 : (slice (x0 - t)).Nonempty
        · have h0 : h (x0 + t) = 0 := (by simp [h, Set.not_nonempty_iff_eq_empty.mp h1]); exact
              (by rw [h0]; linarith [toReal_nonneg (a := volume (slice xmax))] : h (x0 + t) + h (x0 - t) ≤ h xmax + h
                   (x0 - t)).trans
            (hone _ _ ⟨pmax.2, by dsimp [slice]; rwa [← hpmax]⟩ h2 (plp (by linarith [ht.1])
              (by dsimp [x0, L] at ht ⊢; linarith [ht.2]) 2))
        · rw [show h (x0 + t) = 0 by simp [h, Set.not_nonempty_iff_eq_empty.mp h1],
            show h (x0 - t) = 0 by simp [h, Set.not_nonempty_iff_eq_empty.mp h2], add_zero]; ps
    have hvol_eq : volume S = ∫⁻ x in Icc (x0 - L) (x0 + L), volume (slice x) ∂volume := by
      rw [Measure.volume_eq_prod, Measure.prod_apply hS.measurableSet]
      have hout : ∀ x ∉ Icc (x0 - L) (x0 + L), volume (Prod.mk x ⁻¹' S) = 0 := fun x hx => by
        have hemp : Prod.mk x ⁻¹' S = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun y hy => by
          have hlo : xmin ≤ x := hxmin_le ⟨(x, y), hy, rfl⟩; have hhi : x ≤ xmax := hxmax_ge ⟨(x, y), hy, rfl⟩
          exact hx ⟨by dsimp [x0, L]; ln, by dsimp [x0, L]; linarith⟩
        rw [hemp, measure_empty]
      rw [← setLIntegral_eq_of_support_subset (fun x hx => by_contra fun hnot => hx (hout x hnot))]; rfl
    have hsplit : ∫⁻ x in Icc (x0 - L) (x0 + L), volume (slice x) ∂volume ≤
        ∫⁻ t in Icc (0 : ℝ) L, (volume (slice (x0 + t)) + volume (slice (x0 - t))) ∂volume := by
      have hpos : ∫⁻ x in Icc x0 (x0 + L), volume (slice x) ∂volume = ∫⁻ t in Icc (0 : ℝ) L,
          volume (slice (x0 + t)) ∂volume := by
        have h1 := (measurePreserving_add_left (volume : Measure ℝ) x0).setLIntegral_comp_preimage_emb
          (measurableEmbedding_addLeft x0) (fun x => volume (slice x)) (Icc x0 (x0 + L))
        rw [show (fun t : ℝ => x0 + t) ⁻¹' Icc x0 (x0 + L) = Icc 0 L by ext t; simp [Set.mem_Icc]] at h1; exact h1.symm
      have hneg : ∫⁻ x in Icc (x0 - L) x0, volume (slice x) ∂volume = ∫⁻ t in Icc (0 : ℝ) L,
          volume (slice (x0 - t)) ∂volume := by
        have hmp : MeasurePreserving (fun t : ℝ => x0 - t) volume volume := by
          convert (measurePreserving_add_left (volume : Measure ℝ) x0).comp (Measure.measurePreserving_neg (volume :
            Measure ℝ)) using 1
          ext t; simp [sub_eq_add_neg]
        have h1 := hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_subLeft x0) (fun x =>
          volume (slice x)) (Icc (x0 - L) x0)
        rw [show (fun t : ℝ => x0 - t) ⁻¹' Icc (x0 - L) x0 = Icc 0 L by
          ext t; simp only [Set.mem_preimage, Set.mem_Icc]
          exact ⟨fun ⟨a, b⟩ => ⟨by ln, by linarith⟩, fun ⟨a, b⟩ => ⟨by ln, by linarith⟩⟩] at h1
        exact h1.symm
      have hmeas_sl : Measurable (fun x : ℝ => volume (slice x)) := by
        have heq : (fun x : ℝ => volume (slice x)) = fun x => ∫⁻ y : ℝ, S.indicator (fun _ => (1 : ℝ≥0∞)) (x,
            y) ∂volume := funext fun x => by
          rw [show (fun y : ℝ => S.indicator (fun _ => (1 : ℝ≥0∞)) (x, y)) = (slice x).indicator (fun _ => (1 : ℝ≥0∞))
              by
            ext y; by_cases hy : (x, y) ∈ S <;> simp [slice, hy], lintegral_indicator (hslice_cmp x).measurableSet,
              setLIntegral_const, one_mul]
        rw [heq]; exact (measurable_const.indicator hS.measurableSet).lintegral_prod_right'
      calc _ ≤ ∫⁻ x in Icc (x0 - L) x0 ∪ Icc x0 (x0 + L), volume (slice x) ∂volume :=
            lintegral_mono_set fun x hx => (le_total x x0).elim (fun hle => Or.inl ⟨hx.1, hle⟩) (fun hge => Or.inr ⟨hge,
              hx.2⟩)
        _ ≤ (∫⁻ x in Icc (x0 - L) x0, volume (slice x) ∂volume) + (∫⁻ x in Icc x0 (x0 + L), volume (slice x) ∂volume) :=
            lintegral_union_le _ _ _
        _ = ∫⁻ t in Icc (0 : ℝ) L, (volume (slice (x0 + t)) + volume (slice (x0 - t))) ∂volume := by
            have hm1 : Measurable (fun t : ℝ => volume (slice (x0 + t))) :=
              hmeas_sl.comp (measurable_const.add measurable_id)
            rw [hneg, hpos, add_comm, ← lintegral_add_left hm1]
    calc volume S = ∫⁻ x in Icc (x0 - L) (x0 + L), volume (slice x) ∂volume := hvol_eq
      _ ≤ ∫⁻ t in Icc (0 : ℝ) L, (volume (slice (x0 + t)) + volume (slice (x0 - t))) ∂volume := hsplit
      _ ≤ ∫⁻ t in Icc (0 : ℝ) L, ofR (4 * sqrt ((D / 2) ^ 2 - t ^ 2)) ∂volume := by
          refine setLIntegral_mono_ae (by fun_prop) (evfa fun t ht => ?_)
          rw [← ofReal_toReal ((hslice_le (x0 + t)).trans_lt ENNReal.ofReal_lt_top).ne,
            ← ofReal_toReal ((hslice_le (x0 - t)).trans_lt ENNReal.ofReal_lt_top).ne,
            ← ofReal_add toReal_nonneg toReal_nonneg]
          exact ofL (hsym t ht)
      _ ≤ ∫⁻ t in Icc (0 : ℝ) (D / 2), ofR (4 * sqrt ((D / 2) ^ 2 - t ^ 2)) ∂volume :=
          lintegral_mono_set (Set.Icc_subset_Icc_right bl)
      _ = ofR (∫ t in (0 : ℝ)..(D / 2), 4 * sqrt ((D / 2) ^ 2 - t ^ 2)) := by
          rw [← ofReal_integral_eq_lintegral_ofReal (Continuous.integrableOn_Icc (by fun_prop)) (evfa fun _ =>
            by ps), Measure.restrict_congr_set Ioc_ae_eq_Icc.symm, intervalIntegral.integral_of_le bl]
      _ = ofR ((πR / 4) * D ^ 2) := by
          rw [intervalIntegral.integral_const_mul, integral_sqrt_sq_sub_sq bl]; congr 1; ring
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]; exact bot_le
private lemma cap_integral_eq {R α : ℝ} (hR : 0 ≤ R) (hα0 : 0 ≤ α) (hα1 : α ≤ Real.pi / 2) :
    ∫ s in (R * cos α)..R, 2 * sqrt (R ^ 2 - s ^ 2) = R ^ 2 * (α - sin (2 * α) / 2) := by
  have hsub : ∫ u in (0 : ℝ)..α, 2 * sqrt (R ^ 2 - (R * cos u) ^ 2) * (-(R * sin u)) = ∫ s in (R * cos 0)..(R * cos α),
    2 * sqrt (R ^ 2 - s ^ 2) := intervalIntegral.integral_comp_mul_deriv (fun u _ =>
    by simpa [mul_neg] using (Real.hasDerivAt_cos u).const_mul R) ((Real.continuous_sin.const_mul R).neg.continuousOn)
    (by fun_prop : Continuous fun s : ℝ => 2 * sqrt (R ^ 2 - s ^ 2))
  rw [Real.cos_zero, mul_one, intervalIntegral.integral_symm (R * cos α) R] at hsub
  have hneg : ∫ s in (R * cos α)..R, 2 * sqrt (R ^ 2 - s ^ 2) =
      ∫ u in (0 : ℝ)..α, 2 * sqrt (R ^ 2 - (R * cos u) ^ 2) * (R * sin u) := by
    have h1 := congrArg Neg.neg hsub; simp only [neg_neg, ← intervalIntegral.integral_neg] at h1
    rw [← h1]; exact intervalIntegral.integral_congr fun u _ => by ring
  rw [hneg]; have hcongr : ∀ u ∈ Set.uIcc (0 : ℝ) α,
      2 * sqrt (R ^ 2 - (R * cos u) ^ 2) * (R * sin u) = R ^ 2 * (1 - cos (2 * u)) := fun u hu => by
    rw [Set.uIcc_of_le hα0] at hu
    have hsin : 0 ≤ sin u := Real.sin_nonneg_of_nonneg_of_le_pi hu.1 (hu.2.trans (by linarith [pi_pos]))
    rw [show R ^ 2 - (R * cos u) ^ 2 = (R * sin u) ^ 2 by nlinarith [Real.sin_sq_add_cos_sq u],
      Real.sqrt_sq (mul_nonneg hR hsin)]
    nlinarith [Real.cos_two_mul' u, Real.sin_sq_add_cos_sq u]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) α, HasDerivAt (fun x : ℝ => x - sin (2 * x) / 2) (1 - cos (2 * u)) u :=
    fun u _ => ((hasDerivAt_id u).sub (((Real.hasDerivAt_sin (2 * u)).comp u
    (by simpa using (hasDerivAt_id u).const_mul 2)).div_const 2)).congr_deriv br
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by fun_prop) _ _), mul_zero,
    Real.sin_zero]; ring
private lemma sin_ge_secant_pi_div_three {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ Real.pi / 3) :
    (3 * sq3 / (2 * πR)) * u ≤ sin u := by
  have hpi : 0 < πR := pi_pos; have hc : ConcaveOn ℝ (Icc 0 (πR / 3)) sin :=
    concaveOn_of_deriv2_nonpos (convex_Icc _ _) Real.continuous_sin.continuousOn
        Real.differentiable_sin.differentiableOn
      (by rw [Real.deriv_sin]; exact Real.differentiable_cos.differentiableOn) fun x hx => by
        simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, Real.deriv_sin,
          Real.deriv_cos, Left.neg_nonpos_iff]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (interior_subset hx).1 ((interior_subset hx).2.trans bl)
  set t := u / (πR / 3)
  have hcomb := hc.2 (Set.left_mem_Icc.mpr bp) (Set.right_mem_Icc.mpr bp) (sub_nonneg.mpr ((div_le_one bp).mpr hu1))
    (by positivity : 0 ≤ t) br
  simp only [smul_eq_mul, mul_zero, zero_add, Real.sin_zero, Real.sin_pi_div_three] at hcomb
  rw [div_mul_cancel₀ u bp] at hcomb
  exact le_trans (by dsimp [t]; rw [show (3 * sqrt 3 / (2 * πR)) * u = u / (πR / 3) * (sqrt 3 / 2) by fs]) hcomb
private lemma plane2_to_prod_mp :
    MeasurePreserving (fun z : Plane2 => (z 0, z 1)) (volume : Measure Plane2) (volume : Measure (ℝ × ℝ)) := by
  have h1 : MeasurePreserving (MeasurableEquiv.toLp (2 : ℝ≥0∞) (Fin 2 → ℝ)).symm volume volume :=
    (PiLp.volume_preserving_toLp (Fin 2)).symm
  exact (volume_preserving_finTwoArrow ℝ).comp h1
/-- **2D Isodiametric Inequality on `Torus2`:** any compact `S ⊆ Torus2` of diameter `D < 1 / 4` has `torusMeas2 S ≤
ENNReal.ofReal ((π / 4) * D^2)`. -/
theorem torus2_isodiametric_ineq {S : Set Torus2} (hS : IsCompact S) {D : ℝ} (hD0 : 0 ≤ D) (hD14 : D < 1 /
    4) (hdiam : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) : tM S ≤ ofR ((πR / 4) * D ^ 2) := by
  by_cases hne : S.Nonempty
  · obtain ⟨x0, hx0⟩ := hne; let S' : Set Torus2 := (-x0 + ·) '' S
    have hS'_cmp : IsCompact S' := hS.image (continuous_const.add continuous_id); have hS'_meas : tM S = tM S' := by
      have hpre : (-x0 + ·) ⁻¹' S' = S := by
        ext z; simp only [Set.mem_preimage, Set.mem_image, S']
        exact ⟨fun ⟨y, hy, h⟩ => (add_left_cancel h) ▸ hy, fun hz => ⟨z, hz, rfl⟩⟩
      rw [← hpre, (torusMeas2_measurePreserving_add_left (-x0)).measure_preimage
        hS'_cmp.measurableSet.nullMeasurableSet]
    have hS'_ball : S' ⊆ cB (0 : Torus2) D := by
      rintro _ ⟨y, hy, rfl⟩; dsimp only
      rw [mem_closedBall, dist_eq_norm, sub_zero, show -x0 + y = y - x0 by abel, ← dist_eq_norm]
      exact hdiam y hy x0 hx0
    let P : Set Plane2 := toTorus2 ⁻¹' S' ∩ cB (0 : Plane2) D
    have hP_cmp : IsCompact P := (isCompact_closedBall (0 : Plane2) D).inter_left (hS'_cmp.isClosed.preimage
      continuous_toTorus2)
    have hP_eq : liftPlane2 ⁻¹' P = S' := by
      ext z; simp only [Set.mem_preimage, mem_inter_iff, P, toTorus2_liftPlane2, mem_closedBall, dist_zero_right]
      refine ⟨fun h => h.1, fun hz => ⟨hz, ?_⟩⟩
      have h2 := norm_toTorus2_eq_of_mem (liftPlane2_mem_centeredSq2 z); rw [toTorus2_liftPlane2] at h2
      simpa [mem_closedBall, dist_zero_right, h2] using hS'_ball hz
    have hvol_eq : tM S' = volume P := by
      rw [← hP_eq, measurePreserving_liftPlane2.measure_preimage hP_cmp.measurableSet.nullMeasurableSet,
        Measure.restrict_apply hP_cmp.measurableSet, inter_eq_left.mpr fun z hz => closedBall_zero_subset_centeredSq2
          (by linarith) hz.2]
    let Q : Set (ℝ × ℝ) := (fun z : Plane2 => (z 0, z 1)) '' P
    have hQ_cmp : IsCompact Q := hP_cmp.image ((PiLp.continuous_apply 2 _ 0).prodMk (PiLp.continuous_apply 2 _ 1))
    have hQ_vol : volume P = volume Q := by
      have hpre : (fun z : Plane2 => (z 0, z 1)) ⁻¹' Q = P := by
        ext z; simp only [Set.mem_preimage, Set.mem_image, Q]; exact ⟨fun ⟨w, hw, heq⟩ =>
            (by ext i; fin_cases i; exact congrArg Prod.fst heq; exact congrArg Prod.snd heq : w = z) ▸ hw,
          fun hz => ⟨z, hz, rfl⟩⟩
      rw [← hpre, plane2_to_prod_mp.measure_preimage hQ_cmp.measurableSet.nullMeasurableSet]
    have hQ_diam : ∀ p ∈ Q, ∀ q ∈ Q, (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 ≤ D ^ 2 := by
      rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩; have hzw_tor : dist (toTorus2 z) (toTorus2 w) ≤ D := by
        obtain ⟨a, ha, hza⟩ := hz.1; obtain ⟨b, hb, hwb⟩ := hw.1
        rw [← hza, ← hwb, dist_eq_norm, show (-x0 + a) - (-x0 + b) = a - b by abel, ← dist_eq_norm]
        exact hdiam a ha b hb
      have hsub_lt : ∀ i : Fin 2, |z i - w i| < 1 / 2 := fun i =>
        (abs_sub (z i) (w i)).trans_lt (by
          have h1 : |z i| ≤ D := (PiLp.norm_apply_le z i).trans (by simpa [mem_closedBall, dist_zero_right] using hz.2)
          have h2 : |w i| ≤ D := (PiLp.norm_apply_le w i).trans (by simpa [mem_closedBall, dist_zero_right] using hw.2)
          ln)
      rw [dist_toTorus2_eq_of_coord_lt hsub_lt, PiLp.norm_eq_of_L2, Fin.sum_univ_two] at hzw_tor
      have := plp (sqrt_nonneg _) hzw_tor 2
      simpa [Real.norm_eq_abs, sq_abs, sq_sqrt (by positivity : 0 ≤ (z 0 - w 0) ^ 2 + (z 1 - w 1) ^ 2)] using this
    rw [hS'_meas, hvol_eq, hQ_vol]; exact plane2_isodiametric_ineq hQ_cmp hD0 hQ_diam
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]; exact bot_le
private lemma plane2_cap_volume_eq {R : ℝ} (hR : 0 < R) (v : Plane2) (hv0 : 0 < ‖v‖) (hd_le : ‖v‖ / 2 ≤ R) :
    volume {u : Plane2 | ‖u‖ < R ∧ ‖v‖ ^ 2 / 2 ≤ inn2 u v} =
      ofR (R ^ 2 * (arccos (‖v‖ / (2 * R)) - sin (2 * arccos (‖v‖ / (2 * R))) / 2)) := by
  set L := ‖v‖; set d := L / 2; set c := v 0 / L; set s := v 1 / L; have hcs : c ^ 2 + s ^ 2 = 1 := by
    have hLsq : v 0 ^ 2 + v 1 ^ 2 = L ^ 2 := (plane2_norm_sq v).symm; dsimp [c, s]; fs; exact hLsq
  let rotFun (u : Plane2) : Plane2 := WithLp.toLp 2 ![c * u 0 - s * u 1, s * u 0 + c * u 1]
  let rotInv (u : Plane2) : Plane2 := WithLp.toLp 2 ![c * u 0 + s * u 1, -s * u 0 + c * u 1]
  let U : Plane2 ≃ₗᵢ[ℝ] Plane2 :=
    { toFun := rotFun, invFun := rotInv
      map_add' := fun x y => by ext i; fin_cases i <;> simp [rotFun] <;> ring
      map_smul' := fun a x => by ext i; fin_cases i <;> simp [rotFun] <;> ring
      left_inv := fun x => by
        ext i; fin_cases i <;> simp [rotFun, rotInv]
        · rw [show c * (c * x 0 - s * x 1) + s * (s * x 0 + c * x 1) = (c ^ 2 + s ^ 2) * x 0 by ring, hcs, one_mul]
        · rw [show -(s * (c * x 0 - s * x 1)) + c * (s * x 0 + c * x 1) = (c ^ 2 + s ^ 2) * x 1 by ring, hcs, one_mul]
      right_inv := fun x => by
        ext i; fin_cases i <;> simp [rotFun, rotInv]
        · rw [show c * (c * x 0 + s * x 1) - s * (-(s * x 0) + c * x 1) = (c ^ 2 + s ^ 2) * x 0 by ring, hcs, one_mul]
        · rw [show s * (c * x 0 + s * x 1) + c * (-(s * x 0) + c * x 1) = (c ^ 2 + s ^ 2) * x 1 by ring, hcs, one_mul]
      norm_map' := fun x => by
        rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
        congr 1; simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, rotFun, Matrix.cons_val_zero,
          Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
        rw [show (c * x 0 - s * x 1) ^ 2 + (s * x 0 + c * x 1) ^ 2 = (c ^ 2 + s ^ 2) * (x 0 ^ 2 + x 1 ^ 2)
          by ring, hcs, one_mul] }
  let S : Set Plane2 := {u : Plane2 | ‖u‖ < R ∧ L ^ 2 / 2 ≤ inn2 u v}
  have hmS : MS S := (measurableSet_lt continuous_norm.measurable mCn).inter (measurableSet_le mCn
    (by fun_prop : Measurable fun u : Plane2 => inn2 u v))
  let T : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < R ^ 2 ∧ d ≤ p.1}
  have hmT : MS T := (measurableSet_lt (by fun_prop : Measurable fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) mCn).inter
    (measurableSet_le mCn measurable_fst)
  have hpre : U ⁻¹' S = (fun z : Plane2 => (z 0, z 1)) ⁻¹' T := by
    ext u; simp only [Set.mem_preimage, mem_ofPred_eq, S, T]; have hnorm : ‖U u‖ < R ↔ u 0 ^ 2 + u 1 ^ 2 < R ^ 2 := by
      rw [U.norm_map, PiLp.norm_eq_of_L2, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
      exact ⟨fun h => by have := pow_lt_pow_left₀ h (sqrt_nonneg _) (by norm_num : 2 ≠ 0); rwa [sq_sqrt bp] at this,
        fun h => by rwa [Real.sqrt_lt' hR]⟩
    have hinner : inn2 (U u) v = L * u 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial, U, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk, rotFun, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [show v 0 = c * L by dsimp [c]; fs, show v 1 = s * L by dsimp [s]; fs]
      rw [show c * L * (c * u 0 - s * u 1) + s * L * (s * u 0 + c * u 1) = (c ^ 2 + s ^ 2) * (L * u 0)
        by ring, hcs, one_mul]
    rw [hnorm, hinner]
    exact and_congr_right fun _ => ⟨fun h => by dsimp [d]; nl, fun h => by dsimp [d] at h; nlinarith⟩
  rw [show volume S = volume T by rw [← U.measurePreserving.measure_preimage hmS.nullMeasurableSet, hpre,
    plane2_to_prod_mp.measure_preimage hmT.nullMeasurableSet], Measure.volume_eq_prod, Measure.prod_apply hmT]
  have hsec : ∀ x : ℝ, volume (Prod.mk x ⁻¹' T) =
      (Icc d R).indicator (fun x => ofR (2 * sqrt (R ^ 2 - x ^ 2))) x := fun x => by
    by_cases hx : x ∈ Ico d R
    · have hxcc : x ∈ Icc d R := ⟨hx.1, hx.2.le⟩; rw [indicator_of_mem hxcc]
      have hsq : 0 < R ^ 2 - x ^ 2 := by nlinarith [hx.1, hx.2, show 0 ≤ d by ps]
      have hpre_x : Prod.mk x ⁻¹' T = Ioo (-sqrt (R ^ 2 - x ^ 2)) (sqrt (R ^ 2 - x ^ 2)) := by
        ext y; simp only [Set.mem_preimage, mem_ofPred_eq, T, Set.mem_Ioo, hx.1, and_true]
        refine ⟨fun hy => abs_lt.mp (sq_lt_sq.mp (by rw [sq_sqrt hsq.le]; ln) |>.trans_eq (abs_of_pos (sqrt_pos.mpr
          hsq))), fun ⟨h1, h2⟩ => ?_⟩
        have h4 := pow_lt_pow_left₀ (abs_lt.mpr ⟨h1, h2⟩) (abs_nonneg y) (by norm_num : 2 ≠ 0)
        rw [sq_abs, sq_sqrt hsq.le] at h4; ln
      rw [hpre_x, volume_Ioo]; congr 1; ring
    · by_cases hxR : x = R
      · have hemp : Prod.mk R ⁻¹' T = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun y hy =>
          by nlinarith [hy.1, sq_nonneg y]
        rw [hxR, indicator_of_mem (Set.right_mem_Icc.mpr hd_le), sub_self, Real.sqrt_zero, mul_zero,
          ENNReal.ofReal_zero, hemp, measure_empty]
      · have hnot : x ∉ Icc d R := fun h => hx ⟨h.1, lt_of_le_of_ne h.2 hxR⟩
        have hemp : Prod.mk x ⁻¹' T = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun y hy => hnot ⟨hy.2,
          by nlinarith [hy.1, sq_nonneg y, show 0 ≤ d by ps]⟩
        rw [indicator_of_notMem hnot, hemp, measure_empty]
  simp_rw [hsec]
  rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal (Continuous.integrableOn_Icc
    (by fun_prop)) (evfa fun _ => by ps), Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le hd_le]
  set α := arccos (L / (2 * R)); have hcos : R * cos α = d := by
    rw [Real.cos_arccos (by linarith [show (0 : ℝ) ≤ L / (2 * R) by ps]) ((div_le_one bp).mpr
      (by dsimp [d] at hd_le; ln))]; dsimp [d]; fs
  rw [← hcos, cap_integral_eq hR.le (Real.arccos_nonneg _) (Real.arccos_le_pi_div_two.mpr bp)]
/-- **Thue's 2D Circle Packing Theorem on `Torus2` (Fejes Tóth truncated Voronoi proof):** any finite `r`-separated set
`I ⊆ Torus2` (`0 < r < 1 / 5`) satisfies `|I| * (√3 / 2) * r^2 ≤ 1`. -/
theorem torus2_thue_packing_card_le {I : Finset Torus2} {r : ℝ} (hr0 : 0 < r) (hr15 : r < 1 / 5) (hsep : ∀ x ∈ I,
    ∀ y ∈ I, x ≠ y → r < dist x y) : (I.card : ℝ) * ((sq3 / 2) * r ^ 2) ≤ 1 := by
  set R0 := r / sq3; have hsq3 : (0 : ℝ) < sq3 := sqrt_pos.mpr bnm; have hR0_pos : 0 < R0 := bp
  have h2R0_lt : 2 * R0 < 1 / 4 := by
    have h1 : (8 / 5 : ℝ) < sq3 := (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8 / 5)).symm.trans_lt (Real.sqrt_lt_sqrt bnm
      bnm)
    dsimp [R0]; rw [mul_div_assoc', div_lt_iff₀ hsq3]; nl
  let W (x : Torus2) : Set Torus2 := ball x R0 ∩ ⋂ y ∈ I.erase x, {u : Torus2 | dist u x < dist u y}
  have hmW : ∀ x ∈ I, MS (W x) := fun x _ => measurableSet_ball.inter (MeasurableSet.biInter (countable_toSet _) fun y
    _ => measurableSet_lt (continuous_id.dist continuous_const).measurable (continuous_id.dist
    continuous_const).measurable)
  have hdisj : (I : Set Torus2).PairwiseDisjoint W := fun x hx y hy hxy =>
    disjoint_left.mpr fun u hux huy => by
      have h1 : dist u x < dist u y := Set.mem_iInter₂.mp hux.2 y (mem_erase.mpr ⟨hxy.symm, hy⟩)
      have h2 : dist u y < dist u x := Set.mem_iInter₂.mp huy.2 x (mem_erase.mpr ⟨hxy, hx⟩); ln
  have heach : ∀ x ∈ I, ofR ((sq3 / 2) * r ^ 2) ≤ tM (W x) := by
    intro x hx; let Nx : Finset Torus2 := (I.erase x).filter fun y => dist x y < 2 * R0
    let v (y : Torus2) : Plane2 := liftPlane2 (y - x); have hv_norm : ∀ y ∈ Nx, ‖v y‖ = dist x y := fun y _ => by
      have h := norm_toTorus2_eq_of_mem (liftPlane2_mem_centeredSq2 (y - x))
      rw [toTorus2_liftPlane2] at h; rw [dist_eq_norm, norm_sub_rev]; exact h.symm
    have hv_gt : ∀ y ∈ Nx, r < ‖v y‖ := fun y hy => by
      rw [hv_norm y hy]; exact hsep x hx y (Finset.mem_of_mem_erase (fMp hy).1) (Finset.ne_of_mem_erase (fMp hy).1).symm
    have hv_lt : ∀ y ∈ Nx, ‖v y‖ < 2 * R0 := fun y hy => by rw [hv_norm y hy]; exact (fMp hy).2
    have hv_diff_gt : ∀ y ∈ Nx, ∀ z ∈ Nx, y ≠ z → r < ‖v y - v z‖ := fun y hy z hz hyz =>
      (hsep y (Finset.mem_of_mem_erase (fMp hy).1) z (Finset.mem_of_mem_erase (fMp hz).1) hyz).trans_le
        ((show dist y z = dist (toTorus2 (v y)) (toTorus2 (v z)) by
          simp only [v, toTorus2_liftPlane2, dist_eq_norm, sub_sub_sub_cancel_right]).le.trans (dist_toTorus2_le _ _))
    let Cap (y : Torus2) : Set Plane2 := {u : Plane2 | ‖u‖ < R0 ∧ ‖v y‖ ^ 2 / 2 ≤ inn2 u (v y)}
    have hCap_disj : ∀ y ∈ Nx, ∀ z ∈ Nx, y ≠ z → Disjoint (Cap y) (Cap z) := fun y hy z hz hyz =>
      disjoint_left.mpr fun u huy huz => by
        have hlt_sub : ∀ w : Plane2, ‖w‖ ^ 2 / 2 ≤ inn2 u w → ‖u - w‖ < R0 := fun w hw => by
          have : ‖u - w‖ ^ 2 ≤ ‖u‖ ^ 2 := by rw [norm_sub_sq_real]; ln
          exact (by nlinarith [norm_nonneg (u - w), norm_nonneg u] : ‖u - w‖ ≤ ‖u‖).trans_lt huy.1
        set a := u; set b := u - v y; set c := u - v z
        have hid : ‖a - b‖ ^ 2 + ‖b - c‖ ^ 2 + ‖c - a‖ ^ 2 + ‖a + b + c‖ ^ 2 = 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
          simp only [plane2_norm_sq, PiLp.sub_apply, PiLp.add_apply]; ring
        have hab : r < ‖a - b‖ := by rw [show a - b = v y by dsimp [a, b]; abel]; exact hv_gt y hy
        have hca : r < ‖c - a‖ := by rw [show c - a = -v z by dsimp [c, a]; abel, norm_neg]; exact hv_gt z hz
        have hbc : r < ‖b - c‖ :=
          by rw [show b - c = v z - v y by dsimp [b, c]; abel, norm_sub_rev]; exact hv_diff_gt y hy z hz hyz
        have hRsq : 3 * R0 ^ 2 = r ^ 2 := by dsimp [R0]; rw [div_pow, sq_sqrt bnm]; ring
        nlinarith [sq_nonneg ‖a + b + c‖, huy.1, hlt_sub (v y) huy.2, hlt_sub (v z) huz.2, norm_nonneg a, norm_nonneg b,
          norm_nonneg c]
    let α (y : Torus2) : ℝ := arccos (‖v y‖ / (2 * R0)); have hα_bd : ∀ y ∈ Nx, 0 < α y ∧ α y ≤ πR / 6 := fun y hy => by
      have h2 : sq3 / 2 ≤ ‖v y‖ / (2 * R0) := (ldi bp).mpr
        (by linarith [hv_gt y hy, show sqrt 3 / 2 * (2 * R0) = r by dsimp [R0]; fs])
      refine ⟨Real.arccos_pos.mpr ((div_lt_one bp).mpr (hv_lt y hy)), ?_⟩; rw [show πR / 6 = arccos (sqrt 3 / 2) by
        rw [← Real.cos_pi_div_six, Real.arccos_cos bp (by linarith [pi_pos])]]
      exact Real.arccos_le_arccos h2
    have hsum_α : ∑ y ∈ Nx, α y ≤ πR := by
      have : Fact (0 < 2 * πR) := ⟨by positivity⟩; let uDir (θ : ℝ) : Plane2 := WithLp.toLp 2 ![cos θ, sin θ]
      let Arc (y : Torus2) : Set (AC2π) := {t | ‖v y‖ / (2 * R0) < inn2 (uDir (equivIoc (2 * πR) 0 t).1) (v y) / ‖v y‖}
      have hArc_disj : (Nx : Set Torus2).PairwiseDisjoint Arc := fun y hy z hz hyz =>
        disjoint_left.mpr fun t hty htz => by
          set θ := (equivIoc (2 * πR) 0 t).1
          have hlt_in : ∀ w ∈ Nx, θ ∈ {t : ℝ | ‖v w‖ / (2 * R0) < inn2 (uDir t) (v w) / ‖v w‖} →
              ‖v w‖ ^ 2 / 2 < R0 * inn2 (uDir θ) (v w) := fun w hw ht =>
                by have := (div_lt_div_iff₀ bp (hr0.trans (hv_gt w hw))).mp ht; nl
          have hy' := hlt_in y hy hty; have hz' := hlt_in z hz htz
          have hLy := hr0.trans (hv_gt y hy); have hLz := hr0.trans (hv_gt z hz)
          have hiy_pos : 0 < R0 * inn2 (uDir θ) (v y) := lt_trans bp hy'
          have hiz_pos : 0 < R0 * inn2 (uDir θ) (v z) := lt_trans bp hz'
          set q := max ((‖v y‖ ^ 2 / 2) / (R0 * inn2 (uDir θ) (v y))) ((‖v z‖ ^ 2 / 2) / (R0 * inn2 (uDir θ) (v z)))
          have hq1 : q < 1 := max_lt ((div_lt_one hiy_pos).mpr hy') ((div_lt_one hiz_pos).mpr hz')
          set s := (q + 1) / 2; have hs0 : 0 < s := by have : 0 ≤ q := le_max_of_le_left bp; dsimp [s]; ln
          set w : Plane2 := (s * R0) • uDir θ; have hw_norm : ‖w‖ < R0 := by
            have hu : ‖uDir θ‖ = 1 :=
              by rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]; simp [uDir, Real.norm_eq_abs, sq_abs,
                  Real.cos_sq_add_sin_sq]
            rw [norm_smul, Real.norm_of_nonneg bp, hu, mul_one]; dsimp [s]; nl
          exact disjoint_left.mp (hCap_disj y hy z hz hyz)
            ⟨hw_norm,
              by rw [real_inner_smul_left]; nlinarith [(dli hiy_pos).mp ((le_max_left _ _).trans (by dsimp [s]; linarith
                                                                                                      : q ≤ s))]⟩
            ⟨hw_norm,
              by rw [real_inner_smul_left]; nlinarith [(dli hiz_pos).mp ((le_max_right _ _).trans (by dsimp [s];
                                                                                                       linarith : q ≤
              s))]⟩
      have hmArc : ∀ y ∈ Nx, MS (Arc y) := fun y _ => by
        have hm1 : Measurable fun t : AC2π => (equivIoc (2 * πR) 0 t).1 :=
          measurable_subtype_coe.comp (AddCircle.measurableEquivIoc (2 * πR) 0).measurable
        have hm2 : Measurable fun t : AC2π => uDir (equivIoc (2 * πR) 0 t).1 :=
          (WithLp.measurable_toLp 2 (Fin 2 → ℝ)).comp (measurable_pi_iff.mpr fun i =>
            by fin_cases i; exact Real.continuous_cos.measurable.comp hm1; exact Real.continuous_sin.measurable.comp
                hm1)
        exact measurableSet_lt mCn ((continuous_inner.comp (continuous_id.prodMk (continuous_const : Continuous fun _ :
          Plane2 => v y))).measurable.comp hm2 |>.div_const _)
      have hArc_vol : ∀ y ∈ Nx, volume (Arc y) = ofR (2 * α y) := fun y hy => by
        have hLy : 0 < ‖v y‖ := hr0.trans (hv_gt y hy); let zc : ℂ := ⟨v y 0 / ‖v y‖, v y 1 / ‖v y‖⟩
        have hzc_norm : ‖zc‖ = 1 := by
          rw [Complex.norm_def, Complex.normSq_apply]
          simpa [sq] using congrArg sqrt (show (v y 0 / ‖v y‖) ^ 2 + (v y 1 / ‖v y‖) ^ 2 = 1
            by fs; exact (plane2_norm_sq (v y)).symm)
        set θy := Complex.arg zc; have hinner_eq : ∀ θ : ℝ, inn2 (uDir θ) (v y) / ‖v y‖ = cos (θ - θy) := fun θ => by
          have hzc0 : zc ≠ 0 := fun h => by rw [h, norm_zero] at hzc_norm; norm_num at hzc_norm
          have hcos_y : cos θy = v y 0 / ‖v y‖ := by simpa [θy, zc, hzc_norm] using Complex.cos_arg hzc0
          have hsin_y : sin θy = v y 1 / ‖v y‖ := by simpa [θy, zc, hzc_norm] using Complex.sin_arg zc
          rw [PiLp.inner_apply, Fin.sum_univ_two]
          simp only [RCLike.inner_apply, conj_trivial, uDir, Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [Real.cos_sub, hcos_y, hsin_y]; fs
        let A0 : Set (AC2π) := (↑) '' Ioo (-(α y)) (α y)
        have hcoe_eq : ∀ (a : ℝ) (s : AC2π), (((equivIoc (2 * πR) a s).1 : ℝ) : AC2π) = s := fun a s =>
          (equivIoc (2 * πR) a).symm_apply_apply s
        have hα' := hα_bd y hy; have hA0_eq : ((θy : AC2π) + ·) ⁻¹' Arc y = A0 := by
          ext t; simp only [Set.mem_preimage, mem_ofPred_eq, Arc, hinner_eq, A0, Set.mem_image, Set.mem_Ioo]
          have hcos_eq : cos ((equivIoc (2 * πR) 0 ((θy : AC2π) + t)).1 - θy) = cos (equivIoc (2 * πR) (-πR) t).1 := by
            have hmod : ((((equivIoc (2 * πR) 0 ((θy : AC2π) + t)).1 - θy : ℝ)) : AC2π) = t :=
              by rw [QuotientAddGroup.mk_sub, hcoe_eq]; abel
            obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp (hmod.trans (hcoe_eq _
              _).symm)); simp only [zsmul_eq_mul] at hk
            rw [show (equivIoc (2 * πR) 0 ((θy : AddCircle (2 * πR)) + t)).1 - θy = (equivIoc (2 * πR) (-πR) t).1 +
              ((-k : ℤ) : ℝ) * (2 * πR) by push_cast; ln, Real.cos_add_int_mul_two_pi]
          rw [hcos_eq]; set u := (equivIoc (2 * πR) (-πR) t).1
          have hu_mem : u ∈ Ioc (-πR) πR :=
            by simpa [show -πR + 2 * πR = πR by ring] using (equivIoc (2 * πR) (-πR) t).2
          rw [← Real.cos_arccos (by linarith [show (0 : ℝ) ≤ ‖v y‖ / (2 * R0) by ps]) ((div_le_one bp).mpr (hv_lt y
            hy).le)]
          refine ⟨fun hlt => ⟨u, abs_lt.mp (by_contra fun hge => by
            push Not at hge
            have hle := Real.strictAntiOn_cos.antitoneOn ⟨hα'.1.le, hα'.2.trans (by linarith [pi_pos])⟩ ⟨abs_nonneg u,
              abs_le.mpr ⟨hu_mem.1.le, hu_mem.2⟩⟩ hge
            rw [Real.cos_abs] at hle; ln), hcoe_eq (-πR) t⟩, fun ⟨w, ⟨hw1, hw2⟩, hwt⟩ => by
            subst hwt; rw [show u = w
              by simpa [u] using congrArg Subtype.val (AddCircle.equivIoc_coe_eq (p := 2 * πR) (a := -πR) ⟨by linarith
                                                                                                               [hα'.2,
              pi_pos], by linarith [hα'.2, pi_pos]⟩), ← Real.cos_abs w]
            exact Real.strictAntiOn_cos ⟨abs_nonneg w, (abs_lt.mpr ⟨hw1, hw2⟩).le.trans (hα'.2.trans
              (by linarith [pi_pos]))⟩ ⟨hα'.1.le, hα'.2.trans (by linarith [pi_pos])⟩ (abs_lt.mpr ⟨hw1, hw2⟩)⟩
        have hvol_A0 : volume A0 = ofR (2 * α y) := by
          have hpre : (equivIoc (2 * πR) (-πR)) ⁻¹' (Subtype.val ⁻¹' Ioo (-(α y)) (α y)) = A0 := by
            ext t; simp only [Set.mem_preimage, Set.mem_Ioo, A0, Set.mem_image]
            exact ⟨fun h => ⟨_, h, hcoe_eq (-πR) t⟩, fun ⟨w, ⟨hw1, hw2⟩, hwt⟩ => hwt ▸ by
              rw [congrArg Subtype.val (AddCircle.equivIoc_coe_eq (p := 2 * πR) (a :=
                -πR) ⟨by linarith [hα'.2, pi_pos], by linarith [hα'.2, pi_pos]⟩)]; exact ⟨hw1, hw2⟩⟩
          rw [← hpre, (measurePreserving_equivIoc (2 * πR) (a := -πR)).measure_preimage (measurableSet_Ioo.preimage
              measurable_subtype_coe).nullMeasurableSet,
            (measurePreserving_subtype_coe (μa := (volume : Measure ℝ)) (measurableSet_Ioc (a := -πR) (b :=
              -πR + 2 * πR))).measure_preimage measurableSet_Ioo.nullMeasurableSet,
            Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr (show Ioo (-α y) (α y) ⊆ Ioc (-πR) (-πR + 2 *
              πR) from fun w hw => ⟨by linarith [hw.1, hα'.2, pi_pos], by linarith [hw.2, hα'.2, pi_pos]⟩),
            volume_Ioo]; congr 1; ring
        rw [← (measurePreserving_add_left (volume : Measure (AddCircle (2 * πR))) (θy : AddCircle (2 *
          πR))).measure_preimage (hmArc y hy).nullMeasurableSet, hA0_eq, hvol_A0]
      have hvol_univ : volume (Set.univ : Set (AC2π)) = ofR (2 * πR) := by
        rw [← preimage_univ (f := equivIoc (2 * πR) 0), (measurePreserving_equivIoc (2 * πR) (a :=
          0)).measure_preimage MeasurableSet.univ.nullMeasurableSet, ← preimage_univ (f := Subtype.val),
          (measurePreserving_subtype_coe (μa := (volume : Measure ℝ)) (measurableSet_Ioc (a := (0 : ℝ)) (b :=
          0 + 2 * πR))).measure_preimage MeasurableSet.univ.nullMeasurableSet,
          Measure.restrict_apply MeasurableSet.univ, univ_inter, volume_Ioc, zero_add, sub_zero]
      have htot : ∑ y ∈ Nx, ofR (2 * α y) ≤ ofR (2 * πR) :=
        ((sum_congr rfl fun y hy => (hArc_vol y hy).symm).trans (measure_biUnion_finset hArc_disj hmArc).symm).trans_le
          ((measure_mono (Set.subset_univ _)).trans_eq hvol_univ)
      rw [← ofReal_sum_of_nonneg fun y hy => by linarith [(hα_bd y hy).1], ofReal_le_ofReal_iff bp, ← mul_sum] at htot
      ln
    let B0 : Set Plane2 := ball (0 : Plane2) R0; let A : Set Plane2 := B0 \ ⋃ y ∈ Nx, Cap y
    have hmCap : ∀ y ∈ Nx, MeasurableSet (Cap y) := fun y _ => (measurableSet_lt continuous_norm.measurable
      measurable_const).inter (measurableSet_le measurable_const
      (by fun_prop : Measurable fun u : Plane2 => @inner ℝ Plane2 _ u (v y)))
    have hmA : MeasurableSet A := measurableSet_ball.diff (MeasurableSet.biUnion (countable_toSet _) hmCap)
    have hA_sub : A ⊆ centeredSq2 := fun z hz => closedBall_zero_subset_centeredSq2 bl (Metric.ball_subset_closedBall
      hz.1)
    have hA_map : ∀ z ∈ A, toTorus2 z ∈ (x + ·) ⁻¹' W x := fun z ⟨hzB, hzN⟩ => by
      have hzx : dist (x + toTorus2 z) x = ‖z‖ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_toTorus2_eq_of_mem (hA_sub ⟨hzB, hzN⟩)]
      refine ⟨by rw [mem_ball, hzx]; exact mem_ball_zero_iff.mp hzB, Set.mem_iInter₂.mpr fun y hy => ?_⟩
      rw [mem_ofPred_eq, hzx]; by_cases hyN : y ∈ Nx
      · have hlt_inner : @inner ℝ Plane2 _ z (v y) < ‖v y‖ ^ 2 / 2 :=
          by_contra fun hge => hzN (mem_biUnion hyN ⟨mem_ball_zero_iff.mp hzB, not_lt.mp hge⟩)
        have hnorm_lt : ‖z‖ < ‖z - v y‖ := by
          have : ‖z‖ ^ 2 < ‖z - v y‖ ^ 2 := by rw [norm_sub_sq_real]; ln
          nlinarith [norm_nonneg z, norm_nonneg (z - v y)]
        have hsub_lt : ∀ i : Fin 2, |z i - v y i| < 1 / 2 := fun i =>
          (abs_sub (z i) (v y i)).trans_lt (by
            have h1 : |z i| < R0 := (PiLp.norm_apply_le z i).trans_lt (mem_ball_zero_iff.mp hzB)
            have h2 : |v y i| < 2 * R0 := (PiLp.norm_apply_le (v y) i).trans_lt (hv_lt y hyN); ln)
        have hdist_eq : dist (x + toTorus2 z) y = ‖z - v y‖ := by
          rw [show dist (x + toTorus2 z) y = dist (toTorus2 z) (toTorus2 (v y)) by
            simp only [dist_eq_norm, v, toTorus2_liftPlane2]; congr 1; abel]
          exact dist_toTorus2_eq_of_coord_lt hsub_lt
        rwa [hdist_eq]
      · have hge2 : 2 * R0 ≤ dist x y := by_contra fun hlt => hyN (mem_filter.mpr ⟨hy, not_le.mp hlt⟩)
        have htri := dist_triangle x (x + toTorus2 z) y; rw [dist_comm x (x + toTorus2 z), hzx] at htri
        linarith [mem_ball_zero_iff.mp hzB]
    have hvol_W : volume A ≤ torusMeas2 (W x) := by
      simpa [(torusMeas2_measurePreserving_add_left x).measure_preimage (hmW x hx).nullMeasurableSet]
        using volume_le_torusMeas2_of_toTorus2_mapsTo hA_sub hmA hA_map
    have hvol_B0 : volume B0 = ofR (πR * R0 ^ 2) := by
      have hcb_le : volume (closedBall (0 : Plane2) R0) ≤ volume B0 := by
        have hcb : volume (closedBall (0 : Plane2) R0) ≤ volume B0 + volume (Metric.sphere (0 : Plane2) R0) :=
          (Metric.ball_union_sphere (x := (0 : Plane2)) (ε := R0)).symm ▸ measure_union_le B0 (Metric.sphere (0 :
            Plane2) R0)
        simpa [Measure.addHaar_sphere volume (0 : Plane2) R0] using hcb
      rw [le_antisymm (measure_mono Metric.ball_subset_closedBall) hcb_le, EuclideanSpace.volume_closedBall_fin_two,
        ← ofReal_pow hR0_pos.le, ← ofReal_mul bp, mul_comm]
    have hvol_caps : volume (⋃ y ∈ Nx, Cap y) ≤ ofR (R0 ^ 2 * (πR - 3 * sqrt 3 / 2)) := by
      have hfac_nn : 0 ≤ 1 - 3 * sqrt 3 / (2 * πR) :=
        by rw [sub_nonneg, div_le_one bp]; nlinarith [sq3sq, hsq3, pi_gt_three]
      have hcap_le : ∀ y ∈ Nx, volume (Cap y) ≤ ofR (R0 ^ 2 * (1 - 3 * sqrt 3 / (2 * πR)) * α y) := fun y hy => by
        rw [plane2_cap_volume_eq hR0_pos (v y) (hr0.trans (hv_gt y hy)) (by linarith [hv_lt y hy])]
        refine ofReal_le_ofReal ?_
        have hsin := sin_ge_secant_pi_div_three (u := 2 * α y) (by linarith [(hα_bd y hy).1])
          (by linarith [(hα_bd y hy).2])
        nlinarith [sq_nonneg R0, show (3 * sqrt 3 / (2 * πR)) * (2 * α y) / 2 = (3 * sqrt 3 / (2 * πR)) * α y by ring]
      refine (measure_biUnion_finset_le Nx Cap).trans ((sum_le_sum hcap_le).trans ?_)
      rw [← ofReal_sum_of_nonneg fun y hy => mul_nonneg (mul_nonneg (sq_nonneg R0) hfac_nn) (hα_bd y hy).1.le,
        ← mul_sum]
      exact ofReal_le_ofReal ((mml hsum_α (mul_nonneg (sq_nonneg R0) hfac_nn)).trans_eq (by fs))
    have hfinB : volume B0 ≠ ⊤ := hvol_B0 ▸ ofReal_ne_top
    have hfinA : volume A ≠ ⊤ := ne_top_of_le_ne_top hfinB (measure_mono sdiff_subset)
    have hfinC : volume (⋃ y ∈ Nx, Cap y) ≠ ⊤ := ne_top_of_le_ne_top ofReal_ne_top hvol_caps
    have htr := toReal_mono (ENNReal.add_ne_top.mpr ⟨hfinA, hfinC⟩) ((measure_mono fun z hz =>
      by by_cases h : z ∈ ⋃ y ∈ Nx, Cap y; exact Or.inr h; exact Or.inl ⟨hz, h⟩).trans (measure_union_le _ _))
    rw [ENNReal.toReal_add hfinA hfinC, hvol_B0, toReal_ofReal bp] at htr
    have hpi3 : 3 * sqrt 3 / 2 < πR := by nlinarith [sq3sq, pi_gt_three, hsq3]
    have hC_r := toReal_le_of_le_ofReal (by nlinarith [sq_nonneg R0]) hvol_caps
    have hRsq : (3 * sqrt 3 / 2) * R0 ^ 2 = (sqrt 3 / 2) * r ^ 2 := by dsimp [R0]; rw [div_pow, sq_sqrt bnm]; ring
    exact (by rw [← ofReal_toReal hfinA]; exact ofReal_le_ofReal bl : ofR ((sqrt 3 / 2) * r ^ 2) ≤ volume A).trans
      hvol_W
  have hsum_le : ∑ x ∈ I, ofR ((sqrt 3 / 2) * r ^ 2) ≤ 1 := (sum_le_sum heach).trans ((measure_biUnion_finset hdisj
    hmW).symm.trans_le ((measure_mono (Set.subset_univ _)).trans_eq measure_univ))
  rw [sum_const, nsmul_eq_mul, ← ofReal_natCast, ← ofReal_mul (nnn _), of1, ofReal_le_ofReal_iff zero_le_one]
    at hsum_le; exact hsum_le
private lemma measurable_int_floor : Measurable (Int.floor : ℝ → ℤ) :=
  measurable_to_countable' fun (z : ℤ) => by
    rw [show (Int.floor : ℝ → ℤ) ⁻¹' {z} = Ico (z : ℝ) ((z : ℝ) + 1) by
      ext x; simp only [Set.mem_preimage, mem_singleton_iff, Set.mem_Ico, Int.floor_eq_iff]]
    exact measurableSet_Ico
private lemma tendsto_Cn_exp_neg2log {C : ℝ} (hC : 0 < C) {f : ℕ → ℝ} (hf0 : ∀ n, 0 ≤ f n) (hle : ∀ᶠ n : ℕ in atTop,
    f n ≤ (C * (n : ℝ)) * exp (-2 * log (n : ℝ))) : Tendsto f atTop (𝓝 0) := by
  refine squeeze_zero' (evfa hf0) ?_ (Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_right _ (log C)
    (Filter.tendsto_neg_atTop_atBot.comp (Real.tendsto_log_atTop.comp nAt))))
  filter_upwards [hle, evge 2] with n hfn hn2; have hnp : (0 : ℝ) < n := npos bo
  refine hfn.trans_eq ?_; dsimp only [Function.comp_apply]; rw [exp_add, exp_log hC, exp_neg, exp_log hnp,
    show -2 * log (n : ℝ) = -log (n : ℝ) + -log (n : ℝ) by ring,
    exp_add, exp_neg, exp_log hnp]; fs
/-! ### Section 3C: Dense McDiarmid '03 (`χ / ω → 2 √3 / π`) -/
private lemma dense_omega_lower_bound {n : ℕ} {r η : ℝ} (hr0 : 0 < r) (hr12 : r < 1 / 2) (hη0 : 0 < η) (hη1 : η ≤
    1) : rM n {X : Fin n → Torus2 | (ωG (tG X r) : ℝ) ≤ (1 - η) * ((n : ℝ) * ((πR / 4) * r ^ 2))} ≤ ofR (exp (-(η ^ 2 *
    ((n : ℝ) * ((πR / 4) * r ^ 2)) / 4))) := by
  let D : Set Torus2 := cB (0 : Torus2) (r / 2); have hp : tM D = ofR ((πR / 4) * r ^ 2) := by
    rw [torusMeas2_closedBall_eq (0 : Torus2) bp bl]; congr 1; ring
  have hp1 : (πR / 4) * r ^ 2 ≤ 1 := by have := pi_lt_four; nlinarith [sq_nonneg r]
  have hsub : {X : Fin n → Torus2 | (ωG (tG X r) : ℝ) ≤ (1 - η) * ((n : ℝ) * ((πR / 4) * r ^ 2))} ⊆
      {X : Fin n → Torus2 | ((Fu.filter fun u : Fin n => X u ∈ D).card : ℝ) ≤ (1 - η) * ((n : ℝ) * ((πR / 4) *
        r ^ 2))} :=
    fun X hX => by
      have hcl : (Fu.filter fun u : Fin n => X u ∈ D).card ≤ ωG (tG X r) :=
        le_sup (f := Finset.card) (fMpr ⟨fMu _, fun u hu v hv huv => ⟨huv, by
          have hu' : dist (X u) 0 ≤ r / 2 := mem_closedBall.mp (fMp hu).2
          have hv' : dist (X v) 0 ≤ r / 2 := mem_closedBall.mp (fMp hv).2
          have htri := dist_triangle (X u) 0 (X v); rw [dist_comm 0 (X v)] at htri; linarith⟩⟩)
      have hX' : (ωG (tG X r) : ℝ) ≤ (1 - η) * ((n : ℝ) * ((πR / 4) * r ^ 2)) := hX
      exact (Nat.cast_le.mpr hcl).trans hX'
  exact (measure_mono hsub).trans (pi_count_lower_le tM n isClosed_closedBall.measurableSet bp le_rfl hp1 hη0.le hη1 hp)
private def closedCell (K : ℕ) (a b : ℤ) : Set Torus2 := toTorus2 '' {z : Plane2 | z 0 ∈ Icc ((a : ℝ) / K) (((a +
    1 : ℤ) : ℝ) / K) ∧ z 1 ∈ Icc ((b : ℝ) / K) (((b + 1 : ℤ) : ℝ) / K)}
private lemma isCompact_closedCell (K : ℕ) (a b : ℤ) : IsCompact (closedCell K a b) := by
  let R : Set (Fin 2 → ℝ) := upi fun i =>
    if i = 0 then Icc ((a : ℝ) / K) (((a + 1 : ℤ) : ℝ) / K) else Icc ((b : ℝ) / K) (((b + 1 : ℤ) : ℝ) / K)
  have hR : IsCompact R := isCompact_univ_pi fun i => by split_ifs <;> exact isCompact_Icc
  have heq : {z : Plane2 | z 0 ∈ Icc ((a : ℝ) / K) (((a + 1 : ℤ) : ℝ) / K) ∧
      z 1 ∈ Icc ((b : ℝ) / K) (((b + 1 : ℤ) : ℝ) / K)} = (WithLp.toLp 2) '' R := by
    ext z; simp only [mem_ofPred_eq, Set.mem_image, R, Set.mem_pi, Set.mem_univ, true_implies]
    exact ⟨fun ⟨h0, h1⟩ => ⟨z.ofLp, fun i => by fin_cases i; exact h0; exact h1, rfl⟩, fun ⟨f, hf, hfz⟩ =>
      hfz ▸ ⟨by simpa using hf 0, by simpa using hf 1⟩⟩
  rw [closedCell, heq, ← Set.image_comp]
  exact hR.image (continuous_toTorus2.comp (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)))
private lemma closedCell_diam_le {K : ℕ} (hK : 0 < K) (a b : ℤ) {x y : Torus2}
    (hx : x ∈ closedCell K a b) (hy : y ∈ closedCell K a b) : dist x y ≤ sqrt 2 / K := by
  obtain ⟨z, ⟨hz0, hz1⟩, rfl⟩ := hx; obtain ⟨w, ⟨hw0, hw1⟩, rfl⟩ := hy; refine (dist_toTorus2_le z w).trans ?_
  have hK0 : (0 : ℝ) < K := npos hK; rw [Int.cast_add, Int.cast_one, add_div] at hz0 hw0 hz1 hw1
  have h0 : |z 0 - w 0| ≤ 1 / (K : ℝ) := abs_sub_le_iff.mpr ⟨by linarith [hz0.2, hw0.1], by linarith [hw0.2, hz0.1]⟩
  have h1 : |z 1 - w 1| ≤ 1 / (K : ℝ) := abs_sub_le_iff.mpr ⟨by linarith [hz1.2, hw1.1], by linarith [hw1.2, hz1.1]⟩
  rw [dist_eq_norm, PiLp.norm_eq_of_L2, Fin.sum_univ_two]; simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  have hsq : (z 0 - w 0) ^ 2 + (z 1 - w 1) ^ 2 ≤ (sqrt 2 / K) ^ 2 := by
    rw [div_pow, sq_sqrt bnm]
    have s0 : (z 0 - w 0) ^ 2 ≤ (1 / (K : ℝ)) ^ 2 := by rw [← sq_abs]; exact plp (abs_nonneg _) h0 2
    have s1 : (z 1 - w 1) ^ 2 ≤ (1 / (K : ℝ)) ^ 2 := by rw [← sq_abs]; exact plp (abs_nonneg _) h1 2
    linarith [show (1 / (K : ℝ)) ^ 2 + (1 / (K : ℝ)) ^ 2 = 2 / (K : ℝ) ^ 2 by ring]
  exact (sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq bp)
private lemma exists_closedCell_mem {K : ℕ} (hK : 0 < K) (x : Torus2) : ∃ a b : Fin K, x ∈ closedCell K a.1 b.1 := by
  have hK0 : (0 : ℝ) < K := npos hK; let u : Fin 2 → ℝ := fun i => (AddCircle.equivIco (1 : ℝ) 0 (x i)).1
  have hu : ∀ i, u i ∈ Ico (0 : ℝ) 1 := fun i => by simpa [u] using (AddCircle.equivIco (1 : ℝ) 0 (x i)).2
  let c : Fin 2 → Fin K := fun i => ⟨nF (K * u i),
    (Nat.floor_lt (mul_nonneg hK0.le (hu i).1)).mpr (by nlinarith [(hu i).2])⟩
  have hmem : ∀ i, u i ∈ Icc (((c i).1 : ℝ) / K) ((((c i).1 : ℤ) + 1 : ℤ) / (K : ℝ)) := fun i => by
    constructor
    · rw [dli hK0, mul_comm]; exact Nat.floor_le (mul_nonneg hK0.le (hu i).1)
    · rw [ldi hK0, mul_comm]; push_cast; exact (Nat.lt_floor_add_one _).le
  refine ⟨c 0, c 1, WithLp.toLp 2 ![u 0, u 1], ⟨by simpa using hmem 0, by simpa using hmem 1⟩, ?_⟩; ext i; fin_cases i
  · exact (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply (x 0)
  · exact (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply (x 1)
private lemma exists_offset_cell_of_dist {K M : ℕ} (hK : 0 < K) {r : ℝ} (_hr0 : 0 < r) (_hr14 : r < 1 /
    4) (hKM : (K : ℝ) * r + 2 ≤ M) {a0 b0 : Fin K} {x y : Torus2} (hx : x ∈ closedCell K a0.1 b0.1) (hxy : dist x y ≤
    r) : ∃ da db : Fin (2 * M + 1), y ∈ closedCell K ((a0.1 : ℤ) + (da.1 : ℤ) - M) ((b0.1 : ℤ) + (db.1 : ℤ) - M) := by
  have hK0 : (0 : ℝ) < K := npos hK; obtain ⟨zx, ⟨hz0, hz1⟩, rfl⟩ := hx
  let v : Plane2 := liftPlane2 (y - toTorus2 zx); have hv_norm : ‖v‖ = dist (toTorus2 zx) y := by
    rw [dist_comm, dist_eq_norm, ← norm_toTorus2_eq_of_mem (liftPlane2_mem_centeredSq2 _), toTorus2_liftPlane2]
  let w : Plane2 := zx + v; have hw_eq : toTorus2 w = y := by
    ext i; simp only [w, toTorus2, PiLp.add_apply, QuotientAddGroup.mk_add]
    have hvi : ((v i : ℝ) : AC1) = (y - toTorus2 zx) i := by
      simpa [toTorus2, v] using congrFun (congrArg WithLp.ofLp (toTorus2_liftPlane2 (y - toTorus2 zx))) i
    rw [hvi]; simp [toTorus2]
  have hcoord : ∀ (i : Fin 2) (c0 : Fin K),
      zx i ∈ Icc ((c0.1 : ℝ) / K) (((c0.1 + 1 : ℤ) : ℝ) / K) →
      ∃ d : Fin (2 * M + 1), w i ∈ Icc ((((c0.1 : ℤ) + (d.1 : ℤ) - M : ℤ) : ℝ) / K)
        (((((c0.1 : ℤ) + (d.1 : ℤ) - M) + 1 : ℤ) : ℝ) / K) := fun i c0 hzi => by
    let c1 : ℤ := Int.floor ((K : ℝ) * w i)
    have hvi : |v i| ≤ r := (PiLp.norm_apply_le v i).trans (hv_norm.le.trans hxy)
    have hzxi : (c0.1 : ℝ) ≤ (K : ℝ) * zx i ∧ (K : ℝ) * zx i ≤ (c0.1 : ℝ) + 1 := by
      push_cast at hzi
      exact ⟨(dli hK0).mp hzi.1 |>.trans_eq (mul_comm _ _), (mul_comm _ _).trans_le ((ldi hK0).mp hzi.2)⟩
    have hkv : |(K : ℝ) * v i| ≤ (K : ℝ) * r := by rw [abs_mul, abs_of_pos hK0]; exact mml hvi hK0.le
    have hdiff : (K : ℝ) * w i = (K : ℝ) * zx i + (K : ℝ) * v i := by simp [w, mul_add]
    have hbd : |(c1 : ℝ) - (c0.1 : ℝ)| ≤ (M : ℝ) := abs_le.mpr
      ⟨by linarith [(abs_le.mp hkv).1, Int.lt_floor_add_one ((K : ℝ) * w i)],
       by linarith [(abs_le.mp hkv).2, Int.floor_le ((K : ℝ) * w i)]⟩
    have hint : -(M : ℤ) ≤ c1 - c0.1 ∧ c1 - c0.1 ≤ M := by
      have ⟨h1, h2⟩ := abs_le.mp hbd
      exact ⟨by emc (by push_cast; linarith : -(M : ℝ) ≤ ((c1 - c0.1 : ℤ) : ℝ)),
        by emc (by push_cast; linarith : ((c1 - c0.1 : ℤ) : ℝ) ≤ (M : ℝ))⟩
    refine ⟨⟨(c1 - c0.1 + M).toNat, by omega⟩, ?_⟩
    rw [show ((c0.1 : ℤ) + (((c1 - c0.1 + M).toNat : ℤ)) - M) = c1 by omega]
    exact ⟨(dli hK0).mpr (by rw [mul_comm]; exact Int.floor_le _), (ldi hK0).mpr
      (by rw [mul_comm]; push_cast; exact (Int.lt_floor_add_one _).le)⟩
  obtain ⟨da, hda⟩ := hcoord 0 a0 hz0; obtain ⟨db, hdb⟩ := hcoord 1 b0 hz1; exact ⟨da, db, w, ⟨hda, hdb⟩, hw_eq⟩
private lemma dense_omega_upper_bound {n m : ℕ} (hm : 1 ≤ m) {r η : ℝ} (hr0 : 0 < r)
    (hD14 : r * (1 + 3 / (m : ℝ)) < 1 / 4) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hm_eta : (1 + 3 / (m : ℝ)) ^ 2 ≤ 1 + η / 3) :
    let K := nC ((m : ℝ) / r); let M := m + 3
    rM n {X : Fin n → Torus2 | (1 + η) * ((n : ℝ) * ((πR / 4) * r ^ 2)) ≤ (ωG (tG X r) : ℝ)} ≤
      ofR (((K : ℝ) ^ 2 * (2 : ℝ) ^ ((2 * M + 1) ^ 2)) *
        exp (-((η / 2) ^ 2 * ((n : ℝ) * ((πR / 4) * (r * (1 + 3 / (m : ℝ))) ^ 2)) / 6))) := by
  intro K M; have hm0 : (0 : ℝ) < m := npos bo
  have hK_ge : (m : ℝ) / r ≤ K := Nat.le_ceil _
  have hK_pos : 0 < K := Nat.ceil_pos.mpr bp; have hK0 : (0 : ℝ) < K := npos hK_pos
  have hKM : (K : ℝ) * r + 2 ≤ M := by
    have hlt : (K : ℝ) < (m : ℝ) / r + 1 := Nat.ceil_lt_add_one bp
    have h1 : (K : ℝ) * r < m + r := by nlinarith [div_mul_cancel₀ (m : ℝ) hr0.ne']
    have hr1 : r < 1 := (by nlinarith [show (0 : ℝ) ≤ 3 / (m : ℝ) by ps]); dsimp [M]; push_cast; ln
  set D := r * (1 + 3 / (m : ℝ)); have hD0 : 0 < D := bp; set q := (πR / 4) * D ^ 2; have hq0 : 0 < q := bp
  have hq1 : q ≤ 1 := (by have := pi_lt_four; dsimp [q]; nl); by_cases hn0 : n = 0
  · subst hn0; refine prob_le_one.trans ?_; rw [of1]; refine ofL ?_
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_div, neg_zero, exp_zero, mul_one]
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := by emc hK_pos
    nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := (2 * M + 1) ^ 2)]
  have hn_pos : (0 : ℝ) < n := npos (Nat.pos_of_ne_zero hn0)
  let idx := (Fin K × Fin K) × Finset (Fin (2 * M + 1) × Fin (2 * M + 1)); let U (p : idx) : Set Torus2 :=
    ⋃ d ∈ p.2, closedCell K ((p.1.1.1 : ℤ) + (d.1.1 : ℤ) - M) ((p.1.2.1 : ℤ) + (d.2.1 : ℤ) - M)
  let good : Finset idx := Fu.filter fun p => tM (U p) ≤ ofR q
  have hsub : {X : Fin n → Torus2 | (1 + η) * ((n : ℝ) * ((πR / 4) * r ^ 2)) ≤ (ωG (tG X r) : ℝ)} ⊆
      ⋃ p ∈ good, {X : Fin n → Torus2 |
        (1 + η / 2) * ((n : ℝ) * q) ≤ ((Fu.filter fun u : Fin n => X u ∈ U p).card : ℝ)} := by
    intro X hX; have hX' : (1 + η) * ((n : ℝ) * ((πR / 4) * r ^ 2)) ≤ (ωG (tG X r) : ℝ) := hX
    have hne_cl : 0 < ωG (tG X r) := Nat.cast_pos.mp (lt_of_lt_of_le bp hX')
    obtain ⟨C, hCmem, hCcard⟩ := Finset.exists_mem_eq_sup (Fu.filter fun S : Finset (Fin n) =>
      (tG X r).IsClique (S : Set (Fin n))) ⟨∅, fMpr ⟨fMu _, fun _ h => absurd h (Finset.notMem_empty _)⟩⟩ Finset.card
    have hC_cl : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → (tG X r).Adj u v := (fMp hCmem).2
    obtain ⟨u0, hu0⟩ := card_pos.mp (by rw [← hCcard]; exact hne_cl)
    obtain ⟨a0, b0, hx0⟩ := exists_closedCell_mem hK_pos (X u0)
    have hoff : ∀ u ∈ C, ∃ d : Fin (2 * M + 1) × Fin (2 * M + 1),
        X u ∈ closedCell K ((a0.1 : ℤ) + (d.1.1 : ℤ) - M) ((b0.1 : ℤ) + (d.2.1 : ℤ) - M) := fun u hu => by
      have hdist : dist (X u0) (X u) ≤ r := by
        by_cases heq : u0 = u; · rw [heq, dist_self]; exact hr0.le
        · exact (hC_cl u0 hu0 u hu heq).2
      obtain ⟨da, db, hmem⟩ := exists_offset_cell_of_dist hK_pos hr0 (by nlinarith [show (0 : ℝ) ≤ 3 / (m : ℝ) by ps])
        hKM hx0 hdist
      exact ⟨(da, db), hmem⟩
    let A : Finset (Fin (2 * M + 1) × Fin (2 * M + 1)) :=
      Fu.filter fun d => ∃ u ∈ C, X u ∈ closedCell K ((a0.1 : ℤ) + (d.1.1 : ℤ) - M) ((b0.1 : ℤ) + (d.2.1 : ℤ) - M)
    let p : idx := ((a0, b0), A); refine mem_biUnion (fMpr ⟨fMu p, ?_⟩) ?_
    · refine torus2_isodiametric_ineq (A.isCompact_biUnion fun d _ => isCompact_closedCell K _ _) hD0.le hD14 fun x hx y
        hy => ?_
      obtain ⟨d1, hd1, hx1⟩ := Set.mem_iUnion₂.mp hx; obtain ⟨d2, hd2, hy2⟩ := Set.mem_iUnion₂.mp hy
      obtain ⟨u1, hu1, hXu1⟩ := (fMp hd1).2; obtain ⟨u2, hu2, hXu2⟩ := (fMp hd2).2
      have h12 : dist (X u1) (X u2) ≤ r := by
        by_cases heq : u1 = u2; · rw [heq, dist_self]; exact hr0.le
        · exact (hC_cl u1 hu1 u2 hu2 heq).2
      have hsq2 : 2 * (sqrt 2 / K) ≤ 3 * r / m := by
        have hinv : 1 / (K : ℝ) ≤ r / m :=
          by rw [div_le_div_iff₀ hK0 hm0, one_mul]; exact (dli hr0).mp hK_ge |>.trans_eq (mul_comm _ _)
        have : 2 * sqrt 2 < 3 := by nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sqrt_nonneg 2]
        nlinarith [show (0 : ℝ) ≤ 1 / (K : ℝ)
          by ps, show 2 * (sqrt 2 / K) = (2 * sqrt 2) * (1 / K) by ring, show 3 * (r / m) = 3 * r / m by ring]
      linarith [closedCell_diam_le hK_pos _ _ hx1 hXu1, closedCell_diam_le hK_pos _ _ hXu2 hy2,
        dist_triangle x (X u1) y, dist_triangle (X u1) (X u2) y, show D = r + 3 * r / (m : ℝ) by dsimp [D]; ring]
    · have hC_sub : C ⊆ Fu.filter fun u : Fin n => X u ∈ U p := fun u hu => by
        obtain ⟨d, hd⟩ := hoff u hu; exact fMpr ⟨fMu _, mem_biUnion (fMpr ⟨fMu _, u, hu, hd⟩) hd⟩
      have hcard_le : (ωG (tG X r) : ℝ) ≤ ((Fu.filter fun u : Fin n => X u ∈ U p).card : ℝ) := Nat.cast_le.mpr
        (by unfold cliqueNumber; rw [hCcard]; exact Finset.card_le_card hC_sub)
      have hq_le : q ≤ (1 + η / 3) * ((πR / 4) * r ^ 2) :=
        by dsimp [q, D]; rw [mul_pow]; nlinarith [show (0 : ℝ) ≤ (πR / 4) * r ^ 2 by ps]
      have hcoef : (1 + η / 2) * ((n : ℝ) * q) ≤ (1 + η) * ((n : ℝ) * ((πR / 4) * r ^ 2)) :=
        (by gcongr : _ ≤ (1 + η / 2) * ((n : ℝ) * ((1 + η / 3) * ((πR / 4) * r ^ 2)))).trans <|
        (by ring : _ = ((1 + η / 2) * (1 + η / 3)) * ((n : ℝ) * ((πR / 4) * r ^ 2))).trans_le (mmr bnl bp)
      exact hcoef.trans (hX'.trans hcard_le)
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le good _).trans ?_)
  have heach : ∀ p ∈ good, rM n {X : Fin n → Torus2 |
        (1 + η / 2) * ((n : ℝ) * q) ≤ ((Fu.filter fun u : Fin n => X u ∈ U p).card : ℝ)} ≤
      ofR (exp (-((η / 2) ^ 2 * ((n : ℝ) * q) / 6))) := fun p hp => by
    have hle : tM (U p) ≤ ofR q := (fMp hp).2
    exact pi_count_upper_le tM n (p.2.isCompact_biUnion fun d _ => isCompact_closedCell K _ _).measurableSet tRn (tRl
      hq0.le hle) hq1 bl bl (ofReal_toReal (ne_top_of_le_ne_top ofReal_ne_top hle)).symm
  refine (sum_le_sum heach).trans ?_; rw [sum_const, nsmul_eq_mul, ← ofReal_natCast, ← ofReal_mul (nnn _)]
  refine ofL (mmr ((Nat.cast_le.mpr (Finset.card_le_univ _)).trans_eq ?_) (exp_nonneg _))
  simp only [idx, card_prod, cfin, Fintype.card_finset, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; ring
private lemma dense_chi_lower_deterministic {n : ℕ} {r : ℝ} (hr0 : 0 < r) (hr15 : r < 1 / 5)
    (X : Fin n → Torus2) : (sq3 / 2) * ((n : ℝ) * r ^ 2) ≤ (χG (tG X r) : ℝ) := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  obtain ⟨S, hSmem, hScard⟩ := Finset.exists_mem_eq_sup (Fu.filter fun S : Finset (Fin n) => ∀ u ∈ S, ∀ v ∈ S,
    ¬(tG X r).Adj u v) ⟨∅, fMpr ⟨fMu _, fun _ h => absurd h (Finset.notMem_empty _)⟩⟩ Finset.card
  have hSind : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → r < dist (X u) (X v) := fun u hu v hv huv => by_contra fun hle =>
    (fMp hSmem).2 u hu v hv ⟨huv, not_lt.mp hle⟩
  have hinj : Set.InjOn X (S : Set (Fin n)) := fun u hu v hv hEq =>
    by_contra fun huv => by have hlt := hSind u hu v hv huv; rw [hEq, dist_self] at hlt; ln
  have hpack := torus2_thue_packing_card_le hr0 hr15 fun x hx y hy hxy => by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    exact hSind u hu v hv fun h => hxy (congrArg X h)
  rw [Finset.card_image_of_injOn hinj, ← hScard] at hpack
  have hprod : (n : ℝ) ≤ (αG (tG X r) : ℝ) * (χG (tG X r) : ℝ) := by emc card_le_indep_mul_chromatic (tG X r)
  have h1 := mml hprod (by positivity : (0 : ℝ) ≤ (sq3 / 2) * r ^ 2); have h2 := mmr hpack (nnn (χG (tG X r)))
  have h3 : (sq3 / 2) * ((n : ℝ) * r ^ 2) ≤ ((αG (tG X r) : ℝ) * ((sq3 / 2) * r ^ 2)) * (χG (tG X r) : ℝ) := bl
  exact h3.trans (by unfold independenceNumber; simpa using h2)
private def shearCell (A B M : ℕ) (k : Fin A) (l : Fin (2 * B)) (p q : Fin M) : Set Torus2 :=
  {x : Torus2 |
    let u0 := (eI0 (x 0)).1; let u1 := (eI0 (x 1)).1
    (2 * B : ℝ) * u1 ∈ Ioc ((l.1 : ℝ) + (q.1 : ℝ) / M) ((l.1 : ℝ) + ((q.1 + 1 : ℕ) : ℝ) / M) ∧
    ((A : ℝ) * u0 - (B : ℝ) * u1 - ↑(Int.floor ((A : ℝ) * u0 - (B : ℝ) * u1))) ∈ Ico ((p.1 : ℝ) / M) (((p.1 +
      1 : ℕ) : ℝ) / M) ∧
    Int.floor ((A : ℝ) * u0 - (B : ℝ) * u1) % (A : ℤ) = (k.1 : ℤ)}
private lemma measurableSet_shearCell (A B M : ℕ) (k : Fin A) (l : Fin (2 * B)) (p q : Fin M) :
    MS (shearCell A B M k l p q) := by
  have hmc : ∀ i : Fin 2, Measurable fun x : Torus2 => (eI0 (x i)).1 := fun i =>
    measurable_subtype_coe.comp ((AddCircle.measurableEquivIoc (1 : ℝ) 0).measurable.comp (PiLp.continuous_apply 2 _
      i).measurable)
  have hms : Measurable fun x : Torus2 => (A : ℝ) * (eI0 (x 0)).1 - (B : ℝ) * (eI0 (x 1)).1 :=
    (measurable_const.mul (hmc 0)).sub (measurable_const.mul (hmc 1))
  have hmfl := measurable_int_floor.comp hms
  exact (measurableSet_Ioc.preimage (measurable_const.mul (hmc 1))).inter ((measurableSet_Ico.preimage (hms.sub
    (measurable_from_top.comp hmfl))).inter ((measurableSet_singleton _).preimage ((measurable_from_top : Measurable
    (· % (A : ℤ))).comp hmfl)))
private lemma torusMeas2_shearCell_eq {A B M : ℕ} (hA : 0 < A) (hB : 0 < B) (hM : 0 < M) (k : Fin A) (l : Fin (2 *
    B)) (p q : Fin M) : tM (shearCell A B M k l p q) = ofR (1 / (2 * (A : ℝ) * B * M ^ 2)) := by
  have hA0 : (0 : ℝ) < A := npos hA; have hB0 : (0 : ℝ) < B := npos hB; have hM0 : (0 : ℝ) < M := npos hM
  let S : Set (ℝ × ℝ) := {u | u.1 ∈ Ioc (0 : ℝ) 1 ∧ u.2 ∈ Ioc (0 : ℝ) 1 ∧
    (2 * B : ℝ) * u.2 ∈ Ioc ((l.1 : ℝ) + (q.1 : ℝ) / M) ((l.1 : ℝ) + ((q.1 + 1 : ℕ) : ℝ) / M) ∧
    ((A : ℝ) * u.1 - (B : ℝ) * u.2 - ↑(Int.floor ((A : ℝ) * u.1 - (B : ℝ) * u.2))) ∈ Ico ((p.1 : ℝ) / M) (((p.1 +
      1 : ℕ) : ℝ) / M) ∧
    Int.floor ((A : ℝ) * u.1 - (B : ℝ) * u.2) % (A : ℤ) = (k.1 : ℤ)}
  have hmS : MS S := by
    have hms : Measurable fun u : ℝ × ℝ => (A : ℝ) * u.1 - (B : ℝ) * u.2 := (measurable_const.mul measurable_fst).sub
      (measurable_const.mul measurable_snd)
    have hmfl := measurable_int_floor.comp hms
    exact (measurableSet_Ioc.preimage measurable_fst).inter ((measurableSet_Ioc.preimage measurable_snd).inter
      ((measurableSet_Ioc.preimage (measurable_const.mul measurable_snd)).inter ((measurableSet_Ico.preimage (hms.sub
      (measurable_from_top.comp hmfl))).inter ((measurableSet_singleton _).preimage ((measurable_from_top : Measurable
      (· % (A : ℤ))).comp hmfl)))))
  have hvol_eq : tM (shearCell A B M k l p q) = (volume : Measure (ℝ × ℝ)) S := by
    have h1d : MeasurePreserving (fun t : AC1 => (eI0 t).1)
        volume (volume.restrict (Ioc (0 : ℝ) 1)) := by
      simpa [zero_add, Function.comp_def] using (measurePreserving_subtype_coe (μa := (volume : Measure ℝ))
        (measurableSet_Ioc (a := (0 : ℝ)) (b := 0 + 1))).comp (measurePreserving_equivIoc (1 : ℝ) (a := 0))
    have hbase : MeasurePreserving (fun x : Torus2 => (x 0, x 1)) tM (volume.prod volume) :=
      (MeasureTheory.volume_preserving_finTwoArrow (AC1)).comp ⟨(PiLp.continuous_ofLp 2 _).measurable, by
        unfold torusMeas2
        rw [Measure.map_map (PiLp.continuous_ofLp 2 _).measurable (PiLp.continuous_toLp 2 _).measurable]
        exact Measure.map_id⟩
    have hpre : (fun x : Torus2 => ((eI0 (x 0)).1, (eI0 (x 1)).1)) ⁻¹' S =
        shearCell A B M k l p q := by
      ext x; simp only [Set.mem_preimage, mem_ofPred_eq, S, shearCell]
      have h0 : (eI0 (x 0)).1 ∈ Ioc (0 : ℝ) 1 := by simpa using (eI0 (x 0)).2
      have h1 : (eI0 (x 1)).1 ∈ Ioc (0 : ℝ) 1 := (by simpa using (eI0 (x 1)).2); simp [h0, h1]
    have hmp1 : MeasurePreserving (fun x : Torus2 => ((eI0 (x 0)).1, (eI0 (x 1)).1)) tM ((volume.restrict (Ioc (0 : ℝ)
      1)).prod (volume.restrict (Ioc (0 : ℝ) 1))) := (h1d.prod h1d).comp hbase
    rw [← hpre, hmp1.measure_preimage hmS.nullMeasurableSet, Measure.prod_restrict, Measure.restrict_apply hmS,
      inter_eq_left.mpr (show S ⊆ Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1 from fun u hu => ⟨hu.1, hu.2.1⟩),
      Measure.volume_eq_prod]
  rw [hvol_eq, Measure.volume_eq_prod, Measure.prod_apply_symm hmS]
  let Iy : Set ℝ := Ioc (((l.1 : ℝ) + (q.1 : ℝ) / M) / (2 * B)) (((l.1 : ℝ) + ((q.1 + 1 : ℕ) : ℝ) / M) / (2 * B))
  have hIy_sub : Iy ⊆ Ioc (0 : ℝ) 1 := fun y hy => by
    have hl : (l.1 : ℝ) + 1 ≤ 2 * B := by emc l.2
    have hq : ((q.1 + 1 : ℕ) : ℝ) / M ≤ 1 := (div_le_one hM0).mpr (by emc q.2)
    exact ⟨lt_of_le_of_lt bp hy.1, hy.2.trans ((div_le_one bp).mpr bl)⟩
  have hsec : ∀ y : ℝ, volume ((fun x => (x, y)) ⁻¹' S) = Iy.indicator (fun _ => ofR (1 / ((A : ℝ) * M))) y := fun y =>
      by
    by_cases hy : y ∈ Iy
    · rw [indicator_of_mem hy]; have hy01 : y ∈ Ioc (0 : ℝ) 1 := hIy_sub hy
      have hty : (2 * B : ℝ) * y ∈ Ioc ((l.1 : ℝ) + (q.1 : ℝ) / M) ((l.1 : ℝ) + ((q.1 + 1 : ℕ) : ℝ) / M) :=
        ⟨(div_lt_iff₀ bp).mp hy.1 |>.trans_eq (mul_comm _ _), (mul_comm _ _).trans_le ((ldi bp).mp hy.2)⟩
      let P : Set ℝ := {s | (s - ↑(Int.floor s)) ∈ Ico ((p.1 : ℝ) / M) (((p.1 + 1 : ℕ) : ℝ) / M) ∧ Int.floor s % (A : ℤ)
        = (k.1 : ℤ)}
      have hmP : MS P := (measurableSet_Ico.preimage (measurable_id.sub (measurable_from_top.comp
        measurable_int_floor))).inter ((measurableSet_singleton _).preimage ((measurable_from_top : Measurable (· % (A :
        ℤ))).comp measurable_int_floor))
      let T : Set ℝ := Ioc (-(B : ℝ) * y) ((A : ℝ) - (B : ℝ) * y) ∩ P
      have hpre_x : (fun x => (x, y)) ⁻¹' S = (fun x : ℝ => (A : ℝ) * x - (B : ℝ) * y) ⁻¹' T := by
        ext x; simp only [Set.mem_preimage, mem_ofPred_eq, S, T, P, mem_inter_iff, hy01, hty, true_and]
        exact and_congr_left fun _ => ⟨fun ⟨h0, h1⟩ => ⟨by nl, by nlinarith⟩, fun ⟨h0, h1⟩ => ⟨by nl, by nlinarith⟩⟩
      have hper_int : ∀ (z : ℤ) (s : ℝ), s + (z : ℝ) * (A : ℝ) ∈ P ↔ s ∈ P := fun z s => by
        simp only [mem_ofPred_eq, P]; have hfl : Int.floor (s + (z : ℝ) * (A : ℝ)) = Int.floor s + z * (A : ℤ) := by
          rw [show (z : ℝ) * (A : ℝ) = ((z * (A : ℤ) : ℤ) : ℝ) by push_cast; rfl, Int.floor_add_intCast]
        rw [hfl, Int.add_mul_emod_self_right]; push_cast; ring_nf
      let qA : ℤ := Int.ceil ((B : ℝ) * y / A); let c : ℝ := -(B : ℝ) * y + (qA : ℝ) * (A : ℝ)
      have hc0 : 0 ≤ c := by have := (dli hA0).mp (Int.le_ceil ((B : ℝ) * y / A)); dsimp [c, qA]; ln
      have hcA : c < (A : ℝ) := by
        have := (lt_div_iff₀ hA0).mp
          (by linarith [Int.ceil_lt_add_one ((B : ℝ) * y / A)] : (qA : ℝ) - 1 < (B : ℝ) * y / A)
        dsimp [c, qA]; ln
      have hshift : ∀ (a b : ℝ) (z : ℤ), volume (Ioc (a + (z : ℝ) * (A : ℝ)) (b + (z : ℝ) * (A : ℝ)) ∩ P) =
          volume (Ioc a b ∩ P) := fun a b z => by
        have hpre_z : (· + (z : ℝ) * (A : ℝ)) ⁻¹' (Ioc (a + (z : ℝ) * (A : ℝ)) (b + (z : ℝ) * (A : ℝ)) ∩ P) =
            Ioc a b ∩ P := by
          ext s; simp only [Set.mem_preimage, mem_inter_iff, Set.mem_Ioc, hper_int]
          exact ⟨fun ⟨⟨h1, h2⟩, hP⟩ => ⟨⟨by ln, by linarith⟩, hP⟩, fun ⟨⟨h1, h2⟩, hP⟩ => ⟨⟨by ln, by linarith⟩, hP⟩⟩
        rw [← hpre_z, (measurePreserving_add_right volume ((z : ℝ) * (A : ℝ))).measure_preimage (measurableSet_Ioc.inter
          hmP).nullMeasurableSet]
      have hT_shift : volume T = volume (Ioc c (c + A) ∩ P) := by
        rw [show Ioc c (c + A) = Ioc (-(B : ℝ) * y + (qA : ℝ) * (A : ℝ)) (((A : ℝ) - (B : ℝ) * y) + (qA : ℝ) * (A : ℝ))
          by congr 1; dsimp [c]; ring]
        exact (hshift (-(B : ℝ) * y) ((A : ℝ) - (B : ℝ) * y) qA).symm
      have hsplit : ∀ a b m : ℝ, a ≤ m → m ≤ b → Ioc a b ∩ P = (Ioc a m ∩ P) ∪ (Ioc m b ∩ P) := fun a b m ham hmb => by
        ext s; simp only [mem_inter_iff, Set.mem_union, Set.mem_Ioc]
        exact ⟨fun ⟨⟨h1, h2⟩, hP⟩ => (le_or_gt s m).elim (fun h => Or.inl ⟨⟨h1, h⟩, hP⟩) (fun h => Or.inr ⟨⟨h, h2⟩,
            hP⟩),
          fun h => h.elim (fun ⟨⟨h1, h2⟩, hP⟩ => ⟨⟨h1, h2.trans hmb⟩, hP⟩) (fun ⟨⟨h1, h2⟩, hP⟩ => ⟨⟨ham.trans_lt h1,
            h2⟩, hP⟩)⟩
      have hshift2 : volume (Ioc (A : ℝ) (c + A) ∩ P) = volume (Ioc 0 c ∩ P) := by simpa using hshift 0 c 1
      have hsplit1 := hsplit c (c + A) A hcA.le bl; have hsplit0 := hsplit 0 A c hc0 hcA.le
      have h0A_eq : Ico (0 : ℝ) A ∩ P = Ico ((k.1 : ℝ) + (p.1 : ℝ) / M) ((k.1 : ℝ) + ((p.1 + 1 : ℕ) : ℝ) / M) := by
        ext s; simp only [mem_inter_iff, Set.mem_Ico, mem_ofPred_eq, P]; constructor
        · rintro ⟨⟨hs0, hsA⟩, ⟨hf1, hf2⟩, hmod⟩; have hflk : Int.floor s = (k.1 : ℤ) := by
            rw [Int.emod_eq_of_lt (Int.floor_nonneg.mpr hs0) (Int.floor_lt.mpr (by emc hsA))] at hmod; exact hmod
          rw [hflk, Int.cast_natCast] at hf1 hf2; exact ⟨by ln, by linarith⟩
        · rintro ⟨h1, h2⟩; have hp_lt1 : ((p.1 + 1 : ℕ) : ℝ) / M ≤ 1 := (div_le_one hM0).mpr (by emc p.2)
          have hk_le : (k.1 : ℝ) + 1 ≤ A := (by emc k.2); have hflk : Int.floor s = (k.1 : ℤ) := Int.floor_eq_iff.mpr
            ⟨by rw [Int.cast_natCast]; linarith [show (0 : ℝ) ≤ (p.1 : ℝ) / M by ps], by
              rw [Int.cast_natCast]; linarith⟩
          rw [hflk, Int.cast_natCast]
          exact ⟨⟨by linarith [show (0 : ℝ) ≤ (p.1 : ℝ) / M by ps], by linarith⟩, ⟨by ln, by linarith⟩,
            Int.emod_eq_of_lt bo (by emc k.2)⟩
      have hvol_T : volume T = ofR (1 / (M : ℝ)) := by
        rw [hT_shift, hsplit1, measure_union (disjoint_left.mpr fun _ h1 h2 =>
            not_lt_of_ge h1.1.2 h2.1.1) (measurableSet_Ioc.inter hmP),
          hshift2, add_comm, ← measure_union (disjoint_left.mpr fun _ h1 h2 =>
            not_lt_of_ge h1.1.2 h2.1.1) (measurableSet_Ioc.inter hmP),
          ← hsplit0, measure_congr ((Ioc_ae_eq_Icc.trans Ico_ae_eq_Icc.symm).inter EventuallyEq.rfl), h0A_eq,
            volume_Ico]
        congr 1; push_cast; ring
      have hscale : volume ((fun x : ℝ => (A : ℝ) * x - (B : ℝ) * y) ⁻¹' T) = ofR ((A : ℝ)⁻¹) * volume T := by
        rw [show (fun x : ℝ => (A : ℝ) * x - (B : ℝ) * y) ⁻¹' T = (fun x : ℝ => (A : ℝ) * x) ⁻¹' ((· - (B : ℝ) *
          y) ⁻¹' T) from rfl, Real.volume_preimage_mul_left hA0.ne', (measurePreserving_sub_right volume ((B : ℝ) *
          y)).measure_preimage (measurableSet_Ioc.inter hmP).nullMeasurableSet, abs_of_pos (inv_pos.mpr hA0)]
      rw [hpre_x, hscale, hvol_T, ← ofReal_mul bp]; congr 1; ring
    · have hemp : (fun x => (x, y)) ⁻¹' S = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx =>
        hy ⟨(div_lt_iff₀ bp).mpr (by linarith [hx.2.2.1.1]), (ldi bp).mpr (by linarith [hx.2.2.1.2])⟩
      rw [indicator_of_notMem hy, hemp, measure_empty]
  simp_rw [hsec]; rw [lintegral_indicator measurableSet_Ioc, setLIntegral_const,
    show volume Iy = ofR (1 / (2 * (B : ℝ) * M)) by dsimp only [Iy]; rw [volume_Ioc]; congr 1; push_cast; fs; ring,
    ← ofReal_mul bp]; congr 1; ring
private lemma tri_lattice_Q_ge {M : ℕ} (hM : 5 ≤ M) {dk dl : ℤ} (hne : dk ≠ 0 ∨ dl ≠ 0)
    {d1 d2 : ℝ} (hd1 : |d1| < 1 / (M : ℝ)) (hd2 : |d2| < 1 / (M : ℝ)) :
    (1 - 2 / (M : ℝ)) ^ 2 ≤ ((dk : ℝ) + d1) ^ 2 + ((dk : ℝ) + d1) * ((dl : ℝ) + d2) + ((dl : ℝ) + d2) ^ 2 := by
  have hM0 : (0 : ℝ) < M := npos bo; let embed (a b : ℝ) : Plane2 := WithLp.toLp 2 ![a + b / 2, (sqrt 3 / 2) * b]
  have h3 : sq3 ^ 2 = 3 := sq_sqrt bnm; have hnsq : ∀ a b : ℝ, ‖embed a b‖ ^ 2 = a ^ 2 + a * b + b ^ 2 := fun a b => by
    rw [plane2_norm_sq]; simp only [embed, Matrix.cons_val_zero, Matrix.cons_val_one]; nl
  let pInt := embed dk dl; let pFr := embed d1 d2
  have hnorm_sum : ‖pInt + pFr‖ ^ 2 = ((dk : ℝ) + d1) ^ 2 + ((dk : ℝ) + d1) * ((dl : ℝ) + d2) + ((dl : ℝ) + d2) ^ 2 :=
      by
    rw [show pInt + pFr = embed (dk + d1) (dl + d2) by ext i; fin_cases i <;> simp [pInt, pFr, embed] <;> ring, hnsq]
  have hInt_ge : 1 ≤ ‖pInt‖ := by
    have hsq : 1 ≤ ‖pInt‖ ^ 2 := by
      rw [hnsq]; have hint : (1 : ℤ) ≤ dk ^ 2 + dk * dl + dl ^ 2 := by
        have h4 : 4 * (dk ^ 2 + dk * dl + dl ^ 2) = (2 * dk + dl) ^ 2 + 3 * dl ^ 2 := br; rcases hne with hdk | hdl
        · by_cases hdl0 : dl = 0; · subst hdl0; nlinarith [sq_pos_of_ne_zero hdk]
          · nlinarith [sq_pos_of_ne_zero hdl0, sq_nonneg (2 * dk + dl)]
        · nlinarith [sq_pos_of_ne_zero hdl, sq_nonneg (2 * dk + dl)]
      emc hint
    nlinarith [norm_nonneg pInt]
  have hFr_le : ‖pFr‖ ≤ 2 / (M : ℝ) := by
    have hsq : ‖pFr‖ ^ 2 ≤ (2 / (M : ℝ)) ^ 2 := by
      rw [hnsq]; have ha : d1 ^ 2 ≤ (1 / (M : ℝ)) ^ 2 := by rw [← sq_abs]; exact plp (abs_nonneg _) hd1.le 2
      have hb : d2 ^ 2 ≤ (1 / (M : ℝ)) ^ 2 := by rw [← sq_abs]; exact plp (abs_nonneg _) hd2.le 2
      have hab : d1 * d2 ≤ (1 / (M : ℝ)) ^ 2 := ((le_abs_self _).trans_eq (abs_mul _ _)).trans ((mul_le_mul hd1.le
        hd2.le (abs_nonneg _) bp).trans_eq br)
      linarith [sq_nonneg (1 / (M : ℝ)), show (2 / (M : ℝ)) ^ 2 = 4 * (1 / (M : ℝ)) ^ 2 by ring]
    nlinarith [norm_nonneg pFr, show (0 : ℝ) ≤ 2 / (M : ℝ) by ps]
  have htri : 1 - 2 / (M : ℝ) ≤ ‖pInt + pFr‖ := by
    have h1 := norm_sub_le (pInt + pFr) pFr; rw [add_sub_cancel_right] at h1; ln
  rw [← hnorm_sum]; have h2M : (2 : ℝ) / M ≤ 2 / 5 := div_le_div_of_nonneg_left bnm bnm (by emc hM)
  exact plp bl htri 2
private lemma shearCell_nonadj_of_diff_block {A B M : ℕ} (hA : 0 < A) (hB : 0 < B) (hM : 5 ≤ M) {r : ℝ} (hr0 : 0 <
    r) (hAL : r * (1 + 4 / (M : ℝ)) ≤ 1 / (A : ℝ)) (hBL : (sq3 / 2) * (r * (1 + 4 / (M : ℝ))) ≤ 1 / (2 *
    (B : ℝ))) {k1 k2 : Fin A} {l1 l2 : Fin (2 * B)} {p q : Fin M} (hne : (k1, l1) ≠ (k2,
    l2)) {x y : Torus2} (hx : x ∈ shearCell A B M k1 l1 p q) (hy : y ∈ shearCell A B M k2 l2 p q) : r < dist x y := by
  have hA0 : (0 : ℝ) < A := npos hA; have hB0 : (0 : ℝ) < B := npos hB; have hM0 : (0 : ℝ) < M := npos bo
  let u0 := (eI0 (x 0)).1; let u1 := (eI0 (x 1)).1
  let v0 := (eI0 (y 0)).1; let v1 := (eI0 (y 1)).1
  let w : Plane2 := liftPlane2 (y - x); have hw_norm : ‖w‖ = dist x y := by
    rw [dist_comm, dist_eq_norm, ← norm_toTorus2_eq_of_mem (liftPlane2_mem_centeredSq2 _), toTorus2_liftPlane2]
  have hwm : ∀ i : Fin 2, ∃ m : ℤ, w i = (eI0 (y i)).1 -
      (eI0 (x i)).1 + (m : ℝ) := fun i => by
    have hwm_i : ((w i : ℝ) : AC1) = y i - x i := by
      simpa [toTorus2, w] using congrFun (congrArg WithLp.ofLp (toTorus2_liftPlane2 (y - x))) i
    have hq : ((w i - ((eI0 (y i)).1 - (eI0 (x i)).1) : ℝ) :
        AC1) = ((0 : ℝ) : AC1) := by
      have hcx : (((eI0 (x i)).1 : ℝ) : AC1) = x i := (eI0).symm_apply_apply _
      have hcy : (((eI0 (y i)).1 : ℝ) : AC1) = y i := (eI0).symm_apply_apply _
      rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_sub, hwm_i, hcy, hcx, sub_self]; rfl
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp hq)
    exact ⟨-m, by simp only [zsmul_eq_mul, mul_one, Int.cast_neg] at hm ⊢; linarith⟩
  obtain ⟨m0, hm0⟩ := hwm 0; obtain ⟨m1, hm1⟩ := hwm 1
  let U1 : ℝ := (A : ℝ) * w 0 - (B : ℝ) * w 1; let U2 : ℝ := (2 * B : ℝ) * w 1
  let sx := (A : ℝ) * u0 - (B : ℝ) * u1; let sy := (A : ℝ) * v0 - (B : ℝ) * v1
  let dk : ℤ := Int.floor sy - Int.floor sx + (A : ℤ) * m0 - (B : ℤ) * m1
  let dl : ℤ := (l2.1 : ℤ) - (l1.1 : ℤ) + (2 * (B : ℤ)) * m1
  let dfrac1 : ℝ := (sy - ↑(Int.floor sy)) - (sx - ↑(Int.floor sx))
  let dfrac2 : ℝ := ((2 * B : ℝ) * v1 - (l2.1 : ℝ)) - ((2 * B : ℝ) * u1 - (l1.1 : ℝ))
  have hU1 : U1 = (dk : ℝ) + dfrac1 :=
    by dsimp only [U1, dk, dfrac1, sy, sx, u0, u1, v0, v1]; rw [hm0, hm1]; push_cast; ring
  have hU2 : U2 = (dl : ℝ) + dfrac2 := by dsimp only [U2, dl, dfrac2, u1, v1]; rw [hm1]; push_cast; ring
  have hd1_lt : |dfrac1| < 1 / (M : ℝ) := by
    have hx1 := hx.2.1; have hy1 := hy.2.1; rw [Nat.cast_add, Nat.cast_one, add_div] at hx1 hy1
    exact abs_sub_lt_iff.mpr ⟨by linarith [hy1.2, hx1.1], by linarith [hx1.2, hy1.1]⟩
  have hd2_lt : |dfrac2| < 1 / (M : ℝ) := by
    have hx2 := hx.1; have hy2 := hy.1; rw [Nat.cast_add, Nat.cast_one, add_div] at hx2 hy2
    exact abs_sub_lt_iff.mpr ⟨by linarith [hy2.2, hx2.1], by linarith [hx2.2, hy2.1]⟩
  have hne_int : dk ≠ 0 ∨ dl ≠ 0 := by
    by_contra hboth; push Not at hboth; obtain ⟨hdk0, hdl0⟩ := hboth
    have hl_eq : l1 = l2 := by
      have hdvd : (2 * (B : ℤ)) ∣ ((l2.1 : ℤ) - (l1.1 : ℤ)) := ⟨-m1, by dsimp only [dl] at hdl0; linarith⟩
      have hmeq : (l2.1 : ℤ) % (2 * (B : ℤ)) = (l1.1 : ℤ) % (2 * (B : ℤ)) := (Int.modEq_iff_dvd.mpr hdvd).symm
      have hmod1 : (l1.1 : ℤ) % (2 * (B : ℤ)) = l1.1 := Int.emod_eq_of_lt bo (by emc l1.2)
      have hmod2 : (l2.1 : ℤ) % (2 * (B : ℤ)) = l2.1 := Int.emod_eq_of_lt bo (by emc l2.2); rw [hmod1, hmod2] at hmeq
      exact Fin.ext bo
    have hm1_0 : m1 = 0 := by
      have : (l1.1 : ℤ) = l2.1 := congrArg (fun z : Fin (2 * B) => (z.1 : ℤ)) hl_eq
      dsimp only [dl] at hdl0; nlinarith [show (0 : ℤ) < 2 * B by omega]
    have hk_eq : k1 = k2 := by
      have hdvd : (A : ℤ) ∣ (Int.floor sy - Int.floor sx) := ⟨-m0,
        by dsimp only [dk] at hdk0; rw [hm1_0] at hdk0; linarith⟩
      have heq : Int.floor sy % (A : ℤ) = Int.floor sx % (A : ℤ) := (Int.modEq_iff_dvd.mpr hdvd).symm
      rw [hx.2.2, hy.2.2] at heq; exact Fin.ext bo
    exact hne (Prod.ext hk_eq hl_eq)
  let L := r * (1 + 4 / (M : ℝ)); have hL0 : 0 < L := bp
  have hnorm_ge : L ^ 2 * (U1 ^ 2 + U1 * U2 + U2 ^ 2) ≤ ‖w‖ ^ 2 := by
    rw [plane2_norm_sq w, show w 0 = (U1 + U2 / 2) / A
      by dsimp [U1, U2]; fs; ring, show w 1 = U2 / (2 * B) by dsimp [U2]; fs]
    have h1 : L ^ 2 * (U1 + U2 / 2) ^ 2 ≤ ((U1 + U2 / 2) / A) ^ 2 := by
      rw [div_pow, show (U1 + U2 / 2) ^ 2 / (A : ℝ) ^ 2 = (1 / (A : ℝ)) ^ 2 * (U1 + U2 / 2) ^ 2 by ring]
      exact mmr (plp hL0.le hAL 2) (sq_nonneg _)
    have h2 : (3 / 4 : ℝ) * L ^ 2 * U2 ^ 2 ≤ (U2 / (2 * B)) ^ 2 := by
      have hsq3 : ((sq3 / 2) * L) ^ 2 = (3 / 4 : ℝ) * L ^ 2 := by rw [mul_pow, div_pow, sq_sqrt bnm]; ring
      rw [← hsq3, div_pow, show U2 ^ 2 / (2 * (B : ℝ)) ^ 2 = (1 / (2 * (B : ℝ))) ^ 2 * U2 ^ 2 by ring]
      exact mmr (plp bp hBL 2) (sq_nonneg _)
    nl
  have hQ_ge : (1 - 2 / (M : ℝ)) ^ 2 ≤ U1 ^ 2 + U1 * U2 + U2 ^ 2 :=
    by rw [hU1, hU2]; exact tri_lattice_Q_ge hM hne_int hd1_lt hd2_lt
  have hprod_gt : r < L * (1 - 2 / (M : ℝ)) := by
    have hM5 : (5 : ℝ) ≤ M := by emc hM
    have h1 : (1 + 4 / (M : ℝ)) * (1 - 2 / (M : ℝ)) = 1 + (2 * (M : ℝ) - 8) / (M : ℝ) ^ 2 := by fs; ring
    have hpos : 0 < (2 * (M : ℝ) - 8) / (M : ℝ) ^ 2 := div_pos bl (sq_pos_of_pos hM0)
    calc r < r + r * ((2 * (M : ℝ) - 8) / (M : ℝ) ^ 2) := lt_add_of_pos_right r (mul_pos hr0 hpos)
      _ = L * (1 - 2 / (M : ℝ)) := by dsimp only [L]; rw [mul_assoc, h1]; ring
  rw [← hw_norm]
  have h1 : (L * (1 - 2 / (M : ℝ))) ^ 2 ≤ ‖w‖ ^ 2 := by rw [mul_pow]; exact (mml hQ_ge (sq_nonneg L)).trans hnorm_ge
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg w) ((pow_lt_pow_left₀ hprod_gt hr0.le (by norm_num : 2 ≠ 0)).trans_le h1)
private lemma dense_chi_upper_bound {n M : ℕ} (hM : 5 ≤ M) {r η : ℝ} (hr0 : 0 < r) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hL_small : sq3 * (r * (1 + 4 / (M : ℝ))) ≤ 1 / 2)
    (hcoef_le : (1 + η / 4) * ((n : ℝ) / (2 * (nF (1 / (r * (1 + 4 / (M : ℝ)))) : ℝ) * (nF (1 / (sq3 * (r * (1 + 4 /
      (M : ℝ))))) : ℝ))) + (M : ℝ) ^ 2 ≤ (1 + η) * ((sq3 / 2) * ((n : ℝ) * r ^ 2))) :
    let L := r * (1 + 4 / (M : ℝ)); let A := nF (1 / L); let B := nF (1 / (sq3 * L))
    rM n {X : Fin n → Torus2 | (1 + η) * ((sq3 / 2) * ((n : ℝ) * r ^ 2)) < (χG (tG X r) : ℝ)} ≤
      ofR ((2 * (A : ℝ) * B * M ^ 2) *
        exp (-((η / 4) ^ 2 * ((n : ℝ) * (1 / (2 * (A : ℝ) * B * M ^ 2))) / 6))) := by
  intro L A B; have hL0 : 0 < L := bp
  have hM0 : (0 : ℝ) < M := npos bo; have hsq3 : (0 : ℝ) < sq3 := sqrt_pos.mpr bnm
  have hsq3_ge1 : 1 ≤ sq3 := (by nlinarith [sq3sq]); have hA_ge1 : 1 ≤ A := Nat.floor_pos.mpr ((one_le_div hL0).mpr bnl)
  have hB_ge1 : 1 ≤ B := Nat.floor_pos.mpr ((one_le_div bp).mpr bl)
  have hA0 : (0 : ℝ) < A := npos hA_ge1; have hB0 : (0 : ℝ) < B := npos hB_ge1
  have hAL : L ≤ 1 / (A : ℝ) := (ldi hA0).mpr ((mul_comm _ _).trans_le ((ldi hL0).mp (Nat.floor_le bp)))
  have hBL : (sq3 / 2) * L ≤ 1 / (2 * (B : ℝ)) := by
    rw [ldi bp]; nlinarith [(ldi bp).mp (Nat.floor_le bp : (B : ℝ) ≤ 1 / (sqrt 3 * L))]
  set pcell := 1 / (2 * (A : ℝ) * B * M ^ 2); have hp0 : 0 < pcell := bp
  have hp1 : pcell ≤ 1 := (div_le_one bp).mpr (by
    have h1 : (1 : ℝ) ≤ A := (by emc hA_ge1); have h2 : (1 : ℝ) ≤ B := by emc hB_ge1
    have h3 : (1 : ℝ) ≤ M := by emc (by omega : 1 ≤ M)
    nlinarith [show (1 : ℝ) ≤ (A : ℝ) * B by nl, show (1 : ℝ) ≤ (M : ℝ) ^ 2 by nl])
  let C : ℕ := nF ((1 + η / 4) * ((n : ℝ) * pcell)); let idx := Fin A × Fin (2 * B) × Fin M × Fin M
  let cell (t : idx) : Set Torus2 := shearCell A B M t.1 t.2.1 t.2.2.1 t.2.2.2
  have hcover : ∀ x : Torus2, ∃ t : idx, x ∈ cell t := fun x => by
    let u0 := (eI0 (x 0)).1; let u1 := (eI0 (x 1)).1
    have hu1 : u1 ∈ Ioc (0 : ℝ) 1 := by simpa using (eI0 (x 1)).2
    let tval := (2 * B : ℝ) * u1; have ht0 : 0 < tval := by dsimp [tval]; nlinarith [hu1.1, hB0]
    have ht_le : tval ≤ 2 * B := by dsimp [tval]; nlinarith [hu1.2, hB0]
    let l0 : ℕ := nC tval - 1; have hcl_ge1 : 1 ≤ nC tval := Nat.ceil_pos.mpr ht0
    have hcl_le : nC tval ≤ 2 * B := Nat.ceil_le.mpr (by emc ht_le); have hl_lt : l0 < 2 * B := bo
    have hl_lo : (l0 : ℝ) < tval := by
      dsimp only [l0]; rw [Nat.cast_sub hcl_ge1, Nat.cast_one]; exact sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one ht0.le)
    have hl_hi : tval ≤ (l0 : ℝ) + 1 :=
      by dsimp only [l0]; rw [Nat.cast_sub hcl_ge1, Nat.cast_one]; linarith [Nat.le_ceil tval]
    let f2 := tval - l0; have hf2_0 : 0 < f2 := sub_pos.mpr hl_lo; have hf2_1 : f2 ≤ 1 := sub_le_iff_le_add'.mpr hl_hi
    let q0 : ℕ := nC (M * f2) - 1; have hcq_ge1 : 1 ≤ nC (M * f2) := Nat.ceil_pos.mpr bp
    have hcq_le : nC (M * f2) ≤ M := Nat.ceil_le.mpr bnl
    let sval := (A : ℝ) * u0 - (B : ℝ) * u1; let f1 := sval - Int.floor sval
    have hf1_0 : 0 ≤ f1 := sub_nonneg.mpr (Int.floor_le sval)
    have hf1_1 : f1 < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one sval)
    let p0 : ℕ := nF (M * f1); let k0 : ℕ := (Int.floor sval % (A : ℤ)).toNat
    have hk_nn := Int.emod_nonneg (Int.floor sval) (show (A : ℤ) ≠ 0 by omega)
    have hk_lt : k0 < A := by have := Int.emod_lt_of_pos (Int.floor sval) (show (0 : ℤ) < A by omega); omega
    refine ⟨(⟨k0, hk_lt⟩, ⟨l0, by omega⟩, ⟨p0, (Nat.floor_lt bp).mpr bnl⟩, ⟨q0, by omega⟩), ⟨?_, ?_, ?_⟩⟩
    · constructor
      · have h1 : (q0 : ℝ) < (M : ℝ) * f2 := by
          dsimp only [q0]; rw [Nat.cast_sub hcq_ge1, Nat.cast_one]
          exact sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one (by positivity : 0 ≤ (M : ℝ) * f2))
        have h2 : (q0 : ℝ) / M < f2 := (div_lt_iff₀ hM0).mpr bl; dsimp [f2] at h2; ln
      · have h1 : (M : ℝ) * f2 ≤ ((q0 + 1 : ℕ) : ℝ) :=
          by rw [show q0 + 1 = Nat.ceil (M * f2) by omega]; exact Nat.le_ceil _
        have h2 : f2 ≤ ((q0 + 1 : ℕ) : ℝ) / M := (ldi hM0).mpr bl; dsimp [f2] at h2; ln
    · exact ⟨(dli hM0).mpr (by linarith [Nat.floor_le (by positivity : 0 ≤ (M : ℝ) * f1)]),
        (lt_div_iff₀ hM0).mpr (by push_cast; linarith [Nat.lt_floor_add_one ((M : ℝ) * f1)])⟩
    · dsimp only [k0]; exact (Int.toNat_of_nonneg hk_nn).symm
  have hsub : {X : Fin n → Torus2 | (1 + η) * ((sq3 / 2) * ((n : ℝ) * r ^ 2)) < (χG (tG X r) : ℝ)} ⊆
      ⋃ t ∈ (Fu : Finset idx), {X : Fin n → Torus2 |
        (1 + η / 4) * ((n : ℝ) * pcell) ≤ ((Fu.filter fun u : Fin n => X u ∈ cell t).card : ℝ)} := by
    intro X hX; by_contra hno; simp only [mem_iUnion, Finset.mem_univ, mem_ofPred_eq, not_exists] at hno
    have hcell_le : ∀ t : idx, (Fu.filter fun u : Fin n => X u ∈ cell t).card ≤ C := fun t =>
      Nat.le_floor (not_le.mp (hno t trivial)).le
    let pick (u : Fin n) : idx := Classical.choose (hcover (X u))
    have hpick : ∀ u : Fin n, X u ∈ cell (pick u) := fun u => Classical.choose_spec (hcover (X u))
    let rank (u : Fin n) : Fin (C + 1) := ⟨(Fu.filter fun w : Fin n => pick w = pick u ∧ w < u).card,
      Nat.lt_succ_of_le (le_trans (Finset.card_le_card fun w hw => fMpr
        ⟨fMu _, (fMp hw).2.1 ▸ hpick w⟩) (hcell_le (pick u)))⟩
    let col : Fin n → Fin M × Fin M × Fin (C + 1) := fun u => ((pick u).2.2.1, (pick u).2.2.2, rank u)
    have hcol_prop : ∀ u v : Fin n, (tG X r).Adj u v → col u ≠ col v := fun u v huv hEq => by
      have hp_eq : (pick u).2.2.1 = (pick v).2.2.1 := congrArg (fun z : Fin M × Fin M × Fin (C + 1) => z.1) hEq
      have hq_eq : (pick u).2.2.2 = (pick v).2.2.2 := congrArg (fun z : Fin M × Fin M × Fin (C + 1) => z.2.1) hEq
      have hr_eq : rank u = rank v := congrArg (fun z : Fin M × Fin M × Fin (C + 1) => z.2.2) hEq
      by_cases hkl : ((pick u).1, (pick u).2.1) = ((pick v).1, (pick v).2.1)
      · have hpick_eq : pick u = pick v := Prod.ext (congrArg (fun p : Fin A × Fin (2 * B) =>
          p.1) hkl) (Prod.ext (congrArg (fun p : Fin A × Fin (2 * B) => p.2) hkl) (Prod.ext hp_eq hq_eq))
        have hstrict : ∀ a b : Fin n, pick a = pick b → a < b → rank a ≠ rank b := fun a b hab hlt hreq => by
          have hss : (Fu.filter fun w : Fin n => pick w = pick a ∧ w < a) ⊂
              (Fu.filter fun w : Fin n => pick w = pick b ∧ w < b) :=
            Finset.ssubset_iff_subset_ne.mpr ⟨fun w hw => fMpr
              ⟨fMu _, (fMp hw).2.1.trans hab, (fMp hw).2.2.trans hlt⟩,
              fun heq => by
                have ha : a ∈ Fu.filter fun w : Fin n => pick w = pick b ∧ w < b := fMpr ⟨fMu _, hab, hlt⟩
                rw [← heq] at ha; exact lt_irrefl a (fMp ha).2.2⟩
          have := Finset.card_lt_card hss; have := congrArg Fin.val hreq; dsimp [rank] at this; omega
        rcases lt_or_gt_of_ne huv.1 with hlt | hgt
        · exact hstrict u v hpick_eq hlt hr_eq
        · exact hstrict v u hpick_eq.symm hgt hr_eq.symm
      · linarith [shearCell_nonadj_of_diff_block hA_ge1 hB_ge1 hM hr0 hAL hBL hkl (hpick u)
          (by rw [hp_eq, hq_eq]; exact hpick v), huv.2]
    let eCol : Fin M × Fin M × Fin (C + 1) ≃ Fin (M * M * (C + 1)) :=
      (Equiv.prodAssoc _ _ _).symm.trans ((finProdFinEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv)
    have hchi_le : χG (tG X r) ≤ M * M * (C + 1) := Nat.sInf_le ⟨SimpleGraph.Coloring.mk (fun u =>
      eCol (col u)) fun huv h => hcol_prop _ _ huv (eCol.injective h)⟩
    have hC_le : (C : ℝ) ≤ (1 + η / 4) * ((n : ℝ) * pcell) := Nat.floor_le bp
    have h1 : (χG (tG X r) : ℝ) ≤ (M : ℝ) ^ 2 * ((C : ℝ) + 1) := by
      have := Nat.cast_le (α := ℝ).mpr hchi_le; push_cast at this; ln
    have h2 : (M : ℝ) ^ 2 * ((1 + η / 4) * ((n : ℝ) * pcell)) = (1 + η / 4) * ((n : ℝ) / (2 * (A : ℝ) * B)) := by
      dsimp [pcell]; fs
    have hX' : (1 + η) * ((sq3 / 2) * ((n : ℝ) * r ^ 2)) < (χG (tG X r) : ℝ) := hX; nlinarith [sq_nonneg (M : ℝ)]
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le Fu _).trans ?_)
  refine (sum_le_sum fun t _ => pi_count_upper_le tM n (measurableSet_shearCell A B M t.1 t.2.1 t.2.2.1 t.2.2.2) hp0.le
    le_rfl hp1 bl bl (torusMeas2_shearCell_eq hA_ge1 hB_ge1 bo _ _ _ _)).trans ?_
  rw [sum_const, nsmul_eq_mul, ← ofReal_natCast, ← ofReal_mul (nnn _)]; refine ofL (mmr ?_ (exp_nonneg _))
  simp only [card_univ, idx, card_prod, cfin, Nat.cast_mul, Nat.cast_ofNat]; ring_nf; exact le_rfl
private lemma dense_tendsto_h2 {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n) (hr_zero : Tendsto r atTop (𝓝 0))
    (hr_dense : Tendsto (fun n : ℕ => (n : ℝ) * (r n) ^ 2 / log (n : ℝ)) atTop atTop)
    (hnr2_top : Tendsto (fun n : ℕ => (n : ℝ) * (r n) ^ 2) atTop atTop) {m : ℕ} (hm1 : 1 ≤ m) {η : ℝ} (hη0 : 0 < η) :
    Tendsto (fun n : ℕ => (((nC ((m : ℝ) / r n) : ℝ) ^ 2 * (2 : ℝ) ^ ((2 * (m + 3) + 1) ^ 2)) *
      exp (-((η / 2) ^ 2 * ((n : ℝ) * ((πR / 4) * (r n * (1 + 3 / (m : ℝ))) ^ 2)) / 6)))) atTop (𝓝 0) := by
  let c2 : ℝ := (η / 2) ^ 2 * (πR / 4) / 6; have hc2 : 0 < c2 := bp
  let C2 : ℝ := ((2 * (m : ℝ)) ^ 2) * (2 : ℝ) ^ ((2 * (m + 3) + 1) ^ 2)
  refine tendsto_Cn_exp_neg2log (show 0 < C2 by ps) (fun _ => by ps) ?_
  filter_upwards [hr_dense.eventually_ge_atTop (2 / c2), hr_zero.eventually (bNh 0 (show (0 : ℝ) < 1 / 2 by nn)),
    hnr2_top.eventually_ge_atTop 1, evge 3] with n hrat hrz hnr1 hn3
  have hr0 := hr_pos n; have hLpos : 0 < log (n : ℝ) := log_pos (by emc (by omega : 1 < n))
  have hK_le : (nC ((m : ℝ) / r n) : ℝ) ≤ 2 * (m : ℝ) / r n := by
    have hrm : r n ≤ (m : ℝ) :=
      by linarith [show r n < 1 / 2 by simpa [rde, abs_of_pos hr0] using hrz, show (1 : ℝ) ≤ m by emc hm1]
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (m : ℝ) / r n), (one_le_div hr0).mpr hrm, show 2 * (m : ℝ) /
      r n = (m : ℝ) / r n + (m : ℝ) / r n by ring]
  have hKsq : (nC ((m : ℝ) / r n) : ℝ) ^ 2 ≤ (2 * (m : ℝ)) ^ 2 * (n : ℝ) := by
    have h1 : (nC ((m : ℝ) / r n) : ℝ) ^ 2 ≤ (2 * (m : ℝ)) ^ 2 / (r n) ^ 2 :=
      by rw [← div_pow]; exact plp (nnn _) hK_le 2
    have h2 : 1 / (r n) ^ 2 ≤ (n : ℝ) := (dli (sq_pos_of_pos hr0)).mpr bl
    exact (h1.trans_eq br).trans (mml h2 (sq_nonneg _))
  have hexp_le : -((η / 2) ^ 2 * ((n : ℝ) * ((πR / 4) * (r n * (1 + 3 / (m : ℝ))) ^ 2)) / 6) ≤ -2 * log (n : ℝ) := by
    have hmul : 2 * log (n : ℝ) ≤ c2 * ((n : ℝ) * (r n) ^ 2) := by
      have h1 := mml ((ldi hLpos).mp hrat) hc2.le; rwa [← mul_assoc, mul_div_cancel₀ _ hc2.ne'] at h1
    have h1ge : (1 : ℝ) ≤ (1 + 3 / (m : ℝ)) ^ 2 := by nlinarith [show (0 : ℝ) ≤ 3 / (m : ℝ) by ps]
    have hfac : c2 * ((n : ℝ) * (r n) ^ 2) ≤ (η / 2) ^ 2 * ((n : ℝ) * ((πR / 4) * (r n * (1 + 3 / (m : ℝ))) ^ 2)) / 6 :=
        by
      rw [mul_pow]; dsimp only [c2]; nlinarith [show 0 ≤ (η / 2) ^ 2 * ((n : ℝ) * ((πR / 4) * (r n) ^ 2)) / 6 by ps]
    ln
  refine mul_le_mul ?_ (eLe hexp_le) (exp_nonneg _) bp
  dsimp [C2]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ((2 * (m + 3) + 1) ^ 2)]
private lemma dense_tendsto_h3 {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n) (hr_zero : Tendsto r atTop (𝓝 0)) (hr_dense : Tendsto
    (fun n : ℕ => (n : ℝ) * (r n) ^ 2 / log (n : ℝ)) atTop atTop) (hnr2_top : Tendsto (fun n : ℕ =>
    (n : ℝ) * (r n) ^ 2) atTop atTop) {M : ℕ} (hM5 : 5 ≤ M) {η : ℝ} (hη0 : 0 < η) : Tendsto (fun n : ℕ =>
    ((2 * (nF (1 / (r n * (1 + 4 / (M : ℝ)))) : ℝ) * (nF (1 / (sq3 * (r n * (1 + 4 / (M : ℝ))))) : ℝ) * (M : ℝ) ^ 2) *
    exp (-((η / 4) ^ 2 * ((n : ℝ) * (1 / (2 * (nF (1 / (r n * (1 + 4 / (M : ℝ)))) : ℝ) * (nF (1 / (sq3 * (r n * (1 + 4 /
    (M : ℝ))))) : ℝ) * (M : ℝ) ^ 2))) / 6)))) atTop (𝓝 0) := by
  have hM0 : (0 : ℝ) < M := npos bo; let c3 : ℝ := (η / 4) ^ 2 * (sq3 / 2) / (6 * (M : ℝ) ^ 2); have hc3 : 0 < c3 := bp
  let C3 : ℝ := 2 * (M : ℝ) ^ 2; refine tendsto_Cn_exp_neg2log (show 0 < C3 by ps) (fun _ => by ps) ?_
  filter_upwards [hr_dense.eventually_ge_atTop (2 / c3), hr_zero.eventually (bNh 0
      (by positivity : (0 : ℝ) < 1 / (4 * (1 + 4 / (M : ℝ))))),
    hnr2_top.eventually_ge_atTop 1, evge 3] with n hrat hrsm3 hnr1 hn3
  have hr0 := hr_pos n; have hLpos : 0 < log (n : ℝ) := log_pos (by emc (by omega : 1 < n))
  let L := r n * (1 + 4 / (M : ℝ)); let A := nF (1 / L); let B := nF (1 / (sq3 * L))
  have hL0 : 0 < L := bp; have hL_lt : L < 1 / 4 := by
    have h1 : r n < 1 / (4 * (1 + 4 / (M : ℝ))) := by simpa [rde, abs_of_pos hr0] using hrsm3
    have h2 := (lt_div_iff₀ (by positivity : 0 < 4 * (1 + 4 / (M : ℝ)))).mp h1; dsimp [L]; ln
  have hA_pos : 0 < (A : ℝ) := npos (Nat.floor_pos.mpr ((one_le_div hL0).mpr bl))
  have hB_pos : 0 < (B : ℝ) := npos (Nat.floor_pos.mpr ((one_le_div bp).mpr (by
    nlinarith [sq3sq, sqrt_nonneg 3])))
  have hAB_le : 2 * (A : ℝ) * B ≤ 2 / (sq3 * L ^ 2) := calc
    _ ≤ 2 * (1 / L) * (1 / (sq3 * L)) := by gcongr; exact Nat.floor_le bp; exact Nat.floor_le bp
    _ = 2 / (sq3 * L ^ 2) := br
  have hLge : r n ≤ L := by dsimp [L]; nlinarith [show (0 : ℝ) ≤ 4 / (M : ℝ) by ps]
  have hAB_n : 2 * (A : ℝ) * B * (M : ℝ) ^ 2 ≤ C3 * (n : ℝ) := by
    have h1 : 2 / (sq3 * L ^ 2) ≤ 2 / (r n) ^ 2 := div_le_div_of_nonneg_left bnm (sq_pos_of_pos hr0)
      (by have : 1 ≤ sq3 := by nlinarith [sq3sq, sqrt_nonneg 3]
          nlinarith [plp hr0.le hLge 2, sq_nonneg L])
    have h3 : 2 * (A : ℝ) * B ≤ 2 * (n : ℝ) := hAB_le.trans (h1.trans (by
      linarith [(dli (sq_pos_of_pos hr0)).mpr (by linarith : (1 : ℝ) ≤ (n : ℝ) * (r n) ^ 2), show 2 / (r n) ^ 2 = 2 *
        (1 / (r n) ^ 2) by ring]))
    calc _ ≤ (2 * (n : ℝ)) * (M : ℝ) ^ 2 := mmr h3 (sq_nonneg _)
      _ = C3 * (n : ℝ) := by dsimp only [C3]; ring
  have hexp_le : -((η / 4) ^ 2 * ((n : ℝ) * (1 / (2 * (A : ℝ) * B * (M : ℝ) ^ 2))) / 6) ≤ -2 * log (n : ℝ) := by
    have hinv_ge : (sq3 / 2) * (r n) ^ 2 / (M : ℝ) ^ 2 ≤ 1 / (2 * (A : ℝ) * B * (M : ℝ) ^ 2) := by
      have h1 : (sq3 / 2) * L ^ 2 ≤ 1 / (2 * (A : ℝ) * B) := by
        rw [ldi bp]; have h1' := mml hAB_le (by positivity : 0 ≤ (sq3 / 2) * L ^ 2)
        have hsimp : (sq3 / 2) * L ^ 2 * (2 / (sq3 * L ^ 2)) = 1 := (by fs); ln
      exact (dvr ((mml (plp hr0.le hLge 2) bp).trans h1) (sq_nonneg (M : ℝ))).trans_eq br
    have hmul : 2 * log (n : ℝ) ≤ c3 * ((n : ℝ) * (r n) ^ 2) := by
      have h1 := mml ((ldi hLpos).mp hrat) hc3.le; rwa [← mul_assoc, mul_div_cancel₀ _ hc3.ne'] at h1
    have h3' := mml (mml hinv_ge (Nat.cast_nonneg (α := ℝ) n)) (by positivity : 0 ≤ (η / 4) ^ 2 / 6)
    have hl : (η / 4) ^ 2 / 6 * ((n : ℝ) * ((sq3 / 2) * (r n) ^ 2 / (M : ℝ) ^ 2)) = c3 * ((n : ℝ) * (r n) ^ 2) :=
      by dsimp only [c3]; ring
    have hr' : (η / 4) ^ 2 / 6 * ((n : ℝ) * (1 / (2 * (A : ℝ) * B * (M : ℝ) ^ 2))) = (η / 4) ^ 2 * ((n : ℝ) * (1 / (2 *
      (A : ℝ) * B * (M : ℝ) ^ 2))) / 6 := br
    ln
  exact mul_le_mul hAB_n (eLe hexp_le) (exp_nonneg _) bp
private lemma dense_chi_coef_le {n M : ℕ} {rn η : ℝ} (hr0 : 0 < rn) (hη0 : 0 < η) (hη1 : η ≤ 1 / 4)
    (hM_eta : (1 + 4 / (M : ℝ)) ^ 2 ≤ 1 + η / 4) (hr_lt2 : rn * (1 + 4 / (M : ℝ)) < η / 100)
    (hnr_big : 16 * (M : ℝ) ^ 2 / η ≤ (n : ℝ) * rn ^ 2) :
    let L := rn * (1 + 4 / (M : ℝ))
    (1 + η / 4) * ((n : ℝ) / (2 * (nF (1 / L) : ℝ) * (nF (1 / (sq3 * L)) : ℝ))) + (M : ℝ) ^ 2 ≤
      (1 + η) * ((sq3 / 2) * ((n : ℝ) * rn ^ 2)) := by
  intro L; let A := nF (1 / L); let B := nF (1 / (sq3 * L))
  have hL0 : 0 < L := bp; have hsq3_lt : sq3 < 2 := by nlinarith [sq3sq, sqrt_nonneg 3]
  have hsq3_ge : 1 ≤ sq3 := by nlinarith [sq3sq, sqrt_nonneg 3]
  have hfl_lo : ∀ {t : ℝ}, 0 < t → t ≤ η / 16 → (1 - η / 16) / t ≤ (nF (1 / t) : ℝ) := fun {t} ht0 htle => by
    linarith [(one_le_div ht0).mpr htle, (Nat.sub_one_lt_floor (1 / t)).le, show (1 - η / 16) / t = 1 / t - (η / 16) / t
      by ring]
  have hA_lo : (1 - η / 16) / L ≤ (A : ℝ) := hfl_lo hL0 (by dsimp [L]; ln)
  have hB_lo : (1 - η / 16) / (sq3 * L) ≤ (B : ℝ) := hfl_lo bp (by dsimp [L]; nl)
  have hAB_pos : 0 < 2 * (A : ℝ) * B := by
    have : 0 < (A : ℝ) := lt_of_lt_of_le (div_pos bl hL0) hA_lo
    have : 0 < (B : ℝ) := lt_of_lt_of_le (div_pos bl bp) hB_lo; ps
  have hAB_ge : (1 - η / 8) * (2 / (sq3 * L ^ 2)) ≤ 2 * (A : ℝ) * B := by
    have hmul := mul_le_mul hA_lo hB_lo (div_nonneg bl bp) (le_trans (div_nonneg bl hL0.le) hA_lo)
    calc _ ≤ (1 - η / 16) ^ 2 * (2 / (sq3 * L ^ 2)) := mmr bnl bp
      _ = 2 * ((1 - η / 16) / L * ((1 - η / 16) / (sq3 * L))) := br
      _ ≤ 2 * (A : ℝ) * B := by linarith [mml hmul (by norm_num : (0 : ℝ) ≤ 2)]
  have hinv : 1 / (2 * (A : ℝ) * B) ≤ (sq3 / 2) * L ^ 2 / (1 - η / 8) := by
    rw [div_le_div_iff₀ hAB_pos bl, one_mul]; have h1 := mml hAB_ge (by positivity : 0 ≤ (sq3 / 2) * L ^ 2)
    have h2 : (sq3 / 2) * L ^ 2 * ((1 - η / 8) * (2 / (sq3 * L ^ 2))) = 1 - η / 8 := (by fs); ln
  have hterm1 : (1 + η / 4) * ((n : ℝ) / (2 * (A : ℝ) * B)) ≤ (1 + 7 * η / 8) * ((sq3 / 2) * ((n : ℝ) * rn ^ 2)) := by
    have hL2 : L ^ 2 ≤ (1 + η / 4) * rn ^ 2 := by dsimp [L]; rw [mul_pow]; nlinarith [sq_nonneg rn]
    have h1η8 : 0 ≤ 1 - η / 8 := bl; have h1 : (1 + η / 4) * ((n : ℝ) / (2 * (A : ℝ) * B)) ≤
        ((1 + η / 4) * (1 + η / 4) / (1 - η / 8)) * ((sq3 / 2) * ((n : ℝ) * rn ^ 2)) := calc
      _ = (1 + η / 4) * (n : ℝ) * (1 / (2 * (A : ℝ) * B)) := br
      _ ≤ (1 + η / 4) * (n : ℝ) * ((sq3 / 2) * L ^ 2 / (1 - η / 8)) := mml hinv bp
      _ ≤ (1 + η / 4) * (n : ℝ) * ((sq3 / 2) * ((1 + η / 4) * rn ^ 2) / (1 - η / 8)) := by gcongr
      _ = _ := br
    exact h1.trans (mmr (by rw [dli bl]; nl) bp)
  have hterm2 : (M : ℝ) ^ 2 ≤ (η / 8) * ((sq3 / 2) * ((n : ℝ) * rn ^ 2)) := by
    have := (dli hη0).mp hnr_big |>.trans_eq (mul_comm _ _); nl
  ln
private lemma dense_good_of_bounds {ω χ nr2 η ε : ℝ} (hnrp : 0 < nr2) (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) (hη_eps : η ≤ ε /
    4) (hη_rat : η ≤ πR * ε / (16 * sq3)) (hω_lo : (1 - η) * (nr2 * (πR / 4)) < ω) (hω_hi : ω < (1 + η) * (nr2 * (πR /
    4))) (hχ_lo : (sq3 / 2) * nr2 ≤ χ) (hχ_hi : χ ≤ (1 + η) * ((sq3 / 2) * nr2)) : |ω / nr2 - πR / 4| ≤ ε ∧ |χ / nr2 -
    sq3 / 2| ≤ ε ∧ |χ / ω - 2 * sq3 / πR| ≤ ε := by
  have hpi := pi_pos; have hsq3 : 0 < sq3 := sqrt_pos.mpr bnm
  have hsq3_lt : sq3 < 2 := by nlinarith [sq3sq, sqrt_nonneg 3]
  have hω_div_lo := (ldi hnrp).mpr (by linarith : (1 - η) * (πR / 4) * nr2 ≤ ω)
  have hω_div_hi := (dli hnrp).mpr (by linarith : ω ≤ (1 + η) * (πR / 4) * nr2)
  have hχ_div_lo := (ldi hnrp).mpr (by linarith : (sq3 / 2) * nr2 ≤ χ)
  have hχ_div_hi := (dli hnrp).mpr (by linarith : χ ≤ (1 + η) * (sq3 / 2) * nr2)
  refine ⟨abs_le.mpr ⟨by nlinarith [pi_lt_four], by nlinarith [pi_lt_four]⟩, abs_le.mpr ⟨by nl, by nlinarith⟩, ?_⟩
  have h1m : 0 < 1 - η := bl; have hωp : 0 < ω := lt_trans (mul_pos h1m bp) hω_lo
  have hrat_lo : (2 * sq3 / πR) / (1 + η) ≤ χ / ω := by
    rw [div_le_div_iff₀ bp hωp]
    have : (2 * sq3 / πR) * ((1 + η) * (nr2 * (πR / 4))) = (1 + η) * ((sq3 / 2) * nr2) := by fs; ring
    nlinarith [mml hω_hi.le (by positivity : 0 ≤ 2 * sqrt 3 / πR)]
  have hrat_hi : χ / ω ≤ (1 + η) / (1 - η) * (2 * sq3 / πR) := by
    rw [dli hωp]; have : (1 + η) / (1 - η) * (2 * sq3 / πR) * ((1 - η) * (nr2 * (πR / 4))) =
        (1 + η) * ((sq3 / 2) * nr2) := by have : 1 - η ≠ 0 := h1m.ne'; fs; ring
    have hfac_nn : 0 ≤ (1 + η) / (1 - η) * (2 * sq3 / πR) := mul_nonneg (div_nonneg bl h1m.le) bp
    nlinarith [mml hω_lo.le hfac_nn]
  have h4 : (2 * sq3 / πR) * (4 * η) ≤ ε := by
    have := (ldi (by positivity : 0 < 16 * sq3)).mp hη_rat; rw [div_mul_eq_mul_div, dli hpi]; ln
  refine abs_le.mpr ⟨?_, ?_⟩
  · have hsub_eq : (2 * sq3 / πR) - (2 * sq3 / πR) / (1 + η) = (2 * sq3 / πR) * (η / (1 + η)) := by
      have : 1 + η ≠ 0 := bl
      fs; ring
    linarith [mml (div_le_self hη0.le (by linarith : 1 ≤ 1 + η)) (by positivity : 0 ≤ 2 * sqrt 3 / πR)]
  · have : (1 + η) / (1 - η) - 1 ≤ 4 * η := by rw [sub_le_iff_le_add, dli h1m]; nl
    nlinarith [show (0 : ℝ) ≤ 2 * sqrt 3 / πR by ps]
/-- **McDiarmid '03 (Dense Regime, `doi:10.1002/rsa.10077`):** for `r_n → 0` with `n r_n^2 / log n → ∞`, `ω(G_n) / (n
r_n^2) → π / 4`, `χ(G_n) / (n r_n^2) → √3 / 2`, and `χ(G_n) / ω(G_n) → 2 √3 / π` in probability. -/
theorem mcdiarmid03_dense_clique_chromatic_ratio {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n) (hr_zero : Tendsto r atTop (𝓝 0))
    (hr_dense : Tendsto (fun n : ℕ => (n : ℝ) * (r n) ^ 2 / log (n : ℝ)) atTop atTop) : ∀ ε : ℝ,
    0 < ε → Tendsto (fun n : ℕ => (rM n {X : Fin n → Torus2 | |(ωG (tG X (r n)) : ℝ) / ((n : ℝ) * (r n) ^ 2) - πR / 4| ≤
    ε ∧ |(χG (tG X (r n)) : ℝ) / ((n : ℝ) * (r n) ^ 2) - sq3 / 2| ≤ ε ∧ |(χG (tG X (r n)) : ℝ) / (ωG (tG X (r n)) : ℝ) -
    2 * sq3 / πR| ≤ ε}).toReal) atTop (𝓝 1) := by
  intro ε hε; have hpi := pi_pos; have hsq3 : 0 < sq3 := sqrt_pos.mpr bnm
  let η : ℝ := min (min (ε / 4) (1 / 4)) (πR * ε / (16 * sq3)); have hη0 : 0 < η := bp
  have hη1 : η ≤ 1 / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hη_eps : η ≤ ε / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hη_rat : η ≤ πR * ε / (16 * sq3) := min_le_right _ _
  let m : ℕ := max 1 (nC (24 / η)); have hm1 : 1 ≤ m := le_max_left _ _
  have hm_eta : (1 + 3 / (m : ℝ)) ^ 2 ≤ 1 + η / 3 := by
    have hm_ge : 24 / η ≤ (m : ℝ) := (Nat.le_ceil _).trans (by emc le_max_right 1 _)
    have h3m : 3 / (m : ℝ) ≤ η / 8 := by rw [div_le_div_iff₀ bp bnm]; linarith [(dli hη0).mp hm_ge]
    nlinarith [show (0 : ℝ) ≤ 3 / (m : ℝ) by ps]
  let M : ℕ := max 5 (nC (48 / η)); have hM5 : 5 ≤ M := le_max_left _ _
  have hM_eta : (1 + 4 / (M : ℝ)) ^ 2 ≤ 1 + η / 4 := by
    have hM_ge : 48 / η ≤ (M : ℝ) := (Nat.le_ceil _).trans (by emc le_max_right 5 _)
    have h4M : 4 / (M : ℝ) ≤ η / 12 := by rw [div_le_div_iff₀ bp bnm]; linarith [(dli hη0).mp hM_ge]
    nlinarith [show (0 : ℝ) ≤ 4 / (M : ℝ) by ps]
  have hnr2_top : Tendsto (fun n : ℕ => (n : ℝ) * (r n) ^ 2) atTop atTop :=
    tendsto_atTop_mono' atTop (by
      filter_upwards [evge 3] with n hn; exact div_le_self bp ((Real.le_log_iff_exp_le bp).mpr
        (by linarith [Real.exp_one_lt_d9, show (3 : ℝ) ≤ n by emc hn]))) hr_dense
  let goodEv (n : ℕ) : Set (Fin n → Torus2) := {X |
    |(ωG (tG X (r n)) : ℝ) / ((n : ℝ) * (r n) ^ 2) - πR / 4| ≤ ε ∧
    |(χG (tG X (r n)) : ℝ) / ((n : ℝ) * (r n) ^ 2) - sq3 / 2| ≤ ε ∧
    |(χG (tG X (r n)) : ℝ) / (ωG (tG X (r n)) : ℝ) - 2 * sq3 / πR| ≤ ε}
  have hbad_zero : Tendsto (fun n : ℕ => (rM n (goodEv n)ᶜ).toReal) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => exp (-(η ^ 2 * ((n : ℝ) * ((πR / 4) * (r n) ^ 2)) / 4))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp ((Filter.tendsto_neg_atTop_atBot.comp (hnr2_top.const_mul_atTop (show 0 < η ^ 2 *
          (πR / 4) / 4 by ps))).congr
        fun _ => by dsimp; ring)
    have hsum_zero := (h1.add (dense_tendsto_h2 hr_pos hr_zero hr_dense hnr2_top hm1 hη0)).add (dense_tendsto_h3 hr_pos
      hr_zero hr_dense hnr2_top hM5 hη0)
    simp only [add_zero] at hsum_zero; refine squeeze_zero' (evfa fun _ => tRn) ?_ hsum_zero
    filter_upwards [hr_zero.eventually (bNh 0
        (by positivity : (0 : ℝ) < min (1 / (10 * (1 + 3 / (m : ℝ)))) (η / (100 * (1 + 4 / (M : ℝ)))))),
      hnr2_top.eventually_ge_atTop (16 * (M : ℝ) ^ 2 / η)] with n hrn hnr_big
    have hr0 := hr_pos n; have hr_abs : r n < min (1 / (10 * (1 + 3 / (m : ℝ)))) (η / (100 * (1 + 4 / (M : ℝ)))) :=
      by simpa [rde, abs_of_pos hr0] using hrn
    have hr_lt1 : r n * (1 + 3 / (m : ℝ)) < 1 / 4 := by
      have := hr_abs.trans_le (min_le_left _ _); rw [lt_div_iff₀ bp] at this; ln
    have hr_lt2 : r n * (1 + 4 / (M : ℝ)) < η / 100 := by
      have := hr_abs.trans_le (min_le_right _ _); rw [lt_div_iff₀ bp] at this; ln
    have hr15 : r n < 1 / 5 := by nlinarith [show (0 : ℝ) ≤ 4 / (M : ℝ) by ps]
    have hL_small : sq3 * (r n * (1 + 4 / (M : ℝ))) ≤ 1 / 2 := by nlinarith [sq3sq, sqrt_nonneg 3]
    have hbad_sub : (goodEv n)ᶜ ⊆
        {X | (ωG (tG X (r n)) : ℝ) ≤ (1 - η) * ((n : ℝ) * ((πR / 4) * (r n) ^ 2))} ∪
        {X | (1 + η) * ((n : ℝ) * ((πR / 4) * (r n) ^ 2)) ≤ (ωG (tG X (r n)) : ℝ)} ∪
        {X | (1 + η) * ((sq3 / 2) * ((n : ℝ) * (r n) ^ 2)) < (χG (tG X (r n)) : ℝ)} := by
      intro X hX; by_contra hno; simp only [Set.mem_union, mem_ofPred_eq, not_or, not_le, not_lt] at hno
      obtain ⟨⟨hω_lo, hω_hi⟩, hχ_hi⟩ := hno
      have hmul_eq : (n : ℝ) * ((πR / 4) * (r n) ^ 2) = (n : ℝ) * (r n) ^ 2 * (πR / 4) := br
      rw [hmul_eq] at hω_lo hω_hi
      exact hX (dense_good_of_bounds (lt_of_lt_of_le bp hnr_big) hη0 hη1 hη_eps hη_rat hω_lo hω_hi
        (dense_chi_lower_deterministic hr0 hr15 X) hχ_hi)
    have hmeas := (measure_mono (μ := rM n) hbad_sub).trans ((measure_union_le (μ :=
      rM n) _ _).trans (add_le_add (measure_union_le (μ := rM n) _ _) le_rfl))
    have htot := hmeas.trans (add_le_add (add_le_add (dense_omega_lower_bound (n :=
      n) hr0 bl hη0 bl) (dense_omega_upper_bound (n := n) hm1 hr0 hr_lt1 hη0 bl hm_eta)) (dense_chi_upper_bound (n :=
      n) hM5 hr0 hη0 bl hL_small (dense_chi_coef_le hr0 hη0 hη1 hM_eta hr_lt2 hnr_big)))
    rw [← ofReal_add bp bp, ← ofReal_add bp bp] at htot; exact tRl bp htot
  exact prob_tendsto_one_of_compl rM (fun n => mTG (r n) fun G =>
    |(ωG G : ℝ) / ((n : ℝ) * (r n) ^ 2) - πR / 4| ≤ ε ∧
    |(χG G : ℝ) / ((n : ℝ) * (r n) ^ 2) - sq3 / 2| ≤ ε ∧
    |(χG G : ℝ) / (ωG G : ℝ) - 2 * sq3 / πR| ≤ ε) hbad_zero
/-! ### Section 3D: Sparse McDiarmid '03 (`χ / ω → 1`) -/
private lemma rgg_deg_ge_prob_le {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) {r : ℝ} (hr0 : 0 < r) (hr14 : r < 1 /
    4) (hmu_lt : (n : ℝ) * (πR * r ^ 2) < k) (u : Fin n) : rM n {X : Fin n → Torus2 | k ≤ (Fu.filter fun w : Fin n =>
    (tG X r).Adj u w).card} ≤ ofR ((exp 1 * ((n : ℝ) * (πR * r ^ 2)) / (k : ℝ)) ^ k) := by
  set p := πR * r ^ 2; have hp0 : 0 < p := bp; have hp1 : p ≤ 1 := by dsimp [p]; nlinarith [pi_lt_four, sq_nonneg r]
  have hk0 : (0 : ℝ) < k := npos bo; set μ := ((n - 1 : ℕ) : ℝ) * p
  have hμ0 : 0 < μ := mul_pos (npos bo) hp0; have hμ_lt_k : μ < k := by
    have : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := (by emc Nat.sub_le n 1); nl
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hmp := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => tM) u
  let S : Set (Fin (m + 1) → Torus2) := {X | k ≤ (Fu.filter fun w : Fin (m + 1) => (tG X r).Adj u w).card}
  have hmS : MS S := mTG r fun G => k ≤ (Fu.filter fun w => G.Adj u w).card
  let T : Set (Torus2 × (Fin m → Torus2)) := {q | k ≤ (Fu.filter fun j : Fin m => q.2 j ∈ cB q.1 r).card}
  have hpre : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Torus2) u) ⁻¹' T = S := by
    ext X; simp only [Set.mem_preimage, mem_ofPred_eq, T, S, MeasurableEquiv.piFinSuccAbove_apply,
      Fin.insertNthEquiv_symm_apply]
    have hcard : (Fu.filter fun j : Fin m => X (u.succAbove j) ∈ cB (X u) r).card =
        (Fu.filter fun w : Fin (m + 1) => (tG X r).Adj u w).card := by
      refine Finset.card_bij (fun j _ => u.succAbove j)
        (fun j hj => fMpr ⟨fMu _, (u.succAbove_ne j).symm, by rw [dist_comm]; exact mem_closedBall.mp (fMp hj).2⟩)
        (fun _ _ _ _ h => u.succAbove_right_injective h) fun w hw => ?_
      have ⟨hune, hdist⟩ := (fMp hw).2; obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hune.symm
      exact ⟨j, fMpr ⟨fMu _, by rw [mem_closedBall, dist_comm]; exact hdist⟩, rfl⟩
    change k ≤ (Fu.filter fun j : Fin m => X (u.succAbove j) ∈ cB (X u) r).card ↔ _; rw [hcard]
  have hmT : MS T := by
    rw [show T = (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Torus2) u).symm ⁻¹' S
      by rw [← hpre]; ext q; simp]
    exact hmS.preimage (MeasurableEquiv.measurable _)
  change rM (m + 1) S ≤ _; rw [show rggMeasure (m + 1) = Measure.pi fun _ : Fin (m + 1) => torusMeas2 from rfl, ← hpre,
    hmp.measure_preimage hmT.nullMeasurableSet, Measure.prod_apply hmT]
  have hsec : ∀ x : Torus2, rM m (Prod.mk x ⁻¹' T) ≤
      ofR ((exp 1 * (((m + 1 : ℕ) : ℝ) * p) / (k : ℝ)) ^ k) := fun x => by
    have h1 := pi_count_prob_eq_binom tM m isClosed_closedBall.measurableSet hp0.le hp1 (torusMeas2_closedBall_eq x
      hr0.le bl) (fun j : ℕ => (k : ℝ) ≤ (j : ℝ))
    rw [show Prod.mk x ⁻¹' T = {Y : Fin m → Torus2 | (k : ℝ) ≤ ((Finset.univ.filter fun j : Fin m =>
        Y j ∈ closedBall x r).card : ℝ)} by
      ext Y; simp only [Set.mem_preimage, mem_ofPred_eq, T, Nat.cast_le],
      show rggMeasure m = Measure.pi fun _ : Fin m => torusMeas2 from rfl, h1]
    refine ofL ?_; set t := log ((k : ℝ) / μ)
    refine (binom_chernoff_upper_exp m hp0.le hp1 (log_nonneg ((one_le_div hμ0).mpr hμ_lt_k.le))).trans ?_
    have hval : exp (-t * (k : ℝ) + (m : ℝ) * p * (exp t - 1)) = (exp 1 * μ / (k : ℝ)) ^ k * exp (-μ) := by
      have hμm : (m : ℝ) * p = μ := rfl
      rw [hμm, exp_log bp, show μ * ((k : ℝ) / μ - 1) = (k : ℝ) - μ by fs,
        show -t * (k : ℝ) + ((k : ℝ) - μ) = (k : ℝ) * (1 - t) + (-μ) by ring, exp_add,
        show (k : ℝ) * (1 - t) = (k : ℝ) * log (exp 1 * μ / (k : ℝ)) by
          rw [log_div bp hk0.ne', log_mul (exp_pos 1).ne' hμ0.ne', Real.log_exp, show t = log (k : ℝ) -
            log μ from log_div hk0.ne' hμ0.ne']; ring,
        exp_nat_mul, exp_log bp]
    rw [hval]; have hμ_le : μ ≤ ((m + 1 : ℕ) : ℝ) * p := by dsimp [μ]; push_cast; nl
    exact ((mml (Real.exp_le_one_iff.mpr bl) bp).trans_eq (mul_one _)).trans (by gcongr)
  exact (lintegral_mono hsec).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
private lemma sparse_maxDeg_upper_bound {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) {r : ℝ} (hr0 : 0 < r) (hr14 : r < 1 /
    4) (hmu_lt : (n : ℝ) * (πR * r ^ 2) < k) : rM n {X : Fin n → Torus2 | k ≤ maxDeg (tG X r)} ≤ ofR ((n : ℝ) * (exp 1 *
    ((n : ℝ) * (πR * r ^ 2)) / (k : ℝ)) ^ k) := by
  have hsub : {X : Fin n → Torus2 | k ≤ maxDeg (tG X r)} ⊆
      ⋃ u ∈ (Fu : Finset (Fin n)), {X : Fin n → Torus2 | k ≤ (Fu.filter fun w : Fin n => (tG X r).Adj u w).card} := by
    intro X hX; by_contra hno; simp only [mem_iUnion, Finset.mem_univ, mem_ofPred_eq, not_exists, not_le] at hno
    have hmax : maxDeg (tG X r) ≤ k - 1 := Finset.sup_le fun u _ => Nat.le_sub_one_of_lt (hno u trivial)
    have hX' : k ≤ maxDeg (tG X r) := hX; omega
  refine ((measure_mono hsub).trans ((measure_biUnion_finset_le Fu _).trans (sum_le_sum fun u _ =>
    rgg_deg_ge_prob_le hn hk hr0 hr14 hmu_lt u))).trans ?_
  rw [sum_const, card_univ, cfin, nsmul_eq_mul, ← ofReal_natCast, ← ofReal_mul (nnn _)]
private lemma pi_disjoint_pair_count_prob {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n k : ℕ) (_h2k : 2 * k ≤ n) {A B : Set Ω} (hmA : MS A) (hmB : MS B) (hdisj : Disjoint A B) {p : ℝ} (hp0 : 0 ≤
    p) (h2p1 : 2 * p ≤ 1) (hμA : μ A = ofR p) (hμB : μ B = ofR p) : (mPi fun _ : Fin n => μ) {X : Fin n →
    Ω | (Fu.filter fun u : Fin n => X u ∈ A).card = k ∧ (Fu.filter fun u : Fin n => X u ∈ B).card = k} =
    ofR (((n.choose k : ℝ) * ((n - k).choose k : ℝ)) * p ^ (2 * k) * (1 - 2 * p) ^ (n - 2 * k)) := by
  let pairs : Finset (Finset (Fin n) × Finset (Fin n)) := Fu.filter fun q => q.1.card = k ∧ q.2.card = k ∧
    Disjoint q.1 q.2
  let cell (q : Finset (Fin n) × Finset (Fin n)) : Set (Fin n → Ω) :=
    upi fun u => if u ∈ q.1 then A else if u ∈ q.2 then B else (A ∪ B)ᶜ
  have hmcell : ∀ q, MS (cell q) := fun q =>
    MeasurableSet.univ_pi fun u => by split_ifs; exact hmA; exact hmB; exact (hmA.union hmB).compl
  have hrec : ∀ q ∈ pairs, ∀ X ∈ cell q,
      (Fu.filter fun u : Fin n => X u ∈ A) = q.1 ∧ (Fu.filter fun u : Fin n => X u ∈ B) = q.2 :=
    fun ⟨S, T⟩ hq X hX => by
      have hST := (fMp hq).2.2.2
      refine ⟨by ext u; simp only [mem_filter, Finset.mem_univ, true_and]
                 have hu := hX u (sMu u); dsimp only at hu; split_ifs at hu with h1 h2
                 · exact ⟨fun _ => h1, fun _ => hu⟩
                 · exact ⟨fun hA => absurd hu (disjoint_left.mp hdisj hA), fun h => absurd h h1⟩
                 · exact ⟨fun hA => absurd (Or.inl hA) hu, fun h => absurd h h1⟩,
              by ext u; simp only [mem_filter, Finset.mem_univ, true_and]
                 have hu := hX u (sMu u); dsimp only at hu; split_ifs at hu with h1 h2
                 · exact ⟨fun hB => absurd hB (disjoint_left.mp hdisj hu), fun h =>
                     absurd h (Finset.disjoint_left.mp hST h1)⟩
                 · exact ⟨fun _ => h2, fun _ => hu⟩
                 · exact ⟨fun hB => absurd (Or.inr hB) hu, fun h => absurd h h2⟩⟩
  have hpart : {X : Fin n → Ω |
        (Fu.filter fun u : Fin n => X u ∈ A).card = k ∧ (Fu.filter fun u : Fin n => X u ∈ B).card = k} =
      ⋃ q ∈ pairs, cell q := by
    ext X; simp only [mem_ofPred_eq, mem_iUnion]
    refine ⟨fun ⟨hA, hB⟩ => ⟨(Fu.filter fun u => X u ∈ A, Fu.filter fun u => X u ∈ B),
      fMpr ⟨fMu _, hA, hB, Finset.disjoint_left.mpr fun u huA huB => disjoint_left.mp hdisj (fMp huA).2 (fMp huB).2⟩,
      fun u _ => by
        dsimp only; split_ifs with h1 h2
        · exact (fMp h1).2
        · exact (fMp h2).2
        · rintro (h | h)
          · exact h1 (fMpr ⟨fMu _, h⟩)
          · exact h2 (fMpr ⟨fMu _, h⟩)⟩,
      fun ⟨q, hq, hX⟩ => by obtain ⟨h1, h2⟩ := hrec q hq X hX; rw [h1, h2]; exact ⟨(fMp hq).2.1, (fMp hq).2.2.1⟩⟩
  have hdisj_c : (pairs : Set (Finset (Fin n) × Finset (Fin n))).PairwiseDisjoint cell := fun q1 hq1 q2 hq2 hne =>
    disjoint_left.mpr fun X hX1 hX2 => hne <| by
      obtain ⟨a1, b1⟩ := hrec q1 hq1 X hX1; obtain ⟨a2, b2⟩ := hrec q2 hq2 X hX2
      exact Prod.ext (a1.symm.trans a2) (b1.symm.trans b2)
  have hmc : μ (A ∪ B)ᶜ = ofR (1 - 2 * p) := by
    rw [measure_compl (hmA.union hmB) (measure_ne_top μ _), measure_univ, measure_union hdisj hmB, hμA, hμB,
      ← ofReal_add hp0 hp0, show p + p = 2 * p by ring, of1, ← ofReal_sub _ bl]
  have hcell_meas : ∀ q ∈ pairs, (mPi fun _ : Fin n => μ) (cell q) =
      ofR (p ^ (2 * k) * (1 - 2 * p) ^ (n - 2 * k)) := fun q hq => by
    obtain ⟨hS, hT, hST⟩ := (fMp hq).2; rw [pi_pi, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ q.1)]
    have h1 : ∏ u ∈ Fu.filter (· ∈ q.1), μ (if u ∈ q.1 then A else if u ∈ q.2 then B else (A ∪ B)ᶜ) = ofR (p ^ k) := by
      rw [show Finset.univ.filter (· ∈ q.1) = q.1
        by ext; simp, prod_congr rfl (g := fun _ => ofR p) fun u hu => by
        simp only [hu, ↓reduceIte, hμA], prod_const, hS, ofReal_pow hp0]
    rw [h1, ← Finset.prod_filter_mul_prod_filter_not (Finset.univ.filter (· ∉ q.1)) (· ∈ q.2)]
    have h2 : ∏ u ∈ (Fu.filter (· ∉ q.1)).filter (· ∈ q.2), μ (if u ∈ q.1 then A else if u ∈ q.2 then B else (A ∪ B)ᶜ) =
        ofR (p ^ k) := by
      rw [show (Finset.univ.filter (· ∉ q.1)).filter (· ∈ q.2) = q.2
          by ext u; simp only [mem_filter, Finset.mem_univ, true_and]; exact ⟨fun h => h.2, fun h =>
              ⟨Finset.disjoint_right.mp hST h, h⟩⟩,
        prod_congr rfl (g := fun _ => ofR p) fun u hu =>
          by simp only [Finset.disjoint_right.mp hST hu, hu, ↓reduceIte, hμB], prod_const, hT, ofReal_pow hp0]
    have h3 : ∏ u ∈ (Fu.filter (· ∉ q.1)).filter (· ∉ q.2), μ (if u ∈ q.1 then A else if u ∈ q.2 then B else (A ∪ B)ᶜ) =
        ofR ((1 - 2 * p) ^ (n - 2 * k)) := by
      have hcard : (Fu \ (q.1 ∪ q.2)).card = n - 2 * k :=
        by rw [card_sdiff_of_subset (Finset.subset_univ _), card_univ, cfin, Finset.card_union_of_disjoint hST, hS, hT,
            two_mul]
      rw [show (Finset.univ.filter (· ∉ q.1)).filter (· ∉ q.2) = Finset.univ \ (q.1 ∪ q.2) by ext u; simp [not_or],
        prod_congr rfl (g := fun _ => ofR (1 - 2 * p)) fun u hu =>
          by have hnot := (Finset.mem_sdiff.mp hu).2; simp only [Finset.mem_union, not_or] at hnot; simp only [hnot.1,
              hnot.2, ↓reduceIte, hmc],
        prod_const, hcard, ofReal_pow (sub_nonneg.mpr h2p1)]
    rw [h2, h3, ← ofReal_mul (pow_nonneg hp0 _), ← ofReal_mul (pow_nonneg hp0 _)]
    congr 1; rw [← mul_assoc, ← pow_add, show k + k = 2 * k by omega]
  have hpairs_card : pairs.card = n.choose k * (n - k).choose k := by
    have heq : pairs = ((Fu : Finset (Fin n)).powersetCard k).biUnion
        (fun S => ((Fu \ S).powersetCard k).image (fun T => (S, T))) := by
      ext ⟨S, T⟩; simp only [pairs, mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, mem_powersetCard,
        Finset.subset_univ, Finset.mem_image, Prod.mk.injEq]
      exact ⟨fun ⟨hS, hT, hST⟩ => ⟨S, hS, T, ⟨fun u hu => Finset.mem_sdiff.mpr ⟨fMu _, Finset.disjoint_right.mp hST hu⟩,
          hT⟩, rfl, rfl⟩,
        fun ⟨_, hS', _, ⟨hsub, hT'⟩, h1, h2⟩ => h1 ▸ h2 ▸ ⟨hS', hT', Finset.disjoint_right.mpr fun u hu =>
          (Finset.mem_sdiff.mp (hsub hu)).2⟩⟩
    rw [heq, Finset.card_biUnion]
    · calc ∑ S ∈ (Fu : Finset (Fin n)).powersetCard k, (((Fu \ S).powersetCard k).image (fun T => (S, T))).card
          = ∑ _S ∈ (Fu : Finset (Fin n)).powersetCard k, (n - k).choose k := sum_congr rfl fun S hS => by
              rw [Finset.card_image_of_injective _ fun _ _ h => congrArg Prod.snd h, card_powersetCard,
                card_sdiff_of_subset (Finset.subset_univ _), card_univ, cfin, (mem_powersetCard.mp hS).2]
        _ = n.choose k * (n - k).choose k := by rw [sum_const, card_powersetCard, card_univ, cfin, smul_eq_mul]
    · intro S1 _ S2 _ hne; exact Finset.disjoint_left.mpr fun q h1 h2 => by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp h2
        exact hne (congrArg Prod.fst hEq).symm
  rw [hpart, measure_biUnion_finset hdisj_c fun q _ => hmcell q, sum_congr rfl hcell_meas, sum_const, hpairs_card,
    nsmul_eq_mul, ← ofReal_natCast, ← ofReal_mul (nnn _), Nat.cast_mul]; congr 1; ring
private lemma sparse_omega_lower_bound {n k : ℕ} (h2k : 2 * k ≤ n) (hk : 1 ≤ k) {r : ℝ} (hr0 : 0 < r) (hr16 : r < 1 /
    6) :
    let M := nF (1 / (2 * r)); let p := (πR / 4) * r ^ 2; let q := binomProb n p k
    0 < (M : ℝ) ^ 2 * q →
    ((rM n) {X : Fin n → Torus2 | ωG (tG X r) < k}).toReal ≤
      1 / ((M : ℝ) ^ 2 * q) + ((1 - p)⁻¹ ^ (2 * k) - 1) := by
  intro M p q hμ_pos; have hM_ge1 : 1 ≤ M := Nat.floor_pos.mpr ((one_le_div bp).mpr bl)
  have hM0 : (0 : ℝ) < M := npos hM_ge1; have hp0 : 0 < p := bp
  have h2p1 : 2 * p ≤ 1 := by dsimp [p]; nlinarith [pi_lt_four, sq_nonneg r]
  have h2r_le : 2 * r ≤ 1 / (M : ℝ) := (ldi hM0).mpr ((mul_comm _ _).trans_le ((ldi bp).mp (Nat.floor_le bp)))
  let center (j : Fin M × Fin M) : Torus2 := toTorus2 (WithLp.toLp 2 ![(j.1.1 : ℝ) / M, (j.2.1 : ℝ) / M])
  let disk (j : Fin M × Fin M) : Set Torus2 := cB (center j) (r / 2)
  have hdisk_disj : ∀ i j : Fin M × Fin M, i ≠ j → Disjoint (disk i) (disk j) := fun i j hij =>
    disjoint_left.mpr fun x hxi hxj => by
      have hdist_le : dist (center i) (center j) ≤ r := by
        have h1 : dist (center i) x ≤ r / 2 := by rw [dist_comm]; exact mem_closedBall.mp hxi
        linarith [dist_triangle (center i) x (center j), mem_closedBall.mp hxj]
      have h1d : ∀ a b : Fin M, a ≠ b → 1 / (M : ℝ) ≤ ‖(((a.1 : ℝ) / M : ℝ) : AC1) - (((b.1 : ℝ) / M : ℝ) : AC1)‖ :=
        fun a b hab => by
          rw [← QuotientAddGroup.mk_sub, AddCircle.norm_eq, inv_one, one_mul, mul_one]
          set d : ℝ := (a.1 : ℝ) / M - (b.1 : ℝ) / M; have hd_lo : -1 < d :=
            by linarith [(div_lt_one hM0).mpr (by emc b.2 : (b.1 : ℝ) < M), show (0 : ℝ) ≤ (a.1 : ℝ) / M by ps]
          have hd_hi : d < 1 :=
            by linarith [(div_lt_one hM0).mpr (by emc a.2 : (a.1 : ℝ) < M), show (0 : ℝ) ≤ (b.1 : ℝ) / M by ps]
          have hd_eq : |d| = |(a.1 : ℝ) - (b.1 : ℝ)| / M :=
            by rw [show d = ((a.1 : ℝ) - (b.1 : ℝ)) / M by dsimp [d]; ring, abs_div, abs_of_pos hM0]
          have hd_ge : 1 / (M : ℝ) ≤ |d| :=
            by rw [hd_eq]; exact dvr (by emc Int.one_le_abs (show (a.1 : ℤ) - (b.1 : ℤ) ≠ 0 from fun h => hab (Fin.ext
                                          bo))) hM0.le
          have h1d_ge : 1 / (M : ℝ) ≤ 1 - |d| := by
            have hmax : |(a.1 : ℝ) - (b.1 : ℝ)| ≤ (M : ℝ) - 1 :=
              by have ha := a.2; have hb := b.2; emc (abs_le.mpr ⟨by omega, by omega⟩ : |(a.1 : ℤ) - (b.1 : ℤ)| ≤ (M :
                  ℤ) - 1)
            linarith [show |d| ≤ ((M : ℝ) - 1) / M
              by rw [hd_eq]; exact dvr hmax hM0.le, show ((M : ℝ) - 1) / M = 1 - 1 / (M : ℝ) by fs]
          have hrbd : round d = -1 ∨ round d = 0 ∨ round d = 1 := by
            have h1 := abs_le.mp (abs_sub_round d); have : (-1 : ℤ) ≤ round d ∧ round d ≤ 1 := ⟨by_contra fun h => by
                have : (round d : ℝ) ≤ -2 := by emc (show round d ≤ -2 by omega)
                ln,
              by_contra fun h => by have : (2 : ℝ) ≤ (round d : ℝ) := (by emc (show 2 ≤ round d by omega)); linarith⟩
            omega
          rcases hrbd with hr1 | hr0' | hr2
          · rw [hr1, Int.cast_neg, Int.cast_one, sub_neg_eq_add]; have hd_neg : d < 0 := by_contra fun hge => by
              have h2 := abs_sub_round d; rw [hr1, Int.cast_neg, Int.cast_one, sub_neg_eq_add, abs_of_nonneg bl] at h2
              ln
            rw [abs_of_pos bl]; rw [abs_of_neg hd_neg] at h1d_ge; ln
          · rw [hr0', Int.cast_zero, sub_zero]; exact hd_ge
          · rw [hr2, Int.cast_one]; have hd_pos : 0 < d := by_contra fun hle => by
              have h2 := abs_sub_round d; rw [hr2, Int.cast_one, abs_of_nonpos bl] at h2; ln
            rw [abs_of_neg bl]; rw [abs_of_pos hd_pos] at h1d_ge; ln
      have hsep : 1 / (M : ℝ) ≤ dist (center i) (center j) := by
        rcases (by_contra fun h => hij (Prod.ext (not_or.mp h |>.1 |> not_not.mp) (not_or.mp h |>.2 |> not_not.mp)) :
          i.1 ≠ j.1 ∨ i.2 ≠ j.2) with h0 | h1
        · exact (h1d i.1 j.1 h0).trans
            (by simpa [dist_eq_norm, center, toTorus2] using PiLp.norm_apply_le (center i - center j) 0)
        · exact (h1d i.2 j.2 h1).trans
            (by simpa [dist_eq_norm, center, toTorus2] using PiLp.norm_apply_le (center i - center j) 1)
      ln
  have hdisk_vol : ∀ j : Fin M × Fin M, tM (disk j) = ofR p := fun j => by
    rw [torusMeas2_closedBall_eq (center j) bp bl]; congr 1; ring
  let E (j : Fin M × Fin M) : Set (Fin n → Torus2) := {X | (Fu.filter fun u : Fin n => X u ∈ disk j).card = k}
  have hmE : ∀ j, MS (E j) := fun j => by
    rw [show E j = ⋃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, upi fun u : Fin n =>
        if u ∈ S then disk j else (disk j)ᶜ by
      ext X; simp only [E, mem_ofPred_eq, mem_iUnion, mem_powersetCard, Finset.subset_univ, true_and, Set.mem_pi,
        Set.mem_univ, forall_true_left]
      exact ⟨fun h => ⟨Finset.univ.filter fun u => X u ∈ disk j, h, fun u => by
        split_ifs with hu; exact (mem_filter.mp hu).2; exact fun hc => hu (mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)⟩,
        fun ⟨S, hS, hX⟩ => (show (Finset.univ.filter fun u => X u ∈ disk j) = S by
          ext u; simp only [mem_filter, Finset.mem_univ, true_and]; have hu := hX u; split_ifs at hu with h
          · exact ⟨fun _ => h, fun _ => hu⟩
          · exact ⟨fun hc => absurd hc hu, fun h' => absurd h' h⟩).symm ▸ hS⟩]
    exact MeasurableSet.biUnion (countable_toSet _) fun _ _ =>
      MeasurableSet.univ_pi fun _ =>
        by split_ifs; exact isClosed_closedBall.measurableSet; exact isClosed_closedBall.measurableSet.compl
  have hsub : {X : Fin n → Torus2 | ωG (tG X r) < k} ⊆ {X | ∀ j, X ∉ E j} := fun X hX j hXj => by
    have hcl : (Fu.filter fun u : Fin n => X u ∈ disk j).card ≤ ωG (tG X r) :=
      le_sup (f := Finset.card) (fMpr ⟨fMu _, fun u hu v hv huv => ⟨huv, by
        have := dist_triangle (X u) (center j) (X v); rw [dist_comm (center j) (X v)] at this
        linarith [mem_closedBall.mp (mem_filter.mp hu).2, mem_closedBall.mp (mem_filter.mp hv).2]⟩⟩)
    have hX' : ωG (tG X r) < k := hX; have hXj' : (Fu.filter fun u : Fin n => X u ∈ disk j).card = k := hXj; omega
  have hprobE : ∀ j, ((rM n) (E j)).toReal = q := fun j => by
    have h1 := pi_count_prob_eq_binom tM n isClosed_closedBall.measurableSet hp0.le bl (hdisk_vol j) (fun m => m = k)
    have hsum : ∑ m ∈ (Finset.range (n + 1)).filter (fun m => m = k), binomProb n p m = q := by
      rw [show (Finset.range (n + 1)).filter (fun m => m = k) = {k} by
        ext m; simp only [mem_filter, Finset.mem_range, Finset.mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩, sum_singleton]
    have hEq : rM n (E j) = ofR q := by
      change (mPi fun _ : Fin n => tM) {X : Fin n → Torus2 | (Fu.filter fun u : Fin n => X u ∈ cB (center j) (r /
        2)).card = k} = _
      exact h1.trans (congrArg ofR (by convert hsum))
    rw [hEq, toReal_ofReal (binomProb_nonneg n hp0.le bl k)]
  have hμ_eq : (∑ j : Fin M × Fin M, ((rM n) (E j)).toReal) = (M : ℝ) ^ 2 * q := by
    rw [sum_congr rfl fun j _ => hprobE j, sum_const, card_univ, card_prod, cfin, nsmul_eq_mul, Nat.cast_mul]; ring
  have hPZ := (toReal_mono (measure_ne_top (rM n) _) (measure_mono hsub)).trans (prob_zero_sum_le (rM n) E hmE
    (by rwa [hμ_eq]))
  rw [hμ_eq] at hPZ
  have hpair_le : ∀ i j : Fin M × Fin M, i ≠ j → ((rM n) (E i ∩ E j)).toReal ≤ (1 - p)⁻¹ ^ (2 * k) * q ^ 2 :=
      fun i j hij => by
    have hEq : rM n (E i ∩ E j) = ofR (((n.choose k : ℝ) * ((n - k).choose k : ℝ)) * p ^ (2 * k) * (1 - 2 * p) ^ (n -
      2 * k)) := pi_disjoint_pair_count_prob tM n k h2k isClosed_closedBall.measurableSet
      isClosed_closedBall.measurableSet (hdisk_disj i j hij) hp0.le h2p1 (hdisk_vol i) (hdisk_vol j)
    rw [hEq, toReal_ofReal bp]
    have hch : ((n - k).choose k : ℝ) ≤ (n.choose k : ℝ) := by emc Nat.choose_le_choose k (Nat.sub_le n k)
    have h12p : (1 - 2 * p) ^ (n - 2 * k) ≤ (1 - p) ^ (2 * (n - 2 * k)) :=
      by rw [pow_mul]; exact plp bl (by nlinarith [sq_nonneg p]) _
    have hqsq : q ^ 2 = (n.choose k : ℝ) ^ 2 * p ^ (2 * k) * (1 - p) ^ (2 * (n - 2 * k)) * (1 - p) ^ (2 * k) := by
      dsimp [q, binomProb]; rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, show (n - k) * 2 = 2 * (n - 2 * k) + 2 * k
        by omega, pow_add, mul_comm k 2]; ring
    have hcancel : (1 - p)⁻¹ ^ (2 * k) * (1 - p) ^ (2 * k) = 1 := by rw [← mul_pow, inv_mul_cancel₀ bl, one_pow]
    calc _ ≤ ((n.choose k : ℝ) * (n.choose k : ℝ)) * p ^ (2 * k) * (1 - p) ^ (2 * (n - 2 * k)) := by gcongr
      _ = ((n.choose k : ℝ) ^ 2 * p ^ (2 * k) * (1 - p) ^ (2 * (n - 2 * k))) * ((1 - p)⁻¹ ^ (2 * k) * (1 - p) ^ (2 *
          k)) := by rw [hcancel]; ring
      _ = (1 - p)⁻¹ ^ (2 * k) * q ^ 2 := by rw [hqsq]; ring
  have hsum_pair : ∑ i : Fin M × Fin M, ∑ j ∈ Fu.erase i, ((rM n) (E i ∩ E j)).toReal ≤ (1 - p)⁻¹ ^ (2 * k) *
      ((M : ℝ) ^ 2 * q) ^ 2 := by
    refine (sum_le_sum fun i _ => sum_le_sum fun j hj => hpair_le i j (mem_erase.mp hj).1.symm).trans ?_
    simp only [sum_const, card_erase_of_mem (Finset.mem_univ _), card_univ, card_prod, cfin, nsmul_eq_mul, Nat.cast_mul]
    have hsub1 : ((M * M - 1 : ℕ) : ℝ) ≤ (M : ℝ) ^ 2 :=
      by have : ((M * M - 1 : ℕ) : ℝ) ≤ ((M * M : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ 1); push_cast at this; nl
    have hnn : 0 ≤ (1 - p)⁻¹ ^ (2 * k) * q ^ 2 := mul_nonneg (pow_nonneg (inv_nonneg.mpr bl) _) (sq_nonneg q)
    exact (mml (mmr hsub1 hnn) bp).trans_eq br
  refine (hPZ.trans (dvr (sub_le_sub_right (add_le_add le_rfl hsum_pair) _) (sq_nonneg _))).trans_eq ?_
  have hne : (M : ℝ) ^ 2 * q ≠ 0 := hμ_pos.ne'; have hqne : q ≠ 0 := fun h => hne (by rw [h, mul_zero]); fs; ring
private lemma sparse_maxDeg_step {n khi : ℕ} {rn δ Qn Ln : ℝ} (hn10 : 10 ≤ n) (hr0 : 0 < rn) (hr12 : rn < 1 /
    12) (hδ0 : 0 < δ) (_hδ1 : δ ≤ 1 / 4) (hL4 : 4 ≤ log (n : ℝ)) (hQdef : Qn = log (n : ℝ) / ((n : ℝ) *
    rn ^ 2)) (hLdef : Ln = log (n : ℝ) / log Qn) (hlogQ10 : 10 ≤ log Qn) (hL20 : 20 ≤ Ln) (hllQ : (log (exp 1 * πR) +
    log (log Qn)) / log Qn < δ / (4 * (1 + δ))) (hkhi_ge' : (1 + δ) * Ln ≤ (khi : ℝ)) : ((rM n) {X : Fin n →
    Torus2 | khi ≤ maxDeg (tG X rn)}).toReal ≤ exp (-(δ / 2) * log (n : ℝ)) := by
  have hnp : (0 : ℝ) < n := npos bo; have hQp : 0 < Qn := by rw [hQdef]; ps
  have hkhi_ge_L : Ln ≤ (khi : ℝ) := le_trans bnl hkhi_ge'
  have hkhi_ge : 1 ≤ khi := by emc (by linarith : (1 : ℝ) ≤ (khi : ℝ))
  have hnr_eq : (n : ℝ) * rn ^ 2 = log (n : ℝ) / Qn := by rw [hQdef]; fs
  have hmu_lt_khi : (n : ℝ) * (πR * rn ^ 2) < (khi : ℝ) := by
    have hlt1 : (log (exp 1 * πR) + log (log Qn)) / log Qn < 1 := hllQ.trans ((div_lt_one bp).mpr bl)
    have hsum_lt : log (exp 1 * πR * log Qn) < log Qn := by rw [log_mul bp bl]; exact (div_lt_one bl).mp hlt1
    have hpi_lt : πR * log Qn < Qn := by nlinarith [(Real.log_lt_log_iff bp hQp).mp hsum_lt, Real.exp_one_gt_d9, pi_pos]
    have h2 : (n : ℝ) * (πR * rn ^ 2) = πR * log (n : ℝ) / Qn := by
      rw [show (n : ℝ) * (πR * rn ^ 2) = πR * ((n : ℝ) * rn ^ 2) by ring, hnr_eq]; ring
    have h3 : πR * log (n : ℝ) / Qn < Ln := (by rw [hLdef, div_lt_div_iff₀ hQp bl]; nl); ln
  refine (tRl bp (sparse_maxDeg_upper_bound bo hkhi_ge hr0 bl hmu_lt_khi)).trans ?_
  have hrat_le : exp 1 * ((n : ℝ) * (πR * rn ^ 2)) / (khi : ℝ) ≤
      exp (log (exp 1 * πR) + log (log Qn) - log Qn) := by
    have h1 : exp 1 * ((n : ℝ) * (πR * rn ^ 2)) / (khi : ℝ) ≤ exp 1 * πR * log Qn / Qn :=
      (div_le_div_of_nonneg_left bp bl hkhi_ge_L).trans_eq
      (by rw [show (n : ℝ) * (πR * rn ^ 2) = πR * ((n : ℝ) * rn ^ 2) by ring, hnr_eq, hLdef]; fs)
    exact h1.trans_eq (by rw [exp_sub, exp_add, exp_log bp, exp_log bl, exp_log hQp])
  have hpow_le : (exp 1 * ((n : ℝ) * (πR * rn ^ 2)) / (khi : ℝ)) ^ khi ≤ exp (-(1 + δ / 2) * log (n : ℝ)) := by
    refine (plp bp hrat_le khi).trans ?_; rw [← exp_nat_mul]; refine eLe ?_
    have hneg_fac : log (exp 1 * πR) + log (log Qn) - log Qn ≤ -(1 - δ / (4 * (1 + δ))) * log Qn := by
      linarith [(div_lt_iff₀ (by linarith : 0 < log Qn)).mp hllQ]
    have hneg : -(1 - δ / (4 * (1 + δ))) * log Qn ≤ 0 := by have : δ / (4 * (1 + δ)) ≤ 1 := (div_le_one bp).mpr bl; nl
    have h1 := (mml hneg_fac (nnn _)).trans (mul_le_mul_of_nonpos_right hkhi_ge' hneg)
    have hsimp : ((1 + δ) * Ln) * (-(1 - δ / (4 * (1 + δ))) * log Qn) = -(1 + 3 * δ / 4) * log (n : ℝ) :=
      by rw [hLdef]; fs; ring
    linarith [h1.trans_eq hsimp, mul_pos hδ0 (by linarith : 0 < log (n : ℝ))]
  exact (mml hpow_le hnp.le).trans_eq <| (congrArg (· * _) (exp_log hnp).symm).trans (by rw [← exp_add]; congr 1; ring)
private lemma sparse_Mq_ge_step {n klo : ℕ} {rn δ Qn Ln : ℝ} (hn10 : 10 ≤ n) (hklo1 : 1 ≤ klo) (h2klo : 2 * klo ≤
    n) (hr0 : 0 < rn) (hr12 : rn < 1 / 12) (hδ0 : 0 < δ) (_hδ1 : δ ≤ 1 / 4) (hL4 : 4 ≤ log (n : ℝ)) (hQdef : Qn =
    log (n : ℝ) / ((n : ℝ) * rn ^ 2)) (hLdef : Ln = log (n : ℝ) / log Qn) (hlogQ_big : max 10 (8 / πR) ≤
    log Qn) (hL20 : 20 ≤ Ln) (hnr_sp : (n : ℝ) * rn ^ 2 / log (n : ℝ) < min (δ / (4 * πR)) (1 / (8 * πR))) (hlln : log
    (9 * log (n : ℝ)) ≤ (δ / 4) * log (n : ℝ)) (hklo_le : (klo : ℝ) ≤ (1 - δ) * Ln) : exp ((δ / 4) * log (n : ℝ)) ≤
    (nF (1 / (2 * rn)) : ℝ) ^ 2 * binomProb n ((πR / 4) * rn ^ 2) klo := by
  have hnp : (0 : ℝ) < n := npos bo; have hQp : 0 < Qn := by rw [hQdef]; ps
  have hlogQ10 : 10 ≤ log Qn := le_trans (le_max_left _ _) hlogQ_big
  set M := nF (1 / (2 * rn)); set p := (πR / 4) * rn ^ 2; have hp0 : 0 < p := bp
  have hMsq_ge : (n : ℝ) / (9 * log (n : ℝ)) ≤ (M : ℝ) ^ 2 := by
    have hM_ge : 1 / (3 * rn) ≤ (M : ℝ) :=
      by linarith [(one_le_div bp).mpr (by linarith : 6 * rn ≤ 1), (Nat.sub_one_lt_floor (1 / (2 * rn))).le, show 1 / (2
          * rn) - 1 / (6 * rn) = 1 / (3 * rn) by fs; ring]
    have h1 : 1 / (9 * rn ^ 2) ≤ (M : ℝ) ^ 2 :=
      by have := plp bp hM_ge 2; rwa [div_pow, one_pow, mul_pow, show (3 : ℝ) ^ 2 = 9 by nn] at this
    have hnr_lt : (n : ℝ) * rn ^ 2 < log (n : ℝ) := (((div_lt_iff₀ (by linarith : 0 < log (n : ℝ))).mp (hnr_sp.trans_le
      (min_le_right _ _))).trans_eq (show 1 / (8 * πR) * log (n : ℝ) = log (n : ℝ) / (8 * πR)
      by ring)).trans_le (div_le_self bl (by linarith [pi_gt_three]))
    exact (by rw [div_le_div_iff₀ bp bp]; nlinarith : (n : ℝ) / (9 * log (n : ℝ)) ≤ 1 / (9 * rn ^ 2)).trans h1
  have hchoose_ge : (((n - klo : ℕ) : ℝ) / (klo : ℝ)) ^ klo ≤ (n.choose klo : ℝ) := by
    have hdesc : ∀ j ≤ klo, (n - klo) ^ j ≤ n.descFactorial j := fun j => by
      induction j with
      | zero => intro _; simp
      | succ j ih => intro hj; rw [Nat.descFactorial_succ, pow_succ, mul_comm (n - j)]; exact Nat.mul_le_mul (ih bo) bo
    have h1 : ((n - klo : ℕ) : ℝ) ^ klo / (klo.factorial : ℝ) ≤ (n.choose klo : ℝ) := by
      have hfac_eq : (n.descFactorial klo : ℝ) = (n.choose klo : ℝ) * (klo.factorial : ℝ) :=
        by emc (Nat.descFactorial_eq_factorial_mul_choose n klo).trans (mul_comm _ _)
      rw [dli (npos (Nat.factorial_pos _)), ← hfac_eq]; emc hdesc klo le_rfl
    exact (div_pow _ _ _).trans_le ((div_le_div_of_nonneg_left bp (npos (Nat.factorial_pos _))
      (by emc Nat.factorial_le_pow klo)).trans h1)
  have hbase_ge : 1 / Qn ≤ ((n - klo : ℕ) : ℝ) * p / (klo : ℝ) := by
    have hnk_ge : (n : ℝ) / 2 ≤ ((n - klo : ℕ) : ℝ) :=
      by rw [Nat.cast_sub bo]; linarith [show (2 * klo : ℝ) ≤ (n : ℝ) by emc h2klo]
    have hk_le_L : (klo : ℝ) ≤ Ln := hklo_le.trans bnl
    have hlogQ_ge : 8 / πR ≤ log Qn := le_trans (le_max_right _ _) hlogQ_big
    have hklo_pos : (0 : ℝ) < klo := npos hklo1
    calc 1 / Qn = (πR / 8) * (8 / πR) / Qn := by fs
      _ ≤ (πR / 8) * log Qn / Qn := by gcongr
      _ = ((n : ℝ) / 2) * p / Ln := by rw [hLdef, hQdef]; dsimp [p]; fs; ring
      _ ≤ ((n - klo : ℕ) : ℝ) * p / (klo : ℝ) := by gcongr
  have hp12 : p ≤ 1 / 2 := by dsimp [p]; nlinarith [pi_lt_four, sq_nonneg rn]
  have hpow1p : exp (-(2 * (n : ℝ) * p)) ≤ (1 - p) ^ (n - klo) := by
    have hsub : ((n - klo : ℕ) : ℝ) ≤ (n : ℝ) := (by emc Nat.sub_le n klo); exact (eLe bnl).trans <|
      (by rw [← exp_nat_mul]; congr 1; ring : exp (-(2 * ((n - klo : ℕ) : ℝ) * p)) = (exp (-(2 * p))) ^ (n -
           klo)).trans_le <|
        plp (exp_nonneg _) ((eLe (by nlinarith : -(2 * p) ≤ -p - 2 * p ^ 2)).trans
          (by simpa using exp_le_one_sub_pow hp0.le hp12 1)) _
  have hq_ge : (1 / Qn) ^ klo * exp (-(2 * (n : ℝ) * p)) ≤ binomProb n p klo := by
    dsimp [binomProb]; have h1p_nn : 0 ≤ (1 - p) ^ (n - klo) := pow_nonneg bl _
    exact (mul_le_mul (plp bp hbase_ge klo) hpow1p (exp_nonneg _) bp).trans
      ((by rw [mul_div_right_comm, mul_pow] : (((n - klo : ℕ) : ℝ) * p / (klo : ℝ)) ^ klo * (1 - p) ^ (n - klo) =
            _).trans_le (by gcongr))
  have hQk_ge : exp (-(1 - δ) * log (n : ℝ)) ≤ (1 / Qn) ^ klo := by
    rw [show (1 / Qn) ^ klo = exp (-(klo : ℝ) * log Qn)
      by rw [one_div, inv_pow, ← exp_log (pow_pos hQp klo), log_pow, ← exp_neg]; congr 1; ring]
    have hmul : (klo : ℝ) * log Qn ≤ (1 - δ) * log (n : ℝ) := (mmr hklo_le bl).trans_eq (by rw [hLdef]; fs)
    exact eLe bl
  have h2np_le : 2 * (n : ℝ) * p ≤ (δ / 4) * log (n : ℝ) := by
    have h1 := (div_lt_iff₀ (by linarith : 0 < log (n : ℝ))).mp (hnr_sp.trans_le (min_le_left _ _))
    dsimp [p]; have hpi := pi_pos
    nlinarith [show 2 * (n : ℝ) * (πR / 4 * rn ^ 2) = (πR / 2) * ((n : ℝ) * rn ^ 2) by ring,
      show (πR / 2) * (δ / (4 * πR) * log (n : ℝ)) = (δ / 8) * log (n : ℝ) by fs; ring]
  calc exp ((δ / 4) * log (n : ℝ))
      ≤ exp ((log (n : ℝ) - log (9 * log (n : ℝ))) - (1 - δ) * log (n : ℝ) - 2 * (n : ℝ) * p) := eLe bnl
    _ = exp (log (n : ℝ) - log (9 * log (n : ℝ))) * (exp (-(1 - δ) * log (n : ℝ)) * exp (-(2 * (n : ℝ) * p))) := by
        rw [← exp_add, ← exp_add]; congr 1; ring
    _ = ((n : ℝ) / (9 * log (n : ℝ))) * (exp (-(1 - δ) * log (n : ℝ)) * exp (-(2 * (n : ℝ) * p))) := by
        rw [exp_sub, exp_log hnp, exp_log (show 0 < 9 * log (n : ℝ) by ln)]
    _ ≤ (M : ℝ) ^ 2 * binomProb n p klo := mul_le_mul hMsq_ge ((mmr hQk_ge (exp_nonneg _)).trans hq_ge) bp bp
private lemma sparse_good_ratio {n klo khi : ℕ} {ε δ Ln : ℝ} (hklo1 : 1 ≤ klo) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 /
    4) (hδ_eps : δ ≤ ε / 4) (hL_big : max 20 (8 / δ) ≤ Ln) (hkhi_le : (khi : ℝ) ≤ (1 + δ) * Ln + 1) (hklo_ge : (1 - δ) *
    Ln - 1 ≤ (klo : ℝ)) (G : SimpleGraph (Fin n)) (hω_ge : klo ≤ ωG G) (hΔ_lt : maxDeg G < khi) : |(χG G : ℝ) /
    (ωG G : ℝ) - 1| ≤ ε := by
  have hω_pos : 0 < (ωG G : ℝ) := npos bo
  have hrat_lo : 1 ≤ (χG G : ℝ) / (ωG G : ℝ) := (one_le_div hω_pos).mpr (Nat.cast_le.mpr
    (cliqueNumber_le_chromaticNumber G))
  have hχ_le_Δ : (χG G : ℝ) ≤ (maxDeg G : ℝ) + 1 := by emc chromaticNumber_le_maxDeg_add_one G
  have hΔ1_le : (maxDeg G : ℝ) + 1 ≤ (khi : ℝ) := by emc hΔ_lt
  have h1_le : 1 ≤ (δ / 8) * Ln := by linarith [(dli hδ0).mp (le_trans (le_max_right 20 (8 / δ)) hL_big)]
  have hnum : (χG G : ℝ) ≤ (1 + 9 * δ / 8) * Ln := bl; have hden : (1 - 9 * δ / 8) * Ln ≤ (ωG G : ℝ) := by
    have : (klo : ℝ) ≤ (ωG G : ℝ) := Nat.cast_le.mpr hω_ge; ln
  have hrat_hi : (χG G : ℝ) / (ωG G : ℝ) ≤ 1 + ε := by
    rw [dli hω_pos]; have hL20 : 20 ≤ Ln := le_trans (le_max_left _ _) hL_big
    have hcoef : 1 + 9 * δ / 8 ≤ (1 + ε) * (1 - 9 * δ / 8) := bnl
    exact hnum.trans ((mmr hcoef bl).trans (by rw [mul_assoc]; exact mml hden bl))
  exact abs_le.mpr ⟨by ln, by linarith⟩
/-- **McDiarmid '03 (Sparse Sub-Logarithmic Regime, `doi:10.1002/rsa.10077`):** for `r_n → 0` with `n r_n^2 → ∞` and `n
r_n^2 / log n → 0`, `χ(G_n) / ω(G_n) → 1` in probability. -/
theorem mcdiarmid03_sparse_chi_div_omega_tendsto_one {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n) (hr_zero : Tendsto r atTop
    (𝓝 0)) (hr_grow : Tendsto (fun n : ℕ => (n : ℝ) * (r n) ^ 2) atTop atTop) (hr_sparse : Tendsto (fun n : ℕ =>
    (n : ℝ) * (r n) ^ 2 / log (n : ℝ)) atTop (𝓝 0)) : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ =>
    (rM n {X : Fin n → Torus2 | |(χG (tG X (r n)) : ℝ) / (ωG (tG X (r n)) : ℝ) - 1| ≤ ε}).toReal) atTop (𝓝 1) := by
  intro ε hε; let δ : ℝ := min (ε / 4) (1 / 4); have hδ0 : 0 < δ := bp
  have hδ1 : δ ≤ 1 / 4 := min_le_right _ _; have hδ_eps : δ ≤ ε / 4 := min_le_left _ _
  let Q (n : ℕ) : ℝ := log (n : ℝ) / ((n : ℝ) * (r n) ^ 2); let L (n : ℕ) : ℝ := log (n : ℝ) / log (Q n)
  have hQ_top : Tendsto Q atTop atTop :=
    (Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hr_sparse (by
      filter_upwards [evge 2] with n hn; exact div_pos (mul_pos (npos bo) (sq_pos_of_pos (hr_pos n)))
        (log_pos (by emc (by omega : 1 < n)))))).congr fun n => inv_div _ _
  have hlogQ_top : Tendsto (fun n : ℕ => log (Q n)) atTop atTop := Real.tendsto_log_atTop.comp hQ_top
  have hlogn_top : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop := Real.tendsto_log_atTop.comp nAt
  have hL_top : Tendsto L atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ ((Real.tendsto_sqrt_atTop.comp hlogn_top).atTop_div_const
      (by norm_num : (0 : ℝ) < 2))
    filter_upwards [hr_grow.eventually_ge_atTop 1, hQ_top.eventually_ge_atTop 3, hlogn_top.eventually_ge_atTop 4] with n
      hnr1 hQ3 hL4
    have hlog_le : log (Q n) ≤ 2 * sqrt (log (n : ℝ)) := by
      have h1 := log_le_log bl (div_le_self (by linarith : 0 ≤ log (n : ℝ)) hnr1)
      have hsq : log (sqrt (log (n : ℝ))) ≤ sqrt (log (n : ℝ)) := (Real.log_le_sub_one_of_pos (sqrt_pos.mpr bl)).trans
        bl
      have h2 : log (log (n : ℝ)) = 2 * log (sqrt (log (n : ℝ))) := by
        conv_lhs => rw [← sq_sqrt (by linarith : 0 ≤ log (n : ℝ))]
        rw [log_pow]; push_cast; rfl
      ln
    dsimp [L]; rw [div_le_div_iff₀ bnm (log_pos bl)]; exact (mml hlog_le (sqrt_nonneg _)).trans_eq
      (by rw [← mul_assoc, mul_comm _ 2, mul_assoc, Real.mul_self_sqrt bl, mul_comm])
  let goodEv (n : ℕ) : Set (Fin n → Torus2) := {X | |(χG (tG X (r n)) : ℝ) / (ωG (tG X (r n)) : ℝ) - 1| ≤ ε}
  have hbad_zero : Tendsto (fun n : ℕ => (rM n (goodEv n)ᶜ).toReal) atTop (𝓝 0) := by
    let err (n : ℕ) : ℝ := exp (-(δ / 2) * log (n : ℝ)) + exp (-(δ / 4) * log (n : ℝ)) +
      ((1 - (πR / 4) * (r n) ^ 2)⁻¹ ^ (2 * nF ((1 - δ) * L n)) - 1)
    have herr_zero : Tendsto err atTop (𝓝 0) := by
      have hexp_d : ∀ c : ℝ, 0 < c → Tendsto (fun n : ℕ => exp (-c * log (n : ℝ))) atTop (𝓝 0) := fun c hc =>
        Real.tendsto_exp_atBot.comp ((Filter.tendsto_neg_atTop_atBot.comp (hlogn_top.const_mul_atTop hc)).congr fun _ =>
          by dsimp; ring)
      have ha := hexp_d (δ / 2) bp; have hb := hexp_d (δ / 4) bp
      have hkp_zero : Tendsto (fun n : ℕ => ((2 * nF ((1 - δ) * L n) : ℕ) : ℝ) * ((πR / 4) * (r n) ^ 2)) atTop (𝓝 0) :=
          by
        have h1 : Tendsto (fun n : ℕ => (2 * πR / 4) * ((log (n : ℝ)) ^ 2 / (n : ℝ))) atTop (𝓝 0) := by
          have hlogsq : Tendsto (fun n : ℕ => (log (n : ℝ)) ^ 2 / (n : ℝ)) atTop (𝓝 0) := by
            simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp nAt
          simpa using hlogsq.const_mul (2 * πR / 4)
        refine squeeze_zero' (evfa fun _ => by ps) ?_ h1
        filter_upwards [hlogQ_top.eventually_ge_atTop 1, hr_sparse.eventually (bNh 0 zero_lt_one),
          hlogn_top.eventually_ge_atTop 1, evge 3] with n hq1 hsp hL1 hn3
        have hr0 := hr_pos n; have hnp : (0 : ℝ) < n := npos bo
        have hnr_lt : (n : ℝ) * (r n) ^ 2 < log (n : ℝ) := (div_lt_one bl).mp (lt_of_mem_ball_zero (div_pos bp bl) hsp)
        have hk_le : (nF ((1 - δ) * L n) : ℝ) ≤ log (n : ℝ) := (Nat.floor_le (mul_nonneg bl (div_nonneg bl bl))).trans
          (by nlinarith [div_le_self (by linarith : 0 ≤ log (n : ℝ)) hq1])
        have hr2_le : (r n) ^ 2 ≤ log (n : ℝ) / (n : ℝ) := (ldi hnp).mpr bl; push_cast
        calc 2 * (nF ((1 - δ) * L n) : ℝ) * ((πR / 4) * (r n) ^ 2)
            ≤ 2 * log (n : ℝ) * ((πR / 4) * (log (n : ℝ) / (n : ℝ))) := by gcongr
          _ = _ := br
      have hc : Tendsto (fun n : ℕ => (1 - (πR / 4) * (r n) ^ 2)⁻¹ ^ (2 * nF ((1 - δ) * L n)) - 1) atTop (𝓝 0) := by
        have hexp0 : Tendsto (fun n : ℕ => exp (2 * (((2 * nF ((1 - δ) * L n) : ℕ) : ℝ) * ((πR / 4) * (r n) ^ 2))) -
            1) atTop (𝓝 0) := by
          simpa using ((Real.continuous_exp.tendsto 0).comp (by simpa using hkp_zero.const_mul 2)).sub_const 1
        refine squeeze_zero' ?_ ?_ hexp0
        · filter_upwards [hr_zero.eventually (bNh 0 (show (0 : ℝ) < 1 / 4 by nn))] with n hrn
          have hr0 := hr_pos n; have hr14 := lt_of_mem_ball_zero hr0 hrn
          have hp12 : (πR / 4) * (r n) ^ 2 ≤ 1 / 2 := by nlinarith [pi_lt_four, sq_nonneg (r n)]
          exact sub_nonneg.mpr (one_le_pow₀ ((one_le_inv₀ bl).mpr (by nlinarith [pi_pos, sq_nonneg (r n)])))
        · filter_upwards [hr_zero.eventually (bNh 0 (show (0 : ℝ) < 1 / 4 by nn))] with n hrn
          have hr0 := hr_pos n; have hr14 := lt_of_mem_ball_zero hr0 hrn
          set p := (πR / 4) * (r n) ^ 2; have hp12 : p ≤ 1 / 2 := by dsimp [p]; nlinarith [pi_lt_four, sq_nonneg (r n)]
          have hinv_le : (1 - p)⁻¹ ≤ exp (2 * p) := by
            have h1 : (1 - p)⁻¹ ≤ 1 + 2 * p := (inv_le_iff_one_le_mul₀' bl).mpr (by nlinarith [show 0 ≤ p by ps])
            exact h1.trans (by linarith [add_one_le_exp (2 * p)])
          have hpow := plp (inv_nonneg.mpr bl) hinv_le (2 * nF ((1 - δ) * L n))
          rw [← exp_nat_mul] at hpow; exact sub_le_sub_right (hpow.trans_eq (by congr 1; ring)) 1
      simpa [err] using (ha.add hb).add hc
    refine squeeze_zero' (evfa fun _ => tRn) ?_ herr_zero
    have hld : ∀ {f : ℕ → ℝ}, Tendsto f atTop atTop → ∀ c : ℝ, Tendsto (fun n => (c + log (f n)) / f n) atTop (𝓝 0) :=
        fun hf c => by
      simpa [add_div, Function.comp_def] using (tendsto_const_nhds.div_atTop hf).add
        ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hf)
    have hloglogQ := hld hlogQ_top (log (exp 1 * πR))
    have hloglogn : Tendsto (fun n : ℕ => log (9 * log (n : ℝ)) / log (n : ℝ)) atTop (𝓝 0) :=
      (hld hlogn_top (log 9)).congr'
        (by filter_upwards [hlogn_top.eventually_ge_atTop 1] with n hL1; rw [log_mul bnm bl])
    have hlogn_div_n : Tendsto (fun n : ℕ => log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by simpa using hld nAt 0
    filter_upwards [evge 10, hr_zero.eventually (bNh 0 (show (0 : ℝ) < 1 / 12 by nn)),
      hr_sparse.eventually (bNh 0 (show (0 : ℝ) < min (δ / (4 * πR)) (1 / (8 * πR)) by ps)),
      hlogQ_top.eventually_ge_atTop (max 10 (8 / πR)), hL_top.eventually_ge_atTop (max 20 (8 / δ)),
      hloglogQ.eventually (bNh 0 (show (0 : ℝ) < δ / (4 * (1 + δ)) by ps)), hloglogn.eventually (bNh 0 (show (0 : ℝ) <
      δ / 4 by ps)), hlogn_div_n.eventually (bNh 0 (show (0 : ℝ) < 1 / 4 by nn)), hlogn_top.eventually_ge_atTop 4]
      with n hn10 hrn hsp hlogQ_big hL_big hllQ hlln hln_n hL4
    have hr0 := hr_pos n; have hnp : (0 : ℝ) < n := npos bo; have hr12 := lt_of_mem_ball_zero hr0 hrn
    have hnr_sp := lt_of_mem_ball_zero (div_pos bp bl) hsp
    have hlogQ10 : 10 ≤ log (Q n) := le_trans (le_max_left _ _) hlogQ_big
    have hL20 : 20 ≤ L n := le_trans (le_max_left _ _) hL_big
    have hllQ' := lt_of_mem_ball_zero (div_pos (add_pos (log_pos (by nlinarith [Real.exp_one_gt_d9, pi_gt_three]))
      (log_pos bl)) bl) hllQ
    have hlln' : log (9 * log (n : ℝ)) ≤ (δ / 4) * log (n : ℝ) := ((div_lt_iff₀ bl).mp (lt_of_mem_ball_zero (div_pos
      (log_pos bl) bl) hlln)).le
    set klo := nF ((1 - δ) * L n); set khi := nC ((1 + δ) * L n); have hklo_ge : 1 ≤ klo := Nat.floor_pos.mpr bnl
    have h2klo : 2 * klo ≤ n := by
      have hln4 : log (n : ℝ) < (n : ℝ) / 4 := ((div_lt_iff₀ hnp).mp (lt_of_mem_ball_zero (div_pos
        (by linarith : 0 < log (n : ℝ)) hnp) hln_n)).trans_eq br
      have hk_le : (klo : ℝ) ≤ log (n : ℝ) := (Nat.floor_le bnl).trans
        (by nlinarith [div_le_self (by linarith : 0 ≤ log (n : ℝ)) (by linarith : 1 ≤ log (Q n))])
      emc (by linarith : (2 * klo : ℝ) ≤ (n : ℝ))
    have hmaxDeg_bd := sparse_maxDeg_step hn10 hr0 hr12 hδ0 hδ1 hL4 rfl rfl hlogQ10 hL20 hllQ' (Nat.le_ceil _)
    have hMq_ge := sparse_Mq_ge_step hn10 hklo_ge h2klo hr0 hr12 hδ0 hδ1 hL4 rfl rfl hlogQ_big hL20 hnr_sp hlln'
      (Nat.floor_le bnl)
    have hMq_pos := lt_of_lt_of_le (exp_pos _) hMq_ge
    have homega_bd : ((rM n) {X : Fin n → Torus2 | ωG (tG X (r n)) < klo}).toReal ≤
        exp (-(δ / 4) * log (n : ℝ)) + ((1 - (πR / 4) * (r n) ^ 2)⁻¹ ^ (2 * klo) - 1) := by
      refine (sparse_omega_lower_bound h2klo hklo_ge hr0 bl hMq_pos).trans (add_le_add ?_ le_rfl)
      rw [one_div_le hMq_pos (exp_pos _), one_div, ← exp_neg, show -(-(δ / 4) * log (n : ℝ)) = (δ / 4) * log (n : ℝ)
        by ring]
      exact hMq_ge
    have hbad_sub : (goodEv n)ᶜ ⊆ {X | ωG (tG X (r n)) < klo} ∪ {X | khi ≤ maxDeg (tG X (r n))} := by
      intro X hX; by_contra hno; simp only [Set.mem_union, mem_ofPred_eq, not_or, not_lt, not_le] at hno
      exact hX (sparse_good_ratio hklo_ge hδ0 hδ1 hδ_eps hL_big (Nat.ceil_lt_add_one bnl).le (Nat.sub_one_lt_floor _).le
        (tG X (r n)) hno.1 hno.2)
    have htr := toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top (rM n) _, measure_ne_top (rM n) _⟩) ((measure_mono
      hbad_sub).trans (measure_union_le _ _))
    rw [ENNReal.toReal_add (measure_ne_top (rggMeasure n) _) (measure_ne_top (rggMeasure n) _)] at htr; dsimp [err]; ln
  exact prob_tendsto_one_of_compl rM (fun n => mTG (r n) fun G =>
    |(χG G : ℝ) / (ωG G : ℝ) - 1| ≤ ε) hbad_zero
/-! ### Section 3E: Erdős–Rényi `G(n, p)` Separation (`χ / ω → ∞` vs RGG `χ / ω → 2 √3 / π`) -/
/-- Undirected edge index type `{ (u, v) : Fin n × Fin n // u < v }` for `G(n, p)`. -/
abbrev EdgeIdx (n : ℕ) := {e : Fin n × Fin n // e.1 < e.2}
/-- Bernoulli probability measure on `Bool` with `P(true) = p`, `P(false) = 1 - p`. -/
noncomputable def bernoulliBool (p : ℝ) : Measure Bool := ofR (1 - p) • Measure.dirac false + ofR p • Measure.dirac true
/-- Erdős–Rényi `G(n, p)` product probability measure on `EdgeIdx n → Bool`. -/
noncomputable def erMeasure (n : ℕ) (p : ℝ) : Measure (EdgeIdx n → Bool) := Measure.pi fun _ : EdgeIdx n =>
    bernoulliBool p
/-- Simple graph on `Fin n` induced by an edge-indicator configuration `ω : EdgeIdx n → Bool`. -/
def erGraph (n : ℕ) (ω : EdgeIdx n → Bool) : SimpleGraph (Fin n) where
  Adj u v := if h : u < v then ω ⟨(u, v), h⟩ = true else if h' : v < u then ω ⟨(v, u), h'⟩ = true else False
  symm := ⟨fun u v huv => by
    by_cases h1 : u < v
    · simp only [h1, ↓reduceDIte] at huv; simp [not_lt_of_gt h1, h1, huv]
    · by_cases h2 : v < u
      · simp only [h1, ↓reduceDIte, h2] at huv; simp [h2, huv]
      · simp [h1, h2] at huv⟩
  loopless := ⟨fun u hu => by simp at hu⟩
private lemma bernoulliBool_isProb {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : IsProbabilityMeasure (bernoulliBool p) :=
    ⟨by simp [bernoulliBool, ← ofReal_add (sub_nonneg.mpr hp1) hp0]⟩
private lemma erMeasure_isProb (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : IsProbabilityMeasure (erMeasure n p) := by
  have := bernoulliBool_isProb hp0 hp1; unfold erMeasure; infer_instance
private lemma er_mono_subset_upper_le {n k : ℕ} {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤
    q) (b : Bool) (hb : bernoulliBool p {b} = ofR q) : erMeasure n p (⋃ S ∈ (Fu : Finset (Fin n)).powersetCard k,
    {ω : EdgeIdx n → Bool | ∀ e : EdgeIdx n, e.1.1 ∈ S → e.1.2 ∈ S → ω e = b}) ≤ ofR ((n : ℝ) ^ k * q ^ (k.choose 2)) :=
    by
  have := bernoulliBool_isProb hp0 hp1; refine (measure_biUnion_finset_le _ _).trans ?_
  have hsub : ∀ S ∈ (Fu : Finset (Fin n)).powersetCard k,
      erMeasure n p {ω : EdgeIdx n → Bool | ∀ e : EdgeIdx n, e.1.1 ∈ S → e.1.2 ∈ S → ω e = b} = ofR (q ^ k.choose 2) :=
    fun S hS => by
      let E_S : Finset (EdgeIdx n) := Fu.filter fun e : EdgeIdx n => e.1.1 ∈ S ∧ e.1.2 ∈ S
      have hpi : {ω : EdgeIdx n → Bool | ∀ e : EdgeIdx n, e.1.1 ∈ S → e.1.2 ∈ S → ω e = b} =
          upi fun e : EdgeIdx n => if e ∈ E_S then ({b} : Set Bool) else Set.univ := by
        ext ω; simp only [mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies, E_S, mem_filter]
        exact ⟨fun h e => by split_ifs with he; exact h e he.2.1 he.2.2; trivial,
          fun h e h1 h2 => by have := h e; simp [h1, h2] at this; exact this⟩
      have hcard : E_S.card = k.choose 2 := by
        have hbij : E_S.card = (S.powersetCard 2).card :=
          Finset.card_bij (fun e _ => ({e.1.1, e.1.2} : Finset (Fin n)))
            (fun e he => mem_powersetCard.mpr ⟨fun x hx => (Finset.mem_insert.mp hx).elim (fun h =>
              h ▸ (fMp he).2.1) (fun h => (Finset.mem_singleton.mp h) ▸ (fMp he).2.2), Finset.card_pair e.2.ne⟩)
            (fun e1 _ e2 _ hEq => by
              have hm1 : e1.1.1 ∈ ({e2.1.1, e2.1.2} : Finset (Fin n)) := hEq ▸ Finset.mem_insert_self _ _
              have hm2 : e1.1.2 ∈ ({e2.1.1, e2.1.2} : Finset (Fin n)) :=
                hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
              rcases Finset.mem_insert.mp hm1 with h1 | h1
              · rcases Finset.mem_insert.mp hm2 with h2 | h2
                · exact absurd (h1.trans h2.symm) e1.2.ne
                · exact Subtype.ext (Prod.ext h1 (Finset.mem_singleton.mp h2))
              · have h1' := Finset.mem_singleton.mp h1; rcases Finset.mem_insert.mp hm2 with h2 | h2
                · exact absurd (lt_trans (h1' ▸ e1.2) (h2 ▸ e2.2)) (lt_irrefl _)
                · exact absurd (h1'.trans (Finset.mem_singleton.mp h2).symm) e1.2.ne)
            (fun T hT => by
              obtain ⟨hsub, hcard2⟩ := mem_powersetCard.mp hT; obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hcard2
              rcases lt_or_gt_of_ne huv with hlt | hgt
              · exact ⟨⟨(u, v), hlt⟩, fMpr ⟨fMu _,
                  hsub (Finset.mem_insert_self _ _), hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩,
                    rfl⟩
              · exact ⟨⟨(v, u), hgt⟩, fMpr ⟨fMu _,
                  hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), hsub (Finset.mem_insert_self _ _)⟩,
                    Finset.pair_comm v u⟩)
        rw [hbij, card_powersetCard, (mem_powersetCard.mp hS).2]
      rw [hpi, erMeasure, pi_pi, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ E_S)]
      have h1 : ∏ e ∈ Fu.filter (· ∈ E_S), bernoulliBool p (if e ∈ E_S then {b} else Set.univ) = ofR (q ^ k.choose 2) :=
          by
        rw [show Finset.univ.filter (· ∈ E_S) = E_S by ext; simp,
          prod_congr rfl (g := fun _ => ofR q) fun e he => by simp only [he, ↓reduceIte, hb],
          prod_const, hcard, ofReal_pow hq0]
      have h2 : ∏ e ∈ Fu.filter (· ∉ E_S), bernoulliBool p (if e ∈ E_S then {b} else Set.univ) = 1 :=
        Finset.prod_eq_one fun e he => by simp only [(mem_filter.mp he).2, ↓reduceIte, measure_univ]
      rw [h1, h2, mul_one]
  rw [sum_congr rfl hsub, sum_const, card_powersetCard, card_univ, cfin, nsmul_eq_mul, ← ofReal_natCast,
    ← ofReal_mul (nnn _)]
  refine ofL (mmr ?_ (pow_nonneg hq0 _)); emc (Nat.choose_le_descFactorial n k).trans (Nat.descFactorial_le_pow n k)
private lemma er_choose2_cast (k : ℕ) (hk : 2 ≤ k) : ((k.choose 2 : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  rw [Nat.choose_two_right, Nat.cast_div (Nat.even_mul_pred_self k).two_dvd bnm, Nat.cast_mul, Nat.cast_sub bo]
  push_cast; rfl
/-- **McDiarmid '03 RGG vs Erdős–Rényi `G(n, p)` Separation (`doi:10.1002/rsa.10077`):** at matching expected degree
`p_n = π r_n^2` (`r_n → 0`, `n r_n^2 / (log n)^2 → ∞`), the 2D RGG has bounded ratio `χ / ω → 2 √3 / π` in probability,
whereas `G(n, p_n)` has `χ / ω → ∞` in probability. -/
theorem mcdiarmid03_rgg_vs_er_chi_omega_separation {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n) (hr_zero : Tendsto r atTop (𝓝 0))
    (hr_super : Tendsto (fun n : ℕ => (n : ℝ) * (r n) ^ 2 / (log (n : ℝ)) ^ 2) atTop atTop) : (∀ ε : ℝ,
    0 < ε → Tendsto (fun n : ℕ => (rM n {X : Fin n → Torus2 | |(χG (tG X (r n)) : ℝ) / (ωG (tG X (r n)) : ℝ) - 2 * sq3 /
    πR| ≤ ε}).toReal) atTop (𝓝 1)) ∧ (∀ M : ℝ, Tendsto (fun n : ℕ => (erMeasure n (πR * (r n) ^ 2) {ω : EdgeIdx n →
    Bool | M ≤ (χG (erGraph n ω) : ℝ) / (ωG (erGraph n ω) : ℝ)}).toReal) atTop (𝓝 1)) := by
  have hlogn_top : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop := Real.tendsto_log_atTop.comp nAt
  have hr_dense : Tendsto (fun n : ℕ => (n : ℝ) * (r n) ^ 2 / log (n : ℝ)) atTop atTop :=
    tendsto_atTop_mono' atTop (by
      filter_upwards [hlogn_top.eventually_ge_atTop 1] with n hL1
      rw [show (n : ℝ) * (r n) ^ 2 / (log (n : ℝ)) ^ 2 = ((n : ℝ) * (r n) ^ 2 / log (n : ℝ)) / log (n : ℝ) by ring]
      exact div_le_self bp hL1) hr_super
  refine ⟨fun ε hε => ?_, fun M => ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (mcdiarmid03_dense_clique_chromatic_ratio hr_pos hr_zero hr_dense ε
      hε)
      tendsto_const_nhds
      (evfa fun n => toReal_mono (measure_ne_top (rM n) _) (measure_mono fun _ hX => hX.2.2))
      (evfa fun n => tRl zero_le_one (by simpa using prob_le_one))
  · let goodER (n : ℕ) : Set (EdgeIdx n → Bool) := {ω | M ≤ (χG (erGraph n ω) : ℝ) / (ωG (erGraph n ω) : ℝ)}
    have hbad_zero : Tendsto (fun n : ℕ => (erMeasure n (πR * (r n) ^ 2) (goodER n)ᶜ).toReal) atTop (𝓝 0) := by
      refine squeeze_zero' (evfa fun _ => tRn) ?_ (tendsto_const_nhds.div_atTop nAt : Tendsto (fun n : ℕ =>
        2 / (n : ℝ)) atTop (𝓝 0))
      filter_upwards [evge 10, hr_zero.eventually (bNh 0 (show (0 : ℝ) < 1 / 4 by nn)),
        hr_super.eventually_ge_atTop (max 4 (25 * max M 1 / πR)), hlogn_top.eventually_ge_atTop 2] with n hn10 hrn hsup
          hL2
      have hr0 := hr_pos n; have hnp : (0 : ℝ) < n := npos bo
      have hr14 : r n < 1 / 4 := by simpa [rde, abs_of_pos hr0] using hrn
      set p := πR * (r n) ^ 2; have hp0 : 0 < p := bp; have hp13 : p < 1 / exp 1 := by
        have := one_div_lt_one_div_of_lt (exp_pos 1) (by linarith [Real.exp_one_lt_d9] : exp 1 < 4)
        dsimp [p]; nlinarith [pi_lt_four, sq_nonneg (r n)]
      have hp1 : p ≤ 1 :=
        by linarith [(div_le_one (exp_pos 1)).mpr (by linarith [Real.exp_one_gt_d9] : (1 : ℝ) ≤ exp 1)]
      have := erMeasure_isProb n hp0.le hp1; have hlog_inv_ge1 : 1 ≤ log (1 / p) := by
        rw [Real.le_log_iff_exp_le bp, ldi hp0]; linarith [(lt_div_iff₀ (exp_pos 1)).mp hp13]
      have hlog_inv_le : log (1 / p) ≤ log (n : ℝ) := log_le_log bp ((dli hp0).mpr (by
        have h1 := (ldi (sq_pos_of_pos (by linarith : 0 < log (n : ℝ)))).mp (le_trans (le_max_left _ _) hsup)
        dsimp [p]; nlinarith [pi_gt_three]))
      set kω := nF (3 * log (n : ℝ) / log (1 / p)) + 2; set kα := nF (3 * log (n : ℝ) / p) + 2
      have hkb : ∀ {a : ℝ}, 0 < a → a ≤ log (n : ℝ) →
          let k := nF (3 * log (n : ℝ) / a) + 2
          (k : ℝ) ≤ 5 * log (n : ℝ) / a ∧ (n : ℝ) ^ k * exp (-(((k.choose 2 : ℕ) : ℝ) * a)) ≤ 1 / (n : ℝ) :=
            fun {a} ha0 haL => by
        intro k; have hk_ge : 3 * log (n : ℝ) / a + 1 ≤ (k : ℝ) := by
          have := Nat.lt_floor_add_one (3 * log (n : ℝ) / a); dsimp [k]; push_cast; ln
        refine ⟨by
          have h1 : (k : ℝ) ≤ 3 * log (n : ℝ) / a + 2 :=
            by dsimp [k]; push_cast; linarith [Nat.floor_le (by positivity : 0 ≤ 3 * log (n : ℝ) / a)]
          linarith [(one_le_div ha0).mpr haL, show 5 * log (n : ℝ) / a = 3 * log (n : ℝ) / a + 2 * (log (n : ℝ) / a)
            by ring], ?_⟩
        rw [← exp_log (pow_pos hnp k), log_pow, ← exp_add, one_div, ← exp_log (inv_pos.mpr hnp), Real.log_inv]
        refine eLe ?_; rw [er_choose2_cast k (by dsimp [k]; omega)]
        have h1 : (3 / 2 : ℝ) * log (n : ℝ) ≤ ((k : ℝ) - 1) / 2 * a := by
          have := mmr (show 3 * log (n : ℝ) / a ≤ (k : ℝ) - 1 by ln) ha0.le; rw [div_mul_cancel₀ _ ha0.ne'] at this; ln
        have hk2 : (2 : ℝ) ≤ (k : ℝ) := by emc (show 2 ≤ k by dsimp [k]; omega)
        nlinarith [show (0 : ℝ) < log (n : ℝ) by ln]
      obtain ⟨hkω_le, hbω'⟩ := hkb (by linarith : 0 < log (1 / p)) hlog_inv_le; obtain ⟨hkα_le, hbα'⟩ := hkb hp0 bl
      have hbω : (n : ℝ) ^ kω * p ^ (kω.choose 2) ≤ 1 / (n : ℝ) := by
        rwa [show p ^ (kω.choose 2) = exp (-(((kω.choose 2 : ℕ) : ℝ) * log (1 / p))) by
          rw [← exp_log (pow_pos hp0 _), log_pow, show log p = -log (1 / p) by rw [one_div, Real.log_inv, neg_neg]]
          ring_nf]
      have hbα : (n : ℝ) ^ kα * (1 - p) ^ (kα.choose 2) ≤ 1 / (n : ℝ) := (mml (one_sub_pow_le_exp hp0.le hp1 _)
        (pow_nonneg hnp.le _)).trans hbα'
      have hω_sub : {ω : EdgeIdx n → Bool | kω ≤ ωG (erGraph n ω)} ⊆
          ⋃ S ∈ (Fu : Finset (Fin n)).powersetCard kω, {ω | ∀ e : EdgeIdx n, e.1.1 ∈ S → e.1.2 ∈ S → ω e = true} := by
        intro ω hω; obtain ⟨C, hCmem, hCcard⟩ := Finset.exists_mem_eq_sup (Fu.filter fun S : Finset (Fin n) =>
          (erGraph n ω).IsClique (S : Set (Fin n))) ⟨∅, fMpr ⟨fMu _, by simp⟩⟩ Finset.card
        obtain ⟨S, hSC, hScard⟩ := Finset.exists_subset_card_eq ((hω : kω ≤ _).trans_eq hCcard)
        exact mem_biUnion (mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩) fun e h1 h2 =>
          by simpa [erGraph, e.2] using (fMp hCmem).2 (hSC h1) (hSC h2) e.2.ne
      have hα_sub : {ω : EdgeIdx n → Bool | kα ≤ αG (erGraph n ω)} ⊆
          ⋃ S ∈ (Fu : Finset (Fin n)).powersetCard kα, {ω | ∀ e : EdgeIdx n, e.1.1 ∈ S → e.1.2 ∈ S → ω e = false} := by
        intro ω hω; obtain ⟨C, hCmem, hCcard⟩ := Finset.exists_mem_eq_sup (Fu.filter fun S : Finset (Fin n) => ∀ u ∈ S,
          ∀ v ∈ S, ¬(erGraph n ω).Adj u v) ⟨∅, fMpr ⟨fMu _, fun _ h => absurd h (Finset.notMem_empty _)⟩⟩ Finset.card
        obtain ⟨S, hSC, hScard⟩ := Finset.exists_subset_card_eq ((hω : kα ≤ _).trans_eq hCcard)
        refine mem_biUnion (mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩) fun e h1 h2 => ?_
        have hnt : ω e ≠ true := by simpa [erGraph, e.2] using (fMp hCmem).2 e.1.1 (hSC h1) e.1.2 (hSC h2)
        cases h : ω e
        · rfl
        · exact absurd h hnt
      have hbad_sub : (goodER n)ᶜ ⊆ {ω | kω ≤ ωG (erGraph n ω)} ∪ {ω | kα ≤ αG (erGraph n ω)} := by
        intro ω hω; by_contra hno; simp only [Set.mem_union, mem_ofPred_eq, not_or, not_le] at hno
        obtain ⟨hω_lt, hα_lt⟩ := hno; have hprod : (n : ℝ) ≤ (αG (erGraph n ω) : ℝ) * (χG (erGraph n ω) : ℝ) := by
          emc card_le_indep_mul_chromatic (erGraph n ω)
        have hω_pos : 0 < (ωG (erGraph n ω) : ℝ) := npos <| Nat.succ_le_iff.mp <| by
          have h0 : ({⟨0, by omega⟩} : Finset (Fin n)).card ≤ ωG (erGraph n ω) :=
            le_sup (f := Finset.card) (fMpr ⟨fMu _, fun u hu v hv huv => by
              rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv] at huv; exact absurd rfl huv⟩)
          simpa using h0
        have hchi_ge : (n : ℝ) / (kα : ℝ) ≤ (χG (erGraph n ω) : ℝ) := (dli bp).mpr (hprod.trans
          (by rw [mul_comm]; exact mml (Nat.cast_le.mpr hα_lt.le) (nnn _)))
        have hrat_ge : (n : ℝ) / ((kα : ℝ) * (kω : ℝ)) ≤ (χG (erGraph n ω) : ℝ) / (ωG (erGraph n ω) : ℝ) := by
          rw [← div_div]
          exact (div_le_div_of_nonneg_left bp hω_pos (Nat.cast_le.mpr hω_lt.le)).trans (dvr hchi_ge hω_pos.le)
        have hM_le : M ≤ (n : ℝ) / ((kα : ℝ) * (kω : ℝ)) := by
          have h2 : 25 * max M 1 * (log (n : ℝ)) ^ 2 ≤ (n : ℝ) * p := by
            have := (div_le_div_iff₀ pi_pos (sq_pos_of_pos (by linarith : 0 < log (n : ℝ)))).mp (le_trans (le_max_right
              _ _) hsup)
            dsimp [p]; ln
          have hprod_le : (kα : ℝ) * (kω : ℝ) ≤ 25 * (log (n : ℝ)) ^ 2 / p := (mul_le_mul hkα_le hkω_le bp bp).trans
            ((by gcongr : _ ≤ (5 * log (n : ℝ) / p) * (5 * log (n : ℝ) / 1)).trans_eq br)
          refine (le_max_left M 1).trans ((ldi bp).mpr ?_)
          calc max M 1 * ((kα : ℝ) * (kω : ℝ)) ≤ (25 * max M 1 * (log (n : ℝ)) ^ 2) / p :=
                (mml hprod_le (le_trans zero_le_one (le_max_right M 1))).trans_eq br
            _ ≤ ((n : ℝ) * p) / p := dvr h2 hp0.le
            _ = (n : ℝ) := mul_div_cancel_right₀ _ hp0.ne'
        exact hω (hM_le.trans hrat_ge)
      have htot := (measure_mono hbad_sub).trans ((measure_union_le _ _).trans (add_le_add
        ((measure_mono hω_sub).trans ((er_mono_subset_upper_le hp0.le hp1 hp0.le true (by simp [bernoulliBool])).trans
          (ofL hbω)))
        ((measure_mono hα_sub).trans ((er_mono_subset_upper_le hp0.le hp1 (sub_nonneg.mpr hp1) false
          (by simp [bernoulliBool])).trans (ofL hbα)))))
      rw [← ofReal_add bp bp, show 1 / (n : ℝ) + 1 / (n : ℝ) = 2 / (n : ℝ) by ring] at htot; exact tRl bp htot
    have hcompl : ∀ᶠ n : ℕ in atTop, (erMeasure n (πR * (r n) ^ 2) (goodER n)).toReal =
        1 - (erMeasure n (πR * (r n) ^ 2) (goodER n)ᶜ).toReal := by
      filter_upwards [hr_zero.eventually (bNh 0 (show (0 : ℝ) < 1 / 4 by nn))] with n hrn
      have hr0 := hr_pos n; have hr14 : r n < 1 / 4 := by simpa [rde, abs_of_pos hr0] using hrn
      have := erMeasure_isProb n bp (by nlinarith [pi_lt_four, sq_nonneg (r n)] : πR * (r n) ^ 2 ≤ 1)
      have h1 := congrArg ENNReal.toReal ((measure_compl (MeasurableSet.of_discrete : MS (goodER n))
        (measure_ne_top (erMeasure n (πR * (r n) ^ 2)) _)).trans (by rw [measure_univ]))
      rw [ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one] at h1; ln
    change Tendsto (fun n : ℕ => (erMeasure n (πR * (r n) ^ 2) (goodER n)).toReal) atTop (𝓝 1)
    exact (tendsto_congr' hcompl).mpr (by simpa using tendsto_const_nhds.sub hbad_zero)
end PNP.RGGCliqueChromaticAndERSeparationCore
